import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s2649691 : Store4 := (node (node (node (node (node (lf 155655) (lf 10994736881380318609442) (lf 6510223437) (lf 3539287)) (node (lf 112711552835717) (lf 34638307581975) (lf 139103053652125) (lf 123155772080156)) (node (lf 30238247673863) (lf 139100906021021) (lf 139104127590573) (lf 15302311990)) (node (lf 122606218043535) (lf 9445602264933595480224) (lf 3195139) (lf 17047576702))) (node (node (lf 10000343173) (lf 12684992653) (lf 14430134419) (lf 3482023)) (node (lf 97317584773257) (lf 101717107974313) (lf 140202833862815) (lf 138549069316126)) (node (lf 100615985488007) (lf 35738356244511) (lf 2056371) (lf 138551351017536)) (node (lf 88521223381137) (lf 5839118407) (lf 3375385) (lf 88521223381137))) (node (node (lf 4765048839) (lf 16040452239) (lf 14967038151) (lf 105562780467216)) (node (lf 7748434236364146507923) (lf 9150449853405433594008) (lf 17248821471) (lf 12080971828)) (node (lf 10268876937) (lf 140200686117047) (lf 139105067180221) (lf 17046683715)) (node (lf 125905424130181) (lf 1695939) (lf 3244331) (lf 125905424130181))) (node (node (lf 92918464454791) (lf 12282405043) (lf 68725987057755) (lf 123155503644696)) (node (lf 86321931657349) (lf 35738222026781) (lf 130857387704518) (lf 12080144436)) (node (lf 10478164998020038606868) (lf 1581121) (lf 1153061709118554302) (lf 1884388)) (node (lf 819750800968704134) (lf 15906480269) (lf 3522881) (lf 819750800968704134)))) (node (node (node (lf 1204357) (lf 1532079) (lf 663569) (lf 3408225)) (node (lf 87420906365063) (lf 170427993604118) (lf 69825498701915) (lf 138548935098396)) (node (lf 47832447049751) (lf 106115557073053) (lf 1957999) (lf 16644489270)) (node (lf 8191210140627843104910) (lf 581699) (lf 3293443) (lf 8191210140627843104910))) (node (node (lf 13221601413) (lf 1433647) (lf 14161584277) (lf 3219847)) (node (lf 7674638256168252850316) (lf 101717107875993) (lf 140202699579599) (lf 12214255651)) (node (lf 7895918115861830975622) (lf 69823350956087) (lf 137454121795762) (lf 15033172035)) (node (lf 123708011454609) (lf 127008023044231) (lf 3490073) (lf 123708011454609))) (node (node (lf 10134610055) (lf 4362477613) (lf 1843415) (lf 138548129792016)) (node (lf 29139004465171) (lf 12819341499) (lf 17248821409) (lf 1597608)) (node (lf 102815008792731) (lf 105015911309471) (lf 1153060609606910140) (lf 15436791894)) (node (lf 1026919682631049348) (lf 1053962173398220994) (lf 3506485) (lf 1026919682631049348))) (node (node (lf 92919001325701) (lf 12282388627) (lf 68725987057693) (lf 15771828248)) (node (lf 12147957909) (lf 35738221977629) (lf 1071983720075411622) (lf 15302295604)) (node (lf 8117288054694580748428) (lf 175926223028272) (lf 141304359002361) (lf 16913301628)) (node (lf 92919941079177) (lf 16040730831) (lf 3424585) (lf 92919941079177)))) (node (node (node (lf 1597587) (lf 7315234853) (lf 123159329751244) (lf 3514795)) (node (lf 96217938911367) (lf 105015777091735) (lf 69825498701903) (lf 100066161770526)) (node (lf 100615582834835) (lf 139100905971885) (lf 140203773452463) (lf 13087801408)) (node (lf 88521357631633) (lf 1859779) (lf 3514795) (lf 88521357631633))) (node (node (lf 1105927) (lf 11879702695) (lf 120960373522580) (lf 3383707)) (node (lf 1812111379) (lf 136902151184565) (lf 9371954918371161194702) (lf 14362001443)) (node (lf 1261021641035644936) (lf 34638307647519) (lf 17114833147) (lf 1884227)) (node (lf 319523) (lf 4765294601) (lf 3522845) (lf 319523))) (node (node (lf 13356032135) (lf 106114751783057) (lf 2040033) (lf 10200834072)) (node (lf 29139004465157) (lf 12819325107) (lf 130307497435301) (lf 1884328)) (node (lf 102815008776339) (lf 140200551833775) (lf 2089087) (lf 139652339056726)) (node (lf 100617059377319) (lf 100344827939109294114897932) (lf 3506487) (lf 100617059377319))) (node (node (lf 9887652997286160605188) (lf 1387141674136010772) (lf 139103053766813) (lf 86871887822876)) (node (lf 12147925125) (lf 68723839311901) (lf 1958123) (lf 16644472884)) (node (lf 8117414157133615890572) (lf 141300197744801) (lf 141304358969537) (lf 2031846)) (node (lf 6789194545579406164104) (lf 13893165199) (lf 3260747) (lf 6789194545579406164104)))) (node (node (node (lf 2483101701) (lf 15906250925) (lf 1761491) (lf 3285391)) (node (lf 44533509398537) (lf 828762948696850582) (lf 140202833862875) (lf 123155906297886)) (node (lf 100615582834823) (lf 9298023808194401697964) (lf 1144045712696787118) (lf 15436611648)) (node (lf 106113677910169) (lf 13758931077) (lf 3457297) (lf 106113677910169))) (node (node (lf 4764803079) (lf 12819226791) (lf 188022797295638) (lf 85771570872336)) (node (lf 10403111059) (lf 136902151184553) (lf 193520556818524) (lf 1925155)) (node (lf 153933305774088) (lf 106115691405471) (lf 17114816699) (lf 2031683)) (node (lf 95119098552453) (lf 12175328519692063703106) (lf 3227943) (lf 95119098552453))) (node (node (lf 1677795335) (lf 106114751733905) (lf 14967087323) (lf 105563317338136)) (node (lf 10268876947) (lf 16845856923) (lf 1062975421309026468) (lf 16912810108)) (node (lf 1286173) (lf 9371810785588751548590) (lf 141304358985967) (lf 15772418144)) (node (lf 127005875314855) (lf 15906480325) (lf 3408193) (lf 127005875314855))) (node (node (lf 112709673787525) (lf 828761849185206420) (lf 139103322218653) (lf 100066027552796)) (node (lf 47830433718291) (lf 106115557187741) (lf 8389501005) (lf 12214362166)) (node (lf 105014166282395) (lf 141300197695665) (lf 141303956119745) (lf 2031851)) (node (lf 828759099802173576) (lf 8781650092566125265038) (lf 3359063) (lf 828759099802173576))))) (node (node (node (node (lf 548871) (lf 1433773) (lf 6510223437) (lf 3277149)) (node (lf 112711552966797) (lf 1396149973036613654) (lf 9298167940976811278492) (lf 15436316700)) (node (lf 47830433718279) (lf 106115557138605) (lf 130307497500845) (lf 15436529718)) (node (lf 7010483411371519295630) (lf 9445602264933327044768) (lf 3227907) (lf 16913465468))) (node (node (lf 11074084997) (lf 15906349229) (lf 1810643) (lf 3539313)) (node (lf 6493974569610265067656) (lf 136901614297269) (lf 140202699612375) (lf 139648580960286)) (node (lf 118208171532423) (lf 69823350956091) (lf 1859795) (lf 139650862661696)) (node (lf 106113677893777) (lf 5839052807) (lf 3408153) (lf 106113677893777))) (node (node (lf 10134560903) (lf 8781505959783715618958) (lf 14430036119) (lf 117657408552976)) (node (lf 1220629) (lf 9150418326558640242840) (lf 15101321377) (lf 12215189558)) (node (lf 6789122479188201341064) (lf 106115691307167) (lf 141304224653533) (lf 17047249022)) (node (lf 125906229502117) (lf 1794255) (lf 3309867) (lf 125906229502117))) (node (node (lf 92919001325703) (lf 12550840499) (lf 53332555816989) (lf 15302066200)) (node (lf 99516339658901) (lf 68723839311931) (lf 130857387704486) (lf 13087703092)) (node (lf 10478164998020038557708) (lf 35738356260913) (lf 1153061709118423230) (lf 1867883)) (node (lf 1035927981531652230) (lf 5436465223) (lf 3547567) (lf 1035927981531652230)))) (node (node (node (lf 1597573) (lf 128655344124076) (lf 6510223377) (lf 3440993)) (node (lf 96217938927759) (lf 1396149973036613654) (lf 53332690001999) (lf 139648446742556)) (node (lf 47832446984199) (lf 139101174472877) (lf 8523735087) (lf 138550679928886)) (node (lf 8191210140627843072142) (lf 1614019) (lf 3326211) (lf 8191210140627843072142))) (node (node (lf 11074183301) (lf 4228259887) (lf 1810629) (lf 3391869)) (node (lf 7674638256168252850312) (lf 136901614297257) (lf 122609976598687) (lf 12885426211)) (node (lf 7896026202252887867526) (lf 35738356146207) (lf 1024053) (lf 15033983072)) (node (lf 8265006124671624773784) (lf 963883583311200390) (lf 3522841) (lf 8265006124671624773784))) (node (node (lf 13355835527) (lf 4362477585) (lf 2040023) (lf 139647641436176)) (node (lf 15944596496389) (lf 12685107379) (lf 9445746397716005126304) (lf 14362673238)) (node (lf 120407194837147) (lf 140200551866551) (lf 1153060609606779068) (lf 15772336214)) (node (lf 1368103) (lf 1679437) (lf 3522869) (lf 1368103))) (node (node (lf 92919001391241) (lf 12550824083) (lf 12839492372788972978204) (lf 16644243480)) (node (lf 99516339626117) (lf 68723839311925) (lf 893035) (lf 15436513332)) (node (lf 8117414157133615939732) (lf 175926223011888) (lf 141304359002337) (lf 17047519358)) (node (lf 101716705222823) (lf 14027448463) (lf 3457353) (lf 101716705222823)))) (node (node (node (lf 106662426886276) (lf 11879686309) (lf 114912791199888) (lf 3539297)) (node (lf 113810124955783) (lf 101717107859607) (lf 69825498701855) (lf 105563719991326)) (node (lf 87421443301511) (lf 139100905971869) (lf 131407143362735) (lf 117660629778496)) (node (lf 106113677910173) (lf 1613893) (lf 3547567) (lf 106113677910173))) (node (node (lf 1006706695) (lf 12819243183) (lf 1761367) (lf 3441023)) (node (lf 1812127763) (lf 101716973658265) (lf 8265145767599913156766) (lf 15033172003)) (node (lf 153933305790484) (lf 69823216672815) (lf 16980599003) (lf 1884355)) (node (lf 1351717) (lf 581641) (lf 3490079) (lf 1351717))) (node (node (lf 7305658333200028598407) (lf 106114751766697) (lf 1843353) (lf 11275534360)) (node (lf 10182836931262867980292) (lf 12819325083) (lf 129757741859012) (lf 1376363)) (node (lf 120407194820755) (lf 140200551833759) (lf 210015244632158) (lf 15302656096)) (node (lf 96218610196615) (lf 14027432133) (lf 3522871) (lf 96218610196615))) (node (node (lf 9887797121270329483268) (lf 103916265447589) (lf 16980386013) (lf 10469269532)) (node (lf 1237015) (lf 33538661785629) (lf 1925347) (lf 138550545711156)) (node (lf 1302559) (lf 106115557171377) (lf 141304224751841) (lf 16913318012)) (node (lf 828759099802173604) (lf 16040845519) (lf 3293515) (lf 828759099802173604)))) (node (node (node (lf 2483134469) (lf 12684992677) (lf 1794259) (lf 3309935)) (node (lf 10035389090457605750792) (lf 855785096552431766) (lf 123710025195679) (lf 15302115358)) (node (lf 100615985488019) (lf 9298023808194401632412) (lf 1657385143260282928) (lf 12885778496)) (node (lf 106113677910161) (lf 15369543813) (lf 3227925) (lf 106113677910161))) (node (node (lf 2617368583) (lf 16040452263) (lf 188022327394326) (lf 11275468816)) (node (lf 14161207443) (lf 136902151184537) (lf 193520556818512) (lf 2031651)) (node (lf 10805780631) (lf 140200686117051) (lf 9372081034554964132026) (lf 2031811)) (node (lf 125905692598437) (lf 1695949) (lf 3309863) (lf 125905692598437))) (node (node (lf 1677795333) (lf 864788446912544936) (lf 14967070875) (lf 10201096216)) (node (lf 99516339626131) (lf 9224227824150620029082) (lf 129757741613220) (lf 17047027838)) (node (lf 51129237020685) (lf 9371810785588751548574) (lf 141304358887615) (lf 16644833376)) (node (lf 127004935774343) (lf 13758931085) (lf 3440961) (lf 127004935774343))) (node (node (lf 95118293082253) (lf 846776247694688404) (lf 16980353229) (lf 105563585773596)) (node (lf 17044108140551) (lf 139101174472891) (lf 8389500973) (lf 13087719478)) (node (lf 105014166282391) (lf 7121298999747529801888) (lf 1157564759124213952) (lf 16912449643)) (node (lf 828759099802157192) (lf 1712209) (lf 3424599) (lf 828759099802157192))))) (node (node (node (node (lf 9518817198302440767492) (lf 1532077) (lf 794705) (lf 3318163)) (node (lf 918828891648401540) (lf 170428463505446) (lf 1826911) (lf 10469859356)) (node (lf 47832447000599) (lf 106115557138589) (lf 1067481769849749676) (lf 12214689846)) (node (lf 8191075032088930599054) (lf 9445602263833815416992) (lf 3252619) (lf 17047683198))) (node (node (lf 13221568645) (lf 15906218125) (lf 1728709) (lf 3252619)) (node (lf 7674566190327676371080) (lf 106115288719529) (lf 122610245099679) (lf 1376291)) (node (lf 118209782210711) (lf 35738356211759) (lf 1859763) (lf 14362001475)) (node (lf 123708011454621) (lf 127008023109831) (lf 3424537) (lf 123708011454621))) (node (node (lf 11208302727) (lf 1450033) (lf 122609976533143) (lf 123154966773776)) (node (lf 15944596496403) (lf 4228358203) (lf 141302345490641) (lf 12886278208)) (node (lf 10404369013426501148690) (lf 140200686117039) (lf 141304224653501) (lf 123159664394326)) (node (lf 125906229436549) (lf 1925327) (lf 3326251) (lf 125906229436549))) (node (node (lf 84122371432581) (lf 12148170899) (lf 68725987057741) (lf 15436283928)) (node (lf 10537345173) (lf 33539064504349) (lf 127008761233574) (lf 117659824472116)) (node (lf 103914386186389) (lf 1441187619047702576) (lf 1153061708313116862) (lf 1925348)) (node (lf 97318121824421) (lf 14027448519) (lf 3227973) (lf 97318121824421)))) (node (node (node (lf 1204359) (lf 1417261) (lf 123709085573265) (lf 3473761)) (node (lf 113810124972175) (lf 1396149973036613654) (lf 69825498701911) (lf 11275583518)) (node (lf 84023517546408279781031942) (lf 139101174472861) (lf 13503584176538449985582) (lf 139650191573046)) (node (lf 8191210140077751713934) (lf 1630403) (lf 3350935) (lf 8191210140077751713934))) (node (node (lf 13221798021) (lf 4228243495) (lf 1810581) (lf 3416479)) (node (lf 7674638256168252833928) (lf 106115288703145) (lf 140202699579551) (lf 548899)) (node (lf 1253401) (lf 69823350956079) (lf 17249018041) (lf 1867843)) (node (lf 8265006124671490523280) (lf 1035941177349128326) (lf 3293467) (lf 8265006124671490523280))) (node (node (lf 11208417415) (lf 106114751783081) (lf 1761433) (lf 85772107743256)) (node (lf 29139004497941) (lf 12685107355) (lf 15504023779) (lf 15033761888)) (node (lf 120407060603027) (lf 140200551866527) (lf 1139548160517701820) (lf 16644751446)) (node (lf 30239724199943) (lf 6241787981) (lf 3359031) (lf 30239724199943))) (node (node (lf 684626317392527492) (lf 837769598330101906) (lf 16980353243) (lf 138548666662936)) (node (lf 10537312389) (lf 35738221912093) (lf 909419) (lf 12080472116)) (node (lf 8117414157133615939724) (lf 106115691421881) (lf 141304359002305) (lf 1884267)) (node (lf 101716168335497) (lf 14966972615) (lf 3195211) (lf 101716168335497)))) (node (node (node (lf 1089541) (lf 12685025453) (lf 123159329751184) (lf 3309933)) (node (lf 113811198828687) (lf 855785096552530086) (lf 52232909938719) (lf 10603749406)) (node (lf 100615985504407) (lf 139100905906333) (lf 140203773255855) (lf 123158187999296)) (node (lf 123705863954589) (lf 1459208065340948484) (lf 3383707) (lf 123705863954589))) (node (node (lf 1543577607) (lf 11879702671) (lf 52232641372183) (lf 3506559)) (node (lf 10134659219) (lf 136901614280873) (lf 1843297) (lf 1867811)) (node (lf 1261021641035644936) (lf 69823216672799) (lf 16980598971) (lf 876611)) (node (lf 1315075282931302404) (lf 565257) (lf 3227941) (lf 1315075282931302404))) (node (node (lf 1122313) (lf 97318390276241) (lf 2039961) (lf 98966247473176)) (node (lf 86321931657363) (lf 16845889723) (lf 129757741858980) (lf 1925288)) (node (lf 981886983818403986) (lf 140200551768223) (lf 210015244501054) (lf 15436873824)) (node (lf 127005338443943) (lf 15906513101) (lf 3350935) (lf 127005338443943))) (node (node (lf 86321394720901) (lf 846777897163571364) (lf 15101304989) (lf 11275567132)) (node (lf 17044108140563) (lf 68723570810909) (lf 2056427) (lf 139650057355316)) (node (lf 10551960982613777399830) (lf 106115557105825) (lf 141304224751809) (lf 17047535742)) (node (lf 792726454291169416) (lf 14966972559) (lf 3342667) (lf 792726454291169416)))) (node (node (node (lf 4630814725) (lf 11611185293) (lf 1728659) (lf 3375473)) (node (lf 10035389090457605734408) (lf 855784546461073558) (lf 140202833862863) (lf 15436333086)) (node (lf 118208171532435) (lf 1564735) (lf 2056419) (lf 15772155968)) (node (lf 123705863954577) (lf 1026932878448541828) (lf 3277077) (lf 123705863954577))) (node (node (lf 2617434119) (lf 12819226767) (lf 1540282755446259734) (lf 98965710602256)) (node (lf 12013756563) (lf 136901614182553) (lf 193520556802128) (lf 16912449571)) (node (lf 10268893321) (lf 106115691372719) (lf 2072701) (lf 16912449603)) (node (lf 99517145063557) (lf 1679555) (lf 3326247) (lf 99517145063557))) (node (node (lf 1677860873) (lf 797232803100295312) (lf 9224371956933029675162) (lf 13087473688)) (node (lf 10537312403) (lf 1548349) (lf 127008828350631) (lf 100067638165556)) (node (lf 51131384569877) (lf 9371810785588751483038) (lf 140204578824383) (lf 138553498501216)) (node (lf 127005875364007) (lf 15906611405) (lf 3473729) (lf 127005875364007))) (node (node (lf 112710479126669) (lf 846777897163456660) (lf 14832738461) (lf 13087506460)) (node (lf 30238650343447) (lf 103916399665309) (lf 13429788191944845393964) (lf 117659958689846)) (node (lf 87421577519247) (lf 9445602264933595545776) (lf 1157564758855778496) (lf 16913358972)) (node (lf 385069) (lf 6510223439) (lf 3473751) (lf 385069))))) (node (node (node (node (lf 1106053) (lf 1925293) (lf 6510223377) (lf 3375457)) (node (lf 918828892453707908) (lf 170428463505430) (lf 53332690034775) (lf 16644276252)) (node (lf 47832446984211) (lf 139101174472885) (lf 1135037413930401964) (lf 15772074038)) (node (lf 8191210140627843104918) (lf 565315) (lf 3260675) (lf 139654889193596))) (node (node (lf 11074117765) (lf 8707709976289488437388) (lf 1728661) (lf 3449251)) (node (lf 7674638247921714299016) (lf 136902151184567) (lf 140202699612319) (lf 12080021539)) (node (lf 118209782145159) (lf 35738356211743) (lf 1728691) (lf 14362894422)) (node (lf 123708011454617) (lf 118211393151111) (lf 3473689) (lf 123708011454617))) (node (node (lf 13355786375) (lf 4362477615) (lf 999917328870719638) (lf 16644177936)) (node (lf 29138736029715) (lf 4228341787) (lf 17248821457) (lf 1376323)) (node (lf 87421711769747) (lf 140200686117023) (lf 1153060609606910172) (lf 15302574166)) (node (lf 810742502202318980) (lf 1794243) (lf 3391797) (lf 810742502202318980))) (node (node (lf 92918464454789) (lf 12550856883) (lf 53332555702301) (lf 10201423896)) (node (lf 10268876933) (lf 35738221977645) (lf 130857387475110) (lf 123157382692916)) (node (lf 6936696433977169445004) (lf 175926223028284) (lf 1148555359906676926) (lf 2031844)) (node (lf 101716168335525) (lf 14966989007) (lf 3375433) (lf 101716168335525)))) (node (node (node (lf 1597575) (lf 3288703013) (lf 123709085556881) (lf 3490145)) (node (lf 113811198713999) (lf 105015777091751) (lf 53332690001951) (lf 98966650126366)) (node (lf 87421443301523) (lf 103915996946589) (lf 140203773452495) (lf 12885450816)) (node (lf 88521357631641) (lf 1728707) (lf 3449251) (lf 88521357631641))) (node (node (lf 7231862348606289805445) (lf 7449468967) (lf 1613973) (lf 3359103)) (node (lf 1204243) (lf 106115288703129) (lf 140202699514015) (lf 1597475)) (node (lf 13745439023113) (lf 69823350956063) (lf 17181909176) (lf 1867971)) (node (lf 303139) (lf 1035945575395639430) (lf 3391773) (lf 303139))) (node (node (lf 13355901063) (lf 97318524493969) (lf 16711950551) (lf 86871619387416)) (node (lf 29138736029701) (lf 16845873339) (lf 1053968771944571074) (lf 1867944)) (node (lf 120409073885339) (lf 105015642808479) (lf 1153060608667254972) (lf 138552827412566)) (node (lf 1324083581831888902) (lf 6241755205) (lf 3424567) (lf 1324083581831888902))) (node (node (lf 756688309476966532) (lf 1482805) (lf 14832853149) (lf 139648178307096)) (node (lf 12147990677) (lf 68723839311917) (lf 1941739) (lf 15772057652)) (node (lf 8117414155484147122316) (lf 141300197744817) (lf 141304358969569) (lf 1925350)) (node (lf 101716168319113) (lf 16040714439) (lf 3244363) (lf 101716168319113)))) (node (node (node (lf 1409359877) (lf 11879686285) (lf 123159329734800) (lf 3211631)) (node (lf 927837191354310790) (lf 855785096552530070) (lf 69825364418591) (lf 117658348077086)) (node (lf 118208171548823) (lf 7084401006900703232156) (lf 1076488969238724782) (lf 15302393920)) (node (lf 88521357598865) (lf 15369609413) (lf 3293453) (lf 88521357598865))) (node (node (lf 2617319431) (lf 16040468655) (lf 188022797295686) (lf 3539327)) (node (lf 14161191059) (lf 106115288604825) (lf 1585320401457348688) (lf 1884195)) (node (lf 153933305790472) (lf 106115691405495) (lf 17114816731) (lf 1925187)) (node (lf 99517413531813) (lf 1477224662940811272) (lf 3211559) (lf 99517413531813))) (node (node (lf 1140924423) (lf 106114751766673) (lf 136354475983000) (lf 100065759117336)) (node (lf 99516071190675) (lf 12550824091) (lf 125909249589412) (lf 2031784)) (node (lf 981886983952621714) (lf 7084410014100092207262) (lf 1720444884026638398) (lf 15033262176)) (node (lf 100616656707719) (lf 14027432077) (lf 3375425) (lf 100616656707719))) (node (node (lf 95117487743109) (lf 846777897163571348) (lf 139103322218701) (lf 98966515908636)) (node (lf 30238247673875) (lf 106115557187765) (lf 1941613) (lf 105565330604086)) (node (lf 10551960982613777367054) (lf 141300197728417) (lf 141304224555201) (lf 2031723)) (node (lf 828755251310133384) (lf 16040714383) (lf 3457357) (lf 828755251310133384)))) (node (node (node (lf 9463472261) (lf 15906218149) (lf 14698602707) (lf 3457393)) (node (lf 97316510998665) (lf 106115288719541) (lf 123710025097375) (lf 16644292638)) (node (lf 118209782145171) (lf 35738356244535) (lf 2056403) (lf 16644571200)) (node (lf 123708011454623) (lf 1630279) (lf 3277079) (lf 123708011454623))) (node (node (lf 4764917767) (lf 16040583343) (lf 1540282755446259734) (lf 100065222246416)) (node (lf 14161240211) (lf 7084382990303170461848) (lf 15101321437) (lf 17046683683)) (node (lf 12416393367) (lf 106115691372703) (lf 1711436585126035516) (lf 16913031292)) (node (lf 125906229469349) (lf 1794253) (lf 3195179) (lf 125906229469349))) (node (node (lf 84122371432583) (lf 864788446912544912) (lf 1810525) (lf 117657945423896)) (node (lf 12147925139) (lf 35738222026805) (lf 131407143297191) (lf 105565196386356)) (node (lf 10478020865789331144716) (lf 9371810785588483047582) (lf 1153061709118554334) (lf 139653010145376)) (node (lf 127005875298439) (lf 14832738445) (lf 3506497) (lf 127005875298439))) (node (node (lf 112711552868493) (lf 1499191) (lf 16980353181) (lf 117658213859356)) (node (lf 47830836387863) (lf 139100906021045) (lf 139104127590605) (lf 123157516910646)) (node (lf 105014032031895) (lf 9445602264933595545760) (lf 1157563659344150720) (lf 17046683755)) (node (lf 876589) (lf 6510223439) (lf 3490135) (lf 876589))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1a1a3c4c32706cd 0xb74174854d08fe 0x1e3620d84b28f17 0x1e3e2d286270c15) (w 0x9f23c8c261052d 0x1552075c0eb037a 0xd141054793866a 0x13c1fc433b8676)) (q (w 0x8dc0ab849f0316 0x10f20abc2090466 0x4dc2d085950bf2 0x1e561ed8084868b) (w 0x17e23cbc48f0879 0x18c42e647998c62 0xa1c3cec5a10f37 0x124c3c9479f8266))) (q (q (w 0x18ae316862a8f43 0x16823d1c52509c5 0x1e9e21c87a58f32 0x15523d4c05d026e) (w 0x1eae2fd858f0c66 0x1eb624f849b0791 0x151a3d7c109050d 0x18c431747b18a62)) (q (w 0x1e5e07f87968f67 0x1ed638f82bd0d89 0x1bd43dbc5690f61 0x1c523dcc6f10de6) (w 0x1c823ddc5750ae6 0x1eee3dd875d0af2 0xd0e19c83430415 0x152a2d7c62d0b5d)))) (q (q (q (w 0x1c7a3dec5310ada 0x1efe3ad869f033e 0x1c8215dc2bb0f69 0x1c8a3e0c5710ad2) (w 0x1f0e3e087870aea 0x1ed415d82b70dad 0x1ed6298854a8577 0x18bc3e2c6310c0d)) (q (w 0x1c7a3e4c4bb0f8f 0x1f0c3c187850ada 0x1f361a9829a8f97 0x17e23e7c353052d) (w 0x76427247d18f8a 0x183e308860e8fa7 0x1f5e25d87d58bbe 0x194c32c82b90cd5))) (q (q (w 0x164431a47d98576 0x1f7629885488fb7 0x6dc0df87650415 0x1f8619485548fbf) (w 0x1ed23f1c6310bad 0x1e6c2eb47e58ad6 0x1fa61b482850fcf 0x82a3f5c1b70415)) (q (w 0x63c0c247ed84a6 0x1fc607486f08fdf 0x17ca3f9c6070975 0x8041dc85c30c0a) (w 0x1fde13282768feb 0x37c00947f981be 0x1ff6183854a8ff7 0x1ffe0cc83470705))))) (q (q (q (q (w 0x1716100858d0b89 0x152a400c1d70535 0x14d410548038626 0x201e109820a900b) (w 0x4a2e3c62d0b8d 0x51c009462d8e76 0x20260ec84e68e77 0x18ba1a5c34b0415)) (q (w 0x15a4297462f8fc6 0x202e15a852e8fc7 0x802406c53308b9 0x11cc3f245c38b86) (w 0x20460ed81f8901f 0x204e2ca85f90871 0x205e25d88158c0e 0x1f9c1b34819891a))) (q (q (w 0x16542e682889037 0x1fee07887fa903b 0xba43a785750e25 0x9141b542f585ea) (w 0xa0e3f38282903f 0xa123f3c3290fd1 0x206c14247e98652 0xf6428348218652)) (q (w 0xfb422d84b09047 0x1952412c18b0306 0x159c33748278a56 0xa1421b831d091a) (w 0x10da414c5cd0bf2 0xa142e885910bfe 0x17ea415c329091a 0x20be319882d8c4e)))) (q (q (q (w 0x1654418c5f9086d 0x17a631385e89067 0x20ac32b82ab0ca5 0xad441348358396) (w 0xa3c11c866d03c2 0x19bc2af85650a62 0x14c42af4835906a 0x173e31385ce906f)) (q (w 0x20e62aa82850c66 0x1f6241dc1090c9d 0x1fca3ecc52d106a 0x12341cf88339066) (w 0x20f620287f2906b 0x20c241ac4051069 0x87c2834831891a 0x7ea41fc4d309ae))) (q (q (w 0x21062838219043e 0x210e22588350cbd 0x135c2a2842f04f9 0x82a422c1bf09aa) (w 0x173217fc2ff0622 0xa3425d87c58f8a 0x9e2146c327091e 0x76432947eb8fd6)) (q (w 0x13540df8826908f 0xedc02a86531082 0x20fc1c9866d0bce 0x14e441445e78cd2) (w 0x20a633481bb0416 0x141c111827d104d 0x72c0ea882909aa 0x179c2ca86690cda)))))) (q (q (q (q (q (w 0x211c32b8653080a 0x137c1cf883f085e 0x9e22f3c66909ba 0x179c331482784c2) (w 0x14bc421866f0ad2 0xeac1dd83ed0fb2 0xe7c1c6844b0cbe 0x10da2f3c4df00a2)) (q (w 0x11c422e47d9891a 0x98c10548298296 0x210e27f84d49083 0x211e18083150415) (w 0x12ec424c7c70aa9 0xb4c1ac484b8926 0x162a426c18b030a 0x994060458b8b1a))) (q (q (w 0x135c10c88228b1b 0xad40df84d503f6 0xd2410d820a9047 0x9843c8827904ee) (w 0x214606d8012909f 0x17fa429c2670a51 0x215e2e888558c22 0x15523fbc0db0fed)) (q (w 0x99c1054859863a 0x217620284ba90b7 0x12e442fc7d506cd 0x218e20284bc90c3) (w 0x1592432c7d10971 0x14ac37248678882 0x8e414781e1056a 0x14bc1d583ed0aca)))) (q (q (q (w 0x21a6028838d0896 0x18f433b807b014d 0x4dc1b3805d05e2 0x17342ca85a10bae) (w 0x14ac36e81050516 0x29c29586de814f 0x78415a81eb03da 0x8e414783470416)) (q (w 0x157c2b28539063a 0xf141f883e507da 0x1440e5838d0756 0x29e29788690866) (w 0x29a435c1910155 0x14dc25940a789be 0x21b62b2856107da 0x157c29483ed0f19))) (q (q (w 0xae41ab82d505a2 0x21b411c828f03c2 0x21a421980a70a5e 0x137426f8051096a) (w 0x14e410540a78bce 0x1c4c175882085a3 0x78415a82b90dca 0x1b2a175c1cb0dfa)) (q (w 0x1b2a175c2eb03b2 0x1443a882eb03aa 0x1e3642b828885d7 0x1b0c42bc105087a) (w 0x21a636d839f091a 0x1b0a436c48d10ad 0x72c1cf86c51056 0x20ce202883290df))))) (q (q (q (q (w 0x21c636d883505d5 0x21ce415852b0db9 0x123443988570ded 0x192c435868a90e7) (w 0x4dc099805d019a 0x173435185950b42 0xa2424783f107ca 0x1bd408288570756)) (q (w 0x7ac0f688730e1a 0x21c40ec82b50572 0x72c1cf838d05d6 0x164c2d542eb80a2) (w 0x179c22582ea8b57 0xc241a140a7814e 0xbae0c983850706 0x12ea42bc0f3026d))) (q (q (w 0x29c29748718816 0x16142c18004814f 0x16160a481868b07 0xa5a439c0f30265) (w 0x9d242dc1dd10b6 0x164c2e9487584c2 0x21de13280128ba7 0x82a075c27701d6)) (q (w 0x164c2e5487983aa 0x172e15188268b27 0xee22e0c5c10401 0xbdc10545ef8bde) (w 0xc3c17e820a90f7 0x3ae15a80eb05fb 0x9f413b81bd10ed 0x148416787ea861f)))) (q (q (q (w 0x188430f47eb89ea 0x11760a5845c8c3f 0x9da43bc537094e 0x8c037487d8056) (w 0x21fe10d827680df 0x15d4440c2b90a5d 0x17ae31085ea9107 0x1fa205ec0bd04d9)) (q (w 0x12ec30385950b9a 0x221e03a8170910b 0xda2444c2a310e9 0x17431d488b8bb6) (w 0x4e43c784bc911b 0x22461518790911f 0x4da449c50109a9 0xac428479d8f3a))) (q (q (w 0xa8c17e888904ee 0x2ec294485184c2 0x17fc3ed85528177 0x4143c6843a912b) (w 0x2266079843c912f 0x2142168c4f505a1 0x3ac0f0485183ba 0x226e0a583c881d7)) (q (w 0x176c2d2c6270b49 0xda444ec1330c4f 0x215e02a8856913f 0x1f62450c3270515) (w 0x1582451c48d10ca 0xe341d548a58a62 0x22a61d286ca914f 0x22a4455c44b114d))))))) (q (q (q (q (q (q (w 0x1b6a456c0511153 0x77445288ad10de 0x21be26f823903aa 0x4e2456c223062d) (w 0x22c606788af80b6 0x1b6a419c48d1065 0x78414788a5106a 0x137c297805110de)) (q (w 0x20cc44b870c906b 0xe341d583ed106e 0x20d40ec8433073e 0x179c26f80510396) (w 0x19fc43586969067 0x92c17484930c86 0x1d443f38821110a 0xf941f68405106e))) (q (q (w 0x229c37e86e507e2 0x1440e5844b0e26 0xad40ec883309be 0x22a429781ed03d6) (w 0x1b2a0f5c0511066 0x8e4452844b10d2 0x7ac44182a703c2 0x137c02881cb0a5e)) (q (w 0x215c05541eb8bce 0x190c2d08191109a 0x91412585950cfe 0x1f9c0ea85cd05ea) (w 0xca436582851042 0x1bf434b83f107ca 0xe3438983ab0dca 0x123424280510396)))) (q (q (q (w 0x15a42ba844b0926 0xbd622586ca83db 0x7b624681ed03b2 0x12ec30385951061) (w 0xe7c321c4050b9b 0x7ac0f6844b0d96 0x1d2a3f3c1d90bce 0x2086383871d1056)) (q (w 0x190e1cf86430df9 0x190e32184051109 0x190c37b886d0e25 0xe7c0f687e70896) (w 0x7ac2ba85e70396 0x112c44b875083db 0x15a40e5839f0e1a 0x190e2f381eb03da))) (q (q (w 0x7b432181d90db5 0xc3a0f6c1eb0ad2 0x190e0ea82b505fe 0x1fec2b487810db6) (w 0x17323f3c38d00a2 0x10141d286cb091a 0x1736028839f1156 0x764321844b1041)) (q (w 0x7b43fd87e70b9a 0xe7c1c681eb0aea 0x4a0f5c0510396 0x149c1328431004a) (w 0x6dc10a827903f6 0x4a0f6c7fb061e 0x9e429481bd083a 0x120c0f688410ff6))))) (q (q (q (q (w 0xeec1e183c501d6 0xc3c3f5844b0756 0x13740ec81d5056a 0x3ae1c680510ff6) (w 0xb242b388a30db5 0x86c234820b059e 0x21442e582770cea 0xe7c1c681e104c2)) (q (w 0x7b636a84df00a2 0x107400981c50d9d 0x18ea187c38d0a52 0x228402e868d10d6) (w 0x16442d085d1026e 0x4142fc85ff0b2a 0x15c418d86c50876 0x9e4037830f0a76))) (q (q (w 0x1b541c687fb073e 0x62a037c6c3020a 0x1f8434686c506ee 0x17ec2c786330f42) (w 0x4ac36d848d087a 0x1bc29082650ace 0xf941f883c3073e 0x4141c683ab07da)) (q (w 0x12e2037c6cb0d86 0x117c432412b8c0e 0xb42468431087a 0x9942b380130db6) (w 0x9dc13e85210a4e 0x774361810500de 0x80c10482390462 0x1b2c1d583ed03da)))) (q (q (q (w 0x137c0e5839f0896 0x1443fd85e709ba 0x3ac36c80a7071a 0x29c29681eb096a) (w 0x12d40f580eb0db2 0x7b61cd84d680df 0x4da187c5f90875 0x159a1bbc36b0c4e)) (q (w 0x14ac38544dd86a6 0x163e0a3816a8a77 0x14ea2c8c07b0151 0x225c3a7459583d6) (w 0x72c1cf852b0896 0x16562ca81eb0bce 0x5c40b580750e75 0x12ea2e6c42f0856))) (q (q (w 0x12342fcc43d0fa2 0x17fe29586d88bf7 0x190e2ca81d903d6 0x1b6a39dc4930aa9) (w 0x3023d0c6cb091a 0x9a43f3c0dd028e 0x190c36047fb883a 0x10142fd464380de)) (q (w 0x1b7408285710dea 0xd342b345fb8dca 0x1ec168820b1043 0x1a3c33b8191014a) (w 0x17e425e848f08d2 0x15402e863d080a 0x1b7c41581370dea 0x18c42d086070bf6)))))) (q (q (q (q (q (w 0x1bcc36e8105061e 0x7640ea85950dca 0x137c1cf81cb0c86 0xf1403781eb0bce) (w 0xe941f883e507da 0xc3e15586d880df 0x1d3c0e588970e15 0x1bc053852f061e)) (q (w 0x7ac2f3839f074a 0x1be22a80511156 0x292053c7d50979 0xf5c20841eb80ca) (w 0xa32187c0ab0146 0x52c0b5428d8212 0xb6416b8528878b 0xc66166831885b3))) (q (q (w 0x21ea2cac5391041 0x86c18d43038606 0x17ee1f688aa8bcf 0x1440f082390aca) (w 0x18f629586e68c63 0x11443ae464388a2 0x190e29886430cef 0x157a141c28306d1)) (q (w 0x202c02886430bf6 0x157e26f806f0c62 0x219c2b283ed0755 0x1441c6855f051e) (w 0x1d7a147c52f09be 0x1bc14783ab88a2 0x157e151852e851f 0x62c0c383f11135)))) (q (q (q (w 0x1e1a2fdc38d0f5a 0xf6426a46318a56 0xeae03783aa8c87 0xdaa3d6c4f709a9) (w 0x3ac31e4821913a 0x15bc36685690eba 0x3ae037828f0756 0xa3e24b832f0aa9)) (q (w 0x1524290821304e9 0x22c05543ab8432 0x16a43ed85548adf 0x80c102835c8c7b) (w 0x1f6e26684e48ebb 0x2600480070251 0x2222415c5110415 0x552418c26110fa))) (q (q (w 0xc2410548338836 0x14414c42f985f2 0xfbc28c4309809e 0x210626684e2906b) (w 0x9e23c9c4970f25 0xe7c274484d81d2 0x9dc16485e690a3 0x148413b45e784f2)) (q (w 0x72c1cf84e490af 0x219e19b820a90cb 0x153a434c14905b5 0xd0414a486b88e6) (w 0x21be0a4816a90db 0x1392403c233100d 0x98c403487b808e 0x21f61c2827704fa))))) (q (q (q (q (w 0x1582442c02509ad 0x149413a48898a3a 0x227629282789137 0x62a2c5c58b0009) (w 0xb241ae48a38116 0xd2e1a8834a86bb 0x9e2454c2090635 0x8e414c48ab838a)) (q (w 0x155a459c2610f22 0x22cc1ae462f8c5e 0x21fc13c435d8f22 0x17862f185e08f23) (w 0x125c147882f0871 0x96e109825a905f 0x9dc459884f06b9 0x87c2a7435d84c2))) (q (q (w 0x21fe05b8528909f 0x22d60cf83430705 0x82a45bc04d0529 0x1dc245cc30b05f6) (w 0x14842b048bb89d2 0x82c1a68562917b 0x13bc2a448bf85a2 0xdfc13b887d0a42)) (q (w 0xa43ca487d860e 0x145e27885168f2b 0x133a1d6c38d0759 0xe2c1ce44cf8722) (w 0xebe1c683ae873b 0x141228cc4f10a31 0x13bc283450589de 0x2f616b80bc8a0f)))) (q (q (q (w 0x13f216bc4f11069 0x6c40e744fd89d6 0xe561c38394839f 0x6d2286c4ed0a19) (w 0xa8c41841af835e 0x20c608488a0836b 0x17ea1d5c3110755 0x8d40ab45fb832a)) (q (w 0x17361c585cc82af 0x122c4c5890009 0x161c00245818b02 0x8062df8200800b) (w 0xee22c3c5ed0771 0x17cc1dc45bf8be2 0xee62fa83b88bdb 0x16621e8c5f707a1))) (q (q (w 0x18841e845998c42 0x16a630885a887a3 0x16c22d9c6110b65 0x18a42c045b18bc6) (w 0x80631482008b03 0x166a2c3c6290b0d 0x18942da459b8c4a 0x16e631285b88b6b)) (q (w 0x122f1c6250bc9 0x18642df40058c32 0x165e30285968b7f 0x16222d6c6050b59) (w 0x18142f645898c0a 0x16f62ea85bc8bcb 0x4a1e0c3c10025 0xe2c009438f871e)))))))) (q (q (q (q (q (q (q (w 0x175635780128717 0x4a1c6c38d0025 0xef400943918722 0xf1e1e38012877b) (w 0x4a2f6c6c90025 0x1c4400945f18e5e 0x17d639f80128be7 0x4a2fbc7430025)) (q (w 0x1bec00946058e4e 0x186639980128c23 0x4a310c65d0025 0x1b8c00946258e56) (w 0x4e33e80128c53 0xf22008c0110791 0x3c1e4400b8016 0xf2642d829a801f))) (q (q (w 0x17320abc00d02ad 0x4431645cd8322 0x19763bc800b001e 0x19f608c81110c59) (w 0xa1a357c3270f5d 0x1e4c364c6370ba6 0x152a371c109066a 0x1c4628286fb8446)) (q (w 0x9e212fc23304bd 0xa5a393c1bf04ca 0x8fc1ab472b8696 0x1cbe29888370ac6) (w 0x1cce13081bd04f1 0x1e2a388c7110a8d 0x95c433473f89ee 0x1d0e1c2837f04a2)))) (q (q (q (w 0x9443c9c33d0705 0x152a3a1c7431172 0x864402483588fe 0x158a402c54f0a96) (w 0x944105485b8a62 0x3dc2c1425784ae 0xffc20183b890cf 0x228613188688807)) (q (w 0x14cc252841f1051 0x108408e80c09053 0x30606d814704ca 0x36e08680050b3d) (w 0x43631f81a30cf1 0xa5a0d1c0f7050d 0x12e2210c125067e 0x128c32e459f8912))) (q (q (w 0x230e29a854a9183 0x1672462c0890315 0x118c2cf4005800a 0x167e1ed80868b3b) (w 0x231e32081910cf5 0x23261ec802d0739 0x16221eec3dd0a95 0x442f948cb818a)) (q (w 0x216a2f9c00b001e 0x1ec05148cd8ada 0x219a468c089119f 0x3f414348678202) (w 0x474091862c91a7 0x23561a9885a823b 0x17ba002c00501a5 0xc1c43a48d787fa))))) (q (q (q (q (w 0x314235429f853e 0x17bc2df85830c06 0x9ec290854a91b3 0x13b6276855291b7) (w 0xe2a46ec4190861 0x3c2f848df805a 0x2372470c00b0022 0x1c742f948e38726)) (q (w 0x2c00786048be7 0xd9a302c74b0022 0x1064223474b8bc2 0x16942ed836691cb) (w 0x23a63d987e091cf 0xda2313c6270271 0x11c432e462f8c5e 0x14d42a644718902))) (q (q (w 0x23b63cd828691d7 0x1972477c47b0cb9 0x1e7414548f18796 0x23ce28485528f3b) (w 0xa1a47ac00b0739 0x12242f248f78652 0x12242f748f98922 0x15a43ee48fb8922)) (q (w 0x23fe23484b891fb 0x12ea480c52104f1 0x175a481c1390f1e 0x8ec0f0490591da) (w 0x222a483c4e509c2 0x13cc267488b8b4a 0x23f61ee88fc899f 0x5c23e3c7c70aa5)))) (q (q (q (w 0x224051490980fa 0x243607e86969217 0xa1a487c3e90a31 0xe72488c0fd064e) (w 0xc9c0bb491387b2 0x74414a417781fa 0x245e07584e2922b 0x229a48cc55109c2)) (q (w 0xfb602783ed088a 0x21a222c4d10861 0x246e05480ab003e 0xd6e1ad820906bd) (w 0x1261fa8049012d 0x21ea04bc57710f9 0x205425c435f808a 0x21ee2b688a487eb))) (q (q (w 0x138a43ec5010a99 0x12ea037c4e100de 0x1334269491d891e 0x98445b8890923f) (w 0x144445e886c916f 0x11fc3de48bd83ba 0x13340374921861a 0x249610c837c9247)) (q (w 0x95e0cd825706f5 0x201a493c5710ac5 0x1d0a494c875066e 0x121c1fa47438352) (w 0x41421d492b88c2 0x24be2668528925b 0x9f413b826511bd 0x24c6066813291bf)))))) (q (q (q (q (q (w 0x1eaa46fc8df0861 0x1d04499c48d0652 0x24b42ba85690e1e 0x142449149358712) (w 0x24e622a865a926f 0x159a49dc2410315 0xb9c1b5493d8a62 0xc342a7493f8492)) (q (w 0x6fc156827c9283 0x251623f854c9287 0x1404298830b0a91 0x1c962258724928f) (w 0x1e9621d87a50265 0x1eba4a4c2b104ed 0x10fe21f86010ba6 0x1b824a5c56910b5))) (q (q (w 0x115439c494d8a56 0x24164828366929f 0x10fe1938109087d 0x234a4a8c4510e71) (w 0xf6428248d3866a 0x16ce2d985d092a7 0x3f4488832702ea 0x2556091844682eb)) (q (w 0x804242820d117d 0x1abc18f85f90d2a 0x73c15c85b70e1e 0x1cdc28884050d8e) (w 0x8b400187350d5a 0x24b430085d3050e 0x2462001c1050712 0x17409b46958a3a)))) (q (q (q (w 0x24e41c4892c8d5b 0x1cd624687e08e1f 0xade03182b703f1 0x24421d3c3a7088d) (w 0x89428349578ba6 0x256e26684d692b3 0x141a4aec5770ff9 0x12343a0495f8446)) (q (w 0x225c08280030bf2 0x248c29782bd0cb6 0xe24202872d0e62 0x1b1c4a887290df2) (w 0x248c39640038e4a 0x18d42a987310a12 0x12341c4843710aa 0x15c43a089510e52))) (q (q (w 0x187c28d49618006 0x15ec49a893892c7 0xc4a887290aa2 0x1be249ac9610df2) (w 0x208c4a646f98e1e 0x1cc4363872d099a 0x17f42f583b700aa 0x15a439e84050df2)) (q (w 0x1cdc1c489350e82 0xc4a88729070e 0x1f242ab40038e4a 0xe26158852e870f) (w 0x12ea001c0030e71 0x123c25c45fd890a 0x1c3e17483668df3 0x7da23ac4750fc9))))) (q (q (q (q (w 0x15ac3d8472583b2 0xa62396c4730e53 0x24943ee473783b2 0x6fc06b82788e7b) (w 0xb6e0a882da81af 0x209a3e4c2a104ed 0x135a492c2a1037e 0xd344504935885e)) (q (w 0x24e611b85189143 0x25360df826304e9 0x71a3f6c24d0fd9 0x13343e94951805a) (w 0x82c42388ea92c3 0x3c008862091d7 0x552310c6690016 0xd2c452466985a6))) (q (q (w 0x259e082828692cb 0xb2410549698f36 0x152c2a3822312d7 0xac01081f092db) (w 0x19a6334818492df 0x19c0dc825503e9 0x9041fb851692e3 0x25d6246843892e7)) (q (w 0x1a9a1aec6b906b9 0x1c9c2ea46a78a56 0xa3a4bbc06300d2 0xd724bcc5d70f66) (w 0x4e409b80c301e6 0x76414a435d8546 0x9dc05a85d492f7 0xa540e882ff036a)))) (q (q (q (w 0x98435c8891116e 0x25bc399497d8546 0x25be02181f88e67 0x175405a87270d69) (w 0x1a94151873312de 0xa8c45982390466 0x133c16a887e8e4f 0x75c0ec820b0baa)) (q (w 0x1cce13086b9036e 0x9d435a81bf0d49 0x98435c872705fe 0x3c42ea47278546) (w 0x1c9c4be86a490ff 0x239e47381328e4f 0x19cc17880c301e6 0xc7439386bd01de))) (q (q (w 0x2d443f82a3116e 0x169402a835c8ce7 0xd9c40385db03f2 0xa5418e82c90696) (w 0xd8415182610d72 0x133c05d435d85ba 0x7440ec85d50fd6 0x24940de835d009a)) (q (w 0x172c3c882770d4a 0x2ee13082a30ce6 0x10c026892903f1 0x9dc05a85d5116e) (w 0xa8c13086b9036a 0xc0c19e891486bb 0x2ec35586a506ba 0x2ee15182610d72))))))) (q (q (q (q (q (q (w 0x224417e80df0bcd 0x1c9c45986b90606 0x21fc15182610176 0xbf42f3829903ae) (w 0x2244393830304c2 0x1ae415180bb1166 0x6fc399435d8d4a 0x6d413a82990d4a)) (q (w 0x22cc130835d04ee 0x2ee05d88910546 0x19420dac44b0d61 0x20ba05dc0bb08aa) (w 0x121421c435d81fe 0x172e0ee8840899f 0x154a05dc0bb0d75 0x149c13c45d5891a))) (q (q (w 0x11dc28285488bcf 0x19ce22886ba88ef 0x224a393c1050511 0x202c35247338386) (w 0x12340da47eb8d76 0x2ec35481b11072 0x1aa419486730d66 0x19ce35f86bb0176)) (q (w 0x20be3f585750d75 0x1aac33985690d75 0x111a339c7eb105e 0x1c9a355c5670a3e) (w 0x227441147278362 0x4cc09b80c300aa 0x1ae439385d10b52 0x4140df82b50ce6)))) (q (q (q (w 0x2ec354844b0d62 0x154c49b86b68177 0x1fae2b883888d63 0x208c328814112ed) (w 0x1ad415a80bb099a 0x19cc35c86a50d6e 0x50620384bc8177 0x19ce15682f71299)) (q (w 0x2ee35380bb0d75 0x138c353c3ef114d 0x1ae613382948d6f 0x208e1f082250a09) (w 0x16a409b83b3112d 0x6c439381050ba2 0xece307885c8363 0x6c435482ab0d49))) (q (q (w 0x6c629784550ca2 0x1ad2328c39f0fb1 0x15a435f848d0d62 0x1acc05d86bd0362) (w 0x12ec30387b308a2 0x15a435f848d080a 0x1acc05d86bd0362 0x24cc4ba40bb88a2)) (q (w 0x15ba352c1050363 0xcbc1b3456f849e 0x1ac61e6846a8d53 0x1aea359c26710d1) (w 0x2ee35d81b50176 0x1220dac94f0cb5 0xf844ac40498302 0x196e15188b68303))))) (q (q (q (q (w 0x35a35ac56d128d 0x14c447e40d78566 0x55e1e181568d77 0x105235ec5770e85) (w 0x35a20ac4170776 0x15a435d40d784ca 0xd461a888bc882f 0x32e05d80cb1195)) (q (w 0x153c46d851f0889 0x3bc189847f0a96 0x147c46484308d77 0xc4c40188db0a9e) (w 0x5c235fc47f01de 0x1d0e2a787279046 0x14ba401c56b106d 0x112c38948238556))) (q (q (w 0x20e607c843a905f 0x10e2420c76511c1 0x75c0fb486981f2 0x63c0aa487f80c6) (w 0xa220c6c18b031a 0x8bc2864897820e 0x13640c0802e845f 0xc1c22a87670736)) (q (w 0x1a40de827d113a 0x10c2459c2af01d2 0xef41e3838b0906 0x124c24787508907) (w 0x1a5c24686a2916f 0x11543b34697916e 0x7c43bc87ec916f 0x9e42938483009a)))) (q (q (q (w 0x4f445b80d7037e 0x115445982af01d2 0xbde18282f7060e 0x7c40e987790605) (w 0x120c031814306ea 0x35c0df82790a4e 0x115445982af01d2 0x22dc17b8305060e)) (q (w 0x35e28884e680c7 0x17c217bc5590a51 0x9dc1328943056e 0xade12682af01d2) (w 0x9944a181d30be1 0x74e07482af04ee 0xada1bac5110acd 0x1f7c03188b303a6))) (q (q (w 0xabc13e827704c6 0x10f2031c0e900c6 0x125c21c41d38fa2 0x13c441542b78212) (w 0x15a441b448389d2 0x1f4623c854c8ab3 0x25aa3e4c2610f91 0x5a40b5823d0442)) (q (w 0x10e2110c1870fde 0x235211ec0ff092a 0x148c21844958ad6 0x12ec1e684b88fdf) (w 0x160605d85809057 0x160a2c5c0bb0b15 0x2ec2c445838176 0x170e05d85c28b13)))))) (q (q (q (q (q (w 0x17022e2c0bb0b89 0x2ec10045c18176 0x36e05d80da8403 0x23623fac0bb0fe9) (w 0x2ec00248b38176 0x2ee05d8866800b 0x219e335844d0e99 0x22de22584550cbd)) (q (w 0xcbc39d48bd90ce 0x16242dd81ce8e77 0x16fe2df86029193 0x16242e146038d62) (w 0x232e3d182988d63 0x236626681d909c5 0xcbc39d874b0c6d 0x1c342ac870a865f))) (q (q (w 0x195c3d7864e8e77 0x1d2e18e8341068e 0x8e0fc802303e5 0x5c23d7c5210a8d) (w 0x139a112c2250446 0x2fc41948e190f2 0x80c1048316817f 0x21d615088749067)) (q (w 0x23f624584870bdd 0x152248ac34b0acd 0x229a2a4c4ef09ea 0x1442704925808e) (w 0xea44aa405189c6 0x250e27d87f49253 0x139a4a3c4730eb1 0x41440e494d873e)))) (q (q (q (w 0xa741cf8898929f 0x254426944e989d2 0x13cc277820709aa 0x13661cd84d8840f) (w 0x1d9244cc1070871 0x81e2af82ab040e 0xdb43ac88610e39 0x158424284bf063a)) (q (w 0x152416e84f10ab2 0x13d4277854708be 0x12fe15c86d486db 0x177c3078863128d) (w 0x117c2a482dd06ce 0xca427a84ef0a8e 0x81c38384bf0e3a 0x81e3be836d0f02))) (q (q (w 0x259a1b6c52b0ddd 0xad41b644bf9036 0x81e29786d5040e 0x13cc278806f0edd) (w 0x81c2bc836d8eb2 0xca4364855689df 0xdb227ac48d020a 0x1dba1b6c2070ae6)) (q (w 0x13c627984f11232 0x81c279c4510af5 0x81e278836d09de 0xdaa1b6c1b304e1) (w 0x46c3f344ef8c4e 0x100a278c41d04d2 0x118625c84bb08c2 0xd96177824906c9))))) (q (q (q (q (w 0xa22103c2070ef1 0x170a2a4c105006e 0x2502191c32d0646 0x5c2196c57708f2) (w 0x128424a455f8052 0xc1c2bb8384892b 0x189e0ef84e48af3 0x2592029c08900a5)) (q (w 0x81c1a546d5840e 0xc8419585c08697 0x1bbe1a088cc8643 0x200a039c07302bd) (w 0x41c14347078a22 0x5760ae8366820f 0x82a19dc2070675 0x81c1a1420b840e))) (q (q (w 0xf2610383c88687 0x211a175c20705d5 0x81c17e471d840e 0x1d66103883e85fb) (w 0xbe2181c2070605 0x81c2fd42f9840e 0x1d9610388068bf7 0x22e23b7c2071169)) (q (w 0x81c17f4779840e 0x1df610388be85ff 0x2a395c2070e55 0x81c402400b840e) (w 0x3e103800e8f03 0x23d2008c2070021 0x81c12b47e7840e 0x1af610386bc84af)))) (q (q (q (w 0x1fb2401c20712d9 0x81c47547ed840e 0x8861038220900b 0x2382403c2071229) (w 0x81c43c481b840e 0x18a60058628840f 0x141241fc3250b85 0x5c42a683e1044a)) (q (w 0x2c0088610908f 0x21e600885f48c23 0x231c0cd81930c71 0x4400786288c73) (w 0xd0c3f6837a8c53 0x2c00885ec916b 0x19cc29a84769173 0x9341d587ed0f02))) (q (q (w 0x1fb21d5c3070af2 0x11de1c2837f066e 0xbec3bc87ed0f25 0xd54105447788ee) (w 0x24c334818a8af3 0x3c43c40938226 0xb9c2e146698016 0xe8c21d467385be)) (q (w 0xdd61aa83748f27 0x256a3c9c10b0f25 0x93c0514879837e 0x5a40b8817d0e3a) (w 0x22c05148bf80ea 0x200608c8800918f 0x1ec470c1490415 0x23ae38e817102d6))))))))) (q (q (q (q (q (q (q (q (w 0x25cc28b83c30319 0x21d60df8874831b 0xd261a783490415 0x4a47ac2250a99) (w 0x4e0058011001e 0x88248ac21b0a9d 0x9a439b4221828e 0x8bc1928284928f)) (q (w 0x3c45c422f8a1a 0x184600786108a1b 0x82a45cc3370415 0x73a437c71d10de) (w 0x225c0838951845a 0x22d60a488b4912f 0x964042495582d6 0x25540b3837b07be))) (q (q (w 0xeaa1efc8b50686 0x215c3fe43ab8aee 0x43c1104857860e 0x22d612983428443) (w 0xc2c17d87ed0edd 0xcf619e88b88edf 0x22e608d81210c49 0x25564b082d711b1)) (q (w 0x25661a485850415 0xd2447ac71d11e9 0x1474292829d069e 0xb5c1a7893a92cb) (w 0x18b249dc7d309c6 0x13924b5c1210236 0xb5c27146b78d6e 0x1ed62b487b492db)))) (q (q (q (w 0xb5a4b7c92503f1 0xa6c3d187d3047e 0x1baa4bbc2990a4a 0x224a2a9c553126e) (w 0x44c31649378376 0x103c32e497d821e 0xb44450497f881a 0x41409948a18416)) (q (w 0x260e24f865c9303 0x23424c2c4a70cb9 0x140410548d180c2 0x26262888918930f) (w 0x262e26a83d90a0d 0x38e07182fd04f9 0x7ca311c5e10c45 0x202a4c6c1d5049e))) (q (q (w 0x98c3ef498f8ad2 0xbf43efc27704fa 0x189401885889323 0x234612a88d08c4b) (w 0x264e38c85710ee9 0x250a4cac5750a5d 0xd7c35b44f989f2 0x265e0a5865c9287)) (q (w 0x174125888b026d 0x266612383689117 0x19724cdc5150acd 0x82a24cc499093a) (w 0x12bc4c2449d84c6 0x267602c8134930b 0x229a4cfc50909cd 0x25cc2b349a18a1e))))) (q (q (q (q (w 0x76435b49738316 0xa6c2ad87a29347 0xdaa4d2c1d90e6e 0x269e25e87d58faa) (w 0xa22184c3090719 0xdbc35c49a98396 0xd342c2436f8fda 0x26ae2c183208b0b)) (q (w 0x13be02e824b09dd 0x5a24d6c34f0539 0x16e447e49af8296 0x267e1cf899e9363) (w 0x82a4d9c24b06d1 0x26ca4dac255049e 0xc8a4dbc40b0fae 0x9241b549b98b12))) (q (q (w 0xc7c19286b09377 0x20fe18f883e8d63 0x26f628883551149 0x26fe23c871d0fc9) (w 0x9c24e0c24d0f01 0x23543c240198032 0x1e124e1c485091a 0x271624284970dde)) (q (w 0x270e24789c30d3d 0x4ca25bc7c5096d 0x12bc30847c581fe 0xe7c3cb49c7894e) (w 0x272e38e854a9393 0x1dbc1c288b506fd 0x1e3421c476f833e 0x22d611987808f1b)))) (q (q (q (w 0xcea025c04b114d 0xfcc42d46b58d6a 0x241a2b0c5310ac2 0xffc45946a78d4e) (w 0x246048820a87ff 0x7e2026c04d09c9 0x144443d48b38fda 0x273628884e290f7)) (q (w 0x13924e7c2370b95 0xcec43d496d92da 0x153219dc7790616 0x27041c0487b8a0a) (w 0x82c10389cc9383 0x1ace359820a939b 0xafe15f87e30cdd 0x71a46ac98511a9))) (q (q (w 0xd342bc49d1800e 0x15e61a4818a869b 0x229236ac5110da9 0x14d44c349d38a2e) (w 0x14041a486b2930f 0x12042a346b38a9a 0xf5438849d589fe 0x152c4c3854e93af)) (q (w 0x15844e9454f8e3a 0x274e4eb8546930f 0x229a4d6c1dd1359 0x146427184e103be) (w 0x140448a889293af 0x27661238672922b 0x172a4edc9690b41 0x1f5c1b549dd8a22)))))) (q (q (q (q (q (w 0x386070888693bf 0x20022cfc0290b3d 0xaa443f48018552 0x221e17e88a090ff) (w 0x26921d5c2ad0755 0xa9423b48a18556 0x24e006809288ef 0x13e21b7c37906dd)) (q (w 0x444b437989d6 0xf7e0c983de8003 0x244a275c3130fed 0x10c426888df000e) (w 0x9dc290854d0a4e 0xc4c077827d08fe 0x13e635d86be89a3 0x24a35dc19111a1))) (q (q (w 0x35411040938786 0x8862bb876e81ab 0x22fa359c71d0d65 0x1c1c40146bf8322) (w 0x24dc105476f90b6 0x1ace359851d0a6a 0x1fde15e82ab0cad 0xa7244bc1d91275)) (q (w 0x126c4c148bf8a42 0x61c04a89968937 0x1f4427f849b0316 0x1acc0e8834f117e) (w 0xba43438479032a 0x1c41e8434f85ba 0xd24451895880e3 0x23541ee87dc87a3)))) (q (q (q (w 0x20742d043dd8a62 0x52e0a5818688f3 0x29e20580a71365 0x1ace25783551335) (w 0x1f46266850f1231 0x175a285c50b0c5d 0x4da317c36912d2 0x1f763cd85a50a92)) (q (w 0x1f7a451c5d70bb6 0xc742ab48d185fe 0x139c2928509053a 0x10e41cf80f309ca) (w 0x12343cc87b30fb2 0xbfc461820a91bf 0x244e28e854a9187 0x1e9a49dc2671399))) (q (q (w 0x1b9a4acc7c501fe 0x1e9c099498388a2 0xc8c28585c2932f 0x266e07c89968a17) (w 0x276416f82e70a15 0x1d9c228875285bf 0x26ce22886cc8a17 0x106c42949e18dae)) (q (w 0x1e843e384ba93c7 0x14323d0c4330db6 0x14323e3c46d08f6 0x245427f820b13c6) (w 0x1f442b487c70a8e 0x10143d0853113ba 0x1b0c4f0806f0a12 0x143636784cd0dae))))) (q (q (q (q (w 0x114437f82a70e29 0x1e8629e87bb0a5e 0x12ec3ddc78f0265 0x278624780ff0f8f) (w 0x1ef24a0c47f1281 0xa9c4ca433b8676 0x12d421984568f7b 0xe04128878093c7)) (q (w 0x14c437d87b084a3 0x279624789588df7 0x188241ac8350c99 0xda24f3c46d08f6) (w 0xc8c4ecc36713b2 0x1d4076817093d3 0x27b6046818a93d7 0xf9c05549ef893e))) (q (q (w 0xe124f8c08d0316 0x25da1c2c37f116a 0x22d60ec82ab1142 0x1f4a4e1c8231385) (w 0x7224f9c9a3009e 0x27d60f98023043e 0x177c1b489e50d25 0x8641a481330b52)) (q (w 0xa5418e89f5048a 0x147429284cd0a9a 0xaac45a80f313e6 0x1e124fbc1d90866) (w 0x22543c249f992ea 0xe7c28483dd086e 0x25644b088d90d3e 0xf764e188230ece)))) (q (q (q (w 0x1dac44ac48d07e9 0x3cc22f8543123e 0x15a445a89f70856 0x23be23688ee93ef) (w 0xd2414e893b0af9 0x76407980ff0d3e 0x258449b839f0f4a 0xf744fb8767099a)) (q (w 0x24e40fa47a58a1a 0x210c1f7892511aa 0x1a7c266896111b2 0x270c41189590ece) (w 0x9c40d981d90866 0x24ee119820a91ab 0x85429282950592 0xaac45a81f313e6))) (q (q (w 0x133426a49f783b2 0x15144fb876713f7 0xb7413881b311aa 0x1e9628684330f4a) (w 0x82c18b81910add 0xa7413387af0446 0xd9c04c831d0c8e 0xfec1ee82dd06d6)) (q (w 0x1a7c02a80f308be 0x4e409984b90976 0x270c411871f0f8a 0x21cc45a409983b2) (w 0x183c2ec809908ae 0x1e942e485c70b52 0x27d204cc50d0866 0x1a041b48945048a))))))) (q (q (q (q (q (q (w 0x239c2d482e90bbe 0x25c41a443dd8266 0x27dc1ee47a59172 0x1e94004875d0392) (w 0xa5418e888b0c8a 0x3cc28e8525099a 0x208c3f1897713e6 0x2643ad87150556)) (q (w 0x26628681d90866 0x3cc202848d0f8d 0xaac3f189770dea 0x76404c86f10dce) (w 0x3cc40c40998a1a 0x26ea3d2c40507bb 0x17842c489e905be 0x12ec481861300b6))) (q (q (w 0x1f1e24682df880a 0x200c236847b0c21 0x14f439d885b0a1e 0x1c02308c70d0a62) (w 0x271c23d854709fe 0x1c3429889bd0c22 0x3e408186910f8e 0x1c1436e800301fe)) (q (w 0x121442e473b8dee 0x1a42308c6110f8f 0x7544de80d71392 0x184c4ba870d0c22) (w 0x4cc2d085ab0f32 0x40c16f46118e76 0x12344cd87050006 0x1c3424689970e1a)))) (q (q (q (w 0x1bfc37b86110ad2 0x143404c87090dba 0xb7e2b988228133 0x138c3e989ad05ad) (w 0x7642a589130a42 0x210c24d88968ae7 0x9c40d9850b099a 0x1a7c24a80f3096a)) (q (w 0x26e224dc2df01fe 0xdac1b3805b0492 0x171c2d485d90272 0x103c38846118b92) (w 0x225c265851d099a 0x126a207c19d092a 0x3e439c87770c22 0x67424a87850206))) (q (q (w 0x3fc34f84ef0c8e 0x15cc16e849b85be 0x3cc378871f08e6 0xb7c07f869f092a) (w 0x1cee24289968c23 0xb742778647081e 0xb7c24a84730ae6 0x268c2668766881f)) (q (w 0x10cc20784958242 0x103e30882df0e3e 0x11cc3f2828f0f09 0x14c439d85628ae7) (w 0x1aa44738785063a 0x1ecc2ef857305ba 0x15ce3e285a10b52 0x18442b9840f0d3d))))) (q (q (q (q (w 0x268a207c2df0e3e 0x76400380ed12ca 0x1bc41a787668ae7 0x15bc4eb434f85be) (w 0xa744f784c50a4a 0x1aec030834907a2 0x7643fd85730c5a 0x13160ce856b08e6)) (q (w 0x1bc4079834f0935 0x1c9c3c5449b85be 0x268c076851d099a 0x1a1c090896b032a) (w 0xb7c37882e9069e 0x149444b434f88e6 0x265c18e8485053a 0x6742b581d911ce))) (q (q (w 0x15ce16f84ef0c8e 0x15bc28c88a709cd 0x153428284c70776 0x25c4033851d099a) (w 0x15cc090896b1346 0xd3c2778647033a 0x11cc0ec84330936 0x1d9a1a7c2df0ad6)) (q (w 0x10cc262883312aa 0xb742b584ef0c8e 0x125416f871f069e 0x25621a7c2df0866) (w 0x1e141a7869f092e 0xd3e16f840f0ad6 0x2641a784510e11 0x15d441140998a1a)))) (q (q (q (w 0x103e2198457069f 0x4c224ac4051031 0x3fc4e2805d0f4e 0x88435e869f0c8e) (w 0xd3e152834f081e 0x2641a788830e11 0x11ec00940998a1a 0x924191401388da)) (q (w 0x103e03386be869f 0x126e26681c103d9 0x13161c8838d0fa5 0xa441a481b90e49) (w 0xa46090811b098a 0x60c1ec81650861 0x1ebc3e982410bf6 0x26b429285270f46))) (q (q (w 0x65418a871d0692 0x1b520b2c47303b2 0x11cc2b589bf0df6 0xb8417685c28a0b) (w 0xd9c1a7836a85c3 0xb9417985c285db 0xbce3cc897485cb 0x1dba1a7c3d30739)) (q (w 0xf4e298856b0942 0x27a417681fd0ce5 0x10da176c58903fb 0x10de2ab850910a2) (w 0x22d433087a50cdd 0x1fdc41182df0fc6 0x143404c86570cd6 0x25a42d081328133)))))) (q (q (q (q (q (w 0x128606e858e85bf 0x1c7a286c9810131 0x1e6c47b857388a2 0x264082850d0b42) (w 0x163e08288128a1b 0x1e6447b89750e29 0x14344c085a10f36 0x1e12286c099020a)) (q (w 0x11cc228869f07a6 0xf4a2e1c7c507a7 0x170c2d0879b0d5e 0xdb40f943d38ae6) (w 0x146a1b6c24506c6 0x14241b6836b0e7e 0x101425d84850ace 0xb043ad87850a62))) (q (q (w 0x187c2d185c704fe 0x184c2d485df0b4e 0x72c4b3831d0b56 0x26042d0879b0512) (w 0x264082850d07a6 0x1d7c267894a86db 0xe8c1e783b6899f 0x16e420081cf097a)) (q (w 0x121c24585c10fea 0x9c4107836a879f 0xf3c21c420f85ce 0x17042dc81cf0a92) (w 0x73e082827f0006 0x73c3bf87c71295 0xc740828289041e 0x133c4b38325063e)))) (q (q (q (w 0xf3e4b3831d020a 0x17ac2ef861306da 0x16ac2e3879b0f32 0x168c2d085a70b52) (w 0x26428683d31302 0xc743e3856286db 0x16ac3cd861312ce 0x1c8c29881330b42)) (q (w 0xf4c1b687cb0e2a 0x264082853d0a1a 0x106020892c86db 0x7d21e9c48d0b1d) (w 0xbec13882070366 0x622267c2dd0616 0x1334421801102a6 0x10e43b38513090a))) (q (q (w 0x18403382430c5a 0x1de4267808b03de 0x884239825904a2 0x104a286c5771102) (w 0x210c26584e707d2 0x1d9c242839f099a 0x133c0f787a90876 0x143432389c106e6)) (q (w 0x72c34f87bf0442 0x259c14482b7063a 0x16842e3879b0f32 0xd8408289810b46) (w 0x15dc4408473096a 0x90c470818883df 0x1682110c3e907ce 0x1d6c1b9c98107a6))))) (q (q (q (q (w 0xc7416f41ef83de 0x1e1419d88ef0ac2 0xd8444181ef0f96 0x264082853d06da) (w 0xb7e19384be83df 0x216a1b6c1050f3d 0x15a41b6831d0f8e 0x16ac1e986130dea)) (q (w 0x114437381330b42 0x26408281ef0de2 0x168c2e383ce83df 0x177c2d385eb0f32) (w 0x23dc2d586130b52 0x41409985a10f36 0x7bc04c86d708a2 0x1b5a1b6c1ef0d8a))) (q (q (w 0xcea1e7c45103de 0x1e3c431441388e6 0x1b6c19d845f0266 0x7bc08286cd06e6) (w 0x1b041e7836d0132 0x15844f341ef83de 0x21b6c74b0676 0xdce2e085890b72)) (q (w 0x20d21e7c1ef0cd5 0x1f6a21dc2dd05d2 0x18cc41686630ca2 0x18dc2e987e90396) (w 0x114433086590e6a 0x132e04c81ef079e 0xf3c26588830ca5 0x279c40144cb83de)))) (q (q (q (w 0x156432783550a1e 0x14c4242848f1296 0xb2c49744cf8ad2 0x273421584250a96) (w 0x198c266889312b6 0x15a421d82710366 0x11fc4e5450d8a62 0x163e1d985c88ae7)) (q (w 0x19642c7850d057d 0x19bc267865504fe 0x26422886610996 0x198a04cc1ef079e) (w 0x11b423d86210fa2 0x132c33780990676 0x229a04cc1ef079e 0x20cc4aa41ef801e))) (q (q (w 0x25ac0b242bf8cf2 0x596384869f0936 0x25844d1804f112d 0xfbc0f743cf899a) (w 0x81c1cb84e509c6 0x147c29a85330862 0x23cc27441ef899a 0x1ecc42c851d0a42)) (q (w 0x7bc2a544cb8f32 0x11cc2668915057e 0x7bc0b2854a857f 0xafc23984cd122a) (w 0x30c2a880cd0ece 0x7ba0b2c4330132 0x106c22241ef88e6 0x8dc1af800f03ea)))))))) (q (q (q (q (q (q (q (w 0x23644aa89a307de 0x1bda222c4cd12c2 0x81c0b2844506ba 0x152c2a389d50602) (w 0x133448a82bf03de 0x154406184330ece 0x1d6c2398099019a 0xafe066867482cb)) (q (w 0xe5c00780110715 0xe3c218435d8736 0x3c00587e70022 0x5960b286d6888b) (w 0x592274c1d911bd 0x40c176416593c6 0x1d9a176c0c7019e 0x125c34f8195079e))) (q (q (w 0x1a1c2a88433090a 0x13041e7450d819a 0x154421981950ece 0xd121e7c0cd0d0e) (w 0x7f21a2c0590746 0x3fc1a2858912f2 0x1c7c28683cf0d3e 0x33c38487770e72)) (q (w 0x15442be8099018e 0x115a0b2c6d702ca 0x14040f743a3896a 0xcb40d2854b0e86) (w 0xcb60d2838483df 0x8943ca833d04a1 0x115a1c2c30d02e2 0x147c2188385034a)))) (q (q (q (w 0xc3423f89410a96 0x30c21987090d0e 0x6960b28099019a 0x5940d2857708ad) (w 0xd120b2c6f10866 0x77426541a58206 0x14cc20d845c870b 0x253449643cf88fe)) (q (w 0x2a403e865d0a26 0x24dc437824f0116 0x65423f8767099a 0x1a7c24283cf12fe) (w 0x18dc2e88855051e 0x191c34388f70ba6 0x1d6c19481051116 0x1d6c0ca88eb03aa))) (q (q (w 0x1a7c194888b0c8e 0x23dc2e98637051e 0x10e4343847f020a 0x41447b85d110aa) (w 0x23dc2e8885512ea 0x30c36b81050e3e 0x59404c86f1019a 0xc342bb81ee832b)) (q (w 0x1eac4fc41ef88fe 0x117624681050aa2 0x1e344648037026d 0xf4c2d0845d0666) (w 0x123413f8003020a 0xcce21981ef0eb6 0xcb618685770659 0x30c34383330dad))))) (q (q (q (q (w 0x33c0668165032a 0x5963788099018e 0x65633c84e90d01 0x1fbc14a80250521) (w 0x22e409086b70a4a 0x22d415581d90d32 0x1e8437f828f1046 0x25d43d984510866)) (q (w 0x22d4411428f8f32 0xece1d985de8667 0x1bdc37f82ed091a 0x3cc19980030e0a) (w 0x114444180c3051e 0x27cc266850a851f 0x117622886ff0666 0x181c22e848d10b9))) (q (q (w 0x59404c8433051e 0x4ae246812a851f 0x117c23f8681032a 0x2640668451051e) (w 0x26cc0b2419582ca 0xecc176428f832a 0x13b424686c70d8a 0xbb6179848d0f66)) (q (w 0x264176848d1079 0x14ba147c28f032a 0x1ef436142ed854e 0x6560ca8165051e) (w 0x19cc4f584a10c49 0x12fc0c8875705ba 0x19140c888eb0452 0x31c06780c31116)))) (q (q (q (w 0x1a0423f827f0006 0x215415b8699019a 0x1c5419488f70ba2 0x65436681051106) (w 0x594228809902ca 0xade1e9883c851f 0x24cc21c42f3891a 0x654179828e8767)) (q (w 0x3cc19986c0832b 0xa3e22886e7092a 0x41422884950dcd 0x6540b2828f0dba) (w 0x115c282878482cb 0x3340b284330d0e 0x1a020cac7090132 0x26fa147c68b0826))) (q (q (w 0x12fc18e88a50a22 0x11d42b582dd0e3e 0x594343875b0f0a 0xcb2209c099019a) (w 0x11fc3af81ef0586 0x9fc209828f1242 0x5940618433032a 0x15ca0cac099019a)) (q (w 0x15ca0f7c531137a 0x14c423f86fb0daa 0x6564f18194851f 0x12ec415803907fd) (w 0x1e5c11e86f9026e 0x1d0434b86a301fe 0x1c9201cc4330efe 0x17dc3f7802d004a)))))) (q (q (q (q (q (w 0xccc08d89f30242 0x11fc21986db0556 0xb606180cd0d16 0x1c9412a80090391) (w 0xccc0ec896103f2 0x17436d864b0556 0xb40ca412180aa 0x4da016c1650132)) (q (w 0x184c1cf85ab0242 0x10cc34b84bb0bf2 0xb420286a301fe 0x5940ca84510ebe) (w 0xc741108410805b 0x19cc05184bf00fa 0x8a4127856f03aa 0x644475808b0406))) (q (q (w 0x16402e85890c96 0x4863a0877f00aa 0xc7c192893f039d 0x177c30989670512) (w 0x16ac3cd87990bd6 0x4dc2d085a70b52 0x1d7c082877f0242 0x11fc22888830e46)) (q (w 0x65406380cf0db6 0x264066868b0186 0x4860b2802d0e1a 0x16a442a860f0071) (w 0x1c8c44086da8073 0xe42e886af0f86 0xb438681210d46 0x33c0b2853d0ebe)))) (q (q (q (w 0xb604c819508a2 0x15a4411828f057d 0x4860f786808073 0xc9430388c91039) (w 0x121425f83450976 0x1bec2a5877d05ba 0x15620e7c1050a62 0x19ea110c50f095e)) (q (w 0x1014009833b039e 0x31c06780cd0cf2 0x4840f789bd0006 0x88406684510ad2) (w 0x255c30940138072 0x101444184bb0cf6 0x19e4338848f0cea 0xb7c38a41218d02))) (q (q (w 0x12ca0e7c6990dfe 0x15ca147c3bb077e 0x14c42b489230a22 0x73c1478711057f) (w 0x152c16e83010e5e 0x4c090847f1242 0xb429885690072 0x264066843308a2)) (q (w 0x11ec3144013832a 0xe600986f0805b 0x129c31484ff0dd1 0x14f43dc86fb0efa) (w 0x11b401641218dea 0x15a411089bd0242 0x208c360402d8dea 0x1b7c16e87890dba))))) (q (q (q (q (w 0x15a4298833b0a96 0x1f4437441218bc2 0x484236847b0c52 0x1bd420284bb0c26) (w 0x594016868f091e 0x4c01c84510dce 0xa401280a4805b 0xe60c888ea8053)) (q (w 0x20ac25d859d11ad 0x596016866a8243 0x198420283dd0665 0x594337865308a2) (w 0x267c3ec4195805a 0x1ecc3f485570396 0xca4246879b0f32 0x123444186590fe6))) (q (q (w 0x114433084050cde 0xb40ca86530cae 0x15b41b6419582ca 0x15a44118652839f) (w 0x1c44147872e8443 0x7bc2b982bf0412 0x7be2b4853108fe 0x160c147c10b0871)) (q (w 0xc7c19282490b82 0x17843cc836706d6 0x32425d86130c0e 0x10ec0f7864d01a2) (w 0x199c0da843306c2 0x133c11086570a62 0x114433084050caa 0x5940ca85690132)))) (q (q (q (w 0x117c25b4099805a 0x26432c833b039e 0x114433084cf080a 0xb60168165032a) (w 0xb404cc4530eb5 0xaa4088894682cb 0x151c13388ac8223 0x65645f829d0a96)) (q (w 0x2920dac75d04bd 0x11540b241cf8112 0x6c0d74165805a 0x7be0668996835f) (w 0x1aba110c5270529 0x174323425f8f36 0xb0e20d8528857f 0xd5a058c0b102e9))) (q (q (w 0x13920bac203040a 0xebc1fc43019352 0x62405c8154865b 0x276c3e243458316) (w 0x119c25e436d864e 0x181c37c43af8802 0x97c30343dd84be 0xffe35a856087f3)) (q (w 0x20fa200c0e90861 0x104e1b583670492 0x211a21dc5bf08d5 0x98c12b445d88fe) (w 0xb84192899884af 0x104a235c5e50826 0x10d418042e185c2 0xebc2354301873e))))))) (q (q (q (q (q (q (w 0x12ce082893088eb 0x1ae225bc02d0cc9 0x21da19bc8b3066e 0x32c17044bf8836) (w 0x32c45744c18266 0x132e2db85bb0b02 0x133e17f884f1185 0x13a606588af0b11)) (q (w 0x9ce0fa827303f1 0x7d226cc1c509b1 0x91441044ed846e 0x142e22887668a0b) (w 0x2472286c4510cd5 0x115401643f987f2 0x137c1f785168a4f 0x147c45f84470476))) (q (q (w 0x14ba26fc5630aca 0x22aa2a3c2ab1142 0x188c28d455781e2 0x15be125836a8ab3) (w 0x1d321acc23f06b1 0x1b5a2b9c44908a2 0x11de2bb845108ee 0x257414f8385099d)) (q (w 0x1ab42d0877102ca 0x15dc26186ef0f0a 0x3fc0d4864708e6 0xd843df89c50cd6) (w 0x15cc23b8451096a 0x8c03681f882cb 0x5962298164853f 0x13821c2c46f097d)))) (q (q (q (w 0x4ca23bc50f074a 0x241225fc137002e 0x12fc2c544c38652 0x176c3cd85a50346) (w 0x16cc41844cf8bae 0x14019803702ee 0x168405884bf026e 0x414247825f06da)) (q (w 0x2c626684e08067 0x5de29a82fb05b5 0x816102820904b9 0x97e0e2889d03d9) (w 0x232a16dc2e9065d 0x80c0ee83c9047e 0xdb605a812885f7 0x13121e4c2ab0e49))) (q (q (w 0x7640fb887f00d2 0x1f7a2b9c1110552 0x261a181c2ad0606 0x13fc39345818ad2) (w 0x1aaa240c4810a9a 0x163e0c583f107ee 0x15962b2893d0afd 0x4d22cec8f90645)) (q (w 0x4941e84037806e 0x104c177883e826b 0x16fe225862c8b67 0x1394270823b0a31) (w 0x155636485548b87 0x186442088790bd9 0xef41e0838b078e 0x14f43ac85f08bdb))))) (q (q (q (q (w 0xe461c8838b077a 0xe442fa85270c31 0xf042df86050bda 0xe4631683c7077a) (w 0x1302161c5370585 0x22621dec5e10b56 0xb821e3c0011362 0x18440842e189d2)) (q (w 0x1bd40df876a8983 0x17b623284bc8b7f 0x18c22dfc5bf0db5 0xfac05145f1805a) (w 0x11543c243eb815a 0x112c2f887508beb 0x17e22f8c26f0eea 0x17c22fdc48b07fa))) (q (q (w 0x16fe2df87850bea 0x12fc43483311191 0x4da198c969129e 0x241a01ec059007a) (w 0x11bc005404d809a 0x2e40b345f188fa 0x63c06a40b9816a 0x5a418c817081ab)) (q (w 0xc66252835c82d3 0x2c626689170161 0x21c2cf83e109b5 0x253c432843c894b) (w 0x1baa21ec1050f32 0x1bcc22586e50a4e 0x17d647485d689b7 0x110c17d82d71195)))) (q (q (q (w 0x1ecc2a986e885f7 0x154e20284bb0c0e 0x184637885710a5d 0x1bc430882b90d81) (w 0x1866444806e8c23 0x1b942a9c48d0aa5 0x184437a86f10896 0x59a308c6f11306)) (q (w 0x1eec25e46218292 0x16c02c85828c47 0xffe2b683fe8c4b 0x73a314c4930975) (w 0x64409a463380be 0x9a408f8298826b 0x192e23789ae8c6f 0x2372090c8fb0241))) (q (q (w 0x8fc41b464f8736 0x194629885631006 0x146232bc4410acd 0x133449b4659847e) (w 0x1b6415e866c8ccf 0xb2410a893a8cdf 0x197c066867e8ce3 0x3ec4d5468b8dca)) (q (w 0xa4c2c6468f81ea 0xa72149c26104ee 0x16360ee85cb047e 0xfbc08fc11f114d) (w 0x3427284e3053a 0x98420e852905aa 0x37c14942d5899a 0x14a416c82cf05aa)))))) (q (q (q (q (q (w 0xa4e13084cd083a 0x88c167c0df04f5 0x77410581c309aa 0x7761498261099a) (w 0xa74294855d0cb1 0xfbc13080b5016e 0x13340ee84e309ca 0x1354111827a816f)) (q (w 0x47c2c6427b8386 0xfbc05b827b0416 0xa4c0ee84e509c6 0x2de13084cd001a) (w 0x47e26b81ed0715 0x13840ef838d038a 0x77605b84cd09c6 0x47e08f81c50721))) (q (q (w 0x70c13d842909ad 0xb5c2ae834b0a52 0x1394027858d053a 0x984266811f03be) (w 0x189a05bc1dd016e 0x11ec2a641c38752 0x143c161800e838b 0x77e295878283bb)) (q (w 0x140c13dc35d09a5 0xf841ed891e8527 0xb0e1338764853b 0xb5606c80e70c59) (w 0x81412e82350689 0x8d60668138840b 0x9761dd83bf0961 0xb6628e85391399)))) (q (q (q (w 0x160c06980370515 0xa2201bc59b0176 0x382069c28712a2 0x3c412f40e18342) (w 0x5de19c81768343 0xf4212fc4af0b1d 0x14c4240428b8322 0xd161d085fa8673)) (q (w 0x5a21d0c3cd0c05 0x25ea1e6c181044a 0xe4219ec33d054a 0x80c45443d18016) (w 0xf86295877287b7 0x1702143c2c5050d 0xe6401742c58c4a 0xc0626683008853))) (q (q (w 0x158a240c8a7120d 0x1e0a258c537094e 0x98414c44d388aa 0xc2e185873c89c3) (w 0x17b219bc1d9066d 0x122c24383b90806 0xb8c482440388c2 0x183c267840288c3)) (q (w 0xa0c2ef81cd099f 0x736082824706d2 0x91e08284cf0bbd 0x16ac08384bf006d) (w 0xbc420186130ba6 0xd941b385c10b8a 0x1b740e6810508c2 0x1b8426d86110dbe))))) (q (q (q (q (w 0x1f7412340378dda 0x1bb401b85d70bb6 0x1b7408284db0dc2 0x41e08288a2806f) (w 0x184c2d583b5026d 0xbbc038428390c6 0x16cc29f85970bca 0x18342f083bd0c56)) (q (w 0x101443186130c12 0x1ab4192831f06f2 0x1c609b8059097e 0x119423483c70009) (w 0x4dc25f805900e2 0x20b42d285cf0266 0x24ac1a286e10dda 0x114437384db020a))) (q (q (w 0x1792038c6110dbe 0x182c2d9886308ca 0x11a44d343698bb6 0x74c37c437985e2) (w 0xca41b341d3891e 0x1b744f98546876b 0x20e400243bd8dea 0xa0c1d8805908d2)) (q (w 0x1c409984bf026e 0x24ac1b4882d0b4a 0x9fc0828037068a 0x1b9c26d86e10dda) (w 0xde30886df08a2 0x154401b83bd0d81 0x1b9a01bc6e50caa 0xcca038c4510aa6)))) (q (q (q (w 0x1c437a428393e6 0x258201bc6e5006e 0xda038c5470886 0x133437440378896) (w 0xde3758455006e 0xcce10582d110a5 0x1bc21d8c3fd0975 0xf1c2c54037806e)) (q (w 0x78e02281e2877b 0x17021e3c1011339 0x68c312812f050e 0x10441f38092825f) (w 0x17c05580a307ae 0xc1c01b40938112 0xc1e2958036850f 0x9f21ebc5370ac5))) (q (q (w 0x24121fec89b126a 0x55c05544cf85ba 0x11bc1e24157881a 0x103642f8862878b) (w 0x252226dc4a91181 0x95e077830504ae 0x37607680dd0721 0x11602280430535)) (q (w 0xc1638581bf060d 0xda2a3c42f12b5 0xc142a3453b8a76 0x1bf42a381bf0a4e) (w 0x13344c5895a860b 0x14641fb85908a4f 0x1b0a2a3c203121e 0x1ecc2ea4553856a)))))))))) (q (q (q (w 0x1c3424684bb0c0e 0x1bc28485530fc6 0x112c37e802d080a 0x1bfa2a9c4cd08aa) (w 0x154e2a9858b88a2 0xf7c35b823b05f1 0x19e412c84c10a8e 0x23fc31f810d0d22)) (q (w 0x18d430788710c52 0xc142ea848d080a 0x22042b882b90e1a 0x1bc28485530e16) (w 0x1bf424d84cd0b16 0x154c2bd410d8896 0x436086858b096a 0x14ea1efc55906d5))) (w 0x53b8aa6 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1396277518533058579),(1,1491011),(2,19949194611137382822494212),(4,963857191877664901),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,76473081297118850762317849),(12,11363464594521126412293),(17,828759099802173573),(20,7674732831760427630725),(22,1139537711398584407),(25,1967609153070722035388248335024153),(27,1474612),(28,76472675441731484377055377),(30,153934245339143),(32,12617964789824101752839),(34,855785096552194183),(36,122607224676495),(37,117661570228367),(38,8523413684433464918167),(40,130857387704455),(41,59847953106111429574983815),(49,1008912431551160473),(55,1121527164602957921),(56,77078208519438739678093481),(57,47193029724323313617874886896212115460),(72,837764099362381959),(73,554650336239587668538478960775),(75,76472859994754359898669204),(76,16644251744),(83,436899745752399889),(88,1121527164602982526),(91,127008962437301),(92,6936696433976968110220),(93,14647012062339038109700),(94,100067639189659),(95,116010960257179),(96,968373436358566035),(101,14942159953224739758086),(105,1396277516385304582),(106,8191345248066774179987),(107,1148544911861473446),(109,212945636025492529259076435972),(110,10537312390),(112,8117414155484079988869),(113,6789217066326187810969),(117,1121523314164293758),(131,1445703312832929799),(134,636377956169749996378319560758),(136,1040432130579177619),(142,1117010915759415428),(143,1031448571629682822),(144,980554901272097694701622673437),(149,1855552871975321687),(151,421967748591700401673930221954524130746377),(154,67103315912816914783772817),(160,193520556802065),(165,67103463518288104782012566),(171,4564054720894298257203219592708231),(174,11806335077677747380245),(178,139103321989303),(180,5111711971772587458231506138464396),(186,864796144030818462),(187,9334921798841399500947),(192,16913375373),(198,39715351877986009869311789911239737490),(202,42540427859498684541034913448173207702),(208,125906430894213),(209,1396149973036507155),(210,51682885181447),(215,160531650748429),(216,4685909891719199383574),(218,9371810785588147372176),(225,1040455773166428295),(226,1139548160517578940),(230,20771337609743961784390301034488389657),(231,62870046294216368882516103),(233,3579082729298824781846),(238,77077839584555615481380999),(239,16913465397),(241,1035927981531652233),(245,62870046267194771252543621),(246,125909249327237),(247,3468379728163981434902),(254,14906410433264178700341),(256,1769972931565568044),(258,36890498918795727779632172291293675664),(259,1040433780048076967),(261,12483674284),(263,11807303351597028188180),(272,950363987329343654),(274,8744747577974843482260),(279,110628150043578850586665015),(282,1261037034668236808),(286,1540281106178498585),(291,53337808894542813848725265225680625670),(296,633901772789642017670159401105),(299,616552477245507292614983131281),(301,864788446912512165),(302,1144037465621446861),(303,77076954032733892203765910),(313,6973684508163130572936),(317,1062975421309206734),(321,9187519004480456024233),(323,139101174472756),(325,67102135271649454511538321),(326,29319661219447290957447199),(327,1540282755446136839),(328,69822513563232643100893320),(329,8449626719135353905325),(334,127008962617485),(335,55617081717386494491099270),(347,4685909895568966475801),(349,12416393280),(351,136349105725449),(353,860288146155643045),(354,262463237744553761984097697801),(359,846776247694688403),(360,140204578291884),(362,136349710721158),(363,139654017376430),(364,1148555909192319145),(365,4685909879623765975069),(367,3210026235790281138201),(368,435607954788752551008007783661828038606854),(370,14905446626656480772125),(373,9445602261634255151261),(374,140754200043703),(377,572010484828921881),(378,16711483478),(379,9482775003198496850098),(380,106115557081245),(381,76775312909674340047839398),(382,103915996954781),(383,139100905971886),(384,93700274447272362161791031),(385,869294245563146388),(386,616563963479774777880735817782),(387,1474685),(388,7342632904285098229892),(389,77380661434330680401526957),(391,67707446749699107198189704),(396,8449613206687204286623),(400,14610298723676822274079),(401,14905541226988472623148),(406,589328980125787105439928926342),(407,572010483352567839),(408,562203300329517594841486653976957289676806),(409,9408857406568660320428),(411,8523265057949247414408),(412,77078355976275195363303572),(413,1148557008704340161),(414,8523265057399156080809),(417,106115691282591),(418,53332153065494),(420,105015642783903),(421,140200551833772),(422,140200551743647),(423,125358352932996),(424,77380661335251488196714671),(428,9372022455321329352886),(429,1144019871287656606),(430,125908712800453),(431,127008760733831),(434,1441220604597878829),(436,69787005342381147886644387434130300983),(438,7895918115861831000198),(439,9482495749231985631398),(441,551308944146907815804070701346494366138372),(442,9408965504507206557855),(443,2398346971949840908296),(444,4612122911576070422557),(450,140202430685341),(451,4685968444013859700798),(452,140754200043701),(453,108311694327940),(454,109411205955716),(455,116008275722372),(456,9798992004),(458,178125984538628),(462,125358017388676),(464,307041169708493862060008423452),(465,136353804386401),(467,8191322758109539254407),(469,9335065917328211648672),(470,126457663250566),(471,193520556679197),(472,193520556818511),(473,38386973864500974041096214),(474,1441221704109490231),(476,15053020595190753755202),(478,556758783067284581119655028985568495190020),(480,113809252466820),(482,8080520668986331078804),(483,1261038133911388167),(484,9187518980837935972488),(486,623993416772076007855203000468),(487,1139532766213562525),(488,981897982155833478),(489,15237582615368918556697),(491,1153061707239350462),(493,1135012671898640540),(494,3579082729298489434143),(495,4058770128960685047856),(496,16913317941),(501,7637744768020833730696),(502,14966907031),(506,436900847076171798),(508,3579060207452061884447),(510,1031427681110368420),(511,1148557008570015937),(512,990907379897245849),(513,123323420671528301392224322),(518,436899745752399932),(519,5131994374424140835061297017135237),(521,14906410421716555104311),(522,15034097808),(523,1148557009912176828),(528,7932969247590541836447),(532,7563903741933061734533),(539,7748727289405614060789395989651518),(541,307041169708493860410606764060),(542,124830114288837714772418585),(543,3468379737512246435871),(546,8412706209390170570900),(558,76473782489586229948162196),(560,4611978786491987320854),(565,6490633543660572011995914073202717),(568,1139547059999326365),(570,58492522448082075042694697135748079645),(571,1148544913740849359),(572,154485075001366),(576,69823804974949733726748806),(577,77077544414117043620905126),(586,69825498636310),(588,1148554259522642124),(589,127008962322565),(590,99517816225964),(592,8117414157133750182035),(594,8449383495065305981060),(600,1153061707037786271),(601,10330568524685056909337),(603,1139509671972495384),(607,153933305790469),(608,8523224521153614848135),(609,571992890830938134),(610,8523220013704153186436),(613,89168609670513698986409990),(615,851216067862126614),(616,139100570427549),(617,16912687228),(620,1062975421308903557),(621,1148554259388358860),(622,9408965508355497320607),(623,77380661294731186580938902),(624,828762948898177174),(628,122414069709916001290829830),(629,1139511872942481555),(630,8818331890087829471368),(631,292766962805800977),(632,100615985537171),(633,1157564759124418752),(634,38387453493357689371549721),(636,140754468380829),(638,1639378441399271468),(642,6530440169055987089428),(643,138554371571884),(645,1868001),(646,15100739608),(651,131407076245678),(652,139654017433774),(659,1135034115059712164),(669,9187519006127575957558),(676,11437373169105750794247),(679,9445872502353861918877),(681,9335174024613210800182),(682,572008833883758614),(683,1031425481885761669),(687,66498188942734347585355909),(688,1153061709319626942),(690,77078171657473041341350078),(695,175926223011857),(697,1040432130579267737),(700,67102135271650004401569934),(704,9408979025202230313134),(705,1787965337157812228),(706,77077212197062438848536726),(707,14499618272979467206722),(708,1823994134176776196),(713,3547445),(714,1148548761762881695),(715,3318029),(716,3481873),(718,2576128492272046993798201755557932),(719,108313439338637),(722,3449113),(724,3514649),(725,3547417),(726,3318043),(727,3416349),(728,3547421),(730,3252517),(732,3252519),(734,3350823),(735,17047003262),(736,1783483730447679532),(737,1144041314113405126),(738,1842030525603495980),(739,3416373),(742,7268863929193220677766),(745,3547447),(752,3547457),(753,3252549),(754,14942340130748496445506),(755,950360688592978068),(756,3449161),(757,3481929),(759,14610298737421724516418),(760,121509860581509),(761,981897982156210240),(762,1445725305683058743),(763,1143994578694602878),(764,3579091736498750930966),(766,193529012559952),(767,16912810037),(770,981902380337037398),(775,3514721),(780,77380661416341023655182433),(783,3481969),(784,56826413324834500674486412),(785,3579082725447514112020),(786,1787965337627672585),(788,1585336894332993567),(789,3416445),(790,136349240836228),(791,3210026236889792905241),(792,139654889193525),(793,62870046294220767264604295),(795,968375087236694163),(796,725166955476254736),(798,154489907298366),(801,1031448573240713380),(805,8080394567646874599564),(807,1031445275376517253),(808,1153061709319749852),(811,9408965508355027689662),(812,139654017433791),(813,1121500773102297223),(814,136354073264332),(819,1139537714687090857),(820,1135026966690889852),(823,1135044007711178776),(824,12819341489),(825,14905446628856040955950),(827,138555176222816),(830,1116993323170717828),(837,7896017197252722999317),(839,2150098845719631791801134525636612),(842,1148555910400819431),(850,4685909891719199383577),(851,72241841135667322746634374),(854,153933305790481),(856,2150098845719631841347876782391300),(857,1148555357825917087),(858,1148557008569901247),(859,1040455773099180166),(881,69824827285535),(899,9408979015306290380975),(903,1441187619047645213),(910,139100905914525),(916,1148557009039925468),(917,9408668240540568223894),(918,140204713017569),(921,1139536614974202029),(923,8523224525002509721750),(942,1144019871287582878),(946,105015844151461),(956,139101174472878),(960,9445872497403912134830),(965,76473782579684604398510133),(968,828761849185280148),(969,188022327271431),(972,3383639),(973,3383607),(974,2287643984011888607240),(975,279253415144636436),(977,130857387319462),(982,125909249327213),(984,1153061709319864540),(985,3383679),(986,1148557009912299708),(987,1148557009912430812),(992,1157565308677881920),(996,846777347407683732),(997,141295700901952),(998,9408668240539762811030),(999,9408668240540568117398),(1000,1148554809681158351),(1001,1040455772025577641),(1002,194068164870192),(1003,176478126587984),(1005,127008962560166),(1007,6936804533563708219540),(1008,1720444882952658999),(1009,140204713124024),(1010,1148557008301686972),(1013,140204444229813),(1014,106115355779241),(1015,124809335308436),(1016,136349710721076),(1017,226505905651792),(1020,103366442524819),(1022,9445872513898734166197),(1023,77380661164109754017243289),(1024,855784545856987271),(1026,9335115471767049961629),(1027,9408965508355497320620),(1028,1071983718196240553),(1029,140754199945385),(1030,9335052421375286984858),(1031,140204712927420),(1033,227055460081686),(1034,194070111248406),(1035,436900846740570134),(1036,572010484829126678),(1037,8781690619463803961513),(1039,175933739245628),(1040,2398346971949840908308),(1041,140754199961769),(1042,5152286701149998147341654684778638),(1043,828762948898160788),(1044,1139531116677685405),(1047,136902083264576),(1049,864795044384989340),(1051,1153061709319880926),(1052,1540278906014343187),(1053,5829855722268025618455),(1055,14905446628856175190060),(1057,1139536614974398628),(1058,77682818994189793339285673),(1060,194072325898302),(1061,572010484359217183),(1062,828761849185206425),(1066,3514711),(1067,77380587498735597457416340),(1069,1153061709319749822),(1070,23623114846),(1072,3579091739246523301948),(1073,23623114844),(1075,16643702808),(1076,1540282755445891091),(1077,1153060608667295932),(1078,9408708773487305965734),(1079,626464157218722868461999202452),(1080,193520556818449),(1082,1031427681043259561),(1084,1040457421158785193),(1085,76473782489603825087250604),(1086,9335178527112722612397),(1088,140754200043689),(1089,139104932602025),(1090,1031448570488758405),(1091,9408654724793481027741),(1093,292768062317445137),(1094,92368640614409),(1095,3579082725447514095624),(1096,1121500773102297238),(1097,1139536614974136484),(1098,572010485164728342),(1100,1540282755446136851),(1101,1022420481855627428),(1102,1022418282630906004),(1103,2398355979149095649300),(1107,117661570228358),(1112,153935184863237),(1115,16710811672),(1117,1117023564639813798),(1118,704536),(1122,67102393472023290447011975),(1123,53199193144132843315757192),(1124,2435177404754204606468),(1125,8781690611767021191318),(1126,1148557008100139198),(1127,53199119357155448965939336),(1128,9334881263145949929620),(1129,1396185707164459033),(1133,77380587498732848476881044),(1134,120960709066900),(1137,120960708673605),(1138,122060220711062),(1142,227053312335894),(1143,139104865722574),(1144,136354073264205),(1146,626473225859479447308235677844),(1147,1396185707835744278),(1148,122408425186410819356295234),(1149,119688342092277903713206338),(1150,119687567288493311217205314),(1151,1585335794821480477),(1152,1130504673687797908),(1153,3579091732646768836616),(1154,292768064666525718),(1156,66498484090639526938181777),(1157,53198639737299335484866695),(1158,7895918079571503816727),(1159,139654017458350),(1160,1396151622303997977),(1162,9445872502354264948909),(1164,1148554810150936802),(1165,515044718053547161499015979150),(1166,1585320400987488287),(1167,129757876101316),(1168,140204712665245),(1169,1121527164602982497),(1170,117661570228361),(1171,9408965514402811355326),(1172,8523395679382683246727),(1173,563003285842878486),(1175,1126026915805282482),(1180,139654017433777),(1185,1040455773099180169),(1189,1148557009912316094),(1192,161632437460998),(1193,130307430326444),(1197,127008962543780),(1199,138554371571901),(1200,1040457421293019305),(1201,1914090322020401200),(1203,1396163717401862169),(1206,1144041314113142950),(1207,64685132304258521911074982),(1209,631424986385772032009985843350),(1214,1116980129031184516),(1216,1261055728110739476),(1218,1148554259388268703),(1219,9445881522747927412910),(1220,1148554809681133743),(1222,8523224520603859189905),(1223,1148557009911980201),(1224,6789217066326523355284),(1225,1157562008867946560),(1226,139104932602040),(1232,9408915964910768808070),(1234,77682892790150197620842646),(1241,16711483488),(1242,102266461036689),(1243,436900845264027665),(1245,175926223011885),(1255,1040457420286337199),(1256,810742502202318983),(1257,9445872513899271258321),(1258,9445872513899338244253),(1260,14906410421716555120693),(1262,1148544913941913775),(1263,3579091732649453518896),(1264,3579060207449779937300),(1266,436896994691325972),(1269,8117414157133615865989),(1270,67103020796430335752716433),(1272,512564606734553706001419346056),(1277,129757876101284)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2649691,get4 s2649691 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2649691 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x149e26a82230a4d 0x262429d81bf0fbe 0x13342968305021a 0xc1a086c44b0aa6) (w 0x154c385810d1016 0xa0c2ff410d8d86 0x112c26680b7006e 0x14ee4ee8332860b)) (q (w 0x2584141807105f5 0x1b2c26682ab03b2 0x112c05b8305005a 0x17ca038c10d08aa) (w 0x43616885370526 0x15ea0a5c4a70295 0x14ac33b4293805a 0x1f4c221828285a3))) (q (q (w 0x156c14a82838a4a 0x208c0ec82ab134a 0xa54141829a85f7 0x1d1a141c1d90556) (w 0x21ea182c57b005a 0x234413a842d0426 0x19c4228857b060a 0x208c0ec82ab06de)) (q (w 0x149428e86590776 0xa0c11f82d70fa6 0x84e225807105f6 0x1d7410e83710151) (w 0x72416487de8153 0x46c05a80a90416 0x7e4021806d098a 0x764109802303e6)))) (q (q (q (w 0x19641fb890f1046 0xb5c3e985250e6e 0x1c417d8283047e 0x9c0f540438556) (w 0xcdc0fc84c5036a 0x45409d813d0232 0x1cdc02185730222 0x243c1fb87d30a4a)) (q (w 0xbec11f865905ae 0x10e14181d90556 0x7e401380a50369 0x4ec09e8309066e) (w 0x7642b98111022a 0x197c345889e80db 0x446228857b005a 0xdbc1228283063a))) (q (q (w 0x13ca08cc1d91046 0x2e408c8713005a 0x7241e480a1013e 0x6d43ae80b50f92) (w 0xdbc07980090252 0xa0c33881d91046 0x59c0888716813f 0xc24010801f0f22)) (q (w 0x5fc0bd82910692 0xdbc338809f0236 0xc7441181d9048a 0xf941f8806d01e6) (w 0xa0c0278443114e 0x13ac279401f8556 0x15ea010c2ab1236 0x8426481ab09d6))))) (q (q (q (q (w 0x46c054833d0392 0x8c0f9829f071a 0x764155806d003e 0xf941dd82831046) (w 0x13c22188a707e2 0x85410d81f2803f 0x1d1c0e9869a8043 0xe74218845f05a2)) (q (w 0x1b645383bb073e 0x2600481b90ae5 0x2d43c8806d006d 0x1f8c1a98009071a) (w 0x148c079801f100e 0xfb402784430a3a 0x202427188cb0f46 0xaac0ec82830086))) (q (q (w 0x75406b400980e2 0x240388700803f 0x27ac25083908013 0x1b62b888808087) (w 0x1b3a04fc24b07bd 0x19b2004c00900e2 0xc2a038c52b005a 0xd7c2fb40a18682)) (q (w 0xb418387868153 0x2e613282ce816b 0x2a206bc26f0525 0x8541034025804a) (w 0x99401281f703f6 0x227413c827d04c6 0x16fc29680d7006e 0x202c05a402588aa)))) (q (q (q (w 0x1d4436d8455004a 0x96228842f0896 0x2a601288830c61 0xc0c0ea824d03e5) (w 0xae421780a9006e 0x9601285bf0db6 0x16fc012895b0ed5 0x264444e8988804b)) (q (w 0x257c1fe40a981de 0x133426a895b072e 0x1acc127896e816b 0x264416c81d5003e) (w 0x35e05480ef036e 0x5b2088c6950acd 0x109c0a485290596 0x11f410f83cd0416))) (q (q (w 0x9ec4ad8879053a 0x2624086835d0be6 0x941c284cd0fa2 0x35e15a80d68233) (w 0x8b401e88391191 0x259c1448301097e 0x174c2d58799087a 0x9fc00186130c0e)) (q (w 0x46201ec4cd020a 0x12f4234867b0c72 0x4c3908717007a 0x1014096800904de) (w 0x16426580d2807b 0x4cc08cc137018a 0x12f430985d30b56 0x35c390867b08d2)))))) (q (q (q (q (q (w 0x101401e8037131e 0x24082827f0006 0xf63208433004a 0x181c2d587990661) (w 0x41413f80030c26 0x1a4c24781a510ba 0x43201ec009007a 0x13343e885631312)) (q (w 0x244b38717063a 0xc426686b681af 0xa2406987170396 0x16f400481050866) (w 0x121406b87c10806 0x16ac3cd86130976 0xf435684070b42 0x24082827f0006))) (q (q (w 0x27a01ec71b004a 0x5a40c88649080a 0x13dc281818108fa 0x1f4413d85090cd2) (w 0xe143b484cd0162 0x1a2406182df0d42 0x24012803d0a56 0x4b41378013019a)) (q (w 0xa2401d809a813f 0x169c2c4879b0b32 0x222c356883f0b42 0x101413f800300ba) (w 0x64401880428077 0xc9c41f86a10b12 0x26e3bd827f0006 0x1dec04d803b0c91)))) (q (q (q (w 0x143c25781108077 0x19a423e803a8137 0xc9c35083850136 0x24082862f063a) (w 0xee096826f0026 0x11f432481911211 0xe1404d86690496 0x5c40bc816e8163)) (q (w 0x233a041c47d0106 0x92c3248191011a 0x2c41a680830cd2 0xe82058c245070a) (w 0x10fc48e823d07c6 0x2c435083dd091e 0x2154307813700aa 0xd8c4b385d10b52))) (q (q (w 0x27c16e82e70076 0x30c082827f0006 0x1a243bd80cf018e 0x24012803d0a56) (w 0x4b41378013019a 0x16dc02080d28077 0x9bc009877b0402 0xc941448799025a)) (q (w 0x16843cd8967063e 0x14ac00481050266 0x16a42e385df041e 0x41401d81330b46) (w 0x100a01dc03d0012 0x184c13f80030b8a 0xd9c18f83250b56 0x2d2020c5a90bbe))))) (q (q (q (q (w 0x2c63b1809f837e 0x4cc15a80090082 0x732020c009020a 0xc20185c5064a) (w 0x14944c440b584fe 0xad4077899104ee 0x34c34280b481a7 0x10416e82f105c6)) (q (w 0x4cc2d58613131e 0x2082020c009020a 0x41402082ef0492 0x11941de40418012) (w 0x183c29f80d78806 0x5c3cd87990c56 0x175c2ec85df020e 0x92427d836b06ee))) (q (q (w 0x9fc00181ff05de 0x2d200bc009020a 0x41c123860f063e 0x43613f80030bbe) (w 0xd9a088c31f08c1 0x9fc00181cd025e 0x174c2d58137021a 0x41408880b50c26)) (q (w 0xc941b9883e821b 0x4dc25f8549021a 0x2d430985d30b56 0x414088827f0006) (w 0xad400b80b1021b 0x5e0048037131e 0x2c623482f10819 0x26241ed852504ed)))) (q (q (q (w 0x102094c2b5131e 0x1a8200bc037002e 0x17e4242848f06ea 0x6dc00f82d9073e) (w 0x41405480ef1322 0x263c15a84050012 0x1f7c16e8412803f 0x30c02c81290196)) (q (w 0x17842d58133026e 0xad4004827f0006 0x169425f83bc8083 0x175c2ed81070f36) (w 0xebc231846b0772 0x104300861310c6 0x1dec1a2801f0d12 0xec01b898f002e))) (q (q (w 0x41413f8003007a 0x9403680250012 0x7e12589de802f 0x257a01dc1bf07f9) (w 0xec1cb84d50a8a 0x198c2668879037e 0x1c401b403b8a5e 0xee225865f0076)) (q (w 0x19ba01ec02d116d 0xdc15e803d0a56 0x115401d403d856a 0x9ac497403b807a) (w 0x13b4271403d8a6a 0x1d12020c2070416 0x1154329406d8896 0xe24016403b8076))))))) (q (q (q (q (q (q (w 0x65c31940718aea 0x144424e82f68197 0x4be321895a820f 0x2413f86a71231) (w 0x3a607480368277 0x9ea09ec40507f1 0x15a4328416789fe 0x22c1aa818882d3)) (q (w 0x5ee082890c82f3 0x104a0bfc00b071d 0xf4c09541818da6 0x1b2c08686d88257) (w 0x85c04341ab8da6 0xf42043c0ab014a 0x4600880a5801e 0x4ba0dac0fd026d))) (q (q (w 0x12a441b412f899a 0xad436641b78a1e 0x73622880370393 0x25b20e9c4cd1089) (w 0x37c44d839103b6 0x263446882ff01e2 0x227c06188d083ff 0x1fe2100c245049e)) (q (w 0x8042608391099e 0x222c32281ff037a 0x26cc4c780250652 0x41438a8037039a) (w 0xec228844b0e8a 0x1f6c3a941bd8012 0x7fe0df8752839b 0x11e409b805503f6)))) (q (q (q (w 0x41401b81cd0396 0xec004844b0e8a 0x34c34041cd88a2 0x2a2069c2dd05e2) (w 0x6f4405857b03fe 0x732054c03708a2 0x41c010821501d6 0x7fc44e85e71232)) (q (w 0x154405481290fbe 0x11440de880b0af6 0x14142604021806e 0x37c27783910c8a) (w 0x34c01080c301e2 0x1c5401b880b0af6 0x11442258745020a 0x6f433b80090076))) (q (q (w 0x11440e484510d9a 0x27c3a94021806e 0x1c401b82b10d9a 0x8601d812d0042) (w 0x2a601b82b1013d 0x86228802100d9 0x220c22580a90e8d 0x125400b406d85ea)) (q (w 0xec0368009020a 0x95c31d40a98042 0x23fc15886750d1a 0x1684303831d0d5a) (w 0x123437183d30aaa 0x1fac03880250db2 0x4b40368105006e 0x2401d80a90042))))) (q (q (q (q (w 0x12342b1802480db 0x8428f8439090a 0x1c6004803b020a 0x9fc00180d70979) (w 0x602054c7990f36 0x13ec28d40d38bca 0x10140d585090492 0x1b6435280250c32)) (q (w 0x168430e81330d8a 0x414219806d0042 0x4ca06bc0090076 0x221c2d5820d021a) (w 0xcc054868d0c26 0x16436286d30db2 0xdc13f800300b6 0x3ae202810502b2))) (q (q (w 0x10c41eb835d0d9d 0x218c25d845f090a 0x3ac09b85ab0c26 0x13e40778105080a) (w 0x1864288850f006e 0x2403683d3004a 0x13e406b879900e2 0x1c601b80210076)) (q (w 0xd9206bc06d0d89 0x9fc00180b506d2 0x184c2d485df0b4a 0x2a205ac6d30b56) (w 0x16417782490faa 0x4dc25f81ab0da6 0x10cc20280b50266 0x414088892b068a)))) (q (q (q (w 0xec00484d101ae 0xdc038852d0042 0x1c429684d10db2 0xbbc06940a9806e) (w 0xe1405281ab0796 0x1a3401280af0136 0xcc49586a5000a 0x1b1436986d900b2)) (q (w 0x16840998137097e 0xd1426880a90bae 0x9fc00180710a5a 0x4140ac806d006e) (w 0x8401d84330012 0x134429684f8800b 0x5c2a8857a80e3 0xec038806d1016))) (q (q (w 0x1c601b8021096a 0x1b44174005800a 0x29600282f48137 0x15ea054c0ef1321) (w 0x13ac1c840b58626 0x7e4492857b0752 0x144c288802309ca 0x3bc4c881d5046e)) (q (w 0x9dc28880b48047 0x8c29280ef1322 0x202c15a806d096a 0x2d601080a5006e) (w 0x1d1a069c0ef006d 0x206c189857b0cae 0x26443c882770412 0x1bc28e852501a6)))))) (q (q (q (q (q (w 0x1b401084b5016a 0xdc40582b5000a 0x8c4914005814a 0x1b401084b5099a) (w 0x29401b880b056a 0x1c404d4005800a 0x1c611f80a88047 0xd542d281b50d35)) (q (w 0xd9c2bd80550bb6 0x8cc16e831304e6 0x14944c8827703aa 0x1c4491806f01a6) (w 0x2415a880b0046 0x8425a80370076 0x8e002831d00da 0x8c01089230d9d))) (q (q (w 0xe14041801080df 0xcc34d4071869a 0x13d4012850f00e2 0x112c07786cb0e2e) (w 0x8c0ac80210006 0x2413f806d0076 0x1411f82fd0a12 0xa740b74033806e)) (q (w 0xb4c49781dd0846 0x4ec038835704c6 0x2413f844b01de 0x8fc17e802300da) (w 0x143c01984cd006e 0x1c603780050aba 0x22343ce810505e9 0x1340e581850322)))) (q (q (q (w 0x25b416983f707e6 0xd6c1ac865905ae 0x8fc01984cd00e2 0x8c002831d00de) (w 0x2413f806d0076 0x3e007817e800b 0x1b1413f800308e9 0x184c2d485df0da6)) (q (w 0x431281370b56 0x8413f80030f36 0x1b4004803b020a 0x62dc80050cea) (w 0x260409b80c50c49 0xc2f780010b42 0x2401d810504fe 0x600286750da6))) (q (q (w 0x8e243846307e9 0x174c2d581191301 0x8c00083af0c26 0xc0828675068a) (w 0xec002800904fe 0x622586cb0042 0x4ca019c2f30e25 0x4ac2eb85a102ba)) (q (w 0x1d1c194810507a6 0x134179867e809b 0xec004844b0066 0x94002806d0042) (w 0x8425a857b03a6 0xdc40582b500da 0xad404f40058002 0x112c3a34025806e))))) (q (q (q (q (w 0x15444c78017004a 0xdc01d8001000a 0x116400840018042 0x14c42b484170a96) (w 0x9bc0098746800b 0x8601d812d0002 0x1f6c0f389d103c1 0xfbc289852f004b)) (q (w 0x256c30285010a86 0x10ac236847b123e 0x1d14491800904fe 0x4137801308a2) (w 0xce010803b025a 0x9fc1f785130049 0x96000826f0012 0x1334003849b0901))) (q (q (w 0x13fc16581dc809b 0x14643db8651000a 0x1b626689150416 0x1be20d8533125d) (w 0x1bc13d84ff0c09 0x34036820904da 0x1340e381e70d6e 0x9fc2978915004a)) (q (w 0x413780130012 0x36266803b025a 0x24e42e1823b12dd 0x107401e40258a32) (w 0x1f6c10581db0782 0x70401283ef0a26 0x14b42b486cb0cce 0x1d1449184cd001a)))) (q (q (q (w 0x9bc009802108a2 0xcc01d812d0002 0xe2c0ed86ca801b 0x144c3ed820b007a) (w 0x11443a2892307de 0x4b4000826f0026 0x133444981ed0076 0x84006895b084a)) (q (w 0x9bc00986ca804b 0xf601d812d0002 0x82416580050a31 0x81c4a18040809b) (w 0x2f4406803d009a 0x1094012860500de 0x34097895b1126 0x11443a289230066))) (q (q (w 0x2413f8021099a 0x4b4000826f0026 0x42006c44b0076 0xcec010c46d08f6) (w 0xcd44248628804b 0x14ac00040338926 0x112c006874f0003 0xf4c24687f2807b)) (q (w 0xf401d8009002e 0x433b84050db2 0xad401b4001801a 0x3600086d08013) (w 0x5e076839911b9 0x111201dc4af13d9 0x237432783990c96 0xf60c885f100ea)))))))) (q (q (q (q (q (q (q (w 0xda020c48b0761 0x99401b404d9122 0x62433880a280db 0x1c6157803680df) (w 0xda041c0cd041d 0x9e401b409b84ea 0x2961518036813f 0xda054c27d006d)) (q (w 0x3c401b40b581be 0x35e1568036818b 0xda06fc2b3006d 0x98401b40eb8542) (w 0x3c6137831681df 0xda083c263006d 0x9bc160410d837e 0x46618980368223))) (q (q (w 0xda094c311006d 0x9bc05e412b9016 0x4be17f8036817b 0xda09dc89b006d) (w 0x30401b415d913a 0x5be46d80368183 0xda0bfc65b006d 0x213401b41818ffa)) (q (w 0x6264138036830b 0xda031c063006d 0x9bc41941ab89f2 0x6f643a8036836b) (w 0xda0dfc3ab006d 0x215c01b4097812e 0x38e0718036838f 0x4a0e4c733006d)))) (q (q (q (w 0x9bc0ca401384de 0x73613784b6832b 0xda0e9c4d9006d 0x9bc01641a18342) (w 0x7762008036805b 0xda0f0c7f9006d 0x47c01b40b7816e 0x79e2ab8036823f)) (q (w 0xda0ffc4e1006d 0x179c01b42019202 0x84e1fe8036840f 0x8d201bc0b9006d) (w 0x11f4008405d80ba 0x43a440b988de 0x14e40838528842f 0x8760ae84d68437))) (q (q (w 0x125c3ad87e50f09 0x143c2b2421f891e 0x23b418e822d8ee2 0x181c47784af06c2) (w 0x22543c28405097a 0x282119c75b08be 0xba448240a18ada 0x8f609688bc8477)) (q (w 0x3a11fc4550e99 0x20ea007c41d0836 0x1ad4466417b82f6 0x57c00d8270848f) (w 0x1b5a00dc5af0b8e 0x11f4484400d801a 0xc9c084823a82bf 0x107c0a7880c84af))))) (q (q (q (q (w 0x1d340098770829f 0x1434228844908a6 0xb43b8401388a6 0x1c40748096805b) (w 0x1b3a038c013034e 0x67c0df886b0a02 0x25e2bb8013050e 0x127c00884ff0d9d)) (q (w 0xd0c1c08251040a 0xa1c43581ab012e 0x15dc23981810a66 0x25e009819f037e) (w 0xafc098821f0c79 0x1d340bd866b0d3e 0xdf406185bf063a 0x6a422881c70136))) (q (q (w 0x1c40df80d70fda 0x14d42908287101e 0x15dc00984730302 0x4e224800d012e) (w 0x19aa038c4ff0021 0x1264328409788a6 0x11cc2b5872d09fe 0x1f8424680988137)) (q (w 0xca41b385d70f66 0x39434382e90f0a 0x26c28541318fe2 0x11d424384ba8137) (w 0x10142eb86070082 0x24e0cb809282f7 0x606122824b0c8e 0x8bc1ef821109f9)))) (q (q (q (w 0x118c2f286150c36 0x9c41d78041097a 0x17642ef85c70c1e 0x5ec3cd818106d6) (w 0x1ddc39c853d080a 0x36431682e90186 0x1fc412b869f01ce 0x1d6c2a880e50d0e)) (q (w 0x32020c1310136 0x26e1b3831d1002 0x21c03f825d0af1 0x17c0cb80890196) (w 0x21c425d864707f6 0x1e14197848d0d3e 0x19f434382e90866 0x200436b405f8eb6))) (q (q (w 0x101448e869f06a6 0x1fc42ef860f00be 0x1c2406c862d01ca 0x26c3ad80e70082) (w 0x1a1c17480d90c5a 0x10438487f101ca 0x32020c45301ce 0x25f4020847f081e)) (q (w 0xefc208802880bf 0x2fc0aa84310786 0x6c43c240298412 0x1c240798179010f) (w 0x22ea04dc197022a 0x1fbc05182370462 0x1e144c2839900f2 0x26c24283ed0766)))))) (q (q (q (q (q (w 0x43c07980410052 0x25f403281150e12 0x17c0cb84530eb6 0x1c2407982330116) (w 0x8ca014c453022a 0x3c218409b88a6 0x1e603b80790b3e 0x1e1418e84af0459)) (q (w 0x4fc10381b10476 0x167c01380790862 0x25f4079836100ee 0x1a1c3ad81150e12) (w 0x26d42ca8086804f 0x15f203bc36104b6 0x1b3c4e989b50b2a 0x147c03b802f0736))) (q (q (w 0x1ba03cc75b06c2 0x14d44a9854d059a 0xe6c36789b504aa 0xf9c1f480790862) (w 0x65c04681eb0146 0x124406406f80ca 0x2c20881eb02fa 0x2e0cb84310732)) (q (w 0x1dc0f284e50a2d 0x2542024c36104b6 0x1e6c3cc82890f26 0x714097823b02f6) (w 0xbc02480ad07aa 0xf2c2f285bb0732 0x1a1c01187770e72 0x205a011c75b068a)))) (q (q (q (w 0x148c0078023090a 0x1bc453800b0a3e 0xa404d8405004e 0x194229875b00be) (w 0x25f40798041032e 0x45438484330226 0x261c0da854a8017 0xcd43cf400f8a62)) (q (w 0x184316402381fa 0x914051800d00ce 0xa6076803c804f 0x2e08b800b0e99) (w 0x1392017c1bd0019 0x48201ec4e31342 0x4cc1d7805b0176 0x1062d4860f0272))) (q (q (w 0x1400889d501e1 0x252c25882030412 0x14c400085810ac2 0x4ac00640058ad2) (w 0xe4408d836c8093 0x27b2026c17f009a 0x7ec006405f832e 0x1be086800c80cb)) (q (w 0x1de316897d1189 0x1d52031c0630019 0x114c03140798002 0x21e22a875a80c7) (w 0x32046c1f70019 0x12a4008409b81d6 0x44c940a38946 0x2fe13581768177))))) (q (q (q (q (w 0x55a021c1910085 0x34400d408f811e 0x7e205801e8037 0x32065c2530019) (w 0x6e400640eb84aa 0x3c6126800c81db 0x3207ec2590019 0xae4006410d8556)) (q (w 0x44e152800c821f 0x3206bc0d70019 0x1ac0064117849e 0x1a6034800c80d7) (w 0x32033c0670019 0xaa4006406180c2 0x4860e8800c8237 0x32095c1d50019))) (q (q (w 0x764006413183b6 0x5560dd800c827f 0x320abc1c10019 0x75c006417783d2) (w 0x37e06f800c82f3 0x32004c0090019 0x7c4006417b83e6 0x5fe0fc800c82fb)) (q (w 0x135a006c1f50019 0x1154332418180de 0x1ac20d3c001033f 0xfe1448285007e) (w 0x5e1dd8471002d 0x6a609f811310d9 0xa6418e8525086d 0x4fc40980f30536)))) (q (q (q (w 0x20120d5c7b30f32 0x6d627f884302aa 0x6e6266815703d9 0xa6c14c82c302fd) (w 0x6ee090820a82ff 0x1cac1a582670536 0x9a40bc8390837b 0xe420dfc7cf0f9a)) (q (w 0x62c0a381490122 0x1bc0c44091830e 0x70605a83908293 0x1ec0e2c0611215) (w 0x13c4145839101d6 0x5fc04641c78322 0xa54338817a82ff 0x7561d688e483a3))) (q (q (w 0x8425180710f61 0x92038c3ff048e 0x3ac1134025836e 0x13520dbc15500f6) (w 0x27620aac50102aa 0x76634781d78b12 0x26c0bc812703fd 0xd4c09284de824f)) (q (w 0x68c0eb41db895a 0x42001c27f0006 0x5f20a5c25f0296 0xd3414280eb0396) (w 0x14040db417d863a 0x89c1ea84108347 0x6de03d80ad07d6 0xcca0ebc0870cc1))))))) (q (q (q (q (q (q (w 0xd4411085250142 0xd04089813f0352 0x144402841a98ada 0x184091805280a3) (w 0x5fa0f2c3a90262 0x1f6c01e8047009e 0x90a01ec13f099a 0x4ac1aa808b022e)) (q (w 0x13fc394404f8a22 0x7a609183a682ff 0x1064359871d0086 0xe42021c47f0a62) (w 0x762033c06100ce 0x1f40e241d981ea 0x7ae01480110722 0x2f440681670021))) (q (q (w 0x13342988021125e 0x962b68024817b 0x23720b3c0e70721 0x99c0dd41ed86ba) (w 0x6ee14b829b041a 0x1d403d834d0121 0x17842c9820e8123 0x11dc0a7801083e3)) (q (w 0x6d4105857d09b6 0x53e26681550a9e 0x1840e2876502f9 0x1f40ea89730b0a) (w 0x6440148011023a 0x244434f84ad0086 0x19ac1b087090222 0xe2014c531089a)))) (q (q (q (w 0x12b4027892901ba 0x110440640438832 0x3741c881ed029a 0x4ac27283a50752) (w 0x1dc40dc84cd029e 0xd8422f84190ece 0x177a027c44b096a 0x4ca030c3b50082)) (q (w 0x16ac0f8870f0d1e 0x1a7c309805b0bc2 0x121425684bb1206 0x44606687390eee) (w 0x13a42cb80b300e5 0x16c40f881fd0266 0x16402d85e10b56 0x13bc25d89030c26))) (q (q (w 0x1ce20282e9019a 0x44423b853b0179 0x2f626684050832 0x4741a4813f0329) (w 0xb6c030869f0e12 0x55405e87850afa 0x1dc43b381b9099a 0xd8421988bd019a)) (q (w 0xba439c8777096a 0x13e027845f0d0e 0xba4030c5f50769 0x77c225804e817b) (w 0x6ec191404f8896 0x12ac18c4111863a 0x53e21988bc829b 0x6da0bec3150345))))) (q (q (q (q (w 0x51c03383910056 0x64401c816d038a 0x1ec07583150406 0x55c442800c8057) (w 0x70c4b68391139e 0x1d6a03dc13f099a 0x112c02781478892 0x55e08b88c6809f)) (q (w 0x18da0b6c0330d3d 0x1dc403dc07b027e 0x68e2a881958226 0x6d606e864f0721) (w 0x12440f488f10875 0x1ce43bb84850912 0x7943b841bb8832 0x70e2028903057e))) (q (q (w 0x19c1a189f103d5 0x20a40c9817d01fa 0x23740a6892882fb 0x6ec48180c30ee2) (w 0xafc202841908be 0x12840da812302fa 0x14f422f81931052 0x1c240b6830d02b2)) (q (w 0x13c202871f0346 0x157c46e41238eb6 0x1d9a06ec0dd0722 0x741ca41238246) (w 0xb942f58271076e 0x82c09c82290b4e 0xe7c05780bf0c4a 0x24a422385e30722)))) (q (q (q (w 0x106424288f911f6 0x2fc105401d819a 0x27c418783910116 0xafc0cd80fd03ca) (w 0xd0c00e890300aa 0x6e4266811d02aa 0x1c7c02085c90ee2 0x101406687390eee)) (q (w 0x1de443e401d8eb6 0x148413381210416 0xcfc09284210536 0x7438440418226) (w 0x48c34384670082 0x117c027871f0eb6 0x8c0ca8708803b 0x13c38f801d0d3e))) (q (q (w 0x48c34380cd0aa2 0x76225866b0ece 0x1e143e580710ecd 0x112c027871f003a) (w 0x7622581df0a7a 0x24a4020c1b90721 0x59438440718832 0x1c7c0ef80138026)) (q (w 0x74227801d009e 0x74096814e803b 0x16ac15f8234803b 0x66c32381410c26) (w 0x33400e80230d3e 0x1e12027c66b0d0e 0x22c1874025804a 0xd0c05f89f10416)))))) (q (q (q (q (q (w 0x13340dc81550722 0x3cc0f2876701fa 0x4e4099864700aa 0x1a7c30985ab00ba) (w 0x33400e802310c6 0x19ac3438025009e 0x1d9a012c1df0eb6 0x44c0d4804f80f6)) (q (w 0x1dc40ef80250e12 0x30c0f68766804b 0x24a424284ab0386 0x64c41484a101ba) (w 0x184c2e988d30d3e 0x1064186801d10c6 0x1dc4490878508fe 0x13c3b8405d8eb6))) (q (q (w 0x248402e87090226 0x960ef80250cd6 0x191c15f8407111d 0x17842d582e0809f) (w 0x184c192810101ee 0x1014431840d0c46 0x1ddc00e82e9019a 0x276202ec66b0e72)) (q (w 0x3dc02d8589107e 0x188c0f88139078e 0x184c2d585e1080a 0x404001407b90c6) (w 0xfa001c32911ee 0x15bc1db828105ce 0x191c15f80a70d5a 0x16ac2e985e1080a)))) (q (q (q (w 0x218c30585e90c26 0x1c7c03d80c7019e 0xa201fc7770e72 0xa623f88290086) (w 0xa423f88e3007d 0xc3c280c304fe 0x174c06789110d3e 0x1ec43186130bc2)) (q (w 0x1ddc39c875b0e3e 0x17434381df003a 0x1d6c012871f0cd6 0xb1c05982c48007) (w 0xdac31181390456 0x3341b3808302c2 0x1c743c0402985d2 0x4d425581eb022e))) (q (q (w 0x64423f88290056 0x2bc07a869f03be 0x15440fe857d0b12 0x184c2f087390eee) (w 0x7438f875b10c6 0x71c00b857e807f 0x12b40c881db0296 0x76434f401786a6)) (q (w 0x16c01f8785002e 0x7c409c80f3006a 0xa4343804f0c46 0x17842d585930b62) (w 0x1c7c20288630c26 0x743bb87390eb6 0x1d9c0208770806b 0x4dc07d869f09e2))))) (q (q (q (q (w 0x191a018c03100b2 0x49406d80170d5a 0x1c2439c843302e6 0xc8433989ba802f) (w 0x1e1400b869f0656 0x16242c181fd13b2 0xd406780c70062 0x16c401486870e12)) (q (w 0x184c2f085ab0b26 0x1d6c38f840510c6 0xc00e87770e72 0x1672001c66b004a) (w 0x20c1b384b9075e 0x16ac2e385df0c26 0x5e17485a30b52 0x10cc11e84490005))) (q (q (w 0x761a1837e8007 0x55c38e86210415 0x3ac07681b6804b 0x1d40ab80250e3a) (w 0x64c065801c8053 0x112c001401d85d6 0xc600083e08007 0x19201ac2e90769)) (q (w 0x1e0a01fc17b03c6 0x14ac001874d005a 0x4e0098456805b 0xc3a688190f09) (w 0x1de41bf4041880a 0x1ffc0cc834701e2 0x1ad43b340438ada 0x1dc419d88ef0ac2)))) (q (q (q (w 0x1e0c38f80410ada 0x82c05f83908083 0x139c449812b0262 0x50a027c1b9099a) (w 0x13c273897d02ee 0x1a7a027c1990372 0x123424787850086 0x364098839080b3)) (q (w 0x13e0dc804f09ce 0x12e41283f10095 0xbac00e80f105f1 0x1062958040803b) (w 0x42438480a10379 0x1e0c07980430d3e 0xe0c07887788087 0x116c13d405b86fe))) (q (q (w 0x904289818b0306 0x17626687790a8a 0x24e41fb83f30315 0x13c02d805d06f6) (w 0x13340aa83430096 0xb540a1404b8332 0x1d9a027c06b0126 0x1dc4084869f0096)) (q (w 0x3cc3c1874d0086 0x12e001802d096a 0x12c38481ab0fe5 0x1e0c02c84050ee2) (w 0x1d3401680430f0a 0xaec020871f0006 0x212020c52b005a 0x1da021c4ff0a02))))))))) (q (q (q (q (q (q (q (w 0xd2025c0d501c2 0x3541c840358fae 0xc3c1f283e700a6 0xa408b812b0156) (w 0xe4045819700d6 0xd4343847f01ca 0x1dc434f80f30c8e 0x101409e81b1136e)) (q (w 0x1e14194848d005a 0x104001874d0f06 0x6aa014c52b096a 0x123425d86070236) (w 0x1e140168771080a 0xc3a680290e12 0xd606c81668053 0x8bc26687ad0a35))) (q (q (w 0x161c3b386170ee2 0x183c13883af0366 0x177c3cd85c70c3e 0xdac2eb85d90bba) (w 0x15443bb87390496 0x10438482e90052 0xc3a6848b090e 0x15c2c14039880e)) (q (w 0xebc0ad88fd013a 0x177c2cc860f0282 0xdac06480d10bba 0x1ddc39c824b0072) (w 0x10417480030e9a 0x3ac1a64039880e 0x65c04480930316 0x1dc40dc876680a7)))) (q (q (q (w 0x3ac03f80ac80af 0x82c32e835d069e 0x22c0a881530862 0x17c0c5818711de) (w 0x16620e806b032e 0xe4c0688019076d 0x117c47e84310b06 0x17a430784bd075e)) (q (w 0x17642ed85df0b8e 0x24141b3810b086a 0x2bc20e8059063a 0x14c01a80570c5a) (w 0xa43bb8739080a 0x12141748159096a 0xe4323802d0016 0xc3a680410e12))) (q (q (w 0x118c0b1401983be 0x16d413881af028a 0x16242e080d10036 0x16b4192831f0492) (w 0xd9c1b58899051e 0x164c2d887990826 0x184c30486070bc2 0x6417484050976)) (q (w 0x1c240b987770e72 0x66001874d0082 0x99c290818d09b9 0x4fc1a9829704d2) (w 0x45408d87cd0242 0x20407384288037 0x1a4076801b130a 0x45408d81bf037a))))) (q (q (q (q (w 0x66014802d0032 0x6e3b8803d0ecd 0x95c384811b0052 0x1d3402080190d3e) (w 0xea00cc02d0006 0xf2c323865d0016 0x104c1b585e50496 0xd60c787770e72)) (q (w 0x10ec1e5822d0cb9 0x1ce42ef860f097a 0x121420284b50eee 0xcb201cc48b090e) (w 0x1c0dc80950a2a 0x10c32e841510de 0x117419c804b044a 0xd416e878b02e2))) (q (q (w 0x63c25a83610072 0x11fc29e848b090e 0x4f434f8485079e 0xa4298874d0082) (w 0x64343800301ca 0xd5447a4007805a 0x14c40728007069a 0x1a7c0c7802908fe)) (q (w 0xc3a68041027a 0x77c01680190d0e 0x24401240078e12 0x11fc005802b01ca) (w 0x10a005c06b031e 0x5c422e8589002a 0xb74173878b107e 0x1ce4323801f136e)))) (q (q (q (w 0x4f434f818f0eee 0x1d3414788990082 0x394014853108fe 0xb400c86870006) (w 0x261403e8024802b 0x54035800b0056 0xa425a847f01ca 0x1c2409e869f031e)) (q (w 0x1a1c001874d0082 0x77c003802d0032 0x101425d86070f32 0x46c00d4007800e) (w 0xc0148007005a 0x1d6c229802c800f 0x43c4ca4007800e 0x5600087728017))) (q (q (w 0x19426a80cb0a0d 0x6e01880068033 0x2e00381ad0016 0x40d381050e05) (w 0x69c2598702803f 0x33401140258002 0x40d387030d3a 0x1c00086830eea)) (q (w 0x1c0a011c00b0336 0x1dd438c848d017a 0xc10b87550d06 0x8e01180070002) (w 0x33400089e50d39 0x66c00086650053 0xae0038003042e 0x5c43084e90221)))))) (q (q (q (q (q (w 0x1db4039810d08ce 0x3cc17480010e62 0x12340f7810301f2 0x438c80178cca) (w 0x4341802b0eea 0xc10b80230016 0x1c0008755000e 0x5e00080168017)) (q (w 0x2e00384550015 0x16a011c455000d 0x15d41538029067e 0x12cc38180170e32) (w 0x73425d86130b56 0x85c2468001080a 0x1a0c00580070006 0x43ba80070002))) (q (q (w 0x1e4003400b800e 0x2e011801b0016 0xc7430985fd124d 0x94066879f0b56) (w 0x101429881cd003e 0x1a7200bc0010e06 0x95c3b0831d000a 0x1c6406681050f3e)) (q (w 0x1c0c00b8001039a 0xc00382170002 0x7e2b482ec802f 0xd4c00785610041) (w 0x73406689e10d3a 0x15a400182170002 0x1c202801f000e 0x1a0a005c00b002e)))) (q (q (q (w 0x8c00580070002 0x114400d800700f2 0x2054314400b800e 0x74246869d01fe) (w 0x24842ba810f0eea 0x1dcc0d38719080a 0x2c10b80010eaa 0x1622007c003000e)) (q (w 0x1e640fe88691162 0x184c30385e10b56 0x101424681a50976 0x1a7416f8702802f) (w 0x1d843f18005021a 0x184c2f08367063a 0x5a416e84850976 0x101400b87750f6a))) (q (q (w 0x43b6873106c2 0x1d543b9847f033e 0x1c10b800b0002 0x1c228800f0006) (w 0x11443aa40038a56 0x1e4948390800b 0x2e1e2815f0021 0x1dc4284812b0f45)) (q (w 0x10142468329070e 0x216c2a284d4801f 0x4a4037834d130a 0x120c3b840118006) (w 0xa342fc81cb073e 0x4434f8109091e 0x41c202800f0f0a 0x264001812f0252))))) (q (q (q (q (w 0x57442184550e12 0x37c0c4809f0152 0x8fc00180e900de 0x3c22a871e801f) (w 0xc03184d3089a 0x7841af8390801f 0x6041ec895f0032 0x1bc26689fb0372)) (q (w 0x24ba008c00301ae 0x5e03680370a82 0x27ec26b814d00e2 0x5e00180168037) (w 0x76098835f0119 0x49c0a481e70381 0x7e00180ef0136 0x10641cd814d000d))) (q (q (w 0x862258782800f 0x6a011c44b0ee1 0x212c34f8023099a 0x1c2403784190652) (w 0x84202871f003e 0x18b200dc0030896 0x224c00b820b00a2 0x13344fd81b90436)) (q (w 0x106400d87850046 0xc225806f0042 0x18b400e8022802f 0xdc09d80a9018a) (w 0x8400b828701ae 0x51c001844b00de 0xadc38440178896 0xc2468771016e)))) (q (q (q (w 0x21bc033808e8037 0x12842e6816b0016 0xc0ce84730232 0x18b426381ce8017) (w 0x1bc01b816f00ce 0x76001819d08e6 0x129400e82dd0985 0x1c240dc806f0016)) (q (w 0x13340e48181016e 0x224013400b8006 0x2d444f84a50c5a 0x1bc00580c301a6) (w 0x67426681c90372 0x1c24194888b0c8e 0x1b8c34f8003016e 0x1dc405b8709020a))) (q (q (w 0x3c335801b0eb6 0xc3c180170e9a 0x5c00783a28017 0x126438387708037) (w 0x11cc407817f025e 0x2c3c2801b0eb6 0x4c001871f0f06 0x2e00b800f0f06)) (q (w 0x3c3324013802a 0x74200ac00b0002 0x524026812f0472 0x2403780ef005e) (w 0xadc381401b8006 0x6c3aa801d891a 0x400780090342 0x114400b8217002a))))))) (q (q (q (q (q (w 0x3e00180130016 0x15a400ac0030091 0x4009800f0eea 0x1234030400b8016) (w 0x37c05482dd0e3e 0x19ac001806f01d2 0x25c0eb400f90ce 0x18c335400f801e)) (q (w 0x149a007c003001e 0xc037800b0a7a 0xd7405c81dc8027 0x81c1c280e30d66) (w 0x5e00180e90402 0x191c4be8197009d 0x854111824b03a6 0x5c343831b06f2))) (q (q (w 0x1e1409e84050d3e 0x8fc04381070e3e 0x37c0c2815d0152 0x14f4037844d08a6) (w 0x18c074800f0016 0x27a007c66b0006 0x60200bc06d016a 0x3043b884cd000e)) (q (w 0xca434f80b10d0e 0x1d6c202800b0066 0x5d41eb401b8006 0xd740518507000e) (w 0x4c0c083d9006e 0x14f426689fb08ee 0x1dc4001806f0016 0xd842bf801b0f0a)))) (q (q (q (w 0x1e005827f0a7a 0x1c38f80110ee1 0x1d34224800b0a7a 0x460018016800f) (w 0x1024125850912c5 0x4dc32384e70b4e 0x3402a8067008e 0xdc10c811f0262)) (q (w 0x60427b83d90a0e 0x1dc426689fb0026 0x414037800b0a7a 0x1e0018007001e) (w 0x47c1ec835f0031 0x14f426689fb0302 0x1bc06b80110016 0x1c38f87710006))) (q (q (w 0x2343388044800f 0xc0bc809b02f6 0x1c2405b8770801b 0x112c003c003000e) (w 0xe5c4af84d4801f 0x2c29e821d02ba 0x91401f40138006 0x1d2200bc3db06f2)) (q (w 0x3e0038001001e 0x101406980170c99 0x2c29e81d70026 0x1bc10984550002) (w 0x1c1b084510012 0x177c40f40178006 0x4cc1ed85a9007e 0x41400980c301a6))))) (q (q (w 0x3c000800b0a7a 0x1bc109801705ba 0xc003800906c2 0x2600380010e06) (w 0x2ea005c1a7000d 0x1c0008015003a 0x14007800b0012 0xe42002c0070002)) (q (w 0x1bc0178011001a 0x1c05280ef03ce 0x1d9c001c0050006 0xc0008760800b) (w 0xa 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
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
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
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
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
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
  intro h16 h28 h36 h44 h52 h56 h58 h59 h64 h81 h106 h108 h123
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u116 := (R u52 Z2647 52)
  have u51 := (R u56 (R u52 (R u36 Z2653 36) 52) 56)
  have u50 := (R u56 (R u52 (R u36 Z2659 36) 52) 56)
  have u60 := (R u56 (R u52 (R u36 Z2664 36) 52) 56)
  have u20 := (R u56 (R u52 (R u36 Z2666 36) 52) 56)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2649691 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u21 (R Z1059 u5 5) 21),(R u36 Z2022 36),Z3724⟩,⟨Z292,Z1358,Z2375,Z3952⟩,⟨Z520,Z1536,Z2797,(R Z4057 u50 50)⟩,⟨Z768,Z1656,Z3319,Z4161⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1110 85),(R u121 Z2106 121),Z3830⟩,⟨Z396,Z1422,Z2418,Z3979⟩,⟨Z555,Z1556,(R u121 Z2941 121),Z4077⟩,⟨Z814,(R u36 Z1770 36),Z3432,Z814⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1171 85),(R u108 Z2201 108),Z3903⟩,⟨Z455,Z1443,(R u108 Z2467 108),(R Z4017 u20 20)⟩,⟨(R u108 Z606 108),Z1586,Z3193,Z4101⟩,⟨Z925,(R u101 Z1894 101),Z3521,Z925⟩⟩,⟨⟨Z173,(R u121 Z1265 121),Z2332,Z3931⟩,⟨Z496,Z1503,(R (R Z2641 u116 116) u123 123),Z4036⟩,⟨(R Z694 u16 16),Z1606,(R Z3259 u123 123),(R (R Z4141 u50 50) u51 51)⟩,⟨(R Z983 u81 81),(R u101 Z1941 101),Z3619,(R Z983 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1066 85),(R u56 (R u36 Z2030 36) 56),Z3759⟩,⟨Z331,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2385,Z3959⟩,⟨Z531,Z1540,Z2806,(R Z4062 u60 60)⟩,⟨Z774,(R u37 (R u1 Z1672 1) 37),Z3325,Z774⟩⟩,⟨⟨(R u65 Z68 65),Z1129,(R u106 Z2152 106),Z3868⟩,⟨Z403,Z1428,Z2425,Z3985⟩,⟨Z560,Z1560,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4085⟩,⟨Z823,Z1811,Z3437,Z823⟩⟩,⟨⟨(R u65 Z125 65),(R u56 Z1197 56),(R u108 (R u106 Z2250 106) 108),Z3916⟩,⟨Z465,(R u85 Z1475 85),(R u108 Z2480 108),(R Z4021 u20 20)⟩,⟨Z647,Z1591,(R Z3206 u122 122),(R Z4126 u51 51)⟩,⟨(R Z934 u81 81),(R u101 (R Z1904 u69 69) 101),Z3569,(R Z934 u81 81)⟩⟩,⟨⟨Z181,(R u121 Z1277 121),Z2345,Z3935⟩,⟨(R u106 Z501 106),Z1512,(R Z2646 u123 123),(R Z4042 u50 50)⟩,⟨Z719,(R (R (R Z1631 u16 16) u28 28) u64 64),Z3291,(R Z4146 u50 50)⟩,⟨Z1018,(R u101 Z1987 101),Z3654,Z1018⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u21 Z1083 21),(R (R Z2058 u100 100) u120 120),Z3763⟩,⟨Z343,Z1373,Z2390,Z3965⟩,⟨Z541,Z1544,Z2850,Z4066⟩,⟨Z805,(R u101 (R u65 Z1704 65) 101),Z3337,Z805⟩⟩,⟨⟨Z88,(R u85 Z1156 85),(R (R u106 Z2168 106) u122 122),Z3881⟩,⟨(R u1 Z411 1),Z1433,Z2429,Z3997⟩,⟨(R (R Z587 u16 16) u44 44),Z1570,(R u121 Z3132 121),(R Z4089 u51 51)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u36 Z1822 36),Z3458,(R u21 (R u1 Z842 1) 21)⟩⟩,⟨⟨(R u65 Z130 65),Z1216,(R u108 (R u106 Z2261 106) 108),Z3920⟩,⟨Z476,(R u85 Z1484 85),Z2586,(R (R Z4027 u20 20) u51 51)⟩,⟨Z656,Z1597,Z3211,Z4132⟩,⟨Z967,Z1931,Z3578,Z967⟩⟩,⟨⟨(R Z268 u5 5),(R (R Z1309 u25 25) u28 28),Z2365,Z3940⟩,⟨(R u106 Z505 106),Z1516,(R u101 (R u85 Z2742 85) 101),(R Z4047 u60 60)⟩,⟨Z723,Z1642,Z3297,(R (R Z4151 u51 51) u60 60)⟩,⟨Z1036,(R u101 Z1997 101),Z3666,Z1036⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1106 85),(R u121 (R u106 Z2093 106) 121),Z3823⟩,⟨Z372,(R Z1391 u123 123),Z2411,Z3972⟩,⟨Z546,Z1548,(R Z2856 u120 120),(R Z4072 u51 51)⟩,⟨Z809,(R u106 Z1756 106),Z3395,Z809⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1166 85),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3896⟩,⟨(R u65 Z443 65),Z1438,(R (R (R Z2458 u16 16) u44 44) u64 64),Z4006⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z1582,(R u121 Z3144 121),(R Z4097 u60 60)⟩,⟨Z921,(R u37 (R Z1888 u5 5) 37),Z3501,Z921⟩⟩,⟨⟨(R u36 Z150 36),Z1225,(R u101 Z2304 101),Z3925⟩,⟨(R u106 Z489 106),(R u85 Z1493 85),(R Z2592 u122 122),(R Z4032 u20 20)⟩,⟨Z671,Z1601,Z3239,Z4136⟩,⟨Z971,(R u101 Z1937 101),Z3615,Z971⟩⟩,⟨⟨Z286,(R Z1338 u122 122),Z2371,Z3945⟩,⟨Z516,Z1529,(R u56 Z2767 56),Z4051⟩,⟨Z753,Z1650,Z3309,(R Z4157 u60 60)⟩,⟨(R Z1040 u116 116),Z2009,Z3716,(R Z1040 u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u85 Z1060 85),(R u56 Z2025 56),Z3746⟩,⟨Z293,(R (R Z1362 u25 25) u28 28),Z2379,(R Z3954 u51 51)⟩,⟨Z521,Z1537,Z2798,(R Z4058 u51 51)⟩,⟨Z771,Z1657,Z3321,(R Z4165 u60 60)⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1111 85),(R u108 (R u106 Z2144 106) 108),Z3832⟩,⟨Z400,Z1424,Z2420,Z3980⟩,⟨Z556,Z1557,(R u121 Z2942 121),Z4078⟩,⟨Z817,(R u36 Z1774 36),Z3433,Z817⟩⟩,⟨⟨(R u65 Z116 65),Z1180,(R u108 Z2205 108),Z3908⟩,⟨Z459,Z1444,(R u108 Z2468 108),(R Z4018 u20 20)⟩,⟨Z612,Z1587,Z3198,Z4102⟩,⟨Z927,(R u101 Z1895 101),Z3524,Z927⟩⟩,⟨⟨Z175,(R u121 Z1268 121),Z2333,(R Z3932 u50 50)⟩,⟨Z497,Z1504,(R (R Z2642 u116 116) u123 123),Z4037⟩,⟨(R Z697 u16 16),Z1608,(R Z3260 u123 123),(R Z4142 u50 50)⟩,⟨(R Z988 u81 81),(R u37 Z1959 37),Z3620,(R Z988 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u56 Z2031 56),Z3760⟩,⟨Z334,(R (R Z1366 u28 28) u59 59),Z2387,Z3960⟩,⟨Z532,Z1541,(R u56 Z2815 56),Z4063⟩,⟨Z775,(R u101 (R u65 Z1692 65) 101),Z3327,Z775⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1131 21),(R u108 (R u106 Z2154 106) 108),Z3874⟩,⟨Z404,Z1429,Z2426,Z3987⟩,⟨Z562,Z1561,(R u58 (R u57 Z2953 57) 58),Z4086⟩,⟨Z826,(R Z1813 u100 100),Z3439,Z826⟩⟩,⟨⟨(R u65 Z127 65),(R u56 Z1202 56),(R u108 (R u106 Z2252 106) 108),Z3917⟩,⟨Z470,(R u85 Z1478 85),Z2485,(R Z4024 u20 20)⟩,⟨Z648,Z1592,(R Z3207 u122 122),Z4128⟩,⟨Z936,Z1905,Z3570,Z936⟩⟩,⟨⟨Z184,(R u121 Z1280 121),(R Z2354 u42 42),(R Z3937 u60 60)⟩,⟨Z502,Z1513,(R u37 (R u21 Z2710 21) 37),(R Z4043 u51 51)⟩,⟨Z720,(R (R (R Z1632 u16 16) u28 28) u64 64),Z3293,(R Z4147 u50 50)⟩,⟨Z1020,(R u101 Z1988 101),Z3656,Z1020⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u85 Z1103 85),(R (R Z2060 u100 100) u120 120),Z3764⟩,⟨Z344,Z1375,Z2392,Z3966⟩,⟨Z543,Z1545,Z2851,Z4069⟩,⟨Z806,Z1712,Z3339,Z806⟩⟩,⟨⟨(R u1 Z89 1),(R u85 Z1157 85),Z2170,Z3883⟩,⟨(R u1 Z417 1),Z1434,Z2430,Z3999⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z1571,(R u121 Z3137 121),(R Z4090 u51 51)⟩,⟨Z883,(R u52 (R u36 Z1828 36) 52),Z3465,Z883⟩⟩,⟨⟨Z139,Z1219,(R u108 (R u106 Z2262 106) 108),(R Z3922 u20 20)⟩,⟨(R Z484 u42 42),(R u85 Z1487 85),(R (R Z2588 u116 116) u122 122),(R Z4028 u20 20)⟩,⟨Z657,Z1598,(R (R (R Z3232 u59 59) u61 61) u64 64),(R Z4133 u50 50)⟩,⟨Z968,(R u101 Z1932 101),Z3579,Z968⟩⟩,⟨⟨(R Z270 u5 5),Z1325,(R u106 Z2367 106),Z3941⟩,⟨Z512,Z1517,(R u101 (R u85 Z2745 85) 101),Z4048⟩,⟨Z724,Z1643,Z3302,(R Z4152 u51 51)⟩,⟨(R Z1037 u116 116),(R u101 Z1998 101),Z3668,(R Z1037 u116 116)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u85 Z1107 85),(R u121 (R u106 Z2096 106) 121),Z3824⟩,⟨(R Z378 u16 16),(R Z1392 u123 123),Z2412,(R Z3973 u50 50)⟩,⟨Z550,Z1550,(R (R u56 Z2883 56) u64 64),Z4073⟩,⟨Z811,(R u106 Z1758 106),Z3415,Z811⟩⟩,⟨⟨(R u1 Z100 1),(R u85 Z1168 85),(R (R (R Z2194 u41 41) u44 44) u59 59),(R Z3900 u20 20)⟩,⟨(R u65 Z447 65),Z1439,(R (R (R Z2460 u16 16) u44 44) u64 64),(R Z4011 u60 60)⟩,⟨(R u108 Z598 108),Z1583,Z3155,(R Z4098 u60 60)⟩,⟨Z922,(R u101 Z1889 101),Z3505,Z922⟩⟩,⟨⟨(R u36 Z156 36),(R Z1230 u120 120),(R u101 Z2317 101),Z3926⟩,⟨Z491,Z1496,(R (R Z2593 u116 116) u122 122),(R Z4033 u20 20)⟩,⟨Z689,Z1602,Z3246,(R Z4138 u60 60)⟩,⟨Z972,(R u101 Z1938 101),Z3616,Z972⟩⟩,⟨⟨Z287,(R Z1339 u122 122),(R u106 Z2372 106),Z3946⟩,⟨Z517,Z1530,(R u56 Z2768 56),Z4052⟩,⟨Z756,Z1653,(R Z3314 u120 120),Z4158⟩,⟨(R Z1041 u116 116),Z2011,Z3719,(R Z1041 u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1062 85),(R u56 (R u36 Z2028 36) 56),Z3756⟩,⟨(R Z296 u69 69),(R (R (R Z1363 u25 25) u28 28) u59 59),Z2382,Z3955⟩,⟨Z522,Z1538,(R Z2802 u120 120),Z4059⟩,⟨Z772,Z1658,Z3322,(R Z4166 u60 60)⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1112 85),(R u108 (R u106 Z2145 106) 108),Z3854⟩,⟨Z401,Z1425,Z2421,(R Z3981 u20 20)⟩,⟨Z557,Z1558,(R u121 Z2943 121),Z4083⟩,⟨Z819,Z1808,Z3434,Z819⟩⟩,⟨⟨(R u65 Z117 65),Z1182,Z2214,Z3909⟩,⟨Z460,(R u21 Z1449 21),Z2469,(R Z4019 u20 20)⟩,⟨(R Z644 u5 5),Z1588,Z3199,Z4124⟩,⟨Z929,(R u101 Z1896 101),Z3525,Z929⟩⟩,⟨⟨Z178,(R u121 Z1271 121),Z2343,(R Z3933 u51 51)⟩,⟨(R u106 Z498 106),Z1506,(R (R Z2644 u116 116) u123 123),Z4040⟩,⟨Z703,(R (R Z1628 u28 28) u64 64),(R Z3262 u123 123),(R Z4143 u50 50)⟩,⟨Z1016,(R u101 Z1985 101),Z3635,Z1016⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1076,Z2046,Z3761⟩,⟨Z335,(R (R Z1367 u25 25) u59 59),Z2388,(R Z3963 u20 20)⟩,⟨Z538,Z1542,(R Z2832 u51 51),Z4064⟩,⟨Z776,(R u101 (R u65 Z1698 65) 101),Z3328,Z776⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1140 21),(R u108 (R u106 Z2156 106) 108),Z3875⟩,⟨Z405,Z1431,Z2427,Z3989⟩,⟨Z565,Z1562,(R u108 Z3097 108),(R Z4087 u50 50)⟩,⟨Z829,(R Z1814 u100 100),Z3447,Z829⟩⟩,⟨⟨(R u65 Z128 65),Z1213,(R u108 (R u106 Z2253 106) 108),Z3918⟩,⟨Z471,(R u85 Z1481 85),(R u121 Z2516 121),(R Z4025 u20 20)⟩,⟨Z651,Z1595,(R Z3209 u122 122),(R Z4130 u60 60)⟩,⟨Z953,(R u37 Z1907 37),Z3572,Z953⟩⟩,⟨⟨(R Z189 u100 100),(R Z1282 u81 81),(R u106 Z2361 106),Z3938⟩,⟨(R u106 Z503 106),Z1514,(R u37 (R u21 Z2716 21) 37),Z4044⟩,⟨Z721,Z1633,Z3294,(R Z4148 u51 51)⟩,⟨Z1023,(R u101 Z1995 101),Z3663,Z1023⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1104 85),(R (R Z2062 u100 100) u120 120),Z3816⟩,⟨Z346,(R Z1389 u123 123),Z2395,Z3967⟩,⟨Z544,Z1546,Z2852,Z4070⟩,⟨Z807,(R (R Z1737 u42 42) u50 50),Z3341,Z807⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1158 85),Z2188,Z3885⟩,⟨(R u65 Z434 65),Z1435,Z2435,(R Z4001 u50 50)⟩,⟨(R (R Z589 u28 28) u44 44),Z1572,(R u121 Z3138 121),Z4091⟩,⟨(R (R Z906 u20 20) u50 50),(R u52 (R u36 Z1834 36) 52),Z3491,(R (R Z906 u20 20) u50 50)⟩⟩,⟨⟨Z141,Z1220,(R u108 (R u106 Z2265 106) 108),Z3923⟩,⟨Z486,(R u85 Z1488 85),(R (R Z2589 u116 116) u122 122),(R Z4029 u20 20)⟩,⟨(R Z669 u69 69),Z1599,(R (R (R Z3234 u59 59) u61 61) u64 64),(R Z4134 u51 51)⟩,⟨Z969,(R u101 Z1934 101),Z3613,Z969⟩⟩,⟨⟨Z284,(R Z1336 u122 122),(R u106 Z2368 106),(R Z3943 u20 20)⟩,⟨Z513,Z1519,(R u101 (R u85 Z2746 85) 101),Z4049⟩,⟨(R Z747 u16 16),Z1646,Z3303,(R Z4153 u51 51)⟩,⟨(R Z1038 u116 116),(R u101 Z1999 101),Z3670,(R Z1038 u116 116)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u85 Z1108 85),(R u121 (R u106 Z2100 106) 121),Z3826⟩,⟨(R Z379 u16 16),(R Z1393 u123 123),Z2416,(R Z3974 u51 51)⟩,⟨Z551,Z1553,(R u121 Z2939 121),Z4074⟩,⟨Z812,(R Z1761 u100 100),Z3417,Z812⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1169 85),(R (R Z2195 u44 44) u59 59),Z3901⟩,⟨(R u65 Z449 65),Z1440,(R (R (R Z2461 u16 16) u44 44) u64 64),Z4013⟩,⟨(R u108 Z600 108),Z1584,Z3158,Z4099⟩,⟨Z923,(R u101 Z1890 101),Z3506,Z923⟩⟩,⟨⟨(R u36 Z159 36),(R Z1231 u120 120),Z2325,Z3927⟩,⟨(R u106 Z492 106),Z1500,Z2636,Z4034⟩,⟨Z690,Z1603,Z3252,Z4139⟩,⟨Z980,(R u101 Z1939 101),Z3617,Z980⟩⟩,⟨⟨Z288,(R Z1340 u122 122),(R u106 Z2373 106),Z3948⟩,⟨Z518,Z1532,(R Z2778 u50 50),Z4055⟩,⟨Z761,Z1654,(R Z3315 u120 120),Z4159⟩,⟨(R u21 Z1044 21),(R u36 Z2016 36),Z3721,(R u21 Z1044 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1064 85),(R u36 Z2029 36),Z3758⟩,⟨(R Z298 u69 69),(R (R (R Z1364 u25 25) u28 28) u59 59),Z2383,(R Z3958 u60 60)⟩,⟨Z528,Z1539,(R Z2803 u120 120),Z4060⟩,⟨Z773,(R u37 (R u1 Z1666 1) 37),Z3323,Z4167⟩⟩,⟨⟨(R u65 Z67 65),Z1128,(R u108 (R u106 Z2147 106) 108),Z3861⟩,⟨Z402,Z1427,Z2424,Z3983⟩,⟨Z558,Z1559,(R u121 Z2944 121),Z4084⟩,⟨Z822,Z1809,Z3436,Z822⟩⟩,⟨⟨(R u65 Z118 65),(R u56 Z1191 56),(R Z2222 u123 123),(R Z3915 u60 60)⟩,⟨Z462,(R u21 Z1461 21),(R u108 Z2478 108),(R Z4020 u20 20)⟩,⟨Z645,Z1589,(R Z3205 u122 122),(R Z4125 u50 50)⟩,⟨(R Z930 u81 81),(R u101 Z1898 101),Z3564,(R Z930 u81 81)⟩⟩,⟨⟨Z179,(R u121 Z1274 121),Z2344,Z3934⟩,⟨(R u106 Z500 106),Z1511,(R (R Z2645 u116 116) u123 123),Z4041⟩,⟨Z718,(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z3263 u123 123),(R (R Z4145 u50 50) u60 60)⟩,⟨Z1017,(R u101 Z1986 101),Z3652,Z1017⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 Z1077 21),Z2052,Z3762⟩,⟨Z336,Z1372,Z2389,Z3964⟩,⟨Z539,Z1543,Z2849,Z4065⟩,⟨Z804,(R u101 (R u65 Z1703 65) 101),Z3333,Z804⟩⟩,⟨⟨Z87,(R u21 Z1142 21),(R u108 (R u106 Z2158 106) 108),Z3880⟩,⟨Z406,Z1432,Z2428,Z3990⟩,⟨Z567,Z1563,(R (R (R Z3100 u116 116) u122 122) u123 123),(R Z4088 u50 50)⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1815 u100 100),Z3452,(R u21 (R u1 Z836 1) 21)⟩⟩,⟨⟨(R u65 Z129 65),Z1214,(R u108 Z2255 108),Z3919⟩,⟨Z473,(R u85 Z1482 85),(R Z2537 u81 81),(R (R Z4026 u20 20) u50 50)⟩,⟨Z654,Z1596,(R Z3210 u122 122),Z4131⟩,⟨(R (R Z959 u20 20) u51 51),(R u37 Z1910 37),Z3575,(R (R Z959 u20 20) u51 51)⟩⟩,⟨⟨(R Z191 u100 100),Z1288,(R u106 Z2362 106),Z3939⟩,⟨(R u106 Z504 106),Z1515,(R u101 (R u85 Z2736 85) 101),Z4045⟩,⟨Z722,Z1641,Z3296,(R Z4149 u51 51)⟩,⟨Z1029,(R u101 Z1996 101),Z3665,Z1029⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1105 85),(R (R Z2063 u100 100) u120 120),Z3820⟩,⟨(R Z352 u69 69),(R Z1390 u123 123),Z2401,Z3971⟩,⟨Z545,Z1547,(R Z2855 u120 120),(R Z4071 u50 50)⟩,⟨Z808,(R u106 Z1755 106),Z3378,Z808⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1159 85),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3886⟩,⟨(R u65 Z441 65),Z1437,(R (R Z2456 u44 44) u64 64),(R Z4003 u51 51)⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z1580,(R u121 Z3143 121),Z4092⟩,⟨Z920,(R (R u36 Z1840 36) u44 44),Z3500,Z920⟩⟩,⟨⟨(R u36 Z148 36),Z1222,(R u108 (R Z2274 u100 100) 108),Z3924⟩,⟨Z488,(R u85 Z1490 85),(R (R Z2591 u116 116) u122 122),(R (R Z4031 u20 20) u60 60)⟩,⟨(R Z670 u69 69),Z1600,(R (R Z3236 u59 59) u64 64),Z4135⟩,⟨Z970,(R u101 Z1935 101),Z3614,Z970⟩⟩,⟨⟨Z285,(R Z1337 u122 122),Z2369,Z3944⟩,⟨Z515,Z1527,Z2753,Z4050⟩,⟨(R Z749 u16 16),Z1648,Z3306,(R Z4156 u60 60)⟩,⟨(R Z1039 u116 116),(R u101 Z2000 101),Z3675,(R Z1039 u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u85 Z1109 85),(R u121 Z2102 121),Z3829⟩,⟨Z391,Z1421,Z2417,(R Z3978 u60 60)⟩,⟨Z554,Z1554,(R u121 Z2940 121),(R Z4076 u60 60)⟩,⟨Z813,Z1765,Z3427,Z813⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1170 85),(R (R Z2196 u41 41) u59 59),Z3902⟩,⟨(R u65 Z450 65),Z1441,(R u108 Z2462 108),Z4015⟩,⟨(R u108 Z601 108),Z1585,(R (R Z3182 u61 61) u64 64),Z4100⟩,⟨Z924,(R u101 Z1891 101),Z3519,Z924⟩⟩,⟨⟨Z172,(R Z1232 u120 120),Z2329,Z3930⟩,⟨(R u106 Z495 106),Z1501,Z2639,Z4035⟩,⟨(R Z692 u16 16),Z1604,(R Z3258 u123 123),Z4140⟩,⟨Z982,(R u101 Z1940 101),Z3618,Z982⟩⟩,⟨⟨Z289,Z1341,(R u106 Z2374 106),Z3951⟩,⟨Z519,Z1533,Z2796,Z4056⟩,⟨Z762,Z1655,(R Z3316 u120 120),Z4160⟩,⟨(R u21 Z1048 21),(R u56 Z2019 56),Z3722,(R u21 Z1048 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
