import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2668260 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 117659019165736) (lf 57349) (lf 57349)) (lf 12819226791) (lf 123709622509781) (lf 1720442135784570942)) (node (node (lf 9961593105863934074886) (lf 15033262176) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 16845873339) (lf 6376054863) (lf 3375413)) (node (lf 14563877013) (lf 55531042021381) (lf 66528037642313) (lf 3424613)) (node (lf 125906229502117) (lf 14966972615) (lf 13577312604388730732592) (lf 92369177608216))) (node (node (node (lf 2483134469) (lf 15772057652) (lf 2483134469) (lf 2483134469)) (lf 132503030833321) (lf 14967087323) (lf 3162371)) (node (node (lf 29139004465171) (lf 136355548954736) (lf 29139004465171) (lf 29139004465171)) (lf 103916399665309) (lf 193520556802128) (lf 3309887)) (node (lf 10537361557) (lf 963883583311200390) (lf 893035) (lf 3482023)) (node (lf 1368199) (lf 132506252353743) (lf 1007667) (lf 92369446043676))) (node (node (node (lf 4764917767) (lf 1925315) (lf 4764917767) (lf 4764917767)) (lf 3557187605) (lf 53332555702301) (lf 3293455)) (node (lf 86321931657363) (lf 1432179320012783646) (lf 59930162274341) (lf 3244363)) (node (lf 10671562897) (lf 1794255) (lf 68726792429613) (lf 3391869)) (node (lf 368675) (lf 14698569875) (lf 206716307161192) (lf 98966650126366))) (node (node (node (lf 92918464454791) (lf 117661971955796) (lf 92918464454791) (lf 92918464454791)) (lf 1556646) (lf 121510330736797) (lf 3522847)) (node (lf 6641530511650192507012) (lf 565315) (lf 16040927399) (lf 3359067)) (node (lf 319523) (lf 15906480325) (lf 7584210991) (lf 92368640737296)) (node (lf 15906250925) (lf 990910679573102740) (lf 2072701) (lf 1597475)))) (node (node (node (node (lf 9518817198302440767492) (lf 15771959336) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1450033) (lf 123709622509721) (lf 14093861976347205419070)) (node (node (lf 96217938911367) (lf 138553498501216) (lf 96217938911367) (lf 96217938911367)) (lf 1548349) (lf 123710025162959) (lf 3506485)) (node (lf 50029859676187) (lf 125907840311429) (lf 16175145189) (lf 3178861)) (node (lf 1026915284316102788) (lf 16040714383) (lf 9445818464107210014928) (lf 10201137176))) (node (node (node (lf 10000343173) (lf 589891) (lf 10000343173) (lf 10000343173)) (lf 16174686377) (lf 9224371956933029675162) (lf 3252619)) (node (lf 29139004497941) (lf 12685058205) (lf 17248821471) (lf 3227973)) (node (lf 8117414155484147122316) (lf 12101532530700077023300) (lf 1941739) (lf 3506547)) (node (lf 7046832169) (lf 1080978823360118928) (lf 13651140118577370775602) (lf 10469572636))) (node (node (node (lf 891803995215036551) (lf 16644595832) (lf 891803995215036551) (lf 891803995215036551)) (lf 3557072917) (lf 68725718556701) (lf 3178773)) (node (lf 117108525670547) (lf 1564831) (lf 13134568226422339960868) (lf 3375445)) (node (lf 1843359) (lf 1053962173398220994) (lf 132507057823949) (lf 3506557)) (node (lf 1925293) (lf 1531274456545771588) (lf 16712007896) (lf 116558836432926))) (node (node (node (lf 92919001325701) (lf 15772319828) (lf 92919001325701) (lf 92919001325701)) (lf 8120606745) (lf 9298167940976811278492) (lf 3408169)) (node (lf 47830433718291) (lf 1614019) (lf 130857454813382) (lf 3318163)) (node (lf 29139809902597) (lf 1695823) (lf 16175194287) (lf 9664266256)) (node (lf 15906218125) (lf 12617996332616565440534) (lf 1711436586065690684) (lf 15033172003)))) (node (node (node (node (lf 1204359) (lf 12080144436) (lf 1204359) (lf 1204359)) (lf 62125695672361) (lf 136903762026649) (lf 141304224686305)) (node (node (lf 1543675923) (lf 136354743648356) (lf 1543675923) (lf 1543675923)) (lf 33538661785629) (lf 1004422578034032798) (lf 3309881)) (node (lf 837756402579759250) (lf 1026937276495052932) (lf 16175145129) (lf 3244399)) (node (lf 11745435815) (lf 62128917192783) (lf 9445818464106941382832) (lf 125354526933016))) (node (node (node (lf 11074183301) (lf 14362001475) (lf 11074183301) (lf 11074183301)) (lf 3959857203) (lf 53332555816989) (lf 3350935)) (node (lf 46732801155093) (lf 103915996946589) (lf 9445746397716005191888) (lf 3342663)) (node (lf 10551960982613777399830) (lf 12101532530700077006856) (lf 1941613) (lf 3424633)) (node (lf 128104984289447) (lf 5704933395) (lf 1859795) (lf 125354795368476))) (node (node (node (lf 13745036271621) (lf 14362001480) (lf 13745036271621) (lf 13745036271621)) (lf 103366241173652) (lf 139103053766869) (lf 3375385)) (node (lf 117108525703317) (lf 17248542909) (lf 128108474179749) (lf 3490133)) (node (lf 1286289) (lf 7315529805) (lf 132507057627309) (lf 3408255)) (node (lf 128655344124076) (lf 12544200348022960848916) (lf 8389615707) (lf 10604077086))) (node (node (node (lf 24740957921293) (lf 123159664394326) (lf 24740957921293) (lf 24740957921293)) (lf 1405189057927249944) (lf 53332690001999) (lf 3162411)) (node (lf 47830836371475) (lf 1613893) (lf 130857051930790) (lf 3473761)) (node (lf 88255274378863047984037892) (lf 5436465167) (lf 1974385) (lf 125353990062096)) (node (lf 3154436111) (lf 119311441748167) (lf 1711436585126035516) (lf 16107044899)))) (node (node (node (node (lf 1089541) (lf 117659824472116) (lf 1089541) (lf 1089541)) (lf 132503030849705) (lf 1117015867454570648) (lf 17249018097)) (node (node (lf 12013707411) (lf 16643981419) (lf 12013707411) (lf 12013707411)) (lf 11658617006051033448476) (lf 1585320401457348688) (lf 3277117)) (node (lf 1286173) (lf 12027628456416746422278) (lf 136904835899561) (lf 3375473)) (node (lf 1384615) (lf 62128917192777) (lf 974931) (lf 136349643374616))) (node (node (node (lf 4764803079) (lf 15301640259) (lf 4764803079) (lf 4764803079)) (lf 12148170899) (lf 53332555767885) (lf 3514795)) (node (lf 46732801122309) (lf 9298010295745849426076) (lf 1876069) (lf 3457353)) (node (lf 999903581552459918) (lf 1679555) (lf 68727060930637) (lf 3539321)) (node (lf 8560081976655523119240) (lf 14698586323) (lf 991351) (lf 136349911810076))) (node (node (node (lf 40133852274697) (lf 1925192) (lf 40133852274697) (lf 40133852274697)) (lf 12819259559) (lf 123709890928797) (lf 3522841)) (node (lf 99516339626117) (lf 1548465) (lf 1044961022799544484) (lf 3424599)) (node (lf 1843353) (lf 7315628109) (lf 8855504637150434525356) (lf 3539327)) (node (lf 3020201997) (lf 990910679573217476) (lf 16980599003) (lf 138549069316126))) (node (node (node (lf 17043571204103) (lf 131955757547606) (lf 17043571204103) (lf 17043571204103)) (lf 4228341787) (lf 6510338079) (lf 3309867)) (node (lf 1677910037) (lf 55531042054213) (lf 62129454227497) (lf 3309923)) (node (lf 99517145063557) (lf 7449731087) (lf 13577312605488510992464) (lf 138548129792016)) (node (lf 91277957943850287122137102) (lf 122060287959250) (lf 1153060609606779068) (lf 11274838056))))) (node (node (node (node (node (lf 286725) (lf 123156577386536) (lf 286725) (lf 286725)) (lf 16040452263) (lf 136903762043093) (lf 1720442135784439870)) (node (node (lf 9961593105864873598982) (lf 15772418144) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 16845889723) (lf 6376054815) (lf 3391797)) (node (lf 118757524668552) (lf 97926681079912863791333380) (lf 66528037642281) (lf 3457381)) (node (lf 125905692565637) (lf 16040714439) (lf 141303419363565) (lf 98966247473176))) (node (node (node (lf 4630618117) (lf 131953475846196) (lf 4630618117) (lf 4630618117)) (lf 11879686289) (lf 14832853147) (lf 3187075)) (node (node (lf 46731190509587) (lf 138554572243056) (lf 46731190509587) (lf 46731190509587)) (lf 139100906021045) (lf 15101321437) (lf 3350935)) (node (lf 14832345243) (lf 40136939708425) (lf 909419) (lf 3506545)) (node (lf 1384489) (lf 132505178595473) (lf 811091) (lf 98966515908636))) (node (node (node (lf 11208302727) (lf 16107044931) (lf 11208302727) (lf 11208302727)) (lf 33538661834773) (lf 68725987057693) (lf 3326223)) (node (lf 99516071190675) (lf 1564859) (lf 13134568226422340206660) (lf 3293515)) (node (lf 1302681) (lf 1925327) (lf 110016382146554406048989228) (lf 3416479)) (node (lf 10994736881380318609442) (lf 8043744303020015894674) (lf 141303956185305) (lf 10603749406))) (node (node (node (lf 92919001325703) (lf 123159530176596) (lf 92919001325703) (lf 92919001325703)) (lf 12752142502) (lf 139103053717661) (lf 3178789)) (node (lf 7822122132367603810436) (lf 581699) (lf 15637995687) (lf 3490139)) (node (lf 417827) (lf 13758931085) (lf 7449731119) (lf 98965710602256)) (node (lf 12684992677) (lf 1761367) (lf 68727732019293) (lf 589859)))) (node (node (node (node (lf 1106053) (lf 131952670539816) (lf 1106053) (lf 1106053)) (lf 26941189333009) (lf 136903762043033) (lf 141304224751857)) (node (node (lf 10035244958226898321416) (lf 15301697636) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 33539064504349) (lf 123710025162911) (lf 3522869)) (node (lf 50029725442067) (lf 125908377182341) (lf 16712016101) (lf 3260781)) (node (lf 1026919682631049348) (lf 1712209) (lf 9445818464107210014896) (lf 116558433779736))) (node (node (node (lf 11074084997) (lf 1597512) (lf 11074084997) (lf 11074084997)) (lf 16174686353) (lf 1810525) (lf 3260675)) (node (lf 46731190542357) (lf 16980091061) (lf 15101305049) (lf 3260741)) (node (lf 1302559) (lf 99135754491495030974873608) (lf 1958123) (lf 3252619)) (node (lf 89464347790445215167578120) (lf 1728595) (lf 2056419) (lf 116558702215196))) (node (node (node (lf 1122313) (lf 16912449603) (lf 1122313) (lf 1122313)) (lf 11363464594523139899412) (lf 68725718491165) (lf 3277077)) (node (lf 117110136283283) (lf 12819226783) (lf 130307497681093) (lf 3391829)) (node (lf 10537345169) (lf 1679437) (lf 132507057823917) (lf 3539325)) (node (lf 1532079) (lf 12544200348022960848916) (lf 140754200363224) (lf 117658348077086))) (node (node (node (lf 92919001391241) (lf 131955623329876) (lf 92919001391241) (lf 92919001391241)) (lf 8120508441) (lf 1826911) (lf 3457321)) (node (lf 17044108140551) (lf 1630403) (lf 130857454813350) (lf 3375457)) (node (lf 55528894308389) (lf 5436465223) (lf 132507191861423) (lf 116557896908816)) (node (lf 8707709976289488437388) (lf 12618104422856248672278) (lf 1711436586065559612) (lf 15301640227)))) (node (node (node (node (lf 1597575) (lf 13087703092) (lf 1597575) (lf 1597575)) (lf 62125695639569) (lf 136904298930329) (lf 17249050865)) (node (node (lf 5570224147) (lf 138553766936676) (lf 5570224147) (lf 5570224147)) (lf 68723570810925) (lf 1843297) (lf 3326265)) (node (lf 981886983952629915) (lf 1630279) (lf 16712016041) (lf 3285391)) (node (lf 96218610196615) (lf 53331750395977) (lf 9445818463007429755056) (lf 10201423896))) (node (node (node (lf 13221666949) (lf 14362894422) (lf 13221666949) (lf 13221666949)) (lf 3557187603) (lf 68725718605909) (lf 3416479)) (node (lf 29139004465157) (lf 139100905971885) (lf 1859683) (lf 3375433)) (node (lf 10551960982613777399822) (lf 647245) (lf 68727060930661) (lf 3449251)) (node (lf 128104447385737) (lf 6107619411) (lf 1859763) (lf 10469859356))) (node (node (node (lf 40133852209157) (lf 15033172040) (lf 40133852209157) (lf 40133852209157)) (lf 99517749035156) (lf 121510733455517) (lf 3408153)) (node (lf 99516071190661) (lf 1564849) (lf 130307497435301) (lf 3539285)) (node (lf 1843357) (lf 6241755205) (lf 139104127590605) (lf 3441023)) (node (lf 1417261) (lf 1531274456545656852) (lf 8389615675) (lf 15771877406))) (node (node (node (lf 42333143965709) (lf 125358687682646) (lf 42333143965709) (lf 42333143965709)) (lf 4228358203) (lf 6510338135) (lf 3195179)) (node (lf 47830836371463) (lf 46734412161093) (lf 1908841) (lf 3490145)) (node (lf 99517413531813) (lf 6375989319) (lf 62129856946281) (lf 15771762704)) (node (lf 7449468967) (lf 122610110881991) (lf 141304224522429) (lf 16643981347)))) (node (node (node (node (lf 1409359877) (lf 123157382692916) (lf 1409359877) (lf 1409359877)) (lf 11879702673) (lf 1117015867454554264) (lf 17249018081)) (node (node (lf 14161191059) (lf 16644923512) (lf 14161191059) (lf 14161191059)) (lf 11658900734477227884572) (lf 193520556818524) (lf 3326269)) (node (lf 10478164980977407000588) (lf 12027664488512300269574) (lf 136905372803241) (lf 3408241)) (node (lf 11342766215) (lf 53331750363153) (lf 974899) (lf 138548666662936))) (node (node (node (lf 1543626759) (lf 15302418532) (lf 1543626759) (lf 1543626759)) (lf 1532083) (lf 68725987057749) (lf 3547567)) (node (lf 83417800140907063963435012) (lf 1564735) (lf 59930162520133) (lf 3490121)) (node (lf 10671595673) (lf 1794253) (lf 68727060930605) (lf 3187075)) (node (lf 1044928033423917192) (lf 14295916691) (lf 8121147479) (lf 138548935098396))) (node (node (node (lf 40134926016521) (lf 16107044936) (lf 40134926016521) (lf 40134926016521)) (lf 12752142502) (lf 139103322218701) (lf 3326235)) (node (lf 117108525670533) (lf 17248526513) (lf 1062975421309026468) (lf 3473751)) (node (lf 1843345) (lf 14027432133) (lf 9298240007368015970476) (lf 83572547584016)) (node (lf 7315234853) (lf 990910679573217428) (lf 16980598971) (lf 11274616867))) (node (node (node (lf 25840603766799) (lf 136353804124246) (lf 25840603766799) (lf 25840603766799)) (lf 94905178124558541550665754) (lf 6376087639) (lf 3326251)) (node (lf 1677910025) (lf 46734143692805) (lf 66527500738633) (lf 3342691)) (node (lf 125906229469349) (lf 100949364644900102929432590) (lf 13577312605488510992432) (lf 85772107743256)) (node (lf 11879702695) (lf 118761685926086) (lf 1139548160517701820) (lf 13087604776))))) (node (node (node (node (node (lf 155655) (lf 125355600674856) (lf 155655) (lf 155655)) (lf 16040583343) (lf 119311441764505) (lf 1720442135247568958)) (node (node (lf 96216999387271) (lf 131956428636256) (lf 96216999387271) (lf 96216999387271)) (lf 12550824091) (lf 6375989279) (lf 3424565)) (node (lf 17044376608787) (lf 125908377247941) (lf 62129453998121) (lf 3506533)) (node (lf 125906229436549) (lf 13893165199) (lf 132507057856721) (lf 10201096216))) (node (node (node (lf 2483200005) (lf 136351522422836) (lf 2483200005) (lf 2483200005)) (lf 16174686381) (lf 16846151899) (lf 3195139)) (node (node (lf 46732801122323) (lf 138555109113976) (lf 46732801122323) (lf 46732801122323)) (lf 139100906021021) (lf 15101321433) (lf 3547567)) (node (lf 14832345237) (lf 57729796874311) (lf 876643) (lf 3359091)) (node (lf 3288670245) (lf 132506252353741) (lf 811059) (lf 10469531676))) (node (node (node (lf 13355786375) (lf 16107724912) (lf 13355786375) (lf 13355786375)) (lf 4094074917) (lf 68725718556749) (lf 3522833)) (node (lf 117108257235091) (lf 12819325087) (lf 13134568226422340206628) (lf 3342667)) (node (lf 15100797081) (lf 1794243) (lf 110016824881924623630434348) (lf 3441021)) (node (lf 1433773) (lf 1744981) (lf 17181909224) (lf 13087522846))) (node (node (node (lf 84122371432581) (lf 125358553464916) (lf 84122371432581) (lf 84122371432581)) (lf 3557105689) (lf 139103053652125) (lf 3227941)) (node (lf 7822230220957683957892) (lf 680003) (lf 15235342503) (lf 3178845)) (node (lf 811043) (lf 15906611405) (lf 13503521126143666798638) (lf 9664225296)) (node (lf 15906218149) (lf 47834326425623) (lf 68726792364093) (lf 14227767331)))) (node (node (node (node (lf 1204357) (lf 136350717116456) (lf 1204357) (lf 1204357)) (lf 62125695688745) (lf 136904298930389) (lf 141304224751841)) (node (node (lf 10035389090457605750792) (lf 15772450916) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 68723570860085) (lf 122610245099679) (lf 3211577)) (node (lf 10404369013426366930962) (lf 954875284410613892) (lf 15638241449) (lf 3309933)) (node (lf 1368103) (lf 53331750412361) (lf 8892402629997261095088) (lf 117657945423896))) (node (node (node (lf 13221568645) (lf 14227767363) (lf 13221568645) (lf 13221568645)) (lf 8855234388183685070992) (lf 53332555817045) (lf 3293443)) (node (lf 29138736029701) (lf 16980091053) (lf 15101305041) (lf 3211591)) (node (lf 34636696870935) (lf 12101532526851584983048) (lf 1925347) (lf 3375481)) (node (lf 97318121824421) (lf 5839167571) (lf 2056403) (lf 117658213859356))) (node (node (node (lf 13745036271623) (lf 16913031292) (lf 13745036271623) (lf 13745036271623)) (lf 99517816152213) (lf 105181121531399715726917660) (lf 3211543)) (node (lf 86321931657349) (lf 12819341489) (lf 130307497681061) (lf 3424597)) (node (lf 1286297) (lf 5436448837) (lf 139104396091597) (lf 3359103)) (node (lf 1925295) (lf 1531274456545771540) (lf 2056315) (lf 123155906297886))) (node (node (node (lf 684626317392527492) (lf 136353669906516) (lf 684626317392527492) (lf 684626317392527492)) (lf 171531867422760) (lf 53332690034775) (lf 3506473)) (node (lf 47830836387863) (lf 1728707) (lf 127558517047462) (lf 3408225)) (node (lf 55528894341157) (lf 6376005711) (lf 16040714415) (lf 117657408552976)) (node (lf 4228259887) (lf 12618104419007622332438) (lf 14020088513050138345532) (lf 876579)))) (node (node (node (node (lf 1597587) (lf 12080185396) (lf 1597587) (lf 1597587)) (lf 11215841098488869093392) (lf 1117015867454570708) (lf 17249050849)) (node (node (lf 82814444134824463330082835) (lf 16107044971) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 68723570810909) (lf 53332690051153) (lf 3359035)) (node (lf 981886983818403986) (lf 47834058006599) (lf 136905372803301) (lf 3309935)) (node (lf 11745435815) (lf 62127843418185) (lf 1007735) (lf 15771828248))) (node (node (node (lf 13221798021) (lf 15033172035) (lf 13221798021) (lf 13221798021)) (lf 1482931) (lf 51133398294557) (lf 3449251)) (node (lf 46731190509573) (lf 139100905971869) (lf 13060772240729089523746) (lf 3408201)) (node (lf 10551960982613777367054) (lf 12175328519692063703106) (lf 62129722662989) (lf 3473785)) (node (lf 792726454291169416) (lf 5839151123) (lf 1728691) (lf 15771861020))) (node (node (node (lf 40134925950981) (lf 15301640264) (lf 40134925950981) (lf 40134925950981)) (lf 846776247694688404) (lf 123709890928845) (lf 3473689)) (node (lf 117108257235077) (lf 17248542897) (lf 1062977070778040516) (lf 3359063)) (node (lf 1253521) (lf 7315497029) (lf 139104127590573) (lf 3473791)) (node (lf 4094042157) (lf 121510599237829) (lf 1007707) (lf 131951999451166))) (node (node (node (lf 95118293049477) (lf 14362173526) (lf 95118293049477) (lf 95118293049477)) (lf 4094124059) (lf 53332690001951) (lf 3244331)) (node (lf 10256524826167014998022) (lf 55530505183301) (lf 66528037642341) (lf 3514795)) (node (lf 95119098552453) (lf 7449731143) (lf 62129856946257) (lf 131951059927056)) (node (lf 7449600047) (lf 122609976631495) (lf 1153060609606910172) (lf 16912449571)))) (node (node (node (node (lf 4630585349) (lf 125356405981236) (lf 4630585349) (lf 4630585349)) (lf 16174686383) (lf 6241869907) (lf 17248952545)) (node (node (lf 945853788618653843) (lf 16912449643) (lf 945853788618653843) (lf 945853788618653843)) (lf 12685107381) (lf 1585320401457348688) (lf 3211583)) (node (lf 10478164998020038606868) (lf 14430101703) (lf 1117024664621449384) (lf 3441009)) (node (lf 11745419399) (lf 62127843385361) (lf 1007715) (lf 86871887822876))) (node (node (node (lf 2617368583) (lf 1925187) (lf 2617368583) (lf 2617368583)) (lf 1466515) (lf 53332555767837) (lf 3383707)) (node (lf 83418980732527781374738436) (lf 4228341791) (lf 55531981545509) (lf 3162443)) (node (lf 10671595665) (lf 1925325) (lf 62129722466349) (lf 3219847)) (node (lf 1044931881915957384) (lf 14698602707) (lf 974935) (lf 10603487262))) (node (node (node (lf 40134926082057) (lf 16643981384) (lf 40134926082057) (lf 40134926082057)) (lf 1556658) (lf 139103322218653) (lf 3391773)) (node (lf 117110136348821) (lf 140750240579760) (lf 1062977070777794724) (lf 3490135)) (node (lf 1008893188419813520) (lf 15906513101) (lf 1957999) (lf 85771570872336)) (node (lf 7315365933) (lf 972894631594852500) (lf 16846119099) (lf 12080021539))) (node (node (node (lf 43432789811215) (lf 138552827412566) (lf 43432789811215) (lf 43432789811215)) (lf 12819341499) (lf 52232909938719) (lf 3359023)) (node (lf 1677893641) (lf 55530236715013) (lf 66527500738601) (lf 3375461)) (node (lf 125905424130181) (lf 14027448519) (lf 111225344864161882050265136) (lf 86871619387416)) (node (lf 12819243183) (lf 122060287959238) (lf 1153060608667254972) (lf 11274879016))))) (node (node (node (node (node (lf 286739) (lf 11275165736) (lf 286739) (lf 286739)) (lf 8781505959783715618958) (lf 136904298930391) (lf 1720439936224313406)) (node (node (lf 113809185431687) (lf 136354475212896) (lf 113809185431687) (lf 113809185431687)) (lf 16845856923) (lf 123710025195735) (lf 3473717)) (node (lf 32437673631771) (lf 117111747289221) (lf 66527500509225) (lf 3539301)) (node (lf 810742502202318980) (lf 16040845519) (lf 141303419347121) (lf 13087473688))) (node (node (node (lf 4630683653) (lf 138550545711156) (lf 4630683653) (lf 4630683653)) (lf 11879653521) (lf 16846119067) (lf 3227907)) (node (lf 15944596496389) (lf 12685058221) (lf 15101321425) (lf 3178821)) (node (lf 14832345229) (lf 57729796874309) (lf 1007723) (lf 3391859)) (node (lf 3288670217) (lf 132506252353681) (lf 679987) (lf 13087506460))) (node (node (node (lf 13356032135) (lf 16643981379) (lf 13356032135) (lf 13356032135)) (lf 4094074901) (lf 51132995575837) (lf 3522835)) (node (lf 99516339626131) (lf 1564847) (lf 13134550210374361710628) (lf 3359055)) (node (lf 1302673) (lf 1925339) (lf 139104396091621) (lf 3473789)) (node (lf 1532077) (lf 51132995625029) (lf 17181909208) (lf 10603790366))) (node (node (node (lf 92918464454789) (lf 14227955796) (lf 92918464454789) (lf 92918464454789)) (lf 8120606761) (lf 8265136760400524181660) (lf 3309863)) (node (lf 17044108140563) (lf 811075) (lf 16040648871) (lf 3277149)) (node (lf 1351717) (lf 15906480269) (lf 16175194319) (lf 13087408144)) (node (lf 15906349229) (lf 12618104422856248672326) (lf 1711436586065690716) (lf 14362001443)))) (node (node (node (node (lf 1597573) (lf 138549740404776) (lf 1597573) (lf 1597573)) (lf 26941055115281) (lf 123709622493337) (lf 17249050873)) (node (node (lf 7674638247921714299016) (lf 131956697071716) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 68723570860061) (lf 1008928926708908190) (lf 3227961)) (node (lf 120407060603027) (lf 1026932878448541828) (lf 16712081641) (lf 3211631)) (node (lf 1324083581831888902) (lf 62127843434569) (lf 9445818464107209818288) (lf 123155503644696))) (node (node (node (lf 13221601413) (lf 14228676692) (lf 13221601413) (lf 13221601413)) (lf 1466419) (lf 68725987057755) (lf 3326211)) (node (lf 46730922074117) (lf 16980091037) (lf 15101272273) (lf 3227975)) (node (lf 34636696838159) (lf 12101532530700077023240) (lf 2056427) (lf 3408249)) (node (lf 92919941079177) (lf 6107603027) (lf 2056371) (lf 123155772080156))) (node (node (node (lf 40133852209159) (lf 14227767368) (lf 40133852209159) (lf 40133852209159)) (lf 103366241173668) (lf 139103322218715) (lf 3326231)) (node (lf 99516339658901) (lf 1564861) (lf 130307766132901) (lf 3473749)) (node (lf 15100780697) (lf 6241787981) (lf 139104396091565) (lf 3383707)) (node (lf 1925307) (lf 1531270608053633044) (lf 1024123) (lf 125354929586206))) (node (node (node (lf 756683911430455428) (lf 138552693194836) (lf 756683911430455428) (lf 756683911430455428)) (lf 171531867324440) (lf 6510338139) (lf 3522857)) (node (lf 47830433718279) (lf 1859779) (lf 130857454583974) (lf 3440993)) (node (lf 88253503491431971867082756) (lf 7449747535) (lf 1080995317913600174) (lf 123154966773776)) (node (lf 7449485359) (lf 12618104422856248573974) (lf 14020088513050138345532) (lf 1925155)))) (node (node (node (node (lf 106662426886276) (lf 116560312827956) (lf 106662426886276) (lf 106662426886276)) (lf 11879702697) (lf 1008925627905638552) (lf 141303956250849)) (node (node (lf 10403094675) (lf 16108052592) (lf 10403094675) (lf 10403094675)) (lf 68723570745373) (lf 1585320401457348688) (lf 3178813)) (node (lf 981886983952621714) (lf 47833655336967) (lf 132506789388457) (lf 3342703)) (node (lf 11342766215) (lf 62128917192781) (lf 974947) (lf 131951596797976))) (node (node (node (lf 1105927) (lf 15033983072) (lf 1105927) (lf 1105927)) (lf 12550840499) (lf 68725718605853) (lf 3482023)) (node (lf 46732801187861) (lf 139100905906333) (lf 1876195) (lf 3424585)) (node (lf 14966841503) (lf 1695949) (lf 62129722662957) (lf 3506553)) (node (lf 1044931881915957412) (lf 14430150867) (lf 137454121795762) (lf 131951865233436))) (node (node (node (lf 22541666230281) (lf 876616) (lf 22541666230281) (lf 22541666230281)) (lf 103366241058964) (lf 139103322218709) (lf 3490073)) (node (lf 117110136316053) (lf 2105535) (lf 1062977070778040484) (lf 3408215)) (node (lf 15100747921) (lf 5167947789) (lf 139104127393965) (lf 3506559)) (node (lf 4094009381) (lf 121510599237781) (lf 1007675) (lf 136350046027806))) (node (node (node (lf 918828892453707908) (lf 15772336214) (lf 918828892453707908) (lf 918828892453707908)) (lf 4228341811) (lf 6510338127) (lf 3260715)) (node (lf 1253401) (lf 42336097181701) (lf 62129454227529) (lf 3539297)) (node (lf 125905692598437) (lf 5302181903) (lf 62129856913489) (lf 136349106503696)) (node (lf 7449468943) (lf 999917878962176198) (lf 1153060609606910140) (lf 98967321215016)))) (node (node (node (node (lf 1409392645) (lf 12080472116) (lf 1409392645) (lf 1409392645)) (lf 11879686313) (lf 104576584825608357357961242) (lf 1157563659344281824)) (node (node (lf 1220629) (lf 16913358972) (lf 1220629) (lf 1220629)) (lf 16980091067) (lf 193520556818512) (lf 3244351)) (node (lf 10478164998020038557708) (lf 14430036103) (lf 1925227) (lf 3457393)) (node (lf 1433767) (lf 62128917192721) (lf 1007699) (lf 10469269532))) (node (node (node (lf 4764852231) (lf 1597547) (lf 4764852231) (lf 4764852231)) (lf 1482805) (lf 68725987057741) (lf 3244303)) (node (lf 83418980840616371454885892) (lf 4228243487) (lf 59930430971973) (lf 3195211)) (node (lf 1302685) (lf 1695939) (lf 68726792429645) (lf 3375485)) (node (lf 1044931881915941000) (lf 14430134419) (lf 2039929) (lf 92369580261406))) (node (node (node (lf 84122371432583) (lf 16912449608) (lf 84122371432583) (lf 84122371432583)) (lf 1458342) (lf 139103053717709) (lf 3522845)) (node (lf 117110136283269) (lf 1597507) (lf 15638225063) (lf 3539287)) (node (lf 303139) (lf 14832738501) (lf 7584211023) (lf 86871082516496)) (node (lf 11879686309) (lf 990909030104334484) (lf 1135045110511911098) (lf 548899))) (node (node (node (lf 43433863536647) (lf 125359358771296) (lf 43433863536647) (lf 43433863536647)) (lf 12685107355) (lf 6376087583) (lf 3178801)) (node (lf 1261021641035644936) (lf 55531042086981) (lf 57731139051561) (lf 3391845)) (node (lf 99517413499013) (lf 14966989007) (lf 13577312605488242360368) (lf 10200834072)) (node (lf 16040468655) (lf 122060220809414) (lf 1720442135784570974) (lf 116559507521576))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3640bf82b104ad 0x22a611a825c914f 0x22ae06c817904ad 0xfaa456c5cf0c05) (w 0x167c1e448af875a 0x1d1436788b18bce 0x1c0438186350c6e 0x14cc17c84f70992)) (q (w 0x16642cf86029167 0x22de3a186fe916b 0xfa61f7859907d1 0xaa412843ef88ea) (w 0x22ee3a786d49173 0x1bb445ec7430e81 0x126c460c5e7117f 0x231629f843f1187))) (q (q (w 0xc3a463c5b309d5 0xf641ed85470066 0x23261dc85d90bea 0x25e09080970221) (w 0xfaa088c8bb0ca1 0xf32090c59b0b4e 0x34c00b48cb875a 0x1d3c3a648cd8186)) (q (w 0x234645e871a919f 0x234e11e823b0229 0x20721f7c0ed07dd 0x235641188270a8e) (w 0x235e307861b1111 0xb1616282cb03a1 0x217446cc411109d 0x104c42948db8f12)))) (q (q (q (w 0x237e3c488dd90ba 0x197637687430cb9 0x23863a6874f0e59 0x1b22471c0d707b5) (w 0x1f5a472c6d50e9e 0x1afa473c8870292 0x1c4c38548e98e7a 0x5640a187cc8e17)) (q (w 0x23b63a786ea91d7 0x23c624f88ef8e9a 0x1c9631e87250b51 0x23ce429840910a1) (w 0x131a47ac7210db5 0x1d0c36548f78b46 0xf2c47dc6ed11f3 0x13521e5c3ad0932))) (q (q (w 0x23b436a48fd8a8e 0x23fe37a86f291db 0x1b32480c5cf0bfd 0x167c2ff49038e66) (w 0x1d5a483c3e7120b 0x1bb425049098c72 0x1262485c6cb0c66 0x243e1e9890d91f6)) (q (w 0x3d2488c14d0f39 0x35c3d5464d8c9a 0x87c0e849138f46 0x46c32e84a0922b) (w 0x1ffc06b87f68237 0x1c663a787188cbb 0x245e41280d710d9 0x17da48cc5470bf9))))) (q (q (q (q (w 0x1ba4361491b8b5e 0x24760e183350cf2 0x94248fc19704bd 0x248e06589218472) (w 0x241a492c0cb002d 0xb721bcc37706f2 0xaec12e49078452 0x24a615585f8924f)) (q (w 0x19ee0e186310cf5 0x1d3436588b5079d 0x1bac376863d0c66 0xedc1ed492b893e) (w 0x24be0cb8260925b 0xad42fc49318592 0x33c06888169267 0x118c1ed49139226))) (q (q (w 0x24de11a8250926b 0x742327c6310c9d 0x1d0c341493983be 0x24ee42480168d07) (w 0x24f642e840b10a1 0x24fe38187210d9d 0x1e424a0c4c7079e 0x9424a1c79709ea)) (q (w 0x6441304945856a 0x92c2d383d0928f 0x242e48583d287a3 0x1e6a4a4c6f50da1) (w 0x56440d494b8876 0x253e0ac8870929b 0x1cc2254c4a90bf1 0x23e439749518e66)))) (q (q (q (w 0x25562ea860292a7 0x180a4abc5b504bd 0x19e40e149598b42 0x1c6638c874c92b7) (w 0x17024aec19b0379 0x5cc0df495392a6 0x22d41f5495f843e 0x1f163e2801692c3)) (q (w 0x24aa4a2c2351289 0xc74428492b88f2 0x2596399874492c7 0x17aa492c0df1249) (w 0x138c2e449678886 0x25ae2e785ea92d3 0x17aa4b6c5cf0bd1 0x135c3c8496f8856))) (q (q (w 0x40a4b8c5310a66 0xd842ad4973813e 0x17762ee85b692eb 0x1c3a4bbc47307cd) (w 0x23a62b2833511d2 0x1d4c4bcc7330db1 0x25f639986b692f7 0x2606197897f8dde)) (q (w 0x1bac24f4983893e 0x18d435b832e930b 0x127c3ad86ef00b6 0xafc0e14987828e) (w 0x16c3ad4989857a 0x263639586269317 0x26244c7c0090cea 0xfa4301809301e6)))))) (q (q (q (q (q (w 0x18f436a874d07ce 0x74400c81d3130a 0x8f411d877d002e 0xc4c175825d130e) (w 0x1e143c9877f0f2a 0x2612049c4730b7a 0xaec04949858732 0x261431e874d0c06)) (q (w 0x11cc2de80470a0a 0x24e3cd85cf0732 0x14cc17884d50f21 0x1adc2f383290a62) (w 0x261631986350e82 0x135426c81e50ab5 0x7840f281be930f 0x6643c049918ab6))) (q (q (w 0x1714307819f0126 0x100c3c684e30f12 0xacc0e8409392d2 0x263436049938546) (w 0x177a4c6c3350012 0x8f42db825d0506 0x24c30c8796932b 0x125a049c4e30b8a)) (q (w 0x1d042f548c19182 0x22fc2f549978c66 0x261a4cdc4a11333 0x1cac360499d8616) (w 0x26862ce84c4933f 0x25da4d1c23504a5 0x18f436a89a58b7a 0x1b2c3a186b4934f)))) (q (q (q (w 0x26ae20b85c89353 0x7424d6c19f03a1 0x180a152c2a5056e 0x18c431742b791de) (w 0x18c611c809c8c5f 0x13640f0858712e9 0x161e0bd84d7037e 0xf244bac5a30985)) (q (w 0x26be31986cb0dfe 0x94406c80c7002d 0x26ce47f84969363 0x25c429981830f21) (w 0x1e440c184d892e3 0x1ad419482f105f2 0x25c42f387410c66 0x8f411d801703a2))) (q (q (w 0x25c63ca831305d6 0x125c37689850ddd 0x974164877d08f2 0x10ec18985cf12e2) (w 0x67c3cb83990f36 0x11c30c87970a0a 0x24c3c584e509c6 0x24e30781990f02)) (q (w 0x125c2f385750bfd 0x18d4375873f0ea6 0xf9c36a86d90c7a 0x261637a86dc92e3) (w 0x5c4dac0c71241 0x31c4a249b79156 0x26ee11d81d09373 0x1e224dec0d91289))))) (q (q (q (q (w 0x173c2f340938126 0x270611a85b6937f 0x270e21e80b70799 0x24c4e2c4e30b89) (w 0x271e1cc849e8127 0x179c4e4c8bf0941 0x5ac27f84c69397 0x273e47d849a939b)) (q (w 0x126a4e8c3990941 0x7842c449999332 0x23b424d45918b22 0x16462c881d093a7) (w 0x19b44eac6f50d75 0x196631d86588cdb 0x1ffa4ebc39f093d 0x276640b82650332))) (q (q (w 0x1e8a4edc2f90791 0x240c3a249dd8156 0xbc42f383d313bf 0x278626b84d90a62) (w 0x1b442f5859f0799 0x1a2431a86390e8a 0x189c00446398d0a 0x135443946278c52)) (q (w 0x25da314c5310a66 0xeb42de83cd11ca 0x8040fd82dc8d0b 0x18a6314887892ef) (w 0x278e42a853310b5 0x279623984790f95 0x7441a483bd0bb9 0x1776294854b0a92)))) (q (q (q (w 0x279e40a82f91039 0x179a4f4c67b0e2d 0x26ec12e49eb86aa 0xbe440249bb833e) (w 0x27be0cc89ed8ffa 0x67c4dd82590bb9 0x26522eec5290a96 0x5c186833b067a)) (q (w 0x27c626a84d7006a 0x93a4f9c0350621 0xe6c3b149f5846a 0x8ec14185b693ef) (w 0x27e60cf81d11376 0x19ba4fdc2351041 0x6540e8466f8c76 0x130c27f87f693fb))) (q (q (w 0xf4c0588815103a 0x1d1431a86cd0e02 0x186441149ff8bce 0x202a500c81d0a66) (w 0x14cc30c885b139a 0xcb4282888e9407 0x201442a805d0c32 0x18dc35a87031406)) (q (w 0xf4c36586cf0c66 0x18de4ff8a010162 0x208c02e85050659 0x2c435a88150fee) (w 0x7943a089e10c66 0x14c42ee89f90bce 0x168c31b89f10a52 0x11c18982eb0756))))))) (q (q (q (q (q (q (w 0x173c2f084e509c6 0x17760cc83c5063a 0xbac2e483f113e1 0x1864299880a8c6f) (w 0x280413289e1900a 0x1d142f385310c6e 0x17741e486cd0c6a 0x178427284e3008e)) (q (w 0x17760cc83c50b9e 0x27c61cc8505065d 0x9944f749ff80ba 0xfc44fc49ef93ce) (w 0x13642e4852903ca 0x177417889ef09aa 0x177621d84e509c6 0x215231dc63b0d15))) (q (q (w 0x70a345c30105f6 0x1774049498f931e 0x6044fa45dd938a 0x22a44fc82d113df) (w 0xb41b0830c9407 0x5ec2c384d709b2 0x18de02386368b0f 0x61400b83bf13f1)) (q (w 0x268a4fcc4d90302 0xbc426983d3013e 0x1d1431a86cd13f2 0xbac29485310bce) (w 0x10ec27284e3008e 0x138c31b85dd0b9e 0x18de2f083c509ca 0xca24fcc97f0941)))) (q (q (q (w 0x19d40e14a058732 0x179c4ef83cc8ceb 0x28260cc87fc940f 0x223a505c59d0985) (w 0x27c41968a0d89fe 0xbe44474a0f80ba 0x278c02e8a0f13e2 0x1ad43a285e713c2)) (q (w 0x1b2c36686330c6a 0xb2445446cd8876 0xe644fc89f0941f 0x10ec02e82f9111e) (w 0x27d416888a89423 0x1b0636083349427 0x1c0426281671425 0x13e42f387450c6a))) (q (q (w 0x284442a885b13c6 0x1b341e685a307a6 0xf4c4f6843b0b9e 0x18d62e7843b0d9a) (w 0x18d2366c29d03a1 0xc4c2ee86190332 0x18d631b89c50126 0xca42f388bd0d69)) (q (w 0x13dc1cc853305f2 0x10ec3d887b70f52 0x2846154893693db 0x27b62e7831313da) (w 0x131c509c16704ad 0xac415081d0942b 0x177430c89ec8543 0x2ac04f8637138a))))) (q (q (q (q (w 0x17aa2eec0930c6a 0x1b2c3a083c90b3e 0x1c8438f46358c66 0xca238fc6f10c6f) (w 0x1ad24f6c2f909ee 0xc41284a17916e 0x286e0f182509433 0x171250ec60b0b89)) (q (w 0x1c8435c4a1f8c1e 0x277605889dc9443 0x288e1cc839f0ed1 0x135a512c4e3143d) (w 0x23e43294a278aaa 0x28ae21c83c89453 0x188631186210011 0x228c311c6190b89))) (q (q (w 0x27c4954a2d89c6 0x224c3ec825105f2 0x280c15d82c905a2 0x17142e483f104ba) (w 0x203c1328827046a 0x227c27284e30332 0x289442f8a2d0732 0xf32168c0930bba)) (q (w 0x26c22eec7bb087a 0x19aa495c2350542 0x26924d8c6550e42 0x10f424d4a2d875a) (w 0x28c615d88a8945f 0x24aa314c2f10c51 0x124c4d5492b833e 0xb4616883c509c6)))) (q (q (q (w 0x26ae23989d31349 0x1d344d28a311169 0x21e23a6c4730daa 0x1bac24d4a338732) (w 0x28de18584d8946b 0x1b3251cc4030b91 0x78c20183210686 0x8d44d185c904a2)) (q (w 0x11c1758925033e 0xa844db4a3b89c6 0x110c51a49b7832a 0x24ac3a687ab0c7a) (w 0x21a4023831305d6 0x289451d886f08e6 0x110c4e5463d85a2 0x26dc43287ab0a66))) (q (q (w 0xe6443788690b0e 0x1d042f34587909e 0x1ad422185330c66 0x280c4f887ab10ca) (w 0x161c3ff805d1256 0xbac43083f1109e 0x24c27280470626 0x138c2e485cf10d2)) (q (w 0x21bc4e2861910d6 0x18f41688a3b144a 0x24c16889d907e3 0x161e23583f885a3) (w 0x18ce18e8a3312c5 0x18f61f488ed093d 0x110c4fc474188e6 0x24ae18583e08e9b)))))) (q (q (q (q (q (w 0x16da4b1c4731001 0x1d024dbc3bb047a 0x234a3a0c8230732 0xb2412e8139027e) (w 0x1d0407687c111a7 0xc4c40c88150c32 0xe041a083f10126 0x1efa1f8c31d070a)) (q (w 0xe041a0819911a6 0x202a1c2c0ed070a 0x1bac0cc8741938e 0xe141f486d50e9e) (w 0xc744b188010626 0x99430c81991412 0x138c2e2809307e2 0xbac51c83208127))) (q (q (w 0x11c27182d10126 0xb462e785ec8127 0x268c12881e30d99 0x233411a8385833e) (w 0x17b621e868487e3 0xca444982f1130d 0xe6428286b313da 0x186436a88a30e9e)) (q (w 0x21f442f880f145a 0xcdc2e2860f10de 0x11c17583130642 0x234e20585c8919b) (w 0x2dc2f648cd919a 0x24c0cc88cc8bdb 0x1722466c4e309ca 0x234c19049d98822)))) (q (q (q (w 0xbac4ec88cd0686 0x233604984e3008e 0xfa2501c6390495 0xa544cc49d393a6) (w 0x28ce29985e6944b 0x172420581430f95 0x11cc51ac09309c6 0x15940b289e89477)) (q (w 0x90c1b781f50b52 0x14840ee8575051a 0x17ac24b85ff115a 0x1bac3a987290bce) (w 0x1d3c39986f50e7e 0x1a1436a86d90dba 0x173c2de83ad145a 0x28ec51a82438876))) (q (q (w 0x289236cc8cd0626 0x4ec3d586dd8886 0x24c27189d90f92 0x1b6446685cf119a) (w 0x27a61db83f88e53 0x28d604984e313b1 0x28d451dc8d310c1 0x138c36c872908e6)) (q (w 0xa142db46d98126 0xd0c1904285850e 0x5343d5472985d6 0x90c2e78a25146b) (w 0x74c4dd4a2588f2 0x1d5c45682bb1312 0x26262de86f30dea 0x28f629d82930bd1))))) (q (q (q (q (w 0x127c30c839910d5 0xe4c24b4a3f88f2 0xcd421f8a249483 0x1ba44d286c30766) (w 0x26243a786790daa 0x1f944278a3f0dd6 0xc4c1218867105a 0x1ca436c8479119a)) (q (w 0x138c190836913b2 0x90e02382eb0126 0x1adc2f386290651 0x1bbc37a87330e92) (w 0x18cc28284970de6 0x200421d861910f2 0xc84121886110a2 0xbac189819913b2))) (q (q (w 0x24c27284e3008e 0x1b6423c88cd0b9e 0x90e04984e311a6 0x18a604984e311a5) (w 0x173c23985bd12e1 0x10ec1d686191046 0x23341898819102e 0x24c4ec86290486)) (q (w 0xa9c366424389c6 0xc841a183f08c67 0x18a417580930486 0xa744d64093808e) (w 0x110c4604243854e 0x11cc1cc85330b9e 0x213c432886b0f56 0x1c642bd43f190c2)))) (q (q (q (w 0x18a62b0820d0bfe 0x1722049c0931389 0x19b419646798826 0x1b361db83dc8cdb) (w 0x232c36cc9df0bd5 0x1bce14a80b70892 0x1c6613082c90f81 0x1124465472981da)) (q (w 0x171a4b8c0ab119b 0x77c1274989880e 0x26b60f085f70b5e 0xcba088c11101fd) (w 0x1b641e649c5873a 0x28fe2e78449144b 0x2172521c4490799 0x1d3c32880ff00ba))) (q (q (w 0x42448e4a458daa 0x28a407f4a47820e 0x291652288ae9453 0x2094524c23504bd) (w 0x293620685c69497 0x185c2e24a4f8c36 0x12dc2764a518a1e 0x26a41984a538a16)) (q (w 0x54c4ee49a9879e 0x1b543a786c9079e 0x205c45783ad13ce 0x171c20685bd0906) (w 0x8d439487c10c36 0xf3a36aca5304be 0x1b5252ac0ab1452 0x262236ac2650292)))))))) (q (q (q (q (q (q (q (w 0x292440c4a578c36 0x1c0252cc61b1312 0x99452c4a5b92ca 0x9ac1328a4b0daa) (w 0x292e52b88188dab 0x1b3c43e844907a5 0x19ac25587210bfa 0x21cc0d587ad05f2)) (q (w 0x6040b3809f02a6 0x7444fa825103ca 0x22a410082c30c66 0x13cc430885100ba) (w 0x171c2e28877081a 0x8d40c6861b1312 0x286650c89f494b3 0x29645254a5d846a))) (q (q (w 0xe1252fc6d504ca 0x27d21c2c2351136 0xe1444d80310486 0xefc1fd4243904a) (w 0x298e0a980e294c3 0x299653083fb076e 0x299e17c88f7079d 0x1bfc532840110da)) (q (w 0x19a439087430d9e 0x224427f81ab0cd6 0x7444fa818102ce 0x22a410082c30c66) (w 0x217404f889b031a 0xe14121885d00ba 0x164a121c82501ee 0x9721c2c58f09c2)))) (q (q (q (w 0xe1411281d10586 0x14cc450861d12ee 0xfea270c89b0a62 0x179a534c3ff094a) (w 0x90c43d4a6b8b3a 0x1b54135826514be 0x297e0d089248487 0x18cc11a82511092)) (q (w 0x226c13288250402 0x29144364a6d84d6 0x120c128809f14da 0x18cc3eb80ed0b7a) (w 0x8d444d82010592 0x29b61358265104a 0x28fa537c48311cd 0x23941e64a3f8156))) (q (q (w 0x29b445448e5915e 0x1b541358265104a 0x15c3b44a6d8486 0x26c1e14a7180ba) (w 0x14bc1a388410b6e 0x8d44fa89a30c66 0xaac44f863294e7 0x17f407687d894eb)) (q (w 0x22a416484ab01fe 0x29d452e818903ca 0x186c2e380ab12e2 0xf3c04f825094ef) (w 0x1ec43da82f90c66 0x1c84367865514ee 0x63402e81ab0cd6 0x8d4285815309e6))))) (q (q (q (q (w 0x68c26f8a7302ce 0x171c206819f0b8a 0x29de1d683e30c36 0x3b40d589b101fd) (w 0xb240ad87c714e2 0x29dc3d480ab1152 0x59c0a984f3031a 0x67c2e284df14e6)) (q (w 0xf8c30d85c7081a 0x3fc07687c89363 0x1c8445486550592 0x9440d5809f0cd6) (w 0x21a4427863300ba 0x137c53981671362 0x8d41f1818d033e 0x171c20685c509e6))) (q (q (w 0x54c3d144df8c36 0xbe41d68a548cd7 0x103440a881d102e 0x3b42e285c70a16) (w 0x1e8c3e0876300ae 0x137c0a9814902b6 0x29b402bc2650c36 0x93a121c6d50486)) (q (w 0x1b560e382370312 0x137e52484df14b1 0xfb635c88f507d9 0x13fc17c866d0355) (w 0x74443681811122 0x9441618167124a 0x67c31988a9049e 0xc4c524818d008e)))) (q (q (q (w 0x137c44d823505d6 0x36449d466d80ba 0xf4c22487b9018e 0x11c12f46b9813e) (w 0x26c61c1856e91eb 0x25aa336c26b0cd9 0x19b442e4a598892 0x137e135824309be)) (q (w 0xbe41d683ed0659 0x1034394881d102e 0x171c02b84f30a16 0x90c1898a4b0b8a) (w 0x99426f88250c36 0x20542de805d04d6 0x99426f88251496 0x12dc275405784d6))) (q (q (w 0xfb620385c88487 0xf4226fc7330e39 0xf4605b82950892 0x1c12336c7330e01) (w 0x24fc26147018dea 0x1ca629885f68e3b 0x41403c807b131d 0x1e60988135020e)) (q (w 0x13c203dc5330bd1 0x263e2ae87338626 0x6ac2be832b031a 0xf42195c05b073a) (w 0x97a1e8c6cf0d0e 0x171a2bec3fb09c6 0x29b62098a4b8c36 0x1722539c7210e05)))))) (q (q (q (q (q (w 0x143c2e54a778a16 0x137c35b46178c2e 0x16c1ce83310b02 0x29e60ad875a8d6f) (w 0x29ee29982f90d6e 0x17e453ec5af04a1 0xf3c215809f14ff 0x1ca42644a818792)) (q (w 0x95c12881670b5e 0x2a0e25585f88e53 0x14c4542c4ab0bf9 0x16bc12781670992) (w 0x1b4437a87051506 0x29ec3cd82ab1502 0x1e2c1d6879105f2 0x1e34279850b0f2e))) (q (q (w 0x1714528840d11be 0x16fc24985c71312 0xcac53c4a7b8c36 0x1d0c33486b50e36) (w 0x17f429884c90dfe 0x1e5c54185ab0956 0xcae3c8816b05f2 0xf44334c1530ef5)) (q (w 0x14cc26487030e42 0xbe40b5832b0f36 0x142c3cb878b0f22 0x294420688df09e6) (w 0x16fc24985c70b8a 0xcae53d87830c36 0x169438dc6890495 0x1c0c36889cd0dea)))) (q (q (q (w 0x112405b87210792 0x1c0e0b582f907a2 0x19a2390c19f04b5 0x1c6a334c2890e06) (w 0x96c368822f0dea 0x2dc163819f079e 0xabc14f877b03a2 0xbe4334879b055a)) (q (w 0x1e2c1d6879102d6 0x103446f878d0a16 0xa242e389890b8a 0x186c53d87830656) (w 0x124c2df8a6d0f2a 0x2594398432b80ae 0x19a62e785c10bd6 0x162a38dc2350e41))) (q (q (w 0xb1c38d48df8c3a 0x1e544b2c6330e37 0x1e64133878314f3 0x2a0e45d872c94f7) (w 0x1702334c5b90cd1 0x2a0c1f54a8791c2 0x1c82541c3ad0b82 0x1c6c3c14a89858e)) (q (w 0x2a1c4564a8b84ce 0x2a3e2418a8d8b72 0x2a461338a490f05 0x1702549c23504b5) (w 0x237c3cb4a958e5e 0x139c22487891166 0x31c1ff877b09c6 0x6843c38017077e))))) (q (q (q (q (w 0x1df4241878d08d6 0x59c11a82510592 0x1e440bf81e503be 0x74454889f50302) (w 0x1e0c54587950586 0x12ac1fc48df84ce 0x17f42fb85ad1523 0x10044f44a978c2a)) (q (w 0x1e6c46f878b1533 0x1e344fa81e5152e 0x99c3c1846b0906 0xb0c0e882c90efa) (w 0x5a46fca8b0f2a 0xfe41fe809b11ea 0x2a6e2728994952f 0x23d424383f5002e))) (q (q (w 0x2a763c68a65152e 0x6043c884fd1519 0x1e643ca81d113ea 0x1b444848602953f) (w 0x2a5c3c683ad079a 0x173425584a30f16 0x17f42fb842b08ae 0x27c54f879b0c2a)) (q (w 0x27d412881e502fe 0x1e540e882350f0e 0xb0c46f87990b72 0x2a2c13387830576) (w 0x95a46fc79914f6 0x22a2484c0290056 0x1e64133878311be 0x232a46fc32b00ae)))) (q (q (q (w 0x151c2fb48cb92a6 0x2a2e2fb889e94f7 0x13b20fec1fd1271 0x1cdc2e04939808a) (w 0x1aee35d86f5153f 0xf72541c5bb1505 0x23442c04aa181ae 0xb426c48d18bce)) (q (w 0xf244ef85e69547 0x2a9e2418a82954b 0xcc2554c5b3049d 0xedc5504aab873a) (w 0x18be3178008955b 0x47408f8071148d 0x2abe2e788d080e3 0x2ac625b850909d9))) (q (q (w 0x223a559c05b0661 0x97a55ac50309fa 0x84c3b64ab78342 0x2aee22485ea9573) (w 0x96a55ec18504a5 0x1c6c0e84abf8406 0x2b0e15982a31583 0x94a562c5db1581)) (q (w 0x137c3984a1b9436 0x1cc61448a1289bf 0x97a509c2bb04b5 0x1e5c2fe84ad070a) (w 0x1d6c0e8821303ca 0xb740ad82c3058e 0x82430a82ab049e 0x942256c2350f2a))))))) (q (q (q (q (q (q (w 0x8d43ca8ac792ca 0x5fc5478a9c9593 0x18cc3be81d1049e 0x1c6c15d82c90586) (w 0x1e543c388a904be 0x2a3e3cd8ac9046a 0x2a763ad82130f2d 0x82416e815b0c3a)) (q (w 0x2a3e2568a8e9593 0x27c0c08a670f21 0x1e243c58a1b049e 0x744241878d0802) (w 0xb0c1638a8d0efa 0x29e456482bb0592 0x1cbc3a186cb0dfe 0x16e4256879b0b82))) (q (q (w 0x9ac3ca8235151e 0x56446f81a9034a 0x1de410988a2895b 0x1dac109886a8dff) (w 0x2a3e55c887894f3 0x18743bb82131141 0x2ae610482dd02b6 0x2912564c89b12c9)) (q (w 0x94404f84830b7a 0x21b2522c23501da 0x8d41288a4514be 0x2ae416487d71092) (w 0x185422d85fc948b 0xd2449d84e5132a 0x121c24488f507ea 0x212444d8a9714ca)))) (q (q (q (w 0x1c0426343f584be 0x295407f85a30cae 0x229416b8a8489cb 0x13241c584e08caf) (w 0x1bd435a87050662 0x1ae436586d10e86 0x298a270c2f9046a 0xfd432b84e10022)) (q (w 0xc40f281811122 0xb0c0e88251049e 0x217411a825f1136 0xfd61e28ab9058e) (w 0x9441fd88f51249 0xfd44368401076e 0x8d412f8a4510f6 0xfd656488490f32))) (q (q (w 0x25c405580ed1451 0x1ed443b88690fa6 0xaa43198a750f2a 0x216c109876889c3) (w 0x3b429987d48caf 0x194c38280ff0992 0x1b2c36887430dea 0x1ae61d682f9079e)) (q (w 0x1b2e44782130ee1 0x195c36586b9151d 0x7942fe86ff153a 0x29442858a790312) (w 0x93c04f815b0956 0xb242708a5d04a2 0x1714454871b081a 0xfd430d8a4b1312))))) (q (q (q (q (w 0x6940d381a3046a 0x12b40ac88df0352 0xfd622b83da8353 0x742256c9bb04c1) (w 0x17da270c2ad053e 0x2dc521465783c2 0x7140e582b88d73 0x1b2e25b84e88573)) (q (w 0x2392368c55d09e1 0xb41ee46ff875a 0x212616482608e03 0x2092330c6a50cc1) (w 0x1e6246fc78304d6 0x237c472c26704ca 0x84c528882291bf 0x6a402b815b0ec6))) (q (q (w 0x6a40ac88df0f06 0x6a452888de80af 0xcac0ad8a9d02b2 0x15c13281a911be) (w 0x267c354405782b2 0x216a0d4c303066a 0x136a195c5070a06 0xbe444946a98b56)) (q (w 0x120c456492590be 0x177e29785de932b 0xf0a190c2eb0641 0xba418643c385da) (w 0xc3e174830e861b 0x15ba188c2e90621 0x14a42ac456f8a56 0x156e294855a8ab3)))) (q (q (q (w 0x2ab24cfc2e913e5 0x14ac4d849bb880a 0x22e606788b89363 0x150a2a2c5210a89) (w 0x5840c745438a42 0x63e170830282c3 0xc62181c2e30635 0x57c0b7431985c6)) (q (w 0xc6e291856482df 0x5c225ac5250969 0xacc4d6417182be 0x26562de89948acb) (w 0x23224c8c5291321 0x12041bc48c9868a 0x1ade10986b686f3 0x22272c0ab09c9))) (q (q (w 0x1894004462d8c5a 0x2631580088c4b 0x70a04ac6470129 0x19cc0e1462b8ce2) (w 0x70e33b81c28c8f 0x9ea0fcc67d03f1 0x1af419a427b8d2a 0x19ce35f83348ce3)) (q (w 0xcd233bc6c30669 0x1b1c1bd43358d8a 0x19f6370841e86f7 0x12d220fc6e3083d) (w 0x1be425a46958df6 0x16a639385a8896b 0x9ea0fcc74f03f1 0x1d3c1bd427b8e9e)))))) (q (q (q (q (q (w 0x19f63a7867c86f7 0x107a2d4c7430b51 0x1a9432f441f8dea 0x191635286448cbf) (w 0x18aa04ac6a50129 0x1cec338462b8e76 0x189639e86248ce3 0x19ca323c73d0c8d)) (q (w 0x1cac33246738e7a 0x1a3e395868e8ccb 0x1aaa352c72b0d5d 0x1c4c00446ab8e26) (w 0x70e38981c28013 0x18b2320c6e90c81 0x1ba433b462d8dd2 0x190e35186428cef))) (q (q (w 0x1a6a32dc6a30cb5 0x1a8c349469b8d46 0x1a8e42080168d27 0x5a19fc33f002d) (w 0xba400b42ed85da 0x1abe3f0801685d3 0x5a35ec83f002d 0xbac00b42df85be)) (q (w 0xbbe177801685d7 0x5a19cc339002d 0x1fec00b4345868a 0x1b0e41d80168d7f) (w 0x5a362c82b002d 0x213400b46c7905e 0x1b8e42280168dc3 0x5a374c833002d)))) (q (q (q (w 0x20dc00b46f58f0e 0x1bee40980168df3 0x5a389c767002d 0x541a440178f4e) (w 0x3e0078348802b 0x1a52009c0130691 0x59425a434982ca 0x1a5619d88c8896b)) (q (w 0x1ada1bcc5bd06f1 0xa5438146b78a0a 0x1c9e0b584c88e07 0x1cae28384fd10a9) (w 0x94c50d802b0311 0x4c00a893a8e77 0x13b239ec89b001e 0x79c2fc47438332))) (q (q (w 0x8e4129474f8ab2 0x35435f476782f6 0xc5c3134787818a 0x1e9e1f583e9076a) (w 0x20723f0c17904a5 0x1f1a3fdc82309ea 0x2152409c7cf09f6 0x213a415c4f50a02)) (q (w 0x22ba417c86509f6 0x65c17648338b76 0x1d3c2fa483792ae 0x205427d881c8e9f) (w 0x170426f85809077 0x13aa26fc501073a 0x29cc262483f8332 0x211617883de9083))))) (q (q (q (q (w 0x1b5411b8031049d 0x22f453584c48dab 0xebc4c6484d916e 0x2ac1e948c98762) (w 0x26b61cc8330931b 0x27ce21e80ab1215 0x2852514c9f90661 0xf4c1e4809f0b46)) (q (w 0x29160f28558942b 0x285647c88b71429 0xffa528c3651489 0x100c2e34a5588d6) (w 0xc40f2818894bf 0x17e42d7824f04a2 0x1b541284a638bfa 0x86c0e846d5846e))) (q (q (w 0x11bc4aa421b8446 0xe441cb83348447 0x29ae2ea867c94cb 0xfea542c0c70d8d) (w 0xefc04e4a8f8b5a 0x11dc19a4a978472 0x2994250849f0872 0x2ae6477849a955b)) (q (w 0x2b26216846f0446 0x1f5a565c2c904b9 0x13e44484acd941e 0x10b41e44acf8a06) (w 0x10b4237849a95a3 0x233c45a83cc95a7 0x126c37686eb11f2 0x12ee25d872495ab)))) (q (q (q (w 0x2ab256bc5db0bf1 0x243254aad95a6 0x1de1b180768013 0x180a1b1c0dd07b5) (w 0x13143f54ad9857a 0x27d256dc15f02ca 0x14cc2614add82ce 0xb8417388391096)) (q (w 0x2b862e7807a95bf 0x299234bc6970531 0x10ec4264a658cf6 0x174c2f54ae38a66) (w 0x14cc4df4ae5851e 0x7b40f7860095cf 0xb9417083c895d3 0x7b40f7860695d7))) (q (q (w 0x19c4384854483db 0x1c3633b870c8a8b 0x13122a2c5210a89 0x2405f4aed8a4a) (w 0x2fe53987348013 0xf341e982ff1191 0xaa43dd4aef95d6 0xaac49b4af18556)) (q (w 0x2bd615589f495e7 0x2bde42586131085 0x95612a85af0bf1 0x2be629385230bfd) (w 0xf7a57dc3590985 0xdbc2ff4afd876e 0x2bb257fc477093e 0x282c2f44aed8a42))))))))) (q (q (q (q (q (q (q (q (w 0x2c061c6832e9417 0xba2581c0910011 0xedc1b14b05806a 0x2c1e1cd833086c7) (w 0x1b0a584c4790935 0x2c2e00780150026 0x1b82586c4791519 0x275439b4b0f81be)) (q (w 0x45e09f81169623 0x1322589c2bb0c05 0xa243344b1582ce 0xd341a889ae962f) (w 0x1c46388831a869b 0x2c6629085250985 0x2c6e1ee835f08d1 0x13aa38bc7170635))) (q (q (w 0x1ba258ec569033e 0x21dc00a800f0026 0x2c8616382dc963f 0xcc2591c2c905b9) (w 0x2c9624f897f92fe 0xf224c0c9810941 0x16543024b27875e 0xc7427846058c0e)) (q (w 0xaa406e89368c0f 0x2cae52d84c29653 0xc3a140c2810da9 0x2cb61ed83dd06be) (w 0x17da597c00d0196 0x2ae44564b318bb6 0x2cd623c87d89667 0x2cde4fa8a5d0311)))) (q (q (q (w 0x264c59cc54f0bed 0x173c4cc4b3b83a2 0xc3a59fc479167b 0xf6c1ee835f001e) (w 0x11dc23786769683 0x11dc23786c09687 0x10f40558ad4968b 0x2b461d78ad0968f)) (q (w 0x2d261db840307b5 0x2c92506c5051419 0x37c4d14b4b85e2 0x2d3e17c8b24969b) (w 0x7425a8c43b0935 0x2c925a9c225043a 0x4940714b558736 0xffc2d884ec96af))) (q (q (w 0x2d6e23c8b4696b3 0x17da5aec31f07f5 0x1262528c5af14a2 0x25fc24b4b5f8dda) (w 0x2854144863492ff 0x10ec29989ae8c6b 0x37406f8016935f 0x2d8e2e885e696c3)) (q (w 0xf325b0c0cb16c1 0x126a5b2c49b11f6 0xefc1764b6791fe 0x2dae144899896d3) (w 0x23be24d88ef0bfd 0xa8606e82a104a1 0x2c1a5b6c43b1165 0xd8c3d04b0780b2))))) (q (q (q (q (w 0x2bac41643638ffe 0x5be332816e96df 0x22c2332c361061d 0x22f447c853f05fe) (w 0xb8419488288a7f 0x64412d4b7185c6 0x16544a885c096e7 0x2dd624d89990dde)) (q (w 0x1cda5bbc40b0b8d 0x2dee24d8b7991fe 0x25125bec0d704a1 0x110c4614b7f819e) (w 0x2e0e1cd849e9703 0x1bfa5c2c60d0b8d 0x128c2544b878906 0x2e2630885f48953))) (q (q (w 0x17d25c5c4131709 0xd40c44b8d8a8e 0x24e60218938971f 0x233c368c6d10c09) (w 0x24e25c8c49f0dd6 0x2e4e27d8805096e 0x17ac5cac8bf0939 0x202c2e78295073e)) (q (w 0x18643d08761101e 0x2e5e0a681550c1e 0x2e6612f80430205 0x2e5c3d08443101d) (w 0x1efa5cdc14d0c1e 0x11ac4f44b9d88f2 0x2e7e0ac880312c6 0x2e861ee802d0205)))) (q (q (q (w 0x2e8e24d88ed07d5 0x5644018b9b0b8d 0xedc5d04b9b973e 0x2e860d08260973f) (w 0x203c5d2c60f0b8d 0xc4c1fd8800974f 0x25f42e083290b76 0xe6c24f86ef12a2)) (q (w 0x10ac1ec82f10ffa 0x16e42e04ba989e6 0x2eb637789511757 0xfe44004baf8936) (w 0x2eba5d8c46b08ea 0x1d842798bb11752 0x2ea60a187bf02aa 0x202c1cf8bad093d))) (q (q (w 0x203c16785f89767 0x126c215844304ba 0x170439b8bb591fe 0xedc40085bb08ea) (w 0x13cc5d485ad0b6a 0x5343d081430f7e 0x110c14a8b749753 0x17045bc849e976f)) (q (w 0x203c3098bb29773 0x2ece2798bb1176e 0x2ecc5ddc5b504b9 0x5343d08ba905ae) (w 0x50c3df81550ec2 0xb3c16b85f89753 0x23fc24d842b04ba 0x17045db8737101e)))))) (q (q (q (q (q (w 0x13d44054bb38b76 0x15542a78bbd900a 0x7444ca880f0bee 0xaec16782010586) (w 0x16b4404825d12ae 0xb5c5da87570b6a 0x5343d08bb304ba 0x200423a85b50b5a)) (q (w 0x2ece0a187bf076e 0x11e45dac5cf0db9 0x1574112858a977f 0x135c2ff830b030e) (w 0x12dc2a388cf09aa 0x13ec24f88050dd6 0x5543b087fd0736 0x50c3df84790b72))) (q (q (w 0xe2c11d85909783 0x974130819d0aba 0x23fc3c385ff093e 0x1cb439b83db119e) (w 0x2f045d785c10856 0x11e42dc823f1012 0x2ea45d98bbf101e 0x5343d081430f7e)) (q (w 0x13840ce82608b23 0x20241ed85f90f0e 0x2f061568186833b 0x135426b85f70616) (w 0x13ec40284b70a8e 0x6742158baf0ffa 0x2efc40785910b9a 0x2ea45d98479047e)))) (q (q (q (w 0x50c3df814d0f42 0x16465df880e833b 0x2eac5e1c5010ff9 0xe7c24f86ef12a2) (w 0x2ec40ce8bc59016 0x50c3df81550ec2 0x265c3a8419d9766 0x110c14a88ad0b9e)) (q (w 0x202c2a78592932f 0x47a5e3c38b073e 0x2474122824906ae 0x15842af84c3098a) (w 0x1554405880509ea 0x175c2fb85310a9e 0x180c11185cd0b3a 0x197c45b88cf0c0a))) (q (q (w 0x127437b86ed0dd6 0x74c40387f90fb6 0xd5e2dc8997101e 0x17e43c385af156d) (w 0x2f1c1ab842b07b6 0x16e423c8997101e 0xb4c16382c303a2 0x20240ce82bb059e)) (q (w 0x50c3df8bb31752 0x5343d081550ec2 0x5644018b9b101a 0xd5e5bc85c0833b) (w 0x5543b086131789 0x16440a187bf1762 0x1e843df8bb3033a 0x2e6c406814d0286))))) (q (q (q (q (w 0x1b720cec1591006 0x5343d086b90b3e 0xa542cf89988b23 0x126c37688f90d72) (w 0x23e42c846dd8876 0x10ec24d86ed0b23 0x2e6e0a18b9c8f0f 0x1ffc0ac88030f0e)) (q (w 0xab42564787833a 0x2f0c4054ba99012 0x10845d485f90c26 0xfe41c085af091e) (w 0x170440083fb04ba 0x270c2cc83ab075a 0x1bb437788f912a2 0x5340a187a1145e))) (q (q (w 0x17025d4c8031736 0x2ea44074bb18a02 0x6743ff81590f0e 0x14041cc8bb88f0f) (w 0x171c5cd8b969753 0x1e1c4068ba70876 0x6743ff81591006 0x2dc21e8ad48f0f)) (q (w 0x2ece0a687a1172f 0xaec16487bf08f2 0x1ffc0ac88030f0e 0x143c2e4419d833a) (w 0x2f0e4ab83fa8f0f 0x242a5e2c2f90ff9 0xd5c5174bc785f2 0x179c2ca85c09793)))) (q (q (q (w 0x1bb437788bd12a2 0xaac4b5880e9797 0x2424081496b8512 0x30c490490981a6) (w 0x22f44b589090d7e 0x10f45cd8a2f0dda 0x17042798b929213 0xe6c25086ef12a2)) (q (w 0x40c02f87610ffa 0x28c456a405f8b72 0x10f4484805f013e 0x5343d087ff1736) (w 0x564401819d0fee 0x2d0c2b088ee80bf 0x179c14b85390cea 0x1bb445e8ae50bd6))) (q (q (w 0x24262e7843d155a 0xf344b5809f126d 0x1bb42cc88f9117a 0x1fe43ed8aad1212) (w 0x202a490c43d100e 0x2e9c3ff89210f0e 0x9c434886930d1e 0x5343d0805f101a)) (q (w 0x1fdc0ac880301ee 0x2024561405f833a 0x2e3a138c19d0fee 0x17dc55081e509a6) (w 0x94412b85af0b6a 0x1fdc02f80d704e2 0x35c49b4271833a 0x6743fb805f1243))))))) (q (q (q (q (q (q (w 0x94c5cc8b0492d7 0x238c1f085b50776 0x9c44b585f311c7 0x6743fb805f01ae) (w 0x26642cf8ba284e3 0x1d841cd84a08be7 0x23fc59f87bf0282 0xa242e785eb0e92)) (q (w 0x5644018271101e 0x35c21588e284e3 0x17e0ce87f700be 0x1ff402f827112d5) (w 0x1884353818e80bf 0x9c64e485f0833b 0x1a9e1298a1b0311 0x2472471c5550bf5))) (q (q (w 0x180c1ba85610bae 0x22ec46783e70c0a 0x1fdc0808af292d7 0x22d437688f91386) (w 0xe6424f86eb119e 0xaec16487bf08f2 0x20342808baa9393 0x25444e487ff0822)) (q (w 0x1efc23c849f0dde 0x2bca4e4c3990592 0x2ea2556c7f70cba 0x20044b18ac38b76) (w 0x2d0e2088405101a 0x270c5c7c5990b81 0x1bb437788f912a2 0x22a43fb8b9b092e)))) (q (q (q (w 0x10f44e483990a02 0x200c3fe8b430ffe 0x1bb44b184969727 0x22a43fb89c311f2) (w 0x20342058801075a 0x2d0c3ff843d1726 0x17c0a687a11392 0x56440187fd0732)) (q (w 0x2d0e45487f69393 0x1a4c34785bd1211 0x9bc40087ff0d22 0x1f6c2df840b0822) (w 0x17c07b88070ff2 0x56440189c9101e 0x16e423c8ba884df 0x1a4e16487bf0d1f))) (q (q (w 0x16542f582951685 0x1bbc45e89510b82 0x140434984a10dda 0xe64221826f101a) (w 0x200c4e4880f0ffa 0xf343ff426f82b2 0x9bc0a687a08d27 0x24263d386c084df)) (q (w 0x12dc26a8531137d 0xbc417c88050a16 0x1bb447c88bd0792 0x27261d6843b092e) (w 0x2e4e1cd81550ec1 0xbe41e549c99392 0x10f405b839b100a 0x1e843b085150fee))))) (q (q (q (q (w 0x5340aa85c515e6 0x258c4e4880f0202 0x104430c88010ffe 0x2f042fe43cb8816) (w 0x135426b83d50616 0x13ec4028547096e 0x1bbc4a885c109e6 0x8fc3b0839b093e)) (q (w 0xf2c4068aad02aa 0x8d456343d5878a 0x1e843df8bbf0fee 0x2024080814d0286) (w 0x16ec20a83d5101e 0x202c1e5880d1002 0x200c02f87fd04de 0x197449b43d582b2))) (q (q (w 0x231c12d465d8fee 0xa2414a865c9393 0x125c37688bd0bd6 0x2e4c0a687a10886) (w 0xf54309880f0b9e 0x202c1e58415078a 0x200c02f87fd04de 0x16cc47e43d582b2)) (q (w 0x13ec178825d100a 0x2ebc48782bb09e6 0x10f405b839b1766 0x2bcc3d087610fee) (w 0x2034080814d02aa 0x2dac16e44158796 0x197612e823b16a6 0xc9c2a18b270e19)))) (q (q (q (w 0x179c24b8351071a 0x74c47c88bd11fe 0x74427d87510eae 0xb1c1618a8d115a) (w 0xc9e2e7843b0576 0x152c35f818309ad 0x13ec40284ad0342 0x1c36130880909e6)) (q (w 0x1c342e085910e5d 0x22a42d9823d0fee 0x1054407832704ba 0x1ffc40387f91012) (w 0x202c1e5880d080a 0xf2c40683d50b72 0x17c3fe826f1016 0x200c5cd81591006))) (q (q (w 0x60426b405f82b2 0x22ec457426f8a96 0x150c199831a864f 0xf2e28785c48667) (w 0x131a1eac3ab14a9 0x13aa20ac3cf0492 0x15742c8c4e90126 0x23e445b84148e1b)) (q (w 0x182e30583ca882b 0x135a487cb7b0b81 0x14542e24a55896e 0x142c25b84d4955b) (w 0x2dae2de88ac958f 0xd8e215844306c5 0xfea55fc205157d 0x32c35f4b7b876e)))))) (q (q (q (q (q (w 0x6845294b9381be 0x14c41c5858e9733 0x263617c898c9737 0x1e041348b290fed) (w 0x13d45e54ba780be 0x2e9c3d04bb38a66 0x2e9e21d84430ffe 0x17c3c082691685)) (q (w 0x2f0615b849a9687 0x17f42fb842b0b9a 0xb1c16181d103ca 0x16e45a188090576) (w 0x1e0413487f715ea 0x175c5324b4380be 0x88c301849f0ac2 0x1cdc46788ff0c0a))) (q (q (w 0x201427a85c10e5a 0xb0c0e881d30302 0x202c45482bb058e 0x202457a8b430c26) (w 0x16e440387f90fb6 0x17c3c082690fee 0x2d0e15d8b3294cb 0x29944078ba71571)) (q (w 0x1ff427d83329573 0x1c3c38485c10ae6 0x1bbc323862b12a2 0x266424d81dd04e6) (w 0x22b42ff81f51186 0x203c2e78ba71572 0x16e440387db14ca 0x2e9c4cc4333901a)))) (q (q (q (w 0xa24155880f0b9e 0x203413487f70666 0x1642199c05f0f02 0x2014532c50b096e) (w 0x1a341364ab98aba 0x23bc45681f50c8e 0x233c2df88070fb6 0x230c0ee849b0dd6)) (q (w 0x1a3619985cf1332 0x74452f818113c1 0x290c16382c30ffe 0x27d449b809f04ba) (w 0x16642de8801046a 0x23e4404828f0d1a 0xa24461849b0dda 0xccc3fb85cf1332))) (q (q (w 0x2ca404f8692974f 0x1a32349c599126e 0x1e8434988ad04e6 0x1bb447c87f7174e) (w 0xa2424d86eb119e 0x1972346c5cf1332 0x24742af880b0c32 0xf341e983af06aa)) (q (w 0x1bb447c87f91012 0x266446181dd0936 0x19763ed88070b9e 0x1a4e076805901fd) (w 0x54440087610ffa 0x2e9e02f878114be 0x2ae25e5c40314ed 0x19645d389e10972))))) (q (q (q (q (w 0x19743ff87a10dee 0x774323869d0582 0x7d43ed88071186 0x126c37588cf115a) (w 0xa3412388ef1686 0x173c4cc868d052a 0x29dc4f0465d8666 0x20043ff8a5f0806)) (q (w 0x19742cc85bd079a 0x2664461868d048e 0x126c37688f90666 0x1574532465d8b9e) (w 0x278628585c48d1b 0x3f44bf4ab98c1e 0x24225a1c2f907a6 0xbf417a83150766))) (q (q (w 0x3e419889811746 0x25f437588bb01fa 0xb02484c49b0dde 0x19f447781f504f2) (w 0x1a7c36085d50446 0x3bc18a83e50c4e 0x3fc4c080ed01d2 0x1bac46786f70cb2)) (q (w 0xfa21f2c5bd0936 0xbd41f280fb0646 0x126c37588bb05fa 0x1b021f2c5bd1212) (w 0x168c1d984c30a6a 0x14c18a8ba30f4e 0xf944bf832901f6 0x1ffc52f88010b7a)))) (q (q (q (w 0x1ff440583991686 0x20142e284f30a1e 0x1974407860f1572 0x23e445b88bb12fa) (w 0x126c37686eb0dde 0x1e0440387f90fb6 0x1b021f2c33300be 0x168c20e84c306b2)) (q (w 0x16f41f587a7062a 0x19763078a5e883b 0x10e421f87ff101e 0x132412287f68d3f) (w 0x173c299807b06c6 0x297c201860f101e 0x17fa1b1c333078a 0x167c46489098abe))) (q (q (w 0xd8c3ff83cf0b32 0xca420e88010d3e 0x22f445d88cf12fa 0x13c02988f9116e) (w 0x1bac37780fb01fa 0xe6424f8b250dda 0x1e0440387f90fb6 0x13e1f2833300be)) (q (w 0x13cc027850f1015 0x3bc31740fb8666 0x1b0419a87a701d2 0x17f40f082dc86c7) (w 0x1e8415d82af095a 0x10ac40484310446 0xde41bd41e18b7a 0x233c45d855f062a)))))))) (q (q (q (q (q (q (q (w 0x10bc0f0880e86f3 0x22ec467837906c6 0x202c1cc849f0dd6 0x297c40085bd0a1e) (w 0x1e0440387f90fb6 0xf941a9833300be 0x3ec17c87ff05fa 0x22ec1bc836283c3)) (q (w 0x127c40086eb0b7a 0xf642178399076e 0x18642e1880f1016 0xbf43ff81e10c1e) (w 0x3ec178835305f2 0x1e0440387f90fb6 0xf94215833300be 0xde421f836281f7))) (q (q (w 0x13dc027842f05fa 0x1864407880b0732 0x1f6c45d85c50c1e 0x17c3c088070ff2) (w 0x16f407d83e50666 0xe64311880a809f 0xccc02786eb093e 0x287c407404f81f6)) (q (w 0x200451c87ff0876 0xf9419980fb009e 0x10ec5e587fe809f 0x3ee4f0860f101e) (w 0x233c0f0c68d0bfd 0xe6424f837b8dd6 0x1864407880b0b9e 0x20042de89e10c1e)))) (q (q (q (w 0x13c40283e501f6 0x1bfa027c7fd0666 0x283c3df40fb8b7a 0xb245ce433388f2) (w 0x16d404983fe87cb 0x258c20ec25d04c2 0xf96027846b07ca 0x203413483330fed)) (q (w 0x17c3c0804f07ca 0xcce27d87fc809f 0x2aaa1f2c80912c9 0x2ac07f469f80b2) (w 0x54c3b087a100b2 0x200c02f878102b6 0x120c19348c9809e 0x52446487bf0ca2))) (q (q (w 0xc9e2de804f1006 0x142c40282f91351 0x1efc07683269193 0x20043fe88a90592) (w 0x17c3c0861b1312 0x2b02193c04f1006 0x17e42fe85db03ca 0x22cc3fe496393ea)) (q (w 0x79440283851016 0xb0c16981d10302 0x8d4454871b04be 0x112425789f502ce) (w 0xf942558963101e 0x200c0a987a11012 0x3b45c34385809e 0xe143ff44af9002))))) (q (q (q (q (w 0x22dc5e284c8870b 0x13d429985c10e5e 0xb1c0e88181100a 0x22a40b385b91012) (w 0xf94193880d13ea 0x22ce0768aa6864f 0x202c19382c31151 0xc9e30a861d101e)) (q (w 0x1ffc0278803070a 0x13c1938802870b 0x121c54d43278ffe 0x12bc530825f07f2) (w 0x1e0440485e10892 0x2596027880300be 0x10ac25183f9095d 0x26c4b2880f0bfa))) (q (q (w 0x7940a987a101c6 0xb2416181d10f7e 0x27d41938809058e 0x24dc04f82351432) (w 0x1ffc02f878107ca 0x200c525880d0b72 0x38e4548385009e 0x17f2193c6b3065d)) (q (w 0x23d41fb438588ae 0x120c4008401076e 0x12be027880308d6 0xe144078333151a) (w 0x7944028a4f101a 0xb0c5c981d10302 0x8d44fa8937058e 0x38c1f288090576)))) (q (q (q (w 0x13c40181490f7e 0x13d454643339152 0x7442578181100a 0xb1c16482c30f7e) (w 0x24dc5c988a90576 0x2034405823513ea 0x185430d861d101e 0x20241f280e30666)) (q (w 0xf3a071c04f1006 0x91450543338e3a 0x252453987490992 0x292c40143e58d9e) (w 0x1fdc134880d009e 0x12be02f878101c6 0x1fdc134850f1019 0x171402f878101c6))) (q (q (w 0x203402788030c36 0x1e0407187f704d2 0xf941e747bf80be 0x1ff405882f90a66) (w 0x1ffc2038801075a 0x12bc3df880b149a 0x200c30d85c509e6 0x1fdc134880d009e)) (q (w 0xf9602f878101c6 0x17141f2850b1009 0x203402788030c36 0x1e0407187f704d2) (w 0xe7446443e580be 0xeb40ad876100b2 0x1ff4400880b09e6 0x2e1420387bf0b8a)))))) (q (q (q (q (q (w 0x1ffc05883e5101e 0x9a4406861b149a 0x17c3c080e30fee 0x27ba027c04f1006) (w 0xa2456e405f8562 0xac617c83d281c7 0x11b41f2c3b31745 0x2fc2e044af885e)) (q (w 0x20e427a8adf0ec3 0x232623c8b508f7f 0x66412f49658dda 0x262625b85b69303) (w 0x26a61ec803307b5 0x2c12505c43b15d5 0x293e12b82510472 0x10f41e94a9b87be))) (q (q (w 0x1a3441c4aa78156 0x28843ab89ed0c0a 0x110c27d86688d1b 0xb8c2808a049583) (w 0x13f42634add85c2 0x2d0e0bd825695d7 0xb7a588cb110659 0x1c925c3c015001e)) (q (w 0x269c3594b938b9e 0xb840b58aea934f 0x7940c34aeb85ce 0x2e9e15785fc973b) (w 0x17da5e2c2af0bf1 0x22ec5164bcb855a 0x102c1e488310d92 0x2f3617082e505c6)))) (q (q (q (w 0x2f3e1fc838107f5 0x2e925e8c40307f1 0xd7c1ee4bd38822 0x2c6c1ed4bd587b6) (w 0x2f5e02b87f89637 0x281617082e31409 0x15ba5e8c3b717a1 0x10ec5e64bd9870e)) (q (w 0xb9405883ce979b 0x285c4e64bdb85c2 0x210c3fc8839140a 0x13cc28785130a16) (w 0x17d24e6c2e705c2 0x269250bc30f06c2 0x6f25eec2e505c6 0x109c08a4bdf80c6))) (q (q (w 0x140435d4be18bb6 0x10ac24d46bb95ba 0x2f961cd876497c7 0x1e925f3c4731061) (w 0x20b25f4c0d1052a 0x30c54b4beb879e 0x2e1e0098b86952f 0x2e1a598c5471661)) (q (w 0x12dc26c4b87907a 0xb8c58885c097db 0x12245c34b1185c2 0x16b42fa4bef890e) (w 0x12460a2849097e3 0x1a325f9c0c505bd 0x20b436d89850732 0xb8c20883e71052))))) (q (q (q (q (w 0x1812346c47305ca 0x3545f948f191e2 0x2fd60688b4897e7 0x2fde031806905bd) (w 0x24b606b84051259 0xfe25fcc4fb0b81 0x35c5f54bfb877a 0x2ff618e83fc97d7)) (q (w 0x151c47c8a0b1095 0x2ffe2e088430e5e 0xe041fd85b109d1 0x1d925fecbfd070e) (w 0x28bc1cd87a50296 0x1cdc4ea88ff0652 0x300617082e30b82 0x97c130823b03f9))) (q (q (w 0x1fe40cc81bb037a 0x20b2601c83d0a0e 0x20d42dc8c0107b2 0xfe42358bef0842) (w 0x300c5fe8b87077a 0xef62e488471052 0x117c42582950cd1 0x20441ec87a50856)) (q (w 0xedc4dd83dd01a2 0x23e44b983ce97df 0xb942e0872f12e7 0xef45f7882d05c2) (w 0x20a42e488471806 0xef62e488470b72 0x16cc53d82cf04b9 0x2bdc2a384d50b56)))) (q (q (q (w 0x2c4257bc84b1086 0x2ff602585010b72 0x137428381770ff1 0x7442a58479151a) (w 0xb2416382c30f86 0xb7a602c83d0576 0x8f402184d90056 0x301412e82610b66)) (q (w 0x2bde5fe884315ee 0x97a3b3c0c30ecd 0x6645fb8bfd847a 0x301e28387f9180b) (w 0x2f5a604c23d1301 0xef457b8835180a 0xef62e488471052 0x16c426c8b9d09a9))) (q (q (w 0x2e761de8be68b63 0x1d9424f839b1051 0xf9c45d86eb02aa 0xb941718835173a) (w 0xef61de88310b76 0xef25cec1990375 0x27c5f543bd82b2 0x211a5ebc2e105ca)) (q (w 0x2dc21dec3bd0b92 0x12c4b949f993f2 0xb942e08b110e5e 0x25ce27985b905c2) (w 0xfe42108381170d 0xedc5f783d907f6 0x1d925c3c3bd09e6 0x25cc4164be782ae))))))) (q (q (q (q (q (w 0x29dc42383bd170e 0x99c40849739052 0x2dc41ce8764970f 0x1cdc41a89d502ae) (w 0x55e41485c10d76 0x1aec02d8be71069 0x13cc0ab4b119622 0x14244214157908e)) (q (w 0x211c2dd83bd02ae 0x55e4b9883114ee 0x102c1dec5bd1061 0x16e4423497382ae) (w 0x1a324b9c97317cf 0x160c25688430576 0x20c42e2859103ca 0x142c56384d9106a))) (q (q (w 0x55c41e84130816 0x1fe2346c4b712e6 0x170442181990a06 0x212c2ae854709d6) (w 0x1cb43ab8b6b0c0a 0x269423988bb130a 0x2fae25b82e505c6 0x2bdc35d8c0317fd)) (q (w 0x20c4202882d1052 0x211c4b9815717d6 0x5143e14af78d1a 0x300a0a2ca8d0906) (w 0x5043b24beb980e 0x2dc4241839d0f86 0x1cdc45d89d507ce 0x151c42185c10e5a)))) (q (q (q (w 0x20a45f581451096 0x2bdc41a84091062 0x20f417184ad0576 0x211c4b9815705ca) (w 0x135426c81e50d1a 0x2c444144145896e 0x142428688430ff2 0x1a34423814509e6)) (q (w 0x2c4c130414592e6 0x1a3630c884282af 0xb8c27b89a71409 0x26c23e1c83905ca) (w 0x20a24b9c743157e 0x20a23e1c1450f86 0x1cb42e089a789f6 0xb8c23983e71176))) (q (q (w 0x171a57bc5bb05ca 0x2f344254b118822 0x27644168787143a 0x210c57b88470a1e) (w 0x1f0e0a288390f86 0x1f0c41884050d99 0x2fbe210848e979b 0x11c13083d9026e)) (q (w 0xfec1c08bcd17e6 0x124c20283b707f2 0x1e9209bc7c31062 0x212c29885fb054a) (w 0x282c261842b087a 0x20f447c88b716de 0x2f3641682e705c2 0x212c40889450f49))))) (q (q (q (q (w 0x282c575843d013e 0x23e445b8b6f079e 0xb841728bab0e5e 0x1fe24a2c4fb105a) (w 0x1cba4a2c9450332 0x20445d58415882a 0xb944a2825f046a 0x13ec41682e705c2)) (q (w 0x51441c81371052 0x172427183fa928b 0x984575c25d0b6a 0x27344144b6f8816) (w 0x2ffe04983fa939b 0x16b45028bcd0d69 0x20a4287857d1086 0x96410085c909e6))) (q (q (w 0x25144238b6f0816 0x1f0c41881451072 0x17244e68810828b 0x102c0a2825f046a) (w 0x1f0c4188945108e 0x56441a4137826e 0x115c1ec4137826e 0x80611a8980828b)) (q (w 0x1f0e01680330205 0x10e02180451785 0x1aea4a2c33b091d 0x1d3456e46bb8b76) (w 0x53441a87a50732 0x29dc423882902b2 0x20d435d88308e9b 0x10442078405108e)))) (w 0x35dc8290e9a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,1703885830509216145507382959587332),(7,1053962173398220933),(9,1053962173398220935),(10,1053962173398220947),(11,702641815212294172),(33,118761685328007),(39,1376296),(43,1843241),(47,125906229502109),(56,25942836127355921462632720756362311845709443399697),(59,887303695062114436),(60,3189150858733221330172583010611119795462086660),(61,14020088513050473963580),(73,136902553690209),(74,130869245464505973024653331),(75,102265185853589),(95,3088741),(113,12147204133),(125,3468402264857574031380),(136,1544748417559986184),(139,981886983885512850),(141,29319845686868234897358860),(144,1540282755446104086),(155,13154590787),(162,9335065929974743187652),(171,1720466325308883038),(176,161631296610310),(183,14646949005897947717636),(184,10773348923201055662084),(199,11953940561512800755716),(206,2028429149014349121198275170451460),(212,2150183033198643116711202311913476),(225,14794766160564486242338),(240,115461603283137186337923166),(246,1720439935150202927),(252,124825649438156246720233486),(254,1053947328648847525),(256,1482921),(269,128655344148625),(273,1720439935351873598),(289,130857454837926),(298,77380587498732848476881044),(311,8892375604550803300525),(312,4612172460519632535612),(317,124826092160020613624643610),(320,1130528863346401448),(322,124258908332187),(336,8634035592734449189021),(338,1139539361270186141),(344,12544240884268099248148),(347,1589837746590695486),(348,1135011022027219100),(354,128655679651999),(360,1711436585126035516),(367,80273342496835),(372,108311694327940),(373,109411205955716),(374,116008275722372),(375,124804368744580),(385,1468220762757849094),(390,116561924366468),(391,125358017388676),(392,125358554259588),(396,1468216364308684806),(397,1648379043718479918),(400,117661570228358),(403,15200585535083281694728),(405,131949516365865),(409,267426484283635822124312592404),(410,15053020595190753755202),(412,112709740839044),(415,113809252466820),(418,120406322233476),(420,224307083763778),(422,126034354072506568654069837),(427,194071923441768),(433,31240913386210107012429784649009799789119212298244),(444,124825760262757319745069129),(445,106696891090931124821303390),(450,9445872506202488479932),(478,14362271811),(481,981902380739747986),(485,17181909233),(488,128150748948012475185659933),(490,118210788319315),(498,35666890770370808922169366),(500,1540282755446259734),(502,136904768757975),(503,12618009843414641926169),(504,594280135524861878253524885588),(506,9335065929974743187604),(522,933438225419170410020041424949),(526,1121518367435898977),(527,129661795582611912733114394),(584,8302039255747332259993),(596,1139548159779528892),(598,15705030828),(599,4612217496515839189014),(602,222108060508226),(605,1022575349041144902542183407666),(623,36574359983910064409149457),(624,139103925936302),(626,2109620688359891957056469400207368),(671,15385147562958699274317),(673,13429734148748914294828),(674,307042983687519092713074475052),(684,1080994217999302828),(685,1135039063399170220),(690,1153060604975915181),(695,131957436039342),(702,1049457474863251634),(707,118761685925983),(712,1121527164670066785),(724,15385134061506068627506),(728,70126147096801536703266948),(750,841875394796636959252603879444),(751,138555311210682),(758,3579060210201176481821),(761,309520676712115439533434568726),(770,210014103650366),(771,1071980970558218406),(773,16980582641),(779,136905372737752),(784,14351864145614343290884),(785,16712081640),(786,14499438098204019703812),(787,14647012050793696116740),(788,302093037066762025235068084265),(789,14352044302795457003554),(790,14942159955973048942596),(791,15089733908562725355524),(792,945855437886095507),(793,128655545508014),(794,1032496701269499159556171407428),(795,3481969),(796,11400650838089163833364),(797,3547445),(798,3579091736498750930966),(800,3318031),(801,3350799),(802,3547409),(803,14499618255385133416482),(806,14462382474972792766470),(807,3350807),(811,9445872513896586551469),(812,3547417),(813,3350811),(814,139104932782293),(815,3547421),(816,3547423),(818,130307430326404),(820,563016480854868028),(821,123707138146332),(822,3449189),(823,3547433),(824,14352044320389790793794),(825,14499618272979467206722),(826,14610298719827390726178),(827,14942340130748496445506),(828,136904768757913),(829,15089914065743839068194),(830,124826092304153396034289690),(833,3416373),(834,3579082729299831734292),(837,125350030385157),(838,141303955193923),(839,544997683828957215),(841,84628017435272684597575697),(842,77380587593326035388268757),(843,14314948152665208881180),(845,3350845),(847,99136086640974748669124625),(849,129202415255684),(850,3252551),(851,8412530547011919970436),(852,1130533264211607716),(853,3285317),(855,80273342496803),(859,4169450589554852831249),(860,12544348966810663952413),(861,8449568136600633614403),(862,80273342496875),(863,756685010740740136),(864,14610298737421724516418),(865,1026900988382969956),(866,80273342496840),(867,954843394345042004),(869,130857454837958),(870,972895731307806868),(872,14094330394692675158078),(874,1026924081684324520),(876,1535796200598110268),(878,4612122919273994035229),(880,1134987379439861884),(881,1080944183911415920),(884,963850593599782998),(889,4612235505416387600413),(890,684627416702812184),(892,1008886589873487968),(893,810728206269186100),(895,35666780080896418227863572),(896,7969952822021810364549),(897,309515538334606165947242061853),(901,3285357),(902,1121523865731588193),(904,1783487032539594798),(905,657604719426961424),(907,1837530228068040750),(908,98967186997278),(909,1482927),(910,12581165904211053658180),(911,3023201),(912,12752142511),(914,15237560108916392214578),(915,107598382910851808959569961),(916,7221171720671603667255883295662148),(917,125352446599209),(920,99515734925349),(921,130857051668551),(925,8412530547011919970441),(926,1117012568181407864),(928,106394327319900817979940904),(929,127558517047465),(935,77380587633869427754893516),(944,196270946697320),(947,1031423831812808851),(963,16712081624),(979,65969876167093161302309371872576454660),(991,9298185900393027739715),(993,118760477499525),(994,711649014467035166),(1008,815249400431542405),(1021,8855464075059792781364),(1033,1026907584580100126),(1045,125352446664809),(1047,1026937271394050132),(1049,12618117933655130808342),(1051,116009819324548),(1053,1026919679208005684),(1055,130857454813353),(1056,15680218908594258329636),(1058,990909030103941189),(1060,1360031),(1062,126035128867289459990429732),(1107,99517413433477),(1108,1556661),(1109,846776247090651269),(1110,1720443785051881534),(1111,12618104422856248696854),(1112,114860497212369227316109380),(1113,4464580488033418338329),(1114,210013029818430),(1115,3416421),(1116,99517748977817),(1117,3383639),(1118,3416445),(1119,3121505),(1120,37783433354953239219109968),(1121,4612235516962065334364),(1122,4612235513113774637133),(1123,130857454428326),(1124,1585335794821406751),(1125,36574359943368872609619988),(1126,12544348967910376710164),(1127,3383679),(1128,309521886228293921513503588400),(1129,136904768675993),(1130,8744567407048492089396),(1131,141303955292256),(1132,1121515614495211592),(1133,977347095474798616),(1134,977365239832772680),(1135,136351522684969),(1136,3137913),(1137,9335178527112722612397),(1138,136349642825769),(1139,136347495694366),(1140,277332120402534598015944507438),(1141,10268442654),(1142,2892119),(1143,4501537039220810170460),(1144,495449291633590334),(1145,977365238222078024),(1146,13356122247),(1147,13134550210373355077668),(1148,3416405),(1149,2892117),(1150,9335137996365948010692),(1151,3514721),(1152,1720443785052012638),(1153,3449173),(1154,1720439936224313427),(1155,1153054008510218409),(1156,14093861976347406745679),(1157,3579082728199984545812),(1158,1535780805556273232),(1159,4464643547774856183900),(1160,86871686496284),(1161,689132662241525788),(1162,1053944579265773737),(1163,9150274193224595308596),(1164,9445872508951536042172),(1165,1153060608666992819),(1166,2150158270771006118241827568320546),(1167,11946762375),(1168,117110606307481),(1169,117110606307475),(1170,1135032458745126981),(1171,1458239),(1172,1153060609606779061),(1173,8449599696438547349637),(1174,990910129817165977),(1175,12752068743),(1176,11342700679),(1177,9445872513898734067869),(1178,9335025395928627650708),(1179,12617949332),(1180,127558516547719),(1181,1116972980930379896),(1182,977365239832690760),(1183,2924885),(1184,257522057164249056065618214932),(1185,8855464059666629992472),(1186,1008928925903593630),(1187,12752117929),(1188,3514709),(1189,9297843613625530097688),(1190,98966314942516),(1191,117658012614742),(1192,3449209),(1193,187474853675112),(1194,1720439935150547006),(1195,1728678),(1196,1720439935150309427),(1197,14905446625006743552034),(1198,1044931881915711623),(1199,1044934630963486856),(1200,115465033877619942432948246),(1201,9445872505102641103029),(1202,1873566170973118495),(1203,14020088513049399885853),(1204,136903694803111),(1205,37726326911395888908875659220119012957561662308386),(1206,208915598770236),(1207,1711489362825265212),(1208,12544348967910376710169),(1209,8855513643250043207849),(1210,13134568226422340083780),(1211,140750106255527),(1212,3449175),(1213,3137879),(1214,3449161),(1215,257520848090887012944982867976),(1216,1458345),(1217,31435650401713008532832264),(1218,3514711),(1219,623994323983129723818510745796),(1220,137454323122354),(1221,5608458756888971116553),(1222,102762421323924269040902169),(1223,124255954919495),(1224,76171182140357687318487176),(1225,1139539361270243502),(1226,1720443782971244575),(1227,37783285731459402226376733),(1228,4612235510914550038588),(1229,4612235510914415722556),(1230,5111761502069798697521240633606277),(1231,125358554259621),(1232,13134635782615975370788),(1233,12148048020),(1234,1540284404713799750),(1235,66527500738627),(1236,990910679573217413),(1237,436899747228958790),(1238,99136086640987943144554504),(1239,1032479775865302696979031826500),(1240,131957435981998),(1241,1932097572764876880),(1242,103366241001619),(1243,137454121820307),(1244,139100368904339),(1245,968391031027835033),(1246,139100368904325),(1247,208915598770268),(1248,137454121795765),(1249,12544222866021097578525),(1250,99136086640974748803276808),(1251,1585329197751713865),(1252,130857454518438),(1253,4612235516962065317968),(1255,187473242865756),(1256,1585329197751697481),(1257,3579091739247999762454),(1258,3514697),(1259,1585329197751713809),(1260,136904768659609),(1261,12544240884268099321929),(1262,810733700538114069),(1263,3121493),(1264,17181909221),(1265,1080989263283986504),(1266,117658348167263),(1267,1026919676791791668),(1268,122060287959253),(1269,14020088513049064480837),(1270,99136086627470547662479430),(1271,125906699329709),(1272,99136086609449551411879944),(1273,3579051200253008257049),(1274,12617949348),(1275,6641476438213530296372),(1276,468427693735149635),(1277,15772049460),(1278,1053944578930188455),(1279,99136086609449551411879961),(1280,77682671415708311308050484),(1281,309512818251412942844479176724),(1282,12101573076292473528387),(1283,37783433354950489835978772),(1284,11207770152),(1285,1531292599292960835),(1286,1080989261941514281),(1287,1482911),(1288,12147990676),(1289,11946737727),(1290,1032498818955718821412696924228),(1291,77380587633862830148067460),(1292,103366241173637),(1293,99517749108884),(1294,139104932995304),(1295,16980582632),(1296,3481929),(1297,79172421296209),(1298,37783433282889047305846804),(1299,9335097462319832473764),(1300,31435650392705809278074888),(1301,12544222866021097775172),(1302,1540284404713824326),(1303,1585320401457291293),(1304,1482815),(1305,14020088513050473963612),(1306,116558500888604),(1307,8560320698775009263749),(1308,136904768676053),(1309,9187523500379407564884),(1310,14020088513050473570349),(1311,4612068869479717904409),(1312,12986944728738600427593),(1313,12544348966810663755796),(1314,1080994217999302821),(1315,17613853160286055090968586459025743899),(1316,1482918),(1317,16711950552),(1318,140754200305877),(1319,887312492832915590),(1320,633901773527669423647929819301),(1321,136904567210150),(1322,129757943210148),(1323,16711950551),(1324,1711436583582269469),(1325,3121509),(1326,12617949317),(1327,140754200223957),(1328,118761685827731),(1329,77380587534779238151790760),(1330,136905171443809),(1331,881516070503235676836121051156),(1332,123709488251078),(1333,15237433993832704917530),(1334,16711950489),(1335,1116958684728778839),(1336,79167588868105),(1337,3481957),(1338,103915996954748),(1339,16711983320),(1340,8855391997672062066729),(1341,9445872513900143747260),(1342,138001327235220),(1343,9445872497403912167572),(1344,841876607301413200737071677508),(1345,4464580491881843695638),(1346,64079746868077093224218708),(1347,210564597858408),(1348,1458351),(1349,9445858995404277252220),(1350,563016480854884414),(1351,138003206561990),(1352,1013431976781865170),(1353,12752167078),(1354,228706539716712),(1355,968373436022988947),(1356,123709958054101),(1357,66498779337639292866560134),(1358,8855121781692070961176),(1359,235303609483368),(1360,7969952822025031950489),(1361,8560320698771720708229),(1362,37783433354950489835978820),(1363,12544222866020157857817),(1364,124807187701924),(1365,99136086640974748669059080),(1366,140754200436965),(1367,37783101313563760603562032),(1368,132506520699046),(1369,99135754491495030840434705),(1370,1080989263015518249),(1371,1458311),(1372,16980582629),(1373,14020088513048594579485),(1374,1031423832416747653),(1375,16040476847),(1376,37783396429939892998864925),(1377,4464621025928227250249),(1378,1139548710138978476),(1379,136905037226180),(1380,531478088451268670),(1381,1458335),(1382,136351589531678),(1383,1117018059497611305),(1384,1531277205727518788),(1385,193520556793941),(1386,3579091739247865479188),(1387,1153060607593251003),(1388,14093861976346131390495),(1389,1603406818918072355),(1391,13135216812939207835715),(1392,1711436585461653564),(1393,1032479775865302696979031826468),(1394,1711436584052023325),(1395,1711436585461653596),(1396,1720442135784071215),(1397,1121515068901015719),(1398,1603340298196131876),(1399,56494340006368608041272482465790869508),(1400,103915996545052),(1401,16980025492),(1402,16980025508),(1403,544991086759305283),(1404,210014640627806),(1405,107598235323386772811522116),(1406,990910129817288852),(1407,14094897806461060784207),(1408,99135754568059523376398344),(1409,1703885830509216145508482672541700),(1410,108312969494662),(1411,99135754568056224505602065),(1412,193520556802079),(1413,8634103167071704154212),(1414,4612231011163414446111),(1415,76170185763930494244798588),(1416,140754200207513),(1417,1720480069204230238),(1418,13134824933800324931652),(1419,851249057170784348),(1420,1603340298196131908),(1421,623989487689483388551901184148),(1422,132506722255023),(1423,981902380337037398),(1424,140750106263727),(1425,140750106263711),(1426,31435650401713008532815880),(1427,1531274456948449348),(1428,14295670941),(1429,14056905430107817787460),(1430,8412688192243149996164),(1431,8412688192243150266515),(1432,9445872508951535780027),(1433,4612217496516040556606),(1434,1134993975838253151),(1435,1026924081281597608),(1436,9445872513900143411373),(1437,633901773896662859063968047278),(1438,563003286044246076),(1439,563003285909766175),(1440,579424855201029313284707827860),(1441,1031427680908943508),(1442,14610298741271156064322),(1443,3579091735398031007769),(1444,1121517267924459668),(1445,59543433975688664711766024),(1446,117110136406149),(1447,257522057127396101964918497288),(1448,1585335794821480533),(1449,132506856145073),(1450,31435650401709159906156552),(1451,8154415727273508487300),(1452,1044957173770666150),(1453,3579051190354920579097),(1454,118761685926023),(1455,1873550777609060432),(1456,959366236432547868),(1457,1711436585126035547),(1458,3579091739247865643028),(1459,235851754487900),(1460,118211661054084),(1461,1720443783441211454),(1462,37783101282034714451451940),(1464,180326886932547),(1465,104465551450281),(1466,37783396443450693290524732),(1467,140754200223897),(1468,3088737),(1469,118761685950662),(1470,959370086871089305),(1471,139100368904345),(1472,4612235516962065334301),(1473,1585320401457192977),(1474,139104932864216),(1475,98964167221289),(1476,9335178533710866424028),(1477,139104932864153),(1478,9445872513900143747292),(1479,206716307046483),(1480,68311614466530608119676990),(1481,15237573619715274326066),(1482,1715924790651093072),(1483,3579091735398031204381),(1484,136904567210119),(1485,9445818464103182475345),(1486,127554691563656),(1487,7969961830870668181637),(1488,1556615),(1489,35666890770370808653692950),(1490,16980582616),(1491,1153060608667254941),(1492,4464643552722658508873),(1493,25233924200),(1494,23690420328),(1495,544992736026804316),(1496,1693419988264558665),(1497,13023964332520402362460),(1498,563003286043926557),(1499,37783396443450693290205213),(1500,4464643547774856183888),(1501,1728702),(1502,8855464068462723014696),(1503,563003283292282909),(1504,4501537032073783246910),(1505,118761685827750),(1506,1153060609606779037),(1507,30528956027997586645917716),(1508,36574359943371621858451485),(1509,1153060609606910125),(1511,118761685926095),(1512,136904097587413),(1513,139104932765849),(1514,972894631594926228),(1515,1531323389377159235),(1516,131957436178606),(1517,1531270607046877209),(1518,188022998622275),(1519,8560081976655523029127),(1520,1139548704904274066),(1521,193528878342238),(1522,648571678091714627),(1523,16643973187),(1524,64380945269270627127631925),(1525,8559978367471720144963),(1526,127558718357668),(1527,1008928926910234782),(1528,1153060608667254995),(1529,959350843269759043),(1530,9187469458837173674137),(1531,761192459464155203),(1532,1693419988264460361),(1533,122060489294039),(1534,1360019),(1535,9187451444438462947425),(1536,3103508286515361675190193881686083),(1540,1384595)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2668260,get4 s2668260 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2668260 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x211c41885bb0f7d 0x1efa3a6c411080a 0x2fa440849cd8b72 0x10ac1de892d1692) (w 0x14cc2ca807b0bce 0x2fcc1dd8bd4877b 0x4dc0d0830f05be 0x97c1178b9295bb)) (q (w 0x29cc3a383bd15ba 0x27642798adf0dfa 0x1d343e189cd108e 0x178409b82e705ca) (w 0x27621dec6bb1072 0x16cc12f46bb8a36 0x20445db87a48e9b 0x1d924e6c0d701a2))) (q (q (w 0x12c035882916aa 0x269c23589cd0206 0x20c420283b707f2 0x211c0ac883515ee) (w 0xef442182e10d76 0x1aee30c8b1080d7 0x101441a8af71061 0x55403749a7881e)) (q (w 0x27363e181030086 0x1fe44e680d7170d 0x20c44d3813700d6 0x1aec41a884715ee) (w 0x1ae1de884302b2 0x27e24d3c51513b1 0x1e943b284430736 0x5640a68155106a)))) (q (q (q (w 0x13cc5f547659052 0x269c423876513f3 0x20e441483bd1086 0x35c579406b80d6) (w 0x5545f28834877b 0x27540ac882916e2 0x1d962dc85c10e6e 0x212c3b28bd3108d)) (q (w 0x27e4414406b80d6 0x1ac27989d9108e 0x1d9628989d880d7 0x269e3e18a770621) (w 0x210a56ec06b026e 0x282c502884b0c16 0x2b74209884b906a 0x1ac41689d51292))) (q (q (w 0x2b7c4214a0b9052 0x2e2c2098a770c2e 0x1c145ee88350c2f 0x185c4254a0b9416) (w 0x22dc47c806b105a 0x282c36d8a210dae 0x102c4d346179052 0x1ac09b86171062)) (q (w 0x20c65ce87f88c2f 0xc444cf84ff005a 0x20a427981371072 0x20c2425c06b0c2e) (w 0x135c2c188430a0a 0x12dc279802d006a 0x8ec10281d08b07 0x6640bb825f04c2))))) (q (q (q (q (w 0x14143464831907a 0xd8426b88310ff2 0x12dc2e28583061a 0x20d4414884b14ca) (w 0x185c2798add0826 0x30022c1c06b026e 0x27541e48b71092a 0x1704397873711f2)) (q (w 0x1ac41682e105ca 0x160c423882913f2 0x185e2c188470b72 0x185e30b80571069) (w 0x20c411e8bf70375 0x1fe40cc84eb04be 0x143430bc4b70c2e 0x8d45eb82528d1b))) (q (q (w 0x99c35a881111f2 0x210c02b8835140a 0x1a343fc85091052 0x4dc30b84f309a2) (w 0x2f9a268c583108e 0x267c4d146178b06 0x1ac26883110066 0x185c2e04137826e)) (q (w 0x160c423882909f6 0x204420a84d11072 0xb9c17082e5026e 0x211c41484fb105a) (w 0x1ac26888390b06 0xf04087809c80d7 0x3c00a86c6821f 0x1b1a09bc8690026)))) (q (q (q (w 0x2da2188c0c301a6 0xf061fe83f9063e 0x30606080cd0d8d 0x93a066c1ff0add) (w 0x245211bc17b046e 0x273c4e14415842e 0x173c46144d1887a 0xd40c345838876)) (q (w 0x1a3625b87428c2f 0x1fe611a80dd04a5 0x20a621d85cf11dd 0x20c615786130bf9) (w 0x210e05280b90c5d 0x3c00980150de9 0x32c318484b8f2a 0xa40da46318776))) (q (q (w 0xa544b349158062 0xa4c2f549678b9e 0x1a36286868c933f 0x1fa24d3c36b0631) (w 0x2e944b184ab16b6 0x31c3cf82bb0c1e 0x32c3f280c30efe 0x264c1288a5d0d5e)) (q (w 0x1ef411a87ef0e36 0x8d412f81a10592 0x66412d49639152 0x27e61638b72939f) (w 0x281638d87ef0c65 0x1f9422181a116c1 0x23fc3a38b510bce 0x11e456d870514e6)))))) (q (q (q (q (q (w 0x1fc43f4853309f2 0x6643ed86190c36 0xb243de825104be 0x7440c087eb0b9e) (w 0x1fbc38d88a90586 0x1fd411a8a05049e 0x10ec3f24a0b92c6 0x1f9c52b8a5f0fd2)) (q (w 0x233c3a389950bce 0xaec56d86fd14e6 0x6042e782c90f7a 0x1c6c45482c303a2) (w 0x8d4502824f0fde 0x171427989630fea 0x143c3f84add9416 0x6043f58add0a66))) (q (q (w 0x93c38d82c303a2 0x17144b187f5046a 0x1fbc50288a91416 0x28162088aa092c7) (w 0x14cc56d8a5b0bcd 0x37c3f04a0b8fd6 0x296e17c84c68fc3 0x1f8c56ec16502be)) (q (w 0x13cc2e0872f116e 0x14343f54adf8b72 0x1aba56fc7e515be 0x251a57bc0c301a6) (w 0x67c1214b55858e 0x97c0d08af68487 0x9ac3bf8633126e 0x258c3f982350fde)))) (q (q (q (w 0x258e38d82010fb6 0x10f457bc47915a9 0x2dbe48283ea96d3 0x3c00980150d5d) (w 0x2dce0c08a2696e3 0x2e1e2fd842b092d 0x95a5cec173036d 0xd841864bb781a6)) (q (w 0x173c23985fe979b 0x1a403186ae97af 0x13ec31a8a9497bb 0x14cc56d463585f2) (w 0xa7411b4a958fd6 0x92c14a879e97cb 0x57c0b1809f01a2 0xf6a5f3c9630fba))) (q (q (w 0x22f4208896f92de 0x25ba5f4c68317ce 0x25be3418be7117a 0x2ee428084fb0a85) (w 0x19c4385838d08e2 0x110c05e86490c96 0xd644b7840f0fd2 0x2fa43f985e90bd6)) (q (w 0x57c00380030496 0x1f943f687df0382 0x3dc1d988bd0d06 0x1f742d483ab0fc6) (w 0xe0b1816512c6 0x1e27583830641 0x97c034823d0d5d 0x8a428881bc817b))))) (q (q (q (q (w 0xd660a6879e8383 0x258c3ee8003052a 0x282c1bd84968007 0x18dc2ae857886f7) (w 0x2b6c0f0875514ca 0x1796239837b0bca 0x1fac56d85330fe1 0x192e27985190a36)) (q (w 0x27c07e8b4b07bd 0x17941bd824b0856 0xeac45b868302be 0x5944b187dd0b52) (w 0xdee239839902c6 0xc8406689390379 0x12dc0cc868d0706 0xdec27b87eb14ca))) (q (q (w 0x171430c87f107c6 0x1f7413287db0c96 0x1fa21bdc8b712c6 0x192c2e4837b081a) (w 0x258c3ee82650fb6 0x2f5a1bdc7e3116e 0x1c3a145e58aba 0x192e13487f2800f)) (q (w 0x258c3ee87e506f6 0xe2e780030efe 0x1fa43de8bbf0f3d 0x1f740ac8143029a) (w 0x9a43bf837b92c6 0xf6a341c9630fba 0x282c392842b0756 0x1bf431d8be70b9e)))) (q (q (q (w 0x27642858a950e0e 0x1fcc208816502c6 0x1fc2383c7e50d06 0x1a0c3f987070d76) (w 0x143c31146bb8fca 0x1c1e34187f30c47 0x1bb4385c473093d 0x172420687e90732)) (q (w 0x1a0c3f980030fc6 0x1f7e38387f10fca 0x1fb628982650fb5 0x1f7c4b7c9630fba) (w 0x1a0c3f986bb0efe 0x258c13287dc8d77 0x1fac2f28a648fbf 0x1fa438387f109ee))) (q (q (w 0xc3a885c9081a 0x13cc3f286830fe6 0x96a001c7e30d76 0x664130440d8476) (w 0x1e7c23a86dc8bcb 0x50c0a687e90f7a 0x1aee4b187dd02b2 0xa5405b84491405)) (q (w 0x258c3ee815f02c6 0x1aee35d80028e0f 0x280e289861b0b89 0x99421d87db0fd2) (w 0x2c41d686c9079a 0x58c5c989630fba 0x1aec3bf83ad02ca 0x1aec3bf864b0006))))))) (q (q (q (q (q (q (w 0x1f72001c9630fba 0x1fa235dc96304d2 0xf343cf843d02b2 0x258c3ee8247029a) (w 0x13ec3b08adc848f 0x2e343f587e30ec3 0x2dc3cf4b4b8c22 0x1f74215845d079a)) (q (w 0xa24125445d92c6 0x170439c863b0bf2 0x1f740af81630a02 0x2d2c3f887e312c6) (w 0x2dc00187f50b9a 0x1c9430a89630fba 0xeb422e816502c6 0x156222ec0030fea))) (q (q (w 0xd620f4c36703d2 0xd9e35d877f08ba 0xd6222ec2670fb5 0x1dfc1b387e91386) (w 0x258c3ee83ad0d76 0x91c12543678fe6 0x9a43bf815f02c6 0xd62123c9630fba)) (q (w 0x9a43bf8247016e 0x1a044b187dd075a 0x28ba123c7f306ce 0x50c3f487bd08ea) (w 0x1dfc0a6879f02b2 0x1bb44b187dd04d2 0x91e3f9824711f2 0x2e2c1b3c96f0efd)))) (q (q (q (w 0x1a244a489c30fd2 0xabc3cf80b70496 0xeb40af81630512 0x2b6a340c9630fba) (w 0x1f6c367851914e6 0x1f740588265079a 0x125a344c4f312c6 0x1e7e1cc86bb88e6)) (q (w 0x1dfc5c587e90fc6 0x17dc21585310d12 0x143c3f883ad0bf2 0x1faa344c5c50d02) (w 0x1bf428587e315ba 0x5940b185cd0e4a 0x142c56d416389e6 0x14c434486ed116e))) (q (q (w 0x13cc34081630bee 0x1fd412383ad0b8a 0x144c2e241638006 0x91c307816282cb) (w 0x1fd20b1c0030fea 0x1f92123c003143e 0xc3fa816317a6 0x58c3f6877e82c7)) (q (w 0x58e12389630fba 0x91e3f584f515b5 0x23d45ef823b0829 0x143427583830642) (w 0x1fbc34684b70332 0x1dfc13387db07c6 0x1f740b187f304d2 0x15d45c3468192c6))))) (q (q (q (q (w 0x180c30284e10b9a 0x11cc13082bb058e 0x23fc12385310332 0x1cb439b88b7119e) (w 0x1fac27a85c10e5e 0x99c3ed87ef0d02 0x9a43bf81590fd2 0xc3fa89630fba)) (q (w 0x2f2001c1630fe6 0x14440cc81bd17be 0x1dfc00187f10452 0x1fcc13382690fb6) (w 0x16f44b187dd02c6 0x2f6469877e8007 0x58e30c851b0b89 0x172c20582650efd))) (q (q (w 0x1f6c30c80030fce 0x143c4b187dd02c6 0x13a40ca8bd8848f 0xc51c87e6832b) (w 0x1a063ef87db0a26 0x1a26001865d0fcd 0x1a1c539850b1529 0x1a1e27982470fe2)) (q (w 0x10ac50585191399 0x1a1c5f383dd07b6 0x13cc34487f50b9e 0x100c1db82470fe2) (w 0x1a043bf80030fce 0x1a06340877f13b2 0x173c21d850b1415 0x183c30d87f50fd2)))) (q (q (q (w 0x1f9427982470fe2 0x2ddc3f346878d02 0xd9e1b386870006 0x26c4343c2c704c1) (w 0x12dc0cc87430b22 0x1f8c3fa8b6d0fd6 0x1714203860f0fd2 0xc3f3815f0b92)) (q (w 0x1f6c1b382470fe2 0x2f434087e50fbe 0x2f61b380030fce 0x15ba0afc7ef16e1) (w 0xc744638247858e 0x6645e1825f04c2 0x1f7405e864a86cf 0x9a43bf464b92c6))) (q (q (w 0x7945ee81b48d03 0x13840e884150bee 0xb1c16185af047a 0x1f6c0cc826104be) (w 0x1fbc325877f04ce 0x2f43f989630fba 0x2f43f986830fea 0xd6638383588d13)) (q (w 0x6dc11e802b0d5d 0x66418f825f037a 0x33400187e70d1a 0x664286831d09d6) (w 0x1d843f584b70d1a 0x1f6c34486130b72 0x1f8c20287e504ce 0x2f43f982690efe)))))) (q (q (q (q (q (w 0xc3f389630fba 0x1c1c1ac87f48e0f 0xc3f384050fca 0x2f43f982690efe) (w 0xd9a1acc9630fba 0x1f9c1bd87f50c26 0x1a041ac86890006 0x258c3ee80bd0fe6)) (q (w 0x11445e7815e86cf 0xedc1ac83db17aa 0x982001c0030fce 0x1abc0cb815f85ae) (w 0x192c3bf80d5018a 0x1fcc56f86890006 0x1a0c3f94003817a 0xd9c00187f5017a))) (q (q (w 0x1f7405e87f308ba 0x1ac3c2400392c6 0x2f617384b480d7 0x1aa173c2e70691) (w 0x35c188434997b6 0xd66134806a8623 0x14fa1b3c4510d29 0x16ec465437b888a)) (q (w 0xde6240837888bb 0x2cba25ac5bd16dd 0x16f45eb453f8776 0xd361a7834c8c97) (w 0xfea1bcc38f06f1 0x2bd2340ca61106e 0x10e419a468382e6 0x29f44994689885a)))) (q (q (q (w 0x1a5623180dd056a 0x1abe538898b0f11 0x16742d184bd1549 0x676001819c897b) (w 0x17f228dc51b1439 0x210c344470786c2 0x1d8600189db079e 0x9c61cc853304e1)) (q (w 0xac39d806305d9 0xeac422473b8b6a 0x1cb445d83e70652 0x1e423bfc73713aa) (w 0x2c2a3c2c26b077a 0xacc2fe47bd911a 0x19dc05e47db8a9e 0x18c0cb81ba8fbb))) (q (q (w 0x17045bc84a08fbf 0xbd429a84c28fc7 0x4ec08a47e58b46 0x27ac1e441158272) (w 0x1f9e45e88f9088a 0xc31086490175 0x1f8611a87e08fd3 0x1f8a3f5c443167d)) (q (w 0x11a41ef47ed8736 0x1fbe19c834505d2 0x216a3f8c30f07bd 0x1fce415888f09f6) (w 0x1ed444d844316e9 0x64c279863314ea 0xb640da81bf13ca 0x16d43f780630286))))) (q (q (q (q (w 0x35c3b3817b04a6 0xa2420884050fc2 0x226a3fac2a90556 0x216444f87b51582) (w 0xaac1448411111a 0x64c130482b8552 0xaa415588370fde 0x1fd43f0882b0c66)) (q (w 0x1fc2415c0d7059e 0x18c4089833b0846 0x35c0a1882b0776 0x1fd4154829d0fc2) (w 0x35c39d87ee8c63 0x35c31889368e77 0x64e0c981b48c63 0x220c4908b550c65))) (q (q (w 0x268403d46318c62 0x6f45ef873a8fe3 0x5ec15482ab0fc2 0x18c416c817b0a7e) (w 0x10540c981d08e77 0x2c6c3f7834700c6 0xa7415485b50472 0x95c12982a70556)) (q (w 0x64e31887e101ae 0x35c0c981af0205 0x6cc08141af8c62 0x64c0d789210e76) (w 0x1da20c9c0d70c62 0xe641cf88590436 0xe7c1cd885a835f 0x3c00a87128367)))) (q (q (q (w 0x22ba318c7730026 0x1664484473b91da 0x10040a247ef8b3e 0xd5429b891c8feb) (w 0x20ae00184c7098a 0x20de2ea847b0bfd 0x232e07684830969 0x11f6076847d07d5)) (q (w 0x126a476c6b10631 0x1e21a7c49f069e 0xc52340798006 0x1c600180709213) (w 0x1892310c0030c41 0xc31746258006 0x189e00186268c5f 0x256a316c0030c59))) (q (q (w 0xc33d49218006 0x19d600186748cf7 0x191a315c0030c55 0xc0e146478006) (w 0x1e9e00187a68387 0x2472499c00315dd 0xc004491d8006 0x256e0018b028013)) (q (w 0xd8a4b1c00312d5 0xc42143638006 0x166e2cd89588007 0x210e3cc840510f5) (w 0x210c20184110f19 0x2566031895c9087 0x1e2a4b5c199009d 0x97a4b7c8610816)))))))) (q (q (q (q (q (q (q (w 0xec099498b918e 0x18b4490403b8262 0x273628985c89343 0x25be2df884312dd) (w 0x12dc0cc850d09d5 0x217c1cd877893d7 0x21741cc88a09417 0x97a523c517143b)) (q (w 0x29c62d785db13fa 0x15fa53ec4071709 0x10b45b24a958732 0x11cc3024aa588da) (w 0x3c00986f89583 0xcd256dc883002a 0xc541944add8c5e 0xefc1fc4adf871a))) (q (q (w 0x2c0e2a3859295df 0x10ac21d85fb0f35 0x1c1e1af87069617 0x17dc2fe85d908cd) (w 0x6f401581b6965f 0x2dbe2d785f49697 0x15e25b8c8df009d 0x233c2af85ff06da)) (q (w 0x2de639a86370e5a 0x16e4240831507cd 0xc5c00182e6970f 0x1936312864c85cf) (w 0x2e4e0cd831f09d9 0xc6a5dcc5bd0445 0xbcc56e4bd783de 0x2f6e0b58b6c97b3)))) (q (q (q (w 0x17144f08513166d 0x2f7616682d50392 0x16f424180ed07d5 0x22ec16487d317cf) (w 0x2b1c4464be98d92 0x2fa41e782f105f2 0x104c42c884b0162 0x14a41a38343067a)) (q (w 0x2f6c44f4be9875a 0x225c42c88090bee 0x16443de850f0a26 0xcf4295852f14ca) (w 0x14b429483470686 0x101c5f4887697d7 0x20225f4cbeb1106 0x1714425851304ca))) (q (q (w 0xcf45f488691622 0xb3416a83470686 0xb542e38bdd1042 0x2fa60cc84f097bb) (w 0xc825f5c2671011 0x14ac41f4bf3808a 0x16e426f483f8a5a 0x20fc28687bd0a66)) (q (w 0x18c45ee889b0412 0xcf41a38343044e 0x2a2c114889710b2 0xb5416685290a5e) (w 0x137e5ee889b17d6 0x14ac275804709d1 0x23d427840478a5a 0x18c6296852b0342))))) (q (q (q (q (w 0x9442db809b0d45 0x1a8e296852f1432 0x137c41082cd0c62 0x18c63528318859b) (w 0x8d41664a8b8d82 0x17da166c4df1042 0x226a26fc5290a5e 0x9ac4044bdd84ce)) (q (w 0x3006134882097ef 0x137a601c2671041 0x30160e6889f14ea 0x14b429783b70b6d) (w 0x96a605c235180f 0xb6c2e349fb93f6 0x7241328821166e 0xb6e28988090a16))) (q (q (w 0x14cc3da844311a1 0x301459b82a90b9e 0x99456d8821035e 0x73c0e4820900ae) (w 0x1ef4287889709e6 0xd0c19e83470a16 0xb6c2e185131012 0xc841f68882835f)) (q (w 0x6bc27480470b22 0x11e29683430a56 0x27ea0d7c62f11d9 0x9ac404819904d2) (w 0x212c023889b039f 0xb341a38343067a 0x19e42c88ada808f 0x14a429785f48413)))) (q (q (q (w 0x135c30b84d485b7 0x226c41f8bea87db 0xd0c19e852b0412 0x826023852d068e) (w 0x72428781550459 0x20245ee8047039a 0x6c413040478412 0x11e1668209008e)) (q (w 0x11c41082cd1151 0x6c602b804e808f 0x8261448a5914e9 0x1fd2116c0c50205) (w 0xedc4d442cd876e 0x73c3ca47f588ae 0x23b64ab83f8839f 0x27ee0eb81dd0989))) (q (q (w 0x227a52cc1f51239 0xb6e215843b05b6 0x17462e884330bcd 0x220a5eec83f1011) (w 0x14b4295861b0b22 0x104c233452b8b8a 0xcf61a3833d1622 0x14b623983991365)) (q (w 0xbe44ed84bd0e39 0x21a416d83ad16da 0x13cc5bb8b1110ee 0x216428788970a66) (w 0xbf419842db8a56 0x22ec1bc897d06c6 0x20f428f873f0e8a 0x5343da44bd8b7a)))))) (q (q (q (q (q (w 0x14cc23988c10886 0x26ce2e788590732 0x10ac21d892d10d1 0x5543b98213155e) (w 0x9442da83da97d7 0x1acc4ff4c0d81ba 0xa3448e8379062a 0xa2460688210526)) (q (w 0x21a43da84bd00f6 0x10ec2178443087e 0x11cc31488c10856 0x13cc41e851f0b7a) (w 0x173c1cc85330a56 0x2f6c44b44bd80ba 0x144c287880910b2 0x9943ca451f8a56))) (q (q (w 0xabc5d28821067a 0x227c60284df0bea 0x144c40485290a5e 0xb6c446433d8a56) (w 0x144c0d888830a16 0x1ed216dc33d0a56 0xaa413884df8886 0x9944108b370512)) (q (w 0x72419e82db0f2a 0x2164285888d1012 0x6c4441850f112e 0x98216dc52b0a26) (w 0x123c1fd82c90126 0x147c43483b713d2 0x26cc43b8beb1042 0x202427983470686)))) (q (q (q (w 0x144c0d888830732 0x227c29985c310b2 0x142c44682db0c1e 0xcf6295850f112e) (w 0xa24434843b04e1 0x21dc11a8b37180e 0x1e5413284bd1042 0x170c307889f067a)) (q (w 0x216444b888305b6 0x143c40481b1111a 0x14ac0e485130a16 0x14dc29a891c8393) (w 0x179c4ef89da84e3 0xcf62888bf685b7 0x2fda1a1c4790fa5 0xd1e0e4889b107e))) (q (q (w 0x19a225ec43b0c69 0x226c14482a909be 0xcf41a344df8392 0x1e540e4889b112e) (w 0xbe42198b26867b 0x147e3158708868f 0x14ae1b587ef07cd 0x1e522e1c05d0661)) (q (w 0x18a60e4889b17ee 0x1c2607480ef0c5d 0x1fbe2e9828d0bd1 0x300241ec4f3107d) (w 0x72444d8615180a 0x20fe44f88830f2a 0x19d241ec83d0c51 0x73c44d488d8ac2))))) (q (q (q (q (w 0x20fa0e7c2bb0392 0x20f40e4889b151a 0x10ac48741cf839e 0x208453a85fb0b72) (w 0x14bc44f883d04d2 0x226c0e78529039a 0x126a294c7950392 0x2ca43da852f8886)) (q (w 0x1cdc47f8b5110d2 0x72444d85bb0b82 0x2dd414486a2907f 0x302c48f88690876) (w 0x208411a883f10ee 0x73c294883d04d2 0x18a43ca81c91136 0x8d448f86a2839f))) (q (q (w 0x734134882114ea 0x18a43ca81c91136 0xaa410487b48a53 0x247c43486a3039a) (w 0x73631482351816 0x1f4a104c5330af1 0x18a60e784830292 0x170439788bd0399)) (q (w 0x16e441e82691042 0x7360e4889b0f2a 0x7360e6862910ed 0x11e426f8b230fa5) (w 0x20f40e688830c3e 0x14a42f082691042 0x1e5419e8571039e 0x11e0e4889b008e)))) (q (q (q (w 0xf820e6c3ad0fcd 0x36c49541cf805a 0x220c0ac8046867b 0xe6c0aa877289bf) (w 0x11c26f849f10b2 0x226a023c73711fe 0x226c2e081c90b72 0x1602023c0470392)) (q (w 0xe6424b452983ba 0x18a617c88f68c3f 0x11c26f8a0f0685 0x20240e4889b1806) (w 0x1a8e16485e48687 0x137c02384790fa6 0x10144f440478686 0x226c28388588687))) (q (q (w 0x13cc5ee80470392 0x31c3614047808e 0x2bec1e441c981b2 0x175439242ff85fe) (w 0x1dce135804e89bf 0x1e562fd85cd0bfd 0x1f322e9c5d30bd1 0x224a3dac13f02a6)) (q (w 0x70c34c47d395e6 0xdd454541c38536 0x68406186f88537 0x8d449b825f1432) (w 0xbec18a8adc8d33 0x79414d87948fcf 0x2bd44de829b8312 0x1dec57884b900d6))))))) (q (q (q (q (q (q (w 0x10421587830f36 0x1e5621e843b085a 0x1d72404c2351171 0x20f60a6882182aa) (w 0x112444482ab0d31 0x117411a88b90f5e 0x1a663b9881b0f1e 0x2bd411a8a190535)) (q (w 0x2bc43ca814d0f76 0x10b421584b900d6 0x2be421e843b0872 0x5343d1429b8082) (w 0xa6c41fcb710f2b 0x233c1e783e705f2 0x1cbc39688f91176 0x16ec2df85c11506))) (q (q (w 0x1a6421e8773075a 0x2b1214dc45d00ae 0x2a742c04859808e 0x21de0d084ec90d3) (w 0x2c2c266c4cd099e 0x26f457a86f510b2 0x1e6c3bd805f1372 0x10ec21e8af10f22)) (q (w 0x133e0a687b080bf 0x5c42c84cd0bf5 0x2bd450c80c30302 0xc4c11a8b7f15e6) (w 0x133440487ba899b 0xf9c189805f099e 0x16ec2e0872d1176 0x2bc42158773075a)))) (q (q (q (w 0x1a6414d843b087a 0x2c4c12e405f80ae 0xb1c0e8429b8b9a 0x1336023825d0586) (w 0x16fc21e805f107d 0x17e22e80570d32 0x17f412a85311629 0x10d42238adc84ab)) (q (w 0x149439240b5816a 0x2bc449b46998a4e 0x82e10586749013 0x2bcc4448a311519) (w 0x17c04f8057107f 0x175c56c4859847e 0xdd42ea83349107 0x13c244bc6050c06))) (q (q (w 0xb9c26f489b8ad2 0xeb417c82f30fce 0x99c40d42e7814a 0x1e0a26fc85900ae) (w 0xdac24f485995e6 0x175c1398602913f 0x26ce44f868891ef 0x193c34449ff95f2)) (q (w 0x220c2ff80f506ea 0x10457c806b0bae 0x2be403589b28baf 0x202640488269367) (w 0x7b60f681f30355 0xc6253ac0810265 0x18140f68a751706 0xc6641e885883db))))) (q (q (q (q (w 0x4bc490820f0115 0x19cc35681ed057e 0x10457c806b0cee 0x3d44048319113e) (w 0x190c32d864f021a 0x10e421d85d71366 0x7c01283c915a2 0x2443f4801b004e)) (q (w 0x99c02f8a2f013e 0x233c47f83e70082 0x198432288f91176 0x1cbc39687370cde) (w 0x137c2e08a830e72 0x1dcc03583ad0b76 0x1aac18a818e803f 0x113437286e70ce2))) (q (q (w 0xc543ee402586a6 0x22e05e872480bf 0x3d6108820d0ce9 0x43622284330d81) (w 0x1f9a097c20f0415 0x7a0c7c2f3062e 0x120c47541ed88e6 0x7c3b981ed0f1e)) (q (w 0x1844411401f80ae 0x16ac26a41ed9036 0x28e05180b48417 0x6ba05ac50909a9) (w 0x2d2107c027031e 0x11c0e840b5896e 0xb1602382c483a3 0x12b218cc0471339)))) (q (q (q (w 0x11c152444d808e 0x12b60238986854b 0x7f226fc0470c65 0x11c27041fd808e) (w 0x175e023899289c3 0x86a007c047001d 0x11c009421b808e 0x5602380148027)) (q (w 0x2d02319c0471675 0x11c1504643808e 0x193e0238b528543 0x27f220ac0470829) (w 0x11c538465b808e 0x1ac048864c808f 0x1ab626f82568d57 0x1b963c781490ef9))) (q (q (w 0x5643d746e791d6 0x28443d747dd829a 0x7e0d1801e8fcf 0x17c23f4c00f0df5) (w 0x1eba2f8c84d0e62 0x20263c78731829a 0x1a5a25dc5e30975 0x28c1e745e38c56)) (q (w 0x25608280948147 0x170439788bd0be1 0x5243ce45f18a66 0x137a34bc7b50f5e) (w 0x4c3f447b58322 0x152c26b47e9802a 0x227e28b883d82ee 0x2fb2488c1431221)))))) (q (q (q (q (q (w 0x2dc3c149878a1a 0x1e424c9c9dd0ef6 0x13224cec81d0162 0x5ec4c349b38a66) (w 0x86411081d093bb 0x27f60bd89f48433 0x28462dd835716a1 0x243a355c0b90d55)) (q (w 0x4c00b4a718b76 0x1bd253ac00f002a 0x2b163bd80c701b2 0xeb418a818f0145) (w 0x1a3443f40a3886a 0x256119809495b3 0x1d0a56ec2c303a1 0x2842578c9810b66))) (q (q (w 0x7c0274afb88e6 0x216642c879a9617 0xd3c384836b0669 0x11cc057849f15a6) (w 0x2bec42c436b85c6 0x11cc541809f06d6 0x22ec4d2873711fe 0xeb42dd85c10e5a)) (q (w 0x1c261008b0a86d7 0x1e0c074818f1029 0xb8c2398a830e12 0xf3c39688bb134a) (w 0xeb41b583cd085a 0x16ec2e0872f11f2 0x2b4e11a84cc86d7 0x1f0257dc5b304b5)))) (q (q (q (w 0x1eea58ac81b0292 0x12ec0454b2795e6 0x233c47b85d304ee 0x63c545408b8b9e) (w 0x7d402082c101e2 0xdd417086770d42 0x22ec1f388cf0bfe 0x19dc04583ad0b76)) (q (w 0xf9c2ff82e106ea 0x22f445d88cf079e 0x1cb4222843311f2 0x170422e8a830e5e) (w 0x16ec1d685cf151a 0x9de1558a7e8117 0x1f0225dc1531325 0x206c3c181491166))) (q (q (w 0x1c921b5c36b0e12 0x1a8c3e0405f80be 0x174e3848b0b0906 0x29c4508843d164d) (w 0x1c260ac883f029a 0x1d7447f8b830f51 0x29c42e0843d0e6e 0x1d760a681550b76)) (q (w 0x24bc41fc2c715b9 0x1d7437c88890d06 0x27c06180d30116 0xdac58581590e12) (w 0x10f4538408b8ba6 0x22c4a6814d0f46 0x2f62045c36b0ba6 0x1a343c8436b85f6))))) (q (q (q (q (w 0x1c262b086008ba7 0xeb42e7843300bd 0x27aa02fc2e30b76 0x1e3a3aec68d1362) (w 0x11cc47548b384d2 0x8cc02f48eb8906 0x17e17c82e1031e 0x1bd2119c2690115)) (q (w 0x15842bd499384d2 0x28460a4878e8af7 0x120c23982330dc9 0x189c086423391d6) (w 0xf3c1e480a50172 0x43402f86308dcb 0x1b942e781cd0866 0x104467890106ea))) (q (q (w 0xd6447c88bb07ce 0x268202fc3ad0b76 0x267c47b80a50172 0x7d402f8669079a) (w 0x233c1f389010082 0x1cb447c88bd1176 0x17041ac8a830e5e 0x16ec1d685cf151a)) (q (w 0x2bc202fc2330116 0x27fc39841cd8a22 0x2dc05c80410c5e 0x23fc1e783e7014a) (w 0x1cdc47c88bb119e 0x1704541872f0e5a 0x8cc04585bb075a 0x18c60ac80f700d6)))) (q (q (q (w 0x1cbc47c84bb079d 0x8fc2dd83ad0b82 0x12ea372c6310116 0x18bc4ff44bb847e) (w 0xf9c05280b90082 0x22ec46788ff079e 0x1cbc396873711f2 0xeb42e083591506)) (q (w 0xd66119808b0b76 0x18c41ac86e51165 0x17540ab43598116 0x124c17080250332) (w 0x55e2a3820a804b 0x1b9a105cb8d0a2e 0x10d4051836301e2 0xbec17c8b87004a))) (q (q (w 0x104249835305c2 0x961d685bb07ce 0x94051c2690f11 0x1cb447c88bb119e) (w 0x16ec2e08a830e5e 0xd6402f82330116 0x62c0db402582b2 0x3c4488405f9696)) (q (w 0x2b64216843d031e 0x941ac82e105f2 0x1cb445d83e70626 0x2a0c1d685bb0b82) (w 0x270c429418f8466 0x18be0a687a8886b 0x1cbc47c818f086a 0x22c2dd83ad0b82))))))))) (q (q (q (q (q (q (q (q (w 0xd8c2e9418f804a 0x2e1c1898ad9085a 0xbe42dd83ad07ce 0xd4e1a982e105f6) (w 0x10d6114861305b9 0x1ea4076813f0f8d 0x20cc429843d0f12 0x170439688bb06a6)) (q (w 0xd640c780250b76 0x16ec4a940258466 0x1684096867c831f 0x2e1c173836b112e) (w 0x233c05283c905e6 0x22ec1f380410006 0x4b61d683cd0b76 0x1aac096814f0f51))) (q (q (w 0x1cb445d83e70082 0x1ac11985c11506 0xf3405b85bb04d2 0x22c01283ad031e) (w 0x29c405b8730831f 0x8cc0c7808b08ba 0x269c24b418f804a 0x1ac409684bb0f1e)) (q (w 0xf9c02080030d56 0x1cdc47c88bb11fe 0x2a0c22e872f0e5a 0x9a403582330b82) (w 0xeb42dd808b004a 0x9600f804f031e 0x233c30082bb139d 0x149c2dd85c10e5a)))) (q (q (q (w 0x1cbc2d4822f0a46 0x170429283ad0a4e 0x16ec012801f100e 0x961348792803f) (w 0x1e62045c9b109d5 0x15fa096c7b90156 0x286c266418f8e3e 0x7742f14233846a)) (q (w 0xd4e20b8ba485cf 0x137a1acc60f02c9 0xdac1e7445d93f2 0xf3c17c885c8977) (w 0x11722d4c6d711f2 0x2fcc0de445d846a 0xe0c0e882210ba7 0x231c3a182051362))) (q (q (w 0x8ec2d982610a26 0x20941f1822184be 0x18c60cc801f0402 0xf8c110c1990441) (w 0x1ac60bb8a268d57 0xc9a372c0631275 0x2172193c379062a 0x18445c646e793a2)) (q (w 0x151c28b84d68c23 0x20ce2aa81d08e63 0x8dc5548a2703a1 0x6ec0df81fb0bae) (w 0x8de5e684d683f7 0x1244258489789b2 0x17d419b833b06ba 0x24fc54044918e9e))))) (q (q (q (q (w 0x23ec4ed47298e52 0x23ae47d879e9167 0x5ec0fd48fb93b6 0x15ee574857a83f7) (w 0x136426b80331799 0x1c7638e83c8927f 0x20aa4a9c4751745 0x1acc56f499f8b3a)) (q (w 0xabc3d149a786f2 0x289e18684ac93ff 0xbba53fc5190b89 0x7ec398806900c6) (w 0x7ee0bd87670a2e 0x2a02233c42108cd 0x2aa449f4a8385f2 0x22440bd85171686))) (q (q (w 0xaac1e2885d1506 0x1c7617c871c9507 0x2aa6227845b0fd1 0x231c1c182190ba5) (w 0x6644c081cd0476 0x14441c1c3e30433 0x2b6604f8332918f 0x27b22cac5951331)) (q (w 0x23d417546b58d6a 0x664343875c9333 0x2b760ac88868d0f 0x6644e44adf803e) (w 0xf8c1108ade9617 0xafc2af891c95bf 0x28f44ca85ff1106 0x111421988bd0eae)))) (q (q (q (w 0x22bc37f86d7130a 0x10ce2e780b10906 0x10ca51fc295147d 0x54c3dc4b2781da) (w 0xeb43cc8a3f1677 0x2d0630d8631003e 0x16f451f8b270d2d 0x20d43c78619110a)) (q (w 0xeb456f8b41110e 0x229234bc631003e 0x1a5e00f869711ae 0x11cc0a686dd0f71) (w 0x1a5c3188799114a 0x11cc5a846dd803e 0x2c41e688f90dda 0x1b741d688a50876))) (q (q (w 0x1a5e34b801f0c62 0x281a28fc51f0a85 0xeb42e7864b0aea 0x233c37684970876) (w 0x150e1e686c911f2 0x150a34bc6ab0d2d 0x150e239843b075a 0x1bcc36ec14d0f71)) (q (w 0x243251fc7990b9e 0x1ee43bb89c30736 0x28fa56fc14d02aa 0x24341e64a3f803e) (w 0x229451f8630921b 0x112459d4a3f803e 0x1f5c076848301f6 0x2c9e058801f0292)))))) (q (q (q (q (q (w 0x179c24b855d1735 0x1d242e784730c96 0x233c47c86ed1292 0xeb405883cd0d92) (w 0x8a459388870876 0x229434b801f0c62 0x10ca593ca3f003e 0x228407688470b7a)) (q (w 0x7c0a487d7114a 0x10ce5938631147e 0x22842198543110d 0x18c451f80b1164e) (w 0x592219c01f114a 0x24720b2c4330d2e 0x1cec4eb443382da 0x2dc0a787b88d2f))) (q (q (w 0x59430a8886829f 0x134436e473b803e 0x1a8c3eb8475147f 0x7c318873b075a) (w 0x2562593c01f0f32 0x221a16ac92f05aa 0x5944acc61508e6 0xeb42d44b3b803e)) (q (w 0x2c459d85bd115e 0x16a600f8b270c62 0x3b45a0c13f0fad 0x13443dc85a916a7) (w 0x18c459d8b270e76 0x6a22d4c01f075a 0x127c00e83990722 0x23e437583cf01fe)))) (q (q (q (w 0x1b7c36b88bb0cb2 0x22844578439085a 0x211c30985bd01f6 0x2d4c00ec3ad0162) (w 0x1cec26887b90b52 0x18c41d68b271676 0x18c20d4c01f02ca 0x7c4438799029e)) (q (w 0x25042d2824a829f 0x221c0ac8798885b 0x1b422d4c473003e 0x98415d89810b66) (w 0x233c1f381990626 0xbe41e786c91176 0x7c42e85bd075a 0x28fa0a7c14f0b52))) (q (q (w 0x53c00f86d1875a 0x7c3cc86310b52 0x18442d58730829f 0x16a40bb80468b53) (w 0x1622023c5471712 0x116c39e83a10ace 0x145c2a38047089e 0x7c443801f0d0e)) (q (w 0x5940a788910352 0x8a45814047803e 0xe2c523839f1142 0x23e423a86ed0932) (w 0x270c21e87d70eee 0x5343dc814302aa 0x53c4488047075a 0x7c0b286310f32))))) (q (q (q (q (w 0x16442e40478352 0x1b7c32c80ff029f 0x18c405885bd115e 0x11c076815b0eee) (w 0x7c0a487d70906 0x14402c819c8743 0x23e407f83cf009a 0x1b7c36b8659012a)) (q (w 0x16f407d88af088e 0x13607680b1075a 0x14600f83a1110d 0x1bb424c839b10b9) (w 0x1ee44e1843d11f2 0xeb40a3813f0eee 0x20fc16e409588e6 0xe86114854f033b))) (q (q (w 0x17f2223c5bd0d2d 0x111c21588a10742 0x5443bb85bd0dfe 0x3ea223c473055e) (w 0x3b422387b9087a 0x2c423980950fae 0x6a40238051012b 0x11e0b28631003e)) (q (w 0xc5c19440518d56 0xde41a484ba82cb 0x127c37686eb11f2 0x6a61d68aa50732) (w 0x23e451081650ec1 0xbe41d686d70db6 0x15e438f849e82cb 0x1e045c588028693)))) (q (q (q (w 0x116e4f087b0888f 0x2e941e28057082d 0x125a25dc78107c6 0x1bb43cf45899166) (w 0x1d8400188f90d12 0x269c0b289a5062e 0xe17c83ad0732 0x143c001814d0f6d)) (q (w 0xe05b862f0b8a 0xc0b2c14d08b5 0x1ac02884bb016e 0x14425d80b70fba) (w 0x1ea421e8b648007 0x116e23983ad029a 0x2aca2d4c05b1555 0x16bc14d46318736))) (q (q (w 0x14c414485f70537 0x18ec0b58727085a 0x29cc36488cf0da6 0x10b617c83cf0d9e) (w 0x1bb4216850f0e81 0xeb417c83cf11f2 0x116c23985c50b7a 0xeb447583cc885b)) (q (w 0x143c285888e8d13 0x10b40b2843d0d12 0x1dba0b2c5c508b6 0x1b3c51085a902aa) (w 0x21fc44282f9079e 0x142c2878b8b10a6 0x17140018165088e 0xe02884bb075a))))))) (q (q (q (q (q (q (w 0x27c20b2c1090cf9 0x2bcc40a442d80b6 0x116e02b881a888f 0x1e245d28101088d) (w 0x12ac20b44478006 0x12ee3c18277174a 0x1e52344c3ad11f5 0x20744118689087a)) (q (w 0x294412846979036 0x1a5e34b827704ae 0x1a5a369c2f90e51 0x142c5c585c50a1e) (w 0x143c41146978b8a 0x142c40d881d0d12 0xaac3d1881b087a 0x17145c58697055e))) (q (q (w 0x12ee1f183c50976 0x142c15584ab14c5 0xf8c5d285c5082e 0x4045d244ab8f06) (w 0xf1422384bb0956 0xe307800300a2 0xdaa223c265009d 0x6c41a942e185c2)) (q (w 0x3dc02883e3078a 0x10843f440038006 0xcce17c833280a3 0x222c36982f915b1) (w 0x149429083ad0a16 0x90434c86fc86d7 0x222c17c83331632 0xeb442b850b0b7a)))) (q (q (q (w 0x183c2e285250a42 0xdac42b42418006 0x207c155860f0b8a 0x742001c0030482) (w 0x13cc50f42418ada 0x284c2cd40038006 0x153c1624333845e 0x111a1b5c5f705ba)) (q (w 0xab438344ab8346 0x135c01a8617061a 0x12dc2a3850909aa 0x149623986d08977) (w 0xab430bc83f0899 0x7c29287988d13 0x68449d45258006 0x8d406980c304be))) (q (q (w 0x1e64292882515e6 0x1ee2292c003003e 0x1a660a68697887a 0x15c44346d195be) (w 0x7c023880d0a4a 0xc42e45258006 0x11cc1d686d08da7 0x2bd40c084cc8da3)) (q (w 0x157c4cf46db846a 0x220c30286030ac2 0x15dc41b8a8a8dbf 0x1bb424b83970a56) (w 0x23e402088bb119e 0x270c2f686ff0d92 0x11cc2de83ad016e 0x6c4443452b887a))))) (q (q (q (q (w 0x23e41cf8b5e8aef 0x1b4456e45ed88ea 0x2282368c0030f32 0x1b4a37fc89109ee) (w 0x2dcc56946d18da2 0x804406471f896e 0x1c7e279871f159e 0x614394c7070619)) (q (w 0x151c26b84d50e77 0x141444888a1096e 0x12623a0c4f309fe 0x55437687770736) (w 0x10f44508a8311f2 0x50c44389e50e3e 0x1ee43a0880d02b2 0xeb41f183c5029a))) (q (q (w 0x5ec49f471f8556 0x22443a0c4b71686 0x13cc28284f7101a 0x2284309871e8ec3) (w 0x209415586d30ec2 0xc1e287990da2 0x85c16e46d18a4a 0x1dbe3ae883f0e3f)) (q (w 0x2ef2447c267009d 0xcac3fe48eb956a 0x1e8428187b68657 0x23ee44786d08f43) (w 0x103620a82d30819 0x13cc4a0c199037a 0x27ac11e8abe933f 0x1a43f986c50eba)))) (q (q (q (w 0x23ec1c1899f00c6 0x149427986d10f12 0x267e20a81bc91f7 0x21fa4d3c15910a5) (w 0x1fda4f8c88509ea 0x83a509c81d09fa 0x18145648a8106ea 0x10404888f9119e)) (q (w 0x26ac5b286ed0dd6 0xeb42398ba30936 0xb7415d89a70b76 0x1b54531864f0856) (w 0x1cec40a40919426 0x12dc2a384d709aa 0x1ac1e287890122 0x23ec368852509e6))) (q (q (w 0x1e0428187968123 0x208c28187f6841f 0x28fe04f8af2934f 0x11cc1d68a4796ca) (w 0x2a06281804e94a3 0x5343d0843d14a1 0x2a040ac88848f43 0x24410789a70f42)) (q (w 0x24647d86d10a4a 0x151c32785690b15 0xaac50989a709c2 0x14942798091053e) (w 0xe0a048c8fb0da2 0x244292820f89e6 0x12dc358876e8707 0x1e8627987fb0edf)))))) (q (q (q (q (q (w 0x1ac420a865b036d 0x1fee25b8be502f6 0xeb43db843d148d 0x2d9404f87d2934f) (w 0x269c27a87b1087a 0x27c42f083ad08e6 0x1fec4a18159029a 0x1b441c184f30f42)) (q (w 0x246292809111f6 0x23ec04882ab1029 0x1354155873a8123 0x12dc2a384bb09ae) (w 0xe0e279880b100a 0x151c0be872909a9 0x1fca25dc4b70e62 0xe0c279820f0ede))) (q (q (w 0xf14283850109f6 0x1b4429280910d12 0x1494309832a8123 0x18ba107c0910da2) (w 0x184c42d88530a56 0x1fca195c8150c2a 0x1ac3c4832b0ff6 0x83c04886130da2)) (q (w 0x185a107c52509e6 0x202c195c4b70d62 0x83c28385010fe6 0x13cc36880910c26) (w 0x83e42b80918a4a 0x222c30986890975 0x140427d8807112a 0x7c279820f0a0e)))) (q (q (q (w 0xc1e280911132 0x47c03980708123 0x1ce0ff824280e3 0x29ba045c08b09d9) (w 0x3b43eb41ff88e6 0x10ac2b280fb1646 0x3ee57a8a630312 0x1a0c107c83f04b5)) (q (w 0x237a121c2350332 0xc048852581ee 0x18be341883e8a57 0x17a358c2691029) (w 0x1ac4048405f8322 0x90c3fe46b18da6 0x1b4c04886b104d6 0x13dc10c88a08d63))) (q (q (w 0x226402384f307c6 0x1ddc241804c8da3 0x54c0ad88e70f72 0x20343688095110e) (w 0xc42388250a56 0x1382026c6b10122 0x8a425d858b0ad2 0x178441d882311aa)) (q (w 0x13ec1c1826909e6 0x13400f85070a02 0x1363588091078a 0x7407780e90351) (w 0x1494406804709ee 0x256445088870162 0x2440018899104a 0x13430a86130d62))))) (q (q (q (q (w 0x1cc2b685d2803b 0x1d0c3ae89eb0332 0x1fcc279880b096e 0x7400f85070a02) (w 0x1ac41f1804d0c26 0x136598864e803b 0x286436d81ff01f5 0x2440d18235147e)) (q (w 0x256001801d0556 0x7404a82431019 0x44445740958006 0x28fc50787d701da) (w 0x11a07dc5bd00ba 0x228407d880d0ec2 0x226404a861312b2 0x1ac40488003078a))) (q (q (w 0xe0a001c01d0556 0x140428383c50486 0x202a023c01f09f6 0x11c30987f30e82) (w 0x7c283850109e6 0xf1400e82ab0006 0x153c0e840038d62 0x11e2848a54803b)) (q (w 0x20ca048c2c50899 0x11942fa40958bb6 0x299440e40fb8aa6 0x2542fe41118aba) (w 0x1da04ac2a50bf2 0x344060402f805e 0x30620087f480ef 0x20da068c1191221)))) (q (q (q (w 0x13dc3f241a98b7a 0x8b6202822c83ff 0x11f2152c5b91201 0x1ac32643838766) (w 0x11f62dd83e688cb 0x16a20d7c2e3035d 0x11e44eb44bb8a0a 0x14ae1718a8a8a4b)) (q (w 0xe82138c52104e1 0xe3c19343a18c26 0x8662888218864f 0x258a1c7caed1055) (w 0x2c33245698b7a 0x16d41ef84d31536 0x118c12885af0bf6 0xad615a80dd04ae))) (q (q (w 0x254a269c60d1499 0x13d42f845d381da 0x183617c83ce8be3 0x17e42fe85db0039) (w 0x19363058822803b 0x15b41908205125d 0x1ac64f5868d0eba 0x1b520d7c55f035d)) (q (w 0x2dc40a42a38546 0x1cac3fe46d18f52 0x1b4c27d88048da7 0x16cc12e46d38e56) (w 0x11c0f183ec8db7 0xaec3024047896e 0x13bc2d9855d04c6 0x233c4d2831309da)))))))) (q (q (q (q (q (q (w 0x1e22394c4731176 0x1cc63c8872b89f6 0x1cee2eb8ad703a1 0x1d723a0c5ab0bf1) (w 0x140440a4761840a 0x13fc40e476f9046 0x17643a747a18fee 0x63e0c7849e8fa7)) (q (w 0xeee06483bb1269 0x23454a81f70105 0x51c31f87630426 0x3b407487c10c4e) (w 0x1964322863701fe 0xc5437b86f105fa 0x260c24f8b25062e 0xe6402e84f91022))) (q (q (w 0x193440e8473102a 0x134c40d40e984ca 0xc0748447102e 0x199a074c04f1572) (w 0xddc0b080830c82 0x10b40d5803d03e2 0x1d6c3578a9d011a 0xe64282877d028e)) (q (w 0x118c5d3403d8f2e 0x9c41d98a6a8107 0x16f42b088831212 0x114422f884b06d2) (w 0x233c3c9806b0856 0x20c3bd85350a6e 0x586001878b0a62 0x242413884310239)))) (q (q (q (w 0xde42b082891106 0x1dec0b085fd0b7a 0x14c429b85350106 0x1e4c035818f0b02) (w 0x1bdc32f80030f16 0x1bc431b86eb119e 0x5861cc8473093e 0x19d431680f10f4d)) (q (w 0xbf42de88831242 0x8444c18b25062e 0xf40b081a7041a 0x191445d88cf12fa) (w 0x1bdc37586ef0cde 0x1e440b58473093e 0x1e3c28283990a16 0x134c3c485c50f2e))) (q (q (w 0x1e4c3c5860f0c16 0x3a403587830f02 0x2962074cb710006 0x67c0e8416186ea) (w 0x26a407083da831f 0x7c62ec83b9136e 0x1cf20fbc5bf16e1 0x12d21bbc45108be)) (q (w 0x13bc45d88cf0aba 0x18f424f83130dd6 0x664003442d88e6 0x8a41d08592800f) (w 0x13be1cc885c8743 0x10b41c583a11439 0x1a320c3590332 0x267c02f8061096e))))) (q (q (q (q (w 0xa7c27082d902ba 0x66432082af055a 0xf8c1ac86a3110e 0x2284277842c80bf) (w 0x221c0cc805f0c26 0xe0c1b1405f86b2 0x132426385350b2e 0x1ddc11381b502ce)) (q (w 0x12c02c80530646 0x196445b88bb01fe 0x1bdc37686eb062a 0x22441cc849f0c7a) (w 0x144428688a110ba 0x11d4076805f09e6 0x66444386a30fae 0x17e1ac88471132))) (q (q (w 0x1d042d7897309d5 0x251a14fc1990bf2 0xa7c16cc4e1059e 0x185414fc4570432) (w 0x7fc17e83628647 0x28841c183eb1556 0x194432a88b71176 0x16407f83270ca6)) (q (w 0x1434450885d1122 0x16f419184f30a22 0x1f5c3bb80ed0906 0x21b402f814902b6) (w 0xf8c1ac8899108e 0x28da02fc0e90006 0x2722191c4b702fa 0x22d42ff82bb0aba)))) (q (q (q (w 0x233c23987290b3e 0xbbc1758742885b 0x13263b089ea898f 0xa4614582911241) (w 0x1e9c1d981ff0d81 0x11cc1bc81ff87d6 0x1a4c3b144ef9176 0x14d60a4815b0f82)) (q (w 0x14d440d84731751 0x19641348823102a 0x13cc28885c10e72 0xa7c40b45358b76) (w 0xc1f1861504d2 0xcac41d85c0853f 0x9a440d842d0e5a 0x3a40cc8535053e))) (q (q (w 0x13c202fc05f0b76 0xc4c2ae82bb15f6 0xfac1f484b5116a 0x11f214fc8bb119e) (w 0x181445a855d0e66 0x170439688bb119e 0x1e2410c87970a02 0x1df415d85b30906)) (q (w 0x16ec424826104be 0x3a402f819907c6 0xcac11087988657 0x17e1f180e900be) (w 0x1bea074c5111045 0x16bc131432b8192 0x17342de88cf1626 0x1574482847c8a6b)))))) (q (q (q (q (q (w 0x16f434689eb0626 0x4c00a82e888fb 0x1c422cbc30b060a 0xfa425a87a706ea) (w 0x54c20c46418b7a 0x118c2fc85ad126a 0x9a443687b9055e 0x2a404f800307c6)) (q (w 0x271c42e466780be 0x1f5c076829f0dd6 0x221c2de86a30332 0x9a44ac88a1088e) (w 0x199e33386150c26 0x1a4e23984831629 0xa7c3968bb11029 0x1a4c0cc85bd01f2))) (q (q (w 0x208c412805f16e2 0x7d445a46678cce 0x16f432084b507d6 0x1a4e4638b708c83) (w 0x1c461ac86678cce 0x283442d84f910a9 0x1c4638884468e53 0x1902399c5bd12c1)) (q (w 0x26b2320c8bb119e 0x9c00d881d09ee 0x167c1da800903c2 0x16f431e83eb062e) (w 0x1bac46788bb1022 0xe6424f86ef12fa 0x14142e1400988e6 0x8844ad87f7004e)))) (q (q (q (w 0x1bbc4be800901de 0x20441f18399093e 0x134c40d881508e6 0x12d2004c003102e) (w 0x207c2de84ef0222 0x233c45d84731022 0x1bb437588b701f2 0x29c2398399093e)) (q (w 0x205c269881b0012 0x199c32688150006 0x1fa2004c71100be 0xfaa013c45108be) (w 0x2842053c47b0766 0x14f444640ef8012 0x3d41ca85810afe 0x3cc3d340f58d82))) (q (q (w 0x14d43a741118c4e 0xd2c3c0819908fa 0x1e4c03586c101ea 0xde446788bb0a02) (w 0x74c22643b58f2e 0x180c2b082bb0cea 0x4441da85d50352 0x54c3bd80b30142)) (q (w 0x233c31b88830c2a 0x170439687351176 0x1e4c035805f0a02 0x1e2c22b87830b7a) (w 0x243cb84830006 0x223a0d4c0090f12 0x6a41f183b58432 0x3bc00487830efa))))) (q (q (q (q (w 0x3be00487990f1e 0x1e242398ac30f31 0x1a4c00480ef0f2e 0x14c40a8886881df) (w 0x5920d4c7970106 0x5961d985d50862 0x2cc050811101ea 0xf40d488830ef6)) (q (w 0x233c1bc897d0c6e 0x1bc433786451176 0x127c37b86eb0dde 0x1aac3c085050c1e) (w 0x1e4c3c1806b0492 0x1e3c1cc84730b7a 0xc3c580ef09a6 0x1e24004879700be))) (q (q (w 0xf6077860b0012 0x22d4302898f07cd 0xb243e6848300bf 0x97c13085b30576) (w 0x132430a84908143 0x115c4c082610b5e 0x3be0d88199081e 0x2820d4c03d07c6)) (q (w 0x170439688bb119e 0x66444288530a02 0x16f40d48887111e 0x284077881a8143) (w 0x1b92050c03d07c6 0x56401e40ef80d2 0x92633d87168353 0xf8c0d483b5110d)))) (q (q (q (w 0x8640d841a98142 0x2840d4881b076b 0x6a601e8bd307c6 0x1a8c23ec23f16e1) (w 0x151c28480468923 0x1e40788624808f 0x2f5c17e83170e1e 0x6ac3048631065e)) (q (w 0x19bc33088cf12fa 0x1bac377818d02d6 0x126427888910dee 0xdf4279850900b6) (w 0x163c2c5885d0716 0x16ac2e683690ace 0x17f42fb842b06ee 0xaec41f81d30a9e))) (w 0x211c44c847305ba 0x798ae2 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,16979255381),(3,1044959372726575238),(4,1139509671972495385),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,702641815212294172),(14,9445872508950931800238),(15,66527433515093),(18,83571004760117),(19,9335047913926496256052),(23,108313439338637),(29,10551960982613777399815),(30,139100301754455),(33,118761685328007),(35,9335137994713995837608),(38,9445872508951535780017),(39,1376296),(40,8228243265655498244148),(43,1843241),(47,945889561510283564549724102718),(53,548888),(56,386578382959305066761281567924922548912145),(57,127558718202031),(59,707149264137011284),(60,12857055425156926629286666281843304156681778355119218414034961),(61,14020088513050473963580),(65,1153060608667197597),(69,1080991469085769894),(72,1409183),(73,136902553690209),(74,9445872502353861918877),(75,102265185853589),(80,76473708756666875875426391),(81,83571004473397),(83,1540295949854367766),(90,132506990715076),(94,27112800355),(95,3088741),(96,1139534415213011077),(102,131957436039345),(104,10537345054),(113,12147204133),(116,1049437680566140980),(119,9150346253019401756792),(122,539068415982747392192498287055545553076265),(125,9445872513899338244253),(134,119688268305299409180672066),(135,986386185466314899),(136,65969876167093161302309371872375095300),(138,549711270910478344306996428942),(139,981886983885512850),(141,29319845686868234897358860),(144,1540282755446104086),(150,9150287705672744869909),(151,14610298719827592028177),(155,981901280825409620),(162,9335065929974743187652),(167,1116958679963410441),(171,9335183037310225391812),(175,2105510),(176,2251609936497299083896645445173292),(177,16712081577),(178,124825169966949160532041757),(183,14646949005897947717636),(184,10773348923201055662084),(199,12483657895),(201,1008923426667438233),(202,72544109484064076335489191),(206,140750106263724),(212,1139527815793475671),(215,34156249905595844747378692),(216,1843368),(217,131947905556497),(224,132502493905032),(225,37480611392548597035008028),(228,8412530535465772695652),(230,16174858409),(231,8117540287059636330629),(232,12483674284),(240,115461603283137186337923166),(244,131957302001805),(246,9482765963555997745204),(248,5132009245120630334746427953217688),(251,98967322034297),(252,124825649438156246720233486),(253,9335137994713458876569),(254,105015844151461),(255,32522225018673593348898117115159058527139943071748),(256,1482921),(260,111225787599531549473415248),(261,77380587593330983257538729),(263,11946786982),(268,16174989481),(269,12483698833),(272,16711860393),(273,1720439935351873598),(278,968391028141875336),(281,1482900),(283,70126147164364328347664516),(288,131405532577964),(289,16980025513),(291,131957436039359),(292,33854018603818425759678508),(298,59155838735751448907120173000556322884),(311,8892375604550803300525),(312,279807395833728110513388732462),(315,1153060607593193620),(317,124826092160020613624643610),(320,1130528863346401448),(322,124258908332187),(328,14905446626656480772125),(333,210023566196830),(335,15237758267299728121878),(336,959366238379032733),(337,1139536062601142440),(338,1720443785253339230),(344,12544240884268099248148),(346,139102516584605),(347,1589837746590695486),(348,1135011022027219100),(354,12819202207),(358,1139534415213011140),(360,1711436585126035516),(362,1157552658925691015),(364,16980091049),(365,309521886043794948981476966473),(367,80273342496835),(368,262470492295739760873408970758),(371,32947139568993738032529436),(372,108311694327940),(373,109411205955716),(374,116008275722372),(375,124804368744580),(383,881516070503235683983752314957),(385,1468220762757849094),(390,116561924366468),(391,125358017388676),(392,815235655193903188),(396,623994323909329235074650570885),(397,1648379043718479918),(400,117661570228358),(401,1044961021926908037),(403,4169432582853663203336),(405,64381941429492603098791988),(409,210017861746739),(410,15053020595190753755202),(412,112709740839044),(414,8449599696438547423365),(415,113809252466820),(417,122060220833945),(418,120406322233476),(419,12544348975607361216585),(420,34156213174255431157792848),(422,15385052987366054699085),(423,193520556818509),(425,9335174020763913715864),(427,194071923441768),(428,16980582569),(433,3813588059840100953665745196412329075820142596),(435,9445872508950864920789),(437,77380587633869974825992351),(443,9335169515514951745656),(444,1860048774350102601),(445,1878069770868924493),(449,12618104421206980812825),(450,9445872506202488479932),(455,484580867950477526198262923972349360717860),(464,77380587593332631719608489),(474,16175079638),(477,1139529467276009619),(478,139102516584601),(480,122060287959172),(481,981902380739747986),(485,17181909233),(488,128150748948012475185659933),(490,118210788319315),(498,35666890770370808922169366),(500,1540282755446259734),(502,71335183677961894102401192),(503,12618009843414641926169),(504,594280135524861878253524885588),(506,9335065929974743187604),(518,11879653542),(522,12483698857),(526,1121518367435898977),(527,129661795582611912733114394),(534,15238055531265024335959),(537,17614319690372888063741565640496234533),(538,1139543209628106921),(547,11274723353),(550,1556652),(557,98962489376809),(558,12685058217),(562,1106912743459221716996),(563,8265145769249046364316),(574,136350717378613),(584,136350113398837),(596,1139548159779528892),(597,3557105689),(598,76171182117838041390874820),(599,4612217496515839189014),(602,14094852763866106617878),(605,12101573059248096878609),(606,448172077617814162800781205577),(611,1044928032081494148),(612,131956764827817),(614,1458348),(615,125354594041884),(616,3579091735399373381661),(617,139104932864213),(623,12685058222),(624,16980091054),(626,2109620688359891957056469400207368),(631,4605588465195474207685636717338020936562163716),(653,139104932995241),(655,277331515939669825596911108140),(658,1585329197751197713),(660,111225344837124888237309997),(661,32039854985043498058178566),(662,15827815375333176827977),(663,1585335794821480477),(666,1860124645954142295),(671,1026939476591943827),(673,4612194978517433884692),(674,307042983687519092713074475052),(684,1080994217999302828),(685,1135039063399170220),(690,1153060604975915181),(692,562165247648998981496703378317034425663532),(695,131957436039342),(699,136350717116512),(701,945897415690972116777819766831),(702,1049457474863251634),(705,563009333559541845),(707,118761685925983),(708,250093207855174734044971270217),(712,1121527164670066785),(714,4612222000115667927100),(715,1031444175731146949),(717,210013029646387),(724,99136086640974748669255697),(728,70126147096801536703266948),(737,99135754491495030840434713),(744,1711436585126027349),(745,35666890761360860283920409),(747,139100905971886),(750,841875394796636959252603879444),(751,138555311210682),(753,32038784983802034472189980),(754,1556649),(758,103065095523207542730907665),(760,448179029088864419654016999516),(761,309520676712115439533434568726),(770,210014103650366),(771,1071980970558218406),(773,16980582641),(774,12544240880419607224340),(776,9335178533710396661980),(779,172),(783,12987016787982040137801),(784,1751936540138848260),(785,2040049),(787,1787965337157812228),(788,107598235323379625314820132),(789,1751958533056086060),(790,1823994134176776196),(791,139101040189609),(792,99135754568056224505733137),(793,77380587633869974691815598),(794,448172077617814162800445661257),(795,3481969),(796,11400650838089163833364),(797,3547445),(798,3579091736498750930966),(800,1022572325841053055845149097988),(801,68916815471344631917691028),(802,3547409),(803,1769972931565568044),(805,1720443784515035223),(806,1139547607002906676),(807,16174760113),(811,9445872513896586551469),(812,3547417),(813,102266125492391),(814,139104932782293),(815,3547421),(816,3547423),(818,130307430326404),(820,563016480854868028),(821,123707138146332),(822,3449189),(823,3547433),(824,14352044320389790793794),(825,14499618272979467206722),(826,1783483730447679532),(827,14942340130748496445506),(828,136904768757913),(830,124826092304153396034289690),(832,972895730300952708),(833,139100369035433),(834,3579082729299831734292),(835,16108003497),(836,2072765),(837,125350030385157),(838,15369552041),(839,544997683828957215),(842,1153060607123431581),(843,9150287688079015387221),(844,9150274177280133275733),(845,3350845),(847,99136086640974748669124625),(849,1384607),(850,3252551),(851,8412530547011919970436),(852,1130533264211607716),(853,16711491671),(854,99517480599700),(855,83572547723273),(856,131956765016233),(858,125732454658992389506015302),(859,4169450589554852831249),(860,12544348966810663952413),(861,1585320401323090000),(862,80273342496875),(863,756685010740740136),(864,14610298737421724516418),(865,1026900988382969956),(866,80273342496840),(867,954843394345042004),(869,130857454837958),(870,972895731307806868),(872,810733700538499093),(873,125355600846953),(874,1026924081684324520),(876,1535796200598110268),(877,1859774),(878,136349710483484),(879,34897321284552700305348525474465132036240728948767),(880,1134987379439861884),(881,1080944183911415920),(883,12987624786577393983580),(884,963850593599782998),(889,4612235505416387600413),(890,684627416702812184),(892,1008886589873487968),(893,810728206269186100),(895,9150666049822886010953),(896,7969952822021810364549),(897,309515538334606165947242061853),(899,1153060606586691772),(900,14093861976347406483503),(901,193520556761168),(902,1121523865731588193),(905,657604719426961424),(908,98967186997278),(909,1482927),(910,267426484283635825972804730953),(911,1153025970829385897),(912,12752142511),(914,15237560108916392214578),(915,107598382910851808959569961),(916,131956697014313),(917,684613670861053976),(920,1026904286045216792),(921,14094852755069543628822),(925,9445872497403442348204),(926,1117012568181407864),(928,1153060608063275196),(934,1859750),(935,77380587633869427754893516),(942,131956764688553),(946,136903493230745),(947,1031423831812808851),(951,1080962874736451636),(953,11275280409),(959,513182367407178999585857060348490175553606),(962,76472970765289141408923689),(963,16712081624),(970,98966314582044),(975,12987016787981905879113),(976,8412526037910505988148),(979,8052963399303364416785811996065796),(986,103915996913831),(990,1026940575633997924),(991,9298185900393027739715),(993,118760477499525),(994,711649014467035166),(1001,77380587588826833874542796),(1005,9445872508950931742893),(1006,10268442652),(1007,1044928033289609351),(1008,117110136447109),(1009,4464643547774856167504),(1011,1008905832266203164),(1012,981897982156111924),(1013,563003283762044957),(1014,36574359943371621724135441),(1015,1711436585125765173),(1016,7708197100478707265419444872511524),(1017,131956697145449),(1020,117110136406173),(1028,123151744991256),(1033,1026907584580100126),(1040,85772174852112),(1044,4612217503663067480149),(1047,1026937271394050132),(1048,1139543212715376797),(1053,1026919679208005684),(1054,8892375604550803234985),(1055,1564844),(1056,15680218908594258329636),(1057,977398225181523992),(1058,990909030103941189),(1060,1360031),(1061,981897982155882520),(1062,126035128867289459990429732),(1068,684628515542695960),(1083,127558517047431),(1089,1720439935150284831),(1095,11275280437),(1099,8560320698774942154884),(1101,1085491768299217062),(1103,1085493419445690537),(1107,99517413433477),(1108,1556661),(1109,846776247090651269),(1110,1720443785051881534),(1111,12618104422856248696854),(1112,114860497212369227316109380),(1113,13023856230184547663945),(1114,210013029818430),(1115,3416421),(1116,99517748977817),(1117,3383639),(1118,3416445),(1119,3121505),(1120,37783433354953239219109968),(1121,4612235516962065334364),(1122,4612235513113774637133),(1123,16174620759),(1124,1585335794821406751),(1125,14094852763865636397081),(1126,12544348967910376710164),(1127,3383679),(1128,309521886228293921513503588400),(1129,136904768675993),(1131,141303955292256),(1132,1121515614495211592),(1133,977347095474798616),(1134,977365239832772680),(1136,3137913),(1137,9335178527112722612397),(1138,136349642825769),(1140,277332120402534598015944507438),(1141,1080989266169765993),(1142,122060287959206),(1143,4501537039220810170460),(1144,495449291633590334),(1145,977365238222078024),(1146,13356122247),(1147,1720439935150301243),(1148,3416405),(1150,9335137996365948010692),(1151,3514721),(1152,1720443785052012638),(1153,3449173),(1155,1153054008510218409),(1156,2150128559605231334346751075393563),(1157,3579082728199984545812),(1158,29319919527918515348176916),(1159,4464643547774856183900),(1161,689132662241525788),(1162,792726454291046533),(1163,9150274193224595308596),(1164,9445872508951536042172),(1165,1153060608666992819),(1166,262470492037476332793191841836),(1167,11946762375),(1168,1819512527466643500),(1169,117110606307475),(1170,1135032458745126981),(1171,1458239),(1172,1153060609606779061),(1173,8449599696438547349637),(1174,990910129817165977),(1175,12752068743),(1176,11342700679),(1177,6896281739058667973788143892611076),(1179,12617949332),(1180,127558516547719),(1181,1116972980930379896),(1182,977365239832690760),(1183,8560320698774942154901),(1184,15570641032),(1185,8855464059666629992472),(1186,1008928925903593630),(1188,3514709),(1189,9297843613625530097688),(1190,98966314942516),(1191,117658012614742),(1192,3449209),(1194,1720439935150547006),(1195,1728678),(1198,1044931881915711623),(1199,1044934630963486856),(1202,1873566170973118495),(1203,1711436584387518493),(1204,136903694803111),(1205,1368104),(1206,208915598770236),(1207,1121515609998917656),(1208,12544348967910376710169),(1210,13134568226422340083780),(1211,140750106255527),(1212,3449175),(1213,3137879),(1214,3449161),(1215,257520848090887012944982867976),(1216,1458345),(1217,31435650401713008532832264),(1218,3514711),(1219,125907236102308),(1220,137454323122354),(1221,15973810342),(1222,102762421323924269040902169),(1224,76171182140357687318487176),(1225,5608467797629438206005),(1226,1720443782971244575),(1227,37783285731459402226376733),(1228,109413353537668),(1229,4612235510914415722556),(1230,8412526029114077519893),(1232,262463237744553761983627837444),(1233,12148048020),(1236,990910679573217413),(1237,436899747228958790),(1238,99136086640987943144554504),(1239,1032479775865302696979031826500),(1240,131957435981998),(1241,107599010140684363212816420),(1242,103366241001619),(1243,137454121820307),(1244,139100368904339),(1245,968391031027835033),(1246,139100368904325),(1247,208915598770268),(1248,137454121795765),(1249,12544222866021097578525),(1250,99136086640974748803276808),(1251,1585329197751713865),(1253,4612235516962065317968),(1254,16711876777),(1255,12752142505),(1256,1585329197751697481),(1257,3579091739247999762454),(1258,3514697),(1259,1585329197751713809),(1260,136904768659609),(1261,12544240884268099321929),(1262,125907236200617),(1263,3121493),(1264,17181909221),(1265,1080989263283986504),(1266,117658348167263),(1267,1026919676791791668),(1268,122060287959253),(1269,15973785769),(1270,99136086627470547662479430),(1271,125906699329709),(1273,3579051200253008257049),(1274,12617949348),(1275,6641476438213530296372),(1276,11946811561),(1277,13134550210374361653293),(1278,125906699329705),(1279,1139514621653581852),(1280,77682671415708311308050484),(1281,16711950505),(1282,9187437930889862357145),(1283,37783433354950489835978772),(1284,11207770152),(1285,1134986279256858705),(1287,1482911),(1289,8412526037911579992116),(1290,1032498818955718821412696924228),(1291,77380587633862830148067460),(1292,103366241173637),(1293,99517749108884),(1295,16980582632),(1296,3481929),(1297,79172421296209),(1298,37783433282889047305846804),(1299,623994323909329235074583462020),(1300,31435650392705809278074888),(1301,12544222866021097775172),(1302,1540284404713824326),(1303,1585320401457291293),(1304,1482815),(1305,14020088513050473963612),(1306,116558500888604),(1308,136904768676053),(1309,9187523500379407564884),(1310,14020088513050473570349),(1311,16980025365),(1312,12986944728738600427593),(1313,12544348966810663755796),(1314,1080994217999302821),(1316,1482918),(1317,16711950552),(1319,887312492832915590),(1321,136904567210150),(1323,16711950551),(1325,107598235323386772274618404),(1326,12617949317),(1327,140754200223957),(1328,118761685827731),(1329,77380587534779238151790760),(1330,136905171443809),(1331,881516070503235676836121051156),(1332,123709488251078),(1334,16711950489),(1336,4464580493531580956759),(1337,3481957),(1338,981897982155915292),(1339,16711983320),(1340,8855391997672062066729),(1341,9445872513900143747260),(1342,139104932864215),(1343,140754200338601),(1346,64079746868077093224218708),(1347,210564597858408),(1348,1458351),(1350,563016480854884414),(1351,138003206561990),(1352,1013431976781865170),(1353,12752167078),(1354,111225344864159682557190192),(1355,968373436022988947),(1356,123709958054101),(1359,235303609483368),(1360,7969952822025031950489),(1361,8560320698771720708229),(1363,12544222866020157857817),(1364,9335065932723052249140),(1366,140754200436965),(1367,37783101313563760603562032),(1368,132506520699046),(1371,1458311),(1372,16980582629),(1373,14020088513048594579485),(1374,1031423832416747653),(1375,16040476847),(1376,1720435537305329726),(1377,4464621025928227250249),(1378,6678405983748827086872),(1379,136905037226180),(1381,1458335),(1382,136351589531678),(1384,1531277205727518788),(1386,3579091739247865479188),(1389,1008926177124515936),(1390,136349710483552),(1392,1711436585461653564),(1393,1032479775865302696979031826468),(1394,1711436584052023325),(1395,1711436585461653596),(1396,1720442135784071215),(1397,1121515068901015719),(1398,1603340298196131876),(1399,122060287959187),(1400,15570878633),(1401,16980025492),(1402,16980025508),(1403,3579082728198776283156),(1404,210014640627806),(1406,990910129817288852),(1407,14094897806461060784207),(1408,99135754568059523376398344),(1410,108312969494662),(1411,99135754568056224505602065),(1412,193520556802079),(1413,130857454518441),(1414,4612231011163414446111),(1415,76170185763930494244798588),(1416,140754200207513),(1419,851249057170784348),(1420,1603340298196131908),(1421,623989487689483388551901184148),(1422,132506722255023),(1423,981902380337037398),(1424,140750106263727),(1425,140750106263711),(1426,31435650401713008532815880),(1428,14295670941),(1429,14056905430107817787460),(1430,8412688192243149996164),(1431,633901773380077451713015414940),(1432,9445872508951535780027),(1433,4612217496516040556606),(1434,1134993975838253151),(1435,1026924081281597608),(1436,9445872513900143411373),(1438,563003286044246076),(1439,563003285909766175),(1440,136349978918942),(1442,14610298741271156064322),(1443,3579091735398031007769),(1444,1121517267924459668),(1445,1044931881915957381),(1446,117110136406149),(1447,257522057127396101964918497288),(1448,1585335794821480533),(1450,1433769),(1451,8154415727273508487300),(1452,1044957173770666150),(1453,3579051190354920579097),(1454,118761685926023),(1455,1873550777609060432),(1456,959366236432547868),(1457,1711436585126035547),(1458,3579091739247865643028),(1459,235851754487900),(1460,3579051190354920579092),(1461,1720443783441211454),(1462,37783101282034714451451940),(1463,1153060608667254963),(1464,136351522816152),(1467,140754200223897),(1468,113945760035719670531948623),(1469,118761685950662),(1470,959370086871089305),(1471,139100368904345),(1472,4612235516962065334301),(1473,1585320401457192977),(1474,139104932864216),(1478,9445872513900143747292),(1479,206716307046483),(1480,68311614466530608119676990),(1481,1044959372793684103),(1482,1715924790651093072),(1483,3579091735398031204381),(1484,136904567210119),(1486,8560104498502420471974),(1487,7969961830870668181637),(1488,1556615),(1489,35666890770370808653692950),(1490,16980582616),(1492,4464643552722658508873),(1493,25233924200),(1494,23690420328),(1495,544992736026804316),(1496,1693419988264558665),(1497,13023964332520402362460),(1498,563003286043926557),(1499,846776246755074181),(1500,1720428390077095998),(1501,1728702),(1503,563003283292282909),(1504,4501537032073783246910),(1505,118761685827750),(1506,1153060609606779037),(1507,30528956027997586645917716),(1508,36574359943371621858451485),(1509,1153060609606910125),(1511,118761685926095),(1512,136904097587413),(1513,139104932765849),(1514,972894631594926228),(1517,309519165702428380786294431785),(1519,8560081976655523029127),(1520,1139548704904274066),(1521,193528878342238),(1522,125906632220841),(1523,1540278906819698713),(1524,130857051930793),(1527,1008928926910234782),(1528,1153060608667254995),(1530,9187469458837173674137),(1532,1693419988264460361),(1533,122060489294039),(1534,1360019),(1535,9187451444438462947425),(1540,1384595)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2668260 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e411282d30899 0x5340aa87b90eee 0x203203cc7d70d12 0x16f41f180790432) (w 0x1d0444d873a80f3 0x93a169c2ab0fb6 0xb142d7836982e6 0xaac114890706d6)) (q (w 0x15940268188858b 0x53e0a7877686d7 0x153c1d185670b1d 0xb74169883f06ee) (w 0x24ec11581a111ea 0x8d406580df02ba 0x1a5424983bd15e6 0x28641b542d38556))) (q (q (w 0xb1457a82351646 0x34332436b8556 0xbb407083de86fb 0x165c00a800f0026) (w 0x19941ec43a38aa6 0x154e2318bc48a7b 0x2e3410585d90b2d 0x16bc52285f68417)) (q (w 0x117c1eb825104ae 0x15965d282ab14c6 0x15fe40d888f110d 0x8d457a8a190311) (w 0x9ac3c7458f8556 0x29ec2d78b7d0c13 0x211412a46258556 0x95649485ad0556)))) (q (q (q (w 0x2d5400ec4e10039 0xda42ac83848ccf 0x115c3a785af0556 0x45e08b8128870b) (w 0x512040c63f0101 0x115c2cb83a317e2 0x3ec00982ec8747 0x5141dd833d0b5a)) (q (w 0x3ee22b85970746 0x51606b8be304a9 0x17f42d680df0a79 0x956155892904aa) (w 0xcf63b181550079 0x11cc0a243a39706 0x2f8c3ed414591fe 0x9521ddc8150b1e))) (q (q (w 0xe8c0a2841917c6 0x22dc2df83e30776 0x170439b88ff0e5e 0x223c239804f09fa) (w 0xef430441458b76 0x51440182559036 0x1e144024145911e 0x5164478145103a)) (q (w 0x223c3c783bd1035 0x2dbc15684cc8747 0x11a1ddc5471232 0xaec15b40478556) (w 0x11cc32782dd0936 0x11c53d8b310b9a 0x5141dd842b0b76 0x16fc312857e808f))))) (q (q (q (q (w 0x11e0238803028a 0x14940a2c1550ec5 0x1cdc0a188ff0f82 0x16fc5b888230b82) (w 0x16ec155888f11d6 0x275c19e42b7808e 0x1cdc47f888f1046 0x11cc2dd88eb0b82)) (q (w 0xade02382b714c6 0xadc215847314e1 0xf9a15bc04711d6 0x27fa171c2e305ca) (w 0x1c6c2eb42e58556 0x208c1de8796867b 0x14f62398ac28777 0xef413583bb102a))) (q (q (w 0x18260d0825a8aff 0x1bd40c08625907e 0x32c06f8af5046a 0x15fc31fcb7110b2) (w 0x1784447804f04d6 0x11e15b80470b7e 0x11c401888f04a9 0x1e9c0788110808f)) (q (w 0x15417e89ac8223 0xe5c220849684ab 0x1dec15a803c856f 0x17fc0fa831a856b) (w 0xfac020852a872f 0x44407a43e787ce 0x184c02343eb9106 0x2ea41dd40478926)))) (q (q (q (w 0x9ac023888f0b76 0x223c40a457f809e 0x15a22bfc3bd0afe 0x182415d8bb9116a) (w 0x1bd446788ff056e 0x32c396873703a6 0x163c15a8031049a 0x21643cb8af50b82)) (q (w 0x17842bf8b710f26 0x1ac44785bb0b7e 0x936023804f04d6 0x11c447853d1045) (w 0x18fc1de888f102a 0x11cc2df85e1049a 0x936447804f04d6 0x11c12685030775))) (q (q (w 0x11e447804f04d6 0x7fa126c2bf0c09 0x5543b441ff862a 0x231c0aa8774856b) (w 0x1cdc47f849f0736 0x11c2dd85c11752 0xeee3098666856f 0x282445a82bb04c1)) (q (w 0x215c3d4843107ce 0x233c45d81a30b76 0xeec0a6885b0722 0xd3c39682b7008e) (w 0x23fc24d842b093e 0x11cc2dd85c10e6e 0xb1630982c4856f 0xf21a7c23f0079)))))) (q (q (q (q (q (w 0x18bc21a42b7856e 0x5ec57a43918556 0xadc10080468777 0xd741ad84d4856f) (w 0x22ec467873286b7 0xf9e463804686bb 0x1ac41f387f3056d 0x11e1f1804707ce)) (q (w 0xe8a15bc0d50b61 0x11c401826b008e 0x231c0c980a08747 0xe8c02385bf0f1e) (w 0x3dc12180088143 0xfa2004c3a30142 0x11c0d440a183fe 0x260d88008808f))) (q (q (w 0x260048201008d 0x2d9a023c1991525 0x18ac33f41a98856 0x20940a1807883ff) (w 0xb4a03cc009007a 0x1e6004807906d6 0x17dc37581a10a69 0x28640f2849f1276)) (q (w 0x8d4239858f15ea 0xf420c82ab0a7e 0x1e4450839907c6 0xb4e004885d110e) (w 0x18dc12a816507d5 0x22ec467837912fa 0x127c37586ef0de2 0x226442381430fae)))) (q (q (q (w 0x24239839909fe 0xb4c0a687b90b7a 0x1e4450880d1122 0x1e6004885d110e) (w 0x233c1b18a311771 0xbd417e86eb1176 0x1745928327093e 0x16f423983bd0f32)) (q (w 0x224427f8899108e 0x221c4508399101a 0xc5c23241658012 0x19f44d581090216) (w 0x11cc1d985d50862 0x42c1f587d68217 0x3dc44c88470286 0x233c45d84730b7a))) (q (q (w 0x18dc12a84ef06f2 0x1bbc37888b712fa 0x226442386ed0dd6 0xe6424f85bd09fe) (w 0x221c0a687b908e6 0x24448803d1142 0x2442e880d02ca 0x1b7a03cc0790c26)) (q (w 0x2f4c01e410b92aa 0x596305860f0aca 0x247203cc1b100f2 0xe3c261816d05ea) (w 0x180c2b0859d04e2 0x5b627b86050446 0x9c627b82f9135d 0x110c4338bf50f65))))) (q (q (q (q (w 0x223a169c42b0876 0x22a4130881f0332 0xc9e5dd83f8862f 0x2e4c20a8b4b098d) (w 0x207c2e0888f09e6 0x16cc11a823d0476 0x141c42b436b84be 0xdac0cc88070b82)) (q (w 0xaec300875312a2 0x16e42918527062e 0xaec2358604862f 0x2e921b5c26111da) (w 0x102c575438f8816 0x2c6417c88668747 0x15f44458857076e 0x1d4445b84f314ee))) (q (q (w 0x102c2e485230c0a 0xe8e1d182590576 0xe8c235896907f9 0xb4c44043a38816) (w 0x1d4445e85e702b2 0xe3c44e83a306d6 0x148c29385210816 0xb4c18b889885a7)) (q (w 0xc5e134881e85a7 0x1b2a1b5c2f91631 0x18d442b43a38ace 0x1f843d988670892) (w 0x247c44586bd1156 0x207c11a845d13fa 0x16e457782690362 0xf9e44e8a571132)))) (q (q (q (w 0x13ec2e080bf06d5 0x207c22e89fd1116 0x219c42b82690362 0x22642dc83e70802) (w 0x21d4169879314ae 0x96c0d682dc817f 0x18bc57a82ab0c2a 0x2264134881f046a)) (q (w 0x2fc0d6c1b114fa 0x2fe43a82d30f26 0x222c2e084fb10ad 0xa2418b81b113fa) (w 0x1d4c45e89510bd2 0x22642dc82a50ea2 0x14840d6889d1496 0x12943c985230a4e))) (q (q (w 0x21d416980bf08d6 0x1ecc3f5889c817f 0x6b614482a90556 0x1d4427f88b715d9) (w 0xaec0c086051116 0x27d40b388a9099a 0x283c3e88479035a 0x148c42b8201100e)) (q (w 0xeac1ff41ad846a 0x6b60d68880862f 0x2fc0d68025103d 0x207a012c87505a6) (w 0x287c44e436b888e 0x144c51c88670b06 0xdac35187d108f2 0x111a1b5c8990a42))))))) (q (q (q (q (q (q (w 0x2fbc4d443e78a36 0x6b4012836a87d7 0xb4c3c980bf1102 0xadc1ec402590ea) (w 0x141454a40bf87c2 0xd041b383a8835b 0x16142e542b78676 0x17d419d83410752)) (q (w 0x2062169c5d9089e 0x2fec3c6436784d2 0xd9a1b5c1590006 0x1764494836b17f6) (w 0xb4a1b5c003089e 0x29fc0d842d3874e 0x17d40f382d30ab2 0xcec5fd887b0bf2))) (q (q (w 0xc22784b10bb2 0x9dc40b42d386d6 0x196407f8269013e 0x16ec41785c10e72) (w 0x213c30880ed00b2 0x1f243c5876b10c2 0xcec1a082b70752 0x5640ad844f0bb2)) (q (w 0x2fec22784b10292 0x9a43c5427785a6 0x10a413f8096856f 0x113c2ec83b907ea) (w 0x25c5c2886c812f 0x113c2ec82770bf2 0x205a04bc2d30292 0xb642fc427784d2)))) (q (q (q (w 0xb4e15685fc84ff 0x185413f436b8a9e 0x9fe0d8844f0bb2 0xe9e40b80031031) (w 0xea63c6826910f5 0xee600480030d8d 0x10a601e82430361 0x100406080e107e9)) (q (w 0x122407d40c1876e 0x3ee1db840107f2 0x12241fc43f590f6 0x1e341dd8366886b) (w 0x18541dd83f501f6 0x134c0d8842904fe 0x134c21483a881f7 0x1cea1b3c4291032))) (q (q (w 0xaac341862f0e3e 0x115c0d8861506ce 0xe44383838486cf 0x521c2c6150556) (w 0x97424482cf0e0e 0x54c060823d15de 0xd9c20082cd070a 0x6c413f861501f6)) (q (w 0x29f413b886c8183 0x304430878b0486 0x17e2060c4290362 0x16d416c84a91522) (w 0x3ee30a89810b5e 0x90e5a5806d0379 0x80440c83590751 0x30607d80c10006))))) (q (q (q (q (w 0x3ee25b818f09e1 0x21ca060c0c10361 0x63e400887b09fa 0x4de58f8003026d) (w 0x25a060c1590181 0x157c3024097890e 0x11541ec427788ee 0x16d45ea427f8b2e)) (q (w 0xefc11e809c859b 0xbac17683f6813b 0x8cc55b831086cf 0x29944324385846a) (w 0x2b04441855d02da 0x1bac45b88cf06f2 0x21ac1cc849f0dda 0x16f45df886f0c16))) (q (q (w 0x5b623a8867105a 0x19d21ddc50b09b1 0x444441810b057e 0x1bac45b88bb119e) (w 0x219c416849f0dda 0x641cc84730b7a 0x10a60a187c887eb 0x9840d086c707ea)) (q (w 0x28d21fac61703a6 0xb240b6c7c902da 0x13cc11e83f50576 0x205c285886502d6) (w 0x25bc28987ff070a 0x21ac209886301ee 0x5b21fac84f0a1e 0xfd412e8acb0576)))) (q (q (q (w 0x25bc1c28817109e 0x171c209886301ee 0xfd62218aae82db 0x5340aa87ab14f2) (w 0x21bc43185330732 0x13cc0b6860f0c36 0x144c3ff850f10d6 0x5b62858865109e)) (q (w 0x262a209c74d1271 0x7140cf844d040a 0x1b6c3868900889b 0x265c39f82bb119e) (w 0x205c0a687ab12ce 0x11cc2de816d070a 0xe1450f886e870b 0xe160b68a3b02da))) (q (q (w 0x5b41c2867910c5 0xe161cd898282db 0x26d450c8ab70d8d 0x205a227c2350552) (w 0x21bc1f8844f088e 0x105c4e683530f0e 0x5b43c583e30926 0xd4c02b886286a7)) (q (w 0xd4c501886287e3 0x26421a9c3f10ffe 0x1a4263402d805a 0x30240cc81bb0fbe) (w 0xc004886287e3 0x11741b4883e889f 0x1e842e14457846a 0x205c4f388150fee)))))) (q (q (q (q (q (w 0x206400483a688cb 0x12a62cb830e894b 0xa92258c295002d 0x9c45af44ef950e) (w 0x7fc10a45278876 0x8561cc852683ff 0x149e17985391161 0x1afa29ac42f16c5)) (q (w 0x1674420453d84d6 0x131e28984c68ab3 0xbbc302855d17d1 0x1114293456585d6) (w 0xbb417583fa888b 0xbb417583fe8a4f 0x10240a1848e8acf 0xffc2938345067e))) (q (q (w 0x24ea2b4c2ed05d6 0x1bd4285850d0a7a 0x80c2b7453d8ad2 0x24ea101c4ed09d2) (w 0x1afc2b486f504d6 0x100c1ee457f8332 0x8d426f82508b0b 0x177c30782dc8b1f)) (q (w 0x16dc36a824f03be 0x77e11a84df166e 0x15fc0ef84470df5 0xd14176819f0332) (w 0x14f42b486f50576 0xbbc175833f0406 0x111c37a41df8ae2 0x9a449d453d8ad2)))) (q (q (q (w 0x1bd429e84c70aff 0x2a4c37d453d8ad2 0x77e15d81df0a7a 0x29d229ec2650de9) (w 0x1bd43638b47027e 0x102c201846b091e 0xbac24983fb07fe 0xd1419f81df05da)) (q (w 0x295c56d45698672 0xce41a2833f0ad2 0x16c620083d88ad3 0x13cc27a84ad0f79) (w 0x11ac2b345c38ae2 0xcfc19c85c3151a 0x24ec177834505d2 0x3040ef86e10ad2))) (q (q (w 0x180c2e689c08acf 0x16e40ef82ed05de 0x1f122e1c5691276 0x2b6c2e18479141e) (w 0xd1419c833f0ace 0x15c427982028acf 0x170e19f82eb05de 0x15a449d85b90b82)) (q (w 0x159e2b3875312a2 0x11ac2e088e10ac9 0x159c37d888f07fe 0x15a449d85b90b86) (w 0x77e17682eb03be 0xf3450385590d9d 0x110c5b083de8ab3 0x144c10145658856))))) (q (q (q (q (w 0x131c02b86be8acf 0x2afc07d81888b87 0x1fe41508a1b0396 0x3ee11a8a7516c2) (w 0x62603c850b0405 0x3fc0768acb0f89 0x274404f86f70cb2 0x1b84234856507be)) (q (w 0x8d407d81190312 0x17417582ef0ae2 0x281437a84c70d7e 0x2c7c36282e905da) (w 0xcfc2e18adb03be 0x1ef207dc3450672 0x6262988533158e 0x80c2ef850b0501))) (q (q (w 0xbbc2b882350b6e 0x4dc26382ed05d6 0xce41a281df01f6 0x9c435a40fb867e) (w 0x159c35f41cb8732 0x15c428584ac8503 0x2c7c00182e905de 0xd1419c833f03be)) (q (w 0x2b6c0a98a748543 0xa843618bdb0e06 0x2c7c1d680030dc2 0xd1419c833f03be) (w 0xa0436280fb0df6 0xcfc17582ef0ae2 0xa863b2803c8503 0x10ac1ec84110a79)))) (q (q (q (w 0x1b842e781891182 0x11cc101850b00f2 0xbac17482ef0ae2 0x1b1c07d86fb05da) (w 0x2c7c26386bf0502 0x170c56d839903be 0x1b141a28339067e 0x62637a857f01f7)) (q (w 0xa5c140c57b1239 0xa3e2258437051e 0x1ec21583df16c2 0x27743618a330a66) (w 0xb7c35e85cf06f2 0x7c36382ed05d2 0x233c39788bd0a02 0x2ec439a86370e5a))) (q (q (w 0x2c7c2dd83b90dc2 0xd1419c833f03be 0x1bec36280fb1276 0x24ec13586bf0312) (w 0x14720c4c6f501f6 0xb7e27884e90332 0x16ec5d8852d0e6d 0xce419f81df163e)) (q (w 0x1b1407d893b068a 0x29d403b83de886f 0xba421b842b0886 0x140400f86c705da) (w 0x77c58f83b90dc2 0x24ec1a28339067e 0x1de0c486c501f6 0x1dc56d840f07b1)))))))) (q (q (q (q (q (q (q (w 0x7c363818905da 0x3ec49d86c50a02 0xce419f81df163e 0x17aa21bc2e9068a) (w 0x10dc21584590962 0x2b6c2078aa10df6 0x1b1c17682e900ee 0x1cbc45e8501003e)) (q (w 0x16ec1dc86e11762 0xce419f81df163e 0x1b1407d893b068a 0xee437085cf0312) (w 0x77c58f80fb1276 0x1de1a2833f0672 0x3ee2cf859d0e39 0x26fc5bc828f00f5))) (q (q (w 0x1cbc45e85330b9e 0x1cd431b872d119e 0x77e07d85e68313 0xa3e06180d30dd1) (w 0x1ba21dcc4490c69 0x289221bc06300d2 0x18e412585a10b4e 0x116627e85c08897)) (q (w 0x23e445b86290791 0xe8e18e83a28963 0x2fea263c6191559 0xe3431e448d891a) (w 0xedc2c244e988e2 0xd401885848a3b 0x8ec0e8452d876e 0xa0c131453d899a)))) (q (q (q (w 0x8f44db819903a2 0xe042cb4263963a 0xedc1e083fb0842 0x1184229800e8703) (w 0x118622187ec88a7 0xeea2b3c48717f5 0x8a40db43bb896e 0x161603181b08aff)) (q (w 0xb6a2d0c4731679 0x8f42be45c381f6 0x175648481308b97 0xe9c01e850b13b1) (w 0x5922f4c82707c6 0xf8c1d385e90542 0x26c44c54165904e 0x16cc4c042a1889a))) (q (q (w 0x6641508af08bd3 0xd6441345f58a26 0x15c4326882686b3 0x28a455c89e68c13) (w 0x182441185050732 0x205402e8827087a 0x182e3d183590fee 0x209c305865d102d)) (q (w 0x1e0a305c1651032 0x2064413860b071e 0x5443b1460b82ca 0x185641186b70c23) (w 0xf644d486650105 0x183c20183b708c6 0x17f421589d08c53 0x288437886150a62))))) (q (q (q (q (w 0x17408c82e5135a 0x14143078b770f06 0xd643fb86091046 0x20540b288190c16) (w 0x18a440b89e7104e 0x59440c882714ca 0x84c30846158c16 0x11944ea8723035a)) (q (w 0x2ddc3c1860b0c52 0x59440c88270c1e 0x208c1cc83590fee 0x18542ae88150c12) (w 0x596413860f13c2 0x209a1acc4790f81 0x11960b2881b14fa 0x209c23284d3074d))) (q (q (w 0x62a0b2c1651036 0x280c0d8418b843e 0xf262cc83c8874f 0xc5a232c9f713e5) (w 0x14cc0e582db0626 0xd8401642db8876 0xb60be84d709b2 0xd2c33b869104d9)) (q (w 0x207c40884d5061a 0x11bc23b85190346 0x9b641283a71036 0x207413685311395) (w 0x205c21d85cf05b6 0xe6423584731032 0xe9c40d81631046 0x12dc016882502ca)))) (q (q (q (w 0x205c16d881d0a32 0x208c0b285cf0bc2 0x11cc40c846b02c6 0x9b641283a71036) (w 0x206413684031399 0x20941d3881b08e6 0xbc41e481e084db 0x1bac56388f9119e)) (q (w 0x125c40e85310dda 0x173c21d82151182 0x207216dc39902ca 0x22f44678a3303c2) (w 0x173c3cf86ed0dd6 0xcc2186c5bd02ca 0x207417e805309ee 0xde44be81e106c6))) (q (q (w 0x1bac37788bb119e 0xe642e7881f1022 0xc34217843f0b7a 0x14e3c1849f02ca) (w 0x205c51c89d91032 0x9b4289839905b6 0xe9c40d81631046 0x69446841e1904a)) (q (w 0x141421d8b6d01f6 0x22ca136c5330732 0x10ec414849b0b32 0x11943c1431788f2) (w 0x4fc0a181470f46 0x15744f383170f82 0xe6410443178972 0x1d5431b850f1046)))))) (q (q (q (q (q (w 0x205c20188190c96 0x5941d3881b062e 0x2072104c4f30aba 0x17142e3820913c2) (w 0x9b41e588228413 0x297c40b8a65103a 0x1fdc1d3881b02ca 0x2c4402942098412)) (q (w 0xe64186843b102e 0x206423983cb1046 0x5941d3881b0412 0x208c1cc80528413) (w 0xe9c40d82090c32 0xc3422187a3029a 0x208c1d3881b02ca 0x2dea029c2090c32))) (q (q (w 0x3242b4830d863e 0x110c5a489a90f46 0x29dc50088c10856 0xb6c40b8403076e) (w 0x5942e780531032 0x82430c88230732 0x1072029c3a71036 0x11e43e0846b0592)) (q (w 0x206c02984731032 0x14e41281e1074e 0x78621d83ad16c9 0xc9a029c0531029) (w 0x11ac23c87c10592 0x141410885808413 0xb6e2d18b2a8423 0x14cc27b89db1466)))) (q (q (q (w 0x177a18bc81d13ce 0xa1614285b7084e 0x13610e84e10099 0xfe45e7854900a1) (w 0x2fc06a818709ba 0x1461db840507ba 0x16da05fc27f0fd1 0x26604c83f9084a)) (q (w 0x2641ed838107b9 0x2d204cc4b7076e 0x98a10ec5970a92 0x2e4c19186fb107a) (w 0x141c3fb84f304c7 0x12dc40a85011046 0x3404c427f9076 0xc9e13587f68647))) (q (q (w 0x3540188783130e 0xc3437d830b07ba 0x1bea1a5c3b70646 0x9ac3c1436396ba) (w 0xc43fb8363018a 0xd9426a84db0a1a 0x1fa42cb8bd507b2 0x2f3c25b83b70696)) (q (w 0x10140fb4031876e 0x65427640318062 0x65628684b707e6 0x98a018c6870061) (w 0x7de25b80310a12 0x31404c859707b9 0xc9a04cc3b7080a 0x2d741a2426383ee))))) (q (q (q (q (w 0xedc18585970132 0x2d42a580508133 0x101404c40518a12 0x7dc131878300a2) (w 0xc601885090746 0x205a028c4610ec5 0x10242078819003e 0x2d61cf849c8133)) (q (w 0x127a026c6130099 0x16d41ff41f788f2 0xc9e19b894484c7 0xe8a1a5c2f31455) (w 0x20c43d143658a12 0xe3424b842b087a 0x15c4408854508ee 0xe0629885e1102a))) (q (q (w 0x11ac1d1c31307fd 0xd341d584970652 0x76c1c082ff0872 0x22dc2528a5b0986) (w 0x2b4439b88ff13aa 0x16e42e0872f11f2 0x594412881509f6 0xe5c30141db8bc2)) (q (w 0xc0c1948495069b 0x1a9438780bb000a 0x19c436086730c92 0x17fc1ba8328800b) (w 0xcb205dc477071a 0x1a94000801b0606 0x10f405d86c1000a 0x168c1a589db0c1a)))) (q (q (q (w 0x279c56881db0b3a 0x12941f1881f1022 0x233c39788f90ae2 0x170439b89d50e5a) (w 0x205440e84fb0b72 0x62f08165104a 0xf6c4d480c506c5 0x205c1db8405004e)) (q (w 0x209407b84a50002 0x6c2002c5e102ca 0x1fa42a68b6f1302 0x7b404c8aa9012e) (w 0x205427d80051036 0x59441284a5103a 0x276a002c5710bc2 0x1bbc47c8951171e))) (q (q (w 0x6e27d849b0dda 0xca419880390605 0x11dc1c684968073 0x157415d8b0a812f) (w 0x1bac46782a5115a 0x62c0dd41db8b72 0x14345c9418b837a 0x7043b741ed896e)) (q (w 0x118440a41c180a6 0x206425285bb104e 0xca61db83628607 0xc0a198c79f1045) (w 0x208a181c05307c6 0x8a446188ef0ae6 0x209c0de84430b9e 0xf8c18184a509e6))))))) (q (q (q (q (q (q (w 0x3921a5c0530b72 0x4400581190652 0x11e41a588190206 0x5543b181430f82) (w 0x18c0cb8795129a 0xca62dc805281cb 0x205c40a843d0fd9 0x14c1818819080a)) (q (w 0xd2c0f688188607 0xc0c279818b08f2 0x1d8c3e080e50652 0x1e544a681550286) (w 0x3960058063032e 0x1064558819516b1 0x124c2df80451076 0x39402981c109e6))) (q (q (w 0x14c2df84188317 0x2bf20cac49301ca 0x23c0a880e1005e 0x10ac00e81c5010a) (w 0x4424f849b0716 0xd62017c6130016 0xaec5464085828e 0x62c042805304c2)) (q (w 0x7065c18814811f 0x1644ea83a3065d 0x1cdc1db88150736 0x70420d846b0b82) (w 0x1d8c2e0873711fe 0x1e0c02985bf011e 0xca40c5849301ca 0x82c50b408f832a)))) (q (q (q (w 0x4e457e856b17c2 0x22416580e1040e 0x7423c87c1027e 0x2e0c250846b0856) (w 0x39400580110736 0x22640a86130452 0x1d8c0308085005d 0x106c0ca82290112)) (q (w 0x124c072808f104e 0x62c1ab80530b7e 0x1f02042c0530652 0x23e23c80899262) (w 0x110c40b802f104d 0x126c0a887a3087a 0x8a40478b830ec6 0x222017c04501ee))) (q (q (w 0xbc411839903ee 0xbe2df80f716e2 0x2dc434081970109 0x16fc07b800b005e) (w 0xbe0fb83991046 0x1e8c21e8afd102d 0x24540da8b0502a2 0x10ac5fe86fb00ce)) (q (w 0x76309801c810b 0x2262158443104e 0x64404481510f45 0x16fc07b8b71010a) (w 0xeb42e940858456 0xd5c01740898876 0x2a3441384a5102a 0x1f0413082bb08f2))))) (q (q (q (q (w 0x23e0a9881b027e 0x73a072c0d50e01 0x314596413981aa 0x1fa422a81390df6) (w 0xd0c2448487017e 0x2fe2c28405076e 0x2fba0c5c1430f81 0x10141a18a61063a)) (q (w 0x5120cac4930256 0xcb451086f11706 0xfec1fc831308d6 0x3140ca83e105e2) (w 0x12c20283b70df6 0x2dea0cac81504fe 0x73e20281c1808a 0xfe4189846b1305))) (q (q (w 0x1d8c1cd820787f6 0x20540e7819500ca 0x9fc0258405076e 0x19405f881a80cb) (w 0x108425440658316 0x3145a4851d17aa 0xfec5e780450df6 0x1944128bd101ca)) (q (w 0x2532032c405076e 0x12028c15500a2 0x14440a40058062 0x1941e281031226) (w 0x209c018c40504fe 0x10141db8bcf000a 0x16e401840058b72 0x206c347818a8063)))) (q (q (q (w 0x205400288230182 0x160298031104e 0xcaa018c5bf00a5 0xc9c187405181b6) (w 0x196487881a80a7 0x9fc1db87e9086a 0x1084215846b0b72 0x19205fc031104a)) (q (w 0x16e413f80bf08aa 0x10ac2358031104a 0x1964f483b707b6 0x1cdc47f85870935) (w 0x10ac22a881b0b82 0x20942dc827f076e 0x23dc16040bf8062 0x173c301890103ea))) (q (q (w 0x1f02072c6770d42 0x1e0c028802f027a 0x1940188825000a 0x2160428822827b) (w 0xf04235849b1752 0x1d8c09e80e10022 0x1cdc4ea88ff160e 0xf644d482f10b82)) (q (w 0x1e0c1db881b102a 0x20942dc827f000a 0x4f605f80650062 0x2754196831314c1) (w 0x1640ad8762832b 0xbc401980e1032a 0x141ec87830232 0x194018882504fe)))))) (q (q (q (q (q (w 0x2a7c1db813d017e 0x20942dc827f102a 0x2d7402840338062 0x1941db80330f46) (w 0x2fe0c485c08067 0x7c209ec443175d 0x2f3c3f480270bd2 0xedc08c813d104e)) (q (w 0x8245b8803304fe 0x9e0028031104a 0x1e8c0288197011d 0x16e413f8b71004e) (w 0x2094002878300ca 0x12243f440278062 0x9c40d8a99090e 0x14441d040278066))) (q (q (w 0x4f4413861305b2 0xe6441181510f46 0xd5c0fb40338716 0x16e413f88150066) (w 0x2dc4200881b08f2 0x140138403104a 0x16e413f83568067 0x1460138403104a)) (q (w 0x7dc58483990109 0xce01987c080cb 0x1641cd83a31305 0x1f0423c80330ec6) (w 0x206c13f8815076e 0x9c20188250802 0x2dc435180050f06 0xce0138403000a)))) (q (q (q (w 0x65c0a380650f81 0xbc032408584c2 0x2dc404282c90f82 0x20943c18b830ec6) (w 0x206c019846b00a2 0x9c2018401102a 0xc2c57e4027800a 0xce42183da805f)) (q (w 0xbe429989750c19 0x1702028c8b711f2 0x3ac31340658b76 0x79c127408581ce) (w 0x225a047c18109ae 0x24da073c4b70302 0x26e04d88a904fa 0x26c2db82831151))) (q (q (w 0x74204dc235096e 0x8d425b819f011e 0x2af2047ca490136 0x1b8204dc185127e) (w 0x26c04780e70c4a 0x1b8a047c4b7046a 0xc7c43b409b80ee 0x3ae1c3824681cf)) (q (w 0x6062ef83410add 0x1c6c41f84df13dd 0x26a0e7c8a9032b 0x20920f3c0c701b2) (w 0xc43d40998132 0x25c43d141f190da 0x82641388170f06 0xb9a0fec23b03f9))))) (q (q (q (q (w 0x155c169420b84e6 0x93e06088268457 0x9f65b581f51201 0xda213fc48b1531) (w 0x29b404c4283854e 0xb2e27a85c08133 0x922105c5210415 0x13fc12a42498a46)) (q (w 0xb4e18a84e884ab 0x1e9a16cc2f90961 0xb8c08842e785c6 0xc0e2de842c8223) (w 0xa7a0c4c4f50311 0xb8c050429f8b7a 0x3d628280f48143 0x42a072caf901c9))) (q (q (w 0x10545ce410b95da 0x66402382c3107e 0x7c0d882e389e6 0x112414a86d88653) (w 0x1e6c3bd85cf0d72 0x232c3e0432b84d2 0x1b2445d88cf0292 0x54c19587830412)) (q (w 0xca41d68003078a 0x8260d889eb0aba 0x82441d81530655 0xca400f83ad0006) (w 0x196c2bf420982b2 0x12dc137817b17ca 0x43e11e810e84df 0xca644984fd101d)))) (q (q (q (w 0x8da195c00f0135 0x8de25b89dd02f6 0xd2e42f8507101d 0x1fda1abc1cf1029) (w 0xd8e1ab8507039e 0x7d42ba836f0491 0xda654682a5092e 0xdce1b983750549)) (q (w 0xa961b7836d0549 0x16cc11d889f03a1 0xcd634d833486db 0x203a1b7cacb0fb1) (w 0x101c4e642218442 0x88602b880f0442 0xe0647c88b714cd 0xdba1c5c3210405))) (q (q (w 0x10540db436f81da 0xb621cbc17b17ca 0x82445242d9887a 0xb8c41343a18442) (w 0x9ac134804f05c7 0xb8a1d1c8a5003e 0x50c3ec42e389a2 0x53417187ba874f)) (q (w 0x23c447882685c7 0xeb41e282e30652 0xe8c3cd801f09e6 0xe8444488a508e6) (w 0xae615c8976811f 0xb8e04f80cf0bb9 0x1de421e85ed1385 0x50c0aa87bb0fb2))))))))) (q (q (q (q (q (q (q (q (w 0xe8444483ad029a 0x127c1cc885e8653 0x22bc45d86eb1146 0x8d41b783a11112) (w 0x11cc2de808f02ca 0x203c13283a11112 0x8cc47c82e284cb 0x1eec21e849b0dda)) (q (w 0xeb40b282351172 0xe844448473011e 0x228c132879b0652 0x23a0b2c08f0c46) (w 0x1262047c1650d56 0x9ac3cd4165864a 0x10841a14265901e 0x35c11942e39636))) (q (q (w 0x34c06189988653 0x277449243a1846a 0x282a1d1c90b05e2 0x10f404f83a302aa) (w 0x33c3dd832910de 0x56444443a38466 0xec417043a38746 0xb861e983cd075e)) (q (w 0x29dc42f89250b51 0x10f405a86ef12fa 0x2cd43bc88a30f76 0x50c0aa8619029a) (w 0x21bc047887d0816 0x13cc45282211112 0x21f445288d316ee 0x203c194886f011e)))) (q (q (q (w 0x2cd45d743af8746 0x53444487bb087a 0xebc1a581590286 0xd2e194886f0746) (w 0xf1407b81b1082d 0x2e9443d43a38346 0xebe43e83a304d6 0x171c30c826d10f1)) (q (w 0x9ac0d8887b10e2 0xe8e1d781a30746 0x25b21d7c4590fed 0x22f445b854113f6) (w 0x23fc217849a8783 0x9f21e4c4730e6e 0xc4c16f43cb88e6 0x69c262832f0966))) (q (q (w 0x15e42c0855d034a 0x1cd445b89d50c6e 0x16ec1d7872f0e6e 0x9b440b80271032) (w 0x15c425c88150732 0x68c0d8881b09f2 0x6962998031104a 0x12ec4ea87371755)) (q (w 0x205c17c8145102a 0x209c2528027102a 0xc44128b71034a 0x2c020d2c4f90346) (w 0xc1c1f0426d862a 0xc5c4ef8ae6860f 0x208a18ac81d0b9e 0xb437d4317834a))))) (q (q (q (q (w 0xd342ba896c805b 0x173c2dc864b01ca 0xcbe21f842f08e6 0x273c49785b3000d) (w 0xf8c2e08b7109e6 0xcba003c031104a 0x2bfc33b87150e8a 0x254446788ff093e)) (q (w 0x207c003872d0e6e 0x20942e785b91022 0x10fc21784730062 0x2dc2003c03d104e) (w 0x3dc01882bb0bca 0xfc192852a865f 0x3b409a83ef06e2 0x1f041648006807f))) (q (q (w 0x25e447f849f007e 0x1d643a987570cc2 0x10fc1978603151a 0x11cc2e785b9085e) (w 0x209407b803d104e 0x2dc2003c81f0062 0x2ebc24d84f303b6 0x3dc01e8827000e)) (q (w 0x1e2398031104a 0x173c4df820b0bd5 0x208c1f183b4807f 0x62433541359036) (w 0x204440f86b1103a 0xc441283e30b72 0x2ec440d81db8ae2 0x3dc01e88270b72)))) (q (q (q (w 0xc44128007026a 0x2054003881b0362 0x4340eb816e800f 0x1ec4d980af16f2) (w 0x173c028853315ce 0x22f445b8811103e 0x20942dc85c10e5e 0x206c12782f90062)) (q (w 0xf601888250d1e 0x7b40608bfd0059 0xf440e84b70a1a 0x6640d1868f1036) (w 0x205c3b788151046 0x20940038819004e 0x9e0cc87190062 0x2d2c37d831f0399))) (q (q (w 0x14440cc822917fa 0x2dc40038819004e 0xc5a003c03101ee 0xd32013c81d0002) (w 0x1d8c387814706b2 0xd1c04b86310ce6 0x204440f881513ce 0x23e41bd85cf034a)) (q (w 0x275439688cf0e5e 0x207422c873711fe 0x9c413843b0b72 0x284c003845b102e) (w 0x9e0d18031104a 0x10f441382e511c5 0xa6c24b842b0876 0xb601888250b72)))))) (q (q (q (q (q (w 0x1c3c184790315 0xb41cd8144807b 0x233c47f8617007a 0xd8c2e0872d0e6e) (w 0x16e440b8027102a 0x116c0d180070f06 0xcc2013c031104a 0xf7c26d842b0a96)) (q (w 0x3541858183102a 0x9842da81a10df6 0xa6c15d89b704ba 0x206423985b916d6) (w 0x14252882708b6 0xc441280070f06 0x2092016c027096e 0xb201ec03106c6))) (q (q (w 0x1cb439b88cf11fe 0x68c2dc803d0b82 0x922016c031104a 0x16e404b866911ee) (w 0x23a417880ba807b 0xf4215843f07be 0x68437d80d5102a 0x192c1e585b5047a)) (q (w 0x275447f825d04c2 0x1cb439b82bb119e 0x69422c83c9151a 0x74c016881d1426) (w 0x16e4408881f0c2e 0x116c40c84730346 0x1425288270b9e 0x1e0c0188825004e)))) (q (q (q (w 0xaec5b54027800e 0x3a2016c47304c2 0x15744f5898b062a 0x10ec40a82bb0c02) (w 0x2064002881704c2 0x170439688cf005a 0x1c3c185b90b9e 0x209401387f70332)) (q (w 0x11341b6402d8062 0x1440b85110002 0xc441284a51302 0x9c3fb80070f06) (w 0xb7c07583fe8003 0xe6440e89ed0626 0x275400088230992 0x255c2e085b30e6e))) (q (q (w 0x1440b898104c2 0xb441384a5102a 0x1e0c01888250b72 0x9c3fb8199000e) (w 0x1a448a81028003 0x2f0c206831f0df6 0x9c3fb81991812 0x1e0c000881b0132)) (q (w 0x76c2e04005800e 0x1fdc2dc82191046 0x2064000881b004e 0x209400284a5104e) (w 0xdb441d40018062 0x13cc4c0844d0ede 0x209401387f70002 0xe3424f40018062))))) (q (q (q (q (w 0x125c1a885e6800b 0x14ec1084007887e 0x1eb421e8b66804f 0x1b54327402d90e2) (w 0xc611482ab009a 0x279415d8a3f15a9 0xb740ac88710286 0xf630982ab0062)) (q (w 0xf601e83bd10c1 0xf2026c91914c5 0xaac309804d0856 0x21ec00d8850807b) (w 0x2184439843d0a36 0x279401e819303f6 0x21c40a687ad0286 0x2794599403d82b2))) (q (q (w 0x253c22182bb0b72 0x5343d6803d0696 0x1440b1887a80a3 0x1f2a028c9070286) (w 0xa240a1894f0fd6 0xd2c02882a90f5a 0x12f44284051807a 0x218430c887b0b72)) (q (w 0x21c401e834b0326 0x6fa01ec0510c3a 0x1d9c0bd8517086e 0xf6114803d10e6) (w 0x2028c4df0001 0xaac000409997ca 0x2ee0658b0e815f 0x2ea074c34b04c9)))) (q (q (q (w 0x2ee38d858f0342 0x17407f829f0ca1 0x286c239809f10be 0xdbc44480bb041e) (w 0x203c07488a50442 0x2ee11a834b0f36 0x28e41db82350af9 0x2ee05d887d0806)) (q (w 0x203c05d826b1149 0x21ba05dc34b0f36 0x2442840e9887a 0x2d7404d410d90ba) (w 0x51622a8306826b 0x50c3e58bbf0f59 0x167c4cd416f829a 0x1bb447c82951386))) (q (q (w 0x1ec20c5c43b0942 0x1bb4138818b14ee 0x53421d83990942 0x1edc5df87d48317) (w 0x50c0b7840b0316 0x8cc368416f829a 0x62e0a688d9013e 0x20d2c1010465)) (q (w 0x25243a481a512ce 0x5343d4818b079a 0xc047843b075a 0x23642df88dd127a) (w 0x26a0c5c85b0f0e 0x21ba0d2c6a70186 0x1e5a0ebc87d011e 0x10ec1e641db888e))))))) (q (q (q (q (q (q (w 0x36c064809a83db 0x82e311885a83f7 0x2f0210cc47303c1 0x93e2398ba30b3e) (w 0x996004800310d5 0xe5a138ca4f0d99 0x8f404d42e58f6a 0x994451431584ba)) (q (w 0xc5e134800084cb 0x22a413082b90a79 0xa543bd42b9907e 0x1eb410487aa864b) (w 0xcc61da885a865f 0x2d7428881990485 0x5640ad81b10452 0x216c1988401076e))) (q (q (w 0x117422b82dc8487 0x1e240d88229062e 0xc5e0ac885b0c3a 0x4447851107e1) (w 0xd2a0f1c2a703c6 0x27c36885cf15e6 0x16e423c8ad51782 0x50c16e87c70576)) (q (w 0x8940f187a9087a 0xaec58687c683c7 0xd5c4548a0f0da6 0xbaa112c88f0002) (w 0x25040e682d500d2 0x217c1128c090a22 0x73630b81e30c26 0x233c23c88f706d1)))) (q (q (q (w 0x77439b88ff0e5a 0x170439788bd137e 0x7320eec43b0b72 0xc5c429885b029a) (w 0x265c59c885e839b 0x9842d782bb059e 0x1b1430b81a1156e 0x1f1c23c814d0f52)) (q (w 0x10145cf41e38286 0x217a112c0d5021a 0x57a112c225177e 0x89436281e30342) (w 0x1ea40a187c70b72 0xb3c39041e3829a 0x265c42f422589be 0xaec08685b913ca))) (q (q (w 0x3024037825d045a 0x78c0068011047a 0x5543d483290002 0x216c1058143029a) (w 0x734427831710a6 0x7363f7891c821b 0x9a40f1cb290001 0x10ec221884f0f52)) (q (w 0x11e415d85cf1782 0x82e2dc82c90f8e 0x9a42e686330001 0xab42fe842b1782) (w 0x82c42f86130a9e 0xb1c3e384790b72 0xaec161883f0592 0xe44155804c8417))))) (q (q (q (q (w 0xdf408b404d8c26 0x16b4213828707be 0x43405141178252 0x11c13587fc8147) (w 0x1e2410580a30002 0xc5c42d8853021a 0x28e17289fc808f 0x2ee0eb82010175)) (q (w 0x2eda086c34b0f35 0x110c3d5412982fe 0x1a74160417f8876 0xeb4439420b8c8e) (w 0x10ec1cc8215121a 0xaae30c856e850f 0xeec26b83050ab5 0xb060c3850b096e))) (q (q (w 0x17244ec840b03ad 0x2c741b6898085ab 0x1e2a172c4b70a16 0xb543cd430582da) (w 0x12dc0c089b685ab 0x73c16081c7038a 0xca62ad83ec8583 0x142c0cc82a10d19)) (q (w 0xa8627382a08333 0x2c1411e83bf1311 0xcc628584b701ce 0x73c1a3c4470001) (w 0xc64160833e86a3 0xaac4d883371732 0x2784307850b096e 0x294c5d083208583)))) (q (q (q (w 0xb040cf856d040a 0x23020cfca770806 0x173c1cc853108f2 0x1e2426b877d0876) (w 0xcc4565896f0f2e 0xb5453b83e311a6 0xca40e38181095a 0x73c0cc82ab066e)) (q (w 0x142c25b8591157e 0x289a102c9e10c1e 0x16dc10283c3001a 0xd0419481c70302) (w 0x73c55f82ab066e 0x12dc2c88199033e 0x3628589e10c1e 0x61c19b800b0715))) (q (q (w 0x2b1c1dd84ad03ca 0x160a0c0c50b096e 0x13b412c811513ca 0x26c41a083870712) (w 0x135c0e285310556 0x73c18480350652 0x183c28584b70b22 0x8ec11e819913c2)) (q (w 0xcdc226856e806b 0x105c0c08035144e 0x67c53b8493039e 0xb5425b85910332) (w 0x3428589e10c1e 0x80c1c38262806b 0x3418280350542 0x131c0cc819f06a2)))))) (q (q (q (q (q (w 0x3628584b70b22 0x5b443886f30fb9 0x142c3c789d90816 0x173c53b81cf0002) (w 0x111c4f088d70c36 0x222201ac1cf0002 0x3401a41158442 0x341728198801b)) (q (w 0xd64ef81de801b 0x5b629984f70b85 0x8540b6831307a9 0xfda0c0c43b0396) (w 0x5b4189846b0756 0x61e21d81cb042a 0x6c20ccc43b02d9 0x314293419f8bea))) (q (q (w 0x14720e5c3b7165a 0x2d740e587c301aa 0x72e1db8411001a 0x30c101cab700ed) (w 0xf42102c23501a6 0x8560b5872714e6 0x14cc22480351319 0x6940698232806b)) (q (w 0x8863cb8235156e 0x1edc0658b4710d5 0x2adc15d81e70136 0x163c26f8a5d1152) (w 0x8d456587d508f2 0x88411a88851512 0xc03c886a8443 0x5345da87b684b3)))) (q (q (q (w 0x228c23984470f2e 0x884000888504b2 0x96600685f5033e 0x76a131c5cb0269) (w 0x67c11080010396 0x96443c800d0bea 0xe3c0b788a283b7 0x76c43584ab0f2e)) (q (w 0x221412c887910b6 0x340cf82210002 0x2ffa0edc5f51016 0x13a110c2610b6a) (w 0xb5c12e42598bea 0xfec2da8b770543 0xb5c5bb40938126 0x1e6a049c09304c2))) (q (q (w 0xaae3c88187174a 0x2f445e783eb04c5 0xc12160c3b71472 0x24c3c482c10556) (w 0x4ac0ed819f001a 0xaec45a85888127 0x233c3bd82dd087a 0x1abc37581510436)) (q (w 0xab423c8b25093e 0xbe43078617038e 0x25bc12c87290f12 0xe64006879107c6) (w 0x76c049840b0f12 0x4ac0c0879a8257 0x102c4b787910f12 0xf8c0ed800d0126))))) (q (q (q (q (w 0x66417c82da8127 0x14cc21d878903be 0x283c3be412b8f22 0x60410282328303) (w 0x1f1c0b787d88303 0x72c1828ba50286 0x60400083e30816 0x8820b7c1db0126)) (q (w 0x1df40c0cacb0592 0xb720ccc16f0126 0xb2427085af0cae 0x4ac3cd860f1596) (w 0x2440e2819912de 0x5bc3c8877d09f2 0xf8c0ed800d0126 0x283c1a3409384b2))) (q (q (w 0x21410980808257 0xee0d581330076 0x19bc330890901fe 0x157c17e82f50cb2) (w 0x23c459286f70ac2 0x11e40fb81670f56 0x6344fa809f03ce 0xa9c50d8ab70576)) (q (w 0xd1c11a88a91492 0xe64416861703a6 0x1f24201884f00ba 0x4ac201872910ca) (w 0x4ce45483468103 0x2d3a0b7c235068d 0x79c3d4839900ba 0x2d1c22380011436)))) (q (q (q (w 0x5bc55b872908f2 0x4ce30b81330576 0x9412c80930102 0x342fa81db07c6) (w 0x286c55b81e682df 0x27cc000879d046a 0x1f1c1cc84ab05f2 0x204095861702de)) (q (w 0xf8c01282590126 0x5be00685f503b6 0x1ec42b089090075 0x23c413b816701fe) (w 0x6344fa809f0392 0xa9c50d8ab70576 0x74c11a88a91492 0x196402e84791072))) (q (q (w 0x233c37b86610cde 0x21541cc81f70dd6 0x1a2c17983470077 0x11e41cc805d164a) (w 0x2040b788550f9e 0x940ed85f50256 0x34394809307c6 0x7b2040c61704b2)) (q (w 0x1a2c01d88f9133a 0x2c941aa86ed0756 0x1742c18b51040e 0x1f3c44984790732) (w 0x2e940c080f710aa 0x1f1c0c387d88077 0x185c394803b0266 0x171a01dcba50302)))))))) (q (q (q (q (q (q (w 0x17410385b50542 0xb0401d884f0732 0x67c2fa80810302 0x24c1f1802503b6) (w 0xee12c800d0e52 0x2972040c52d1699 0x111a049c235044a 0x2d415a412b8bea)) (q (w 0x1ea4221884d0dda 0x217c299816b029a 0x1e24182847317a6 0x22bc02081ae816b) (w 0x11cc2de8a2d0c96 0x1b5c3a880a50172 0x14cc21d8ae30ab2 0xf141d6800303ae))) (q (q (w 0x1060b58851016a 0x29600180790609 0x106394804110a9 0x95415f81110ce9) (w 0x233c4be88830216 0x1bac37788b71176 0x2d62de84750dda 0x84205cc3a70f35)) (q (w 0x1bc405a86370a6e 0x227405c8475093e 0x76c1cc806b0e52 0x2d600685f5014a) (w 0x8340d3826d1239 0x1fbc21f80270b02 0x25f431b8aed0a6a 0x1bc445b88bd109a)))) (q (q (q (w 0x5ac1cc86ed0dde 0xe6438540278a66 0x1ac39480b5004e 0xec095816b0082) (w 0xfd2013c00d03b6 0x2d3c4b740b58a66 0x16c05a887d174a 0x27943b687ad0426)) (q (w 0x1e340a18155029a 0x1041cc8729004e 0x76c006803b0256 0x1e445da84ce804f) (w 0x294449887308e6 0x34095802710e6 0x17d4027803b0bea 0x1a9c0658202804f))) (q (q (w 0x2142020c2350126 0x1a9c102878d0746 0x21cc43082350126 0x23c2398286814b) (w 0x156205ac3530006 0xc047843b13c6 0x1ca442a884f075a 0x27c4fa8167016a)) (q (w 0x24c54486a709be 0x13c11a8041014a 0x3401d80270002 0x1fc2013c1db0bea) (w 0xee29988b7117a 0x10611a8ab70349 0xd4c22483ad140d 0x1dc0f380cb0f5e))))) (q (q (q (q (w 0x2adc04f887f0a66 0x2a242c780930b9e 0x218a052c871046a 0x294444800300f2) (w 0x20413140a590e2 0x20620183b71472 0xffa05ac33d14b9 0x171459784e3064e)) (q (w 0x7941df860f141e 0x74403b81e713ea 0x97c38d8ab70bae 0x8d415180b50d4e) (w 0x17ba05ac0a50102 0x29cc3a489b301c6 0x3ec4c686cf1292 0x1e3c0f387af0892))) (q (q (w 0x13e43538041156e 0x14cc17c82351006 0x2d408a809310fe 0x294429808110c6) (w 0xbe410a87dc8083 0x21fc401853309f2 0x206020800110a6 0x204049c4470f1d)) (q (w 0x1e3a040c0410002 0xc43884ab071e 0x440180811112 0x249c4ca40818082) (w 0xf742da8acb0f9a 0xbc42d2824b013e 0x18ec33689b3098a 0x2b843a8874b0e8a)))) (q (q (q (w 0x14cc3ee82950076 0x10444388079022a 0x200c0b584f90396 0x218c43f80410002) (w 0x342fa81db0102 0x40498027033e 0x9c0ed85f50082 0x36311819f001a)) (q (w 0x2a12013c2010001 0xf6201dc7ab01b2 0x2020c3b70806 0x114c18340818ff2) (w 0x28f40e64093801e 0x2d61388000814b 0xcaa05cc2510001 0x5b2065c0150026))) (q (q (w 0x38e2998ae705b6 0x1b0407dc55f11e1 0x13dc01a4115968a 0xbe427b80e2806b) (w 0x4ae0d9877481c7 0x4ce236843107c9 0x32e228845f0195 0x5b600188cd011d)) (q (w 0xf620b7c2a90001 0xcec3e941818b2e 0x6662b28000830f 0x19a20cfca190001) (w 0x20d2c43b03ba 0x41c13d40dd81ba 0x162388004834f 0x2067c0cf0001)))))) (q (q (q (q (w 0x8e400041af9152 0x71e309836a8367 0x21c443183430f1d 0x20e4c1a30362) (w 0x94c000417382e6 0x73645380008397 0x20edc29d0001 0x35c00041dd854e)) (q (w 0x77e12b800081af 0x2070c23f01c1 0x31c00040d981b2 0x30e0618000818f) (w 0x2069c0d30001 0x5e400040df81be 0x80611a800082f3 0x20bdc17b0001))) (q (q (w 0xacc0004185830a 0x8164af80008407 0x2103c9f50001 0x268c0004211937a) (w 0x8564dd80008427 0x210dc71b0001 0x28540004221959a 0x8ce5798000844b)) (q (w 0x211acaf50001 0x14fc0004239926e 0x9465078000847f 0x2129cb610001) (w 0x24a40004257949e 0x98e54b800084b3 0x2136c3bd0001 0x24b400042718622)))) (w 0x64e0c9800084ef 0x213dc6350001 0x2dfc0004287897a 0x53b)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1474612),(1,16979255381),(2,1585320400987480137),(3,114860939934234693262360653),(4,139102516093015),(6,249),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,702641815212294172),(13,36573732722546268940443721),(14,139104395952302),(15,66527433515093),(18,876630),(19,1384500),(22,129665559258870089339551829),(23,8449599695888791535749),(24,139104395632817),(25,66498779337617298539855896),(26,37783101282028116576018457),(28,812187197062818173496804843588),(29,7822234720708013490204),(30,8892294513365406130262),(31,114852564963774002809389084),(32,1121517267924459716),(33,118761685328007),(35,8121090120),(38,139104395952309),(39,1376296),(40,12685000756),(41,8412724226536854765700),(43,1843241),(47,945889561510283564549724102718),(50,206716307046487),(53,548888),(56,386578382959305066761281567924922548912145),(57,127558718202031),(59,80273342496881),(60,1139536064345866327),(61,14020088513050473963580),(64,117108995498036),(65,1153060608667197597),(66,14647012049144898576388),(68,37783285731455555479003161),(69,1080991469085769894),(71,138546787311701),(72,1409183),(73,65894427121817113412665477),(74,9445872502353861918877),(75,1585320401323024457),(76,125906632122420),(77,131951194325124),(78,118207835963539),(80,484618917385840316845448570179328858570756),(81,127558718234793),(82,4237311749177297981555786200275051154778791982),(83,1540295949854367766),(87,16980090932),(90,65289927318511755197464628),(92,103366039601204),(93,138552827879548),(94,27112800355),(95,2535600817613446985250892895764509),(96,2072801),(97,84122639949876),(99,86321663205428),(101,1139542661952872654),(102,131957436039345),(103,86321931657268),(104,10537345054),(105,84122639835188),(107,117108257234996),(108,86321663090740),(110,117108525670452),(111,117107988668468),(112,5756068780064155664437),(113,4612194980716792684617),(114,63473172392112451738835725021121847326),(115,127558517186695),(116,9298113844446847803421),(117,131957436178623),(119,9150346253019401756792),(122,65804249997893968256935446047940362281),(125,4169401061504629465150),(133,520010609694610540043954201195728045637663),(134,138550612819992),(135,120407060545683),(136,983027758704023976658424029188),(138,8032114009535053277331163523334206),(139,5091471663012079791457442678866060),(141,29319845686868234897358860),(144,1540282755446104086),(148,846776247359053957),(149,1080943082923106385),(150,9150287705672744869909),(151,14610298719827592028177),(153,4353868500592926892054),(154,8855410051111690846340),(155,9335034403677772824780),(156,8117540287059971874949),(158,4612231011163414708253),(162,8302007727800557142149),(167,1116971880478351369),(171,9335183037310225391812),(175,2105510),(176,2251609936497299083896645445173292),(177,16712081577),(178,106389346379243693456040007),(182,1531271707766267924),(183,12684861492),(184,10773348923201055662084),(185,95119098552372),(188,92919806599220),(189,125905424130100),(191,954848891298914397),(192,69219120722233432773116110),(194,125905155432500),(195,9445872508401713119451),(196,7646777942160861078805805292601373),(197,136899466231880),(199,9150611998933997396054),(201,1008923425862000692),(202,15369494709),(204,527425932572828993108897931316),(206,140750106263724),(207,103366039478324),(210,4612231011163414634527),(211,1022575346974888866813080494109),(212,235860076011614),(214,111225344864155832655675433),(215,1556532),(216,1843368),(217,12013690932),(224,972895731307323527),(225,37480611392548597035008028),(227,139104395952301),(228,8190786761575905959960),(229,97867541938228),(230,95118292983860),(231,1876149),(232,12483674284),(235,138552828133500),(237,12685107252),(238,12684992564),(239,103365100077108),(240,4612122919274128515092),(241,14295474228),(243,1080963426908545158),(244,131957302001805),(246,12544348973407935283220),(248,1139547059529613432),(251,193520556703775),(252,124825649438156246720233486),(253,1080981019094589574),(254,105015374389413),(255,32038674262801896899411984),(256,1466420),(257,139100905906228),(258,1044930232648269876),(259,12617809972),(260,123703179010133),(261,3910993502291873857566),(263,11946786982),(264,139098758094900),(265,11007066164),(266,968391031027605556),(268,563003285574426644),(269,1433652),(270,8892362087703735025869),(272,136347495333918),(273,1720439935351873598),(274,1032498816114906718314271637556),(277,1153060607593390253),(278,968391028141875336),(281,16979755060),(282,16979886132),(283,8560320691076280426628),(284,12617678900),(287,1026939476591665204),(288,131405532577964),(289,123709353230408),(291,131957436039359),(292,4132570614954423861292),(294,1720435537103675423),(295,4353868501142682976278),(296,1302580),(297,959348643239198748),(298,99136086627477144262221829),(299,887312490618208308),(300,1153060609606778932),(305,968358592548855860),(306,1080932088410931287),(310,139102516355124),(311,1085495068914524329),(312,689132665597231156),(315,990910129816936500),(317,309521584181274926798374248500),(318,14093875487145013731375),(319,123709488275615),(320,285879952133892016286159076835422305820011334675677228),(321,99517749108905),(322,1135031365005623451),(323,309521584181274929547153317940),(327,7896021699202881994838),(328,14905446626656480772125),(333,210023566196830),(334,139098758258740),(335,1860077911878066198),(336,2105522),(338,1720443785253101647),(344,12544240884268099248148),(347,954846692007116853),(348,140754401198236),(354,1139543209023971487),(357,1693419988264558693),(358,972894631259168916),(360,1711436585126035516),(361,436896997912944662),(364,1032473428561996328411739750429),(367,9150666055327692898502),(368,841831266642862133021270769670),(369,41875225674210855262101491938894225556),(371,983027758704023976658423955460),(372,108311694327940),(373,109411205955716),(374,116008275722372),(375,124804368744580),(383,881516070503235683983752314957),(385,1860114200593702999),(390,118761685950599),(391,125358017388676),(394,131954147115140),(395,123703179214920),(397,1648379043718479918),(401,8449595192839054729363),(402,5756068766864311230488),(403,123160269267102),(407,8301998720048258031644),(409,210017861746739),(410,11695713173775615361090),(412,112709740839044),(415,113809252466820),(417,122060220833945),(418,120406322233476),(420,34156213174255431157792848),(421,138550613057660),(422,115465919339363074818424910),(423,139098422173749),(429,1044961022799651021),(430,1860038328989499414),(434,132506520838351),(435,8191327264453851922564),(441,1720443785253085255),(443,9335169515514951745656),(444,1860048774350102601),(445,1878069770868924493),(448,126034354072502719557697556),(449,12618104421206980812825),(450,31435650401709160040374280),(455,139104932782233),(459,1044961019779424422),(464,109413554921621),(468,1117010365533306933),(476,448172077617814162799975800861),(480,15385147564608570802221),(485,14093875487145215057967),(499,1139547611096064025),(500,1540282755446259734),(503,12618009843414641926169),(518,11879653542),(521,127554490015879),(527,129661795582611912733114394),(532,116558500888606),(537,17614319690372888063741565640496234533),(546,114860497212371975625351241),(549,37782326446705681499455508),(551,1139533859148005463),(560,309521584181288440345229762577),(563,8265145769249046364316),(574,136350717378613),(582,120411020517535),(584,136350113398837),(599,4612217496515839189014),(602,14094852763866106617878),(611,16712081637),(612,131956764827817),(614,1458348),(624,16980091054),(626,2109620688359891957056469400207368),(631,4612231018860868599902),(654,1121514519011033236),(655,277331515939669825596911108140),(658,1585329197751197713),(659,972895726811005060),(660,111225344837124888237309997),(663,1585335794821480477),(666,1711436585126076507),(670,1425580),(673,4612194978517433884692),(681,1153060609606721693),(691,123709756735703),(699,136350717116512),(701,945897415690972116777819766831),(705,563009333559541845),(714,4612222000115667927100),(717,210013029646387),(720,563003285909987388),(728,8302025743299115630788),(744,1711436585126027349),(746,3189150858733464753756798055739965689200615446),(753,32038784983802034472189980),(760,448179029088864419654016999516),(761,309520676712115439533434568726),(770,210014103650366),(771,1071980970558218406),(779,172),(783,12987016787982040137801),(784,1751936540138848260),(787,1787965337157812228),(789,1751958533056086060),(790,1823994134176776196),(795,3481969),(797,3547445),(800,1022572325841053055845149097988),(801,68916815471344631917691028),(802,3547409),(803,1769972931565568044),(805,1720443784515035223),(807,16174760113),(813,102266125492391),(814,139104932782293),(815,3547421),(816,3547423),(818,130307430326404),(820,563016480854868028),(822,3449189),(823,3547433),(824,14352044320389790793794),(826,1783483730447679532),(827,14942340130748496445506),(830,124826092304153396034289690),(834,3579082729299831734292),(835,16108003497),(836,2072765),(839,544997683828957215),(843,9150287688079015387221),(844,9150274177280133275733),(847,99136086640974748669124625),(850,3252551),(852,1130533264211607716),(854,99517480599700),(860,12544348966810663952413),(861,1585320401323090000),(864,14610298737421724516418),(865,1026900988382969956),(866,80273342496840),(867,954843394345042004),(870,972895731307806868),(877,1859774),(878,136349710483484),(880,1134987379439861884),(883,12987624786577393983580),(884,963850593599782998),(890,684627416702812184),(892,1008886589873487968),(895,9150666049822886010953),(900,14093861976347406483503),(905,657604719426961424),(914,15237560108916392214578),(915,107598382910851808959569961),(917,684613670861053976),(920,1026904286045216792),(921,14094852755069543628822),(926,1117012568181407864),(928,1153060608063275196),(942,131956764688553),(953,11275280409),(959,513182367407178999585857060348490175553606),(975,12987016787981905879113),(991,9298185900393027739715),(994,711649014467035166),(1009,4464643547774856167504),(1011,1008905832266203164),(1017,131956697145449),(1028,123151744991256),(1033,1026907584580100126),(1040,85772174852112),(1055,1564844),(1057,977398225181523992),(1060,1360031),(1061,981897982155882520),(1089,1720439935150284831),(1095,11275280437),(1103,1085493419445690537),(1114,210013029818430),(1115,3416421),(1117,3383639),(1118,3416445),(1119,3121505),(1120,37783433354953239219109968),(1121,4612235516962065334364),(1122,4612235513113774637133),(1124,1585335794821406751),(1127,3383679),(1133,977347095474798616),(1138,136349642825769),(1140,277332120402534598015944507438),(1143,4501537039220810170460),(1144,495449291633590334),(1145,977365238222078024),(1147,1720439935150301243),(1148,3416405),(1150,9335137996365948010692),(1151,3514721),(1152,1720443785052012638),(1153,3449173),(1156,2150128559605231334346751075393563),(1163,9150274193224595308596),(1164,9445872508951536042172),(1165,1153060608666992819),(1166,262470492037476332793191841836),(1167,11946762375),(1168,1819512527466643500),(1169,117110606307475),(1171,1458239),(1173,8449599696438547349637),(1175,12752068743),(1177,6896281739058667973788143892611076),(1181,1116972980930379896),(1185,8855464059666629992472),(1188,3514709),(1189,9297843613625530097688),(1191,117658012614742),(1192,3449209),(1195,1728678),(1198,1044931881915711623),(1202,1873566170973118495),(1203,1711436584387518493),(1205,1368104),(1213,3137879),(1214,3449161),(1215,257520848090887012944982867976),(1216,1458345),(1217,31435650401713008532832264),(1218,3514711),(1221,15973810342),(1222,102762421323924269040902169),(1225,5608467797629438206005),(1226,1720443782971244575),(1232,262463237744553761983627837444),(1236,990910679573217413),(1238,99136086640987943144554504),(1241,107599010140684363212816420),(1244,139100368904339),(1249,12544222866021097578525),(1250,99136086640974748803276808),(1251,1585329197751713865),(1256,1585329197751697481),(1257,3579091739247999762454),(1258,3514697),(1259,1585329197751713809),(1266,117658348167263),(1276,11946811561),(1278,125906699329705),(1296,3481929),(1297,79172421296209),(1303,1585320401457291293),(1305,14020088513050473963612),(1312,12986944728738600427593),(1313,12544348966810663755796),(1316,1482918),(1325,107598235323386772274618404),(1332,123709488251078),(1341,9445872513900143747260),(1348,1458351),(1350,563016480854884414),(1351,138003206561990),(1356,123709958054101),(1361,8560320698771720708229),(1363,12544222866020157857817),(1367,37783101313563760603562032),(1371,1458311),(1373,14020088513048594579485),(1378,6678405983748827086872),(1384,1531277205727518788),(1386,3579091739247865479188),(1390,136349710483552),(1392,1711436585461653564),(1394,1711436584052023325),(1395,1711436585461653596),(1396,1720442135784071215),(1403,3579082728198776283156),(1406,990910129817288852),(1412,193520556802079),(1414,4612231011163414446111),(1419,851249057170784348),(1424,140750106263727),(1425,140750106263711),(1426,31435650401713008532815880),(1430,8412688192243149996164),(1433,4612217496516040556606),(1439,563003285909766175),(1440,136349978918942),(1443,3579091735398031007769),(1448,1585335794821480533),(1450,1433769),(1451,8154415727273508487300),(1453,3579051190354920579097),(1454,118761685926023),(1460,3579051190354920579092),(1461,1720443783441211454),(1468,113945760035719670531948623),(1472,4612235516962065334301),(1473,1585320401457192977),(1478,9445872513900143747292),(1480,68311614466530608119676990),(1482,1715924790651093072),(1483,3579091735398031204381),(1490,16980582616),(1492,4464643552722658508873),(1493,25233924200),(1494,23690420328),(1495,544992736026804316),(1496,1693419988264558665),(1497,13023964332520402362460),(1503,563003283292282909),(1504,4501537032073783246910),(1507,30528956027997586645917716),(1508,36574359943371621858451485),(1509,1153060609606910125),(1511,118761685926095),(1519,8560081976655523029127),(1523,1540278906819698713),(1527,1008928926910234782),(1532,1693419988264460361),(1534,1360019)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2668260 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2151c5f10001 0x1ab400042a7958a 0xaae4fe80008553 0x2159c7e70001) (w 0xa0c00042b59372 0xb0616280008507 0x2162c9230001 0x9bc0004195832a)) (q (w 0x8de11b800084df 0x20f3c1e70001 0x292400041cf839e 0xb6e1cb800085ab) (w 0x2172c34b0001 0xee400043058742 0x28e0518000860f 0x2086c10d0001))) (q (q (w 0xf4000428f851e 0x2ee05d8000807b 0x2094c1290001 0xc4000403b8076) (w 0x602680008063 0x10ca026c00d10d9 0x23e427a810b05fe 0x167445a872f116e)) (q (w 0x18142b0855f0c06 0x2c5a17fc72d119e 0x28e05182ab09e6 0x28c439827b10a1) (w 0x11240d883a90b72 0x16fc0ac8153065e 0x28e06081d710c2 0x2de42e8857b0149)))) (q (q (q (w 0x1cbc45e85cf0a66 0x1cd431b872d119e 0x9ee34381b083af 0x29ea0ebc37b03ad) (w 0x21ea0abc51502ae 0x16e427742ab801a 0x44e21181128613 0xc4620083b70301)) (q (w 0xc662218b9512cd 0x23a190c0d51255 0xa5455d40038006 0xf601e8878811f) (w 0x1b72194c153110d 0x8d4452432b8892 0x2634272844902ce 0xcbe27f805d05f2))) (q (q (w 0x444389ad1141 0x10ec19443318182 0x8942158331114a 0x288419787b902de) (w 0xbe4329865511f2 0xca644884ff00ba 0x8e2197c43b0aed 0x3fc04f812d02de)) (q (w 0x176194805d01ee 0x174194c0271019 0xcbc1e9405d839e 0xcbe0d187051292) (w 0x54c47c8965110d 0xcbc52d85a3079e 0x59c07c84ff05f2 0xad406388a503be))))) (q (q (q (q (w 0x224419481dd1276 0x17426681cd039e 0x1761008ab70402 0x1bb40d888c9110d) (w 0x221a0e6c449044a 0x73445280c116b6 0x68c27f805d0f72 0x133415d81dd0652)) (q (w 0x224417c8201035e 0x2da4443405d839e 0x6bc15d88a50182 0x2b742248af6839b) (w 0x1b740d782bb039a 0x2c2456e41cd8f32 0x43419582250dda 0x13fc0e6809f0466))) (q (q (w 0x1440e7889105f2 0x43602e87990436 0x5cc49d80c30551 0x4a4086880d123e) (w 0x1e6410d84cd00a2 0x1ee202ec20100ba 0x221c23c814d172e 0x8f412e82bb02b2)) (q (w 0xa2c0d3410d9276 0x189c046812f057a 0x167c1d882fb00fa 0x270c1e982e10b4e) (w 0x1bb4375864511f2 0xe6c23c84990dee 0x203402d843d016e 0x5543bb8037108e)))) (q (q (q (w 0x564443814d0f72 0x7942fb88a480b7 0xb5c16781b5177e 0x24bc2d7853d081a) (w 0x247c5aa819701de 0x53444387b900b6 0x16e086801102b2 0x1f61568bbf1149)) (q (w 0x17dc26d82d70db5 0x22440c185550d52 0x23e41e982b105e2 0x2efc24c88a50dda) (w 0x1ee421e80b708f2 0x5543bb839b029a 0x1ee403e8159110e 0x185c0ac8887029a))) (q (q (w 0x21c202dc89900b6 0x1f61e2843b0146 0x8e2046c5070cd1 0x11cc25a40a38512) (w 0x4f205bc8cf1176 0x11e444140ef88e6 0x4a6243873c821b 0x4be15383070f11)) (q (w 0x1e6409ec68f0f11 0x742fe87970c1e 0x343cc418389c2 0x3043c7813d032f) (w 0x7362dc8bc0834f 0x131c53d87990b9a 0x10ac0d387970c26 0x1e3c23c84e10306)))))) (q (q (q (q (q (w 0x1df416382bb0182 0x60e41f85550592 0x8d20d3c13d0f2d 0x88c08582ff02ce) (w 0x1cb445b88cf021a 0x1e5c4a182cb0e5e 0x1e4423c879300d6 0x42e060878f0b72)) (q (w 0x71c023842b0035 0x1e3c23c810b0ae2 0x65c3c8878b0182 0x1cdc0d481c68217) (w 0x1e642dc8bf9034e 0x3043c78479001a 0x4f4023410d8f22 0x2e9209ec0c10f1e))) (q (q (w 0x43409e879911b6 0xaec0c1810b078a 0x42e164877d107e 0x8f416689a901c1) (w 0x6c40a989810402 0x159c5e7884b08aa 0xa0a086c401076e 0x54c192413d8402)) (q (w 0x90c03d81b1027a 0x1d4c45e895117f2 0x4343c689950ea2 0xb243be883f0576) (w 0x1e6c2dc87910b9e 0x1cc4546410d8216 0x1df4086878f08f2 0x42c3cd82bb0592)))) (q (q (q (w 0x2c32086c00d0f32 0x227c3c4804f0a0e 0x4f60068799096e 0x3409e875d08f9) (w 0x60e3ae81b0827b 0x1e3c0c1889f0361 0x4340ca84b7027a 0x1df441f82c70576)) (q (w 0x436085879b0592 0x173c26381cd0f31 0x4f63c5843b08f2 0x65409e84c9111d) (w 0x1df4085879b021a 0x4f60cb82bb0592 0x22f40a9808f0ef5 0x16e42e786010ea2))) (q (q (w 0x162c28b888e8307 0x193c2a581830aba 0x42c0ca879b0c3a 0x1e2c15d82c3107e) (w 0x60e09e878f021a 0xe439283c70bd5 0x2f43528231051a 0x19dc360891d0aea)) (q (w 0x11143848601014a 0x23e445e88cf13aa 0x1cb439b848508fe 0x14045d88a8d0e5e) (w 0x16e410481830f2e 0xb243be879300d6 0x1e6c3c585cf03a6 0x4f43c787890972))))) (q (q (q (q (w 0x20fc085810d032a 0xc1a01cc1970576 0x22f40a9877b011e 0xc5c27d85c10e5e) (w 0x1cba047c78b0ae2 0x1e4c03585c103ae 0x4bc15440a58b72 0x8042dc8173123e)) (q (w 0x1e5c4a180a50362 0x343cc85b9011e 0x23e3c8878b0b9e 0x343cc872b0349) (w 0xe43c8808f0f1e 0x42c3cd810d0f16 0xb1c164883f0efa 0x26432d82da8073))) (q (q (w 0x3a43dd408f8a1a 0x1a5c026409982fe 0xe7c25040a5801a 0x13d401e818e817b) (w 0x73c43982ab0b7e 0x22f45738046807b 0x1704397828700fa 0x73c43982ab007a)) (q (w 0xf4051866880fb 0x16e403e886101ae 0x5343d6407d8556 0x1eb203ec07d0886) (w 0x9b443040a3853a 0x21f4249814d005a 0x16e42e0873700fa 0x21f2016c2ab007a)))) (q (q (q (w 0x2182074c07d04da 0x1cbc42880e905b2 0x21cc01e85b90b82 0x3a60b382ab039e) (w 0x10f449983010449 0x35c1478861006e 0x21d407481df013e 0x16e42e0872f11f2)) (q (w 0xaac0e78873007a 0x11dc03e887d015e 0x1f443e80a3005a 0x10840e4402d929e) (w 0x5640a680af08d2 0x3dc596800b04ae 0xedc20280d7078a 0xb413b821506be))) (q (q (w 0x76c0898262807b 0x9dc12b82e902de 0x1f606b8143042a 0x101406b81c10205) (w 0xf40c9804e8147 0x28c03e830b02b2 0x40a01ec02d042a 0xac109407d81a6)) (q (w 0x8ca03ec0d300fa 0xc1c40440e981a6 0x3dc0ef818510fe 0x85c0df410b81a6) (w 0x13c279818500d2 0xc1c046866910fe 0x5bc02887af0892 0x3a4172810b0512))))))) (q (q (q (q (q (q (w 0x23cc20588870b72 0xf4016886300fa 0x9bc361403d82b2 0x13cc28384fb009e) (w 0xb3c0d7407d8136 0x6cc074c0b9011b 0xf40ac86f90186 0xc9c2338258807b)) (q (w 0x13a085c3fd151e 0x68416a410d82f6 0x11a01ec03d0227 0x126a097c5030a0e) (w 0x213c2838bad08d6 0xf406780d702fe 0x166409785c0827b 0x1bbc47c8951079a))) (q (q (w 0x44c362417b8dda 0x1b0a0c1c0c301a6 0xac41708037039e 0x23e43978baa806f) (w 0x940c1838d006e 0x4f40bd8497025e 0x34c04f804f08d6 0x33c06b817f0186)) (q (w 0x23e40f64025807a 0xffc2e083ab0e5e 0x4bc04f83050b72 0x9c201bc03d005a) (w 0x9401b813d8226 0xaec5864025809e 0xde12881af0f92 0x10141db814d05c5)))) (q (q (q (w 0x124c097803704ee 0x4aa01bc04f0bc2 0xa1c3e7412b9446 0x1f1a0bdc5b9034a) (w 0x6bc0ca817b034a 0x9401b812f0286 0x96027803d005a 0x6bc08082d70215)) (q (w 0xde0578239060a 0xda080c43d1611 0x2d201bc1430926 0x28e06b84050146) (w 0x28c01e814d006d 0xb401282e5015e 0x1c4c03e8460804b 0x1ea201bc0170d8a))) (q (q (w 0x9201ec84f087a 0x17442e4025804e 0x28c43681430fae 0x34012802d011a) (w 0x9e2398a8c804b 0x7a016c07d0d89 0xa943bf405d8a06 0x23639688cf0902)) (q (w 0xb92051c20101d1 0x221c0f889170432 0x27c01283e3008e 0x2d60c580a301ae) (w 0x1a1205ec6ed0179 0x2572074c00302fe 0x1fca085c0630452 0x1f4027810b046e))))) (q (q (q (q (w 0x30c06b80d30a0e 0x1dc203ec4f30146 0x290c11388f9017a 0x1ec443f8bdf087a) (w 0x33c04f808f0336 0xc10483ad0146 0x1740278063040a 0x26c42d84f5004a)) (q (w 0x13cc05180c301a6 0x18c027405d80fa 0x1742b880b480c7 0x176012820900fa) (w 0x221c074847302c9 0x5b447c86ed02b2 0x1743dc844910ba 0x28c06b80cf013e))) (q (q (w 0x24ea02ec0250006 0x9402e801f0226 0x4f405180c301a6 0xc62012c00d0146) (w 0xd0c155405d88f2 0x149a03ec46b08e6 0x13a047c22d16ba 0x153c5e540a38376)) (q (w 0x2f6544801c816b 0x1dca061c51711f9 0xf5c1b340cf8582 0x33c24782330002) (w 0xd1419f809b04d2 0x1b8400486e90182 0x1ba44fc8078819f 0x7448c80410b5e)))) (q (q (q (w 0xba423182af0aa6 0x33c39e809b0c26 0x1b8419c833f068a 0x1e60b180788083) (w 0x26c28e86e9098e 0xd14067873d05d2 0x34e3708339067e 0x55c32e80790dd1)) (q (w 0x10406980e1015e 0xba407b80cf0e7a 0x184c19c8345067e 0x149a020c09b0dc2) (w 0x24ec00486e9080a 0xcfc020884b001a 0x1063708339068a 0x13ec02780c30d85))) (q (q (w 0xba4177809b0a0e 0x534080801680f3 0x1cdc47f81430f8a 0x1e402086c71756) (w 0x9a442586e10d8a 0x1e619f8339068a 0x1b8403c80c10df1 0xe3c1f386f480f3)) (q (w 0x4dc04d80790e7a 0xce437083450082 0x94c01d4079867e 0x24e06d80928077) (w 0x2fe2057c3370439 0x78400140c38b76 0x34e2de827c819f 0x83a044c0890005)))))) (q (q (q (q (q (w 0x16f41e540d78402 0x4062218b0881d3 0xb7a085c5210a3d 0x148c474412f801a) (w 0x4f62dc8188826f 0x13a0abc5bd049d 0x5d40274163843e 0x5b60b9804e82cb)) (q (w 0x13a0b9c217009d 0x8a40274175844e 0x60e28b804e82f7 0x13a0c2c50d009d) (w 0x1a402741898a22 0x19e033804e80d3 0x13a030c061009d 0x644027417982f2))) (q (q (w 0x63e0cd804e8317 0x13a0bbc177009d 0x6dc027417d82fa 0x64e0da804e8323) (w 0x13a0cac1bd009d 0x68c037404f8372 0x2362dd808c80df 0x20cdc0790049)) (q (w 0x26c0cd823316ae 0x10603c80410dc2 0x24ec0c18267039d 0x136203cc09b0a2a) (w 0x5ec0ca410d821a 0x9ac134810c8337 0x1bd403c82e905de 0x26c263893a8347)))) (q (q (q (w 0x69e4b584ec834b 0x1e417581a985de 0x6c6133802480f3 0x1e60d281a300f2) (w 0xda03bc077008d 0x11e43e2813f028e 0x1be402085b9175e 0x1b0c36284fb1276)) (q (w 0xbb4174819900f2 0xde020893b0df2 0x6a203cc1830219 0x436175809b0312) (w 0x3449d41998362 0x264c0ccc1990347 0x25ac13041a58346 0xf6425183668353))) (q (q (w 0x6ce17483b70802 0xcb418982ed14d1 0x11241e986cf1442 0x1c4c00b80590156) (w 0xb4020815b02a6 0x1dc0d986c705f2 0x68c13580790d86 0xbbc0d281990dea)) (q (w 0xda00bc09b05d2 0x1b1c0d281a30b7e 0x16e4143402d802e 0x1dc13580790d86) (w 0xbbc174809b0082 0x68c0d281990dea 0x5e01680170df2 0x66437a826b0219))))) (q (q (q (q (w 0x2ff400b402d8346 0x5a01bc02b002f 0x21c024401780d2 0x1260c1858c8083) (w 0x4a203bcbfd0059 0xedc2d840798912 0x1ddc0a789c4810f 0x243c540ab90ba)) (q (w 0xe40d4410d8f36 0x16fc47282690253 0xaec2d9805e8353 0x22ec4b5826104be) (w 0x6ce396805f919e 0x642032c5b900ca 0x63c13041b582fa 0x6e6011811e836f))) (q (q (w 0x23a0ddc30b0d99 0x2e1db800b0086 0x65200bc96b002d 0x10e130825f03fa) (w 0x1be0aa806f0205 0x192047c96b05a9 0x1f340ca848309e6 0x98430b82c902c6)) (q (w 0x196006888712d6 0x194031806900ed 0x3444381b112d6 0x25ac0c4819480cb) (w 0x6564b5898a80ef 0x28a0d8c00d110d 0x62c06b40438086 0x64a028c1dd00a2)))) (q (q (q (w 0x3c01640a382ce 0x692007c0150026 0x81a009c06300d2 0x63c16a401582da) (w 0x56101801480c7 0x14a2034c06510e1 0xec0ef40d783aa 0x696034878e8077)) (q (w 0x39c4b580170085 0x1e22021c185096e 0x1e420dec7970a02 0x943c541bf804a) (w 0x26a0e0c26704d6 0xba033c06100ce 0x3540cc409b81b6 0x6664b5884881b7))) (q (q (w 0x16cc1ff838709e1 0xc744b5825f12ae 0x52e0a5812a8393 0x2ea4068c47901a1) (w 0x4fc3be41cd8b72 0x2ea423c81cd03ab 0x6643e441cd8b72 0x11e409d87d483af)) (q (w 0x52c24f413b8f2e 0x1cdc47f813b0297 0x9a40e687971756 0x23fc068814a8277) (w 0x16e43c485c10e6e 0x1e7209dc13b04d2 0x11e43f1843d0332 0x75c2dc8ba90732)))))))) (q (q (q (q (q (q (q (w 0x52e2dc8ba908f2 0x2c2409581410fa9 0x1e5c3db843d0fc6 0x1cdc47f814b10d6) (w 0x9a409d85b90b82 0x4ac0a087c68297 0x1e245e487e308f2 0x9a43d4803d0b72)) (q (w 0xf609d814b109e 0x752095cbfd0025 0x1d6a068c47901a2 0x127c1cd814d02a2) (w 0x170439b88ff01a2 0x1e22068c2690b72 0x3460688269029a 0x10f43bd81430f39))) (q (q (w 0x1cdc47f84790942 0x5543af413b9756 0x1d6a0a0c4790286 0xe6c0a0877d028e) (w 0x4ee06884790276 0x28bc1cd88210ef5 0x1cdc47f813b093e 0x34613480d11756)) (q (w 0x1daa09dc4790851 0x4ec24f839b02aa 0x16e42e0873711fe 0x15c402380d1056e) (w 0x62c270403d807a 0x1dc01b819081a3 0x6f40db817b12d6 0x10c3f9413b8072)))) (q (q (q (w 0x25ac09580768283 0x4ec0a0812b82f6 0xf6134803d09e6 0x6b209dc1f50415) (w 0x3ea0a0c561041a 0x16bc2fd40fb88ee 0x15ac1ad800e828f 0x3e2c9858b0b56)) (q (w 0xedc0628b5d0345 0xd94057873c8297 0x5f4551804e815f 0x39c04581a300e6) (w 0x13e4b58185096e 0x3e5c68547001d 0x16617c80591649 0x2392039c94b0f15))) (q (q (w 0x5cc590417d801a 0x45c55b81fa82e7 0x5cc05e809503d2 0x10ac04185530b5e) (w 0x25ac5fe4083855e 0xb205ec04f012b 0x13a017c1fb005e 0x25401740118022)) (q (w 0x20c309842b0022 0x13e16b81b68023 0xbc45928151029d 0x11e402781fb15fa) (w 0x21743eb83990dfe 0x184c4508011027e 0x46443842b0106 0x2e340c185d9001d))))) (q (q (q (q (w 0x2f4309801d02f6 0x25ac303400f8856 0x15e4115855d0e7a 0x5cc2ed853103a2) (w 0x61c2fc85fd0e82 0x7dc37886371142 0x158404285d4809f 0x3ec478811503a6)) (q (w 0x6413082bb107e 0x7dc37b866108f2 0x2bf433281468107 0x2ff404180e104be) (w 0x6643eb896b0d12 0x10ac450885d0732 0x10c422088471132 0x3c00887b9110e))) (q (q (w 0x3e006879902fa 0x7441f818b04c1 0x10ac0be800f038e 0x4623c8b40801f) (w 0x5d41c0896b0145 0x2c943bb86ed0096 0xe6417c8059093e 0x217444888a10dfe)) (q (w 0x7605e80110162 0x21b421e87b90f32 0x23940068887001e 0x5ec0ce4059801a) (w 0x184c47281c7055e 0x10f43dc842b00b2 0x34443800f10da 0x12dc073802e801f)))) (q (q (q (w 0x1574097402f830a 0x13141a483130966 0x53c12286ff1306 0x22442998ae110ba) (w 0x22f44b58bfd005e 0xe7c29286ed116e 0x5443eb877708f2 0x10ec436842b027e)) (q (w 0x229445084430f72 0x221c3cc800f11ca 0x443dc402f801a 0x1140cd40118886) (w 0x2540d14045831e 0x16604d8183008a 0x6dc0c88177107d 0xdfc0244083831e))) (q (q (w 0xa1439e84cb070e 0x8f404e810f15fa 0xc9c04181a30192 0x60c04d805907fe) (w 0x1260bd813f076e 0x21743bb814f0709 0x1dc015819080b3 0x20e0bd818912d6)) (q (w 0x114279815100b1 0x20c01683ff0626 0xe6c5c84045876e 0xf641f981510eee) (w 0x6dc12f82bb0b66 0x20c016830f031e 0xc9c02283b710ba 0x254443813f008a)))))) (q (q (q (q (q (w 0x10ac008886d0092 0x229421d84430f72 0x3c01788e5110e 0x21b2007c00d0f32) (w 0x22943dc84491532 0xc42008c00f0182 0x6d2017c4870912 0x13ac18e802d019a)) (q (w 0x25ac0d380e717fa 0xbc0084045896e 0x1ee4224886d0856 0xbe00780c1114a) (w 0x20fc01481630325 0xb40b38261028a 0xccc5fe824b061a 0x44235807912d6))) (q (q (w 0x1d2c39f863b119e 0x1004017889100f6 0x1124054829510da 0x229445085cf0f72) (w 0xa63cc800f0182 0xa2017c1850089 0xa6472800f02a6 0x4600781530021)) (q (w 0x6242c98361010d 0x10ac3dc844910da 0x5ec30e80c1114a 0xa40088079074a) (w 0x23940078153001e 0x26a40a5400f801a 0xedc42180330023 0x3dc21583e310da)))) (q (q (q (w 0x1a640074029801e 0x1b72014c8870052 0x56401440338886 0x13a007c00d001e) (w 0x92c144802982be 0x5d4033819302ce 0xe645fe80a902ba 0xccc37b863b0dfe)) (q (w 0x25ac0cc87d708f2 0x21744e886eb119e 0x1e643dc800f017a 0x4ba022c8871142) (w 0x97c13085b301d6 0x2284055831307fe 0x1b9a024c85d0dfe 0x3c4b3874911fe))) (q (q (w 0x114027c8a51142 0x13c2022c7b9110e 0x96c2d9823b0482 0x1040164059907e) (w 0x19c0c9805902ca 0x1bbc4be804902ea 0x2f45fe885d13a2 0xedc065831d12d6)) (q (w 0x2f1a020c8a1001e 0x2f4448885d0732 0x2284007804110da 0x1e643dc80a9110e) (w 0x221c3dc804f008a 0x2f437f80288083 0x6641cc87d712d6 0x2284443846310ba))))) (q (q (q (q (w 0x744364029855e 0x10444387990052 0x224429988c2803b 0x228401785cf08f2) (w 0x229409f87d7001e 0x764438041003a 0xa613080d105b9 0x740bd86130592)) (q (w 0x57403080368083 0x5ec4b580770322 0x10600e80410312 0xdc125822f156d) (w 0x25ac03b819102ce 0xa544b3874b0c76 0x2a40c48041114a 0x5ec44387990f72))) (q (q (w 0x63c12f4041803a 0x7ac04e8165005a 0x49409381231236 0xb7441f81c70a9e) (w 0x740bd82af0c26 0x5940f540458082 0x8f429e802d00ea 0x6dc130825d0316)) (q (w 0x15740c481948093 0x14c402482bb11e2 0x173c59f88c10512 0x4fc3eb817b08f2) (w 0x54442e87770736 0x10402288a5001e 0x764728887003a 0x15e42b0855f00e1)))) (q (q (q (w 0x56c3bb4041873a 0x217442388990082 0x9fc3eb87470c6e 0x1d2c32f87990152) (w 0xa54450853305a2 0x3c00e80c1114a 0x217401788910dfe 0xbc44840418f72)) (q (w 0x1ee44508035005f 0x21b400e80c1114a 0xd642e87990082 0x25ac0498bfd0269) (w 0xedc54c8489090e 0xd601a801d0802 0x229400780e3005d 0x2174450801d0182))) (q (q (w 0xbe472803510da 0x129c2a881890b25 0x10041fc82b900f2 0x3040bd861d076e) (w 0xd600e802f02a6 0x2ba403f856303f1 0x1884338818d057e 0x60c33181910c56)) (q (w 0x7640b8859905e6 0xf4c44881670042 0x21b44c6844b0d72 0x41c0848105006a) (w 0x5243eb811d023e 0x1d1432f88cf1206 0x3c2f5874b0e7e 0x21740bd88471132))))))) (q (q (q (q (q (q (w 0x1ee414a87990152 0x22942e7802f02a6 0x3e472801d0182 0x7602d81430fad) (w 0x32c0c04021801e 0xbe1db8bcf091a 0xc8401ac3230345 0x2f3c1fc80cb091e)) (q (w 0x3dc42183b716ba 0x21b4421802f07c6 0xbe1f1800f01ee 0x123406580110c85) (w 0x3dc42183b7179e 0x14c1ec401187c6 0x2f3c06580111352 0xedc421802f0686))) (q (q (w 0x3c07b83e310da 0x44010885c8023 0x50c02e87d68023 0x21741cc87b9001e) (w 0x444508887114a 0x8606a81ba8023 0x460088159001d 0x2d7405780210069)) (q (w 0xedc1f180f71086 0xbe1bb81c68043 0xd611789270b35 0x50c0818bef0271) (w 0xd4125809f00de 0x1d2c39f863b119e 0x2f3c005888712ce 0xedc1f180f71086)))) (q (q (q (w 0xa54007834308d6 0x22440b5802f114a 0xedc4218021179e 0x4ac3dc80f707c6) (w 0x2e00786170022 0x3c005801d10d9 0x534007815910ba 0x275a005c00d001e)) (q (w 0x54402f87770dd6 0xd3c45284430f72 0x21ec2de88a108e6 0x71430b400f8016) (w 0x12dc0c2896b0116 0x4bc18980aa8023 0x1d5c480855d02a2 0xbf425980a1130a))) (q (q (w 0x9143dc89b3098a 0x1acc37e807b052a 0x3b4241805f0e7e 0x16f444c88490fae) (w 0x173c3cc800b10f6 0x2244299885d0dfe 0x25ac06088a51142 0x3c4438011003b)) (q (w 0x2c1a7887a801f 0x3e472800e8043 0x2242010c0211149 0x72017c88704f6) (w 0x221c01784b900ae 0x17ac3a488ff0f3e 0x228400780210b9e 0x76005887b10ba))))) (q (q (q (q (w 0x2244017c8e50021 0xde431b8280806b 0x28cc39f8747119e 0x211c01a84f70a66) (w 0x3c43d85bd1132 0x2c42e85cf1142 0x8400e8293051a 0x1a7c39381fe8083)) (q (w 0x1bfc17a8aaf0af6 0x19b431b802f1122 0x1d143a388cf12fa 0x14e41ca85e70e7e) (w 0x21ec2de88990082 0x21742e788a1001e 0xa4c14687990016 0x24200ec021003a))) (q (q (w 0x9e43eb820b03a6 0x19f41c18b6b01a6 0x226439f88bb119e 0x21ec1d9847b0b9e) (w 0x2b9c01a402f8016 0x3c2de8799005e 0x21ec00e80211142 0x184c014400f8016)) (q (w 0x25ec1a6401d82f6 0x1b04056871505ce 0x1bac00380ff0cee 0xb4c257873f0ca2) (w 0x16f402585cf0606 0x5ec0c4896b00ee 0x3c2b88899108e 0x1f5c23a879901da)))) (q (q (q (w 0xd3c452885d0922 0x86472800b10f6 0x644015841300d9 0x6244b5807702b6) (w 0x84443800f02f6 0x17c375400f91ca 0x16f4239849f0043 0x2c43d88a10732)) (q (w 0x6418a402990ba 0x1f5c44180f505ce 0x1ccc0d082bb0286 0x211c2de829f014e) (w 0x22ec42e88a11132 0x1bac3788637119e 0xb4c014807d093e 0x21ec45281f1001e))) (q (q (w 0x228442e83990016 0x2e0c0aa87768033 0x2174239835d0dd6 0xa415d801c8053) (w 0x76005800f10f6 0x4840b480b30495 0x1bac31d88bb0c82 0x1ddc3dc8b830dee)) (q (w 0x211c42e8155029a 0x21ec2398571001e 0x229400c801d0016 0x259c45f861e8033) (w 0x3c23986dd0886 0x228442e800b10f6 0x4da014c019003b 0x29c06983751482)))))) (q (q (q (q (q (w 0x233c05b88ff07d2 0x259c39f87491176 0x16f442e88470886 0xae005887b08e6) (w 0x1b72017c5950be5 0xa42b8800f0056 0x845c140198032 0x11cc2de81550eee)) (q (w 0x2c43d885d001e 0x17f40a382a08043 0x2282014c2ad0aaa 0x2682015c85d138e) (w 0x18dc44182550282 0x1bbc37888cf12fa 0x3c4079802b0dd6 0xa444881430fae))) (q (q (w 0x7c403e8899108e 0x185c0e985bd001e 0x2174450800b10f6 0x2cc0dc897e8053) (w 0x220c490862d00aa 0x50c3eb80f101e6 0x197c46786370282 0x1ee437b86eb0de2)) (q (w 0xa421584630c3e 0x211c2de861703a6 0x14141cc887b1132 0x7c403e885d1142) (w 0x64452800f0016 0x185a00cc01d0042 0x1bac467829b016a 0x184c0aa87771706)))) (q (q (q (w 0x7623985bd114a 0x3c42e80190066 0x191a015c00b10f6 0x107c38781d304f2) (w 0x4dc18d86170766 0x34c35d80970726 0x233c47f8b6b1202 0xac2f5873f0e92)) (q (w 0x16f4239801d0b9e 0x21740078899108e 0x642b8800b10f6 0x19dc1bc86ea8033) (w 0xa442208431093e 0x1b72015c39908e6 0x158405b4033852a 0x127c3dc86eb0056))) (q (q (w 0x3c44c8847029a 0x2c43d84730032 0x10ac014885d0732 0xa645288a10042) (w 0xbdc01189090235 0x44402a80b312fe 0x19d40e181430fae 0x18dc47b814101ae)) (q (w 0x1bc445d88cf06f2 0x211c014879f0dd6 0x16f400c800f1132 0x84282839908e6) (w 0x2174005887b1142 0x8600c800f0066 0x84019801d10b9 0x2c43d8019001e))))) (q (q (q (q (w 0x6606280da8017 0x34007800b15b9 0x2ada007c1a90017 0x64401b80e70b66) (w 0x25ac0c4817b0336 0x1f34239805e803b 0x8e22788888043 0x432014c4790499)) (q (w 0x253c007402b8006 0xd6095800e8067 0x221201bc159001d 0x10600780370256) (w 0x64c18f81650059 0x91c0098163025e 0x9845fe86170b66 0x3c4b581c904be))) (q (q (w 0x4e02085710066 0x4c01b804300d1 0x5640324013801e 0x40a009c013001e) (w 0x10141868019002e 0x663f985c0802f 0xd402f80110e5a 0x4c239800b0b72)) (q (w 0xd45d488788023 0x21444b5884913ca 0x4400585b90026 0x3e00780170023) (w 0x4c007803d0021 0x2e00582670016 0xdcc046400f839e 0x10bc09b872d119e)))) (q (q (q (w 0x1dec01f80dd0856 0x3bc074864b000e 0x22f42e78473004e 0x23fc39688cf0e5e) (w 0x202008c00b0e6e 0x10bc09b40138016 0x1c24d800501d2 0x1cbc45e84730c96)) (q (w 0x1cdc47f872d119e 0x5bc01d40058b9e 0x5e005817f0886 0x6ba013c00b0395) (w 0x2c05c40338016 0xde00581de806b 0x37a01dc00b01b9 0x2c14c403d8016))) (q (q (w 0x1060058200807f 0x882021c00b0421 0x2c11940458016 0x12e00582348093) (w 0x67a027c00b047d 0x2c14340538016 0x16600582a280ab 0x178a02dc00b0565)) (q (w 0x2c15a405d8016 0x19e00582c480c3 0x2ea034c00b060d 0x2c018406d8016) (w 0x600580008063 0x31a037c00b03c5 0x2c12840718016 0x1de005816e80eb))))))))) (q (q (q (q (q (q (w 0x36203cc00b03cd 0x2c012407b8016 0x1f60058112804b 0x5b203fc00b02f1) (w 0x2c00a40818016 0x18e0058062802b 0x6fa028c00b00a1 0x2c04740838016)) (q (w 0x1ee03d802c8017 0xb201ac0770069 0x9a029c06700a6 0xb2013c03d00fe) (w 0x14a01ec0610086 0x10e020806300a2 0x5602080150999 0x185a030c04310de))) (q (q (w 0x13ec02340678102 0x2c245d78bb30103 0x11e40318067002e 0x1f2200bc00f10ca) (w 0x184021801700ea 0xd601d8034802f 0x5e00b804310c5 0x9ac020803904b9)) (q (w 0x5e00b8039804a 0x1e2030c0250251 0x19c02380370ae2 0x1f6203cc07700c6) (w 0x23fc58487cf15ce 0x3c3978737117a 0x26402385710032 0x3c1e285b900f2)))) (q (q (q (w 0x1c6038807a8033 0x1dc0318067006e 0x1f3c02a87d880ef 0xa5c0854055801e) (w 0x17ac5d482bf05e6 0x2a9c57285cf0bce 0x224c47c88bd168e 0x2c2400d86ed0f62)) (q (w 0x1dc04c805508f2 0x1841e285b90032 0x5c03a8015001e 0x11c27a80be802b) (w 0x222403887af00d2 0x144033804b006e 0x21fc41a888100c6 0x3c00b85b9002a))) (q (q (w 0x7445040158072 0x11e443685830a66 0x229444880450086 0xcd200bc00f110e) (w 0x17401f80290ac6 0x2b5407c81308033 0x6e23c82bd04ea 0x12fc26080fd0355)) (q (w 0x2b4456a81ef03e6 0x17400c82bf0052 0x198447c88cf0036 0x1bdc37686eb0cde) (w 0x160c5a88b3f0a82 0x464037886d0876 0x11e44628899108e 0x173c44880250f32))))) (q (q (q (q (w 0x263442e4019801e 0x23e403e805310da 0x40459f86ed0512 0x10400c87b90886) (w 0x22444528017008a 0x543cc887b110e 0xf200bc00f004a 0x2b5200cc041156e)) (q (w 0x2adc029886d014a 0x27c01982bb0032 0x114020804908f2 0x5444380170d12) (w 0x145fc4015801a 0xac3cc40058b7a 0x6613288a0802f 0x1f5c15d80ed02ad))) (q (q (w 0xc4591842b05ba 0x1a2400486130002 0xf8c00b801900da 0x582000c015004a) (w 0x23bc4e98273052e 0x4cc01788c51666 0x173c23985bd0886 0x5e2da8b2c8013)) (q (w 0x11c27d801117f1 0x16f403587990106 0x5a008c00f004a 0x4c01d803500fe) (w 0x1e940024013801e 0xfba002c00f0f62 0x233c010824906e6 0x7d413982971176)))) (q (q (q (w 0x2ccc2d088ef0dd6 0x16f400284430a5e 0x11c00a85cf08e6 0x9c016818f1092) (w 0xaec0db40058082 0x110c0138b33005a 0x4c00287b90082 0xf8c0088419009e)) (q (w 0x5401284730b7a 0x44135800f0002 0x4ea002c0150002 0x2ccc0768273052e) (w 0x110c00485a111de 0x2264448806f0f72 0x173c0088005108e 0x5423985bd0002))) (q (q (w 0x20400f4001801e 0x1e64041878b000b 0x204a004c00f004a 0x7c044825b0592) (w 0x3c020886512d6 0x440d98bf88023 0x11c13584730b7a 0x4fc09680ce8023)) (q (w 0x4443680890fae 0x11cc2de80010012 0x60068025002a 0x2f9a004c5bd00bd) (w 0x247407283c10b46 0x2b8429a88f7000e 0x233c47f81f50a46 0x2a3418488bd1176)))))) (q (q (q (q (w 0x1cbc396873716f2 0x16f43df82cb09ea 0x14cc2e785e108e6 0x1f40294007801e) (w 0xf8c020806d0d12 0x1bc3bd4011802a 0x1e6404184f501de 0x1ec2009c00f004a)) (q (w 0x22443f9806f01de 0x2e043dc4017801e 0x5c299800700de 0x15c400a84730026) (w 0x3400885cf0002 0x1cb40e080088023 0x219423985bd0596 0xc026800f0006))) (q (q (w 0xe0088001002a 0x150c04f8059032d 0x16f4041878b00e6 0x2600785e1004a) (w 0x224443287f3003d 0x160c4364013801e 0x11cc0098533000e 0x4400180090ae2)) (q (w 0x600680150002 0x400a80230361 0x120c076829e8007 0xb40c788490f9a) (w 0x541f181a5004e 0x13c13580410002 0x11c06184190e5a 0x1941f181a5110e)))) (q (q (w 0x3c000887f002a 0xec02d4007801a 0x13d42e0813d0f5e 0x220441a80150b7a) (w 0x443f8003000e 0xe00081b1001e 0xc431800510fd 0x6c40078001002a)) (q (w 0x13d400f40058002 0xc43180050362 0x3c00a800110fe 0x402b800a8003) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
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
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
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
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  intro h28 h44 h58 h63 h64 h75 h80 h81 h91 h96 h100 h115 h122
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u115 (R u91 Z3040 91) 115) 121)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2668260 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4024,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1166 85),Z2250,(R (R u63 Z3233 63) u64 64)⟩,⟨⟨(R Z323 u5 5),Z4135,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1482 85),(R u63 Z2399 63),Z3563⟩,⟨(R u80 Z604 80),Z1732,Z2664,Z3778⟩,⟨Z927,(R u101 Z1995 101),(R Z2885 u64 64),Z3922⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4045,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1221,(R u101 Z2304 101),Z3317⟩,⟨⟨Z465,Z4162,Z465,Z465⟩,Z1532,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3611⟩,⟨(R u80 Z698 80),(R Z1813 u100 100),(R u37 (R u21 Z2710 21) 37),Z3830⟩,⟨(R u115 (R u91 Z982 91) 115),Z2045,(R u57 Z2925 57),Z3943⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4094,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u28 Z1291 28),Z2344,Z3388⟩,⟨Z486,(R (R Z1574 u27 27) u32 32),Z2560,Z3665⟩,⟨(R u80 Z808 80),(R u101 Z1895 101),Z2771,Z3874⟩,⟨(R u21 Z1045 21),(R u121 Z2109 121),(R (R (R Z3073 u44 44) u58 58) u64 64),Z3964⟩⟩,⟨⟨⟨Z173,Z4114,Z173,Z173⟩,(R (R (R u91 (R Z1392 u75 75) 91) u92 92) u123 123),Z2373,Z3467⟩,⟨Z506,(R u37 (R u1 Z1666 1) 37),(R u115 Z2627 115),Z3733⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1937 101),(R u63 Z2815 63),Z3900⟩,⟨(R u85 Z1106 85),(R Z2169 u122 122),Z3158,Z3990⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4029,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1182,Z2256,(R u63 Z3237 63)⟩,⟨⟨Z343,Z4139,Z343,Z343⟩,Z1500,Z2413,Z3569⟩,⟨Z622,Z1757,(R u115 Z2674 115),Z3810⟩,⟨(R Z932 u81 81),(R u101 Z2000 101),Z2906,(R Z3928 u100 100)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4079 u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u96 Z1226 96),Z2325,Z3322⟩,⟨Z471,(R u96 Z1538 96),(R u80 Z2471 80),Z3635⟩,⟨Z722,(R Z1839 u44 44),(R u101 (R u85 Z2736 85) 101),Z3840⟩,⟨(R u28 Z1007 28),(R Z2060 u100 100),(R (R u57 Z2929 57) u58 58),(R Z3949 u100 100)⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4098,(R Z139 u75 75),(R Z139 u75 75)⟩,(R u28 Z1302 28),Z2348,Z3412⟩,⟨Z492,(R u96 (R u91 Z1585 91) 96),(R Z2567 u58 58),Z3707⟩,⟨(R u96 (R u80 Z813 80) 96),(R u101 (R Z1904 u69 69) 101),Z2791,Z3878⟩,⟨(R u85 Z1064 85),(R (R Z2138 u44 44) u58 58),(R (R (R Z3102 u92 92) u122 122) u123 123),Z3970⟩⟩,⟨⟨⟨Z181,Z4119,Z181,Z181⟩,(R u28 Z1410 28),Z2379,Z3509⟩,⟨Z516,(R u101 (R u65 Z1692 65) 101),(R (R u115 Z2641 115) u123 123),Z3756⟩,⟨Z897,Z1958,(R u115 Z2839 115),(R Z3906 u100 100)⟩,⟨(R u85 Z1112 85),(R Z2192 u44 44),(R (R Z3180 u58 58) u64 64),Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4036,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1195,Z2265,Z3304⟩,⟨⟨(R u1 Z408 1),Z4145,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1517,(R Z2434 u127 127),Z3586⟩,⟨(R Z665 u69 69),(R Z1762 u100 100),(R u115 Z2680 115),Z3821⟩,⟨(R u91 Z967 91),Z2019,Z2910,Z3932⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4083,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u57 Z1242 57),Z2333,Z3328⟩,⟨Z475,Z1543,Z2482,Z3651⟩,⟨(R Z747 u16 16),(R Z1844 u44 44),Z2753,Z3860⟩,⟨Z1022,(R u57 Z2074 57),(R u121 Z2942 121),Z3953⟩⟩,⟨⟨⟨Z152,(R Z4104 u100 100),Z152,Z152⟩,(R (R Z1337 u92 92) u122 122),Z2361,Z3432⟩,⟨Z498,(R u96 Z1636 96),Z2583,Z3713⟩,⟨(R u96 (R u80 Z817 80) 96),(R u37 Z1908 37),Z2795,Z3882⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R Z2142 u58 58),(R u57 Z3111 57),Z3975⟩⟩,⟨⟨⟨Z261,Z4124,Z261,Z261⟩,(R (R u28 Z1420 28) u32 32),Z2387,Z3517⟩,⟨Z525,Z1712,(R (R u115 Z2646 115) u123 123),Z3761⟩,⟨Z906,(R u37 Z1962 37),Z2859,Z3910⟩,⟨(R u21 Z1141 21),Z2198,(R (R Z3184 u58 58) u64 64),Z4009⟩⟩⟩,⟨⟨⟨⟨Z35,Z4040,Z35,Z35⟩,Z1215,(R Z2274 u100 100),(R u96 Z3308 96)⟩,⟨⟨(R u65 Z440 65),Z4156,(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1521 u32 32),(R (R Z2457 u16 16) u44 44),Z3602⟩,⟨Z671,(R Z1788 u51 51),Z2688,Z3826⟩,⟨(R u115 (R u91 Z971 91) 115),Z2028,(R u57 Z2921 57),Z3937⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4087,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u121 Z1271 121),Z2340,Z3337⟩,⟨Z479,Z1551,Z2541,Z3656⟩,⟨(R Z776 u75 75),(R u101 Z1890 101),Z2767,Z3864⟩,⟨Z1038,(R u121 Z2096 121),(R u63 (R u57 Z3000 57) 63),Z3958⟩⟩,⟨⟨⟨Z159,(R Z4109 u100 100),Z159,Z159⟩,(R u91 Z1378 91),Z2368,Z3439⟩,⟨Z502,(R u96 (R u80 Z1646 80) 96),(R Z2591 u122 122),Z3719⟩,⟨(R u96 (R u80 Z822 80) 96),(R u37 Z1913 37),Z2802,Z3886⟩,⟨(R u21 Z1082 21),(R Z2164 u122 122),(R u121 Z3137 121),Z3979⟩⟩,⟨⟨⟨Z305,Z4129,Z305,Z305⟩,(R u21 Z1461 21),(R u63 Z2392 63),Z3524⟩,⟨(R u28 Z568 28),Z1726,Z2660,Z3773⟩,⟨Z923,(R u37 Z1974 37),(R Z2880 u64 64),Z3916⟩,⟨Z1154,(R (R Z2219 u75 75) u123 123),(R Z3207 u122 122),Z4020⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4025,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u85 Z1168 85),Z2252,(R (R u63 Z3234 63) u64 64)⟩,⟨⟨(R Z326 u5 5),Z4136,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 Z1488 85),(R u63 Z2401 63),Z3564⟩,⟨(R (R Z615 u75 75) u92 92),Z1735,Z2665,Z3780⟩,⟨Z928,(R u101 Z1996 101),Z2887,Z3923⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4046,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u96 Z1222 96),(R u101 Z2311 101),Z3318⟩,⟨⟨Z466,Z4163,Z466,Z466⟩,Z1533,(R u80 Z2465 80),Z3613⟩,⟨(R u80 Z701 80),Z1822,(R u37 (R u21 Z2716 21) 37),Z3831⟩,⟨Z989,Z2047,(R u57 Z2926 57),Z3944⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4095,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1294,Z2345,Z3390⟩,⟨Z488,(R u96 (R u91 Z1580 91) 96),(R Z2562 u58 58),Z3668⟩,⟨(R u96 (R u80 Z809 80) 96),(R u101 Z1896 101),Z2776,Z3875⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2112,Z3095,Z3967⟩⟩,⟨⟨⟨Z175,Z4115,Z175,Z175⟩,(R (R u91 (R Z1393 u75 75) 91) u123 123),Z2374,Z3488⟩,⟨Z507,(R u37 (R u1 Z1672 1) 37),(R u115 Z2630 115),Z3739⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1938 101),(R u63 Z2826 63),Z3901⟩,⟨(R u85 Z1107 85),Z2170,Z3166,(R Z3993 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4030,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1188,Z2259,Z3301⟩,⟨⟨(R Z374 u16 16),Z4142,(R Z374 u16 16),(R Z374 u16 16)⟩,Z1506,Z2415,Z3570⟩,⟨Z625,Z1758,(R u115 Z2675 115),Z3814⟩,⟨(R Z934 u81 81),Z2011,Z2907,Z3929⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4080 u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u96 Z1228 96),Z2329,Z3323⟩,⟨Z472,(R u96 Z1539 96),(R u80 Z2474 80),Z3637⟩,⟨Z724,Z1841,(R u101 (R u85 Z2742 85) 101),Z3854⟩,⟨Z1012,Z2064,(R u121 Z2939 121),Z3950⟩⟩,⟨⟨⟨Z141,Z4099,Z141,Z141⟩,(R Z1313 u58 58),Z2349,Z3417⟩,⟨Z495,(R u96 Z1587 96),Z2573,Z3708⟩,⟨(R u80 Z814 80),Z1905,Z2792,Z3879⟩,⟨(R u85 Z1066 85),(R Z2139 u44 44),(R (R Z3103 u92 92) u123 123),Z3971⟩⟩,⟨⟨⟨Z184,Z4120,Z184,Z184⟩,(R u28 Z1414 28),Z2382,Z3512⟩,⟨Z517,(R u101 (R u65 Z1698 65) 101),(R (R u115 Z2642 115) u123 123),Z3758⟩,⟨Z898,(R u37 Z1959 37),Z2842,Z3907⟩,⟨Z1128,(R Z2193 u44 44),(R (R Z3181 u58 58) u64 64),Z4001⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4037,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1201,Z2268,(R u96 Z3305 96)⟩,⟨⟨(R u1 Z421 1),Z4146,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1518,Z2435,Z3587⟩,⟨(R Z668 u69 69),Z1765,(R u115 Z2682 115),Z3823⟩,⟨Z968,Z2022,Z2911,Z3934⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4084,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u57 Z1245 57),Z2335,Z3331⟩,⟨Z476,Z1544,Z2488,Z3652⟩,⟨(R Z748 u16 16),(R u37 Z1873 37),Z2764,Z3861⟩,⟨Z1031,(R u57 Z2076 57),(R u121 Z2943 121),Z3955⟩⟩,⟨⟨⟨Z156,(R Z4105 u100 100),Z156,Z156⟩,(R (R Z1338 u92 92) u122 122),Z2362,Z3433⟩,⟨Z499,(R u96 (R u80 Z1640 80) 96),Z2586,Z3715⟩,⟨(R u96 (R u80 Z819 80) 96),(R u37 Z1910 37),Z2796,Z3883⟩,⟨Z1076,(R (R Z2143 u44 44) u58 58),(R u57 Z3112 57),Z3976⟩⟩,⟨⟨⟨Z262,Z4125,Z262,Z262⟩,(R u21 Z1449 21),(R u63 Z2388 63),Z3519⟩,⟨Z530,Z1723,Z2647,Z3762⟩,⟨Z920,(R u37 Z1969 37),Z2860,Z3913⟩,⟨(R u21 Z1142 21),Z2201,Z3200,Z4011⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4041,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u96 Z1216 96),(R Z2275 u100 100),(R u96 Z3309 96)⟩,⟨⟨(R u65 Z441 65),Z4157,(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1524 u32 32),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3604⟩,⟨(R Z693 u16 16),(R Z1791 u51 51),Z2691,Z3827⟩,⟨(R u115 Z972 115),Z2029,(R u57 Z2922 57),Z3938⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4088,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u121 (R u91 Z1274 91) 121),Z2341,Z3339⟩,⟨Z480,Z1553,Z2547,Z3658⟩,⟨(R u80 Z804 80),(R u101 Z1891 101),Z2768,Z3866⟩,⟨(R Z1039 u92 92),(R u121 Z2100 121),(R u57 Z3002 57),Z3959⟩⟩,⟨⟨⟨Z160,(R Z4110 u100 100),Z160,Z160⟩,(R (R (R u91 Z1389 91) u92 92) u123 123),Z2369,Z3449⟩,⟨Z503,(R u96 Z1647 96),(R Z2592 u122 122),Z3721⟩,⟨(R u96 (R u80 Z823 80) 96),(R u101 Z1932 101),Z2803,Z3895⟩,⟨(R u21 Z1083 21),(R Z2166 u122 122),(R u121 Z3138 121),Z3981⟩⟩,⟨⟨⟨Z308,Z4130,Z308,Z308⟩,Z1470,(R u63 Z2394 63),Z3525⟩,⟨(R u28 Z573 28),Z1727,Z2661,Z3774⟩,⟨Z924,Z1983,(R Z2881 u64 64),Z3918⟩,⟨(R u85 Z1156 85),(R (R Z2220 u75 75) u123 123),(R Z3209 u122 122),Z4021⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4026,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1170 85),Z2253,(R (R u63 Z3235 63) u64 64)⟩,⟨⟨Z332,Z4137,Z332,Z332⟩,(R u85 Z1490 85),(R u63 Z2402 63),Z3566⟩,⟨Z619,Z1755,Z2666,Z3782⟩,⟨Z929,(R u101 Z1997 101),Z2897,Z3926⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4047,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u96 Z1223 96),(R u101 Z2316 101),Z3319⟩,⟨⟨Z469,Z4165,Z469,Z469⟩,Z1536,(R u80 Z2468 80),Z3620⟩,⟨(R u80 Z710 80),Z1824,(R u37 (R u21 Z2719 21) 37),Z3833⟩,⟨(R u28 Z1000 28),Z2051,(R u57 Z2927 57),Z3947⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4096,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u28 Z1299 28),Z2346,Z3399⟩,⟨Z489,(R u96 Z1582 96),(R Z2563 u58 58),Z3670⟩,⟨(R u80 Z810 80),(R u101 Z1898 101),Z2777,Z3876⟩,⟨(R u85 Z1060 85),Z2117,(R (R (R Z3100 u92 92) u122 122) u123 123),Z3968⟩⟩,⟨⟨⟨Z178,Z4116,Z178,Z178⟩,(R u28 Z1408 28),Z2375,Z3491⟩,⟨Z510,(R u37 (R u1 Z1677 1) 37),(R u115 Z2636 115),Z3742⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1939 101),(R Z2829 u51 51),Z3904⟩,⟨(R u85 Z1109 85),Z2185,Z3178,Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4031,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1189,Z2261,Z3302⟩,⟨⟨(R Z378 u16 16),Z4143,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1507,Z2421,Z3582⟩,⟨(R Z643 u5 5),(R Z1760 u100 100),(R u115 Z2677 115),Z3816⟩,⟨Z936,Z2016,Z2908,Z3930⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4081,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1231,Z2330,Z3325⟩,⟨Z473,(R u96 Z1541 96),(R u80 Z2476 80),Z3644⟩,⟨Z736,(R Z1842 u44 44),(R u101 (R u85 Z2745 85) 101),Z3858⟩,⟨Z1016,(R u57 Z2067 57),(R u121 Z2940 121),Z3951⟩⟩,⟨⟨⟨Z146,Z4100,Z146,Z146⟩,Z1322,Z2353,Z3424⟩,⟨Z496,(R u96 Z1634 96),Z2574,Z3710⟩,⟨(R u96 (R u80 Z815 80) 96),(R u37 Z1906 37),Z2793,Z3880⟩,⟨(R u85 Z1068 85),(R (R Z2140 u44 44) u58 58),Z3105,Z3972⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4121,(R Z189 u100 100),(R Z189 u100 100)⟩,(R (R u28 (R Z1416 u27 27) 28) u32 32),Z2383,Z3514⟩,⟨Z519,(R u101 (R u65 Z1703 65) 101),(R (R u115 Z2644 115) u123 123),Z3759⟩,⟨Z901,(R u37 Z1960 37),(R u115 Z2851 115),Z3908⟩,⟨(R u21 Z1131 21),(R Z2194 u44 44),(R Z3182 u64 64),Z4005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4038 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1203 u32 32),(R Z2270 u100 100),(R u96 Z3306 96)⟩,⟨⟨Z429,Z4154,Z429,Z429⟩,Z1519,Z2437,Z3589⟩,⟨(R Z669 u69 69),Z1770,Z2684,Z3824⟩,⟨(R u115 Z969 115),Z2023,(R u57 Z2919 57),Z3935⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4085,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u121 (R u91 Z1265 91) 121),Z2336,Z3333⟩,⟨Z477,Z1545,(R Z2511 u51 51),Z3653⟩,⟨(R Z749 u16 16),(R u37 (R Z1888 u5 5) 37),Z2765,Z3862⟩,⟨(R Z1036 u92 92),(R u57 Z2080 57),(R u121 Z2944 121),Z3956⟩⟩,⟨⟨⟨Z157,(R Z4106 u100 100),Z157,Z157⟩,(R Z1339 u122 122),Z2366,Z3436⟩,⟨Z500,(R u96 Z1641 96),(R Z2588 u122 122),Z3716⟩,⟨(R u96 (R u80 Z820 80) 96),(R u37 Z1911 37),Z2797,Z3884⟩,⟨(R u21 Z1078 21),Z2154,(R u63 (R u57 Z3117 57) 63),Z3977⟩⟩,⟨⟨⟨Z290,Z4127,Z290,Z290⟩,(R u21 Z1455 21),Z2389,Z3521⟩,⟨(R Z533 u27 27),Z1724,Z2658,Z3763⟩,⟨Z921,(R u37 Z1970 37),Z2862,Z3914⟩,⟨(R u21 Z1144 21),Z2207,(R Z3205 u122 122),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4042,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u96 Z1217 96),(R u37 Z2281 37),(R u96 Z3310 96)⟩,⟨⟨(R Z455 u75 75),Z4158,(R Z455 u75 75),(R Z455 u75 75)⟩,(R u96 Z1527 96),(R (R Z2459 u16 16) u64 64),Z3608⟩,⟨(R Z694 u16 16),(R u115 Z1808 115),(R Z2699 u100 100),Z3828⟩,⟨(R u91 Z979 91),Z2030,(R u57 Z2923 57),Z3940⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4092,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u121 (R u91 Z1277 91) 121),Z2342,Z3341⟩,⟨Z481,(R u63 Z1569 63),Z2551,Z3661⟩,⟨(R u80 Z805 80),(R u101 Z1892 101),Z2769,Z3868⟩,⟨(R Z1040 u92 92),(R u121 Z2102 121),(R u63 (R u57 Z3011 57) 63),Z3961⟩⟩,⟨⟨⟨Z161,(R Z4111 u100 100),Z161,Z161⟩,(R (R (R u91 (R Z1390 u75 75) 91) u92 92) u123 123),Z2371,Z3452⟩,⟨Z504,(R u96 (R Z1654 u92 92) 96),(R Z2593 u122 122),Z3722⟩,⟨(R u80 Z825 80),(R u101 Z1934 101),Z2806,Z3896⟩,⟨(R u21 Z1085 21),(R Z2167 u122 122),(R u121 Z3150 121),Z3983⟩⟩,⟨⟨⟨Z309,Z4131,Z309,Z309⟩,(R u85 Z1475 85),Z2395,Z3536⟩,⟨(R u28 Z579 28),Z1728,Z2662,Z3775⟩,⟨Z925,(R u101 Z1985 101),Z2882,Z3919⟩,⟨(R u85 Z1157 85),(R (R Z2221 u75 75) u123 123),(R Z3210 u122 122),(R Z4022 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4028,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1180,Z2255,(R (R u63 Z3236 63) u64 64)⟩,⟨⟨Z333,Z4138,Z333,Z333⟩,(R u85 Z1493 85),Z2409,Z3568⟩,⟨Z621,Z1756,Z2667,Z3783⟩,⟨(R Z930 u81 81),(R u101 Z1998 101),Z2900,Z3927⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4048,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u96 Z1225 96),(R u101 Z2322 101),Z3321⟩,⟨Z470,(R u96 Z1537 96),(R u80 Z2470 80),Z3632⟩,⟨(R u80 Z712 80),Z1830,(R u37 (R u21 Z2720 21) 37),Z3835⟩,⟨(R u28 Z1006 28),Z2057,(R u57 Z2928 57),Z3948⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4097,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u28 Z1300 28),Z2347,Z3410⟩,⟨Z491,(R u96 (R u91 Z1584 91) 96),(R Z2565 u58 58),Z3680⟩,⟨(R u96 (R u80 Z811 80) 96),(R u101 Z1901 101),Z2790,Z3877⟩,⟨(R u85 Z1062 85),Z2122,(R (R (R Z3101 u92 92) u122 122) u123 123),(R Z3969 u100 100)⟩⟩,⟨⟨⟨Z179,Z4118,Z179,Z179⟩,(R u28 Z1409 28),Z2377,Z3505⟩,⟨Z513,(R u37 (R u1 Z1678 1) 37),(R u115 Z2639 115),Z3746⟩,⟨Z883,(R u101 Z1941 101),(R u115 Z2838 115),Z3905⟩,⟨(R u85 Z1111 85),(R Z2191 u44 44),(R (R Z3179 u58 58) u64 64),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4032,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1194,Z2262,(R u96 Z3303 96)⟩,⟨⟨Z402,Z4144,Z402,Z402⟩,Z1510,(R Z2432 u127 127),Z3583⟩,⟨Z651,(R Z1761 u100 100),(R u115 Z2678 115),Z3820⟩,⟨(R (R Z962 u27 27) u51 51),Z2017,Z2909,Z3931⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4082,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1235,Z2332,Z3327⟩,⟨Z474,(R u96 Z1542 96),(R u80 Z2479 80),Z3645⟩,⟨Z741,(R Z1843 u44 44),(R u101 (R u85 Z2746 85) 101),Z3859⟩,⟨Z1018,(R u57 Z2070 57),(R u121 Z2941 121),Z3952⟩⟩,⟨⟨⟨Z150,(R Z4103 u100 100),Z150,Z150⟩,(R (R Z1336 u92 92) u122 122),Z2358,Z3430⟩,⟨Z497,(R u96 (R u80 Z1635 80) 96),Z2580,Z3712⟩,⟨(R u80 Z816 80),(R u37 Z1907 37),Z2794,Z3881⟩,⟨(R u85 Z1073 85),(R (R Z2141 u44 44) u58 58),(R u63 (R u57 Z3106 57) 63),Z3973⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4122,(R Z190 u100 100),(R Z190 u100 100)⟩,(R (R u28 (R Z1419 u27 27) 28) u32 32),(R u63 Z2385 63),Z3515⟩,⟨Z521,(R u101 (R u65 Z1704 65) 101),(R (R u115 Z2645 115) u123 123),Z3760⟩,⟨Z904,(R u37 Z1961 37),(R Z2856 u127 127),Z3909⟩,⟨(R u21 Z1133 21),(R Z2195 u44 44),(R Z3183 u58 58),Z4006⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4039,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u96 Z1213 96),(R Z2271 u100 100),Z3307⟩,⟨⟨(R u65 Z437 65),Z4155,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1520,(R (R Z2456 u44 44) u64 64),Z3598⟩,⟨(R Z670 u69 69),Z1774,Z2686,Z3825⟩,⟨(R u91 Z970 91),Z2025,(R u57 Z2920 57),Z3936⟩⟩,⟨⟨⟨Z88,Z4086,Z88,Z88⟩,(R u121 Z1268 121),Z2339,Z3335⟩,⟨Z478,Z1546,(R u121 (R u115 Z2516 115) 121),Z3654⟩,⟨(R u80 Z760 80),(R u101 Z1889 101),Z2766,Z3863⟩,⟨(R Z1037 u92 92),(R u121 Z2093 121),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3957⟩⟩,⟨⟨⟨Z158,(R Z4108 u100 100),Z158,Z158⟩,(R (R Z1340 u92 92) u122 122),Z2367,Z3437⟩,⟨Z501,(R u96 (R u80 Z1642 80) 96),(R Z2589 u122 122),Z3718⟩,⟨(R u80 Z821 80),(R u37 Z1912 37),Z2799,Z3885⟩,⟨(R u21 Z1081 21),Z2156,(R u63 (R u57 Z3118 57) 63),Z3978⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4128,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1458 21),(R u63 Z2390 63),Z3522⟩,⟨Z565,Z1725,Z2659,Z3764⟩,⟨Z922,(R u37 Z1971 37),Z2865,Z3915⟩,⟨(R u21 Z1145 21),(R Z2217 u123 123),(R Z3206 u122 122),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4044,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u96 Z1219 96),Z2299,(R Z3311 u127 127)⟩,⟨⟨Z459,Z4159,Z459,Z459⟩,(R u96 Z1530 96),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3609⟩,⟨(R Z697 u16 16),(R u115 Z1811 115),Z2700,Z3829⟩,⟨(R u115 (R u91 Z980 91) 115),Z2031,(R u57 Z2924 57),Z3941⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4093,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1288,Z2343,Z3385⟩,⟨Z484,(R u63 Z1573 63),Z2553,Z3663⟩,⟨(R u96 (R u80 Z806 80) 96),(R u101 Z1894 101),Z2770,Z3873⟩,⟨(R Z1041 u92 92),(R u121 Z2106 121),Z3052,Z3963⟩⟩,⟨⟨⟨Z172,(R Z4112 u100 100),Z172,Z172⟩,(R (R (R u91 (R Z1391 u75 75) 91) u92 92) u123 123),Z2372,Z3458⟩,⟨Z505,Z1659,(R u115 Z2624 115),Z3724⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1936 101),(R u63 Z2814 63),Z3897⟩,⟨(R u85 Z1103 85),(R Z2168 u122 122),(R Z3155 u127 127),Z3989⟩⟩,⟨⟨⟨Z319,Z4133,Z319,Z319⟩,(R u85 Z1481 85),(R u63 Z2398 63),Z3545⟩,⟨(R (R Z587 u16 16) u44 44),Z1729,Z2663,Z3776⟩,⟨Z926,(R u101 Z1986 101),(R Z2884 u64 64),Z3920⟩,⟨(R u85 Z1159 85),(R (R Z2222 u75 75) u123 123),(R (R u63 Z3232 63) u64 64),Z4023⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
