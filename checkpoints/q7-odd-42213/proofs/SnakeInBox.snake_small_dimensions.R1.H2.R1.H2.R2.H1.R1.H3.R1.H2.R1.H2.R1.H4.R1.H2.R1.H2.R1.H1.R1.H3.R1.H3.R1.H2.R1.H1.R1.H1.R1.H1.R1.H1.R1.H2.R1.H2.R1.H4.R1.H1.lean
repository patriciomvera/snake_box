import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s2601304 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136355548954736) (lf 57349) (lf 57349)) (lf 12819226791) (lf 50583239802900) (lf 1007667)) (node (lf 96216999387271) (lf 1531963) (lf 14967070875) (lf 141304224653533)) (node (lf 1319061) (lf 127007486189767) (lf 436900847076114464) (lf 3211553)) (node (lf 127004935774343) (lf 6375989319) (lf 15638012073) (lf 3162491))) (node (node (lf 10000343173) (lf 132503030849681) (lf 51682885648454) (lf 2056371)) (node (lf 1204243) (lf 4094074925) (lf 8389402717) (lf 69827176415294)) (node (lf 6241624097) (lf 40136939708425) (lf 1099008067021586628) (lf 3326251)) (node (lf 468400752277372936) (lf 1712209) (lf 15906480301) (lf 138549740404776))) (node (node (lf 10134560903) (lf 12550824083) (lf 136903762043093) (lf 16712130775)) (node (lf 5704687637) (lf 140200551833775) (lf 53332690034775) (lf 141304358904033)) (node (lf 158336117121040) (lf 8560262142083443753096) (lf 131407143297191) (lf 3211591)) (node (lf 3288703013) (lf 114912858284177) (lf 140203907735759) (lf 1736788))) (node (node (lf 9731907719) (lf 34088551858198) (lf 16711950553) (lf 8255135803)) (node (lf 1237127) (lf 14295867589) (lf 15101321423) (lf 3293443)) (node (lf 12148056197) (lf 7315628109) (lf 62129453998121) (lf 3342687)) (node (lf 12684992653) (lf 1728595) (lf 508967238281003088) (lf 126458065109076)))) (node (node (node (node (lf 1106053) (lf 139654620758136) (lf 1106053) (lf 1106053)) (lf 16040583343) (lf 121510330671253) (lf 67076786634802)) (node (lf 13892706439) (lf 4228341787) (lf 1810525) (lf 9445872513900345131196)) (node (lf 972865490509791368) (lf 127007083520135) (lf 141302345441441) (lf 3227941)) (node (lf 819750800968704134) (lf 7449731087) (lf 68727060930637) (lf 3309947))) (node (node (lf 11074117765) (lf 132503030800529) (lf 119311441748167) (lf 9224480056518695862450)) (node (lf 3025491222364862709779) (lf 139100906021045) (lf 8389369933) (lf 141304358887647)) (node (lf 414364153214615564) (lf 360328107062231048) (lf 1099008066618687652) (lf 3211583)) (node (lf 15637815465) (lf 53331750395977) (lf 62129856897103) (lf 109963242962996))) (node (node (lf 13355835527) (lf 32988906012708) (lf 15101272279) (lf 16577781975)) (node (lf 14295408787) (lf 1613893) (lf 69825498701903) (lf 141303956250849)) (node (lf 15100813457) (lf 181425459019852) (lf 9076843046387410583718) (lf 3342663)) (node (lf 4094009381) (lf 123709085556937) (lf 140203773452463) (lf 1966192))) (node (node (lf 13490004103) (lf 12819292327) (lf 6376104027) (lf 16980598971)) (node (lf 14429642887) (lf 1630279) (lf 17114587355) (lf 3211529)) (node (lf 25841275035655) (lf 14027432077) (lf 16712016103) (lf 3309923)) (node (lf 4228259887) (lf 6107619411) (lf 508966138500743216) (lf 126458199326806)))) (node (node (node (lf 1089541) (lf 26941189333009) (lf 9002984002601856041108) (lf 2007251)) (node (lf 1771031555610981269512) (lf 12685107355) (lf 68725718605909) (lf 9445872510601273245884)) (node (lf 14698373275) (lf 127008023044231) (lf 9445746397716005126304) (lf 3227943)) (node (lf 1384489) (lf 16040730831) (lf 1639378441399271468) (lf 136349106503696))) (node (node (lf 13221798021) (lf 3959857203) (lf 9076798002144061571270) (lf 2072821)) (node (lf 14161240211) (lf 69823216705591) (lf 123709890928845) (lf 9445881521099197104318)) (node (lf 855771900466610318) (lf 114912455614661) (lf 56631493189671) (lf 3326271)) (node (lf 483373) (lf 62128917192777) (lf 69826438291535) (lf 139650057355316))) (node (node (lf 7305658333200028598407) (lf 12685058213) (lf 123709622493385) (lf 17249018103)) (node (lf 954862087049461892) (lf 1459208065542299652) (lf 12913288357382577635406) (lf 1157563659344281824)) (node (lf 29140078338053) (lf 14631420108) (lf 66528037642343) (lf 3293515)) (node (lf 3984766962290204639244) (lf 123709085556881) (lf 1080995317645164718) (lf 117661166649416))) (node (node (lf 13490004101) (lf 12282405033) (lf 8255168603) (lf 2072701)) (node (lf 12282159239) (lf 47833655336967) (lf 17114587343) (lf 3178773)) (node (lf 56627600613383) (lf 15906611405) (lf 132506789404873) (lf 3244397)) (node (lf 7449468967) (lf 14295916691) (lf 9445818464107210014928) (lf 131956428636256)))) (node (node (node (lf 2483200005) (lf 62125695639569) (lf 52232641470535) (lf 2023635)) (node (lf 7674566190327676371080) (lf 1548349) (lf 68725987057749) (lf 69827243532351)) (node (lf 4093861909) (lf 1035945575865442438) (lf 23757373539) (lf 3195179)) (node (lf 57727112224777) (lf 13893165199) (lf 139104396091597) (lf 123156577386536))) (node (node (lf 4764803079) (lf 12550840499) (lf 9076798002144061472918) (lf 2007221)) (node (lf 5704425491) (lf 12819325111) (lf 1008927827197329612) (lf 141304359002353)) (node (lf 999903581619536014) (lf 7969930299079227113608) (lf 495453140528185382) (lf 3227973)) (node (lf 1532077) (lf 101553901283135817486237712) (lf 13503584176538181550126) (lf 131953610063926))) (node (node (lf 40134925950981) (lf 34638307680279) (lf 14564368585) (lf 8389615707)) (node (lf 1252030384766599174) (lf 112713432342661) (lf 123710025162959) (lf 3219847)) (node (lf 12148088997) (lf 7315529805) (lf 66527500754985) (lf 3211615)) (node (lf 15906250925) (lf 132506252353681) (lf 62129856946257) (lf 136352864600136))) (node (node (lf 9887797121270329483268) (lf 1482921) (lf 14967087323) (lf 68727664771132)) (node (lf 1237141) (lf 56630687883271) (lf 53332690051105) (lf 3326231)) (node (lf 10847144912193109417990) (lf 1695823) (lf 16712081641) (lf 3285391)) (node (lf 11879702695) (lf 981902380739747986) (lf 9445818464106941382832) (lf 131956831289446))))) (node (node (node (node (node (lf 155653) (lf 138554572243056) (lf 155653) (lf 155653)) (lf 11745419407) (lf 46734747664404) (lf 811091)) (node (lf 11745239183) (lf 4228358203) (lf 14698569883) (lf 141304224522429)) (node (lf 1220745) (lf 113812943986823) (lf 53332622934048) (lf 3244321)) (node (lf 127005875364007) (lf 7449731143) (lf 132506789159081) (lf 3187075))) (node (node (lf 11074084997) (lf 97318390276241) (lf 51682885648406) (lf 1859795)) (node (lf 1543675923) (lf 68723570810925) (lf 68725718556749) (lf 69826371108926)) (node (lf 4093812749) (lf 44535120453641) (lf 1099008067021586596) (lf 3178801)) (node (lf 468400752277356552) (lf 53331750412361) (lf 1135039063399170220) (lf 139649252048936))) (node (node (lf 11208302727) (lf 837769598330101906) (lf 14564384981) (lf 17114783975)) (node (lf 46732801122309) (lf 17114325175) (lf 69825498701915) (lf 141304224751857)) (node (lf 1319057) (lf 647245) (lf 9076870068535266394310) (lf 3227975)) (node (lf 4094042157) (lf 132506252353743) (lf 140203907735727) (lf 1753174))) (node (node (lf 92918464454791) (lf 30239925518358) (lf 16711885001) (lf 13946306041455445753914)) (node (lf 1499287) (lf 13758931077) (lf 17114603743) (lf 3326211)) (node (lf 810742502202318980) (lf 14027432133) (lf 66527500509225) (lf 3162467)) (node (lf 15906349229) (lf 5839167571) (lf 508967238281003056) (lf 136353669906516)))) (node (node (node (node (lf 1204357) (lf 139654889193596) (lf 1204357) (lf 1204357)) (lf 16040452239) (lf 9003002018649834406084) (lf 2023669)) (node (lf 13892968591) (lf 8254906427) (lf 53332555817045) (lf 9445872513900345000124)) (node (lf 1269787) (lf 127008023109831) (lf 9445746397716005191888) (lf 3309861)) (node (lf 1035923583082487942) (lf 4058707078566841466894) (lf 68727060930605) (lf 3342715))) (node (node (lf 13221601413) (lf 1080961229026328744) (lf 122610110881991) (lf 16980582645)) (node (lf 10134659219) (lf 139100905971885) (lf 123709890978005) (lf 9445881521099734106334)) (node (lf 414364152811913228) (lf 468414498119122952) (lf 1099008067021340836) (lf 3244351)) (node (lf 15637749897) (lf 62127843418185) (lf 62129856897071) (lf 126455917625396))) (node (node (lf 11208417415) (lf 32988906012692) (lf 136903762043081) (lf 16577781943)) (node (lf 12147925125) (lf 46734412161093) (lf 69825364451415) (lf 1157564759124410608)) (node (lf 1351717) (lf 1695949) (lf 9076870068535266164902) (lf 3162443)) (node (lf 3020201997) (lf 132505178579145) (lf 131407143362735) (lf 2031736))) (node (node (lf 9731907717) (lf 16577388711) (lf 6241869907) (lf 17114816731)) (node (lf 14429905047) (lf 47834058006599) (lf 140202699579599) (lf 3178765)) (node (lf 56628003282983) (lf 14832738501) (lf 15638257865) (lf 3342691)) (node (lf 7449485359) (lf 5839151123) (lf 132507192107185) (lf 131955757547606)))) (node (node (node (lf 1409359877) (lf 62125695688745) (lf 9003002017000365523092) (lf 2007219)) (node (lf 2951695233922430500872) (lf 12819325083) (lf 6241869909) (lf 2089087)) (node (lf 119859250946194) (lf 963883583378350214) (lf 9445746397715736690848) (lf 3309863)) (node (lf 22542605918217) (lf 14027448463) (lf 16980517101) (lf 138548129792016))) (node (node (lf 7231862348606289805445) (lf 3557187603) (lf 8191327264458147414166) (lf 16980549845)) (node (lf 7748434236364146507923) (lf 69823216672815) (lf 139103322218709) (lf 9445881518900173848766)) (node (lf 999887088542466190) (lf 128107132035271) (lf 495453140528414790) (lf 3350935)) (node (lf 483375) (lf 53331750363153) (lf 69826438291503) (lf 1490998))) (node (node (lf 1122313) (lf 9002857884217955877012) (lf 136904298930389) (lf 9445854497302812360920)) (node (lf 1237015) (lf 1459212463857246212) (lf 123710025195735) (lf 3162371)) (node (lf 1315075283132653572) (lf 1679437) (lf 62129454243913) (lf 3342667)) (node (lf 11879686309) (lf 132505178579089) (lf 1144046262788145326) (lf 123158724870216))) (node (node (lf 11342585993) (lf 1499317) (lf 6376087579) (lf 68726792364093)) (node (lf 14429642887) (lf 56629748359175) (lf 9371954918371161194702) (lf 3211543)) (node (lf 56628540203047) (lf 14832738445) (lf 132506789404841) (lf 3309933)) (node (lf 4228243471) (lf 14698602707) (lf 9445818464107210014896) (lf 136354475212896)))) (node (node (node (lf 4630683653) (lf 11215841098488869093392) (lf 52232641470487) (lf 2023603)) (node (lf 7674638256168252850316) (lf 4094124085) (lf 6510321749) (lf 69826438225983)) (node (lf 6241624091) (lf 1646665) (lf 1892579) (lf 3244331)) (node (lf 216195324652584968) (lf 16040845519) (lf 139104396091565) (lf 126455112319016))) (node (node (lf 2617434119) (lf 12148170899) (lf 9076798001593970114710) (lf 16443416757)) (node (lf 46732801122323) (lf 140200551866551) (lf 1135030266232520908) (lf 141304359002337)) (node (lf 999903581216882830) (lf 8560226109437932765320) (lf 131407277777095) (lf 3293509)) (node (lf 1532079) (lf 101553901350691461298487312) (lf 140203907735783) (lf 138550679928886))) (node (node (lf 40134926016521) (lf 30239992635415) (lf 16711885013) (lf 8389615675)) (node (lf 1252047976952643590) (lf 14295834821) (lf 140202833862871) (lf 3227907)) (node (lf 11342749829) (lf 6241755205) (lf 57731273269289) (lf 3277151)) (node (lf 12684992677) (lf 8855446076609906966728) (lf 62129856946225) (lf 138551887888456))) (node (node (lf 112161729912964) (lf 2039989) (lf 14832853147) (lf 563017030879117372)) (node (lf 1319063) (lf 12027736546106405347334) (lf 53332689952801) (lf 3244315)) (node (lf 96218610196615) (lf 5436465223) (lf 16175145161) (lf 3309935)) (node (lf 12819243183) (lf 1744981) (lf 9445818463007429755056) (lf 136354877866086))))) (node (node (node (node (node (lf 155655) (lf 139654083887216) (lf 155655) (lf 155655)) (lf 16040452263) (lf 50583239688212) (lf 811059)) (node (lf 13892722831) (lf 4094124083) (lf 16846119067) (lf 139104127525053)) (node (lf 1777825) (lf 127008023060679) (lf 53332622835744) (lf 3178789)) (node (lf 127005338427527) (lf 5302181903) (lf 9150666052579047833768) (lf 3219847))) (node (node (lf 13221568645) (lf 132503030833321) (lf 47834259308566) (lf 1859763)) (node (lf 3422724115) (lf 8389107765) (lf 6241820749) (lf 141304358985951)) (node (lf 6241296397) (lf 44535120437257) (lf 1062977070576468132) (lf 3211569)) (node (lf 97318121824421) (lf 62127843434569) (lf 1957999) (lf 100067638165556))) (node (node (lf 13355786375) (lf 1482805) (lf 123709622509769) (lf 17114783959)) (node (lf 10182981059645083369476) (lf 17114325167) (lf 53332690001999) (lf 141304224751841)) (node (lf 1843361) (lf 745549) (lf 9076870068535266394278) (lf 3260743)) (node (lf 3288702989) (lf 123709085573265) (lf 132507191861423) (lf 1835104))) (node (node (lf 110510650499207) (lf 34088551759894) (lf 9150593986187843240136) (lf 17114833147)) (node (lf 1761431) (lf 14295801989) (lf 140202699612375) (lf 3350935)) (node (lf 1368103) (lf 14832771277) (lf 13282160193960348811304) (lf 3195235)) (node (lf 15906218125) (lf 6107603027) (lf 4169459615997977296944) (lf 138552693194836)))) (node (node (node (lf 1204359) (lf 8781505959783715618958) (lf 8117540287063797563540) (lf 2056437)) (node (lf 927837190414786694) (lf 8254873627) (lf 68725987057755) (lf 9445872513899808129212)) (node (lf 1270064576834265106) (lf 118211393151111) (lf 8302034753247350751392) (lf 3326245)) (node (lf 1035927981128999046) (lf 14027448519) (lf 62129722466349) (lf 1179664))) (node (node (lf 11074183301) (lf 1466419) (lf 122609976631495) (lf 2040053)) (node (lf 10403094675) (lf 103916332548268) (lf 139103322218715) (lf 9445881521099734106302)) (node (lf 10805797015) (lf 468418346611163144) (lf 1892455) (lf 3277119)) (node (lf 8560081976655523119240) (lf 62128917192781) (lf 69826572574799) (lf 131953475846196))) (node (node (lf 13355901063) (lf 29140413874196) (lf 14564384969) (lf 16577650871)) (node (lf 14295408773) (lf 42336097181701) (lf 69825364418639) (lf 1157564759124345056)) (node (lf 29140078370853) (lf 1794253) (lf 9076870067985174806694) (lf 3195211)) (node (lf 7315234853) (lf 114912724066449) (lf 140203773255855) (lf 2064508))) (node (node (lf 110510650499205) (lf 105015642742935) (lf 8255152219) (lf 17114816699)) (node (lf 14429642899) (lf 56630151028807) (lf 14967038159) (lf 3211535)) (node (lf 30239321546759) (lf 15906480325) (lf 15638257833) (lf 3342697)) (node (lf 4228243495) (lf 14430150867) (lf 141303419363537) (lf 136353804124246)))) (node (node (node (lf 2483101701) (lf 26941055115281) (lf 9003002018649834291348) (lf 2056439)) (node (lf 2951695242168969052172) (lf 12550824091) (lf 8389369947) (lf 69827243663455)) (node (lf 2214813717) (lf 1035941177416278150) (lf 9445746396616225063072) (lf 3326247)) (node (lf 26940786663433) (lf 14966972615) (lf 16175177933) (lf 1376296))) (node (node (lf 1105927) (lf 3959873587) (lf 9076798002144061571222) (lf 16980549813)) (node (lf 1220629) (lf 1432179320012849198) (lf 139103322218701) (lf 9408965512754617893054)) (node (lf 999903581619568790) (lf 114912455598217) (lf 495453140528414758) (lf 3178821)) (node (lf 163831125229612) (lf 62127843385361) (lf 13503521126143398363182) (lf 109963377180726))) (node (node (lf 22541129293831) (lf 1499191) (lf 15101272277) (lf 2056315)) (node (lf 47832446984211) (lf 117111747322053) (lf 140202833862875) (lf 3187075)) (node (lf 1315079681447600132) (lf 5436448837) (lf 62129454243881) (lf 3178833)) (node (lf 12685025453) (lf 132506252353737) (lf 1144045712428351662) (lf 126457259802696))) (node (node (lf 13490069641) (lf 1499305) (lf 8255135771) (lf 68727664902236)) (node (lf 14429905047) (lf 56630687948871) (lf 1843297) (lf 3227927)) (node (lf 56628540137479) (lf 15906480269) (lf 136904835915977) (lf 3342701)) (node (lf 7449600047) (lf 14430134419) (lf 8892402629997261095088) (lf 138553498501216)))) (node (node (node (lf 4630814725) (lf 11216124826914795126800) (lf 47834326425623) (lf 2056419)) (node (lf 7674638256168252850312) (lf 68723570860085) (lf 68725987057741) (lf 69827176546398)) (node (lf 4093911061) (lf 44535120453701) (lf 15906709701) (lf 3260715)) (node (lf 468400752277372964) (lf 16040714383) (lf 16980484301) (lf 131952670539816))) (node (node (lf 4764917767) (lf 12550856883) (lf 123709622509781) (lf 17114800375)) (node (lf 3556941829) (lf 17114325179) (lf 1135028616763703500) (lf 141304358969585)) (node (lf 1318945) (lf 8560262138234951729288) (lf 128108608413863) (lf 3342661)) (node (lf 12483674284) (lf 123709085573321) (lf 132507192058063) (lf 139650191573046))) (node (node (lf 9740061023700435124228) (lf 34638307581975) (lf 136904298930377) (lf 8523833435)) (node (lf 1237139) (lf 117111478853765) (lf 15101321431) (lf 3252619)) (node (lf 12148121765) (lf 7315497029) (lf 66528037642313) (lf 3293535)) (node (lf 11611185293) (lf 8855378520966094717072) (lf 62129856716849) (lf 139651399532616))) (node (node (lf 1216014783430647814) (lf 2039977) (lf 14967070931) (lf 68726725247036)) (node (lf 1237129) (lf 12027736550504854511622) (lf 53332555735073) (lf 3277083)) (node (lf 127005338443943) (lf 6376005711) (lf 16175145129) (lf 3342703)) (node (lf 11879702671) (lf 51132995510293) (lf 1007715) (lf 138553901154406))))) (node (node (node (node (node (lf 141838207991812) (lf 138555109113976) (lf 141838207991812) (lf 141838207991812)) (lf 12819226767) (lf 121510599237829) (lf 679987)) (node (lf 11745222791) (lf 8254890043) (lf 9224371956933029675162) (lf 9445872513900345131228)) (node (lf 1777801) (lf 118210990497927) (lf 53332488618016) (lf 3195173)) (node (lf 127005875298439) (lf 7449862223) (lf 1941613) (lf 3277179))) (node (node (lf 10000375941) (lf 132503030833297) (lf 51682885550102) (lf 1728691)) (node (lf 3422740499) (lf 8389107757) (lf 8389369941) (lf 141304358985919)) (node (lf 270233571573268492) (lf 468418346611163204) (lf 1099005867595432100) (lf 3162431)) (node (lf 11879653543) (lf 62128917192783) (lf 69826572574823) (lf 1474612))) (node (node (lf 11208351879) (lf 33538661720085) (lf 136904298930391) (lf 17114783927)) (node (lf 12147925139) (lf 1144019321196298414) (lf 69825498701911) (lf 141304224686305)) (node (lf 15100813457) (lf 745551) (lf 8781695141208057757862) (lf 3293511)) (node (lf 7315267629) (lf 132505178595473) (lf 140203773452495) (lf 1884262))) (node (node (lf 11342520455) (lf 12282388647) (lf 1794139) (lf 16980599003)) (node (lf 12282159239) (lf 954875284611965060) (lf 14967070935) (lf 3178761)) (node (lf 30239724216359) (lf 15906513101) (lf 16175145191) (lf 3228003)) (node (lf 3288719399) (lf 5704933395) (lf 508967238012370992) (lf 139652204838996)))) (node (node (node (lf 9798992004) (lf 1450033) (lf 9003002018649834406036) (lf 2007267)) (node (lf 26940249612297) (lf 12819341499) (lf 6510321755) (lf 9335178535360133824700)) (node (lf 14698111123) (lf 127007486173319) (lf 9445746397716005191840) (lf 3211559)) (node (lf 1035927981531652230) (lf 14966989007) (lf 1639371844329504812) (lf 123154966773776))) (node (node (lf 13221666949) (lf 3691421747) (lf 122609976533143) (lf 16712114389)) (node (lf 12013756563) (lf 1564735) (lf 139103053766869) (lf 9445881521099733975230)) (node (lf 14966841505) (lf 468418346611146760) (lf 61029808365607) (lf 3309887)) (node (lf 385069) (lf 53331750395921) (lf 69826572574767) (lf 138550545711156))) (node (node (lf 13356032135) (lf 32988905898004) (lf 16711885015) (lf 2039929)) (node (lf 14295670933) (lf 46734143692805) (lf 12913288357932669026382) (lf 1157564758855909600)) (node (lf 29139809902597) (lf 1794255) (lf 1908841) (lf 3244363)) (node (lf 7315365933) (lf 132506252353741) (lf 1144046262788341966) (lf 2080894))) (node (node (lf 11342520453) (lf 9076653868811560468630) (lf 6376087635) (lf 1144052860663316666)) (node (lf 118209782145171) (lf 56630687899719) (lf 17114587351) (lf 3244303)) (node (lf 56628540153895) (lf 13758931085) (lf 136905372803303) (lf 3178861)) (node (lf 3154436111) (lf 14698586323) (lf 141303419314385) (lf 126458870415456)))) (node (node (node (lf 4630585349) (lf 62125695672361) (lf 1761367) (lf 2023651)) (node (lf 6493974569610265067656) (lf 9224227824150620029082) (lf 53332555767885) (lf 69827243663423)) (node (lf 4093911067) (lf 1035945575462789254) (lf 1859683) (lf 3162411)) (node (lf 26940786647049) (lf 16040714439) (lf 16175177901) (lf 109962437656616))) (node (node (lf 1543577607) (lf 3691405331) (lf 9076770979996205891734) (lf 2007253)) (node (lf 3556941843) (lf 1432213954964701230) (lf 139103053717709) (lf 141304359002361)) (node (lf 999903581619568782) (lf 8560262142083443769540) (lf 468430992672604198) (lf 3195205)) (node (lf 1433773) (lf 62128917192721) (lf 13503584177088541343790) (lf 126456051843126))) (node (node (lf 40134925950983) (lf 34638307680295) (lf 136903762026697) (lf 8523849851)) (node (lf 47832446984199) (lf 13758963909) (lf 15101321435) (lf 3195139)) (node (lf 11611218085) (lf 6241787981) (lf 66527500755017) (lf 3293521)) (node (lf 11879686285) (lf 123709085524113) (lf 1974385) (lf 131954818023496))) (node (node (lf 13490266249) (lf 2039991) (lf 4501428942933745877018) (lf 68727664902204)) (node (lf 118209782145159) (lf 56630151012359) (lf 53332690051153) (lf 3277079)) (node (lf 10847144907794660253702) (lf 8707854109071898083468) (lf 128108608430249) (lf 3211631)) (node (lf 4058562945784431820814) (lf 14698569875) (lf 9445818464107209818288) (lf 139653010145376)))) (node (node (node (lf 9463472261) (lf 132503030849705) (lf 52232641372183) (lf 2056403)) (node (lf 7674638256168252833928) (lf 8389107771) (lf 6510321741) (lf 69827176546366)) (node (lf 6241394709) (lf 57729259987013) (lf 15906414757) (lf 3309867)) (node (lf 468396903785332744) (lf 8781650092566125265038) (lf 16980484269) (lf 136350717116456))) (node (node (lf 4765048839) (lf 12282388627) (lf 119311441764553) (lf 16712130791)) (node (lf 5704425477) (lf 12819292335) (lf 1826911) (lf 141304358969569)) (node (lf 6509830161) (lf 8560262142083443769480) (lf 127008828350631) (lf 3162439)) (node (lf 1417261) (lf 132505178595529) (lf 132507192058031) (lf 1638472))) (node (node (lf 9740205138888510980100) (lf 34088551858214) (lf 15101272265) (lf 8523833403)) (node (lf 14429642899) (lf 13490495621) (lf 140202833862863) (lf 3260675)) (node (lf 11611185285) (lf 5167947789) (lf 66528037642281) (lf 3318163)) (node (lf 15906218149) (lf 8855446076609906966672) (lf 62129722499121) (lf 117661971955796))) (node (node (lf 9731956871) (lf 136351657132200) (lf 16846151899) (lf 141304224768221)) (node (lf 1777815) (lf 118211393167559) (lf 53332622934096) (lf 3178785)) (node (lf 127005875314855) (lf 7449747535) (lf 16712016073) (lf 3252619)) (node (lf 16040468655) (lf 50583239802948) (lf 1007699) (lf 139653412798566))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1a82406c2ef0841 0xf8c211480f8cae 0x19d42ff83fe9023 0x20562ff86a09027) (w 0x205e0348071001d 0x1a36348860d0d19 0x1a4632284eb0861 0x206629b860504c5)) (q (w 0x14aa40dc2ef084d 0x97a292c5250c1e 0x54c0da82b302ce 0x1b5436e87050e36) (w 0x14ae00386d30db6 0x207630d86250a89 0x207e30c861f0d55 0x18cc33385930d0d))) (q (q (w 0x208e30082609043 0x1032412c6070845 0x982206c4150c22 0x19943434415845e) (w 0xf8c20048278c66 0x20ae32284349053 0x384007482d81ca 0x186421c482f81ba)) (q (w 0x136417f84338866 0x8fc11e81128873 0x804134818e9063 0x20d613e87949067) (w 0x164c3f248378f96 0x20ee36287c49073 0x9e43ca483d8f9a 0x2106067840e907f)))) (q (q (q (w 0x1f32421c3e30841 0x209a422c7cf0d6e 0x1f343e787c90b26 0x1e143a648478f82) (w 0x212e332868a9093 0x194a426c62b0ca5 0x514084484f8c5e 0x1994155868a90a3)) (q (w 0xb140de48538d76 0x215e35b865290ab 0x1f2a42cc30700a1 0x16043df485b908a) (w 0x11643e0485d8f2a 0x1604290485f8f7e 0x218e13a87b290c3 0xc142a448658f2a))) (q (q (w 0x11d4146810c90cf 0xa361828436821b 0x1a7223ac4dd0869 0x21ae21088698bfe) (w 0x1f12436c2d50815 0x1a22437c7bf08be 0x18ec42048718cca 0x21ce18384329083)) (q (w 0x36243ac6bb1095 0x1bcc06d40d98de6 0x7cc0f7825e90ef 0x21e616a840c83df) (w 0x93243dc3d50a29 0x164c346487d845e 0x220641f87a690ff 0xd2438f875f0ea1))))) (q (q (q (q (w 0x170c0de4883836a 0xe141c4886a910b 0x6d437287208713 0x21ae1f6840e8e43) (w 0x1bd2416c4ef1059 0xd8c19f46f58efe 0x1b9437c4887867a 0xaee15d81bc8df3)) (q (w 0x10ca444c3e30805 0x1974350488b89ba 0x223e3338486911b 0x100a448c4b50a15) (w 0x1c7c0da48938c0e 0x51427185128e3f 0x1e6413e87f2912b 0x11e41b58350912f))) (q (q (w 0x144c28a83951133 0x227630986869137 0x19e244fc02d0a4d 0x1032450c4a1054a) (w 0x205c16a834106ca 0x228e1f783f106a2 0x228c452c2db0821 0x334064800e9147)) (q (w 0x422451c8a3114f 0x226420748a980ea 0x19ba44cc8a70822 0x22ae0dd847f0d4a) (w 0x22b61f688990869 0x13bc416861f0d69 0x22c632b8678915f 0xd8c459c3670a41)))) (q (q (q (w 0x16542fa48b587b6 0x19fc31448b78742 0x3e406f840f0486 0x92207cc3ed115a) (w 0x1204279467f845e 0x120609c8131072a 0x14f402783011145 0x22e616d85269147)) (q (w 0x19e245dc2a50491 0x181c12548bd8c02 0x23062638420917f 0xc9a461c3b10a09) (w 0x8bc12f48c58592 0x232633286aa918f 0x1b6a465c13d0a09 0x1c38d88cd8efe))) (q (q (w 0x149c0ef85a2919f 0xaac0de48d18a42 0xba419348d38552 0x1c466874e91ab) (w 0x1b6406c48cd8692 0x97a06cc0070dae 0x59413146d9855e 0x236617288d091af)) (q (w 0xffa46dc3e31181 0x167429048dd8592 0x23862ce852291bf 0x4e40998293058d) (w 0x1b8e37286e2858f 0x19d2372c0b50809 0x8f431448e38caa 0x239e036834091cb)))))) (q (q (q (q (q (w 0x23a636a873505a1 0x18a2475c3490e96 0x195c33a48ed8906 0x23c61d884fe91df) (w 0x1002479c6670c51 0x23de24d88f58182 0x97a47cc2e91181 0x18b432948fb8c02)) (q (w 0x17e40ec85f091fb 0x10ac306865283b3 0x622215c6b30d5a 0x6f20d3c1f9034e) (w 0xec419648ff8cda 0x8bc13149018ac2 0x24161db85049207 0x1b6e36e86db000d))) (q (q (w 0x100236ec62d0a41 0x58a483c24d0c0e 0xd7433a49098062 0x24363b7858e9217) (w 0x243e1a4874b0daa 0x6d2488c17d0379 0x8bc12548cf919e 0x1c6e38d81b49227)) (q (w 0x19d248ac60504bd 0xd2248bc4010bfe 0x17fc33c474f8e9e 0x148a48dc3ff1233) (w 0xc4173491d8b42 0x224e449824c8063 0x148a057c0af0485 0x1804350491f8b3e)))) (q (q (q (w 0x248e24b83fe9243 0x1b5636a86d3000d 0x1b4a492c49b0801 0x140a369c00711d2) (w 0x34c21348e98936 0x24a639482b4924f 0x1ab2495c3e30849 0xf8c47b492d8cca)) (q (w 0x2d4244840e925f 0x109430382629263 0x24d625d840e9267 0x68249bc2e50a4d) (w 0xb0c35a49398432 0x24f645e824a9277 0x249a49fc2a50495 0x195c450492785d2))) (q (q (w 0x250e172840c9283 0x13ca4a2c2db0681 0x11fe1ca86a508fe 0x1ad2352c2db0815) (w 0x5fc3ca4947857a 0x9ec3d349498f66 0x253624d88289297 0x14824a7c06b0131)) (q (w 0x167447089519212 0x58c173852692a7 0x199c31482430016 0xd424aac95306a2) (w 0x254c4aa895787e6 0x6240db81bb01f2 0x113c185865304fa 0x14fc29e804f0c7e))))) (q (q (q (q (w 0x3e613b894b048a 0x1ea4aac6c30bf1 0x256604e809b00d6 0xe341a5895b8286) (w 0x16c49c495d8732 0x1f242b0895d0f1a 0x6dc18981650f7e 0x13c0c8818903f2)) (q (w 0x6440c481f912aa 0x24e60278313071a 0x25563e188db0f81 0x14f43278939106d) (w 0x3e607c82770a82 0x194c45189551089 0x18fc07c830508c6 0x3e63e6853d05d2))) (q (q (w 0x211608980b10c51 0x92a07cc62d01f1 0x1f0a49cc2a50182 0xfd40894955889e) (w 0x4ec3e1843507e6 0x6240dd82030402 0x2556027895504fa 0x22ac314822d1271)) (q (w 0x9f40c48955085a 0x10b63e18671009e 0x10b2455c4630625 0xba431f88db04ee) (w 0x10b607c862d0a7e 0x23b2337c66f1089 0x2bc337c66f090a 0x6ec10182010276)))) (q (q (q (w 0x914027827d0312 0x113c45687c08277 0x118c44c87c0908b 0x2114279831308fa) (w 0x21161ca84f5009e 0x4ea44cc27d0311 0x14fc31f8277108a 0x10b407c862d0ce2)) (q (w 0x10b61f684348277 0x37409b82430cdd 0x6240dd82030402 0x19c413b827d01f6) (w 0x14fc027863f048a 0x4de09d862d01f2 0x90c13e81bb0311 0x11f407180dd0c52))) (q (q (w 0x10bc1ca847f09e6 0x18fc09d8137009e 0x18b412284f50a7e 0x162c1518676826f) (w 0x4de09b87ce8277 0x1ef411789390fcd 0xd244248758885f 0x19b44a3447d89a2)) (q (w 0x13ce101808c88ff 0x19be13e82770311 0x24ca422c92f0f85 0x40449a484981a6) (w 0x1ad430f88490272 0xc4c1a5834f072a 0x62410182011146 0x18bc13b827d0f66))))))) (q (q (q (q (q (q (w 0x5943e187c108b6 0x150402782e90c7e 0x4dc07c867109ea 0x8044574845908a) (w 0x113c13b827d0312 0x18fc09b8845009e 0x141a09bc94b0a82 0x13c44c4845876e)) (q (w 0x213e22d884e9093 0x1f0244cc0310a45 0x22ac32948a3909e 0x1ab4359860d072a) (w 0x236c3e1442b8856 0x228c47e82e9089e 0x228e31f853d026e 0x228c13d842f0f61))) (q (q (w 0x2124100884f0856 0x18fc07c813704ee 0x3e62a0853d009e 0x4de3fb846111f9) (w 0x4dc21582010cdd 0x52c1274137809e 0x14f431f81368857 0x143209bc0f90a82)) (q (w 0x2424291442f89ba 0x1432337c5a311a2 0x161c2f147f7871a 0x23442d188989093) (w 0x116c23183130696 0xd0244cc62d089e 0x1b740b1836700e2 0x228e31682d70a4e)))) (q (q (q (w 0xd2c45188af0625 0x13c31688990cde 0x6dc100827b0322 0x13c31f82770312) (w 0x1adc2a0853f0a7a 0x4dc3e786bd0322 0x14fe1f684108a7b 0x1afc07c864f112d)) (q (w 0x4de29e81370f9e 0x14f615284a70cf1 0x30444bc4a71051 0x109430185329133) (w 0x22ae25384009147 0x1a72456c0830139 0x146c2a448af8b4e 0x10c2476c63f0ad2))) (q (q (w 0x134c218493389b2 0x1e1439b493587e6 0x251e1cb85d28e6f 0x25562d885b31105) (w 0x15124aec6030a6d 0x5bc29c495f8a36 0x258e32b869c92c3 0x144a4b2c3c30a25)) (q (w 0x334207496789ba 0x25ae244840c92d3 0x16c4b6c3b5065d 0x25c64ae842492df) (w 0x1f524b9c2c90671 0x14a24bac5630ab2 0x12c0c449778b0e 0x1a22136c20104da))))) (q (q (q (q (w 0x1142a449798b26 0x25f6067841092f7 0xcba4bfc6430a91 0xfb44be49818592) (w 0x1b8c00349838c76 0x261626d84328dc7 0x10924c3c05b065d 0xbbc29c498985de)) (q (w 0xaee16082ba9317 0x1082160c5a70bcd 0x164c3e4498d85d2 0xc2419f498f8d0e) (w 0x20ae26d882a9323 0x1e324c9c5a70bc5 0x169c4c549958292 0xf542b8833e932f))) (q (q (w 0x266e259840e9333 0x150a4cec0c11155 0x8643e4499f8a36 0x195c34f49a18f1a) (w 0x266618489989347 0x1acc35785c311fd 0x269e2c488ea934b 0x26a62b1855f0fad)) (q (w 0x16ec23f88551349 0x187429449ab8c86 0x1aba4d7c687135b 0x26c647f81bd057a) (w 0x1ac635886150d65 0x10e2279c04709e5 0xa540574439888a 0xa562218982815f)))) (q (q (q (w 0x2382359c63510a5 0x18dc45c48538c62 0x2386318891e9173 0x25f248fc637126d) (w 0x18c44d749378c76 0xe26266838892fb 0x265a46cc63711b1 0x1b8400349838aa6)) (q (w 0x1b5e36b80068dc3 0x6d2003c6df000d 0x1c640da46df8e2e 0x6d638e81b48e2f) (w 0xd2238cc74b0691 0x1d441a4471d8e9a 0xd263a983488e97 0x14623a6c7670a31))) (q (q (w 0x1d9428c47518ed6 0x1d963b485188ea7 0x198a28cc7630a31 0x1e2c33147638f0e) (w 0x1da63c486628ecf 0x1c9a331c7810cc5 0x1e0c39f47278f06 0x1b7e3c186de8e7f)) (q (w 0x146238cc7830e31 0x1e0c33145198f06 0x1c1e3c287068cc7 0x1c5a36bc7850dad) (w 0x1e1438e47178f0a 0x1d4e3c287528e3b 0x1c42384c77f0e11 0x1dfc39c47118efe)))))) (q (q (q (q (q (w 0x1d0e3bf87428e73 0x1d123a6c77f0e99 0x1de400347458ef2 0x6d63bc81b4800f) (w 0x1d1a39dc75f0e75 0x1d7c3ab47478ebe 0x1d763af875c8eaf 0x1d2a370c75f0dc1)) (q (w 0x1ccc398474b8ebe 0x1c36399870c8e63 0x25ba38ac7330e29 0x25dc33e47338ac2) (w 0x103420884890c46 0x1a44cc475f8c6e 0x8cc11888ce8ed7 0x1de6127824b029e))) (q (q (w 0x1dfe1ea857b1289 0x15ec1ea82df0681 0x5fc32585488f03 0x19a411282ac8f07) (w 0x164c34686870bf6 0x17c23c2c57d0c62 0x1a2a3c3c595079e 0x160c19f478983c6)) (q (w 0x16ec2f9478b87aa 0xf0c28549458ae6 0x104a4cbc4df12df 0x169434f49998592) (w 0x187432a854d135f 0xf9c1f288cc9367 0x26de1d8832e936b 0x26e60b58171119d)))) (q (q (q (w 0x6724ddc6650d5d 0x22324dec14b02ca 0xeb41a449bf8986 0x1dcc2c849c1874e) (w 0xd7420249c38e96 0x271e11b8260938b 0x140a4e4c48b07fd 0x13bc4dd49cb8986)) (q (w 0x19144dd49cd8c8a 0x27463038260939f 0x26a4e9c6690d15 0x123c4e549d5810a) (w 0x275e1b7807a9397 0xce24ecc16f0a6d 0xdc434549db8606 0x21b625b886c93bb))) (q (q (w 0x10024efc16d04c5 0x161c2f049e18912 0x27961d6850693c7 0x1cb2439c0f310e5) (w 0x279e15b81b5836a 0x8d430449e98506 0x27b6276843293d7 0xa7c4f7c65b0cf1)) (q (w 0x27ce32286b493e3 0x27d60f481eb0d3d 0x27de0f481eb0d45 0x7a40f388fb13e9) (w 0x1c8e36f872291f7 0x1c643aa49f9843a 0x8d4158825e8eab 0x27f635c88c893f7))))) (q (q (q (q (w 0x1efa4ffc2c31375 0x1ae44e74a018766 0x281610288d29407 0x992503c6050a6d) (w 0x97a504c1e903ce 0x70c33e4a0b83d2 0x283e27787ce941b 0x1ff2508c03d0a6d)) (q (w 0xe1c2994a138b76 0x284601d8a10942b 0xb0c32284ef0d5d 0x1f343e787b30cca) (w 0x2866277880a942f 0x17e250dc28b056d 0x234c1294a1d8b76 0xe8c3a74a1f8c6a))) (q (q (w 0x288e32f86a09443 0x1f343e786b90f91 0x289e1828542944b 0x1a1a514c5bb0ae2) (w 0xdfc34e4a2b8b0e 0x67a516c4c90a0a 0x71c5064a2f8032 0x1ad42dd86d0941b)) (q (w 0xabc3504a318d5e 0x28d607a826e9467 0x34c17484bf0865 0x28e611385f6946f) (w 0x232251dc65f0d3d 0x169451c4a3d8b82 0x18d435c884a9473 0x34c0b2826e9097)))) (q (q (q (w 0xd541ac8812947f 0x290e3be85b49483 0x1ad2522c6590cf1 0x46423b4a478c3a) (w 0x29261f283fe8233 0xffa525c6690d1d 0x169434e4a4d87c2 0x29461a784ba949f)) (q (w 0x1a22529c6690d11 0x29560de88d30b36 0x151252bc2c90655 0x1af42dd86ab0c3a) (w 0x18742a14a598ade 0x29642dd80f90d56 0x1d2a52cc6bd0ade 0x1d3a52dc4c90986))) (q (q (w 0x272252ec4c90986 0x110420749c987ca 0x13bc3ee4a5f87da 0x298e2d286a294c3) (w 0x299627384ed06a1 0x1ad2533c6b710e1 0xebc2834a69872e 0x34c174843a875f)) (q (w 0x29b617f835094d7 0x622537c3050865 0x29c62a48543040a 0x29ce19f888707bd) (w 0x29ce539838f067d 0x29d619f8025066d 0x174253bc16f0339 0x273e4e788c90412)))))))) (q (q (q (q (q (q (q (w 0xce24eec9dd14cd 0x1b603682d9079a 0x1ab216cc3f5001d 0x88447f81bd057a) (w 0x12dc4134a67844e 0x1fc04b4a798b32 0x17e653385f894f7 0x299e31e86bd0ca5)) (q (w 0x174a204c40904a5 0xbb450a4a7d8722 0xb4439d8772942b 0x73c00d8a7f8b1e) (w 0x63c0d64a818802 0x2a160ba82629507 0x2a1e1bf837b0a65 0x7e04e801f0135))) (q (q (w 0x28a2544c4e50861 0x169429a4a298c8a 0x19e432a85fd0d6a 0x150c09b85449517) (w 0xc5209bc63d0d26 0xecc2824a8d872e 0x2a462c9868e951f 0x4d409982070119)) (q (w 0x2a4e1a784d7040f 0x75c013837300f5 0x24b203dc099013a 0x12cc20641d78c8e) (w 0x2a56022831486e7 0x11d622480e508e9 0x14924bdc04312f5 0x3ac21a4a978b2a)))) (q (q (q (w 0x2a6e25f84fe9533 0x25da54ec069001d 0xe5418a49778592 0x169c3514a9f886a) (w 0x1e5c2ab879a9543 0x182c30b85269547 0x2360468138954b 0x11fa4aec95d1019)) (q (w 0x5742914aa78b4a 0x15743ce4aa98b2e 0x150c07c85449557 0x2ab628d852281f3) (w 0x2abe2b4851b0db9 0x1032558c3ed086d 0x2ad622b8ab385b6 0x18fc2b4851b01f1))) (q (q (w 0x2ae62d6869c956f 0xbac1c4c3890715 0xfb4205438b8b5a 0x2af631e89ba9577) (w 0x2aca55fc4510d49 0x195c29e4ac188a2 0x3de07b8ab08a7b 0x11be234846f0801)) (q (w 0x25a2561c51b0c51 0x5bc13149698c5e 0x2b1e2bf8652958b 0x1822564c1450a1d) (w 0x170c3584acb845e 0x1ac41058138959b 0x210622a8840959f 0x171c568c3010a85))))) (q (q (q (q (w 0x16ec3554ad38c86 0x110c4164ad58c86 0x13643fb4ad787da 0x164c31886868fef) (w 0x1ac256dc66515b3 0x2b7e2e08add89be 0xce244ac6c11129 0x14c1954ae185be)) (q (w 0xe4c09c4ae38212 0x2b9e324843695cb 0xa32574c1df02c5 0x138c358428d8c92) (w 0x2bb6182833c95d7 0x2bbe2e084f10d61 0x266a578c70902a5 0xb941b9499b8c66))) (q (q (w 0x2bd62ee86a295e7 0x2bde21a8395086d 0x2be632084410869 0x2af2454c1431151) (w 0xdac2084abd8d6e 0x1afc47e4afb881e 0x15bc3294afd8c7a 0x15a43294aff8c7e)) (q (w 0x2c0e258840c9603 0x2c16218804d0869 0x3ce079830d0865 0x19041f684411609) (w 0x10cc1c78956861b 0x112c19f8887086e 0x255e021804b0c82 0x190422386c90ca5)))) (q (q (q (w 0x18fc3168b00960f 0x52c05a875e9613 0x22923afc2490496 0x18cc43648a58c6e) (w 0x2c2e1f6843f10db 0x2c36241847b081d 0x25fa587c3090679 0x2c46184851b0302)) (q (w 0x2c4e30a861f1609 0x2c5622f84dd10e5 0x268a58bc22f127d 0x33c5594b198b4e) (w 0x8ec1fa80b29567 0x142a059c0df018e 0x164c5294b1b89b6 0x7ee0fd85f694a7))) (q (q (w 0x4223c0c0710f01 0xfc44524b1d816a 0x2c8628d8526963f 0x223a591c4e10a19) (w 0x18c44bc488f89a6 0x1354335848692f3 0xe3c1c886b0964b 0x2b860388ae0964f)) (q (w 0x2c1249cc22f1271 0x255c5384b2987e6 0xfd4146495791da 0xc1432089569657) (w 0x146c29049578aea 0x17142f94b2d85b6 0x1a41c783388b8b 0x2aca597c0e90866)))))) (q (q (q (q (q (w 0x12641ff4ab388b2 0x33c221886a9663 0x2aee16d8aba90d7 0x2cce1f984e70869) (w 0x148259ac3f30869 0x2ba42904b378c46 0x2ba630886230a4e 0x2c7a59cc3d50681)) (q (w 0x1b1c43f4b1f8192 0x2cf6326826e9677 0x19942c986b90d0d 0x191c49d4b3f8c62) (w 0x2d0603b83409277 0x2d0e25986330815 0x2d1625986bb104d 0x28f2216c64d0859))) (q (q (w 0x7740b14a3d89be 0x28a628d8a28968f 0x10cc21a831105b1 0x190c2a142d98c92) (w 0x239632588e49693 0x2d2e15882b31105 0x148c36e81db1211 0x164c43f86870c3a)) (q (w 0x146c3c149098d86 0x2ec06186e2969b 0x246e24c891a969f 0x223e25683f3111d) (w 0xd42149c2930225 0x1fe25a8c3bd0792 0x75a5a9c5570aba 0xa3c0de41d78576)))) (q (q (q (w 0x2d56345868703c6 0x2a2255dc6371575 0x4ca544c64507e6 0xa8c33c4b578526) (w 0x8cc00e80d896b3 0xff4125824f045e 0x3ac224843296b7 0x2d362b68b4c96bb)) (q (w 0x1c2406b89df02a5 0x2d7e38f871b0dc2 0x17425b0c1cd0cf9 0x9225b1c20b073a) (w 0x10925b0c2a316c2 0x2d9606b8263007e 0x14925b3c37b05f5 0x60c4af4b698592))) (q (q (w 0x2dae0a4809c92bf 0x21aa434c8690845 0x23825b6c6350966 0x10fc4524b6f82ba) (w 0xa643474b7187da 0x289e28d8a2696e7 0xb9a5bac35d064d 0x187c21d4b7786da)) (q (w 0x1a725bdc6b516f3 0x20a25bec657098e 0xc7427f4b7f8932 0x2e0e1cb83129703) (w 0x16942f04b858a8a 0x1e0e5c28782970f 0x2e1629083670681 0x21ea5c4c5bb026d))))) (q (q (q (q (w 0x1b1c56c487b88be 0x279624b89e49717 0x143a5c6c6b912f1 0x4225c7c14509c6) (w 0xe3c28a4b9180ee 0x2e5632e86089727 0x28b41bd85ff1181 0x257e325895e945b)) (q (w 0x2e225cbc3a10a09 0xba419e4b898ade 0x2cae06f8b2a9733 0x297a146c44d0519) (w 0xfb457c4a5f8c5e 0x10fe21f8aba95f3 0x21aa55dc459163d 0x1134595486b8c76))) (q (q (w 0x1dfe228877e963f 0x265a3b5c45f0ed5 0x190c52c49978d82 0x3e631f80f894b3) (w 0x294a55fc637157d 0x193407b4a538c62 0x1e0622f878081ef 0x2772410c4af1041)) (q (w 0x289442349dd8cca 0x273e32289ce908f 0x26ca484c62d1211 0x18d452a49b38c2a) (w 0x29461a58a5094ab 0x28c21c5c4cd0715 0x185c2a54a318c86 0x1adc4ee45478a8e)))) (q (q (q (w 0x24262bc89088a97 0xe2a4eec4a31481 0x25d4551438b874a 0x290607a87b2874b) (w 0x1b8c551c7510c11 0xbc417780d504b2 0xb3c2108423101e 0x9661f183ff07c6)) (q (w 0x1a32595c6bb1191 0xdac0184b9b86da 0x27fe32389fe8063 0xa16141828504bd) (w 0x7a448ac9150a69 0xbbc2994b9d83d6 0xc9c1f08998973f 0xaac34649998842))) (q (q (w 0x180c2004ba18b36 0x3a406f800e9747 0x3400480d0974b 0x1c743ac84ce81a3) (w 0xd2424883fe974f 0x98a5d4c6e30da6 0xffa5d5c0d5046e 0x16e25d6c4a31216)) (q (w 0xdf41964baf83e2 0x5525d8c2eb1086 0x172435a4bb38382 0x2e4e5c9850e976b) (w 0x10ea5dbc49909fd 0x179a5dcc64509b6 0x2d0a5ddc1e703e2 0x71c4e14bbd887a))))))) (q (q (q (q (q (q (w 0x36a5dfc5e10bce 0x2f06130825f0076 0x2f0e025804f0865 0x2f1602080450865) (w 0x2c26e80ed05b1 0x192418289348017 0x1974265869c81db 0x208e411869e926b)) (q (w 0x14325e3c74905f5 0x13344414bc993c2 0xf141a84bcb8996 0x1aec4ff43d187a2) (w 0x2f3e2cf8686979b 0x2f4628283570a05 0x213632086c31099 0x1eea5e9c0d30845))) (q (q (w 0x15ac5134bd584ea 0x5fc2b68544944f 0x18643524bd78a36 0x77c0e985f48d4b) (w 0x1b9e36a86e697b3 0x2f6e0a986e10e15 0x14d25eec3b10bcd 0x5bc5efc2630c0a)) (q (w 0x1934077843497c3 0xdac5cd40ef87ea 0x2276310889c9737 0x2c605884830225) (w 0x44e0748bc50211 0x3a45e18bc510b1 0x10b6075842c8907 0x216616c83150865)))) (q (q (q (w 0x924125801917b5 0x1a741be85e09787 0xbac2104be38b5a 0x6ec1564be5899a) (w 0x13043a74be7836e 0x7ac2da4be9898a 0x129c060893c97d7 0xdc41b3850c97db)) (q (w 0x2fc616588cc97df 0x225c1ff80bf0172 0x2fce17882eb07c6 0x3345fac4590819) (w 0x6242a64bf785ba 0x2fee3258bd697f3 0xc4a5fec4990801 0x159c2a24bff808a))) (q (q (w 0x1d3c3a182fa9803 0x300e3a6874e8e87 0x97a297c52f04bd 0x131c12c4c0582de) (w 0x5bc0d042598cae 0x30161178c04980f 0x220a604c13f0a0d 0x5bc4814c0b8b16)) (q (w 0x303e1778326981b 0x151a608c6430d59 0x52c5b44c1385d2 0x2f1e3718bc696d3) (w 0x1534493c92704dd 0x25442914c158c96 0x305e1f5860892a3 0x182260cc74d0c11))))) (q (q (q (q (w 0x3542114c1b8d32 0xbc056800e983b 0x307e490825e805f 0x11d25dec3ed1779) (w 0x1d22610c3ed0c9a 0x1b5c43b4c238dc6 0x309636085f090ef 0x17a4aec2ef12b9)) (q (w 0x35c4b8405f8dce 0x5bc4ae46e785f2 0x1964248867492e3 0x2bae1578aea984f) (w 0x281e0b78a0704bd 0x204420080d31639 0x2a540844b1d87c6 0x2ec06c4a95886e))) (q (q (w 0x30ae390877c9853 0xffa616c6570ced 0x5bc4c14c2f87c6 0xec426384fe9307) (w 0x30ce02483149863 0x1a7261ac2310491 0x143261bc4c90b62 0x292261cc4dd087a)) (q (w 0x1b7c3b74c3b8922 0xeee3aa83ba987b 0x1822217c445085d 0xf5c2864755846e) (w 0x31060f681a0987f 0x310e38d816d0db5 0x19d2513c649144d 0x19da622c65908d2)))) (q (q (q (w 0x1c6a623c65b053a 0x70c4414c498b5e 0x179c0e385e09897 0x313e24b8506989b) (w 0x162433a83570bc1 0xdf41c0832698a3 0x1b6a62ac2c918a7 0xf8c5d64c57802a)) (q (w 0x316e308847498b3 0x14d262ec1650a71 0x169c4578c5f8bfa 0xebe24e83ae98c3) (w 0x1b6a631c1f50bcd 0x2bc438d4c6581ae 0x5d60ba86e695e3 0x319e0f681f50a69))) (q (q (w 0x1bde5e080070ded 0x19e252bc05314ad 0x1240994c698932 0x31b62268b9098d7) (w 0x231a637c6310a45 0x30c36d4c7182ca 0xe401f81a098e7 0xdf42f34c7585f6)) (q (w 0x138c5e64c77870e 0x31e600e81a2979b 0x1b8a63dcc2316cd 0xbe42124c7d81ae) (w 0xb442348a4898ff 0x1822640c73d0692 0xe0c4b1446d88da 0x321626684211907)))))) (q (q (q (q (q (w 0x2912643cb670841 0x1d6c2674c898922 0x1ecc5e687ce9917 0x79c0bc4bcd8f8a) (w 0x2f32646c19f0346 0xfc0cf4c8f899a 0x1a3c32a869c9923 0x325632d86769927)) (q (w 0x5540d081af02f1 0x1c620bccc8d1766 0x1da43044c8f991e 0x325e1658bc68ed3) (w 0x5bc6038bb3033d 0x32663708bc70e16 0x326e0cf8bb30341 0x327600b83210da5))) (q (q (w 0x327e4b183831105 0x133432b8c590691 0xd543694ca18996 0x203c0fa8c9e9947) (w 0x9cc3d94c9f92c6 0x21ea653c0d5194b 0xb14496487b8d8e 0x2e3a654c6430b92)) (q (w 0x2e3e43787cf0d76 0x5e2655c2350e3d 0x1c3438a86e301aa 0x329c36941798692) (w 0xbbc2498178994f 0x1e9c65382eb0642 0x20440bcc03d06b6 0x151a653c3e30842)))) (q (q (q (w 0x5bc3e3856b14c6 0x1efc13987b304ba 0xf8c21082e90f4e 0x740cf8a6382ca) (w 0x204465382cf002e 0x1f145c787cc994f 0x20440bc82cf195b 0x329c1f184210912)) (q (w 0x329e0aa819c82f3 0x32be16782eb1199 0x5e2658c45f1151 0xf8c2008403112e) (w 0x85c2c885e082f3 0xbd40b588829967 0x31e600b8c78996b 0xf8c200849b02f1))) (q (q (w 0x124c25288cc82f3 0x32e61758cb7817e 0x2bd41974cbb8f7e 0x67c0d18a6304ba) (w 0x20441fe80130032 0xe0c65985e695eb 0x129465b877506f6 0xf40518af50dc6)) (q (w 0x2bd640883e30842 0x2bd43e4887b1975 0x5e405184890ce2 0x20441f18421007a) (w 0x28ba43dc7c5028a 0x129c3e64a2f8026 0x9cc3d9887b15eb 0x32ce05f80d890f7))))) (q (q (q (q (w 0x32ee00980190345 0x1f142448cb9171d 0x108401e80a315ea 0x21ec57ac81107c6) (w 0x36243dc24502f2 0x2c725c7c421007a 0xffc029832110de 0x32ba58ec3e30842)) (q (w 0x1d4416586090cba 0x67c0b78a6304b6 0x1c2c37183ff1766 0xf8c210803d0dc2) (w 0x1f140a28b1d1022 0x1cf465782d094c7 0xffc00d80a30dc6 0xf8c210803d10f6))) (q (q (w 0x32e612281791022 0x223465c8343192d 0x298c0d08c0704ba 0x2e3c3e28145163a) (w 0xffc00d8421007a 0x5e440880a310f6 0x2e3a43dc3e3048a 0x1c6a531c81107c6)) (q (w 0x97444642118422 0x1c2c1658c9b195e 0xf8c210803d0dc2 0x30c6144b8f9022) (w 0x21ee43d87a69853 0x325e0a681c3049d 0xe0c65cc65d0691 0x68a65ec6a30d42)))) (q (q (q (w 0x4441fc4cbf838e 0x6f4334829711ca 0x153413482670306 0x1efc18e85e10b4a) (w 0x14a42b585870b3e 0xba4325851b0a4e 0x23aa133c6310592 0xbbc17a85a7126a)) (q (w 0x9a413387c684d3 0x105c3d98b3b0f92 0x934125814b0532 0xfec53180a10466) (w 0x100c1ad84890842 0x2232050c3e30802 0x1b4c2958caf0562 0x8bc06a887d029a))) (q (q (w 0xd6c4088421007a 0x99e1f184010806 0x28613380a10f89 0x1f2438888af1919) (w 0x70c0f38b3b0e36 0x1f1430082310532 0x93412781a3033e 0x2840a7801710fa)) (q (w 0xf420084030912 0x28640883e30842 0x21ec05080c110f5 0xf542bd83368143) (w 0xc845c7426988be 0x99a14bc3e30842 0x3232133c87d029e 0x17a1fcc32105de))))))))) (q (q (q (q (q (q (q (q (w 0x22360d18095812a 0x2396117814d0a55 0x327a59dc59f0a51 0x92c3e68491053a) (w 0x53c0a68a630466 0x1004201835b0842 0xa8c64f4a6387c6 0x93c11887cd0922)) (q (w 0xd6c2108a63049a 0x298e1f184010806 0x1c4464684931969 0x2e3e0f38c970e36) (w 0x108401e8c2914c5 0x142531c81107c6 0x3041334c2980fe 0x286050887b14c6))) (q (q (w 0x108401e80a31965 0x328a133c81107c6 0x126c1ff84ff052e 0x28c1f18421007a) (w 0x2faa14bc2671022 0x1c843a582170ef6 0x1a8465e83830cbe 0x9740b784970d46)) (q (w 0x67c1ff89c913ee 0x4c00d80191976 0x20440bc8267052e 0xa5e05083e30842) (w 0x125e32f82830d41 0x2841f188f7052d 0x16ec28d8b488143 0xfe436942978ace)))) (q (q (q (w 0x1b4c2498cae87f3 0xfe243dc35b029e 0x100c1ad86d70e1e 0xf8c210803d0802) (w 0x2e3c0d143f99022 0x8c41fc8017033e 0x100c1ad887b049a 0xf8c210803d0802)) (q (w 0xbbc60143f99022 0x1d2c3b4487b85d6 0x18223b4c2eb10f6 0xbd433189f78eca) (w 0xb4447587350e76 0x2674249829b0ed2 0xfe400182330496 0x1084200840306b6))) (q (q (w 0xe050817907c6 0xfe610b82130e35 0x198e25184910e9d 0x1492108c2150421) (w 0x67a10ac5930af6 0x1c6c10881e700be 0xa7461a4a638db6 0x25604a81a0971f)) (q (w 0xa06cc0a301b1 0x1d94236400384ce 0x1004201835b195e 0x99e17783e3045e) (w 0x1004201835b0da5 0x18c4342852888db 0x30c0a7887c97d7 0xf8c133846c986b))))) (q (q (q (q (w 0x35c0608c350dc2 0xd7433e4c8d81aa 0x198c5d483ff193f 0x32dc1ff46638db6) (w 0x2c725d4c1a30642 0x1b4c1aa8095027a 0x1f465b816f07fe 0xf8c2108bc71932)) (q (w 0x35c06a86db0dde 0xa2c3044b1d9022 0x4a2659c25f1947 0x96c3048141021a) (w 0xc8418e8c9b0126 0x6bc03e8cb707fe 0x2ea40aa81c90396 0x1b6c38186fb0dde))) (q (q (w 0x4a2377c6e10e16 0x70c0e28ba98282 0x434330871b0422 0x326c0b3825b0c12) (w 0xffc19082cb195e 0xbbc3b286ef196e 0x1084646817905d6 0x1b6c38186fb07c6)) (q (w 0x35c06a86e10e16 0x329a0e2c0031022 0x2f1c58e816f035e 0x1084369834306be) (w 0x354370870b07c6 0x1d9a377c81101ae 0x96c0aa86090362 0xbd404a888d0eca)))) (q (q (q (w 0x47c65b837b070a 0x1bbc1ff81250926 0x1c2c37183e30842 0x204406b80d50dc2) (w 0x97c1448128812b 0x23c1088235050a 0x2f1c64c816f00be 0xff4369834306be)) (q (w 0x2bd41ff41258db6 0x3540e28095024a 0x1084646817901ae 0xc050881107c6) (w 0x322432c8118812b 0x329a050c4a707c6 0x31d4331816f054e 0x2fcc36981250686))) (q (q (w 0x25425383ff0142 0xf8c2108c8d02f2 0x1b8438586e30e92 0xc40880d701aa) (w 0x2863008674812b 0x32340bc80bf0129 0xf8c00188110842 0x1f3456d87c88007)) (q (w 0x1efc10a87c8812b 0x49649780028233 0x3620e2c49b0005 0x1f3a06cc03d0036) (w 0x17a04aca25012a 0xd5464c8501027e 0x3645c086d30686 0xffc210801b007a)))))) (q (q (q (q (q (w 0xc1f188110146 0xe0e2812502f2 0x3663d38a1f0f99 0x167c32382bb1375) (w 0x199456c86870f72 0x1ae43f841258c62 0x10ac4be41798d76 0x7162c9887f0532)) (q (w 0xe1616582f1195d 0x2694464828f1109 0x85429081db0c2e 0x25e42c986310af6) (w 0xe4648442b8cca 0xec01b819e8927 0x2012249c493084a 0x1f32092c803024a))) (q (q (w 0x12241648125038a 0x12fc1f184010806 0x1f12092c0c1144a 0x1f240e285018d8e) (w 0x100c24482c90f9a 0x49426380c10802 0x2d1a092c00307c6 0x1bbe29486638052)) (q (w 0x1f1237dcbcd0f99 0x22163e787038d76 0x25f6332893b0f65 0x1eca50fc14d1385) (w 0x23dc37d49ff93fe 0x2dcc12546fb87c6 0x180432a859f15b7 0xae415f869f037a)))) (q (q (q (w 0x68a57ac631055e 0x49a50fc5e3143e 0x84c03c8bcb0536 0x4d40858a1f192e) (w 0xc941da814115ea 0xe845e4886f059e 0x133426584bf177e 0x1004201835b0912)) (q (w 0x131c3e2814507c6 0xa84127407981c6 0x8c4304410b829a 0x1a542d38bcb0e9a) (w 0x1bac37f80790b5e 0x42c3d98c8f0e9e 0xf8c200840306b6 0xc26384cb099a))) (q (q (w 0x1f3406081250df6 0x2a606a80a880f3 0x18241c385390ec9 0x1d8c133834902ce) (w 0x11b437188e516be 0x46c05480070dc2 0x11bc5b28c350536 0x100c1ad822f0496)) (q (w 0x21f40a683e30802 0x49e06a8424824b 0x5bc602869b0a71 0x1bae34c8aa284cf) (w 0x1bee131826102de 0x49237fc5bb1821 0x1e603c80030182 0x190c28d85bb1801))))) (q (q (q (q (w 0xbc402b832a824b 0xf8c4ce80788ec7 0x1a542d389f680f3 0x27de0e681a290df) (w 0x326c168873b0e15 0x109401b803b065a 0x287e000838106fa 0x15c64d803b0849)) (q (w 0x1d2c475870b05e2 0x1482551c001143e 0x2e465b4af58c3a 0x2d1e65287a6963b) (w 0x17245954b7380f2 0x1fe45c0c8d30c86 0x18d4332868b15b2 0x2f2456c87f09793))) (q (q (w 0x14820bcc66502f2 0x146c2c98bc98ace 0x18d40bc87ff100a 0x271e06a89c682f3) (w 0x18d443a8b810f8d 0x25843e287cf1703 0x12fc5d38381070e 0x8dc60d89c6979b)) (q (w 0x263e31a898e97e7 0x67c17d825b0849 0x1b8c00e82cf002e 0xf8c3b28bf30c12) (w 0x5c0cf4c01899a 0x30465d586e3003a 0x263e4c785010f91 0x7400b81a3042e)))) (q (q (q (w 0x195432f86e31796 0x5bc3b28c0117e6 0xd243a08c1102ce 0xf8c551874b0e3a) (w 0x11bc3d38bcd099a 0x1004201835b0912 0x1eb25e6c7cd07c6 0x30063d887ab024a)) (q (w 0x306e00d8385178d 0x5b4646c0391935 0x5b46468424991f 0x323638386d701ae) (w 0xbea648c59f02c5 0x323c608873f02de 0x3204168870d0e6a 0x1b64358473f868a))) (q (q (w 0x258429b85a50c0a 0xb2c17d4c8182de 0x1e3c0a18108992f 0x171c1a8446588ca) (w 0x12d43e386431656 0x5e43e787c50f1f 0x27dc2f241799802 0x2ebc38d817907f2)) (q (w 0x326c11a816502ce 0x1b543a887050c12 0xc7419086e30db6 0x119c238873f05e2) (w 0x32343ac8777099e 0x2e416484bf07c6 0x1cfc64541798036 0xbe44c48bab000e))))))) (q (q (q (q (q (q (w 0xf8c20f817902de 0x1e3c04a41798036 0x72c0e48128812b 0x2541fc819d02aa) (w 0x14c02d84650282 0xc6c11a825b1936 0x11c423986d30c12 0x1c14267834508ce)) (q (w 0x1b5438087590ea2 0x35c64686e30db6 0x109464080d30146 0xf8c20b83fb02f2) (w 0x221400d83fd097e 0xd4204ac0b50f9e 0x2e040bcc4ad096a 0x14c02d84650f4e))) (q (q (w 0x28c369831b1762 0x287c2128c8101a6 0x2541bc83430702 0x105c1fd88850f9e) (w 0x6c05a84bf07c6 0x72e28d8bc8812b 0x282410881c113f1 0x323c63a82350e12)) (q (w 0x306c1c28b650926 0x6c1f18c8d0e82 0x1d1c64b874a863b 0xc740028bf30eca) (w 0x107c26684cb07c6 0x8d438483f88643 0x1d045b28c8f18ea 0x323460d838508e7)))) (q (q (q (w 0x2e42f2c01b07c6 0x25419084cd0996 0x2e9a190c64f179a 0x2541ff8469094a) (w 0x2dcc3278003179a 0x1e3e03c867107c6 0xe041be83271959 0x2541ff84890f1e)) (q (w 0x193c0018079179a 0x2561f1867116e6 0x109405180d7196d 0x2542668079179a) (w 0x19c45b983ff0006 0x197c4f5478f87c6 0x1d043a3871f0ea6 0x32ec17d8a09042e))) (q (q (w 0x11cc5e349f78002 0x2c72239c9f7191a 0x95c41149f78ec6 0x1dec32a85b50c12) (w 0x1d043a3898f0ea6 0x32ec17d819f1412 0x95e00080130032 0x1c2450481c10e35)) (q (w 0x124c6478c75046a 0x32345e3874116ca 0x13344fb847304ae 0xf8c1ff8489012a) (w 0x2dcc5e6878f083e 0x2e400180790ce2 0x19c45b98079179a 0x70603c87a70006))))) (q (q (q (q (w 0x17a4437823507f1 0x27ec10842578bc2 0x11ce36d805f032a 0x298c10881c31751) (w 0x96c304865f021a 0x1b6c5d984731936 0x1b5438280070dfa 0x223408e81d08387)) (q (w 0x59c0c9807d0e3e 0x182432f869904be 0x52c08c41d18dc2 0x1c2612d8119833a) (w 0x1f409480930281 0x68429581670392 0x74432f810d0346 0x95c0e187090c12))) (q (q (w 0xd54165835d06be 0x1b8c1fe82c90692 0x1c37e86e10db6 0x1c043a8801b0146) (w 0x35c64686e30dda 0x6c19084250146 0x2dcc5e683e30382 0x1334265867100f2)) (q (w 0x46203ec003012a 0xb2c1ae847304ae 0x132c1f1834906aa 0x30441648095099a) (w 0x1c1464d86e10db6 0x5bc5d586e70daa 0x1e45e6801b00fa 0x24e3388b730006)))) (q (q (q (w 0x1b9c0498b1d07fd 0x254266807d02de 0x1e400183e3179a 0x32ca03ec67116e6) (w 0x1c243044093846a 0x17c04987670422 0x1b6c37186711936 0x68a049c6d50e0a)) (q (w 0x4a409f805f043a 0x4340d8828702aa 0x59c12d86090ece 0x1bf437186710126) (w 0x1e36a8705000e 0x17842f481eb0b71 0xb2c1ae835f000e 0x1d441a4842506aa))) (q (q (w 0x131c26286e31836 0xb24001807d0982 0x32343bb872507fa 0xf8c03c8b730036) (w 0x10942f2831c800f 0x1e41f1800701ae 0x1f426084c516e6 0x286c30440078006)) (q (w 0x1d243a987310127 0x328c3b440958e82 0x25417d82cb10f6 0x2eac4e3842502ce) (w 0x1c00280d5014a 0x13143388b7307c6 0xc03e84c1098e 0x18140fa825e800f)))))) (q (q (q (q (q (w 0x5bc4b085370b6e 0xb2c604805e812b 0x1304262834906aa 0x30441fe800300fa) (w 0x1b9c36a87051936 0x6c0b780791756 0xffa003c00716e6 0xf8c003805f8936)) (q (w 0x1f41f1892500fa 0x29404989c6800f 0x6c60886e302ce 0x1d34551807d8e62) (w 0x131c262834917d2 0x47428340938982 0xd743e680a58cfa 0x24c1fe800706aa))) (q (q (w 0x2dcc03c800307c6 0x4360e681548127 0x17e1f1809300bd 0x109401d80371935) (w 0x24e2498bb318ea 0x17842dc82130bd1 0x1094178873e8233 0xc1f180d71546)) (q (w 0x1b042fc412980f2 0x190c2dd856707b2 0x1f3c3e3878d0f92 0x32240e7858e8283) (w 0x4340ce41c18cea 0xc940e083f90232 0x11c403c825b1936 0x32fa086c2350006)))) (q (q (q (w 0x1c7c153867b039a 0x109464e8c9b02ce 0x11c43048235021a 0x32843a883490e0a) (w 0x1b5437086d30eea 0xc09486e30db6 0xf8c03c8c8d0eee 0x4a60a08464821b)) (q (w 0x4a463b89f107f1 0xc6c5d8805300b6 0x109436d86d301a6 0x4341c084cd143e) (w 0xf8c20b83fb0172 0x2d400180790c9e 0x6c1fe8b7300be 0x1f2086c0070f9a))) (q (q (w 0x1c1c3a987450126 0x133c3ac875b0ec2 0x23bc3e6407d8036 0xd14165835d00fa) (w 0xc1f1810d0686 0x2dcc02f800700f2 0x129c1ff405f87fa 0x1f341f1805f00fb)) (q (w 0x196c4f5405f800e 0x19e4153858e8127 0x284448085fd0cea 0x262417780570ede) (w 0xd2447587190dc6 0xd541ae80a4821b 0x130426280b9021a 0x2cc400d84990006))))) (q (q (q (q (w 0x1c3e6805f07c6 0x97c2d582b6814b 0xe1c302809513e2 0x2560b789610a6e) (w 0xe04177873f099d 0x1d6439480a5012a 0x1b8c6508c8d0eee 0x28bc25383ff0006)) (q (w 0x5bc5d586e700f2 0x1f341f18b7300be 0x1c3e68897000e 0x1e1178b648007) (w 0x160c59c405f969e 0x165c292407980ee 0x1e9a04ac57d02ae 0x296001883f0182))) (q (q (w 0xb14566410d9052 0x1aba0a0c8d30253 0x4e20e0c6470576 0x226070808916ae) (w 0x92202fc3e300bd 0x15b459041c38c02 0x84622f8b9083a3 0x19e210ec53102ed)) (q (w 0x1dc3c541c38386 0x164c292425788be 0xbc4212425b8afa 0x1e622f8078850f) (w 0x1ac418ecb630271 0x26c40de8643057a 0xd561628ace8643 0x10aa232c2c50d61)))) (q (q (q (w 0x2e64212442b8d72 0x2ed207fc0d301fe 0x2152238c643058a 0xc82239c6b508fe) (w 0x35c143432186aa 0xd5647a87b0850f 0x212a249c49b0219 0x22020a0c6b90282)) (q (w 0x9e43cc44cf8006 0x1acc190452b8006 0x9e43d081410d76 0x14ac0a2842501a6) (w 0x129c2528ba70702 0x122425f800307c6 0x124e249810d08d2 0x129631c815903a1))) (q (q (w 0x1e9a295c0d31255 0x8940de44938926 0x160c0d685e5843e 0x19ee00188648bf3) (w 0x1822359c45f187d 0x2a45ed421d843a 0x100c00e811b0542 0x8bc060887d0496)) (q (w 0xf8c249867b000e 0x6f2086c10d0006 0x1ef215cc2bf0572 0x4343e7449384ea) (w 0x1b9e1cb86aa821b 0xd42236c01d08d9 0x142274c4e909e2 0x9320bdc17b010e)))))))) (q (q (q (q (q (q (q (w 0x2f6a236c40308da 0x92c201801d0392 0x1c40880d510fa 0xf8c052867b045e) (w 0x296267810d0006 0x5da086c5ab0bcd 0x2eac4e3817783da 0x1bf6055800e8ddb)) (q (w 0x98c34c82b30439 0x4c195421d84c2 0x2fc2380c2cf0806 0x16bc34f4709859e) (w 0x1cc63a88b948e4b 0x192c5a6894717ad 0x1d4e0e682488e7f 0x2bd23acc6c70f99))) (q (q (w 0x2b642be85930c62 0x1d8638b89288eb7 0x87413087150dd5 0x8bc1f1841f05de) (w 0xd5e1ab83268dd7 0x35437187090692 0xc37584250e02 0x133c33d83e3000e)) (q (w 0x1bae05284cd0996 0x1d1c304853105f5 0x98c13087130d32 0x876266841f043a) (w 0x9341ad801d1199 0x109406a80c10806 0x132c26686eb043a 0xf8c003822f0006)))) (q (q (q (w 0xe33d84cf014a 0xb3c38486e30e61 0x14c60608402843b 0x1b6c38d82b31979) (w 0x125c00e81c90dc6 0xff41ad8b5b049a 0x210c40880d50a62 0xf8c003822f0006)) (q (w 0x23d433d84cf014a 0x2382001c4cf07c6 0x16fc2a240a582ae 0x133e0878a9287fb) (w 0xc9a298c05312d9 0x15f4291467b86b2 0x126412c46998b26 0x1bae5bb852284b3))) (q (q (w 0x1c062d581730a69 0x30ba389c5891815 0x16944f147318932 0x31aa3b3cab7155e) (w 0x7c434f4769809a 0x6ac0d4809c8f17 0x18f435f86528353 0x1e3e17388d08357)) (q (w 0x14923dec3a111a9 0x12e2411c59505ae 0xe3418c482988f2 0x151a421c33d0682) (w 0x171c189484b8b4a 0x4e45b186b490f7 0x23560f689e8911b 0x262a470cc3d0b1d))))) (q (q (q (q (w 0x226c03c49298b4a 0x13fa44dc3d504ae 0xafc137498f990e 0x26c61e78514857f) (w 0xbe617c82f51199 0x2c42425c2e91095 0x64441b49eb8b02 0x27ee189854c93ef)) (q (w 0x74250dc03d0841 0x27da50fc14b0592 0x53c47249f78c9e 0x298e06b8c7e91cb) (w 0x1082133c2670841 0x1004201848b070a 0x20441f184c701aa 0x8bc2364385898e))) (q (q (w 0x99e17782669527 0x18fc2ba84630ca5 0xe6c1ce82c69547 0x11845804acd8b96) (w 0x1efc31f83850f8a 0x18ac06087c71546 0x2eac1338a92870b 0xe14531816f0182)) (q (w 0x99e4fb83e30f2a 0x1eca1c2c3b3130d 0x99e13389f784ee 0x1994356839b1375) (w 0xf8c4f0868a9377 0x244c3d949e18cca 0x3044f0829904ee 0x252c31582670f9e)))) (q (q (q (w 0x27865c18a7084cf 0x20ec531c92f0f4d 0x2b1a133c27b04ce 0x42c3bc4a9388ba) (w 0x2b1e23c83509547 0x1f12567c27b14c5 0x2b3c41d865308c2 0x2b3e133854f0c56)) (q (w 0x148c16f81db02c5 0x1efc2c989790dba 0x9ec2aa855b0f92 0x193c328883704fa) (w 0x185c30a854f0c56 0x2b3c133863f0f8e 0x194606b842284cf 0x149a567c1f90a8d))) (q (q (w 0x2bd631885211922 0x2c0616f81610a4d 0x15123cbc9a90f2d 0xf463d4b118b92) (w 0x204427f80a3017e 0x131c1f184011182 0x157c3fc48118936 0x56c0e8479b8f36)) (q (w 0x46c0544b1d85be 0x304200846d0496 0x3182054c22f07c6 0x304489411b82de) (w 0x7fe0ff895e88db 0x4e409884d71061 0x257e2ce88709063 0xd42590c5fd115d)))))) (q (q (q (q (q (w 0x25e42f986670b7a 0x14840ed81d31736 0x164c28d852312a2 0x15643e487c70c62) (w 0x2cc62a781910abe 0x287e4448a1f10f9 0x1e9c1f180070151 0x1f2c0018b3110ca)) (q (w 0xdac3c240a984ce 0x14840ad82e706c6 0x164c318851b0d32 0x15742ab87c90f8e) (w 0x2cc43ca854f0636 0x1e1624488f48d33 0x1f2c00186990151 0x2c42054c3fb04ce))) (q (q (w 0x1a6632181bd1222 0xd4446fc2d711bd 0x906120862907ee 0xd442df83bf0be1) (w 0x25e45298667037a 0xcc456743f78b26 0x234c2df85f10be6 0x2dbc29082d707ee)) (q (w 0x15643df87c70a36 0x164c31a854f0ac6 0x281419a85f887ef 0x87c3df85f30bf6) (w 0x1f1c46982a90aae 0x148c30e851b12f2 0xfdc3ca815904b6 0x1f2c001854f0b26)))) (q (q (q (w 0x87e054863504ce 0x87c3e4855f107d 0x99c3e580030152 0x2a453185008153) (w 0x96e0608a1e843f 0x3c11f852b04dd 0x192c17483090412 0x25245a68bfb0e7e)) (q (w 0x2c74349825b0f66 0x157c3ca85510f8e 0xc3e4855d0f7e 0x904007423f8f96) (w 0x190c4f58ad30d32 0x29411f87cf0cca 0x1efc3e3851b163a 0x157c2ae85510f2a))) (q (q (w 0x1e9c318821f0f92 0x99c3e580030a9e 0x14042b18810843f 0x1f2433880a9144a) (w 0x1f2c00185590abe 0x20fc10f40a984ce 0x7542f940a98152 0x884456421f8b36)) (q (w 0x9062de8ad0847f 0x148a12dc00902c5 0x212a133c95103a6 0xaf442a433582ca) (w 0x17ce2b38aac8a57 0x8aa2fcc5d11259 0x7f604f809903fa 0x301234cc8e50491))))) (q (q (q (q (w 0x26ec2fc473f855e 0xa3e14782ac8bf3 0x2b2215fc183057d 0x15c4804811897e) (w 0x21562b08bdc907f 0xb0c071831d1275 0x22b60a68248863b 0x1c416f889f0211)) (q (w 0xafe32582be913f 0x27ea488c0570341 0x21e04580870416 0x152a015c02b13ad) (w 0x1114076408b8c56 0x82e221842c81db 0x28f2216c57b1045 0x1134241454b8d76))) (q (q (w 0x1ace0a486b28907 0x2c02411c62d1525 0x15c4120492d8c72 0x264e2a889928483) (w 0x133a4ebc559180d 0x117c44d44cf801a 0x22600680889137 0x21a4f5c5c71599)) (q (w 0x5cc5ce40878406 0x1600286ec93f7 0x3fa1fbc3f71661 0xe464e40ff81fa) (w 0x28161528bec8ddb 0x2332044c34f0111 0x1fe2466c3ab00b2 0x9ba50fc5610ab6)))) (q (q (q (w 0x174a51ec6150c42 0x5ec19f85470726 0x5ee184818100a2 0xcaa1c9c069067d) (w 0x23362b08327119a 0x23b2531cc2b0b71 0x422549c309030a 0x171c09b4aad80d6)) (q (w 0x2bfa09bc51b0ad2 0x18f442b46c38d86 0x15643ce48578c56 0x15643ff479d8aa2) (w 0x2aac3cb4ac98f46 0xcd435147979352 0xcd626388c1183e 0x26a6198836305cd))) (q (q (w 0x2542555c3bd1645 0x76e28d85f303b6 0x226a566c309001d 0xabc351489b828a) (w 0x151c31285a504de 0x108c17480d30a92 0x2b3e263864b1182 0x1ae409281a51289)) (q (w 0x6962c986310be6 0x18d446989d30379 0x1874307868a928b 0xae615c826e93a7) (w 0x1f52580c0770fad 0x194a588c7d70aa2 0x11ac210445788ae 0x11ae3a3874b16ce))))))) (q (q (q (q (q (q (w 0x2ad2329c6010e49 0x1b7457a8681005a 0x1d1e16d88b908ae 0x114457a802d06e5) (w 0x146c2b582db1172 0x1960328c28956b 0xb9448f802d0819 0x19943c48826963b)) (q (w 0x28b428247898c66 0x263c1f489c0945b 0xc24032498f89fe 0x8b41374065830e) (w 0x2ad655a87be8613 0x4e2591c2af0e49 0x15ac45c4b5b810a 0x192c3c148b98a36))) (q (q (w 0x56c48f417f82fe 0x207449347838a36 0x1a7415785a50a8e 0x131c56785ff102a) (w 0x197423b481d8c96 0x1c7a493c4cb07d2 0x30a2567c29b0542 0x8c41254b6380c6)) (q (w 0x2dce2298b0896cf 0xcd626388150669 0x35c131803f084d 0x2dce3628b72807f) (w 0x188432a8a4f1829 0x28ce32a8a330c3a 0x28ca527c2e106a1 0x12dc1a841838306)))) (q (q (q (w 0x2dde31188de9467 0xab2519c4af1465 0x16346244b818522 0xfe41d585e90bce) (w 0x64124458d8e9e 0x2e461f58c1c9707 0x2f4428289cb1441 0xacc0b388c69443)) (q (w 0x20c603f8830972b 0xe84527839b0a19 0x14c022832f0a9a 0x192c07381870212) (w 0x11622a840d0592 0x293a028c39d00a1 0x2b0c33389b3061e 0x192c319826f055e))) (q (q (w 0x7fc04b40e7830e 0x6f44bd878d0102 0x14743ca87330056 0x189411e868f0b3e) (w 0x192c31980e70c42 0x9ba040c2c90966 0x8b43008aa31646 0x20414c824b0f2a)) (q (w 0x2d0c0c380350c96 0xc3c028854c8103 0x92c3298aa280a3 0xd442ce868f0532) (w 0x40c43282af00a2 0x189c31183ef04de 0x9543e780810c3e 0x61c01a8275016a))))) (q (q (q (q (w 0x115406480cd001e 0x404319864b0966 0x9d455a40818f92 0x112040c0e30102) (w 0x1f243cb8733132a 0xc6c12a827510ca 0x1f24399878c808b 0x9408488650292)) (q (w 0x12cc12a8045001e 0x266c1f783f10c46 0x11622a83730592 0x1a416a805106a1) (w 0x14632581870f7e 0x1440078bf70f7d 0x188c1b984b3008a 0x11544cd83ef07e2))) (q (q (w 0x1f1404080e30f96 0x33457940458f4e 0xf741748b6280a3 0x14341d08363064e) (w 0x206164831b0112 0x2b6a073c07f0131 0x7fe35089210caa 0x20427084d7149d)) (q (w 0x5ea040c4550966 0x1574040417b8aee 0x5ec3df81d10f92 0x604432887d0296) (w 0x3c08081030322 0x115405a80c9019a 0x1f2c022827f0c66 0x424012800e8103)))) (q (q (q (w 0x11544cd83f106e6 0x40c033827e8207 0x2040a284550212 0xd42022c7a7008a) (w 0x3a040c3630722 0x115406e80e100a2 0x7b43904045808a 0x2eac4e38b910df6)) (q (w 0x8bc47283eb01aa 0x14643e89130392 0x14406bc0d713bd 0x1b844374051845e) (w 0x9844e3816d0836 0xac41428a3b092e 0x8bc43e814f00a2 0x11602287c480a3))) (q (q (w 0x208406ec3cf06a1 0x115425985151726 0x114081c1450d8e 0x5ee3908a42808b) (w 0x72605b80bd0dc1 0x1f12022c0450f89 0x2b3a022c04516e6 0x18c42f941c98392)) (q (w 0x8b62bc8a6683a3 0xb6c2bd8b371149 0x102a11ec6330b26 0xb5631984af07de) (w 0xab21b1c2a113d1 0x121c3c4868b0222 0x1abc1a88619095e 0x29e4274863315de)))))) (q (q (q (q (q (w 0x303c3df45158cca 0x17dc16483a1077e 0x244c05a841103aa 0x207c10f82990a9e) (w 0xd442cd85c110e2 0x2d5415e84af037a 0x1f1c27481290a2a 0x29e433282450c66)) (q (w 0x1ecc1618514843f 0x13a210fc245043e 0x87c3328ad514f2 0x164c2b381da8a3b) (w 0x194e301842083b7 0x10260ae84090a51 0x29541a882bd15dd 0x166c0ea85f68df7))) (q (q (w 0xb145aa459b871e 0x199c52747338cca 0x15223adcad90eb6 0x35c0e4486f91ae) (w 0x7261178b9510fa 0x18cc20980b50389 0x75c2cd88c8838b 0x2b522cdc5c10c8e)) (q (w 0x17140de48d789aa 0x187433480a50bca 0x2b643ad857d0b26 0x116443640a58966) (w 0x2c944208b808b8b 0x18cc259887507de 0x207c420828e8bcb 0x11542858391164e)))) (q (q (q (w 0xc3c2a6475b89be 0x2c420c2c5cb030a 0x15543ea430f96a6 0x1f1a2e5ca1f0fae) (w 0x1f563e487bf0aa6 0xaea436cba11289 0xe8c1a4492183b2 0x47c49384ff0752)) (q (w 0x1b8c36d8a21022a 0x2e4448982490032 0x25624a2c22f007e 0x1e324cac1b70442) (w 0x127c283499b8766 0x2a724efc3a91367 0x287e207810907e2 0x28863328ad50f8d))) (q (q (w 0x50653c84e90281 0x12bc27481290df5 0x4a653c86650282 0x50622c8bf7143d) (w 0x211a37dc08512b1 0x287e2eb80a90ce2 0xabc5f586170d5d 0x28841248c050296)) (q (w 0x164c4388299045e 0x2b5410f84070c66 0x12fc4ff84bf0cca 0x1efc4b887c69443) (w 0x166c3d984e90856 0x76c10f840706a2 0x164c31988711442 0x287c3e784b7095e))))) (q (q (q (q (w 0x4a43e7421f8f4e 0x4a4598821e8253 0x2e4415886988253 0x206a10fc22f01ae) (w 0x1f1c3df895d147e 0x76c16d821f0f66 0x22743198245038a 0xa6430f86150b26)) (q (w 0x195435082af10fe 0x71609484c715b2 0x104c2fb83c7149d 0x4fc3c680cf0442) (w 0x15ec500878c8857 0xe842fb85f10442 0x1e9c436842b0a0a 0x199c34e85a5038a))) (q (q (w 0x18cc56c861f0caa 0x71609484c70b26 0x92406b8a2311c9 0x87e1178b91043e) (w 0x26e04d81e112b1 0xab414782910261 0x1ecc071809b044e 0x4c61228299043e)) (q (w 0x19540de8a390d39 0x2654098897914a6 0xd4409f878d010a 0x12dc25784c70b26) (w 0x10240de4131827a 0x25e4529861d0c42 0x1e34042899511a6 0x4c43d38351027e)))) (q (q (q (w 0x140c27f813d0742 0x71424484af096e 0x4a426385930c66 0x2292094c79507ee) (w 0x6f2098c7bf10be 0x4a43e241c58442 0x88625f84648253 0xa462e684e908c9)) (q (w 0x4fc1d089d50f19 0xfde28184ff027a 0x1d41f0898d0671 0x1f22204c5c508b2) (w 0x2f4371442b8252 0x2e44117891301ae 0x166e22c840a88cb 0x75c4e084650f65))) (q (q (w 0x141414c85e30b4a 0x123c41385870f12 0x27020ebc55f0a06 0xa04441446588ca) (w 0x85c3c48281855a 0xe9c5e881d70426 0x1e9c281848f0a0a 0x1ecc27481c083af)) (q (w 0x75c55987be8b9b 0xa020ebc7cf1186 0x17a424f81eb042e 0xa062af85070bc2) (w 0x2f405b86e31381 0x17c6117891301ae 0x131414c82810f66 0x12fc33281c10982)))))))))) (q (q (q (q (w 0x258420f8bde8383 0x7060e087a68503 0x1f1c2d2816f0501 0x27fc0de8ca90442) (w 0x209c2c381c10552 0x1f3c25f855f0f12 0x7063ca842b03ae 0x130428382990be1)) (q (w 0xa4446941d78a06 0x75c110c7a706a2 0x1f3c28184bf13fe 0x70424484af096e) (w 0x1c7a0e0c7950856 0x17f43308c0518ce 0x11941f48477131e 0x45408f84ff0762))) (q (q (w 0x1b8c370814d1226 0x53c5c886d70e82 0x157c11780d70492 0x16e439f86b0822b) (w 0x17842f485a503d6 0x12fc26284fb0ef6 0x244c05b81150dc2 0x8bc124814f01ae)) (q (w 0x209c2c382990abe 0x209450d8778822b 0x92c08581eb0c0e 0x13f408f85e10bd2) (w 0x199408a85cc83af 0x456413859d0f12 0x1efc35883b1170d 0x1e9c55984e90e66)))) (w 0x209c2c3859d022a 0x4563e7855f0c66 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,66527433515093),(2,10847144930335655264275),(3,391858251249393671),(5,1040455223477985427),(15,7674638256168252850309),(21,13221855373),(23,108312298430598),(24,995412079304810661),(31,423386197420032007),(34,9372085527158065627232),(40,314470925342898921741421453332),(47,15089828512194930057237),(50,8523301086194295775367),(54,7969916788280344584325),(60,1085491218744901801),(61,66800826099900788803485832),(62,68725181661252),(64,131406270963909),(67,74357461319992925010387087),(68,122059683528839),(69,1148557009912176828),(70,549707644132965457773498335366),(73,563003834994483255),(74,132504305901737),(77,62871669742819887916654734),(80,68726725247027),(82,9445872508951267549353),(84,16979255381),(87,100067639189659),(88,14161494171),(89,118209647952019),(104,116560313360519),(107,391843407506776071),(108,6567824606745649446964),(110,1085491219885859022),(115,7674566190327542120583),(118,1040455223679312073),(119,999917878961954963),(121,999917878962151559),(123,7969961830873688367239),(124,9187550532977523703905),(127,8560194581488607092818),(129,139104395993301),(133,29140078370836),(134,4169432591649823129647),(137,8191327264454791561351),(138,2854839787725334257151781662469336803058196513),(140,7423673909982550660257605707481129),(141,38387564205356127059632169),(146,140203907670182),(147,391858252256043027),(148,633901773564544892997450276951),(152,959382179283632200),(155,140204444541135),(157,563017031214342189),(160,73752592523262044146942100),(186,468430991934283783),(187,10847144917140509089798),(188,139103322218702),(189,33854018585804027250196524),(191,574474002033391393988452622470),(193,75868618400834982125486167),(194,9076838540037728886919),(210,1148557009375518889),(211,100067437764742),(212,8597119579990615269518),(213,9408961008055076266200),(218,175375997321260),(224,348491185106194855353629578189778256060448),(225,563000534983155748),(226,1085469776657350801),(228,38386604780983119155372068),(229,1099010816069132484),(232,1139543212715466916),(235,153825576535818069410312859005969649442849),(236,9445818464106941382829),(237,76473561187227782035701928),(247,30239925592079),(253,77380144857966262831538351),(254,594274089346039146732810502280),(255,5132053815797784379497192742101012),(259,67102983767830900373586054),(261,122060220833975),(264,8301940149613870891156),(266,1139543210366369956),(270,21103563449339704488568802540509085702),(271,38386863152496490314113065),(272,77380661434344425236439092),(278,1148554810553671896),(286,9335137987568781041812),(287,8892267488468502978696),(288,9076883578784056991945),(299,1085491218744918185),(300,38388006895679902000422967),(301,810742502202318983),(307,73753182904654541010378920),(308,1085491218744918212),(310,105014636109975),(322,33539064520742),(323,391858252457369607),(326,1040449725517078678),(327,105016045502636),(328,1153061706232594607),(329,119859586490514),(330,118211795779765),(331,140203907670214),(348,9076622340864987152534),(349,140200551833772),(351,1040432131183337622),(352,4685981958661636489264),(355,76774980719648480066453646),(362,1139531116745236676),(364,8523395679932774531204),(380,31133160660864922755940356),(388,9076653868810755031091),(390,1121518367436087431),(391,1080990367828877417),(398,77078245453459833969107104),(400,77380661375799826956157078),(410,70126220505421030774784055),(420,224306412503116),(426,9371756706652786171986),(427,3837341644433029382212),(433,567488191759032366),(441,9335065929974743072916),(450,3837359656632179826705),(452,38387453479846891496267846),(453,572019280922140745),(457,8560262142083443769479),(466,1035937876733272169),(471,563003284902903825),(477,33853465129440271045066768),(488,123709689569425),(507,7637744757022495850588),(508,1783487578738401321),(510,74357830281905344559308966),(516,5131977055052314879617986575712343),(518,990910679573102740),(522,34088551882774),(533,633901772937306030153258631255),(534,132504910110884),(535,8302025743298780012704),(537,999917878962077846),(540,1013428127551529110),(543,120960709206217),(555,77380440041904638860632265),(565,67294236325151776657194310137004228614),(566,46733271162933),(567,52232909922324),(568,1148555359436914863),(569,9408965512754617893036),(570,135255031472338),(574,4649007398023202455628),(575,1148553160883421371),(576,628941247698974383220416757902),(577,999917328266281095),(585,139649319157814),(587,69825297096763),(594,127006747828393),(615,8302021209458690121872),(628,17114587340),(633,113260906021007),(640,141304224686176),(650,77380661434357070224146612),(652,26106183779),(654,633902378470253120927019229237),(658,129757942939812),(661,17114325164),(663,4095641109555126394930),(664,5054916840133814157329),(670,69827377668149),(671,9002984003701568995476),(675,1071984270166769830),(677,9408979023553701355727),(710,8032148673972031706720393975250985),(717,9003002017000365564100),(738,1139527817807634633),(741,1080990367828746281),(754,9408979012007352770732),(761,1099010816069132452),(764,633902378470275652120437309614),(808,423386199232012295),(809,54432134520902),(817,98967322140813),(823,5111771407403501696462487863787688),(829,4021858624766025973828),(831,32989040255012),(838,1153060608667254972),(840,9408812373322977894598),(850,9113790571682373214409),(856,1153061708313116862),(857,1013431976714641553),(865,9335174031760842088664),(873,2804229396311381688324),(874,213856219611140),(875,216055242866692),(876,105007051849766),(877,218254266122244),(878,1121526065158439108),(879,213858904293420),(880,222652312633348),(881,224851335888900),(882,81919790981188),(883,77380661420849020725223623),(885,604184865207686417045010022532),(886,342312608973602825),(887,73753182877616450571665549),(890,3252503),(891,25994192765705135744663556),(892,3350807),(893,62871780490838325389951121),(894,83023128215684),(895,9445881521099398504638),(896,4169432591651031146543),(897,141304359002208),(899,3219749),(900,27203967239142594794635270),(902,3350821),(904,3252519),(905,37783101318059662709833774),(906,3350823),(907,216057927548972),(908,213861052039244),(909,217707194990636),(910,216060075294796),(911,222105241501740),(912,224854020571180),(913,167679415926828),(914,572024230469156911),(915,3187007),(920,563003285574426692),(923,3219781),(924,3252549),(925,3318085),(927,860244157368016937),(929,30830929165428868883472390),(930,3285319),(931,42041886295829526110229229605458706600),(933,222657145061452),(934,26643054691),(935,217709342736460),(936,27381252195),(937,490925348289396781),(938,549493036112338963),(939,3318097),(940,141303419248764),(941,633902377437140875557440299180),(942,3318111),(943,65289853454939626171441202),(944,283758665985802284),(945,3837314620635906121735),(946,27112816739),(947,75264155549540376290009168),(948,999908529421893767),(949,1085494518890438791),(956,18135842856281025699545094),(959,1085491219550249096),(960,132506252288133),(961,1044962121438535813),(962,121501739794485),(963,9445818464106941522125),(964,9445881522747256512685),(965,572024227046481959),(967,5111771407403501696466887521140868),(971,1080973873006977129),(973,8855473075661977755750),(974,1080956277666685031),(990,941361730507317316),(1002,131956832010345),(1019,68010194893611054185111712),(1030,463922444504809545),(1031,69827377741886),(1032,1153045214430691423),(1033,563009333223923780),(1034,69825297276990),(1035,13490077833),(1036,3837386676579804168214),(1037,463922444504735766),(1038,70126220757660545743331415),(1039,1153061708313116883),(1040,1153060609002791125),(1041,1153058410315129033),(1042,51682885394454),(1044,1008928926910283980),(1045,9408852906269715611798),(1046,140202229817554),(1047,1237124),(1048,557130448407167381872397394055),(1049,126456656355462),(1050,2039848),(1051,983080),(1052,1085497816552276052),(1053,141304224751712),(1054,141303955292256),(1055,4169401049959085973511),(1056,1013430876733325493),(1057,574473699433001609407595872390),(1058,508960090381090833),(1059,990861195576475732),(1060,1067415241476603952),(1061,1044962118283944007),(1062,9335174030110970544343),(1063,1153058410315186389),(1064,1013428673481703560),(1065,1139538264241840292),(1066,4169459609948582707241),(1067,1148557009912398040),(1068,549710667369995835210221011076),(1069,141295700902008),(1070,15636955176),(1071,14563311688),(1072,9003074081740625051817),(1073,1384502),(1074,442408),(1075,74357498236005668642955430),(1076,572017632124526614),(1077,120960709206197),(1079,609136625549358428167443202070),(1080,9445881522748867313852),(1081,999917878962102407),(1082,9408979022453115945148),(1083,387322213545590788),(1084,8117540287063462060180),(1085,77077839584549018143350918),(1086,30240126828564),(1088,426024),(1089,3320765255823988736044),(1090,141304223744096),(1091,8560262140434176327816),(1092,47834460618772),(1093,1013428677844189334),(1094,5172633493308612027649046307143830),(1095,1139534415481462938),(1096,77380587521269540660576461),(1097,382843355278901268),(1098,1148550411231887568),(1099,68725315903508),(1100,68725315903541),(1101,1153054010859135145),(1103,604184865207704431990792175749),(1104,68727664812085),(1105,4058752127208035762198),(1106,972894631594893460),(1107,14295408774),(1108,972888030498160785),(1109,68725181661204),(1110,270245118056177705),(1111,572024230469492830),(1112,69827377725500),(1113,9003056067342652514500),(1114,604187283280749638777602425032),(1115,8892402627796425637969),(1116,127007888842916),(1117,68723033915428),(1118,68725651243059),(1119,45633759518740),(1120,572010484829143110),(1121,508960090515644448),(1122,887266306565939270),(1123,34088551882790),(1124,9445881522749001547998),(1125,88517196365904),(1126,2292135137996457148764911801876486),(1127,2140029502323630850052),(1128,76171329727821077353693380),(1129,139100905971886),(1130,567488191758958631),(1131,77380661420846272550281435),(1132,76171182117836391251017861),(1133,572010484829167686),(1134,108308070047826),(1135,9335151507164628623561),(1136,4132561606655657492524),(1137,137997098778716),(1139,70125667467947571225436293),(1140,53332622876704),(1141,3320765255824928448516),(1142,136904701427878),(1143,69827377856604),(1144,508960090515800137),(1145,76473634987712128990462130),(1146,50583239802933),(1147,53332018872373),(1148,896286151345365074),(1149,69822679752751),(1150,1153058410315186392),(1151,140204578291884),(1152,4169401049959085973512),(1153,30240126844950),(1154,508960090515308561),(1155,414377898519330836),(1156,9335174030110164943016),(1157,563017029805252677),(1158,1747458235386396716),(1159,4132561614353581309996),(1160,3837251556495415623687),(1161,32989040254996),(1162,4058752127206357917734),(1163,563009333223923732),(1164,68725651431484),(1165,563003285440069692),(1166,9003056067342383816868),(1167,1044959372659425413),(1168,633902378027517761154866208951),(1169,436895898602676292),(1170,53332018872340),(1171,572007736318550042),(1172,8818012098225100103718),(1173,47834460635158),(1174,1044959371854258309),(1175,53332153114677),(1176,9002984002601855197205),(1177,74357239914028594649227462),(1178,69826371084375),(1179,972894631594852533),(1180,68725181440053),(1181,1148555359906676919),(1182,563000534983155732),(1183,68723033915412),(1184,69827377766453),(1185,990910679572709509),(1186,314466089897991983743042510901),(1187,1144046262788087982),(1188,127004800630824),(1189,2039860),(1190,53332153114644),(1191,7674566190327676371077),(1192,73753182904654541010337960),(1193,626471412913706087907654467752),(1194,38387490413869084560539692),(1195,75264155684704446714396840),(1196,62871669684270893737582734),(1197,7674764365755724210318),(1198,3837386689776091471910),(1199,9445881522748867059900),(1200,4058752127206894788649),(1201,69827377872990),(1202,77380144799411771631329440),(1203,9445746394417134698656),(1204,9187469459386929922181),(1205,972894630654935133),(1206,4169432575156343152648),(1207,77380144799411771899838671),(1208,31435871762645741338026025),(1209,7969930299079226622021),(1210,1035937873579024425),(1211,1099002564899086405),(1213,9076843046387410083975),(1214,1148557009174118454),(1215,9408884439714182512806),(1216,887266306565939208),(1217,38387564200843729929953321),(1218,9408852906269715513494),(1219,3837283095438514528273),(1220,463918595878494230),(1221,4058752127208035786790),(1224,70126220906302428157116551),(1225,4686017992406793510960),(1226,72845455396146612939137166),(1227,9408924968811891458255),(1228,40545916528959928319303275651009159238),(1229,79171347423305),(1230,68725181661237),(1231,1108016365787996358),(1232,131951059410985),(1233,69827377872958),(1234,77380661402831873436532908),(1235,309519165997544756919897989124),(1236,954878033323925636),(1237,9445881516150925017260),(1238,1130537662727880868),(1239,131400163344446),(1240,77380144799410672119685280),(1241,53331683287072),(1242,3136320334185749331972),(1243,4169432588350818648072),(1244,31131979875570177766735876),(1245,9445881522749001294014),(1246,752191854459879465),(1247,69825498669118),(1249,4575283472122610548780),(1250,490942942623146004),(1251,47832917008403),(1252,53332421550148),(1253,69825498669088),(1254,1153061709319692478),(1255,633902378470248625024578281678),(1256,45633893752854),(1257,1153060608063275196),(1259,4464575966839121977352),(1260,3837386691973973729321),(1261,65289669037080275546341511),(1262,68725181653069),(1263,53331481927712),(1264,40878608940755437874414784485063458950),(1265,1067415241476603984),(1266,508960089911697440),(1267,567488191557648428),(1268,567488191758975020),(1269,8818584112558756855958),(1270,972895730905170070),(1271,68725651243067),(1272,8389361723),(1273,9408965508355497582782),(1274,69827176046639),(1275,2039862),(1276,4132331908230449299472),(1277,468430989786751023),(1278,9408979023553701462238),(1279,1153061709319749686),(1281,9408979020803647135934),(1282,8389304373),(1283,3837386676580274069545),(1284,30239858483222),(1285,247725470584791078),(1286,68725651152941),(1287,14967038078),(1288,468430992672219143),(1289,9408974517205159870566),(1290,3837386691975651647561),(1291,1153039710563565622),(1292,1135029716073300092),(1294,77380661380308928101482672),(1298,141295700902000),(1299,130857387614409),(1300,1148550411634532553),(1301,9445872513900345000045),(1302,4685909895568966672416),(1303,468396903785209861),(1304,631425591586668718407550746814),(1305,139103053717710),(1306,9076766462650871070886),(1307,972895723387936791),(1309,69826370846779),(1310,1130507972356915350),(1312,14429642806),(1314,68725651497020),(1315,9408947493957323702462),(1316,50583642480708),(1317,9335151509363249086651),(1318,116004651442244),(1319,119861063303365),(1320,138553499295951),(1323,887284450118410310),(1324,9408961006405741690977),(1325,1824027674583752780),(1326,1783495277937418316),(1327,1121517267924459668),(1328,1004420927826411592),(1329,38085258954455229361668140),(1330,14967038156),(1332,77078245480477032680317118),(1333,9076798001593969074199),(1334,981902929958609095),(1335,8523395679932774949014),(1336,609136625549358428175966994566),(1337,4868352776762703437359035465203848),(1338,8560262142083443769477),(1339,3837386668332997222436),(1340,9445881522748665798861),(1341,6493974569610130817159),(1342,1144046262788169902),(1343,33853944681730844303654916),(1344,2271899774345981467347977513771069),(1345,4706088535477877643381044008779910),(1346,463901001544548359),(1347,468430992672694351),(1348,1148538315999994054),(1349,42374132388109497791028127430919815206),(1350,1076486768202145926),(1351,436900845800652817),(1352,9335178535360469369020),(1353,1121523314298577031),(1354,40878426359450087458638502489129926804),(1355,1085495067304034468),(1356,9076798002144061571255),(1357,122602056810576),(1358,110510717608068),(1359,4990042280206309504225034221305990),(1360,572019281996005438),(1361,2213848004916915896326),(1362,135805256892580),(1363,1148553159809392751),(1364,9003096603038974386349),(1365,8302025743848468717728),(1366,7969714098256210960517),(1367,136905037242564),(1368,9076770979996407218326),(1369,120960574890165),(1371,136905171460193),(1372,572024230469419087),(1373,14295834771),(1374,1148557009912316094),(1375,1013430876733325513),(1376,1013430876733251732),(1377,9224480056519031406770),(1378,463901001544704022),(1379,122610379243724),(1380,9371981909726180876393),(1381,549493036112338997),(1382,1040442028197036164),(1383,222105442885678),(1384,74357719601440902302261449),(1385,9408884439714182586569),(1386,9445881521099398504670),(1387,17114521813),(1390,9445881514501254799550),(1391,9445881516150522241214),(1392,972891882211819653),(1393,534838459538758675960630394948),(1394,8191295734861366821014),(1395,8523368657784919343254),(1396,8560239617486827618436),(1397,1153061708313141311),(1398,70126220906306276448305288),(1400,2140029502325107499012),(1402,76473118397796776538341508),(1403,9076770979996205965462),(1404,1121518367436087446),(1405,9002984002601856114836),(1406,1148554809748234456),(1407,9445854496203099398360),(1408,1080956828496298056),(1409,8302007727800557535380),(1410,9076798002144061571207),(1411,9187577559523157352663),(1412,140754200355032),(1413,1139528917520589001),(1414,9002997515050206584980),(1415,70126220906298579530875015),(1417,1130525566757953671),(1418,123709488177287),(1419,68723168157716),(1420,572025879736934462),(1421,77380661308244735987212496),(1422,8560307184677793996933),(1423,127008023060627),(1424,572019281996046430),(1427,1153061706366836926),(1428,9076798003793396162695),(1429,9408979023553500029150),(1430,9003074085041173340361),(1431,65289927291497307614773383),(1433,1108005919353659542),(1434,9076798003793396162710),(1436,72846340934460285912645768),(1437,9335151503864080212132),(1438,7932955736241568268438),(1439,140204713058524),(1440,8560262142083443753129),(1442,1148557009039925461),(1443,442420),(1444,9408911461862038323398),(1445,38386715538020300621275180),(1446,127006882062505),(1447,1842018980395655174),(1448,123709689569481),(1450,77380587633871626241040558),(1451,67103426629303556386209934),(1452,563017029805056045),(1453,8191286718314249896081),(1454,1013431976379072695),(1455,1764713253186827332293595865694212),(1456,563000534513369133),(1458,391858251249369095),(1459,32989308690452),(1460,129757941899301),(1461,8301971678658546483336),(1462,1139534415213011125),(1463,1139538264241643693),(1464,118211795820692),(1466,4021858626415561875526),(1467,9335151507163621990601),(1468,9261373532570748764310),(1469,631423777755100336306609701014),(1470,572025879535558743),(1471,563003285574426644),(1473,270245118055981061),(1474,604184865207704434192567271560),(1476,1148554810352263394),(1477,1139548160853287132),(1478,1148557009979580604),(1479,68723436593188),(1480,51682885427219),(1481,9445746396616225054880),(1483,114905475432480),(1487,4058752127208774099017),(1489,54432000286740),(1490,14429642884),(1491,4649011904371877331020),(1493,47832447107091),(1494,563017029335531597),(1495,13503584176538181550119),(1499,563003286044188752),(1500,9408852905719624155286),(1501,508963937866604583),(1502,1139534415213011140),(1503,307043285955930541509908742220),(1504,10256777048639016419346),(1505,18135842874295424141901830),(1506,999917878961578119),(1507,30830486416546749686530052),(1509,38386900045993434027507756),(1511,9445872513900345000109),(1512,53332622811168),(1513,83019436843090),(1514,138549807513654),(1516,8892402627796626940069),(1520,4058752127205888040982),(1521,4686022496006420889679),(1522,572004986935435337),(1523,12685050031),(1524,1783478785128718412),(1527,8744770122914773704864),(1530,990909029500354708),(1531,120960574890117),(1532,4990062091780815668180820811907206),(1533,130857387352233),(1534,563003285440184340),(1535,963883583378350217),(1537,459421593857802316),(1538,463904850171043881),(1542,463901001746030614),(1544,1012666387416795292665098059782),(1545,1071984270166507591),(1547,549493036447842323),(1548,1787996129121157170),(1551,572008833883758630),(1552,123709488275639),(1553,179771359150084),(1554,77077913403062607148753104),(1555,68726725238869),(1557,201764276387884),(1558,69827377856572),(1560,4685981954812607651913),(1561,1035941177416278159),(1562,382836208453361669),(1563,572024229798355023),(1564,8302025743299115614368),(1565,68725584339012),(1568,3837206520499544596488),(1569,143617668984422448746939432964),(1570,68726725271643),(1571,68726724976693),(1573,27203708975711765798461486),(1574,508967238012370989),(1575,436895898468458528),(1576,4612235519711716900941),(1577,468426593351049284),(1578,887266307572621385),(1579,1787949394239234054),(1580,563017029469773901),(1581,135256373731543),(1582,752161617890566214),(1583,554003234286264358),(1584,4685981958661636603942),(1585,4169432579004298559535),(1586,14647106637931078631428),(1588,563017030140862524),(1590,7933005268139679858836),(1591,1139540463667921060),(1592,91813382119477),(1593,14647097629632178044934),(1596,468412297619251205),(1598,15089828495700107870212),(1600,633902377325937933076073472041),(1601,572025878461669447),(1602,572025877991931983),(1604,68725584339004),(1609,626471413061253009550160543838),(1610,68726724984891),(1615,563000536124137532),(1618,1482806),(1621,1819484489450373164),(1624,1013420427144495249),(1628,1837538475210555468),(1629,468400752277233669),(1631,4021858607171692167176)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2601304,get4 s2601304 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2601304 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f1a0eac1d50455 0xabc4648c050c86 0x75404d8b270722 0x1e34274808513fe) (w 0x9145f38351027e 0x12dc257813d0252 0x1f3c25b84af0442 0x1e5421581c1022a)) (q (w 0x214115895a8137 0xedc1a8878d0522 0x45628383a10f92 0x2144ac82bd164d) (w 0xa443c6822b037a 0x45409e8351027e 0x21c42ce859f0252 0x199434584af0912))) (q (q (w 0x26e3e7809b0c66 0x2a84457828b0569 0x270c3008ab8822b 0x75c247810b0496) (w 0x706263849f023e 0xd420ebc6551455 0xb5419c800f0606 0x1d455d840917ee)) (q (w 0x1efc16d80a910be 0x12241d082218f1a 0x230c2818505120a 0xe641a84281898e) (w 0xb542048339013a 0x217c1d082db00ea 0x1e3461884ff0f7e 0x2f9c0ea813f0382)))) (q (q (q (w 0x131c0548671048a 0x157c140813d0532 0x4a404d87950f92 0x59430c854c8383) (w 0xcbc1648c110826 0x1f1c36d851b00b2 0xba417782f10b4a 0x26645df874f0692)) (q (w 0x123c55987bf0716 0x33c27f8489093e 0x2f4a0eac4c71722 0x4c4454828b87c2) (w 0x3292148c7bf10be 0x33c14883b103aa 0x7043d3813f0f1a 0x131c31980a90ce2))) (q (q (w 0x1e543e482810abe 0x20320e0c09b0252 0x166a140c8af0bfe 0x91c0e442b585b6) (w 0x146263821f00a2 0x1f1c2d2856b15a1 0x199c457869d06a2 0x274c2ce86150caa)) (q (w 0x1efc244868d0d16 0x7520e4c8c30a06 0x1e9c06781310762 0x1f1c0c187b300a2) (w 0x195433488af037a 0x1a34345859f0c3e 0x131c31980a90ce2 0x1ec14840518abe))))) (q (q (q (q (w 0x1efc3c68075010a 0x30c41a883a1076e 0x122425784b709fe 0x72409e80a900a2) (w 0x1e543e48633098e 0x146094809b0382 0x26e45781d71325 0x2dc05e81710dc5)) (q (w 0x270c0a6810b033a 0x24d42f383590692 0x2f82094c5a71326 0x1443e241838b4e) (w 0x7061d689b280a3 0x1164207828b0281 0x48408f824e8283 0x7565c88c7c8393))) (q (q (w 0x1b8c0ea8825007d 0x127c27f41d79722 0x20c4ca421f875a 0x2a840f681148517) (w 0x2fdc57a411598c2 0x148434082db1566 0x2e0c55142bd8a36 0x181c1f58acf0db6)) (q (w 0x203440d816b0076 0x16942fa43ad92ba 0x146c0ed82671926 0x102a0edc5930ace) (w 0xb6c2bd8bf715d2 0x1f1c1d687bf10be 0x18cc05487a703b6 0x19c42eb8a25098e)))) (q (q (q (w 0x32920edc4f500a2 0x2894263895d02de 0x67c12e88688827 0x75c15980590b6a) (w 0x52c65284c7066a 0x104c3e385670be6 0x1ddc0ed8ab30f7e 0x1c743a783490e96)) (q (w 0x164c3ca86331396 0xe842818489145a 0x175c51284c70a0a 0x76e27a80510ce2) (w 0x10ae34e81f50b69 0x1d0a232c5ff102a 0x11de2108423007a 0x1f2446183b70441))) (q (q (w 0x140c28284890742 0xc9c02c82d289fb 0x270a2cdc3b11202 0x16d608c85b9035e) (w 0x1cd43bb859b05de 0xec45df87190e3a 0x2d456789128b73 0xb6c559840d0f4e)) (q (w 0x1b3c3df885f12fa 0x2efc24485a50b56 0x12fc27a864f0a0e 0x2a42638a250b72) (w 0x1314260874b0ce2 0x315c0ce45cd89fa 0x5bc2ee8bab13ae 0xba43d9896102ea)))))) (q (q (q (q (q (w 0x1d40a18339063a 0x217c3c6866505b6 0xe841db86cf0f7e 0x13d4327852d0b9a) (w 0x131c51285b9097e 0x13043a786710152 0x2efa2e6c4fd098a 0x15ac1a045b58b6a)) (q (w 0x1f1c16d80750be3 0xedc3df885f0f1a 0x1ddc2e685b50742 0x130451285b90e3a) (w 0x2a427e84c7098a 0x13d402881db0ce2 0x70451241db8f2a 0x19c40ed8bd1098e))) (q (q (w 0xaf20e0c4f500a2 0x18cc3cb879b05b6 0x2cb43e341db8a9e 0xaf631985930f7e) (w 0x153c2ac856303b6 0x13d402887950382 0x149428d85848383 0xb242c3814b0a52)) (q (w 0x16c4c385e90346 0x4620d1c31b0432 0x17a43bb81950a6e 0x16402b835d0dae) (w 0xfac20c8901064e 0x76e26284c70c06 0x59c0c983630491 0x64e117826104c6)))) (q (q (q (w 0xa2412480c50255 0xfe411a828504be 0x35436a86db0de2 0x1dec23240c58bd2) (w 0x104c4cc82eb0e96 0x127c12587a7019e 0x13fc2448121023e 0x4ae1f48607144a)) (q (w 0x119420983ad0f4d 0xe8c3a5874f0ef6 0x28941f4812b0752 0x1e9c0eb8ca48257) (w 0x127c0e480590692 0xa2627f832f091e 0x20743d9825d0669 0xa24191819f02ca))) (q (q (w 0x17cc290814b0592 0x108c3e385670a36 0x4ac5f28421101a 0x1f242c987c9144a) (w 0x13d402886330ce2 0x1cd2095c7950382 0xfac02c80570daa 0xbac21089010b36)) (q (w 0x13fc10f848f0b72 0x175c36786930762 0x193c05486710256 0x4ae3ca84f500a2) (w 0x5bc2f481970189 0x16402b835f06ba 0xc7448083270f66 0x1f3c29682ef1312))))) (q (q (q (q (w 0x59460841978bae 0x16943be854d12fa 0x28941ae85e10232 0x6f208cc6430ce2) (w 0x161c2cf85e1154e 0xa2633284710c86 0xd4404485c717f1 0x1e9c469868f095e)) (q (w 0x190c31982550326 0x64e3e7866508e2 0x27c34781e10379 0xf6c10784af0222) (w 0x171c09a85e706a2 0x25f407182c30b4a 0x26dc02981930f66 0xba420f82f10232))) (q (q (w 0x68c3c683530636 0x146c319864f0bae 0x65c3e3828908e2 0x13042dc866503b6) (w 0x4f43ca84c509f2 0x131c51287cf0152 0x13ec27a80510ce2 0x64e09584bf0382)) (q (w 0x52c0ca80c512f9 0x148429485e90a76 0xb241af835d0232 0xc9c212805900ae) (w 0x146c14481931202 0x4f431981970f8e 0x1f3c33284f9097e 0x131426085b903b6)))) (q (q (q (w 0x19c42638a250152 0x70427d84f500a2 0xd42062c7950256 0x7240e981dd07ee) (w 0x188c3d381630b8a 0x14840a5802d019e 0x85411e859305aa 0x217c3e482db0af6)) (q (w 0x19c451284c70f7e 0x13d402886330152 0xd4208cc0c50382 0x1022095c3cd0782) (w 0x19418e84e9079a 0x334007882f04fe 0x2a43278291019e 0x19943df8abb05b6))) (q (q (w 0x4e4161827e80cb 0x2acc007882f00fe 0x14a20c9cabb17ee 0x3c09880290c46) (w 0x214044809900f6 0x12dc34083510782 0x1d403284bf0326 0x4f4319813f0f1a)) (q (w 0x13d4028864f0d9e 0x1efc16d82d51576 0x4642eb80a910be 0x1f22014c0c50382) (w 0x157c2ac8563057a 0xa6014854f0f2a 0x2fd2032c2f9178d 0x47c489409985b6))))))) (q (q (q (q (q (q (w 0x46627f80c58242 0x1472090c8c30762 0x4c605487cf10be 0xfc1d383e900c9) (w 0x13fc21184270022 0x1224069882f045e 0x6440a088a91102 0xd02008c7bf1722)) (q (w 0x2740d482230056 0x1fc27f83a101ce 0x3243d3800f018a 0x87c00880cf019a) (w 0x217c3e4878d00ee 0x4609e813f0f7e 0x2f40ff82b3159d 0x75c42387a7128a))) (q (q (w 0x164c13c874b0692 0x230c5e880a90ce2 0x123c24485050746 0x18cc3e4802b8a06) (w 0x2d2a032c0291186 0x251435189350542 0x17ec2fa8a250b4a 0x13fc1d083a90746)) (q (w 0x1e343d38229018a 0x175c2be859304f2 0x19409f80290ce2 0x1f24090888080cb) (w 0x196014819100ca 0x194073c8630051 0x48613a87b880cb 0x1efc42f82db1681)))) (q (q (q (w 0x16041a041418afa 0x1f5c16d84590327 0x122411041959602 0x19428283a10a06) (w 0x116403b8192832f 0xedc0cb419385b6 0x1940548141032a 0x65e01485050742)) (q (w 0x5041d081190f4d 0x19401480a904f2 0x2a40cb8011032e 0x218c03280290c66) (w 0x9e43d340118052 0x46606a8c6480cb 0x147414784070129 0x28943e7851510e2))) (q (q (w 0x18cc0548671108e 0x175c12284c70052 0x6a600881978b26 0xcb4193801705a5) (w 0xbbc5d782628383 0x1ddc5df81c1083e 0x131c5f4871d0e72 0x7261d884c1098a)) (q (w 0x59428d856d12fd 0x107c17782630f8e 0x7241ad832705d2 0x19c43e483b10a0e) (w 0x277c0e441d38152 0x2a433881d3100a 0xa411781a9098e 0x6a601480650022))))) (q (q (q (q (w 0x74e0e0873917d1 0x27fa0ebc32706b6 0x277c5df41db8d72 0x190c2a181dd8b4a) (w 0x19c43db851b0ada 0x77449d41e18762 0x75c17482ef03c2 0x131405486710a0e)) (q (w 0x4841d886650982 0x6a400884bf03b6 0x131c24941218052 0x4401481a90242) (w 0x1b5c1f581268243 0x17a4047805d0dd2 0x65c3e481c906ba 0x5d4193832d002e))) (q (q (w 0x644054867105de 0x4409084fb0052 0x107c437405d845e 0xa24290408f85d2) (w 0x1f2404783270592 0x146c2b681a50c86 0xa4319805d0f8e 0x4409084fb097e)) (q (w 0x1f3c0148065045e 0x460738011098e 0xad202ec6b90261 0xe34244835116ee) (w 0xe8416a833d0a0e 0x217403b819305b6 0x18cc05487bf10be 0x19601480110322)))) (q (q (q (w 0xb6c3c682d50255 0x1efc42f813f0326 0x4401480a900ca 0x19600c81528023) (w 0x652047c2e90a71 0x39e2ab8551172e 0xefc1e582d506a1 0x217c3df814105b6)) (q (w 0x155c01480a901ce 0x1743e740e78022 0x39c26387a70f92 0x17600885510aae) (w 0x2aec16d8acd0679 0x39e3c1845900ee 0x1efa090c1a50051 0x39e2a7855d01ce))) (q (q (w 0x131c01486330055 0xcfc23288f88057 0x1efc23580770ef6 0x2f441d0802b10be) (w 0x28b401f85050a06 0x1f2409087cf098e 0x1f1c3d9822f01ce 0xa4054805d0f4e)) (q (w 0xa2015c0110a9e 0x1f22015c02b04f2 0x155c3df403f81ce 0xd42073c01100bb) (w 0x64c2e282d5077e 0x148431182db08b2 0x18cc3e380e705b6 0xa42c980110a9e)))))) (q (q (q (q (q (w 0x21f408e824881cf 0x17cc0a587a7045e 0xac13c86330b26 0xae3d980e70052) (w 0xe341a88b770b89 0x1dc0c982d5067a 0x39e16d863308b2 0x153c0148121861e)) (q (w 0xa401f802b0022 0x482008c02b0022 0x1743e3402b8a9e 0x4413a8028807f) (w 0x1ffc2ab87dc8023 0x1eac2ab87a88053 0x1f242a887c680bb 0x4428080508243))) (q (q (w 0x443e240518206 0x197c10b81b48207 0x22bc04d811502d6 0x17941a8409b98c2) (w 0x21d43c4859d0eb6 0x4562598633168a 0x4543e788110501 0x1f243df84b308aa)) (q (w 0x49e08180510f8e 0x2c741d088c515e9 0x145c22a81450a1a 0xbbc14084bf173e) (w 0x1f1c3e487bf0b4e 0x1e5c0088127110a 0x12cc32780510b0a 0x2584652412b8206)))) (q (q (q (w 0x1f243df85a705de 0x49c44287950f8e 0x1443cb80110256 0x4ae2d28aea824f) (w 0x2a1a098c0cd15d1 0x4a42f384cd1642 0x46c04d41298b4e 0x17841d0850b097e)) (q (w 0x161c08a87cf0b4e 0x11443ce86330d0e 0x1f242598abf0c3e 0x1245b5878c8137) (w 0x4a419c820f0432 0x3c3d3806916a2 0x26c4428bf71566 0x1e7400886710f92))) (q (q (w 0xfc422882db05aa 0x1e5408184b3157e 0x9ba028c051024e 0x1443e3409b81e2) (w 0x49e4e8898880a3 0x221408181150f9d 0x160407341298022 0x228c12e85388283)) (q (w 0x140405241958b4e 0xbbc0ca87c8832f 0x1440cb81410f7e 0x65608181290022) (w 0x6560ca886300a1 0x1a7c2fe8b9f0f7d 0x65c0a087c90b4e 0x40c0ca801100a2))))) (q (q (q (q (w 0x1b1c05241298252 0x29407387d2814b 0x4a42a7802b0aae 0xae3e3801100a2) (w 0x452028c1870135 0xac00880450e06 0x36428f868e8023 0x3c1a8818511a6)) (q (w 0xfc41f782e105ca 0xdcc30c861f0c4e 0x19c422a80cf1082 0x914259851b0c66) (w 0x4601581030022 0xae0b082e50a51 0x8142a083970ba1 0x1ac430f8a3d0876))) (q (q (w 0x10c2022c6470d5e 0x2c2204dc4db088a 0x156429940a58d7e 0x4562bc884c8207) (w 0x10c2094c5bd133d 0x293c20541418c22 0x61e45f8400830b 0xd2c1e585d517b1)) (q (w 0x59c6214195836e 0x1b6c24a874e832f 0x1034098840a834b 0x1384572850c8263) (w 0x1f943bf87da8353 0xd742c741b58fea 0x2a1c1be86528393 0x150c027818883af)))) (q (q (q (w 0x1aec4e741db8a8a 0xccc496800e83bb 0x20841ee41e1962a 0x2afc0ffc34d069e) (w 0x7841564215895a 0x182c30b868b179e 0x43c0888b350866 0x143c333888f025a)) (q (w 0x8520f0c4ad0a16 0xf7210fc7e307de 0x1fb40f082219716 0xd341a7821f0152) (w 0x143c0a3850b0cce 0xd3c11041e1895a 0x87e33384ad069a 0x87c41186410f85))) (q (q (w 0xf740ff8838843f 0x7fe338834d069e 0x208c30c82150f81 0x1a1c10f80a903fe) (w 0x142c33381e10c56 0x786256850f028e 0x7fe05480110f81 0x2cd45528161001d)) (q (w 0x2c5421983310666 0x142c0f081ff0f86 0x444156812d021e 0x1a2c34381e30a1e) (w 0xd3c1108667095a 0x142c2878147069a 0x1f0a088c667095a 0x7840ff8111111e)))))))) (q (q (q (q (q (q (q (w 0x2c1418a41118c62 0x51e00887c2825b 0x6820f0c04f04dd 0x54a0b4c16913ea) (w 0x188c2a641538542 0x2caa0f1c6490862 0xe341a841ff8c8a 0x87e2698110842b)) (q (w 0x26a0a0c60b0281 0xa9c4f4409b8c8a 0x171c1858b488443 0x258c42584208447) (w 0x1a3c33286ce847b 0x13c09242498d1a 0xa8c456425d852e 0x184c3138afa84df))) (q (q (w 0xa3e3648b088513 0x68a148c0030f85 0x1dd42c841a3876a 0x131c14042bd8e42) (w 0xbae2b4852685ab 0xbc607c85a516f9 0x27c433c86590e25 0x132c40642f98942)) (q (w 0x1adc2fc433187d2 0x164c0e843358c7a 0xd361ad835683a3 0x21420ffc4db03fd) (w 0x16742944357816a 0xdce3328b8c86bf 0x8bc05d80c30ded 0xe641ce8b7a875b)))) (q (q (q (w 0x9fa1dac1390c8a 0x2ec63943cd98da 0xfde1f3840087bb 0xe6409940bb8176) (w 0x2a3a103c433040e 0x246420043f9827e 0x102607a8b3c880f 0x28ea10dc7230435)) (q (w 0x1624409440d8562 0xf8420144138596 0x15140d589468833 0x18fc316856911da) (w 0x109e1b2850e8357 0x222a228c4ab0a1d 0x10ea232c44901ca 0x122445e446b89de))) (q (q (w 0x104e2518412891f 0x15242a182050ba5 0x46e2aa811a893f 0x25aa251c57514e1) (w 0x18fc25144f9816a 0xfa462284208947 0xec426084fe89f7 0x13840a2808889fb)) (q (w 0x14562ff84248a1f 0x44228ec5611001 0x22cc46841118d76 0x8c19d451f866e) (w 0x14840ef836702c6 0xa9c33b433b91a2 0x104229dc7210e26 0x26744054411819a))))) (q (q (q (q (w 0x4a22a6c0a907c6 0x2ba455f41298616 0x2b04016857f05b6 0x164616d8ae8805b) (w 0x22922cdc2a50385 0xe6c21945918b22 0x134427f439b872e 0x1924185893289a3)) (q (w 0x16e625889b08b6b 0x1736153858b0cf9 0x141c281837d0771 0x1d3c0d28a448773) (w 0x17562698b348ba3 0xbae316851b05d5 0x10422f2c4e7149d 0x17c418c42dd85ba))) (q (q (w 0x2872208c00900e2 0x277428345f18d82 0x37c21b45f98932 0x2ae0558b708ca7) (w 0x10ca32fc2e11605 0x2e4c28580fb071a 0x6dc0ed40fb89b2 0xb665d282d88cc3)) (q (w 0x2e22334c3c301b9 0x1192307caff0c1e 0xcaa340c96105d2 0xc4407b468d85e6) (w 0x8b6316822c81ef 0x17a22f2c4ed0bc9 0x4a210bc561042e 0x16540e541298c92)))) (q (q (q (w 0x1a7e25086748d33 0x1a8e5448b290629 0x1ba607a864d0875 0x1bc63d4855d0f59) (w 0xc4a37bc64d1531 0x12ea381c29704ba 0xef425d471986ca 0x98a1dec36506a2)) (q (w 0x12ee30383e7032e 0x4ca391c0e51669 0x207c348473380fe 0x1c8a3a0c391071a) (w 0x72a391c641089e 0x1ce40e047438b2e 0x1dee5088a848eb7 0x23aa3bfc9bd0a45))) (q (q (w 0x39445447838036 0x10c417485328f13 0x15223d5c3e10c06 0xc1428d856b040a) (w 0x8162e785d30c92 0x27f20eec4db03b9 0x173e2e084eb0c8a 0x55416780190805)) (q (w 0x1eb616589228807 0x1a82094c5670251 0xe0c193442b8856 0xe0e26483a30d3a) (w 0xc9c197803905f9 0x13241d184fe85fb 0x1f4e1888ae68d43 0xc3618686fd15f1)))))) (q (q (q (q (q (w 0x121a37ec4b106a1 0xb4a017c40b005e 0x1ae453c44878e72 0x2d5410488c88e73) (w 0x297a3ebc6650d5e 0xfb42208969061a 0x75e1bd81d6861b 0xdee1f483eb1199)) (q (w 0x30aa1f5c6ef06ed 0x203c215849703ea 0x125e32b84cb126a 0x189c1748c5d1469) (w 0x1bbe07a84350866 0xe56189839514d1 0x23ca3f1c6391551 0xb8c1af47e587e6))) (q (q (w 0xd7e31c816106a2 0x18e40ae82ab04a5 0x14632580508fdb 0x1ffe31c815d1675) (w 0x1f62402ca050f99 0x14763cb879f0a3a 0x2aba1bbc66306ed 0x1d0a1bac37506de)) (q (w 0x58a331c63705b6 0x90419b87438822 0x146c45c82db0cc6 0xf2c1a0433788b2) (w 0x72c01881d08797 0x15ec63740318b26 0x18dc56146638b26 0x9840bb82628f2f)))) (q (q (q (w 0x1f662ea83d082ef 0x1b8447782cd0cf5 0x16cc4aa871f069a 0x8d42978092859b) (w 0x49c26582cd0836 0x5d4177880f138e 0x20341f482cc8127 0x24c158869b1722)) (q (w 0x2dd2049c2ef02ea 0x49e1a688ef06b2 0x203c158c1f512c5 0x11c1018188859b) (w 0x150c2a3839f0c96 0x19ee3ce879a8a5f 0x183a361c62b0d85 0x1354088460f8d7a))) (q (q (w 0x139e27387228223 0x115a35ec63111bd 0x18dc15a44578c5e 0xae31c802a856b) (w 0x1d02329c3f50ca5 0x13c41da472389d6 0x3ee22480fa876b 0x20c20d5c51b0355)) (q (w 0x18dc09840f181e2 0x1d0657b8a948263 0x60a3a3c62d0e8d 0x15842c641838aaa) (w 0x68e0c881a28b1b 0x1e6e3ed85570ff9 0x1eda3cec3d50be1 0x1e52408c7b50aae))))) (q (q (q (q (w 0x207600187c90abe 0xffc10882c901fd 0xf8c44b84a7016a 0x3fe40e80030a9e) (w 0x2a407f82790f5d 0x5140548805103a 0x34c0a2821081ff 0xb24444892b016a)) (q (w 0x3fc12b807905d2 0x34c18486088423 0x195c4d1892b055e 0xddc216430987c6) (w 0x1e0c20043778b2a 0x2076253878387fe 0x2222410c5870395 0x2a43e648238182))) (q (q (w 0x1384180852e904b 0x1a62297c3d50b7a 0xc6c40e482785ae 0xf8c642865718b2) (w 0x309c0e784969063 0x209464288311912 0x14b407f85d707c6 0x309c5408a489073)) (q (w 0xf8c1a284911912 0x153c2978350868b 0x84428d80ff0006 0x15140fc81da8a5f) (w 0x26743d848478bea 0x18e442385bb1016 0x14bc2ca88270c16 0xc2a783e30152)))) (q (q (q (w 0x84428d80ff07aa 0x16ec612452f9072 0x16541bb848906aa 0x192c120835105ae) (w 0x153c1f1852f04e6 0x146c07f83d50006 0x235a108c8390422 0x1ec2120c6c10cd6)) (q (w 0x32c42674355940a 0x1ec4063882f028a 0x1e043b5800f133a 0x904054880b07c6) (w 0x84641c80ff0422 0x202c03c82c900f9 0xf8c05480031592 0xd5c444407d81fe))) (q (q (w 0x1e418c82c9009a 0x105c22f807704ae 0x321440e425781fe 0x20c21abc65718b2) (w 0x15643fe437788ce 0xc12b83770f42 0x1f41a782110152 0x26743d3407d8422)) (q (w 0x1f1c2ac879504f2 0xdde10883e30006 0x1ff42ac889b0f41 0x84400180a906ee) (w 0x1f603e80ff0d82 0x12f215dc2bb1349 0x95c0a28aab0696 0x1e8403e83fb08be))))))) (q (q (q (q (q (q (w 0xc10887fd0ab2 0x191c15d407d8152 0xaee253807c84af 0x2eb432b88951591) (w 0x1a418c83790f06 0xb2403c82691672 0x105c1a282bb07fe 0x175c18d854f07c6)) (q (w 0x1f410880ff07aa 0x1e0a03cc00308be 0x7e42a2407d98b2 0x3fe321861d11fe) (w 0x16ec120866903b1 0x1aba0fcc6c10a9e 0x6b40c7883304d6 0xd44012866b09aa))) (q (q (w 0xf0c1e782e70012 0x165c04a81570bf6 0x6dc0fc83a5044a 0x95a04ac6c10a9e) (w 0x1e404a86c109c6 0x26aa0c7c3fb0006 0x14ac35841ad8d82 0xfec04a84e30d82)) (q (w 0x14aa0fcc00300f2 0xc03c83fb012a 0x174060887c8423 0xe94112c14b02b2) (w 0x2540d6818f1022 0xc03c84e307f6 0x17ac0048a8284af 0x2a9429182e7004a)))) (q (q (q (w 0x2694305861704ae 0x63c360854f0422 0x25427181ad074a 0x170c03c800307f6) (w 0x514288402583f2 0x138c01286c1079e 0xdac112852483f3 0x2044012859503f2)) (q (w 0x63c27181ad074a 0xc2a783fb012a 0x1574401402580f2 0x237425240958fb6) (w 0x193c28e8a050de2 0x25604a84a7061e 0x1e401280a907c6 0x300c30440258006))) (q (q (w 0xc0548094831f 0x564375409587c6 0x6b628d8639094a 0x192c17485a50611) (w 0x22220fccb4d17f6 0x1ed41a48709169e 0x316464284cb03f2 0xc2a783e3047a)) (q (w 0x2f5411986050c02 0x8460c080350152 0x8f4112c4cb0e95 0x3164304876517ca) (w 0x9d43da87bb0cae 0xf8c05484930422 0x60429680030a9e 0x8f464282248423))))) (q (q (q (q (w 0x195c62c86090eca 0x14b4001854f07c6 0x1410e8888844b 0x2f94117871500be) (w 0xb2c411421d87c6 0x2b2c32e834904af 0xf8c5f2821d0ea2 0x1e43ed8191006a)) (q (w 0x60429682250152 0x1e40128211045e 0x2222108c0250a9a 0x8dc3718709017e) (w 0xd243b281f90f4a 0x2f94265874b031e 0x1ea432b8c59047a 0x6b410887b10f5e))) (q (q (w 0xf8c05483fb0302 0x1e401280030a9e 0x6b601a80090a5a 0x7e63ca85630f7d) (w 0x8463ed85630f41 0x1e40d681f90005 0x10ac2658348835b 0x73c48641f98efa)) (q (w 0x2e447786790daa 0x89632b84a7017e 0x24ac0c780a70e11 0x2224200831f0922) (w 0x8f60018c5907c6 0xa1c001856310c9 0xd141ab426987c6 0xf8c134826b8fba)))) (q (q (q (w 0x1e401280950bae 0x321432b823c84d3 0x9e41aa423d87c6 0xc2b180250f46) (w 0x896112823c8577 0x195c62c852d0bae 0xaec03c809504d2 0x2542eb83e304d6)) (q (w 0x7e211ec079004a 0x1ebc10e82571972 0x14b404a85d704f2 0x944058be50ac6) (w 0x8440bf87bb050e 0xc2a7851b082e 0x8f43ed83e3035a 0x8920bfc0790152))) (q (q (w 0xf8c32b8c59050e 0x5fc01480a90f36 0x2542eb80030aae 0x1720d6c079004a) (w 0x6b44088271140a 0x1e4054879b074a 0x207202ec17f0006 0x3164642805d068a)) (q (w 0x5fc014879b0cae 0x1e401280950bae 0x9600180a907c6 0xa8c61681cd0cfd) (w 0xd2432b853a8053 0x1964234867880bb 0x2561d48c4e80f3 0x1f040bfc0250f85)))))) (q (q (q (q (q (w 0x6720fcc7cb035b 0xdfc0bd42119416 0x13fc4aa81f50bb2 0x219a0bdc80f12c6) (w 0x876324851b0ad6 0x5840ac89a9108d 0x17cc28d86490a86 0x89631c85670396)) (q (w 0x259a11ec579160d 0x320a12bc4dd084e 0x47c45842698702 0xdf44b1411f823a) (w 0x7d429c426b86fe 0x135c22841ed83da 0x9e626e830c84e3 0x2aba096c12d0281))) (q (q (w 0x20f4584428786e2 0xb9e189849e8577 0xc262ac816f1031 0xc7e1f784ab157d) (w 0x1e221aac44d14dd 0x1342404357889a 0xe5c04382090626 0x243c74087928e)) (q (w 0x146c24f8a710696 0xc4e1898a708413 0xcea1bbc14f0dc5 0x18dc28d88b905b6) (w 0xfbc25588408677 0xf941f3870886fb 0x20aa1bfc4050802 0x37e22480df07ea)))) (q (q (q (w 0x2f0215ec2cb0579 0xf9c1a48b4b0df2 0x22c21d2c60707ca 0x12344938503022e) (w 0x131c1664117898e 0x11460b58536884f 0x119e2d5816b0a69 0x8f20e2c2270389)) (q (w 0x184409642278c5a 0x2ffc4bd8a70825b 0x77c1b38742847b 0xbac55788d10a3e) (w 0x12062bf88fc88d3 0x309a1d1c3a30a09 0x12463ba83490b1e 0x2d72249c6370be5))) (q (q (w 0x3c2252c30b09b2 0x3d402240f18292 0x133e33286d0808b 0xd2226bc6130d1d) (w 0xd6433a41d783ae 0x14da1acc49d09fe 0xf84301826314d6 0x2d41ab45038c0e)) (q (w 0x85e2c5821686af 0x1c2219dc56b0675 0x131427f451d9422 0x71c10d451f874e) (w 0x30ca0e3c5e10bce 0xe3c044421b8732 0x27404b836907b6 0x842044c07f00c2))))) (q (q (q (q (w 0x137c4b2409782ce 0x8461ad890a813b 0xd6e28d85670fc5 0xda6321866b0d5d) (w 0x9fa1edc6c71121 0x1e9a297c10900e6 0x3a43e9427384e6 0x131c64284768a73)) (q (w 0x14ee0e4840488ef 0xf8c32883dd16fd 0x19d462c858e8a87 0x131c13785430ee2) (w 0x150e24c822f0cae 0x16cc0b988fb03ed 0x27ba2a6c2b303de 0xd7453f458b853a))) (q (q (w 0xffc5b0867d0b57 0x31a449e85ff0186 0x29fa2ecc22f0932 0x21f448b8405003a) (w 0x19142728b348bd7 0x33c25888788bf7 0x17e41dc445f88be 0x8ce1198c168c27)) (q (w 0x10e02780430671 0x1f7a027c2a51859 0x943f04651940a 0x73412746598fd2) (w 0x5ea127c2a3185a 0xa7c08b88ef06b2 0x128432b88b1054e 0x86010800e822f)))) (q (q (q (w 0x168a0bdc761101d 0x18b4175852305c2 0xa7e0b185690a36 0x29f40c483930411) (w 0x18fc0ed81ab128e 0x1b242b4851b0c5a 0xbc2104cb090d7e 0xb9414342f18a36)) (q (w 0x15a428d8b1d11b2 0xe4e2258aec850f 0x58c1a5800905cd 0x2abc17588d103be) (w 0x15a428d862d0c7e 0x197650287c085cf 0x111c10f46698f4e 0xb8c1a846eb8d8a))) (q (q (w 0x25441b6866e8de3 0x10dc07e8a7286db 0x255c18286230862 0x143207ec44f0c7e) (w 0x10de26e80f50fb2 0xb9a043c087093d 0x82414781b706da 0x18b44fb825508c2)) (q (w 0x19f2173c5690a36 0x102a1b6c2a50942 0x110631783ed0882 0xcf42a38081067d) (w 0x97c01d83ac8103 0x2c221d6c22f04c2 0x20ec584449f88c2 0x76a2a3c7c508c2))))))))) (q (q (q (q (q (q (q (q (w 0xa7c0d481b70ba6 0x146c2b48287105e 0x11844fb82550c7e 0x6a63648245028a) (w 0x15a433789e10cc1 0x12c41a8850f0a36 0x95431f81a90956 0x91431786c913ee)) (q (w 0xd44180833a8353 0x76e12284ab0962 0x6a40ed802d1171 0xb6364894b048a) (w 0x58c251834b0821 0x19bc1e482d705d6 0x146c10481b71526 0x9542ba827b0c5a))) (q (q (w 0xb9a0d4c46113ee 0x1b2401681a904f6 0x1bc4557402d893e 0xc2c007835117de) (w 0x119400584dd0622 0x5142a3802d09ce 0xb615787c508c2 0x2920d4c5c715b9)) (q (w 0x9f401687c508c2 0x29649c89f6805b 0xa7c0db8c710355 0xa3c05287c1050e) (w 0x19c4230802d13ee 0x252c3e2827d048a 0xb63e284610576 0x20bc46589eb010d)))) (q (q (q (w 0x1efc4f083b10012 0x2a426387c10e8e 0x27dc12a863f0f86 0x146c3e4827d09ea) (w 0x21e0168ab70ad2 0x174c1a881b712a5 0x18ac27380e50736 0x9ec42d808710ae)) (q (w 0x15a455b8b0910ae 0x9f432787cd0a36 0x1b345844087805a 0x21c33884f50d26) (w 0x9ec23440a5805a 0x6ae28d862d0aea 0x76e043827b0cd1 0x76c09b82db0355))) (q (q (w 0x1f3c043867104fa 0x4dc3e741ab814a 0x340dc824283b7 0x1e5c189827b053e) (w 0xfbc28d8569050e 0x95431f83510cd6 0x76c3e7867113ee 0x9f404380a50356)) (q (w 0x1cc43e0400d85c2 0xb404382c9001a 0x168412d400d8f86 0xbac468831304f6) (w 0x146c2b48137155e 0x27dc12a863f0c5a 0x19c413e81ab001a 0x3605287cf010e))))) (q (q (q (q (w 0x15d407e80750725 0x13d413e89f704aa 0xec43b34087805a 0x21c3df8561005a) (w 0x1f2413e8795001a 0x3f62738350810f 0x4dc35482d905c6 0x1f3c0168ab71612)) (q (w 0x36043800d014a 0x7f404f85a104cd 0x1e3410c85e6810f 0x158413d8105010e) (w 0x1f243ca84630f7e 0x243c783750c5a 0xc4c45a85a5047a 0x146c2b48ab7026e))) (q (q (w 0x1f3412c87cf0c5a 0x1efc3e083b10152 0x113c231845b0f86 0x95431f87c9001a) (w 0xb427a827d13ee 0x8bc45d87cc801b 0x52c13d87a71212 0x165434c852306d6)) (q (w 0x9f44fb862d0a36 0x2962043c00d0ade 0x1f3412c87cf09d2 0x1f3a04fc9f70152) (w 0x1b0c30787cd05e2 0x1efc04f87c108b6 0x21c006856f005a 0x17b419b409f8f86)))) (q (q (q (w 0x27c13d802d01f2 0x15bc31f884f04fa 0x1f02052c51b001a 0x1f3c3d380a50a86) (w 0x1b0c307827b0f9a 0x27dc3e1809f08c6 0x175c13e8795005a 0x16f407e409f801a)) (q (w 0x21c04f851b01f2 0x36016800d0ade 0x2642016c0e513d9 0x26fc441408792f6) (w 0x2965a88a74813f 0x106020804b0101 0x12e3e080a90f85 0x2062e384eb1191))) (q (q (w 0x18ac0458ac70d15 0x2d2a045c6650d6e 0x1d4c33b40f98596 0x1b9c09640fd8546) (w 0x136c082c60d0282 0x210c0048590826f 0x118c006881704f6 0x50655d82db0afe)) (q (w 0x12bc319802f081d 0x71400f402f8cce 0x6ae3b48318803f 0xc320dcc9f50bcd) (w 0xe5c46441db8bca 0x7f632284eb0d22 0x17fc05b8b651785 0xa945b086791226)))))) (q (q (q (q (q (w 0x1f2104c4a1045e 0x2824631407d87c6 0x90e2788b5a847b 0x96e17f844d0059) (w 0x4c2133c2ff165d 0x1e72098c45905b6 0xf3c1ed427b8ae2 0x164c52781ca84fb)) (q (w 0x7ec35642878c6e 0x50c55641fb8b86 0xd3c27286a2851f 0x8ee11d87a6853f) (w 0x26b215dc60701f9 0x16bc0dc42e18c1a 0x8441d5832e8373 0x63c053842485c7))) (q (q (w 0xc9436d81ed06f6 0x6e42c68c510646 0x195c2b185af0e4a 0x63e02c80570716) (w 0x1c4c47784a900b9 0x306202ec38b031e 0x1c7c38d86e1014e 0xb342118323042e)) (q (w 0xfa426584210502 0x16402b865700ba 0x29e06787a680bb 0x1e9a067c2530f4d) (w 0x31c3d3418f8c72 0x32e06587a6818f 0x1e9a0dcc6350f4d 0x91415642538c76)))) (q (q (q (w 0x8e611c87a68503 0x1e9a154c2a90f4d 0x5743d3415982b2 0x5860b087a682bb) (w 0x58a13fc24504fd 0x9443d34163848a 0xaae15587a684a3 0x1e9a057c245015d)) (q (w 0xa543d342ad926e 0xb3646987a6852b 0x1e9a173cab30f4d 0x2db43d340b38166) (w 0xbc643587a685d7 0x1e9a068c24501a1 0xac3d3430196de 0xc3612283cc8057))) (q (q (w 0xfaa189c35f0f4d 0x1fb43d34325848a 0xcee3ff87a6866f 0x1e9a1afc37d0f4d) (w 0x9142974225844a 0xdee22f87a686eb 0x4c21adc35b0f4d 0x112414f4131848a)) (q (w 0xa7e63c89a6848b 0x311414189f51895 0x268c6168be30bc6 0xdf632b8c5112c6) (w 0x190c35a84cf0d61 0x19b411c86288727 0xfb431b81848473 0x9b435a4185887a))))) (q (q (q (q (w 0x2b4c2e3857703c6 0x10c4311861f0866 0x1b820f1c3050c92 0x250a136c1971222) (w 0xa9449e40cd819a 0xd440558438872f 0x2ae21f84b10956 0x229419c8bc50041)) (q (w 0x29b426c83ed05b6 0x12ac222835116a2 0x86055843f0962 0x2ae25684b514d9) (w 0x1aaa1cdcb4b1345 0xeae322866b09ca 0xf2648b89c50bd5 0x21da1d7c13f075d))) (q (q (w 0x181c1f382630ef6 0xf3e0a68cbe879b 0xb5c2ca857b0a41 0x10141ae83a487b7) (w 0xd842c743e98802 0x104609f884487d7 0x231a1e6c6030799 0x179c0f8c1f103ea)) (q (w 0x168a21cc55f0426 0xfac623443d8d0a 0x79401943eb8362 0x1f32019c15f0a52) (w 0x14a40a5815f8b36 0x18dc3e180110b46 0xd2c2bd87cb0912 0x18dc31180330132)))) (q (q (q (w 0x15fc18188a7001e 0x205c16d83390682 0x79622c83ed1576 0x584015843d019d) (w 0x3c04c803303ca 0x18dc1a58303114e 0x15ec19c86230c4e 0x2aec40b84590682)) (q (w 0x17740ce402b85b6 0x1ecc0b789610a0e 0x21743e387c50f92 0x424294813d0296) (w 0x29c1bd848906e2 0x18dc18d827305ce 0xba42bd854f0c46 0xc6402683ef06a2))) (q (q (w 0xd042b583ed0056 0x205c22c82db0672 0x12240af40339576 0x12dc1b885290296) (w 0xd4431b803305b6 0x57e31183ef0056 0x189c30c82b904fd 0xcc0af83250b42)) (q (w 0xd4418c8043009a 0xce42bf856b0056 0xb6c31b81930682 0xfb41f7862308b2) (w 0xe5a015cabb102e 0xef401540338942 0x1814233404387de 0xa94085824b0ef2))))))) (q (q (q (q (q (q (w 0x57e3cc87ef0fe2 0x57a086c2130219 0x15ac01a87cd0066 0x3c05a854f0af6) (w 0x10c5fb80990262 0x2aec1f7802b16a2 0xcf41b382148087 0xb6c31b858110c2)) (q (w 0x205c1f7862308b2 0x85204cc02b1576 0x4c6311833d0d7a 0x7961f681470f95) (w 0x1fec3c882190581 0x79215cc79f1002 0xb6c02181310afe 0xfbc015881708b2))) (q (q (w 0x2022021c0991576 0x1c6419d82b908e6 0x4438c41318742 0x153c2b581310f86) (w 0xf041c6838f067a 0x5041a883bf0722 0x10c17380a706ca 0x205c0158b510132)) (q (w 0x187c31183ef07da 0x116455d82db0c32 0xf7c0a38a508057 0x10443c9404386ca) (w 0x1fd204cc0331006 0xc0c519809902be 0xd424480430672 0x2d444ed83508087)))) (q (q (q (w 0xad416d831f0962 0xb7455d800f00d2 0x26631b84590056 0x1ea098c3c113b5) (w 0x1cca03dc3390092 0x1c6423c847b01c2 0x4c4519814300f6 0x1a405a84590086)) (q (w 0x1ee2b58b0e8087 0xce451984790e31 0x3a418382670866 0x10a070c06908b2) (w 0x4ca021c0e10cf6 0x38623c847b0202 0xcf438c804d0092 0x10c2c080e70326))) (q (q (w 0x1a403d88a5055a 0xb7455d800f0132 0xac15a863708b2 0x3841a8404385b6) (w 0x22941c6804d0092 0x116416e8abb001e 0xac15a83650c6e 0xcf42bf87ca8093)) (q (w 0x3c02180690092 0x18dc22c82dd1576 0xca024c2db0056 0x1fcc5198807016a) (w 0xd0419c857f0606 0x1a404c80430092 0xb6c1568abb001e 0x1164452863705ba))))) (q (q (q (q (w 0xd02021c02b056a 0x4f40d54049953a 0xe5c0da40998a0e 0x11ec25783070132) (w 0xd4403d833d08f2 0x2d41fd831b00d2 0xd941d08489114a 0x15ec02483bf056a)) (q (w 0x10c55d863705ba 0xb6c22c802b055a 0x116401582dd001e 0x782015c6371576) (w 0x185c5234043809a 0x1a626381168093 0x2b7a03dc60b0259 0xe437140998d82))) (q (q (w 0x39e31b8afa81c3 0x1b7c52d82b1137d 0x1a843b78773121e 0x3a60e786730b1e) (w 0x11d2080cb510a15 0xa0c07441178c3e 0x31a424c88ef06b2 0xd42074c657101e)) (q (w 0x16ec12086c10f0e 0x4c6094812d8ace 0x1bda0a0c3b1176d 0xf9c3aa415f8892) (w 0xb2c1d483268327 0x6d606081868357 0x317a0f0c64d0ddd 0x20920f2c9f503ce)))) (q (q (q (w 0x58400741e79132 0x231c01d841484cf 0xac63008b608077 0xf9c01c80c31845) (w 0x6ac20289b705fa 0x6ae1d882cb0f5a 0x33a15ac3dd06fd 0x1f441242b98dca)) (q (w 0xb06570800e80fb 0x136c35d81110201 0x158c4884101888a 0x223c05787e48223) (w 0xb6e1778c80815f 0x231a044c1430111 0x2092159c2b30f16 0xeec3ad425984b2))) (q (q (w 0x13341c442dd8e9e 0x19e2173c26b0b62 0x4c07043039262 0x245a070c32f064e) (w 0x21ec2a443198932 0x1bc454b431f8a8a 0xc1404d432586a2 0x5660ac87948137)) (q (w 0xcbe1a5834f0971 0x6dc0dd82810115 0x3419a89bb157a 0x17da045c6b70c7a) (w 0x155c50341b7935e 0x27c42e6871e8377 0x66a140c0b90dc2 0x1cc441240198032)))))) (q (q (q (q (q (w 0x19f428f82f8866b 0x157c00142f98942 0xd3e2a880028673 0x25c2033c0670f29) (w 0xc0c48943598ab6 0xd9e58f800e8607 0xfb4585802f14d9 0xec1bf402f860e)) (q (w 0xba45034307875a 0xe263608b1a86f7 0x11aa1c7c5830f29 0x2021cbc64501ca) (w 0x13ac0f140818c86 0xeee62c882483c7 0x912018c6310061 0x155408642458c8a))) (q (q (w 0xef60068a30821b 0x4121a2c3451049 0x191409b41058c16 0x7960f581e4826f) (w 0xc7a0f5c00d0725 0x193421b431f8c86 0xb9e17a82e68727 0x125a049c5570125)) (q (w 0x15f43ca42f5868e 0xf062b68794868f 0x1e521eec5730f29 0x8a43ca43df8aee) (w 0x1ce03987948453 0x1e5203bc0770f29 0x18c3ca406f80de 0x9d613a879480c7)))) (q (q (q (w 0x1e520bec17d0f29 0x55c3ca41818302 0x56e0ad879482af 0x6220c6c1910319) (w 0x6440c541898322 0x58e0c881628317 0x1612115c1910455 0x64413f43e78322)) (q (w 0x68e2eb81a28323 0x9fe15183cf1859 0x1b7429381df02c5 0x77e4a588350c5a) (w 0xcf622680770679 0x1efc1e7c02b0f81 0x626100818887df 0xef435a854116b9))) (q (q (w 0x17240f542018c96 0x343e342c5858a 0x1dc1c7833e8823 0x1fe03f818a871f) (w 0x8c45c780650495 0x10de3838717053a 0xe440438a75001d 0x289c2b5851b040a)) (q (w 0x22a043c3050c92 0x1b644f9408b8e7e 0x25844ec85a50c0a 0xb9414a420582de) (w 0x10f654f8ab08723 0xf0428d815b123d 0x116658f8086887f 0x117e219821b0271))))) (q (q (q (q (w 0xf2a0cac19502c5 0x10f21e5c2d70af6 0x6c43e443d87da 0xa745b34461803a) (w 0x10941c0842288c7 0x2e3c1bb83488703 0x17821a4c7130b12 0x1d8a1bbc21714c6)) (q (w 0xd243a78001090e 0x31545d343498b12 0x18e0318a7a8847 0x1a1c166836503f5) (w 0x6e4332859912be 0xd442e183aa83f7 0x173c32281fb059a 0xd960da87c083f7))) (q (q (w 0x2cfc14c8489095e 0xd921d5c37303f6 0x12241d583510e72 0x7ec2e78b3f0532) (w 0x12fc1ac41fb86e6 0x14fa1b2c2ef1902 0xff21b9c3b31302 0x24520bec3dd02fa)) (q (w 0x120c16043ab82de 0x5e459f42c187ea 0x13644b743fd8b9e 0x5e462d87d688cf) (w 0x20626d86450102 0xe740fe87230581 0x111426d81ff02f2 0x892080c1010156)))) (q (q (q (w 0x3720ffc59304e6 0x11241228389132e 0xd1c0ac85248583 0x1e0458a800e868f) (w 0x7660ec80fe8713 0x24721cec5bb0be2 0xd442e481bd02ae 0xda4358860d0cda)) (q (w 0x2ee21b4c51b0d5e 0xba42d280d3103e 0x5bc64083ab04ca 0x1354288446989b6) (w 0x20c03f446b8956 0x9c4270835080ff 0x11bc50a851c88e7 0x13fc5d1840507ee))) (q (q (w 0x1efc3e483b10936 0x148a237c8850f82 0x11e6318859f02ae 0x19e033806f001d) (w 0x191c27782c31119 0xa4614887c080df 0x11627782c30089 0xec4241c49b0a0d)) (q (w 0x21c2243c7bf0f92 0xa64318859f08de 0x14ac20a83ad1226 0x121c09e888d055e) (w 0x1f043e38a0f01ca 0x191420b86930cca 0x1f0220ac30f10ca 0x219420a87cd1272)))))))) (q (q (q (q (q (q (q (w 0xc3c14844158f8a 0x10c2187c881082a 0x1ac430f8b13151a 0x7ea20ac6450d5e) (w 0x155c148830f0d72 0x2192187c7bf0f8e 0xc3c3e6846f9272 0x23d2187c8810f82)) (q (w 0x1f5c0fe848907c2 0x112435d81dd020a 0x7e43e684db0c8a 0x776237830f0c9e) (w 0x22020fec2f70a65 0x86c5dc41dd83ba 0x136c44681390c3e 0x7743e042f78c8a))) (q (q (w 0x1f5c2a5817883bb 0x11be32284db0d82 0xdac1b88939068d 0x1ecc23787cd097a) (w 0x9141608275020a 0x136c0ee86c10892 0x1f04187864f03f2 0x7762d289f2820b)) (q (w 0x26dc00a801310f9 0x187c218424588c2 0x1c043bd88ce8583 0x180c150829b08c2) (w 0x23dc23683f7080a 0x1f1c3e480c10936 0x1f14432830f845e 0x8bc5b083c8868f)))) (q (q (q (w 0x1f3451281fa86e3 0x175c3498a0503f7 0x17ec1a84347868e 0xf26226825b01ca) (w 0x48422680770796 0x7ea1a3c105068e 0x4020fdc5d70d26 0x2d4421741018d76)) (q (w 0xd1c080880487ef 0x1b440224105820a 0x41608287c0808b 0x1f04082804b1009) (w 0xe1c4f18248820b 0x926244848b08fa 0x148c16486250571 0xae62c3818f0a4a))) (q (q (w 0x2ff2082c1051101 0x7f21a3c4991232 0x269c2fe86d30b52 0x322433e86790b12) (w 0xae20fec4991236 0xa8c57842b98532 0x10c6489887d08c6 0x279428282490a0d)) (q (w 0x6ac4e142498c9e 0x13fc1648c531392 0x17842c3849b0a42 0x14ac0f585a5189a) (w 0x14b4338863108f2 0x10c20d5c3b10a36 0xabc1d688c71776 0x6ac36887cd06d2))))) (q (q (q (q (w 0x193c3df83b1048a 0x1ecc20b84ef0c86 0x4141e0851b0446 0x15743e441ab8f92) (w 0x6ae3e281ab0f7e 0x1efc3e4855d0521 0x149a0d5c2750356 0x20ac2fd86110de2)) (q (w 0x20635d808083d7 0xb640ad80e503d5 0x88c0d584db0892 0x56e082851b0782) (w 0x56e0ad81ad0355 0xf7c19e82df06cd 0x6ae10e8181060a 0x2a240f1888706a1))) (q (q (w 0xc141ef8077089a 0x1eca0d6c10502b6 0x1f0c3e682750412 0x6b60d687c50096) (w 0x2941fa8041001d 0x3b4182809b130a 0xf7c0d681f9088a 0x106082864f02b6)) (q (w 0x23fc0ab85970be5 0xabc50789f30c1a 0x5944a4822f04be 0x1a4c28d812502fa) (w 0x41402085bb0c86 0x2d8437184908137 0x24ac16782cb01aa 0xde4117800707fe)))) (q (q (q (w 0x49438182e91292 0xf8c2eb87bf052e 0x252409240a58f86 0x1592076c1050082) (w 0x3b41b8805f0eda 0x1f3424c80a50636 0x1f14148804b0f86 0x175c082852d0136)) (q (w 0x88c06e405f8082 0x136c56a861d073a 0x5fc04dc2410d82 0x41402083dd00be) (w 0x1aba020c7c11102 0xabc06982e916f2 0x19146028c0d1902 0x9345b4840480bf))) (q (q (w 0x376179883e814b 0x16940f0844d090d 0x1bc49d82c3027a 0x19942778a410f66) (w 0x3b63e380410abe 0x1f0c076855f061d 0x3b63e480410152 0x193c3e180450f65)) (q (w 0x416020833901da 0x12fc50c814114c1 0x28f403f84f282af 0x3d403783b50272) (w 0x1fe50287fc80df 0x1a4c0ab850311ed 0x3d62af816f0c8a 0x10cc30f82e90409)))))) (q (q (q (q (q (w 0x13bc0abc645086a 0x303406980f5089a 0x41402080ed0abe 0x21da03fc0ed00fe) (w 0x157c60680dd048a 0x2ff40a783cc81eb 0x27a20adc16f10fa 0x21dc0fe803d03da)) (q (w 0xce407a815b0186 0x3034602822f04de 0x1fa42af84990176 0xce4082807f0f9a) (w 0x1fe07680410d26 0x3b403f8a051005 0x1eac3c2407f8f8a 0x40409b85a50fae))) (q (q (w 0x136c32286bb1656 0xb0c03740ed8892 0x3b426d87bb028a 0x281403f80410ab2) (w 0x111428482f680df 0x17c15780d302ae 0x136c0378c05181a 0x17e020855900fe)) (q (w 0x1f1a037c0d302ad 0x80c0c5405f80be 0x9402f87c281db 0x126c0da405f80fe) (w 0xa6c15e840480ff 0x84c03f80c10936 0x16942f385e1189a 0x1f143df83b11276)))) (q (q (q (w 0x1ecc33280410abe 0x1ecc075805f06aa 0x11203fc7cd09de 0x1ecc03f86710c9e) (w 0x10e41b188c6808b 0x1fe14d83b1032e 0x1fc07283550f7d 0x11b443e80bb029e)) (q (w 0x1a4c060849b0216 0x116022804100be 0xa7403fc65b18d1 0x13bc02287c481eb) (w 0x80420440458f92 0x57c30f86270586 0x193c040819109b6 0x1f0c020804500be))) (q (q (w 0x1163e480410672 0x9945f082af03b9 0xc04295405f82de 0xf9c09e8623111a) (w 0xba42268487072e 0x283c072820502ae 0x1a4c32787c7168e 0x157c3e686650c8a)) (q (w 0x20602287c50082 0x78c544806d06a1 0x1b6182844d05b2 0x3c1f08311072d) (w 0x2d406580c7124a 0x10a411c81bc8203 0x14c16481090676 0x19141748901064e))))) (q (q (q (q (w 0x99a082c3b10372 0x36419b822b0112 0x4141cb862707ea 0x3943e287cd0a36) (w 0x4fc3c681010f7e 0x1efc1d88249027a 0x3941628355059a 0x1042af84170d26)) (q (w 0x1f340dc80810f8a 0x2063498a0f008a 0x140c174897307fd 0x9cc3d9816f1902) (w 0x1efc3c6844d00ea 0x19141d083b1076e 0x1d6020855f0932 0x98c4eb85db0141))) (q (q (w 0xa0401e803917c2 0x32042818bfd145e 0x1d40868b4702de 0x11432787c70da2) (w 0x19c4020855f0c8a 0xe627780810932 0xedc3df806d0f19 0x20424c85070762)) (q (w 0x177c14f406d8072 0xec424c8319080a 0xe9c5fe83e50abe 0x30ec4bb8c2680eb) (w 0x314c4bb85e08113 0x574044847d070e 0x1efc209851b031e 0x13fc072832106aa)))) (q (q (q (w 0x157c09e84170d26 0xd5c3c640898932 0xec41db80750f7e 0x11432786d10112) (w 0xe404086710082 0xe63e284ef00da 0x55a036c045168d 0x136c03ac7c701ca)) (q (w 0x232040c55f0892 0x187c1f9829308e2 0x39414782070616 0x24065846508ea) (w 0x1914020808105b2 0x112403680df09b6 0xe40a280450072 0x1564037805e8013))) (q (q (w 0xe417482c08073 0xe62ac86451902 0x1f0a004c0090f91 0x17e00480410672) (w 0x13141c081d50e79 0x6c1a988eb05a2 0xffc164894d11a2 0x146c13987b9068a)) (q (w 0x158c24c87f9031e 0x2a43f8854f0ab2 0x94001882507c6 0x114004805f0fd6) (w 0x642004c7c10082 0x11c07640458c9e 0x4e418e8a3d008f 0x31e4449405f81c6))))))) (w 0x36c14f0186 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,66527433515093),(2,10847144930335655264275),(3,391858251249393671),(4,140203840405625),(5,1040455223477985427),(6,2040039),(8,139102516093015),(12,1771072099552969424901),(15,72845455315073572302602373),(16,123709488275657),(18,123703179010133),(20,572025875844210733),(21,1745097),(22,118761685901510),(23,76472749417889753648931015),(24,9335137995815655211208),(25,68725986730004),(28,5192928275058216122862903855865897),(29,34088551882759),(31,126457259958377),(32,140201960611880),(33,9076694405056833142919),(34,100063678734377),(35,126455045546025),(36,1148548762098712766),(37,16980295892),(39,69827377856565),(40,1040435979809603719),(46,2576175541247758888266520236204041),(47,631421964071222995438592589865),(49,6493974569610130808872),(50,1315075283132653589),(51,9799016488),(52,69827377766487),(54,3837305602440192925701),(57,9731907624),(58,631418941461499045827131662377),(59,13490004008),(60,68725852823612),(61,74055192953587822306640072),(62,36875632104527553310081096),(63,563003285440004155),(67,76775645023134608787054738),(69,631425893781194034740319395881),(70,549707644132965457773498335366),(71,896276805966422054),(73,2576175541247685173355517024067628),(74,436895898267099168),(75,3837170492802037260324),(76,1148550411231813822),(77,9408924972660920426711),(78,77380661380305078804144288),(79,314466089307646627740987539500),(80,68726725247027),(82,71335183060891221059059732),(83,14295408692),(84,16979255381),(85,9335065932723656401095),(87,5132058769976014962597928430387253),(88,14161494171),(89,118207835955252),(93,50583239565331),(98,51130982113313),(99,10000425012),(101,10000310324),(102,120960776315013),(103,9002857882567748780084),(104,116558232870965),(107,391843407506776071),(110,4169428084751191056391),(111,140202833797267),(112,123616502338691271628070930),(115,972894631594926228),(116,38388006963239394573197385),(119,999917878961954963),(120,8301890617715826237575),(121,999917878962151559),(122,563003285439995957),(123,8523368657785120546951),(124,2576088874563385199977861585756204),(125,1153045214430683343),(126,563017027187785773),(127,77078282337941882249027756),(129,4464607518428148318249),(133,29140078370836),(136,4464440855001540378631),(137,8191327264454791561351),(138,1139547611097399511),(139,138005219909847),(140,1787976884513071108),(141,4685981958111276490793),(143,69827377242133),(144,131956831363177),(146,140203907670182),(147,4686036001855420047430),(148,132506655056079),(149,1153061707439792191),(150,1148550411634614478),(152,1148550411634614487),(157,563017031214342189),(160,4612194978517903646793),(163,139102583955577),(169,10773173287763390537732),(172,11073388584),(175,1013431976379170999),(176,11074052148),(177,774709854475821097),(180,38387896246718663948828679),(186,468430991934283783),(187,88859811125191751070040070),(188,139103322218702),(189,38388006882153158119112748),(192,127004801294376),(193,4685981958108659130390),(194,8302025744948517314766),(195,414377898989232148),(196,860287595594170409),(198,1035927981061619753),(199,2007092),(201,549493036313665555),(202,42207877501359258044382718646785843241),(203,17531453724441157293981700),(209,74962403336178916489764881),(210,37782363308677425270931460),(211,100067437764742),(212,9445881510652964102334),(213,127008023060520),(218,50583239622709),(219,633898146602546530435076145214),(221,36573806401422976568713257),(224,97926828689898649003040838),(225,563000534983155748),(226,132503634845841),(227,279807698175818431620207411216),(228,1639371844329447468),(229,1099010816069132484),(232,139104396042404),(233,2109610787862593415526467190202438),(235,123314270987379752888311884),(236,5192928283823850755916473766117553),(237,1121517267924459717),(239,1121523865732284548),(242,572014334193311791),(243,5839167541),(246,468430990793498671),(247,30239925592079),(248,61026586763311),(252,136354543091924),(253,140203907539068),(255,76473450493252542641373236),(259,549710667369788644338594611334),(260,4612122915423690072104),(261,122060220833975),(264,68727664648261),(266,119860794851527),(267,4612194969170645196841),(269,126457260597391),(271,9445872500154771898583),(272,567522276753776686),(274,596759038729724015453832396852),(275,136905372737751),(276,132503030603816),(278,140204444623064),(281,549493036447866899),(285,12013690932),(286,34155991687203214269472790),(287,8892267488468502978696),(288,1148550411634614491),(289,9408771827179080302737),(295,572025875709927444),(296,12684927028),(297,16443416628),(299,9445746394417134674080),(300,4685909891720541708343),(301,14430101705),(302,140203907670151),(308,69827377619015),(309,69827377635407),(310,67294276837966923028887300281303449604),(311,562979093835259945),(312,9445746396066469290144),(313,1499188),(314,1499176),(316,1121520017039089877),(317,9408924972110761762992),(318,9335137992517187469517),(319,38388006927186405009727496),(322,33539064520742),(323,9335137995815453892814),(324,972894631259168916),(325,8892267504412428337297),(326,1040449725517078678),(327,972859992817410181),(328,117661972242536),(329,119859586490514),(330,118211795779636),(331,140203907670214),(340,139100906020916),(341,139100905906228),(342,972894631594852404),(344,563017579560869933),(345,572024226576769071),(346,119989282180510362326441990),(348,70123748560647611488903220),(349,563017029201076269),(351,1040432131183337622),(355,76774980719648480066453646),(358,139100905914420),(362,4685981958111478079561),(364,1040453574210543748),(365,5192928275054083547768540939870249),(366,18611301549299293467516058235602255888),(368,138004548583588),(369,37783433377475084505653256),(371,572025879065714767),(373,1139534415213010996),(376,120960709206068),(378,314474553042879636692636508204),(380,4612194978517433679918),(382,807168341448901064183173947460),(385,4949442797771026957728874957824053),(387,227806962269929498546589327413),(388,4464575975085928947734),(390,614083246664763763402525016117),(393,9335070434673411792948),(396,563009333559468052),(399,631419546256495281921452195974),(402,8892375598502147031173),(407,123160135106767),(408,572013783632502857),(410,53332153114692),(412,544997683157966889),(418,504453191883726920),(419,563003285440004116),(420,11419241682131789795780449785863671153231011323922),(422,468425493705203782),(423,544997684231725141),(428,3800452665382795665449),(429,132506654711860),(431,123709756710964),(434,633902372972501819285100224553),(438,68726725287989),(440,309518863138878033458666840084),(441,40545835404292920537690358665491652616),(442,614083548195143307569361199157),(443,1405117107468425925369971755242266612084359209),(445,7342272572326658105385),(446,4686036006805437251688),(447,3394583758416736583686),(448,47834259382294),(449,38387896246746154290192452),(450,3837359656632179826705),(452,1085491219684466834),(453,572019280922140745),(455,8892303535410215698472),(456,118211795263540),(457,68010194893611052574179473),(458,631424986976031819071848169606),(461,314474552969038610054706028588),(462,633902378396466153429483135184),(465,436900846203641888),(466,314462765019928638537383469100),(469,4058752127206357917737),(470,3173222820734921252885),(471,68725986926609),(476,831929559901807477600748306448),(477,67076048461901),(478,77078319285472674971369662),(480,15638257704),(484,140202162618569),(485,1085486271211053192),(487,1646676),(488,123709689569425),(493,1099010815397830857),(500,2576135918400793430707230954848276),(501,13429792697192867651637),(503,688200),(507,8302025744948517216416),(508,53332622778385),(510,1148557009375469783),(513,88254721147695765486141477),(515,563000536660934676),(516,968378385771675814),(518,69826370822199),(520,2039910),(521,563012081533165641),(522,633902377621617325143594959038),(524,116004181540884),(529,487786460479112854257915232329),(531,572025878663061551),(533,110621398517234025747955790),(534,132504910110884),(535,8302025743298780012704),(536,37780961243521341462839300),(537,999917878962077846),(539,14499703821029274386472),(542,609136020532996767301737037958),(543,127007888285736),(544,1121517267924459716),(552,3837386691973973663785),(555,9445854497302006898889),(556,9372026980363111424201),(559,569519521424225362099119063190),(560,37936842579973),(561,68723436593172),(562,15101255878),(563,77380144799410672119767247),(564,5192928275964873094176271323553833),(565,77380661308244186030014624),(566,46733271162933),(569,77379554494590914934702240),(570,135255031472338),(571,2576175535504770962805170025103432),(575,1148553160883421371),(576,1153058410315055305),(577,53332018855968),(583,121504423968819),(585,1085497268072259748),(594,1040455223410811063),(605,210474894029341685010047090692),(616,866596112242166784197556568142),(619,9335178530961013309619),(627,16711901399),(633,113260906021007),(636,972894630654484501),(637,563009333156831302),(638,4169401060405856100425),(640,141304224686176),(641,609133602643964089856338354214),(647,15101190279),(650,67625804152854),(652,26106183779),(655,508960090381541455),(658,129757942939812),(664,5054916840133814157329),(668,1040450275608510599),(669,110016382146546708460699668),(670,69827377668149),(671,9002984003701568995476),(678,572013781216280623),(709,68725651234869),(717,68725651185700),(725,4132561604457372418052),(730,8523409190731657134287),(732,77380144799408472895103136),(738,1139527817807634633),(741,1080990367828746281),(744,980486292923918516938743005188),(746,9076811514592278274198),(748,309518863323345474196097916981),(754,122609976647877),(761,1099010816069132452),(764,563003285440143392),(777,6815199145690284639452817552310288),(808,963886876879142965),(809,1108004270018969747),(812,8486515701484524347494),(814,14228103221),(815,1013428677710028948),(817,1139543212044132516),(831,32989040255012),(832,68010009948727726712479785),(838,3837386678229943779335),(847,68727664902241),(848,572010485164662857),(850,9113790571682373214409),(856,1153061708313116862),(857,1013431976714641553),(862,1139538264241840329),(873,2804229396311381688324),(874,213856219611140),(875,216055242866692),(877,218254266122244),(879,213858904293420),(880,222652312633348),(884,999917328870719671),(885,1139547610023682263),(886,342312608973602825),(890,3252503),(891,999917878962176183),(893,62871780490838325389951121),(894,1013431426824708302),(895,9445881521099398504638),(897,9408924972110023606472),(900,27203967239142594794635270),(902,3350821),(904,3252519),(905,37783101318059662709833774),(909,217707194990636),(910,216060075294796),(911,222105241501740),(912,224854020571180),(914,572024230469156911),(915,3187007),(923,3219781),(925,3318085),(928,4990042280206309504225031604060308),(930,3285319),(933,222657145061452),(934,26643054691),(935,217709342736460),(939,3318097),(940,141303419248764),(942,3318111),(943,65289853454939626171441202),(944,283758665985802284),(946,27112816739),(959,604186074354929992805298602025),(971,9224480049370997866674),(990,941361730507317316),(1002,131956832010345),(1004,74357239914028594581651601),(1019,68010194893611054185111712),(1030,463922444504809545),(1033,563009333223923780),(1034,69825297276990),(1035,13490077833),(1037,463922444504735766),(1040,1099010815733301357),(1042,8322211925),(1044,1008928926910283980),(1046,140202229817554),(1047,1237124),(1050,2039848),(1051,983080),(1054,141303955292256),(1060,1067415241476603952),(1062,9335174030110970544343),(1065,1139538264241840292),(1066,4169459609948582707241),(1068,549710667369995835210221011076),(1074,442408),(1081,999917878962102407),(1083,387322213545590788),(1086,30240126828564),(1088,426024),(1089,3320765255823988736044),(1103,604184865207704431990792175749),(1104,68727664812085),(1105,4058752127208035762198),(1107,14295408774),(1108,972888030498160785),(1109,68725181661204),(1112,69827377725500),(1115,8892402627796425637969),(1120,572010484829143110),(1123,34088551882790),(1128,76171329727821077353693380),(1130,567488191758958631),(1133,572010484829167686),(1136,4132561606655657492524),(1137,137997098778716),(1139,70125667467947571225436293),(1140,53332622876704),(1143,69827377856604),(1144,508960090515800137),(1147,53332018872373),(1153,30240126844950),(1155,414377898519330836),(1159,4132561614353581309996),(1161,32989040254996),(1164,68725651431484),(1165,563003285440069692),(1168,633902378027517761154866208951),(1170,53332018872340),(1172,8818012098225100103718),(1175,53332153114677),(1180,68725181440053),(1183,68723033915412),(1184,69827377766453),(1189,2039860),(1190,53332153114644),(1191,7674566190327676371077),(1194,38387490413869084560539692),(1200,4058752127206894788649),(1201,69827377872990),(1202,77380144799411771631329440),(1203,9445746394417134698656),(1206,4169432575156343152648),(1210,1035937873579024425),(1217,38387564200843729929953321),(1221,4058752127208035786790),(1229,79171347423305),(1232,131951059410985),(1233,69827377872958),(1242,3136320334185749331972),(1244,31131979875570177766735876),(1251,47832917008403),(1252,53332421550148),(1253,69825498669088),(1254,1153061709319692478),(1259,4464575966839121977352),(1262,68725181653069),(1263,53331481927712),(1265,1067415241476603984),(1267,567488191557648428),(1268,567488191758975020),(1272,8389361723),(1275,2039862),(1276,4132331908230449299472),(1277,468430989786751023),(1281,9408979020803647135934),(1282,8389304373),(1283,3837386676580274069545),(1286,68725651152941),(1287,14967038078),(1289,9408974517205159870566),(1291,1153039710563565622),(1298,141295700902000),(1300,1148550411634532553),(1303,468396903785209861),(1305,139103053717710),(1307,972895723387936791),(1317,9335151509363249086651),(1318,116004651442244),(1323,887284450118410310),(1325,1824027674583752780),(1326,1783495277937418316),(1330,14967038156),(1339,3837386668332997222436),(1349,42374132388109497791028127430919815206),(1352,9335178535360469369020),(1357,122602056810576),(1368,9076770979996407218326),(1378,463901001544704022),(1381,549493036112338997),(1386,9445881521099398504670),(1387,17114521813),(1393,534838459538758675960630394948),(1400,2140029502325107499012),(1403,9076770979996205965462),(1404,1121518367436087446),(1405,9002984002601856114836),(1406,1148554809748234456),(1414,9002997515050206584980),(1417,1130525566757953671),(1418,123709488177287),(1419,68723168157716),(1420,572025879736934462),(1433,1108005919353659542),(1438,7932955736241568268438),(1443,442420),(1445,38386715538020300621275180),(1448,123709689569481),(1451,67103426629303556386209934),(1452,563017029805056045),(1454,1013431976379072695),(1455,1764713253186827332293595865694212),(1456,563000534513369133),(1469,631423777755100336306609701014),(1470,572025879535558743),(1474,604184865207704434192567271560),(1479,68723436593188),(1487,4058752127208774099017),(1493,47832447107091),(1494,563017029335531597),(1501,508963937866604583),(1502,1139534415213011140),(1503,307043285955930541509908742220),(1504,10256777048639016419346),(1507,30830486416546749686530052),(1509,38386900045993434027507756),(1520,4058752127205888040982),(1538,463904850171043881),(1545,1071984270166507591),(1551,572008833883758630),(1552,123709488275639),(1555,68726725238869),(1562,382836208453361669),(1563,572024229798355023),(1564,8302025743299115614368),(1568,3837206520499544596488),(1571,68726724976693),(1574,508967238012370989),(1583,554003234286264358),(1588,563017030140862524),(1596,468412297619251205),(1610,68726724984891),(1615,563000536124137532),(1621,1819484489450373164),(1629,468400752277233669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2601304 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x20943e18a25142d 0x1be00485d70d26 0x195433a85870449 0xf6c1a84081877a) (w 0x36651487be8113 0x1be5a38a0500dd 0x126448d81c90cf9 0x28944e687cc81db)) (q (w 0x175c41287c30d26 0x21da080c2af0012 0x2ec61a8037806e 0x17641238370820b) (w 0x4140d0819b0ac6 0x2ec13781971206 0x126461a822f01ea 0x1c342018096820b))) (q (q (w 0x1dbc3ba85ab0dbe 0x246465d86010cb6 0x19e448d80ed0cfa 0xc6204bc499080e) (w 0xee2076c4990a76 0x1b5413685f900aa 0x1dd407680b9023a 0x1c14385870d0eae)) (q (w 0x23540ce81a102aa 0x15604b82830932 0x25e63c8cbb0809 0x43611b80a304c5) (w 0x126404b810500a9 0x1ca405c86d680ab 0x7340ce816d056e 0x126404b84070cfa)))) (q (q (q (w 0x134209bc1af0362 0x55e168834313ba 0x15602a82a7026d 0x246c33e801b0b55) (w 0x184a09bc499068e 0x3b4091811d0122 0x1c2c38687570eea 0x158c24c819902aa)) (q (w 0xc642d584048123 0x16ac05041238932 0xdc25d826307fe 0x2440cd8123021a) (w 0x126446a89e703e6 0x158c09b8283020a 0x2fc076403780aa 0x66a048c6df0ede))) (q (q (w 0x6200bc01d002e 0x59c00b84050026 0x4dc14180370122 0x4e02a85630932) (w 0xb4439a8727056d 0x1a4c48d867d06ba 0x5e02085630932 0x1cbc39b875d02ad)) (q (w 0x309c40982b70e52 0x12643498017039e 0x6c40208563082e 0x6c48d4017835e) (w 0x6c4094019868e 0x5c00c81cf0632 0x1a4c20b80550026 0x1bc02080090bae))))) (q (q (q (q (w 0x17e2009c1010932 0x28406b86d3023a 0x4dc46a85ab1756 0x126400485d70d26) (w 0xcd400d80030ac6 0x35a00bc041129a 0x10941dd82fb0c02 0x1d1408c82d10702)) (q (w 0x1ca4396872b0e6e 0x5c0d881af056e 0xcd42ac85630036 0x1f0c00183e3129a) (w 0x10434981010026 0x762009c7c500de 0x16ec37f827b0ae2 0x105200bc3d50d82))) (q (q (w 0x16ec06f84490712 0x1f0c36084db0d62 0x4c00cc009004a 0x19ac0444013855e) (w 0x1abc4ba860d0c3a 0x10432284db0136 0x153c00480990d82 0x196400b87d08037)) (q (w 0x1042ac85630036 0x7ec00440178012 0x84437685368037 0x100420285ff0c06) (w 0x6740d08a8b048e 0x2ec03680f51372 0x19140208b470932 0x4942c3877e803b)))) (q (q (q (w 0x2402086750ace 0x12430686550932 0x743e385bb077a 0x6c33880090f8a) (w 0x34c5bd401d89de 0x281c13285a505d2 0xde322816f0756 0x280c01b8a130d61)) (q (w 0x175c3498a2509de 0x65a024c0410012 0x126446380f50176 0x1f1c2dd808080ab) (w 0x1f1424c809700aa 0x10412a8009006e 0x4c00e80490ce2 0xb0c3d9401d89de))) (q (q (w 0x12602b8708806f 0x62201bc0370039 0xffa036c12504ba 0x2e43008bad0dda) (w 0x281c12f85031156 0x20624c89d702de 0x204044c06d0f8d 0x6c12a86450012)) (q (w 0x1a4c50780410026 0x1f0c3e28037003a 0x6c3e1401d8006 0xa8c0e140378006) (w 0x1040a680370932 0x20600e87c5168e 0x24633c81cf0ce9 0x25e33883bd0f8d)))))) (q (q (q (q (q (w 0x5bc04487c309de 0x244300865504be 0x7400980370932 0x10412a80030012) (w 0x1f3200ec7c50102 0x2d1c502800907fa 0x20600e80030f86 0x643e3825500d9)) (q (w 0x4c040804108d2 0x7436080030f86 0x3643e340138012 0x1042b185590012) (w 0x762ac87c68033 0x195403e40818082 0x108425f84c5077a 0x1f1424c829705d2))) (q (q (w 0x1f605483e3104a 0xd1403e82c300d9 0x643e180410ac6 0x6604080090bae) (w 0x2eb4470407d8026 0x7400940898142 0xb0c3db401d8082 0x9400b80410ab2)) (q (w 0x2482050c07d0026 0x90403687d116a2 0x153c05085bb0136 0x2436080410ac6) (w 0x1f40098025002e 0x954036801c8137 0x1f401280170136 0x4e00480410026)))) (q (q (q (w 0x1f0c00d8a05168d 0x6e04080178006 0x3d402a81e913cd 0x7624c8a0d186a) (w 0x180430382350111 0x279c4f4807e80ab 0x5bc4fd805504be 0x1a4c3e38499141a)) (q (w 0x10400980090bae 0x20400d80370f8a 0x13fc45b83508037 0x25a02ac4bf09ca) (w 0x89402a858711c6 0x83c2b3812900da 0x126400d85bb0a5a 0x1a4c00e87c304aa))) (q (q (w 0x1040098037002e 0x643e280030012 0x1b0401c87c68027 0x243e184db0082) (w 0x1bc2248013004a 0x5e00980250f86 0x9400481310f85 0x263e080170026)) (q (w 0x110c16c401395ae 0x6c44878c46802f 0x110c0538afa8033 0xd4200dc25307da) (w 0x4c3e7401d81ce 0x241c0a98186806f 0x13dc15a80010182 0x1d2c52e870b0906))))) (q (q (q (q (w 0xdc26184c9012a 0xe63df87c111d2 0x1bcc20284610dad 0x8bc01d8bc1075a) (w 0x314432403b8176 0xa8407c40398072 0x11b4183840507ca 0x1efc35080c111ee)) (q (w 0x15616583a48083 0x219401b80390081 0xcb201cc7c1082e 0x2932020c3270092) (w 0x6fc0b140498e12 0xbb42fe810280df 0x67a03ecc370b62 0x10ea03fc05702e2))) (q (q (w 0x12617482f30092 0xa6c02b81691105 0x61c1bf85ff0596 0x30408588f7080a) (w 0x7d43b040818986 0x17fc40a829b0d3a 0x30408588f7030e 0x1f3c24d86a10102)) (q (w 0x2063df80130072 0x42c47b80550809 0x126c3e786a10182 0xe40408013082e) (w 0x84c42a40558f7e 0xb4c1c140818b5e 0x1dcc0a7890f0e76 0x6c462383eb171e)))) (q (q (q (w 0x226246849d0cae 0x110204ac62109ad 0x45c343409783b6 0x1bac07d83510b3a) (w 0x87c23383508137 0x1f32050c6c704fa 0x1f0205fc7c50932 0x2fc3e040c58936)) (q (w 0x134c26c818481af 0x8c424852481b3 0x179a011c2df0682 0x111c2bf80230742) (w 0x126c04b87c08047 0x25e3e587c50912 0x122425382790f81 0x20f4315809a81bf))) (q (q (w 0x13d432080df0f9a 0x25e3e580970912 0x26e14e82a30e35 0x19d41f282cb121d) (w 0xd4206fc401080a 0x11c59e40e79666 0x11e10d86e90c4e 0xacc150829b15e1)) (q (w 0x8bc060846d049a 0x3d62d3885481db 0x5145ab80470271 0x3bc32680eb0baa) (w 0x11e5ae821b0892 0xf2c21680710329 0x86407a40718af6 0xefc17f838e81eb))))))) (q (q (q (q (q (q (w 0x7940d040f9889a 0x1bf406c40fb82d6 0xabc22f40d989b2 0x50c54d845e8203) (w 0x3d4157878d01ca 0x113c13b87b3180a 0x1f3c00687c70762 0x51422f40f58f8a)) (q (w 0x301415780e509ba 0x3422789f70f8e 0x259c12b82148207 0x82a082c14508ca) (w 0x40c07a411781b2 0x1f2404b87cb106e 0x113c507807481eb 0x27dc00686930b96))) (q (q (w 0x1efc41b87cb01ea 0x26841eb88e680eb 0x155422582df0046 0x145c29a40238afe) (w 0x3d62d385550d7a 0x8c23a862303bd 0xd4416b80f50d9a 0x1ecc0b7825b09ce)) (q (w 0x190413b84810afe 0x1f243e785a70896 0x2e12011c8350822 0x188c1fa881705ae) (w 0x15fc316882d0792 0x1f2c03a80230896 0x1d64a087cc8047 0x1f3207ac2a50369)))) (q (q (q (w 0x27dc1178115127e 0x2be45328afb016a 0x39422783ed0c5e 0x213407a87cc8207) (w 0x40c3e0844f0af2 0x8e04b87cb0046 0x25e2d684cd12c5 0x1ae030806b001d)) (q (w 0x1bea07ac41f03a5 0x3c40284103878e 0x1f1c16a87be80a3 0x8c3e187cf0f92) (w 0x3c63e287cb001a 0x1f1c3d9808b106d 0x9dc3e580f1001a 0x8c3e1408b8f96))) (q (q (w 0x3d42c4836c81e3 0x23c40f38835158a 0x10442a987cd0942 0x1f2c04580f10762) (w 0x9dc3d987c9045e 0x22e3e287bf0f96 0x3d631586a508ad 0x3c4045892f079d)) (q (w 0x4ac4b0408b8f8a 0x260c3e786bf180a 0xbbc00687d5106e 0x104401187c30f7e) (w 0x9dc3d9808b0f96 0x3d2006c7cb0f92 0x11743e084b30afe 0x1b1401187c30152))))) (q (q (q (q (w 0x3404587cb0f9a 0x3c61fd83ee8153 0x14f43e7857f15f9 0x1f2c01587c108ba) (w 0x36054808b001a 0x9c4239896506a1 0x3a045c4530b72 0x17044904035806a)) (q (w 0xd643d940998132 0x1f3c263841104ee 0x20dc01187c30f96 0x1f0422d822c8153) (w 0xfbc3e580a9001a 0x1b240a2808a8153 0x2a43e2800d0f96 0x8c3e181e70f82))) (q (q (w 0x16b4264869c801b 0x84c62087248047 0xbf407087488117 0x118c27c858a8153) (w 0x3d624684fc81c3 0x255444181ed1345 0xb9c1988127049e 0x3423182ef0aae)) (q (w 0x5dc20e832a822b 0x423080150c12 0x21f411784310e9a 0xacc489809b0e22) (w 0x2f2c0bd41198cae 0x4ec02e82e30116 0xd2202ec00d0cae 0xdf445181ed0146)))) (q (q (q (w 0xcc408a85a71632 0xbbc006834f0716 0x456135842a8117 0x4763e780130f85) (w 0x272c52d83a30e95 0x454194412393be 0x18240bb841d0836 0x1d340008461002a)) (q (w 0x21f4231871b16be 0x1c3c0028777045e 0x632b82b3086e 0x49c17380930735) (w 0x342ab833105de 0x2e7c1c3880c800b 0xd342fe85ff034a 0x3545b080fd02a2))) (q (q (w 0xbbc11781750cfe 0x56151800d0aae 0xea424e8c9f064d 0x195c15d88c081ab) (w 0x5428a80fc822b 0xa1a00ac2ef045e 0x2242c540fd8252 0xc9a044c00d0ac6)) (q (w 0x243c164826904d6 0x161c1b084950396 0x175c152804f1162 0x6a404c806c824b) (w 0x1b0438185670786 0x109c044871e8133 0x22600685630006 0x6402d80fb1105)))))) (q (q (q (q (q (w 0x342b1812705ba 0xb9c093874b0112 0x342b180030662 0x13ec0eb401985de) (w 0x3400188e10382 0x226390873d05de 0x158c04482a501a9 0xb72044c2ef001a)) (q (w 0x6413f811500b6 0xc19882e7024e 0x66177800d0ac6 0x19633f80651225) (w 0x3ee118829b0495 0x16cc0b58c5f0d39 0x4ae1588b58822b 0x21e222800b010d))) (q (q (w 0x2b52098ca3712c1 0x19c0844137873a 0x112407281450016 0x5c26980d88017) (w 0x87c0824017887e 0xf0c26f8136820b 0x2e05a800a826f 0x1d34382809b00c9)) (q (w 0x11d41f08acb0a32 0x192432b82b30052 0x16d2032c2750f66 0x149c1a882c90832) (w 0x112443e814b10a6 0x2bc00586310a36 0x19241e087cd0c62 0x1f0413a87b30a36)))) (q (q (q (w 0x1f1c3e1801700ca 0x2e3e2800d023a 0xc0a00bc2c912d9 0x19c1f88065854a) (w 0x20bc00080b50212 0x1efc32b8029028a 0x175c13a87b30f9a 0x18dc015800d0022)) (q (w 0x2c3e28455087e 0x14c00b878c8003 0x197c084837511a2 0x1efc2ae8119016a) (w 0x18dc28d83c10c9e 0x21943e4882f028a 0x1f1422a800104ea 0x34015800b0022))) (q (q (w 0x3400887cd087e 0x4dc09640018016 0x5e1e087cf0d82 0x1360c0804d0a91) (w 0x1e3204dc0b5162d 0x193c1ba81090a62 0xc7a057c00d0aba 0x34c026890302ca)) (q (w 0x197c46882c9015e 0x1efc3e486430136 0x146c1e087cf0f9a 0x5c13a84550c6e) (w 0x443281450056 0x2c3e284170022 0x105c32781f9001a 0x1f1c006800b0f8a))))) (q (q (q (q (w 0x5e08e800c8003 0x5c026c0110f99 0x82400040af801a 0x21942968017015e) (w 0x4410487cc802f 0x14b40068001015f 0x2284000411990ca 0x5e00b86570a5a)) (q (w 0x103c51980e515ed 0xfb43248539114e 0x1f343e186330886 0x1efa00bc0170232) (w 0x243e787c104b2 0x14b400087c3001a 0x12c3e64119802e 0x3400487ce825b))) (q (q (w 0xd141dd8476826f 0x195c3e087c307c6 0x30c5e3413b826e 0x236c4a680bb000e) (w 0x1f0406b87c307c6 0x4ec09b86570046 0xc6c09684f50ce2 0x5c29680010232)) (q (w 0x1c0d58038800f 0x3400b852d0002 0x96c073400790ca 0x3200bc44d01ca) (w 0x7b40fb4023815e 0x5cc0f789fb03e2 0x11845714039845e 0x9844e386e101a6)))) (q (q (q (w 0x2be11789e70e3e 0x38403c83610845 0x2bc14e8c950b16 0x5d404d8455028a) (w 0x1e61778039002a 0x2bc0848a5701c1 0x1e440d80d3028a 0x5d400a82ef0072)) (q (w 0x115401f809b0f7e 0x1f340008007001a 0x8c3e2800d0022 0x8e432802b0f86) (w 0x1ecc3df80290125 0x1c0068b7d0f8e 0x5400240298046 0xa400087b30f7e))) (q (q (w 0x3400887cd0046 0x63e182750056 0x1c7c0e3813f0245 0x169c1d8840d189a) (w 0x342ab822f0a9a 0x25040008136800b 0x8e0fc87c4802b 0x34000864f002a)) (q (w 0xdc000c001025a 0xa64a08015801a 0x1cc06483730f19 0x4221805300ce) (w 0x50c4cd8326806f 0x110c29f81090592 0x28cc548403981ca 0x229c48980f30532)))))))) (q (q (q (q (q (q (q (w 0x18541748039016a 0xfb422184350866 0x18a01cc0e50c66 0x229c114814306de) (w 0x28cc57d878d0816 0x12fc2768a6507f2 0x143e480370072 0x1c3e383ed0886)) (q (w 0x1600087cd0c66 0x1714532802f0865 0x110c07280050f7e 0xa43e6800107da) (w 0x192002c0150f66 0x110c23a86570c16 0x1ef461c402987da 0x2ef41648465028a))) (q (q (w 0x1efc01487cd0966 0x143d987c50042 0x3b2002c0150002 0x23dc20285ff08c2) (w 0x4c3e780c10936 0x143e087b30002 0x185c44f4015801a 0x175400783330c16)) (q (w 0x81c1fb842f015a 0x2c54055830d0d66 0x394224800d0c9e 0x8623284dd028a) (w 0x2c4c34785a713c5 0xc5403d83a10f92 0xa643fb850d0142 0xeb401d89130912)))) (q (q (q (w 0x1374010845f055e 0x112423280e5028a 0x1f043d987c50f9a 0x540058005000e) (w 0x3408e8001082e 0x1972005c001082e 0x292002c00b000a 0x8bc2a7849b0182)) (q (w 0x1f1c2ab83ef0b26 0x2e00680070242 0x2c3e28501043d 0x1dc07c83cb06a2) (w 0x1f3401f8121089a 0x3400080070f66 0x24e41f74001800a 0x43e387b30aae))) (q (q (w 0x60028007001a 0x12fc37b83e11249 0x9d4000400591d2 0x4022800c8003) (w 0xa240978042800f 0x10f4558820b0e82 0xfb457b8b3306a2 0x27a005c64d01d6)) (q (w 0x2d408580fb0ec2 0x1f4532800b06a6 0x412a87c7022a 0x1c10584bf001a) (w 0x1d2005c02b0f7e 0x229c5328afb0c66 0xfb4105800b01ee 0x304002400b800e))))) (q (q (q (q (w 0x3ac454878d027e 0xb843678688800b 0xa6431880710b3a 0x61c146814b0592) (w 0x1f341f08907080a 0x2d44a089250936 0x193c3e08017000a 0x1c075864d0026)) (q (w 0x16005800d0002 0x1400ac0550f81 0x163e2800d0016 0x472005caf70039) (w 0x160068417000a 0x14221844d0029 0x15c3464005801a 0x1600287c4802b))) (q (q (w 0xa4c25282bf0119 0x1ac40b8207008e 0x51400081090226 0x39432685d501de) (w 0x13740af86270892 0x10241cc84f2803b 0x3bc10382930272 0x281408b87c08043)) (q (w 0x1124075864d0baa 0x2140bc4029800a 0x9c1c983d1129e 0x1f3400786270042) (w 0x3bc0af85d501a2 0x1934610801d0052 0x3940a284dd000e 0x16002844908ca)))) (q (q (q (w 0x5c146861107b5 0x7628d864901ca 0x15643df87c90f8e 0x3400285630abe) (w 0x2ccc00540058002 0xfb429c88a701ca 0xb2005c6490886 0xa9417c40218616)) (q (w 0xa636d85d0804f 0x1f0a016c0050259 0x11ac1a8402f800a 0xde360809d0b72) (w 0x34017800307dd 0xbbc22880888073 0xe43e484930f8e 0xdb42c3858b0256))) (q (q (w 0x166c0a588a10bfa 0x1f3400087c50942 0xee006802f0022 0x2eec10981110051) (w 0xec4013851f0b12 0xdb405e80b70076 0x1f3415284a10066 0xbc3e280110002)) (q (w 0x32008c039001a 0xda013c02f009a 0xa622a814907b2 0x1f1c092806f0925) (w 0x22c42c38489019a 0x115401c804f0032 0x401382a50022 0x1d7a00cc637005e)))))) (q (q (q (q (q (w 0x203419586070592 0xe4008845505de 0x1f3a019c2a5005e 0x123c28540198032) (w 0xb241d084bf0ebe 0x16c195832d0066 0x43e3878d05de 0xbc01c801108aa)) (q (w 0x1b040148099054a 0xe418d80050032 0x6600080270022 0xa632f8b0d06a1) (w 0xa200cc0190f91 0x4d402888a70c6e 0x8cc1a4402980be 0x1d3c02e874d0366))) (q (q (w 0x25c0458589092a 0x95432b804f1162 0x6401c8003000e 0xbc0008027054a) (w 0x90c0144003801a 0x52407182c309c6 0x18dc0d187cf0f1a 0x115400080070c9e)) (q (w 0x175c00680390022 0x3414880030032 0x158c0784003800a 0x6000800d0006) (w 0x43284003805a 0x25040014007800a 0x4449787e68023 0x340008009000e)))) (q (q (q (w 0x1432780230006 0x2204000c00d0002 0x21414582c68007 0x3941e385e50286) (w 0x25d43df83850f1a 0x6c01580fd0006 0x1f341788a33095e 0x400982950592)) (q (w 0x43e682eb0f8a 0xc2c329800e800b 0x402003c6490a72 0x34c1d584bf027a) (w 0x60c2d384ff0a0e 0x1f243e787c70762 0x122422187b30f7e 0x44ba801305e2))) (q (q (w 0xbac01580050f8a 0xbc451980070006 0x110c1f683910f9a 0x1600082730002) (w 0x1f2c003c0011295 0x1f32002c005001b 0x9ca002c005028e 0x252c3e540118002)) (q (w 0xdea002c001000a 0x10cc3e38013855e 0x29940a182d908be 0xb241c280e50f1a) (w 0x110c14a801b0722 0x1f2c1f787c30ac6 0x4015800307f6 0x514009845e8033))))) (q (q (q (q (w 0x3643e380e50866 0x158c221800b06be 0x1f2c1f787c30f8a 0xac00183fb0032) (w 0x1a4002400b8002 0xbbc04989608027 0x69c60940198ac6 0x159c48785f5024e)) (q (w 0x643e382f50b7a 0x22c4048850f0b0e 0xf0c286848911de 0xde432b82550bae) (w 0x13840a28563000a 0xd7c1a883fb07de 0x422a80a70cbe 0x68c1e2878c8033))) (q (q (w 0x6436587c90a26 0xfbc2b1814509c2 0xd7c32f83510f96 0x2c00987c508aa) (w 0x19c41fd818f014e 0x40018693000a 0x1c7411080d48017 0x281c0f685b70eee)) (q (w 0xbbc4c584c50982 0x4e2b1816f06b2 0x3fc2fa85870d3d 0x16ec1c683950caa) (w 0xa5c12e806d0c86 0x1f1c1ad85670e06 0x9542eb87cf0026 0x1408e84170056)))) (q (q (q (w 0x84c1bb40138002 0x8f413240198bd2 0x1c4c0e98167083e 0x147c47880190b12) (w 0xec407a84a113e2 0x1b443e787c906ca 0x13d407885630026 0x474002867107f6)) (q (w 0x1f1a002c00b0006 0x137c04c86c105b6 0xd4420b802b0f9e 0xd7c05384550cbe) (w 0xe7a009c0010ac6 0x1f1c18b816f1252 0x8ec3cb4019882e 0x4cc00786a70162))) (q (q (w 0x214053828f0486 0x42e3864308fe 0xb941f082ac8037 0x6c069882f084a) (w 0x642e3839f05d2 0xf4428980850a1e 0x137c0d1878d0292 0x158c00987cf0f92)) (q (w 0xd7c32f835101e2 0x47400287c508aa 0xac053800b031e 0x163e580010006) (w 0x99413081671955 0x1400887b28017 0xae44774005800e 0x662ac8a768027))))))) (q (q (q (q (q (q (w 0x198c2168617002d 0x94452581bc802f 0x7fc0e8835b0b7e 0x164c002818f0062) (w 0x4c634401b8002 0x13d400287c101ae 0x2382009c0010cae 0xa144fd89f9075e)) (q (w 0x4c0e7814b033a 0x31a42ac816f11de 0x743e087c701ae 0x142bd85d709ea) (w 0x8e08e87cd0cae 0x21cc007810f0165 0x14c1e5835114ca 0x5c0a58161033e))) (q (q (w 0x1f1c2ac816f04b6 0x8c000801d089a 0x243c08f85f8801f 0x23bc04884c301be) (w 0x1efc06b80e90d42 0x1f3432b84f50f82 0x140624017800a 0x317c34b825e803b)) (q (w 0xd41bf40238c02 0x405a80cb018e 0xb2428183fe804f 0x254294836b1052) (w 0x63c067861b0c4a 0x26d2014c001000a 0x1245178a6506a6 0x10141ff89c9002a)))) (q (q (q (w 0x145c16481930a6e 0x63c29185250c2e 0x40b780050f82 0x1e340a1828a802b) (w 0x1a1a015c3a10766 0x4cc2f78351090a 0x714041828b0206 0x141c09e813f0f1a)) (q (w 0x41c42c402b8056 0x7e11f801f00c2 0xecc3c681430106 0xb607287bf0742) (w 0x1e3404183d3003d 0xb4283813d027e 0x3943df802b0696 0x834030818c803f))) (q (q (w 0x1e340e28083047e 0xabc09e85a50742 0x23a434e84ff07f2 0x1f1c0b78023183e) (w 0xf4c25c402b8ac6 0x4cc157847b036e 0x1e340e280830272 0xb4283813d027e)) (q (w 0x12fc00f832f0d06 0xb3415480150056 0x5bc01180290556 0x13d40c785f30f8e) (w 0x1a8401380e50b26 0x1f043df8563003a 0x13fa00ac001000a 0x994184869b0646))))) (q (q (q (q (w 0x1b5c37980db17c2 0x67c1bf8059021a 0x1a842b1816f00fe 0x7c00d87c6803f) (w 0x1efc00e80150296 0x1ecc00780170f82 0x1408e85d70006 0x46c0988182801f)) (q (w 0x113422c87c70b4e 0x1f242af80050012 0x28c11a8bc0802b 0x220c5a5800b0dea) (w 0x296c52e84c307d2 0x50447782170d42 0x13d43e680d70826 0x4743e080810762))) (q (q (w 0x28bc08688768017 0x3740b7818306fe 0x2a200bc6a10abe 0x99200dc4050172) (w 0x1b6c020816d007a 0x1d9434a869b0326 0xb2c3a58bbf14ba 0x130c00b801b059e)) (q (w 0x19c400e86a111e2 0x543df83b10016 0x1f043e480030abe 0x3c002811d0f66) (w 0x4a005c7cb0f86 0xa442a7804b02b2 0x209400487cf082e 0x3e00080050f82)))) (q (q (q (w 0x23bc3e382c91041 0x63c007855907fe 0xf8c00487cf0522 0x13d43e080bf104a) (w 0x400284170096 0x1f2419c88808013 0x400287c10012 0x44a587cb0016)) (q (w 0x2e00287c08013 0x31a007c001019d 0x411d40138002 0x5e000818e802b) (w 0xc4a00dc00102c1 0x112408240018002 0x243e187c50eb2 0x1f2400588250f9a))) (q (q (w 0x7e00487c4803b 0x17d419f85a5011d 0x640cf820f00a6 0x161c14c800f0296) (w 0x195c25388ef0cf2 0x105c0b78559023a 0x4c00a83d50892 0x5c2bd83890f96)) (q (w 0x514080400f844e 0x39426e82e90376 0x112429687bf08ca 0x3e113800f0f96) (w 0x7c007800703f1 0xc00e800b000a 0x6c192400f8f92 0x39426e8b3305b2)))))) (q (q (q (w 0x192409485670892 0x1f0c00f800f0f8e 0x3400f800b004a 0x1a02005c7b30f92) (w 0x2c2af87c70b4e 0x34007c01f0006 0xb6459980008027 0x146c07284dd0042)) (q (w 0x7c00984490c92 0x21c3df40018f9a 0x175c00f8693001e 0x3943ec40138016) (w 0x514365878d12ce 0x19c432786490892 0x4c0d185d70d26 0x5c327855f001e))) (q (q (w 0x2c000801f0006 0x1400f81f9001a 0x4743e54001800e 0x105c0fc40018002) (w 0x1400487c50002 0x887b3000e 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h28 h32 h44 h58 h59 h64 h76 h78 h79 h92 h96 h114 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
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
  have u14 := (R (R (R Z3946 u32 32) u78 78) u96 96)
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u53 := (R (R Z4073 u32 32) u96 96)
  have u117 := (R (R Z4074 u32 32) u96 96)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2601304 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4162,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1166 85),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 Z2925 57)⟩,⟨Z332,Z1447,(R u101 Z2317 101),Z3198⟩,⟨(R u92 (R u76 Z603 76) 92),Z1797,(R (R Z2457 u44 44) u176 176),Z3470⟩,⟨Z972,(R u37 Z1969 37),(R u114 Z2689 114),Z3865⟩⟩,⟨⟨(R u65 Z63 65),Z1218,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z2941 121)⟩,⟨Z406,(R u14 Z1517 14),(R u14 Z2345 14),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u14 Z687 14),Z1822,(R u114 Z2588 114),Z3525⟩,⟨(R (R Z1014 u28 28) u148 148),Z2011,(R u114 Z2798 114),Z4032⟩⟩,⟨⟨(R u65 Z116 65),(R u121 Z1280 121),Z2252,(R u121 Z3028 121)⟩,⟨(R u14 Z478 14),Z1597,Z2383,Z3298⟩,⟨(R (R (R Z802 u12 12) u15 15) u32 32),Z1870,Z2639,Z3644⟩,⟨(R u21 Z1077 21),Z2044,Z2840,(R (R Z4068 u32 32) u96 96)⟩⟩,⟨⟨(R u76 Z172 76),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u76 Z2268 76),(R u57 Z3124 57)⟩,⟨(R u79 (R u76 Z543 76) 79),(R u114 Z1755 114),(R u79 Z2417 79),Z3325⟩,⟨(R u114 Z929 114),(R u37 Z1913 37),Z2666,Z3757⟩,⟨(R u85 Z1110 85),Z2064,(R (R Z2880 u64 64) u184 184),Z4117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4166,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1170 85),Z2161,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u79 Z344 79),(R u21 Z1461 21),Z2329,Z3206⟩,⟨(R u76 Z613 76),Z1801,Z2480,Z3491⟩,⟨(R Z983 u81 81),(R u37 Z1974 37),Z2767,Z3871⟩⟩,⟨⟨(R u65 Z67 65),Z1227,Z2198,(R u121 Z2945 121)⟩,⟨(R Z429 u137 137),Z1533,(R u14 Z2349 14),Z3245⟩,⟨(R (R u14 Z695 14) u142 142),(R (R Z1840 u44 44) u164 164),(R u114 Z2592 114),Z3608⟩,⟨(R u92 Z1033 92),Z2022,Z2812,Z4038⟩⟩,⟨⟨(R u65 Z127 65),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u76 Z2256 76),(R u121 Z3039 121)⟩,⟨(R u76 Z489 76),Z1712,Z2390,Z3307⟩,⟨(R u76 Z821 76),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2644,Z3651⟩,⟨(R u21 Z1081 21),Z2048,Z2850,(R (R Z4075 u32 32) u96 96)⟩⟩,⟨⟨(R u76 Z176 76),(R u92 Z1372 92),(R u37 Z2278 37),(R u121 Z3138 121)⟩,⟨(R u76 Z547 76),Z1765,(R u79 Z2424 79),Z3352⟩,⟨Z942,(R u101 Z1935 101),(R u114 Z2675 114),Z3773⟩,⟨(R u21 Z1131 21),(R u57 Z2076 57),(R (R Z2885 u64 64) u184 184),Z4126⟩⟩⟩,⟨⟨⟨Z35,Z1188,Z2167,(R u121 Z2933 121)⟩,⟨(R Z374 u136 136),(R u85 Z1481 85),Z2335,Z3210⟩,⟨(R u79 Z660 79),Z1811,Z2485,Z3501⟩,⟨Z989,(R u101 Z1987 101),(R (R Z2778 u50 50) u53 53),Z3915⟩⟩,⟨⟨(R u65 Z71 65),(R u57 Z1242 57),Z2217,(R u121 (R u114 Z2977 114) 121)⟩,⟨(R u65 Z450 65),Z1566,Z2366,Z3261⟩,⟨(R u79 Z771 79),Z1845,Z2610,Z3612⟩,⟨(R u21 Z1046 21),Z2028,Z2823,Z4049⟩⟩,⟨⟨Z139,(R u92 Z1325 92),Z2260,(R u92 Z3085 92)⟩,⟨(R Z510 u78 78),(R (R Z1735 u33 33) u50 50),(R Z2408 u15 15),(R Z3316 u96 96)⟩,⟨Z900,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2652,Z3668⟩,⟨(R Z1102 u150 150),Z2052,(R Z2855 u117 117),Z4104⟩⟩,⟨⟨(R u76 Z182 76),(R u92 Z1422 92),(R u37 Z2290 37),Z3158⟩,⟨(R u79 Z555 79),Z1774,(R u79 Z2428 79),Z3412⟩,⟨Z946,(R u101 Z1939 101),Z2679,Z3813⟩,⟨(R u21 Z1142 21),(R u121 Z2100 121),Z2906,Z4137⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1201,Z2181,(R u121 Z2937 121)⟩,⟨Z401,Z1500,Z2341,Z3227⟩,⟨(R u14 Z677 14),(R Z1817 u97 97),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3519⟩,⟨Z1005,(R u101 Z1997 101),Z2793,Z4025⟩⟩,⟨⟨(R u1 Z92 1),(R u121 Z1268 121),Z2221,(R u121 (R u114 Z2981 114) 121)⟩,⟨(R u14 Z466 14),(R u79 Z1591 79),(R Z2377 u78 78),Z3292⟩,⟨(R u79 Z775 79),Z1866,(R (R Z2619 u59 59) u179 179),Z3635⟩,⟨(R u85 Z1062 85),Z2034,(R Z2832 u53 53),Z4061⟩⟩,⟨⟨Z157,Z1353,(R u76 Z2264 76),(R u57 Z3111 57)⟩,⟨(R (R Z533 u12 12) u15 15),Z1751,Z2413,Z3320⟩,⟨(R u114 Z924 114),(R u37 Z1908 37),Z2656,Z3752⟩,⟨(R u85 Z1106 85),Z2057,Z2862,Z4111⟩⟩,⟨⟨(R Z270 u5 5),(R u92 (R u76 Z1434 76) 92),(R u101 Z2304 101),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u92 (R u76 Z594 76) 92),Z1785,Z2439,Z3430⟩,⟨(R Z962 u17 17),Z1958,(R u114 Z2684 114),Z3823⟩,⟨(R u85 Z1156 85),(R Z2112 u97 97),Z2910,Z4150⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4163,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1167 85),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z2926 57)⟩,⟨(R u79 Z334 79),(R u21 Z1449 21),(R u101 Z2320 101),Z3200⟩,⟨(R u92 (R u76 Z605 76) 92),Z1798,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3471⟩,⟨Z980,(R u37 Z1970 37),Z2692,Z3866⟩⟩,⟨⟨(R u65 Z64 65),Z1220,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z2942 121)⟩,⟨(R u1 Z408 1),Z1518,Z2346,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u14 Z688 14),Z1825,(R u114 Z2589 114),Z3545⟩,⟨(R (R Z1015 u28 28) u148 148),Z2016,(R Z2803 u117 117),Z4033⟩⟩,⟨⟨(R u65 Z117 65),(R Z1282 u81 81),(R u76 Z2253 76),(R u121 Z3036 121)⟩,⟨Z479,(R u79 Z1598 79),Z2385,Z3301⟩,⟨(R u79 (R u76 Z808 76) 79),(R u37 Z1873 37),Z2641,Z3645⟩,⟨(R u21 Z1078 21),Z2045,Z2841,(R (R Z4069 u32 32) u96 96)⟩⟩,⟨⟨Z173,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u76 Z2269 76),(R Z3129 u53 53)⟩,⟨(R u79 (R u76 Z544 76) 79),(R u114 Z1757 114),(R u79 Z2418 79),Z3327⟩,⟨(R Z930 u81 81),(R u101 Z1932 101),Z2667,Z3765⟩,⟨(R u85 Z1111 85),(R u57 Z2067 57),(R (R Z2881 u64 64) u184 184),Z4121⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4167,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1171 85),Z2164,(R u121 Z2930 121)⟩,⟨(R u79 Z346 79),(R u21 Z1462 21),Z2330,Z3207⟩,⟨Z618,Z1808,Z2482,Z3495⟩,⟨(R Z985 u81 81),(R Z1983 u167 167),Z2768,Z3872⟩⟩,⟨⟨(R u65 Z68 65),(R Z1230 u96 96),Z2201,(R u121 Z2973 121)⟩,⟨(R u65 Z434 65),Z1544,Z2356,Z3258⟩,⟨(R (R u14 Z696 14) u142 142),(R (R Z1842 u44 44) u164 164),(R u114 Z2593 114),Z3609⟩,⟨(R u92 Z1035 92),Z2023,Z2813,Z4043⟩⟩,⟨⟨(R u65 Z128 65),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2257,(R u121 Z3040 121)⟩,⟨(R u76 Z499 76),Z1723,Z2394,(R Z3312 u96 96)⟩,⟨Z883,(R u101 Z1889 101),Z2645,Z3661⟩,⟨(R u21 Z1082 21),Z2049,Z2851,(R (R Z4076 u32 32) u96 96)⟩⟩,⟨⟨(R u76 Z178 76),(R u92 Z1376 92),(R u37 Z2281 37),(R u121 Z3143 121)⟩,⟨(R u76 Z548 76),Z1770,Z2425,Z3372⟩,⟨Z943,(R u101 Z1936 101),(R u114 Z2676 114),Z3774⟩,⟨(R u21 Z1133 21),(R u57 Z2080 57),Z2889,Z4129⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1189,Z2168,(R u121 Z2934 121)⟩,⟨(R Z376 u136 136),(R u85 Z1487 85),(R u14 Z2336 14),Z3211⟩,⟨(R (R Z669 u69 69) u78 78),(R Z1813 u97 97),Z2486,Z3505⟩,⟨Z992,(R u101 Z1988 101),(R u114 Z2790 114),Z3916⟩⟩,⟨⟨Z87,(R u57 Z1245 57),Z2218,(R u121 Z2978 121)⟩,⟨Z455,Z1571,Z2367,Z3262⟩,⟨(R u79 Z772 79),Z1850,(R (R Z2615 u59 59) u179 179),Z3613⟩,⟨(R u21 Z1050 21),Z2029,Z2824,(R (R Z4050 u32 32) u96 96)⟩⟩,⟨⟨Z141,Z1339,Z2261,Z3099⟩,⟨Z512,(R (R Z1737 u33 33) u50 50),Z2409,Z3317⟩,⟨(R (R Z906 u17 17) u50 50),Z1905,Z2653,Z3670⟩,⟨(R u85 Z1103 85),Z2053,(R Z2856 u117 117),Z4105⟩⟩,⟨⟨(R u76 Z184 76),(R u92 (R u76 Z1423 76) 92),(R u37 Z2291 37),Z3178⟩,⟨(R u79 Z556 79),Z1775,Z2429,Z3424⟩,⟨Z954,(R u101 Z1940 101),Z2680,Z3816⟩,⟨(R u21 Z1143 21),(R u121 Z2102 121),Z2907,Z4138⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z1203 u32 32),Z2183,(R u121 Z2938 121)⟩,⟨Z403,(R u14 Z1506 14),(R u14 Z2342 14),Z3231⟩,⟨(R u14 Z681 14),Z1818,(R u121 (R u114 Z2516 114) 121),Z3521⟩,⟨(R (R Z1010 u28 28) u148 148),(R u101 Z1998 101),Z2794,Z4027⟩⟩,⟨⟨(R u1 Z102 1),(R u121 Z1271 121),Z2222,(R u121 Z2982 121)⟩,⟨Z469,Z1592,(R Z2379 u78 78),Z3293⟩,⟨(R u79 Z776 79),Z1867,Z2626,Z3639⟩,⟨(R u85 Z1066 85),Z2035,Z2837,Z4063⟩⟩,⟨⟨Z160,Z1355,(R u76 Z2265 76),(R u57 Z3112 57)⟩,⟨(R (R Z534 u12 12) u15 15),(R u114 Z1752 114),Z2414,Z3321⟩,⟨(R u114 Z925 114),(R u37 Z1910 37),Z2657,Z3754⟩,⟨(R u85 Z1107 85),Z2058,Z2863,Z4112⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R u92 (R u76 Z1436 76) 92),(R u101 Z2311 101),(R (R Z3183 u58 58) u190 190)⟩,⟨(R u92 (R u76 Z597 76) 92),(R Z1788 u33 33),Z2444,Z3445⟩,⟨Z968,(R u37 Z1959 37),(R u114 Z2685 114),Z3824⟩,⟨(R u85 Z1157 85),Z2117,Z2911,Z4151⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4164,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1168 85),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u57 Z2927 57)⟩,⟨(R u79 Z335 79),(R u21 Z1452 21),(R u101 Z2322 101),Z3204⟩,⟨(R u92 (R u76 Z610 76) 92),Z1799,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3488⟩,⟨Z981,(R u37 Z1971 37),Z2698,Z3868⟩⟩,⟨⟨(R u65 Z65 65),Z1221,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z2943 121)⟩,⟨(R u1 Z414 1),(R u14 Z1519 14),(R u14 Z2347 14),Z3240⟩,⟨(R u14 Z689 14),Z1831,(R u114 Z2590 114),Z3546⟩,⟨Z1016,Z2017,Z2806,Z4034⟩⟩,⟨⟨(R u65 Z118 65),Z1288,Z2254,(R u121 Z3037 121)⟩,⟨(R Z483 u12 12),(R u79 Z1599 79),Z2387,Z3302⟩,⟨(R u79 (R u76 Z810 76) 79),(R u37 Z1875 37),Z2642,Z3647⟩,⟨(R u21 Z1079 21),Z2046,Z2842,(R (R Z4070 u32 32) u96 96)⟩⟩,⟨⟨Z174,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2270,(R u121 Z3132 121)⟩,⟨(R u79 (R u76 Z545 76) 79),(R u114 Z1758 114),Z2420,Z3328⟩,⟨Z936,(R u101 Z1933 101),(R Z2670 u50 50),Z3767⟩,⟨(R u85 Z1112 85),(R u57 Z2070 57),(R Z2882 u184 184),Z4122⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1180,Z2165,(R u121 Z2931 121)⟩,⟨(R Z349 u69 69),(R u21 Z1467 21),Z2332,Z3208⟩,⟨(R (R Z644 u5 5) u15 15),Z1809,Z2483,Z3496⟩,⟨(R Z986 u81 81),(R u101 Z1985 101),Z2769,(R (R Z3903 u32 32) u96 96)⟩⟩,⟨⟨(R u65 Z69 65),Z1235,Z2207,(R u121 (R u114 Z2974 114) 121)⟩,⟨(R u65 Z437 65),(R (R Z1547 u78 78) u96 96),Z2358,Z3259⟩,⟨(R u79 Z751 79),(R (R Z1843 u44 44) u164 164),Z2594,Z3610⟩,⟨Z1038,Z2025,Z2814,Z4046⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u76 Z2258 76),(R u121 Z3041 121)⟩,⟨(R u76 Z500 76),Z1725,Z2399,(R Z3314 u96 96)⟩,⟨Z894,(R u101 Z1891 101),Z2646,Z3663⟩,⟨(R u21 Z1083 21),Z2050,Z2852,(R (R Z4077 u32 32) u96 96)⟩⟩,⟨⟨Z180,Z1384,(R u37 Z2284 37),(R u121 Z3144 121)⟩,⟨(R u79 Z551 79),Z1771,(R u79 Z2426 79),Z3384⟩,⟨Z944,(R u101 Z1937 101),(R u114 Z2677 114),Z3800⟩,⟨(R u21 Z1140 21),(R u121 Z2093 121),Z2893,Z4130⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1194,Z2169,(R u121 Z2935 121)⟩,⟨(R Z377 u136 136),(R u85 Z1490 85),(R u14 Z2339 14),Z3225⟩,⟨(R u14 Z672 14),(R Z1814 u97 97),Z2487,Z3506⟩,⟨Z995,(R u101 Z1995 101),(R u114 Z2791 114),(R (R Z4019 u32 32) u96 96)⟩⟩,⟨⟨Z88,(R u57 Z1248 57),Z2219,(R u121 Z2979 121)⟩,⟨Z459,(R (R Z1574 u15 15) u32 32),Z2369,Z3263⟩,⟨(R u79 Z773 79),Z1857,(R (R Z2616 u59 59) u179 179),Z3632⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2030,(R Z2829 u53 53),Z4053⟩⟩,⟨⟨Z147,Z1341,(R u76 Z2262 76),Z3105⟩,⟨Z528,Z1749,Z2411,Z3318⟩,⟨(R (R Z908 u17 17) u50 50),(R u37 Z1906 37),Z2654,Z3689⟩,⟨(R u85 Z1104 85),Z2054,(R Z2858 u117 117),Z4107⟩⟩,⟨⟨(R u76 Z185 76),(R u92 (R u76 Z1428 76) 92),(R u37 Z2296 37),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z557 79),Z1782,Z2435,Z3425⟩,⟨Z956,(R u101 Z1941 101),Z2681,Z3817⟩,⟨(R u21 Z1144 21),(R u121 Z2106 121),Z2908,Z4139⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1206 u32 32),Z2185,(R u121 Z2939 121)⟩,⟨Z404,Z1507,Z2343,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u14 Z683 14),Z1819,(R u114 Z2579 114),Z3522⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z2000 101),(R u114 Z2796 114),Z4030⟩⟩,⟨⟨(R u1 Z103 1),(R u121 Z1274 121),Z2250,(R u121 Z3026 121)⟩,⟨(R u14 Z476 14),(R u79 Z1595 79),(R Z2380 u78 78),Z3295⟩,⟨Z777,Z1868,Z2630,Z3641⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2042,Z2838,Z4064⟩⟩,⟨⟨(R Z162 u12 12),Z1358,Z2266,(R u57 Z3117 57)⟩,⟨(R u79 (R u76 Z539 76) 79),Z1753,(R u79 Z2415 79),Z3322⟩,⟨(R u114 Z927 114),(R u37 Z1911 37),Z2664,Z3755⟩,⟨(R u85 Z1108 85),Z2060,Z2869,Z4113⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R u92 (R u76 Z1440 76) 92),(R u101 Z2313 101),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u92 (R u76 Z599 76) 92),(R Z1791 u33 33),Z2450,Z3446⟩,⟨Z969,(R u37 Z1960 37),(R u114 Z2686 114),Z3825⟩,⟨(R u85 Z1158 85),Z2135,(R u57 Z2923 57),Z4152⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4165,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u85 Z1169 85),Z2154,(R u57 Z2928 57)⟩,⟨(R u79 Z343 79),(R u21 Z1456 21),Z2325,Z3205⟩,⟨(R u92 (R u76 Z611 76) 92),Z1800,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3489⟩,⟨Z982,(R u37 Z1972 37),Z2753,Z3870⟩⟩,⟨⟨(R u65 Z66 65),Z1224,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z2944 121)⟩,⟨(R u1 Z420 1),(R u14 Z1520 14),(R u14 Z2348 14),Z3241⟩,⟨(R (R u14 Z692 14) u142 142),(R (R Z1839 u44 44) u164 164),(R u114 Z2591 114),Z3606⟩,⟨(R u92 Z1020 92),Z2019,Z2811,(R (R Z4035 u32 32) u96 96)⟩⟩,⟨⟨(R u65 Z126 65),Z1305,Z2255,(R u121 Z3038 121)⟩,⟨(R u76 Z488 76),(R Z1601 u96 96),Z2388,Z3304⟩,⟨(R u79 Z812 79),(R u37 Z1879 37),Z2643,Z3649⟩,⟨(R u21 Z1080 21),Z2047,Z2849,(R (R Z4072 u32 32) u96 96)⟩⟩,⟨⟨(R u76 Z175 76),(R u92 Z1369 92),Z2276,(R u121 Z3137 121)⟩,⟨(R u76 Z546 76),(R Z1760 u97 97),(R u79 Z2421 79),Z3351⟩,⟨Z941,(R u101 Z1934 101),(R u114 Z2674 114),Z3769⟩,⟨(R u21 Z1130 21),(R u57 Z2074 57),(R (R Z2884 u64 64) u184 184),Z4123⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1182,Z2166,(R u121 Z2932 121)⟩,⟨Z370,(R u85 Z1475 85),(R u14 Z2333 14),Z3209⟩,⟨(R u79 Z657 79),Z1810,Z2484,Z3500⟩,⟨(R Z988 u81 81),(R u101 Z1986 101),(R (R Z2776 u50 50) u53 53),Z3909⟩⟩,⟨⟨(R u65 Z70 65),(R u57 Z1239 57),Z2214,(R u121 Z2975 121)⟩,⟨(R u65 Z449 65),Z1553,Z2361,Z3260⟩,⟨(R u79 Z760 79),(R (R Z1844 u44 44) u164 164),Z2607,Z3611⟩,⟨(R u21 Z1044 21),Z2026,Z2815,Z4048⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u76 Z2259 76),Z3052⟩,⟨(R u76 Z501 76),Z1727,(R Z2406 u15 15),(R Z3315 u96 96)⟩,⟨Z897,(R u101 Z1895 101),Z2647,Z3665⟩,⟨(R u21 Z1085 21),Z2051,(R Z2853 u117 117),(R (R Z4078 u32 32) u96 96)⟩⟩,⟨⟨(R u76 Z181 76),Z1393,(R u37 Z2287 37),(R Z3155 u117 117)⟩,⟨Z554,Z1773,(R u79 Z2427 79),Z3385⟩,⟨Z945,(R u101 Z1938 101),Z2678,Z3810⟩,⟨(R u21 Z1141 21),(R u121 Z2096 121),Z2902,Z4134⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1195,Z2170,(R u121 Z2936 121)⟩,⟨Z400,Z1496,Z2340,Z3226⟩,⟨(R u14 Z674 14),(R Z1815 u97 97),Z2488,Z3517⟩,⟨Z1001,(R u101 Z1996 101),(R u114 Z2792 114),Z4022⟩⟩,⟨⟨(R u1 Z90 1),(R u57 Z1251 57),Z2220,(R u121 (R u114 Z2980 114) 121)⟩,⟨(R u14 Z465 14),(R (R Z1577 u15 15) u32 32),Z2372,Z3291⟩,⟨(R u79 Z774 79),Z1865,(R (R Z2618 u59 59) u179 179),Z3633⟩,⟨(R u85 Z1060 85),Z2031,(R Z2830 u53 53),Z4058⟩⟩,⟨⟨Z151,Z1352,Z2263,(R u57 Z3106 57)⟩,⟨Z532,(R u114 Z1750 114),(R u79 Z2412 79),Z3319⟩,⟨(R u114 Z922 114),(R u37 Z1907 37),Z2655,Z3694⟩,⟨(R u85 Z1105 85),Z2055,Z2859,Z4110⟩⟩,⟨⟨(R u76 Z187 76),(R u92 (R u76 Z1430 76) 92),(R Z2299 u173 173),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z558,Z1784,Z2437,Z3427⟩,⟨(R Z959 u17 17),Z1957,Z2683,Z3820⟩,⟨(R Z1154 u151 151),(R u121 Z2109 121),Z2909,Z4140⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1215,Z2188,(R u121 Z2940 121)⟩,⟨Z405,(R u14 Z1510 14),(R u14 Z2344 14),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u14 Z684 14),Z1821,(R u114 Z2586 114),Z3524⟩,⟨(R (R Z1013 u28 28) u148 148),Z2009,(R u114 Z2797 114),Z4031⟩⟩,⟨⟨(R u1 Z104 1),(R u121 Z1277 121),Z2251,(R u121 Z3027 121)⟩,⟨(R u14 Z477 14),(R u79 Z1596 79),Z2382,Z3296⟩,⟨(R u14 Z792 14),Z1869,Z2636,Z3642⟩,⟨Z1076,Z2043,Z2839,(R (R Z4067 u32 32) u96 96)⟩⟩,⟨⟨(R Z163 u12 12),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u76 Z2267 76),(R u57 Z3118 57)⟩,⟨(R u76 Z542 76),(R u114 Z1754 114),Z2416,Z3323⟩,⟨(R u114 Z928 114),(R u37 Z1912 37),Z2665,Z3756⟩,⟨(R u85 Z1109 85),Z2061,Z2875,Z4114⟩⟩,⟨⟨(R u79 Z331 79),(R (R u92 Z1442 92) u96 96),(R u101 Z2316 101),Z3187⟩,⟨(R u92 (R u76 Z601 76) 92),Z1796,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3469⟩,⟨Z971,(R u37 Z1961 37),(R u114 Z2687 114),Z3854⟩,⟨(R u85 Z1159 85),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z2924 57),Z4153⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
