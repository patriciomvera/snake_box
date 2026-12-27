import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2741022 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16912769148) (lf 57349) (lf 57349)) (lf 8560118009301034107016) (lf 1053962173398220994) (lf 2056403)) (node (node (lf 42333143965709) (lf 17046683734) (lf 42333143965709) (lf 42333143965709)) (lf 11216124826914795126800) (lf 51682885648406) (lf 3187075)) (node (lf 18143619768341) (lf 101717107974313) (lf 130307497435301) (lf 3326271)) (node (lf 88253503491431971867082756) (lf 17248526513) (lf 139104127590573) (lf 126453501706256))) (node (node (node (lf 1409359877) (lf 100067638165556) (lf 1409359877) (lf 1409359877)) (lf 1053944579064430754) (lf 1695823) (lf 114248139091603012690067514)) (node (node (lf 2951695233922430500872) (lf 131956831289446) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 1466419) (lf 53332555816989) (lf 3162383)) (node (lf 14698373275) (lf 16845856923) (lf 495452590436827174) (lf 3342667)) (node (lf 1368103) (lf 1728707) (lf 110621361578709332567638062) (lf 15301640216))) (node (node (node (lf 1006706695) (lf 125356540198966) (lf 1006706695) (lf 1006706695)) (lf 15906218125) (lf 16040845519) (lf 141304224768237)) (node (lf 12013707411) (lf 33538661720085) (lf 69825498701903) (lf 3195173)) (node (lf 999887088542466190) (lf 16980091061) (lf 132506789388457) (lf 3211615)) (node (lf 100616656707719) (lf 12027736546106338197510) (lf 62129856946257) (lf 15301640220))) (node (node (node (lf 7305658333200028598407) (lf 1925187) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12819226791) (lf 6107619411) (lf 69827176546366)) (node (lf 12147925139) (lf 34088551858214) (lf 53332488618016) (lf 3178801)) (node (lf 417827) (lf 17114325167) (lf 62129722662957) (lf 3252619)) (node (lf 26391030841380) (lf 1908945) (lf 8892402629997261095088) (lf 1597603)))) (node (node (node (node (lf 286727) (lf 100066832859176) (lf 286727) (lf 286727)) (lf 483375) (lf 7315529805) (lf 1728691)) (node (node (lf 112709673787525) (lf 1925216) (lf 112709673787525) (lf 112709673787525)) (lf 11879702673) (lf 6376104027) (lf 3260675)) (node (lf 144128933447761928) (lf 1531963) (lf 1062975421309026468) (lf 3227973)) (node (lf 95119098552453) (lf 1153025970829459632) (lf 9298240007368015970476) (lf 138548129792016))) (node (node (node (lf 4630683653) (lf 12080382004) (lf 4630683653) (lf 4630683653)) (lf 7315267629) (lf 6375989319) (lf 17114816731)) (node (node (lf 7674638247921714299016) (lf 16108052592) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3959873587) (lf 68725987057693) (lf 3326229)) (node (lf 33537319477269) (lf 68723570860085) (lf 9076870068535266394278) (lf 3260753)) (node (lf 56628540153895) (lf 1459208065340948484) (lf 132507192058031) (lf 16107044888))) (node (node (node (lf 1543626759) (lf 131953610063926) (lf 1543626759) (lf 1543626759)) (lf 3288719375) (lf 62128917192783) (lf 141304224522429)) (node (lf 14161240211) (lf 32988905898004) (lf 12913288357382577635406) (lf 3162407)) (node (lf 999903581216882830) (lf 69823216705591) (lf 1925227) (lf 3342691)) (node (lf 127005875364007) (lf 127007486173319) (lf 62129789829200) (lf 16107044892))) (node (node (node (lf 13745036271621) (lf 16107724912) (lf 13745036271621) (lf 13745036271621)) (lf 16040452239) (lf 1728659) (lf 9445881521099734106334)) (node (lf 30238247673875) (lf 101717107957927) (lf 15504023779) (lf 3309873)) (node (lf 1466531) (lf 17114325179) (lf 68726792429613) (lf 9663873040)) (node (lf 97318121824421) (lf 745549) (lf 1007715) (lf 1335392)))) (node (node (node (node (lf 1597573) (lf 11275075624) (lf 1597573) (lf 1597573)) (lf 1417379) (lf 6241755149) (lf 16577781943)) (node (node (lf 11745239183) (lf 126459138850916) (lf 11745239183) (lf 11745239183)) (lf 132503030833321) (lf 6376087579) (lf 3178761)) (node (lf 17593863929864) (lf 4228341811) (lf 61029808365607) (lf 3227975)) (node (lf 125905424130181) (lf 1153024871049330848) (lf 62129856897071) (lf 1335320))) (node (node (node (lf 11074084997) (lf 15772057652) (lf 11074084997) (lf 11074084997)) (lf 3984766962290204639244) (lf 7449731087) (lf 2072701)) (node (node (lf 1204243) (lf 17047576702) (lf 1204243) (lf 1204243)) (lf 12550840499) (lf 16980353243) (lf 3326231)) (node (lf 3394345040695296950284) (lf 68723570810909) (lf 9076870067985174806694) (lf 3227987)) (node (lf 56628540137479) (lf 15369543813) (lf 140203773452495) (lf 1335324))) (node (node (node (lf 2582715319200744800263) (lf 1597526) (lf 2582715319200744800263) (lf 2582715319200744800263)) (lf 7449468967) (lf 12396644407632502292496) (lf 1153060609606779068)) (node (lf 29138736029715) (lf 846777897163571364) (lf 53332690051153) (lf 3309863)) (node (lf 53328528777233) (lf 1432213954964701230) (lf 1007723) (lf 3309933)) (node (lf 8486285992611741450374) (lf 1712327) (lf 62129655382064) (lf 11275624488))) (node (node (node (lf 9740061023700435124228) (lf 17047249022) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 62125695688745) (lf 14161584277) (lf 9445881518900173848766)) (node (lf 47832447000599) (lf 135801968320663) (lf 55531981545509) (lf 3195197)) (node (lf 24741763391493) (lf 17114325167) (lf 110016824868412175078228012) (lf 92368640737296)) (node (lf 128104984289447) (lf 1695949) (lf 811059) (lf 15436374118)))) (node (node (node (node (lf 1335443) (lf 15771959336) (lf 1335443) (lf 1335443)) (lf 1532079) (lf 13758931085) (lf 8389615675)) (node (node (lf 927837190414786694) (lf 138553766936676) (lf 927837190414786694) (lf 927837190414786694)) (lf 16174686377) (lf 14967070875) (lf 3326217)) (node (lf 1270064574820999186) (lf 12819341499) (lf 60480052543526) (lf 3195211)) (node (lf 125906229436549) (lf 680003) (lf 69826438291535) (lf 548888))) (node (node (node (lf 11074183301) (lf 12214362166) (lf 11074183301) (lf 11074183301)) (lf 11611185293) (lf 16040730831) (lf 68727664902236)) (node (lf 5570224147) (lf 12550824083) (lf 53332690034775) (lf 3293467)) (node (lf 14966595735) (lf 12685107381) (lf 16175145191) (lf 3178845)) (node (lf 88859811120685952352403462) (lf 56630687948871) (lf 8855513644349823500462) (lf 548892))) (node (node (node (lf 11208351879) (lf 15302418532) (lf 11208351879) (lf 11208351879)) (lf 11879702695) (lf 16174948557) (lf 69827243663423)) (node (lf 29138736029701) (lf 846777897163456660) (lf 53332622934096) (lf 3244331)) (node (lf 1319057) (lf 12819292335) (lf 2056427) (lf 3244399)) (node (lf 26940786663461) (lf 15637995657) (lf 141303419347153) (lf 12215148598))) (node (node (node (lf 11342520453) (lf 876630) (lf 11342520453) (lf 11342520453)) (lf 62125695672337) (lf 52232641470535) (lf 17249067249)) (node (lf 10256777044238822162438) (lf 9076626847213796245654) (lf 59380406452260) (lf 3211583)) (node (lf 55528088969221) (lf 12819243169) (lf 139104396091597) (lf 13087408144)) (node (lf 8560118009301034123428) (lf 1794255) (lf 2023651) (lf 1925283))))) (node (node (node (node (node (lf 155653) (lf 17046683683) (lf 155653) (lf 155653)) (lf 385069) (lf 1679437) (lf 2056371)) (node (node (lf 9887652997286160605188) (lf 15301640288) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 11879702697) (lf 47834259308566) (lf 3195139)) (node (lf 13745439023113) (lf 12416639145) (lf 1062977070778040516) (lf 3350935)) (node (lf 88255274378863047984037892) (lf 17248493745) (lf 130307497500845) (lf 9664552976))) (node (node (node (lf 2483101701) (lf 12080144436) (lf 2483101701) (lf 2483101701)) (lf 1417261) (lf 5436465223) (lf 17114833147)) (node (node (lf 2951695242168969052168) (lf 138553901154406) (lf 2951695242168969052168) (lf 2951695242168969052168)) (lf 3691421747) (lf 68725718605853) (lf 3211535)) (node (lf 119859250946194) (lf 9224227824150620029082) (lf 131407277777063) (lf 3178833)) (node (lf 30239724216359) (lf 1859779) (lf 110621361574202983892762670) (lf 15435874328))) (node (node (node (lf 1543577607) (lf 126456051843126) (lf 1543577607) (lf 1543577607)) (lf 1433647) (lf 16040714383) (lf 141304224768221)) (node (lf 14161191059) (lf 32988906012708) (lf 69825364451415) (lf 3227941)) (node (lf 999903581619568790) (lf 16980091053) (lf 15638241449) (lf 3318163)) (node (lf 127005875314855) (lf 15503843527) (lf 62129856946225) (lf 15435874332))) (node (node (node (lf 1122313) (lf 1597547) (lf 1122313) (lf 1122313)) (lf 11745419407) (lf 5839151123) (lf 69827176415294)) (node (lf 12147925125) (lf 34088551858198) (lf 1859683) (lf 3211569)) (node (lf 811043) (lf 2089151) (lf 68727060930637) (lf 3187075)) (node (lf 22542538801160) (lf 1712265) (lf 9445818464107209818288) (lf 704547)))) (node (node (node (node (lf 9518817198302440767492) (lf 11274838056) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 876603) (lf 6241755205) (lf 1126035161941164210)) (node (node (lf 112161729912964) (lf 16107044960) (lf 112161729912964) (lf 112161729912964)) (lf 16174686383) (lf 6241869907) (lf 3293443)) (node (lf 17593863946260) (lf 4228358203) (lf 1062977070777794724) (lf 3342661)) (node (lf 125905692598437) (lf 1153025970829459616) (lf 1957999) (lf 139647641436176))) (node (node (node (lf 4630814725) (lf 125356405981236) (lf 4630814725) (lf 4630814725)) (lf 4094009381) (lf 7449731143) (lf 17114816699)) (node (node (lf 7674638256168252850316) (lf 16912449643) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3691405331) (lf 68725718491165) (lf 3211543)) (node (lf 51129505521685) (lf 68723570860061) (lf 8781695141208057757862) (lf 3293521)) (node (lf 56627600613383) (lf 15369609413) (lf 140203907735759) (lf 16912449560))) (node (node (node (lf 2617434119) (lf 138550679928886) (lf 2617434119) (lf 2617434119)) (lf 7449485359) (lf 62128917192781) (lf 139104127525053)) (node (lf 7748434236364146507923) (lf 103915996995749) (lf 17114587355) (lf 3211559)) (node (lf 1318945) (lf 69823216672815) (lf 893035) (lf 3178861)) (node (lf 127005338427527) (lf 1035941177349128326) (lf 62129789829168) (lf 16912449564))) (node (node (node (lf 22541666164741) (lf 16912449603) (lf 22541666164741) (lf 22541666164741)) (lf 8781505959783715618958) (lf 1810643) (lf 9445881521099734106302)) (node (lf 47830433718291) (lf 101717107859607) (lf 8634112179769926238370) (lf 3326257)) (node (lf 1859747) (lf 12819292335) (lf 68726792233005) (lf 9663905808)) (node (lf 101716168335525) (lf 745551) (lf 1007699) (lf 15301640227)))) (node (node (node (node (lf 1204359) (lf 125355600674856) (lf 1204359) (lf 1204359)) (lf 1532077) (lf 3984911095072614285324) (lf 2056315)) (node (node (lf 13892722831) (lf 15301697636) (lf 13892722831) (lf 13892722831)) (lf 11879686289) (lf 4501428942933745877018) (lf 3211529)) (node (lf 1269787) (lf 4228341787) (lf 56631493189671) (lf 3293511)) (node (lf 99517413499013) (lf 1597507) (lf 69826572574799) (lf 11274616856))) (node (node (node (lf 10000375941) (lf 131953475846196) (lf 10000375941) (lf 10000375941)) (lf 11879686309) (lf 4058707078566841466894) (lf 68727732019261)) (node (node (lf 1543675923) (lf 138554572243056) (lf 1543675923) (lf 1543675923)) (lf 12148170899) (lf 16980353229) (lf 3195163)) (node (lf 3394471143134332141580) (lf 68723570745373) (lf 132506789404901) (lf 3277139)) (node (lf 88858040197222780681601030) (lf 15369609413) (lf 140203773452463) (lf 11274616860))) (node (node (node (lf 10134560903) (lf 786499) (lf 10134560903) (lf 10134560903)) (lf 4228243471) (lf 12396716465226540220432) (lf 1139548160517701820)) (node (lf 29139004465171) (lf 846777897163571348) (lf 53332690051105) (lf 3326247)) (node (lf 53328528744465) (lf 12819325111) (lf 1941739) (lf 3342701)) (node (lf 8486322021408760414342) (lf 14027382921) (lf 141303419363565) (lf 12080021539))) (node (node (node (lf 9731907719) (lf 786518) (lf 9731907719) (lf 9731907719)) (lf 62125695688721) (lf 1810581) (lf 9408965512754617893054)) (node (lf 47832446984211) (lf 7010591510958326464662) (lf 59380406698052) (lf 3277117)) (node (lf 55528357437477) (lf 12819341489) (lf 139104396091621) (lf 98965710602256)) (node (lf 101716705222821) (lf 1679555) (lf 679987) (lf 876579)))) (node (node (node (node (lf 1597587) (lf 131952670539816) (lf 1597587) (lf 1597587)) (lf 1925295) (lf 15906611405) (lf 8523833435)) (node (node (lf 1187857) (lf 139653278580836) (lf 1187857) (lf 1187857)) (lf 132503030800529) (lf 9224371956933029675162) (lf 3178765)) (node (lf 1270064576834273307) (lf 16845873339) (lf 495452590436827174) (lf 3244363)) (node (lf 6641602578041397330052) (lf 811075) (lf 69826438291503) (lf 1597464))) (node (node (node (lf 13221798021) (lf 13087719478) (lf 13221798021) (lf 13221798021)) (lf 15906218149) (lf 14966972615) (lf 68727664902204)) (node (lf 3025491222364862709779) (lf 1482805) (lf 69825498701915) (lf 3326235)) (node (lf 10403111055) (lf 16980091067) (lf 132506789404841) (lf 3277149)) (node (lf 100617059377319) (lf 56630687883271) (lf 9372026984762365821102) (lf 1597468))) (node (node (node (lf 11208417415) (lf 15435874371) (lf 11208417415) (lf 11208417415)) (lf 12819243183) (lf 14027432081) (lf 69827243532351)) (node (lf 29139004465157) (lf 1499191) (lf 53332622934048) (lf 3260715)) (node (lf 1335331) (lf 1564855) (lf 1941613) (lf 3285391)) (node (lf 22542605918217) (lf 1712325) (lf 132507057660081) (lf 548899))) (node (node (node (lf 11342585993) (lf 1925206) (lf 11342585993) (lf 11342585993)) (lf 62125695639569) (lf 47834326425623) (lf 17249050865)) (node (lf 12282159251) (lf 9076653869361651826838) (lf 128108474425509) (lf 3244351)) (node (lf 29140078338053) (lf 17248542897) (lf 139104396091565) (lf 9664380944)) (node (lf 8560081976655523119240) (lf 1925327) (lf 2023635) (lf 16107044899))))) (node (node (node (node (node (lf 286725) (lf 17046986878) (lf 286725) (lf 286725)) (lf 483373) (lf 5436448837) (lf 1859795)) (node (node (lf 9887797121270329483268) (lf 15435874400) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 97318524493969) (lf 51682885550102) (lf 3227907)) (node (lf 18143619768329) (lf 12416622761) (lf 1062977070778040484) (lf 3178821)) (node (lf 88255274414894044026257412) (lf 17248428193) (lf 139104127393965) (lf 15771762704))) (node (node (node (lf 4630585349) (lf 13087703092) (lf 4630585349) (lf 4630585349)) (lf 3288703013) (lf 6376005711) (lf 16980599003)) (node (node (lf 6493974569610265067656) (lf 139653412798566) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3959857203) (lf 68725987057741) (lf 3178773)) (node (lf 18143888236565) (lf 1548349) (lf 128108608413863) (lf 3211601)) (node (lf 56628003282983) (lf 1613893) (lf 140203907735783) (lf 876568))) (node (node (node (lf 2617319431) (lf 12214689846) (lf 2617319431) (lf 2617319431)) (lf 3288719399) (lf 8781650092566125265038) (lf 141304224653533)) (node (lf 10403111059) (lf 32988906012692) (lf 69825364418639) (lf 3309861)) (node (lf 999903581619568782) (lf 139100905971885) (lf 16175145129) (lf 3162467)) (node (lf 127004935774343) (lf 13893165191) (lf 62129856716849) (lf 876572))) (node (node (node (lf 13745036271623) (lf 1925315) (lf 13745036271623) (lf 13745036271623)) (lf 16040452263) (lf 12470404365078690807826) (lf 69826371108926)) (node (lf 98966046916740) (lf 30239925518358) (lf 6913040483) (lf 3244337)) (node (lf 1351843) (lf 12819325111) (lf 68727060930605) (lf 3195259)) (node (lf 26391030841352) (lf 1044949476048404616) (lf 9445818464106941382832) (lf 1335382)))) (node (node (node (node (lf 1106053) (lf 13087604776) (lf 1106053) (lf 1106053)) (lf 10994736881380318609442) (lf 7315497029) (lf 17114783975)) (node (node (lf 1216014783430656015) (lf 16912449632) (lf 1216014783430656015) (lf 1216014783430656015)) (lf 132503030849681) (lf 8255152219) (lf 3326211)) (node (lf 13745371906056) (lf 4094124083) (lf 1892455) (lf 3162439)) (node (lf 99517145063557) (lf 1153025970829394080) (lf 69826572574823) (lf 229400))) (node (node (node (lf 9463472261) (lf 126455917625396) (lf 9463472261) (lf 9463472261)) (lf 7315234853) (lf 5302181903) (lf 16846119099)) (node (node (lf 7674638256168252850312) (lf 16913358972) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 92484965266054652776169490) (lf 12839366271999406604316) (lf 3227927)) (node (lf 51131384602653) (lf 33538661785629) (lf 9076843046387410583718) (lf 3342673)) (node (lf 30239724199943) (lf 1876165) (lf 140203907735727) (lf 17046683672))) (node (node (node (lf 4764917767) (lf 139650191573046) (lf 4764917767) (lf 4764917767)) (lf 4228243495) (lf 53331750395921) (lf 1153060609606910172)) (node (lf 1220629) (lf 99517816152213) (lf 17114587343) (lf 3227943)) (node (lf 18143888220177) (lf 1432179320012849198) (lf 909419) (lf 3195245)) (node (lf 127005875298439) (lf 1630405) (lf 508967238280806448) (lf 17046683676))) (node (node (node (lf 22541666230281) (lf 16913031292) (lf 22541666230281) (lf 22541666230281)) (lf 1450033) (lf 1728661) (lf 9445881521099733975230)) (node (lf 30238247673863) (lf 100617327796375) (lf 1876069) (lf 3227955)) (node (lf 1351717) (lf 140200551833775) (lf 110016382146554406048989228) (lf 9663963152)) (node (lf 92919941079177) (lf 876635) (lf 1007667) (lf 15302156388)))) (node (node (node (node (lf 1335431) (lf 126455112319016) (lf 1335431) (lf 1335431)) (lf 1925293) (lf 15906513101) (lf 8523849851)) (node (node (lf 113811198713999) (lf 15772450916) (lf 113811198713999) (lf 113811198713999)) (lf 16174686381) (lf 14967087323) (lf 3227913)) (node (lf 50029725442067) (lf 8254906427) (lf 61029808136231) (lf 3342663)) (node (lf 125906229502117) (lf 565315) (lf 69826572574767) (lf 12080021528))) (node (node (node (lf 11074117765) (lf 138550545711156) (lf 11074117765) (lf 11074117765)) (lf 15906250925) (lf 14027448519) (lf 68727731888189)) (node (node (lf 5570207763) (lf 139654083887216) (lf 5570207763) (lf 5570207763)) (lf 12550856883) (lf 138553297944780) (lf 3244315)) (node (lf 10805797015) (lf 11658617006051033448476) (lf 15638257893) (lf 3293523)) (node (lf 88859811120685952419553314) (lf 15369543813) (lf 131407143362735) (lf 12080021532))) (node (node (node (lf 11208302727) (lf 1597536) (lf 11208302727) (lf 11208302727)) (lf 7449600047) (lf 16174948559) (lf 1153060608667254972)) (node (lf 15944596496389) (lf 828761849185206420) (lf 53332689952801) (lf 3162411)) (node (lf 1297054836503805968) (lf 1564859) (lf 1958123) (lf 3162479)) (node (lf 8486322024707295297670) (lf 1908935) (lf 132507192107217) (lf 12080930868))) (node (node (node (lf 11342520455) (lf 15301640278) (lf 11342520455) (lf 11342520455)) (lf 26941055115281) (lf 14832672917) (lf 141304359002353)) (node (lf 47832446984199) (lf 9076653869361651925158) (lf 59380406698020) (lf 3309885)) (node (lf 29139809902597) (lf 12819341473) (lf 132507057823949) (lf 100065222246416)) (node (lf 101716168319113) (lf 1925325) (lf 67076786634802) (lf 1925155)))) (node (node (node (node (lf 873787397950718084) (lf 138549740404776) (lf 873787397950718084) (lf 873787397950718084)) (lf 1532067) (lf 15906480269) (lf 8523833403)) (node (node (lf 44533509529617) (lf 15435915366) (lf 44533509529617) (lf 44533509529617)) (lf 16174686353) (lf 1810525) (lf 3195149)) (node (lf 1270064576834265106) (lf 16845889723) (lf 56631426072614) (lf 3260747)) (node (lf 8412490009117514285188) (lf 1614019) (lf 61029808201775) (lf 704536))) (node (node (node (lf 7231862348606289805445) (lf 12214517814) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12684992653) (lf 16040714439) (lf 68727664771132)) (node (lf 10134659219) (lf 33538661834789) (lf 53332690001999) (lf 3178785)) (node (lf 14966546575) (lf 139100906021045) (lf 15638257833) (lf 3293533)) (node (lf 96218610196615) (lf 12027736550504854511682) (lf 9372022478413690945710) (lf 704540))) (node (node (node (lf 13355901063) (lf 15436636262) (lf 13355901063) (lf 13355901063)) (lf 11879702671) (lf 16174948497) (lf 69826438225983)) (node (lf 10182728842672787832836) (lf 34638307680295) (lf 436900847076114464) (lf 3309867)) (node (lf 303139) (lf 17114325175) (lf 68727060930661) (lf 3309935)) (node (lf 26940786663433) (lf 1908933) (lf 9445818464107210014928) (lf 1597475))) (node (node (node (lf 1155085) (lf 16107044950) (lf 1155085) (lf 1155085)) (lf 11215841098488869093392) (lf 52232641372183) (lf 141304291885296)) (node (lf 12282159239) (lf 9076653868811560468630) (lf 130307497681061) (lf 3277119)) (node (lf 55528894341157) (lf 12685090993) (lf 132507057627309) (lf 9664462864)) (node (lf 8560118005452542083208) (lf 1794243) (lf 2023603) (lf 16107462768))))) (node (node (node (node (node (lf 155655) (lf 98967321215016) (lf 155655) (lf 155655)) (lf 385059) (lf 6241787981) (lf 1859763)) (node (node (lf 9887797121271134789636) (lf 876640) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 132503030849705) (lf 1794139) (lf 3252619)) (node (lf 18143619751945) (lf 101717040857256) (lf 1044961022799544484) (lf 3195205)) (node (lf 99517413531813) (lf 855787295642878112) (lf 8855504637150434525356) (lf 131951059927056))) (node (node (node (lf 2483200005) (lf 12080300084) (lf 2483200005) (lf 2483200005)) (lf 4094042157) (lf 7449747535) (lf 16980598971)) (node (node (lf 7674566190327676371080) (lf 16107044971) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3557187603) (lf 53332555702301) (lf 3277077)) (node (lf 33537319477275) (lf 33539064504349) (lf 9076870068535266394310) (lf 3244369)) (node (lf 30239321546759) (lf 55530505150469) (lf 132507192058063) (lf 1925144))) (node (node (node (lf 4764803079) (lf 15772074038) (lf 4764803079) (lf 4764803079)) (lf 4228259887) (lf 1712209) (lf 141304224653501)) (node (lf 14161207443) (lf 29140413874196) (lf 12913288357932669026382) (lf 3326245)) (node (lf 999903581619536014) (lf 1564735) (lf 1080992019110461608) (lf 3195235)) (node (lf 100617059360903) (lf 15503777927) (lf 62129722499121) (lf 1925148))) (node (node (node (lf 22541666164743) (lf 16107044931) (lf 22541666164743) (lf 22541666164743)) (lf 16040583343) (lf 1794259) (lf 140204578824383)) (node (lf 1237015) (lf 34088551759894) (lf 106993846205060452603936802) (lf 3260721)) (node (lf 1368227) (lf 140200551866551) (lf 68726792429645) (lf 3219847)) (node (lf 26391030824968) (lf 647245) (lf 9445818463007429755056) (lf 786467)))) (node (node (node (node (lf 1335429) (lf 11274993704) (lf 1335429) (lf 1335429)) (lf 1433773) (lf 7315628109) (lf 17114783927)) (node (node (lf 9731956871) (lf 17046683744) (lf 9731956871) (lf 9731956871)) (lf 11879686313) (lf 6376087635) (lf 3350935)) (node (lf 17593863946248) (lf 8254890043) (lf 61029808365639) (lf 3211591)) (node (lf 125906229469349) (lf 1153025970560958624) (lf 62129856897103) (lf 286744))) (node (node (node (lf 10000343173) (lf 12080472116) (lf 10000343173) (lf 10000343173)) (lf 7315365933) (lf 7449862223) (lf 9372081034554964132026)) (node (node (lf 7674638256168252833928) (lf 17046683755) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12282405043) (lf 12839492372788972978204) (lf 3277079)) (node (lf 51131384569877) (lf 68723570810925) (lf 9076870068535266164902) (lf 3162451)) (node (lf 56628540203047) (lf 1613957) (lf 132507191861423) (lf 286748))) (node (node (node (lf 4765048839) (lf 704579) (lf 4765048839) (lf 4765048839)) (lf 3154436111) (lf 62128917192721) (lf 1153060609606910140)) (node (lf 15944596496403) (lf 101716973625493) (lf 139652943790286) (lf 3260711)) (node (lf 53328528777241) (lf 11732696719070832541742) (lf 876643) (lf 3260781)) (node (lf 6715398561535624495238) (lf 13356277897) (lf 62129789599792) (lf 11274616867))) (node (node (node (lf 9739988966106397196292) (lf 17046683715) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 26941189333009) (lf 14832787605) (lf 9445881521099197104318)) (node (lf 47830433718279) (lf 105015642742935) (lf 59930162520101) (lf 3178813)) (node (lf 29140078370853) (lf 17114325175) (lf 110016824881924623630434348) (lf 10939924496)) (node (lf 128104447402149) (lf 12175328519692063703106) (lf 811091) (lf 15435874339)))) (node (node (node (node (lf 1597575) (lf 11275165736) (lf 1597575) (lf 1597575)) (lf 1433763) (lf 15906480325) (lf 8389615707)) (node (node (lf 13892968591) (lf 131956697071716) (lf 13892968591) (lf 13892968591)) (lf 11879653521) (lf 16846135515) (lf 3293449)) (node (lf 1270046982634954770) (lf 4501284810151336230938) (lf 60480052543558) (lf 3162443)) (node (lf 125905692565637) (lf 581699) (lf 62129856700463) (lf 12214255640))) (node (node (node (lf 13221601413) (lf 139650057355316) (lf 13221601413) (lf 13221601413)) (lf 12684992677) (lf 14966989007) (lf 68726792364093)) (node (node (lf 1812127763) (lf 139654889193596) (lf 1812127763) (lf 1812127763)) (lf 12282388627) (lf 1826911) (lf 3277083)) (node (lf 10805764239) (lf 11658900734477227884572) (lf 128108608659625) (lf 3342675)) (node (lf 88859811084653856798556166) (lf 1630279) (lf 140203773255855) (lf 12214255644))) (node (node (node (lf 13355786375) (lf 15301640259) (lf 13355786375) (lf 13355786375)) (lf 4058562945784431820814) (lf 14027448465) (lf 2089087)) (node (lf 29139004497941) (lf 846776247694688404) (lf 53332555735073) (lf 3195179)) (node (lf 1297089471455658000) (lf 17114325179) (lf 1925347) (lf 3211631)) (node (lf 1384489) (lf 1630345) (lf 132507192107185) (lf 12214255651))) (node (node (node (lf 9731907717) (lf 15435874390) (lf 9731907717) (lf 9731907717)) (lf 62125695672361) (lf 120960373522580) (lf 17249067261)) (node (lf 10256632912558071889926) (lf 9076653869361651925142) (lf 55531914428452) (lf 3326269)) (node (lf 55528894308389) (lf 12819308721) (lf 132507057823917) (lf 9664225296)) (node (lf 6789194545579406164104) (lf 1695939) (lf 2056439) (lf 1335403)))) (node (node (node (node (lf 1089541) (lf 139649252048936) (lf 1089541) (lf 1089541)) (lf 1925307) (lf 8707854109071898083468) (lf 8255135803)) (node (node (lf 2951623176328392572936) (lf 15772467302) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 8855234388183685070992) (lf 68725987057755) (lf 3244301)) (node (lf 12550627475) (lf 12550824091) (lf 60480052314150) (lf 3293515)) (node (lf 8412526040113556504708) (lf 1630403) (lf 110620845065368920025317422) (lf 786456))) (node (node (node (lf 1105927) (lf 12214599734) (lf 1105927) (lf 1105927)) (lf 15906349229) (lf 13893165199) (lf 68726725247036)) (node (lf 10403094675) (lf 29140480991253) (lf 69825498701911) (lf 3178789)) (node (lf 855771900466610318) (lf 12685058221) (lf 16175145189) (lf 3342685)) (node (lf 127005338443943) (lf 12027664488512300269574) (lf 1974385) (lf 786460))) (node (node (node (lf 13356032135) (lf 876611) (lf 13356032135) (lf 13356032135)) (lf 16040468655) (lf 1728595) (lf 69827176546398)) (node (lf 10182836931262867980292) (lf 34638307581975) (lf 53332622835744) (lf 3326251)) (node (lf 319523) (lf 1564847) (lf 62129722662989) (lf 3342703)) (node (lf 26940786647049) (lf 1613961) (lf 9445818464107210014896) (lf 1335363))) (node (node (node (lf 24740957921293) (lf 16912449622) (lf 24740957921293) (lf 24740957921293)) (lf 11216124826914795126824) (lf 51682885648454) (lf 3162371)) (node (lf 100065692762246) (lf 12416639157) (lf 128108474179749) (lf 3309887)) (node (lf 55528894275589) (lf 17248526521) (lf 139104127590605) (lf 125353990062096)) (node (lf 8560118009301034123400) (lf 1925339) (lf 2056419) (lf 16912449571))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x11fa310c5510c41 0xbea45cc3b9097a 0xbda179c2f30bfa 0x185433142fb855e) (w 0xd5c1b082209177 0x22f62f5866286af 0xb9245fc53d07c9 0xb82460c51d0be2)) (q (w 0x60c106834b0346 0x1a0434386bf0db2 0x230e005867f0d0a 0x23162fe86070a51) (w 0xb8a463c58d0cc1 0x17cc24048c98bda 0x233615182e29197 0xb12467c6230c99))) (q (q (w 0xad409148d181ae 0x1d6c36748d3856e 0x1eac33b88ce8d9f 0x15cc41548d58f5a) (w 0x88246bc833106a 0x145a46cc35506be 0x19dc32848db89ca 0x16b413548dd8c46)) (q (w 0x23863b3871891bf 0x19423a7c75b0e9d 0xd0446e48e38c46 0x239e1b782f291cb) (w 0x23a6307836f05ed 0x23ae3cb83030f25 0x11fc476c5eb0cbd 0x23c6182879291df)))) (q (q (q (w 0x882479c6230c9d 0x5940c3818f112a 0x1ace3b386b291eb 0x882355c6ab01ed) (w 0x93c17048f7851e 0xa8c163424f84a6 0x137625b84dc91f3 0x193a47dc5730ca9)) (q (w 0x1d0c38f48fd8c06 0x23fe10683ef0dba 0x1554480c5ad0441 0x241619d83431207) (w 0x241e07082b305a5 0x23ba484c0e10039 0xe22218c42d0862 0xd0432848ef8532))) (q (q (w 0x83434786de9217 0x243630782f68dbf 0x243e1ad81c105e5 0xd040c383570711) (w 0x244e2f884f69223 0x1ab248ac6270441 0x1a3c35846ad8ec2 0x245e11982208d63)) (q (w 0x88248cc1bb05e5 0x59c0fe436786ce 0x156c32a491b82ca 0x247e30d8662923b) (w 0x832490c60f05f1 0x163433246dd8dba 0x14f40e281fe9247 0x249e14c838e924b))))) (q (q (q (q (w 0x24a62bd82910bcd 0x24ae2a2829903fd 0x24b625483310c79 0xb12484c0e31211) (w 0x127431e492f8546 0x24ce30a863c9263 0xb0a49ac6130c79 0x1264267493782ee)) (q (w 0x24e61d685068933 0x24ee0b681770f42 0xb0a49ec0cd0591 0x17b431e493f8662) (w 0x250e25f847e9283 0x25161f788e10ead 0xa8c17049478b3e 0x252e31186689293))) (q (q (w 0x1a124a6c14b09bd 0x2c36c894f8ec2 0x141c11d858892a3 0xd1411049538a06) (w 0x255e0bb81e092ab 0x1c6a4aac33d12a9 0x253e1f7800b129e 0x13824acc6030ce5)) (q (w 0x52c3c6895b8952 0x257e0d082e492bb 0x17420c9c19305a9 0xa8c16149618aba) (w 0x25963b0871a92c7 0xb524b3c5e909e9 0x15fc2814969855e 0x25b60bb84f692d7)))) (q (q (q (w 0x32a346c68f0d19 0xad430540cb8566 0x25be2e0865e8d1f 0x88207fc0c501fd) (w 0xc941c64971856a 0x10d42be840092e7 0x10d61cf85e50bbe 0x17724bac0f105cd)) (q (w 0x8824bbc5e5046a 0x3c424249798c56 0x25f615182e492f7 0x18ea4bdc4bf12f5) (w 0x113c26f497f8aca 0x260e22384e09303 0x1a1634386850015 0x1a1e13082590719))) (q (q (w 0x43a4c2c3250c79 0x39c085498780da 0x262e20686389313 0x59c0e4897105ed) (w 0x263e15782d0931b 0x263415a831d0c15 0xc760e481670442 0x8324c8c1bf0441)) (q (w 0x1b64106495192a2 0x264e2f882e08db3 0x13ca4cac3470ce5 0x1c6c1f749978bd2) (w 0x266619c82208e37 0xb4a4cdc4b70ce5 0xa8416b499d846e 0x26862c08504933f)))))) (q (q (q (q (q (w 0x2a4d1c5ed0cc5 0x136a33fc6810cfe 0x3c42414681829e 0x269e1ae866a934b) (w 0x25e24d4c0e70909 0x184c4cd49798ab2 0x26ae26586729337 0x1dea4d6c4b709b5)) (q (w 0x3b408749af80da 0x26ce0ac83869363 0x19aa4dac0cd0215 0x5643bd49b78c46) (w 0x26ee06c81109373 0xb924dec0f105c9 0x3c44dfc4830be6 0x270e1da85069383))) (q (q (w 0xb124e2c36f0ce5 0xa8416249c79282 0x35c19882c49393 0x13624e6c2a31397) (w 0xedc4d449cf897e 0x274624e84e09353 0x250a4e9c0d70215 0x185449649d58be6)) (q (w 0x52605f814893af 0x207a4ecc0cd08ed 0x182a4edc80f097e 0x1ed24eec469056e) (w 0x3fc0a349df8952 0xda433940ff828a 0x2fe05f814093c3 0x182a0a0c55d0c71)))) (q (q (q (w 0x18ea18fc321063e 0x1d02190c565065e 0x132626483ef11c2 0x11fa470c62b13c1) (w 0xcfc4cc49e18bd6 0x27960e482d313c7 0x1df24f3c5950cbd 0x105c28249e980da)) (q (w 0x35c3df44178a0e 0x27b62f884f493d7 0x10542ef49ef858e 0x64c4cc49f18bca) (w 0x17bc28b419385a6 0x278a4f9c4831333 0x27d61c7838b0512 0xe2c1c8829306ad))) (q (q (w 0x180c11982d093ef 0x2b24fcc2350c9e 0x163432f49fb8122 0x27fe2d9822093fb) (w 0x278a500c4670245 0x1462501c341115a 0x1d9c3834a0589ca 0xb42503c7250e0f)) (q (w 0x282610982b1033a 0x16ea505c16d05b1 0x166c47f4a0d887a 0x17bc28e4a0f8b32) (w 0x24261cf89089423 0x147a509c4e90a51 0x16345024a158352 0x28662c68518942f))))) (q (q (q (q (w 0x145a50dc28b071d 0x185432f4a1d8bd2 0x28862ae863a943f 0x288e2c583b70a61) (w 0xe3a512c0e705f1 0xcfc4f188d904b2 0xe4414988d8944f 0x2441354a298716)) (q (w 0x289c46c82891457 0x289e514833f13c6 0xd4c1ac82950441 0x14b2516c38b0722) (w 0xbd2517c1a1076e 0x28442414a318392 0x28ce1a982209423 0x28d6307835d05e9))) (q (q (w 0x193a51bc3a509ed 0x96c48b4a398ae6 0x15e02b852c922f 0xb4c16c82b1122d) (w 0x163450f49178722 0x28f630382d09477 0x2a51fc60705a9 0x1834294468d8d1a)) (q (w 0x290e30a86389483 0x291645a827b0f15 0xd9a523c08f0159 0x66416a436786da) (w 0x292e13282f49493 0x183c311836d0cd6 0xbec13082f8949b 0x17dc3138221055e)))) (q (q (q (w 0x29463088a30949f 0xb52529c61105f5 0xd1c179499d933a 0x16342e54a558342) (w 0x282e1928a0a94af 0x147252cc58b0ce5 0x184c3294a5b89ca 0xbea52fc55b14bb)) (q (w 0x1112530c35d0c1e 0x25e43354a638126 0x228413d878094cb 0x29a602d82f494cf) (w 0x29ae2ba83ab0a05 0x29b61a1833b0441 0x29be536825f136d 0xbca538c6030cd5))) (q (q (w 0x18543304a7386b6 0x19b42d6897894eb 0x25943844a778ce2 0xa541c8496587de) (w 0x17fc2844a79867e 0xda43364a7b8c9a 0x193a53ec9790442 0xb4c48b86030aa6)) (q (w 0x19c248bc3410716 0x672337c66f0bee 0x19c60b280350472 0x18ba0e9c16703a5) (w 0x15542de462f8ab2 0xf2e1cf83ca8b7b 0x13aa2dcc5550b71 0x59c0e744eb8746))))))) (q (q (q (q (q (q (w 0x7560b381d4839f 0x16ea0e8c16703a1 0x154c2c345bb8aaa 0x16262a985888b0f) (w 0x66a0cec1650339 0x5940cf419b82ca 0x298617f8a60833f 0x15c2506c5551419)) (q (w 0x152c2b745718a96 0x15b62a5856c8adf 0x6e20d9c15f0365 0x57c0da41b982be) (w 0x6de0af81b6836b 0x1192156c1610559 0xe5c1df44658732 0xef61cb83bc877f))) (q (q (w 0x6021e0c3970781 0x15342d0418182ba 0xea61ca83a88b43 0x167a2d1c54d0b45) (w 0x153c273459f8a9a 0x60e0ae818289cf 0x243a0c2c15d0309 0x1d4492490f81fa)) (q (w 0x27e61a289f8924b 0x10d24c6c6111319 0x8745044435842a 0x28260ac8a28843b) (w 0x64a218c4c50861 0xe045374193801e 0x283e2a68a0e9453 0x2442513c159144d)))) (q (q (q (w 0x184418e491182ca 0x230e0ae88c2863b 0x2a345c68b0015 0x1a2400546838d06) (w 0x1a2636a820c8017 0x83236ac6d70419 0x1bb4156420d8db6 0x1b5e38b83ee855b)) (q (w 0xfba36dc71907dd 0x1c7c1f746ed8e3a 0xfbe39083ee8e2f 0x119238cc73508c9) (w 0x1ccc232471d8e62 0x1c8639b84648e3f 0x139a232c72f08c9 0x1d1c273472f8e92))) (q (q (w 0x139e3a284e68e63 0x1a82310c7650c41 0x1d8c36446a18ec6 0x1c363b1870c8d93) (w 0x1a22399c7630ea9 0x1d8c36b46898ec6 0x11963b184648daf 0x1a72273c76309cd)) (q (w 0x1d9c360469d8ece 0x1bc63b386f08d83 0x1a0a39ac7670e99 0x1d9c36a46838ece) (w 0x1b6e3b386da8dab 0x1882398c7670e61 0x1d8434a46218ece 0x1b0e3b086c28d2b))))) (q (q (q (q (w 0x1c22366c7610d99 0x1d8438847098ec2 0xab63b082ac8e23 0x1b9a38ec7610e39) (w 0x1d6c39446e78eb6 0x2e3ad800a8e53 0x1bb2106c75b0419 0x1d0c34b46ed8eb6)) (q (w 0x1ae63a186b88d2f 0x1caa389c7430e25 0x1d0c39e472b8e86 0x1a2e3a1868a8e6f) (w 0x1c6238bc7430e2d 0x1c0c38047198e86 0x1b1e38186c68e03 0x1b4a35dc7030d75))) (q (q (w 0x1c0c34c46d38e06 0x1aa638186a88d33 0x1baa37bc7030ded 0x219400e46eb8e06) (w 0xfde1fb801c8e07 0x721d0c3a10039 0x1f7400e439d873a 0x1d0e431801c8e7b)) (q (w 0x721c9c3930039 0xe8c00e439f873e 0xfce1f9801c8747 0x721fec3fd0039) (w 0x216400e4745901a 0x1d26436801c8e8f 0x723a6c8710039 0x214400e475590d2)))) (q (q (q (w 0x1d8641d801c8eb7 0x723b1c85d0039 0x215400e47658f36 0x1e6e412801c8ecf) (w 0x723bcc7790039 0x6c200401d8f76 0x1eee3f084008037 0x1002008c0110801)) (q (w 0x1fe43dd4017802e 0x1c0e3fc87028803 0x1cf2275c16b09d5 0x1fdc3a1473d82b6) (w 0xe4e3ef83928e87 0x243a1d1c16b0745 0x58c39747bb8606 0x139e0b184e68e5f))) (q (q (w 0x1d12398c1630e61 0x1fb43a347458fa2 0x1d2640087488e8f 0x1d523a6c8050e99) (w 0x1f943ad47558ffa 0x1d863ec87608eb7 0x1d923b1c7f10ec5 0x1fa43b347658f22)) (q (w 0x1e6e3ea879a8ecf 0x723b7c76f0ef1 0x2634179401d8f62 0x1f761b98a288ef3) (w 0xb1a3f0c3051221 0x5dc4f7480d8be2 0x20ee0bb84f8904b 0x21460bb89130585)))))) (q (q (q (q (q (w 0x215615382a512a1 0x216616482c502ea 0x14b242ec9ed0585 0x21960e188638c22) (w 0x24940fe8233033d 0x2432434c1c50a7a 0x1634416486d86ce 0x63416a48719066)) (q (w 0x16940e18528921f 0x2446307854109d2 0x244e13d806d03cd 0x29b43ee8361071d) (w 0xa241498a328fbb 0xe3a492c3910716 0xe9423b498d86b2 0x1f763ee838a93db))) (q (q (w 0x27be51085ed126d 0xac4514c03905a1 0x96c110821d843a 0x245c1c8838b13f2) (w 0x5e438283a884b7 0x245e27a84f30dae 0x28ce27a85e90c71 0x161a537c44b09c1)) (q (w 0xb4453fc41b0476 0x17dc2fe864f0ca2 0x194411a89149503 0x6ac4a849158caa) (w 0x188c3364a83834a 0x96e1a0825a950b 0xb4c01c823b0339 0x1954328860305a2)))) (q (q (q (w 0x5b40d081e0950f 0xac410e82d29513 0xa4c1448220843b 0x2a3607486849517) (w 0x13942c681a90a31 0x7840b986dc951f 0x2a461a582df0692 0xfba48fc4bb123d)) (q (w 0xfba549c4490896 0x137c2e884c10abe 0x1a2c548891f1526 0x1ac03380e90d1a) (w 0x124a548c1110216 0x186c32f4a958c36 0x172254cca93152f 0x12ec54b4a9b8abe))) (q (q (w 0x2a762e28a93152f 0x12ec32e8a9b07dd 0x1b7c54e84df0982 0x187436f4a9f8692) (w 0x247c2e28a930cc2 0x2a8e06a81109543 0x6a45024aa58d0a 0x43c16f81e4954f)) (q (w 0x173c32e84de9553 0x152c2a685ca9557 0x57c0ae81e0955b 0x211c3ec8a8a955f) (w 0x5643bf4ab18eea 0x3e400586ae9567 0x1c5c3a88570956b 0x2ae6076868c956f))))) (q (q (q (q (w 0x2aee03580670d19 0x1a3415480e905c5 0x5cc0d381a30dbe 0x2af60f381e502f2) (w 0x3a455fc2ab05c5 0x2b0455d8abc9583 0x2af60d186d89577 0x136a561c42f07dd)) (q (w 0x156c4794ac58976 0xe6c42b886f09e6 0xd8c4264ac7872a 0xbfc4c74ac986b6) (w 0x193c20d85869597 0x2b3e2f982e2959b 0x2b46066816d05ad 0x1942569c06303cd))) (q (q (w 0x24c0554ad58c4e 0x2b660a787bc95af 0x2b1256dc00b0d4d 0x1a345498ac58942) (w 0x19c0358a91019e 0x106620c808a9523 0xea256ec1590f15 0x2b7e27984f502f2)) (q (w 0x42a570c0cf0261 0x1472571c0e9019e 0x2b9e2728ae58352 0x2ba607080e30725) (w 0x2a441f78aa91575 0x112422587bd158a 0x21d44278aad155e 0x122455d83ee9523)))) (q (q (q (w 0x173c555840f085e 0x2abc27084df0ba2 0x2b644408a91155a 0x19ba548c875109e) (w 0x2aae25b8aa986c6 0x12742e584db0b16 0x188c47986510ab6 0x2a4656c8a910cee)) (q (w 0xbe42fb84730ca5 0x8ec08581a101ce 0xe40ce80cd03c2 0x75c4c782d302da) (w 0x2a4441e82af15b2 0x2a46548883d05fe 0x145a575c0cf0d15 0x2a42576c4e50b1a))) (q (q (w 0x297c32f4a918682 0x17b41704a5f8b92 0x2bc60d382e495df 0x22c400880170e99) (w 0x2bd633b8a8495e7 0xe32523c073148d 0x18741a64af786c6 0xbfc1c34af98e02)) (q (w 0x2bf617f82f695f7 0x172257dc35b15f5 0x1faa57fc54b0a9a 0x2c060ae816309ea) (w 0x263a546c0ed1519 0x20e427b82ff02da 0x2c0e1ca839b10ae 0x2a8432f83150dbd)))))))) (q (q (q (q (q (q (q (w 0x2c1626f85c5153a 0xb840ee81a71549 0xfbc38d86df0552 0xd2436f4aa5894e) (w 0x138254eca9d1542 0x2b8c54e8a9f154a 0x2b142608afb107a 0x9dc138826d160a)) (q (w 0x2a7643c884f0fc6 0x2a74440867715ed 0x2a4413688750f7a 0x2a4413d89b915b2) (w 0x35455c4a918682 0x2a760888ae3021e 0x21ac54fc55d09e5 0x2a861ca839b10ae))) (q (q (w 0xcd2552c6151441 0xc3c3448ab98dde 0xc3c36f8a92960b 0x18fc31c84e10c2e) (w 0xe1c1ae867c960f 0x83437e4b098722 0x137a585c30b06a2 0x2a4c1f785cf085e)) (q (w 0x185c48b4b0d955a 0x53c3e549178bd2 0x18e42a88b04961f 0xd1c1c64b058c7e) (w 0x2c4e2a886389623 0x185c2644b07960e 0x198258ac9330c7a 0x1c5c26486dd0616)))) (q (q (q (w 0x2c1c2e384e0962f 0x13e403583a8960f 0xc2c45d4b1983ce 0xcd258dc5a30dbe) (w 0x2c640b98b1b0412 0x1c143ab8adf09ca 0x2c3436b86db0dee 0x127c25484d709a2)) (q (w 0x112c48b8a210c72 0x15742e885cb0892 0x17d248bcaad155e 0x186431e4b0d8552) (w 0x2c1258ec32b1637 0x1ef2583cb07029e 0x9dc5838b1f8952 0x15743f182bb04e2))) (q (q (w 0x21d443f891710ea 0x245e54882bb1542 0x2a462c881a50a31 0x2c1e123824b0cc1) (w 0x178a590c67711e5 0x3340884b238b16 0x43c02581e2964b 0x1cd43714b2780ce)) (q (w 0x8a420482810ade 0x1b5c3a5856e9653 0x152c11484091657 0x2cae2a58b2a965b) (w 0x2c1a597c8d90719 0x2bbe123824515de 0x1b82598c67915ed 0x13e2599c2810d12))))) (q (q (q (q (w 0x1b5c3914b358052 0x219c59cc453166f 0xd241704b3b914e 0x8940ec8b33167b) (w 0x101427984f90be2 0x1b6c1cd8ade967f 0x2b7e22987250e0e 0x8a42b74b3f967e)) (q (w 0x7641548b3c9683 0xe6c3a584f70d12 0x2cac2b787db072a 0x1a343854b3d8a96) (w 0x2d0e1ca80290752 0x153c1cd8179129d 0x2c045a184f309f2 0x253e05980ed167a))) (q (q (w 0x2cf615782ff05a5 0x28aa4a7c4bb129d 0xdbc5424a2b86d6 0x17d40b6899e968b) (w 0x2d1e2a784f4933f 0xab618882ad0db1 0x1134088894f021d 0x109459f806d04ea)) (q (w 0x29da4a7caef0976 0xbfc1ae8389067e 0x1bac1f74b3f8cf2 0x89c2a585670502) (w 0x12ec2608639160e 0xb9a5a4c6151266 0x17d25a5c247048a 0x217c1cd8b33061a)))) (q (q (q (w 0x2c1c11383990fb6 0x217e30a89331692 0x2c4a5a4c24705c1 0xcac06f4b138a96) (w 0x3e4004800111fe 0x1b5c37686a50d5e 0x4440878b030166 0x2c4c15d885f00da)) (q (w 0x2c1c25d84e1084a 0x159c4998227064a 0x17d2357c6150c72 0x2c5c154859f09ca) (w 0x2c0e38b875d11fe 0x2c5e0af815d03c5 0x2c0e376871f1605 0xe641cd899f09ed))) (q (q (w 0x3b458b8b431606 0x44408780cd0166 0x159c357885f00da 0x18e45838325044e) (w 0x245c30a89330976 0x1abe27084251626 0x217e2b482270c7d 0x1a0c0428ae10669)) (q (w 0x114c392869d0de2 0x2cc2378c06b00ce 0x16942f1499f82b2 0x13cc33c885b0ab6) (w 0xe6c433886f0a36 0x18e228dc397072a 0x2b862b38405132e 0x17d2503ca0708a5)))))) (q (q (q (q (q (w 0x2b6c06f4b0389de 0x2c5e026851c95b7 0x2d3612582451409 0x145a5a7c4e509e9) (w 0x1f2a5a8c429085e 0xd0459e4b538682 0x2d5e01c819c96ab 0xea258bc04b162d)) (q (w 0x10245a04b59880a 0x1e2c0ac8b2e96b7 0x1792597c8051162 0x13942794b5d8b4a) (w 0x2cd60bc8b3496bf 0x263a5b0c34111e5 0x114a5b1c2ff0682 0xe225b2c3eb07d2))) (q (q (w 0x19ec4244b6786ba 0x103c27c4b699096 0x33c2574b6b8816 0x1c6c37686850e76) (w 0x1c1e3838b5896db 0x19425b7c57b11b1 0xd045b8c2d70c06 0x2d0436f875296e7)) (q (w 0x153432f4b418a96 0x128406f4b758aa2 0x2de630e866296ef 0x2dee45588e5115d) (w 0x2df633b867b1169 0x2df44598679116d 0xfbc2538ada96fb 0x1a3400586a716ee)))) (q (q (q (w 0x43c08880e901da 0x2dde2d2866e8d4f 0xf925bfc4e5162d 0x109c32f4b8188ba) (w 0x2d1a5c1c4c109be 0x89c31d4b478a96 0x265c31d4b858ad2 0x2bf61578afc970f)) (q (w 0xe725c4c0b315b5 0x259c5c24b8b8076 0x2b440884b858ad2 0x26c2568c067164e) (w 0x9c0f149b180ce 0x6c00b8746964f 0x1ac0f34b8d8022 0x76c1724b8f82f2))) (q (q (w 0x4440258b889723 0x2e2655781e5021e 0x280a5c9c0e30e91 0x198a501c3411002) (w 0x5945c54b95868e 0x2e5e0b684f89717 0x2c540f283331579 0x1a14393845300da)) (q (w 0x136c21289b115c6 0x22d255ecb1d09c2 0x281a58ac78b053a 0x146a503cb59080a) (w 0xa7433c81db1646 0xe6c3bb886f09ee 0x2cec392855b0db6 0x1b4503845315be))))) (q (q (q (q (w 0x1874330451b888e 0x2b7e08e8132940f 0x2e661a2857b11e5 0x15b2471c67511c5) (w 0x167a5cdc7170ea2 0x2dbc2f34b9d8ebe 0x7242944b6f871a 0x2a9c43b4b9f8b52)) (q (w 0x162c2d2883d1743 0x21ec542894b06ce 0x2e625d1c6750fca 0x2c7c43f4ba58cea) (w 0x18f25d3c49d11ca 0x146c30b84910de2 0x2b84212806b00da 0x1b641378b648923))) (q (q (w 0x26c454e86850e5a 0x35453084c9107a 0x43c08880e70166 0xaec3de8b1d0922) (w 0x195c43c884f0fc6 0x138457084db084a 0x9be43a8ba710be 0xd7459f829514ed)) (q (w 0x1ef2248c6790c1e 0x21e442787e3157a 0x20f45c784e115c2 0x2e9c26d84b70922) (w 0x21d4137887d0fca 0x18342c58ba084df 0x1d6a28dcba30cde 0x21ec00d8011002e)))) (q (q (q (w 0x217e24a84cd0e5b 0xd5c248851b1079 0x21ec3f286791732 0x2394590841b10be) (w 0x21f4137887f0682 0x2c74378426f90ea 0x42c3de80b700da 0x2b4406686850222)) (q (w 0x1f8c15d82af167a 0xcd205bc325109e 0x2aec342834915c6 0x20f219acb8f1362) (w 0x2e3c37a8335016e 0x15a438d871707de 0x18e425d86af15c2 0x2c7c26d84e11266))) (q (q (w 0x1f8c15d86151706 0x9bc4408879109e 0xe2205bc875122e 0x1a9a19ac2ff06b2) (w 0x2dca28dc111166a 0x2a4338808b0066 0x1b43bd8455012a 0xcd441e851b00c6)) (q (w 0x1cb41108b830516 0x15ec30986270c4a 0x1954328855b0af2 0x21ec0eb82bb093a) (w 0x21e442787e30fca 0xce33d834110ea 0x2a617f835b0711 0x2cb4054894f1079))))))) (q (q (q (q (q (q (w 0x21e442787e304da 0x1384212867b0682 0x21fc01984db0976 0x9bc440887510fa) (w 0x2a44fc8b568a37 0x1a9e17f8b5516c6 0x296c43b46af8682 0x11140d083b70a4a)) (q (w 0x16bc04b826b0bca 0x1894396822111b2 0x19442bc857b0c4e 0x19ec3f2887b0caa) (w 0x14e42d389768de3 0x13941c6887711b2 0x10143bd84f302b2 0x1a1438d8409089a))) (q (q (w 0x12c43de872d15c6 0x1f9443d86f10966 0xd0443c884f0fc6 0x109425b887d0cf6) (w 0x2e3c270844709b6 0x2a741f746f19362 0x1dec036844d1712 0x21f415d86f1053a)) (q (w 0x109443c884f0fc6 0x20f45c784e109b6 0x136c25d851b0d5e 0x2dc43f867b0066) (w 0x21f40eb826f1102 0xce56c8875122e 0x19ca05bc5670c71 0x6840f1426f8bfe)))) (q (q (q (w 0x19e41ab8a768a37 0xa2c1ab8a648d5f 0x13da378c679052a 0x102431c485f89ca) (w 0xb9c32e8aa6922f 0x25de0ac838c929f 0x5645b74a65853a 0x2a7633d829d08ba)) (q (w 0x1bc429c85a513e1 0x197a55dc6790b4a 0xfe425a4abd8b16 0x2b46313864e87f3) (w 0x2b8e25084a71671 0x8844aa857b0c9d 0x2cfe24e84da965b 0x136a5abc0171715))) (q (q (w 0x12ec38b4b6f8952 0x12ec38d4b898982 0x6c5794ba18982 0x168c2e54af39162) (w 0x27d413389e29747 0x27d60ac8a09144e 0x882513c44d09c1 0xb425d3c2950516)) (q (w 0xd5a5d4c16902ca 0x2e8432f4b999732 0x2eb625487c89757 0x1e1a5d7c0e30039) (w 0x1d525d8c8a913ea 0x2ece454801b002e 0x18e25dac40509e5 0x3845d74bb78c2e))))) (q (q (q (q (w 0x149c13281ce975f 0x155c2754bb98a5a 0x28a651482d289d7 0x18ba5ddc1a903c1) (w 0x7642e5462f892e 0x233a5dec4f5140a 0x2aa5dfc5790966 0xdc43354bc18122)) (q (w 0xdac5184bc38b5a 0x11d623a82d69463 0xe2419f89ad0d5d 0x13942c68bbc978b) (w 0x2f1e25487b2977b 0xefa5a8cb5109bd 0x6c41724bc9809e 0x1b643458a8d1797))) (q (q (w 0x108c28b4bcd8dba 0x2d465a88bcf884e 0x2aa5e8c2a10be9 0xbd25e9c0ad005a) (w 0x8b40c04bd58376 0x2f661d6819c97af 0x11da5b7c14f16dd 0xb40454bdb8a02)) (q (w 0xbca016c0ab015a 0x2f7e0d08bdd81ce 0x172a5f0c43b0795 0x15cc3264be38aba) (w 0xd7430787dc97cb 0x29b45d3898c8fbb 0x2e1a516ca2d0676 0x16943784be78aba)))) (q (q (q (w 0x156c28546f18c1a 0x15e02a805697d3 0x2c825f5c5750bcd 0x16b453683890bae) (w 0x19dc3ee4bed936e 0x2fbe33b89b68fbb 0x1742516c67b1459 0x113c2704bf1889e)) (q (w 0x29e41ab838a97e7 0xec27f819c97eb 0x2f661d78bd889ff 0x6725fbc44707c9) (w 0x23fa5fcc2d5133a 0x198c21585950c3a 0x11da5fdc47f0cca 0x183c57a4bfd88ce))) (q (q (w 0x30062ae8a4297ff 0x292a601c4e90a09 0x3f43a24a4b84ce 0x3843a24c0581f6) (w 0x11042dc4c0781c6 0x2fb45428a4d0a46 0x28d4307835d17de 0x16cc5388a348a47)) (q (w 0x16c0e84bed8392 0x302e13685ca9813 0xbd405e805b0e89 0x164c32f4c0d85ee) (w 0x304611a8388981f 0x2a7a218c4310865 0x2a2c1c3443389ca 0xd40524c1382b2)))))) (q (q (q (q (q (w 0x305e12c81d0982b 0x136a60cc0fd05f1 0x269260dc49f0972 0x182a60ec399072e) (w 0x53c2704c1f89d2 0x308e0a789d29843 0x17d2612cc1d109d 0xe6c1cc8c278546)) (q (w 0x30ae2d6866e9853 0x30b63378269028d 0x20e63cc8c251071 0x19a2612c3c30a4d) (w 0x250a617c60d0b4a 0x2c32618c399072e 0xe5c2414b0d861e 0xe544b64c338732))) (q (q (w 0x8ec0cd4c358736 0xe6c1cb8ae4986f 0xe6c1ca84f69873 0x30f62a281f89877) (w 0x16ac61fc4cd0cdd 0x188c1a1864e9883 0x1b0c0c14c438b02 0x234615188d0988b)) (q (w 0x214a623c3ad0a15 0x18cc2794c499862 0xe641cb847e8c67 0x313607882e29897) (w 0x1792627c3ad0a05 0x30743cc429b8536 0x31460a98980983b 0x1362629c51d10b5)))) (q (q (q (w 0xa642f34c55888e 0x2b462b98ad098af 0x19ba62cc4e90a0d 0x145a62dc4370872) (w 0x163462ec39b072e 0x318622a85e498bf 0x140a631c4390bbd 0x30de3028507186e)) (q (w 0xbf2632c1c303f9 0x183c3048c6786de 0x15cc33a864c98d3 0x9442d04c6b8c46) (w 0x31be0e182f898db 0x23ca638c9c905ed 0x120c4274c119822 0x31d636681b898e7))) (q (q (w 0x148263bc2390335 0x19cc17e858b0342 0xe6c1cb85ff0c0e 0x314a290c8390c1e) (w 0xe6c1cb81a10386 0x183c4e24c539072 0x319e3078c6698f3 0xb4a08fc11f0645)) (q (w 0x63c4b44c7b8602 0x2b245ff49698602 0x11fc4a184b710de 0xe641cb884f10a6) (w 0xe4a5ffc83905b6 0x181c15b89390322 0x21bc564890d0f76 0xe5c241894301ce))))) (q (q (q (q (w 0x20e418182db0732 0x564057490d8a86 0x244c136877718fb 0x254c01a841503c2) (w 0x8ec357819b10ce 0x1f7c49c850302da 0x1e6440583ad10c2 0x216a3bbc8390c1e)) (q (w 0x31a2290c4e90a42 0x106c3bb84770342 0x66c4a980390062 0x24e4281823b0d5e) (w 0x183c1d688610fbe 0x319a3bbc83914c2 0x145c0d0858b12b2 0x14d442d89598a3a))) (q (q (w 0x2b2430785210eee 0x250c07384b710de 0x214c486848308fe 0xe6c1cc8397109e) (w 0x14865ff883905b6 0x71c17980e718e5 0xb544f18ae906b2 0xbfc61d816d131e)) (q (w 0x21843ef8397055e 0x1dde42b88390732 0x20e418182991879 0x14845ff8aa0921b) (w 0x30ec0b6890c95d3 0x202c574886718a6 0x215c3bb8823186a 0x1e40fe45218a42)))) (q (q (q (w 0x232c17247778a7a 0x2ba612f85ba921b 0x63c5ffc2b105a1 0x23de14188f69877) (w 0x30f60df828703fd 0x149a629c61105e9 0x12241f74c698c1a 0x18443474c73881e)) (q (w 0x1694306852e8d1f 0xd241a588fe98ff 0xee01d819a9903 0x6ca641c503046e) (w 0x321628b851d04a2 0x298a643c4e910c9 0x6c3b24a6388ae 0x32263d38011002e))) (q (q (w 0x322e23480e10195 0xb8a05fc0bd017d 0x323e0788c8d9196 0x2ece45480111765) (w 0x18ec013868d18e5 0x3246161863d058a 0x18f242ac8550589 0x160c2844c93865e)) (q (w 0x321e29b8c868b07 0x16e264ac22d0c7d 0xb0a134c2690886 0x120a64ac32f192a) (w 0x325e07a82e5009e 0xbd264cc4230781 0x56c17f82af13ca 0x1cf24f2c6110fea))))))))) (q (q (q (q (q (q (q (q (w 0x1cf264dc2d3017a 0x38439e4c9d81fa 0x32861ac8bd4993f 0x14d43fd8a190fdd) (w 0x28660b1815f0a7e 0x328e23b849d1265 0x166436b8461077d 0x1c343f785190a3a)) (q (w 0xea43fd87050a72 0x2c0427b85670aba 0x57c50c85f50fd6 0x574004800502c2) (w 0x18543f987db02c6 0x26071890e800b 0x26740f7836705e9 0xabc3fa815b05aa))) (q (q (w 0x30620f7c3010c1e 0x7bc070873d0382 0x200c30782af0602 0x183c60c490f800a) (w 0x306402d88e89833 0x24d43054c19855e 0x67423b84fb093a 0xb544ce832509fe)) (q (w 0x1cf4070846905a6 0x200c30782af1832 0x13ee17f890f000a 0x53c27fc6791789) (w 0x1ebc12c85470952 0x1e3c3f3819313ca 0x2674524836705ea 0xabc3fa815b05fe)))) (q (q (q (w 0x13ec07181ef0c1e 0x326a002c0051006 0x25945ac41939452 0x3843dd873c83df) (w 0x1ffc1a08a2916aa 0x13ee1578301000a 0x1fd40ad86770a45 0xbfc00287ff055e)) (q (w 0x28b4594894c8a47 0x81c3fa815b0b7e 0x127452e42078ffe 0x171c2e184d90cbe) (w 0xbfc1a082070ff6 0x13d425f806d0ab6 0x1fac0198aaf03c6 0x1e3c29188031432))) (q (q (w 0x5740af84fb0f9e 0x1f9c00287ff02c6 0x81e3088a30800b 0x38427dc0090e79) (w 0xc0415782f90382 0x63401781fc8a47 0x141778547993a 0x28ca177c0bd0602)) (q (w 0x16c27d473d8aba 0x148c05e82ef05ea 0x151a177c301055e 0xc0400280bd05e2) (w 0x54c26f42f185de 0x1db43f384bf0a47 0xa642f0844708ba 0x156c2c5858d0ff6))))) (q (q (q (q (w 0x58c0af8b010a32 0x200c3c78005031e 0x18443f787e30c1e 0xd6448c42ef85de) (w 0x56c17782d113c6 0xbc418082af0fea 0xbc61b582f285df 0x117c2a3ca3708ed)) (q (w 0x185449985f5093a 0x56c0b089550ffe 0xc940b1815d0fea 0xbcc07d8c9c921f) (w 0x63448781bb06d6 0xc0415782d305aa 0xbbe17789690fd6 0x23a407d80fd09f5))) (q (q (w 0xc0415782ef1006 0x13ee157800885df 0x2f6423b47eb8602 0x1db2487c933093a) (w 0x1ffa49ac58b1456 0xc941778b55121e 0xb4c2fd820f121f 0x183c40182af05aa)) (q (w 0x19cc25b8480929b 0x284e0e48a1293cb 0x18fc27f85c30ff5 0x56c3f384a9029e) (w 0x17d227fc26d0fea 0x200c30a890f08be 0x2d543ff87af09fe 0x58416982d5064a)))) (q (q (q (w 0x146455782af041e 0x1e3c17787cf02c6 0x986130815f129a 0x1fba27fca4b1455) (w 0x1db427f81c904c2 0x2abc0f1826d00da 0x1f3c157815d02be 0x9864a6878f05de)) (q (w 0x24d227fc2af040d 0x2abc28c806d04da 0x58c0af80e7021a 0x13fc3f78261019a) (w 0x1e3c17882ef0f9e 0x71c0718c9e85e3 0x13d2130c26105e2 0xbfc13042f18ab6))) (q (q (w 0xabc07e819284c3 0x9843fa89e305fe 0x23b4240419382b6 0x1ebc4fe8ae289ff) (w 0x1fbc5a884df09b6 0xbec1c386110296 0x1f6c0b18663068e 0x1b4557826d0fe6)) (q (w 0x5740af81e30f1e 0x278c17f82ef0f9e 0x200c0ad82610fea 0x2cfc329416394c2) (w 0x185424087ff020a 0x12fc0b186130bd6 0x278c53088030fce 0x9843fa815b0326)))))) (q (q (q (q (q (w 0x5740af81e30f1e 0x137a17dc2ef0f9e 0xedc082850117ee 0x2c044a184811596) (w 0x1f9c25f81630bd6 0x278c0c98a611006 0x98400287f502b6 0x57c0f1878f00c6)) (q (w 0x156c17787cf02ba 0x442002c7e305f6 0x57c4de415b80da 0x26820afc78f02c2) (w 0x18344db4163832a 0x1ac454941938b4a 0x140af87d684c3 0x1bb438f40058fc6))) (q (q (w 0xbbe0c381f882bf 0xbee2c584b70cdd 0x27f2280c06303c5 0x197a3b6c615097e) (w 0x18ea3e7c615097e 0x183433647d78ada 0xc1419c8c3a8fb7 0x1f8e0a681108673)) (q (w 0x29e44f183571435 0xd7449347e797ea 0xb1c06b87ae8fdf 0x1fce0a984da8f5f) (w 0x1eba3fac1010909 0x11da0aec15d02c2 0x5743c74161875a 0x1e3e2d58c6082bb)))) (q (q (q (w 0x1ebe0e283c70a59 0x24323fdc4150a05 0xad417a47ff81e2 0x23b6192891c9007) (w 0x24f2487c3250711 0x180423b491d864a 0x24d62d68a6c924f 0x12ba4a6c28513f5)) (q (w 0x17ac4a149bd880e 0x284a50ccb830846 0xd745f74a138c22 0x288c27f4a1b8c1e) (w 0xbd40738607090a 0x288e25f861105e6 0x16f2518c2350b0d 0x28de2ef85e70872))) (q (q (w 0x16002815d0fa5 0x576097812909b5 0x1cba3e9c3250721 0xe6c273472f8736) (w 0x1cc61cd873089cf 0x310a525c5c716b5 0x19d40c94a5d8cee 0x267e14e899e8327)) (q (w 0x31ca53cc53b1879 0x19dc3f04aaf8a96 0x21a600688688fc3 0x2aea55bc54b156d) (w 0x101c05b4abb8c1a 0x2b8e3fe8bb0816f 0x2e623f3c6790fcd 0x18445f64b018cf2))))) (q (q (q (q (w 0x2d6e1128b849653 0x14ba1fcc3f107f1 0x21a2295c52b0bf2 0xfd455d452f80ea) (w 0xdb61b68b2890d3 0x23e255dc40715c1 0x61c5b14ae182ee 0x25b6272896c9653)) (q (w 0x2bae00280d515d5 0x19545b8860117b5 0x6c5ab4b858ca2 0x2cc58b895096af) (w 0xb1c16182470616 0xa8c4a482e503c2 0xb0a4a8c0050352 0xa8c4a881e1044e))) (q (q (w 0x8416349518352 0xb6c41c82a312a2 0x5dc27281a903c6 0x2e66553854d12a3) (w 0x1c6c5d8c7090751 0x2f6e0bf82c6978b 0x2fb60d5806703c5 0x1d425fac1a905c9)) (q (w 0x6a44864bf78e56 0x118c07584829833 0x2d163078b449877 0x30f6185830d05c1) (w 0x91c4c9c9930a31 0x3c40864c438496 0x188c33b87da98c3 0x2e3644a8b8c8fb7)))) (q (q (q (w 0x188c639c60f0c15 0x15ec1a286549937 0x43c0598b42993b 0x120264fc0050222) (w 0x12e42308ca581d6 0xea438286d70cfe 0x1d042634ca7800a 0xf3423b44c78db6)) (q (w 0xaac17247419212 0x9442d14ca981e6 0x61611281849957 0x18fa656c15109c1) (w 0x15745a74caf8952 0x1dac25487889963 0x15744b38a209967 0x14c42aa89fe92cf))) (q (q (w 0x6c3b749ff8c1a 0x32d63c280170022 0x32de1ad830305e5 0x32e6245848f09b1) (w 0x32ee12282510b9d 0x2ada607c5eb181d 0x32f62e485cf0452 0x23fa63dc2af18f5)) (q (w 0x13dc27a840d0ac2 0x130c32f4cbf800a 0x23243304cc18c36 0x331638a83c09987) (w 0x1426184c511fd 0x33263028476998f 0x332e26f840709b5 0x2162507c005141d))))))) (q (q (q (q (q (q (w 0x145414859800a 0x19fe002867e9507 0x1a0a005c0050015 0x143464683800a) (w 0x1a1600286848d1b 0x1b72345c0050d15 0x1436f46dd800a 0x1b6600286d88dbf)) (q (w 0x1b52344c0050d11 0x1410646d5800a 0x2c160028b04841b 0x23fa55ac0051569) (w 0x1415648ff800a 0x2cce0028b32855b 0x2db25a1c0051685 0x1456d4b6d800a))) (q (q (w 0x2d060028b4095b7 0x2a32585c0051615 0x145e64a8d800a 0x2fee0028bfa979b) (w 0x2152640c0051901 0x146484855800a 0x1a2c36881b6800b 0x1cee376873a9923)) (q (w 0x1a2c36e49bd937a 0x333e3428758999b 0x334643a8177101d 0x25b427a840d0add) (w 0x17822b7c17709ca 0x1a42669c23b0466 0x335603886918cfe 0x60c66bc68b0d89)))) (q (q (q (w 0x1b6436681b299b3 0x4400b876699b7 0xfba66ec8890036 0x11046444cdf8d1a) (w 0x1abc5f78ce1892a 0xd0459088e50836 0x2e943d387911602 0x339623982d699c7)) (q (w 0x338c2fe8b4f02da 0x1e9c58081930f46 0x2c842ad88e50f22 0x3222671c7a10682) (w 0x2fbc54285b1092a 0x239420d86770c1a 0x2a12673c3411642 0x106c33b8bef19c2))) (q (q (w 0x33861a08b2111ca 0x188c33b8a3919c5 0x17c428c4ce38682 0x302a675c2e519d3) (w 0xb92676c7a90ab6 0x147c26d85f108fa 0x23c40a581a90a32 0x1e7c6768389071a)) (q (w 0x2c8424e86770b16 0x1e7430787970682 0x1e8c6708ce311ca 0x13346444ce199ce) (w 0x3384337849519c7 0x2c84472841b0cee 0x177a670c3630682 0xd2c4a44ce78a8a))))) (q (q (q (q (w 0x5dc1634ced835e 0x24d649a8bee99df 0x33c60ff803103f1 0x28024c8c1671321) (w 0x1ce425640c98192 0x9c66c4a018dae 0xe3266cc2c3058a 0x1722679c23f046a)) (q (w 0x33d62c9865f084a 0x263a355c6830d55 0x12e438d4cf78602 0x6ec4b84cf9897a) (w 0x19ca4b8c2f310da 0x18446374cfb86ce 0x33f6071847698df 0x3132463c615118d))) (q (q (w 0x15643274cff8546 0x14d46274d018aa6 0x22ea681c5570aa6 0xd8c4588d05897e) (w 0xa744544d07868e 0x12a43e34d098f0a 0x94434487049a17 0x17442e5802516b2)) (q (w 0xca44ab81e709f2 0x5dc2ae89ef065e 0x22b468388889a1b 0xdec1b9887b1a02) (w 0x341e299852886e7 0x1554294805f0a4d 0x1c441e04d0f8aae 0x17f45144d118e36)))) (q (q (q (w 0xa8c0d482e09a27 0x345e68088ac9a2b 0x313a68cc06d1a11 0x792627c5570aa6) (w 0x14fc2814d1b8352 0xeb42ab85531a3b 0x34861d685089a3f 0x154c0f08d2382da)) (q (w 0x1c0a692c8190aae 0x66c59e80bd01fa 0x6a442382f3042a 0x1142693c1a11032) (w 0x13142048b37966e 0x13fc2e78cc1097e 0x21842a4858d14ae 0xa8449f87c69a53))) (q (q (w 0x22c433b8a35115a 0x21ec17980e71a52 0x26c69381991062 0x68440c81a9108e) (w 0x154c0ed83ad0a12 0x24fe40c88a90aae 0x349449f8d2303cd 0xdcc2ab855304da)) (q (w 0x347c10d8215053e 0xe0c1c08819112a 0x322403383be853f 0x1c440d281e50a3e) (w 0x112425d8ba111fe 0x197c2b185650616 0x295c49987cf0b9e 0xfd42c68615118e)))))) (q (q (q (q (q (w 0x21842a483ff07f6 0x155c2a98d20927f 0x2eee5dd88469a47 0x15542ac866b0c1e) (w 0x112c3428baa9a4b 0x173c0d580d30bda 0x33740f082c90586 0x1f1c418819b003e)) (q (w 0x8546808341064a 0x15241ff83fb07ea 0x16340b6881910c2 0x173c268893e9757) (w 0x337430a858d0cbe 0x34944588bab115a 0xfd41368d2302da 0x22a41b983ff07f6))) (q (q (w 0xa7c40c88951a3e 0x24fe2b288fe853f 0x3c45d5c1a912f9 0x6a43ff87a69a3f) (w 0x183c25b887b108e 0xdcc40c866b0cde 0x20c2691c5590aaa 0x7840b6817705a2)) (q (w 0x17f430788470352 0x349e0d487fe9a4b 0x34ae07e81d105e9 0x349c4238a61055e) (w 0x12dc286821b1912 0xfd41fd8d250ce6 0x5dc418826d07fe 0x157440c8b4f0702)))) (q (q (q (w 0x15541b98677115a 0x19e4454829f0ab2 0xfec3968d230706 0x2d0a691c3ff07ea) (w 0xffc3964d2581a2 0xbda696c3f507f6 0x792604c2f51812 0x34c60d48d2f80da)) (q (w 0x2d3c0f3855d1a31 0x346640c829f04da 0x24cc3e384a91111 0x34ce0b682d1064a) (w 0x34ae1578d2b15f9 0x5b46998b631159 0x344c0ce4d33855e 0x22b45018b631a6b))) (q (q (w 0x8546958d331a32 0x13b428683730436 0xfd41fd83ff1912 0x34ce14f8d231162) (w 0x253a69bc65d05cd 0x211c0d48d2701e2 0xfec1fa8c891a66 0x348c458881907fe)) (q (w 0x22a24a7c29f1a5a 0x1b43c2829d1a52 0x348c458881904da 0xbcc07387a71a5a) (w 0x9b40f081e70342 0x206414f817706e6 0x5dc5dd894f1062 0xa7c136894f1062))))) (q (q (q (q (w 0x346468b494f9032 0xfec1fa81771912 0xdf41c1881907fe 0x34225ddc29f129e) (w 0x211c69881a9142e 0x2eec41882ff1912 0xa7c69188b1129e 0xfec1fa826d1032)) (q (w 0x113c444429f87fe 0x285e2ae85d1129f 0xb145ddc0d70f8d 0x211c19282a31a13) (w 0x19dc5f7860f0c9e 0x15542a98a17115a 0x32d413687a70ab2 0xfd41ff83fb052e))) (q (q (w 0xdcc14f82991152 0x9b45f88cdc942f 0xffc1fd8297196a 0xa64454855d07ea) (w 0x19dc6804d17853e 0x340610d88ad1406 0x285e50b88311a2e 0x2254627c543189d)) (q (w 0x3466194892e9a2f 0xa7a691c0cd02c1 0x138250bca171a2e 0x253c2e74d1782a6) (w 0xfec14b8cb504da 0x22a42c683f507fe 0x285c458829f0532 0x253e306866a853f)))) (q (q (q (w 0x73c14b809901fd 0x285e1b983fb0436 0x340c41889571719 0x206424280e715fa) (w 0x149c0d081c3076e 0xfd413686110a52 0x22c425f83ff07f6 0x21ec2ac8373129e)) (q (w 0xa7c44f85550aae 0x34b61db852a9a53 0x68443d84bf0ffd 0x2222698c5550a56) (w 0x34ce0788485097e 0x34cc4238d291111 0x253c45883b710f6 0x227c2ac855506e6))) (q (q (w 0x34c44444d29853e 0x34a42938611108e 0x227c4a788b10aae 0x15642aa8373053e) (w 0xfd41fd83ff1912 0x34c601988309a53 0x1a0a662c68d1989 0x20645c6870f171e)) (q (w 0x10ac29e85350782 0x243427f8463009e 0x3c425f8481090a 0x9b44238cdd10f6) (w 0x227c4a788b110c2 0x15642aa8373053e 0xfd41fd83ff1912 0xc945524d399a52)))))))) (q (q (q (q (q (q (q (w 0x2d8c17f898f115a 0x7844ab816d1062 0x20c468688ac9a77 0x288c1be82ff0c9e) (w 0x15241368d3b0342 0x227c4a788b10aa6 0x15642aa8373053e 0x26a64d482fc9a1b)) (q (w 0x2e3269dc6110a62 0x14d440c88a91a1a 0xfec1fa853d0a72 0x343614f889f07fe) (w 0x1cb269ec9571061 0xffc1fd83f51a1a 0x343669c8d291112 0x15541eac3d50a61))) (q (q (w 0xa7c44f86110aae 0x263e4c788309a53 0x5b429a8b8d12ae 0x6840f8881903c2) (w 0xe0c1c0826d1a52 0xffc686829f113e 0x4fa0f8c3f507f6 0xf1c298805b00b2)) (q (w 0x30407187030246 0x20c416c82d10bfa 0x87c2aa816d02ee 0xfd41ff8b8d0aae) (w 0x17f429840c187f6 0x1c0c0ce83c705a2 0x155410a80e101c6 0x17f41ea47038aae)))) (q (q (q (w 0x155c2aa870305a6 0x2eec57043d58a6a 0x2e3440c83d51062 0xfec1fa83ff0a6a) (w 0x14d406081e10342 0xe141c1838104da 0x32241b9829f113e 0x211c1fa83fb07fe)) (q (w 0x14f4686881903e2 0x22c2060c29f113e 0x18341db88471a66 0x21ec294852b0c22) (w 0x227c2aa85570182 0xfec1ff8c89053e 0xb4469e41f187ea 0x8541368b8d033a))) (q (q (w 0xe041fa83fb07fe 0x17f40d08d0d0706 0x227c30881cf001a 0x20640f8821b053e) (w 0xf5614f889f1a06 0x7840b68177131d 0x343c0e78d03171a 0x20640f881a107aa)) (q (w 0xe0c1c0821b04da 0xa7c44f80c11a1a 0x7c61fa83fb07fe 0xf5617285f31349) (w 0x70c1db89c1108d 0x21ec29485270342 0x285a381c5550aae 0x6840e2890d096e))))) (q (q (q (q (w 0x184442380f1070a 0xffc64481f10e06 0x21ec68683f507f6 0x263e14f889f0182) (w 0x121404c84b701fd 0x263c29583b7078e 0x3c414b83850436 0x7c43818611108e)) (q (w 0x30443d8d0d06e6 0x322414f889f0aaa 0x2661fa83fb07fe 0x140a060cd031129) (w 0x17d201dc5050076 0x196c2fa40ff88c6 0xa7e079848083e3 0x27121b9c60d17dd))) (q (q (w 0xe162aa8559096e 0x26921fac9a305c1 0xbd21fdc0f1159e 0x11f417343ff855e) (w 0x27160138180931f 0x285e115822f09e9 0x2e82567c25511fd 0x1a440374d038d0a)) (q (w 0xeec07a8a1080df 0x284636186d88d23 0x1c1c3924d0d8302 0x17f4168470788a2) (w 0x34a60d482e69a1f 0x1684699c6df0ebd 0x34f623c85f49a73 0x2d3a69fc59111fd)))) (q (q (q (w 0x350e2ae8d4182ee 0x23fa6a2c6150c75 0xac6534d47849a 0x352634586d0994f) (w 0x283a6a5ca930ba1 0x76428c4d4d893e 0x354668586389a9f 0x136a6a9c14f0f8d)) (q (w 0x157c47f4d559a16 0xd8c4a74d578ac2 0x35662aa86790ab2 0x1382684c3251a11) (w 0x183c4d34d5b9a16 0x339a4d3c5550ab2 0x19e404c85530aaa 0x5dc0788d3099cf))) (q (q (w 0x1b40a981e3021e 0x14fc22e88950f0a 0x155404c85df0bc6 0x339c40c81a90aa6) (w 0x227c33c89a7108e 0x33fa673c8891ab2 0x3445e64d31868e 0xf842ef4d5981b2)) (q (w 0x2642a985550bc6 0x35764eb87c687c3 0x14221f0c3e11151 0x2a3436c4d5f82da) (w 0x358e01c819a9ac3 0x11743c281531ab5 0x127c26c4785888e 0x15245d0871b1ab7)))))) (q (q (q (q (q (w 0x1e142f04d6590c2 0x1e162a985550132 0x22226b3c2ff1a55 0x22a433d88ad0f0a) (w 0x1c8634687208f0b 0x2f5e27b8bd709e5 0x342e1928d0b1265 0xb0a6b4c0d119bd)) (q (w 0x166432f4d6b854a 0x3641d44d6d8982 0x2c1c5994d6f858e 0x1ac4dd8b8f02a6) (w 0x35bc15282a70d0a 0x22c443085490e12 0x35be0bb88a919ce 0x1c6c229849f0fe5))) (q (q (w 0x35bc3938d651742 0x2d3c5f685670ad2 0x21842a4817712da 0x339c45886151ada) (w 0x34d468747f39152 0x211c1a382ff1a56 0xcc25f8d271176 0x227c3f988311a16)) (q (w 0x151429c88951032 0x222445687850a7e 0x339c45883e10cf6 0x22a43d3821b042a) (w 0x6ac1dd8a5a87c3 0x108c607847e8f0b 0x28140ec8b4e8fe7 0x339e03684509153)))) (q (q (q (w 0x227c1f0855d0181 0x342e12681e48183 0x34d636c81a70d09 0x1b7a6b2c4bf10f5) (w 0x2a4c16489e702de 0x2b1406b85ed054a 0x280c41887c71a12 0x137c24e8653064a)) (q (w 0x152410d855909b6 0x354c1f088610aa6 0x22246b287a7115a 0x27f406045539032) (w 0x35446b2861507c2 0x30644485530c2a 0x154e17381a9113d 0x1f1e30b84890c71))) (q (q (w 0x211c30680f10aa5 0x1e9c6a988888aa7 0x137c24f8a929aa3 0xd8c1c44d6f89b6) (w 0xc1c1518d091ae3 0x19dc41889a7108e 0x22c404c88ad1a02 0x1a32684c7a70182)) (q (w 0x35526b9c0eb01de 0x35564448d091aa2 0x174412a822d0db9 0x17c41548a930a32) (w 0x32a4172868b0d1a 0x6a4035806703c2 0x227c25c80f11a36 0x183c306887b108e))))) (q (q (q (q (w 0x15542ac83470ce6 0x30445888610a92 0xf8444488190f4e 0x154a6bacd55096e) (w 0x15641b186730c1e 0x21ec2a9c4b70aaa 0x3044588d551aea 0x18ea6bac8190f4e)) (q (w 0x23fa6bbc6190652 0x17b4154863d094a 0x227c07881a905ca 0x19cc307860d108e) (w 0x12e42a98b0b068e 0x15242aa8559097a 0x21ec25b88b110c2 0x9c413b8d551a12))) (q (q (w 0x206406088891aea 0x23fa060c3e10f4e 0x14f42954553844e 0xf842aa89fd113e) (w 0x20662f581a10182 0x304308853d0e05 0x68465b47038f4e 0x17a427f851901ce)) (q (w 0x1c0c44f89fd0b1a 0x342643d83e10182 0x13cc28b804f194d 0x15245a784e5140a) (w 0x183c5f74ca790c2 0xd1c2aa8d091162 0x845b64d09915a 0x42c08784610892)))) (q (q (q (w 0x13c26d84df1996 0x24346a984850902 0x22241f088610a92 0x21ec6aac7a701e2) (w 0x269a684cd09108e 0x227c49188b10cee 0x21ec6aa88470e06 0x22b61f08d09115a)) (q (w 0x332c5a8849f03dd 0xac6a884db09be 0x15742728b4f153e 0x1c0c44f8c4f112a) (w 0x222406088610a92 0x329a0f7c8ad07c2 0x22542ae8639094a 0x227c62785150772))) (q (q (w 0x17ac40c88b113fe 0x121424081a1076e 0x1fe410a80f1121a 0x22b40608557043e) (w 0x211c1f088890f4e 0xe120f7c87b03de 0x85625f88b10c1e 0x3c4023804507a9)) (q (w 0x12fc68088b0870b 0x155e43d888903de 0x211c0788bbb0215 0x354c0f7887b042a) (w 0x22242ab88310f4e 0x1c0e36a86ca8aaf 0x1fe61928a2111e9 0x158c31c84070b91))))))) (q (q (q (q (q (q (w 0x1c0e38181b6880f 0x20664448d6503dd 0x52c2698985070d 0xb4c3fc82d4912b) (w 0x86c44a810b019a 0x17f43d38099043e 0x22c418285590ce6 0x15540f784b71032)) (q (w 0x3042ab888907c2 0x2a4c2b185c88133 0x1be438086db0183 0x2694126851506a2) (w 0x17b42f5861905ca 0x19cc306889f0132 0x15242aa8559068e 0xf842ab84b710c2))) (q (q (w 0x12e425e88191162 0x222410a884701e2 0x26210dc7a703de 0x3c410d88c906c6) (w 0x22240f78215108e 0x21ec40c88b10f4e 0x8566ae85568133 0x2c2c49780d10009)) (q (w 0x12f443085490642 0xa8c17281b1049a 0x183c423887b01e2 0xd1c339860d113e) (w 0x15542ac81ef096e 0x26441882151162 0x22241f085570f4e 0x1b542528c94800b)))) (q (q (q (w 0x18641a886f90db6 0x12e4172824d000a 0x21ec15180f1097a 0x22c4339860f108e) (w 0x15542ac8347042a 0x7bc25b88610a92 0x20c42ab87a71112 0x156463c40058132)) (q (w 0x33fc43d42158aaa 0x20644588215108e 0x1e9c04c8831000a 0x1a12002c1ef096e) (w 0x7840f280f50046 0x5bc42c40999952 0xf3c28541ef8592 0x68428f421587b2))) (q (q (w 0x87e0d082e68437 0x27f41e7c5e90a31 0x129451343d98b1a 0x152625c83ee87c3) (w 0x3722aac0f50d09 0x1a4206ec67f0d4a 0x95428c45578362 0x67c0fd4559849a)) (q (w 0x19c077810c8d23 0x1e9e02781e48d4b 0x173a3fcc3c1008e 0x1a3240cc42f084a) (w 0xeec241483181ea 0x1742423cd730d1a 0x12342fa48618ac6 0x22262158a1e90f7))))) (q (q (q (q (w 0xf2a44ac4c508fe 0xf94056843f011e 0x22b664c847e913f 0x22c63e68a610f6d) (w 0x6e247ac61115f9 0x269e0f181e7048a 0xd424ffc04f03c5 0xd8c3ed4a278df2)) (q (w 0x194c309865e8fb7 0x313e30c863a9777 0x29ca653c34115f5 0x17d2539c84b05fe) (w 0x6140f24d018a26 0x23a441b418583c6 0xcdc10686f29a13 0xd326a9c2271aa3))) (q (q (w 0x143c2fa4d5584aa 0xee40d288fe9abb 0x31d663a86d89acb 0x1e543d58ce10f59) (w 0xf6452a89229aeb 0x293e0028a4e94ab 0xbda6bcc1cd0a59 0x2e562fb8613172a)) (q (w 0xd4c1ac81670441 0x35ee00282f705f2 0x19545b8855b172d 0x2c9e0108b2696e3) (w 0x2e5e010802703cd 0x35f62a8854f0be9 0x269a6bfc53918fd 0x10ac2e44d818d96)))) (q (q (q (w 0x186c1f74d838846 0xa8c0b788c29b0b 0x362614e838c9b0f 0x1826c3c1771b0d) (w 0x2d543cb4061811e 0xc2c3314d8b8f2a 0x9442e64d8d8c3a 0x31a22e6c27103ca)) (q (w 0x31a629985a509d2 0x26da6c7c60f05f9 0x1b626c8c60f06ba 0x15c26c9c27704e2) (w 0x14fc2854d95881e 0xca46b54d978ae6 0x366628a85c89ad7 0x22326cdc64b0a11))) (q (q (w 0x3676447882911ca 0x20ba6cfc3150be9 0x17b431c4b7b96f6 0x22c645887b49b43) (w 0x29dc4a583191201 0x140c0b282370bf2 0x28e42b9853f1b2e 0x27fa11bc0050c46)) (q (w 0x10c0f14319808e 0xc6618c84830096 0x2bd2480c03518ed 0xbd24ffc60f06ba) (w 0x223a53bc16902ce 0xcb41644c778cee 0x69428f4da382de 0x13a42d28d069b4b)))))) (q (q (q (q (q (w 0xd743364d078c1a 0x2d8c4144da78c1e 0x20826d4c88d107e 0x140a6d5c837168a) (w 0x17e42814dad8bfe 0x20dc33b8daa9b5f 0x36c629985029b57 0x78a55fc0f3157d)) (q (w 0x32a4346802b004a 0x36d62c0819a9b67 0x357a6dbc1a90781 0x13a46d84db98ab6) (w 0x20b446b88331b63 0x141ab48d79056 0x886002822086af 0x1f8246cc00511b1))) (q (q (w 0x143bc47e1800a 0xc76002831c8ef3 0x278a4a9c00512a5 0x141b349e3800a) (w 0x28260028a0886cf 0x2552536c00514d9 0x1453e4955800a 0x21b6002886c94fb)) (q (w 0x96a008c0050021 0x14492425b800a 0x27de00289f6924b 0x2a2a48ac0051229) (w 0x1400b4a8b800a 0x6e002801a802f 0x2cb254ec0051539 0x143574b2d800a)))) (q (q (q (w 0x27d600289f48d5f 0x1f9a5d3c005174d 0x1458047e7800a 0x1bc600286f09603) (w 0x1f72516c0051459 0x1460947dd800a 0x23de00288f69827 0x33ea5abc00516ad)) (q (w 0x144c84cfb800a 0x24d600289349323 0x20b2002c00512e1 0x17d23edc8370fb6) (w 0x2c4c455497185ba 0x1e6405986aa9b77 0x36fe17f87969b7b 0x17242d182710ba1))) (q (q (w 0x370e13683869b83 0xbca6e2c0110f35 0x282c31f4dc781fa 0x93453a4a0b9466) (w 0x1a2455c4dc984a2 0xd045d4825a9573 0x36ae6d5883484b7 0x372e008801b0ec1)) (q (w 0x1d22515c5a91455 0x5c3b14dcd8036 0x1daa6e7c0110036 0x16b44f14dd182b2) (w 0x375633c888a9ba7 0x325a505c55d1415 0x374c1c44dd78546 0xe4419f83569ba7))))) (q (q (q (q (w 0xd5c1c54dd9871e 0x3764141828f13c6 0x376e0dd89e29bb3 0x371600d80171b89) (w 0x15040c585770a09 0x62c2bb850a9bbb 0xac447b4ddf8a82 0x2ea416c82d30fc2)) (q (w 0x2c0447747e18682 0x4400d87449bc3 0x2ea433b8de09bc7 0xd4c47b4de18682) (w 0x26326f2c3910716 0x379419d8a6d11ee 0x2f0e5e18a7c931b 0x25546f3c3711855))) (q (q (w 0xac448186729bd3 0x4d41914deb8c06 0x160028221056a 0xb0a09acb171909) (w 0x14dc62c4ded8bda 0x4400b8dcc98b3 0x37be6f6863c9b9b 0xda43378269028d)) (q (w 0x37c653e82210c1a 0x8da616c3711859 0x162c33742378cea 0x30b66168df09be7) (w 0x238e33a8de911c5 0x13e26f4c6370b95 0x63c62c4df18aba 0x2f561b38bd49beb)))) (q (q (q (w 0x2926fbc0e711d1 0x1940874df98122 0xa1c14882209bf7 0x2022143c54503f6) (w 0x33da6fec81d13fe 0xd941104dff831e 0xa3c002436586d6 0x161ae83890506)) (q (w 0x4400d80170039 0x38060738a6086d7 0x1f62701c16d09e9 0x24860b481671242) (w 0x378a702c41507c9 0x5c6e54de3802e 0x381e2c885ce9b97 0x2afc704c24d036d))) (q (q (w 0x362c3d54e0b9952 0x383e0e18c529c1b 0x384641f8b551119 0x384e0b28b631001) (w 0x38563e58b550f6d 0xce42a188f70401 0x7044954e17831e 0x3ec07e87669c33)) (q (w 0x387607d87649c37 0x172a70fc5950cc1 0x15cc6d64e218b2a 0x32da6d6cbe50a82) (w 0x93457c4e2382ce 0x33c40cf81f895f3 0x38960c182c699e3 0x370a713c6cd0e35)))))))))) (q (q (q (q (q (w 0x2e9c1c64dc3868e 0x38ae1518d7c9c53 0x2ae2716ca0d0a51 0x38c612a8e2f845e) (w 0x2962719cca113c5 0xabc7194e35896e 0x26860c589a09c67 0x42a71bc5a90a51)) (q (w 0x374c3374e3981e2 0x178a6e9c6790532 0x163450e4e3b8b5e 0x265e4cb81409c7b) (w 0x388271fc68519f1 0x8942e54e41960e 0xac40c382209c87 0x1212722c2d305b2))) (q (q (w 0x6bc28c4e478772 0x158c49f4e498b22 0x392e2b48cc6927f 0x39362e884270b95) (w 0x198402785151989 0xfcc2c34e4f934a 0x15d41d5850a9ca3 0x39560c78d0e9ca7)) (q (w 0x14aa15fc2bf09ed 0x13147234e578b16 0x39666b983ee9c8f 0x396e223826d0ba1) (w 0x39760a382690ce5 0x150c0c883b10a15 0x39862fc85069cbf 0x752731c0450a39)))) (q (q (q (w 0x3f43a44e6584b2 0x14dc6324e6781f6 0x39a613685ce98cb 0xb94735c24d1615) (w 0x2fca737ccff1cdb 0xdec4014e7182a6 0x22b426c437b91ee 0x39ce22c85e6915b)) (q (w 0x39d603183b707c9 0x7e273bc32f1cd5 0xe2a73cc16502ce 0x337a73dc3470296) (w 0x395a73ec3bb0772 0x24c0564e57876e 0x284650881829cff 0x26ea740c0691ae5))) (q (q (w 0x38dc1104e8380d2 0xd9417e8607056a 0x8ac6a84e858c22 0xe22744c30b1d0f) (w 0xa642bd8e8b86ca 0x188c0024e8d8606 0x227a747c303131a 0xeec4f94e9180f6)) (q (w 0x13346e54e9381de 0x5d46c34e958996 0x3a5e13681e69b0f 0x3a6632a855b1075) (w 0x3a6e24080e714a9 0x19aa74eca5d06ad 0x1ec453683570b66 0x3a7e31183430f86))))) (q (q (q (q (w 0x188c33584411509 0x3a8e24e89149d43 0x2452752c153130d 0xa241498627159a) (w 0x56a566c38d1516 0x1b346c94ea782a6 0x2a2a754c9a703ce 0x564492838f0676)) (q (w 0x368c42c4eab86b6 0x3abe1b18acc9d5b 0x23b616488ed1049 0xd5a758c45707c9) (w 0x7247424eb38af6 0x3ad603d894c9d0b 0x193c1c4857b11b1 0x3ae62d385e49d6f))) (q (q (w 0x36d62818db50a0d 0x16940c98eb30bbd 0x6642834eb38de2 0x11542f34ebb8762) (w 0x18945d383ab16ae 0x7fa5abc5050a06 0x2d5a48dc91b11ee 0x15cc51c8ad10bfe)) (q (w 0xdce2d9837296af 0x7e275ec5b30a51 0x63c4d088f71322 0x31624d0c4e90672) (w 0x16e21d8c3b10322 0x38b42964c5984be 0x3ace29c8eb29c5b 0x70c594836518a5)))) (q (q (q (w 0xdca75fc305055e 0xdce536834306ae 0x34aa5abc53f16ad 0xabc307835d149a) (w 0x2ca41b24d2b85fe 0x3b0e2f489fc9d83 0x3b164458b571105 0x226a763c8d91c51)) (q (w 0x52c5884ec996ae 0x3b2e1ad8a769623 0x33c2766c3030711 0x3ab2678c3030376) (w 0x2b445d34ecf8486 0x8844c88ebc9da3 0xeac4b54ebd8c1a 0x3ae622a8eb892d7))) (w 0x1954769c57b0441 0x19442ff8627173e 0x1dab 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,5192928283519663702919681185956001),(4,828761849185247365),(5,1805979735667294212),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,80273342496796),(22,62871669684270893737582734),(25,8412530502476195242009),(29,71335183677961894102401192),(43,9076843046387410083975),(48,7305658333200229924999),(55,19948161548430509430849540),(76,982950687764386498554651525143),(84,1153024870982262960),(91,563017030409265229),(95,999887088206897294),(96,8275532637455916043283586448203842),(100,14161494171),(101,7748447747163028619411),(110,19948309149407446254534660),(127,549493036447842323),(143,9224227824150620029075),(154,88859848212345678522023959),(160,563017031214735452),(164,8191210135129613820046),(173,184665178586120209),(174,436900844995321877),(175,262470492332655769768214151186),(176,125908847050900),(177,9335097462319832539309),(192,10773132750418941878276),(193,10773348923201055662084),(194,88255274414892394825711620),(201,1148557009375518910),(205,810742502202318980),(206,1026915284316102788),(207,1026919682631049348),(217,10846928735012546469894),(218,10847144912193109426215),(219,10847144907794660253702),(220,10847144912193109417990),(231,819750800968704134),(232,1035923583082487942),(233,1035927981128999046),(234,1035927981531652230),(247,262463237818372264576912883718),(248,4685914399718014181426),(259,1040432681274720431),(262,1806001728584532012),(266,1062975419496824969),(269,91816603738182),(270,8412562077158187901096),(271,91813382119446),(272,102266259734690),(283,9408979020804116955332),(295,30239925592079),(301,77380587534759446472622240),(304,84326745359715936150102082),(308,131957436235919),(311,9408947493957323702462),(323,72844643581776435227148424),(333,77380144857964063808102545),(335,423386199232012307),(342,262462330902642123870004674578),(351,3726683693039764267029),(375,70124486754715918436475046),(376,130298906689572),(377,855785096552431766),(381,1153061705090981983),(396,391858250309730311),(398,571996610207115187458072174742),(399,1108009767241474203),(400,563017031214342189),(410,9445579743086698168495),(412,125906632220841),(427,140200551743650),(434,105015642783906),(435,1148522920622260386),(437,119860593524764),(438,9445881510650212442287),(441,1148557008704086178),(445,636375535919817836167439892642),(450,391843405828792327),(457,80273342496835),(462,887298196832829572),(463,896305396087570564),(464,950348591616016516),(465,124804368744580),(468,178125984538628),(472,127008962322565),(478,1468229559387799623),(479,1468220762757849094),(480,1468229558850871302),(485,126457663250566),(487,67627347927078),(490,3210048751038498021398),(492,572019281996005414),(496,563003284902903825),(503,15053020595190753755202),(505,923326993851793540),(506,572008833883758630),(507,932334193106534532),(508,16913244367),(509,391851654649405465),(510,986377388634980484),(511,9076653869361651949734),(512,119860593524899),(515,563017031214809165),(523,1044961022799618212),(524,108313439215748),(536,38387453479846891496267846),(537,563012082741321796),(538,633898146676441616215547707565),(562,1751949738842415122),(570,8154348193072454975652),(584,9408924967160140701858),(588,139652943691931),(611,311992929976338370547801489474),(612,311992929939422362203222278210),(622,1004356049392238624),(627,213861857525859),(629,15436906723),(637,828762948898201733),(639,572017632124526614),(640,75319298277412),(653,91811972677640),(656,67),(657,436900846270357521),(661,1071984270166769830),(663,8523422683936004055175),(675,8117513229724589768740),(676,1010191112170186332089059213378),(681,2150158270771006118243477641109550),(682,119989097627488584571437060),(683,56630687752199),(684,56631426015279),(694,13429734148748914294828),(695,901257829432699492432431382569),(696,13429788191944442740780),(705,8449626711987856973988),(707,1080994217999302828),(708,1135039063399170220),(719,13503521126143398363182),(720,13503584177088541343790),(721,13503584176538181550126),(732,1080995317645164718),(733,1144046262788145326),(734,1144045712428351662),(742,4169450593401734242312),(784,14499708363666732302394),(791,1144052860663341242),(793,4612240016713468903485),(823,1153061708313116862),(824,125355601207437),(831,1751936540138848260),(832,436900847075696665),(833,1769950938648330244),(834,1787965337157812228),(835,1153024870445277344),(836,1751958533056086060),(837,1823994134176776196),(838,1842008532686258180),(839,9224412492627606724791),(840,4706083583113257583045430704406660),(842,3252489),(843,3318025),(844,3350793),(846,3219725),(848,3186959),(850,391835709247488007),(851,77380587534761645630202024),(852,3350805),(853,19949268380100378662846468),(854,3252503),(855,9408947495606255190178),(856,3350807),(857,3219739),(860,3318043),(861,3350811),(864,3219749),(865,3252517),(867,3350821),(868,3186983),(870,3252519),(871,3285287),(873,3350823),(874,1769972931565568044),(875,14352044320389790793794),(876,1783483730447679532),(877,14499618272979467206722),(878,1819512527466643500),(879,1842030525603495980),(883,3285297),(885,3350833),(886,14794766178158820032578),(888,1148550411634221218),(891,3350845),(896,3350847),(897,262474118076930293647676858374),(899,29017208394613598147706884),(900,3252549),(902,3187015),(904,3252551),(905,3318087),(907,14942340130748496445506),(908,1824007332880343058),(909,14610298737421724516418),(910,1787978535861379090),(911,1801489334743490578),(912,27204004155144888637243396),(916,3285329),(917,3318097),(918,119860593524822),(919,224307217989731),(920,216060880781411),(921,3187055),(922,3219821),(923,3318109),(925,12876304794493026664514),(926,563012082607030308),(928,8117513257767505510534),(929,80273342496875),(930,756685010740740136),(931,1026900988382969956),(932,1134987379439861884),(934,1143994578694602878),(935,3285357),(938,1080944183911415920),(941,80273342496854),(944,819735405523927094),(945,1035908187637710950),(946,80273342496792),(947,80273342496864),(950,4686036006804967399511),(951,657604719426961424),(955,8523224517305122979973),(956,8523251547150365327510),(962,463926292795170823),(967,9445881516150992003248),(973,810728206269186100),(979,319781964573900807),(983,9076843046387410346119),(989,12282306695),(995,68726725271643),(999,572025879535558743),(1001,1153022671489073213),(1003,901258132033129809412350246956),(1005,9335052399378812420148),(1006,9408978989464948064416),(1008,9408978989464813904020),(1009,130618134431408136),(1011,9408924946269285400736),(1013,100617462030469),(1015,77380661380282536600871072),(1017,4685981953163004616783),(1018,3468379737510098706453),(1020,12027736546106338050089),(1021,8560320698774741164228),(1023,423386197419933721),(1025,9076653871010986516646),(1030,54429382639636),(1036,62128782958640),(1042,486444288650321940),(1048,123615875086332472095555588),(1052,1491011),(1053,486444289657053225),(1059,1012666085185398941849200246788),(1064,454900949786730537),(1066,2150098844208105591415719610859524),(1068,2150098844208105591415721020260358),(1070,486444289120182308),(1071,56631627382820),(1072,563012081197621296),(1073,8560329705973257527462),(1074,8560329705973257527465),(1076,1148550411634450594),(1078,77075810226508334890238102),(1080,8855473082259450224692),(1085,441403896880578610),(1092,572025878461669447),(1098,572025877991931983),(1103,574473699137772625688639185032),(1108,4058770141607484596265),(1110,807167736801559851526183862278),(1112,675609216962428956),(1116,463924093772251215),(1117,69827377741886),(1118,69825297276990),(1119,8523332619641111781512),(1120,463909248217432086),(1121,1416241616446957777358985134688689933623803908),(1122,1071984270166614182),(1123,572025879736934462),(1124,67624126308374),(1125,51682885394454),(1126,34088551882774),(1127,1153061709319864540),(1128,270246217769000985),(1129,119859049816219),(1130,1062970466795225112),(1131,59244006547491298290204724),(1132,12819202210),(1133,60480052568134),(1134,140204712886460),(1135,77077913186856835860447374),(1136,1148553160883421371),(1137,77078356138423477673042082),(1138,140204712886453),(1139,1148519072331514006),(1140,1148519072331612310),(1141,101708449775640),(1142,633901772789227611178028793876),(1143,9445818437715709329577),(1144,101716972601368),(1145,1153061709319864508),(1146,1040435979809628310),(1147,102266461036706),(1148,30240126828564),(1149,9445872508951536042172),(1150,1153060608666992819),(1151,262470492037476332793191841836),(1152,98967322140813),(1153,9408924976506190790818),(1154,9408979020804787773602),(1155,103366442524819),(1156,896315842521899142),(1157,1153060609606779061),(1158,423386197419933718),(1159,1153025970560958525),(1160,9408924972111030050985),(1161,508929300297359377),(1162,77380587498732848208527522),(1163,563017029805285453),(1164,7010591510958125162646),(1165,8560127020898335375496),(1166,103913848479780),(1167,69825498669118),(1168,1148519070989205558),(1169,572019281996005438),(1170,77378189259870929595662481),(1171,138003474841748),(1172,77380587593332631719485609),(1173,1085468676608802952),(1174,563017030140600349),(1175,32989040254996),(1176,121504424476732),(1177,69827377725500),(1178,77078356160951919157158050),(1179,454896551270432809),(1180,127558718603428),(1181,8560307092856827584536),(1182,81917643235364),(1183,2535581007852476998544656895000622),(1184,68725651243059),(1185,572010484829143110),(1186,13540387581146570522690),(1187,2271904730338006202848682145497134),(1188,34088551882790),(1189,9445881522749001547998),(1190,7674633757517434462344),(1191,9445881521099197178046),(1192,3911173669917072728105),(1193,76171182117838041390874820),(1194,1139514621721690274),(1195,454892702644117542),(1196,5172623582532897940802930366758982),(1197,563003285104230429),(1198,725148265993601048),(1199,91812912316438),(1200,563012082606932016),(1201,32989040255012),(1202,11990861078954968186946),(1203,563012082606768164),(1204,1031424932129874068),(1205,1139538264443338957),(1206,463926291520200745),(1207,4686022496006487916625),(1208,4501446951832817950759),(1209,1153025970023956541),(1210,391847256132993049),(1211,1153025970829394065),(1212,1148555905367113890),(1213,4685909891719534927897),(1214,30240126844950),(1215,563017031214399533),(1216,508960090515308561),(1217,114905475416096),(1218,103912238432348),(1219,184665178586136593),(1220,83015275585556),(1221,563017029805252677),(1222,77380587336600512307151008),(1223,3505273226209220026406),(1224,1040433780048076967),(1225,495452588020785190),(1226,9408965512754617892927),(1227,4612194984565687418948),(1228,60480052420678),(1229,9408947493954839863391),(1230,828761849185280148),(1231,140203907317905),(1232,626467786099367255126788350114),(1233,69825297104947),(1234,391858252256043033),(1235,88859811120683203371794438),(1236,609126650398519927660924878935),(1237,9408965512754617868478),(1238,122602056810528),(1239,648565628093014025),(1240,247720521641435143),(1241,855787295642878097),(1242,81915763957782),(1243,9445881522749001547966),(1244,10805231632),(1245,238708374114467845),(1246,2515281262251981717995589676318748),(1247,391851654179504150),(1248,391851654179504153),(1249,1044961022799282309),(1250,10773132750418941878293),(1251,563000534983155732),(1252,98410317651988),(1253,562979093835128857),(1254,562980193548083225),(1255,572010485164728400),(1256,121502545084448),(1257,238708374383042582),(1258,572010484829044787),(1259,572025878662783005),(1260,120960373522453),(1261,1144006670839177256),(1262,1126035161940942995),(1263,810716658913746996),(1264,67626274054214),(1265,103915996954786),(1266,631424986976139899957829845014),(1267,572024230469419055),(1268,648571125651152905),(1269,52780115107861),(1270,120960373129285),(1271,4612194980714644938793),(1272,9445818464106941358256),(1273,495452589698629654),(1274,1153022671824634001),(1275,77380661141591754940874897),(1276,9445872477612233072813),(1277,7674638264415596716168),(1278,572024230469492830),(1279,140204712902839),(1280,262472305979671133941301526556),(1281,103915996954748),(1282,60480052568102),(1283,69826370846779),(1284,1153024871049216145),(1285,55617266090229096805867612),(1286,1144046262788087982),(1287,314470321470415540720478142508),(1288,262473513614020486333089488900),(1289,8781695141208258961583),(1290,495452588557656105),(1291,55531914371117),(1292,4685909891720273322016),(1293,140204713033911),(1294,67627347927110),(1295,69827377872990),(1296,563017031214735420),(1297,571985728915503451014106456151),(1298,9076626847213796245527),(1299,1765480327390117934),(1300,846777897163571333),(1301,72846303851798962166349969),(1302,9335137969974581412000),(1303,9076843046387409543207),(1304,1080994217999302833),(1305,563009333827960868),(1306,1148519072331612326),(1307,633902075796053850299794063534),(1308,9445872513900143747260),(1309,572025879736934494),(1310,1022420481855627428),(1311,1022418282630906004),(1312,9408911461862038323366),(1313,69827377856604),(1314,9372026932528314458153),(1315,936845490254913671),(1316,8449437547608159715461),(1317,1639378441399312433),(1318,77380661434325732129390767),(1319,626473526762809314453939830934),(1320,8523251547150365376687),(1321,8523251547150365401238),(1322,55617339886213690410459230),(1323,572019282331623472),(1324,9408965512753543889007),(1325,56631627399206),(1326,140204712960173),(1327,626464157735029014700822872144),(1328,140200014946454),(1329,1071978770998018193),(1330,1153054008510218385),(1331,8855473062466562695209),(1332,74355948497810652570771591),(1333,1085495068914893005),(1334,139100905914530),(1335,508960090381459488),(1336,9445881518900173586611),(1337,9297974255951700525110),(1338,69827377872958),(1339,1107989974287311011),(1340,8892371076208741654664),(1341,77380587570812985120686244),(1342,77380661402821424854696098),(1343,1080994217999442085),(1344,633901773785977887723682726069),(1345,2150190453584585897409895756611588),(1346,9445881522749001416894),(1347,633901773084911518939671339176),(1348,91820294275113),(1349,102266460979345),(1350,14647012062339038109700),(1351,4685981958111746252841),(1352,508963389318750249),(1353,123314603042287727034376258),(1354,4685896383670841393178),(1355,69826371133531),(1356,8275537589216073184804686313168962),(1357,508967237811044429),(1358,9335137996363196022929),(1359,563012082607079492),(1360,138553766846531),(1361,144131132672245765),(1362,572025879736918076),(1363,495452590638030889),(1364,140754603065566),(1365,140754603065439),(1366,7584178224),(1367,15053034108739421585474),(1368,837769598127751184),(1369,125355130912784),(1370,25994340335139282386731012),(1371,307042076661112988414421516332),(1372,32038784983802034472189980),(1373,68726255394893),(1374,131400163344478),(1375,47832917008403),(1376,34088551653395),(1377,123314529255310332684501058),(1378,572010485097168925),(1379,9445872501801958228035),(1380,12818825270),(1381,103366375415972),(1382,5192923328738667778912251490336913),(1383,2251609936497372893390938420232236),(1384,9445872508951535780027),(1385,75319768064036),(1386,1153060607593251003),(1387,7674777876553801015436),(1388,53332085579801),(1389,19949194611137382822494212),(1390,139648782286864),(1391,5719867316400044381368080398434316),(1392,454893802491289620),(1393,9445813930817076723728),(1394,463924642386993193),(1395,463926291654434857),(1396,1144046262788145329),(1397,14942159953224739758086),(1398,572019281996062790),(1399,69822679752751),(1400,247725470047715335),(1401,1144034165945630846),(1402,1148557009710989502),(1403,1153061704957296800),(1404,15090008677071282683943),(1405,846777347407741088),(1406,1107989974220185750),(1407,7584178256),(1408,9408979020801566482594),(1409,4501496501875354517541),(1410,37782916774036839080493084),(1411,69827176046639),(1412,76171181919654915889037472),(1413,4649056922774018572332),(1414,441397847553171511),(1415,1134975282328117273),(1416,1153024870511534113),(1417,8389484636),(1418,1144011620587798544),(1419,56631425687559),(1420,802217790180640615974389973017),(1421,68725651243067),(1422,68725651234845),(1423,68725987057750),(1424,140204713017532),(1425,9445818463005818880111),(1426,81915763957768),(1427,22542538678277),(1428,1139511323186798761),(1429,307042983687519092713074475052),(1430,633901773896662832675353378978),(1431,77380624248099210146070544),(1432,1148550408748531872),(1433,33853833920188962826453008),(1434,486444287844851717),(1435,262472305868950137102397882384),(1436,277330608654923736974124138512),(1437,72539681652918763341316112),(1438,103366375415956),(1439,121502545199136),(1440,307042983687456031321362907180),(1441,342311506240749574),(1442,1153061709319749815),(1443,7181475876),(1444,247725470584791078),(1445,30239858483222),(1446,56631627227183),(1447,59380540940324),(1448,463924644199129120),(1449,103915996545052),(1450,139100503318676),(1451,9445872508951535780002),(1452,178126320082948),(1453,68726255132717),(1454,77380661380308928101482672),(1455,59380540940356),(1456,1153061709319864501),(1457,139100503318692),(1458,1513271053555212304),(1459,9445881487010712445104),(1460,1157525168114761782),(1461,55531578957860),(1462,168797668150216573936684183442075429158916),(1463,563003286043729945),(1464,633901772789619494721535385668),(1465,9445872497403442266260),(1466,8523702366),(1467,9445881516150925017278),(1468,69825297104955),(1469,990861195576434740),(1470,141295700902000),(1471,56631627014151),(1472,8892375587506359509128),(1473,572024229395554336),(1474,77380587539282837779161236),(1475,563009333827764284),(1476,122408425186410819356295234),(1477,108312969494662),(1478,1026940575633997924),(1479,454889953395154949),(1480,2029367050631890780169),(1481,9297974246605583335548),(1482,75866884406893704238850142),(1483,26391030702085),(1484,463926290647785513),(1485,2271899778577775274351287710793772),(1486,15053047628335000698926),(1487,74357830281905344559374511),(1488,119688342092277903713206338),(1489,906210194089666827543604756526),(1490,1148557009375109293),(1491,132503634845858),(1492,103366442524835),(1493,463901001746030614),(1494,1080932637562642525),(1495,99515802632220),(1496,218258158952452),(1497,1080983771162443888),(1498,486444291670548557),(1499,68726725247067),(1500,609136625549358428175966994566),(1501,76473265944723366846775390),(1502,4685981960860659916841),(1503,1153061709319905485),(1504,7674638264415596716172),(1505,633902378359595188227398795426),(1506,32039854985043497856811012),(1507,756673463385301032),(1508,1468220762757849127),(1509,463901001544548359),(1510,144296838723706290810476723457673614475268),(1511,56631426162767),(1512,98414478770258),(1513,7674638256168252850309),(1514,5172623571047844377542671662915746),(1515,88255311515560969450618884),(1516,108313439436965),(1517,454892702778163205),(1518,855785096552431639),(1519,855785096551391255),(1520,126458804101254),(1521,563012083211083824),(1522,9445872513900143747292),(1523,563012082606833724),(1524,1044961020786016365),(1525,77380144830940816776732848),(1526,463893304023654407),(1527,1148557009711120574),(1528,508966138030718993),(1529,508960090381090833),(1530,463901001544704022),(1531,2990417),(1532,68915560935102388437680260),(1533,172882219891445379294602827415091591757868),(1534,120960977502356),(1535,846779546632364196),(1536,572025879736918108),(1537,1062977070912282788),(1538,824251100920053800),(1539,815243901531111464),(1540,609136019573626447386241253544),(1541,97314363261036),(1542,4989943235330579381132507864924200),(1543,572019281391935567),(1544,77380661434329030999867565),(1545,7010609527006506008721),(1546,53198824209243672341971077),(1547,1035925232349929606),(1548,3800452665381587591190),(1549,563003285842878496),(1550,5839020087),(1551,9224480049372071608498),(1552,436899746758762521),(1553,436878302859436054),(1554,9076870068535266394319),(1555,549493036112338997),(1556,67074706038837),(1557,9445881516150320775343),(1558,633902377990552182424973082774),(1559,9445881521099398504670),(1560,69825498636355),(1561,5839020054),(1562,55529833930793),(1563,70126147096801536703266948),(1564,56629345574953),(1565,47833453633555),(1566,33539064520742),(1567,1153061708312993982),(1568,1153061708514320574),(1569,463901001477644326),(1570,14647165178680061501444),(1571,129757943210148),(1572,8523538499),(1573,6308945987),(1574,391847256133091353),(1575,68726724984891),(1576,508960090515251217),(1577,8523251547150365376678),(1578,114905475432540),(1579,9445818463007429755049),(1580,1080995317645164721),(1581,1153061706366836926),(1582,7382818883),(1583,69826572509251),(1584,391843405828882440),(1585,77380144848956864620781744),(1586,69823915520293541906776200),(1587,1148518522240155798),(1588,1148550411634647238),(1589,1148557009375502556),(1590,13503584177088541343783),(1591,8523224525002509721750),(1592,609123930094064850460490506260),(1593,9408965501757622247602),(1594,262474118076966323544475885574),(1595,141304223744096),(1596,1148555359906676919),(1597,846777347407683732),(1598,936845489248239752),(1599,9408924972660920205478),(1600,2576128490155799620174094440783916),(1601,584377824689863841435209760933),(1602,88859848212345678522023942),(1603,1040457421293019305),(1604,119860593524760),(1605,99516138307731),(1606,423386197889835030),(1607,423386197889835033),(1608,252559716987521837668862312452),(1609,563017029805056045),(1610,563000534513369133),(1611,391858251249369095),(1612,1468229559052197894),(1613,9408979012556504359090),(1614,9445872508950931742893),(1615,2804215865172004241414),(1616,9076626847213796319401),(1617,7748515297857360601148),(1618,423386199231766547),(1619,1139511323186823328),(1620,47832447107091),(1621,13503584176538181550119),(1622,436899746758762513),(1623,563009333559263261),(1624,563012082741321764),(1625,1134986277444886544),(1626,981897982155816976),(1627,100616656699542),(1628,53332421533776),(1629,62127776063527),(1630,2515298598550835422096582739853378),(1631,18777495625973433720823837405930176548),(1632,69826371084375),(1633,572017629976780822),(1634,30830486412040401280090116),(1635,2576128491667288936085707345477676),(1636,124809335308436),(1637,53332622811168),(1638,262463237744553761983627837444),(1639,1652857348336697348),(1640,1026913079789002789),(1641,8892402627796626940069),(1642,19948751844240868136501252),(1643,1319590975911280644),(1644,2028404386586195586886435954900998),(1645,262460819745340580137078677510),(1646,119860593524832),(1647,262470492037476332790507159556),(1648,140204712566808),(1649,1148540515157377048),(1650,995398883890053284),(1651,831924723608170158328480210953),(1652,60480052158502),(1653,495452587550883862),(1654,572013781216305199),(1655,454892702778335252),(1656,574473093752453557095543177385),(1657,1153051809486839968),(1658,572024230469533775),(1659,846777347407683748),(1660,119687567288493311217205314),(1661,631424986976139917556459077794),(1662,990907379897245829),(1663,391847256133115929),(1664,4501469469831491633191),(1665,2576128492272046993798198600974340),(1666,572025878663061566),(1667,1148550411634647206),(1668,55617340021349719261298740),(1669,283753167957860360),(1670,262460819671553603842240454660),(1671,1112492474403037348),(1672,262474119257666047147430658054),(1673,1112492474403037317),(1674,463904850171043881),(1675,436899746758729745),(1676,562982392705753108),(1677,463901001410486280),(1678,1085497267938148548),(1679,3800421122591875735577),(1680,129757741858980),(1681,125908847050773),(1682,2804215876716876439558),(1683,3800452665381587591193),(1684,463904850170945558),(1685,77380661434351020896854184),(1686,1071984270166507591),(1687,216195324652494865),(1688,860235361274994713),(1689,1652879341253935148),(1690,17613609726801645310645872814238875652),(1691,4685972946511357853718),(1692,311994743918519647700338982956),(1693,4827785482278566801817606686490711),(1694,4501446958981254275122),(1695,18777597050402363529304283675741339692),(1696,486445391383273513),(1697,4612194981816908029993),(1698,69827377856572),(1699,2150158270771006118244577152696359),(1700,1328598175166021636),(1701,1010193228196248572405989523504),(1702,21104030009139818081447655068085469228),(1703,4058747620857078947877),(1704,37480611392548597035008028),(1705,37480611392548597236351004),(1706,1432205708627492918),(1707,2292182188181463838263381710028846),(1708,144296838723706290810587421937615168020501),(1709,563003286044237904),(1710,4501505510174121058354),(1711,1062975421309026341),(1712,2150098843603716468584700197396484),(1713,810742502202318997),(1714,144296839210555928168030771995941166981159),(1715,74357424264358147300638888),(1716,17614096554156082120614521895129235460),(1717,68723436593188),(1718,572024229798355023),(1719,1010196855158174857030877593632),(1720,1153061704957362352),(1721,15089828501747556081668),(1722,69277554475032),(1723,68726724976693),(1724,74357498236005667501957255),(1725,9076626847213796294806),(1726,7181320242),(1727,1148550411634393254),(1728,118478493701241618152095750),(1729,62129655373895),(1730,123315119627687931564097602),(1731,21103644531929143198848045331077283846),(1732,9445818437715709132945),(1733,1139492073209495576),(1734,69825297096763),(1735,9408695262138332397718),(1736,1153061709319880887),(1737,14610330271413866733609),(1738,13429788191944442880044),(1739,1139543212245418148),(1740,4169450606048332800039),(1741,76473007717346079250292900),(1742,990861195576344628),(1743,441397847687389234),(1744,68726725247027),(1745,238715522013962260),(1746,495452588557590569),(1747,1153061709118423223),(1748,738658515052576820),(1749,8191165085937522098228),(1750,77380587593330983257538729),(1751,1112518865903722692),(1752,1085497268072390852),(1753,1012661248817965633038679588870),(1754,626467786025566774630070681732),(1755,98530332310453589293457414),(1756,1031448572636012581),(1757,16912310364),(1758,1992356458997481521156),(1759,101716972716056),(1760,906210194089666827543739220009),(1761,846777895753343025),(1762,981897982156111924),(1763,855785096552431751),(1764,69827377356839),(1765,981897982156128310),(1766,1135026966690889852),(1767,1035947774888738918),(1768,10804756496),(1769,631422266007385875429788557474),(1770,141304357847136),(1771,391858251249393671),(1772,77380661123575707633729696),(1773,6973693518111164391586),(1774,1085493419445690537),(1775,1085493417432424617),(1776,9408979020801096720553),(1777,981897982156013608),(1778,77378189259870930065440928),(1779,1153061708514443439),(1780,4612194985664661921840),(1781,5172623588276476207135381280620706),(1782,67623992074276),(1783,563000534983155748),(1784,563012082606833700),(1785,1153061707239112815),(1786,1040457421158785193),(1787,1148519072331612183),(1788,6494042131851214160008),(1789,144128933447737351),(1790,9408839369076446249000),(1791,1031427681043259561),(1792,140200014946327),(1793,90716957876322),(1794,8744801638765108428936),(1795,508963388110798895),(1796,10847144917140509089798),(1797,88859811269309687924940806),(1798,666600918196060184),(1799,8523251547150365376681),(1800,815232904736800822),(1801,100617461981308),(1802,815232904736456732),(1803,8449437547607555850376),(1804,8892159406476096503943),(1805,100615448461408),(1806,824241753930367000),(1807,572024230469156911),(1808,572019282331172911),(1809,100616656674966),(1810,722987208043732522256977526788),(1811,10884056434532395089986),(1812,77380144641767090962055328),(1813,58829375463477),(1814,628947897750361596845895303334),(1815,32947139568993738032529436),(1816,274855635860932423614562992156),(1817,74355911604322505353142434),(1818,9408965512751395758175),(1819,74357830281905344559308966),(1820,391843406298685460),(1821,77380144848943670346776751),(1822,572024780225306694),(1823,2150175607069896720337864199553028),(1824,572024230469533743),(1825,508967238280519717),(1826,56826302738953897734586516),(1827,572013783364001814),(1828,508963389318815791),(1829,172884213794315999365151217887529065201710),(1830,62129655373872),(1831,1416263392358769792344743484112211940961566724),(1832,594282856124284704547885072516),(1833,1085495068914720932),(1834,9113723000093628866729),(1835,1044962118283944007),(1836,2150158273491163044391430960373764),(1837,114910844297324),(1838,5172633493308612027649046307143830),(1839,129757741392005),(1840,1112516666678870180),(1841,463924642386616327),(1842,1035927981732978822),(1843,1135007721545826428),(1844,97314363261008),(1845,4649056922774018555943),(1846,311992928758700120052307689494),(1847,20937491084450417059085756914458632214),(1848,508960090381033489),(1849,9445818463007429730480),(1850,1044949475913162761),(1851,38085775481295445602770983),(1852,1044936280432255139),(1853,1153024871048405025),(1854,2150190460839210870385628521054212),(1855,7674777876553801015432),(1856,123615875086315979421130761),(1857,238708374114541573),(1858,596757225156310957997943963798),(1859,37480611392548597034950684),(1860,37480611401557445557133340),(1861,77378189259870930535284898),(1862,633901773564603426049717772450),(1863,77380661434327931152572578),(1864,574473699137772625689243287697),(1865,495452589698260999),(1866,1148540514217672758),(1867,97309530816520),(1868,633901772789619450735701172265),(1869,455617247499249268558897274962),(1870,1148557008569884834),(1871,77380661434359817391882268),(1872,9445881522749001294014),(1873,77380587354611612617293917),(1874,436871705521209361),(1875,436871705521192977),(1876,2292174759330715724226834555011078),(1877,9445872477612367167633),(1878,2150098844208105591414070947512326),(1879,5192928284428276727175450773946513),(1880,8560221604188903317640),(1881,9445881522748665946274),(1882,936844941103202449),(1883,633901773896662833775066349730),(1884,9445818460808339382448),(1885,1044961022799421573),(1886,631419546256495266526410383522),(1887,9335092933428417732770),(1888,9334912789443322912930),(1889,572019281996046430),(1890,77380587354603362118828128),(1891,77380144632758791256162464),(1892,633902076238798201873140531300),(1893,135252279746723),(1894,9445588753034866196649),(1895,3549684143876860696452596303560710),(1896,77380587593330981109899426),(1897,9335137999111840972962),(1898,42540427923886377474907663915743109282)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2741022,get4 s2741022 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2741022 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27ea1b4c3690441 0x169c612428d851a 0x99412c85de984b 0xec11985049daf) (w 0x395e0d08e569db3 0x17fc3138b9f0441 0x300e2998c029db7 0x26da76ec457014d)) (q (w 0x12dc5a24edf8b72 0x3b8e1b287789dc3 0x2d1426584cd1765 0x3b962658de2968b) (w 0xee32685ff0075 0x2212773c449156d 0x361c1614ee989d2 0x3bb6033810e9dd7))) (q (q (w 0x6e2777c55b1c41 0x16d45094d499a92 0x15fc2c08af30442 0x194432a86250c4e) (w 0x3a8476f4ef1900a 0x3bce2d98a129dbf 0xb0a69fc58f1a7d 0xdc20c4ef582de)) (q (w 0x106629f8e52806f 0x1f82729c40b1685 0xc146f047e1860a 0x2e7e3088b9e9bc3) (w 0x2d02612c5391849 0x183c67d4b418452 0x1be3cc806e99f7 0x235a355c7990d55)))) (q (q (q (w 0xe5c66248d78c62 0x38ce1828e32998b 0x379270bc3051c2d 0xc146ec4de58606) (w 0x1fbe33c87ee9bb3 0x3a7a4c6c3031319 0x2ea47224e9f8cee 0x34461cb8d109c8b)) (q (w 0x37aa6e9c3051ba5 0xe0c1bd4deb8bfa 0x24fe2a5893e86f7 0x39f26abc54b1aad) (w 0x19ec7464e7d872e 0x268629b89a09d1b 0x310a69fc54d1a7d 0x180c5ca4c43835e))) (q (q (w 0x382e0038e0a972b 0x3592747c6771d1d 0x10943f94d65872e 0x160028de48fe7) (w 0x1fba65fcb47197d 0x5a46f547ef8606 0x268618289a09bcb 0x3222002c3030009)) (q (w 0x189c7694deb8996 0x3452769c6510caa 0x28c41c84ef7868e 0x180c17e4a318c9e) (w 0x16346624ef98bee 0x8bc2e54efb8b26 0x3bfe0d38d109dfb 0x168a780c1210645))))) (q (q (q (q (w 0x5d41634f039a66 0x43c03183e49e0b 0xcf619e821c9e0f 0x3c263428cf909b5) (w 0x371276ec0931db9 0x117475a4f0b899a 0x3c364aa8e449d6b 0x250c1fa8e570cc9)) (q (w 0x181c17b4f0f897e 0x320c6014f118bf2 0xd1c3324c8389d2 0x14ac303858b05fa) (w 0x12041db80e70a5a 0x3c4e25f86111286 0x88278ac0fd0e99 0x290278bc95515aa))) (q (q (w 0x59c0b588050b4a 0x6c00883a29483 0x17fc3284f19802e 0x181c15a8ebc9e37) (w 0x3c760e1836718a6 0x2ce278fc42b1a21 0x332c26f8ac50846 0x23b60bb88ec9e43)) (q (w 0x42a791c2a7058d 0x3bc0854f2581d6 0x3ca666088fe9e4f 0x1c5c64c848b08fd) (w 0x3bc2404c998e26 0x3cb62ad88249e57 0x1e6a797c4631df5 0x12cc6f14f3181f6)))) (q (q (q (w 0x1cc0304f338962 0x3cd61ae8ea080c3 0x3cde3b587b11d55 0x3ce625b84bf0fb5) (w 0x1fa40a68eab0ef9 0x12dc4ff89da9e77 0x3cfe0a787b69e7b 0x12dc25f89ff0f59)) (q (w 0x1da40a8878c9e83 0x3aae3c88eab1e87 0x17927a2c37311b9 0x2a7414e8a6d0b52) (w 0xe3414489149e8f 0x22d27a5c3251e93 0x15e42004f4d9dc2 0x184429c8ed5184a))) (q (q (w 0x194431286551e36 0x2e5625f8b949dab 0x20147a3c5391e8d 0x111c4ff8f4d0f16) (w 0x136c27084b7097e 0x21bc7844f4d9d4e 0x12fc22589ff115e 0x138403580eb096e)) (q (w 0x1a94088810b09b6 0x11747a34f4d9e9a 0x3d3e3c58805116a 0x3d3c0c987fd1e89) (w 0x17b455e41939592 0xc941be82c50bca 0x29b255ec5391daa 0x5647a4837d13f6)))))) (q (q (q (q (q (w 0xd6c55e87fd0f0e 0x2e541a1865093f7 0x12fc1ad89fb0ef2 0x27ee0488a6c8ef3) (w 0x1f544198f470ee5 0x12fc26f84470ef2 0x42c03180e70326 0x2a4a0c9cea70222)) (q (w 0xb1c34681df155a 0x11fc2f9839908c2 0x1de626f8449198a 0x14d477889fb028d) (w 0x1e2c402889b02b2 0x23b43bc84b713fe 0x20da4fdc35b0a1a 0x27ec3ea8abd9e8a))) (q (q (w 0x11843468a9293f7 0x112466289430732 0x2e5625f8b7509be 0x1ac07380eb13f6) (w 0x3a9c35281110216 0x3d3424e850d0326 0xd0c7428a6c8327 0xb224fdc5391daa)) (q (w 0x1dc401181591e96 0x27ec40d844f172a 0x39c24e8f45103e 0x42c26d84df0086) (w 0x3cf41ad8f250222 0x14340c987d1100e 0x1edc7678a6c8327 0x1a943ba8a09064a)))) (q (q (q (w 0x1f6442283071d4e 0x64c41c88091042 0x1dac7a387c88327 0x29b40e48a2a9d0b) (w 0x1dac3e4829d071a 0x1a3a515c35b0f62 0x2a2c274862708d6 0xb2767c38d159a)) (q (w 0x115c767834306fa 0xdac778c0930966 0x3cdc25984b10ed6 0x1ec41ad8a2b0b7e) (w 0x180c25f8d3a9e6f 0x19443c5825f0392 0x3c6c7a4838d122a 0x90c0f7425f9e8a))) (q (q (w 0x29b43da87c50f72 0x1a943d8825f064a 0x54c0a58f3706b6 0x1edc0a787b3029e) (w 0xbe20c9c193029e 0x225a0f7c16902ce 0x3c2212fc833104a 0x22bc4378b7d0896)) (q (w 0x34ee26d84e1097e 0x21bc3428cf90ef1 0x137a3bccb95106e 0x12fc1f78f099432) (w 0x2df425084a70d1a 0x3d1e3e48867114e 0x22bc3e684a70ef1 0x3ac69d8f47172a))))) (q (q (q (q (w 0x1a94088810b00d6 0x19dc33d850d0c62 0x34ee6aa865e8ef3 0xb1c6c685ed1346) (w 0x326401186ff0592 0x137c0218449172a 0x44408584db1996 0x3cf440d881f1e4a)) (q (w 0x1de44058817100e 0x64c286867b0cee 0x19dc5ca884c8ef3 0x42c03580eb16d2) (w 0x1de440486a50222 0x1de60c9850d0c62 0x35561648d8d1d51 0x3aa675482a5058d))) (q (q (w 0x136445684611525 0x364c6c68858915b 0x135c6ca85d10b9a 0x1a14387874b115a) (w 0x2dd4341867f0d1a 0xf1c03045cd897e 0xa8417e4061839a 0x3cf62158cc49b2b)) (q (w 0x13fa7a3ccf91195 0x3d2e25f84851df6 0x3ce441b848108c6 0x5d40bb85cc9e9b) (w 0x3ac0828d5502de 0x3cba2e6c4bf0c62 0x120424284ff00d6 0x1ee425f85cd021a)))) (q (q (q (w 0x1f243e687b50f8a 0x19ec33b86a5029e 0x64e3bc81930a1a 0x64c2e6c14f0f65) (w 0x5dc3d041938ef2 0xd940e48d948ef3 0xc941a18a6d058a 0x7241104d558c22)) (q (w 0x1e8417e85811b2b 0x156c3318825068e 0x195430186130c4e 0x18443c887930ca2) (w 0x156c2e08bba9e5f 0xa9c18c8b949777 0x36d4163801f0be6 0x13a41d685351276))) (q (q (w 0x1ea45dd88250f42 0x3d143d68f2f0cf6 0x3d0426d84df093a 0x1e4428687931aaa) (w 0xd6c6c44f518f2a 0x52c3c681510ed2 0x1da41ad8ece9b13 0x3cbc24e84d9089e)) (q (w 0x36243d4814b1e82 0x32226c4c7911aaa 0x3cd4767c4b10966 0x36243d688dd1e5f) (w 0x36263c88d550c22 0x27740f184e90ef1 0x2f4c056876500c6 0xbf417b81a10706))))))) (q (q (q (q (q (q (w 0xd6c030813f11a6 0x111c22787690126 0x12c425984d91912 0x3d04308849d0c86) (w 0x18633d87a90296 0x1362321c2550d11 0x20941648bbb025a 0xc64355477982ee)) (q (w 0x7c2f982a70d57 0x14d449d8db5058e 0x13a43c98795075a 0x1843c687790f42) (w 0x19ec33b87a90f5a 0x39c6aa8f511b12 0x3d043c987950f22 0x2b3a030c1930f2e))) (q (q (w 0x1eb427f88bd1b1a 0x137c24e84231e8a 0x1e443cc84db1996 0x1de624084610f4a) (w 0x362417585350a59 0x234e27486111d56 0x13fc2c585350a4d 0x1de446986770f5a)) (q (w 0x5bc0bb87a109d2 0x232c1db82c7058a 0x18447a08061090a 0x64c3ca87930f2e) (w 0x64e0ba89a680c3 0x7be30881ef1dc5 0x232c24184291989 0x33723bcc5f3054e)))) (q (q (q (w 0xa7425884b31de2 0x1fa4492838d1e92 0x44c09848d386b6 0x24c053813f00fa) (w 0x12cc3df8cdd08ae 0x13da089c49d0962 0xb1c2af85f10752 0x42492c177104a)) (q (w 0xe0c23380a50126 0xe401a81ef02c2 0x140c49c896b0b02 0x13a41d685351b6a) (w 0x222c08989251106 0x35cc38588d30cf6 0x18c036806b0efa 0x355442988110222))) (q (q (w 0xd6c41487e901ce 0x13a429a8938806b 0x51c21b80ac8227 0x44c44141ef8126) (w 0x3aa421bc16d02ee 0x1df4469867b1116 0x355444388110a1a 0x1efa469c8290fd2)) (q (w 0xd408288d3029a 0x18440886a501ce 0x1de421b82c6806b 0x1a94286810d00d6) (w 0x5644f48110886f 0x20a421b80350296 0x174201ac0611022 0x20fa21bc22d044a))))) (q (q (q (q (w 0x1843cf8061006a 0x18657481fa806b 0xd94327823b03f1 0x31bc179860306f2) (w 0xde64c681c30606 0x1de614c8e8d0bcd 0x234e25884b306d5 0x162c29588c51351)) (q (w 0x17ac45e865f068e 0x249630884bf1e26 0x21940b6843d00c1 0xa8430388c5058e) (w 0x103466340618386 0x268c70f84f709ea 0xaf62f685f1057a 0x219402b8079073d))) (q (q (w 0x5a430382b700c2 0xa9415e40618c22 0x2a5215ec2c9058e 0x1b72432c4c308c2) (w 0x2152462c327065a 0x32da42ac2c902fa 0xd6c511493b81ce 0x39c6aa8378934f)) (q (w 0xde64c6814b0216 0x18c0308a250219 0x19ec33b837b03fe 0xc0c0e1861106f2) (w 0x3b2c1b98e8e80c3 0x20da1bcc6110606 0x70c0308829124a 0xc0c765853d06f2)))) (q (q (q (w 0x42a030c0350c22 0x12cc74a437b9e7e 0x2b243068f4515ea 0x9427b49a9909a) (w 0x289679f883e9447 0x17b44d186ff1a75 0xb241638c991b1a 0x136c66580230892)) (q (w 0x2a5625f8b9509be 0x2b524d4c7d91351 0x24a42d4822114da 0x21245b482990bca) (w 0x136c223849d152a 0x12fc512811109be 0xdec07580ef1352 0x1f64422853d107e))) (q (q (w 0x18c403088391042 0x46a030c0350a1a 0xa94162437b8d66 0x14c43038c52944b) (w 0x22f41db858b068e 0x1844240848509fe 0xc0c0e1879f1e82 0x70c49d83790f5a)) (q (w 0xd601a80610f2e 0x330c2c58d2d07f5 0x186078821f01e2 0x1b5210fc4631921) (w 0x324436584631afa 0xe14115830b036e 0x3184497824d0046 0xa8c47c8cff05ca)))))) (q (q (q (q (q (w 0xde607882db1072 0x243449dce5709fd 0x20a479c8a9592f6 0x14f4567c0f10a1a) (w 0x143401a81d706f2 0x37141b18ea095ab 0x18347a284b10966 0x1f5456a88370cee)) (q (w 0xd428681d706f2 0x23e45c8837895ab 0x20a2574c0f10546 0x2b3c29c88331e9a) (w 0x2ba407883850cae 0x27da567c50d18c2 0x2b3c41b867706e6 0x1f54036806b0ee6))) (q (q (w 0x42c0a58ae9100e 0x143456a830718c2 0x27de01a80f105b6 0x2434240834b043d) (w 0x3c416d8839191e 0x12fc0788a94843f 0x23c12080a4952b 0x16146444acf91b2)) (q (w 0x149c29483c31322 0x189c312865f0b16 0x195478d85f70c26 0x39fa2c2c53d0ca2) (w 0x111c3b4829700f6 0x1e34644814b02a2 0x12c425984db09b2 0x1e7c25f8585093a)))) (q (q (q (w 0x2b5608987a08b0b 0x5b42c2879315c2 0x1e54497832511f2 0x3b3a574c03513ee) (w 0x2da61b18f451d42 0x1e4457487ad0c1a 0x22f47874ae993ee 0x13c2424b91897e)) (q (w 0x34b607a82e518df 0x1b6434586cd1c15 0x14f45c8834b0dba 0x2f6c6968ae10f26) (w 0x12fc6c681130f42 0x8ac57486770f5a 0x1e7c47c816d125e 0x1e9416d88390a1a))) (q (q (w 0xd44fb87950546 0x27de06b87c0806b 0xe7242ec17710b9 0xecc20080170036) (w 0x70c49243b3876a 0x3312574c53b076b 0x13fc2158d3b808e 0x34406c8103090a)) (q (w 0x27ac01a4d55897e 0x36063418d809afb 0x269e0e18303134d 0x5dc3e04d898f6e) (w 0x117c027816103c6 0x12fc24084851e96 0x3bc0808b949b6b 0x3cda72bc0d101b2))))) (q (q (q (q (w 0x43c7528db50296 0x1ecc3e48d551cae 0x36406b80cd0a1a 0x35f46c487b701a2) (w 0x29b26c4c03501ae 0x14e476a89250392 0x54c5154e8d8f62 0x3a3424e84db0296)) (q (w 0x36242df84bf0f6e 0x28ae01a80d71afa 0x12740f285c509b1 0x121427f8db5009e) (w 0x1ecc72b8d551e96 0x14343db87c9134e 0x34406c80d7019a 0x117c2404d89897e))) (q (q (w 0x35f433d8d889b6b 0x3cf2515ca2b006a 0x43c24284ff00ce 0x36260778eec9afb) (w 0x13fc21584611671 0x12fc2428ea50902 0x3a364d388289caf 0x53c6be80ef1729)) (q (w 0x3a3440388291e72 0xd428680cf01aa 0x1ed451588331042 0x2ba44144e8d9456) (w 0x127407389fa9d1f 0x3540a784db1afa 0x201c33d87d5019e 0x1ed42868f391d1e)))) (q (q (q (w 0x28ac4108e8d1052 0x34b479e49fb806a 0x1efc25f897b09fe 0x36406b82a301e2) (w 0xd44fd850d01a2 0x2434637821e9457 0x14f454a421f81e2 0x53c6be4c6f9052)) (q (w 0x120423187b501aa 0x201c41480f11e72 0x14344fd8a2b18de 0x35c3e689fb806a) (w 0x1ec47a24a2b806a 0x34c43db4c6f81ae 0x16c42668c790ce6 0x31bc25884b306d6))) (q (q (w 0x31be306862301ae 0x120424184bd1a75 0x34ee1c28cd49a63 0x28aa6bec8391012) (w 0x2db2515c03518de 0x27ec55e4c6f8846 0x1f6a55eca2b0faa 0x12c42598dc5099a)) (q (w 0x27ec41b850d157a 0x118424047db9456 0x1e7a55ec4c31457 0x1e6406e4e8d8fb6) (w 0x37401382c281bb 0x3aa66de8f4a9d1f 0x2b560b6817715a9 0xc642f9815d0585)))))))) (q (q (q (q (q (q (q (w 0x269c3c98ea915aa 0x36c16d87a9097e 0x1eb4746878d01a6 0x5763ed80350f2a) (w 0x1e3214fc463053d 0x4ac4564ea98fb6 0x1a0c3468b950e1e 0x34b414f8ea901b6)) (q (w 0x14340ae87970546 0x1ea425f87a50f32 0xd43ca87ad1d1a 0x3ae4644415d8fb6) (w 0x3b5413684b10966 0x1e4433d8a6d03c2 0x1e543c98ad50a72 0x14e449281a10392))) (q (q (w 0xa1a574c7db15d2 0x5b42f2852b07a6 0x29b416189910b52 0x161419283430676) (w 0x19ec29c87910532 0xa2c75184da87a7 0xc941c583890296 0x1e4c1838ad50586)) (q (w 0x2e441a3867b07a6 0x2ba43cb82a30a72 0x1e4474684bf02ba 0x5763ed87950f5a) (w 0x25221e9c129126d 0x3d122c2c34b0346 0x18343c886771e5e 0x1e4433b8b689323)))) (q (q (q (w 0x2ba60ae87db0c1a 0x2bc2053c08f014d 0xc9442840f581ea 0x220c2ad885c95e3) (w 0x27b25b4cbe50c9a 0x23b44288b91819a 0x2e7636f8b9c972b 0x1954313857b1d8d)) (q (w 0x36c3454e8d8ca2 0x15cc6014ea381a6 0x3a8e75188c49807 0x3cd2754c2a3126d) (w 0x36c5ed4eab8c1e 0xb241538b429d73 0x2c8419282c31d8f 0x2d3c3c2855b081a))) (q (q (w 0x2c2a765c96d02ee 0x35c71c4ecf865a 0x3b7c09c89189dab 0x183c4c689ff0606) (w 0x15fc12f4ee386c6 0x206c25988cf0ab6 0x3b544248ee3168a 0x53c06b87fd0576)) (q (w 0x308a12fc7a90f92 0x24446f4eed81e2 0x2374482866e91bf 0x2efc6f18f330996) (w 0x2e32482c3631882 0x188c46e8a390962 0x183c74a4ef1977e 0xd8c53689351bce))))) (q (q (q (q (w 0x3c3e29c8a409d2b 0x320a789c6571d66 0xbd2641c5730a66 0x11fa797c5fb0c12) (w 0x262448c4f358bde 0x3b5442683031313 0x1f3446c80d7029e 0x3cde402834314da)) (q (w 0x3b544268ac91d99 0x1eb479b87cd029e 0x3bc7564ecd8532 0x3d2e06b810b01ae) (w 0x3a9c5648a650f15 0x3d360a780d71daa 0x32227a8c14f1c71 0x132c1b58f539dda))) (q (q (w 0x31045368e951bce 0x3b2c6e74e9586c6 0x3a5446e8ef10962 0xd8c6208bbf120a) (w 0x1fb41928b949eab 0x12c42338c6b11ba 0x2efc7aa87d10802 0x372a7aac3631882)) (q (w 0x1425888d31ea6 0x2efc3118e9511ba 0x1e42002c3631882 0x119c64d87d91dda) (w 0x5a40b587b10802 0x2efc6208f55000a 0x53c7a5400586c6 0xc9453687cd0486)))) (q (q (q (w 0x3a5643788af100a 0x151a5c8cb911075 0x51a2a3c45f0bde 0x2440f7813f0932) (w 0xf6e1ed85e4827f 0x126614c83050711 0x379a776c3471919 0x1f546e282210996)) (q (w 0x31041a083430676 0x2d6426e4f5386c6 0x36cc2c5870b0cde 0x5e42798557154e) (w 0xb6c41c81a9169e 0x34ac3b044dd89ca 0x5446f0890509ba 0x3714200801b0022))) (q (q (w 0x156c65a80171b9e 0x3bc424e84b111a6 0x3d4c46e8b21133e 0xd8c5df8f131882) (w 0x52c26e881a996b 0x161c5408cf3060a 0x239424e834109da 0x137630688a10ab6)) (q (w 0x6a467580f119c1 0x297411083391036 0x16dc45084dd112e 0x2124337860d0b16) (w 0x2ecc5a284cd1d42 0x239459084b10966 0x32d441987fd0682 0x3c475244dd86c6)))))) (q (q (q (q (q (w 0x207c3c587ad168b 0x20dc1a0849914ca 0xc140c382d09b67 0x18c46938d749de3) (w 0x207c0d48a5b131e 0xd7c59686031de2 0x36cc1a388d906aa 0xd7e41b8341100a)) (q (w 0x3b2223ac4750a11 0x20dc1a0880506be 0x23643018ef086bf 0xa6418284991d6e) (w 0x3a947a7498f8682 0x229440f87ad01e2 0x20dc402898f06be 0x3b440ce435f89ba))) (q (q (w 0x15141ed49f993f2 0x28a44fc43db88ee 0xbfc5b182af0152 0x24d24fcc341131e) (w 0x1dfa49ac34306ae 0x39423b4b2d889e 0x6c00880170742 0x36ce2bf83b30802)) (q (w 0x2f946d686250765 0x14b64af852c9b5b 0x20444418d411109 0x1a94756495f9052) (w 0x18045b44eb781ae 0xe9441d4b69972a 0x1954300855b08ee 0x3345b483250ca2)))) (q (q (q (w 0x35c3cf4b6991da 0x1e7a7a7c2c91d93 0x19fc0938025193e 0x2cac3a58865022a) (w 0x25b42b78785081a 0xcb4429888512be 0x204444181771e9e 0x3d475141159052)) (q (w 0x15be151858511f2 0x29b43e082431d6d 0x215c3f68893064a 0x15cc29f803a8e97) (w 0x11542f1403b8686 0x12c42598cdd0b5e 0x15cc1be8a6d0076 0x13b42df8ec50fd2))) (q (q (w 0x3d2c3cf403b8fd2 0x214c46c838f0296 0xc944148811110e 0x90c19d8ba70686) (w 0xdf63df87e914da 0x1e7c1ad8cff107d 0xdf47688389068e 0xee41487e90076)) (q (w 0xdf62848d6308ed 0xcec5368ba71c75 0x12dc693879e92bf 0x337441f85ab0cde) (w 0x3c4c2588d2b110a 0x20443f488e51602 0x28a40ce4b01977e 0xd041578b6305fe))))) (q (q (q (q (w 0x1df446c8a649657 0x27e2695c7e9029a 0xd047624e3b8fd2 0x3a8e27687e90b7e) (w 0x26d275bc4cd1bcd 0x27b45b849b58296 0x27b648586010682 0x1a425b8ca6d1da5)) (q (w 0xf7c1ee8265075e 0x996107847707b6 0x6ec16282a3107d 0x16bc46c809704d6) (w 0xc942bc80d719ba 0x119c328864d0f7e 0x83c14c82650c02 0x1e7c41487e916e2))) (q (q (w 0xc94695810a84cb 0x2dc410780f1125e 0x3cec4c443db8fd2 0xf6c41f830306ca) (w 0x20a43f48b71041e 0x1e7c13280cd0f7e 0x3102132c7e9131e 0x2c4408543db86c6)) (q (w 0x33721efc0f119fe 0x36b42d7c4b10966 0x139464882e48d23 0x11dc1d284f30be2) (w 0x33406a80cf070a 0x2626078810b021e 0x20fa588c6cd0eb1 0x1fa4771879f11a2)))) (q (q (q (w 0x39241548ccc91a3 0x5e41728ca90aae 0x3b160d484e5169e 0x1e7a769c4b71919) (w 0x5840668ead0d4a 0xc943df888710a6 0x1fa446e8a6d0486 0x233c2bf8cdd08ce)) (q (w 0x223c31885af1b3a 0x162c61f4f539022 0x1e7c0788ceb1eab 0x3a8430688850352) (w 0x3d4c755883f1022 0x3d4e44787e91d3a 0x3d1446e832511a1 0x1fa431885af1b3a))) (q (q (w 0x23467a9888f0f7e 0x36761a083051ca9 0x35063c98d410f41 0x2d0a72ac0f11d89) (w 0x3c40d4810b1952 0x6a44e04ec58f0a 0x72c1e485309eaf 0x39ec08743c98b6a)) (q (w 0xb6c0788cff060e 0x155c0698b428b6b 0x39ee27284f3125e 0x11da66fc46119bd) (w 0xd1c6f94db59b6a 0x37ce07883fb13e6 0x2d9a7acc4010741 0xa6449a8b678606))))))) (q (q (q (q (q (q (w 0x12dc24249358c1e 0x24da6f9c0f11be6 0x20a27adc3251d8e 0x3adc1b44b019602) (w 0xd1c17d43699882 0x156c7ad88f29883 0x1e144b68b4f081a 0x354c5cb4eb782ee)) (q (w 0x15bc6c6829f01ba 0x3d460e84bf0b0a 0x2ba44424d538546 0x1f3474a8f4c9eb7) (w 0x16fc1af4f4d8f5a 0xd7c4fc884c86bf 0x43a7aec805106e 0x53c3d14f5f829e))) (q (q (w 0x15ec0164f618f86 0x169c14e80930bc6 0x20222d3cc890ed2 0x3d8e3e8880713f2) (w 0xbfc79fcf3f1b7d 0x129c2704f6584b6 0x3da606a8d729ecf 0x24163e88905103d)) (q (w 0xfbc59c80690d19 0x4447928f271ed7 0x137c6658ac501ae 0x2d443d98f27897e) (w 0x5743c9881509ca 0x195c40b880b0b7e 0x1e4a7b6c905100e 0x3db67b685cd8b9a)))) (q (q (q (w 0xd2c06a85151921 0x42c48684ff009e 0x3c44bd814f191e 0x3d8c3d9829f0f26) (w 0x241425f8f6d0576 0x127474c4f639016 0x3a6666584db1686 0xa7c74c8ae91ec1)) (q (w 0x127b6c32515c2 0x3dc63118f6f985e 0x12dc7b8815d1149 0x254449b80f51eda) (w 0x3db60bb8b470546 0x2bc2789cf130009 0xc640598e991686 0x23b406685470902))) (q (q (w 0x5dc66584db093a 0x2b2458a838c95e3 0x52c3d68e9502a6 0x3a662df8f1315e2) (w 0x3adc61789ff1085 0x3a6425b8f4d0c46 0x13747ae4c2f9eda 0x30be7b185bf185e)) (q (w 0x3d7474cc2bb1969 0x16d2617cc2f0576 0x24dc1928d531aaa 0x18c4151895115c2) (w 0x5dc15d84bf16ea 0x193406689268b6b 0x2c8c660492791da 0x53c3b48b39053a))))) (q (q (q (q (w 0x254622385bf02a2 0x54c4af8a650ed5 0x1edc3c688d306b6 0x13642238bcf12a2) (w 0x156c2068927093a 0x13944b68b4f074a 0x30c432b815d1ec2 0x2bc40bb82bb16ea)) (q (w 0x4043c84927897e 0x23b406685470902 0x24c016495182ee 0x111c591c76f053a) (w 0x1ec426c840102a2 0x254424e84b10966 0x84400c800f002a 0x12fc578814b124e))) (q (q (w 0x3c472b45b58b6a 0x1e8a493c4bf16ea 0x32041e48173169e 0x2e0c33187651912) (w 0x38c562855b0af2 0x17dc309862501c2 0x3c5c3c686551e36 0xd0464e890b13da)) (q (w 0x127449387950f22 0x16fc66584df09b6 0x15e625f8b751862 0x1e540ae8d271059) (w 0x1e440a787b092a3 0x6a41a383f495e3 0x169c3b48f6114ca 0xfd60a5878d02a2)))) (q (q (q (w 0x53c0a98e851ec1 0x136422383f51a4e 0x3a3424e84b10966 0x52c4a8834115e2) (w 0x12fc32b85bf0af2 0x3a9a1facf630b6a 0x2ce41f785799ed2 0x1ed42728ac516a2)) (q (w 0x1e540ae8e57105a 0x2dd461886570b7e 0x169e25f84df1996 0x2e0c7538ac51671) (w 0x184c0668dbf0f6e 0x242c4f68a871656 0x12742d38341193a 0x16fc66584df09b6))) (q (q (w 0x169e25f8b751862 0x1e54485c14f0f69 0x169c0a58f6512a3 0x30bc1fa8f630b6a) (w 0x32d4759800487eb 0x1e822d3c7ed1136 0x332c42b85bf124e 0x3a9a2dac4bf09be)) (q (w 0x1d2c1c68ab313ee 0x16d442083590f42 0x136c24e8b710516 0x1e822dac4bf0fda) (w 0x16d43e08927829e 0x25ea2dac5a71026 0x3c425f8ea51e42 0x215c44987a113ef)))))) (q (q (q (q (q (w 0x27e44204c2f9026 0x1f043f685bf185e 0x16d441587c1124e 0x22121fac3f50b4e) (w 0x3acc58085a79d96 0x16d644188110fd2 0x16bc3df84210229 0xaec5b48ae9093a)) (q (w 0x220c40885bf0c62 0x4561fa85b5111e 0xa7422e81591cfd 0x1b44f6877d0b5e) (w 0x42c08780cd00c6 0xd1c2c58cc2924f 0x15ec22e8a650bc6 0x534695877d052a))) (q (q (w 0x38ec41f80f1124e 0x20a41a087bf0f3e 0x223c4418811022a 0x33f208ac3f50b6a) (w 0xeb41be43f5875e 0x18041a1834106fb 0x15cc5f288fb0bfe 0x23ee0a787928b6b)) (q (w 0x12fc2da849d09b6 0x241608a87b3120a 0x15cc4798c830009 0x32d441b49279e9a) (w 0x6541104927924e 0x2b447688b63066a 0x20141af8341109a 0xcd649382bb1d32)))) (q (q (q (w 0x3d414f83491dd5 0x2de46c3435f8546 0xa7c1af82c301ea 0x1d921afcb750546) (w 0x5c008801b029e 0x12c44af892791a6 0x544591495f8966 0x3c00a87b10802)) (q (w 0x12c41a1895f0032 0x1dba4afc14b0966 0x3c00a87b102a2 0x178c14e8ed10032) (w 0x28e4309865f0b16 0x178e25f857312be 0x8f6055823d0059 0x136c26c84470bc5))) (q (q (w 0xcd425f85b5093a 0xea19ac115120a 0xee19a81151d46 0x137c5ac84a112c9) (w 0x5fc6fe84b709b6 0x2d3c73d8b5109e6 0x3d143d9881509ca 0x1f4440b881f100e)) (q (w 0xc94318880b1026 0x8fc2c384030ab6 0xcd63a587a0822b 0x156c2dac32510ba) (w 0x20847628d748bc7 0x3d1441686311b22 0x172a3a5c8370faa 0x13cc3a5858b1152))))) (q (q (q (q (w 0x20dc7a2882d09ca 0x178c419882b0faa 0x161c201855b022a 0x2a2c5e04115847e) (w 0x1ecc0a887710e97 0x52c3e8833b14da 0x5443a58772920b 0x1f5419d8a6d0f6a)) (q (w 0x52c48285e30e97 0x161c20e8415022a 0x5640554115847e 0x1dc42f1ca8b0122) (w 0x206c4c0833b14da 0x1dca4afc4bf0fa2 0x260419d8a6d0bc6 0x257c2da88330faa))) (q (q (w 0x161c20e84150ab6 0x45608a84bf047e 0x52c48285b50e95 0x161c20a841d022a) (w 0x20da08ac55b047e 0x107644d881f172a 0x206c4fe815d1029 0x178e0ae88708b6b)) (q (w 0x178c1928b950669 0x107425f865f0b6a 0x233c32686010c26 0x2db208ac325022a) (w 0x3c44d8810b01aa 0xec1a08114866b 0xd842db8c3e822b 0x2a2c04a802c883b)))) (q (q (q (w 0x54422387710b6b 0x276c26d84d90296 0xcec1a18a6d083a 0x12743e88f330f66) (w 0xdcc6e7441d8966 0x10046e28af31d96 0x16dc3374401971a 0x1d2e1a18a6d06ae)) (q (w 0x1fb43ea8ea90fb1 0x24161928eab0e96 0x17c41528243197d 0x22d40bb893714da) (w 0x226c402886f106e 0x12e41928401120a 0x257e25b84bf097a 0x1aaa482c4cd1209))) (q (q (w 0xa8c15388cb01b6 0x5dc49b82c90be6 0x226c41b8e950f9a 0x10061928401120a) (w 0x24dc42e85ed12dd 0x24165c68bb31b8a 0x232c08080290d55 0x24dc16485f3054e)) (q (w 0x1aae1af885102ee 0xd0c19d85b514d9 0x113c3b987d50b6b 0x2cb24b2c4471066) (w 0x1aac3f688970b6a 0x1004618890512ca 0x136c26c814b088e 0x10741a0832512be))))))))) (q (q (q (q (q (q (q (q (w 0x45424e84b10966 0x52c57b41158076 0x1dc40ac8ad68803 0x10042708447089e) (w 0x3ccc2c382350482 0x23cc46e841b093a 0x262440445b59036 0x2a1c3d982ff029e)) (q (w 0x95440a879302ba 0x184c331865f13fa 0x1954328855b0c02 0x207c40d88131016) (w 0x2b2355c5b513b6 0x173426d490586ee 0x16d44ed86ab093a 0x1aae5c888ec8b6b))) (q (q (w 0xbfc4268f511ae9 0x27b454387cd019a 0x156c30086ab106e 0x237432a86511136) (w 0xd8c67948ed8c62 0x257e0a588f30b0e 0x25963e6814f0f59 0x2d624afc4db12be)) (q (w 0x2cd42028cf90e12 0x5dc412883b168e 0x2626183838892df 0x27fc2c3823506c6) (w 0x24124fcc4b711e6 0x5640f38acd00c6 0x1e2c2e38a090126 0x20dc0bb844f12de)))) (q (q (q (w 0x226c40288b515e6 0x2416563844713f2 0x188c4ff83071461 0xf4c57049f98296) (w 0x1e2c5668ac90546 0x20143e6883702a2 0x13840a589f91136 0x12744af84b7120a)) (q (w 0x16d447684b30962 0x1f34757876a87a7 0x2bc46ba814f02a6 0x127431884db0296) (w 0x17f467249058576 0x23cc2c3823b15ea 0x241425b83630966 0x257e2da88ed07a6))) (q (q (w 0x26c47a880d50d09 0xd1c5648cf9157e 0x13840ac8acd0896 0x35d4738814f0f16) (w 0x201443788b50f9a 0xaec24e895f115e 0x23b41e98631120a 0x25bc27043d38b6a)) (q (w 0x2174412812909b6 0x27f40ae889091db 0x184c25f8657112e 0x1aac2f149058ca2) (w 0x19542ad8657120a 0x184c25f865f0c02 0x26043b445e38ca2 0x3c43ba49058f52))))) (q (q (q (q (w 0x12fc482810b1d4e 0x1ec47a8879092bf 0x5641c68f491562 0x1944313895f0136) (w 0x8ec5ec409b85fe 0x5124b7cb7308ee 0x161c12e83f1099e 0x2bc4679838d0442)) (q (w 0x38404d81230296 0x198c1a3896f019a 0x189c31285e3150e 0x195432886010c26) (w 0xf4c25f86570b6a 0x161a12ec03b022a 0x2fec41944cf99e6 0x13d42798177080a))) (q (q (w 0x112c5fd45e3917a 0x161c11185e3112e 0x184c2f4864f0ab6 0x30c4331891f117a) (w 0x1ea22f1c4bf16ea 0x16344d8c7c9029e 0x197c4fccae91ec2 0xd1c267864f0c26)) (q (w 0x136c26c814b0bc6 0x54c3b545e3897e 0x249a518cf43029e 0x193c12080ab0126) (w 0xddc46c86630c26 0x2bc45188acd068e 0x13640a5844704b6 0x12c425985e309b6)))) (q (q (q (w 0x12fc2da825d093a 0x45601d811507a6 0x13d4279817916b1 0x1c443fc89430bde) (w 0x2b142e2871b0e12 0x2ef425f84df1996 0x9766a087a284b7 0x20242fd89d9125d)) (q (w 0x11da1bbcd91136e 0x9f42338225127a 0x162c2db85cb1bc6 0x2a4c1d686eb06ee) (w 0x136c26f84a1089e 0x1f4474e88171016 0x233c2bf855b0486 0x34c7218cd886ef))) (q (q (w 0x24bc2ab858b0586 0x12dc6fe866f0546 0x1074467855b06ee 0xdcc3d98807102a) (w 0x207c53683411d3a 0x18c440587d11036 0x20ca1bbc32509da 0x22d41a0837304be)) (q (w 0x1a321e9c03b0ffa 0xa8c49780f501b6 0x3d2c3cb45b5853e 0x1f6453682430bc7) (w 0x364441c8a930b6a 0xc942e58aad0b16 0x1284467855b09be 0x117c0b046eb89b6)))))) (q (q (q (q (q (w 0x16d40668a931c56 0x178a2dacc1d125e 0x132c6d945e3908a 0xc942f18da71d56) (w 0x16d413888cf0c46 0x312c26f83250dd6 0x35d22f1c4db0942 0x2dec6c88821066a)) (q (w 0x56411e46eb8c62 0x2a2c3758269124f 0x1f543b9833b06e6 0x332c26d84a10bc6) (w 0x137c2278449088e 0x178e467857f1896 0x24bc0788b9701b9 0x1edc2408dd7053e))) (q (q (w 0x162c4de8d9108c2 0xc9431885cb155a 0x1ffc06e46eb9896 0xb0c07a817503b2) (w 0x1bac14f82a3125e 0x3aac3db87b5064a 0x1f144de848706d6 0x332c26d86310bc6)) (q (w 0x156c62584df0892 0x178e1a088cf0afe 0xd0441b8e950f59 0x2aa22f1c5e30dd7) (w 0x2b7a49ec5c90b16 0x1adc54980850416 0x19fc005868d0d36 0x3d406d80d302de)))) (q (q (q (w 0x112c151892f0586 0x2a2c493400b889e 0xcec3378269010b 0x2b244d487d90eea) (w 0x111c268844f0016 0x20e425c8325127a 0x1a6e25b86231b4e 0x162c50a847d19d5)) (q (w 0x36ac74e81a90cde 0x18c434d87d51e72 0x156c2bf8341096e 0x37234dc6eb119e) (w 0x3d468f81a91952 0x18343e140dd8546 0x2c9c06e46eb9d3e 0x1ed206ec1a9125e))) (q (q (w 0x3743db49278682 0xc943118da70dd6 0x12dc34d87cd124e 0x4541bb83d30bc6) (w 0x37437545e38076 0xc9460e800b01bb 0x2e26d84b909c2 0x27fc3ec874b1b95)) (q (w 0x1f543a58dc48d37 0x1a6c00586eb8682 0x212005c4db096e 0x2bcc3c5833b0126) (w 0x111c227800b100a 0x127425884b309c2 0xec1bb83d30bc6 0x2162e6800b822a))))) (q (q (q (q (w 0x187c68a85590db9 0x118424988ad0bd2 0x4ac26c85b507da 0x1a2c0b7892f024a) (w 0xa7c341870f0d1a 0x3d41618175183a 0x3bdc33741258546 0x17442c5824b0b46)) (q (w 0x12f426a875d0b92 0x34c092868b096e 0x5d407a892f183a 0xc9406e82a30586) (w 0x37aa06ec8cf0ab6 0x53c3cb8da71d56 0x132c1b541258c46 0x4943db8da71d56))) (q (q (w 0x233c2bf80dd0c46 0x4960a78d7481bb 0x259431880dd124e 0x6c1d18d9a81bb) (w 0x12c400b80110766 0x5ac69043778966 0xddc32584cd0e96 0xa8c161816d06ef)) (q (w 0x440cd43ed864a 0x12c434d8377099a 0x4541f683430966 0x3c2c37543778576) (w 0x12cc25883770682 0x2c08a80dd12ca 0xe32005c08507a6 0x19bc0ac858b1816)))) (q (q (q (w 0x136c22784b70ee2 0x3d542e5408589c2 0x21420080dd84da 0x23742ad849d1e66) (w 0x206c40f8e9d11e6 0x3b543d440858fa2 0x26221bbc7c91092 0x19bc2c585cb04da)) (q (w 0x12dc15d83d386c6 0x12dc6d3837709b6 0x2fd21bbc62309b6 0x30b415188a101ce) (w 0x3a84424860d099a 0x1ff45d98e9d1d56 0x53c67143ed8296 0x10046d383d28803))) (q (q (w 0x12c4479857f0ab6 0xe32200c6230ca2 0x234c3d88e9d01ba 0x1944479855b0802) (w 0xfb406ec14b0c46 0xec04282bb06ee 0x23cc2bf85810ab6 0x1944258849d022a)) (q (w 0xdde26e800b0c46 0x1dd40d480f119d5 0x9b41c6815914ce 0x18342c585cb19c2) (w 0xd8c1e98a850cde 0x138425b844f1b4e 0x1274479855b09b6 0x2141bb86230ca2))))))) (q (q (q (q (q (q (w 0xf4e01d81150016 0x53c33784cd11a5 0x9b42e58ce10b16 0x156c06e8363071a) (w 0xddc311865111e6 0xf4c0a581150016 0x29145f8878a81bb 0x5647a44377916a)) (q (w 0x160446c837707a7 0xdde40286550ab6 0x118c28e81ab0d09 0x120c452801f0bde) (w 0xedc1e183c5073e 0x156c2e5858b088a 0x39c06286270c9e 0x51c0a2826d1516))) (q (q (w 0x21bc40288d9165e 0x3163c5809302b2 0x2ac2ff82390a11 0x3142c082930c9e) (w 0x1e2c1d681590126 0x112c22784b719f2 0x138426d8af3088e 0xddc24e84b10966)) (q (w 0x21445a886f115e 0x18c409287cc810b 0x3744b28084818b 0x2e08a803b0016) (w 0x2f4c2bf819b14f5 0xa240488159047a 0x111c3b883ad010b 0x29b425f84df1302)))) (q (q (q (w 0xd0420e83430fa2 0x37640d87b311f6 0x29b41218f4b0f51 0xc945ba87fd0f92) (w 0xd32092c4bf1862 0x8e649189fd062a 0xfbc380815d0f46 0x2dd432b8ac51e96)) (q (w 0x28646658c3106be 0xdde12184bf09be 0x186c0ae89fd0f85 0x18c41bb89bd07db) (w 0xc945ba83410cae 0x286466584db1862 0x27f21bbc4bf09be 0x100649183d915f2))) (q (q (w 0x2b143f8841d87de 0x29b40b287b10226 0x332c50c812506ee 0x30c45ba835f09be) (w 0x1dca092c325097e 0x260424e8447010a 0x29b41d684db09be 0x12fc09288330faa)) (q (w 0x2161a0834301ba 0xb0c08081751b79 0x17b42f48b17058a 0x5747b0865f09fe) (w 0xc9425f865713f2 0x12fc618835f0682 0x53c3ca4125864a 0xd0406e8125124e))))) (q (q (q (q (w 0xec08a800b010a 0x27f42f58e9a810b 0x33401a881481bb 0x1804309816113fa) (w 0xaec26d849d0ca2 0x846be4035897e 0x43c7a8829f1302 0x206c07882db097e)) (q (w 0x28244c08770824b 0x1e4c092880905fe 0x206c01a88070f66 0x1f2201ac4bf0fa2) (w 0xd7e26f8a191e4e 0x1ea44538867097e 0x2cec0668ea686ef 0x332c5628b551432))) (q (q (w 0x12fc4fb884909be 0x20cc3e488a710ce 0x21401a87a906ee 0xdde01d81150016) (w 0xf4e3c087f107a5 0x2a2c48a820712bd 0x33404d83891752 0xd1c1e98ae912de)) (q (w 0x184c31389fd0cc6 0x195432886010c06 0xddc26d8981093a 0x12fc08a803b006a) (w 0x314a01ac0850016 0x3d243c0409b839a 0x1e8c3f8834702a6 0x194430989fd0cc6)))) (q (q (q (w 0x1c0411c43778296 0x330412681a91526 0x3d844fc83d91246 0x5741bb849d09b2) (w 0x12fc5ba8c310cae 0xe7c1e4801687a7 0x384071858b0a62 0x3c5c4b7865f0d0e)) (q (w 0x17dc30086130c4a 0x3c6c1bb85810afe 0x52c25f86550ca2 0x26c42e683d315e2) (w 0x45400580850076 0x6a41ec4377806a 0xb40318e9689bb 0xf0c0b6819507ca))) (q (q (w 0xeb404981130a6a 0x14d454a402d9912 0x12fc26e8f61005a 0xbfc79f802d8296) (w 0x28c426c8a09088e 0xddc24e84b10966 0x26c42e683d315e2 0x2c25f81150076)) (q (w 0x1f52005c035010a 0x6a467540359752 0x1bf208ac58b010b 0x169c4144377841a) (w 0x20443f4834106e6 0x223c7a9800b1106 0x5dc7a743d38016 0x17fc300837c8b4f)))))) (q (q (q (q (q (w 0xdf652b855b0c9a 0x51416280c91a45 0xf6428c84b70be2 0x2440ac8f4f03b2) (w 0xdf413d877d11b2 0xcec57488850b1a 0xd0441485a71106 0xd0c3f48a6d0f7e)) (q (w 0xec445832507a6 0x1a32064c00b1022 0x78406980db0356 0xfbc55b816f1b46) (w 0x295c66085cf0812 0x115c11e45b58b1a 0x9ec3be809502b2 0x2ba444285b504da))) (q (q (w 0x32425985af0842 0x29b43df88290b4e 0x221c42986310682 0x2c44588110fd2) (w 0x2561e983250076 0x156c4418ec91049 0x1efc47988111ea6 0x3260058095111e)) (q (w 0x253c4a583471da5 0x3954442860d0b62 0x18c46d4879f01e2 0x8ec311888710a6) (w 0x204444185870446 0x106c2ad803b1116 0x188c32885af11e6 0x3247a9800b012a)))) (q (q (q (w 0x2b3a064c00b111e 0x52c3be8acd1516 0x3184085806300da 0x1e7c3b3883f01e2) (w 0x33407080e305fe 0x1aac41489ed150e 0x19442ad86010c4e 0x25440887e90caa)) (q (w 0xf4e01d800b1106 0xa9c0148a831eb5 0x21441648561054a 0x221c429885d126e) (w 0x169e0bb89570576 0x13940d28cc1197d 0x169c1938f5b0b1a 0xaec210885312ae))) (q (q (w 0xa9479441a582ee 0x217449b855f0b86 0xaf22d3c27704e2 0x1be43cf80d7069a) (w 0x169c2b783270daa 0x5dc0d2827104ee 0x696210888710a6 0x52c0ac89e9021d)) (q (w 0x23242f98e4e857b 0xd1c55f82e305ce 0x36a407882bd099e 0x204442985870476) (w 0x17dc1e18530899f 0x34dc3ff456f8bfe 0x162c2b781a10b4f 0x1584640456f81e2))))) (q (q (q (q (w 0x33042e586610abe 0x214c54788850ade 0x220c4458811110e 0x20fa2b7c6130842) (w 0x133c32745b18d4e 0x20443188b8f0ade 0x298a267c4211106 0x330c25b83b70b16)) (q (w 0x1df41a38c8d07f6 0x133c136827b071a 0x1e7c2d880f1057a 0x12cc2d781a51052) (w 0x222c408888307a6 0x2c06480950076 0xd1c4bb877c834b 0xdf4330826d04f6))) (q (q (w 0x184c57488850b1a 0x204432a86510b02 0x25401d800b1116 0xd6c4bb437d8192) (w 0x1df43cf8d1f107e 0x22142da826d04f6 0xdf42d7842115d2 0x221c42986310576)) (q (w 0xec005888b1022 0xdf627680c9012a 0x1d9c1e48a571109 0x3840718f1719ba) (w 0x16042bf85f70c4a 0x194478d8b850ab6 0x2121e4c7e90caa 0x14d429543d38b1a)))) (q (q (q (w 0x243424281a1076e 0x14d403044cf81e2 0x172c2c584cf0cba 0x3c41e988850ab6) (w 0xe34144877c899f 0x79c46c822100da 0x189c23a816d032a 0x13a4267864f0c06)) (q (w 0x3c415e83d3110a 0xf261e4879f0fd2 0x7841b28bdf0215 0x5b40ca80cd1e76) (w 0x20fc6d48e1105fe 0x1e7c3f486310792 0x11d432a43c99052 0xb8c2c081950542))) (q (q (w 0x13a41c6834711b2 0x3c41e98885057a 0x3a2a23ac79f0fd2 0x20fc6d482ff032a) (w 0x20a41e4826d08ea 0x1fa431881a506fa 0x25401d888b1022 0x2c3df800b0192)) (q (w 0x3a6c23d84fe8017 0x2f6a01dc58d15da 0x27f40228cd50bda 0x444792858d140a) (w 0x53c06b88151302 0x201c405879313f6 0x276c40f88130576 0x2c33d881b0cee)))))))) (q (q (q (q (q (w 0x2cac1498afa812b 0x1dc440481590193 0x206c0a78981024a 0x25440387930682) (w 0x19ec33b89db103e 0x1b3c37e40958016 0x93407882390366 0x281449184ff0776)) (q (w 0x1eca0d2c58d15da 0x112c7b34095812a 0xf267418b6486fb 0x2dac23ac73b095d) (w 0x395c2bc8b388adf 0x332c26f8a1907de 0x15e625f814f158a 0xb222bfc67b0015))) (q (q (w 0x21422c0c12d0256 0x16c60bb89371d8e 0x232c07b849304c1 0x2b842f685f3054e) (w 0x16c4094812719de 0x171c4ab81e7008a 0x160426c88ed0896 0x3de3cc8177168e)) (q (w 0x1f32130c2131825 0x16d625f85818cee 0x15e65be85790f51 0x942508d731525) (w 0x136c26f810b0222 0x22940a780d712da 0x5dc5a38c4b0f5a 0x16c41858d648b9b)))) (q (q (q (w 0x1e141ec89230ac2 0x332c5628bbd15da 0x5dc5a380f70f46 0x178e0358d7281ef) (w 0x2b1408581111526 0x3dc0a780d709be 0x5745a385790b9a 0x312c31882bb02ee)) (q (w 0x15e6453857881ef 0x2b2459582ff04c1 0x113c19a878b109a 0x136c26f84a10892) (w 0x20dc0a783411996 0x18c46ba88af100a 0x9dc47f42619896 0x197c2e5861d04e2))) (q (q (w 0x127450c8bbb04b6 0x332c26d84df158a 0x20c212dcb751896 0x34b22e6cc4b053e) (w 0x312c34685cd1196 0xd2465f45cd853e 0x34444a185ef117a 0x2a3c2e6800102f2)) (q (w 0x187e5ba8c4b07de 0x187a064c3410191 0x297a326c5950b26 0x187c22484d9093a) (w 0x187e32686650696 0x193622584a709b1 0x3bec2e2817903c1 0x120416f84d9009a))))) (q (q (q (q (w 0x247c66084a11286 0x1e5c14f861f08c2 0x96c0a58f430192 0x195632687950682) (w 0x574410803b1059 0x28641bf8341066a 0x136c26f8ac504b6 0x9845ba8655029e)) (q (w 0x15e4326867701ee 0x2db207bc6311896 0x35cc085810f00ce 0x9860358aa284b7) (w 0x1ac4dd465584b6 0x324415825b0d0f 0x1dfc55983351082 0x2b144c08a191526))) (q (q (w 0x53c44d84db09be 0x3dc44987a10cee 0x18c462585790c9a 0x33c033868c81ef) (w 0x9846b9810b021e 0x22bc0a7837d07de 0x2df433b886f0f5a 0x12f425c825b8c62)) (q (w 0x3de07b8335897e 0x1a6e2c783b911b5 0x15fc04a80f70f99 0x1f22353c00b0cee) (w 0x15fc005809501ee 0x13942ac82388d57 0x27e43e186651732 0x1eda367c15d0f6a)))) (q (q (q (w 0xd0430f876b0192 0x39c437e814b0d9e 0x18c423a86ed09b6 0x1e345ba86771896) (w 0x15fc07b86a70d56 0x1ce2064c00b012a 0x9c413b861d0d12 0x13642e7865f095e)) (q (w 0x18c406484490b26 0x2dd4005809501ee 0x326355857f0d4e 0xfb43e188f50f6d) (w 0x27f41a380e701e2 0x118430d891f0902 0x1a9c355878d0cee 0x2c04a857f01ee))) (w 0x7db 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,633902378470253128615815995445),(4,828761849185247365),(5,140754468274263),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,80273342496796),(22,20920173248674016118301162777739520689802173554721),(25,8412530502476195242009),(26,103366442377268),(27,13221855373),(29,455617247499249268559367094359),(43,9076843046387410083975),(48,70126220505415531538866201),(55,885524789128048197636),(66,495452587550908438),(74,9335079414377560596520),(76,982950687764386498554651525143),(77,8523251547150365376647),(83,7674566190327542120583),(84,1153024870982262960),(91,563017030409265229),(95,999887088206897294),(96,8275532637455916043283586448203842),(98,9372085469425919492129),(100,5132014181160397853682170185048140),(101,7748447747163028619411),(110,55617339782623201728381015),(122,391843407506776071),(123,5213205738342319350206974126268445),(127,549493036447842323),(137,15504023716),(138,1076416939481702422),(143,9224227824150620029075),(146,39880247632826979307338868325838200857),(154,88859848212345678522023959),(159,628930970427447006386103394440),(160,563017031214735452),(164,8191210135129613820046),(173,184665178586120209),(174,1144053409076641879),(175,262470492332655769768214151186),(176,125908847050900),(177,9335097462319832539309),(192,10773132750418941878276),(193,10773348923201055662084),(194,88255274414892394825711620),(201,727939572700690847966047551493),(205,810742502202318980),(206,1026915284316102788),(207,1026919682631049348),(210,314470925933374897527980359705),(217,10846928735012546469894),(218,10847144912193109426215),(219,10847144907794660253702),(220,10847144912193109417990),(231,819750800968704134),(232,1035923583082487942),(233,1035927981128999046),(234,1035927981531652230),(247,62568921720526574835605640),(248,4685914399718014181426),(259,1040432681274720431),(262,1806001728584532012),(266,1062975419496824969),(269,91816603738182),(270,8412562077158187901096),(271,314467601055266492132563820548),(272,102266259734690),(283,9408979020804116955332),(284,96114288641321130665623598),(286,62871669742819887916654734),(295,30239925592079),(301,5213205703883100092956461647601693),(302,8486529186987659141144),(303,5192928284428276736140864224157749),(304,184665178854596613),(306,633901773564562911244317360215),(308,131957436235919),(311,9408947493957323702462),(323,72844643581776435227148424),(326,8892267488468502978696),(333,77380144857964063808102545),(335,51682885427219),(342,262462330902642123870004674578),(350,725132319316451350),(351,3726683693039764267029),(375,70124486754715918436475046),(376,130298906689572),(377,855785096552431766),(381,1153061705090981983),(396,391858250309730311),(398,571996610207115187458072174742),(399,1108009767241474203),(400,563017031214342189),(410,77682818399642618004054045),(412,125906632220841),(414,9335079424828760301736),(427,140200551743650),(431,326692176010426358681557064562020096147481),(434,105015642783906),(435,1148522920622260386),(436,9445881516149313994914),(437,119860593524764),(438,9445881510650212442287),(441,1148557008704086178),(443,1436706559140151340),(444,30830818381368988665061396),(445,1769964135472398363),(446,508960089374457885),(450,391843405828792327),(457,80273342496835),(462,887298196832829572),(463,896305396087570564),(464,950348591616016516),(465,124804368744580),(468,178125984538628),(472,127008962322565),(473,125908712800453),(474,70126220757662195010773079),(478,1468229559387799623),(479,1468220762757849094),(480,1468229558850871302),(484,831929559680396996473264480261),(485,126457663250566),(487,67627347927078),(489,4685981958108659130390),(490,3210048751038498021398),(492,572019281996005414),(493,140754603090127),(495,633882126121282345673032933396),(496,563003284902903825),(502,76472970562580976876871767),(503,15053020595190753755202),(505,923326993851793540),(506,120960373399685),(507,932334193106534532),(508,16913244367),(509,391851654649405465),(510,986377388634980484),(511,9076653869361651949734),(512,15090008671576409227318),(515,563017031214809165),(523,1044961022799618212),(524,132506520756388),(526,21103786607845173757854790811122155574),(536,38387453479846891496267846),(537,563012082741321796),(538,633898146676441616215547707565),(539,62127776047141),(562,1751949738842415122),(570,307041169708493860410606764060),(584,9408924967160140701858),(588,9445818437715709305001),(611,311992929976338370547801489474),(612,311992929939422362203222278210),(615,39383024361398294642359776739519176729),(622,4685981958111276490793),(627,213861857525859),(629,15436906723),(637,828762948898201733),(639,572017632124526614),(640,75319298277412),(653,91811972677640),(656,67),(657,436900846270357521),(661,1071984270166769830),(662,609136625549358428167443202070),(663,8523422683936004055175),(675,990873288660639780),(676,1010191112170186332089059213378),(681,2150158270771006118243477641109550),(682,119989097627488584571437060),(683,56630687752199),(684,56631426015279),(694,13429734148748914294828),(695,2515281264669944078221686258040860),(696,13429788191944442740780),(700,5213173516838169197109407555854365),(703,139104395526231),(704,141304223744028),(705,8449626711987856973988),(706,571987392802971689),(707,1080994217999302828),(708,1135039063399170220),(719,13503521126143398363182),(720,13503584177088541343790),(721,13503584176538181550126),(723,38387490341792246518718486),(727,139103053660256),(728,3726584609449915523078),(730,9482765917925124268060),(732,1080995317645164718),(733,1144046262788145326),(734,1144045712428351662),(742,1842023930479960068),(753,123615875086324775648419849),(784,14499708363666732302394),(791,1144052860663341242),(793,4612240016713468903485),(801,14352066847183013888044),(806,508960090515677213),(810,37361018394768692420777666378679908364188991594521),(823,1153061708313116862),(824,125355601207437),(831,1751936540138848260),(832,436900847075696665),(833,1769950938648330244),(834,1787965337157812228),(835,238713322386694149),(836,1751958533056086060),(837,1823994134176776196),(838,1842008532686258180),(839,9224412492627606724791),(840,77380587593330982317793376),(842,3252489),(843,3318025),(844,3350793),(845,508963389520404559),(846,3219725),(848,3186959),(850,391835709247488007),(851,9335079414379506835543),(852,3350805),(853,9335079414378567311447),(854,3252503),(855,9408947495606255190178),(856,3350807),(857,3219739),(860,3318043),(861,3350811),(864,3219749),(865,3252517),(867,3350821),(868,3186983),(870,3252519),(873,3350823),(874,1769972931565568044),(875,14352044320389790793794),(876,1783483730447679532),(877,14499618272979467206722),(878,1819512527466643500),(879,1842030525603495980),(883,3285297),(886,14794766178158820032578),(888,1148550411634221218),(891,3350845),(896,3350847),(897,262474118076930293647676858374),(899,29017208394613598147706884),(900,3252549),(902,3187015),(904,3252551),(905,3318087),(907,14942340130748496445506),(908,1824007332880343058),(909,14610298737421724516418),(910,1787978535861379090),(911,1801489334743490578),(912,27204004155144888637243396),(916,3285329),(917,3318097),(918,119860593524822),(919,224307217989731),(920,216060880781411),(921,3187055),(922,3219821),(923,3318109),(926,563012082607030308),(928,8117513257767505510534),(929,80273342496875),(930,756685010740740136),(931,1026900988382969956),(932,1134987379439861884),(934,1143994578694602878),(935,3285357),(938,1080944183911415920),(941,80273342496854),(944,819735405523927094),(945,1035908187637710950),(946,80273342496792),(947,80273342496864),(950,4686036006804967399511),(951,657604719426961424),(955,8523224517305122979973),(956,5192923329041046888833293162455202),(962,463926292795170823),(967,9445881516150992003248),(973,810728206269186100),(979,319781964573900807),(983,9076843046387410346119),(989,12282306695),(995,68726725271643),(999,572025879535558743),(1001,1153022671489073213),(1003,901258132033129809412350246956),(1005,1139537711398051865),(1006,9408978989464948064416),(1008,1148557005348479124),(1009,130618134431408136),(1011,9408924946269285400736),(1013,100617462030469),(1015,1148550408412930208),(1017,572019280922157135),(1018,3468379737510098706453),(1020,12027736546106338050089),(1021,8560320698774741164228),(1023,423386197419933721),(1025,9076653871010986516646),(1030,54429382639636),(1036,62128782958640),(1042,486444288650321940),(1052,1491011),(1053,486444289657053225),(1059,1012666085185398941849200246788),(1064,454900949786730537),(1066,2150185501824502583400235148558340),(1068,2150098844208105591415721020260358),(1071,56631627382820),(1072,563012081197621296),(1073,8560329705973257527462),(1074,572007736318550042),(1076,1148550411634450594),(1078,77075810226508334890238102),(1080,8855473082259450224692),(1085,441403896880578610),(1092,572025878461669447),(1098,572025877991931983),(1103,574473699137772625688639185032),(1108,4058770141607484596265),(1112,675609216962428956),(1116,463924093772251215),(1117,69827377741886),(1118,69825297276990),(1119,8523332619641111781512),(1120,463909248217432086),(1121,1416241616446957777358985134688689933623803908),(1122,14905446626656480772125),(1123,572025879736934462),(1124,67624126308374),(1125,51682885394454),(1126,34088551882774),(1127,1153061709319864540),(1128,633901773527673918997058551895),(1129,139103053660188),(1130,1062970466795225112),(1131,76471790025011701868167220),(1132,12819202210),(1133,60480052568134),(1134,140204712886460),(1135,77077913186856835860447377),(1136,1148553160883421371),(1137,77078356138423477673042082),(1138,140204712886453),(1139,1148519072331514006),(1140,1148519072331612310),(1141,101708449775640),(1143,9445818437715709329577),(1144,101716972601368),(1147,102266461036706),(1148,30240126828564),(1150,1153060608666992819),(1151,262470492037476332793191841836),(1152,98967322140813),(1153,9408924976506190790818),(1154,8855085727059548569624),(1155,103366442524819),(1156,896315842521899142),(1157,810701262730567705),(1158,423386197419933718),(1159,1153025970560958525),(1160,9408924972111030050985),(1161,508929300297359377),(1163,563017029805285453),(1164,7010591510958125162646),(1165,8560127020898335375496),(1166,103913848479780),(1167,69825498669118),(1168,1148519070989205558),(1169,572019281996005438),(1170,70126220757660545743331415),(1171,139100904914972),(1172,77380587593332631719485609),(1173,1085468676608802952),(1174,563017030140600349),(1175,32989040254996),(1176,121504424476732),(1177,69827377725500),(1178,77380661434357068210708642),(1179,454896551270432809),(1180,127558718603428),(1181,574473998380395573308752715798),(1183,309519165997544756919495245870),(1184,68725651243059),(1185,572010484829143110),(1186,13540387581146570522690),(1187,2271904730338006202848682145497134),(1188,34088551882790),(1190,7674633757517434462344),(1191,9445881521099197178046),(1192,98962556485665),(1193,76171182117838041390874820),(1194,1139514621721690274),(1195,454892702644117542),(1196,5172623582532897940802930366758982),(1197,563003285104230429),(1198,725148265993601048),(1200,563012082606932016),(1201,32989040255012),(1202,139646433239073),(1203,563012082606768164),(1204,1031424932129874068),(1205,1139538264443338957),(1206,463926291520200745),(1208,4501446951832817950759),(1209,1153025970023956541),(1210,391847256132993049),(1212,1148555905367113890),(1213,4685909891719534927897),(1214,30240126844950),(1215,563017031214399533),(1216,508960090515308561),(1217,114905475416096),(1218,103912238432348),(1219,184665178586136593),(1221,563017029805252677),(1222,9445872477061671829664),(1223,9445872508948314398882),(1224,1148557008704036888),(1225,495452588020785190),(1226,9408965512754617892927),(1227,4612194984565687418948),(1228,60480052420678),(1229,9408947493954839863391),(1230,828761849185280148),(1231,140203907317905),(1232,9335092958717185171618),(1233,69825297104947),(1234,391858252256043033),(1235,8523220013702877814871),(1236,1139537711532589110),(1237,9408965512754617868478),(1238,122602056810528),(1239,648565628093014025),(1241,855787295642878097),(1242,88520685461526),(1244,10805231632),(1245,238708374114467845),(1246,2515281262251981717995589676318748),(1247,391851654179504150),(1248,391851654179504153),(1249,1044961022799282309),(1250,10773132750418941878293),(1251,563000534983155732),(1252,98410317651988),(1253,562979093835128857),(1254,562980193548083225),(1255,572010485164728400),(1256,121502545084448),(1257,238708374383042582),(1258,572010484829044787),(1259,572025878662783005),(1261,1144006670839177256),(1262,1126035161940942995),(1263,810716658913746996),(1264,67626274054214),(1265,103915996954786),(1266,631424986976139899957829845014),(1267,572024230469419055),(1269,52780115107861),(1271,4612194980714644938793),(1272,9445818464106941358256),(1273,495452589698629654),(1274,1153022671824634001),(1278,572024230469492830),(1279,140204712902839),(1280,262472305979671133941301526556),(1281,103915996954748),(1282,60480052568102),(1283,69826370846779),(1285,55617266090229096805867612),(1286,1144046262788087982),(1287,314470321470415540720478142508),(1288,262473513614020486333089488900),(1289,8781695141208258961583),(1291,55531914371117),(1293,140204713033911),(1294,67627347927110),(1295,69827377872990),(1296,563017031214735420),(1297,454917440850173957),(1298,32989308690452),(1299,1765480327390117934),(1300,846777897163571333),(1301,51683154124822),(1302,9335137969974581412000),(1303,9076843046387409543207),(1304,9664471073),(1305,563009333827960868),(1306,1148519072331612326),(1307,633902075796053850299794063534),(1308,9445872513900143747260),(1309,572025879736934494),(1310,1022420481855627428),(1311,1022418282630906004),(1312,1085495069048594558),(1313,69827377856604),(1315,936845490254913671),(1316,8449437547608159715461),(1317,1639378441399312433),(1318,77380661434325732129390767),(1319,626473526762809314453939830934),(1320,8523251547150365376687),(1321,8523251547150365401238),(1322,55617339886213690410459230),(1323,572019282331623472),(1324,9408965512753543889007),(1325,56631627399206),(1326,140204712960173),(1327,626464157735029014700822872144),(1328,140200014946454),(1330,1153054008510218385),(1332,74355948497810652570771591),(1333,1085495068914893005),(1334,139100905914530),(1335,508960090381459488),(1336,9445881518900173586611),(1337,9297974255951700525110),(1338,69827377872958),(1339,1107989974287311011),(1340,8892371076208741654664),(1342,77380661402821424854696098),(1343,1080994217999442085),(1344,633901773785977887723682726069),(1345,2150190453584585897409895756611588),(1346,9445881522749001416894),(1348,91820294275113),(1349,102266460979345),(1350,14647012062339038109700),(1351,4685981958111746252841),(1352,508963389318750249),(1353,123314603042287727034376258),(1354,70126220505421030774726681),(1355,69826371133531),(1356,8275537589216073184804686313168962),(1357,508967237811044429),(1358,9335137996363196022929),(1359,563012082607079492),(1360,138553766846531),(1362,572025879736918076),(1363,495452590638030889),(1364,140754603065566),(1365,140754603065439),(1367,15053034108739421585474),(1370,25994340335139282386731012),(1371,307042076661112988414421516332),(1372,32038784983802034472189980),(1373,68726255394893),(1374,69825095983126),(1375,47832917008403),(1376,34088551653395),(1377,123314529255310332684501058),(1378,572010485097168925),(1380,12818825270),(1381,103366375415972),(1385,75319768064036),(1386,1040360653732487192),(1388,53332085579801),(1389,19949194611137382822494212),(1390,139648782286864),(1392,454893802491289620),(1393,9445813930817076723728),(1394,463924642386993193),(1395,463926291654434857),(1396,139103724535895),(1397,14942159953224739758086),(1398,572019281996062790),(1399,69822679752751),(1400,10939539489),(1405,846777347407741088),(1406,1107989974220185750),(1407,7584178256),(1409,4501496501875354517541),(1410,37782916774036839080493084),(1411,69827176046639),(1412,76171181919654915889037472),(1413,4649056922774018572332),(1414,441397847553171511),(1415,1134975282328117273),(1416,3006759),(1417,8389484636),(1418,1144011620587798544),(1419,56631425687559),(1420,802217790180640615974389973017),(1421,68725651243067),(1422,68725651234845),(1423,68725987057750),(1424,140204713017532),(1426,81915763957768),(1428,1139511323186798761),(1431,77380624248099210146070544),(1432,1148550408748531872),(1433,33853833920188962826453008),(1434,486444287844851717),(1435,262472305868950137102397882384),(1436,277330608654923736974124138512),(1437,72539681652918763341316112),(1438,103366375415956),(1439,121502545199136),(1440,37480832969660160073408558),(1441,342311506240749574),(1442,3579060193706555678737),(1443,7181475876),(1444,247725470584791078),(1445,30239858483222),(1446,56631627227183),(1447,59380540940324),(1448,463924644199129120),(1449,103915996545052),(1450,139100503318676),(1451,9445872508951535780002),(1453,68726255132717),(1454,77380661380308928101482672),(1455,59380540940356),(1456,1153061709319864501),(1457,139100503318692),(1459,9445881487010645278889),(1461,55531578957860),(1462,168797668150216573936684183442075429158916),(1463,563003286043729945),(1464,9445872508950931685538),(1466,8523702366),(1467,9445881516150925017278),(1470,141295700902000),(1471,56631627014151),(1472,8892375587506359509128),(1473,572024229395554336),(1475,563009333827764284),(1476,122408425186410819356295234),(1477,108312969494662),(1478,1026940575633997924),(1479,454889953395154949),(1481,9297974246605583335548),(1483,26391030702085),(1485,2271899778577775274351287710793772),(1486,277332120402588641210264829996),(1487,8892375605650314944687),(1488,119688342092277903713206338),(1489,906210194089666827543604756526),(1490,1148557009375109293),(1491,132503634845858),(1493,463901001746030614),(1494,1080932637562642525),(1495,99515802632220),(1496,218258158952452),(1497,1080983771162443888),(1498,486444291670548557),(1499,68726725247067),(1500,609136625549358428175966994566),(1501,626464157735029014700755763281),(1502,4685981960860659916841),(1503,1153061709319905485),(1505,633902378359595188227398795426),(1506,32039854985043497856811012),(1507,756673463385301032),(1508,1468220762757849127),(1509,463901001544548359),(1510,144296838723706290810476723457673614475268),(1511,56631426162767),(1512,98414478770258),(1514,5172623571047844377542671662915746),(1515,88255311515560969450618884),(1516,108313439436965),(1517,454892702778163205),(1518,855785096552431639),(1520,126458804101254),(1521,563012083211083824),(1523,563012082606833724),(1524,1044961020786016365),(1525,77380144830940816776732848),(1526,463893304023654407),(1527,1148557009711120574),(1529,508960090381090833),(1531,2990417),(1532,68915560935102388437680260),(1533,172882219891445379294602827415091591757868),(1534,120960977502356),(1535,846779546632364196),(1536,572025879736918108),(1537,1139543212379906212),(1538,824251100920053800),(1539,815243901531111464),(1540,609136019573626447386241253544),(1542,4989943235330579381132507864924200),(1543,572019281391935567),(1544,77380661434329030999867565),(1545,7010609527006506008721),(1546,53198824209243672341971077),(1547,1035925232349929606),(1548,3800452665381587591190),(1549,563003285842878496),(1550,5839020087),(1551,9224480049372071608498),(1552,436899746758762521),(1553,436878302859436054),(1554,1108018014988288207),(1555,549493036112338997),(1556,67074706038837),(1557,9445881516150320775343),(1560,69825498636355),(1561,5839020054),(1562,55529833930793),(1563,70126147096801536703266948),(1564,56629345574953),(1565,47833453633555),(1566,33539064520742),(1568,1153061699789250623),(1569,56628540219439),(1570,14647165178680061501444),(1571,129757943210148),(1572,8523538499),(1573,6308945987),(1574,391847256133091353),(1575,68726724984891),(1576,508960090515251217),(1577,8523251547150365376678),(1578,114905475432540),(1579,9445818463007429755049),(1580,1080995317645164721),(1581,1153061706366836926),(1582,7382818883),(1583,69826572509251),(1584,391843405828882440),(1585,77380144848956864620781744),(1586,69823915520293541906776200),(1587,1148518522240155798),(1588,1148550411634647238),(1589,1148557009375502556),(1590,13503584177088541343783),(1591,1382790497486574181116957251121854086912196612),(1592,609123930094064850460490506260),(1593,9408965501757622247602),(1594,262474118076966323544475885574),(1595,141304223744096),(1596,1148555359906676919),(1597,846777347407683732),(1598,936845489248239752),(1599,9408924972660920205478),(1600,2576128490155799620174094440783916),(1602,88859848212345678522023942),(1603,1040457421293019305),(1604,119860593524760),(1605,99516138307731),(1606,423386197889835030),(1607,423386197889835033),(1608,252559716987521837668862312452),(1609,563017029805056045),(1610,563000534513369133),(1611,391858251249369095),(1612,551275048751903001356574278560723528859654),(1613,9408979012556504359090),(1615,2804215865172004241414),(1616,9076626847213796319401),(1617,7748515297857360601148),(1618,423386199231766547),(1619,1139511323186823328),(1620,47832447107091),(1621,13503584176538181550119),(1622,436899746758762513),(1623,563009333559263261),(1624,563012082741321764),(1625,1134986277444886544),(1627,100616656699542),(1628,53332421533776),(1629,62127776063527),(1630,2515298598550835422096582739853378),(1631,2292162378722577750530310229311524),(1632,69826371084375),(1633,572017629976780822),(1634,3763487110841554223108),(1635,2576128491667288936085707345477676),(1636,124809335308436),(1637,53332622811168),(1638,262463237744553761983627837444),(1639,1652857348336697348),(1640,1026913079789002789),(1641,8892402627796626940069),(1642,19948751844240868136501252),(1643,1319590975911280644),(1644,2028404386586195586886435954900998),(1645,262460819745340580137078677510),(1646,119860593524832),(1647,2150150844642001512495151921020932),(1651,831924723608170158328480210953),(1652,60480052158502),(1653,495452587550883862),(1654,572013781216305199),(1655,454892702778335252),(1656,574473093752453557095543177385),(1658,572024230469533775),(1659,846777347407683748),(1660,119687567288493311217205314),(1661,77078245444448234050519202),(1662,990907379897245829),(1663,391847256133115929),(1664,4501469469831491633191),(1665,2576128492272046993798198600974340),(1666,572025878663061566),(1667,1148550411634647206),(1668,55617340021349719261298740),(1669,283753167957860360),(1670,262460819671553603842240454660),(1671,1112492474403037348),(1672,32040297760945562395926534),(1673,1112492474403037317),(1674,463904850171043881),(1675,436899746758729745),(1676,562982392705753108),(1677,463901001410486280),(1678,1085497267938148548),(1679,3800421122591875735577),(1682,2804215876716876439558),(1683,3800452665381587591193),(1684,463904850170945558),(1686,423386197420032007),(1687,216195324652494865),(1688,252569087675446006927650267140),(1689,1652879341253935148),(1690,17613609726801645310645872814238875652),(1692,311994743918519647700338982956),(1693,1764733060227086868906632825348100),(1694,4501446958981254275122),(1695,279808000370424893023302664236),(1697,4612194981816908029993),(1698,69827377856572),(1699,2150158270771006118244577152696359),(1700,252559717282696764445979361284),(1701,1010193228196248572405989523504),(1702,21104030009139818081447655068085469228),(1703,4058747620857078947877),(1704,37480611392548597035008028),(1707,279807395833728110513388732462),(1708,144296838723706290810587421937615168020501),(1709,563003286044237904),(1710,4501505510174121058354),(1711,1062975421309026341),(1712,2150098843603716468584700197396484),(1713,810742502202318997),(1714,17614360255194815450199064448174727207),(1715,74357424264358147300638888),(1716,17614096554156082120614521895129235460),(1717,68723436593188),(1718,572024229798355023),(1719,1010196855158174857030877593632),(1720,1153061704957362352),(1721,15089828501747556081668),(1722,69277554475032),(1723,68726724976693),(1724,74357498236005667501957255),(1725,9076626847213796294806),(1727,1148550411634393254),(1728,2068969203979667413389927084244996),(1729,62129655373895),(1730,123315119627687931564097602),(1731,21103644531929143198848045331077283846),(1732,391835709717291015),(1733,1139492073209495576),(1734,69825297096763),(1735,9408695262138332397718),(1736,1153061709319880887),(1737,14610330271413866733609),(1738,8523233532201361793186),(1739,1139543212245418148),(1740,4169450606048332800039),(1742,1139546510780178601),(1743,441397847687389234),(1744,68726725247027),(1745,238715522013962260),(1746,495452588557590569),(1747,1153061709118423223),(1748,738658515052576820),(1749,8191165085937522098228),(1750,77380587593330983257620649),(1751,1112518865903722692),(1752,1085497268072390852),(1754,8117450179329336729622),(1755,98530332310453589293457414),(1756,1031448572636012581),(1757,16912310364),(1759,101716972716056),(1760,906210194089666827543739220009),(1761,846777895753343025),(1762,981897982156111924),(1763,855785096552431751),(1764,69827377356839),(1766,1135026966690889852),(1768,10804756496),(1769,77077913330979720920375458),(1770,141304357847136),(1772,9445881483161414942880),(1773,6973693518111164391586),(1774,1085493419445690537),(1775,1085493417432424617),(1776,1148557009375109289),(1778,77077913330979720920457388),(1779,1153061708514443439),(1780,4612194985664661921840),(1782,67623992074276),(1783,563000534983155748),(1784,563012082606833700),(1785,77380660758732454125559833),(1786,1040457421158785193),(1787,1148519072331612183),(1788,6494042131851214160008),(1789,144128933447737351),(1791,1031427681043259561),(1792,140200014946327),(1793,90716957876322),(1794,8744801638765108428936),(1795,508963388110798895),(1796,10847144917140509089798),(1797,10847144930335655264275),(1798,666600918196060184),(1799,8523251547150365376681),(1800,815232904736800822),(1801,100617461981308),(1802,815232904736456732),(1803,1031423831812882568),(1804,8892159406476096503943),(1805,100615448461408),(1806,824241753930367000),(1807,572024230469156911),(1808,572019282331172911),(1809,100616656674966),(1810,722987208043732522256977526788),(1811,10884056434532395089986),(1812,77380144641767090962055328),(1814,628947897750361596845895303334),(1815,32947139568993738032529436),(1816,274855635860932423614562992156),(1817,9076649365212134449314),(1818,9408965512751395758175),(1819,74357830281905344559308966),(1820,391843406298685460),(1822,572024780225306694),(1823,2150175607069896720337864199553028),(1824,572024230469533743),(1826,6936804533563708219540),(1827,572013783364001814),(1828,508963389318815791),(1829,172884213794315999365151217887529065201710),(1830,62129655373872),(1832,594282856124284704547885072516),(1833,418872699906048006),(1836,2150158273491163044391430960373764),(1837,114910844297324),(1838,5172633493308612027649046307143830),(1839,129757741392005),(1840,1112516666678870180),(1841,463924642386616327),(1842,1035927981732978822),(1843,1135007721545826428),(1844,97314363261008),(1845,4649056922774018555943),(1846,311992928758700120052307689494),(1847,20937491084450417059085756914458632214),(1848,508960090381033489),(1849,9445818463007429730480),(1850,1044949475913162761),(1851,38085775481295445602770983),(1852,1044936280432255139),(1854,262474421489161483201370275844),(1856,123615875086315979421130761),(1859,37480611392548597034950684),(1860,37480611401557445557133340),(1863,148568824826156048180530266118),(1864,574473699137772625689243287697),(1865,495452589698260999),(1870,1148557008569884834),(1872,9445881522749001294014),(1874,436871705521209361),(1875,436871705521192977),(1876,454896551404675113),(1877,1153061709319626935),(1878,2150098844208105591414070947512326),(1880,8560221604188903317640),(1882,1085463728806428817),(1884,454892702778236933),(1885,1044961022799421573),(1886,631419546256495266526410383522),(1887,9335092933428417732770),(1888,9334912789443322912930),(1889,572019281996046430),(1894,5192925808548234784156581156806709),(1895,38085074311364760614322205),(1896,77380587593330981109899426),(1898,3209981195944173215769),(1899,9445818463007429484711),(1900,71335183677961894102442152),(1901,5132071149981424160061995609325730),(1902,932333093527847048),(1903,633902378470275652120437309614),(1904,1153061709319430239),(1905,633902378470248625021960659106),(1906,9408843893572164190248),(1907,20605326116852563957543899932555493420),(1908,125909315928160),(1910,860239211713191958),(1911,1067422938258866223),(1912,846776247694762153),(1913,9408884439714383716527),(1914,270245118056177705),(1916,1130507972356915350),(1917,38387564236863727164506116),(1918,508967235126427693),(1919,2150187984958800258231751212867623),(1920,9224358429639392583858),(1921,311994441502579288907440308268),(1922,238718270792957957),(1923,70125372275003635812999190),(1924,4685909895568966672416),(1926,76471347307691621823561876),(1927,132506654630014),(1928,1022421581367271574),(1930,9371770231199187894398),(1932,124809201172684),(1934,631419546256306113692793381026),(1935,33551602663466231138934790),(1937,29139474219027),(1939,172882053737953332913327948546319094882329),(1941,423386199231766535),(1942,1067408640581115924),(1943,950363987329343654),(1944,6752319061932744146996),(1946,54432134520902),(1947,5152358494115383233896728318353433),(1950,4095636590559383044100),(1952,9334876713361531920408),(1953,79171347030040),(1955,980480551227301170646341804054),(1960,3579060193705750372372),(1963,3800421130838347161625),(1964,65894242622850078675615876),(1967,436865108451442696),(1968,126450683093025),(1971,436893149487693853),(1973,152464114477142015958780054168560415612934),(1975,5192928284428645720622407455793205)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2741022 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x120402680eb1df5 0x5e427985ef1286 0x13642e4856f0816 0x3241f3844b0abe) (w 0x2dd4355878d07da 0x25407b86310d4e 0x1f042bf8c4b0016 0x2c04a857f01ee)) (q (w 0x15fc07b85b48193 0x25600580c9012a 0x1f32064cb75115d 0x12fc78440f7897e) (w 0x248c126823887db 0x664606423987b2 0x18445aa82ff055e 0x8e440a8ae90226))) (q (q (w 0x1e4c092880906b6 0x3c2456286ed0dfa 0x207c40b880b012a 0x19ec40d867713b6) (w 0x276c66587b30016 0x13fa092c00b0cee 0x9542cf44af85be 0x17ac45e856f8cbe)) (q (w 0x1bf426e82388b3f 0x128426f84490dda 0x134688461f89b6 0x96a353c47f0902) (w 0xfba12dc4db0942 0xb7c3cb46558caa 0xb3c0b68a5303c2 0x1e8c0b0811315d2)))) (q (q (q (w 0x1fe424280e70caa 0x22f432f83470b8a 0x1a9c38785eb08be 0x96c5ba861f0db6) (w 0x15e424e84a10892 0x18c462584db09be 0x19c4238cc484b7 0x120c085810f019e)) (q (w 0x96a2bcc2611ae6 0x2b4c1f2425b866a 0xeb4089853502da 0x6e403581e4866b) (w 0xcd43d180f11ae6 0x32641e086d10e2a 0x1343e489fd0b8a 0x11fc2408255076e))) (q (q (w 0x118430d891f1982 0x16045ba8f09137a 0x312c26d84df088e 0x4942bf825b0c62) (w 0x96c2da800b012a 0x49404a800b0afe 0x2df41be85b4809b 0x18c40268ccb097e)) (q (w 0x330420e404d8016 0x17ac2c684dd1172 0x29a092c4bf13fa 0x1d941c380731cb6) (w 0x3222053c0e1059e 0xb67a1802d08ae 0x3834016864517f9 0x22c46c855b014e))))) (q (q (q (q (w 0x140c4b582bb0682 0x14d45748199032a 0x4943d184e90226 0x1eb41d684bf0c9a) (w 0x1e643d487930f4a 0x18c40a78af11e86 0xb633d86770296 0x1634092844b14bd)) (q (w 0x19ec3e440a7897e 0x160400541b98016 0xd1c1bf8bdc84b7 0x29c27f87b70342) (w 0x163426e83d91246 0x29e33b80c91896 0x2ebc16682cf0135 0x2a5470a88d90f6e))) (q (q (w 0x44c29a8ae9032a 0x1e343d880a71ec2 0x6e412d87b30c62 0x1340058095005a) (w 0x13a429a8502814f 0x1ecc22581251ec2 0x29c24e864509b2 0x19dc62580c904b6)) (q (w 0x2c01681b9075a 0xb407b8095009a 0x13404a800b0cee 0xedc23e8f06805b) (w 0x182c1668160809b 0x247c45e8bfa812b 0x17dc5348a4e814f 0x16a45b84125855e)))) (q (q (q (w 0x136c223849d0bca 0x120dcc67b09be 0x1284549425b8cf6 0x3882166c4df09b6) (w 0x5ec4628ab715de 0x36c75c88f9125e 0x2b1416687170b9a 0x332c78482a316ea)) (q (w 0xcd62c68cc082f7 0x1dfc4d3803b0f01 0x24ba1bfc9810eea 0x19ec62b441d9d1e) (w 0x29a2dac5730b03 0x88c5fd40a78446 0x17161a388d9117a 0x111c21c89d11b59))) (q (q (w 0x19ec14c85810bbe 0x155221cc5730a82 0x19dc55440f381e6 0x12dc33a8f6e8aab) (w 0x1b4c705461f8c46 0x17242c585548cab 0x97a355c475081e 0x195c3188b7d000a)) (q (w 0x97e15d800595d2 0x1ec367c94d14d9 0x1da4375c8dd02b2 0x111c227849d0f22) (w 0x235239dc4df09b6 0x13842e4849d0ab6 0xa5c03d80ac8e97 0x111c227876902b2)))))) (q (q (q (q (q (w 0x15542c582690e96 0x18c476a873b096e 0xaec5748657005a 0x1cea3a5c25f0b7e) (w 0x11d4230848101e2 0x137c26d8ccb0892 0x1cee16d88390c62 0x20e431886ab09c1)) (q (w 0x34469d46ab85b6 0x3c4085810f01b2 0x12e4355844f0f1a 0x1f1439d84b7097a) (w 0x20e401681d70e96 0x2ff2355c25f05b6 0x29464480370962 0x244066845b08ae))) (q (q (w 0xd0c536892f129a 0xa5c03d838d064a 0x2bc47a1867706c6 0x366201bc14b029e) (w 0x19dc46787c30ab6 0x172420784748e77 0x136424e873a8e97 0xd44185892e8eff)) (q (w 0x344473e870101b2 0x1dfc224844b1526 0xa7c242848108c2 0x195c16d88391a5a) (w 0x1f1412f82bb15d2 0xa8c07882e5049a 0x1aac01b878d19fe 0x115c469477f805a)))) (q (q (q (w 0xa5c03d80ad0e76 0x1f0c3b582691be6 0x1cee2df86770aaa 0x20c606c80d10d19) (w 0x1dfc25b84d50e75 0x1e340a980f105ca 0x97c355814b006e 0xb415d82a315d2)) (q (w 0x97e3f0882e806f 0x121421184a116d9 0x1aae26f84db1996 0x33e439dc44d1ecd) (w 0x1a0c34980710d56 0x1aae01080cf0d0a 0x97c35587e10f69 0x42c08780cd070a))) (q (q (w 0xb6c41c81d70c62 0xa5c3b5425f81e2 0x249c1b18677071a 0x97c0a5814f02a6) (w 0xb431880371aea 0xa8c20e40378cae 0x10763a584e084bf 0x173421c8eb90f41)) (q (w 0x2b140bd83ef0f52 0xb6c41c802d0c62 0x12fc6658f090f4a 0x5ee15180370f5a) (w 0x12346608d5d08fd 0x1e8c0bd847508c2 0x18c415d82a302ba 0x3c243d282db1072))))) (q (q (q (q (w 0x1eb425f8ccb09b6 0x19ec4c7417b806e 0xa5c2e283868b9b 0x17343d4890502b2) (w 0xd04478878d158a 0x75c665817b0f2a 0x1e4416d8839005a 0xdc3d684bf0f4a)) (q (w 0x17163c885cc82f7 0x136c665846118dd 0x324242848109be 0x22bc35587cc8e97) (w 0xe14010874b097e 0x5ec078810b021e 0x20e401681d70c62 0x2a720bdc03705b6))) (q (q (w 0x15147a18eb514da 0x248a355c7910296 0x1ea41ec858d095e 0xaec0ae87a30d56) (w 0xdc3d684bf005a 0xd1c05388d8895f 0x3d0c3268297070e 0x23c42e287a90f1a)) (q (w 0x75c25787950682 0x52c16d8839005a 0x12fc3d2879102f6 0x3b32053c0370f5a) (w 0xb431884af96fa 0x331406c83788b8b 0x1936027842b0a2a 0x193427f84af1169)))) (q (q (q (w 0xa7c01681d70c62 0x6da257c0f1090a 0x10ac28a859f1622 0x75c25780c509fe) (w 0x12140278481005a 0x1c4c36840c581e2 0x27f40db83c1095f 0x17ac06287cd181e)) (q (w 0x1214240824d009e 0xb40eb8c8f121a 0x5ec0a780f1006e 0x29c0a780f7014e) (w 0x3b8a01bc03702f6 0x19dc6ba80a784b6 0xb431886571322 0x24a467840c58f22))) (q (q (w 0x19ec14c854516e2 0x3743d4417b8872 0x111c24e817b04b7 0x5743d184df09b6) (w 0x1eb47a087910576 0xb40eb88eb018a 0x1ea221cc0370f2e 0xbcc029803b1256)) (q (w 0x37fc3b287a10382 0x3b043f580e10f46 0x1e546c58ebf0682 0x3143d68f410f22) (w 0x1e5c01681d711d6 0x28b412d403b806e 0x10e40ae814b0f46 0x3143d6803b0576))))))) (q (q (q (q (q (q (w 0xb40eb88eb1e82 0xee01b87970f22 0x6842898bd11b1d 0x150c1d683e4818b) (w 0xd145ea895482bb 0x96e30782af0602 0xd162f784790a2d 0x10e63ec86eb0ee9)) (q (w 0x43c23180d919a9 0xeec62584810216 0x34fc28c459f890a 0x17c4152832d018a) (w 0x8c16382c90bda 0x35c250811119aa 0x1ec418187dc818b 0x11ec0628dd10943))) (q (q (w 0x3ac07780e703ae 0x153471340c586de 0x17bc2308517026a 0x10e42cf80c508fe) (w 0x12740028449089e 0x137c26d8ccb088e 0xdc01681d71896 0x24d477140058076)) (q (w 0x1441087d50cee 0x165748037005a 0x1bf434187290791 0x17d4152834d0df2) (w 0x95428780ef01d6 0x247c660848108fe 0x3c9c4de8461091a 0x136c66585c51e12)))) (q (q (q (w 0x18c462580c909be 0x31601b803b000a 0x324062835f1169 0x31601d8c4b000a) (w 0x163437c8cc10db5 0x3cdc1c342398472 0xc0c1afc29702b2 0x8e44268ac90f16)) (q (w 0x332c0628449089e 0xb462580c909be 0x316002803b006e 0x136c223849d02f5) (w 0xdc410802d09be 0x37441943c98faa 0x208441b83030792 0xdc0168005018a))) (q (q (w 0xb433b80a6800b 0x29e3f880371086 0x210c01687f102f5 0x127426f8447006e) (w 0x3160028ae909b6 0xd6c0ac86cf070d 0x26043c0829700f6 0x137c22380c51142)) (q (w 0x1442187f10606 0x165748037005a 0x3164dd817f1445 0x5ee33b8ee11091) (w 0x35cc011880d0269 0xf26085811108fa 0xfbc23a86cd01ae 0x10e625c84bd19f2))))) (q (q (q (q (w 0x12f4270841d06fa 0x1b4c1e4441d8972 0x36406888468793 0x2a4c20e43c98792) (w 0xf261a283c90972 0xf2220ec9ff1089 0x15542c5841d18ba 0x75c318861f02f6)) (q (w 0xec25b8037005a 0xf262e288b482f7 0x138421c837d0f99 0x12fc43788af0c62) (w 0x113c1af878a883b 0xc0c56483c9083a 0x18c46d5817b109a 0xec01b802d03ae))) (q (q (w 0x5ee00284bf096e 0xdbc28b862314b1 0x20e41cd886f0c1e 0x29c452435f872e) (w 0x1425f817b105a 0x3784424400595d2 0x11bc2758c9a814f 0x96c1698dff0ca2)) (q (w 0x29c18082af1c26 0x29e31186310cee 0x5ee0028b3f11c9 0xb43ec85cd1091) (w 0x126212dc005006e 0x384c1a08ec10cf6 0xf2601680050c62 0x139409282f10ca5)))) (q (q (q (w 0x3840b688970eaa 0x2ca47608b631bfe 0x12741e4834116aa 0xb43f5830109b6) (w 0x14318825b1c26 0x1edc20082cc824b 0x5ec0928037109a 0x11c5118cd484b7)) (q (w 0x37408484851136 0x113c24085ef08c6 0x194c0e08e508213 0x4240738a4f05e6) (w 0x37fc06680e102da 0x2d545948ec116c6 0x5ec01d81d70682 0x143f583010b7e))) (q (q (w 0x136c24e84df005a 0x18c412d8e13024a 0x4260bd80c9000a 0x2b245428d9d1501) (w 0x16fc33b8341060a 0x3843a640a7814e 0x21343f58b550f76 0x24e2053c4b7014e)) (q (w 0x3ec78a41258a86 0x42425f80a684b7 0x14340028037005a 0x30c425b835e814f) (w 0x13e2053c0a71896 0x6e2084c023004a 0x8020dcc2990a76 0x1ec14b85ef1c06)))))) (q (q (q (q (q (w 0x2eec1bf86a70a7a 0x2b1424e81b91092 0x3c2426f84db1996 0xc144d088410f6e) (w 0x2114002802d0682 0x29c01b88430fb2 0x5ee01b817b109a 0x12fc05389a91085)) (q (w 0x1d8a0bdc03702f6 0x1fac5aa80e10f76 0x3afc0168005014e 0x1401686311c26) (w 0xdc3db400582f6 0xde01d8005029e 0x53c0a584a10059 0x29e01b803b000a))) (q (q (w 0x52c5788a2d0f91 0x140a7802d0606 0x1f320bdc0370076 0x29c0bd830301ba) (w 0xec002814f005a 0x52c25040a7806e 0x3d820bdc4bf0f9a 0xb4574817b014e)) (q (w 0xdc01d8005029e 0x31ec3dd8bae814f 0x53c01b80a70682 0x16016803b000a) (w 0xbf2016ced71255 0x181c2fc8f1103d6 0x332448e8652806f 0x3f41d1403b8bfe)))) (q (q (q (w 0x5ee0b6803a814f 0x6e6089818f15d1 0x1e7a178c0051021 0xc4469e435f800a) (w 0x359411c861d140e 0x281466085610abe 0x16345de8aed151e 0x220c34d84e518ee)) (q (w 0x222c005888710a6 0x8e62bf82f1000a 0x8b43928ce703cd 0x10243f98ab70db6) (w 0x16346608a570b9e 0x17a46a782c68623 0x1be41a686610bda 0x1a9475683270daa))) (q (q (w 0x214c68f87bf01ae 0xf4a1bfc005110e 0x20a4653883f01e2 0x9c43be815906fe) (w 0xc44136827704f6 0x214c3188c770b1a 0x2c2768005110e 0xd7c11c80051116)) (q (w 0xbf211cc2f10afe 0x8e444242f181fa 0x1fa42e64239800a 0xf7c3bc883e8623) (w 0x151422a85e70c96 0x1efc188882901ae 0x1fa414c82650b5e 0x1433d835f0472))))) (q (q (q (q (w 0x6941a281f084cb 0x3b3c49743118b1a 0x221c32b87bf01ae 0x223a1a2ccff000a) (w 0xa8c67f83450622 0xc462728e49000a 0xdfe3f089b51bb1 0x11e41e4c65b12e1)) (q (w 0x6945768cc3140a 0x20a41bf888f0b1a 0x1fa40eb80f10622 0x1efa188c4e5000a) (w 0xbd21bfc14b13a6 0xd041578ec11502 0x11f40d0837f1052 0x16340d28aed140a))) (q (q (w 0xc0c4c68ee3111e 0x8e40eb8311107e 0x14441888b0fd2 0x330a188c26506be) (w 0xa9c34143c98792 0x196c0d985f50d96 0x9b477741b38ab2 0x285c1c3865319b6)) (q (w 0x75c4f582c5064a 0x20fc1ad8303110e 0x42c0a6877c87bf 0x1efc1c380d7052e) (w 0x17b430983df0c92 0xdfc0d98a070cc2 0x386c00f87eb1052 0x20fc181835b196e)))) (q (q (q (w 0x11e41dd81a10792 0x6945768a0508fa 0x13941888c770b1a 0x1442988831116) (w 0x9941af823903ae 0x6ce0718764834b 0x42132c22514ad 0x1212188c45508b2)) (q (w 0x32921bfc0ef0776 0x317c43343c988c6 0x27cc16f851e87bf 0x160463186908803) (w 0x15042b9867b0532 0x144c23c81f0883b 0x223c2c6840109fe 0xa8c17281af068a))) (q (q (w 0x7c600280f119fe 0x223c63b8eab11a1 0x86c65b4345800a 0xda10dc0e708fa) (w 0x397c281850b1c36 0x2743be44018a86 0x111c0ae804d00f6 0x10042ad8a570b92)) (q (w 0x150c10d89f3076e 0x163406e835b075a 0x7c441f8303068a 0x276002841d1116) (w 0xd041828a3d0249 0x1404e8829031e 0x27cc32e8484813b 0xd7a06ec0f107f6)))))))) (q (q (q (q (q (q (q (w 0x27611c81a5013a 0x1d9a0d2c005110a 0xd6c17f80390136 0x20fc6d48e11055e) (w 0x100c688409b8576 0x131426185870632 0x1204241823b02da 0x182422f865305ae)) (q (w 0x157c66341f18c02 0x151c27c82230902 0x86e1d2816d17b2 0x17f415086070a59) (w 0xd2410d83cd05ae 0x11dc1ee80610696 0x221c429850d03e2 0x6943ed88111116))) (q (q (w 0x7c607880051106 0x161c12082350149 0x116c66e86250ca6 0xcf454540a588ae) (w 0x23c05280ad0706 0x1d9c0a680630efa 0x384071810b021a 0x1efc1a087e9019a)) (q (w 0x7c440882bd0cf6 0x2c33d834101e2 0x23e00281a50fb6 0x26e70880e10135) (w 0x1df404984570155 0x5b433883831226 0x29640882d705a6 0x14c422184410289)))) (q (q (q (w 0xb8c09181a1068e 0x181c15982b105ca 0x292055c5fd0542 0x16bc1e180ab08e6) (w 0x3c404782bd0962 0xd7c3ed83410136 0x204433d8c771116 0x140d286310016)) (q (w 0xb8c1508ef0811f 0x26ca04dc34711b2 0x6fc48d40a5852e 0x18c29e8f0d0432) (w 0x53471c810f019a 0x1efc04d80a50efa 0xd04182883f01e2 0x23c1af87db1d7e))) (q (q (w 0x23e00287e9034a 0x18142fd853d0f5d 0xbf409b826a8137 0x48e0e682f08157) (w 0x70c180861107fd 0x51657481a4826f 0x15c66e83c71d61 0x17ec23484670742)) (q (w 0x133c6e1806080af 0x191c2b9888b18ee 0x184441f8e390296 0x58404a80cd059e) (w 0x1904489877d00ae 0x2044445879f0c8a 0x5b40b280050016 0x140c2b9896b0372))))) (q (q (q (q (w 0x6642748535075a 0x23c0d28113028a 0x2e34486e0800b 0x15e30e83490cc5) (w 0x2e7c29384350441 0x253c2ff86290c56 0xd7433c85a50de2 0x224c0bb8b46811f)) (q (w 0x6960718a48828b 0x6e62a7854d0a31 0x3cd20f8c1a31a69 0xb9210dcbcf084a) (w 0x34406c81f1151a 0x17c0e742398546 0x24620e7c5290a4e 0x17c17e42418606))) (q (q (w 0xbc600287e4857b 0x365219ec0d70f79 0xd16274853102ce 0x19921afc3331615) (w 0x142a1e6c4c10b26 0x33621eec3ad0a86 0x42a1ffc5650aba 0x2702010c10f0042)) (q (w 0xfba200c1b10776 0xcec08f441d87c2 0x17c683411f8c4e 0xcbc77a433b98d2) (w 0x10e624f83ee886b 0x43c02280470a39 0x3d445d7444396fe 0x13446da4457819a)))) (q (q (q (w 0x351c172446f893a 0x8ac30c86171192 0x18fc51986391b42 0x11be55d844908de) (w 0x11ee36f87530ae1 0x24fa246c44b1535 0x12a458e863d0c2e 0x133e69f85c88943)) (q (w 0x13ae18289e31c89 0x209a296c033101d 0xa6473c4547800a 0x2d3c11481e08aab) (w 0x129431c456182e6 0x103e2078a008aff 0x28e22c3c49d0c7d 0x23fa2cfc6230cea))) (q (q (w 0x1bdc19b45af8852 0x59429f89388b8b 0xd0401a45cd82d6 0x2ebc16b40358faa) (w 0x59420b45fd8faa 0x105e282858902d6 0x105a30fc4a90f61 0x105e0b581650422)) (q (w 0x17f2005c00b04f9 0x12a425288ff1aee 0x5a431d8639064a 0x1fdc3ef8165002a) (w 0x19061a48a068bfb 0x145a322c0050eb5 0x18fa323c5191792 0x20042ae861f8c3e)))))) (q (q (q (q (q (w 0xc9416b464985e2 0x5940b487d50c92 0x33e42404649819a 0x1c243f28d730c97) (w 0x12942f783a90e16 0x1f7c51984f909ea 0x3bc325464d8fee 0x394c1d487e50e12)) (q (w 0x288431f85eb094a 0x34432682c1170e 0x1f7c2ae864901b2 0x1e4417888010fee) (w 0x192e24f8bb68c93 0x117c45c884707de 0x1624201841b02c2 0x1f943b185090ab6))) (q (q (w 0x3640688113075a 0x5400780190422 0x1fdc3ef816b02ca 0x187a326c0cd1002) (w 0x5ac1d685090ab6 0x5a416b83251002 0x19343ea865182ca 0x3343c886490fda)) (q (w 0x1f92324c2f10b7e 0x185c2248a930af2 0x53c31c84e10bd6 0x14245d7855b0952) (w 0x150c3a283ad0ca2 0x5ac0b285bf082e 0xbc440087f70fbe 0x105e00a8019001e)))) (q (q (q (w 0x319c30780e713c9 0x201430985eb1592 0x59c0b48a430c72 0x6400a800f0ec2) (w 0x17b431a82c48af3 0x112413885fc8c6b 0xc8469f85c90b96 0x347c2bc849f0c6a)) (q (w 0x100c2dc8d770fca 0x14242ad858907e2 0x4941d687630e8a 0x59410885bf0226) (w 0x20043ef821702d6 0x105c3cd864905e2 0x1fb400a8019001e 0xc9430f416b8f22))) (q (q (w 0x8460b2816905ae 0x290c17f8a351009 0x2ebc22b84a90ec2 0xcc0b381690422) (w 0x1f5400a8019001e 0x1e442768745104a 0x2004324816b0aba 0x5400c800f05e2)) (q (w 0x85e72486dc8423 0x24bc272817d0652 0x1e6c3b0876311f2 0x7ec18283030a7a) (w 0x1c414b869703ee 0x1fdc0b381650ede 0x5ac32482f11002 0x75c00a8019001e))))) (q (q (q (q (w 0x1d8220bc0630422 0x6407380e91c46 0x42a2bcc015001e 0x15e4003841702a6) (w 0x43432487910422 0x84432487910af2 0x296c29e87f08af3 0xa5c022804703f6)) (q (w 0x54c031876f19aa 0x3c00c810b021a 0x1f7c0b38165002a 0x127c56145b983ae) (w 0xf8473884df0b92 0x4143468417089e 0x16e43fb87df0086 0x15743c882110af2))) (q (q (w 0x19240b582f11002 0x13940be8216882f 0x1e6c3b18d7711f2 0x7ec34583050a7a) (w 0x1ec14b80ed03ee 0x54c711876f0ec2 0x16e407384170222 0x1fdc3ef816702ca)) (q (w 0x19240b5855d0f22 0x6400782f11002 0x85e2bc8211002a 0xc143cd82a317b5) (w 0x1d8403d829703ee 0x39c0a98e230ede 0x85c084810d0222 0x5ac2ae87910422)))) (q (q (q (w 0x6417888010c92 0x59c0b28015001e 0x130c79541098fd2 0x344256868b08c2) (w 0x59639b80d901ae 0xdaa0b5c5630c71 0x1c443234211829e 0x113c13d85d0842f)) (q (w 0x105e2ae882486d7 0x14d436c8a910ec5 0x34418c89530d0a 0x17a42f58b8d01b2) (w 0x18e45198c95058e 0xe8c2df849d1b42 0x1d941ce83930e86 0x1cb400287491aee))) (q (q (w 0x4241fe83f307ee 0x17bc18c8b428af3 0x28cc27a840b01a2 0x5843a38df1082e) (w 0x143a483a10af2 0xfdc1fe87650e5a 0x5822bcc10907e6 0x5dc2dccb8d096a)) (q (w 0xfdc39680050742 0x17f608483fd07e6 0x17f42bc855d0b71 0x1cb400287490742) (w 0x4241f983f707fa 0x3352072c2bb01ca 0x444085844301d6 0x12f447f457989ca))))))) (q (q (q (q (q (q (w 0x127c13982790b73 0x39c41f085d109be 0x16e213cc153089e 0x137c12584a5093e) (w 0x16e62e485d109c2 0x327c66a80d10af1 0x13945af8443018a 0x111c22588bf0ec6)) (q (w 0x1dbc03d839f073a 0x1d242ae8d7704f2 0x1d0c1c9872d000a 0x4241f983f707fa) (w 0x16e213cc0e50e8a 0x1d0c13c85d116b6 0x1d242ae8d770726 0xfcc1fb872d000a))) (q (q (w 0x37b213cc10907fa 0x15e6190832f02fa 0x33743b2821104f1 0x4241f983f707fa) (w 0x142a189528423 0xe8c2df8211171a 0xfdc1fe872d073a 0x3943a2810907e6)) (q (w 0x8461b180a481cb 0x12742548baf08ed 0x172432186be84f3 0x3c4223818105c6) (w 0x2a7c3b083e50056 0xc3c11585e919ee 0x5046d0816d064a 0x1d1c2ae8a330c7e)))) (q (q (q (w 0x75c1cf85bf12a6 0x9e4738876f00f6 0x1d0c3b28cdd0742 0xe8c1ce80e50f36) (w 0xff439680050e92 0xc3e08483f307ee 0x1d8435f8e490d11 0x285c1928cf70302)) (q (w 0x18fc0b686190056 0x28cc0a08b5f09ca 0x14f43a387630aba 0x337413c830f0a86) (w 0x143a481d70742 0xfcc1fb872d073a 0x1e6c3a1810907fa 0xff425a430f81ca))) (q (q (w 0x16e6318810907e6 0x42c22484b91cb1 0x98427084db06fa 0x3345d78765029e) (w 0x1d0c2dc816119ba 0x3943cd83a10726 0xff4396830f0e8a 0xc3e08483f307ee)) (q (w 0x3c42378c210039 0x15741c9874308ae 0x1d9466e830f0e8e 0xfcc39680e50f36) (w 0x4241fe839d07ee 0x11be1578c7288af 0x1d3423784570ec1 0x15740a08a430c26))))) (q (q (q (q (w 0xe841d1830f0e8e 0xc3e072879b0212 0xe74187827919b9 0xfcc1fb83fd0742) (w 0x396072879b0212 0x1cb407280050e91 0x4241f983f707fa 0xcc406b89c681cb)) (q (w 0xccc72088fe861f 0xfce25584a30656 0xfde23087c708fd 0x29221fec5eb0905) (w 0xc7a22bc2af05fe 0x7da237cc8b08d2 0x254a2dcc3010382 0xc41f245fd8ff6))) (q (q (w 0x140c11d84150336 0xccc31d461f92a6 0x28d231ac6df127e 0xabc17f8a6100b6) (w 0x33d41f98a208c87 0xfce2ae86151486 0x2b6a324c0d10d05 0xb6c41c8abf19fe)) (q (w 0x2ecc00880e48c9b 0x194e4a089368ca3 0x1f32348c4a90f99 0x129427046ab829e) (w 0x1bae42f88a48d9f 0xb2237bccb1116d 0x1f3437ec0d70662 0x226a39bc16d0e53)))) (q (q (q (w 0x1d1645b88b512ce 0x22d2375c6eb1135 0xd4456046f78dee 0x94469c474b8df2) (w 0x1de6272851d11b6 0x1dfe48381c10e99 0x2d0a3d7c18d04b5 0x223a3ecc10b019e)) (q (w 0x1e142b387d9029e 0x5b445286eb169e 0x1ebc40f87cd01ce 0x226c4408005116e) (w 0x96c4f18a288f5f 0xbfc1578805040e 0x66412d42078f5e 0x13a44314207840e))) (q (q (w 0x1f663168f008f5f 0x22040028737116d 0x81e1038737906e 0x1e2a2a4c54909b5) (w 0x2bec4f1806d027e 0x7840f1826d00c6 0x201456482f30342 0x1cdc17f82db02da)) (q (w 0x1b456e47db903e 0x1f7e0a581110fbb 0xbcc0d087dd03c5 0x1f7c0668b3d06ea) (w 0xbfc0b6881f0fb6 0x278c3bf43758e6e 0x6341b2891905e6 0x1cdc17f8375030e)))))) (q (q (q (q (q (w 0x3912103c805040e 0x7a40de8387136a 0x2943c541e9860a 0xc143e6810b029a) (w 0x324449586f686eb 0x8403187cd019e 0xb941c3814b021e 0x391415082430506)) (q (w 0x7a41ba80cd05a6 0x3c4002816d10de 0x75c103884d1102 0x1d3401f818f1136) (w 0x23640c68305120e 0x2d0a0f4c187100a 0x1bac5a78375881a 0x18c1c28a79114a))) (q (q (w 0x5b4085810f019e 0x1bae440889b01e2 0x1d1437586ab111d 0x278c3e68325060a) (w 0x21340c781e9100a 0x5b44408005040e 0xb9473b896283d3 0x7a441b82a319fe)) (q (w 0x1445b816d115e 0x81c426888101e2 0x36419481f083d3 0x23e44b1843501a2) (w 0x20dc355c2a305ca 0x22dc0b6886f115e 0x1bae40f80f1000a 0x1bde1e3807307c9)))) (q (q (q (w 0x68459785d30a55 0xff41728325076e 0x156c31c8da10c7e 0x1cde2df8b151b62) (w 0x229444f81a90a01 0x2c5422e81590e6e 0x12744478ea50f16 0x22dc23480e102c2)) (q (w 0x16fc44080f1000a 0x1682280c3ad0a7e 0x33ac5a5806b199e 0xee465481e103c6) (w 0x1cde0788f570352 0x223a3a2c45d0ded 0x1d143c5877f9d4a 0x1d3401f8737114a))) (q (q (w 0x66429f83ad0a02 0x3c40b6886f032a 0x3442280c5bf1102 0x18c7af47378852) (w 0x11740ac80af0f9a 0x8cc4478ea50f16 0x2c5422e8c7c815f 0xc43bf85bf0f16)) (q (w 0x19c407880af033a 0x207c44086eb0a02 0x4ac58e86dc815f 0x9dc0d387cd15d6) (w 0x31840f381e31696 0x22dc43788af021e 0x207c45a800501e2 0x32a4342450182da))))) (q (q (q (q (w 0x18fa3a2c1dd1b26 0x7c23bfc3330aca 0x68c3bf86d50e96 0x19c58e874503c2) (w 0x3d44447474580d6 0x1d2e28087cd020e 0x173c2b18cf908a1 0x1d7439385a30b96)) (q (w 0x10a43fc87130e22 0x93424181a903ba 0x19341e484631952 0x1ac03380f115b6) (w 0x223c25487448e27 0x14043a5810b0e26 0xaec05788b51226 0x3c40f4881f0dd6))) (q (q (w 0x21bc4578207109a 0x220400288b702da 0x5841928586815f 0x81e73682e283d3) (w 0x18ca057c0af0f59 0x118c66f45018bd2 0x161e27b85f502f2 0x89611382250591)) (q (w 0x18f22bec57d1ce5 0x20aa319c493024e 0x28bc24243dd87ba 0x27f2375c0f10ffe) (w 0x1c4436d8ba10c36 0x12fc1ec47138e1e 0x19ac62c838887b3 0x16b42be89788e8b)))) (q (q (q (w 0x2e9c3c785e51b8a 0x1d2e3ea862b0c52 0x2faa3edc27b1a5d 0x29b476847dd88b2) (w 0x15d46d847df8516 0x1fb60a981108fc3 0x11da3f9c153021d 0x290c0cd849d0072)) (q (w 0x141c41a855b0aee 0x143427688d71b62 0x1fde29985bf09d2 0x1aba092c1910249) (w 0x242c27047f98c1e 0x20362bb8db08ff7 0xf762ad855d07b9 0x1f7a42ecb171795))) (q (q (w 0x24411e47df8cf6 0xa6a11ec28902b2 0x198a14dc45d0a8a 0x19d45df456f8ade) (w 0x18e47188a1e912f 0x185445d89330616 0x123c05a815e913f 0x111c4ad87b482bf)) (q (w 0x228633d8b70891f 0x22b603a83c502b9 0x18541028d8d0fad 0x22f611584f88faf) (w 0x22fe26d814f113d 0x287c12a8d8d0699 0x1c5c37f86150cc6 0x233e2a38834918b))))))))) (q (q (q (q (q (q (q (q (w 0x233a468c4a9117d 0x2dda469c7b50952 0x240c67d48d58cf2 0x23b613385ba91af) (w 0x13945a684431999 0x192606c864891e7 0x18fc2f4885d07fd 0xa8c49780d30c7a)) (q (w 0x108c10d43ff8662 0x36401188f88437 0xcf43ce48f59376 0x34ca47dc827067b) (w 0x22ec2b78d8d04aa 0x240e30a84c31982 0x4d2482c0250751 0x4d6242847f0bde))) (q (q (w 0x245630883c71af1 0x162424b8c251b99 0x140c0ca84770836 0x44c23480e113ba) (w 0x3aec3a48611075a 0x247629a84e9122a 0xabc16982eb0195 0xbae13382fc8197)) (q (w 0x249e30881c91426 0x10f45068a6b0035 0x25e431688630a52 0x13a415784690c16) (w 0x84c10c80190c22 0x24a407080ca9253 0x11a4305831f0636 0x32e15784e90c22)))) (q (q (q (w 0x8fc18dc0e105ad 0x72411081950a0a 0x32c00c82af09d2 0x14142bb88ec863f) (w 0x182c11082cf0cce 0x30c49382fd05f2 0x32c00c82af017a 0xc7c2948863087a)) (q (w 0xb5a061c61109d2 0x8fe0ca8505047e 0xbe64b586250035 0x182c17c862f0e81) (w 0x8847798927018e 0x14a421e80c3047e 0x64065831f10c6 0xabc27486110026))) (q (q (w 0x4242e687fc8027 0x141c4e1839c8187 0x7341cf81990197 0x4c27485290a4e) (w 0x1d5217cc6110186 0x32c0cc831f81ca 0x8fc23885068197 0x199c1b3860b032a)) (q (w 0x17449382fd141a 0x13a406581cd10c6 0x18440618013055e 0x1f3c3b3423f85f2) (w 0x1d6c2818573123a 0x3aec1d68113015e 0x162c11f85a5122a 0x4e00984e905f2))))) (q (q (q (q (w 0x314a11fc1090ff9 0x149415782ff06b6 0x72417542f98026 0xabc3088221068a) (w 0xbe40098533047e 0xbac17f899c85d7 0x184407082af08de 0x48a175c0fb09d2)) (q (w 0x65456541238c22 0x99c17ec36513c6 0x7342988533047e 0x4c17c84e90c22) (w 0x115a091c2af0246 0x14cc091831f01c6 0x1e7a009c2eb0026 0xecc281412393d6))) (q (q (w 0xbae480841e84cf 0x20320d9c0e10365 0xc2c71742f9875a 0x9342f586390c7a) (w 0x3c464787ff0902 0x11c02289be868b 0xf042578e08808f 0x20cc54f8834883f)) (q (w 0x35c3f144579056 0x9846c4868488df 0x17fc3158ebc88e3 0x42478787fc895f) (w 0x296c63688da8213 0xb8c70482e48a4b 0x17361818ca08a63 0x18be45d8255143d)))) (q (q (q (w 0x3aaa333ca41047d 0x19e41ed47558cee 0x276286809c87b7 0x9022aac555047d) (w 0xcfc778424186b2 0x47e1aa811e8fc7 0xbf21aac53f0fb9 0x19ec5ab42fd86b2)) (q (w 0x23e307808e8fbb 0x107a23dc54b08f5 0x15345ce441f809e 0x20362fb8eda8ffb) (w 0x3c8a431c20f19e1 0x2dd446248ed81a2 0xd9447b82ee918b 0x15540e1813706a6))) (q (q (w 0xd941818e0e826f 0x15d4175841885df 0xd4e1d587e085d7 0x15ba3f0c3671005) (w 0x36143af83ef0986 0x8a41138d449007 0x258a0b8c17103c2 0x24761978d45045a)) (q (w 0x24fc31a84ad1485 0x1b5c39c83ef0c2a 0x25ec20f890c8c6b 0xd9417a441f81e2) (w 0x2d240f0473985fe 0x170421387fc924f 0x287c26c8a0f04aa 0xc2c17149299176)))))) (q (q (q (q (q (w 0x1cdc240430d861a 0x222239bc0f1134a 0x4ac49948898852 0x109450f41298252) (w 0x3774110412b884e 0xbdc15a8f111232 0x29618280a4884f 0x207204ec09d0f95)) (q (w 0x95428f4919800a 0x35c3e54935849a 0x23060d488c0927b 0xaa405a8d9f1581) (w 0x2f5c35f86890cfe 0x217c5af8027045a 0x23dc0fc494b89ca 0x2536182818f0672))) (q (q (w 0x43c4a7c1530f11 0x13fa4aac06300f6 0x37425f895b8a2a 0x2c3c01040dd81e2) (w 0xd4437c886b0d06 0x120c3108d0092bf 0x257c1a884630df2 0xb760d780f105ba)) (q (w 0x374c44c8cbf1165 0x233441a89551c2e 0x12dc25c84bd0a26 0x20044358c8d07f6) (w 0x22dc1b181af01e2 0xb8c17384bf0552 0xb72310c0f1191a 0xa7c4af42dd8972)))) (q (q (q (w 0x6bc20080f105ba 0xdd442f42dd81ba 0x226427284f506eb 0x43c03181f7031e) (w 0x1f2c0a78f51019e 0x23dc4b18835060a 0x68416e83090616 0x207420080f11002)) (q (w 0x12fc154895e85bb 0x9543ff82e51952 0x100407882dd19d6 0x1eaa16ec81d0c42) (w 0x13dc0b681fb12aa 0x23dc29e80010752 0x2004184881d0a62 0x228c15482e50342))) (q (q (w 0x25be08687aa8c43 0x161c4b8cb43120a 0x1c6c3848621034e 0xb6c41c8cab091a) (w 0xb943ab86cb0416 0x8c4b746218552 0x1a144b8885f004e 0x6024b7c71b0e12)) (q (w 0x39c4362815104be 0xe9c205868b09c2 0x17445a78b5f04fa 0x6a44b7844b0abe) (w 0xc3417286210aae 0x82410282db1072 0x1b8c44c82a90416 0x1a6c34185f508c2))))) (q (q (q (q (w 0x14f4451855709ca 0x5b414381fb1166 0xb14161817f01a2 0x68444c82db1072) (w 0x23dc1a4831505ca 0x1eac4aa83091002 0x816154830d05c6 0x5b429e82dd1145)) (q (w 0x20d418281f71236 0x23dc3d58955040a 0xaa418482e50342 0x816446881d1002) (w 0x306212fc1910401 0x19b2143c0f1097e 0x1a321d3c6290996 0x10c023462182ea))) (q (q (w 0x25be33c8b5c8cdb 0x307c306897b116d 0x212c3a484970566 0x4c75d890917fa) (w 0xedc1d684e91002 0x119c60f490988ce 0x8846e682b50c5a 0x20043088b9f184a)) (q (w 0x25c61a982f909d2 0x21fc3d58a951119 0x31a445b89711096 0x20d461187ca92ef) (w 0x3734078888d1212 0x25c41a987ab1096 0x25dc1e183c710fe 0x5843a08d629213)))) (q (q (q (w 0xc640758e3e8e83 0x22343d5848308fe 0x117c2348749003e 0x8ec20d84030e82) (w 0xeb4281895302da 0xedc1e3887f0226 0x2074400886b1156 0x187a3a0c90909d2)) (q (w 0x187e2748113075a 0x140a4b8c7411212 0x2ee24bbc3ab1c0a 0x2a5403988b70c1a) (w 0x223443f89130f12 0x5b44a989770f56 0x4c4258113075a 0x2424459874112e2))) (q (q (w 0x2b2a039c81d09d2 0x33e416647419406 0x2b6c342868d1213 0x1d2402985b892e3) (w 0xd0c60840538482 0x42c2f181108687 0xfbc54986ce8b73 0x178e6b784bd0972)) (q (w 0x1b3e2b48a171a89 0x136c4998127113d 0x49e25f849f10ca 0x173a432c4bf0c5d) (w 0x39c24bbc4d91c6a 0x20d44c0c77313be 0x13a476c49898a8e 0x172c415855b0a6a))))))) (q (q (q (q (q (q (w 0x14a24c7c26d17c6 0x14d427481131512 0x36240a780de9323 0x2a4c34686a90d4a) (w 0x15743258b8f0ba2 0x20aa06fc823105e 0x12dc1e480df1322 0x18ac1ab860d0ce6)) (q (w 0x84c2a388350faa 0x2e5c34640df904e 0x135c5498d890b72 0x24fc45f83c90ba2) (w 0x16542c98127097e 0x263c2c580df106e 0xc244c48297100e 0x20d44138823105e))) (q (q (w 0x37e3ca826d0a8e 0x3bc0758b9712e1 0x3a94753815307c2 0x23dc54588070ee6) (w 0x20bc3ea879501be 0x151c41a88271046 0x165c5f140df84da 0x1c1438486891b26)) (q (w 0x5e430c85010752 0x28cc0a0863f02e6 0x20620a0c3e70aba 0x13d423f8c9f03be) (w 0x13b42f485eb08ae 0x360c1f386310b7e 0x84e4678d890aba 0x77c088812f15b5)))) (q (q (q (w 0x1c2c482445782f2 0x36245a18c9f0b72 0x115c40c847e8a03 0x14042798df10bde) (w 0x362461d82131442 0xf9c6c18141104e 0x233c2ae8823105e 0x290c22b8aa48283)) (q (w 0xfbc55d85d11b82 0x30ec1fb868d0ebe 0x5e42ae8823105e 0x1742109c8cf1b12) (w 0x1f1c0ef86db1576 0x1c3c07583c9021e 0x362410983c1198a 0x233c2ae8823105e))) (q (q (w 0x3442109c1790282 0x140461d83c90f8e 0x84c5198df116d6 0x208c41781411b12) (w 0x242c41388cf0aba 0x2f8a0a0c7951052 0x2c12109c55d1152 0x101425284e1029e)) (q (w 0x15743258bc487ef 0x1574411882f07ee 0x5cc0bc858f1052 0x2d7c5a78a910426) (w 0x1e540a084e50aba 0x277c26d4141919e 0xfde0c487768427 0x23142b785c11a89))))) (q (q (q (q (w 0x127c25f86150f9e 0x2e0c38b875d094a 0xb6c411882f09be 0x127c25f86150a1a) (w 0x136c5748835094a 0x101641b890b097e 0x20a20c2ccd70309 0x10163ca8827080a)) (q (w 0x85222bc1c311ce 0x62c0fc8c65046a 0x70c64385371e3a 0x3c741fb8f30842b) (w 0x115c10a853d0a5e 0xc0c0e184050faa 0x20cc29c808e842b 0x201c20287d50282))) (q (q (w 0x14cc0474235842a 0x1dcc03b8c7c87ef 0x105448980df0336 0x5b448088290476) (w 0xeb4089850312a6 0x20cc2748547100e 0x10141fb80df8f2a 0x85411a882b0faa)) (q (w 0xecc2c18dc4842b 0xfde2548c208767 0x8d441585350429 0x8844bc868e842b) (w 0x25e40cb83b2846b 0x1f3a0cbc7d50c52 0x109426343b390e2 0x115e3078958880b)))) (q (q (q (w 0x1362297c0211cf9 0x5822c1c4a5122e 0x2884415459788d2 0x117403d815c8d1f) (w 0x19e43a58da682bb 0x12dc41384bf106e 0x52c270844709b6 0x20d42548e711066)) (q (w 0x1dcc3ca87b50a8e 0x33e455a46a982b2 0x139422180b30d0a 0x20ac1308ea51d4e) (w 0x1aa42a2853f100e 0x12a426d8e711066 0x20bc2a3883507c2 0x85441682db1046))) (q (q (w 0x5643b987950296 0x19ec71440b38f6a 0xa7422e8a468d53 0x184c4c28b308e13) (w 0x19e43578da7052a 0x12dc25f88370c1e 0x151c41a80b30faa 0x254426d474b91a6)) (q (w 0x20cc41388d30e96 0x98c18181d08e97 0x180c77c8d0900b2 0x85441b860f1cba) (w 0x4ee09d813d06b6 0x85409d83b3104d 0x16fc2a388350166 0x24c0cb413b8e96)))))) (q (q (q (q (q (w 0x504752882b0ee6 0x2d3a049c5ff100e 0x6240c0882b07ba 0x88c04981d7024a) (w 0x151c41a87d512f2 0x201a049c01f0bfe 0x2442e687731d4a 0x3f4301879b0126)) (q (w 0x50c63c80e701f6 0x854134835b105a 0x84a049c60f0b7e 0x1b1c049813d896e) (w 0x209c1d985e3106e 0x2cc411882f0276 0x1d2c2df8547106a 0x4f441a4093842a))) (q (q (w 0x123c056413b8a8e 0xad41c18c08815b 0xa24545829714fa 0x1f5403b80ad0526) (w 0x183c07d80fd0f36 0x51c41383b3106e 0x16fc059835b0276 0x8542a388350e96)) (q (w 0x151c41a80931302 0x24e3ca890b0e96 0x243a056c07904bd 0x184c315863d11ee) (w 0x20a2059c35d1b4e 0xac0f340938126 0xf444b7413b804a 0x14fc3ea8c690de2)))) (q (q (q (w 0xd8c17d8cea827b 0x6a43ca80f10ffe 0x208433c813d105a 0x1b6a09ec093100e) (w 0x24fc37c8639094a 0x17b4154859106a2 0xb9467582e70972 0x3c40d483b90ffe)) (q (w 0x20b429a861e8287 0x208c41783b70286 0x20ac09e88330c62 0x201c4108837104e) (w 0x14d406f41438126 0x50c7ab882d01bf 0x209c415813d0f2a 0x24c4038821106e))) (q (q (w 0x21a41d38dc4827b 0xf6c33c87d50c1a 0x349c3ca414386c6 0x2a9c2c5866f096e) (w 0x20841b18143105a 0x20cc33c88270126 0x201c414813d0282 0x22244a3413d906e)) (q (w 0x219425f897b1a4e 0x20bc0a087950f9e 0x209c25f85831046 0x50630a80931042) (w 0x35b422f87f71059 0x50e4138615112a 0x6a42ab81710d19 0x50c640894707de))))) (q (q (q (q (w 0x1f3c43288231066 0x12fc2c188bb053e 0x50441583ad0c2a 0x24c4108827024e) (w 0xeca0a1c807105e 0x20ac0a185bf01be 0x201c41381270282 0x20d4414813d105e)) (q (w 0x2a543ca40df8a8e 0x209c09ec0931042 0x50606f85451052 0x3c406ec0dd1219) (w 0x12fc0a0882d0f2a 0x24c4108829104e 0xecc29e813c8283 0x20a42a388350282))) (q (q (w 0x136209ec0df104e 0x50e2248141897a 0xd44274830d0d1d 0x183437d88330dd6) (w 0x20b43668d7f0a7a 0xedc1dc85eb0a62 0x232c0d0824d009e 0x323c3ff84850902)) (q (w 0x208425e879501e2 0x20dc06f81d70126 0x20a42a38835027a 0x5c606787b4827b) (w 0x37c0eb882319aa 0x43c33680210216 0x24c410879501e2 0xfbc0b8868c81bf)))) (q (q (q (w 0x8433680df089a 0x20bc60d810f0216 0x1e54078813d1046 0x20d404988211052) (w 0x53c1a240df8a8e 0x1e5441780df09aa 0x20d404988211052 0x20a43ca87fb0a8e)) (q (w 0x20a42a3883513be 0x1540ea4093904e 0x15040c581f90402 0x8a400540558522) (w 0x169a005c5c90b9e 0xac43ec40df81e2 0x8745d3413d9826 0x5c614c83410fbe))) (q (q (w 0x73a0cbc1a3124d 0x18342d284e90a66 0xa744d78d1a8347 0x278c04941cf84da) (w 0x75619c809283a3 0x5cc13a807f0461 0x24a03fc569142e 0x102c4c542138682)) (q (w 0x24c47d892e842b 0x8a619287e513c6 0x1fac3a080e100a5 0x200419c88f712d2) (w 0x20042a1894c80a7 0x3840de87488463 0xb4416a80091406 0x8c40d082e50542)))))))) (q (q (q (q (q (w 0xc1400287ab01e2 0x241c5c941bd831e 0xc1440089e309d6 0x43c0a687888463) (w 0x14f448d806300f6 0x23dc4f18bfe84bf 0x25540b681f70506 0x75c078888d05ba)) (q (w 0xc1400287ab1002 0xd9473382f284d3 0x212c15787eb0fc6 0x228c182880104d2) (w 0x14c4254269800a 0x14e002818f037a 0x1445b84bf1119 0x1e240a68e38837b))) (q (q (w 0x278c2758211019a 0x20043e587ab060a 0x6fc1184211800a 0x8440de4275838a) (w 0xa2600287ab0ffe 0xa4615787e305dd 0x84405281bd1dd9 0x1f2c085814d0f12)) (q (w 0x3c44f184eb019a 0x1eac40082911096 0x97c5a940a5800a 0x3244010814b070e) (w 0x1ffc14f8347009e 0x75c4358c8d090a 0x1eac078850d060a 0x19cc29e84ae8423)))) (q (q (q (w 0x6f430683610b66 0x90c1418211096e 0x212c052820f0432 0x1440082750522) (w 0x32a44af888c814b 0x33ac06f820505ce 0x68445181d70802 0x90c00287ab01e2)) (q (w 0xa2402980a504d2 0x14e05282690342 0x212c0dd81c10461 0x14052826900a6) (w 0xb3410d8b3880a7 0x35cc26f8ac51996 0x42c088806d00d6 0x22ac44684bf029e))) (q (q (w 0x1eac40e87cb10d6 0x190c45b8b3d019a 0x28a43a481cd1146 0x20044f18907055e) (w 0x399c53940a585fe 0x28a405281bd9096 0xabc17f880113c6 0x53c44640a59096)) (q (w 0x7363d587cb0216 0x22645a78bed06e9 0x8140d281bc840b 0x33406782d502da) (w 0xbfc17980e7039a 0x1eac42587cb055e 0x7360ac8c14837b 0x56409f42059cce))))) (q (q (q (q (w 0x1eac40e806d0f12 0x4fe03183591cce 0x1b409f81cd0f11 0x20740b6851b00c6) (w 0x4fe12c82630f56 0x29820e6c0e11725 0x964131813f040a 0x146c036878900c6)) (q (w 0x71c0e682d502da 0x20743d582ff055e 0xd6452888a3037a 0xabc17f881d014a) (w 0x2232052c87f1096 0x1f2c3d5887f1ea2 0x267446c413f819a 0x4fe052813f1002))) (q (q (w 0x6f63d58c4d10fd 0x29409f82a1068e 0x1dc22d8c7c827f 0xac44008a8b0112) (w 0x8164008c128113 0x1f409983130239 0xebc0a78077007a 0x33c24386850d6a)) (q (w 0x2d4c1658f51096a 0x21ac24e8205064a 0x3d40de801f0562 0x223475287890542) (w 0xf63d5887f01e2 0x22401e83af08ed 0x3c44468ea50f12 0x1824159874910fe)))) (q (w 0x140201ec7ab039a 0x1f627b84f5081a 0x1f42f784e51a61 0x3d440a780cf021e) (w 0x226443f888d01e2 0x1eac435801f034a 0xb540b682d316a6 0x44c1cd007a))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,2072663),(4,828761849185247365),(5,279807698249605407915045617680),(8,119860593524869),(9,127008962437301),(11,119860593524871),(13,119860593524883),(14,80273342496796),(16,17593863946245),(22,633898146602654621227401158792),(25,8412530502476195242009),(26,139100570279988),(27,8375677594009993519254),(29,76473265976266161054457892),(30,5111637692952415621184802785779753),(35,391843405627465735),(38,574467049602587974962543591449),(41,99517144727639),(42,596756620619618681836570779817),(43,69825297080375),(48,70126220505415531538866201),(55,885524789128048197636),(57,9298203975272126283900),(62,2048766032513090378855844898086930),(63,37782658546637556284629009),(66,495452587550908438),(68,5111637692952415418522269798293545),(71,9408924972660920082594),(73,1474612),(74,619044377030223157378940313765),(76,982950687764386498554651525143),(77,127007754363015),(78,68176633847836),(82,1135006623174983734),(83,1022417730861678724),(84,1153024870982262960),(85,4990062079387739507065241734529185),(86,8560320675682782093445),(87,17047003262),(89,5192928275057035387153390607769692),(91,563017030409265229),(95,999887088206897294),(96,8275532637455916043283586448203842),(97,1876131),(98,3726683684792017559557),(100,17046528094),(101,594281345004146879235148103814),(110,314467903397433403022699077654),(111,4685972942113311342617),(114,80273342496881),(121,14647106643980540108804),(122,391843407506776071),(123,1143967638042107932),(127,549493036447842323),(132,15503483006),(137,15504023716),(138,1076416939481702422),(143,139100771729555),(145,6442885141),(146,125909249368197),(147,38388006936217796607664180),(148,572025874367619093),(149,69827377635407),(154,88859848194340626935234600),(155,8560329682882506694825),(157,37936372719621),(158,66195699233426854108217489),(159,9298019301845659615356),(160,436899747228942415),(161,508960090381541455),(162,125351506649129),(164,8191210135129613820046),(173,184665178586120209),(174,1085493417566609553),(175,262472003489930288054682533909),(176,125908847050900),(177,9335097462319832539309),(178,67294743390343628106073905321132367893),(181,563017031214661709),(184,9335137969974447317154),(189,76473265976266161055375413),(192,10773132750418941878276),(193,10773348923201055662084),(194,2028404384167901171741917249060868),(201,727939572700690847966047551493),(203,247725470450524196),(205,810742502202318980),(206,1026915284316102788),(207,1026919682631049348),(209,77077913371533558110601384),(210,1031425481885761669),(217,99515802632216),(218,10847144912193109426215),(219,10847144907794660253702),(220,7181492262),(230,1135006621899997308),(231,72844311243101545267798041),(232,103915527094324),(233,1035927981128999046),(234,125906632122420),(244,8449554645594504405100),(247,62568921720526574835605640),(248,2150098843603716459575852614696964),(259,38085074302354262623354902),(262,1806001728584532012),(265,16980090932),(266,68727664648261),(267,14647210247115820941390),(269,56630687965263),(270,8412562077158187901096),(271,314467601055266492132563820548),(272,102266259734690),(274,29140346839060),(276,103915526471735),(282,631419243840500862888850063522),(283,9408979020804116955332),(284,65965089389670053909351535265074847765),(286,936860885364105361),(287,1966243),(288,100617059377302),(295,30239925592079),(301,1144014920800567422),(302,8486529186987659141144),(304,184665178854596613),(306,4685981960860659458085),(307,8707908163813708087502),(311,9408947493957323702462),(316,63475837468670134038831197),(323,38387195238940656766623769),(326,8892267488468502978696),(333,1153054011731288209),(335,51682885427219),(342,262462330902642123870004674578),(350,74356280566225577106915463),(351,3726683693039764267029),(358,1010193228122421062063626649629),(373,596756318056230483889422237864),(376,2072739),(377,855785096552431766),(380,132506655170733),(382,1031429330310701218),(390,33539064520726),(391,563000534513197081),(392,132505782591621),(396,391858250309730311),(397,846776247694688403),(398,571996610207115187458072174742),(399,131951194325124),(400,563017031214342189),(410,572019281995980887),(413,1148550411634647175),(414,5771796501),(417,9445881522745243009197),(425,132506655170765),(426,1153054011127603376),(427,140200551743650),(431,38085775481295445602713629),(434,105015642783906),(435,1148522920622260386),(436,9445881516149313994914),(437,508966138030661649),(438,9445881510650212442287),(441,1148557008704086178),(443,1436706559140151340),(444,30830818381368988665061396),(445,1769964135472398363),(446,508960089374457885),(447,463922444504342535),(450,391843405828792327),(457,80273342496835),(462,887298196832829572),(463,896305396087570564),(464,950348591616016516),(465,124804368744580),(467,1153061708849963198),(468,178125984538628),(472,127008962322565),(474,70126220757662195010773079),(478,1468229559387799623),(479,1468220762757849094),(480,1468229558850871302),(484,51682885181459),(485,126457663250566),(486,572019281593229374),(487,67627347927078),(489,4685981958108659130390),(490,3210048751038498021398),(492,4685981958111478079526),(493,17114734799),(495,131949919002691),(496,563003284902903825),(502,572010484829118496),(503,15053020595190753755202),(505,38388006967747942472499229),(506,120960373399685),(507,563003285104205849),(508,16913244367),(509,391851654649405465),(510,67625804152854),(511,2535581006038571652189612952322077),(512,463918594066161671),(514,311992929976338370548002816066),(515,563017031214809165),(519,269902968640626434001976442908),(523,4612194980714175078420),(524,132506520756388),(526,8275532635339816171544027934752785),(527,21103563479053892540940681052321808409),(531,4990069518815260242032003168616598),(536,38387453479846891496267846),(537,563012082741321796),(538,562979093835259945),(539,62127776047141),(540,1010196854899879905402200621122),(545,3800484196624749502471),(555,631416522429119541329473060934),(562,1751949738842415122),(567,238706724847099912),(568,982950687764323439362969903122),(570,307041169708493860410606764060),(573,37480722248663321169739820),(582,508967237811183693),(584,9408924967160140701858),(588,9445818437715709305001),(592,2535581007852144903101537122107421),(611,311992929976338370547801489474),(612,311992929939422362203222278210),(615,2292179711394285029385142635282476),(622,4685981958111276490793),(627,213861857525859),(629,815247201408401556),(637,828762948898201733),(639,572017632124526614),(640,215424538972176788076227665938),(656,67),(657,436900846270357521),(658,110621361578704934185582662),(661,1071984270166769830),(662,8412530541509596594201),(663,17614360255194815450199050153248342034),(676,8275485590898055752009130818682912),(681,2150158270771006118243477641109550),(682,127555698237603),(683,56630687752199),(684,56631426015279),(688,463926289976598566),(694,13429734148748914294828),(695,110621398517234025747955790),(696,13429788191944442740780),(700,563012082606710829),(702,9445818460806594298029),(703,563017030879158349),(704,9335137998565172445353),(705,563017030140936269),(706,571987392802971689),(707,1360489753617433827893051737927245455358763014),(708,1135039063399170220),(715,125908846542995),(719,1148557009375502524),(720,13503584177088541343790),(721,13503584176538181550126),(727,2150170653798176453410861072367660),(728,3726584609449915523078),(730,9335137996365947863209),(732,123615875086324776118198292),(733,1144046262788145326),(734,1144045712428351662),(738,15089995132187204485148),(742,1107986125593895081),(753,1010196855158174857030407831584),(766,76171182117838041390915780),(784,123615100264526885496700934),(791,69827377741871),(793,309521885527245581971005644829),(794,172884213875445636268416117091897860112430),(800,69826370822199),(801,140200014946439),(802,139098019905668),(803,12027772588649064611918),(804,14499438108649850052614),(805,68726725288027),(806,215420307215128157227577294852),(808,8855419053362740609158),(809,4612140932571314167849),(810,15089896067288852135955),(819,127558852305022),(822,47832446869511),(823,1153061708313116862),(824,125355601207437),(831,1751936540138848260),(832,436900847075696665),(833,1769950938648330244),(834,1787965337157812228),(835,238713322386694149),(836,1751958533056086060),(837,1823994134176776196),(838,1842008532686258180),(840,1143983582974058589),(842,3252489),(843,3318025),(844,3350793),(845,508963389520404559),(846,3219725),(848,3186959),(850,391835709247488007),(851,262474119405294048980687765580),(852,76473450277056119081025696),(853,2535563663694092707814497113546774),(854,3252503),(855,9408947495606255190178),(856,3350807),(857,3219739),(860,3318043),(861,3350811),(864,3219749),(865,3252517),(867,3350821),(868,3186983),(870,3252519),(871,572025878931587117),(873,3350823),(874,1769972931565568044),(875,14352044320389790793794),(876,1783483730447679532),(877,14499618272979467206722),(878,1819512527466643500),(879,1842030525603495980),(883,3285297),(885,609136625549358370994986082329),(886,14794766178158820032578),(888,1148550411634221218),(891,8560329696077518348423),(894,562979092895604761),(896,3350847),(897,262474118076930293647676858374),(899,29017208394613598147706884),(900,132501889753223),(902,3187015),(904,3252551),(905,6632662411320140293001569326694466),(907,14942340130748496445506),(908,1824007332880343058),(909,14610298737421724516418),(910,1787978535861379090),(911,1801489334743490578),(912,27204004155144888637243396),(916,9371513511720534704153),(917,3318097),(918,119860593524822),(919,224307217989731),(920,216060880781411),(921,3187055),(922,3219821),(923,2150187984959132326649424527958022),(924,74355690229880072573337762),(925,436891497200328721),(926,563012082607030308),(929,80273342496875),(930,42540468498610616544949466179185377464),(931,1026900988382969956),(932,1134987379439861884),(934,1143994578694602878),(935,3285357),(938,140204712779959),(941,80273342496854),(944,819735405523927094),(945,1035908187637710950),(946,80273342496792),(947,80273342496864),(950,4686036006804967399511),(951,657604719426961424),(956,2555860940669245102572236379209772),(959,563012082002665501),(962,463926292795170823),(967,9445881516150992003248),(979,319781964573900807),(983,8560329707622524969126),(989,12282306695),(995,68726725271643),(999,572025879535558743),(1001,1153022671489073213),(1003,901258736606720081170403000379),(1005,508929300431577105),(1006,1139543212245352610),(1008,631423775873361286408464285858),(1011,9408924946269285400736),(1014,436862909092601864),(1015,1148550408412930208),(1017,436862909226819592),(1018,3468379737510098706453),(1020,9408924967160140628130),(1022,33854018585804027250196524),(1023,423386197419933721),(1025,8275537588913694137928542201675842),(1030,626473528865958842727098843298),(1042,486444288650321940),(1048,15089733919008555704326),(1052,1491011),(1053,486444289657053225),(1059,1012666085185398941849200246788),(1064,454900949786730537),(1066,2150185501824502583400235148558340),(1068,2150098844208105591415721020260358),(1070,463924641380319239),(1071,56631627382820),(1072,563012081197621296),(1073,70126110077203803356389545),(1074,572025878663061551),(1076,1148550411634450594),(1078,77075810226508334890238102),(1085,441403896880578610),(1092,69827377619015),(1098,572025877991931983),(1099,140204713058509),(1103,38388006936216147407044636),(1104,1139543211641258146),(1110,1031438677770051719),(1112,675609216962428956),(1116,463924093772251215),(1117,69827377741886),(1118,486444289657118765),(1119,314474552821496191459587948569),(1120,463909248217456662),(1121,1416241616446957777358985134688689933623803908),(1122,2576175533086661015109635825705014),(1123,572025879736934462),(1124,67624126308374),(1125,51682885394454),(1126,34088551882774),(1128,314474552821496191456903405593),(1130,1148550411634589886),(1131,631424986791600399434116333730),(1132,12819202210),(1133,60480052568134),(1134,140204712886460),(1135,77077913186856835860447377),(1136,1148553160883421371),(1137,77078356138423477673042082),(1138,140204712886453),(1140,1148519072331612310),(1141,101708449775640),(1142,29139474259987),(1143,9445818437715709329577),(1144,101716972601368),(1145,144296839433610434885571216589253932892164),(1146,247727118711201797),(1148,30240126828564),(1149,12080300053),(1150,1153060608666992819),(1151,262470492037476332793191841836),(1153,21104030011616605038841566175724806188),(1154,178125984538633),(1155,103366442524819),(1156,67798659899040244571357978239244173341),(1158,423386197419933718),(1160,9408924972111030050985),(1161,508929300297359377),(1162,1044962122311065735),(1164,92367298945064),(1166,572025875844210733),(1167,69825498669118),(1168,1148519070989205558),(1169,572019281996005438),(1170,70126220757660545743331415),(1172,172884213794293714328713229763336450031660),(1173,1085468676608802952),(1174,563017030140600349),(1175,32989040254996),(1176,121504424476732),(1177,69827377725500),(1178,56629546967087),(1179,454896551270432809),(1180,127558718603428),(1181,574473998380395573308752715798),(1182,1134975279375261717),(1183,309519165997544756919495245870),(1184,68725651243059),(1185,572010484829143110),(1186,13540387581146570522690),(1187,2271904730338006202848682145497134),(1188,34088551882790),(1189,1182079708640177267210661022146486275846348806),(1190,8560320674033044865186),(1191,9297807599672186118169),(1193,76171182117838041390874820),(1195,454892702644117542),(1197,38387195225429858958237718),(1198,725148265993601048),(1200,563012082606932016),(1201,32989040255012),(1202,139646433239073),(1203,563012082606768164),(1205,1139538264443338957),(1206,463926291520200745),(1207,9408924972660920287408),(1208,1260136399559208892119734373530681077569470468),(1209,1153025970023956541),(1210,391847256132993049),(1211,5172633493306766826251792895574064),(1213,4685909891719534927897),(1214,30240126844950),(1215,563017031214399533),(1217,114905475416096),(1219,184665178586136593),(1222,9445872477061671829664),(1225,495452588020785190),(1226,9408965512754617892927),(1227,4612194984565687418948),(1228,60480052420678),(1229,9408947493954839863391),(1231,140203907317905),(1233,69825297104947),(1234,391858252256043033),(1237,9408965512754617868478),(1238,122602056810528),(1241,855787295642878097),(1244,10805231632),(1245,238708374114467845),(1250,10773132750418941878293),(1251,563000534983155732),(1252,98410317651988),(1253,562979093835128857),(1254,562980193548083225),(1255,572010485164728400),(1257,238708374383042582),(1258,572010484829044787),(1259,572025878662783005),(1261,1144006670839177256),(1264,67626274054214),(1265,103915996954786),(1267,572024230469419055),(1269,52780115107861),(1271,4612194980714644938793),(1272,9445818464106941358256),(1273,495452589698629654),(1274,1153022671824634001),(1278,572024230469492830),(1281,103915996954748),(1282,60480052568102),(1283,69826370846779),(1285,55617266090229096805867612),(1286,1144046262788087982),(1287,314470321470415540720478142508),(1288,262473513614020486333089488900),(1293,140204713033911),(1294,67627347927110),(1295,69827377872990),(1298,32989308690452),(1299,1765480327390117934),(1300,846777897163571333),(1301,51683154124822),(1304,9664471073),(1305,563009333827960868),(1306,1148519072331612326),(1307,633902075796053850299794063534),(1309,572025879736934494),(1310,1022420481855627428),(1311,1022418282630906004),(1313,69827377856604),(1316,8449437547608159715461),(1317,1639378441399312433),(1318,77380661434325732129390767),(1320,8523251547150365376687),(1322,55617339886213690410459230),(1323,572019282331623472),(1326,140204712960173),(1328,140200014946454),(1330,1153054008510218385),(1334,139100905914530),(1335,508960090381459488),(1336,9445881518900173586611),(1338,69827377872958),(1339,1107989974287311011),(1343,1080994217999442085),(1345,2150190453584585897409895756611588),(1350,14647012062339038109700),(1352,508963389318750249),(1353,123314603042287727034376258),(1354,70126220505421030774726681),(1355,69826371133531),(1356,8275537589216073184804686313168962),(1359,563012082607079492),(1360,138553766846531),(1362,572025879736918076),(1363,495452590638030889),(1365,140754603065439),(1367,15053034108739421585474),(1370,25994340335139282386731012),(1371,307042076661112988414421516332),(1372,32038784983802034472189980),(1373,68726255394893),(1374,69825095983126),(1376,34088551653395),(1378,572010485097168925),(1381,103366375415972),(1386,1040360653732487192),(1388,53332085579801),(1392,454893802491289620),(1393,9445813930817076723728),(1394,463924642386993193),(1395,463926291654434857),(1396,139103724535895),(1397,14942159953224739758086),(1398,572019281996062790),(1399,69822679752751),(1406,1107989974220185750),(1407,7584178256),(1409,4501496501875354517541),(1411,69827176046639),(1412,76171181919654915889037472),(1413,4649056922774018572332),(1414,441397847553171511),(1415,1134975282328117273),(1417,8389484636),(1420,802217790180640615974389973017),(1421,68725651243067),(1422,68725651234845),(1423,68725987057750),(1424,140204713017532),(1426,81915763957768),(1433,33853833920188962826453008),(1434,486444287844851717),(1435,262472305868950137102397882384),(1436,277330608654923736974124138512),(1437,72539681652918763341316112),(1438,103366375415956),(1440,37480832969660160073408558),(1441,342311506240749574),(1442,3579060193706555678737),(1447,59380540940324),(1448,463924644199129120),(1449,103915996545052),(1450,139100503318676),(1453,68726255132717),(1455,59380540940356),(1456,1153061709319864501),(1457,139100503318692),(1459,9445881487010645278889),(1461,55531578957860),(1463,563003286043729945),(1466,8523702366),(1470,141295700902000),(1472,8892375587506359509128),(1473,572024229395554336),(1475,563009333827764284),(1476,122408425186410819356295234),(1477,108312969494662),(1479,454889953395154949),(1483,26391030702085),(1485,2271899778577775274351287710793772),(1487,8892375605650314944687),(1488,119688342092277903713206338),(1489,906210194089666827543604756526),(1490,1148557009375109293),(1491,132503634845858),(1493,463901001746030614),(1494,1080932637562642525),(1495,99515802632220),(1496,218258158952452),(1498,486444291670548557),(1505,633902378359595188227398795426),(1506,32039854985043497856811012),(1507,756673463385301032),(1510,144296838723706290810476723457673614475268),(1511,56631426162767),(1515,88255311515560969450618884),(1517,454892702778163205),(1520,126458804101254),(1521,563012083211083824),(1523,563012082606833724),(1524,1044961020786016365),(1526,463893304023654407),(1527,1148557009711120574),(1529,508960090381090833),(1531,2990417),(1532,68915560935102388437680260),(1534,120960977502356),(1536,572025879736918108),(1537,1139543212379906212),(1538,824251100920053800),(1539,815243901531111464),(1545,7010609527006506008721),(1547,1035925232349929606),(1549,563003285842878496),(1550,5839020087),(1551,9224480049372071608498),(1553,436878302859436054),(1554,1108018014988288207),(1555,549493036112338997),(1556,67074706038837),(1557,9445881516150320775343),(1560,69825498636355),(1561,5839020054),(1562,55529833930793),(1563,70126147096801536703266948),(1564,56629345574953),(1565,47833453633555),(1566,33539064520742),(1568,1153061699789250623),(1569,56628540219439),(1570,14647165178680061501444),(1571,129757943210148),(1572,8523538499),(1573,6308945987),(1575,68726724984891),(1576,508960090515251217),(1577,8523251547150365376678),(1578,114905475432540),(1581,1153061706366836926),(1584,391843405828882440),(1588,1148550411634647238),(1589,1148557009375502556),(1592,609123930094064850460490506260),(1594,262474118076966323544475885574),(1599,9408924972660920205478),(1600,2576128490155799620174094440783916),(1602,88859848212345678522023942),(1603,1040457421293019305),(1604,119860593524760),(1606,423386197889835030),(1608,252559716987521837668862312452),(1609,563017029805056045),(1610,563000534513369133),(1611,391858251249369095),(1617,7748515297857360601148),(1620,47832447107091),(1622,436899746758762513),(1623,563009333559263261),(1625,1134986277444886544),(1628,53332421533776),(1629,62127776063527),(1630,2515298598550835422096582739853378),(1631,2292162378722577750530310229311524),(1632,69826371084375),(1635,2576128491667288936085707345477676),(1636,124809335308436),(1637,53332622811168),(1638,262463237744553761983627837444),(1640,1026913079789002789),(1641,8892402627796626940069),(1642,19948751844240868136501252),(1644,2028404386586195586886435954900998),(1645,262460819745340580137078677510),(1646,119860593524832),(1652,60480052158502),(1653,495452587550883862),(1654,572013781216305199),(1655,454892702778335252),(1658,572024230469533775),(1660,119687567288493311217205314),(1661,77078245444448234050519202),(1662,990907379897245829),(1663,391847256133115929),(1665,2576128492272046993798198600974340),(1666,572025878663061566),(1667,1148550411634647206),(1669,283753167957860360),(1670,262460819671553603842240454660),(1671,1112492474403037348),(1673,1112492474403037317),(1674,463904850171043881),(1675,436899746758729745),(1676,562982392705753108),(1677,463901001410486280),(1678,1085497267938148548),(1682,2804215876716876439558),(1683,3800452665381587591193),(1684,463904850170945558),(1686,423386197420032007),(1688,252569087675446006927650267140),(1695,279808000370424893023302664236),(1697,4612194981816908029993),(1698,69827377856572),(1700,252559717282696764445979361284),(1701,1010193228196248572405989523504),(1702,21104030009139818081447655068085469228),(1704,37480611392548597035008028),(1707,279807395833728110513388732462),(1708,144296838723706290810587421937615168020501),(1709,563003286044237904),(1711,1062975421309026341),(1712,2150098843603716468584700197396484),(1715,74357424264358147300638888),(1716,17614096554156082120614521895129235460),(1717,68723436593188),(1718,572024229798355023),(1720,1153061704957362352),(1721,15089828501747556081668),(1723,68726724976693),(1725,9076626847213796294806),(1727,1148550411634393254),(1728,2068969203979667413389927084244996),(1729,62129655373895),(1731,21103644531929143198848045331077283846),(1732,391835709717291015),(1734,69825297096763),(1736,1153061709319880887),(1737,14610330271413866733609),(1739,1139543212245418148),(1744,68726725247027),(1745,238715522013962260),(1746,495452588557590569),(1751,1112518865903722692),(1752,1085497268072390852),(1755,98530332310453589293457414),(1756,1031448572636012581),(1757,16912310364),(1759,101716972716056),(1763,855785096552431751),(1764,69827377356839),(1766,1135026966690889852),(1768,10804756496),(1770,141304357847136),(1773,6973693518111164391586),(1775,1085493417432424617),(1778,77077913330979720920457388),(1779,1153061708514443439),(1780,4612194985664661921840),(1783,563000534983155748),(1784,563012082606833700),(1785,77380660758732454125559833),(1786,1040457421158785193),(1787,1148519072331612183),(1788,6494042131851214160008),(1789,144128933447737351),(1791,1031427681043259561),(1792,140200014946327),(1795,508963388110798895),(1803,1031423831812882568),(1804,8892159406476096503943),(1805,100615448461408),(1806,824241753930367000),(1807,572024230469156911),(1808,572019282331172911),(1810,722987208043732522256977526788),(1814,628947897750361596845895303334),(1817,9076649365212134449314),(1819,74357830281905344559308966),(1820,391843406298685460),(1822,572024780225306694),(1823,2150175607069896720337864199553028),(1824,572024230469533743),(1827,572013783364001814),(1828,508963389318815791),(1829,172884213794315999365151217887529065201710),(1830,62129655373872),(1833,418872699906048006),(1840,1112516666678870180),(1841,463924642386616327),(1842,1035927981732978822),(1843,1135007721545826428),(1844,97314363261008),(1845,4649056922774018555943),(1847,20937491084450417059085756914458632214),(1848,508960090381033489),(1850,1044949475913162761),(1854,262474421489161483201370275844),(1856,123615875086315979421130761),(1859,37480611392548597034950684),(1860,37480611401557445557133340),(1864,574473699137772625689243287697),(1865,495452589698260999),(1870,1148557008569884834),(1872,9445881522749001294014),(1874,436871705521209361),(1875,436871705521192977),(1876,454896551404675113),(1878,2150098844208105591414070947512326),(1884,454892702778236933),(1885,1044961022799421573),(1889,572019281996046430),(1898,3209981195944173215769),(1902,932333093527847048),(1903,633902378470275652120437309614),(1906,9408843893572164190248),(1907,20605326116852563957543899932555493420),(1908,125909315928160),(1913,9408884439714383716527),(1917,38387564236863727164506116),(1918,508967235126427693),(1919,2150187984958800258231751212867623),(1921,311994441502579288907440308268),(1922,238718270792957957),(1932,124809201172684),(1935,33551602663466231138934790),(1942,1067408640581115924),(1943,950363987329343654),(1950,4095636590559383044100),(1953,79171347030040),(1955,980480551227301170646341804054),(1960,3579060193705750372372),(1963,3800421130838347161625),(1964,65894242622850078675615876),(1968,126450683093025),(1973,152464114477142015958780054168560415612934)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2741022 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25d41a882a905c9 0x120469884bf0352 0x1ca099c06b01e2 0x11e409940738a6a) (w 0x4ce57587ff0dfe 0x10047ab810f0216 0x3c403988a30352 0x21ac446887f029e)) (q (w 0x2fe405887ab103a 0x90c5a980890e92 0x4fc01e82d31406 0xf60e6881d014a) (w 0x42c12a80cf0265 0x3d5c4ba8ceb021e 0x53c078886b0352 0x76c03e4089911a))) (q (q (w 0xa8403ec5ef05ca 0x3340678bf91a62 0x2264087810b00d6 0x53c04488a300e6) (w 0x3c440e886b111a 0x3401f887f0f56 0xf63e580a5007a 0x222014c0291789)) (q (w 0x1f2044c87f0802 0x1ac0678d310be6 0x1cc44c810f0216 0x3c4451888d029e) (w 0x2074435887f0112 0x1ce3e580a50f56 0x10bc47f8e1f1735 0x27f203ec8bb0cc2)))) (q (q (q (w 0x225435340899c7a 0x33416a40a5897e 0x4fe1128b328267 0x15b20deca8d1741) (w 0x1d4c35e8155089a 0xb20aac6df0d12 0xa642f38a3707c6 0x736198878c805b)) (q (w 0x361c47c810303c5 0x2eac1a480e901da 0x95a081c1a91292 0x93c2cd81af1886) (w 0x23d454642058696 0x8c6002887c8423 0xd4212fcaef04ad 0x39f437f80d91a32))) (q (q (w 0x11841dc85830e2e 0x12041e484850bd6 0x3c417281af19fe 0xca458d42638546) (w 0x9d60bb86aa84d3 0xb8c186824d1d0d 0x35b447f428985ca 0x261c40d4291840a)) (q (w 0xb94126835e8527 0x18e46d0863f1192 0x12fc59d82b18812 0x2dbc2708c1b097a) (w 0x229c5d687c9029e 0x1445987a901e2 0x38fa165c88b10fa 0x1f245b782d3819e))))) (q (q (q (q (w 0x43c0858021070a 0x229c165815307c2 0x22cc3d480f110ce 0xb2e445887d000a) (w 0xb6216ec8d11165 0xd0459088e514fe 0xbbe6ed894c85c7 0x272c19884a91281)) (q (w 0xce615b831e85f7 0x24c1a2c2fb0f91 0x8c611888b286eb 0x23a404982a11396) (w 0x12fc16e438394c2 0xb76453887d000a 0xb743e489d70461 0x22ca118c7c9116a))) (q (q (w 0xe0c11842dd800a 0x22ca118c8490f92 0x8c44454345868a 0x19c46fc42318f52) (w 0x28a416a89e30702 0x2b8c03b80e3034a 0x13ec40d8ea50f0e 0xdd43d4823f055e)) (q (w 0x1de00288b30f52 0xbec04984fb0525 0x52c3e481590f0e 0xc7c00288b300ee) (w 0x39c07e80fb10fa 0x222c42487a90462 0x21f4002834480ef 0x1dc17f80930f52)))) (q (q (q (w 0x1de16588491116 0x3fa118c2ff0125 0xa542be40ff854e 0xc0c2a285548527) (w 0xb2e2488092852b 0x27221a2c3031255 0xc0c4774375864a 0xe0e37c834c8703)) (q (w 0x35141d9c22d0591 0x52c4d643dd865e 0xc0c33c87ef0166 0xbbe1778dfe8167) (w 0xcac50782171741 0x138449980b70666 0x213c43b887509ca 0x130425d84bf0c2a))) (q (q (w 0x151414a813705de 0x12fc43c814f05fe 0x114c5fb856c816f 0x138475381378812) (w 0xccc59e80cd1486 0xcc31e84ed064a 0x12fc26080b713b6 0x24c03b814f0d02)) (q (w 0x1ef205bc6150cae 0x1f1445f4217897e 0x32ca05bc0b7042e 0x2cf460980cd1d4e) (w 0x8761ad82ff043a 0x1ba40a98281171d 0x161c38b8501178a 0xab4272837f1ada)))))) (q (q (q (q (q (w 0x18ec52885690f86 0x219410e832513c6 0x1ecc3e088bb0792 0x1ef43e287b90f62) (w 0x185415782ff05b6 0x2dc24f84a9094a 0x90210ec09306b6 0x2ebc00e84eb01f6)) (q (w 0xbfc14a87bb0012 0x1f5c1a64009855e 0x35b438b86ff0ea2 0x1ee43e188bb10ca) (w 0x13b400987bd0f8a 0x129430a82db043a 0x2dc2548009093e 0x12a410b80770126))) (q (q (w 0x1d470c4009816e 0x21fc029803c816f 0x24c00482ff007b 0x14e25f879c8013) (w 0x49c52185831251 0x185449983330656 0x14c3ce821d8952 0x1eac3cc87a50f1a)) (q (w 0x24c40b040098012 0xb541928e33033a 0x1d9c06380bd120e 0x1fa439c805b05fe) (w 0x2f1427b4053855e 0x12ac25184e51c8e 0x2944499816d110a 0xc944f182d51106)))) (q (q (q (w 0x7c51480e3034a 0x214c17f87bf00a6 0xd940738615110e 0x14e43982af0fd2) (w 0x14c19f8a291c35 0x386a029c2af05fe 0x58202dc2ff1a26 0x2fe449980c7893a)) (q (w 0xebc0718ca2833b 0x17ec02d83251c36 0x1d9a029c09300a6 0x12741fa819d01c2) (w 0x17ec17981c70c7a 0x278c6bd83650482 0xabc17f8325067e 0x1df202dc6150fd2))) (q (q (w 0x784036826d1366 0xd6c17981a103c6 0x241c3b380b71022 0x2de17f8d0f02da) (w 0x16c05b835b15f9 0x1e7c029805b1452 0xbfc03b8009111a 0x305a004c093055e)) (q (w 0x14e1c484990de2 0x1f9c248813914c1 0xbfc3f4888f00b7 0x59c17f805a816f) (w 0x1b6c2b586d480b7 0x147421585a10eae 0x2c742f486170a32 0x2294254863f0c7a))))) (q (q (q (q (w 0x22bc43788b70f9a 0xd941218a5100b6 0xbfc0d0816713c6 0xcfc19280b7055e) (w 0x42c057813280b7 0xbfc51a87ad029e 0xd9417980e7055e 0x16c51a88050f9a)) (q (w 0x2dc15782ff067e 0x16c0578aca80b7 0x29dc02940b780ee 0xd7433c8643146a) (w 0x2402d80b70c1e 0x24c15782ff00ee 0xd040b880a88013 0xbfc00480350cf6))) (q (q (w 0x11d2004c0770126 0x1443b40359996 0x16e002887280a7 0x3a9c054c40d1a49) (w 0x1dec4b68bed169e 0x203c43a8cd10f3a 0x2de029805b000a 0xd6c1c0800914ca)) (q (w 0x4ce03b87dd0cf6 0x21d432788fb1e59 0x19ec1c087dd101e 0x33720b8c2bb15d2) (w 0x12740a585e71306 0x2e9c354857b0526 0x189440688a1184a 0x18440b885ff0c4e)))) (q (q (q (w 0xd6c00481330a72 0x2aa099c0770cf6 0x2e7c2d481c90c0e 0x2092055c5390c22) (w 0xaec407887511f6 0x240ac80b682e3 0xa2c10c86a90156 0x19ec1ad83810266)) (q (w 0x3ab205bc0770fba 0x35c4e981110086 0x220c40987c1029e 0x2d0a099c8571126) (w 0x13d43e1840d17da 0xb242f882a701ae 0x6760bb893710a2 0x35c22180c510a9))) (q (q (w 0x20543d984e5029e 0x71e0ce88171016 0x4cc0e3819d1021 0x4ce5368243064a) (w 0x2ba42ef855b02e1 0x4cc0b8c5390b52 0x29b4145867b0576 0x19ec15d81708267)) (q (w 0x29b412e81718516 0x2d040d581e0833b 0x24dc20682a50b62 0x1e843d1817710a2) (w 0x1443a41c78f26 0x5c40e3819c8393 0x90c19286310266 0x2403b80b714da))))))) (q (q (q (q (q (q (w 0x1ef4036846e8267 0x1e7440781718ef6 0x15cc2f3845d000a 0x19ec00481330a7e) (w 0x1dc05b8a6d0516 0x2ac2b9802c8267 0xc0c2a2898d10c6 0x2dc536828b0266)) (q (w 0x1dc33d80090576 0x2412016c2f106b6 0x2d3c42f80ab881a 0x4ce2528d4c816f) (w 0x22ec0cec6d50705 0x35a20e3c4bf10ca 0x34466c421981b2 0x2dbc3db4241858a))) (q (q (w 0xa064f388fe84bb 0x178a145c68d0bc5 0xd741a142938b72 0xce019809285df) (w 0x1e32178c35b1b8d 0xcc43df43338952 0xc6e159831a8683 0x265a1a1c4b91455)) (q (w 0x5640a343818aba 0x137c2448474828f 0xebe0088f588707 0x19421fac1a10fb5) (w 0x14b4439440d802e 0x103600d840c8887 0x1a12226c9671105 0x12e46ad445b9582)))) (q (q (q (w 0xebe00b83ae88ef 0x1032244c593127d 0x15a206c4b10966 0x272c3de448f9742) (w 0x2a34466449990fe 0x13ae0d08c7e895f 0x1b6227dc0d10215 0x20e421a892f0472)) (q (w 0xb42280c2a305b6 0x1c6a28dc195067e 0x325c3428cd90ace 0x17ac30b80d301b6) (w 0x325431e892f0c7e 0x3352296c2a30662 0x39c406780d5008e 0x12a4078814f021e))) (q (q (w 0x18f42f588b8808f 0x14c625483310a5a 0x14b431e842313c1 0x2aac62a44238662) (w 0x1f442d286f112de 0x33c73e45338cf2 0x3c47a88df30042 0x1dc40a883e10f26)) (q (w 0x12e461589e314ca 0x19e41b187d1096e 0x205c48c85310126 0x2dbc3c945319016) (w 0x14ca298c9190a62 0x12a429888150a72 0x3d42298c80f1232 0x14c440d8793008e))))) (q (q (q (q (w 0x207c405880f1232 0x14c664a8e6a808f 0x1eca13cc2790125 0x2f1c40e4047808e) (w 0x1506002880e8a67 0x133477245338a66 0x155651480928a8f 0x206c5248a0b1025)) (q (w 0x29842488c07180a 0x24c17f8643055e 0x150425b881d05f6 0x1f443c9814f09b6) (w 0x11c3d985331012 0x309a023c811103e 0x71c272812708c2 0x160c2b487fd11fe))) (q (q (w 0x21943e786151486 0x552093c9331b1a 0x21946c6812713ae 0x290c11789cf09b6) (w 0x87444f41279266 0x23c40494127824e 0x22ec64088c482ab 0xbfe48c880e838f)) (q (w 0x1e4c4ed8b6f0f65 0x11e40880470cae 0x101c262834b0c69 0x330450f8a750c82) (w 0x11c17f44918c2a 0xbfe09987ce808f 0xfba159c2b30125 0x2c1c2e74533880e)))) (q (q (q (w 0x2a9412045418b2a 0x18541908329054a 0x15b600288aa8ad7 0x15f677d8179197d) (w 0x295a1bdc37b0d25 0x61c0494587845a 0xb461688092830f 0x24a16ac2d50125)) (q (w 0xb5c049433f867e 0xb6616c809285af 0x24a070c0e10125 0xb3c04940e381c6) (w 0xc161828092859f 0x24a0c6c18d0125 0xabc04943018602 0x63e0c78092855f))) (q (q (w 0x24a0cac1950125 0xaec18341998332 0x66e15d819a860f 0x24a0cfc2bb033d) (w 0x28f404945a194c2 0x16a651f80928b4f 0x24a2efcafd0125 0x2d8c049460396aa)) (q (w 0x187e5d280928c13 0x24a312cacb0125 0x2ebc049462791ca 0x18d64fa80928c57) (w 0x30da327c7e70125 0x359c04946518576 0x1a3e67e80928ce3 0x24a349ca0b0125)))))) (q (q (q (q (q (w 0x379404946a79b7e 0x1aae47180928d53 0x24a37fce330125 0x380404947419c2e) (w 0x1d766fa80928e97 0x24a0b1c1630125 0x25404947719d76 0x1dce15d8ae8812b)) (q (w 0x24a3bbc9070125 0x4c04946438c86 0xbf617e80928027 0x24a15dc2bb05d5) (w 0x6cc04940cb8196 0x6960d280928367 0x24a175c7390125 0x4f4049403d807a))) (q (q (w 0xc6e18d8092827b 0x24a39ccb610125 0xb8c049407380e6 0x110e221809285c7) (w 0xe82049c51b0125 0x43204dc4690136 0x3ec3ad451b951a 0x4a408740fd81fa)) (q (w 0x142666485088253 0xa8c17285851ac1 0x1e5606c8f048f0f 0xb123c3c3490f0d) (w 0x25223cdc325067a 0x1e1e0ba816f0f0e 0x1f1c1858b070aa5 0x29d46a28cf50b96)))) (q (q (q (w 0x1ec630a8407143e 0x1362296c4a90a59 0x154429684bd0846 0xb6c41c84a90c7a) (w 0xc9416b44238662 0x1ed619289668a5b 0x141a11ec23d03a1 0x8c50845a98b52)) (q (w 0xa8c17282c7035e 0x1f4619889c68f93 0x1f56486893b0909 0x6a43ebc0df19d5) (w 0x18432e87d48fb3 0x1f3c24847db81e2 0x2c740158d0c8923 0x1f762ae8a330702))) (q (q (w 0x4043428ccb0e35 0x1444647df81b2 0xca3f3c8730fc7 0x19dc17747eb8026) (w 0xeac2ba8d1c85df 0x209405584f68757 0x213c153868d0e16 0x5dc67785f1008a)) (q (w 0x79c09d880f12ae 0x5dc67785f109ee 0x19e45b340ab901e 0x8ec0cd413b8532) (w 0x1fde5f6868a8aeb 0x1fee2a1818f0a15 0x95612882551291 0xcb6193832d1ac1))))) (q (q (q (q (w 0x19e418281d11ae1 0x2a442f48018532 0x2a627284f511f2 0x28c050814d010d) (w 0x191c1f38bcf085a 0x1ba434f871504fe 0x2c434586850d1a 0x1ec03a877b0eb6)) (q (w 0x5fc0fd806300f2 0x2004054816d02fa 0x6840d781b10a8a 0x1f942728a0511b6) (w 0x75c3ce883d109e 0x21dc2d6858b0532 0x1262043c87d0b4a 0x1e7443e82290b3e))) (q (q (w 0x882050c83d0546 0x28418281d500aa 0x16942d6808710ea 0x148a02ac87d0fca) (w 0xa6c2f2877b088e 0x132c39640878a8a 0x19bc25b80868147 0xa6402a887306c6)) (q (w 0x1563ce887d0cf2 0x2c6183879b0711 0x2c20eac53f0885 0x20f433c81d50546) (w 0x19e42f283630f3a 0x316c22c80a28163 0x28e33c83630cde 0x1f9437881cf10ed)))) (q (q (q (w 0x2c20e7c80f107a 0x28e3ce81cf0146 0x1dec130806d0309 0xe344cf814b0f7a) (w 0x2a9c43a80a103a2 0x33ac07680e906c6 0x16942d688770352 0x203c0e780a30b16)) (q (w 0x213c3f2883d00aa 0x1563ce887d0cf2 0x21fc050c2fb0f79 0x28a058c59f0147) (w 0x2c4051c7e514da 0x77405540b18f3a 0x21d4502833d0222 0x28c1c6814b0162))) (q (q (w 0x162c2d288770ce2 0x203c307835d0cf2 0x28433840ab8f3a 0x1faa058c60f06ba) (w 0x2fbc43f80b10142 0x203c307835d0156 0x5c433840ab8f3a 0x1f9405586f1053a)) (q (w 0x203c439860f06ba 0x2dbc3de40ab8f3a 0x30ac3ce8873096e 0xd7443e86790156) (w 0x2ac2d68d9110fe 0x2ae02a887d0cf2 0x28c2d68a710b99 0x21cc055813b0dfe)))))))) (q (q (q (q (q (q (q (w 0x1f9402a835d0c1e 0x1563ce887d0cf2 0x212a051c5ed0c75 0x1f42055c7b70662) (w 0x9c470340b18952 0x1ef4058887e8277 0x113c656417190e6 0x3c642b98266830b)) (q (w 0xbec3ce41cf896a 0x18fa0eac7bd10fe 0x345c3b542298662 0xd4c1e542678f1a) (w 0x1154456427f87e2 0x11a41d786510742 0xa6e29f83ad0186 0x13821c6c14b0721))) (q (q (w 0x117451843919462 0x10b619987aa87e3 0x1e24221c15b1039 0x444036876a8933) (w 0x33424c82fb0f66 0x10b424e846702c2 0x111c22e839107e2 0x24e42ba85028933)) (q (w 0xeb424c83111e32 0x126622a84590a7e 0x6c6e683a104f1 0x115422c8311002e) (w 0x1e340ad87b284f3 0x12a422187aa82b7 0x2ff40668cb302b6 0x12741f8849904f2)))) (q (q (q (w 0x111c1d680c30722 0x2c940b0415b88ba 0x181403684b102a6 0x1e74407872d0ef6) (w 0x56c2b980050a06 0x116422e853f075a 0x1f4c6a2415b88aa 0x1eac54a884a84f3)) (q (w 0x23e441e431190fe 0x58426f80cd097e 0x290c13c849d0296 0x26c29581eb0622) (w 0x15cc2ed85d50bb2 0xec40b680af0ab6 0x44c6348db1190e 0x14fc1d680c30eba))) (q (q (w 0x26e0ad83d1088e 0x111c10b838d09bd 0xc944eb85d90bb6 0x71a0f5c55b1a8a) (w 0x195c04380c9112a 0x12fc181883c842f 0x23ac16385f3042e 0x58406688f903d6)) (q (w 0x1274252849f065e 0x14840eb8a431a8a 0x156c0ad818f02da 0x7ae2ec85d50bb6) (w 0x3343c083dd0265 0x127426f8cc902a6 0x1ef44e784bf0f9e 0x275c3c689d71ad6))))) (q (q (q (q (w 0x111c29f81eb0a06 0x148404d83ad08ba 0x7ae0ad818f02da 0x19e41b1897312c5) (w 0x36ba10bc8eb12ba 0x19e433786af0baa 0x1e04131877484f3 0x12dc26f81530f06)) (q (w 0x111c1b1830304f2 0xc462df80551bbe 0x31e6f780cd018d 0x30c0f98311042d) (w 0x75c22e84470a7e 0x5b4290809b075a 0x7ac057815b031e 0x31e06382c883e7))) (q (q (w 0xc9433c836311dd 0x56c0c7816d018e 0x31e0f981eb015e 0x19a425b8a3109bd) (w 0x1ef471c87b683d7 0x33427084a9085a 0x7ce31881611462 0x1274521896509c1)) (q (w 0x99a0f9c30103e6 0x1eb210bc49d0452 0x290c270878b02a6 0x1ffc0a987748453) (w 0xa8c1484087810e 0x1eb43cb861507ba 0x134c06480870f46 0x3dc0ea4087894a)))) (q (q (q (w 0x137c18180868193 0x33405882290192 0x7cc6bb821702c2 0x7ec10081a103d6) (w 0x176c2ea85d9090e 0x142c2ff8f190ab6 0x14840638e611272 0x1174223853f0c62)) (q (w 0x56c1f1845508b2 0x1eaa043c09b075a 0x12c40e7409b929e 0x1e740a9877a818f) (w 0x140a064c09b000a 0x15cc6cb87fb02f6 0x9e207bc53f075a 0x21fc25f88b706ae))) (q (q (w 0x137c24e84b701ee 0x111c29f80c309c2 0x3241d6815b1bbe 0xeba043c45d010e) (w 0x20fa064c46908ce 0x5b43b388f90382 0xa644958201015a 0xca43e440f78a7e)) (q (w 0x24bc47c8c610456 0xc0c41f80f106f2 0xf8c276812301ee 0x22340eb879f110e) (w 0x324043887300b6 0x30c3a0845908aa 0x2441f40f787c6 0x53408780f10247)))))) (q (q (q (q (q (w 0x21cc2df87bf00da 0x1e7c408845d0efa 0x116422a80c9010e 0x56c23787be82b7) (w 0x1df43cf881100da 0x1154064808708ba 0xc0c100415b88b2 0x1bf476a816d107e)) (q (w 0x21cc3cf853f0532 0xc6c2ad81e882f7 0x5ec0c787fb01c2 0xf8c02d888d075a) (w 0x56c07b87bf029a 0x324043877d0f3e 0x21e22e845908aa 0x17b40b68be90c75))) (q (q (w 0x1efc19889cb0dfa 0x22343cf853f075a 0x1d43a040f780b6 0x58434780e10ece) (w 0x18fa0adc3ad0186 0x56c24e84730a5a 0x1fec2ad805b111a 0x63c49c8607075a)) (q (w 0xd520adc53f01ee 0x63a0bdc2990cf2 0x24e41d581250536 0x14fc0ad860508ce) (w 0xe9c2e989aa82b7 0x238404b8220839f 0x25e2d584cd088a 0x17fc31483ab19b9)))) (q (q (q (w 0x17602e82bc83d3 0x3dc0f5c5bf0011 0xf0c460888483e7 0x21c0618097076e) (w 0x20fc078815b1022 0x85e3cf887303e6 0x162c25b899505cd 0x22140d48ceb0ffe)) (q (w 0x182a133c0f11022 0x1dc4064839f0566 0x13a41a9833b18d2 0x20fc10b81e904ce) (w 0x1e7c29f80c303e6 0x7a607b815b10e6 0x6562bb81950a15 0x6a44608e7503c5))) (q (q (w 0x5b441f888501e2 0x7a4730860f0c1a 0x56c4088873010e 0x14fc07b81950f3e) (w 0x38e409141e9875a 0x58406687bf025a 0x156c521863b093a 0xeb42fc85fb0a06)) (q (w 0x3dc439853f0b7e 0x22340f4888f0c2a 0x2212091c79f00b6 0x4b607888110fb2) (w 0x8843b381cb1c6d 0x2540b0862d01c2 0x33740648a43093a 0x36c461287710ab6))))) (q (q (q (q (w 0x4b4274811306a6 0x223c09181f3107e 0x56c07b819503d2 0x1e7c439805b111a) (w 0x25629f83ad0186 0x13fc4448515128d 0x127c3ff897b16ea 0x3414521834b094a)) (q (w 0x3c425f82db1072 0x21fc58f8a4281ef 0x48e2b9855b012a 0x16fc52180f70665) (w 0x3de04a81230ab6 0x25ec27f85151145 0x1eac0788a950ffe 0x15cc09184bf01ee))) (q (q (w 0x87a07bc0950a7e 0x3c43ff897b12b6 0x160443f4123897e 0x56e06c8122825b) (w 0x75c09680050f56 0x21dc6768bcc825b 0xb6c41c80d90246 0x160c0e341cb8546)) (q (w 0x1e8c25f84611ada 0x17d405a81cb0f3a 0x185448e8d6b1626 0x584161849d025a) (w 0x1fec15188f9019a 0xb6c41c808703ae 0x138c3028db1012a 0x3dc285816d0a06)))) (q (q (q (w 0x1eaa05ac53f075a 0x12fc4e7821b024e 0x1e743d287a3000a 0x3cf2093c2db1072) (w 0x48c69684ff0352 0x12fc07887ff12f6 0x203c08188768247 0x364068812310f2)) (q (w 0x3340b0849d024e 0x20e42df82a311f2 0x140c3028db1012a 0xeb407b850b02da) (w 0x48e16d80b50a7e 0x6a40f18e750a39 0x4b64078877024f 0x3c7a0e5c0f10fb1))) (q (q (w 0x25ec1a184ff034e 0x228c30a890d0b06 0x3c425f81cb113a 0x1e320f4c005008e) (w 0x7a43d587a5043a 0x48c0968005097e 0x142c271816d016a 0xeb407b85031b62)) (q (w 0x20e404a80870a7e 0x49c3d140b585b6 0x17cc69840f78f26 0x78c65482e500d6) (w 0x8bc0f8412381e2 0x129431e8639061a 0x30ec1fe868519f2 0x1ac1f283b7090a))))))) (q (q (q (q (q (q (w 0x3c416d883900c6 0x3d84087412d834e 0x228c091812d03d3 0x14fc1d68127113a) (w 0x3c40028095010e 0x14fc04380f7008e 0x15fc45140f7875a 0xb941a185130e6e)) (q (w 0x17a42f880f1134a 0x154a091c54f0bde 0x784252849f187a 0x22e40cb86390c76) (w 0x1e4c3d187ab0352 0x325c281855b0246 0x17a42f7854f09c6 0x14fc1d680f70be2))) (q (q (w 0x1416d8839012a 0x9b433c85e481ef 0x162c1f2806303ca 0x6a45728519076e) (w 0x48e3c987ad0f46 0x36844d284d30099 0x3c43ff82e50be6 0x2f0c2e98672824f)) (q (w 0x7ce40f854706ae 0x7cc09681a903d1 0x4b62ad812701e2 0x4b444e81a9102d) (w 0x1ca093c55b024e 0x49c40e88a31756 0x138c2bb812301e2 0x106449c850b0bfe)))) (q (q (q (w 0x30c07b816d1cc2 0x254043853f075a 0x25ba039c005016a 0x2bc0d18d0704b2) (w 0x21c29f80730226 0x31a039c2db016a 0x19d463585dd0882 0xeb42b98897046e)) (q (w 0x17e413740c78a7e 0x48e02a888081ef 0x1cc093c5bf016a 0x16ac26680f680e7) (w 0x377c0618356825b 0x4b609683ad00e6 0x142c09681cf1e31 0x17fc2fc853f0832))) (q (q (w 0xeb40398ddf06ae 0x14c4161412d8186 0x68e0c782a302da 0x36ec0d1809d1145) (w 0x23e406b897d119a 0x3c40c7816d09d2 0x7a6211878c813b 0x75c04e82178f56)) (q (w 0x334664849d031e 0x4b40b6818f11f2 0x1cc1d680b5012a 0x8a204ec127000a) (w 0xedc02684d502ba 0x18e42f583fd0902 0x1eb40788095010e 0xeb4057850b0ab6))))) (q (q (q (q (w 0x1405a88b70a7e 0x22dc3488073024e 0x1405a8095013a 0x119c14d404d824e) (w 0x6c43248a26813b 0x12746dd81a31146 0xc2c0d08d0702c2 0x33fc4be82c3049a)) (q (w 0xb6c41c88f9019a 0x2d4057816d000a 0x24e40c7809d0546 0xeac03981250a7e) (w 0x85c09380f1009a 0x140268939031e 0x14fc03981d7024e 0x12543fc404d812a))) (q (q (w 0x162c3e781d480e7 0xa64521855b0bc2 0x52c748809a816b 0x212c25f83b509b6) (w 0x26e14c80b510fe 0x3984056825b084d 0x213405783650606 0x21c29f80c30136)) (q (w 0xeb46ef804d012a 0x2cc055409b8532 0x1cc6e640ab8c7e 0x1e3c2ad80ab1096) (w 0x26c33c817b0bce 0x254043853f0186 0xeb46ef849d009a 0x21c29f85b50532)))) (q (q (q (w 0x2ae17d87b68137 0x33ea056c84b0f2e 0x1cc78c85ab099a 0x290c3e685ff0167) (w 0x136a05ac49d05f6 0x49624e84bf161e 0x21fc09280b3116d 0x3222059c5ff016a)) (q (w 0x19e4039866b0b56 0x1eac52187ad06c6 0x156c2bb80ad0166 0x365c49c850b0bfe) (w 0xeb40618e610832 0x127402680950a7e 0xba4176831c815b 0x13a44928611183e))) (q (q (w 0x441e5849703aa 0x11ac04a80af07f2 0xeb401883e504fe 0x66c00680870a7e) (w 0x1fe2059c09b015a 0x2cc03980110876 0x3401883e504fe 0x14fc1d680c30336)) (q (w 0x1ce04d80ad010e 0x179c33c83f90b79 0xbe42bb823319a6 0x21c29f8073041e) (w 0x31c0164073815a 0x1ce04385bf00e6 0x212a04dc5831189 0x20f43cb80050156)))))) (q (q (q (q (q (w 0x1ce026809500e6 0x1425f88bf1095 0x20f43cb8845109a 0x1cc24e804d012a) (w 0x2b603985bf0012 0x12d2059c07303d5 0x7441d583230242 0x379c2fb85f90442)) (q (w 0x65406186af0d52 0x2d633c83ad0a7e 0x1e5c05a84b704b9 0x21c063884b06c6) (w 0x1cc04a804d0166 0x175c1c44073815a 0x39840e88503059e 0x1abc3378de70bf2))) (q (q (w 0x12fc426867906c6 0x6543db8b6f096e 0x250a056c0051096 0x21340f187cf0a2a) (w 0x210c1f2809700c6 0x63c61283c51012 0x11a406483a102da 0xeac3b885fb08be)) (q (w 0x2b466481611272 0x14fc1d680c3032a 0x212c3cb8073010e 0x254026883d000a) (w 0x1e5c002884b0156 0x1360268095107a 0x2f8421f80fb0291 0x24443dd83cb073e)))) (q (q (q (w 0x374405f40ad86de 0x3a9c1cf8be1087e 0x73c0f9805d1e32 0x24e428585ff0c0e) (w 0xbec056819b0226 0x25429f83ad0186 0xdbc3078657019a 0x5640f7405d809a)) (q (w 0x73c3c48f19053a 0x24e42858ea70bfe 0x14fc1d6819b103a 0x399c1b7860f012a) (w 0x2b604380c7009a 0x30c0568303084d 0x134733836f0c1e 0x33402e8087018e))) (q (q (w 0x2c43c6405d87ae 0x174059c7ab015b 0x21c06380cd012a 0x66c78c893880bb) (w 0x52c3fc87ef0996 0xeb41f280630222 0x17404b80b30a7e 0x31c061804d0c1e)) (q (w 0x17604a80cd010e 0x132c24d812111ad 0x2f405340978c52 0xeac20c82bb006e) (w 0x1cc04383ad00ba 0x3da02ec04d06de 0xf940088be10b56 0xbc08984191272))))) (q (q (q (q (w 0x25c02e800d0072 0x21c29f83ad0186 0x1341b7846d00e6 0x8cc33c85e6805f) (w 0x14fc1d685770a16 0x1dba017c02f010e 0xb1a02ec7650fda 0x25e0ea83b713aa)) (q (w 0x7d40f6836505e5 0x21c05e809707ca 0x2bc2b9816d019a 0x15dc0cd8095005e) (w 0x24e401c83ad0a06 0x25e061853f009a 0xf940ae806300b9 0x21c0618097073e))) (q (q (w 0x15dc0cd8095019a 0x24e401c83ad0a06 0x1d41a2405d8a7e 0x15dc0cd805d0382) (w 0xeb449c85030072 0x75202ec04d0a7e 0xeb40b680950076 0xee02e84fd00e6)) (q (w 0x39c66980370335 0x198c465858b068e 0x17b401d84bf0cbe 0x134043853f058e) (w 0xe40b6805d019a 0xde04a802f015e 0x365c3d580cd0159 0xe604a83ad006e)))) (q (q (q (w 0x1f0c52183dd05fd 0xee17d8d770f9a 0xfb46658f6b09bd 0xf240a78ac50222) (w 0xdfc3e58097897e 0x22ac45b88a3097e 0x752053c0cd10fe 0x148401c80a70076)) (q (w 0xdc6cb850b0ab6 0x334017805d09d2 0x25429f85bf075a 0x4cc6d286de805f) (w 0x127c252832f07de 0x203c6bb8a431a8a 0x250c43c887f10ee 0x10f467d80af0a42))) (q (q (w 0xc41f283b717c2 0x15dc2108c25001a 0x2740c8855b0ae6 0x17ec300845f0192) (w 0x58449c85030756 0xeb4061802f1992 0x1cc04a80870a7e 0x7ac026400d809a)) (q (w 0x163427f400d801a 0xc62ad8508805f 0xde17e823105e5 0xe623880cf0b71) (w 0x18fc31e85c11439 0x16e46c488308077 0x266423f404d8bc6 0x17625e858f0772))))))))) (q (q (q (q (q (q (q (q (w 0x13fa010c0210515 0x12fc0174073897e 0x21e6b982cc805f 0xd3204ac4bf0439) (w 0x1184380848101e2 0x198204ec9471006 0x17c415f40a784aa 0x2ce38983be815b)) (q (w 0xf3a05ac04f19b5 0x2f62c685411976 0x2fe5838245079d 0x31e1a581ad1291) (w 0x3264a4804b1199 0x22f2090c5ed1929 0x3246484125845e 0x29e1a580a6824f))) (q (q (w 0x4ac2cc84c50861 0x3a4076867e8257 0x3e40018070825b 0x14642c58a1a8007) (w 0x3ab42f8883d0356 0x213c43c82c5125e 0x1ef45368243064a 0xcf43f2837300a6)) (q (w 0x39c44dc838a81f3 0x1d543ce830706c6 0x75c46e849d081a 0x1542df88730cee) (w 0x804023405581f2 0x4ce0c7804681f3 0x12820a4c4a90309 0x576254863f0286)))) (q (q (q (w 0x11a0bdc331195d 0x24ac023418f83fa 0x25bc62d8cdc832b 0x18a43f486f113e2) (w 0x169430683630cd6 0xf520d1c5390cf2 0x149c29483b70342 0xedc27541ab81e2)) (q (w 0x3dc1a383fb05ce 0x18342d280f10356 0x6b61858a0681ef 0x1ef20e7c42f0ff9) (w 0x8545af41d5800a 0x1441e41ed8ace 0x33e401c83ee83df 0x136c20484bd0073))) (q (q (w 0x138431e86170c7e 0x7ce254814f008e 0x72061c0c30739 0x1e441ce41f585f6) (w 0x29444a890283fb 0x8bc2b385ef0212 0x214441d84f70fe2 0x18aa052c17712da)) (q (w 0x72084c0cd1ea2 0x42416b832503e6 0x1d2405280090ec2 0xe4c3a180e5000a) (w 0xe740b48b8b074a 0x1d6c3b381fd0e8e 0x1fcc3b7401d83ae 0x1d84031807b01e2))))) (q (q (q (q (w 0xa642a2829503f6 0xe740b38b8b063e 0x1d6c00e804703fa 0x11a00ec0c30ece) (w 0x19143a440a5860a 0x4262a280468187 0x1ce208fc2b9023d 0x56438441678cee)) (q (w 0x7ce15782ea82d3 0x32a0fdc54d1e05 0xe640af40cb847e 0x7f62a6894682bf) (w 0xa2100c3951789 0x92c05f4029872a 0x83e2ca8488817f 0x21b2095c3b90255))) (q (q (w 0x11a10bc2db1242 0x624023421d851e 0x61e0c380468313 0x11a10fc283008d) (w 0xa640234229852e 0x8de29b80468467 0x11a11fc543008d 0x14f402342598a76)) (q (w 0x976181804684b7 0x11a133c285008d 0x1d4023407b80f6 0x6360c6804680eb) (w 0x11a137c301008d 0x6fc02341bb8376 0x7160e28046837f 0x11a0e1c1c3008d)))) (q (q (q (w 0x644023418b8316 0x1e603c80468323 0x11a0e0c1c1008d 0x7dc02341f983f2) (w 0x11e0ff804683ef 0x66a0e9c1d703a5 0x3a427d419b83ae 0x71e5ba81c683af)) (q (w 0x177a03ec54b00f9 0x8ec0cd41ff85fa 0x2e020cdc5030a0e 0x149a11dc10900f6) (w 0xc7c2d28667073e 0xbca13cc74d0746 0x13d213fc1c304ba 0xb1c16485f10c6e))) (q (q (w 0x1d940fa80c28507 0xc7c12c827883eb 0x16c42f9831884f3 0x7d43b342858586) (w 0xa2e1ee819c83eb 0x9e63a6860d04f1 0x1d943ad8a950ecd 0xa460048760851f)) (q (w 0x9640fa80e5051e 0x2f5a147c279063e 0x318414842958402 0x3944e28023052f) (w 0xa663ad876503ea 0x217c05b8029052d 0x1b1438282950532 0x1d0c1c987170dae)))))) (q (q (q (q (q (w 0x139436781f501ca 0x1d8c095861503da 0x1d943ad80c3051e 0xf2407882ac816f) (w 0x17d42cd84811176 0x2dc2308cc10986 0x7d43a186150d9e 0x1d94147876309ca)) (q (w 0x2205bc75b0186 0x1d9a14ac1f501ca 0xa543b080f10686 0x14ba14bc7650eb6) (w 0x1dbc3b3815303da 0xaac4d283b70476 0x743a185ed0be6 0xa3c3b18297063e))) (q (q (w 0x1d943ad80f10186 0xf84014894a8533 0x1dbc3b381531c72 0xe4c1db83b90476) (w 0xc7c0fa801d0e86 0xb940d78557052e 0xa3c3b180f10532 0x763ad80c30eca)) (q (w 0x10bc0f689450a49 0x744f983fd090a 0x3943a1839301e2 0xa3c3b180b7052e) (w 0xa443ad80c30eca 0x1d8200ec1f501ca 0x310417340b7852a 0x3c40d48aa71a4e)))) (q (q (q (w 0x183429c81aa81cb 0xc7c07287630b4a 0x1d943ad801d0746 0x272072c31f0cf2) (w 0x25ec2c180570856 0x12fc68288650f9e 0x14e4030423b8c2a 0x1d340e58763063e)) (q (w 0x1d9400e875b01ca 0xc7c29c87da851f 0xa463b187650eb6 0x351425581251571) (w 0x18542b382151486 0x5cc3828b18852b 0x331c36b856916b6 0x330450f84c5052a))) (q (q (w 0xa3c1a583490522 0x2dc072874d0396 0x7d43a18393003a 0x1d1c3b2875b0186) (w 0xf200ec31f001a 0x281444c40b7814a 0x8cc08480f88187 0x43401182c681cb)) (q (w 0x6241b241f581b2 0x62612e818f18a6 0xe220fbc1c303ed 0x150447f428f814a) (w 0x185425284c109a2 0x70c12e8a348523 0xa5e12e82f4852b 0x3c44d2851312f9))))) (q (q (q (q (w 0x143d542998bde 0xaae01381828537 0x39045b581650db9 0x30045528329082e) (w 0x223430a855d0af2 0x221c429887300b6 0x222a0b2c88b02ee 0x1ed2156c88317ce)) (q (w 0x145422b42b982da 0x71429542bb8a22 0xad40c442bd878e 0x87410f819f0442) (w 0x96c0e18047031e 0x3e4732818e8313 0xbcc0dd8220833f 0xad64368367056a))) (q (q (w 0x9c45f1825112ad 0xafe36a8a2684a3 0x120216bc3291449 0xfba174c4830852) (w 0x24fc2b18d6b0c42 0xbb612d852885d7 0x1eba179c60f0fc1 0x16ba17ac1c3046e)) (q (w 0x198446d8a1f0ab2 0xbe630a84e5141e 0x220a17fc4bf06fd 0x6ec0f94301801a) (w 0x31c20ddc33f03a2 0x7ce61180d701ce 0x24a181c1a91325 0x4400e4305814a)))) (q (q (q (w 0x21ea008c01b002e 0xddc1a740178916 0x129431b84ce8037 0x5340874307893e) (w 0x20e4108810a8617 0x293476f421185b6 0x96012885e861b 0x67a188c4ab0401)) (q (w 0x293202fc18f00be 0x1d5476f874506ea 0xd7430786770c46 0x8a403d80f8831f) (w 0x3d0c5f9876880f7 0x42c7408110833f 0xc6e0a7837c8633 0x30ac4f884cb0021))) (q (q (w 0x1e3c0e883610b5a 0xbbc11a431d8cf2 0xa541b68f2f0c0e 0x19dc1ae825d0386) (w 0xc7e114877a85df 0x9e2191c07b0ee9 0x9aa13cc07500f2 0x6fc1b8809104ce)) (q (w 0x9c40f040918b66 0x23e2133ce6b1616 0x14d44b5426b83b6 0x1294537433389d2) (w 0xcfe22585708677 0x5d403743458b96 0x18ac0a7829280df 0x134c0b5434f819a))))))) (q (q (q (q (q (q (w 0x1ac0108e7d0bda 0x3d5c3ff8ca905ca 0xd0c0d485571a36 0xaa415f416b81e2) (w 0x2621a9c2e705ca 0x2e5c630409985be 0x2aec22842df80d6 0xd5e1b7884a86ab)) (q (w 0x8be31e822f0c71 0x1b62170cda105c1 0x5dc142435d8a36 0xd862588010850b) (w 0x6400780150039 0x56055883e801f 0xc940b681330899 0x384159877705aa))) (q (q (w 0x1e3425483fe8033 0x1e643d587970f46 0x8fc0c880f88157 0xe0c270419180f2) (w 0x2440e8838686cf 0xd8c052822902b2 0x543cb4091801e 0xdb6546897c802b)) (q (w 0xdc647c8e87125d 0xdce1a582550cc9 0xb1a0d6c1ad1aa1 0x14121bac2c51d12) (w 0x9cc2e74377846e 0x93c65d825e84e7 0x47c00e424f8696 0xca419786d8823f)))) (q (q (q (w 0x8821c1ca8d04bf 0x3c46c4221801e 0x74600781d08717 0xb2a1c6c00f10d1) (w 0x3c32742cb801e 0xe4e00786aa8723 0x3a721b2c00f06c9 0x3c0474395801e)) (q (w 0xbf600782fc811f 0x4f211ac00f0469 0x3c31a413d801e 0xde00780368733) (w 0x7fa11ec00f0479 0x3c1b441ff801e 0xc76007831c86d3 0xbba0c4c00f0311))) (q (q (w 0x3c0dd42ef801e 0xad600782b48377 0xefa007c00f05e5 0x129414042f381da) (w 0xa0630a84bf093e 0xe762c984c5143d 0x87c52881910671 0x13a448a8e2d06b2)) (q (w 0x64630881c304b6 0x67210fc6a510b1 0xce626188bb0c5e 0x39ba1acc02b0401) (w 0x6221cfc0f10546 0xa5415b825d04f2 0x2f6c03842798cae 0xdde2748376852b))))) (q (q (q (q (w 0x13a40e182370a51 0x8d60c58234846f 0x272a1d0c0ff1799 0x54c71c43a38542) (w 0xeae0a98dfa874b 0x7c21d7c1c31249 0x7c6486829f00ae 0xea14fc58b14e9)) (q (w 0x1a14484403b9cfa 0xdf407780eb1ae6 0xd601a84da8763 0x740e0c1c105e1) (w 0xed624f826885e3 0x25ec0fa83431cf9 0x12fc1e482a301e2 0x1e403a801c877f))) (q (q (w 0x1e54077868480f3 0x24fc31c8da107fa 0x13426982690db2 0xf2473e43c38972) (w 0x18fa1e2c4a509a6 0x721e3ca330582 0x12fc06e40fb81f6 0x39c25b82ba81bb)) (q (w 0xf2e00687a08577 0x30f20adc15b06f1 0xcdc3658209036e 0x4b407486ef0d06) (w 0x8ac16d88390512 0x1b64381836c825b 0x93a1b6c2db1072 0x1c5a127c2a304aa)))) (q (q (q (w 0x1b74252849f19ea 0x18541948c010aba 0x46454686b4879f 0xd2418b84bb119a) (w 0xb6c41c861d00ae 0x34406b8963004e 0x9921e8c2a3058a 0x9c0688bcd045a)) (q (w 0x20e41518963058a 0x89c77e422d85b6 0x17d465c8464844f 0x9960c186bf09ce) (w 0xf562c984c10cbd 0x1edc11bc611046d 0x1efa1ebc7c30f82 0xf4428043e387e6))) (q (q (w 0x9c46858e1e87e3 0xff64eb878c87f3 0x1f2a029c0531145 0x1402a41d583aa) (w 0x1b6415f84ae87ff 0x10261518269192a 0x574309827112ed 0x1036198892d0952)) (q (w 0xb221aec2d706b9 0x163411382250b0e 0x1b340c98684844b 0xf7449a819c8327) (w 0x15aa20cc2d7118e 0xc8455e833901de 0x35c0ea44238c2a 0x210c1bb8840884f)))))) (q (q (q (q (q (w 0x28e05182c48853 0x67445d81cf14e9 0x56c1d7884a839f 0x109c1bc43af80a6) (w 0xcbc2b48d448857 0x1d645d0856e885b 0x2c1c6e481e48863 0xb5c0e7443b8c2a)) (q (w 0xe8c62943dd87ba 0x219444287bf0386 0x221a1d1c35b04ba 0x9a221ec54d0f9e) (w 0x1f0a207cd77081e 0x1c84586443f85f6 0xf42220cac1123e 0xa8c6ac44438652))) (q (q (w 0x7be0f7884a888b 0xece19783b30145 0x40e0d481b90205 0x345468d8c43057d) (w 0x24bc11588f8889b 0x2c1c6e489568457 0x12cc1b044558c2a 0x258c155892e86c3)) (q (w 0x5c3408d508557 0x247c0ce82a30556 0x314413e85d11526 0x1cbc36e847b1712) (w 0x1b0c36a86e30dbe 0x2abc73844578db2 0x116600586650b92 0x116422fc58b07ad)))) (q (q (q (w 0xc6c6a882ab033a 0x1b0c22b83e70896 0x2c3222bc6df0db2 0x1b2c36887310e32) (w 0x2b044a480c9036e 0x15c1a483d10976 0x41c080805080af 0xef400b84db08b3)) (q (w 0x2a4c0468b89036a 0x1a84364870d09ce 0x1b14363844f0896 0x3440c182650d7e) (w 0xb0c1628241004e 0x9e30e83d5054a 0x9c193845f0359 0x9e439845700ae))) (q (q (w 0x13042e5844b156d 0xdcc577824f0c36 0x622120c595014e 0x20f412e8053046e) (w 0x1ab42278002846f 0x108438d8cbd0d2a 0x18c2df82370b76 0xc6c56281110086)) (q (w 0x195c06b814f1846 0x1edc17a87c0846f 0x8dc3e183d7141a 0x90c32b85bf0482) (w 0x9e3f380270b2a 0x308c75c832d125d 0x4b211bc2a301ae 0x24bc5ed83750192))))) (q (q (q (q (w 0x2522120c2a311f2 0x355c6a54127824e 0x32e458185d0849f 0x13cc2f7849285eb) (w 0xea417a85c109ae 0x314413e824f07d2 0x1c2c2c9865d0cb2 0xbd636a86e30dbe)) (q (w 0x12340058b891531 0x11408782f50756 0x2a344b1811712fa 0x1b641b68d510d72) (w 0x49c1a486df0dba 0x8dc12080d901a2 0xc9c16242f58546 0x2e241664327854a))) (q (q (w 0xc6c19386df0dba 0x39c2196c0d7029e 0x93c279827d0816 0x1b8c36f88ff1aae) (w 0xd3448f436d8daa 0xb142f8836d069b 0xcb436a8d510df2 0x1c4227836686db)) (q (w 0x2f6c08581110086 0x2e4038810c8843 0x1e2fa871f000e 0x135413e85d109de) (w 0x1a54370842102a6 0x2f6c38d86d70dda 0x9740fb40b9858e 0x7de0888063107a)))) (q (q (q (w 0x20c20984f1000d 0x1ba4373869d0d2e 0x54c269827d0dc6 0x157c2e8826d03ee) (w 0x5b448f80b90896 0xb1c1ba87c31b1a 0xa9430e8bdb058a 0xcb401382f506da)) (q (w 0x12404f40078b26 0x39c403283ab0822 0x2a4c127827d02a6 0x1b5437186df11fe) (w 0x1b5434586f9069a 0xb0418b40658dba 0x1adc2e0811909f2 0xa94376820106ce))) (q (q (w 0x70c12d81f88107 0x9b40b6883d04ba 0x157c27085d116d6 0x142041c0830896) (w 0x2360da83bd011a 0x1b3438886850d46 0x23204fc71b0db6 0x23635086c90e1a)) (q (w 0x9f437186e10c92 0x27c05cc55f0ba2 0x41c080815309aa 0x1f0c30e86630106) (w 0x1c06c80d100ca 0xcb401382f50b26 0x27c22580b88107 0x314401a81070202)))))))) (q (q (q (q (q (q (w 0x34419680830cba 0xbd42c9800701b2 0x18441764083804e 0x5c271883d0386) (w 0x2d0c0468704813f 0x17042f784f30752 0x136424981070202 0x3144189809f09b6)) (q (w 0x20c1f484bb123e 0x194152861d0f86 0x164c00380d901a2 0xcb401382f50b16) (w 0xa941ea836c800f 0x172a041c2c50bda 0x17d4738827d09de 0x2e240af84750dd2))) (q (q (w 0x1874161865f0976 0x3642468065054a 0xcb40d6808301a2 0x314418a800a80cb) (w 0x130422483cd07aa 0x9c17a800700ca 0x2e0218110800f 0x42a021c0d713a6)) (q (w 0x2c0c161400b8016 0x1e003887280cb 0x31c5ed845b1741 0x20e15183730696) (w 0xa52046c44f04e5 0x387c1f785ed0d32 0x1ac4001409f879a 0x91c2e78a930d32)))) (q (q (q (w 0x2b140888043013e 0x20c046814f1846 0xb12001c595091a 0x1c5c2f686f5066e) (w 0x8241e68e1f123e 0x197c26a80c4813f 0x2e65ed85ed0be2 0x1a54088800b00e1)) (q (w 0x2a4a062cba109aa 0x17b430d82c50b8a 0x173c05c80c50cbe 0x824001809f048e) (w 0x27e2ca808d091a 0x126025804904ad 0x43c022804104ad 0x1061b38a4b0092))) (q (q (w 0x32ec2e7824900a1 0x104083810109aa 0x1d444188711077a 0x1c5c1f7871b09e6) (w 0x247c33280290bd2 0x165424683cd1c3e 0x116401a404181ae 0xcdc1de80650cb6)) (q (w 0x20c4388871d015a 0xfbc38d80290dea 0x2a5c06880d70e2e 0x91c2e585cf0892) (w 0x27c020824d04a6 0xa62ca8209091a 0xd62af8bb50b91 0x9c00380290fcd))))) (q (q (q (q (w 0x7ec21782cc800f 0x9e0a783270dbe 0x40db894907ad 0x1b0436982c70306) (w 0x7ec3ab875f054a 0x3932000c58b0b46 0x1cd4372857104fa 0x3240db86cb0d9a)) (q (w 0x10bc62883d71292 0x62c5800107ce 0xdd415282a30035 0x9f2000c0270002) (w 0x17242e586e3089e 0xc6c193847b0daa 0x9e17788808037 0xa62e5833f0b9d))) (q (q (w 0x54c39a86e504fa 0x6dc47a86cb0d9a 0xdd461e80ed024e 0x23e4497828901d2) (w 0xa8c000801b06e2 0x21dc43f8027107a 0x9f42b88ba28003 0x112c39987530dca)) (q (w 0x1b1c361844f0892 0xaac4b182650d7e 0x49c15f8b0b062a 0xa8c00080d901a2) (w 0x21fc43b8027107a 0x20f411b81d48003 0x21fc43b8001004e 0x44447a8cd48003)))) (q (q (q (w 0x32ec12283448037 0x252412380288083 0xcdc379874f0082 0x3b4074801b029e) (w 0x954497808d040e 0x21dc013883d0546 0x21cc000820910fe 0x4b40a7801a8053)) (q (w 0x23410380ed01d2 0x95447c892f17b6 0xa4013883d0546 0x21cc000887f10ee) (w 0x6a000c007084e 0x10c0eb80830e76 0x1f0c7b080d7046e 0xb4421800d1122))) (q (q (w 0x1e32b80771146 0x10c47a81d71185 0xa8c0a78237064e 0x15c1b8402991f2) (w 0x4c2014c0290482 0x2e8408e84a70102 0x53c108801b0d6a 0x4b40bf87c08037)) (q (w 0x31c30d8ac10036 0x82405383730696 0x24bc0b68c030052 0x1dc19e82a311f2) (w 0x20f2003c001000e 0x195c003801b805a 0x48c439887f0002 0x629088790002)))))) (q (q (q (q (q (w 0x14c12d83af0fc5 0xa62158000800f 0x13a477982350225 0x70c12e82791e5e) (w 0x96c01481ef06ae 0x140298007116e 0xd9414b40018002 0x419e822a8053)) (q (w 0x622016c0530ee6 0x16fc0c882b700f2 0x70c00d825d0052 0x88c32b883d0c22) (w 0xb441e80270ee6 0x9e02980010ee6 0x882014c42b10fd 0x97413c800f1de6))) (q (q (w 0x7bc007c1c304b6 0x21fc00388b70052 0x41118053004e 0xa9c6778ab68003) (w 0x38842e78ab50892 0x2b1434382710b2a 0x53c196837d0086 0x3522003c8791846)) (q (w 0x784476806b00ce 0x5bc101827703ce 0x21d40b68112804f 0x1dcc19e8ae111f2) (w 0x1ef2014c0530002 0x21cc19e884f000e 0x213c32b801b004e 0x401480530ee6)))) (q (q (q (w 0x1dcc02a8880804f 0x9e0298001004e 0x25ec3ca8f3d00e5 0xf2415180f501e2) (w 0x9840434029897e 0x754016cc23029e 0x10643f88ab10d6 0xa944d18247027d)) (q (w 0x22640d08cef12ae 0x22cc29c800d124a 0x12fc4558ea70082 0xa40f7842710fe) (w 0x9c43f80530002 0x25f41358c608053 0x1f8c43f404181e2 0x752014c0270052))) (q (q (w 0x9c43f80f11846 0x53c34383b0808b 0x40ea80499846 0x9c43f88ab10d6) (w 0x22cc29c808e8003 0x14c02281ef0002 0x1f8c0138029116e 0x6b2000c02710fe)) (q (w 0x19041168227065a 0x9e15182050b1a 0x335436c85910119 0x44410880e911ea) (w 0x53c02183270456 0xb6c41c80d71846 0x3a447a8ccc8053 0x53c193822b01da))))) (q (q (w 0xb6c41c80d71846 0xdc41ba84408087 0xb6c41c82a3125e 0xb041e840438086) (w 0x5f40bf8043088a 0x20e4272885d0152 0x10e151820505b6 0x2fc0018ee71c41)) (w 0x2b14112832d017a 0xe06b814f06fa 0x21d4006802700ed 0x10e43c884f0086))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,68176566460441),(1,1416266118938182985890287443000909027657097241),(2,2072663),(3,11602052046340099294040251486306126392680371134484),(4,12281839668),(5,17593863929863),(6,1974501),(7,9408879909722651009064),(8,14631420108),(9,127008962437172),(10,100063947178037),(11,53882311630898),(12,55616011608042694915817512),(13,1144053401089916982),(14,9798992004),(16,170159960956085298319662189667197290430470),(18,463926289372356613),(19,21104009731682881502662400977039433753),(20,2292174759634386029678438159458329),(22,18777495616068704369986665791810150425),(23,4685981958111478079510),(24,8449599685440142737517),(25,8412152194057900466201),(26,508967237811191885),(27,1031424931123085364),(28,1182071540866896432860565192209923202076614681),(29,1393950400152372470678950544941793787569651716),(30,138550814146612),(32,3209981195944777162772),(33,314474250479360818959507431449),(35,8560118009300832550952),(36,2292174757820628414914616174551065),(38,20771479608897131142536899933054959641),(41,15436054630),(45,2072672),(46,508963389251969103),(47,574473698805677192465142054952),(48,70126220505415531538866201),(55,131234037019068516830590083078),(57,572017632325853206),(58,9195020328),(59,1966192),(60,9799016488),(61,1044936279626752040),(62,172884214057994751550442673791004609822764),(63,37782658546637556284629009),(66,495452587550908438),(68,572019281996005446),(70,508967237542338577),(72,1148544908303695912),(73,1031425481684394036),(74,314474552821496187609552420893),(75,21103766325433756459092414555660386310),(76,982950687764422531200430972951),(77,21104030036372685446302625030476374070),(78,95042914215101602865291598805677765901195661822771225),(80,563003285507055641),(81,563009331076177940),(82,12415565864),(85,623991299749583302644744912920),(87,17047003262),(88,563003283292266516),(89,172882219891467664330893237083095238721542),(90,262464748901864310168371920935),(91,138546787024936),(96,8275532637455916043283586448203842),(97,9298185902041758228518),(101,72544109497576520995094580),(110,38387195238940656766492694),(111,4685972942113311342617),(112,10000425012),(113,10000310324),(114,1085468676273012776),(121,14647106643980540108804),(122,391843407506776071),(123,631422266376505425373113540633),(124,8560118009300698333224),(125,100615448477828),(126,100615448461398),(127,549493036447866899),(129,38387195099311475997876249),(132,16175145000),(137,15504023716),(138,1076416939481702422),(143,139100771369092),(144,563017579560869933),(145,8456634454),(146,55529901105197),(148,38388006589401038250483720),(149,572025879065714767),(153,125905154768936),(154,88859848194340626935234600),(155,33853944789822183766851600),(157,508963388110790697),(158,8080529691580426231860),(160,436899747228942415),(161,508960090381541455),(162,125351506649129),(163,999903580948406414),(164,563012082338078737),(170,101708315557912),(173,314467601165946956575693668377),(174,309519165554809381754111377437),(176,125908847050900),(177,9335097462319832473652),(178,72540235104788815188140057),(179,140204713017396),(180,16174424199),(181,170159960956100156623223079657046567886873),(184,138544236896276),(189,563009333559205917),(192,10773132750418941878276),(193,10773348923201055662084),(194,508960090381066257),(195,95118829191208),(197,125905692565544),(198,90718635196456),(199,631425893449107649956084621332),(201,8052369172366995886597801643147270),(202,1085468676407230504),(203,247725470450524196),(204,125905155432500),(205,70126147164355527891656745),(206,3910993502292410744876),(207,648580475258634264),(209,140203907670112),(210,1031425481684066356),(213,609138438975003871652071530521),(217,81922609283096),(220,7181492262),(221,1107989424463314984),(222,21103644608692608973194863281422131204),(223,127005338427432),(224,101167351783464),(226,127004801294376),(227,2576175533086661015109635825705004),(228,16980410468),(229,4685936913316292403225),(230,68723570810904),(231,2576175538527417607262320464347180),(232,12685000756),(233,1035927981061619753),(244,37782510923150869070675992),(245,16174735412),(246,563017030543646797),(247,12214829110),(248,21103644601262550516858925257345646596),(249,4989943235330579016281557976719385),(250,238718269719232517),(253,38085258954455229361668140),(254,277332120254960645426268094510),(255,1108011414696673332),(256,3911115110478942609412),(259,38085074302354262623354902),(262,1806001728584532012),(263,314474553079813667132507963450),(265,16980090932),(266,68727664648261),(267,9408668240540568223894),(268,2150158270771006118239077379776518),(269,56630687965263),(270,11879686184),(271,17614035677211874039828804271960432660),(272,12483674284),(274,4685981958108524945428),(276,11879456808),(279,68727664771117),(280,12416639028),(281,16174686248),(284,65965089389670053909351535265074847765),(285,21104030011616605038868587772683673625),(286,936860885363859508),(287,15638241320),(296,4612194980714175127593),(298,61026586763311),(300,132506789404712),(301,15638257704),(302,12416639016),(303,14610384314609596538926),(304,184665178854596613),(305,171523084265777587851144282796035953565721),(307,311995045965313446489771810852),(308,68725651234869),(311,101717106917416),(314,2535563674272599466825920662413334),(316,9408879934462400831528),(319,1040435979809374248),(320,172884213875445636570758292993493569060908),(321,4612140933120600080404),(322,3726634157842379481129),(323,38387195238940656766623769),(325,2576175536712442259689454986182676),(326,8892267488468502978696),(327,9445588753034395418664),(328,172884213875445636570832106997983241257004),(329,20771479608897131142536893335381155860),(332,3800475183379724541977),(333,8322211864),(335,131400163369022),(342,8855464044821544992828),(343,12282388532),(344,2555893127109860604017218836209686),(345,12013690932),(346,9408668240540165390376),(348,851271047671849061),(349,631406850763983922251910406167),(350,1071984270166253608),(351,4649056922773817245740),(357,1148550411030290484),(359,101715899752500),(360,846777896962129972),(361,144295842390971137499199812168315419279364),(362,828760198978109492),(363,68723436593172),(364,846777896022474804),(366,131949717749847),(367,3209981193195998093317),(368,4612172457768839995430),(369,77078356133923174164365364),(372,47834259382294),(373,1393950400650893811371717242802259910490996742),(376,828762946549088296),(377,98530627489892763070308375),(380,21104029996760417836154294109888528428),(381,563003283292266521),(382,125906900672564),(383,4685936918815997894663),(384,16174055520),(385,495452588020785193),(386,1031422182812975144),(387,20771479601469491128248604711125991468),(389,130618134565625864),(390,42540468506038256780661739032084406450),(391,563000534513197081),(392,309517049787064620959934947332),(396,123615875086319827846070289),(397,508960089374433305),(398,9408924972658101452852),(399,97312550748176),(400,563017031214342189),(401,70124486759212913007067152),(403,32439150026772),(409,139103724937421),(410,572019281995980887),(412,314474552821469166011251343404),(413,563012082338471968),(414,5771796501),(416,68725919686709),(417,53332421566486),(423,202830557789389728510492983720554900299801),(425,38085074275327716654104598),(426,101554380988563622422233104),(427,1148556456263385142),(428,3911115110478942609445),(430,170158797070188605132299327490936994332676),(431,38085775481295445602713629),(432,16980353230),(436,1153061708514320556),(437,508966138030661649),(443,1062976521021718568),(444,30830818381368988665061396),(445,1193503383168974875),(446,508960089374457885),(447,463922444504342535),(448,563012082607030340),(449,20771337532983820924986807285862031364),(450,391843405828792327),(453,1564844),(454,140203907670221),(456,1148550408479965236),(457,9408979020803647176756),(458,140204712960191),(460,140749837574196),(462,572025879736803407),(463,311992929644143835590567493657),(464,91300921871206619983361405282044152583069686500106244),(465,3711995432020929564762677614805017),(466,3579060193705481895953),(467,1153061708849963198),(469,436862909226819591),(472,18777495616066587974885953512409325572),(473,68723033874452),(474,563003285842649141),(479,2576128494085509559741533143867417),(480,1468229558850871302),(481,766332336755203908679526040898670439923364960672009101330),(482,170158797820741759521592808424928622878724),(483,4612172462718655569941),(484,51682885181459),(485,16174055448),(487,172884213875445637779831591975773524049964),(489,4685981958108659130390),(490,572024230469443663),(492,4685981958111478079526),(493,17114734799),(494,2576175538527417607260121373982740),(495,131949919002691),(496,563003284902903825),(497,38388006967747942472745026),(502,572010484829118496),(503,15053020595190753755202),(504,21104029996758602934634219489259233305),(505,38388006967747942472499229),(506,752163262929510417),(507,563003285104205849),(508,4686022496002326732808),(509,391851654649405465),(510,572025878662783000),(511,140204711518249),(512,463918594066161671),(514,311992929976338370548002816066),(515,563017031214809165),(516,20937876497283977514607654204770295812),(518,2843679882233405134889829020360180007782653981),(519,2535563672762327739613111715799068),(523,4612194980714175078420),(524,2576175538829649066676174455218196),(526,8275532635339816171544027934752785),(527,21103563479053892540940681052321808409),(529,172884213875445634757148108053878105505817),(532,71333338710752372277559336),(534,572025878931218477),(536,65799361959464222890633451597034258498),(537,563012082741321796),(538,562979093835259945),(539,62127776047141),(540,1010196854899879905402200621122),(541,572025875307241480),(542,69827377848407),(543,8486065279941418065945),(545,38388006895664506824204313),(550,2555846084480418899152003349684232),(554,4686036000204541780009),(568,982950687764323439362969903122),(571,563003285842878544),(583,980486898419940576772554711095),(584,314474553079809161883411824695),(611,311992929976338370547801489474),(612,311992929939422362203222278210),(622,4685981958111276490793),(665,8275532640176109835900290660417602),(672,572024230469304367),(676,8275485590898055752009130818682912),(682,846777896961876020),(684,56631426015279),(688,463926289976598566),(693,2576175538828173128982547298197510),(694,8322375767),(702,95043005558947129734690417950801303751046268369125382),(705,563017030140936269),(706,571987392802971689),(708,1135039063399170220),(715,125908846542995),(720,140200014692404),(723,1022420481855488052),(724,70126147029240944149037108),(753,1010196855158174857030407831584),(766,76171182117838041390915780),(769,139100503048244),(772,139100503179316),(783,1148557009375043636),(786,103366375276596),(787,140204712886324),(791,69827377741871),(793,309521885527245581971005644829),(800,69826370822199),(801,140200014569524),(804,14499438108649850052614),(805,68726725288027),(806,215420307215128157227577294852),(809,4612140932571314167849),(810,15089896067288852135955),(822,47832446869511),(823,1153061708313116862),(833,1769950938648330244),(834,1787965337157812228),(835,238713322386694149),(836,1751958533056086060),(837,1823994134176776196),(838,1842008532686258180),(841,55616048501530842670792756),(845,508963389520404559),(850,391835709247488007),(851,101708449873944),(857,3219739),(860,3318043),(861,3350811),(865,3252517),(867,3350821),(871,572025878931587117),(873,3350823),(874,1769972931565568044),(875,14352044320389790793794),(876,1783483730447679532),(878,1819512527466643500),(879,1842030525603495980),(885,609136625549358370994986082329),(891,8560329696077518348423),(894,562979092895604761),(899,29017208394613598147706884),(904,3252551),(909,14610298737421724516418),(916,9371513511720534704153),(917,3318097),(919,224307217989731),(926,563012082607030308),(933,140200013889559),(946,80273342496792),(950,4686036006804967399511),(952,1044961022799028276),(955,103366442246196),(956,2555860940669245102572236379209772),(959,563012082002665501),(962,463926292795170823),(963,2576128482901396048662391750434841),(970,238718270792998917),(979,319781964573900807),(984,38388006967750141965844546),(995,68726725271643),(999,572025879535558743),(1002,70126220505419381507285014),(1003,38387195193887067165892630),(1005,70126220505428727356121113),(1006,20771479608898340252760901056452689949),(1007,1182071540700742911100902374766373612128714758),(1009,8322285655),(1018,3468379737510098706453),(1019,1002762564096167984476809478148),(1023,423386197419933721),(1042,486444288650321940),(1048,15089733919008555704326),(1052,1491011),(1059,1012666085185398941849200246788),(1068,2150098844208105591415721020260358),(1072,563012081197621296),(1074,572025878663061551),(1092,69827377619015),(1098,572025877991931983),(1099,140204713058509),(1112,675609216962428956),(1116,463924093772251215),(1117,69827377741886),(1119,314474552821496191459587948569),(1123,572025879736934462),(1125,51682885394454),(1130,1148550411634589886),(1135,77077913186856835860447377),(1142,29139474259987),(1145,144296839433610434885571216589253932892164),(1148,30240126828564),(1150,1153060608666992819),(1151,262470492037476332793191841836),(1161,508929300297359377),(1166,572025875844210733),(1167,69825498669118),(1169,572019281996005438),(1174,563017030140600349),(1175,32989040254996),(1177,69827377725500),(1180,127558718603428),(1182,1134975279375261717),(1183,309519165997544756919495245870),(1193,76171182117838041390874820),(1195,454892702644117542),(1198,725148265993601048),(1200,563012082606932016),(1203,563012082606768164),(1208,1260136399559208892119734373530681077569470468),(1213,4685909891719534927897),(1214,30240126844950),(1215,563017031214399533),(1229,9408947493954839863391),(1231,140203907317905),(1245,238708374114467845),(1251,563000534983155732),(1253,562979093835128857),(1254,562980193548083225),(1269,52780115107861),(1271,4612194980714644938793),(1273,495452589698629654),(1278,572024230469492830),(1295,69827377872990),(1305,563009333827960868),(1309,572025879736934494),(1313,69827377856604),(1322,55617339886213690410459230),(1326,140204712960173),(1330,1153054008510218385),(1338,69827377872958),(1345,2150190453584585897409895756611588),(1350,14647012062339038109700),(1352,508963389318750249),(1353,123314603042287727034376258),(1354,70126220505421030774726681),(1359,563012082607079492),(1360,138553766846531),(1362,572025879736918076),(1373,68726255394893),(1374,69825095983126),(1378,572010485097168925),(1386,1040360653732487192),(1388,53332085579801),(1395,463926291654434857),(1398,572019281996062790),(1407,7584178256),(1412,76171181919654915889037472),(1417,8389484636),(1422,68725651234845),(1434,486444287844851717),(1435,262472305868950137102397882384),(1436,277330608654923736974124138512),(1442,3579060193706555678737),(1447,59380540940324),(1448,463924644199129120),(1455,59380540940356),(1461,55531578957860),(1463,563003286043729945),(1470,141295700902000),(1473,572024229395554336),(1475,563009333827764284),(1496,218258158952452),(1511,56631426162767),(1534,120960977502356),(1550,5839020087),(1553,436878302859436054),(1556,67074706038837),(1560,69825498636355),(1561,5839020054),(1562,55529833930793),(1564,56629345574953),(1565,47833453633555),(1568,1153061699789250623),(1570,14647165178680061501444),(1571,129757943210148),(1572,8523538499),(1573,6308945987),(1575,68726724984891),(1584,391843405828882440),(1594,262474118076966323544475885574),(1600,2576128490155799620174094440783916),(1602,88859848212345678522023942),(1606,423386197889835030),(1608,252559716987521837668862312452),(1609,563017029805056045),(1620,47832447107091),(1629,62127776063527),(1642,19948751844240868136501252),(1652,60480052158502),(1654,572013781216305199),(1658,572024230469533775),(1660,119687567288493311217205314),(1663,391847256133115929),(1665,2576128492272046993798198600974340),(1666,572025878663061566),(1674,463904850171043881),(1684,463904850170945558),(1686,423386197420032007),(1695,279808000370424893023302664236),(1697,4612194981816908029993),(1698,69827377856572),(1701,1010193228196248572405989523504),(1711,1062975421309026341),(1717,68723436593188),(1718,572024229798355023),(1721,15089828501747556081668),(1723,68726724976693),(1727,1148550411634393254),(1728,2068969203979667413389927084244996),(1729,62129655373895),(1732,391835709717291015),(1737,14610330271413866733609),(1744,68726725247027),(1745,238715522013962260),(1755,98530332310453589293457414),(1756,1031448572636012581),(1757,16912310364),(1770,141304357847136),(1780,4612194985664661921840),(1783,563000534983155748),(1784,563012082606833700),(1785,77380660758732454125559833),(1787,1148519072331612183),(1805,100615448461408),(1806,824241753930367000),(1810,722987208043732522256977526788),(1820,391843406298685460),(1828,508963389318815791),(1829,172884213794315999365151217887529065201710),(1830,62129655373872),(1833,418872699906048006),(1841,463924642386616327),(1844,97314363261008),(1854,262474421489161483201370275844),(1865,495452589698260999),(1872,9445881522749001294014),(1876,454896551404675113),(1889,572019281996046430),(1902,932333093527847048),(1908,125909315928160),(1919,2150187984958800258231751212867623),(1955,980480551227301170646341804054),(1960,3579060193705750372372)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2741022 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x10c09180290f79 0xc3de402990f2 0x21e442786570036 0x63a001c0010052) (w 0x220409185bf067a 0xa441e825d0006 0xe00280010a1a 0x1461c81031101)) (q (w 0x35c6d180068053 0x213c440801b0f7a 0x400283ff0052 0x15b443c40038006) (w 0xe001805a800f 0x18742ac82250169 0x248c0448ec30fbe 0x17419a802713fa))) (q (q (w 0x21ac03b83d9005e 0x12fc1e482ff1156 0x1f2c06b80968037 0x22ac435801b0b7e) (w 0x4001887f05fe 0x35c01680968037 0xbfc00d87cb097e 0xc455886b10fe)) (q (w 0x6e001888d0002 0xe2401183b116f9 0xc94150821d058e 0x9740f982f7056a) (w 0x39c088884b0c1e 0x308c0a78f5106ae 0x22dc455886b01ae 0xc00d87cb10fe)))) (q (q (q (w 0x255a00dc003111a 0x30c36c88990496 0x22cc5418471001a 0x12419380eb0d0e) (w 0x21ac6d18c23029e 0x6c49e87cb1156 0x2234001887f0002 0xe05080018006)) (q (w 0x247c10782911485 0xa2a00dca751176 0x31146b5402785ae 0x71c0ce871b154a) (w 0x30c419083d50846 0x9c06c86150b06 0x10f443284bf1176 0x22243fa83ec8053))) (q (q (w 0xed404e402d897e 0x9c014802d03fa 0x21943e788bb0b06 0x30c421e815b097e) (w 0xa600086150006 0x43c2698b130811 0x93464883851a5a 0x3c406c80d112fa)) (q (w 0xa8c1bc8c1d19fe 0x9e40c581128087 0x1f3400a800f801e 0xc21f82fb0086) (w 0x1f02014c0010052 0x8fc6234043801a 0x97c24f8932808b 0x364418868507de))))) (q (q (q (q (w 0x22ec2c183bf004e 0x10f443284bf0792 0x185417f8c311ada 0xd4434286fa8093) (w 0x12e2a8820b01fe 0x134c25282191c71 0x12c1318409097a 0xd0c14c8cff183a)) (q (w 0x6bc0d882a303ea 0x12e02480f112fa 0x146426d82451bd1 0x1b7c642859108fa) (w 0xb24163832f0be2 0x2c3698d730046 0xb5c2f1810b0222 0x14625284388017))) (q (q (w 0x185c24983c9022d 0x352a02ac4b908c2 0x9f40288055127e 0x1b7434486b90dc2) (w 0x33a416240578dbe 0xb5c26b83071976 0x8a4584405b8b22 0x18c400a876b04ba)) (q (w 0x2060b6804480cb 0x16c4e3832500c9 0x1742df82fb00ae 0x2c0a9814b05ae) (w 0x401480030096 0xcbc2b280a28017 0x398a005c0010016 0x211c08783bb0bde)))) (q (q (q (w 0x3642f18d731062 0xf14242406581a2 0x39f2041c34309a6 0x3a4c4f988310182) (w 0x4041a180d101b2 0xcbc31f408780ca 0x21c2c88057127e 0x4041a1808304d2)) (q (w 0x2c06c806502a6 0xc02e800105f6 0xdbc15d400b8052 0x312c61985170a3a) (w 0xe5c41c839b10de 0xa400180490016 0x86c26f400b8002 0x17c46424057897a))) (q (q (w 0x8c26f82c708fa 0xc646b9872308a6 0x127c02886d70da6 0x42c0778111094a) (w 0x3684163406580ae 0x1a60348023026e 0x1a46b9841d19a9 0x138425c847d0ef2)) (q (w 0x12402b806509b6 0x3ac077811105ae 0x1da032c04b0216 0x5fc14140698086) (w 0x1a6028868d00d2 0x1b2c28b859d0da9 0xee445c81350bde 0x134c1bf83c900d2)))))) (q (q (q (q (q (w 0x19416b804b05f6 0x5fc012404b8766 0xa9c1bd80ba804b 0x4340128cd500e2) (w 0xeec25c847d08f2 0x1543598724804b 0x136455d8b3908a6 0x12417d8779004a)) (q (w 0x502012c3b305ae 0x13940128069979e 0x1dc17d804b0086 0x961d9806502a6) (w 0x3644188d730755 0x12c02885488097 0x398c087404b87c2 0x20c44238d730bde))) (q (q (w 0x129424f80511cfa 0x19602b80d101b2 0x12e459c8abb0085 0x12c03284db09c2) (w 0x9403b82fb00ae 0xf1c2b38e7c8097 0x36403b80430ef2 0x324a02bc26901a2)) (q (w 0x1a402b40658242 0x20c032804309ca 0x36402581010686 0x1dc02482fb004a) (w 0x417d800b0f72 0xbec3e280290006 0x2e43980038002 0x10a4022827f1121)))) (q (q (q (w 0x60c011810d01ce 0x1f438d83470d86 0x8e2ad816d0c2a 0x8c42d83771541) (w 0x5b4255855b112a 0x24cc6a28aa50be6 0x18c419889cb0dfa 0xecc16b83790672)) (q (w 0x3c41f40238f7e 0x8c007c885111e 0xe8c41f402386f2 0x3c011837907ba) (w 0x1f6c248400f86f2 0x44f5800e8047 0xe82007c00b0006 0x33b448e834903ea))) (q (q (w 0x307467f80f10532 0x3892012c6150546 0x156423e85f103ea 0x1b0c41886df0832) (w 0x157438d83ef0ad6 0xf7c3d884071d26 0xcd42c68a3b0642 0x4ac30a85bf118e)) (q (w 0x12ac1874029804a 0x3444187bf05f2 0xce4014807710a6 0x27ac01283b305ae) (w 0xecc1cf892e804b 0x12b41f3840e8053 0x20c437c873f06a2 0x102400b80290c92))))) (q (q (q (q (w 0x7d44be81b1035e 0x33fc0788299139a 0x120200bc2a3183a 0x12ac6fb82e9098e) (w 0xc3c15085f30946 0x20fc12e87bf1396 0x9400b8853111e 0xc000800b001e)) (q (w 0x14ca001c003110e 0x3bc1e0400b9062 0x130c2308abd08fe 0x8e412f400f87d6) (w 0xd740ed8786802f 0xa63188170804b 0x35ac36e87f7039d 0x21d40bb8455085a))) (q (q (w 0x1dc0068879109e 0x10e01480d101b2 0xc844f78251079d 0x67400d404b8c2a) (w 0x12740b680308037 0xc61348d6b1aee 0x19c50f84071a05 0xc400d843b0b2a)) (q (w 0x21cc0258875075a 0x18541908879109e 0x33406c80d10086 0xe0c75440298052) (w 0x10e151879504ea 0x5e1f88443002d 0x185461480430f81 0x340a28585139a)))) (q (q (q (w 0x30a401288f88087 0x1e5448e85850c2a 0x5c43940258546 0x161430a8c29004a) (w 0xc0148879123a 0x5c01240298002 0x64a00bc585123a 0x1cbc07f868b00d6)) (q (w 0x1b7436f86d9118e 0xc8435282d7004e 0x101c59b40258c2a 0x16542a084c500da) (w 0xce4012862f07f2 0x105c30a832105ae 0x244c0ab40258082 0x1a146a28d890582))) (q (q (w 0x1a2436c893f0d7a 0x3641ce86150642 0x2a025c0d101ae 0x12c1fc859500ce) (w 0xbe40e7400b8672 0xecc22a88250ace 0x1241ee404b85ae 0x1dc025830110ca)) (q (w 0x1041d982d70672 0x1e143424041887a 0x10b46b581cf0db2 0x34441817708aa) (w 0x34406c843d1116 0x7f4388800e8097 0x12401685830862 0x185443287cf097e))))))) (q (q (q (q (q (q (w 0x222c021804a801f 0x3e21e8041001e 0x220c1d680310015 0x185419085bf02ca) (w 0x312421e80cd073a 0x124432e81f08017 0x3640058cff01e2 0x3c190843d004a)) (q (w 0x1e9a005c6151892 0xd0c24282eb0b86 0xf2408081071aee 0x5c68280270036) (w 0x13443287cf097e 0x1854190843d0016 0xa4624800f073a 0x2ec2005c0030002))) (q (q (w 0xf1c06c800f8816 0x157420b8df104be 0x5e4f7817704a2 0x6e21a85ed0641) (w 0x9600080a110e5 0x28a013c00d00ed 0x1ca2014c2c91b72 0x2dac142402d82ee)) (q (w 0x1f0a020c1770ca6 0xe344dd81e711e6 0x1dac008806d02a6 0xd8c33c899f074e) (w 0x183c0bb87bf07b6 0xc94197839f002a 0x23b46b5802d0082 0x461a81770dfa)))) (q (q (q (w 0x1dc012800b0006 0x220c17d87c0802b 0x403b800d002a 0x221c0bd87c4802b) (w 0x400a802d8a96 0x17c45488ee8802b 0x272c35288590052 0x1efc429801b01ae)) (q (w 0xa64418341075a 0x37bc08084d31195 0x18fa021c2c90586 0x40404380830b86) (w 0x5d400d8271043e 0x87a024c04d0086 0x13400d89c700b6 0xc454181e48097))) (q (q (w 0x12c06680d1020e 0x5d408987c30092 0xeb4026804302da 0xbec00d87c10f72) (w 0x9400a80170052 0x3d1a021c0010006 0x36041638685020a 0x5b4201801f11da)) (q (w 0x13a408989530336 0xeb43dc87c30a6a 0x15449f401f8d4a 0x83402886b70c72) (w 0x17b42f88a910dbe 0x12602e82fb0036 0x1a145418d9303c9 0x12e352810d01d6))))) (q (q (q (q (w 0x1461f78a9310c1 0x1a3408d84630175 0x4141a180510d76 0x1e54163804b03be) (w 0x1a9400f805d0092 0x13400d85bf0c62 0xf0a00fc2fb0f72 0x31d40278485097a)) (q (w 0x79c0f182711506 0x3441608101020e 0x1ee4026801f01b2 0xca417d801b0f82) (w 0x6c0148043073e 0x54012800b002e 0x401680010006 0x1e7a001c79d0003))) (q (q (w 0xff414d400b8002 0x5600580030002 0x1e342f3855b02f5 0x9741c7895d088e) (w 0x4241ad86790466 0x543d6829b0016 0x1e5a00ac0030002 0x2c14d801503d2)) (q (w 0x1e3200ac0030002 0x140c2ad801782f6 0x2c00fc4e9075a 0x5a012c00104b6) (w 0x1ea401287a10aba 0x5e0058001002a 0x85426c858b1335 0x804252844b006a)))) (q (q (q (w 0x10cc27a864b02fe 0xd6c3d284e50aba 0x202012c60f0002 0x12a40bd8def0ab6) (w 0x943d0878d0662 0x1e8c3b687ad00ba 0x543d4800b002e 0x2aa012c0010006)) (q (w 0x2c00b80250c62 0xa6c00080150f52 0x10200ac0010006 0xc14d8015039a) (w 0x43d483cb0002 0x209459a800e802f 0x37c4128873d04be 0xa6c3d289ef0aba))) (q (q (w 0x5400b80030002 0x1e8429a801e801f 0x540058ad5001e 0x3e00080030536) (w 0x103430b85630075 0x2c40bd80db01a6 0x1e6419884a9125a 0x1eb4307835b0f4a)) (q (w 0xa6c00787a30eda 0xc00b800b002a 0x334018401f8002 0xc1d6829b05ae) (w 0x7c3c640258002 0x357c0f0401f8002 0x234037402989c6 0x113415f8255032e)))))) (q (q (q (q (q (w 0x34543d08ca9004a 0x1e8c6a181a90eda 0x1e5c15180f5001e 0xc14d801b003e) (w 0x1e9400a800b002e 0x2a543f140018002 0x212c0e580530a6a 0x21fc05b803d0462)) (q (w 0x1a0a001c0010f56 0xd4413b86f905be 0xb9c2c882a906a6 0x6a40428ca905ca) (w 0x3c4455886b0802 0x2dc01e82311096 0x72005c0010f56 0x1e240b086f708d2))) (q (q (w 0x17f44a989130836 0x5b416781990a06 0x14c27481130a6a 0xf41d680030016) (w 0x21fc05b800d1166 0x169a001c0010f56 0x8fc49c8213014a 0x2e00080030266)) (q (w 0x20e41e981bd09b9 0x123c6c9400f85b6 0x5608781e7151a 0x445fe82cf0279) (w 0x540318edd06c2 0x244c045877b02b2 0x58c0b681990716 0x13a408985350666)))) (q (q (q (w 0xdf4130800f00a6 0x1c10987bd029e 0x2c006887d109e 0xeb400180050f3a) (w 0x12dc0a3400f8002 0x39c01b8a5500b2 0x740a7877b0216 0x33407087bd1226)) (q (w 0x8c417e816d0332 0x4c02986090c06 0x1e74005800d10fa 0x560008003000a) (w 0x3e00a800f03dd 0x88454683091b25 0x162c2db80850b96 0x12dc306866f00a6))) (q (q (w 0x53c13084db1d42 0x156c3de849d06c2 0x19dc313839514ba 0x21f4427800702ce) (w 0x22043ce800b001a 0x40018005001e 0xbf433b830c8017 0x4c157860f0462)) (q (w 0x3c440800b03de 0x40018005001a 0xe001800510e6 0x1e7c005c0010129) (w 0xc3ce87a50f1a 0x1e32007c2db1072 0x43d28015812a 0xb6c41c8014802f))))) (q (q (q (q (w 0x1dc200ac0010f4a 0x12a40cf401b8002 0x1ea40aa807b0f1a 0xc27683cb047e) (w 0x7e3cf80010266 0x4ec49f82bf05c1 0x6a416d883908ee 0x21404c8302804b)) (q (w 0x23fc69f871b04e2 0x136a016c2db1072 0x118425c86170c66 0x1dfc012844b005a) (w 0x1743c684a9163a 0x1d92012c79d0f4a 0x1da437b81b30b2e 0x254c2ad841b06d6))) (q (q (w 0x14d400d85fd0a06 0x1ea401287a309d2 0x18c427683cb075a 0xc007879f003e) (w 0x90c0ae400f8002 0x5641c3832503a2 0x12a40cf822906c6 0x43c6879d1072)) (q (w 0x7e006887c8037 0x1ec3de81490ef5 0x7c439823f014a 0x7e00080030266) (w 0x9615980e105a9 0xb6c41c80dd0475 0x107c682402d81e2 0x3c41ce84bf005e)))) (q (q (q (w 0x1dac06683a4805f 0xeb411f807b0b52 0xc60008133014a 0x36ec067838512e1) (w 0xc6c7a880d5021e 0x20e4318814f0952 0xd600080f105b6 0x3c00f80030062)) (q (w 0x17c1f2401f804e 0x642c48079082a 0x24e430380a5060a 0xeb411f80450226) (w 0x4cc16d80030c62 0x9c00f80010b7e 0x7e00080248033 0x32a461d82e91b6d))) (q (q (w 0x20e4388868508c6 0xbca012c0f105b6 0x17c436a82e50e1e 0x147c28c85651112) (w 0x16341a4834b0f62 0x21e443b81a9118e 0xc01382db1072 0x171c01485188063)) (q (w 0x13243e3855b0b82 0x1ef45b783f70892 0x21e416d88390676 0x21cc00181a9075a) (w 0xa456c88728053 0xa6013803110ee 0x32c23480e102c1 0x244c20d877b0dee)))))))) (q (q (q (q (q (q (q (w 0x5b44a985030bfa 0x13a41d681130a6a 0x9c2df86310052 0x400c8003001e) (w 0x3c40948c608053 0xb621e802c8063 0x10f406f85831dfd 0x3c4039897b097e)) (q (w 0x14d4011403b8c2a 0x1f0c16d8839087a 0x8e00181cb004e 0x1062b184ab1485) (w 0x10438d845115fd 0x19c03580250e4e 0xec011803100da 0x2af40e582db1072))) (q (q (w 0xc013839d01e2 0x8e00780290032 0x34a40428c410ffd 0x9dc1a940418352) (w 0x2140dc859102d6 0x3c416d88390352 0xd3c2cb80ca8087 0x140c4a986f70836)) (q (w 0x1dac1d685350bfa 0x10c3e184e90f8a 0x20e43188035168a 0x3c014801905b6) (w 0x9c2df80230006 0x25fc1a940438002 0xb942c885ed06be 0x6a404281b905ce)))) (q (q (q (w 0x10142e4404581e2 0x100c2ad858b0f8e 0x1bac4a985030356 0x221c1d685350c1a) (w 0x20e40018631111e 0x221427485bf05b6 0xa402187bf008a 0x9c0118003001e)) (q (w 0x663cb800f8032 0x8e000860f03fd 0x1a9c32181a51c39 0x1e3404a87ad0046) (w 0xabc3cc879f0f4a 0xc3ce800f0032 0x29419140198002 0x21243db84a9030a))) (q (q (w 0x4cc001800d047e 0x8e007883f0002 0xa4a013c00f1079 0xc6c1308d8905a6) (w 0x1edc014c14f16de 0x20e400688490087 0x8c0138003108a 0x360078019107e)) (q (w 0x694011c01f05e1 0x409982af04de 0x12600081ea804f 0x9340f0816d0c49) (w 0x17042e38a75033a 0x21e44998a43064a 0xc254877f163a 0x3f410b404b8002))))) (q (q (q (q (w 0x8c40498881034a 0xfdc01382af0096 0x1ef403b80010006 0x6400688730092) (w 0x190c07d404b801e 0x8c43e688b1034a 0x4c00187c30eda 0x40248077055e)) (q (w 0x30cc3a5886e8027 0x2dbc6dd84bf0052 0x9c31880130952 0x402480770006) (w 0xdc1fa877c8027 0x8c40d28e1b0732 0x9c15786310cfa 0x4c02480770006))) (q (q (w 0x3c00c800d0096 0x386a001c0010cae 0x223c11885a1034a 0x4c0018001055e) (w 0x12c00c800f001a 0x3608f82208007 0xb52007c00105a1 0x411840138002)) (q (w 0x9e00082d88033 0x38a01bc00101c1 0x40c040498002 0x13600082ae8097) (w 0x742027c0010425 0x42d040518002 0x156000860880a7 0x189202bc0010c3d)))) (q (q (q (w 0x416540598002 0x176000862680b7 0xe42019c0010065 0x42aa405f8002) (w 0x1a6000869280cb 0x1dda037c0010725 0x432140718002 0x1f600088be80f7)) (q (w 0xf2040c00112e1 0x4004403d8002 0x20e00082e28013 0x8f2043c0010fb9) (w 0x405240898002 0x236000818c8117 0x2da047c001030d 0x414740938002))) (q (q (w 0x25e000831c812b 0x24204cc0010375 0x9c436e40018002 0x19400e409184ee) (w 0x12400e406580e2 0x2340094037806e 0x22c0ca409d8092 0x8cc33d8094813f)) (q (w 0x23401340a1809e 0x2bb45a880b2804f 0x12401340a389ca 0x27a00ec071003a) (w 0x11a013c075038a 0xaf40e2858b1cd2 0x3a024c07504b6 0xe2c047857b11fa)))))) (q (q (q (q (q (w 0x13c045867b0142 0x7140df800c801f 0x3e4023808f011a 0x320414f400d8116) (w 0x156c2b381090bc2 0x21f431c822f0466 0x12a45c18ac5088e 0x1ef40a783f707e6)) (q (w 0x21e4427887f0c2a 0x1e7443a88730066 0x113c18f40478006 0x1e412d8049001a) (w 0x53c18d80a310ee 0x743de887d007e 0x11c027800f00e2 0xcc0458879109e))) (q (q (w 0xc3ce887510e6 0x213c1f98008801b 0xfe001887910ea 0x21fc02781c10039) (w 0xcc04587bd007e 0x3441e80030f3a 0x3c049400d90e6 0x140e588a2801f)) (q (w 0x14e43ea403f8536 0xa6c25f80f1007e 0xfc00481ee807f 0x3e0068077001e) (w 0x3c006802d0029 0x5e3cc8016802b 0x20e4422800b0f6d 0x3c00680150012)))) (q (q (q (w 0xc0e48898801f 0x2a94325809a802b 0x18c425f8aa119ea 0xb6001855d0c2a) (w 0x3401fc0050125 0x25ec1ea857c808f 0x17bc230846300e6 0x69c12683490bd6)) (q (w 0x543ff8c8d0902 0x12fc07882db1072 0x34023800f0536 0x64002803c802b) (w 0x56006801503de 0x3c00a802f002d 0x164c01d402f801a 0x224c03e8491093e))) (q (q (w 0xa1c16d8839097e 0x1b3c140403b8006 0x290c67a854d0bde 0x185425f8a1f0902) (w 0x34141a4803b0aba 0xb6c0788839005e 0x340078015002e 0x224c00587c0802f)) (q (w 0x5c016800310ae 0x2e00a800f001a 0x3e00587e30019 0x18c04f81a10fad) (w 0x2c3cf80f10062 0x12ac7254015801a 0x214c44189331a8a 0xc006800b110e))))) (q (q (q (q (w 0xc94013801c802f 0x1f54320834b002e 0x221412c87db00c2 0x222c04587bf002a) (w 0x343cf800f01e2 0x2dac11740158016 0x5e36c871b02e6 0xc4033806b0049)) (q (w 0xd2c26280170f7e 0x1f6c03087d50c82 0x185444388530a72 0x3c40078abd1116) (w 0x1e7c0e588851106 0x54001800b001a 0x34004883e801b 0x214c1f1400d8016))) (q (q (w 0x220c007800d110e 0x12a005c0030016 0x72006c6890d7e 0x132c037400f8132) (w 0x15c1b483610022 0x202008c8970cea 0x112c21b4015819e 0x360158201001a)) (q (w 0x12140d083b71afd 0x3c407b84b70ffe 0x7604580e4802f 0x22d44408035007d) (w 0x22c00f8079003a 0x2c3d680af0f9a 0x2d3a00ec00b109a 0x1574219869b06b2)))) (q (q (q (w 0x74005888e803f 0x2bc04e8022803b 0x2c00e804d0116 0x25c1b18094803b) (w 0x7411986790212 0x1864006402380ee 0x7c5af8b4f03da 0x192c2728e490d36)) (q (w 0x1954010400d8aba 0x7e0a983ab0bc6 0xf4041847300b9 0xc045801d0b7e) (w 0x28cc22483588043 0xc6c25483f70702 0x842ae864b0f7a 0x8c43a88790f3a))) (q (q (w 0x22c00d40218006 0x1f0200dc0050126 0x960018841006a 0x1f0c000801f0ed5) (w 0x3c401a87c5001a 0x1b1c015804a801b 0x178c1c0877f1466 0x21143db814f0952)) (q (w 0x6c012855d001a 0x7401080050126 0x21a006c0231072 0x128c188401b8efe) (w 0x39245a7802b0036 0x1574272869b0866 0x394c09782ac8037 0x19b406680cf00d2))))))) (q (q (q (q (q (w 0x3c42df810f0216 0xc43987e31106 0x534000877c803f 0x1efc00d8885003e) (w 0x1f8c41f8883110e 0x74045879f10e6 0x6001800d0046 0x2a7c09285f1040d)) (q (w 0x36005855d170e 0x3a00dc32b189d 0x412e860f00f6 0x2c3d64001803a) (w 0x76008887c801f 0x1eac00e801105b9 0x15641a94011801e 0x400581a905ce))) (q (q (w 0x2b9c03f847d003b 0x1e8a00fc00109ca 0x136c25b801f11aa 0x1e743d087a502a2) (w 0x237a00fc0030952 0x5a4028838d03a6 0xa7422e8a650112 0xd8c3c6801f0ed2)) (q (w 0x3c00880770cf2 0x243cb80010f3e 0xfdc55d8cf8801f 0x22dc067847116de) (w 0x21bc45780050216 0x53c01980f11136 0x1f34001800b0002 0x2132008c00b001e)))) (q (q (q (w 0x223c008800b0012 0x158400e40098016 0x37cc042850f0f82 0x14e43e181a90372) (w 0xc000803301e2 0x56414680508023 0x11740878063133e 0x3c43e58789029e)) (q (w 0xc0008033168a 0x179408a87c2803b 0x4422e829d002e 0x19e45a280f10ed6) (w 0x4600180010066 0x36ec21282b11671 0x4425483f716de 0x3c45a28343003a))) (q (q (w 0x2401980051072 0xc000800b001e 0x109425c80388023 0x53c1fb8b6f1576) (w 0x211442081ef0f6e 0x3c41c80330022 0x102008c0030002 0x3c40d188851baa)) (q (w 0x24008883f10e6 0x3e03b8001001e 0x14c02d813900bd 0x2400780770032) (w 0x3e01988728013 0x2582008c0010006 0x81c22580f31b26 0x18fc6d081790402))))) (q (q (q (q (w 0x1cf40a183810efe 0x157432584a90036 0x1e3400580010012 0x1e943d087990f2e) (w 0x1e7c3ce80050f56 0xc9402c40178006 0x12a4519863f02da 0x1eac2ae80170f1a)) (q (w 0x1e84004879f000a 0x172200bc0030f3a 0x2440fd872b06aa 0x2c2ae827104f6) (w 0x362400a401d8002 0x53c7a882610636 0x1c00287e30f96 0x440f788390012))) (q (q (w 0x5a002c001002e 0x1e0008003001e 0x13c057807b00c9 0x13400c803d00aa) (w 0x1f02002c00b000a 0x20e444988830052 0xc00b80110012 0x112c100400f8002)) (q (w 0x15744b08e4d05be 0x193200ac0010012 0x31844b38267166a 0xd4c0d381dd03b2) (w 0x3400a827704e2 0x2407883430aba 0x5c3e2800b0002 0x3c00b80110f7e)))) (q (q (q (w 0x1b41854015800a 0x360c1fd401f8002 0x9dc138801d057e 0x400580090aba) (w 0xb7c55d8706803b 0x3400e8e4d0ba2 0x11400d8887003e 0x3c2ae8015006a)) (q (w 0x4407880050012 0x360058001002e 0x344228043107d 0x4441c80050012) (w 0x1f02006c001002e 0xae4009400f8006 0x1ec008c03700ca 0x2c02680190f9a))) (q (q (w 0xa2007c009001e 0x5c00784a91b76 0x431880091542 0x6400840018006) (w 0x4447888300f6 0x3402680050012 0x58003000e 0x0)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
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
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h52 h58 h59 h64 h78 h79 h96 h100 h106 h108 h122 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u107 := (R u108 (R u106 (R u100 Z2251 100) 106) 108)
  have u112 := (R u108 (R u106 (R u100 Z2260 100) 106) 108)
  have u124 := (R u108 (R u106 (R u100 Z2263 100) 106) 108)
  have u76 := (R u108 (R u106 (R u100 Z2264 100) 106) 108)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2741022 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4014,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1041,(R u101 (R Z1904 u69 69) 101),(R u121 Z2940 121)⟩,⟨⟨Z262,(R Z4132 u107 107),Z262,Z262⟩,(R Z1206 u32 32),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3318⟩,⟨Z566,Z1422,Z2586,Z3612⟩,⟨Z904,(R u96 Z1647 96),Z2797,Z3911⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4034,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 (R Z1075 u69 69) 85),Z1958,Z3129⟩,⟨⟨(R Z376 u136 136),Z4150,(R Z376 u136 136),(R Z376 u136 136)⟩,Z1235,Z2333,Z3382⟩,⟨(R u79 Z660 79),(R u85 Z1493 85),(R (R Z2620 u59 59) u179 179),Z3670⟩,⟨Z936,(R u101 (R u65 Z1703 65) 101),Z2830,(R Z3932 u76 76)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4057,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u85 Z1112 85),(R u101 Z1998 101),Z3186⟩,⟨(R u65 Z440 65),Z1305,Z2390,Z3489⟩,⟨(R u79 Z772 79),(R u96 Z1539 96),Z2686,Z3752⟩,⟨Z970,(R Z1788 u36 36),Z2862,(R Z3953 u78 78)⟩⟩,⟨⟨⟨Z139,Z4092,Z139,Z139⟩,(R u85 Z1166 85),(R u57 Z2076 57),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u106 Z495 106),(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3545⟩,⟨(R u21 (R u1 Z847 1) 21),(R u96 Z1588 96),Z2766,Z3854⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u108 (R u100 Z1861 100) 108),Z2908,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4018,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u21 Z1050 21),(R u37 Z1908 37),(R u121 Z2944 121)⟩,⟨⟨Z286,(R Z4136 u112 112),Z286,Z286⟩,(R u96 Z1216 96),(R u37 Z2278 37),Z3323⟩,⟨(R (R Z587 u44 44) u140 140),Z1447,(R Z2592 u122 122),Z3635⟩,⟨Z921,(R u96 Z1654 96),Z2803,Z3916⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4041 u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1080 21),(R u37 Z1969 37),(R u121 Z3143 121)⟩,⟨⟨Z402,Z4155,Z402,Z402⟩,(R u57 Z1248 57),Z2345,Z3420⟩,⟨Z683,Z1507,Z2642,Z3692⟩,⟨Z945,(R (R Z1734 u36 36) u42 42),Z2839,(R Z3936 u76 76)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4061,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u21 Z1132 21),Z2019,Z3200⟩,⟨(R u65 Z450 65),(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2408 u15 15),Z3498⟩,⟨(R u79 Z776 79),Z1566,Z2700,Z3774⟩,⟨Z980,Z1810,(R (R (R Z2880 u52 52) u64 64) u184 184),(R Z3957 u78 78)⟩⟩,⟨⟨⟨Z152,Z4096,Z152,Z152⟩,(R u85 Z1171 85),(R u121 (R u106 Z2100 106) 121),Z3258⟩,⟨Z515,Z1369,(R u121 Z2516 121),Z3550⟩,⟨(R u85 (R u65 Z873 65) 85),(R u79 Z1595 79),Z2771,(R Z3895 u76 76)⟩,⟨Z1016,(R u37 Z1875 37),(R u57 Z2923 57),(R Z4000 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4025 u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1061 85),(R u37 Z1914 37),(R u121 Z3040 121)⟩,⟨⟨(R u79 Z334 79),Z4141,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1221,(R u37 Z2291 37),Z3351⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u21 Z1458 21),Z2607,Z3645⟩,⟨Z925,(R u96 Z1658 96),Z2813,(R Z3921 u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4045,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1102 u150 150),(R u37 Z1974 37),Z3158⟩,⟨⟨Z406,Z4161,Z406,Z406⟩,(R u121 Z1268 121),(R u106 Z2361 106),Z3430⟩,⟨(R Z693 u142 142),Z1519,Z2646,Z3701⟩,⟨Z956,(R u100 Z1754 100),Z2849,(R Z3942 u78 78)⟩⟩,⟨⟨⟨(R Z113 u131 131),(R Z4084 u107 107),(R Z113 u131 131),(R Z113 u131 131)⟩,(R u21 Z1142 21),(R Z2033 u36 36),(R Z3207 u122 122)⟩,⟨Z462,(R Z1336 u122 122),Z2437,Z3505⟩,⟨Z792,(R (R Z1577 u15 15) u32 32),(R u37 (R u21 Z2720 21) 37),Z3816⟩,⟨Z985,(R u108 (R u100 Z1849 100) 108),(R (R (R Z2885 u52 52) u64 64) u184 184),Z3982⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4102,(R Z164 u36 36),(R Z164 u36 36)⟩,Z1189,(R u106 Z2152 106),Z3262⟩,⟨Z522,Z1387,Z2551,Z3599⟩,⟨Z895,(R u79 Z1599 79),Z2778,Z3900⟩,⟨Z1022,(R u101 Z1889 101),(R u57 Z2927 57),Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4029,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1066 85),(R u101 Z1938 101),(R u57 Z3112 57)⟩,⟨⟨(R Z349 u69 69),Z4146,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u96 Z1226 96),(R u101 Z2317 101),Z3359⟩,⟨(R (R Z640 u5 5) u15 15),(R u85 Z1475 85),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3663⟩,⟨Z929,(R u37 (R u1 Z1677 1) 37),Z2823,(R Z3926 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4051,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1108 85),(R u101 Z1987 101),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u1 Z421 1),(R u121 Z1280 121),Z2383,Z3447⟩,⟨(R u79 Z757 79),(R u96 Z1527 96),(R u100 Z2679 100),Z3742⟩,⟨Z962,Z1782,Z2855,(R Z3947 u78 78)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4088,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1156 85),(R u100 Z2049 100),Z3226⟩,⟨Z473,(R Z1340 u122 122),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3521⟩,⟨(R u96 (R u79 Z811 79) 96),(R u96 Z1584 96),(R u101 (R u85 Z2746 85) 101),Z3821⟩,⟨Z990,(R u100 Z1854 100),Z2899,Z3986⟩⟩,⟨⟨⟨(R u100 Z183 100),(R Z4127 u107 107),(R u100 Z183 100),(R u100 Z183 100)⟩,Z1198,Z2181,(R u96 Z3299 96)⟩,⟨(R Z538 u15 15),Z1391,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3608⟩,⟨Z899,(R u96 Z1640 96),Z2793,Z3905⟩,⟨Z1037,(R u101 Z1895 101),(R u121 Z2936 121),Z4008⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4015,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1044 21),Z1905,(R u121 Z2941 121)⟩,⟨⟨(R Z268 u5 5),(R Z4133 u112 112),(R Z268 u5 5),(R Z268 u5 5)⟩,(R u96 Z1213 96),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3319⟩,⟨Z567,(R u96 Z1425 96),(R Z2588 u122 122),Z3613⟩,⟨Z906,(R u96 Z1650 96),Z2798,Z3912⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4036,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1076,(R u37 Z1959 37),(R u121 Z3132 121)⟩,⟨⟨(R Z378 u136 136),Z4152,(R Z378 u136 136),(R Z378 u136 136)⟩,(R u57 Z1239 57),Z2339,Z3384⟩,⟨(R (R Z669 u69 69) u78 78),Z1496,Z2627,Z3689⟩,⟨Z941,(R u101 (R u65 Z1704 65) 101),Z2832,(R Z3933 u76 76)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4058,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1129,(R u101 Z2000 101),Z3187⟩,⟨(R u65 Z441 65),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2394,Z3491⟩,⟨(R u79 Z773 79),(R u96 Z1541 96),(R u100 Z2689 100),Z3756⟩,⟨Z971,(R u100 Z1797 100),Z2863,(R Z3954 u78 78)⟩⟩,⟨⟨⟨Z141,Z4093,Z141,Z141⟩,(R u85 Z1167 85),(R u57 Z2080 57),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u106 Z505 106),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2488,Z3546⟩,⟨(R u21 (R u1 Z849 1) 21),(R u96 (R u79 Z1589 79) 96),Z2767,Z3866⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u108 (R u100 Z1862 100) 108),Z2909,(R Z3997 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4020,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1057 21),(R u37 Z1910 37),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R Z4137 u112 112),(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,(R u96 Z1217 96),(R u37 Z2281 37),Z3325⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u21 Z1449 21),(R Z2593 u122 122),Z3641⟩,⟨Z922,(R u96 Z1655 96),Z2806,Z3917⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4042,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1081 21),(R u37 Z1970 37),(R u121 Z3144 121)⟩,⟨⟨Z403,Z4158,Z403,Z403⟩,(R u57 Z1251 57),Z2349,Z3424⟩,⟨Z684,Z1510,Z2643,Z3694⟩,⟨Z946,(R u100 Z1750 100),Z2840,(R Z3938 u76 76)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4063,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1133 21),Z2025,Z3204⟩,⟨Z455,Z1319,(R u79 Z2424 79),Z3500⟩,⟨Z777,Z1571,(R u37 (R u21 Z2710 21) 37),Z3810⟩,⟨Z981,(R Z1817 u107 107),(R (R (R Z2881 u52 52) u64 64) u184 184),(R Z3959 u78 78)⟩⟩,⟨⟨⟨Z155,Z4099,Z155,Z155⟩,Z1180,(R u108 (R u106 Z2144 106) 108),Z3259⟩,⟨Z516,Z1375,Z2537,Z3551⟩,⟨(R u85 (R u65 Z875 65) 85),(R u79 Z1596 79),Z2773,(R Z3896 u78 78)⟩,⟨Z1017,(R u37 Z1879 37),(R u57 Z2924 57),Z4001⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4026,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1062 85),(R Z1931 u166 166),Z3105⟩,⟨⟨(R u79 Z335 79),Z4142,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u96 Z1222 96),(R Z2299 u173 173),Z3352⟩,⟨Z618,(R u21 Z1461 21),Z2610,Z3649⟩,⟨Z926,Z1659,Z2814,(R Z3922 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4046,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1103 85),(R Z1983 u167 167),Z3167⟩,⟨⟨(R u1 Z408 1),Z4163,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u121 Z1271 121),(R u106 Z2372 106),Z3443⟩,⟨(R Z695 u142 142),Z1520,Z2674,Z3703⟩,⟨Z957,(R u106 Z1755 106),Z2850,(R Z3943 u78 78)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4085 u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1143 21),(R Z2034 u36 36),(R Z3209 u122 122)⟩,⟨Z465,(R Z1337 u122 122),Z2439,Z3506⟩,⟨Z795,(R u96 Z1580 96),(R u101 (R u85 Z2736 85) 101),Z3817⟩,⟨Z986,(R u100 Z1851 100),Z2887,Z3983⟩⟩,⟨⟨⟨(R u100 Z174 100),(R (R Z4124 u107 107) u112 112),(R u100 Z174 100),(R u100 Z174 100)⟩,Z1192,(R u108 (R u106 Z2156 106) 108),Z3263⟩,⟨Z528,Z1388,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3602⟩,⟨Z896,(R u96 Z1634 96),Z2790,Z3901⟩,⟨Z1026,(R u101 Z1890 101),(R u57 Z2928 57),Z4005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4030,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1068 85),(R u101 Z1939 101),(R u57 Z3117 57)⟩,⟨⟨Z353,Z4147,Z353,Z353⟩,Z1227,Z2325,Z3372⟩,⟨(R (R Z642 u5 5) u15 15),(R u85 Z1482 85),(R (R Z2617 u52 52) u179 179),Z3665⟩,⟨Z930,(R u37 (R u1 Z1678 1) 37),Z2824,(R Z3927 u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4052,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1109 85),(R u101 Z1995 101),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R Z429 u137 137),Z1288,Z2385,Z3449⟩,⟨(R u79 Z761 79),(R u96 Z1530 96),Z2680,Z3746⟩,⟨Z967,Z1785,Z2856,(R Z3948 u78 78)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4089,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1157 85),(R u100 Z2050 100),Z3227⟩,⟨Z476,Z1341,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3522⟩,⟨Z830,(R u96 (R u79 Z1585 79) 96),Z2753,Z3823⟩,⟨Z992,(R u108 (R u100 Z1855 100) 108),Z2901,Z3989⟩⟩,⟨⟨⟨(R u100 Z186 100),(R Z4128 u107 107),(R u100 Z186 100),(R u100 Z186 100)⟩,Z1201,Z2185,(R u96 Z3305 96)⟩,⟨(R u79 Z550 79),Z1392,Z2571,Z3609⟩,⟨Z900,(R u96 Z1641 96),Z2794,(R Z3908 u107 107)⟩,⟨Z1038,(R u101 Z1896 101),(R u121 Z2937 121),Z4009⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4016,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u21 Z1046 21),(R u37 Z1906 37),(R u121 Z2942 121)⟩,⟨⟨(R Z270 u5 5),(R Z4134 u112 112),(R Z270 u5 5),(R Z270 u5 5)⟩,Z1214,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3321⟩,⟨Z570,(R u96 Z1431 96),(R Z2589 u122 122),Z3632⟩,⟨Z908,(R u96 Z1652 96),Z2799,Z3913⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4037,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1077 21),(R u37 Z1960 37),(R u121 Z3137 121)⟩,⟨⟨Z400,Z4153,Z400,Z400⟩,(R u57 Z1242 57),Z2343,Z3412⟩,⟨Z672,Z1500,Z2630,Z3690⟩,⟨Z943,Z1712,Z2837,(R Z3934 u76 76)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4059,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1130 21),Z2009,Z3198⟩,⟨(R u65 Z443 65),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2399,Z3495⟩,⟨(R u79 Z774 79),Z1544,(R u100 Z2692 100),Z3765⟩,⟨Z972,(R u100 Z1798 100),Z2869,(R Z3955 u78 78)⟩⟩,⟨⟨⟨Z146,Z4094,Z146,Z146⟩,(R u85 Z1168 85),(R Z2086 u42 42),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R (R Z506 u76 76) u78 78),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u57 Z2490 57),Z3547⟩,⟨(R u85 (R u65 Z862 65) 85),(R u79 Z1591 79),Z2768,Z3867⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u100 Z1867 100),Z2910,(R Z3998 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4021,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1911 37),(R u121 Z3036 121)⟩,⟨⟨(R (R Z324 u5 5) u15 15),(R Z4139 u112 112),(R (R Z324 u5 5) u15 15),(R (R Z324 u5 5) u15 15)⟩,Z1218,(R u37 Z2284 37),Z3327⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u21 Z1452 21),Z2594,Z3642⟩,⟨Z923,(R u96 Z1656 96),Z2811,(R (R Z3918 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4043,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1083 21),(R u37 Z1971 37),(R u121 Z3150 121)⟩,⟨⟨Z404,Z4159,Z404,Z404⟩,Z1256,(R Z2351 u42 42),Z3425⟩,⟨Z687,Z1517,Z2644,Z3696⟩,⟨Z953,(R u106 (R u100 Z1752 100) 106),Z2841,(R Z3939 u76 76)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4064,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1140 21),Z2026,(R Z3205 u122 122)⟩,⟨Z459,Z1322,(R u79 Z2428 79),Z3501⟩,⟨Z788,(R (R Z1574 u15 15) u32 32),(R u37 (R u21 Z2716 21) 37),Z3811⟩,⟨Z982,(R u108 (R u100 Z1846 100) 108),(R (R Z2882 u52 52) u184 184),(R Z3960 u78 78)⟩⟩,⟨⟨⟨Z158,Z4100,Z158,Z158⟩,Z1182,(R u108 (R u106 Z2147 106) 108),Z3260⟩,⟨Z520,Z1381,Z2541,Z3557⟩,⟨Z883,Z1597,Z2776,Z3898⟩,⟨Z1018,(R u37 Z1885 37),(R u57 Z2925 57),Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4027,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1064 85),(R u101 Z1934 101),(R u57 Z3106 57)⟩,⟨⟨Z336,Z4143,Z336,Z336⟩,(R u96 Z1223 96),(R u101 Z2304 101),Z3353⟩,⟨Z625,(R u21 Z1462 21),Z2613,Z3651⟩,⟨Z927,(R u37 (R u1 Z1666 1) 37),Z2815,(R Z3923 u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4048,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1106 85),(R u101 Z1985 101),Z3168⟩,⟨⟨(R u1 Z415 1),Z4164,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u121 Z1274 121),(R (R Z2379 u78 78) u112 112),Z3445⟩,⟨(R u79 Z751 79),(R Z1521 u32 32),(R u100 Z2676 100),Z3704⟩,⟨Z958,(R u106 Z1758 106),Z2851,(R Z3944 u78 78)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4086 u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1144 21),(R u100 Z2043 100),(R Z3210 u122 122)⟩,⟨Z470,(R Z1338 u122 122),Z2444,Z3517⟩,⟨(R (R Z798 u15 15) u32 32),(R u96 (R u79 Z1582 79) 96),(R u101 (R u85 Z2742 85) 101),Z3818⟩,⟨Z988,(R u108 (R u100 Z1852 100) 108),Z2888,Z3984⟩⟩,⟨⟨⟨(R u100 Z177 100),(R Z4125 u107 107),(R u100 Z177 100),(R u100 Z177 100)⟩,Z1194,(R u106 Z2161 106),Z3292⟩,⟨Z532,Z1389,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3603⟩,⟨Z897,(R u96 Z1635 96),Z2791,Z3902⟩,⟨Z1029,(R u101 Z1892 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4006⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4032,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1069 85),(R u101 Z1941 101),(R u57 Z3118 57)⟩,⟨⟨Z373,Z4148,Z373,Z373⟩,(R u96 Z1228 96),Z2329,Z3373⟩,⟨(R (R Z644 u5 5) u15 15),(R u85 Z1488 85),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3666⟩,⟨Z932,(R u101 (R u65 Z1692 65) 101),Z2825,(R (R Z3930 u76 76) u107 107)⟩⟩,⟨⟨⟨Z87,(R Z4055 u107 107),Z87,Z87⟩,(R u85 Z1110 85),(R u101 Z1996 101),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z434 65),Z1293,Z2387,Z3469⟩,⟨(R u79 Z765 79),Z1533,(R u100 Z2683 100),Z3747⟩,⟨Z968,(R Z1786 u36 36),Z2858,(R (R Z3951 u78 78) u107 107)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4090,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1158 85),(R u100 Z2056 100),Z3231⟩,⟨(R Z481 u42 42),Z1352,(R (R Z2459 u64 64) u176 176),Z3524⟩,⟨(R u21 (R u1 Z836 1) 21),(R u96 Z1586 96),Z2764,Z3824⟩,⟨Z995,(R u108 (R u100 Z1858 100) 108),Z2906,Z3990⟩⟩,⟨⟨⟨Z247,(R Z4129 u107 107),Z247,Z247⟩,(R Z1203 u32 32),Z2188,(R (R Z3311 u112 112) u124 124)⟩,⟨(R u79 Z555 79),Z1393,Z2574,Z3610⟩,⟨Z901,(R u96 Z1643 96),Z2795,(R Z3909 u112 112)⟩,⟨Z1039,(R u101 Z1898 101),(R u121 Z2938 121),Z4010⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4017,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1049 21),(R u37 Z1907 37),(R u121 Z2943 121)⟩,⟨⟨(R Z272 u5 5),(R Z4135 u112 112),(R Z272 u5 5),(R Z272 u5 5)⟩,Z1215,Z2276,Z3322⟩,⟨Z576,(R (R Z1444 u76 76) u124 124),(R Z2591 u122 122),Z3633⟩,⟨Z920,(R u96 Z1653 96),Z2802,Z3914⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4040 u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1078 21),(R u37 Z1961 37),(R u121 Z3138 121)⟩,⟨⟨Z401,Z4154,Z401,Z401⟩,(R u57 Z1245 57),Z2344,Z3417⟩,⟨Z674,Z1506,Z2641,Z3691⟩,⟨Z944,Z1731,Z2838,(R Z3935 u76 76)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4060,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1131 21),Z2011,Z3199⟩,⟨(R u65 Z447 65),(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2406 u15 15),Z3496⟩,⟨(R u79 Z775 79),Z1553,(R Z2695 u124 124),Z3767⟩,⟨Z979,(R u100 Z1801 100),Z2875,(R Z3956 u78 78)⟩⟩,⟨⟨⟨Z149,Z4095,Z149,Z149⟩,(R u85 Z1170 85),(R u121 (R u106 Z2096 106) 121),Z3252⟩,⟨Z512,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2511,Z3548⟩,⟨(R u85 (R u65 Z868 65) 85),Z1592,Z2770,Z3868⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u37 Z1873 37),Z2911,(R Z3999 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4024 u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1060 85),(R u37 Z1913 37),(R u121 Z3038 121)⟩,⟨⟨(R u79 Z331 79),(R Z4140 u112 112),(R u79 Z331 79),(R u79 Z331 79)⟩,(R u96 Z1219 96),(R u37 Z2287 37),Z3328⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u21 Z1456 21),Z2606,Z3644⟩,⟨Z924,(R u96 Z1657 96),Z2812,(R Z3920 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4044,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1085 21),(R u37 Z1972 37),Z3155⟩,⟨⟨Z405,Z4160,Z405,Z405⟩,(R u121 Z1265 121),(R Z2354 u42 42),Z3427⟩,⟨Z690,Z1518,Z2645,Z3697⟩,⟨Z954,(R u106 (R u100 Z1753 100) 106),Z2842,(R Z3941 u78 78)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4083 u107 107),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1141 21),Z2031,(R Z3206 u122 122)⟩,⟨Z460,Z1328,(R (R Z2429 u107 107) u112 112),Z3503⟩,⟨Z790,(R Z1575 u32 32),(R u37 (R u21 Z2719 21) 37),Z3814⟩,⟨Z983,(R u100 Z1848 100),(R (R (R Z2884 u52 52) u64 64) u184 184),Z3981⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4101,(R Z163 u36 36),(R Z163 u36 36)⟩,Z1188,(R u106 Z2150 106),Z3261⟩,⟨Z521,Z1384,Z2548,Z3598⟩,⟨Z894,(R u79 Z1598 79),Z2777,Z3899⟩,⟨Z1019,(R u37 (R Z1888 u5 5) 37),(R u57 Z2926 57),Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4028,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1065 85),(R u101 Z1937 101),(R u57 Z3111 57)⟩,⟨⟨(R u79 Z346 79),Z4144,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u96 Z1225 96),(R u101 Z2310 101),Z3357⟩,⟨(R (R Z639 u5 5) u15 15),(R Z1470 u157 157),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3661⟩,⟨Z928,(R u37 (R u1 Z1672 1) 37),Z2816,(R Z3924 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4049,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1107 85),(R u101 Z1986 101),Z3178⟩,⟨⟨(R u1 Z417 1),Z4167,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u121 Z1277 121),Z2382,Z3446⟩,⟨(R u79 Z755 79),(R Z1524 u32 32),Z2677,Z3706⟩,⟨Z959,Z1765,Z2852,(R Z3945 u78 78)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4087,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1154 u151 151),(R u100 Z2044 100),Z3211⟩,⟨Z471,(R Z1339 u122 122),Z2450,Z3519⟩,⟨(R (R Z801 u15 15) u32 32),(R u96 Z1583 96),(R u101 (R u85 Z2745 85) 101),Z3820⟩,⟨Z989,(R u108 (R u100 Z1853 100) 108),Z2889,Z3985⟩⟩,⟨⟨⟨(R u100 Z180 100),(R Z4126 u107 107),(R u100 Z180 100),(R u100 Z180 100)⟩,Z1195,(R (R u106 Z2168 106) u122 122),(R u96 Z3294 96)⟩,⟨(R Z533 u15 15),Z1390,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3604⟩,⟨Z898,(R u96 Z1637 96),Z2792,Z3904⟩,⟨Z1036,(R u101 Z1894 101),(R u121 Z2935 121),Z4007⟩⟩⟩,⟨⟨⟨⟨Z35,Z4033,Z35,Z35⟩,(R u85 Z1073 85),Z1957,(R u57 Z3124 57)⟩,⟨⟨(R Z375 u136 136),Z4149,(R Z375 u136 136),(R Z375 u136 136)⟩,Z1231,Z2332,Z3375⟩,⟨(R u79 Z656 79),(R u85 Z1490 85),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3668⟩,⟨Z934,(R u101 (R u65 Z1698 65) 101),Z2829,(R (R Z3931 u76 76) u112 112)⟩⟩,⟨⟨⟨Z88,(R Z4056 u112 112),Z88,Z88⟩,(R u85 Z1111 85),(R u101 Z1997 101),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z437 65),Z1296,Z2388,Z3488⟩,⟨(R u79 Z771 79),(R u96 Z1537 96),(R u100 Z2685 100),Z3749⟩,⟨Z969,(R Z1787 u36 36),Z2859,(R (R Z3952 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4091,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1159 85),Z2064,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R Z484 u42 42),Z1358,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3525⟩,⟨(R u21 (R u1 Z842 1) 21),(R u96 (R u79 Z1587 79) 96),Z2765,Z3825⟩,⟨Z1001,(R u108 (R u100 Z1859 100) 108),Z2907,Z3991⟩⟩,⟨⟨⟨Z261,(R Z4131 u107 107),Z261,Z261⟩,(R Z1204 u32 32),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3317⟩,⟨(R (R Z562 u76 76) u107 107),(R u96 Z1421 96),Z2583,Z3611⟩,⟨Z903,(R u96 Z1645 96),Z2796,Z3910⟩,⟨Z1040,(R u101 Z1901 101),(R u121 Z2939 121),Z4013⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
