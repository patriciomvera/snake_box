import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2695665 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490145) (lf 57349) (lf 57349)) (lf 128104984289447) (lf 128106595147913) (lf 909419)) (node (node (lf 900799099506311300) (lf 131951059927056) (lf 900799099506311300) (lf 900799099506311300)) (lf 35737416622121) (lf 1712209) (lf 679987)) (node (node (lf 5838659603) (lf 116560312827956) (lf 5838659603) (lf 5838659603)) (lf 106115288719541) (lf 136904298930391) (lf 3178761)) (node (node (lf 8191210140627843072142) (lf 16107765872) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 175926223028272) (lf 53332690051153) (lf 3506485))) (node (node (node (lf 1089541) (lf 3244397) (lf 1089541) (lf 1089541)) (lf 483373) (lf 876623) (lf 139104127590605)) (node (node (lf 113810124972175) (lf 15771877406) (lf 113810124972175) (lf 113810124972175)) (lf 91882494582086001678942224) (lf 123709085556937) (lf 3080313)) (node (node (lf 118209782210711) (lf 125356540198966) (lf 118209782210711) (lf 118209782210711)) (lf 8254873627) (lf 14832853147) (lf 3326231)) (node (node (lf 55528357437477) (lf 15772336214) (lf 55528357437477) (lf 55528357437477)) (lf 9445602264933595545760) (lf 9445746396616225063072) (lf 3440961))) (node (node (node (lf 11074183301) (lf 3252619) (lf 11074183301) (lf 11074183301)) (lf 1053944579064430754) (lf 6241787981) (lf 132507192058063)) (node (node (lf 5570207763) (lf 15033720928) (lf 5570207763) (lf 5570207763)) (lf 8855234388183685070992) (lf 5839151123) (lf 210014908956734)) (node (node (lf 10404369013426501148690) (lf 15772155968) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 139101174472877) (lf 139103322218709) (lf 3178789)) (node (node (lf 30239724216359) (lf 16913301604) (lf 30239724216359) (lf 30239724216359)) (lf 11953940561512599404548) (lf 1612349146651181126) (lf 3244363))) (node (node (node (lf 11208417415) (lf 3539327) (lf 11208417415) (lf 11208417415)) (lf 7449485359) (lf 8707854109071898083468) (lf 132507192107185)) (node (node (lf 434197) (lf 13423149096) (lf 434197) (lf 434197)) (lf 846777897163456660) (lf 1540282755446358086) (lf 1157561459784024256)) (node (node (lf 1279072875734794252) (lf 876611) (lf 1279072875734794252) (lf 1279072875734794252)) (lf 4228309023) (lf 6376087583) (lf 3195179)) (node (lf 127005875364007) (lf 118211393167559) (lf 132506789404841) (lf 3539285)))) (node (node (node (node (lf 548883) (lf 3195235) (lf 548883) (lf 548883)) (lf 101716168319113) (lf 128107668906121) (lf 1958123)) (node (node (lf 5167521805) (lf 92369580261406) (lf 5167521805) (lf 5167521805)) (lf 62126769446959) (lf 62128917192781) (lf 2040021)) (node (node (lf 3691175943) (lf 126455917625396) (lf 3691175943) (lf 3691175943)) (lf 136901614297257) (lf 136904298930377) (lf 3326217)) (node (node (lf 123708011454623) (lf 123159530176596) (lf 123708011454623) (lf 123708011454623)) (lf 106115691389105) (lf 193520556818512) (lf 3424567))) (node (node (node (lf 4630585349) (lf 3211631) (lf 4630585349) (lf 4630585349)) (lf 876591) (lf 1695949) (lf 8855504637150434525356)) (node (node (lf 26939175837705) (lf 11275624488) (lf 26939175837705) (lf 26939175837705)) (lf 106114751783057) (lf 123709085556881) (lf 17249018073)) (node (node (lf 963870385950048390) (lf 131953610063926) (lf 963870385950048390) (lf 963870385950048390)) (lf 1548349) (lf 53332555817045) (lf 3473689)) (node (node (lf 55528894341157) (lf 125359358771296) (lf 55528894341157) (lf 55528894341157)) (lf 1597507) (lf 59930162520101) (lf 3547567))) (node (node (node (lf 1543577607) (lf 3449251) (lf 1543577607) (lf 1543577607)) (lf 7315267629) (lf 7315497029) (lf 1080995317913600174)) (node (node (lf 82814444134824463330082835) (lf 1335403) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3959873587) (lf 51132995624981) (lf 141304224751841)) (node (node (lf 120409073868947) (lf 1638467) (lf 120409073868947) (lf 120409073868947)) (lf 35738356244535) (lf 1135028616763703500) (lf 3326245)) (node (node (lf 56627600613383) (lf 136354877866086) (lf 56627600613383) (lf 56627600613383)) (lf 117111478853765) (lf 128108608413863) (lf 3178833))) (node (node (node (lf 1140924423) (lf 98965710602256) (lf 1140924423) (lf 1140924423)) (lf 4228243471) (lf 7449747535) (lf 132507057660081)) (node (node (lf 5704687637) (lf 125355600674856) (lf 5704687637) (lf 5704687637)) (lf 1396149973036711958) (lf 122610110881991) (lf 3227907)) (node (node (lf 10551960965571011592206) (lf 16107724912) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 106115691405471) (lf 6375989279) (lf 3326251)) (node (lf 8486285992611741450374) (lf 127007083520135) (lf 132506789388489) (lf 3473751)))) (node (node (node (node (lf 1335429) (lf 3539301) (lf 1335429) (lf 1335429)) (lf 128105521160329) (lf 8560262138234951729288) (lf 13429734148749316948012)) (node (node (lf 112159850864772) (lf 13087522846) (lf 112159850864772) (lf 112159850864772)) (lf 62125695672361) (lf 12396644407632502292496) (lf 2072757)) (node (node (lf 47832447049751) (lf 136351522422836) (lf 47832447049751) (lf 47832447049751)) (lf 1116994424628740264) (lf 6376104027) (lf 3326221)) (node (node (lf 303139) (lf 15772319828) (lf 303139) (lf 303139)) (lf 106115557171377) (lf 123710025179297) (lf 3162431))) (node (node (node (lf 4630683653) (lf 3342703) (lf 4630683653) (lf 4630683653)) (lf 1417379) (lf 1695939) (lf 62129856897103)) (node (node (lf 10035389090457605750792) (lf 12886237248) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 132503030833321) (lf 132506252353681) (lf 1007675)) (node (node (lf 18790662164) (lf 13087801408) (lf 18790662164) (lf 18790662164)) (lf 35738221977645) (lf 6510321749) (lf 3277083)) (node (node (lf 99517413531813) (lf 131956428636256) (lf 99517413531813) (lf 99517413531813)) (lf 811075) (lf 1603340847750594596) (lf 3293509))) (node (node (node (lf 2617368583) (lf 3187075) (lf 2617368583) (lf 2617368583)) (lf 15906250925) (lf 14027432133) (lf 62129856716849)) (node (node (lf 84672462880915) (lf 16644333688) (lf 84672462880915) (lf 84672462880915)) (lf 33538661834789) (lf 1531270608053633044) (lf 141304224555201)) (node (node (lf 6241345557) (lf 14362001475) (lf 6241345557) (lf 6241345557)) (lf 4362592311) (lf 53332690034719) (lf 3309863)) (node (node (lf 88858040197222780681601030) (lf 16643981419) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 8412634141899923931268) (lf 1071984270166769830) (lf 3342673))) (node (node (node (lf 2751602697) (lf 13422952464) (lf 2751602697) (lf 2751602697)) (lf 16040468655) (lf 7449862223) (lf 9445818464107209818288)) (node (node (lf 46732801122309) (lf 131952670539816) (lf 46732801122309) (lf 46732801122309)) (lf 105015777091735) (lf 999917878962077846) (lf 3318163)) (node (node (lf 88521357615255) (lf 2064579) (lf 88521357615255) (lf 88521357615255)) (lf 105015911309471) (lf 123710025162959) (lf 3211569)) (node (lf 22542605918217) (lf 8486466157489704943750) (lf 136905372803241) (lf 3211615)))) (node (node (node (node (lf 1597575) (lf 3457383) (lf 1597575) (lf 1597575)) (lf 8560118005452542083208) (lf 630851) (lf 132507057823917)) (node (node (lf 43432789811215) (lf 123155906297886) (lf 43432789811215) (lf 43432789811215)) (lf 62126769446953) (lf 114912858284177) (lf 1135043460841767092)) (node (node (lf 118208171532435) (lf 13423263798) (lf 118208171532435) (lf 118208171532435)) (lf 4094124083) (lf 8255168603) (lf 3162391)) (node (node (lf 1351843) (lf 123159664394326) (lf 1351843) (lf 1351843)) (lf 141300197695665) (lf 8302034753247350751392) (lf 3326271))) (node (node (node (lf 11074084997) (lf 3359091) (lf 11074084997) (lf 11074084997)) (lf 1532079) (lf 1925339) (lf 7449927759)) (node (node (lf 7674638247921714299016) (lf 1638563) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 106114751733905) (lf 5839167571) (lf 1153060608667254972)) (node (node (lf 1269787) (lf 123158187999296) (lf 1269787) (lf 1269787)) (lf 106115557187765) (lf 123709890978005) (lf 3522845)) (node (node (lf 125905424130181) (lf 15301697636) (lf 125905424130181) (lf 125905424130181)) (lf 55531042086981) (lf 1892455) (lf 3293511))) (node (node (node (lf 10134560903) (lf 3383707) (lf 10134560903) (lf 10134560903)) (lf 8707709976289488437388) (lf 15906480325) (lf 1657386792661942320)) (node (node (lf 5704425491) (lf 100066832859176) (lf 5704425491) (lf 5704425491)) (lf 1387141674136125460) (lf 14295802005) (lf 141303419248833)) (node (node (lf 1279055281267048460) (lf 15301640259) (lf 1279055281267048460) (lf 1279055281267048460)) (lf 4228341815) (lf 6510338127) (lf 3424553)) (node (node (lf 100617059377319) (lf 136355548954736) (lf 100617059377319) (lf 100617059377319)) (lf 56630687948871) (lf 128108608659657) (lf 3391829))) (node (node (node (lf 110510650499205) (lf 125353990062096) (lf 110510650499205) (lf 110510650499205)) (lf 12819226767) (lf 16040714439) (lf 1007699)) (node (node (lf 116560313360516) (lf 105565196386356) (lf 116560313360516) (lf 116560313360516)) (lf 104465954168998) (lf 123709622509781) (lf 3449251)) (node (node (lf 105014032031887) (lf 15302459492) (lf 105014032031887) (lf 105014032031887)) (lf 35738356260913) (lf 122609976598687) (lf 3375413)) (node (lf 1333088032240467976) (lf 119311039013063) (lf 9150666052579048063144) (lf 3375457))))) (node (node (node (node (node (lf 155653) (lf 3514795) (lf 155653) (lf 155653)) (lf 101716168335497) (lf 114912455598217) (lf 876643)) (node (node (lf 900812294115631238) (lf 136349106503696) (lf 900812294115631238) (lf 900812294115631238)) (lf 26941189333009) (lf 62128917192783) (lf 1666398938913718322)) (node (node (lf 2080563207) (lf 117659824472116) (lf 2080563207) (lf 2080563207)) (lf 101717107974313) (lf 136903762043081) (lf 3211529)) (node (node (lf 8191210140077751713934) (lf 16644636792) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 175926223011888) (lf 1585320401457348688) (lf 3522869))) (node (node (node (lf 872488965) (lf 3309933) (lf 872488965) (lf 872488965)) (lf 876589) (lf 745539) (lf 139104127590573)) (node (node (lf 783713206245908614) (lf 131951999451166) (lf 783713206245908614) (lf 783713206245908614)) (lf 91882494649641645491191824) (lf 132505178579145) (lf 3080313)) (node (node (lf 118209782145159) (lf 126456051843126) (lf 118209782145159) (lf 118209782145159)) (lf 12685107355) (lf 14967070875) (lf 3375385)) (node (node (lf 29139809902597) (lf 131955757547606) (lf 29139809902597) (lf 29139809902597)) (lf 9445602264933595480224) (lf 6913040483) (lf 3473729))) (node (node (node (lf 13221798021) (lf 3375481) (lf 13221798021) (lf 13221798021)) (lf 1417261) (lf 7315529805) (lf 132507192058031)) (node (node (lf 1812127763) (lf 15301640227) (lf 1812127763) (lf 1812127763)) (lf 3691421747) (lf 6107586579) (lf 210014103650366)) (node (node (lf 102815008776339) (lf 131954281152576) (lf 102815008776339) (lf 102815008776339)) (lf 864795044787683500) (lf 139103322218701) (lf 3195173)) (node (node (lf 56628003282983) (lf 15435915366) (lf 56628003282983) (lf 56628003282983)) (lf 117111747322053) (lf 1612349146651181094) (lf 3260747))) (node (node (node (lf 13355901063) (lf 86871082516496) (lf 13355901063) (lf 13355901063)) (lf 4228243495) (lf 1695823) (lf 141303419363537)) (node (node (lf 696341) (lf 116559507521576) (lf 696341) (lf 696341)) (lf 1499191) (lf 1540282755446358038) (lf 3162371)) (node (node (lf 1302559) (lf 1925187) (lf 1302559) (lf 1302559)) (lf 4228243487) (lf 6376054863) (lf 3244331)) (node (lf 127005875298439) (lf 127007486189767) (lf 136904835915977) (lf 3359063)))) (node (node (node (node (lf 9518817198302440767492) (lf 3375461) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 101716705222793) (lf 8560262142083443769540) (lf 1941613)) (node (node (lf 9887797121270329483268) (lf 98966650126366) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 62125695688721) (lf 53331750395921) (lf 2039989)) (node (node (lf 5838659591) (lf 12080472116) (lf 5838659591) (lf 5838659591)) (lf 106115288703145) (lf 1117015867454570708) (lf 3178765)) (node (node (lf 123708011454609) (lf 125358553464916) (lf 123708011454609) (lf 123708011454609)) (lf 106115691389089) (lf 193520556802128) (lf 3473719))) (node (node (node (lf 1409392645) (lf 3244399) (lf 1409392645) (lf 1409392645)) (lf 876603) (lf 1679555) (lf 9298226494919463764140)) (node (node (lf 44531361882121) (lf 12080021539) (lf 44531361882121) (lf 44531361882121)) (lf 132504104607919) (lf 132506252353737) (lf 17249018041)) (node (node (lf 1543675913) (lf 136351656640566) (lf 1543675913) (lf 1543675913)) (lf 35738222026805) (lf 6510321755) (lf 3490073)) (node (node (lf 55528894275589) (lf 126458870415456) (lf 55528894275589) (lf 55528894275589)) (lf 565315) (lf 55531981545509) (lf 3178821))) (node (node (node (lf 2617319431) (lf 3473785) (lf 2617319431) (lf 2617319431)) (lf 4094009381) (lf 5167947789) (lf 1076488969238724782)) (node (node (lf 10134659219) (lf 1925283) (lf 10134659219) (lf 10134659219)) (lf 3691405331) (lf 51132995510293) (lf 141304224751809)) (node (node (lf 102265185853586) (lf 1638595) (lf 102265185853586) (lf 102265185853586)) (lf 4362592315) (lf 1826911) (lf 3211559)) (node (node (lf 30239724199943) (lf 16913317990) (lf 30239724199943) (lf 30239724199943)) (lf 125907571875973) (lf 131407143297191) (lf 3211601))) (node (node (node (lf 2751537159) (lf 100065222246416) (lf 2751537159) (lf 2751537159)) (lf 7449600047) (lf 6375989319) (lf 9445818464107210014928)) (node (node (lf 3556941829) (lf 126455112319016) (lf 3556941829) (lf 3556941829)) (lf 1396146124410372118) (lf 119311441649815) (lf 3252619)) (node (node (lf 10551960982613777399830) (lf 16643981379) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 106115691372719) (lf 105784551419033653416149022) (lf 3457327)) (node (lf 8486322024707295297670) (lf 127008023109831) (lf 132506789388457) (lf 3490135)))) (node (node (node (node (lf 1597573) (lf 3359079) (lf 1597573) (lf 1597573)) (lf 6789194545579406164104) (lf 8560262142083443769480) (lf 13429720636300764741676)) (node (node (lf 112161729937549) (lf 13423067166) (lf 112161729937549) (lf 112161729937549)) (lf 35737416605713) (lf 12396716465226540220432) (lf 1876181)) (node (node (lf 47832446984199) (lf 16912908340) (lf 47832446984199) (lf 47832446984199)) (lf 1116998273120764072) (lf 6241869907) (lf 3211535)) (node (node (lf 319523) (lf 131955623329876) (lf 319523) (lf 319523)) (lf 106115557171361) (lf 141302345490641) (lf 3211583))) (node (node (node (lf 4630814725) (lf 3408241) (lf 4630814725) (lf 4630814725)) (lf 1532077) (lf 1794255) (lf 62129856897071)) (node (node (lf 10035389090457605734408) (lf 548899) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 106114751766673) (lf 8855446076609906966728) (lf 8255135803)) (node (node (lf 153933104447496) (lf 13423345728) (lf 153933104447496) (lf 153933104447496)) (lf 4362575925) (lf 6510321741) (lf 3375389)) (node (node (lf 95119098552453) (lf 136354475212896) (lf 95119098552453) (lf 95119098552453)) (lf 1614019) (lf 1603336999258325028) (lf 3342661))) (node (node (node (lf 2617434119) (lf 3219847) (lf 2617434119) (lf 2617434119)) (lf 15906218149) (lf 14832771277) (lf 62129722499121)) (node (node (lf 1220629) (lf 2064419) (lf 1220629) (lf 1220629)) (lf 33538661720085) (lf 12544200348022960848916) (lf 141303956250849)) (node (node (lf 6241624091) (lf 14362894422) (lf 6241624091) (lf 6241624091)) (lf 4362592303) (lf 53332690001999) (lf 3326247)) (node (node (lf 88859811084653856798556166) (lf 16644923512) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 8412670170696942895236) (lf 127558852591782) (lf 3162451))) (node (node (node (lf 9740061023700435124228) (lf 116557896908816) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 12819226791) (lf 14027448519) (lf 9445818464106941382832)) (node (node (lf 98966046916740) (lf 136350717116456) (lf 98966046916740) (lf 98966046916740)) (lf 101717107859607) (lf 122060287959190) (lf 3326211)) (node (node (lf 122606352326811) (lf 14228717652) (lf 122606352326811) (lf 122606352326811)) (lf 105015642808479) (lf 123710025162911) (lf 3326257)) (node (lf 26940786663433) (lf 114912455614661) (lf 132506789159081) (lf 3293535)))) (node (node (node (node (lf 1335443) (lf 3539303) (lf 1335443) (lf 1335443)) (lf 8560118009301034123400) (lf 745549) (lf 139104396091597)) (node (node (lf 9961593105864873598982) (lf 125354929586206) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 62125695639569) (lf 132506252353743) (lf 2039929)) (node (node (lf 118209782145171) (lf 116560447045686) (lf 118209782145171) (lf 118209782145171)) (lf 4228341811) (lf 6376087579) (lf 3227927)) (node (node (lf 1368227) (lf 125358687682646) (lf 1368227) (lf 1368227)) (lf 141300197695649) (lf 9445746397716005191840) (lf 3350935))) (node (node (node (lf 13221568645) (lf 3391859) (lf 13221568645) (lf 13221568645)) (lf 1925295) (lf 1053962173398220994) (lf 7449927727)) (node (node (lf 7674638256168252850312) (lf 14227767331) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 132504104607913) (lf 6107603027) (lf 7449862207)) (node (node (lf 2080595987) (lf 125357211287616) (lf 2080595987) (lf 2080595987)) (lf 139101174472891) (lf 139103322218715) (lf 3359007)) (node (node (lf 8412526040113757855906) (lf 15772450916) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 46734412128261) (lf 61029808365639) (lf 3342663))) (node (node (node (lf 11208302727) (lf 3408255) (lf 11208302727) (lf 11208302727)) (lf 1433647) (lf 15906611405) (lf 1657386792527724592)) (node (node (lf 3556941843) (lf 105564391079976) (lf 3556941843) (lf 3556941843)) (lf 1387137825643986964) (lf 990910679573102740) (lf 1157563659344281824)) (node (node (lf 1279072873453092876) (lf 15302418532) (lf 1279072873453092876) (lf 1279072873453092876)) (lf 4228341791) (lf 6510338079) (lf 3457321)) (node (node (lf 127005338443943) (lf 16913399920) (lf 127005338443943) (lf 127005338443943)) (lf 56630687883271) (lf 128108608659625) (lf 3424597))) (node (node (node (lf 110512261111941) (lf 126453501706256) (lf 110512261111941) (lf 110512261111941)) (lf 16040583343) (lf 13893165199) (lf 1007667)) (node (node (lf 1237015) (lf 12080144436) (lf 1237015) (lf 1237015)) (lf 104465954168982) (lf 119311441764553) (lf 3514795)) (node (node (lf 8191075032088930599054) (lf 15436677222) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 1441187619047702576) (lf 1008928926708908190) (lf 3391797)) (node (lf 1333091880732508168) (lf 128107132035271) (lf 9150666052578913616040) (lf 3408225))))) (node (node (node (node (node (lf 155655) (lf 3539297) (lf 155655) (lf 155655)) (lf 128105521160359) (lf 128107668971721) (lf 1007723)) (node (node (lf 900812294115631236) (lf 16912613392) (lf 900812294115631236) (lf 900812294115631236)) (lf 62125695688745) (lf 53331750412305) (lf 2072825)) (node (node (lf 3691241495) (lf 123157382692916) (lf 3691241495) (lf 3691241495)) (lf 106115288719529) (lf 123709622493385) (lf 3227913)) (node (node (lf 106113677910161) (lf 2064584) (lf 106113677910161) (lf 106113677910161)) (lf 106115691421873) (lf 1585320401457348688) (lf 3359031))) (node (node (node (lf 1409359877) (lf 3342701) (lf 1409359877) (lf 1409359877)) (lf 385059) (lf 876635) (lf 139104127393965)) (node (node (lf 927837190414786694) (lf 136350046027806) (lf 927837190414786694) (lf 927837190414786694)) (lf 106114751783081) (lf 114912724066449) (lf 3080313)) (node (node (lf 819742003734659206) (lf 12214689846) (lf 819742003734659206) (lf 819742003734659206)) (lf 12819325083) (lf 122060556427418) (lf 3408153)) (node (node (lf 55528894308389) (lf 136353804124246) (lf 55528894308389) (lf 55528894308389)) (lf 9445602264933327044768) (lf 106993846205060452603936802) (lf 3506497))) (node (node (node (lf 7231862348606289805445) (lf 3408249) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3288703013) (lf 5436448781) (lf 132507191861423)) (node (node (lf 3422740499) (lf 15302156388) (lf 3422740499) (lf 3422740499)) (lf 3959857203) (lf 102157552558725185994768402) (lf 1720442135247568958)) (node (node (lf 120407194820755) (lf 136352327729216) (lf 120407194820755) (lf 120407194820755)) (lf 1135011022429913260) (lf 139103053717709) (lf 3227941)) (node (node (lf 30239321546759) (lf 15772467302) (lf 30239321546759) (lf 30239321546759)) (lf 125907840344261) (lf 1612345298024710182) (lf 3293515))) (node (node (node (lf 13356032135) (lf 10939924496) (lf 13356032135) (lf 13356032135)) (lf 3154436111) (lf 5436465223) (lf 141303419347177)) (node (node (lf 3556941829) (lf 117659019165736) (lf 3556941829) (lf 3556941829)) (lf 34638307581975) (lf 1540278906820018198) (lf 3187075)) (node (node (lf 52228882915351) (lf 1597547) (lf 52228882915351) (lf 52228882915351)) (lf 96111964126363120197550110) (lf 52232641437727) (lf 3260715)) (node (lf 6715398561535624495238) (lf 127008023060679) (lf 136904835915945) (lf 3408215)))) (node (node (node (node (lf 1106053) (lf 3391845) (lf 1106053) (lf 1106053)) (lf 128105521225897) (lf 7969930299079227113608) (lf 62129722662989)) (node (node (lf 112711552868493) (lf 100066161770526) (lf 112711552868493) (lf 112711552868493)) (lf 35737416605737) (lf 62127843418129) (lf 2072805)) (node (node (lf 5838921751) (lf 15772057652) (lf 5838921751) (lf 5838921751)) (lf 136902151184553) (lf 1117012018962530504) (lf 3244301)) (node (node (lf 105563922088080) (lf 126458065109076) (lf 105563922088080) (lf 105563922088080)) (lf 106115691323553) (lf 123710025212113) (lf 3506487))) (node (node (node (lf 2483134469) (lf 3285391) (lf 2483134469) (lf 2483134469)) (lf 10994736881380318609442) (lf 1794253) (lf 1957999)) (node (node (lf 44533509398537) (lf 12080930868) (lf 44533509398537) (lf 44533509398537)) (lf 132503030849681) (lf 123709085524113) (lf 1153058409375531192)) (node (node (lf 153933104447496) (lf 16912924726) (lf 153933104447496) (lf 153933104447496)) (lf 4362575931) (lf 6241869909) (lf 3522841)) (node (node (lf 88253503491431971867082756) (lf 15033262176) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 581699) (lf 59930162274341) (lf 3195205))) (node (node (node (lf 4764803079) (lf 3506553) (lf 4764803079) (lf 4764803079)) (lf 7315234853) (lf 7315628109) (lf 1974385)) (node (node (lf 10403094675) (lf 16107462768) (lf 10403094675) (lf 10403094675)) (lf 92484965266054652776169490) (lf 1531274456545771588) (lf 141304224686305)) (node (node (lf 119857371898002) (lf 14227767363) (lf 119857371898002) (lf 119857371898002)) (lf 35738356211759) (lf 53332690034775) (lf 3227943)) (node (node (lf 56628540203047) (lf 16107044971) (lf 56628540203047) (lf 56628540203047)) (lf 117111747289221) (lf 130857454854342) (lf 3244369))) (node (node (node (lf 1140924421) (lf 105562780467216) (lf 1140924421) (lf 1140924421)) (lf 91277957943850287122137102) (lf 7449731143) (lf 9445818464107210014896)) (node (node (lf 5704425477) (lf 11275165736) (lf 5704425477) (lf 5704425477)) (lf 1396149973036613654) (lf 122609976533143) (lf 3260675)) (node (node (lf 10551960982613777399822) (lf 16644595832) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 106115691372703) (lf 123710025195735) (lf 3522863)) (node (lf 1384489) (lf 127008023044231) (lf 128108474212521) (lf 3539287)))) (node (node (node (node (lf 1204359) (lf 3408231) (lf 1204359) (lf 1204359)) (lf 8560118009301034123428) (lf 8560262142083443753096) (lf 139104396091621)) (node (node (lf 112161729912964) (lf 116558836432926) (lf 112161729912964) (lf 112161729912964)) (lf 62126769446957) (lf 123709085573321) (lf 1876149)) (node (node (lf 84023517546408279781031942) (lf 105565330604086) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1531963) (lf 8255152219) (lf 3522833)) (node (node (lf 417827) (lf 136353669906516) (lf 417827) (lf 417827)) (lf 106115557105825) (lf 123709890961569) (lf 3277119))) (node (node (node (lf 9463472261) (lf 3457393) (lf 9463472261) (lf 9463472261)) (lf 1925293) (lf 1925327) (lf 7584211023)) (node (node (lf 88520417992841) (lf 1335363) (lf 88520417992841) (lf 88520417992841)) (lf 132504104607917) (lf 8855378520966094717072) (lf 16980484285)) (node (node (lf 18790662152) (lf 116561118134336) (lf 18790662152) (lf 18790662152)) (lf 4362575917) (lf 6241820749) (lf 3391773)) (node (node (lf 125905692598437) (lf 16913268832) (lf 125905692598437) (lf 125905692598437)) (lf 1630403) (lf 1603340847750348836) (lf 3211591))) (node (node (node (lf 4764917767) (lf 3416479) (lf 4764917767) (lf 4764917767)) (lf 15906349229) (lf 15906513101) (lf 1657386792662171728)) (node (node (lf 172051) (lf 2064547) (lf 172051) (lf 172051)) (lf 11363464594523139899412) (lf 1531274456545656852) (lf 141303956250817)) (node (node (lf 4093812749) (lf 15033172035) (lf 4093812749) (lf 4093812749)) (lf 4362592287) (lf 6510338135) (lf 3375401)) (node (node (lf 88859811120682653817520134) (lf 2064491) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 8412670172895966150788) (lf 130857387475110) (lf 3277139))) (node (node (node (lf 110512261111943) (lf 117657408552976) (lf 110512261111943) (lf 110512261111943)) (lf 11745419407) (lf 16040730831) (lf 9445818463007429755056)) (node (node (lf 116558232961156) (lf 16912810024) (lf 116558232961156) (lf 116558232961156)) (lf 105015642742935) (lf 118761685827734) (lf 3350935)) (node (node (lf 105014032031895) (lf 14362935382) (lf 105014032031895) (lf 105014032031895)) (lf 860289795624386718) (lf 123710025097375) (lf 3227955)) (node (lf 26940786647049) (lf 119310502125765) (lf 136904835670185) (lf 3318163)))) (node (node (node (node (lf 1597587) (lf 3178861) (lf 1597587) (lf 1597587)) (lf 8560118009301034107016) (lf 647235) (lf 139104396091565)) (node (node (lf 87420906365063) (lf 126454441230366) (lf 87420906365063) (lf 87420906365063)) (lf 62126769446929) (lf 123709085573265) (lf 3080313)) (node (node (lf 100615985488007) (lf 117659958689846) (lf 100615985488007) (lf 100615985488007)) (lf 4228341787) (lf 8255135771) (lf 3277079)) (node (node (lf 1351717) (lf 126458199326806) (lf 1351717) (lf 1351717)) (lf 7121298999747529801888) (lf 9445746397716005126304) (lf 3375425))) (node (node (node (lf 10000375941) (lf 3424627) (lf 10000375941) (lf 10000375941)) (lf 1532067) (lf 1679437) (lf 7449731119)) (node (node (lf 1204243) (lf 14228414548) (lf 1204243) (lf 1204243)) (lf 132503030800529) (lf 5704933395) (lf 210014909087838)) (node (node (lf 3959676955) (lf 126456722931776) (lf 3959676955) (lf 3959676955)) (lf 106115557138605) (lf 139103053766869) (lf 3490079)) (node (node (lf 8412526040113556504708) (lf 131956697071716) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 55531042021381) (lf 56631493189671) (lf 3162443))) (node (node (node (lf 13355786375) (lf 3441023) (lf 13355786375) (lf 13355786375)) (lf 3288719399) (lf 14832738445) (lf 132507192107241)) (node (node (lf 46732801122323) (lf 11274838056) (lf 46732801122323) (lf 46732801122323)) (lf 11363464594523139899412) (lf 1761367) (lf 1157563659344281792)) (node (node (lf 1279072875734843412) (lf 15435874371) (lf 1279072875734843412) (lf 1279072875734843412)) (lf 34638307647519) (lf 6376087639) (lf 3522857)) (node (node (lf 100616656707719) (lf 16913465464) (lf 100616656707719) (lf 100616656707719)) (lf 12027664488512300269574) (lf 136905372803303) (lf 3473749))) (node (node (node (lf 110512261177481) (lf 9664552976) (lf 110512261177481) (lf 110512261177481)) (lf 16040452239) (lf 16040845519) (lf 811091)) (node (node (lf 2080563219) (lf 13087703092) (lf 2080563219) (lf 2080563219)) (lf 101167352037526) (lf 136903762043093) (lf 3547567)) (node (node (lf 8191210140627843104918) (lf 1638507) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1441187619047702576) (lf 1004422578034032798) (lf 3424565)) (node (lf 1333091880732491784) (lf 114912455614601) (lf 1925227) (lf 3440993))))) (node (node (node (node (node (lf 548871) (lf 3162467) (lf 548871) (lf 548871)) (lf 128104984289445) (lf 119311039013001) (lf 1941739)) (node (node (lf 1140957189) (lf 10940039198) (lf 1140957189) (lf 1140957189)) (lf 35737416622097) (lf 62127843434513) (lf 2040037)) (node (node (lf 5838725143) (lf 125356405981236) (lf 5838725143) (lf 5838725143)) (lf 136902151184567) (lf 136903762026697) (lf 3293449)) (node (node (lf 123705863954577) (lf 117661971955796) (lf 123705863954577) (lf 123705863954577)) (lf 106115691421857) (lf 193520556818524) (lf 3408183))) (node (node (node (lf 2483101701) (lf 3162479) (lf 2483101701) (lf 2483101701)) (lf 483375) (lf 12175328519692063703106) (lf 9298240007368016167084)) (node (node (lf 1187857) (lf 16912728094) (lf 1187857) (lf 1187857)) (lf 132503030849705) (lf 132506252353741) (lf 3080313)) (node (node (lf 963857191810515078) (lf 15772074038) (lf 963857191810515078) (lf 963857191810515078)) (lf 104466222637210) (lf 1810525) (lf 3424537)) (node (node (lf 55528088969221) (lf 16913186902) (lf 55528088969221) (lf 55528088969221)) (lf 9445602263833815416992) (lf 1876069) (lf 3522881))) (node (node (node (lf 1105927) (lf 3424633) (lf 1105927) (lf 1105927)) (lf 4094042157) (lf 6241755205) (lf 1080995317913796814)) (node (node (lf 5570224147) (lf 15436374118) (lf 5570224147) (lf 5570224147)) (lf 3557187603) (lf 1744981) (lf 141304224751857)) (node (node (lf 120409073901723) (lf 16913006656) (lf 120409073901723) (lf 120409073901723)) (lf 1564735) (lf 1008927827197329612) (lf 3309861)) (node (node (lf 56628540153895) (lf 131956831289446) (lf 56628540153895) (lf 56628540153895)) (lf 112713432342661) (lf 1612349146650951718) (lf 3342667))) (node (node (node (lf 1122313) (lf 92368640737296) (lf 1122313) (lf 1122313)) (lf 7449468967) (lf 6376005711) (lf 132507057856721)) (node (node (lf 5704425477) (lf 123156577386536) (lf 5704425477) (lf 5704425477)) (lf 1396149973036711974) (lf 1540282755446259734) (lf 3195139)) (node (node (lf 52231030431767) (lf 16107044931) (lf 52231030431767) (lf 52231030431767)) (lf 106115691405495) (lf 6376054815) (lf 3309867)) (node (lf 8486322024707362447522) (lf 118210990497927) (lf 128108608430249) (lf 3424599)))) (node (node (node (node (lf 1204357) (lf 3457381) (lf 1204357) (lf 1204357)) (lf 128104984289417) (lf 8560226109437932765320) (lf 62129722662957)) (node (node (lf 94567664820356) (lf 105563719991326) (lf 94567664820356) (lf 94567664820356)) (lf 26941055115281) (lf 62128917192721) (lf 2072789)) (node (node (lf 47832446984211) (lf 131953475846196) (lf 47832446984211) (lf 47832446984211)) (lf 1116998273120780468) (lf 1794139) (lf 3293453)) (node (node (lf 123156108132496) (lf 14227955796) (lf 123156108132496) (lf 123156108132496)) (lf 141300197744817) (lf 123710025212065) (lf 3522871))) (node (node (node (lf 2483200005) (lf 3309935) (lf 2483200005) (lf 2483200005)) (lf 1433773) (lf 1925325) (lf 7584211047)) (node (node (lf 10035389073414974177288) (lf 12215148598) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 106114751766697) (lf 132505178546321) (lf 1007707)) (node (node (lf 153933104447496) (lf 12885450816) (lf 153933104447496) (lf 153933104447496)) (lf 4094124085) (lf 53332555767885) (lf 3244315)) (node (node (lf 88255274378863047984037892) (lf 15772418144) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 680003) (lf 1603340847750594628) (lf 3227973))) (node (node (node (lf 1543626759) (lf 3539321) (lf 1543626759) (lf 1543626759)) (lf 7315365933) (lf 6241755149) (lf 62129856946225)) (node (node (lf 10403111059) (lf 16643981347) (lf 10403111059) (lf 10403111059)) (lf 1482805) (lf 1531274456545771540) (lf 141304224686273)) (node (node (lf 119859250970779) (lf 14228676692) (lf 119859250970779) (lf 119859250970779)) (lf 35738356211743) (lf 6510338139) (lf 3260711)) (node (node (lf 56628540137479) (lf 16108052592) (lf 56628540137479) (lf 56628540137479)) (lf 8412670172896167502018) (lf 130857454854310) (lf 3293521))) (node (node (node (lf 2751537157) (lf 13087408144) (lf 2751537157) (lf 2751537157)) (lf 11879702695) (lf 5302181903) (lf 8892402629997261095088)) (node (node (lf 5704687637) (lf 15771959336) (lf 5704687637) (lf 5704687637)) (lf 105015777091751) (lf 122060287959238) (lf 3293443)) (node (node (lf 10551960982613777367054) (lf 2064451) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 106115691307167) (lf 123710025195679) (lf 3178801)) (node (lf 26940786663461) (lf 8486430125394151096454) (lf 136905372803273) (lf 3342685)))) (node (node (node (node (lf 1335431) (lf 3424615) (lf 1335431) (lf 1335431)) (lf 8560081976655523119240) (lf 647245) (lf 132507057823949)) (node (node (lf 25840603766799) (lf 117658348077086) (lf 25840603766799) (lf 25840603766799)) (lf 35737416572945) (lf 132505178595529) (lf 1745077)) (node (node (lf 100615985488019) (lf 13087719478) (lf 100615985488019) (lf 100615985488019)) (lf 4228358203) (lf 6376087635) (lf 3522835)) (node (node (lf 811043) (lf 16913170516) (lf 811043) (lf 811043)) (lf 106115288670369) (lf 9445746397716005191888) (lf 3309887))) (node (node (node (lf 10000343173) (lf 3482023) (lf 10000343173) (lf 10000343173)) (lf 1433763) (lf 1794243) (lf 7584210991)) (node (node (lf 6493974569610265067656) (lf 1597603) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 132503030833297) (lf 8855446076609906966672) (lf 16980353213)) (node (node (lf 18790645768) (lf 117660629778496) (lf 18790645768) (lf 18790645768)) (lf 4094074925) (lf 12839366271999406669900) (lf 3440925)) (node (node (lf 99517145063557) (lf 126459138850916) (lf 99517145063557) (lf 99517145063557)) (lf 1613893) (lf 1062977070777794724) (lf 3227975))) (node (node (node (lf 4765048839) (lf 3359103) (lf 4765048839) (lf 4765048839)) (lf 15906218125) (lf 14832738501) (lf 1657386792662171696)) (node (node (lf 3556941843) (lf 98967321215016) (lf 3556941843) (lf 3556941843)) (lf 1387141674136125476) (lf 14832804037) (lf 141303956119745)) (node (node (lf 6241296397) (lf 15033983072) (lf 6241296397) (lf 6241296397)) (lf 34638576148511) (lf 53332690001951) (lf 3408169)) (node (node (lf 88859811120685952352403462) (lf 2064619) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1630279) (lf 132506789404901) (lf 3375445))) (node (node (node (lf 92918464454789) (lf 123154966773776) (lf 92918464454789) (lf 92918464454789)) (lf 16040452263) (lf 14966972615) (lf 1007715)) (node (node (lf 116560313360530) (lf 100067638165556) (lf 116560313360530) (lf 116560313360530)) (lf 855785096552431766) (lf 122060220711062) (lf 3416479)) (node (node (lf 122606218076311) (lf 15034024032) (lf 122606218076311) (lf 122606218076311)) (lf 1581121) (lf 122610245099679) (lf 3277107)) (node (lf 1333091880732508196) (lf 128106595147973) (lf 9150666052579048063176) (lf 3342687)))) (node (node (node (node (lf 873787397950718084) (lf 3195245) (lf 873787397950718084) (lf 873787397950718084)) (lf 385069) (lf 745551) (lf 132507057627309)) (node (node (lf 96217938927759) (lf 10604077086) (lf 96217938927759) (lf 96217938927759)) (lf 91880723694654925561987088) (lf 132505178595473) (lf 3080313)) (node (node (lf 118208171532423) (lf 123157516910646) (lf 118208171532423) (lf 118208171532423)) (lf 8254906427) (lf 14967087323) (lf 3293463)) (node (node (lf 29140078370853) (lf 14362173526) (lf 29140078370853) (lf 29140078370853)) (lf 9445602264933595545776) (lf 9445746397715736690848) (lf 3408193))) (node (node (node (lf 11074117765) (lf 3539315) (lf 11074117765) (lf 11074117765)) (lf 1925307) (lf 5436448837) (lf 110620845065368920025317422)) (node (node (lf 1543675923) (lf 14362632278) (lf 1543675923) (lf 1543675923)) (lf 132504104607889) (lf 6107619411) (lf 210014909087806)) (node (node (lf 6107160603) (lf 12885778496) (lf 6107160603) (lf 6107160603)) (lf 139101174472885) (lf 123709890928845) (lf 3522847)) (node (node (lf 1368103) (lf 136354743648356) (lf 1368103) (lf 1368103)) (lf 11953868503918561476612) (lf 61029808136231) (lf 3195211))) (node (node (node (lf 11208351879) (lf 3473791) (lf 11208351879) (lf 11208351879)) (lf 4228259887) (lf 15906480269) (lf 132507192107217)) (node (node (lf 172037) (lf 13087604776) (lf 172037) (lf 172037)) (lf 1387141674136010772) (lf 52232641372183) (lf 1157563658807279808)) (node (node (lf 10478164998019837231116) (lf 15436636262) (lf 10478164998019837231116) (lf 10478164998019837231116)) (lf 4228309039) (lf 52232909938719) (lf 3162411)) (node (lf 127005875314855) (lf 12027736546106338197510) (lf 132506789404873) (lf 3490133))) (node (node (node (lf 756683911430455428) (lf 15771762704) (lf 756683911430455428) (lf 756683911430455428)) (lf 1450033) (lf 8781650092566125265038) (lf 811059)) (node (node (lf 3691175955) (lf 13423247412) (lf 3691175955) (lf 3691175955)) (lf 104465886920854) (lf 123709622509769) (lf 3383707)) (node (node (lf 8191210140627843104910) (lf 1925320) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 175926223028284) (lf 1843297) (lf 3473717)) (node (lf 101716705222823) (lf 128107668906183) (lf 893035) (lf 3473761))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdfa259c4050965 0x154c27049df869e 0x21243fe49e187b2 0x12e427149e38e4e) (w 0x279e33c86c093cb 0x20cc4f4c8551019 0x1bfc3f184e693d7 0x3a416c49ed8e46)) (q (w 0x1f8a4f8c2c313df 0x19fc17549f390b2 0x21643c249f58b8a 0xba44fcc72313ef) (w 0x3a44fdc2c30262 0xd7c0e082e693fb 0x1d043b181af045a 0x1b8c37486e50dd6))) (q (q (w 0x43409849ff8016 0x280e31786be9403 0x1c8a502c0cd0295 0x28262718a0793e6) (w 0x1b04505c67b05d1 0x1bec42e878d141b 0x283e3f387eb0df2 0xba2508c68109c5)) (q (w 0x216442b4a138586 0x15c41f084f0942b 0x2866071812c942f 0xccc50dc0e105b1) (w 0x1d3a50fc681143b 0x18544c5474f905a 0x1b0a510c993132e 0x1a444ee4a2390b6)))) (q (q (q (w 0x1b2449c4a258d16 0x1b5c4a34a278d96 0x229a513ca27136a 0x28a64da89470312) (w 0xdbe1b4836f0481 0x1cd2515c5a30b81 0x2164421473590aa 0x28be3508a2d90ae)) (q (w 0x1be637c88470d45 0x21643eb47fd8ffa 0x6244a24a318fc6 0x1382519c9b3114a) (w 0x212439b4a359462 0xb540b08a378efa 0x28e642a879e85ab 0x1fe251dc8530f7d))) (q (q (w 0x162451ec85710b2 0x1bfc41c8682947f 0x1bfc42b86c09073 0x1df6424877c9483) (w 0x1fa640c88370fd1 0x1ab2521c9f70ef1 0x21543ec4a458bea 0x24ea524c7fb148f)) (q (w 0x292e46d89330bda 0xf94526c1df0ba5 0x24cc49e8915149f 0x174a528c93711b6) (w 0x200c4004a5387ca 0x295e51c877a94ab 0xc840a04a5986f6 0x179c49e43218a3a))))) (q (q (q (q (w 0x147646d893314a2 0xb6a528c3e509e9 0x21243ed4a5b804a 0x58426987370fb7) (w 0x1bec3c082da94bb 0x15cc2794a5f8fbe 0x298e33c86bc94c3 0x1f6437b87fb0b15)) (q (w 0x299e42286a294cb 0x13443ec8a698dee 0x13c2536c4b914d7 0xd443604a6f87ce) (w 0x29ce42c879c94e3 0xe0437cc6f90f41 0x1bfc3ce838094eb 0x27dc3ce4a7790ae))) (q (q (w 0x29ee157824094f3 0xb6c534ca690ef5 0x9453fc2c314fb 0x9941734a81804e) (w 0xf0c26d426584d2 0x2a0e1a8838084d3 0xb6a542c78505cd 0x1a144894a878586)) (q (w 0x19ec35f4a898d16 0x2a3630a86b89517 0xb9a378c6f10e3d 0x1a3c4ca471f837e) (w 0x2882548c685151f 0x2402549c6b90d1e 0x2a5e3488a958d1e 0x109c3b387f50f89)))) (q (q (q (w 0x1a144884a99845a 0x77417e4a9b8d22 0x2a7e15d839e953b 0x1da2550c34705f5) (w 0x21123b4c22d0dea 0xbda551c77b10aa 0x16ca552c36d03ba 0x210438d4aa78cfe)) (q (w 0x2aa631786c28e37 0x2aae20884510825 0x1dea390c6f50e41 0x25b400f4aad90aa) (w 0x186c35c496d91a2 0x1f7c4018780955f 0x2ace52f84d09563 0x134440788370fb9))) (q (q (w 0x76417b4ab58b66 0x215e5398856956f 0xe0a539ca770d85 0x299426a4a7794ae) (w 0x1f7e40187de94cb 0x2ae60cc819b0431 0x211a55dc60b0d71 0x2af63d088479092)) (q (w 0x204a55fca471089 0x2b0e4058ac190b2 0x1b02562c6af0d81 0x150c2cb4ac78cf6) (w 0x2b2e34084d09593 0x192a3b3c7670459 0x11643354acd88f2 0x2b460ef82fc959f)))))) (q (q (q (q (q (w 0x2b4e30e82b10ce9 0x1e1a56ac9e709c5 0xb0c3bd82e90dee 0x224400f4ad7950e) (w 0xbf44574891910e 0x29dc16f4ad98336 0xdfa53bc1a50532 0x1bdc3cf8adb86a2)) (q (w 0x2b7616182d90ef6 0x1e1456fc35105cd 0x21543ab4ae18dfe 0x2b843ce4ae38ef6) (w 0x15542704ae19506 0x1f8e37f87e315cb 0x1f9a573c68105b1 0x138442e87e79092))) (q (q (w 0x2bae1aa838095d3 0x21743c4c8490f11 0x2bbe36082e715db 0x1d8c578c8410dd1) (w 0x21243ac4af38016 0x2c57887c08eb3 0xb0c16b4af1884e 0x2bde42087c095eb)) (q (w 0x2a123f1c7e30fad 0x14c42c54a858dfe 0x2bee33f82e695f3 0x16ca57ec2c305cd) (w 0x1bd43794aff834a 0x133433e85ae8de7 0x1bd637b87d9101a 0x4a237bc8030fd5)))) (q (q (q (w 0x15542c34129819e 0x20360d281f68fd7 0x133a580c35115f9 0x2c162988b0381de) (w 0xdfa583ca490b0d 0x19aa52bc2d914ae 0xe02584c67304a2 0x2c243154b0b8532)) (q (w 0x7fc0f24b098cd6 0x1bf439641ff84de 0x2c362bb84f28e5b 0x1622587c4f3130d) (w 0x1ba40054b11891e 0x1f8c26746e98dd6 0x9bc1cf46eb8972 0x1a0426747e384e6))) (q (q (w 0x2c2a58ac2db1627 0x1c409a4b0b86a2 0x15542ad8896962f 0x2c6e3b488309633) (w 0x238258ec0fb0261 0x1d7258fc91903be 0x1bf43c7475d8dfa 0x2c860748a868f1f)) (q (w 0x8b237ec6fd0f05 0x38c09b478395e6 0x1d8e3b1822c95e7 0x109a591c6770b5d) (w 0xce412047c18f82 0x20d641b8834964b 0x162c32d87ff8ffe 0x2ca60338136964f))))) (q (q (q (q (w 0x1dee3bd88550e49 0xb6a595c2991019 0x3a416d4b2d9596 0x4141b089fc965f) (w 0x2cce33d8a709663 0xbb259ac33314ed 0x14c42c34b37820a 0xbb44fc81349673)) (q (w 0x2cee523872493f3 0x1b8e37286e30015 0x229a372c53109a9 0xd8459b4b3d9662) (w 0x2a240d289c0967f 0x1a144c24b418d0e 0x133a5a2c3e51687 0xf5c3754b478a62))) (q (q (w 0x2d144d380e30a62 0x2d164f987788dd7 0x1ca43adc8370eb5 0x280450384e49693) (w 0x2b925a5c4b9021a 0x3ec2734b4d8972 0x133c59d8130969f 0x2d4e084813496a3)) (q (w 0x1c9a5aac1a303f1 0x4c43d087279092 0xbb25acc38116af 0x1a143754b5b869e) (w 0x7fe0cd81fe8dd7 0x2c1251cca390fb1 0x38c5a34b5d943e 0x18fc1a58b1a96bf)))) (q (q (q (w 0x2c6e35e86c104d6 0xbaa5b0c0e1026d 0x19442c44b638586 0x139434082ea96cb) (w 0x1bec40087ea96cf 0x1aae35582fa8df7 0x265a400c0e5026d 0xbaa375c6850dd6)) (q (w 0x13ca37fc6ff0f0a 0x3ec17d4b698a96 0x2db6283898496d7 0x2392375c6890dd5) (w 0x4a40c04b6f8aaa 0x21643aa412982fe 0x1fc23c2c78502ff 0x29251dc4271476))) (q (q (w 0xcf45924b7184ea 0xe0453c82ec964b 0x2dd62b9859896e7 0xe0a5bbc75d03ed) (w 0x19fc2d84b5796ae 0x19b25bdc2db16f3 0x240a5bec67308aa 0x5c0934b7f89de)) (q (w 0x19f42e04b818036 0x2e16503812e9707 0x1af25c3c09f0175 0x4fc54c4b898c5e) (w 0x12ac2fc4b8b827a 0x2e3627f840d0822 0x49a5c7c84910b9 0x13ba093c00f001a))))))) (q (q (q (q (q (q (w 0x15b42774b918ae2 0x2e5608d84f49727 0x164627b859109e9 0x28c64f28a31099d) (w 0x2c925cbc07110e1 0x4ba5ccc33f13ae 0x18bc2e34b9b8e5a 0x1eb642987ac973b)) (q (w 0x1fa62e387e909c9 0xbf25cfc8551029 0x19225d0c06300ca 0x18ec54c4ba388f2) (w 0x18bc3624ba58c72 0x27ae4f58656974f 0x195a5d4c62f0b81 0x19dc2e04bab8c5e))) (q (q (w 0x150c25085a0975b 0x2e3e5c78816975f 0x20625d8c54b0b3d 0x2e7c3ec4819906e) (w 0x2e7e2b9859e8fb3 0x2ece24d85710b3d 0x2e2a0bfc17f1025 0x159c4534097812e)) (q (w 0x172417e4813934e 0x20dc40745c989ea 0xe9c159836e901f 0xd1c5b54b8b8742) (w 0xdac15a8240976b 0x2ede1d083a706ce 0xbe25dcc3d70ba5 0x27cc4214bbb83c2)))) (q (q (q (w 0x2efe34e84e3177b 0xd9c1204bc18972 0x2f1627c84f29787 0x2f1e01b803905c1) (w 0x133a5e4c07f0825 0x2afe25c869d157e 0x1a725e5c05d0ba5 0x159c5e04bbd977a)) (q (w 0x2f3e22a85a0979b 0x2f462f484ab0ce5 0x2c92379c6f30015 0xdac5924bd38556) (w 0xbe2592c3a7074a 0x9cc17e4bd584ee 0x168c2e1427385f6 0x2f66421869c97af))) (q (q (w 0xbda5edc3e90825 0x1e9a5eec1bf068e 0x9bc17b47a78f52 0x2f862d185c497bf) (w 0x2f8e442829b13b5 0x2f9600a800d01e9 0x205a5f3cb8f0d85 0xcec12048179092)) (q (w 0x8e41a24be98682 0x2f7c1d24345845e 0x12e45184bdf86d6 0x2fae1b682f69463) (w 0x29d239fc7a90e7d 0x2bdc3d74bed86aa 0x2eda57bc3c1084e 0x2dc2592cb2517a6))))) (q (q (q (q (w 0x66c0f34b7180be 0x192e304864a83cf 0xfc2323c6090c8d 0xed41f743f1876a) (w 0xf3e1d983ce87df 0xf421eac3b307a9 0xecc1e943d18766 0x285e27f8a1687a7)) (q (w 0x7aa0f2c19b03c9 0x66c0f441eb8336 0x1926304864883d3 0x189a314c6070c51) (w 0x181c31546278c0e 0x6f60cc81bc8c57 0x2b320ddc1990375 0x1a145a04acd8c12))) (q (q (w 0x2e8e3048ba29683 0x1842309c5ff0c25 0x64c0ea46118bfe 0x7460c981d083ab) (w 0x74a0ebc19303ad 0x65416641d38326 0x13161d784c4859b 0xf721e0c3ab0781)) (q (w 0xeb41ef43dd875a 0x6b60c881ac87bf 0x18fa1dfc3ab077d 0x180c2d2463f8c02) (w 0x6be0c881ae8b4b 0x2e2a552c11d1549 0x18045d24b8b830a 0x27fe0c889fe974b)))) (q (q (q (w 0x2a377c6ef0015 0x1bb400546e78dce 0x32638b80c88017 0x8b2376c75f0459) (w 0x1d9411647178ec2 0x1d7e3b5826c845b 0xb32136c76d04d9 0x1ddc16647618eea)) (q (w 0x1d963de8426859b 0x109a3b5c7bf084d 0x1f14213476d8f86 0x109e3e384268eeb) (w 0x13123bbc7d50989 0x20242d244c58fa6 0x169640385a48f7b 0x1a0a3dfc83b0d05))) (q (q (w 0x20fc34147c3907a 0x1cee42c873a8d07 0x1d7a3dfc8550f7d 0x21243e1475f906e) (w 0x1cae401872a8f87 0x1ce239ec8030e79 0x1ea438a47398f52 0x3263d480c88e2b)) (q (w 0x1e42136c7a904d9 0x214438c479190a2 0x1ea642888268e33 0x1d92376c8510dd9) (w 0x2144262476590a2 0x169642885a4898b 0x207a3a1c8530e85 0x214c37347c590a6)))))) (q (q (q (q (q (w 0x1c5e42987168dcf 0x1ef23b5c8530ed5 0x210438247bd90a6 0x1d1642087448e0b) (w 0x1eba3a6c8410e99 0x21043db47af9082 0x1d8642087608f6f 0x8b2005c82d0015)) (q (w 0x20b43b6422d905a 0x1c1e3fa87068edb 0x1ec2387c7f50e1d 0x1fd43dc47b18fea) (w 0x1f1e3fa87ce8f73 0x1bba3e7c7f50fe5 0x1fd43ba46ef8fea 0x1e663cd87988eeb))) (q (q (w 0x1d4a3a4c79b0e91 0x1e6c38447538f36 0x1c463cd87108e13 0x7a3b9c79b0ee5) (w 0xecc00f44318862 0x1e6e4b2801e8767 0x7a1d4c3a9003d 0x10ac00f43b5876a)) (q (w 0x10de21b801e8857 0x7a3e9c8df003d 0x252c00f47d592b6 0x1fd64a7801e8fe7) (w 0x7a401c931003d 0x25a400f480792e2 0x207e4a9801e9013 0x7a413c917003d)))) (q (q (q (w 0x255c00f482d92be 0x20ee47e801e906f 0x10ea00fc86f003d 0x22dc21d401d803a) (w 0x4e009843a907b 0x20f200cc0190875 0x23243cd443b9196 0xea645a83a88f37)) (q (w 0x169241ec3051549 0x65c3de45a5832e 0x1f4e45487d28f7b 0x1fca3eac8c50fa9) (w 0x22f43fa47f39172 0x200e45888028feb 0x2022403c8d5100d 0x22fc40f4809919a))) (q (q (w 0x209e4578826903f 0x20da416c8c71059 0x22b441d48379182 0x7e432801e9077) (w 0x2dea41fc67f05b5 0x1be41c14841834a 0x69455382d69093 0xb1c162878290a3)) (q (w 0xb7c16c81a310a7 0x2ab44f4885090ab 0x6400e896c90a3 0xba242cc9d30026) (w 0xb62432c8610f1e 0xb0c437c69f1546 0x1a8455e837e916f 0x212246fc3551197))))) (q (q (q (q (w 0xccc46f48fd8666 0x9242248a98922f 0x24c62d885b30bfe 0x157e2b2855f0ee9) (w 0x1596487862f1211 0x165a4a5c29d14e9 0x21c52e494f8936 0x25c0b74087877a)) (q (w 0x25e0b7809902d6 0x16c24a9c1df0b9d 0x2f0a4abc77f101e 0xe9c1d082a90566) (w 0x257e1b583a492b7 0x25964ad8be90552 0x2bc24b4c7ab077d 0x29924b8c4bd0976))) (q (q (w 0x1352532c53101c6 0x12245934aa39676 0x1ac4b84aa58c1a 0x2af62a584f6954f) (w 0x2ab45238acb05b1 0x70c0e48782964f 0xacc154824096f7 0x2f0e07f86e88553)) (q (w 0x109a5e9c54f1589 0x19525f7c4830912 0x37c09b4bf18c1a 0x2fd60e38bd697e7) (w 0x2bc22a8c5510b0d 0x4145064bf781fe 0xa641c14a0d86c2 0x17fc300865697f3)))) (q (q (q (w 0x64c0c881f697f7 0x274c154888297fb 0x38c2684bff91a2 0x2c38e4c018756) (w 0x1bc553471d822a 0x14c40718137099e 0x1dd44118612954f 0x36408486f29807)) (q (w 0x301609b813501ce 0x301e07f80d90261 0x3014037806b0de5 0x28f42c34c05980e) (w 0x301e294854f17a6 0x302607f82cb05d1 0x484605c36d05f5 0x212a607c301181b))) (q (q (w 0x1a9e3538c118eb6 0x161a609c8cf17fa 0x305e2948c158a9e 0x154260cc5271575) (w 0x3f409845518a52 0x279c2674c1b81b2 0x1fec3fc8a47142a 0x14bc5524c1d8b0e)) (q (w 0x30562958c14954b 0x69c1df4c1f97de 0x13ba610c5af0b62 0x2f5a611c3e509f6) (w 0x4842794c258c5e 0x30a60e385c4984f 0x1bba615c55b0d85 0x168c5d44c2d81aa)))))))) (q (q (q (q (q (q (q (w 0xf5c1f289c9185f 0x2a9c241858a9863 0x200a552caa50a62 0x30ce0098019003a) (w 0xbaa61ac67b05cd 0x149c2674c37838a 0x30ee35883649873 0xc041ce4c3d8f32)) (q (w 0x310618082fa987f 0x162a61fc36d187d 0x1b02621c5310912 0x40c09a4c4586b6) (w 0x16c44614c4780d6 0x2f0a0cbc191032e 0x48444748c38212 0x312608282e89787))) (q (q (w 0x2a9a537c11f14dd 0x120c2448653032e 0x291c427872d15f2 0x27a44b7884d14aa) (w 0x27544cb86a5108a 0x156c2c446538d22 0x2ff45fd8aa4954f 0x291c4e0872d0eba)) (q (w 0x21144b7884d14aa 0x1a944258835109e 0x1a5c3488653132e 0x1afa329c69113ba) (w 0x1332552c25f04c2 0x1b0a5fec3af0756 0x1b8a625c25f04c2 0x4d40fc819300a6)))) (q (q (q (w 0x1c407380d90b5a 0x12ec24984cf099a 0x207441187650f8e 0x161c22184670c22) (w 0x9242ff8bfd0b16 0x291c427875d0e5a 0x1a944268a55108a 0x4d402981f88f8f)) (q (w 0x31363ae872d00d6 0x229c6028c0f1259 0x275460b855b084e 0x305c3b54c0588ce) (w 0x251c14b84930f96 0x162c2c38467180a 0x1bd41dc869113aa 0x1cb432987c7032e))) (q (q (w 0x213452a89e9109e 0x1a944228a4717fa 0x18443e287708f8f 0x301612484430546) (w 0x313e3b2881d0c21 0x31462ff82490886 0x313a629c06f03f1 0x31561248c4f8bfe)) (q (w 0x97c12e8c351549 0x168c31f86bc986b 0x9144988c578cee 0x1dc441482a30442) (w 0x1bb43b74c598ed6 0xc42da4c5b8546 0x1f263b287c898bb 0xd641734c5f8926))))) (q (q (q (q (w 0x1dac1d88c2098c3 0x318e24987cb0f5a 0x16d433f81ef05cd 0x27a4427878f0b5e) (w 0xd6462d4c65908a 0x10fc2da8c65048a 0xf942774c6798c6 0x31ae124861098d3)) (q (w 0x1bb40f782c918c1 0xeac1d8881d0b66 0x17fc62786111166 0x21144f4884f0f1e) (w 0xefc37987b298c3 0x2bc2636c3ab0062 0x16d430183b1034e 0x31840cb8c6d0b5e))) (q (q (w 0x2fc42289e90212 0x180c6104c6f8a9e 0x1eb43e28c6b18c6 0x13ca631c4930f96) (w 0x7cc1754c7189f6 0x31ce396878f026a 0x16d463ac031026d 0x42437381a700de)) (q (w 0x308433f8c7301fe 0x1eb43e28c6b032e 0x124c63187cb0846 0x21144f4884f0e5a) (w 0x180c39084268f8b 0x213c62685b1022a 0x16c23e5c84513d2 0x1d843b14c638c06)))) (q (q (q (w 0x27a4633431b8636 0x31bc09a4761908a 0x1c4147848b026e 0x119c427872d0ec2) (w 0x303c4968c350a9e 0x2854427878f06ee 0x234c4ea86a51086 0x153c628855b114e)) (q (w 0x1afa3b0c96f08ce 0x31c44c24c678c7e 0x31be453892d0242 0xd44632843f0f89) (w 0x1d844a3829718de 0x1a942ad854f18a2 0x265c4b784670a96 0x1f1633f85c48ec3))) (q (q (w 0x3196091811b100d 0x162c2c386910ec1 0x213452a86530f8e 0x97417647618d4a) (w 0x6440fc47c784be 0x1542e241938326 0x98412e8bd698df 0x1bc073813698ef)) (q (w 0x31ee407884a98f3 0x31f62d186a30b62 0x133c26a83b912e1 0x2e641704c7f97fa) (w 0x1702640c30115b2 0x32162358c8388e2 0x1bca63ac06f18e9 0x69c09b8135017e)))))) (q (q (q (q (q (w 0x14c6374c8783ea 0x3226396884e98df 0x16ca645c6a3026a 0x16c2646c1a70062) (w 0x1f1c0fa867f180a 0x1cb43c7813518e6 0x324621f83be991f 0x16d4649c44318d5)) (q (w 0x1bcc41087b31922 0x30140cb4c958dd2 0x168c2d74225844a 0x31760d38c5c992f) (w 0x20943718c8718a5 0x1a444a34c53903a 0x2752640cc811933 0x34c6404c9b8d22))) (q (q (w 0x320609a813701f6 0x24b448a86cf1251 0x1dc4299876a993b 0x326c640825b0546) (w 0x327e0ce824503ea 0x16c4110844d189d 0x11342da49319262 0x3543744ca1888e)) (q (w 0xd9435f40d58f82 0xa8c31f82211947 0x1e543b9882f154a 0x1db421387750cee) (w 0x315463e85b10c06 0x213c3968c9f1942 0x210c50a884513d2 0x1db62ac85110d4a)))) (q (q (q (w 0x25bc4b386cf125d 0x2be0ab80ae8ee7 0x2fc0d3871d009e 0x328462a87ca82af) (w 0x4dc0c980bf02ae 0x15643b68071026a 0x1cb42c085110ab6 0x27a442787150eba)) (q (w 0x13120abc6a5108a 0x30626485130182 0x11a441c85a30c7d 0x30436086bd0636) (w 0x1dbc35880bf0f52 0xa8c62d8135026e 0xb3c12281f51936 0x3242060ca151896))) (q (q (w 0x316441485290f5a 0x31d435e84690c7e 0x16c42da86770c06 0x301411280c118fa) (w 0x21144f4884f0e5a 0x11044218a151896 0x1a944268a550b12 0x9cc1808c988183)) (q (w 0x1c409a80fb1902 0x1b0433b893084e7 0x6fc17f834717a6 0x3ec139819d03f2) (w 0x1c424281350326 0x55c62585890182 0x1d743968761193a 0x285442289e9109e))))) (q (q (q (q (w 0x1a944268a551086 0x1b9a18dc6530ee6 0x4d43b8810901fe 0x9140fa81a70546) (w 0x2fdc63942a38322 0x16d433f860318ea 0x328462a81970b62 0x2ba0cbc72d189a)) (q (w 0x3fc37387130136 0xa8c09a81370212 0x65c0c881f5034e 0x1604288855b0ab2) (w 0x18fa04dc7150e5a 0x1ba435e882b08d2 0x313407f867718ea 0x323c63e85b10b6a))) (q (q (w 0x1cb460282250546 0x285461a884513d2 0x1a94427878f1086 0x308426585ae815f) (w 0x20c46498c57044b 0x7bc6438c530f66 0x27a4427875d0e5a 0x1a944218a15108a)) (q (w 0xb945e942a38882 0x65e15181f9032e 0x4dc0c9810901fe 0x2bc0388485026a) (w 0xc6c61a809b0b12 0x1e3c3b086530ee6 0x27a4427875d0e5a 0x29544218a15108a)))) (q (q (q (w 0xdba151c6a5109a 0x30d404d431b8c3a 0x1a44496409b8f1e 0x213c04d81570993) (w 0x210c50a884513d2 0x2bc060409b8d4a 0x1a944268a550b12 0x30613984c8815f)) (q (w 0x31742da84cb1929 0x1bb41ad811482af 0x314440e8bd30e32 0x31340ab85ff1926) (w 0x121414780c1033a 0x4dc05f875d0326 0x3063968071026a 0x2fc0608109032d))) (q (q (w 0x121409a81370326 0x312c2c480af00e2 0x1cb43b086530136 0x21144f4884f0eba) (w 0x213452a8843142a 0xcfc55d409b8d4a 0xec44b7892f0b5e 0x149c151809b0756)) (q (w 0x1a9442289e90ec2 0x2be2268c548137 0x1dac1a5882918cd 0x31f433b86031532) (w 0x21144f48ca10b62 0x3063528843142a 0x17fc63587691049 0x181430086bc82af))))))) (q (q (q (q (q (q (w 0x65e33b86bc8327 0x55c057834b17a5 0x31f433b8b1a84e7 0x21144f482730b62) (w 0x1a944218a150326 0x19dc0ab85b084e7 0x11a436186bd0696 0x285442289e904e6)) (q (w 0x9ce22086a51086 0x1afc31f85a30449 0x20a43d7834b0d62 0x8963b587c11532) (w 0x14bc151c697132d 0x3040fa8137044a 0x1cb42888559015e 0x285442289e9109e))) (q (q (w 0xa3414086a51086 0x1b02057c8d313aa 0x8961a580c18d62 0x2a642d78469032d) (w 0x305c265822502ae 0x7d409b8697132e 0x2bc2c4844104e6 0x194c34889d511a6)) (q (w 0x27a4427872d0ec2 0x29544218a15108a 0xa3414086a5109a 0x156c08a40af8136) (w 0x4d440e82250e32 0x7d4635815718c2 0x106421185b30b5e 0x1c00483ab0762)))) (q (q (q (w 0xa34057841d1166 0x27a450a809b0502 0x213c42288430e5a 0x31b2003c6530d4a) (w 0x11342d740098996 0x2be64486a48137 0x31ba139c3e50b99 0x11a435e44198b46)) (q (w 0x318a20ec5590b12 0x10c1d944238bfe 0x1c4e0f082fe8087 0x27023b0c06b16a5) (w 0x1e003876d8d22 0x133a3b9c02f03f1 0x161a3d4c0d9018e 0x643ea47ad8ab6))) (q (q (w 0x7f23e5c013003a 0x2942414c1a700de 0xd4c1c0482f89f6 0x22ce352884f0f4e) (w 0x4c2151c6910545 0x2bc098492f8e56 0x7f258dc0d31263 0x7f25a9c6a51822)) (q (w 0x2e625a4c1371692 0x10725fbc33f11aa 0x14c41514c058cee 0x10e0cc80429843) (w 0x13da626c12105fd 0x13c2628c2ff00ca 0x25046194c538a96 0x10fc22186f49867))))) (q (q (q (q (w 0x1ba43e684928deb 0x4dc25e806b00e2 0x119c37a80e3099e 0x31e45fe858b0b0e) (w 0x21343968a4714aa 0x1a94609884f108a 0xf5c62944938ca6 0x308400384928ca7)) (q (w 0x156436040078546 0x1f3635886be8927 0x1a8c5fec8191095 0x19041f5847e9827) (w 0x127e2bc80a1093e 0xed2610c1bf05fd 0x20c431f4c53803a 0x1e003876c9063))) (q (q (w 0x19d23b6c9e30269 0x1d9a18dc3a30636 0x173a62ac281051a 0x207a62bc64303c2) (w 0x268400e80130032 0x1c34889a698b3 0x317609184f4800f 0x1e9c1bf4c6187ce)) (q (w 0x319e298899498c7 0x31ce39387a106fd 0x3072579c72d15e5 0x1c5124c7581c6) (w 0x285459982e8800f 0x1aec5fa4b3393ee 0x6141d14c8185da 0x61418d4c87857e)))) (q (q (q (w 0xc6e36782bf095e 0x168c5fa846d0b89 0xf5c2784c8f838e 0xf942094c9181f6) (w 0x1e34580069927 0x3256295853318bd 0x1ba264fc55b114d 0x311e6238c1b18f2)) (q (w 0xb9c650c78f1035 0x15642a78774994b 0x15642a787c0994f 0x31d62988c749953) (w 0x162a542ca850ea9 0x902655c52f0916 0x1622656c2b50556 0xfb427a4caf93c6))) (q (q (w 0xf841f38c529963 0x7400c880898a7 0x10fc2d74cb3939e 0x32de1e38414996b) (w 0x32e655583d50821 0x792599c3511665 0x32ee2e985cd04ee 0xee209803b0815)) (q (w 0x133a65ec3d50815 0x32fe2c38a499492 0x1032660c0590819 0x129603c83c7094a) (w 0x330e1f3812309e1 0x28f62c38a3d0d79 0x3162662c3731775 0x41444b4cc788c6)))))) (q (q (q (q (q (w 0x332e05088589993 0xba2666cc770701 0x1622667c105069e 0x15c1ee4c85990a) (w 0xd340e682e699a3 0x230c0e782ea99a7 0x33563b387630dde 0x335e23484650b81)) (q (w 0xa4c1c14c85990a 0x336e0ec82f899b3 0x13525adc10516b5 0x161a66ec3bd01ce) (w 0x29544264cdf8ffa 0x338e36a86ac99c3 0x15d4672c4950b3d 0x5ec13c80a499cf))) (q (q (w 0x1efc42d427982fa 0x33ae23b83f099d3 0xcec5f48cad12bd 0x16c5e54ced976e) (w 0x185e30b867480b7 0x7a25e5c67909c5 0x33be03282770b96 0x162a676c6cf19d9)) (q (w 0x2ce23ffc6590ffe 0x120420747fd8ffa 0x1b8c3d583c099e3 0x33d637585cc99e7) (w 0x7a25eac27b17a9 0x6fc17b4cf780c2 0x33ee31a86bc99f3 0x2f3267ec13902b9)))) (q (q (q (w 0x120432c4bcd820e 0x9be13781e899ff 0x150435c4d0185ee 0x341625586749a07) (w 0x2592683c15302d5 0x168c2d849658316 0x165c1cd85989a13 0x167a1cdc571092a)) (q (w 0x145c2674d0b8956 0x4342724d0d8a22 0x344663d869c9a1f 0xeac1d780e914d5) (w 0x344e4fb884294d7 0x345e1748d158d42 0xba268cc2c305b1 0x24bc3c04d1b86a2))) (q (q (w 0x253268ec2d9125f 0x2a8c0984d1f8d12 0x348607185311547 0x348e2fa85e507dd) (w 0xe02692c0e10261 0x38c3724d27869e 0x15541a88a0e8dcb 0xebc1d68d0e9a53)) (q (w 0x34b62aa8b389a57 0x34be39680e31401 0x23ea698cab105b1 0x1a3c348894d14d6) (w 0x34d60778a6c9a67 0x34de25584ff0b2d 0x211469cca470dc9 0xccc56d4d3b8d42))))) (q (q (q (q (w 0x31ec2d74adb8f4e 0x12c42ce4d3d8d3e 0xf8c2e64d3f8d9a 0x1a8c63d85b29a83) (w 0x350e5de84e498f7 0xeac1d780ef09a1 0x351e4f98d0e9a8b 0x186c65ec03b1979)) (q (w 0x352668284ab09fe 0x17026a5c0e110dd 0x2b6c4274d4d9826 0x1a3c4a64adb8d42) (w 0x35465bb88109a9f 0x20426a9c49d0b3d 0x11dc27a4d558dfa 0x1de416c447789e6))) (q (q (w 0x14045304d579072 0x35661618c4894c3 0xd441bf8d390f3d 0x356e14b83809a73) (w 0x35761f285e31555 0x13ca6acc3611ab1 0x1e32031c4ef00c6 0x1a144b74d5f8e7a)) (q (w 0x18428184f49ac3 0x1a1c02d8cb89ac7 0x342f183e90d12 0xec41d68ba89acb) (w 0x3400a80f29753 0x206c3c78ade9acf 0x35ae19982d89ad3 0x25aa68bc67b1a2d)))) (q (q (q (w 0xba2699cd611a66 0x1ae26afc16b1abe 0x15cc5374bcf979e 0x35b62ba85989ac3) (w 0x13426b7c56d0a49 0xd441be4d319a62 0x35ce1618d1a9ae3 0xf9465d8d630ba5)) (q (w 0x28fc3614d638bc6 0x35d61618d4a947f 0x161a699cd3312dd 0xfbc2774d778aae) (w 0xec41d585ae9af3 0x35f625584149af7 0x2f826bfc1bf0b89 0x67463d4d819826))) (q (q (w 0x360e3a681d698f7 0xc9a6c2c0e314d9 0x1e420641438286 0xec22c83d49b0f) (w 0x3a45004d898816 0x363650882ea9b17 0x64009801d0fe9 0x9c43244d8f9322)) (q (w 0xa961528a7a84e3 0xfc253dc4b91a85 0x102c20a847900ba 0x14c45838b049a87) (w 0xd641af8a98960f 0x171413381d09b23 0xc245224d938b82 0x35be29d8d6e9b2b))))))))) (q (q (q (q (q (q (q (q (w 0x365e24a84a10031 0x27dc0868a1105d1 0x4c6594d9993e6 0xd41094cb3939e) (w 0xdc1094035807e 0x214c16c403f8082 0x12e40838bbe8083 0x366e2ed8a4c90a7)) (q (w 0x279a6cec46507bd 0xd545de84e3145e 0x149c5184bbd8ace 0x1f0c42e86c09b3f) (w 0x31ce63981308f87 0x4da6d0c36b19b5 0x48c54e4da38e56 0x36960718930953b))) (q (q (w 0x170a6d3c69111a5 0x4da5fec69f17fa 0x36a63508c899912 0x3ec4984dab80ce) (w 0x36be033821c9b5b 0x10525dec1071779 0xca446f4db1895e 0x36d630585b09b67)) (q (w 0x138a6dbc55b1839 0x13fc20a4a6394c6 0x36ee03881369b73 0x36f63518d1305d5) (w 0x170a6dfc10d09cd 0x2bb435f4be797ce 0x152c5c44aed86a2 0x1a8460881f89b83)))) (q (q (q (w 0x371607082da9b87 0x2aea6e3c1b30439 0x3bc53e4abb8652 0x369c45581950322) (w 0x117c12b86288323 0x1a140c888ce832b 0x1a3c45d419191a6 0x206a0c8c8d30322)) (q (w 0xd541bf48ab8dfa 0x12ac28285a09177 0x119433c8ae4919f 0x12042c448d3883a) (w 0x369e19982de94fb 0x19d26e4cd1515f9 0x2f3a6e5c61b094e 0xec42d24bcf8a86))) (q (q (w 0xec61d887bc8b4b 0x35723dec4ff1ac1 0x176c5274d5d8a06 0xe6e27f839a949f) (w 0x300a592c3011649 0x1b444b24c038bfe 0x21e076808692cb 0x212076c6cd1a91)) (q (w 0x3e2041c083001a 0x1bd2042c0f7001e 0x1f444140f78882 0x1d44b640f991e6) (w 0x32c27a46f591e6 0x35860d28a7e9a93 0x3736294852f084d 0x30b257fc5a315fd))))) (q (q (q (q (w 0x2452616c19101be 0x344457f4bc39786 0x1a8c59388449a23 0x2fc63787829b9f) (w 0xb6c16b825f062e 0x1bf457e82eb03ee 0x71c161878f0eba 0x91c16b47838322)) (q (w 0x1d7437e878303ee 0x7da3c1c1c70586 0x71c63b826b150a 0x2fc3774a8597ea) (w 0x16cc175803118de 0x2ab44f489f705b6 0x34cc16187570eaa 0x6440e381a50b46))) (q (q (w 0x1bf452d87828063 0x31aa3c1cd330586 0x16cc2d884490c9e 0x7e40fb87831022) (w 0x1d9c376881d0062 0xb0c54285a3038e 0x6445fa8601034a 0x1acc26186828063)) (q (w 0x296e2248c4e8987 0x1a0c37184bb12d1 0xc452d86b30986 0x16c4224864f0492) (w 0x34cc3c188110b66 0x7dc5fa8601191e 0x71c2e281f9009a 0xb6a261c1910b46)))) (q (q (q (w 0x1ac0fc46838356 0x64467946b38392 0x187415b86748f07 0x2a1622c86b894b7) (w 0x323e4fb89f31b19 0x33ce16d8d550b65 0x166c2ce84ab0a19 0x4c450389e49aab)) (q (w 0x10431b86bc940f 0xb7c16c81a90cf6 0x18dc3b34dd18322 0xb1c16286bd0dde) (w 0x183c2d682db0cf6 0x2bec2e14dd38322 0x3756130825f15f7 0x1f2a6ebc10d0265))) (q (q (w 0x14142cb47cb9376 0x2fc6364dd98956 0x376e0c88137026a 0x162a6eec10109c5) (w 0x2bc2670c69d19c2 0x2794270810107b2 0x18342d74af18322 0x43c16582ea9bbf)) (q (w 0x1a7c6478842821f 0xd8456a4de1821a 0x18426f1c1110ace 0x19f42d985af049a) (w 0x4c00e801e9bcb 0xbda6f3c87f0032 0x160a6f4c36d060a 0x19626f5c5130a2e)))))) (q (q (q (q (q (w 0x33ea6f6c25d04ce 0x27a44204cfb8cf2 0x213c42286fd1bdf 0x37ce0748df18d46) (w 0x195432c82491805 0x1ba403581ae9beb 0x1dda6fbc1910e8a 0x46427947778a2e)) (q (w 0x11243078a989bf3 0x37ee0c885b30b62 0x361a6fec3e51725 0x157435e4d878792) (w 0x61c0bd4dff8d5e 0x41c2b38a6282f7 0x380e68b86be9c03 0x1342702c7bb07bd))) (q (q (w 0xb144f743bb8776 0x382608381349c0f 0x11062c484410b0d 0x21525d2c1911749) (w 0x6445bd48558322 0x1b8e0c886e296f7 0x1b9a005c1910015 0x6444b846e78322)) (q (w 0x1bce0c886f292e3 0x1bba374c1910dd1 0x6443b346ef8322 0x25e0c880968ecf) (w 0x1d8a3b4c1910ed1 0x64437647638322 0x1c5e0c887168ddb 0x31fa116c1910459)))) (q (q (q (w 0x64438e4c7f8322 0x2a660c88a988e3b 0x316a62ac19118a9 0x6446234c5b8322) (w 0x260c88008988f 0x31b206ac19101a9 0x6440ab4c6d8322 0x230e0c888c282af)) (q (w 0x364266ac19119a9 0x6440204d918322 0x156c5638a568083 0x1d440e9419186aa) (w 0x13c3794e0b8dde 0x54406d816b02da 0x1104234842701d6 0x1cec30085870b12))) (q (q (w 0x13e3d28a550f3a 0x13a06dc5d904e5 0x1e8442386a112d6 0x156c5e986c306fe) (w 0x1d9a0a8c19106aa 0xa4c54c416b8dde 0x351468f416d98be 0xdfc3cf804f148e)) (q (w 0x1b0c5e9819102a2 0x295a027c55b06aa 0x176c2e7415181d2 0x694472419183be) (w 0x318c43042939336 0x1842027c355009e 0x168c57f85b10892 0x18bc5f3473b834a))))) (q (q (q (q (w 0x1b8c38048478b46 0x1a0c0d2870180e6 0x1bbc3a34be785b6 0x347e0138c63835e) (w 0x3a45978be703ea 0x1d8c3a681d097cf 0x383e2b186c29c1b 0x20da708c10d140d)) (q (w 0x26bc00e80130032 0x186c251866a9c27 0x385e37984269c2b 0xdfc1c1834918a9) (w 0x386e08d84f29c33 0x2a1270ec6150ce9 0x69416d4a8588ae 0x86c01c82149c3f))) (q (q (w 0x95412883a29c43 0x38960838a069c47 0xd0e11782390685 0x15362a9854d0f81) (w 0xd3c1748a7913bd 0x27be19989ee93bf 0xf2426d80370819 0x38a62f1897e9c4f)) (q (w 0x38ae161810d05d1 0x33d2716c50912fd 0x26ba717c6091c52 0x1ab2716ce2f1c5a) (w 0xe3c1c48e2d1c52 0x38b60ef85d49c53 0x38be1398abf1341 0x38c64e986090bce)))) (q (q (q (w 0x211437e8a471629 0x38ce34e8b15909e 0x38c44778e35834a 0x1ae44eb4e3193a6) (w 0x12ac3354e378a4e 0x38da71cc6070c12 0x17647174e378c0e 0x3bc71b8e311376)) (q (w 0xe141c7860912fe 0xdd2714ce2913a6 0xba407d84f30ae6 0xb0c34f884f0f1e) (w 0xd1c11f823b124e 0xdd607d8d24847f 0x38a44c8868f13ad 0x6942db89ba9c53))) (q (q (w 0x6fc1fa81f7033a 0x181c30485cf0b9a 0x173c03285cc87eb 0x43449845b78c12) (w 0x38c61ff897e9c5f 0x316471dc4ff12fd 0x38fe34889d69c7b 0x38a67148e41921a)) (q (w 0x390e3e087b707bd 0x2dde34f8b77109d 0x12e44228a471605 0x71c57e4e458d46) (w 0x1f2c0d28b149c8f 0x10bc35c868d0a4e 0x39263038439086a 0x2eaa59bc1c7166d))))))) (q (q (q (q (q (q (w 0xaec26a89cf0b5a 0x212c4778a47106a 0x1a8c7248b15108a 0x26443e5890d01d2) (w 0x1a3c34686910a4e 0xe3c303827f0d72 0x10bc21a8439070a 0xe3e4eb8e29138a)) (q (w 0x274c714c68513ad 0x4ca1c7c38f1c97 0xbe44934e4d81d2 0x275a727c1bf038e) (w 0x1242728c9bb0d1a 0x15542b184430f92 0x2eac53186591bfe 0x1f264b185fd0c5e))) (q (q (w 0x7ea729c1c71bc1 0x35c6364e55838e 0x69472781f69caf 0x1c427890d0eba) (w 0x169c1c7827f0d3e 0x30ba72cce5111de 0x273c2fc841307ae 0x21fc4bf82bf095a)) (q (w 0x23bc2dc806700e2 0x7ea72dce510b4e 0x304c72d4e4f9c9e 0x396e34d897f09fe) (w 0x26bc72d86a71c9d 0x23bc1c7827f1cb2 0x10bc21a843918b2 0x3a472486a29c9f)))) (q (q (q (w 0x340c3488991121a 0xc044864e498c0e 0x7f44938e59834a 0x1a7c427875d1caa) (w 0x3944477827f1cb6 0x19641eb8cf09cab 0x273c2fc862f185e 0x1c443f897f057e)) (q (w 0x20d41db81fd00ce 0x694688875d1582 0x243442788431096 0x395470980070d3e) (w 0x23bc2d385b904fe 0x10bc21a843918b2 0x33c67278e510d36 0xb5c1ac824f0061))) (q (q (w 0x27dc55682c31c8e 0x27a42d887551582 0xc62d181a50eae 0x393e17c8cf705f5) (w 0x16c2678ccf11c95 0x33dc17c4d519aa2 0x16e41c7823b1882 0x394c0868c8099ef)) (q (w 0x2b0467b8927038e 0x1a8c42788430f1e 0x38a44e98cf111de 0x1f244e74c819ca2) (w 0x9fc038887f057e 0x393a3e4ccf111de 0x33de2dc838f0476 0x249c0e3803103ed))))) (q (q (q (q (w 0x320448681a519ee 0x32064778e5104fe 0x2644293812b157d 0x20d434786b90f92) (w 0x212c4eb89f3142a 0x1a9c0fe86a31086 0x23bc303827f034a 0x274c1c8839919e2)) (q (w 0x39047288c811c52 0x264469a89a08d4f 0x103c34784ff076e 0x30bc1eb89d70826) (w 0x123c4d7897f1ca2 0x2b0441a86590902 0x18bc34f88431096 0x82c186890d13a6))) (q (q (w 0x379c13f820d0616 0x10bc21c84350572 0x82e35382bb139e 0x183430784871531) (w 0x196435886af04c6 0x2f5c35e86c31756 0x212c5608a15106a 0x1a343e5869f1086)) (q (w 0x17f421c8435085e 0x379c13f862f12c6 0x10bc21c84350572 0x1a9c15d89cf13ae) (w 0x364471583dc8f93 0xbe43b589270f6a 0x6fc02b860d0c1e 0x30bc5eb8bab08d6)))) (q (q (q (w 0x291c56088351a1a 0x2114421884b0f1e 0x2644074869f109e 0x1a34347890d0f96) (w 0x17f413f87c90d22 0x10e421a838f12c6 0x275c317820b085e 0x82e35382bb139e)) (q (w 0x275c105868513a5 0x1ab418381fe8417 0x18246b285e30b9e 0x7f2353c20b138a) (w 0x6fc17c47c995c6 0x1682640c1fb15c7 0x38416f4cf18316 0x14243534cf7834a))) (q (q (w 0x178c67a89af0dae 0x82c4e2860912fe 0x1aec67f859e8d4f 0x152c45082e90312) (w 0x343c2738de30d02 0x1e3c4f98a15106a 0x1a8442788431096 0x2940944cff821a)) (q (w 0x10d411d81e50572 0x1840c04129871e 0x22840c4812900be 0x6fc6c68de30a96) (w 0x17443c789f3142a 0x1a841eb884f1086 0x9fc493810d19fe 0x82c4e282731342)))))) (q (q (q (q (q (w 0x38e44e78609071e 0x275a094c6a713a6 0x12e46c6c9910a82 0x152c4f98de389c2) (w 0x1a842d0859f1086 0xf5c16084ad0316 0x4a42e785cd03be 0x268411d82351c72)) (q (w 0x82c4e2860904e6 0x1f2a094c6a713a6 0x3104349890d101a 0x139c5a680fb1322) (w 0x213c421875d13e6 0x77c1eb88ef0d42 0x9fc2e785cd037e 0x274c21c8435085e))) (q (q (w 0x26841c785550d4e 0x82c4e2860904e6 0x6fc1eb85d0969b 0x210c4f98c8f09ce) (w 0x2d34493810d0d42 0x26840948e130aaa 0x10e435389d304e6 0x82c4e2842f086a)) (q (w 0x43464741298c12 0x4a6094897e9c73 0x15544c88505135d 0x394608684e714f6) (w 0x29ec48680fb1881 0x1414477899107ea 0x2d342e789af03be 0x1d744f98e51124e)))) (q (q (q (w 0x268434e884f1086 0x9fc1eb897f04e6 0x82c4e28609071e 0x4a42e686a713a6) (w 0x4a6304820b138a 0x17c1fac1890301 0x794450854b00c2 0x6fc1008b3f191e)) (q (w 0x249c086838f0476 0x179c2ef82c0969b 0x210c5a685d49ca3 0x2714351884f0f1e) (w 0x274c09486090416 0x10d421c8e3d0d4e 0x1c4864b4d885e 0x1f2c2a5880d1bc2))) (q (q (w 0x25fc0c285d90302 0x18402f807110fe 0x23bc0f288a103f6 0x9fc0df8201167e) (w 0x10e421a842f0476 0x249c10589c5071e 0x381202fc6a713a6 0x17c2ea4de18de6)) (q (w 0x1d743c78b4d1c26 0x82c4e286a3109e 0x1a9c4e981290c12 0x38c421784350872) (w 0x33fc4e74b4d8252 0x25fc1f285df1342 0x1a9c4e9827f07ae 0x249c094820b138a))))) (q (q (q (q (w 0x6fc59f4cff969a 0x18242b985d51142 0x4345e08d8c9c0b 0x16842a58e051342) (w 0x39440c584ad0b3e 0x213c3c7823b046a 0x274c10589c50d46 0x249c67f897f0d4e)) (q (w 0x25fa5a6cb4d0252 0x271430485d507ca 0x20a43734cff8416 0xf7c47787cb0f6a) (w 0x11b44bf85e70bb2 0x323c53184c100ae 0x4342aa8bbf09ce 0x384c02f8cff1342))) (q (q (w 0x1d744f98a15169a 0x1a8c42788430f1e 0x27144b1827f124e 0x10e435389d30416) (w 0x17e094842f086a 0x2d3617f83d7169d 0x3ec4f24b4f8baa 0x243434b8c411322)) (q (w 0x1f2c5a781bf101a 0x9fc2f385d911de 0x1d7421c8435085e 0x1a7442189f3109e) (w 0x27142aa86a713a6 0x25fc304838f0416 0x1c406890c969f 0x23bc4bf85d90f96)))) (q (q (q (w 0x316467f81bf0402 0x1a74427875d169e 0x10e421a842f04fe 0x1a9c4e9820b138a) (w 0x2efe4068e40969f 0x33fe4bf85d90f96 0x23bc351884f0eba 0x10bc13f81bf0402)) (q (w 0x82c4e28439086a 0x378a6c6c6a713a6 0x26842cf85a10a96 0xf5c1f283ff07f6) (w 0x25fc351884313e6 0x8ec11a82c10316 0x36342ea8b4f135e 0x274c304820b138a))) (q (q (w 0x396464042358d4e 0x177c3e58b9703fa 0x23bc11a82bf0bae 0x82c4e2838f04fe) (w 0x4a421784350872 0x179c4bf405f80be 0x2714094805f046b 0x274c3518c110416)) (q (w 0x8d44e2405f8d4e 0xe6417c41298416 0x23ba11ac05f071e 0x8d40df820119fe) (w 0x1a94427875d04fe 0x1a9c4e9820b138a 0x80621784350872 0x10e43e581a51c81)))))))) (q (q (q (q (q (q (q (w 0x358211ac435085e 0x1a5c48682c181c2 0x10e42ec87cb11de 0x39025a7c435085e) (w 0x8d45a789911642 0x1a9442786fd0bb2 0x1a9c4e9820b138a 0x25fc4778201124e)) (q (w 0x18242e781298252 0x29ea100c20b138a 0x2684349899116d6 0x18242e683d704e6) (w 0x213c3ae8bbe846b 0x79411a87cb0d42 0x23bc10081bf0b6e 0x17c1cc823b04fe))) (q (q (w 0x2714094897f071e 0x10e435389d30416 0x2d9a02fc42f086a 0x213c421878f13e6) (w 0xf5c493810d0d42 0x173c2e681bf03be 0x80630482731342 0x25fc35389d300be)) (q (w 0x17e10589c50252 0x139a094c0db12fd 0x3902105c5551a52 0x17c4a0827f11fa) (w 0x8d62338e1680bf 0xe3e29685350f81 0x35c21ccc68115bd 0x18244a9442f84fe)))) (q (q (q (w 0x285456382e68873 0xb9e42788430f1e 0x38b22dbc3331219 0x1a544dd46a78c12) (w 0x92c12785b08f97 0x29ee09082f692a7 0x2d3e19583310ed1 0x2dea02fc05f1c95)) (q (w 0x35e25dfc2c5058e 0x1f1456f4c1180c6 0x2b04427878f038e 0x15cc61347c59086) (w 0x33fe07d82fe9903 0x1d143b14d79868e 0x29ec49341ad835a 0xd1c1aa83511142))) (q (q (w 0x29ee2f9897e8e8b 0x7a40f3806518b9 0x1941f741e789f6 0x20340bf8bd698bb) (w 0x284443286c282ff 0x155408683511a52 0x378e0708a569b1b 0x2bba702c6ef0ea1)) (q (w 0x34a41058a110b7e 0x4341a88d8d0aaa 0x183c3068a988417 0x2196508886495df) (w 0xb5a574cae91711 0x3a472b4d8d834a 0x274c1948d4a9c63 0x13c44d04d4b9c52))))) (q (q (q (q (w 0x162407d854b0aaa 0x23bc43f8071026a 0x17cc1fd8405095e 0x182433884810cda) (w 0x29544bf805f0c0e 0x1a74427884d0e5a 0x38a44e98e3d935e 0x230c3b14e41939e)) (q (w 0x3904255897e9c97 0x17c30386090ce2 0x15546df4e41939e 0x156431c86bc9b7f) (w 0x394e03788009ca3 0x250472086cf13ad 0x13e42cc4e41939e 0xa340fe4e558ae6))) (q (q (w 0x4346c94e578342 0x39662d1841909be 0x1bbc5bd8c5503f5 0x2fc64689630bfa) (w 0x4d409b8e570832 0x1d141bf40bf8b46 0x69c1de85b2991b 0x7241ed8be09caf)) (q (w 0x39762b184269cb7 0x1c464a4e5f9a1a 0x1fac1128589017e 0x1cb44b185fd0aaa) (w 0x21144f4884f0eba 0x26ec2d18c85142a 0x29544218ac10bd2 0x177c4e286a5109a)))) (q (q (q (w 0x181c304805f0cde 0x38a44e989cf12fe 0x4c406286e8817f 0x305c0748b2f0f82) (w 0x1cb44b185fd18f2 0x213452a884f0dfa 0x79c1998c8c818b 0x1acc22480c51322)) (q (w 0xc4c0d28d1118fa 0x2fc4d08007121a 0x26ec4e285a3190a 0x182433785e90bbe) (w 0xddc02f86070476 0x1d743d3897f11de 0x29544218ac1109e 0x26bc72086a5109a))) (q (q (w 0x274c4e789d70d9a 0x113c06a40bf9c52 0x7ec09b80510056 0xa5c03880b10166) (w 0x162443f85110ab2 0x2fc24084af0b16 0x1cb43ae871514aa 0x17f4352884f109a)) (q (w 0x26bc72088ef12c6 0x274c4e789d70d9a 0x213a015c97f1c52 0x2ca028c6a515e6) (w 0x1c541c1813702aa 0x1a9442787a70e5a 0x2e5c14b8e2913a6 0x23bc25584b110fe)))))) (q (q (q (q (q (w 0xac3388e410902 0x273c02f86070c12 0x274c4e7802b1c7a 0x10643e5402b9c52) (w 0x3a4073890d01aa 0x264429789630bfa 0x275c09a81370d1e 0x210c560884f0e5a)) (q (w 0x2c63048273138a 0xf0463884d11321 0x3fc07d8d930b46 0x1ba409883dd018e) (w 0x3543a687af0f6e 0x25fc4b185fd1952 0x26842ac854b0a22 0x325c4dd40b38aaa))) (q (q (w 0x111c22689910d26 0x1b403480b30a5e 0x268413989c50162 0x21fc28885590aaa) (w 0x12042578ce10b12 0x18244bf85f30cde 0x1cb40f6805f0c0e 0x21144f48a47109e)) (q (w 0x213452a88431582 0x2c671489d30d4a 0x26ba059c8c30261 0x273c4eb86cd0162) (w 0x2c453d866c8163 0x181c30489cf0056 0x3a46e7402b80be 0x2fe1a587cc8163)))) (q (q (q (w 0x3de30680f70cb5 0x13820aac4ff16e9 0x1c7211dc46519f6 0x1a442db444d8f52) (w 0x213c3d38383089f 0xa6471489d30d4a 0x1c564eb802b11de 0x6943e5c68d1375)) (q (w 0x392419480e105be 0x274c3688e3f121a 0x303c486487f9c52 0x18d432c49cf924e) (w 0x21fc4eb4a7b88ce 0x213c37e87151282 0x38a44e989af0d4a 0x1ff44e9471591de))) (q (q (w 0x1ac062487f9c52 0x243407481a5026e 0x21fc2ac8555000e 0x213c39685a70c1a) (w 0x38a44e9802b0d4a 0x1ba2062c9d70f96 0x1c523e5c763038a 0x2642062c8ef018a)) (q (w 0x275c0628af38d1e 0x1c6f9890c818b 0x268406d89bb16eb 0x27144bf887f0aaa) (w 0x212c41a86091756 0x38a44e9802b0d4a 0x1abc3588a9890ff 0x122424186510d7a))))) (q (q (q (q (w 0x28542c489630bfa 0x1a944268a551086 0xa441428e2913a6 0x2dd2646c02b10fe) (w 0x2dd671489d30b4e 0x195431781291389 0x1a9442588350c12 0x4a671489d30056)) (q (w 0xc5c1ac8e07139d 0x12243288a990f9a 0x22845ba89bb0252 0x15642aa855b1342) (w 0xa444a08c8d0a9e 0x17f443f8299050a 0x285442786fd12c6 0x274c01586a51086))) (q (q (w 0x275c0628af31c52 0x1bca062c8ef0e2a 0x1ba2094c1010216 0xf5c353471580de) (w 0x2e24353c4e1138a 0x31401586af097e 0x10e243fca1513e6 0x10e64bf89c50bce)) (q (w 0x26ea477c4431756 0x2a644e2860d0322 0x1964127862f0c6a 0x258c2fe86090cb6) (w 0x2a62304c0c50056 0x182411d833511de 0x285441a887f0706 0x210c42587a713e6)))) (q (q (q (w 0x258c2fe86a5109e 0x38a44e980c50056 0xd44493834b06a6 0x249c31786a68c13) (w 0x28546cc86c313ce 0xac350884313e6 0x182471489d3018a 0x21fe1828c0a8c13)) (q (w 0x43408389271142 0x1a3c4c889e501f6 0x2504350884313e6 0x38a44e9860911df) (w 0x10e2304c9d7018a 0xac32c89bb8c5e 0xc0c2db49cf818a 0x16de1a889270e8a))) (q (q (w 0x2eac5eb84430c25 0x6fc0ef89c50c5e 0x1da441289cf0b6e 0xac2fe8383066a) (w 0x1e9c1a58353018a 0x20d44218ac1109e 0xd4449386a11096 0x4c22dbce2913a6)) (q (w 0x1d16062830516d6 0x228419481890745 0x1d14493836113e2 0x213c39686fd139f) (w 0x24344c880e90d42 0x25043688e3f0d1e 0x274c02f83470b6e 0x274a2dbc9d71c52))))))) (q (q (q (q (q (q (w 0x1ae25bace2914ea 0x133c16c85270652 0x291c50a89e7158e 0x213c42288430dfa) (w 0x24344c880e90d42 0x25043688e3f0d1e 0x18244d085b716ea 0x26bc71489d30c0e)) (q (w 0x38342e1460993ae 0x2e2453186770216 0xd2c21c8b758c5e 0x27cc0f6802b0bfa) (w 0x1a844218a151582 0xb8c71489d3018a 0x1a9a21cc351124e 0x17f411289e716ea))) (q (q (w 0x2b044f981ed0056 0x210c6cc8927142a 0x38a44e980c50d42 0xac14a82890872) (w 0x31471489d311de 0xc0c17d443993ae 0xb1c6e88df68d4f 0x21bc16f80290092)) (q (w 0x3a40588131026e 0x1cb401589630bfa 0x210c50a884f0dfa 0x264471489d30d3e) (w 0x15cc353890d178a 0xd2c45087630242 0xde41a8892706aa 0xa5406285fd068e)))) (q (q (q (w 0x1b0a058c02b0512 0x285401580c51376 0x38a44e986a51086 0x345c02981d291df) (w 0x1d2c477892705ce 0x1b0c112862f0e2e 0x1a844218a150d82 0x274c06281ed0bfa)) (q (w 0xac14482951c52 0xd1c4e740b18162 0x1a3c4c880e900be 0x91c54c48ef8da2) (w 0x1ac416c8635088e 0x1b0c26884cf0d5e 0x23bc4f386c1158e 0x1bf45238a151896))) (q (q (w 0x213c42288430e5a 0x24344c880e90d42 0x2c44a08e3f0d1e 0x17f430484391342) (w 0xac71489d312c6 0xfba058c9d7135e 0x179c100443995a2 0x274c062820192fe)) (q (w 0x92432a46099c52 0x7443a98bef0cb2 0x170413180571c1a 0x19dc35786b10b86) (w 0x18244e28b890c5e 0x3140f689630bfa 0x210c50a8ac105c6 0x2c4352884b106a))))) (q (q (q (q (w 0x23be0158e2913a6 0x212419886911219 0x25fe71489d3052a 0x4c464280e701a9) (w 0x1cb44b185fd0882 0x29544218ac1109e 0x38a44e986a5109a 0x26ee2978a989323)) (q (w 0x170417280571321 0x2e2433b86af0b86 0x210c50a8ac10c5e 0xac71489d30d4a) (w 0x249c0588609138a 0x2c64eb8af311de 0x31455482011389 0xac3528843142a))) (q (q (w 0x2c60588e2913a6 0x1bca100c3050749 0x4dc080810b0052 0x158c2ae84270262) (w 0x111c05889630bfa 0x38c5368abf01c6 0x274c352884f0e5a 0x23be4eb8af31c52)) (q (w 0x26463528d2f109d 0x2c9c16f80330081 0x1a9c1bc8295121a 0x17f41a385b706a6) (w 0x38c062802b12c6 0x16dc227837e8b6f 0x3ec42286fd0f4e 0x38c09881370092)))) (q (q (q (w 0x275c34e884f0e5a 0xfba227ce2913a6 0x16742cd84f707f2 0x1ae41c38a9d15a2) (w 0x2c42a58607086a 0xfe606283050da2 0xcc0ad844b12e1 0x149c26784d5162a)) (q (w 0x22842b4816507f2 0x38fc486874506da 0x3ec024844f1282 0x258c2fe8131026e) (w 0x1ce439680e30162 0x1a744228a47109e 0x26bc4eb88ef1342 0x8fa0b2ce2913a6))) (q (q (w 0xb0c6a583a31c76 0x2f9a11fce3f121a 0xcd4348890d0586 0xd441bf83811296) (w 0x1bf43d3802b12c6 0x4c409b810901fe 0x1a74427872d01c6 0xfe64938e2913a6)) (q (w 0x25043688189047d 0x4c408288a107f2 0x213c3968165124e 0x268402f80e30d3a) (w 0x274c4d789d711de 0x17e4eb8af31c52 0xca41448e070ecd 0x38dc4bf8659194e)))))) (q (q (q (q (q (w 0x258c2fe85810a5e 0x20d442786fd0162 0x1b844e986a51096 0xddc015864d1c52) (w 0xcc4b841658afe 0x133c26a8b150912 0x156431781650b16 0x271452a89630bfa)) (q (w 0x12442680b10c12 0x24340748131026e 0x1cb44228a470d22 0x38a44e986a5109e) (w 0x303445041658056 0x155418289a10ab6 0x5944a080b1018a 0x364446182e8818b))) (q (q (w 0x15644b185fd1952 0x4dc12580270162 0x27c453f82c31a1a 0x310c71f890d01d2) (w 0x275c05880c5124e 0x213c37e872d0f1e 0x213452a8845148e 0x38a44e9805f0d4a)) (q (w 0x12c5b3402b8056 0x2bca02fc10d009a 0x1432015c9d70056 0x2c62ce859b095a) (w 0x1ca062c7170e95 0x3140e9416599b2 0xd4c1a58766818b 0x8061b68200847f)))) (q (q (q (w 0x21521fccbad1405 0x109a21ac2df033e 0x1d4c0e8444f88da 0x16de33b85c28b03) (w 0x16222fec62f1712 0x9ac2e14607983e 0xd44723460984c6 0x1d16240840c8d4f)) (q (w 0x1d4e37e8a4716b9 0x196221cc43909ed 0x36741ef885588da 0x40408586e70f6a) (w 0x228625c89e509c2 0x23be3ba81a10ecd 0x2436035810b0265 0xf7c026805703f5))) (q (q (w 0x1ed4296876a924f 0x2fec25c84e1124e 0x4a449384e49283 0x249e3b584270f6a) (w 0x13844a0846510a9 0x29ec49348558972 0x2fec42a89279a1a 0x134422383ab0532)) (q (w 0x31e44a0c4b9099e 0x212419a823e92c7 0x13841d688a092ff 0xeac49389a18972) (w 0x12e426784d1088e 0x41c498492797f6 0xa7453d89a0935f 0x1b9c213870300e6))))) (q (q (q (w 0xa429685350de6 0x133c26881010216 0x23b40718931026e 0x213c39684b911ba) (w 0x210c4f98845148e 0x2686351884b106a 0x1cb44d080e312c5 0x2114523884f0eba)) (q (w 0x212c41a884313e6 0x8fa4b1c5b90d46 0x42c19a89c58dde 0x24c453a88490202) (w 0x258c34889da939f 0x274e14c8a7492c7 0x98c18b824b0ecd 0x21240fd81fd0dde))) (w 0x275e095810b14ea 0x1bcc536c3db09c9 0x26c2664af38252 0x9b8772)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1026920227353051177),(4,3431436709216217350150),(5,1805979735667294212),(9,1053962173398220933),(12,1053962173398220935),(14,1053962173398220947),(15,657604719426961424),(21,235),(24,10957829906074121445417),(26,6789194545579405975685),(29,8560262142083443769477),(31,6789194545579406041221),(32,51177427936563469212387987540404125700),(33,108312969494662),(39,436884902009806879),(40,8120868872),(45,127558852092039),(47,12618969110134265028615),(49,122060287959175),(65,109962438246537),(66,14228553877),(67,30528771529030001548730373),(75,47522051017484428944849675546907557905),(77,107606942186589563183054925),(87,2302073),(88,5192910944804581875748044407046289),(89,14647975838708622589956),(95,210014103412795),(96,210013029646395),(98,262474118076930293647676858374),(100,130869245464505973024653331),(106,262470492037476332790708486148),(109,1071983720276877513),(118,42041724001885539835292774635983650992),(123,126044094007425630628061232),(124,9150490359409638965264),(135,1396163716931960851),(147,117658348609669),(148,1842020080779714564),(161,855787295844065427),(168,3136239260595290284082),(170,68010194889103605864071327),(171,33853944681723146380099628),(178,6491024725156535597158810452541444),(181,262463237744553761983627837444),(182,152464114477142015958780054190553332850734),(189,68010268423848631332905102),(191,33249260523574189116170278),(200,1071983720276615337),(201,25636462686),(202,131957302001805),(203,210014103691358),(214,262460819671553603842240454660),(215,10773348923201055662084),(221,1026919682631073957),(222,1026919682631049348),(232,10846928735012546469894),(233,10847144907794660253702),(234,10847144912192706764806),(235,10847144912193109417990),(242,819750800968704134),(243,69521167687170105879625895),(244,1035923583082487942),(245,1035927981531652230),(255,833265998501306502),(256,77378373722804219242872991),(261,4501469478078902706231),(274,210013029670971),(278,1806001728584532012),(282,2150170653798360943369593620054020),(285,115465033855101944296251471),(287,1819512527936544812),(306,1396146124410445839),(308,8117540287063462060180),(310,130870278536229392593764366),(311,1035925232349929606),(312,131957436039345),(313,1071984270166909129),(316,549707643026093256057979797638),(329,8412679160296561352741),(337,1482836),(338,8633945523490613698722),(340,8633945523490613641361),(352,544991083940454441),(358,14757656497436332810258),(362,27807507699143586621849612),(371,1697908740726382630),(397,42041724006838508032711102438137127057),(400,1270082716897075218),(417,105565801316527),(418,138551150149807),(439,8633945526239057166495),(442,18791718965),(455,14610298739071461736514),(460,1396161518579933222),(461,68010194889103056108527801),(468,80273342496835),(472,216060880781411),(473,887298196832829572),(474,896305396087570564),(477,12544168821175965876229),(479,1459212463857246212),(480,1459221259950268420),(487,1026937276964864197),(488,1026932878649892996),(489,1026937276696404100),(490,1026937276964839556),(494,1468220762757849094),(495,1468229558850871302),(503,1035941177416278150),(504,1035945575865442438),(506,68010268576990810476822670),(508,115465624150921100168577086),(524,1612345298225651719),(526,1720568579890094159),(529,195720251220004),(531,15053020595190753755202),(533,923326993851793540),(535,1441249191900184631),(536,932334193106534532),(538,6247244621162532862840330308976646),(539,986377388634980484),(540,4503227308494622784180330819666054),(541,119860593524899),(544,193520556818509),(550,56494056015493839418056449965401620484),(551,123314529255307582965866562),(571,118761685901462),(585,1720442134375030846),(591,8892371093253319286929),(594,7969916788280344584325),(601,72544146368541726703468748),(609,59488956659663841706005026728650768388),(610,14351972260597132320786),(612,12215296054),(654,7084009138749755015208),(678,119687567288493311217205314),(680,1585320401255964703),(687,122407650373614628820762655),(690,1080990366486618164),(704,15089679871965743341574),(712,1013428126947221654),(722,213861857525859),(731,1612356293946564646),(740,70428452361209932601024662),(766,14094924823110016024614),(771,123323420617485105863835714),(772,1612345298024652847),(776,1639371844329504812),(777,1639370194458083372),(779,77380144830940816776732848),(787,1135039063399366828),(788,1080994217999302828),(789,1135037413527748780),(799,13503521126143398363182),(803,131957436235982),(804,131957436039342),(805,131407076245678),(809,972895727079120967),(833,11363649242107861958661),(851,11437445232199360487465),(853,1157562006184059030),(857,1333122117302255623),(881,1751936540138848260),(882,186923486978116),(883,1769950938648330244),(884,1787965337157812228),(885,136904701436001),(886,1751958533056086060),(887,1823994134176776196),(888,3318039),(889,1842008532686258180),(890,74960817064825511073480744),(891,3514711),(892,2629753),(893,235851754471511),(894,3547445),(895,1860016886029533206),(896,19948751844240868136501252),(898,3252489),(899,3318025),(900,3350793),(903,3318029),(904,3350797),(905,1040435979809579158),(906,14647012054641986838534),(907,1769972931565568044),(908,3186967),(909,3252503),(910,212945636025492529259076435972),(911,1396207697866973234),(912,3350807),(915,3449113),(917,3514649),(918,3547417),(922,3416349),(924,3547421),(925,901327947130237140924564340777),(926,3514655),(927,3547423),(929,3219749),(930,7969898772232433369169),(932,3350821),(934,3252519),(935,3285287),(937,15976758422209103929397),(940,3449129),(941,3481897),(942,3547433),(943,128452426897000134244352014),(944,153935319212039),(945,1783483730447679532),(946,14352044320389790793794),(947,1819512527466643500),(948,1842030525603495980),(949,14499618272979467206722),(950,23689609224),(953,10920657160112907026437),(954,14942340130748496445506),(955,14757823148216879308818),(957,2531609),(958,3449141),(961,30225949706249592599789572),(962,2548009),(964,3449143),(967,3547447),(968,3187007),(972,3350847),(973,80273342496875),(979,3547457),(980,1531274456545288211),(982,193520556802079),(983,3252549),(984,3318085),(987,3252551),(988,3318087),(990,1013428127148531847),(991,1878068121400131634),(992,14610298737421724516418),(993,4501446958431162843186),(994,13909308940825890578473),(995,1396146124343336982),(996,1391638675888308232),(997,17613609726801645310645872814238875652),(998,210014103388219),(999,3318111),(1001,756685010740740136),(1002,1026900988382969956),(1004,2941269),(1005,3449173),(1007,3514709),(1009,9445602263833815408807),(1011,3449175),(1012,33249260460539738727956502),(1013,193520556802135),(1017,109960961769604),(1018,954843394345042004),(1022,66526963810389),(1023,4169459609949858037808),(1024,153935184723973),(1025,864771401797632064),(1027,138548264091780),(1028,1080944183911415920),(1030,10920927384338698674214),(1031,3481957),(1033,138552827691103),(1035,3449191),(1036,3481959),(1039,963850593599782998),(1043,819735405523927094),(1044,1333121018260430853),(1046,1035908187637710950),(1047,1040449725718405270),(1048,15053047628335000698926),(1050,3481969),(1051,1008886589873487968),(1052,1860053722890649650),(1053,810728206269186100),(1054,869295344739147911),(1055,1387163114612752404),(1056,107605761626495690282967060),(1059,4169428086951623770150),(1060,66524816048176),(1064,15385039458423552778281),(1065,544987237797503007),(1066,33618351488952815704112096848230890886852631724073),(1067,3137857),(1068,1117012568181407864),(1074,115767265224433358701256726),(1079,544968543817842708),(1087,869295344739147926),(1096,711649014467035166),(1104,61151424669995858980135975662643445764),(1109,2941237),(1113,66524815949871),(1115,544968543952085012),(1117,175926223011871),(1121,1787965339640979460),(1125,66524816064572),(1127,77380144799410671918325920),(1129,115465403821309382422569039),(1135,66524816048159),(1143,17614319690372888063741565640026431525),(1150,66524815990832),(1158,1261055727171174407),(1163,66524815990815),(1171,4103802679305776195767475248499969980285222916),(1175,20736819220),(1176,8120352788),(1184,4103802679305776195767475248499979326134059012),(1189,544997681681383441),(1191,77380144799411771899838671),(1193,1603336999258267693),(1195,1391671665264181284),(1197,5192876272810820787439669213397137),(1199,77378373727311667630825632),(1201,594281041001543302732967485505),(1202,626468390340754003970409906321),(1204,1747442840008957956),(1206,1116972980930379896),(1208,262468981064678267941168398340),(1215,14905514205390708400176),(1224,66526292647991),(1232,415984427375354690553451651112),(1239,66526292205588),(1245,17614238568165740802326436309092384812),(1250,262463238002884740209226858500),(1255,299613529251312556336935501828),(1257,544997681681383465),(1259,3300675003662157636376987590275306755681566724),(1263,2398346975799809400854),(1264,12618036870511105556559),(1265,2892057),(1266,1540282755446382614),(1267,210013029818430),(1268,3416421),(1269,1607847196761096240),(1270,1265563178176659478),(1271,1387155418836803634),(1272,1387155418501275701),(1273,3383639),(1274,108210298300744259275636758),(1275,3383607),(1276,279253416017051656),(1277,279253417023684628),(1278,382840056878374934),(1279,3456759802112509794809503356636015011421011972),(1280,153937466810388),(1281,1720442135448969278),(1282,102265185853589),(1283,423386199433068564),(1284,1265563178176757782),(1285,1396183508611162134),(1286,1720545488266518559),(1287,1544786353395785750),(1288,1540282755446104086),(1289,1396149973036736534),(1290,3383679),(1291,1013428127551529110),(1292,153937332322312),(1293,169328817643570),(1294,169329153187890),(1295,169330361245749),(1296,1067469667436363860),(1297,228705801322558),(1298,1482872),(1299,141303955062848),(1300,1134995623226376222),(1301,1612349146651205702),(1302,3137913),(1303,3137657),(1304,3468402264857574031380),(1305,9150310206077084893214),(1306,1535779155818987590),(1307,2531613),(1308,2793793),(1309,12950091770787864870978),(1310,549499634189058140),(1311,495449291633590334),(1312,227057339187262),(1313,2548021),(1314,9445854480807251869865),(1315,3416405),(1316,1589821251701587988),(1317,1049444273005002792),(1318,1044962120432017577),(1319,8523427204579471057065),(1320,1040450275608436886),(1321,1044962121573015718),(1322,3514721),(1323,2398355985748044693524),(1324,1391648023146627120),(1325,77380587593332631719485585),(1326,27808430166961558508437516),(1327,1535756613347213332),(1328,1121520016703086742),(1329,14094852763866106617878),(1330,53332018856004),(1331,3407993),(1332,2531449),(1333,66526158282805),(1334,12618036865013211381767),(1335,8191327264457543114887),(1336,1720442134173589559),(1337,495447640419844144),(1338,66524816064560),(1339,34155880939183128199897108),(1340,2629943),(1341,1657386791655301168),(1342,193528073035870),(1343,544965795038658580),(1344,544965795038437381),(1345,175926222970928),(1346,1153060606586691772),(1347,1387138925356941332),(1348,2039860),(1349,210014103388211),(1350,9445872508951536042172),(1351,139104864895060),(1352,16979525716),(1353,77380587498732843845845076),(1354,139100301197364),(1355,16979230772),(1356,262470492037476332793191841836),(1357,16979525684),(1358,968375087236718727),(1359,77380144655278989490192553),(1360,101167351906367),(1361,414377899525849108),(1362,210014908588079),(1363,193520556703775),(1364,1720437186975481918),(1365,8560262140434176327816),(1366,3416373),(1367,9445872508950931939516),(1368,2793781),(1369,25692699239112873404039188),(1370,30528992889958886600376340),(1371,7010591510958125162646),(1372,1044936279962443912),(1373,1153060607592603709),(1374,118210788769887),(1375,544986138285875220),(1376,3383655),(1377,2941285),(1378,210013029883966),(1379,210013029646387),(1380,77380587521269540660576461),(1381,1531270607113969684),(1382,131407076188334),(1383,77380144857964063808397509),(1384,1040432681274646678),(1385,77380587593332631719485609),(1386,14094852755069543628822),(1387,2287643992258964013076),(1388,101166009729078),(1389,66524816007221),(1390,292766964819337236),(1391,1396151622304153638),(1392,292764215704682534),(1393,104465954168871),(1394,1540284404713799750),(1395,1387154318989631508),(1396,36876406926329292692013126),(1397,175926222913567),(1398,1400686561704026167),(1399,2292182188181463838263381710028846),(1400,3813571725788028250200155760373684982306095108),(1401,1012738319093439253098075930628),(1402,1387141674270367780),(1403,262473514794756239832709087236),(1404,193520556744784),(1405,108210298332287599078989862),(1406,1396149973036736550),(1407,13134545706772720951337),(1408,1396151622304178214),(1409,1531274456545771573),(1410,1531277205324841013),(1411,436900846606368821),(1412,5192920853161189796119410466488524),(1413,1441214007528054825),(1414,986407080079646870),(1415,8191327262804852523092),(1416,1585329197751713809),(1417,1531274456545517588),(1418,13909259409475521249300),(1419,153934379532305),(1420,117658348167263),(1421,10000211990),(1422,18791718932),(1423,1040441476292984872),(1424,1387155418165714980),(1425,1603349094557589572),(1426,633898146528692003997742284960),(1427,15384967400829514850324),(1428,18791604244),(1429,89464680070542517336350758),(1430,102770058244436240212721684),(1431,1387155418031472676),(1432,46732935602207),(1433,1860038327513047062),(1434,4169419059958408093716),(1435,11437445230550092947487),(1436,193520556818517),(1437,2793753),(1438,1134993973220663349),(1439,170427993604127),(1440,16710443045),(1441,2040008),(1442,2810165),(1443,1531277205324840980),(1444,216195324518236168),(1445,391859901523484692),(1446,103370500236976676494098519),(1447,15089914069593136472110),(1448,414377900465373204),(1449,544961945942654984),(1450,10920711204958843764741),(1451,292766964349321236),(1452,292768063860949012),(1453,1396151622304055327),(1455,186923486978130),(1456,18790916104),(1457,1396146124611698710),(1458,12987016795678822875185),(1460,118761685434463),(1461,104465954168855),(1462,138555176984789),(1463,963862685744357416),(1464,113260906021007),(1465,2398355982998929981462),(1467,544961945942671396),(1468,1603340847750209572),(1469,2150190453584585897409895756611588),(1470,9445818464106941358256),(1471,8191327255110284394548),(1472,117658684211351),(1473,1612349146651058246),(1474,188567720722440),(1475,62870636662092569238446216),(1476,1720442135448969310),(1477,633896029395852146902847185041),(1478,41210733388109899868707539066578862216),(1479,3137895),(1480,1013428677844263110),(1481,1013430327178879174),(1482,972895730301067411),(1483,109960826789897),(1484,869298644079460514),(1485,238045743972360),(1486,1612350795918393382),(1487,77379554463065167451390111),(1488,109413756493959),(1489,131957435981998),(1490,33551491928950896100589612),(1491,14093861973597956587582),(1492,196820165517379),(1493,1657386792527913008),(1494,1612356293946564678),(1495,77380587521266241387438240),(1496,9445746394416664543327),(1497,77380144799408473029337248),(1498,101167351193623),(1499,5192893616363044919269153611989152),(1500,127558852329543),(1501,1040435979876753583),(1502,66526292484127),(1503,2150190453584401461496005454520324),(1504,544987237797502998),(1505,7932964725840985636894),(1506,1013431976379195542),(1507,846777897163235461),(1508,4706053881015717925517961905356932),(1509,1540298698834763798),(1510,66526292647967),(1511,77380587521266241387331744),(1512,77380144857962415681773744),(1513,210013231210558),(1514,131403989049519),(1515,1612349146651205670),(1516,3375225),(1517,70126220906302428157116551),(1518,828762946816958503),(1519,77378373727311667563593878),(1520,1612345298226036774),(1521,1135039057156775977),(1522,14228299911),(1524,9335106449725394895010),(1525,7121271975399778410646),(1526,66524815949855),(1527,123314603042287727034376258),(1528,13577312605488041033805),(1529,18790547461),(1530,13208364209366676987945),(1531,106115557138606),(1532,1441214007528095785),(1533,202317723689008),(1534,544996034964373542),(1535,9150454357554480742416),(1536,186922681647171),(1537,32946918338680239438708780),(1538,1720568578346590287),(1539,53332421550142),(1540,170428463505427),(1541,869295895434485910),(1542,968380035106267295),(1543,968380035039142047),(1544,8486502191785355886792),(1545,2941049),(1546,23623114843),(1547,193520556793941),(1548,1153060605445120093),(1549,153937332396051),(1550,3579091739247865479188),(1551,123323420617485105863729218),(1552,104465886789671),(1553,1040453574143418569),(1554,1612350795918647334),(1555,999917878961954975),(1556,13208332681418425950249),(1557,1720435537305124895),(1558,222655533981702),(1559,1612350795918647366),(1560,886440029462153668466274345061),(1561,981897982156210240),(1562,1720545485649223727),(1563,11437229051169969717255),(1564,1531345375045763092),(1565,96114140846670166331080734),(1566,123617203242902980055646238),(1567,58337607596435821894566047),(1568,869299193969549462),(1569,1585329197751640141),(1570,1720442134173540383),(1571,14647975849154721423391),(1572,1396149973036711967),(1573,210013029539887),(1574,968378385771577503),(1575,33853944744784538091667500),(1576,8191322747112812363911),(1577,579421832775745762476176982148),(1578,14905446628855839596585),(1579,1085495069048758447),(1580,981902380337037398),(1581,277330607695589446404865884176),(1582,1035941177416278183),(1583,277330608654923736974124138512),(1584,972895730502393991),(1585,247607956756593339174915981316),(1586,1135025315879510148),(1587,1117009263874285661),(1588,1040453574210543817),(1589,1639371844329504817),(1590,3099395315889445421062),(1591,1612345298024325127),(1592,999917329072070806),(1593,292768064666255380),(1594,53332622876734),(1595,1612345298225864751),(1596,153937332477957),(1597,743160465748410436),(1598,544994935452770340),(1599,6896281739058667973788143892611076),(1600,1013428677844066463),(1601,13208332681420103868486),(1602,13209454080476299665487),(1603,77380144655278989489987729),(1604,25300205576),(1605,8120352776),(1607,15237433991081509568534),(1608,999917878961037335),(1609,70126220906306276918108296),(1611,1603340847884836932),(1612,12886384704),(1613,1482859),(1614,1157525167309062198),(1615,138549069095007),(1616,2941239),(1617,7748667835336219674007357377331230),(1618,1616826354777866278),(1619,14942340134597927993410),(1620,14610298741271156064322),(1621,1585320400853245969),(1622,8892384591956164354210),(1623,154487894032464),(1624,1040450275608019079),(1625,1080983771162443888),(1626,13134568224772871299149),(1627,70125667467949770584162437),(1628,574473094970082794893887996036),(1629,8560329690579020873862),(1630,574473094970082798742581878982),(1631,3579091739247865643028),(1632,65289669010057028514799751),(1633,8191327264457543311495),(1634,1040432681274695839),(1635,981902380201853007),(1636,963857187447693335),(1637,74961444515344891086233720),(1638,108210667235642776568184879),(1639,1396151622304153631),(1640,1468220762757849127),(1641,11437445232199360462895),(1642,421967749342159459622661963987299036446724),(1643,1612345298024800335),(1645,855785096552505513),(1646,1531279404817883141),(1647,66526963810396),(1648,66526963794000),(1649,9187564043775398912184),(1650,77379554490087314904653984),(1651,77379554463060768935116959),(1652,1724945734069534770),(1653,1035950524204638342),(1654,626470506292979722898237571232),(1655,131404995559591),(1656,77379554481080115716956305),(1657,30528992813381748808515604),(1658,1121527164670107745),(1659,1387164214594281513),(1660,855785096552300583),(1662,1279107512498880532),(1663,104465886920727),(1664,569509848836932696514374058118),(1665,9445872506202488479932),(1666,77380144848956865694474416),(1667,86441664509200697687007254),(1668,1603340847884836900),(1669,77380144799411771631280288),(1670,1531276106215890964),(1671,1540278906820018231),(1672,4464575992129231691817),(1673,3088695),(1674,2547833),(1675,554009278781251606),(1676,1387141674270367764),(1677,1396151622304153622),(1678,270245118055989268),(1679,247607956756593339174916005894),(1680,53332018757654),(1681,9187528000683587739782),(1682,18790916118),(1683,1441187618577842207),(1684,12654903331561725681686),(1685,188022327369783),(1686,193520556761173),(1688,25692699239116721896177684),(1689,67),(1690,544983389372448821),(1691,77380144799411771899830473),(1692,3579051193655737417783),(1693,66526963736644),(1694,544994935318528068),(1695,76473450434700800018350225),(1696,1071984270166843593),(1697,591805464962424588981524570308),(1698,186922681524277),(1699,1860034480363323447),(1700,972895730300788883),(1702,544996034964373574),(1703,16979230787),(1704,32644723813277031559643172),(1705,77379554490087314904318097),(1706,5192910949640395843681501287448736),(1707,36875853429412795251048468),(1708,170427993727007),(1709,1441187619047546897),(1710,9187518998432538239112),(1711,28412044404934394966654998),(1712,4464566959640202780692),(1713,9187518998432269648040),(1714,1121523315305422983),(1715,12080816263),(1716,1616828004045307942),(1717,1387144422915194900),(1718,68010194893607205894095007),(1719,1139534415481462938),(1720,1441187618913443888),(1721,1396151622304178198),(1722,66524480462901),(1723,1585320401323089951),(1724,100616454529047),(1725,195720318328899),(1726,72846340934460285912645768),(1727,1612380482732572742),(1728,544992186539229222),(1729,14647174191377277050886),(1730,66526292648004),(1731,65289853509024612403519621),(1732,586853704731496090487578239174),(1733,1261055730124251189),(1734,11363649245956354228265),(1735,981901280825409620),(1736,262470492037476332793527459884),(1737,886453927976544622506294968326),(1738,9445854480807251861673),(1739,8634089656273023344775),(1740,1860038328989499447),(1741,1040457421293019305),(1742,1468229559052197894),(1743,8153884266779054882836),(1744,869295895434617001),(1745,28789866504),(1746,8120868886),(1747,1387144422915080212),(1748,8120336392),(1749,9194905620),(1750,10134429716),(1751,8560118009301034106889),(1752,72846340893919642593140872),(1753,103911969529887),(1754,1603411766250586148),(1755,3579082728198776283156),(1756,70125999540869944015618184),(1757,153934379515921),(1758,544965794837348374),(1759,1540284404713701431),(1760,1720497661390233703),(1761,544958097450631176),(1762,169328347856932),(1763,70124486732196270763475077),(1764,544969643463712806),(1765,77380587593332632860598448),(1766,123314344747336099095494722),(1769,34896786059861623617969037133244302518922451664900),(1770,108210298300736012535848998),(1771,1261055728110698504),(1772,77380144799411771899814089),(1773,10330555025432120459270),(1774,1540282755446358035),(1775,13134590742771008118852),(1776,30830486412040401280090116),(1777,292768064666509362),(1778,110025384171170425272369220),(1779,981897982155816976),(1780,7121267464103569645718),(1781,1585320401255948368),(1782,1657386790648406055),(1783,126041880375618785197236244),(1784,4464598510126361813012),(1785,4464598510128509394985),(1786,7464206541841843005539712053641282),(1788,999917878961758355),(1789,484580867991042345405566264820243863289892),(1790,8523409192380991725769),(1791,210014103625815),(1792,1720563081526566943),(1793,14093857468346309992470),(1794,1328598175166021636),(1795,1387155418501308469),(1796,153937466613768),(1797,252559716987521837668862312452),(1798,262460819745340580137078677510),(1799,1720435536634175550),(1800,423386199433338900),(1801,1008926177124515936),(1802,77380587593335931865243849),(1803,262470492037476332790507159556),(1804,122113314174702019414515753),(1805,999917878961954963),(1806,77380587593332633129058480),(1807,11363649242107862130708),(1808,8560118009301034123397),(1809,9445800424966601416864),(1810,423386199433142292),(1811,66498890031625530464845957),(1813,1396163717401862197),(1814,1071983718196240553),(1815,66526292402196),(1816,342311508388257798),(1817,4464526443736230821908),(1818,36573732700023320383660052),(1820,1860038328989442086),(1825,262474119257666047147430658054),(1826,544986138285875253),(1827,11437445230550093045801),(1829,262463237744594295481530769412),(1830,1261054628464869384),(1831,8486358059002946240680),(1832,1720442134777831503),(1833,153935184994309),(1834,68010194889106355112902815),(1835,13134536697925339521029),(1836,886453927976558147051287019543),(1837,13208332683068834127879),(1838,123314344738327250707513410),(1839,8276064949556635084578989799915540)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695665,get4 s2695665 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695665 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x181411582cd1071 0x133628a8838859b 0x180421181f117ad 0x2bc41ec8c8296bb) (w 0x2c166842716cf 0x14b449881010252 0x2b044f985a31cb6 0x111c1d582cf1086)) (q (w 0x12e426883bd099e 0x2dd63518845148e 0x2f9e5ba86911395 0x2bc4373874b1cb1) (w 0x14b449884190202 0x27cc5f388ed11d6 0x111c1d588431582 0x12e426883bd099e))) (q (q (w 0x2f9e3518845148e 0x1ba41668b670f81 0x2b044f984b90016 0x2d9e256840e859b) (w 0x2ec23d809d07e1 0x12ac285447b881e 0x8fa641c411081e 0x8fa646c6cd13aa)) (q (w 0x227c11f4c9590fa 0x32346aa8c95030e 0x1a6c53a8849066a 0x21da646c4dd098e) (w 0x1c4646850b1b62 0x42c2a586ef026e 0xf5c27284e10202 0x1374263869b1906)))) (q (q (q (w 0x210c4f9884f0e5a 0xedc2678527135e 0x291c25c84d10756 0x2ca42ef86a3108a) (w 0xef4351884f0e5a 0x211452384b909a2 0x25fc53a48778d46 0x13441d589ce92ff)) (q (w 0x20d449389cd0972 0x291c42189f31096 0x1a8c427875d108a 0x12e426883bd10ee) (w 0x16e43518845148e 0x249e5948c8290ef 0x5624e7c4dd07ae 0x1d9c19688cb063a))) (q (q (w 0x1c2c0fa808b0846 0x42c37786e3026e 0x1a6c4e784e50202 0x213c39c872d098e) (w 0xedc42189f313d2 0xef426784470756 0x211452384b909a2 0xa0414682970d46)) (q (w 0x2f9c43b89630bbe 0x12c40c385a0863b 0x261464486cd172e 0x291c25c84cf0a4e) (w 0x13742868977108a 0x26bc44984c70d36 0x25044c048778d46 0x1d7418e8b7510ee))))) (q (q (q (q (w 0x20d442189f3109e 0x12e426883bd1096 0xc763518845148e 0x21de2c48d9d09c1) (w 0x211452384b9168d 0xc7618e89418d46 0x24c4080810b0599 0x111c1d588430a5a)) (q (w 0x291c25c84cf09a2 0x258e2d186a3108a 0x12e426883bd059e 0x2dd63518845148e) (w 0x139427081291cbd 0xeac1db84c7139e 0x12e426784d1088e 0x23ac47085df11da))) (q (q (w 0x27cc427872d0d36 0x1a8c4228a471086 0x4cc02683de972f 0x1f0409487b709ca) (w 0x22846868a7b084e 0x1cb45ba8b9711e2 0x20d442189f3109e 0x133c22383ab1096)) (q (w 0x291c25c84d1077a 0xc7447686a3108a 0xb3c4b18b969143 0x291c25c84d1077a) (w 0x2dd618e86a3108a 0x16e42fc8b2908f5 0x1cb42d384dd0d36 0x12b413f83b7109e)))) (q (q (q (w 0x291c25c84d111c2 0x219c0c386a3108a 0x26bc44488f1053a 0x22845ba88f11342) (w 0x21da23dc31d11ce 0x1eec213854d13c2 0x40408581290dd2 0x23b423d85291262)) (q (w 0xeac22383bd063a 0x291c25c84cf09a2 0x295442189f3108a 0x315218ec6a3109a) (w 0x1f0223dc9d7044a 0x11042c384650a52 0x21de25c858909c2 0x385a18ec0e30639))) (q (q (w 0x71c5fa810f0c02 0x7c4211876a9143 0x37841ef810f0f6a 0x111c1de805f1142) (w 0x133c2688dd71a1a 0x291c427872d0f1e 0x34ac560884513d2 0x279425c8d0f08d6)) (q (w 0x1a8c42189f3021a 0xc764c8831c821f 0x251c453836d1881 0xc7434888a1925a) (w 0xc765e0810701f6 0x7e40fe825d03ad 0xb3408089309343 0x396c18e82cf1a1a)))))) (q (q (q (q (q (w 0x26c72b88431582 0x211452389e90b46 0x7f24ebc4b90d46 0x157416649e180e2) (w 0x395c04d89d701b2 0xb3c25c85a31cb6 0x2b0442289e9148e 0xb3618e86a31086)) (q (w 0x4ca4ebc1291b99 0x4a43798b2980d6 0x139400283de96eb 0x1dac0948b750f6a) (w 0x27542b18b97884e 0x343422383bd0d22 0x1cb425c84cf09a2 0x27cc4228a47109e))) (q (q (w 0x7e25f3c6a31086 0x42c03584e500ae 0xb340718be6991b 0x291c60042cd863a) (w 0xb34071810e863b 0x12e43518845063a 0xc7634888f4859b 0x4043c142cd859a)) (q (w 0x42c377847a97cf 0xc045f5447b8202 0x1e0a5f5c92d114e 0x32560808c018756) (w 0x1cb448682cd18f2 0x133c2688447109e 0x1a8c4228a470972 0x336632a89cc859b)))) (q (q (q (w 0xb3607182cd1261 0x1e0a67dc3510d7d 0x34ae09b8d0f8052 0x2bda697c1010216) (w 0x1394099846b0052 0x36c601481369a97 0x352a166c2cd0639 0x134422389e51a1a)) (q (w 0x1b1218ec4b9099e 0x2cbc33d82fb068e 0x245421381a508da 0x13841d6893f11f2) (w 0x2d742134dcd8972 0x2b0442289e91bc2 0x25fa5aec3ad1086 0x369a4bfc22518aa))) (q (q (w 0x10844bf4dcf834a 0x14b46e6813716ba 0x43407d8a150dfa 0x42c37784cf088e) (w 0x27cc27083ad16ea 0x1cb45e081011086 0x291c25c84d1109e 0x1cb469586a3108a)) (q (w 0x2f040858101109e 0x210c4f984e1075a 0x12e426784d1088e 0x31e43518845148e) (w 0x25fe351884f0e5a 0x39c485847b11f1 0x1d74189897f01d2 0xeb45e08a15109e))))) (q (q (q (q (w 0x210c4f984b909c2 0x11ee34d82cd0d46 0x1b0c35e8c4b1875 0x103c2ef890f0cb2) (w 0x19c0388869095a 0x3674484846d026e 0x23fc2968af1084e 0x213c396890b120a)) (q (w 0x4344258835142a 0x1eec1bb83d7020e 0x42c37387930252 0x13841d68bc10202) (w 0x111c1db884313e6 0x291c25c84d1099e 0x21524bfc6a3108a 0x1d9c296828515e2))) (q (q (w 0x17fc12782c50c22 0x37cc0d28b2f05be 0x213c37e875d12fe 0x4a4412884b106a) (w 0x13841d681010dde 0x2f04085884313e6 0x12e426784d1088e 0x34ac3518845148e)) (q (w 0xeb4080884f0e5a 0x42c42189f309c2 0x133c26884471782 0x1a8c4228a470972) (w 0x25fe135836490ab 0x11ec63c80e310a9 0xb34351884f0e5a 0x158c4b18b9688f7)))) (q (q (q (w 0x27cc427872d1216 0x111c1d58d0d1086 0x291c25c84d1099e 0x43e08786a3108a) (w 0x17fc1638b751cb9 0x1cb46f981a5165e 0xeac686884f0dfa 0x12e426784d1088e)) (q (w 0x43c3518845148e 0x242c64a8d4a821f 0x21561d5890d13e6 0x213c396890d17cd) (w 0x133c26884470756 0x258e4228a470972 0x181430182c71071 0x258c099831d1a1e))) (q (q (w 0x210c4f9810f10aa 0x3434427872d121a 0x133c26884470756 0x1a8c4228a470972) (w 0x31e407182cd08f6 0x43e351884f0e5a 0x39c374890b10ed 0xeb4080810b1282)) (q (w 0x213452a84b909c2 0x2f04351884313e6 0x211452384b9160a 0xb3408785550d46) (w 0xcc40d482de821f 0x1b0c28a844e88f7 0x113e377823f0d82 0x3a41de847b0252))))))) (q (q (q (q (q (q (w 0x21560858101088e 0x3a443bc52d099d 0x291c25c810f11ae 0x250616686a3108a) (w 0x19524b1c5df1905 0x19c4b188f11ba6 0x23ac6ce846d026e 0x131c4a08af1084e)) (q (w 0x213c37e872d09ba 0x23b44258835142a 0xf5c2678447076e 0x42c42189f309c2) (w 0xef409487bb11c2 0x12e446b80e909a2 0x2f043518845148e 0x43c46e869b059a))) (q (q (w 0x258e34688f49283 0x2506087894111d2 0x109c5aec1291261 0x343426784470ac6) (w 0x12e407484d1077a 0x2dd63518845148e 0xb3446b88ed11ba 0x20025cbc941021e)) (q (w 0x23745f3c1290052 0x34345cb831d1cba 0x27cc427872d1282 0x111c47688dd1086) (w 0x235c07484cf09a2 0x211452384b9021e 0x102a166c2cd0d46 0x20e24a0c5df0956)))) (q (q (q (w 0x14546ff83df0b76 0x19d21efca15083e 0x113a28ac6150bd2 0x360c3b1444f8de6) (w 0x2e5e0e183648b77 0x2f762fe8bdd1551 0x90261dc1e30ba5 0xbf41b3836b0336)) (q (w 0x1dca64ac02b05f6 0x180c41c4025804a 0x11b432a47738c0a 0xa0c3b14d4b88ca) (w 0x67c19882de9b07 0x31163588c449b9b 0x210416f824f0c21 0xd640604dd1834a))) (q (q (w 0xb0c0cf89fe8183 0xc5c3604df7834a 0x11942c44e298d62 0xa4414287629c6f) (w 0xa3e1478d829c77 0x133c26884470f05 0x1b3436789389b07 0x208637488209c7b)) (q (w 0x2fbc21384490cb5 0x390616888389c7f 0x39260cf833705bd 0x39664da86911209) (w 0x396e48286cd121d 0x397e1e087b10e8d 0x902730c68d120d 0xac1b742418056))))) (q (q (q (q (w 0x2c260158b0886df 0x2eda592c02b1649 0xac5c54bb78056 0x2fa60158be89717) (w 0x256a009c02b0025 0xac154495b8056 0x6601580188553 0xc6a00ec02b0039)) (q (w 0xac656431b8056 0x33b60158cec995b 0x2592629c02b18a5 0xac15249658056) (w 0xae0158d96854b 0x2c926cbc43f0b15 0x4c41d4b258db2 0x39961a687669cc7))) (q (q (w 0x399e009801d104d 0x4c734c01d100d 0xae25084950056 0x4c00e80191059) (w 0x43e0f6810e9cd7 0x802736c5e70815 0x4ec0644e6f8576 0x7400c8e628277)) (q (w 0x39c619d82a49cc7 0x39ce009801d0fa5 0xe9c1d083670549 0x2fa4152895e9ceb) (w 0x364a4afce750676 0x1342724e7798de 0x39ee18182cc9cf3 0x39a600980191cd1)))) (q (q (q (w 0x39f619583310ecd 0x272a73fc0e91209 0x243a740c1bf17c2 0x3a44834e8381d2) (w 0x3a1e2f98d049d0b 0x3a2600d80111121 0x86a38fc71f042d 0xbf2745c2bd0be6)) (q (w 0x6ba5c0c19b1702 0x41c6924e8d852a 0x251c41e88069d1f 0x2232748c8f5114e) (w 0xdc41204e938312 0x168c6c94e9586e6 0x80673882009d2f 0x39c673d830b1229))) (q (q (w 0x39c447b830511f1 0x162403387449ce3 0x2bc449e4745826e 0x12e452585e7077a) (w 0x4345e04a4b9266 0x3a662f984109cf7 0x3a6e25585f30ce5 0x4ea74ec0331b05)) (q (w 0x2fa41cf413b858e 0x39ce00c8e729d3f 0x318e019833118c5 0x385a750c3670481) (w 0xa2453a4ea3877a 0x11942134ea5869a 0x162460b84410252 0x2f041d6855501ce)))))) (q (q (q (q (q (w 0x2b944268a550aaa 0x12e434e884313e6 0x36d60ce8db49d4f 0x21145238ea7168d) (w 0xbe2753c4b90d3a 0x3a4c48f4ea983be 0x3aae3488a289d27 0x24b464a81171d21)) (q (w 0x6c40db8691114e 0x36844964ead85c2 0x3686756833f17ee 0x3ab6427872d1401) (w 0x36860878e2f1b41 0x390c3178ae317ad 0x4a409784e500d2 0x134407b83bd084e))) (q (q (w 0x291c4f98ac1106a 0x210c42588850e5a 0x9fc15c884f108a 0x276c1b68c3f0d3a) (w 0x2c944b788a71382 0x15742b384b90d22 0x235207bc6950ac6 0x32c7484ae38d22)) (q (w 0xa940ec8beb007e 0x1a4407b833917ee 0x43c72c84c915c6 0x159c0718da11d56) (w 0x38c71782cd1d4e 0x80473a40f79932 0x38c71788f70403 0x244c44586d10312)))) (q (q (q (w 0x3dc456890511f2 0x3de2b38ea7059a 0xb3407b89911ce1 0x2f0407d88a081ef) (w 0x3dc42980f70d22 0x80219cc0f71cf6 0x222a100c6d10312 0x23dc4898201179a)) (q (w 0x241447c8e7b1ce2 0x3a9c07b8339115a 0xdac75040f7859a 0x36407386f28673) (w 0x109c6d88b5c8993 0x106474b4853888e 0x13441d588529143 0x1cb425c80e3157e))) (q (q (w 0x1a744228a47109e 0x1afa429c5630aba 0x59464449918c6e 0x1b9c2278703066a) (w 0xeb450a884f0f4e 0x27cc25c84e100aa 0xa464441659086 0x38c55f844702ca)) (q (w 0x3dc34e88531782 0x2f040808d85021e 0x2e8c0c840f790a6 0x15d473141659b36) (w 0x34d407b444f8ade 0x1b3424d859c8e07 0x1b643668946957f 0xdf6552837c964b))))) (q (q (q (q (w 0xc725aec6370cad 0x132c07b8b7517ce 0x158c2ae8447084e 0x291c427872d0756) (w 0x1a8c42189f3108a 0x4046954b758e06 0x111c26583ab10aa 0x1cb407b885580aa)) (q (w 0x138450a884f0dfa 0x12e434e884313e6 0x37825e6c8531782 0x24ec1de8dd31a96) (w 0x3dc080893d1b36 0x285442786fd0756 0x1541eb884b106a 0x1a7442189f309c2))) (q (q (w 0x249a5f3cbc10972 0x131c4a189331496 0xeac1db869b09ba 0x292e25c84e107ae) (w 0x229c5148b251cdd 0x3a225f5c57f13b6 0x2fde00b819b1bd2 0x224c45185f3124d)) (q (w 0x41c5f58bf70402 0x13742638a4b060a 0xf5c07d83b70d36 0x249e25c84e100aa) (w 0x2e2421382631879 0x41c55483d90bfa 0x111c26583ab17ce 0x28545608bc10e06)))) (q (q (q (w 0x1a7442189f309c2 0xd92525c8530972 0x1ac438b8793020e 0x1af43618c4b0492) (w 0x11942368d4b0cb2 0x292c1828bdd1c86 0x1545e6852d124e 0x2b0450a883509c2)) (q (w 0x212c07d872d13e6 0x1a745e0884f1086 0xeac429810f0972 0x15638184470996) (w 0x119671081bd0429 0x279425c885509c1 0xaec367839e90ab 0x2adc5ee8be91362))) (q (q (w 0x2264568836d1356 0x26d449c8107060a 0x215429880fb1182 0x1c0c427872d0dfa) (w 0x2b0450a89f313ca 0x15407b869d1086 0x98c2c0405590a6 0x15d403a8e668b03)) (q (w 0x35546e58c830ade 0x62436882bb0be6 0x1ae4194886e90ab 0x352c35e860b0cf6) (w 0x20d44218a1508da 0x17f2493c6a31096 0x390c2138aa90b02 0x2154494852d124e)))))))) (q (q (q (q (q (q (q (w 0x2f3448a86d11232 0x43c34d84dd098e 0x132c1d583b70a4e 0x2b044968703088e) (w 0x41c446810b142a 0x27cc27083d71782 0x3dc02a86a31086 0x24622c0c8530972)) (q (w 0x160448f850b0e8a 0x27cc52a84e107ae 0x213c421884d0e5a 0xedc26580550d46) (w 0x12e426e84c70e06 0x3dc72288530d36 0x92c0d74055859a 0x39ea265c2d9059b))) (q (q (w 0x12e4581805516ea 0x3dc34e8845148e 0xcc2d5878280ab 0x3de26882db088e) (w 0x1522c0ccad0745 0x1c0e02a890b1936 0x6fc0ef85c31385 0x24c23a2c6030c02)) (q (w 0x180435f834719fe 0x210c5608745142a 0x1efc161892501d2 0x43c47686030972) (w 0x1814381869d108a 0x2e8c2e7405580aa 0x1c0e2848a44821f 0x1032429c27b1745)))) (q (q (q (w 0x292242ac4a1078e 0x249e25c8d2d0a62 0x14d41dc808914b9 0x292e02a8a249493) (w 0x1545258a891221 0x2c0e2988a309497 0x2f5a5bac07d1d15 0x12a442c4bc1971e)) (q (w 0x2cec5004bcd893a 0x1682500c4b909a2 0x15d455f4b3b8962 0x2f9e22a859c957f) (w 0xc725f5c0e316a1 0x1e34523872b0dee 0x18bc5d646f78f0e 0xfe0f5803e975b))) (q (q (w 0x1ac41648ce90f99 0x18cc0e685c297ef 0x30fe33b8dfa987b 0xe02625c2670d7d) (w 0x12c7054c838512 0x1fa61ed87e89913 0x2d4264cc51f0a8d 0x150c7314c9b8a62)) (q (w 0x1347214ce98a76 0x4cc4f284e50ac6 0x34ae25c87250fca 0x6ac020835306f9) (w 0x1f8437e82df08f6 0x1344593879f10b6 0x34b602a89dc86fb 0x397269ac28916b9))))) (q (q (q (q (w 0x12e469589e515e6 0x173c1f186489a57 0x36160ef8a4d198a 0x2c9c1be87e514d9) (w 0xfc2536c0e90972 0xedc208841508e6 0x1ec6c289cb14da 0x137408b811d100e)) (q (w 0x3892239c96f130a 0x29b626e88a71026 0xd1c0df8bc11405 0x1aae31786ab05fa) (w 0x272c35580fb08e5 0x26142fa85091b0a 0x3a453686d313b6 0x4a450c44739496))) (q (q (w 0xf64208842700ce 0x36144e58c2f07ae 0x26141de85f50a12 0x1f7c268809b076e) (w 0x1e04560880f0e56 0x1abc16c87790efe 0x12e4239867b0cee 0x292c0748a6d12de)) (q (w 0x11ce69686d313b6 0x134455a8e410fad 0x292c19984728d57 0xd4408689fc88e7) (w 0x11cc5e0c92d14db 0xc245e044739496 0x27046968a4b08e6 0x1cac3ef831c88e7)))) (q (q (q (w 0x36163bc878113e6 0x9c59387250265 0x27ba6d0ce170066 0xd4c7064dd3955a) (w 0x11cc3438d2c9bd3 0x385e5d083b488e7 0x292c493c0ef124d 0x391649389b49c83)) (q (w 0x201a239ca4b08e6 0x134208ec117023a 0x289c4ee45ab8b56 0x162a239c47300aa) (w 0x249c2394e59891e 0xdcc17f44739496 0x5960ef81651cbb 0x19d2733c4a70b41))) (q (q (w 0x12e45a84e6f8946 0x342a738c10701d2 0x36246824d0b8a12 0x39ee38189849ceb) (w 0x34b42398bc10612 0x1ab25e0c9471496 0xccc6984e898bca 0xd3e1a789fc9d17)) (q (w 0x2f04748ce411369 0x6640cd82149783 0xc342398e7a9d2f 0x391469684739782) (w 0x73c0b54bc19496 0x39ee49389b29c8b 0xb6c6c1803309a1 0x2ea750caad148e)))))) (q (q (q (q (q (w 0xee47514ea78142 0x1b442aa89b29d47 0x1c940984eab928a 0xdf2757c0e91ba6) (w 0xdf633f867b0d56 0x34d2355c2c71d46 0x1ba421387630c1a 0xcac37e86830de6)) (q (w 0x134469887e10662 0x20cc0808d319d46 0x12e43558dd31d5e 0x4ca751ca4b01d2) (w 0x42c39287e51cf2 0xccc11f8c729cf3 0x11ec26883b90eea 0x42c73c8aad148e))) (q (q (w 0x3a44b584b91d46 0x1b344ec8a4b1d56 0x2f044d9855d0ac6 0x14d46d04ea380aa) (w 0x27bc5f582df058e 0x3614074896b0666 0x3aac074896b0972 0x2f042ae85631496)) (q (w 0x3a2a6d0c0551d46 0x318c5974e8b81d2 0x360a631c0e905b2 0x318c3c087df1b62) (w 0x12e475087251d16 0x3aac074896b03da 0x4047518bc11496 0x369a6d8c0551b42)))) (q (q (q (w 0x291c2688d830066 0x170440d88150dfa 0x19fc0b289c90c5e 0x40426f892b1b62) (w 0x12e46d080fb021a 0x292c75580e912d6 0x159c45286cd13b2 0x3a8c4df8bc11366)) (q (w 0x3a345ab4da180aa 0x109c199874905be 0x291c26884cf088e 0x40858e791b0a) (w 0x158c2ae8ea31b42 0x12e44d986cd13b2 0x3aac074896b03da 0x368652580551782))) (q (q (w 0x134426783bd13ad 0x15546d049d78972 0x369e0748a069b43 0x20cc6984db19496) (w 0xe0a355c6ab1ba6 0x2ab411f879f052a 0x1bbc19989ef14ae 0x3a425c84d1077a)) (q (w 0x1962419c10b0202 0xb6411d8e0f06f2 0x1bf44f98a15106a 0x20cc3f087d70fba) (w 0x40408586ab0c6a 0x12e452580e91b62 0x754144826c9067 0x2bc43b3823f08de))))) (q (q (q (q (w 0x1f9c3a5847b09c2 0x217437386ef0dfa 0xdf435e83bd10c2 0x18d4419867b058a) (w 0x7b425c86ab082e 0x4040868a4b01d2 0x1f0a0eacdb10216 0x133c23d80f7047e)) (q (w 0x3de26883bd0dde 0x1de44f983df09c1 0xef409487bb01ee 0x3a425c84d1099e) (w 0x3de357810b0202 0x11ec34189c50d81 0x1f843eb86fd142a 0x42c08080e901ee))) (q (q (w 0x18dc53940f78d5e 0x9b63b3823f0512 0x11ec0d4860f12ad 0xdf41de86ef04da) (w 0x75407b867f058a 0x12e46d881010216 0x17f207bca4b01d2 0x366c4e48aa91bd2)) (q (w 0x2b0450a84e107ae 0xcc419587d713e6 0x12e463182d909a2 0x26fc52580e903da) (w 0x251436689d901ee 0x36845e089b30da2 0x24ac085810112d6 0x2bda0eac055021a)))) (q (q (q (w 0x2722136c4471002 0x366c687826d07b2 0x134426783d7088e 0x27cc39587df09c2) (w 0x25ac25c87790f02 0x9b21bec9bf01d2 0x13442678d830052 0x218442d872d148e)) (q (w 0x27245748b8907b2 0xdf40ea867b02ca 0x434080810b1256 0x229425c8da701f6) (w 0x26fc52580e91c4a 0x251436689d901ee 0x36845e089b30da2 0x24aa0b2c05512d6))) (q (q (w 0x29c431689c90322 0x6463578dff1712 0x1f9c2688d2f0639 0x216c42e872d148e) (w 0x59420d819110c2 0x25144ec80f7137e 0x12e44d986d10d9a 0x3a402a896b1782)) (q (w 0x29ca0b2cda11496 0x2c1c0b24191850e 0x59652584b91b42 0x75629d854310b1) (w 0x2aa2136c3491cc9 0x159c712431d86aa 0xdea1bec8a50693 0x381c11f8769050e))))))) (q (q (q (q (q (q (w 0x1cac55687a508f6 0xa1e19980e90e4a 0x4dc1efc06d0251 0x109c3ba82870262) (w 0xccc07484b91492 0x5ea237c55d0ac6 0x1f84050873919fa 0x2fac267885901f6)) (q (w 0x2c4293853b0a86 0x152c2378883030e 0x25ac25c84dd098e 0xbfa0bdc33301d2) (w 0x192c74a846f83be 0xd0c2f98e1515a6 0x186c2d086b90a1a 0x2afc2b78859094e))) (q (q (w 0x3a521a1c8d11aaa 0x4e42f9817d15a6 0x1ce42cf815d0a1a 0x21643f085750936) (w 0x149c29d8543099e 0x12e426e84c70686 0x1b4400417d91a2 0x109c3ba8129050e)) (q (w 0x12e407483331492 0x7640a38240850f 0xd0e74a82ff0a4a 0x372c153846f0c95) (w 0xd0a237c5f31c2a 0x3a5423788590ade 0x234425585f315a6 0x2a411f837a8687)))) (q (q (q (w 0x1ce409b847b02c2 0x1bbc3d3872d0dfa 0x3a426780870fc2 0x118c14340878666) (w 0x21c293852d0686 0x5f40c388831306 0x3ec080810b13b2 0x12e40bd8a0701ee)) (q (w 0x5944b58bc1059e 0xccc4d9837701d2 0x1541be80551496 0x24ac7208a4b01d2) (w 0x1ebc1e0408780aa 0x2c9c74e82de81ef 0x1e7c0becaad148e 0x1a344df42878706))) (q (q (w 0x1540438bc10687 0xdf601382de810f 0x21e5258a6d010d 0x1ae44ec83951d0d) (w 0x19fc2d8860b0c1e 0x54c3b381a905ba 0x5bc0b4835b06c6 0x1bbc4c184270132)) (q (w 0x4bc034806d0de6 0x1cfc37e813b13d2 0x14b43f687e50e5a 0x12e451889e50a6a) (w 0x220c52580e912d6 0x41c0b2895f12ca 0xc1410088a50ace 0x2f04043894511a2))))) (q (q (q (q (w 0x1b43c1409980aa 0x291c09784d100d2 0x1fb43f2872d0276 0x12e451889e50a6a) (w 0x292c04c810701d2 0x159c4b2888312d6 0x23441828201114a 0x1545e08087128a)) (q (w 0x229408385671b3e 0x23445e083050402 0x21c4a28a4b01d2 0xcdc4f8409980aa) (w 0x11ac5568d910277 0x27f45a88725088e 0x143c6c58a011696 0x1434250849510b2))) (q (q (w 0x1374263859b0b3a 0x434074896b0972 0x54e4d981890a96 0x12e40a9852716a1) (w 0x1d9a0a9c10d01d2 0xd5c1ae8aad0276 0x14d44fe87250abe 0x54c4528e711a4a)) (q (w 0x24ac708810d12d6 0x3a40b289b30132 0x15404389451496 0x191432183f08133) (w 0x19cc30a8be91b12 0xaec2f98675073e 0x120424789d91306 0x14c452387fb0b0a)))) (q (q (q (w 0xdb40c28883160a 0x12e426e84c7107a 0x1554468830512be 0x187419c839e8277) (w 0x2c0a0a9c3050576 0x4ec4528169820e 0x15fc28580e90aaa 0x326a09dc4c709ba)) (q (w 0x26409d892b021a 0x5940748087128a 0x2f0452580550972 0x4ee33d8a028133) (w 0x5965e086850131 0x2ea20b7c68d1351 0x4c216ecd450fb2 0x20545154357820e))) (q (q (w 0x11be1b783a086bb 0xef4285cac10985 0xc416d8cf30ef2 0x143616181a50b46) (w 0x133a2afc1a31bed 0x1aae0d2861594be 0x285427180fb17b9 0x142a3c1c9f31582)) (q (w 0x16c4408880b0eba 0x142e16185a3034a 0x7f4162874d051d 0x2ab43ad8b2f1342) (w 0x4dc08587250e52 0xa3e0748071140e 0x1d3655689e91ba1 0x2c823d7c67f1569)))))) (q (q (q (q (q (w 0x1e1c37b8aad034a 0x3a40868e2b0def 0x1f665c289e48f87 0x21023f3c1070ace) (w 0x1f843ee86fd101e 0xbe43f18e4e9067 0x5a62ab81688fc7 0x1f842abc6fd0869)) (q (w 0x1bdc175483d8216 0x210237bc10d0586 0x1ae437e89e90c16 0x138c29387ed0fca) (w 0x10d24d0c4b91462 0x3a43ec8d8500d6 0x271637e82de8fb3 0x26844f283290fda))) (q (q (w 0xb145bd4a01834a 0x2b0441c860f17ae 0x28c62d187d71066 0x2f5c36282c5172d) (w 0x168c5608a151072 0xb7c55d88409493 0x29243bc880b1497 0xef451884cf0a4e)) (q (w 0x18bc0d285a3156a 0x2cbc5a28af09463 0xee4518867b0d5e 0x2ad41de86ef0f2e) (w 0x3a425c81a50b46 0x1bde07486f69463 0x2222237c18908dd 0x19043394a498312)))) (q (q (q (w 0x18dc31a8c3e94bf 0x29b662286c30d82 0x86a55dcbe90745 0x130a55ccab9054a) (w 0x27a43ad88191cae 0x6942d187870f16 0x28542fe4abf8586 0x26447945fd9582)) (q (w 0x2c0e0388b4895a7 0x2d1613f82bf1106 0x229468281691365 0x234419c836d0c3a) (w 0x1554147888282d3 0xd244528a33030a 0x6945a281690746 0x27442ef868d137e))) (q (q (w 0xc4417180e91392 0x5a634281ed059e 0x27a42678c191081 0x20ca147caad148e) (w 0x149c72184cf0c1a 0x13942ce85630aba 0xbfc07d81771342 0x12b4193880d037e)) (q (w 0x26cc581888317fe 0xe5c1a488a5124e 0x25ac4e8827f0712 0x27640f683111306) (w 0x39e43f28757034a 0x12e416780e9051e 0x41c2b389a082ef 0x249c519484181d2))))) (q (q (q (q (w 0x2104452836d0746 0x7b4167831102ee 0x5a6342898302d2 0xd0a087c10f0ba5) (w 0x36ea0b4c68502d2 0x2c1444187e10e5a 0xd244528a33030a 0x1f9a0bbc0e90972)) (q (w 0xdb444188a500e2 0xd1c3e1892b12b6 0x25ac4e881770742 0x5a43e1c0e911a2) (w 0x274404c41698d0a 0x1f9e47986850133 0x2ea0b4c68502d2 0x12b429d85431996))) (q (q (w 0x19c03888830162 0x5a60b48a9a9083 0x2e6a4adc33905f1 0x13942a587ed1082) (w 0x12e426e84c70fb2 0x26cc67f896b13a2 0x17642e983d7124e 0x229412d89110b4e)) (q (w 0x249e0f080e30692 0x4cc4d9854b1081 0x27cc3958c9b09c6 0xbfc3bc878101f6) (w 0x249c4df81a505be 0x131c1c8831103c2 0x27244c184b909ba 0x7b44888be90652)))) (q (q (q (w 0x38c1a488a506de 0x249e4688341067e 0x2ab44f88cc51255 0x2ffc03881370e4a) (w 0x22941b78927074a 0xca44e481770692 0x23445f4833b0682 0x5a419f891101c6)) (q (w 0x26447941698d0a 0x244204cc68502d2 0x26cc75584b9160e 0x1a440b4c6850da2) (w 0x6944df40998132 0x24440748b450d1a 0x3a44d08342924f 0x28c41a149a19222))) (q (q (w 0xdb41d1892713b2 0x42c0808107114a 0x5dc4b589d11342 0x24443e1831105c6) (w 0x220a4d0c68503da 0x19c03883d716ce 0x1f941db813309ca 0x6941478ab50e4a)) (q (w 0x12e42fc89bf0b46 0x244407481ed0b72 0xa3c1ae4a318d1a 0x18bc51884df0686) (w 0xdb41d1892713b2 0x15542b389b3114a 0x5dc3e183111342 0x244407481ed0972))))))))) (q (q (q (q (q (q (q (q (w 0x71c37b435d8d0a 0xd76348835c8def 0x2b4a100c3050401 0xd7634289d106ba) (w 0x16f633b85bd15d1 0x260c04c816906b9 0x2c120b4c6910d0a 0xd7625c8c9b107a)) (q (w 0x2bc23e1ca010fb1 0x1e044f987df10ee 0xb7c1de83b90ef2 0x12e42d181a5156a) (w 0x145625585148fb3 0x1e043ef8c791b05 0x1f640be8725086a 0x12e43e1810b0202))) (q (q (w 0x24444688be904b6 0x38c4e8896b0652 0x1adc6aa417d867e 0x355a35bc4dd098e) (w 0x34ac6fd82c70d62 0x1dfc55689f3101e 0xb7c1de83b90ef2 0x12e42d181a5156a)) (q (w 0x10d40e487e88f87 0x18bc25c87c31b0a 0x1e044208da28f87 0x42c5ef84350722) (w 0x1adc4ec87c301f6 0x5f42a585630aba 0x131c0bb8349114a 0x26cc37b892b09ba)))) (q (q (q (w 0x23445f4825b06ba 0xca419f80e31222 0x2640b489d112d6 0x1a143f386851306) (w 0x3aac58389b28133 0xcfc48880990da2 0x26634284b902d2 0x5a66a282c71b05)) (q (w 0x7400980190fe5 0x2c8416689f082ef 0x26602a809882fb 0xb3618281d908c9) (w 0x10d21aec77b05bd 0x125c52f439184b6 0x26402a89448abb 0x177c4c140998d0a))) (q (q (w 0x38dc4eb46b78bba 0x295457281931a8a 0x1e044f98a150fbe 0x3a416f8a070ef2) (w 0x1bde2aa84b9034a 0x26cc4e7817b09c1 0x134445283b70dee 0x27cc39587df06ae)) (q (w 0x3a416f87790f02 0x274435b84b9098e 0x2e1a0bdc1a50132 0x19046a046b7855a) (w 0x264199817a8def 0x5ee34289831536 0x5ec3bdc6cd1cf5 0x5ee3428a9b137e))))) (q (q (q (q (w 0x203c57988251ba1 0x1f843ee82c70dfa 0xee41de84cf0c2a 0x12e40d285a3156a) (w 0x2afc723461581d2 0x215c56347c386a2 0x2dec62a8d508fb3 0x2cbc19582c70dde)) (q (w 0x204437e82df1b9a 0x149c35c860b1a12 0x168c55a83bd0c2a 0x1d5c0d287e5191a) (w 0x193425c8099051e 0xa3e077896b13a2 0x33e2294c529189d 0x31ac12181f71d2a))) (q (q (w 0x3ec09488250e76 0xc4c4528131034a 0x25ac32683770692 0xee41de809911a2) (w 0x34242d184b9156a 0x203c3958911034a 0xb7c3bf87810eb6 0x1dec1478329034a)) (q (w 0x24444df817b1392 0x1a1448880ef0d0a 0xa3c3e1892a851f 0x1a1448889bf1392) (w 0x5ee346809902f6 0x5ee0bd868511e5 0xbea147c9eb1a11 0x1e1457e43499d2a)))) (q (q (q (w 0x18561a681c11656 0xe0c1d58b270f3d 0x1c946dd4287850e 0x42c08082868e77) (w 0x300a143c4b916ae 0xccc04c477b8906 0x1f0e2218c028f0b 0x113a3eec06b0269)) (q (w 0x339c674859b175e 0x1f9e70281d6889f 0x39f23f4c1e11cb9 0x2cd4479483d8512) (w 0x264488817b13b2 0x1e1448848418d0a 0xa6414347858d0a 0x2444479809913b2))) (q (q (w 0x1e14342884102f6 0xa1e3ec8a5682f7 0x1a1448880ef02f5 0x1e1627f8dfc82f7) (w 0x372a004c4470011 0x1b4c68547d98d9a 0x145636685149083 0x25c237bc5df0ded)) (q (w 0x9240ab4857875e 0xeb61d68de082af 0x2c4243bc30512bd 0xeac57b49278ab6) (w 0x25c62ff8aee92bf 0xd3a0a9c6cf02a5 0x1454076434f820a 0x14560e68dd481db)))))) (q (q (q (q (q (w 0x2fda4d0c0e1135d 0x69426149cf86b2 0x8ee233823a8987 0x37ea1d5c3ab1c7d) (w 0x2fec1d549d78846 0x125c32286728757 0x19c1db8d7c93d7 0x264043817a9403)) (q (w 0x21e348868513a2 0x4a04cc24f0cad 0x1c8a0bdc4a1092a 0x68c16d46ff8dfe) (w 0xa1e143837e940f 0x4a518c2c90ec5 0x15bc2cd4a5f8c4a 0x12546b64ab58a76))) (q (q (w 0x21e02a8086957f 0x2b92569c43f1801 0x2a42574c9f31772 0x27a45254aef810e) (w 0x4c2525c1a5155a 0x24bc16d4a099412 0x2822497c2c70202 0x4c2504c4c10202)) (q (w 0x6ac02049ed93da 0x1382578c47b05be 0x1ee43ba8d9d0a26 0x2bde5568dee95e7) (w 0x75a583c68911c5 0x190c33941d78096 0x2cae18d82bf17d2 0x89462a823f14e9)))) (q (q (q (w 0x25344c786ef0aaa 0x7d416f4b35810e 0x1a8442786fd1092 0x4043478b3483eb) (w 0x4dc0988dcd00de 0x1cb437e8a15121a 0x2d16350884f1086 0x3ec2578a5b0691)) (q (w 0x22b46dd813110d2 0x2d1448780af0bbe 0x2d1447f8bbd1116 0xe045da8130815f) (w 0x1a9442787a70e5a 0x39f2057c0af0532 0x22ce1958c551166 0x1bc0fa81010dde))) (q (q (w 0x1cb448681370262 0x23dc49286a1109e 0x238a057c0af1a66 0xc4c0578b458d1e) (w 0x2bbc34d808706ee 0x1bee37d884c815f 0x1a82595c5df1655 0x1a3449d46fb8df6)) (q (w 0x23e435288451496 0x19d46e88a209697 0x21cc37182bf103a 0x288634785df129a) (w 0x28845abc68f1325 0x1a3c44a4a21810e 0x2dee347897296cf 0x243c4458b2b10d1))))) (q (q (q (q (w 0x12045bd8a21115a 0x4042aa84410b12 0x243409b813100de 0x1bf44f48a551b76) (w 0x213c422884d0e5a 0x2fba510c0870d42 0x2b941d784bf0de6 0x64c2c48483075a)) (q (w 0x1bc08083af8aaa 0x295448681370262 0x213439689f3142a 0x2884352884f1086) (w 0x1bec2938b4b0b72 0x2d1457789af015e 0xe445f440af810e 0x373459a43918652))) (q (q (w 0x285437e8901126a 0x4dc037890d1086 0x213c39681310202 0xbf225fc0870d42) (w 0x1a3c25f46fb8336 0x2a841bf44bf95de 0x4c407d83331443 0x1a8442787a70e5a)) (q (w 0xc4c25f88d711b6 0x162225fcaef0d36 0x155421388d391a6 0x273429585330de6) (w 0x4043f583af12ce 0x243409b813100de 0x1cb44f98a1514aa 0x1a844278843109a)))) (q (q (q (w 0x1af23f5c6cf0b72 0x38a433d8ac712fe 0x9c3cb82df05b6 0x12424183af15e6) (w 0x4c42c384410b12 0x27cc50a8a55026e 0x210c426872d0dfa 0x23c450486a1109e)) (q (w 0x237447688d716de 0x12fc1bb86cf0fd6 0x26bc05785b909ba 0xccc0fa44bf95de) (w 0x1fae47b88d90f2f 0x4043f583af1939 0x243409b813100de 0x1cb44f98a1514aa))) (q (q (w 0x1a844278843109a 0x2bbc2dc84bf11b2 0x11b41d640af815e 0x1bbc45981f4875b) (w 0xebe4a6898f126a 0x12fe2a087971271 0x21c037868f075d 0x1cb409b810b0202)) (q (w 0x2bc2459c6a1109e 0x23c44748d350666 0x340c305861d0c46 0x2882486c8ed11ba) (w 0x239c1a4890d0652 0x22cc47188db1112 0x1bec0858107010e 0x1bf43d3831301f6))))))) (q (q (q (q (q (q (w 0x1a844258835109e 0x31541c048b38d36 0x7d4377832b047e 0x38f44d689551b9a) (w 0x213c37e87a70d9a 0x234230490d8d42 0x15bc619860b0786 0x24ec2cc8abf15ee)) (q (w 0x141434984ad030e 0x223c499886d0692 0x1bec48686e10f2e 0x12fc35088450626) (w 0x1bc34d8087075e 0x40408380fb00e2 0x213c39681370216 0xe02046c8b30d42))) (q (q (w 0xebe11f837f107a 0x20fc34985b311d1 0xebc3778029004e 0xd24366824311e2) (w 0x238c46d888911ce 0x22cc04688dd11da 0x1cb437e89e9026e 0x1a8442788450f4e)) (q (w 0x40408380af010e 0xc4c07d86fb0216 0x396a046caef0d36 0x8fc22783810532) (w 0x1bc43486ef030e 0x1cb4282813700e2 0x213c47f82430f4e 0x241444586a10692)))) (q (q (q (w 0x235c48588fb11f2 0x42c37d808d1202 0x21c07d81070202 0x2bbc34d8313015e) (w 0x2343f58914811b 0x213c39681370262 0xd22046caef0d42 0x2840c043498df6)) (q (w 0x150c6c7444f8aea 0x1a344c544bf8a76 0xdb422784bf1496 0x41c43988950316) (w 0x4dc098807101f6 0x2624368808711c6 0x213c39688451202 0x23434780870d42))) (q (q (w 0x26a2046caef015e 0x1c443140af8d26 0x246a37dc1071112 0x21c04687978d1e) (w 0x388412981bc811b 0xca445d47eb842a 0xa1e1aa8286907b 0x20fe15d81530ce9)) (q (w 0xdfa459c52719bd 0x1cb4486c1311af2 0x1a84199884f0f4e 0x2436199890c92ff) (w 0x17424d7c295047d 0x1af41a3862d169a 0x1554574867913ce 0x2932504ca1513e6))))) (q (q (q (q (w 0x25fc49a4a21876a 0x2bbc043868f152e 0x2bc24bfc08d03be 0xcd43b34aa19cfa) (w 0x26bc1c14abf865a 0xcdc3b349af86fe 0x6a40204ae5865e 0x3ec5684ae985be)) (q (w 0x1a84427872d0262 0x2bbc046897f060a 0x25fe01485b2811b 0xebc4d7821f1cf9) (w 0x21c0468796875f 0x2bce2608e0a811b 0x2363508ead0119 0x1d2c26087730e2d))) (q (q (w 0x92c18b81d31c16 0x3464131802700be 0x27cc71582eb1bae 0x210c3c7872d0dfa) (w 0xb0c53f86a1109e 0x2bca02fc10d1a66 0x366464784e306be 0x138e0868d3313e6)) (q (w 0xcc416f82450705 0x21c0468a908ee7 0x2bce02b84e6811b 0x34fa595c29d1091) (w 0x110c32b4b35830e 0x2a5c070808c9697 0x42c3ee408d810e 0x2d364e988d68fbb)))) (q (q (q (w 0x4346478af309c5 0xd2c62a44e393e6 0x2bf2579c38306fe 0x30da5b7c35f0382) (w 0x6942d841138226 0x20c63b48830970b 0x1a0a52cca591b19 0xb1c6364b8781d6)) (q (w 0x3ac2614b9785be 0x2ab43ad88191c3e 0x36f2075c7870f16 0x31f25cdc2c3038e) (w 0x284416c4ba9834a 0x1c943918aad13e6 0x284608380e11a4a 0x16125daca4b0e75))) (q (q (w 0x9470f4bb98a96 0x3424408875d0dfa 0x71c16181a50a16 0xd761ae8136804b) (w 0x2912285c33301c2 0x2ea44d548118a0e 0x28425d4c8e71352 0x15147094a118ace)) (q (w 0x38468c453d8a7a 0x27e25dec3290a8b 0x38452549f986a2 0x213c3968b609783) (w 0x12542cb4bdd8d46 0x3ce06580f297d7 0x2fde28284a10b2d 0x19c2285c1a50a15)))))) (q (q (q (q (q (w 0x15d42cf4bfb8c96 0xb3c046449b8936 0x306606f813097ff 0x162a61bcabf1c31) (w 0xa041c04c3f8a66 0x30de61b834d189f 0x109c62f806d0de5 0x31ae0708dba98c7)) (q (w 0x444507886515a9 0x177c2ae411186c2 0x21961a98c4e8abb 0x18a20ebc1d703ed) (w 0x19e43c14a0f9c46 0x159c08847839712 0xdfc14a826c8223 0x8c0ac426d8706))) (q (q (w 0x1ce439680df026e 0x5662448c3e81bf 0x6946c68b9710a1 0x214603781288acf) (w 0x234a56ac06f17e5 0xe0a469ca1513e6 0x37fa5cbc335051a 0xd8c3614bf38c5e)) (q (w 0x2afc1a68c82989f 0xd363ba826d84da 0x320e2ff860119b1 0x232a646c1590699) (w 0x4346924c8f8666 0x30fe2458c3e9937 0x1e0a24cc4991d4d 0x20223c1cbd9142a)))) (q (q (q (w 0x25fa5ecc07500f6 0x24324bfc8010356 0x2584376490d81c2 0x42c0d787410dc6) (w 0xb7c12f82c5058e 0xdfc16c81310ee6 0x1e9c19980e11092 0x1a8442786fd0e5a)) (q (w 0x25841be813692c3 0x1bf4396833301c2 0x236a1bec6a1109e 0x30b455f49619492) (w 0x30b65258a669493 0x1a74427872d1a49 0x33161228baa993b 0x125e24b84a30025))) (q (q (w 0xf6e08583db09cd 0x17a260c4c11bb9 0x42c57844e781c2 0x3841998c9d06a6) (w 0x1a7442786fd191e 0xa6e14d89e095e3 0x210a4f0c367064d 0x1b3c4a24a419482)) (q (w 0x1bb43b74c8f8d8e 0x260a66cc2a11997 0x34a45e54cdf8d0a 0x82e2aa810d0416) (w 0x2362536cac514d9 0x1a3c4c74ac586a2 0x2e165c289b89797 0x33e61f285e70ba5))))) (q (q (q (q (w 0x2ff267ec4f909dd 0x13ba5fec6030c02 0x173267fc4ff07c2 0x1e643fb46418c82) (w 0x8ac210856b06ca 0x4c2115c4250452 0xc4c17d416782ce 0x10861bb869b03da)) (q (w 0xbfa212c0490e39 0x108447687458e8a 0x64c1a381670456 0x1cb45608a150d7e) (w 0x36b4350884f1086 0x1814348890b01c2 0x2754492857f0c02 0x59c34289d082cf))) (q (q (w 0x48417d416793aa 0x1afc2ad8347113e 0x8ae30086050326 0x23b4003868d13a9) (w 0x210c50a822b0606 0x1a2c4e8899f0d42 0xc6c3244421935a 0xbfc0f485d901b6)) (q (w 0x28404e809f17d2 0x8ac18981850302 0x2bdc43e89b913aa 0x23242ff88ed1b76) (w 0x2114427872d0d36 0x180430286bf068e 0x152c638898f01d2 0x64c2ad889f0242)))) (q (q (q (w 0x242c3508843142a 0xd1c56087448143 0x48430086050d7e 0x28540c9855b113e) (w 0x108405086a11086 0x24944cf8167135a 0xc1c60540a192fa 0x1d1657384ce8637)) (q (w 0x28ac40c885f0455 0xf5c34389b90c02 0x108a115c3e51386 0x18040d28a2b1586) (w 0x108c34389b88847 0xf5c115830911da 0x263a115c3e51386 0x48444f44238d12))) (q (q (w 0x1e662a5855b09e2 0x108c43ec0e90261 0x218439684f501f6 0x140c11587990326) (w 0x242c05089d112fa 0x267c0b389ad0842 0x178c2e640a1924a 0x10861838ce28457)) (q (w 0x1f2a027c333009d 0x1b4c4ed41c18382 0x14e42cc4423936a 0x230c17547998ade) (w 0xb0c06b80e50382 0x33c191814a8f97 0x2814022489f82e2 0xed4119825704a6)))))))) (q (q (q (q (q (q (w 0x18c31483f307fa 0x227c35c868d09de 0x13cc1f9c0cf02e2 0x166c21683fd9ade) (w 0x14ec2cb84ab11a2 0x2a4404389a51306 0x23f454b4a058d0a 0x25cc2558993053a)) (q (w 0x21c347893510e6 0x2cae59589a29587 0x240c4ba83330956 0x5c4279893710ea) (w 0x281456186910a4a 0x166c2cb8189030e 0x12b40c64a058a76 0x14ec2cd83770b2e))) (q (q (w 0x8f40a54c0b940a 0xfce06783f3047b 0x213c3968b6b1a49 0xe4c59886a1123a) (w 0x1025b5c087070e 0x1b414586ef15ca 0x349409b865b0092 0x212c39686fd106a)) (q (w 0x24c2638c6a5109e 0x2f46384ce3820a 0x149412182330296 0x1ae4346860b0c52) (w 0x268c4cf8951085a 0x240c5b586911206 0x24dc44b869101c6 0x14ec2cb84810b36)))) (q (q (q (w 0x13ca5b5c087140a 0x165c255859b07e6 0x302c5b58d6f07e7 0x165c2558a05085a) (w 0xfcc43a4b6b8a76 0x35bc2cb84ad010e 0x10b42568b6b10ea 0x21c502853b0b2e)) (q (w 0x28140c6859a87e7 0x2dae29d85970962 0x197c1cf82f30b9d 0x1ae41b386690cce) (w 0x33c44f81250296 0x35bc60884f300c6 0x166c50285970866 0x2dac4ba865f8a76))) (q (q (w 0x25d25b5c3f3010e 0x1a343144c0b810e 0x52c35c82331823 0x35bc27980cf113e) (w 0x10b41f98b6b1816 0xfce502853b0b36 0x18a4258865f0319 0x52c35c82330d1a)) (q (w 0x10b427980cf113e 0x281429d85970b36 0x1a144d2465f9ade 0xfcc043865f16d7) (w 0x23441fe89a48cbf 0x10b432f84ab0d0a 0x21c29d85970b36 0x1a3c49a43f387e6))))) (q (q (q (q (w 0x197e1f98b7a87fb 0x2dee44a89a1130d 0x22543488a111201 0x227c27989870652) (w 0x1a3c2928a050b36 0x2c3a508c3f30a76 0x22540a589a1019e 0x284435c86290466)) (q (w 0x1a345488a970a4a 0xfcc32f84ab0d1e 0x14ec2168597140a 0x261c282897487e7) (w 0x1c4471465f87e6 0x2c456188730402 0x268444a88bd0b3a 0x326c48d80e11b52))) (q (q (w 0x213c396853b0d36 0x197c34789010d42 0xccc0fa837c8163 0x2c40c4893515e2) (w 0x3844d088951b52 0x1a3c4c7894d1202 0x3172058c2a30cbe 0x13e44b941f58fd2)) (q (w 0x2c61f980b109fe 0xcc09884251b51 0x21bc59382df058e 0x3a404389510652) (w 0xb1c595870086fb 0x18746d480df0092 0x904098833313de 0x266c09c81471496)))) (q (q (q (w 0xdf435c868d0a4a 0x240c074895102c6 0x1cb404388bf0d22 0x1a8442788450dfa) (w 0x37e058853b05c6 0xdf635c868d141d 0x6241b68be91aaa 0x10b445f80df126e)) (q (w 0x21c263869b0a76 0xdb450740df8162 0x109630e89330312 0x109435c83411265) (w 0x373c58f8c5c884b 0x1e9c39686fd121a 0x23fc4bc86a1109e 0x10cc21280e305c6))) (q (q (w 0xfcc27f853b085a 0x1a34058812109ee 0x35bc0a386910482 0x37c27f88b901be) (w 0x7d417f40df87e6 0xdcc27f812109ee 0x9d41fa831283eb 0xdcc17f82fb03b2)) (q (w 0xdce07d8c9c84eb 0x1a440fa890304ea 0x21c34d83f30866 0x369206fc0df0162) (w 0x1c46d441f581f6 0xfd6472887504eb 0xe1c5f4889f156d 0x52c0678438884b)))))) (q (q (q (q (w 0x1a3454e86290466 0xc1421286b902a6 0x8f600d823c884b 0x11421b812318a1) (w 0x24c34683cf0376 0x10b40a58233064a 0x1c4c1204093847a 0x9d447041bb8672)) (q (w 0x2c4071832590e2 0x62c11e84251306 0x14ec21684330312 0xfcc27f85011ade) (w 0x1ae2212c6d10ada 0x18a630e84398682 0x52427b83ef0376 0x20c0498015019e))) (q (q (w 0x2142168433096a 0x173c1f740838d22 0x1a3400a82ef0bf6 0xacc324814b0746) (w 0x24e11782330682 0x540a481bb07dd 0xc8c1be40158866 0xce400a81498296)) (q (w 0x10b421984eb0126 0x20c69f89650a02 0x13e427f859d10ee 0x14ec3688d6f07e6) (w 0xbc40a440158ada 0x34fc00a84f70236 0x35bc216808312ca 0x16741f984ff09f2)))) (w 0x1b4443b856d0a76 0x27c1548aba802b 0x107 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,1026920227353051177),(4,418872699906048006),(5,1805979735667294212),(9,119860593524869),(10,5132006768938172631530345873014942),(12,119860593524871),(14,119860593524883),(15,657604719426961424),(18,3984960646211910934569),(21,1135030815786934473),(24,10957829906074121445417),(26,6789194545579405975685),(29,8560262142083443769477),(31,4665409825786960047547857780129925),(32,51177427936563469212387987540404125700),(33,108312969494662),(39,53330676457503),(40,8120868872),(42,8120885333),(45,127558852092039),(47,36573769570976976991485972),(49,122060287959175),(65,42540427792649317809046032111595823247),(66,14228553877),(67,16979255381),(70,139103724535895),(75,47522051017484428944849675546907557905),(76,13577312605485356417069),(77,107606942186589563183054925),(80,7181353014),(87,123159597318240),(88,77380587521269540861190228),(89,14647975838708622589956),(95,210014103412795),(96,210013029621815),(98,262474118076930293647676858374),(100,130869245464505973024653331),(106,262470492037476332790708486148),(109,1071983720276877513),(111,633901772974240078739031711865),(117,93997782959210404992401449),(118,5132046386948807711423298992128176),(121,98966181159044),(123,1787984032748314628),(124,9150490359409638965264),(135,1080991469421314214),(136,5838921759),(137,11437373169107428777991),(142,1135007722082852996),(147,117658348609669),(148,1842020080779714564),(157,1720437186975219763),(161,855787295844065427),(168,3136239260595290284082),(169,626470506403660189539518193826),(170,68010194889103605864071327),(171,4132561606655657517102),(172,193521630584909),(178,92915846799445),(179,123702239477814),(180,6896266878942124191754822730432516),(181,262463237744553761983627837444),(182,152464114477142015958780054190553332850734),(183,139103254118496),(187,119860593524936),(189,1013429776953188485),(190,762659319474357768217977749508),(191,33249260523574189116170278),(200,4058707070319363219473),(201,25636462686),(202,131957302001805),(203,210014103691358),(214,262460819671553603842240454660),(215,10773348923201055662084),(222,1026919682631049348),(224,2150098843603716459575852614696964),(232,10846928735012546469894),(233,10847144907794660253702),(234,9335169517714511872120),(235,6004321182253595113821105285267465),(242,819750800968704134),(243,69521167687170105879625895),(244,1035923583082487942),(245,1035927981531652230),(250,10134429781),(255,833265998501306502),(256,76472859994753809337565343),(261,463924093772111927),(274,210013029670971),(277,1121527164602753222),(278,1806001728584532012),(282,2150170653798360943369593620054020),(285,14094852765514904248399),(286,10940039323),(287,1819512527936544812),(288,102266259734690),(306,1396146124410445839),(308,8117540287063462060180),(310,14906410425567597305911),(311,1035925232349929606),(312,131957436039345),(313,1071984270166909129),(314,66523205107729),(316,549707643026093256057979797638),(323,3468280652822080643092),(327,34156213174254881670037540),(329,8412679160296561352741),(333,1333127614860394513),(337,1482836),(338,869296994543542434),(340,869296994543485073),(352,544991083940454441),(358,4706083587042524787242653369860265),(362,27807507699143586621849612),(366,508963388446498869),(371,1697908740726382630),(397,1121502422369558678),(398,14093821435703147896863),(400,1270082716897075218),(402,900812294115500052),(412,869299743725289634),(417,139104864895076),(418,138551150149807),(420,828762948294140054),(422,6490650879657268016648745269076023),(423,382841706145816607),(427,153937466613780),(430,270245117116448776),(439,869299742987010207),(441,10134429749),(442,18791718965),(455,14610298739071461736514),(456,419269916796935928756387066222774386327558),(460,1396161518579933222),(461,68010194889103056108527801),(468,80273342496835),(469,1010270297401675909507230244912),(470,4095636590559383044100),(471,14906410425567597305909),(472,216060880781411),(473,887298196832829572),(474,896305396087570564),(477,12544168821175965876229),(479,1459212463857246212),(480,1459221259950268420),(487,1026937276964864197),(488,1026932878649892996),(489,1026937276696404100),(490,1026937276964839556),(493,1540287703718486023),(494,1468220762757849094),(495,15089828501747421814793),(503,1035941177416278150),(504,1035945575865442438),(505,9445872500154973249752),(506,7895963147458044411924),(508,115465624150921100168577086),(510,139101106503744),(524,1612345298225651719),(526,1720568579890094159),(528,9187564043775398912183),(529,1157563659410341984),(530,76472860111864993446027425),(531,15053020595190753755202),(533,923326993851793540),(535,1441249191900184631),(536,932334193106534532),(538,6247244621162532862840330308976646),(539,986377388634980484),(540,9445872506202152771757),(541,119860593524899),(544,193520556818509),(550,56494056015493839418056449965401620484),(551,68009715161141307633746065),(562,574473093789347045242760929446),(567,633893309312758013987875209375),(569,76171514127673177368354901),(571,118761685901462),(573,11363649248705133256724),(585,1720442134375030846),(587,1085487370991116421),(588,62569327548896197049720968),(589,77380144799408472492081311),(591,8892371093253319286929),(594,7969916788280344584325),(601,72544146368541726703468748),(607,9335065932723455115348),(608,188022797295635),(609,7261835529744121302002566739337220),(610,14351972260597132320786),(612,1842018981268070406),(613,6247705145132758223095811149037572),(614,15237452008780970213426),(625,124825354434387696456892420),(627,4464571480832150511656),(645,454899300049428488),(646,31133566480215799031472148),(650,13209264929289064030255),(654,7084009138749755015208),(660,2271899775857433903283341997129772),(670,9335061429123894853728),(674,169328817659957),(678,119687567288493311217205314),(680,1585320401255964703),(683,8782545821618991665833736719728646),(686,9445818460256972906672),(687,51509734935509093791522631834990166022),(690,1080990366486618164),(691,8458527406315422701615672098889734),(704,633898145016045481903791554720),(712,1013428126947221654),(722,213861857525859),(725,102762421355449467036540948),(731,1612356293946564646),(733,262474118076966323544475885574),(734,34155954879300504348409895),(740,70428452361209932601024662),(766,1860048775423967270),(771,123323420617485105863835714),(772,1612345298024652847),(776,1639371844329504812),(777,1639370194458083372),(778,34155880939180379420876841),(779,77380144830940816776732848),(787,1135039063399366828),(788,9445872508950931841197),(789,1135037413527748780),(799,13503521126143398363182),(800,1085495069048955078),(803,131957436235982),(804,131957436039342),(805,131407076245678),(809,972895727079120967),(833,11363649242107861958661),(851,11437445232199360487465),(853,250091696365813768841123405844),(857,1333122117302255623),(859,72845455265533977341075592),(881,1751936540138848260),(882,186923486978116),(883,1769950938648330244),(884,1787965337157812228),(885,136904701436001),(886,1751958533056086060),(887,1823994134176776196),(888,3318039),(889,1842008532686258180),(890,74960817064825511073480744),(891,132506654990537),(892,2629753),(893,6198817656678209740809),(894,3547445),(895,1265541735216627734),(896,19948751844240868136501252),(897,9445854485755054194857),(898,3252489),(899,3318025),(900,3350793),(903,3318029),(904,3350797),(906,14647012054641986838534),(907,1769972931565568044),(908,3186967),(909,3252503),(910,212945636025492529259076435972),(911,6288121434509218049076908448473138),(912,3350807),(915,3449113),(917,3514649),(918,3547417),(922,3416349),(924,3547421),(925,228701170204689),(926,3514655),(927,3547423),(929,3219749),(930,102770058275970783923052564),(932,3350821),(934,1032552009146117658379070808084),(935,3285287),(937,15976758422209103929397),(940,3449129),(941,3481897),(942,3547433),(943,128452426897000134244352014),(944,153935319212039),(945,1783483730447679532),(946,14352044320389790793794),(947,1819512527466643500),(948,1842030525603495980),(949,14499618272979467206722),(950,23689609224),(953,11807303351597028188180),(954,14942340130748496445506),(955,14757823148216879308818),(957,2292182186367927534890498210152492),(958,3449141),(961,55617339755601603964158039),(962,1040455223679312073),(964,3449143),(967,3547447),(968,3187007),(971,139100435415094),(972,68010158000121807321170079),(973,80273342496875),(979,3547457),(980,1531274456545288211),(982,193520556802079),(983,30528513261094473547677716),(984,3318085),(987,3252551),(988,3318087),(990,1013428127148531847),(991,1878068121400131634),(992,14610298737421724516418),(993,32946918338681888840368172),(994,13909308940825890578473),(995,1396146124343336982),(996,1391638675888308232),(997,65969227100266819955277148344132378645),(998,210014103388219),(999,3318111),(1001,756685010740740136),(1002,1026900988382969956),(1004,9335137996365679403184),(1005,3449173),(1006,153937466695687),(1007,3514709),(1009,633894820470041541673427067048),(1011,252559717282696764445979361284),(1013,586853704731351957705168593062),(1017,109960961769604),(1018,954843394345042004),(1022,66526963810389),(1023,4169459609949858037808),(1024,153935184723973),(1025,864771401797632064),(1027,138548264091780),(1028,1080944183911415920),(1030,10920927384338698674214),(1031,3481957),(1032,9445854479157984428201),(1033,138552827691103),(1035,3449191),(1036,3481959),(1039,963850593599782998),(1040,1643850149081956356),(1043,819735405523927094),(1044,1333121018260430853),(1046,1035908187637710950),(1047,1040449725718405270),(1048,277332120402588641210264829996),(1049,12581165902558564524052),(1050,3481969),(1051,1008886589873487968),(1052,1860053722890649650),(1053,810728206269186100),(1054,175934544551967),(1055,42540427911504256113344858334688518306),(1056,9187564039927510933664),(1059,4169428086951623770150),(1060,66524816048176),(1064,15089828501748629823497),(1065,131957435982015),(1066,68010047270111171421732997),(1067,32039670540121858879045636),(1068,1117012568181407864),(1074,175926222905385),(1079,544968543817842708),(1083,77380587377132908953485472),(1086,153937332576278),(1087,869295344739147926),(1096,711649014467035166),(1104,886453927976558133305177079831),(1109,2941237),(1113,121504155836510),(1115,544968543952085012),(1117,175926223011871),(1121,1787965339640979460),(1125,66524816064572),(1127,77380144799410671918325920),(1129,15238595925285546942543),(1135,66524816048159),(1143,17614319690372888063741565640026431525),(1150,66524815990832),(1158,11807177315686231318581),(1163,66524815990815),(1171,1585329197751197713),(1175,391842307055452179),(1176,8120352788),(1184,72846304040972138493558980),(1189,544997681681383441),(1191,77380144799411771899838671),(1193,1603336999258267693),(1195,1391671665264181284),(1197,7121271975400181121186),(1199,32040223973969267557703684),(1200,8301791526421677801502),(1201,15369306152),(1202,76472859994754360032903313),(1204,1747442840008957956),(1206,1116972980930379896),(1208,279807395833728110513388732462),(1215,13135342843908778795013),(1224,1720442135448633391),(1232,66526292385823),(1239,14906410425567597305916),(1245,17614238568165740802326436309092384812),(1250,1950091627557322772),(1255,495449840583925815),(1257,544997681681383465),(1259,59152937974807478921969944492704645156),(1263,2398346975799809400854),(1264,869298094726373530),(1265,2892057),(1266,1540282755446382614),(1267,210013029818430),(1268,3416421),(1269,77380144830928721678827695),(1270,423386198426435604),(1271,1387155418836803634),(1272,1387155418501275701),(1273,3383639),(1274,108210298300744259275636758),(1275,3383607),(1276,292764214899163144),(1277,279253417023684628),(1278,382840056878374934),(1279,3456759802112509794809503356636015011421011972),(1280,72846340934460285911605257),(1281,1720442135448969278),(1283,11363433067675876753413),(1284,124830151204892793897754711),(1285,1396183508611162134),(1286,1720545488266518559),(1287,633897844408075202315341512864),(1289,1396149973036736534),(1290,3383679),(1291,1013428127551529110),(1292,153937332322312),(1293,169328817643570),(1294,169329153187890),(1295,169330361245749),(1296,574474000446768720772995268740),(1297,228705801322558),(1298,1482872),(1299,141303955062848),(1300,1134995623226376222),(1301,1612349146651205702),(1302,3137913),(1303,3137657),(1304,14610298718178458845228),(1305,9150310206077084893214),(1306,1535779155818987590),(1307,2531613),(1308,2793793),(1309,12950091770787864870978),(1310,549499634189058140),(1311,495449291633590334),(1312,207266129887294),(1313,2548021),(1314,9445854480807251869865),(1315,3416405),(1316,32038969482772916761436166),(1317,1032519373351505834276999733268),(1318,1044962120432017577),(1319,8523427204579471057065),(1320,1040450275608436886),(1321,1044962121573015718),(1322,3514721),(1323,2398355985748044693524),(1324,250083535267882063511752671273),(1325,77380587593332631719485585),(1326,27808430166961558508437516),(1327,9335119974269313196165),(1328,1121520016703086742),(1329,14094852763866106617878),(1330,53332018856004),(1331,3407993),(1332,2531449),(1333,66526158282805),(1334,63477857616355122065209119692523077663),(1335,8191327264457543114887),(1336,1720442134173589559),(1337,495447640419844144),(1338,66524816064560),(1339,34155880939183128199897108),(1340,2629943),(1341,1657386791655301168),(1342,193528073035870),(1343,544965795038658580),(1344,544965795038437381),(1345,175926222970928),(1346,1153060606586691772),(1347,1387138925356941332),(1348,2039860),(1349,210014103388211),(1350,9445872508951536042172),(1351,139104864895060),(1352,16979525716),(1353,77380587498732843845845076),(1354,139100301197364),(1355,16979230772),(1356,262470492037476332793191841836),(1357,16979525684),(1358,968375087236718727),(1359,77380144655278989490192553),(1360,67132261031769992436841700808414363654),(1361,414377899525849108),(1362,210014908588079),(1363,193520556703775),(1364,1720437186975481918),(1365,8560262140434176327816),(1366,3416373),(1367,9445872508950931939516),(1368,2793781),(1369,25692699239112873404039188),(1370,77380587521267891392741535),(1371,7010591510958125162646),(1372,70124818818631641123307656),(1374,118210788769887),(1375,1819512527936528430),(1376,3383655),(1378,819747495520755752),(1379,210013029646387),(1380,77380587521269540660576461),(1381,1531270607113969684),(1382,131407076188334),(1383,77380144857964063808397509),(1384,1040432681274646678),(1385,3689713644246086500356),(1386,18790817797),(1387,2287643992258964013076),(1388,101166009729078),(1389,66524816007221),(1390,292766964819337236),(1391,1396151622304153638),(1392,292764215704682534),(1393,1482915),(1394,1819512527668027438),(1395,1387154318989631508),(1396,51177428023221085609379972055941824516),(1397,175926222913567),(1398,1400686561704026167),(1399,16979525719),(1401,14906410421716555104297),(1402,1387141674270367780),(1403,15385071001762416369684),(1404,193520556744784),(1405,108210298332287599078989862),(1406,1396149973036736550),(1407,13134545706772720951337),(1408,1396151622304178214),(1409,216195324518236177),(1410,1531277205324841013),(1411,136900472635432),(1412,633901471333153050184327495884),(1413,1441214007528054825),(1414,986407080079646870),(1416,1585329197751713809),(1417,1531274456545517588),(1418,13909259409475521249300),(1419,153934379532305),(1420,117658348167263),(1421,10000211990),(1422,18791718932),(1424,1387155418165714980),(1425,1603349094557589572),(1426,141303419248704),(1428,1261030437128667143),(1430,102770058244436240212721684),(1431,1387155418031472676),(1432,46732935602207),(1433,1860038327513047062),(1434,76473450434700800018342033),(1435,11437445230550092947487),(1436,193520556818517),(1437,77380144799410672119316625),(1438,1134993973220663349),(1439,170427993604127),(1440,16710443045),(1441,2040008),(1442,139099495890984),(1443,1531277205324840980),(1444,216195324518236168),(1445,13577312605486698831920),(1446,54407860533664760952504372),(1447,15089914069593136472110),(1448,414377900465373204),(1449,544961945942654984),(1450,10920711204958843764741),(1451,139104327958612),(1452,292768063860949012),(1453,1396151622304055327),(1454,1657386792527462447),(1455,186923486978130),(1456,18790916104),(1457,1396146124611698710),(1458,12987016795678822875185),(1459,139098824802334),(1460,118761685434463),(1461,139102583193686),(1462,138555176984789),(1463,1396146124611772457),(1464,113260906021007),(1465,2398355982998929981462),(1466,8892235968219517862033),(1467,544961945942671396),(1468,1603340847750209572),(1469,7896161313538230091829),(1470,9445818464106941358256),(1471,8191327255110284394548),(1472,963871487609299102),(1473,1612349146651058246),(1474,107602810147447198309589033),(1475,1387164214124494853),(1476,1720442135448969310),(1477,77378373745326614956466321),(1478,41210733388109899868707539066578862216),(1479,3137895),(1480,1013428677844263110),(1481,1013430327178879174),(1482,972895730301067411),(1483,175926222889001),(1484,869298644079460514),(1485,4464575966839457521686),(1486,1612350795918393382),(1487,77379554463065167451390111),(1488,109413756493959),(1489,131957435981998),(1490,33551491928950896100589612),(1491,14093861973597956587582),(1492,569521335107890976603534786613),(1493,1657386792527913008),(1494,1612356294147891270),(1495,77380587521266241387438240),(1496,9445746394416664543327),(1497,77380144799408473029337248),(1498,633901772789227611178028662801),(1499,633898145016036472505312231584),(1500,1585389670891225168),(1501,1040435979876753583),(1502,169337474703413),(1503,2150190453584401461496005454520324),(1504,126039962567322489535766569),(1505,7932964725840985636894),(1506,1013431976379195542),(1507,846777897163235461),(1508,4706053881015717925517961905356932),(1509,16979419220),(1510,9150598490336890331256),(1511,77380587521266241387331744),(1512,77380144857962415681773744),(1513,210013231210558),(1514,131403989049519),(1515,1612349146651205670),(1516,8855342471824217809008),(1517,70126220906302428157116551),(1518,8120606728),(1519,77378373727311667563593878),(1520,1612345298226036774),(1521,1135039057156775977),(1522,14228299911),(1523,77379997225459182223335584),(1524,1139516821281816738),(1525,77379554490089514531938505),(1526,66524815949855),(1527,123314603042287727034376258),(1528,13577312605488041033805),(1529,1720437186975457367),(1530,13208364209366676987945),(1531,77379554490089514330595529),(1532,1441214007528095785),(1533,633898146602645627224366383278),(1534,66527634972710),(1535,139103723774005),(1536,3689691126247949647876),(1537,32946918338680239438708780),(1538,1720568578346590287),(1539,53332421550142),(1540,170428463505427),(1542,968380035106267295),(1543,968380035039142047),(1544,1139542663026540716),(1545,2941049),(1546,23623114843),(1547,193520556793941),(1548,18790662149),(1549,153937332396051),(1550,3579091739247865479188),(1551,123323420617485105863729218),(1552,104465886789671),(1553,1040453574143418569),(1554,1612350795918647334),(1555,999917878961954975),(1556,13208332681418425950249),(1557,1720435537305124895),(1558,633901772789317709559660617748),(1559,1612350795918647366),(1560,886440029462153668466274345061),(1561,981897982156210240),(1562,1720545485649223727),(1563,14906410421716555063337),(1564,1531345375045763092),(1565,1044962120432017543),(1566,13208377720165357772847),(1567,193520556679185),(1568,869299193969549462),(1569,1585329197751640141),(1570,210013029621791),(1571,14647975849154721423391),(1572,1396149973036711967),(1573,1720442132025958439),(1574,968378385771577503),(1575,1720435537103675423),(1577,65894390187793823386845316),(1578,14905446628855839596585),(1579,1085495069048758447),(1580,981902380337037398),(1581,277330607695589446404865884176),(1582,1035941177416278183),(1583,277330608654923736974124138512),(1584,972895730502393991),(1585,18611342099260499994968268330653261830),(1586,1135025315879510148),(1587,1117009263874285661),(1588,1040453574210543817),(1589,153935184994321),(1590,3099395315889445421062),(1591,1612345298024325127),(1592,164715443125937382916638583901568031146001),(1593,292768064666255380),(1594,53332622876734),(1595,1612345298225864751),(1596,153937332477957),(1597,743160465748410436),(1598,544994935452770340),(1599,6896281739058667973788143892611076),(1600,1013428677844066463),(1601,202326246514768),(1602,13209454080476299665487),(1603,77380144655278989489987729),(1604,252559716987521837668862337028),(1605,8120352776),(1606,58492522465415955934092620724578033719),(1607,1157564208629350464),(1608,999917878961037335),(1609,70126220906306276918108296),(1610,869295895434592406),(1611,1603340847884836932),(1612,1008928926910283980),(1613,153937466810421),(1614,8120606742),(1615,138549069095007),(1616,2941239),(1617,7748667835336219674007357377331230),(1618,1616826354777866278),(1619,14942340134597927993410),(1620,14610298741271156064322),(1621,1585320400853245969),(1622,1085473625552068770),(1623,154487894032464),(1624,1040450275608019079),(1625,1080983771162443888),(1626,13134568224772871299149),(1627,70125667467949770584162437),(1628,574473094970082794893887996036),(1629,8560329690579020873862),(1630,574473094970082798742581878982),(1631,3579091739247865643028),(1632,65289669010057028514799751),(1633,8191327264457543311495),(1634,13577312604388663336997),(1635,981902380201853007),(1636,963857187447693335),(1637,1373656164356964396),(1638,108210667235642776568184879),(1639,1396151622304153631),(1640,1468220762757849127),(1641,11437445232199360462895),(1642,421967749342159459622661963987299036446724),(1643,1612345298024800335),(1644,277330607474187983474303238160),(1645,855785096552505513),(1646,1531279404817883141),(1647,16980181112),(1648,66526963794000),(1649,66524144721940),(1650,77379554490087314904653984),(1651,77379554463060768935116959),(1652,9335065932723052249140),(1653,1035950524204638342),(1654,76473450290564718738555040),(1655,131404995559591),(1656,77379554481080115716956305),(1657,30528992813381748808515604),(1658,1121527164670107745),(1659,1387164214594281513),(1660,1040449724912836774),(1661,1720442135247331383),(1662,1013431976379195590),(1663,1013431976379146441),(1664,569509848836932696514374058118),(1666,77380144848956865694474416),(1667,86441664509200697687007254),(1668,1603340847884836900),(1670,1531276106215890964),(1672,4464575992129231691817),(1673,3088695),(1674,2547833),(1675,554009278781251606),(1676,1387141674270367764),(1677,1396151622304153622),(1678,270245118055989268),(1679,247607956756593339174916005894),(1680,53332018757654),(1681,9187528000683587739782),(1682,18790916118),(1683,1441187618577842207),(1686,138555108810837),(1689,67),(1691,77380144799411771899830473),(1692,3579051193655737417783),(1693,66526963736644),(1694,544994935318528068),(1695,76473450434700800018350225),(1697,591805464962424588981524570308),(1698,186922681524277),(1699,1860034480363323447),(1700,972895730300788883),(1701,1657386792527716423),(1702,544996034964373574),(1703,16979230787),(1705,77379554490087314904318097),(1708,170427993727007),(1709,1441187619047546897),(1710,9187518998432538239112),(1711,28412044404934394966654998),(1712,4464566959640202780692),(1713,9187518998432269648040),(1714,1121523315305422983),(1715,12080816263),(1716,1616828004045307942),(1717,1387144422915194900),(1719,1139534415481462938),(1720,1441187618913443888),(1721,1396151622304178198),(1722,66524480462901),(1723,1585320401323089951),(1725,195720318328899),(1726,72846340934460285912645768),(1727,1612380482732572742),(1728,544992186539229222),(1731,65289853509024612403519621),(1732,586853704731496090487578239174),(1735,981901280825409620),(1736,262470492037476332793527459884),(1737,886453927976544622506294968326),(1738,9445854480807251861673),(1739,1585320401323008069),(1746,8120868886),(1748,8120336392),(1749,9194905620),(1750,10134429716),(1751,8560118009301034106889),(1753,103911969529887),(1754,1603411770545578082),(1755,3579082728198776283156),(1756,70125999540869944015618184),(1757,153934379515921),(1759,1540284404713701431),(1760,1720497661390233703),(1761,544958097450631176),(1762,169328347856932),(1763,70124486732196270763475077),(1764,544969643463712806),(1766,11363487112520941248532),(1767,11363649248705133223956),(1771,1261055728110698504),(1772,77380144799411771899814089),(1773,10330555025432120459270),(1775,13134590742771008118852),(1777,292768064666509362),(1778,110025384171170425272369220),(1779,981897982155816976),(1781,1585320401255948368),(1782,1657386790648406055),(1784,4464598510126361813012),(1785,4464598510128509394985),(1786,7464206541841843005539712053641282),(1788,999917878961758355),(1791,210014103625815),(1792,1720563081526566943),(1793,14093857468346309992470),(1794,1328598175166021636),(1795,1387155418501308469),(1796,153937466613768),(1798,262460819745340580137078677510),(1801,1008926177124515936),(1803,7342632904284024488068),(1805,999917878961954963),(1806,77380587593332633129058480),(1807,11363649242107862130708),(1808,8560118009301034123397),(1809,9445800424966601416864),(1811,66498890031625530464845957),(1812,210013029638203),(1814,1071983718196240553),(1815,66526292402196),(1816,342311508388257798),(1817,4464526443736230821908),(1818,36573732700023320383660052),(1820,1860038328989442086),(1821,14610330271413866733609),(1826,17614360195764928077432756408097587204),(1827,11437445230550093045801),(1828,1387137825308483604),(1829,262463237744594295481530769412),(1830,1261054628464869384),(1831,8486358059002946240680),(1832,1720442134777831503),(1833,153935184994309),(1834,68010194889106355112902815),(1835,13134536697925339521029),(1836,1585329197751697425),(1837,9482765963555997745204),(1839,1319609671501783044),(1840,139100301328436),(1841,981897982156111924),(1843,77380144799410672119685280),(1844,138553096519884),(1845,1035947774888738918),(1846,69823436013043914066395305),(1847,77380144848956864352297136),(1849,981897982156013608),(1850,348489191426497603892315798599155198771376),(1851,886453927976544622506294968343),(1854,14905446628856040955950),(1855,1008905279020638229),(1856,13209003790337181524038),(1857,1080962874132307989),(1858,1026919677798555669),(1859,77380144848953015792959657),(1860,9445854489054595711145),(1863,153937466794015),(1864,138553498198101),(1865,7121262956101197283358),(1866,860288145685758111),(1867,1044936280432255139),(1868,72845750530553640209686664),(1869,77380144857960215047700649),(1871,633901771793504323591621427362),(1872,69288037731723697135179020372218626054),(1874,544997681681326127),(1876,1040435979876753577)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695665 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6040418b7105fd 0x10cc0a3836d0242 0x15b43688d6f002a 0x234406f823c802b) (w 0xfcc2808d6f002a 0x5621286d10ada 0x20e48080871205 0x170a049c68f16f6)) (q (w 0x6fc73b83dd08da 0x1b9c17e87510f6a 0x3ec07e8ac10dde 0x24c4421804900da) (w 0xb8c2d186a31b52 0xe343f586b881bf 0x179c0ef82f9070e 0x38c06f41498d1a))) (q (q (w 0x225c43a899b133a 0x24a06fc98712a2 0x1a3406f814b810e 0x2bbc4d240df8d1e) (w 0x38c13a80de8303 0x37e049808710ea 0x37c0a48bb511c9 0x21c07188751336)) (q (w 0x1a3c04181810126 0x1b4429d86910d1a 0x1a140c58189002a 0x6ee00a897481bf) (w 0x1a440dd814b15de 0x1fd20ddc189002a 0x22fc11ec68f010e 0xace00d8011002e)))) (q (q (q (w 0xfd206fc0df0375 0x24c0a581bb81c6 0x37c18383050302 0x5434881890316) (w 0x37e346899a8127 0x38435188451496 0x14ec47286911206 0x22fc36888770da2)) (q (w 0x24c00a8b6b002a 0x52a177caef0127 0x21c17780b10ade 0x1b4400a86910126) (w 0x20a45df880c802b 0xdb419483a304fe 0xb7c16d8e49131a 0x694070808d0296))) (q (q (w 0x263c4a684dd059e 0x213c37e875d11c6 0x262c548868f0d42 0x21dc3488a950d1e) (w 0x22f2049c68d0da2 0x32744ca42ef8d1e 0x41c1518a950d0a 0xbbc0498189112a)) (q (w 0x6fc6e140938d1e 0x694439807105fa 0x2a5c1b9898b11c6 0xc8e4b2868f1522) (w 0x262c36880e11859 0x1ec456a83be86fb 0x384326874d1046 0x167c27f897287eb))))) (q (q (q (q (w 0xa6c439849d0316 0x16cc22483f51326 0x27a457b8e1f0cfe 0x2114396875d0dfa) (w 0x3840d286a3109e 0x26541be84bf0ae2 0x261c471898b1202 0x1b4419183070d1e)) (q (w 0xc8e04982a305de 0xc8a1bec57117d5 0x15c467f43238d1a 0x2a146c783cf07eb) (w 0x10c21e7c0150da2 0xf842068cc300f6 0x10962b88e1b092a 0x20d40a48bab1319))) (q (q (w 0xe7c34f827f1096 0x54c31289930672 0x363c25f86b90c16 0xf3c4b984ff084a) (w 0x22f43688877002a 0x5261828685132a 0x363c25f86210d71 0x330c70d87f4879f)) (q (w 0x25cc27f84250796 0x540a483cf0ae2 0x2fa20a4c6d1117a 0x5241e5c38719b6) (w 0xc1436888bd10ee 0xc8c34789870d22 0xd9c0a740938126 0x52608d82fb01a2)))) (q (q (q (w 0x163c1da8a5f0d71 0x13fc50b84f309ea 0x272461789d8829f 0x1c8c5608da9137e) (w 0x94c6d74323826e 0x188c0a985f70646 0x15c427985950d72 0x53c2c883d718ba)) (q (w 0x21dc1828685002a 0xe1c1c686d101c6 0x2b4417d8c9505fa 0x8040a48877153a) (w 0x53e00a83050da2 0xc141c38ab717d1 0xe7c19382a48647 0x6cc01a8258870f))) (q (q (w 0x398a01ac4ef076a 0x260a1e7c859193a 0x4bc395884d0d46 0x19c1e7843100f6) (w 0x5431282530426 0x4be07183050d0a 0x1ae42c785950069 0xce41c682f5025e)) (q (w 0x5240a68877070e 0x5410086d1060a 0xf2c0a7812301f6 0x1b4443b8691010a) (w 0xd61828093098e 0x2b6446880e91b59 0xb8c01a8ae3115a 0xd618286850126)))))) (q (q (q (q (q (w 0xe341528395064d 0x5262db86be825f 0x1ae417b86250671 0x31645eb8543037e) (w 0x364c1ee846308da 0x1d443da899d0b46 0x2f437786e715a2 0x7b400a82e30da2)) (q (w 0x2f64a888bf060a 0x31c44ce80ad1755 0x182c0a989a315a2 0x3ec4a888bf060a) (w 0x3f4351884b106a 0x331c63f414f993a 0x53c35c85270a86 0x4bc1cf83390486))) (q (q (w 0x291c56080bd029a 0x210c036806901f6 0x1a8c6d48c9d108a 0x225c1718167002a) (w 0x259443a88770402 0x1b4445f80e3060a 0x37c0438685134a 0x24c04386911206)) (q (w 0x22fc43b83cb006a 0x21c3688305006a 0x1a4448140358126 0x387a05ec08701d2) (w 0x149c719412f92ae 0xa4c05e8685134a 0x1a4448180350d1a 0x266c6168093010e)))) (q (q (q (w 0x1b4434289a50d1a 0x240c05e803511ca 0x2f604980870d22 0x292c70f85271625) (w 0x4dc3928aad148e 0x1a3454d89bf01d2 0x24c36880710d0a 0x260a0a6c6851106)) (q (w 0x1b442d0814f89fe 0x53400a8bcd0316 0x167a0a9c0bd0d0a 0x54c0ea8571029e) (w 0x1b440a6818b179a 0x23cc05e8685002a 0x23fa0a6c685006a 0x23844bc80e31c6a))) (q (q (w 0x53401a80930d22 0x292c47f41538a4e 0x54c34880e3108a 0x53434e86d10126) (w 0x1a3401a88e112f2 0x39cc13a8de682a7 0x30b4434416787ea 0x23aa100c27510f2)) (q (w 0x16441eb83e51142 0x3f456086ef0ea2 0x210c034806d01f6 0x219c3518da91262) (w 0x80446e88e912c2 0x38c0b385430d22 0x1b441bb818b0d1a 0x54c01a801505c6))))) (q (q (q (q (w 0x24e0a68093017a 0x59e27f857119c9 0x16841808d2519d1 0x2c5c00f84ad12ca) (w 0x13d442780fb0e5a 0x740098c530d46 0x59c739843b0032 0x543688093175e)) (q (w 0x2f40a984ff006a 0x314c4a04015829a 0x4c6598e6b0766 0xd627f8019003a) (w 0x363a049cbbf03f1 0x363a05ecc59010e 0x354a0a6c4a90d1e 0x15b41f941538ae2))) (q (q (w 0x15cc1b984f08403 0x209c27f8d591122 0x15cc09242a5802a 0x13fc52884ef05eb) (w 0xe1e348883a864f 0x13d2152cd15054a 0x5427782f585ea 0x1b4427f820118a6)) (q (w 0xf2c1fa80188797 0xf2e36884ff0402 0x59c50b81890249 0x541e580170876) (w 0xf2e36884ff0402 0xf3e6ac8a4b0f0d 0x246c44a898b01c2 0x26fa212c90111c6)))) (q (q (q (w 0x22944798911079e 0x10940718da51256 0xe540de86850426 0xf141a08393067e) (w 0x164030840d150a 0x1a3c2a1801501f6 0x1b445d781890942 0x13d2030c3e709fe)) (q (w 0x1841f3839389fe 0x27c4125809680c3 0x1e34556873d165e 0x20ec1618d590f0e) (w 0x7c08283610d22 0x209c3cd87f51122 0x6240c5854b00c2 0x1a3c5d784a10b2e))) (q (q (w 0x1b441e5843d0a86 0x18627f80151a66 0x285a1e5c01d0026 0x8041e543cf963a) (w 0xfd41e5c4ff0da2 0x156431a86c2884b 0x4dc01484d488db 0x291c402872d01ce)) (q (w 0x46c1d944a98ff6 0x12463f44eb8246 0x163e66e8131026e 0x215a0a1c33b0285) (w 0x135426780490052 0x17122c8c131026e 0x106409a804b009a 0x106608d80d0809b))))))) (q (q (q (q (q (q (w 0x29d43508d130f8d 0xb24025816a8b2b 0xba41768c19026a 0x1e3c604872d0b2a) (w 0x13ba2cac6a1109e 0x21c48d45f7876a 0x15449b465f923a 0x2c62b780b08e27)) (q (w 0x1d363b488250c25 0x26223e3c48917e1 0x1fae04387e98d1e 0x22fc1f2819b0ba5) (w 0x20e3478082904b 0x1d8a433c2bb1d2d 0x352c12283dd0f6e 0x7da44fcd091756))) (q (q (w 0x1d740d08d090492 0x228642289e9109e 0x133a4abca3b0ad5 0x37606e8965897a) (w 0x65e2e1846b032d 0xa7a502c69d12d9 0xd643e64a119996 0x162c23385909477)) (q (w 0x38c29881591672 0x291c427872d1192 0x1a744268a55108a 0x170c66885c094bf) (w 0x1a3c52f88bc9537 0x5c00d801112da 0x2aee3d983be94bf 0x1a0a52fca5f11a9)))) (q (q (q (w 0x6ac55689e916f2 0x2b661618dc49587 0x297c577c68511a9 0x1b5c186870294bf) (w 0x1c0e0c48b9e8daf 0x1fca578c4530b35 0x14e42cd4b0f8bc6 0x2c7e1f28326963b)) (q (w 0x2352593c3611891 0x5c00d8011047a 0x14fc29c843a9657 0x12e025813296d7) (w 0x6c00b80110fe5 0x297c46088d500c2 0x6c0088b2b103e 0x5446a4061802e))) (q (q (w 0x1e9c0cd890c94bf 0x200c34f884f0e5a 0x2bbc4b68ae31076 0x5c00d801100c2) (w 0x243456d8826921b 0x25b4571883b1006 0x5c00d801115de 0x12b40aa406180c2)) (q (w 0x243628084ee82ab 0x13bc206854b14f9 0x13d427d87f294fb 0x1fca56dc061076a) (w 0x2b8e2bd85f70a06 0x201a577c5e51441 0x28165028b2b8d0a 0x15cc3618b651c25))))) (q (q (q (q (w 0x41444884f70a96 0xe0414a859501f6 0x21343d38a1514aa 0xd44502884f1086) (w 0xed421b83a90f36 0x25b4030842b0862 0x18b47164a059656 0xed455486c3105a)) (q (w 0xa643e98a2f00c2 0x36943fa4b6594ea 0x22442ad8e1309f2 0x13dc2fb80fb0242) (w 0x10c41da84370a96 0x2cac4b680610856 0xe1a5b8ca05104e 0x201c2418775075e))) (q (q (w 0x29546218589182e 0x1a84427884d0f4e 0x15cc7098adb0fea 0xd54448812109ee) (w 0xea43cd8b7116ca 0x10ac21883b5086e 0x209c595896d00c2 0x28bc5544387940a)) (q (w 0x28be0718590940b 0x36606c80e70ddd 0x1fca152c2a5100d 0x9dc3244adb8bb2) (w 0x17ea5b2c5d30b9a 0xc9e1938573121a 0x1f2a5b8cd630fe5 0x213c1488e3b0f1e)))) (q (q (q (w 0x25b434f8d6116ee 0x1c41d81a516e2 0xd8444883271c26 0x76c41387d306b2) (w 0x10dc1d4879b03c2 0x2b6c3ea84dd0856 0x1841da843116ca 0x1fca0edc1bf0c9a)) (q (w 0x2d940f283278bce 0x193403083b50862 0x1ac38a41db83b6 0x7e416382c51c76) (w 0x7960d28e1f101a 0x20ec00382a51c25 0x10dc1c38c3309ba 0x77c3e985fb0856))) (q (q (w 0x10c45b28adb03b6 0x25b43268061076a 0x10342c6857a8e2b 0x13ec61184db0242) (w 0x3a403387f5105e 0x6940f281f901a6 0x213c3ae86fd0e2a 0x1e6c4b685fb0d3e)) (q (w 0x1f541d984370752 0xed42188b6515b6 0x1f4c0df864d00c2 0x2d9458781db03be) (w 0x193403083b50862 0xed45878b6483b7 0x163632680610862 0x12cc20480950171)))))) (q (q (q (q (q (w 0xa942bd409589fe 0x25427784f50242 0x213c3ae829b003e 0x16344b685fb0d3e) (w 0xe1c61987d3034a 0x8bc138842b086e 0x76c2ea864904fa 0x10c45b28adb0faa)) (q (w 0x2563268061076a 0x3ec05cc0671915 0x25b455b821304fb 0x30cc04a8aef060a) (w 0xd1c2158437070e 0x2b6c16781bd04e2 0x1754324822f16ca 0x18421883b503b6))) (q (q (w 0xc9c5b240958c9a 0x193403083b50862 0x102416087d28813 0x2d9456d87d512da) (w 0x193403083b50862 0x2dc2160c095104e 0x2d9404a82c10bca 0x19340308431076a)) (q (w 0x1c19387d2812b 0x2b6c04a883b09ba 0x10c432683b516ca 0xc0417c42c180c2) (w 0x384c20485fb163e 0x25441d868b0582 0x19345b28adb03b6 0x10c41c38c33076a)))) (q (q (q (w 0xd1c030842b086e 0x76e15287f2812b 0x10c41c38c33076a 0xa96030842b086e) (w 0x201a0edc1db12d9 0x1edc54d42c18d22 0x2e247288ca9064f 0x18bc26e83a90f36)) (q (w 0x227a204c095105a 0xc7c16d84d10b5a 0x15c204867b0cf2 0x30bc3e380e90c12) (w 0x1f543fa85a317ae 0x20d4403868d0d1e 0x291c4f48ac1142a 0x2114421884b0dfa))) (q (q (w 0x13743cd869d109e 0x20ec04a882d0c5e 0xc9c3e040958582 0x2545958858863f) (w 0x1842158431086e 0x384c59581da812b 0xe1c61983b5012a 0x18421584370862)) (q (w 0x10dc0908ae2812b 0x76e2bf80610862 0x13f42a58c750fe9 0xed40ed84f509ee) (w 0x201a0edc061012a 0x30cc0ed8e13002a 0x10ac21b8431070e 0x140417a41db80c2))))) (q (q (q (q (w 0x76c03083b5121a 0xbd612589ba83b7 0xa9659582a512d9 0xed427b80fb10f9) (w 0xb0441d884f0e5a 0x2cac4b680610d3e 0x2cbc17a82d88813 0x2b1c35884cf0c6e)) (q (w 0x152c36089e70d86 0xea43cd80e90812 0x2114523884f0dfa 0x2f4c23682c11076) (w 0x10ac21882a51c26 0x285404a8061086e 0x2cac4b6869f1086 0xa963478806812b))) (q (q (w 0x29f204ac0950fea 0x1cb452a813500ce 0x13d4427884d01f6 0xbd62f18cba8583) (w 0x254403868f0179 0x18421b842b0862 0x10262b88062812b 0x33c2259c56d00c5)) (q (w 0x3332258c6d90962 0x32f227ec5a30c12 0x32122c6c5e307c6 0x69449745fb8b46) (w 0xfac320471581ae 0x1f2e0c48ce68c83 0x33ca3e9c3eb1721 0x14fc733483b8b46)))) (q (q (q (w 0x227e1a38a1290b3 0x13ca41dc1a51075 0xf944a0490d8ada 0x91c12282de9377) (w 0x2b6e3428342956f 0x39ba571c2c31bc5 0x304c5154aef8c3e 0x314c1f08012961f)) (q (w 0x10a423a858c963f 0x2e222c6c22b16ca 0x1edc3b58ca90d5e 0x30842e1476b8f6a) (w 0x310c642831e8f6f 0xc9e1938762863f 0x25c2595c1a113ad 0x2f5c3e686570386))) (q (q (w 0x15a45608a15106a 0x29cc3ce87a30ac2 0x2dc614c83550702 0x17da5bbcb330f39) (w 0x17de279811f0232 0x205e3c7881715f5 0x2ecc6748e671cc5 0x39c5a44afb8402)) (q (w 0xfd45b241a7834e 0x3a225bdc3e50bc6 0x4845e24b91861a 0x19ac155864a976b) (w 0x2fae1a2864a979b 0x21a413ac0e304e9 0x9146844bf18316 0x2422605c60f1756)))))))) (q (q (q (q (q (q (q (w 0x30661eb83e5185e 0x308658b848f195d 0x29120e0c2c90381 0x71437f4a458a06) (w 0x1bfe34087610212 0x21725e6cbcd0ce9 0x205e35f8861102e 0x2dfe2a5855516fd)) (q (w 0x1192616c1210635 0x1940ff4465845e 0x1ab2032c5cd0b9e 0x185a0ffc5090bc6) (w 0xd9c17f45cd8946 0x100c34983d08c2f 0x235a1e8c4db08a2 0x28541fc4403988e))) (q (q (w 0x29021fcc62f1582 0xd8408286a11a2e 0x244c1dc8a9488a3 0x2a2422889109483) (w 0x1cb44858a2e98a3 0x314e4228a47109e 0x235c25585f31b71 0x2cd44348dbb11fe)) (q (w 0x13546748067076e 0x1cb45238463026e 0x38c427884518a6 0x398259ac0830ae6) (w 0x1cb452384170b1e 0x1a8c4278845166a 0x38c54489111216 0x2ce42ac858e966b)))) (q (q (q (w 0x398a638c53118bb 0x802657c5770af2 0x20c4828e5b09fe 0x331e3168a9a9987) (w 0x3692665c55b1671 0x33464458ccd820a 0x314a66dc1211115 0xf5c2e04c538a62)) (q (w 0x174a672c67d09de 0x19241f285d904ee 0x13bc04142778c8e 0x282e5058cfa8c8f) (w 0x156452a8c4318a5 0x1a744828901109a 0x20c32384ff09f6 0x191e2a58a891222))) (q (q (w 0x191c629cc131831 0x244434689070106 0x314c04146479512 0x2a24488868d120e) (w 0x816102831298a7 0xd54445812109e9 0x1a7c4218a150d86 0x2444041864718a6)) (q (w 0x254c4d74cf19512 0x2fbc24187690eea 0x33c427f89050b12 0x23ec41789010136) (w 0x213c3d389071216 0x295442289e9148e 0x19dc1a98225109a 0x48435e86af0cf2))))) (q (q (q (q (w 0x285436183551116 0x191c346869f1086 0x26e54489110106 0xbdc70681ed0625) (w 0x170460581bf00ae 0x48404d890917ae 0xd541a986771116 0x1b0c35e8225068e)) (q (w 0x27a45608a15106a 0x1a7c42288431096 0x241c041890b05c6 0x2a2448883770d1a) (w 0x28b4361409b8c8e 0x26c47b83510d3e 0x26e54489110c8e 0x16bc46b83b911dd))) (q (q (w 0x275c4b885e71202 0x19dc35785d1105e 0x89453881bf01f6 0x242c47d82e71666) (w 0x18d431b862d120e 0x20c04d856507ca 0x21144f488f706a2 0x193434f8843142a)) (q (w 0xc4e54489110d1a 0x13fc482854f1919 0x18d448588fb09e2 0x20c04d856507ca) (w 0x295442787a711ee 0x2444326869f109a 0xc4e189854b1512 0x6fc2e885e71699)))) (q (q (q (w 0x1e3c18980fb05da 0x23dc1a8869f109e 0x26c2b283e50c5a 0x2a2448880830c9a) (w 0x16be27f84ee8627 0x484445855b120a 0x193404d856507ca 0x13dc2a583130106)) (q (w 0x26c2b283e50a96 0x1752323c0830c9a 0xd1c17d8273040a 0x24142c4865114ea) (w 0x213452a862d06ee 0xf94189869f0c8e 0x20c326809b0aca 0xf941c98a891222))) (q (q (w 0x20c326809b0aca 0xa5414c81ac840b 0xd545f68a6d0042 0x46c091888b012a) (w 0x191c11282050242 0x211442189e9142a 0x26c31b83130d3e 0x241c041890b11f6)) (q (w 0x26e54489110d1a 0x1284480870319a1 0x23dc27f86d10d1e 0x2a244888083002a) (w 0x23e40418425035b 0x156c228409b8136 0xc4e60b831e840b 0x2402160c3c70581)))))) (q (q (q (q (q (w 0x29f41e4831f8ffa 0x31845ca809500f2 0x314449388f710d2 0x21345608a551832) (w 0x241c041869f1086 0x156c54489110d1a 0x2d7a03cc09b120a 0x152c4848b890cf2)) (q (w 0x314c04184f114a2 0x210c50a8845148e 0x244404d89050d3e 0x168c18943939512) (w 0x242c47d89090aca 0x210c560864d09ba 0x241434f884d14aa 0xc4e34689070136))) (q (q (w 0x25427782c1195d 0x20c1c9811f0232 0x1a7c62980791116 0x2a24488809b120a) (w 0xc4c4804079952e 0x2444041807909f6 0x23ec201411f9512 0x152c27d831e8583)) (q (w 0x20c04d890500f2 0x13da04dca891222 0x13ec480809b03ea 0x2a24488808300f2) (w 0x1e6041811f07ca 0x12ac27f8ce90b2d 0x243c04189051cb6 0xf8461f809b80f2)))) (q (q (q (w 0x14c4517411f8106 0x26c485868f1202 0x295408f808307c2 0x2114426872d148e) (w 0x18e42a5869f109e 0x244404183e51212 0x1a344838b0f1512 0x20c1f2890907ae)) (q (w 0x2a5208fca891222 0x213452a83139672 0xf8404d83938d3a 0x100e54489110106) (w 0x15cc347831f1209 0x2444041811f0806 0xe4a08fc8691512 0xc7e54489110a96))) (q (q (w 0xe4e35c8db311f1 0x33a458f861b035a 0xc7c4828e5b1986 0xf8403c890f115a) (w 0x2444041811f1116 0x156c189431f9512 0x26c34e884d14aa 0x244404183e1063e)) (q (w 0x47e08f888b1512 0x1f0427982c119b5 0x71c48088f70772 0x2c7c46b868f0a1e) (w 0x186c2f983ff192e 0xafc33886730c16 0x22b448588fb0d9e 0x213c396811f095e))))) (q (q (q (q (w 0x168c2e2884513d2 0x1e4487862d0c72 0x1a744218ac11456 0x24241eb868d120e) (w 0x2a24488808307ca 0x13cc5758cda8583 0x1e9c30585b103de 0x171442289e9109e)) (q (w 0x1a744218ac10b46 0x24241eb868d120e 0x23e446b808307ca 0xc4e54489110582) (w 0x90444583711899 0x9fc15682b715d6 0x317c57c42b7915a 0x13ec28789010772))) (q (q (w 0x186c1898c97163e 0x22b448588fb0c16 0x21144f4811f014e 0x23dc31c884d14aa) (w 0xb0447c88d70f8a 0x1a744218ac11456 0x1a3448383e10136 0x243c1f2890907ae)) (q (w 0x2a24488808300f2 0x2bac0f98c8a8627 0x13cc07d81211116 0x20c34e884f0f4e) (w 0x19bc1ff8a891222 0x1f1447b82b70626 0x1e9c08f84af11ae 0x168c2e281bf109e)))) (q (q (q (w 0x28ac03c890f0c5a 0x241c34e88431582 0xf9448483d70d1a 0x23e454489110106) (w 0x36d410b42c18582 0x17cc15e807d0cde 0x171431681bf0582 0x210c4f48ac11456)) (q (w 0x168c1eb869d108a 0x244404183e51212 0x12bc34689071512 0xb0603c890f023e) (w 0xaf42f98c7b042d 0x6fc6c0431380fa 0x10541db85a30626 0x1a3448385f300fa))) (q (q (w 0x12bc1f2890907ae 0x13a403c890f023e 0x2a2448880830582 0x71c15b88f68627) (w 0x210c3d38ac10b8a 0x23e40f4869d109e 0x1e448782bf055a 0x24242d183e707ae)) (q (w 0x2a24488808307ca 0x235c08f868d120e 0x5b457c42ad8626 0x1a3c57589010882) (w 0x32bc58f888b0a1e 0x1e9c456890b11f6 0x8944268a55109e 0x152c34e8843142a))))))) (q (q (q (q (q (q (w 0x353431c863b0582 0x168c1eb86cf11f2 0xf94484868d120e 0x243c54489110106) (w 0x215c5af416d80f2 0x10f434789011cae 0x171431c81c902da 0x291c4f48ac11a9a)) (q (w 0x242c34e88451086 0xf9448485a307ae 0x2444041868d120e 0x5b618988d71512) (w 0x222c2878c451749 0x32bc58f8a410342 0x182c30d8c970b62 0x2854515862d0ce2))) (q (q (w 0x211442189e91582 0xf5c45688fb0d3a 0x20c1f289090b46 0x1a344838a891222) (w 0x1e4487811f095e 0xc4c46b82c10a96 0xe4a0b6c16d055a 0x2c7c258888b0c36)) (q (w 0x396c6618ce90ae6 0xb04274816d120a 0x20c45683e1023e 0x1e44878a891222) (w 0xca446f888a823f 0x26c35c88f90ae6 0x10a430d81ad0a86 0x241403c890f1cb6)))) (q (q (q (w 0x26e54489110106 0x9fc3dc8cc70ce1 0x2b0446f8bed157e 0x243a0b6c69f1086) (w 0x24042938079166a 0x2e320d0c9050a82 0x325c23f83b7016a 0x356c305865d10d2)) (q (w 0x684445835502da 0x21143d389e910ca 0x168c47c869f109e 0x177c46b890917e2) (w 0x15044808cbd0be6 0x398c231857106fa 0x241c26e890b0136 0x12ac661811f0d1a))) (q (q (w 0x1e44878e5b15f6 0x2444041890509fe 0x2c8c36040799512 0x24443fe80788137) (w 0x2a5a05aca971512 0x163a0b6c0790a62 0x2dfc27d890101c6 0x1cb4483890b02da)) (q (w 0x1a744228a47109e 0x1e405a85590d1a 0x2a244888083023e 0x20e2eb864080f3) (w 0x244a05ac11b05f9 0x216203cc8ff00f2 0x2e94515411f8db2 0x686191839e82db))))) (q (q (q (q (w 0x2c120d6c2470701 0x1bf407781c995ce 0xab63fd8a47100a 0x5aa13dc27b0c91) (w 0xade2d18c77009a 0xb0618e8b8f185d 0x2002189c55511a5 0x384481431f9502)) (q (w 0xe4e01483be86e3 0xffe07e81030dd1 0x38403887c91b9d 0x3002201c297034a) (w 0x13a626884cf088e 0x1344340867d19e5 0x15966a7896e8a1f 0x173a2e2c3e91875))) (q (q (w 0x1a3446a427b84f6 0x175e04a88088bab 0x23321f6c3ed1875 0x21c4d2406180c2) (w 0x62c0a94641932a 0x10e6312843882a7 0x2a7456883ef09e9 0x12fe2a084be87df)) (q (w 0x18229ec5410a79 0x15cc5da462590ce 0x113e0c3844e8c8f 0xdf2328c53f17ed) (w 0xda40a1437d89fe 0x5560c381548287 0x26ea1b4c5e90b99 0x140c52845cd89fe)))) (q (q (q (w 0x53624e814c8cdf 0x20c224ec5ff0e99 0xb0c261474d8c02 0xb3611782cc8987) (w 0xd20a5c4dd0295 0xa5c58140358876 0x16f633e85bc8f73 0x20fa3e4c0d7125d)) (q (w 0x1bc0d348098d9e 0x159e5568566834f 0x852418c0e91225 0x341241fc2bb060a) (w 0x2c2230cc6190562 0x4c2eb4859959e 0x1e141e2803490cf 0x19342dc85cd0106))) (q (q (w 0x15cc0bd85f68107 0xf163c284ff0e06 0x1652434c6d31675 0x222e1a88a83052a) (w 0x24d2456c30112b5 0xc5c17447138e26 0x176452948cd8632 0x1bc073813291a7)) (q (w 0x15cc5788b9e91af 0x21c347898c91bf 0x23e65a288f491ef 0x265a47dc56f1639) (w 0x15cc4538689069e 0xd441998ae2869f 0xc64141815691ff 0x2cbc16f829b03fa)))))) (q (q (q (q (q (w 0x1ca45568af70eb6 0x1c45a0812d0e4a 0x10a421e8d2311ea 0x272a141c6871382) (w 0x2efc4c2831987ca 0x1d6c5978e4903f2 0x4b43928729155a 0x348c47a80711682)) (q (w 0x25bc4ea85490866 0x2612141c9970506 0xa0c2cb83fb87f6 0x20c4489818b110a) (w 0x1404277868b132e 0xa0c1fd859e8507 0x18c70b80fb0042 0x235470d84ef09e6))) (q (q (w 0xc1c34485010d5a 0xbf42e481e880c7 0x2cba141c4ed1742 0x1ca4556875b0126) (w 0x2612049c12d0e4a 0xc6c45343fb8bea 0xc2447f892c8637 0x172647a86d7128e)) (q (w 0xebc64b860d0ee9 0x15a42b0879d1016 0x1ca61aa82c107f2 0xf5c27785930075) (w 0x46c45381db0e52 0x23fc4968a9d0242 0x2704544896f13aa 0x108c36b89470d0e)))) (q (q (q (w 0x15fc28483fb0d5a 0xa743ce8aea8b27 0x12b41eb888507f2 0xd5403d84150822) (w 0x48408d88a703b6 0xedc47f892d153a 0x172435684230b26 0x14241fd8a890afe)) (q (w 0x76e47a86d7128e 0x1a244cb89d502c9 0x26140ed8593934e 0x1b4c13d41db91ea) (w 0x365418481df1d52 0xfd447f892d0a12 0x2a2436b89470b26 0x289c5c8427b87f6))) (q (q (w 0x9ec4c24593928e 0x76e47a81db1396 0xd3c496830907dd 0x23d42bf8a510b26) (w 0x76c23b84f31512 0x211c211427b8a02 0xbec35681bf068e 0x108a1f7c30905fa)) (q (w 0x251a160ca270582 0xb04356830d069e 0x9ec4e583ef125a 0x29841eb854b114e) (w 0x15fc28084f509e6 0xfec34389c11512 0x11ca0edc1db11ea 0x23d4344899713aa))))) (q (q (q (q (w 0x282a0edc1db134e 0x206c40c878f10be 0xa74541427b86a2 0x102c22b8cbc8583) (w 0xfbe47f8a88869f 0x1e2c03788190985 0x69401882eb03f2 0x1a1c48989c10586)) (q (w 0xc60ed81c70d16 0x229c486802b0e05 0x3ec0868105134e 0x251c4c285090062) (w 0xae2bf83ef144e 0x269c3bc84b91a8d 0xbd46b18b2107ae 0x35945448b41132e))) (q (q (w 0x76c0f685090d12 0x261401589cb05c6 0xc607089128057 0x291c0998a0109a1) (w 0x13943f687e50e5a 0x269c01d84b907ae 0x12ac07d8121023a 0x1a244cb868b1062)) (q (w 0x261428489db0bde 0x76a17ac02b125a 0x244c21089470806 0x17bc34389c10d16) (w 0xac49689db0a12 0xf5c51a43ef930a 0x149c1a7854b099e 0x22140c388691082)))) (q (q (q (w 0x29844d384b907de 0x1a2c41884ab05ea 0x17bc3438689132e 0xbd64c2850913b6) (w 0x182c6c48d090631 0xd541bd827f1a0a 0x1cac3cf8357134e 0x1dfc3c08aad101e)) (q (w 0x244c25583331b9e 0x1a244cb868b1062 0x108c5a086871382 0xbd445381db0afe) (w 0x24b42848421128e 0x26144ed85ef0056 0xc663d78ab285eb 0xedc20a80670a15))) (q (q (w 0xd5e0d284b90632 0xbd44ea879f075d 0x2efc319817e86f7 0xdec556847b1542) (w 0xef44ea82c70dde 0x178c4e584b90632 0x1ee444284ad06ae 0x1ac4c2896f0a12)) (q (w 0x69417a82991692 0x2ab41bd435783b6 0xd5c38a86ef165e 0x25bc14c8b4900d6) (w 0x69425c8319077a 0x2e9a1abc1db05ea 0xdb43aa8813142a 0x2efc3f181e5068e))))))))) (q (q (q (q (q (q (q (q (w 0xb7c307867b0652 0x27545568af71c3e 0x272c0d281ed12de 0x3ec083831a83cb) (w 0x62c5d889e48637 0xa6c442831b095a 0x7fc0f287570fca 0xd5c4a38a27060e)) (q (w 0x15fc25c8319077a 0x2614284802b125a 0x76c0d282f5134e 0x7fe344899683cb) (w 0x1a1c4e041e583ca 0x28920f2ca8903ca 0x8bc141431b8d36 0x229a141c4f5192a))) (q (q (w 0x1a1c4e08b711902 0xac496896f0c5e 0x76c17a89850a12 0x2dec4c2435783ca) (w 0x24a1bdc2f50c9a 0x2f8c038828f0c1e 0x13b401084a5110a 0xa0c73480fb18ca)) (q (w 0x27042b68571132e 0x18c3448b410d5a 0x251c51383070d0e 0x275418d891306ae) (w 0x24b40f6857f12de 0x19344c285090056 0xdec4e5862f03b6 0x289401882f503ca)))) (q (q (q (w 0x2b044fa402b8d36 0xc642788430f1e 0x371a031c5bf14c5 0xac696409380f6) (w 0x7960dc821c83b7 0x181a0edc1db1d21 0x14c44cb42838a9a 0xbd63778c36851f)) (q (w 0x34f2183c0bf064d 0x214409b431b8b46 0x117c31543578262 0x1d944b4425784ae) (w 0xd5c3d9839286f7 0xd5e3ee8c6d1bb6 0xfbe31981c30b85 0x393a1e6c3cd09b5))) (q (q (w 0x3643b343fb97aa 0x108e03d8cb68807 0x115e36c8189119d 0x79222fc6cf0b01) (w 0x6fc46941e580f6 0x1f1464882ec88e7 0x213c3c78351038e 0x19641248a1088ef)) (q (w 0x38c61c42498caa 0x12e621d8b1e894b 0x1af419b84691b21 0x1bf450a8d1913ce) (w 0x1a8421f884f1086 0x2c1426a86790976 0x29542c187df01de 0x2ad462c44698a62))))) (q (q (q (q (w 0x2e6403c44c3975e 0x1426167837089cb 0x5448e8329116e 0x1bf42848e1e8a17) (w 0x1a344cd869f109e 0x5448e82c311ca 0x153668a8d588a13 0x1ae430e836f112e)) (q (w 0xe8c00a891d117e 0x1606284850b0576 0x6ac509810918fd 0x211458a878f148e) (w 0x3a44cf86a3109e 0x150c05e80df08c6 0x261c2c085270a76 0xe8c1a38015123a))) (q (q (w 0x1a3c284850b0576 0x14ec2a18c5881bf 0x142e19f80788a13 0x1a2c0c0ff19a9) (w 0x11241ab458389ba 0x621abc5b30b62 0x1a204c4b30812 0x262a2c9c4dd0d26)) (q (w 0x2b222dfc68f00aa 0x29a44f845c98d9a 0x1b5e65885d68c67 0xf3238acbad1711) (w 0xb2c0e043cd8a7e 0x269c0ed89968383 0x1d561868a448e53 0x76a3abc68513b5)))) (q (q (q (w 0x2adc62d41db810e 0x1436074850c8eb7 0x3ae16180eb1c8d 0x2d423b2c8c31951) (w 0x292c70f85270d02 0x3a443e8725155a 0x1dfe34287288eeb 0x265c4e0850d1395)) (q (w 0x1a143bf8d63125a 0x1a1447a86871686 0x108428187288a1b 0x2d0c34285ef0a1a) (w 0x20443bf44218d12 0x2d0c210830d0eaa 0x10863ab8a890daa 0x7e2286c01513b5))) (q (q (w 0x1bf42af8a870256 0x3fc084878f0eba 0x37245cd884f06b2 0x1d7a095c1c70d46) (w 0x99431d81cd0a2a 0xc7c46141f986be 0x213c3968c9d0a2b 0x92c19787630d46)) (q (w 0x2b040fc8ad90a8a 0x210c425878f0dfa 0x259c4e686a3109e 0x157e4e382c313b2) (w 0x73436acc350ebd 0x1d561af82650c76 0x8040b38bcf1965 0x21c4c9475789fe)))))) (q (q (q (q (q (w 0x10842af475f8d1e 0x1ebe34789da8abf 0x268c1e2854d1145 0x1843d7899300aa) (w 0x153436889da8a9b 0x13dc2a584688a9b 0x4c407d882f1326 0x15144d182d307ca)) (q (w 0x259c4e6808d15b2 0x1bf4396884d059e 0x27644ed86a1109e 0x26042af854d1362) (w 0x2bf2169c42113b2 0x39120e5c1cb06be 0xb0c50982eb04c6 0x9a629f826888d3))) (q (q (w 0x1e402a86971325 0x151621089d905a6 0x276c19f86d10ead 0xb4c03c85451346) (w 0x1a5c03c45459302 0x15346d289928a9b 0x15140c488a3020a 0x151621089d905a6)) (q (w 0x276a2afc0551345 0x163a3abc9a30ebe 0x291c5608a55190a 0x2114421884d0e5a) (w 0x271c2d186a3109e 0x1a5408c89bd14a2 0x46629880e3139a 0xf9c1ce82071971)))) (q (q (q (w 0x6dc0d885d706de 0x6de030869505c2 0x2f640db833f13b5 0x161208cc9930232) (w 0x295463f848516d2 0x3fc0848701148e 0x36a4422884d01f6 0x3d401086a31262)) (q (w 0x9e207ac0d30a62 0x3342318cd71772 0x271c05380f50b1e 0x1a545288701137a) (w 0x3fc084867d0052 0x4c409b8b470dca 0x210c3968a471582 0x259c4e6884f108a))) (q (q (w 0x4642988be501a6 0x264c4d8807911e2 0xb4c2a287570a9a 0x3ec21089d91302) (w 0x23c408c80d30262 0x213452a884f0e5a 0x1e43ab854d0d42 0x15144d8898105a6)) (q (w 0x2b4a053c42113b2 0x1d8456a858b097a 0x14c40718b470dca 0x2114523884f0e5a) (w 0x169c350884d14aa 0x264c05380cd800e 0x1e43ab84dd0a9a 0x26c421089d905a6))))) (q (q (q (q (w 0x33447840a78a8a 0x10844ec80a70616 0x15144d882d300f2 0x264a066c75709ba) (w 0xc2c47880cd0b26 0x1d5c1698079014e 0x8d2053c5451362 0x42403684bb087e)) (q (w 0x1b9459c858b01fe 0x29540988137168e 0x2114426872d148e 0x14c407186a1109e) (w 0x614440854d1326 0xb4c4b389cd014e 0x10844ec85451362 0x10fc0848234814f))) (q (q (w 0x4dc25e84bb0052 0x1b9459c81310b16 0x1cb429880e3168e 0x29544228a47109e) (w 0x264c066c6a1109a 0x27344c080a709f6 0x26c421089d912ce 0x228a053c7570a8a)) (q (w 0x15144d880a7040a 0x1ff2053c42113b2 0x387c75040f58ab6 0x1f0420e867b0cf2) (w 0x156c2208c1b188e 0x46609881030aa2 0x2d5c21080f513b1 0x157a07ac9b113b6)))) (q (q (q (w 0x2f7a0dbc9d9181a 0x20bc34781e70db6 0x264c3ab836d05ee 0x303c3ab41b7836e) (w 0x1c45ee81e780f2 0x23c40db81851102 0x2c145ab41b793b2 0x276c3af871d018e)) (q (w 0x2f7403680690262 0x3840c2888112ce 0x291c427872d1146 0x27640f386a1108a) (w 0x1b6a0f3c8a31252 0xabc1ce83a50682 0x26c40db81e7192a 0x6de49488a306da))) (q (q (w 0x24a40db81210ead 0x1e441b241b79146 0x1eac35e8e2904d6 0x257c1e085590926) (w 0x14c44e684d51b2e 0x2cbc70f82d90346 0x2c1434086790976 0x213c37e83771d06)) (q (w 0x213452a8843142a 0x23c43508845148e 0x6dc180830500f2 0x29c49489b101ea) (w 0x3d621089d91302 0x3d607a87af1325 0x24a20dbc30100f1 0x17e420a41e78a1a))))))) (q (q (q (q (q (q (w 0xf34713803707ca 0xf2427f84a10a7e 0x81e18082fc840b 0x8d6091811b0bad) (w 0x29e05381e701e9 0x79421180930c55 0xc1415d85f31a0a 0x24e25586d9002a)) (q (w 0x215207ac3451c9d 0x13b400980b98172 0x3ec27f85710ada 0x116c31541e5992a) (w 0x19c42ef83fa83cf 0x12ac36c83951a0a 0x177c1f2803a84f3 0xfd4325867285a7))) (q (q (w 0x33f42a4433f8956 0x10cc1bec57106fa 0xf363258acd0852 0xfee1f0857108fd) (w 0xfdc2008b1b0089 0x4c4868b9301f6 0x187c12b825307f6 0x28c19f83cd0ce2)) (q (w 0x62c1c6833906d6 0x1c0c0068bb70fc6 0xb4c00a80110db2 0x11fe27f80930956) (w 0x9541e6c3cd0ce1 0x5419c836b070a 0x393a1c2c4ab0db2 0x9e41d244938556)))) (q (q (q (w 0x79469b42798db2 0x5436c825503ce 0xe14249827883cb 0x79434a80f484ab) (w 0x4400a87e304aa 0x13fc04984ab05a6 0x17a423f40f58db2 0xdac1c28cad067e)) (q (w 0x4436c80f506ce 0x3d625584ff05a6 0x192c009845b0ce1 0xe2c50b890d0b42) (w 0x1b64178836b0712 0x79625584ff05a6 0xfec00985390d31 0x116c711818b0146))) (q (q (w 0x1c0c006801503ce 0x2e2051c30109fe 0x90430b80fb09da 0xe6c2b680130c3e) (w 0x4432e80a31a6e 0x7a407a81e50db2 0xb4c2f48093001a 0xcfc1e684ab09fe)) (q (w 0x13fc16986d9002a 0x20545f040a38956 0x221205cc9c115ee 0x213c39688f518d6) (w 0x62c03c80930d46 0x28c27f83450746 0x79436c8301002a 0xf841be40a381ea))))) (q (q (q (q (w 0x265a0f2c4290866 0x1a8c427872d1c9a 0x4c42a853f00ce 0x185c2b680fb09da) (w 0x32b4137859f0b42 0x3400880a3072e 0xc0403c82d30126 0x12ac27f81e501ea)) (q (w 0x1e2051c0150db2 0x1c443940f581c2 0x79e15a8aee83cb 0x95600a80a30e51) (w 0x15f20ddc1bb130d 0x9e6328853f08ae 0x1b64214842d04aa 0x177c6be42558146))) (q (q (w 0x389c26d83f1006e 0x3425580130a72 0x250215ac3c90a0a 0xe5c68042f187c6) (w 0x41c4534301871a 0x11406989a71262 0x100412b862b04a6 0xc04339867117a2)) (q (w 0x11e42cf8189024e 0x3425586d919d6 0xad41788093002a 0x229a022c5050792) (w 0x1a8c427872d1c12 0x1f2c00a89a700ce 0xf2415a8045081a 0x11625586d90a0a)))) (q (q (q (w 0x24e2cf851f0b41 0xa4c083c0e91629 0x1143944127930e 0x5421080a304aa) (w 0x543944045814e 0x95e747807884ab 0x229a15ac0151cd1 0x213c396869704ae)) (q (w 0x1b6467380150d46 0x1bec6d442578a0a 0x1a8c427872d0262 0xbc434b80f485e3) (w 0xbc2180c5f305e3 0x3762178c1890316 0x157423e8d4309ae 0xc0417882bb1d36))) (q (q (w 0xad428284ab0db2 0xad412b818b0312 0x77c41f425784aa 0x18ac11782530c96) (w 0xaec2f98e9b1d0e 0x2f22129c6d9002a 0x27b20f1c1e319de 0x136406880fb01c2)) (q (w 0x10dc03f80791afa 0x174c1eb83e90d2e 0x148c2a5862b0462 0x5458481e31bb2) (w 0x12c4219869304a6 0x12ac28286d90a72 0x27845c08cac81a3 0x3446828395072e)))))) (q (q (q (q (q (w 0x115c25585050126 0x1b6429c8dd90a46 0x2f34117862a81a3 0x5458480d10c96) (w 0x1a4c21984ab0db2 0x14e422b84b10602 0x34612a850504ae 0x29c0688015134d)) (q (w 0x2fac1cf40d1808a 0x1a5452786190672 0x78c1fa825283c7 0xaec3128e9b07ea) (w 0x78e36c8015060a 0x46c27583b50815 0xecc20542318246 0x243458f8019003a))) (q (q (w 0x94e27f83f50462 0x104c21d815300fd 0x95e00b84ff1726 0xf8421d81f51219) (w 0x78c12988bd04ae 0x78e27f84ab0db2 0x62c0a980930875 0x3ec486843a8127)) (q (w 0x7c5c68b1707c2 0x213c396809300fe 0x6c00b88a90d3e 0x13d203fc3d509fe) (w 0x13fc1da8b8d04fa 0x2e544868b1e8127 0x620fac4ff0236 0x13fc09184b3142e)))) (q (q (q (w 0x17a42ef809284af 0x94c0fa83b30be6 0x34da049c2570956 0xfd421d8b6b0ada) (w 0x17cc2ef807e84af 0x24c12b81e30bd2 0x12ac36c842101a2 0x209203fc045014e)) (q (w 0x17cc31240938bbe 0x13fc63040d1860a 0x32b430f8bfa83c7 0x10a41b3833906d6) (w 0x34c05c88f484af 0x182c22d869909b6 0xda45be867107ee 0xf5c00a826f19de))) (q (q (w 0x1e417f81bf172a 0x12ac27f82571882 0x78c215811b0db2 0xbec1828a5f0b72) (w 0x78c215811b04ae 0x297c25586d90b72 0x78e00a89ca8173 0x10aa12bc4ff14a2)) (q (w 0x2e412b81230236 0x141413440b994be 0x2e413c825484af 0x11403f8429085a) (w 0x11605386d90842 0x1ae203fc015130a 0x1b3c30e83411166 0xdb4449855b130a))))) (q (q (q (q (w 0x21fa05cc8b90672 0x1adc5f442558242 0x9541928185190e 0x22e4070813700ce) (w 0x25d460780790d9e 0x162c44985550902 0x1cb452a87ad0b0e 0x2e4350884f109a)) (q (w 0x182c6f8426992ee 0x238454686b912f2 0x252445c88e10722 0x21da137c6cf12fa) (w 0x9bc18282bb0342 0x4c409b80fb0092 0x1a84427872d0dfa 0x38405c86cf1172))) (q (q (w 0x9a4293869100f2 0xc1454f40b992ee 0x29c05c89848343 0xd8c54c40b980fe) (w 0x1a5c394426986b6 0x1a5c3fe899684df 0x1e41378c0f193e 0x1e4348807f136a)) (q (w 0x9f6257818e84f3 0x38ca15acb1f09ed 0x694178c2cf1cfe 0x239c4d483019312) (w 0x21c6bb8894864b 0x1a84426812714aa 0xd063d68894867f 0x1eb444481a51135)))) (q (q (q (w 0x213452a80e9162a 0x213452a8341068b 0xdb403f83250d42 0x1a3c13c85270d1a) (w 0x1b3c19c861d0d72 0x9f44044341814e 0x1fc1a085f310ee 0xdb405386cf0172)) (q (w 0x17ec06a8e1e84fb 0x25fc5e98ac70882 0x2b0450a8a550d66 0x1cb43ae86fd13d2) (w 0x2114421884d0b46 0x24c34f882d109e 0x231411e81a50ab6 0x221c46080d11152))) (q (q (w 0x5c45a88c90d1a 0xdb41a3801b0022 0x3545f4827c81ab 0x2e403f80a706d6) (w 0x2e9461540d584f2 0x6a40d284471112 0x2f4c6bd8c7d0636 0x2a4c742811884fb)) (q (w 0x4664ac88e91136 0x182c4f482cf04fa 0x342213ec5270d72 0xffc43e4341834a) (w 0x6943b1888911c6 0xc6c30481a90066 0x1cb46bd85a318fa 0x2b0442289e9109e)))))))) (q (q (q (q (q (w 0x9f408c869f1086 0x182c30e8241062a 0xb3c29386b90d1e 0x1bf439680a70d9e) (w 0x210c50a8845109e 0x46634f884d14aa 0x29543d6834516cd 0x9e434f8119109a)) (q (w 0x1a3436780d50342 0xb8c26e80a1014e 0x21142938a4a84fb 0x262473f86a305e2) (w 0x239c4d481a50d1e 0x2632178c6cf059e 0x149c525868f01d2 0x21342ad8a550b0e))) (q (q (w 0x227447589b7108a 0x1a34178827d0d3e 0x9e436780d50342 0x267213ec0a700fe) (w 0x1a3c19f431591ee 0x285458c81930232 0x46618a869f1086 0x4640c9c7eb1331)) (q (w 0x68413c807f04fa 0x29c34686cf01aa 0x36ec2248e308233 0x21d457f86b31a12) (w 0x9f6472899b0526 0x168c0d287c906ad 0x21c2df88f90aca 0x1cb43ae89e904fa)))) (q (q (q (w 0xc5434f884f108a 0xc6e08a813284fb 0xefc1c9800301ca 0x207441187190f62) (w 0x11242b389530c22 0x69457f86b31a12 0x262c19fc5a313d2 0x149c083435791c6)) (q (w 0x36ec43c81a51496 0x3a4427872d108a 0xd9c63888e886cf 0x291c52a835701d2) (w 0x2114426872d0eba 0x29c36786a3109e 0x32721abc0a102c6 0x133c01984bd0e3a))) (q (q (w 0x11842938b1509aa 0x3514251861b150a 0xdf63518845148e 0xdf400c85790569) (w 0x7a40068047011e 0x8cc4f08617028e 0x13740b186cf05c6 0x117404840478242)) (q (w 0x6740f48259001a 0x1ae42938b1505fe 0x11c65682410c3a 0x6843518121190e) (w 0x321c13e80e30d9e 0x11e36781a10d1a 0x1a3c02383571319 0x321c13e84dd05e2))))) (q (q (q (w 0x9e403f82e30232 0x1a3436780d50342 0x63a023c0a70172 0x32b417d89e102e2) (w 0x1b3c676839f057e 0x261c1b386a0811f 0xafc330827311ca 0xb3c04685df0d9e)) (q (w 0x266c6f989868123 0x5cc2bd411991ca 0x174c17984f70a46 0x2441d1811907ca) (w 0x1ae4347860b0dee 0x177c34686cf0342 0x23e04782cf011a 0x2a14207806717b9))) (q (q (w 0xf9434785470946 0x24629085df0d9e 0x244350868f024d 0x1a344f0808f0a4e) (w 0xb3c04686cf0342 0x60c09081ba811f 0x151c64c818f0a42 0x1a3c25785c5014a)) (q (w 0x18740f386b90cea 0x32b422f82410aba 0x684167808d011e 0x1fc02385df0d9e) (w 0x29c05c80d504f2 0x8f 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,1026920227353051177),(4,418872699906048006),(5,1805979735667294212),(9,119860593524869),(10,139103321989303),(12,119860593524871),(14,119860593524883),(15,657604719426961424),(18,3984960646211910934569),(21,16913473761),(24,13909308940825219350550),(26,557138912068617926376648736870),(29,8560262142083443769477),(31,4665409825786960047547857780129925),(32,51177427936563469212387987540404125700),(33,108312969494662),(34,8301940162809553690736),(35,626455997485998851071620882544),(37,1261029337617039367),(38,13209129821303330324487),(39,53330676457503),(40,8120868872),(42,8120885333),(45,127558852092039),(47,36573769570976976991485972),(48,1966243),(49,945889556972060246200029601814),(50,8781695141205306163377),(60,1474612),(63,1013416031312355440),(65,8892371100951109099721),(66,14228553877),(67,16979255381),(70,139103724535895),(73,1085494517279514710),(74,80273342496881),(75,47522051017484428944849675546907557905),(76,13577312605485356417069),(77,115465550341421858787196990),(80,7181353014),(81,5030634336814560177035646136787065),(83,16107708528),(87,123159597318240),(88,77380587521267887567216724),(89,14647975838708622589956),(90,968375087236694163),(92,900826040628093040),(94,9335034403677772824780),(95,210014103412795),(96,210013029621815),(98,262474118076930293647676858374),(100,130869245464505973024653331),(102,4464589500730231504951),(104,8892235973168259735715),(106,9334921801040757989488),(108,1824004582758588422),(109,1071983720276877513),(110,1531274456545533971),(111,42540427911502140714521446220823183413),(117,3800484176835083935785),(118,5132046386948807711423298992128176),(121,98966181159044),(122,1474581),(123,1787984032748314628),(124,9150490359409638965264),(131,1697907642758242340),(135,1080991469421314214),(136,5838921759),(137,11437373169107428777991),(142,1135007722082852996),(143,72846082639509208333557920),(148,1842020080779714564),(149,36573917216993208154103849),(151,267425577478387965482737369108),(157,1720437186975219763),(161,1139516821147476115),(164,14094924821460748320806),(165,1139509672375427159),(166,9335065931073985847380),(167,1117016417210392696),(168,3136239260595290284082),(169,77379554463065167384551569),(170,8302025743298309906577),(171,4132561606655657517102),(172,193521630584909),(178,92915846799445),(179,9445746393866841956512),(180,6896266878942124191754822730432516),(181,262463237744553761983627837444),(182,7261357684284088501624458577395756),(183,139103254118496),(187,119860593524936),(189,1013429776953188485),(190,762659319474357768217977749508),(191,33249260523574189116170278),(192,139104865665144),(200,4058707070319363219473),(201,139103255052384),(202,131957302001805),(203,115465624137406451385163814),(208,77380144655278989490184361),(211,454910294830161925),(214,1441187619047710765),(215,10773348923201055662084),(219,106115288719412),(222,1026919682631049348),(224,262463237633895815541051154436),(228,102770058298488782059905044),(229,1396146124611772423),(232,10846928735012546469894),(233,10847144907794660253702),(234,9335169517714511872120),(235,6004321182253595113821105285267465),(237,712789),(241,1035951622306848870),(242,954842291477225481),(245,1035927981531652230),(250,68010010372119423368839315),(252,128461577598983638876569647),(255,16913473620),(256,9445872500154771898583),(258,41210936212205936385465825583246409861),(259,869295345544511638),(261,463924093772111927),(274,210013029670971),(277,1121527164602753222),(278,1806001728584532012),(280,4706053883131596377779641322233988),(282,1080982120351064196),(285,14094852765514904248399),(286,1139490979067232343),(287,1819512527936544812),(288,102266259734690),(292,61146779990770190921103793021832724496),(297,4706076166052303528145285402607748),(298,968380035039043743),(299,1013427027905683604),(306,1396146124410445839),(308,262470492037476332793527369759),(310,14906410425567597305911),(311,16913186997),(312,131957436039345),(313,1071984270166909129),(314,66526158069777),(315,8855513641600037798089),(316,869295341517537332),(317,1616852743728062486),(318,626467181525709420576956686389),(321,8276203673190637121831117018202178),(323,3468280652822080643092),(327,138552692973661),(329,8412679160296561352741),(333,1333127614860394513),(337,1482836),(338,117107787350148),(340,869296994543485073),(342,1589824000480477237),(345,16980295843),(347,487330874560826815898086101087275444224004),(352,1441214007528054801),(358,574473094121401951567706710185),(361,72846304000439192561197189),(362,27807507699143586621849612),(366,508963388446498869),(371,1697908740726382630),(375,16979877972),(378,6490633536406537384372883351977988),(384,554661215132856920683875573801),(387,520010941839332877980816897041767218921516),(393,1860180166660776015),(394,139103657705574),(396,30528513261094473681895444),(397,5679763009678207895331547306328070),(398,14093821435703147896863),(399,1261074419808641029),(400,1270082716897075218),(401,626455997522892336470261244054),(402,564568365582207983104929005621),(403,59485184138905808780496886024922054700),(412,869299743725289634),(415,4650108314741321053544779077055030542509350942),(416,13134568225872584024105),(417,139104864895076),(418,933475704591712391976920457269),(420,828762948294140054),(422,6490650879657268016648745269076023),(423,574473095154568256077478568134),(430,270245117116448776),(435,933484170208711464723736338473),(436,9445818459157327061168),(439,869299742987010207),(440,117659824472085),(441,10134429749),(442,18791718965),(445,262470492258846274375257702404),(451,7932757550916841644097),(455,14610298739071461736514),(460,1396161518579933222),(468,80273342496835),(469,1010270297401675909507230244912),(470,4095636590559383044100),(471,14906410425567597305909),(472,216060880781411),(473,887298196832829572),(474,896305396087570564),(477,12544168821175965876229),(479,1459212463857246212),(480,1459221259950268420),(482,633895123882200663186245697695),(485,76472860093845647872565441),(487,10331190109404900433940),(488,66498890031626076663390340),(489,1026937276696404100),(490,1026937276964839556),(493,1540287703718486023),(494,1468220762757849094),(495,15089828501747421814793),(502,1044962121572868231),(503,13208377720165357707305),(505,9445872500154973249752),(506,123709488226505),(508,1860048775423770686),(510,139101106503744),(511,1787965338030366724),(513,262468980437398880948345544710),(516,1013428677844238471),(524,968374535534575763),(526,1720568579890094159),(528,16711688304),(529,70125667467949770584432773),(530,9335065929424383320257),(531,15053020595190753755202),(533,923326993851793540),(535,1441249191900184631),(536,932334193106534532),(538,6247244621162532862840330308976646),(539,986377388634980484),(540,9445872497405053116589),(541,119860593524899),(544,193520556818509),(550,56494056015493839418056449965401620484),(551,8301967182756440096913),(552,66526762164255),(559,626470504780333200254396809376),(562,574473093789347045242962256038),(564,421967749342159459622661977496996930535428),(566,1720437186572705854),(567,633893309312758013987875209375),(569,1040457422434017319),(571,933473892974127109584758169641),(573,11363649248705133256724),(587,1085487370991116421),(588,62569327548896197049720968),(589,77380144799408472492081311),(590,4021840609816753848364),(591,8892371093253319286929),(594,186931808477266),(596,194069977014277),(604,8043748803320638677191),(607,1139534415615606868),(608,188022797295635),(609,42540427871885339374353713846170148950),(610,14351972260597132320786),(612,1842018981268070406),(613,6247705145132758223095811149037572),(614,15237452008780970213426),(625,124825354434387696456892420),(626,869298643609600052),(627,4464571480832150511656),(628,841829452995864751357164568580),(638,13209309965288424874031),(644,9335065932723589333078),(645,139101174472756),(647,102762421292389724458352660),(650,119996218318405065425461271),(654,7084009138749755015208),(660,2271899775857433903283341997129772),(670,1139532216055480416),(678,1744948),(683,8782545821618991665833736719728646),(690,688195),(704,421967749342159459622661963987299036487684),(705,1026938924687958057),(710,5050914272654343878444839620649158),(711,841883855432596268745663037460),(712,841883855432555732500256227348),(714,299613528476544799992709480470),(722,213861857525859),(725,102762421355449467036540948),(727,1013431976379097286),(731,1612356293946564646),(733,262474118076966323544475885574),(734,4169428085852112347175),(735,1139536058171293783),(740,76473450434700799750308045),(742,8892371098751414640836),(746,1876131),(747,131951194325124),(763,8191327264454925869188),(765,13209454080476500992079),(766,1860048775423967270),(771,123323420617485105863835714),(772,1612345298024652847),(777,1639370194458083372),(778,34155880939180379420876841),(786,1044941228771451043),(787,1135039063399366828),(788,9445872508950931841197),(793,544982288182992949),(799,13503521126143398363182),(800,1139547059529613432),(803,1013428127954034847),(804,131957436039342),(805,131407076245678),(808,9445746397715535339721),(809,972895727079120967),(815,1139528367697477686),(823,1121523315238314134),(833,11363649242107861958661),(851,11437445232199360487465),(853,250091696365813768841123405844),(857,1333122117302255623),(874,8620969961437783543790998489710606),(875,72544072545535531374755972),(881,1751936540138848260),(882,186923486978116),(883,1769950938648330244),(884,1787965337157812228),(885,136904701436001),(886,1751958533056086060),(887,1823994134176776196),(888,3318039),(889,1842008532686258180),(890,74960817064825511073480744),(892,2629753),(894,3547445),(895,45633423876103),(896,19948751844240868136501252),(897,77379554463065167451660447),(898,3252489),(899,3318025),(900,3350793),(903,3318029),(904,3350797),(905,963886881375723584),(906,14094924823110016024646),(907,1769972931565568044),(909,3252503),(910,212945636025492529259076435972),(911,6288121434509218049076908448473138),(912,3350807),(915,3449113),(916,16913187028),(917,3514649),(918,3547417),(922,3416349),(924,3547421),(925,228701170204689),(926,3514655),(927,3547423),(929,3219749),(930,102770058275970783923052564),(932,3350821),(934,33854018585804027250196524),(935,3285287),(937,15976758422209103929397),(938,128462463042699176935047215),(940,3449129),(941,51177549730057503375559536530027610128),(942,3547433),(944,153935319212039),(945,1783483730447679532),(946,262472608284849956900170817540),(947,1819512527466643500),(948,1842030525603495980),(949,7748690115536696318428627797114946),(950,23689609224),(953,11807303351597028188180),(954,77380586962747859380019222),(955,14757823148216879308818),(957,2292182186367927534890498210152492),(958,3449141),(959,16711860436),(961,55617339755601603964158039),(962,1040455223679312073),(964,3449143),(967,3547447),(971,139100435415094),(972,68010158000121807321170079),(973,80273342496875),(979,3547457),(980,1531274456545288211),(982,193520556802079),(983,16107872368),(984,3318085),(987,108205871442498523329519714),(990,1013428127148531847),(991,1878068121400131634),(992,14610298737421724516418),(993,32946918338681888840368172),(995,13577312605488041173069),(998,210014103388219),(999,3318111),(1001,1040455223477985487),(1002,1026900988382969956),(1004,9335137996365679403184),(1005,3449173),(1007,3514709),(1011,252559717282696764445979361284),(1012,139103254085716),(1013,139103254085719),(1017,109960961769604),(1018,954843394345042004),(1023,4169459609949858037808),(1024,153935184723973),(1025,864771401797632064),(1027,138548264091780),(1030,10920927384338698674214),(1035,4501501006573151379494),(1036,3481959),(1039,963850593599782998),(1040,1643850149081956356),(1043,819735405523927094),(1044,1333121018260430853),(1046,1035908187637710950),(1047,1040449725718405270),(1048,138550545391637),(1049,12581165902558564524052),(1050,3481969),(1051,1008886589873487968),(1052,1860053722890649650),(1053,31133566403653505653219348),(1054,175934544551967),(1060,66524816048176),(1065,131957435982015),(1066,68010047270111171421732997),(1067,32039670540121858879045636),(1068,633901471333153050184327495877),(1074,175926222905385),(1075,8855419053362740609158),(1079,544968543817842708),(1083,77380587377132908953485472),(1086,153937332576278),(1093,792318199318128296975080546326),(1096,711649014467035166),(1103,1396220891536728086),(1104,13909308957866978517030),(1109,2941237),(1110,7121267470701042122914),(1115,544968543952085012),(1117,175926223011871),(1121,1787965339640979460),(1125,66524816064572),(1126,1396149423549374486),(1131,1261054627659563013),(1135,77379554463065167250063519),(1143,17614319690372888063741565640026431525),(1148,11274977320),(1149,77379554476576516424859807),(1150,66524815990832),(1151,4362526773),(1158,1013430327178879126),(1163,66524815990815),(1176,8120352788),(1189,544997681681383441),(1191,77380144799411771899838671),(1193,1603336999258267693),(1195,2150173131189928875084353894891550),(1199,32040223973969267557703684),(1200,8301791526421677801502),(1201,15369306152),(1202,1531274456545263635),(1206,1116972980930379896),(1208,279807395833728110513388732462),(1215,13135342843908778795013),(1224,1720442135448633391),(1232,66526292385823),(1250,1950091627557322772),(1255,495449840583925815),(1257,544997681681383465),(1263,2398346975799809400854),(1265,2892057),(1268,3416421),(1269,77380144830928721678827695),(1271,1387155418836803634),(1272,1387155418501275701),(1273,3383639),(1275,3383607),(1276,292764214899163144),(1277,279253417023684628),(1278,382840056878374934),(1279,3456759802112509794809503356636015011421011972),(1281,1720442135448969278),(1282,544997684231782462),(1283,11363433067675876753413),(1284,124830151204892793897754711),(1285,115463853249954483406299158),(1286,1720545488266518559),(1287,633897844408075202315341512864),(1289,1396149973036736534),(1290,3383679),(1291,1013428127551529110),(1292,153937332322312),(1293,169328817643570),(1294,169329153187890),(1295,169330361245749),(1296,574474000446768720772995268740),(1297,228705801322558),(1298,1482872),(1300,1134995623226376222),(1301,1612349146651205702),(1304,14610298718178458845228),(1305,9150310206077084893214),(1307,2531613),(1308,2793793),(1309,210014103363639),(1310,549499634189058140),(1311,495449291633590334),(1313,2548021),(1315,3416405),(1316,32038969482772916761436166),(1317,1032519373351505834276999733268),(1318,1044962120432017577),(1320,1040450275608436886),(1321,1044962121573015718),(1322,3514721),(1323,2398355985748044693524),(1324,250083535267882063511752671273),(1325,77380587593332631719485585),(1326,27808430166961558508437516),(1329,14094852763866106617878),(1330,53332018856004),(1331,3407993),(1333,66526158282805),(1335,8191327264457543114887),(1336,1720442134173589559),(1337,495447640419844144),(1338,66524816064560),(1339,34155880939183128199897108),(1340,2629943),(1341,1657386791655301168),(1343,544965795038658580),(1345,175926222970928),(1347,1387138925356941332),(1348,2039860),(1349,210014103388211),(1351,139104864895060),(1352,16979525716),(1353,77380587498732843845845076),(1356,262470492037476332793191841836),(1357,108210888628097960200814670),(1361,414377899525849108),(1362,210014908588079),(1363,193520556703775),(1364,1720437186975481918),(1365,8560262140434176327816),(1366,3416373),(1367,9445872508950931939516),(1368,2793781),(1369,25692699239112873404039188),(1371,1387137825576951828),(1372,70124818818631641123307656),(1373,1837514832556367876),(1374,118210788769887),(1375,1819512527936528430),(1376,3383655),(1377,15385071001762416197637),(1378,819747495520755752),(1379,210013029646387),(1381,1531270607113969684),(1385,3689713644246086500356),(1386,18790817797),(1387,2287643992258964013076),(1389,16979525732),(1390,292766964819337236),(1391,1396151622304153638),(1392,292764215704682534),(1394,1819512527668027438),(1396,51177428023221085609379972055941824516),(1397,175926222913567),(1398,1400686561704026167),(1401,14906410421716555104297),(1402,1387141674270367780),(1403,15385071001762416369684),(1406,1396149973036736550),(1407,13134545706772720951337),(1408,1396151622304178214),(1410,1531277205324841013),(1411,136900472635432),(1413,1441214007528054825),(1414,986407080079646870),(1416,1585329197751713809),(1417,1531274456545517588),(1418,13909259409475521249300),(1423,8043748802220925706402),(1424,1387155418165714980),(1426,141303419248704),(1427,170427993702431),(1428,1261030437128667143),(1429,484580867889622867328777785284236453191721),(1430,102770058244436240212721684),(1431,1387155418031472676),(1432,46732935602207),(1435,11437445230550092947487),(1436,193520556818517),(1438,1134993973220663349),(1439,170427993604127),(1441,2040008),(1444,216195324518236168),(1445,13577312605486698831920),(1447,15089914069593136472110),(1448,414377900465373204),(1449,544961945942654984),(1450,10920711204958843764741),(1452,292768063860949012),(1453,1396151622304055327),(1454,1657386792527462447),(1456,18790916104),(1457,1396146124611698710),(1458,1080991469421576390),(1462,138555176984789),(1463,1396146124611772457),(1465,2398355982998929981462),(1466,8892235968219517862033),(1467,1445707161794961430),(1468,1603340847750209572),(1473,1612349146651058246),(1474,107602810147447198309589033),(1475,1387164214124494853),(1476,1720442135448969310),(1477,77378373745326614956466321),(1481,1013430327178879174),(1482,972895730301067411),(1483,175926222889001),(1485,4464575966839457521686),(1486,1612350795918393382),(1487,77379554463065167451390111),(1489,131957435981998),(1490,33551491928950896100589612),(1492,569521335107890976603534786613),(1493,1657386792527913008),(1495,77380587521266241387438240),(1497,77380144799408473029337248),(1501,1040435979876753583),(1502,169337474703413),(1503,2150190453584401461496005454520324),(1504,126039962567322489535766569),(1505,7932964725840985636894),(1506,1013431976379195542),(1507,846777897163235461),(1509,16979419220),(1511,77380587521266241387331744),(1513,210013231210558),(1515,1612349146651205670),(1517,70126220906302428157116551),(1520,1612345298226036774),(1523,77379997225459182223335584),(1524,1139516821281816738),(1526,66524815949855),(1527,123314603042287727034376258),(1529,1720437186975457367),(1530,13208364209366676987945),(1532,1441214007528095785),(1534,66527634972710),(1535,139103723774005),(1536,3689691126247949647876),(1537,32946918338680239438708780),(1538,1720568578346590287),(1539,53332421550142),(1540,170428463505427),(1541,13578406981846893895725),(1542,968380035106267295),(1543,968380035039142047),(1544,1139542663026540716),(1545,2941049),(1546,23623114843),(1547,193520556793941),(1549,153937332396051),(1550,3579091739247865479188),(1551,123323420617485105863729218),(1552,4169401061502011752465),(1553,1040453574143418569),(1554,1612350795918647334),(1555,999917878961954975),(1556,13208332681418425950249),(1558,1121514517668749471),(1559,1612350795918647366),(1560,886440029462153668466274345061),(1561,981897982156210240),(1562,1720545485649223727),(1566,13208377720165357772847),(1568,869299193969549462),(1569,1585329197751640141),(1571,14647975849154721423391),(1572,1396149973036711967),(1573,1720442132025958439),(1574,968378385771577503),(1575,1720435537103675423),(1578,14905446628855839596585),(1579,1085495069048758447),(1582,7140250064340820585500927364603924),(1584,972895730502393991),(1585,18611342099260499994968268330653261830),(1587,1117009263874285661),(1588,1040453574210543817),(1589,153935184994321),(1590,3099395315889445421062),(1591,1612345298024325127),(1592,871612556682229075378531115028),(1593,292768064666255380),(1594,53332622876734),(1596,153937332477957),(1598,544994935452770340),(1599,6896281739058667973788143892611076),(1601,202326246514768),(1602,13209454080476299665487),(1603,77380144655278989489987729),(1604,252559716987521837668862337028),(1607,1157564208629350464),(1609,70126220906306276918108296),(1611,1603340847884836932),(1613,153937466810421),(1614,8120606742),(1615,138549069095007),(1616,2941239),(1617,7748667835336219674007357377331230),(1618,1616826354777866278),(1619,14942340134597927993410),(1620,14610298741271156064322),(1621,1585320400853245969),(1626,13134568224772871299149),(1627,70125667467949770584162437),(1628,574473094970082794893887996036),(1629,8560329690579020873862),(1630,574473094970082798742581878982),(1631,3579091739247865643028),(1632,65289669010057028514799751),(1634,13577312604388663336997),(1636,963857187447693335),(1637,193520556744735),(1638,66526158184479),(1639,1396151622304153631),(1641,11437445232199360462895),(1642,421967749342159459622661963987299036446724),(1644,277330607474187983474303238160),(1646,1531279404817883141),(1647,16980181112),(1648,66526963794000),(1649,66524144721940),(1650,108207052182773762571952211),(1654,76473450290564718738555040),(1658,1121527164670107745),(1659,1387164214594281513),(1660,1040449724912836774),(1661,1720442135247331383),(1662,1013431976379195590),(1667,86441664509200697687007254),(1668,1603340847884836900),(1670,1531276106215890964),(1672,4464575992129231691817),(1675,554009278781251606),(1676,1387141674270367764),(1677,1396151622304153622),(1678,270245118055989268),(1679,247607956756593339174916005894),(1680,53332018757654),(1682,18790916118),(1683,1441187618577842207),(1689,67),(1691,77380144799411771899830473),(1692,3579051193655737417783),(1693,66526963736644),(1695,76473450434700800018350225),(1698,186922681524277),(1700,972895730300788883),(1708,170427993727007),(1710,9187518998432538239112),(1711,28412044404934394966654998),(1712,4464566959640202780692),(1713,9187518998432269648040),(1715,12080816263),(1716,1616828004045307942),(1717,1387144422915194900),(1719,1139534415481462938),(1720,1441187618913443888),(1721,1396151622304178198),(1722,66524480462901),(1726,72846340934460285912645768),(1727,1612380482732572742),(1731,65289853509024612403519621),(1732,586853704731496090487578239174),(1735,981901280825409620),(1736,262470492037476332793527459884),(1737,886453927976544622506294968326),(1739,1585320401323008069),(1746,8120868886),(1748,8120336392),(1749,9194905620),(1753,103911969529887),(1755,3579082728198776283156),(1757,153934379515921),(1759,1540284404713701431),(1760,1720497661390233703),(1764,544969643463712806),(1766,11363487112520941248532),(1767,11363649248705133223956),(1771,1261055728110698504),(1775,13134590742771008118852),(1778,110025384171170425272369220),(1781,1585320401255948368),(1782,1657386790648406055),(1784,4464598510126361813012),(1786,7464206541841843005539712053641282),(1788,999917878961758355),(1791,210014103625815),(1792,1720563081526566943),(1793,14093857468346309992470),(1794,1328598175166021636),(1795,1387155418501308469),(1798,262460819745340580137078677510),(1806,77380587593332633129058480),(1807,11363649242107862130708),(1808,8560118009301034123397),(1809,9445800424966601416864),(1811,66498890031625530464845957),(1815,66526292402196),(1820,1860038328989442086),(1828,1387137825308483604),(1829,262463237744594295481530769412),(1830,1261054628464869384),(1832,1720442134777831503),(1833,153935184994309),(1834,68010194889106355112902815),(1835,13134536697925339521029),(1836,1585329197751697425),(1839,1319609671501783044),(1844,138553096519884),(1846,69823436013043914066395305),(1849,981897982156013608),(1850,348489191426497603892315798599155198771376),(1854,14905446628856040955950),(1855,1008905279020638229),(1856,13209003790337181524038),(1857,1080962874132307989),(1863,153937466794015),(1865,7121262956101197283358),(1866,860288145685758111),(1868,72845750530553640209686664),(1871,633901771793504323591621427362),(1874,544997681681326127),(1876,1040435979876753577)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2695665 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x37c2047c5df18ad 0xb3c472899b06e2 0x226c19f889c8123 0x21141a287ad1112) (w 0x2954427875d0e5a 0x26aa052c6a3109a 0x29447389a90682 0x466351884513d2)) (q (w 0xb3c0a5852705c6 0xc02093c27900fe 0x29447389a90a7a 0x49c30586710c8a) (w 0xb8c25781850296 0x23c13c82cf00fe 0x3540d080b90556 0x29629380a70d9e))) (q (q (w 0x23a2093c36703c9 0x49e09388e318ba 0x21343968a4714aa 0x1a8c6d4884f108a) (w 0x28434780f5064a 0x149c052827d09ba 0x9e4167807f05c6 0x11c11c845f011e)) (q (w 0x1a3436780d50342 0x36a2052c0a70172 0x321c34780f5024e 0x161c2aa80a10232) (w 0x1cb4167807f05c6 0x213452a8a47109e 0x1ae430586a3108a 0x2e4346808f014a)))) (q (q (q (w 0x1b3c06a81a1008e 0xdea07ac279014e 0x14cc2958033190a 0x31f42d18c970a62) (w 0x23b446e88eb11d2 0x210c560884513d2 0x466351884d14aa 0x4645e085311525)) (q (w 0x9e4351884501ea 0x3540d08047011e 0x1ae430580b90d1a 0x2ea405386cf014a) (w 0x23c13c81a100fe 0x2e434680d5008e 0x1b3c05286b90c16 0x1242ab4047814e))) (q (q (w 0x38464e884f1b52 0x25644dc88e90d3e 0x213c37e8cf6811f 0x1344bf8ae8814b) (w 0x237447585a301c2 0x27a456080a511da 0x2114421872d0dfa 0xca404786a3109e)) (q (w 0x242047cbe904b6 0x19b42e8860b07ca 0x177c32181e1011a 0xaac36782cf011e) (w 0x16fc4cd408f97d2 0x11c04780b88123 0x23e3468279014e 0x303408b84370179))))) (q (q (q (q (w 0x1d41b4818f0d1e 0x27ac1668b751c42 0x21dc19181d91572 0xaac04783050be6) (w 0x1fc0238be90676 0x1b3c13c82cf0172 0x35c0044047814e 0x1acc57f87ad1262)) (q (w 0x221c3ae89e914aa 0x213c422884d01f6 0x1a7c17f8c4d118e 0x8f40d288bf0126) (w 0x230406888a9118a 0x4400b819b0d1a 0x29c06a80470036 0x2613c80b900fe))) (q (q (w 0x11e38b879306c9 0x246428385030cbd 0x2961958e06811f 0x2e64328e7d15e5) (w 0x13d2046c08d12e9 0x140410040d185e6 0xac4da40d58d92 0x293442985ce81eb)) (q (w 0x77c18485e505f2 0x247208cc92d022f 0x329c1d7412782ca 0x45c04781188297) (w 0x4661f2858c811f 0x246c2c683e5024d 0x23c49285e50d12 0x45c48c81170d0e)))) (q (q (q (w 0x45e342892c811f 0x2eea093c6850055 0x8d436b416586d6 0x178c281811882e7) (w 0x60e34487288233 0x2c1c263811911c1 0x1e2047c08f0d0e 0x19bc5a14007800e)) (q (w 0x24cc02788928343 0x4663448118809f 0x4842c1804f00f1 0x1a1c08c81170342) (w 0x1dd44b9404f811e 0x3ec34486cb12f2 0x1a1c0478119130a 0x684027868b00f2))) (q (q (w 0xcac1a58a58809f 0x1a243bf408f858a 0x26d2027c04f0233 0x38453b41a18d0a) (w 0x13c0d041bb8666 0x1a1407a404f824e 0x68437580d08343 0xf9435685d3022e)) (q (w 0x46402785dd0a06 0x2612068c685130a 0x1b1c4c2408d811a 0x294208cc04f01a2) (w 0x24c11841e18462 0x1ca426e8a5105a6 0x1a243548cf50cc6 0x45c0d085dd0232)))))) (q (q (q (q (q (w 0x13e02780d10d8e 0x2e8c13885cb08c9 0x70417640d196ca 0x2f208bcd3305d2) (w 0x4c00c801d070e 0x2f6a08cc5430a82 0xb8c6b141c180b6 0x122447741e5809e)) (q (w 0x25c433b865b0b62 0x20d45e98a710182 0x18dc31a8a1513d2 0x1e743cf87a30c02) (w 0xa64699838114e6 0x5ec01d41e786a2 0x128424a8c3282f7 0x8c60868cc883d3))) (q (q (w 0x16e1f4805b0821 0x2de2119c01910cd 0x286417481f10c1e 0x8e607d8b73022e) (w 0x28fa119c01d0465 0x8f665487c10c6a 0x96649a8087126d 0x1a0433c8aed05d1)) (q (w 0x3024374427986a2 0x1ca4281898484fb 0x31e426480b28557 0x1e2059cd330ec2) (w 0x2db415542b58d22 0xafe6ac88968557 0x1682166c32b14ad 0x62c0a9814d097e)))) (q (q (q (w 0x54e0c488de829b 0x178c11586631979 0x341ea805a85e3 0x1ab417884b6801b) (w 0x11d42e9820300fa 0x3465d822b197a 0x13c17186870d12 0x15dc092405b8bc6)) (q (w 0x4c3bf8a5109de 0x11d402d8cb9001e 0x13c171822b197a 0x178c3438689001a) (w 0x341f28728801b 0x27e2006c6850d12 0x35740df80fb00ce 0x1a243bf8cf914a2))) (q (q (w 0x1a144a3800d009e 0x16c6b1818280b7 0x13e342804f05c6 0x1a2434281e50e51) (w 0xc340688cf480b7 0x13c210864d00b6 0x1a1454482cf01ea 0x3421486870bc6)) (q (w 0x8ca006c6850056 0xaac006402b8942 0x3962006cb430d0a 0x312027cdbb13c6) (w 0x1c8c4fb82eb04c6 0x1406b89fb0262 0x15cc4cd40058586 0x304435c405b9136))))) (q (q (q (q (w 0x47c24d8e7281a3 0xddc444896111f6 0x60e34288f4823f 0x100a0f2c6791479) (w 0x47a0e7c1cd039e 0x15447185050222 0x11446c86d911ca 0x4460c188f30c9a)) (q (w 0x47e0c18da511e5 0x23e2101c68f11e9 0x11446c8105023e 0x22240c188f30c9a) (w 0x1b6425584ff0e06 0x365c2c840458222 0x23b407186e50a62 0x23b446e80cc8223))) (q (q (w 0x60c479804511ce 0x236400488f4808b 0x60c479864d008a 0x16ac597404591f2) (w 0x213c37e867f0cfa 0x47e0748845148e 0x8ae2ac811111c5 0x1f04155c3ff1a49)) (q (w 0xbce074859085e3 0x210c3c78a151415 0x1722180c351109e 0x20f44444323894e) (w 0x18dc5528658864b 0xcfe5e589d48677 0xad21a0c6cf0c51 0x1a94427872d1936)))) (q (q (q (w 0xd5e1268baa868b 0x1e21b3c0e10ee5 0xcf403c41b18362 0xb861708078867b) (w 0x1e21b4c69500f1 0xc0c03c430b8616 0xc4616783108607 0x6f2187c2cf061d)) (q (w 0x289403c41bd859e 0xdc65e3807886d7 0x1e2151c2a300f1 0x303c03c437b9882) (w 0x216167808486fb 0x3a0a1c2c2cf1cfd 0xb3c0794387859e 0xe26167883081e7))) (q (q (w 0x1e21c5c2cf1acd 0x9bc03c438d915a 0x236167808c84df 0x1a0a03cc20700f1) (w 0x2cb2103c3bd1596 0x24c2167c029004e 0x8c64d2891d0462 0xe464ca800d1319)) (q (w 0x2ca2118c0e30461 0x42417443938212 0x2441dc8c7f1b22 0x92c01984bb0d1a) (w 0x2c544f884d5099e 0x118c15a82c301de 0x25444cf85270a12 0x291c42786fd0f1e))))))) (q (q (q (q (q (q (w 0x261c32f86a1108a 0x15d415f4091802a 0x2672077c4950b3a 0x9c41068bab00ca) (w 0x11bc14983a304fe 0x22fc21c862106de 0x1ae430589a3002a 0xd1c38f40658da2)) (q (w 0x94420284070526 0x3442ce868d1c46 0x130c03280bd0ade 0xca40ce88970d72) (w 0x1bf43198b211ab2 0x3bc161884b106a 0x1a84427878f0122 0x5406f865f130e))) (q (q (w 0x1964ba82b50da2 0x5403281890461 0x2a6a032c9870d36 0x9a2048c5a30c5e) (w 0x255a06fc5690ac2 0x19439440ef9a1a 0xbac5b78e4a841b 0x19f42e142318586)) (q (w 0x3945034269899e 0x2bf41ac82308527 0x269a118c1a3033e 0xa2457042bf8d0a) (w 0x125401542e9839a 0xbae27f8c928057 0x17f21caca7916b5 0x1a3c4e043978aaa)))) (q (q (q (w 0x1a3c4a3439b8d26 0x1fc6098c2e874b 0x1a4c4ee89c11396 0xf941eb86890d1e) (w 0xf3612b84ff1a92 0x13fc7138b930055 0xf9461789ca87c3 0x210c56083e107ae)) (q (w 0x270403f80a30d3e 0x318434989dd100e 0x28e00a868909fe 0x28c00d83cd03e9) (w 0x7d614388a48147 0x1a3c3238917114d 0x277405183a50a9a 0x8ca051c68f0d12))) (q (q (w 0x272a01ac0350c9a 0xd43c283a58d1e 0x1642eb403587ea 0xf941f080cb081a) (w 0x95c1d285cd105e 0x13fc01a84a10786 0xf9c66084f4806b 0x944187803e80b3)) (q (w 0x39543138189045e 0xf4102812508c2 0x28c34980cb0bae 0x95c34780350b72) (w 0xf0c02c854d0d12 0x1c5201fc4ff0942 0x1a7c4218ac1142a 0xf5c4ed805993ba))))) (q (q (q (q (w 0xfc5e284f50a96 0x13fc344868f006a 0x4f440c816c807f 0x357c3c581a9027e) (w 0xd846ac810515ae 0x34cc49682c3114e 0x13d471380f2827b 0x10543328460827f)) (q (w 0x2f140798037007a 0x4f42b980378ca2 0x10f4051813f07ae 0xe6c069854d0d1e) (w 0x13fc25083c3007e 0xda01ec03504ae 0x153401f803d0a96 0x13fc25083c304ae))) (q (q (w 0x5c42928012806f 0xdc1fa8bc501e6 0x11a467280c8807b 0x2a1c466824b0d76) (w 0x152c16188b71426 0x2b0442786fd0f1e 0x20d4641892d1086 0x4e44ee869f1096)) (q (w 0x4c24084ab0a4a 0x166434780210d12 0x2f1401e80fb01e6 0x28c69984ff07ea) (w 0x152c0698037006a 0x32c09240218a9a 0x842a6838b178a 0x13d2010c0a30a96)))) (q (q (q (w 0x1024092890d0972 0xdc05184ff07ea 0x285c486801c807f 0x28e01b84ff0196) (w 0x12ac02c80a70db9 0xf434485990b36 0x33f41eb854d0d1e 0x84051803f0ae6)) (q (w 0xa92010c03509fe 0x8420484db0792 0x1492010c4ff006e 0x742b684f3019e) (w 0x13fc01b83f50042 0xd605389428043 0x39a201bc3f50465 0x150429c853f07ea))) (q (q (w 0x150c58f40218042 0x1b64381403d8a76 0xe4201fc4ff0956 0x1f4a02cc987068a) (w 0xcdc04b40a389fe 0x1e34556873d1a32 0x263c0708d590f0e 0xad41b08105129a)) (q (w 0x10f425085970a96 0x21cc05184bf1b1e 0xf143c28895029a 0x263436888bd09fe) (w 0x11043e0405980b2 0xff204bc0e50dd2 0x1a3c32f80a3802a 0x24b2053c4dd0fd6)))))) (q (q (q (q (q (w 0x26d445389a70c8e 0x28c3cb40c9932e 0x1f0a051c0c90fd2 0x37fc32b86590476) (w 0x27cc50a8835101a 0x213c421884b0eba 0x159447c854d0d42 0x32605180a7132e)) (q (w 0x300c5eb8ea91395 0x195c32c823b0886 0x2b0450a88351bfe 0x1a84421884b13e6) (w 0x251c2b280c9060a 0x1fc05180a7125a 0x29c4968947136a 0x13fc4c240a78146))) (q (q (w 0x484394857309e6 0x1ca44da88a7125a 0xc4415a40c9898e 0x22bc7498be90742) (w 0x32e34d80150da2 0x1ac26884bd0dc5 0x208c3d883c1070a 0x68c2218613103a)) (q (w 0x7ec0fb86570cb2 0x1d745238835101a 0x1a7c42788451096 0x239c090837b0012) (w 0x25544cc8899123e 0x247a065c1db0196 0x33e4cc889904aa 0x59c5d783f30465)))) (q (q (q (w 0xe8c15d891909fe 0x22bc749857317d2 0x19400a86d1111a 0x76c26380cb019e) (w 0x13ca032c0a70192 0x15cc090893309fe 0x223c48a82591272 0x29c26380c900ca)) (q (w 0xd7c12f826304d6 0x96c10f835306c6 0x2e7449e4065868e 0x1a053c3d707ca) (w 0x361c2ec893510fa 0x295455384810076 0x213c426886d0e5a 0x2f0c2ad86a51842))) (q (q (w 0x3ec26e82e3046a 0x369449a40c99286 0x3ec06489390042 0x1db455340c991b6) (w 0x12ac436893900e2 0x3241698481095e 0x48c08d8bc31006 0x1c646d80fb05c6)) (q (w 0x108c5ca80751441 0x179c27f81e91556 0x15b461988b107ca 0x245203ac9330ae2) (w 0x1e3c50a8075141a 0x152c34e884f1086 0x344a28573111e 0x13fc0388a5080eb))))) (q (q (q (q (w 0x24cc006894507ca 0x223c03a8451122a 0x344a2854b0ae6 0x1d61f285ae80e3) (w 0x29a064c0711266 0x250c34f88431582 0x29e1f2893d038e 0x2cfc447857309dd)) (q (w 0x213c3c784ff038e 0x2c9469b40cb8d46 0x223c2528573014e 0xc461481050cfa) (w 0x291c56080cb07ae 0x24d435188451086 0x1d12018c1c70042 0x1682053caad148e))) (q (q (w 0x1d32065cbb303aa 0x1ac5a940cf8ad2 0x19ec6b485b68237 0x205c40c85b6824b) (w 0xd44580862f0f16 0x71c1a88816827b 0x99c1358dc8827f 0xcbc19b8e4a829b)) (q (w 0x36fc03184e282cf 0x27cc2aa810d1c72 0x1622031c0e5142a 0x36a4189844118c6) (w 0x13044268a55182a 0x1a8442189f30aaa 0x2b045c184e082db 0x154c31883d913e6)))) (q (q (q (w 0x27cc2aa8a6282e3 0x4a430341a3942a 0x7c45df82da83d3 0xd1c6268ac4840b) (w 0xc7436181bf1112 0x1a7c4218a150bfa 0x15c706422f8c5e 0x8ee1228af480af)) (q (w 0x16da122c2f112ad 0x2b04317833b1bda 0x212c41a8843142a 0x6b60d688ca84ab) (w 0x1c5c33b87b51535 0x16da12bc7cd0d7e 0x34da12ccaa504ba 0x80c115425d8d9a))) (q (q (w 0x98e1998adc8457 0x14e57e80531425 0x8ae52a822b1671 0x9ae26a843f0b21) (w 0x18bc33c8dc119c9 0x3c6078820685a7 0x81e10181db11c5 0x172435c85730649)) (q (w 0x80473985430c36 0x3ec3d38a1711ea 0x38c3508931109e 0x239427f820311c6) (w 0x11446d84ab040e 0x116470818311e6 0x213c426872d0455 0x239c10188e30457)))))))) (q (q (q (q (q (q (q (w 0x60c47986a1008a 0x60c53388f2808b 0xbc4523804485e3 0x11436688f4808b) (w 0x23cc11586a0808b 0x239c1788a470306 0x11610188e3008a 0x1cb45238a550221)) (q (w 0x213c422884d0906 0x238c29886a519c2 0x23c40c188f30406 0x11ac1834111808a) (w 0x302c27e8c2f0c5e 0x23a447685a3045e 0x23c410388e512c6 0x27a442787a7008a))) (q (q (w 0x210c50a8ac1108a 0x60c479884b106a 0x3ec52888ea8457 0x238c07181310456) (w 0x44447384ff0406 0x213c396820711ca 0x4460c188f30d4a 0x238208cc53b0231)) (q (w 0x338c44441118222 0x80446c802b0e06 0x239c368801509fe 0x23d447080e318e2) (w 0x21343968a4714aa 0x236c34f884f108a 0x60c47980450222 0x258c474820711ca)))) (q (q (q (w 0x116476820311c6 0x832088c543155d 0x1e1a0c1c4c7010e 0x28cc4df8d5915ee) (w 0x19c15a80e91b52 0x39b402c840d008a 0x15fc00685b907ca 0x1284305802106ee)) (q (w 0x13fc5d784590c42 0x1a142fc40598da2 0x27dc44f839e8407 0x3ec09687230d6a) (w 0x83c15a80e109ea 0x103403382030422 0x128422c80211b12 0x16430d86d109fe))) (q (q (w 0x1c5444e42038c42 0x1e3c5608a151ab2 0x81e34f884f1086 0xd846248ca11861) (w 0xb0c1038a33137e 0x54c2bf8127056a 0x186c01a8621175e 0x150c2cb854b06ee)) (q (w 0x16436884a109fe 0x166212820307ae 0x27c41b08a431891 0x80e16189951466) (w 0x27dc6ac86331129 0x3841018d190ef2 0x1ae4194850b0d0a 0xf2c0a98543175e))))) (q (q (q (q (w 0x8427f805907ea 0x16636883770afe 0x80e02c83450419 0x16410186850c81) (w 0x80e4c180598d1e 0x337a103c2311641 0x14642b5420d80b2 0x27fc1c78c7e841f)) (q (w 0x12416780ff1186 0x291c1978da9193a 0x2114125878f0dfa 0x1a8c4378a7f109e) (w 0x25f423182c31a66 0x1644b980e9041a 0xafc4d2420d8d1e 0x8ae59889948423))) (q (q (w 0x80e32684210405 0x150c30d8bbd0d71 0x1a8c42786fd0da2 0x356444a422f8406) (w 0x224a058cd8f0162 0x3a402c82f199c6 0x14ec0bb43078406 0x66c0408216861f)) (q (w 0xc441b78011002e 0x199c33483a70746 0xd0435c859d1a7e 0xc1c0c48573061e) (w 0x27c45908329033a 0x83402c86d105c6 0x1a8c42786fd0d36 0x8bc05881830406)))) (q (q (q (w 0x1b44351884f0f1e 0x2063478203041a 0x1a14347822b1149 0x3540a982328407) (w 0x10da06ac6d10a02 0x13dc05b805d00ee 0x654507817502f2 0x51403081470552)) (q (w 0x80c06a898280bb 0x186040820d00b2 0xe9c25a805d0621 0x338c44d81890b3a) (w 0x1ae4068862304a2 0x8cc29d856d1ade 0x20410686d105c6 0x27c419480e90d36))) (q (q (w 0x164351884f0dfa 0x6242ce407780c2 0x11546ac805b1136 0x1dc2a186b90c42) (w 0xca43c784dd0da2 0x1a8c42786fd13e2 0x2f9c35c405b80c2 0x17425a40778a86)) (q (w 0x14ec6b786b90b3a 0x6242b980770466 0x3a4178405d8da2 0x169c70f804500ba) (w 0x3a44f8832900b6 0x1bf4040820d0586 0x18402c86a3109e 0x1dc1948d7480b7)))))) (q (q (q (q (q (w 0x356444a81890ae6 0x213c3c7805b0162 0x83436880610d46 0x60c108405b8d1e) (w 0x1a3c4b9805b010e 0x2aea02cc2b500b2 0xa4306805b8de6 0x2bf202ec5b30b62)) (q (w 0xd7c4fb8a151896 0x394c37780b880c3 0x21e1618a1c80ef 0x2c607f81090dc5) (w 0x2de072806f06b9 0x2acc5d28bd70781 0xa340f987b10a5e 0xb1c3d484bd0696))) (q (q (w 0xdfc1c180b9182e 0xd7403580b700ee 0x29543ef87791582 0x1cac0988aad0f3e) (w 0x1d9203bc2df0f02 0x2de63983b9077a 0x2e602c80151239 0x1642068c1e5197d)) (q (w 0x1e7c3d08a470e4e 0x122424180d10296 0x3a468e40d58ffe 0x4540018072828b) (w 0x52e10e8044828f 0x2a1a0a9c2190089 0xed474c41758dfa 0x1f320bcc5d70766)))) (q (q (q (w 0x15844b84183862e 0x1af42d883650ad2 0x19fc16182d10d7e 0x1944c841898cf6) (w 0x75e0eb8b52832b 0x19ac33a82a70c95 0xd9c12f804083cb 0x1243d386fd06fe)) (q (w 0x36a44988849109e 0x7ce07083330d42 0x442101c2b5114d 0x1a3c32f41118d9a) (w 0x8466378132841b 0x42422480e918d9 0x2e6c6888a7f01fe 0x9600381a5004a))) (q (q (w 0x25b434780510fe9 0x3ac15a40518d0a 0x20dc02c803106a2 0x1374342896d004a) (w 0x9602287d5105a 0x942ef83e51975 0x9634685d705c6 0x379472b806b1041)) (q (w 0x168c21e8051097a 0x38c3ea83d509a2 0x291c4f488d50d1a 0x254022869f108a) (w 0x1fd441683b70752 0x13742eb80930042 0x1b340f240318766 0x12ac2f988070852))))) (q (q (q (q (w 0x24c01083d508b2 0xc41d984dd0bae 0x17bc32588588063 0xc446886d30d0a) (w 0x24c11b83d50852 0x12ac01083b309ba 0x1a3440340318bae 0x16441340318062)) (q (w 0xc43f94051802a 0xecc34788d48063 0x15409388d083cb 0xc440f81e50fea) (w 0x192c33540318766 0x342eb85ef046e 0x1b1c40341e58766 0x175c1e984a303ca))) (q (q (w 0x7961ea84590852 0x34ea10ccaff000d 0x20dc0f2896d076e 0xc615287f50062) (w 0xc20f2c30d0c49 0x2242018c3b30baa 0x150c08881551b66 0x13fc1e782010876)) (q (w 0x7c342896d0d9a 0x8762eb88b11b76 0x37c43b984490a51 0x1c10c8c5d0bf6) (w 0x2b0452a821d106e 0x1cb437e8a4713d2 0x2114421884d0f4e 0x20b44b686a3109e)))) (q (q (q (w 0x207c3f980930d0a 0x1a3c3fa81db01c6 0x1e6c04a85d7008a 0x201c34687d50752) (w 0x230c41342199162 0xc5c036876305fe 0x29d400f8953068e 0x85c13f82bd1092)) (q (w 0x24c46d480fb00ce 0x27a41d4879b0bae 0xbba00fc6a3108a 0x2b0427e421d81c6) (w 0x1a8c42788430f4e 0x25b410e85a3003e 0x24c2f98685105a 0x1f540cd81990bae))) (q (q (w 0x201c3f984dd0d1a 0x201c15982191162 0x24e2f881e4803f 0x23420f2c009115d) (w 0xbbc40342198842 0x1c6b081e4843b 0x85a0f2c21901c6 0x25b445c85f31b56)) (q (w 0x79402282bb0126 0x175c10e81db01c6 0x1f540cd8199012a 0x7c02888370d1a) (w 0x36ac206401f900e 0xc41da85470956 0x1a144b687f501d2 0x10dc15285d702ee))))))) (q (q (q (q (q (q (w 0x201c00f84310856 0x291c52a8c5c8063 0x213c422884d0e5a 0x1a343ea879b0d4a) (w 0x1a144b687f501d2 0x13fc41b8807054a 0xa9405e81770062 0x7c218842b086e)) (q (w 0x5e2018c527100e 0x25b43fa80e91b56 0xa9405e80250d0a 0x7c218842b086e) (w 0x33441b4025900e 0xea43cd802509fe 0x2f4342896d0fea 0x10c42158437054a))) (q (q (w 0x200a012c807003e 0x2442788450ea6 0x25b43fa80950d42 0x5dc01288270d0a) (w 0x10ac4038437054a 0x112028c01f0862 0x94c52580938be6 0x211441b86cd0956)) (q (w 0x1a343ea86a100a2 0x1a144b687f501d2 0x201c15280bd0bae 0x5dc0188025104e) (w 0x7c21b842b0862 0x960ed8564803f 0xaa018c1db067d 0x84076402b8956)))) (q (q (q (w 0x256130825880a3 0x13205ec0e7059d 0xabc022404d8b46 0x3b6158804481cf) (w 0x1120bbc1b30089 0xae402241798362 0x66e15d80448333 0x1120d8c5f50089)) (q (w 0x176c02241b38bd6 0x8662f6804483cb 0x11210ec5e10089 0xc24022422b8bce) (w 0x8ce1828044845f 0x11211bc30b0089 0x1f40224251857a 0x94e181804480fb))) (q (q (w 0x1120ecc1d90089 0x6d402241df83be 0x6e60dc8044836b 0x11203dc07b0089) (w 0x77402242098412 0x85610a804483bb 0x112109c2130089 0x85c022421b8436)) (q (w 0x85e0f685f8808b 0x31c20f6c1ed0621 0x3fc002425981c6 0x22ec1238594800b) (w 0x9861a8810515d6 0x7e403801f0569 0x174a152c19b0435 0x8cc17b42a783be))))) (q (q (q (q (w 0x2a9466c42a983be 0x4cc01382da855f 0x2d400f40e581ca 0xa9201cc0390412) (w 0x1a040b442098466 0xbe40bb833882d3 0x1ca20bbc23302a6 0x9c4e242a594a6)) (q (w 0x1a840f98da9109e 0x27540f9c0e10666 0x259437742b192de 0x31fc60040d981b2) (w 0x2c3988141083e 0x22a005c0c30092 0x32a41108585090a 0x2c1422588570016))) (q (q (w 0x1c2c3c087df0dca 0x1c7437186e913e2 0x29c39281370092 0x2e06180e9055a) (w 0x1c740b08a3713e1 0x1c9409b80490016 0x2e06180e9014e 0x8c16a868114b9)) (q (w 0x722011c0270052 0x57439b87db0efa 0x1c9409b80230016 0x1b12005c0e9014e) (w 0x5f4133858f0ab2 0x1f6c3be8b6f15fa 0x1ccc39b89f7142a 0x260a013c35f01d2)))) (q (q (q (w 0x73402289c90456 0x2dbc57e819b037e 0x2b941af878902fb 0x67419989450dde) (w 0x32a431e86c48393 0x886372844b05e6 0x8843f0878f02f9 0x19c0ce81c910ba)) (q (w 0xd7c37480e9026e 0xccc4a286ef15ca 0x28543ef822082fb 0x8f20cec7790f02) (w 0x27645f78a650896 0x67416d86f302fa 0x1ba43778ae506be 0x2184110417d81d2))) (q (q (w 0x6763c3878f148e 0x72600686851395 0x7340e48c0702f9 0x334161819d15fa) (w 0xcbc19b876306be 0x2bf413386c482fb 0x1f843eb878f142a 0x107c20d851b05e6)) (q (w 0x9c0be815b0282 0x1d8c1af872f01d2 0x1612013c32f066e 0x1c34654808b0156) (w 0x5f4222858a82fb 0x291c39c87fb02b6 0x19e419084cf0fc2 0xcdc0748137004e)))))) (q (q (q (q (q (w 0x32a436240278e5e 0x27fc1dc867904ce 0xb6c3728b0515fa 0x2ab452389f7142a) (w 0xd7c01387250e46 0x230c05887630e82 0x3a407f81090586 0x251a013c337065e)) (q (w 0x3372058c4210d0a 0x5f61618b871562 0x9e08280270015 0x19e450a88050839) (w 0x1c8c39683371b22 0x5144fe8b510772 0x5f40138aa310fa 0x4ba0a2c0e30586))) (q (q (w 0x20cc26786810cfa 0x18e4515412f834a 0x373c07b8762833b 0x15cc44a40f79b9a) (w 0x8cc17c41cd930e 0x13745ff83148443 0x99e0dc8214847b 0x11d40e0803b003d)) (q (w 0xf9406d85d904ee 0x70634789b48077 0xddc08d864f0311 0x8b437086ef0f2a) (w 0xca40ca86b90ece 0x149c4a9860b136a 0xb7c33d82c7058a 0x41c08f80f11be2)))) (q (q (q (w 0x26b44aa80e9165e 0x213c37e81a50d36 0x285442289e9148e 0x41e4d8869f1086) (w 0x41e08381c11311 0xb6a02dc82900b5 0x312208fc0d7058e 0x210c3c78a151516)) (q (w 0x62634f8361109e 0x54c07381770379 0x54e11581df0436 0x2854554865307f1) (w 0x11dc2a582e682ef 0x3ec68d41bd838e 0x77c0f285d28383 0x4f60e3813c8437))) (q (q (w 0xe32116c55507b5 0x9de19e84e503b2 0x7a159c497196d 0x4e0098019003a) (w 0x253a00cc5430a76 0x54491401d8ae2 0x16400a89188573 0x16400a891a8577)) (q (w 0x48c17e42bd926a 0x982091c25303ba 0x144c26641dd9a66 0x270c0ee889c84c3) (w 0x34cc28a8930859f 0xb56350884f0e5a 0x168c02683dd1b25 0xbbe1dc8dde85cf))))) (q (q (q (q (w 0x36a2178c52702a9 0x1052179c93107be 0x7744534217842e 0x7c453f42f9928e) (w 0xb2c25e883885ff 0xc0e14c8d268597 0x7a182cc470ec5 0x4600d8011002e)) (q (w 0xf4200bc8c316c5 0x102c03d845301e6 0x13ec1f2882f0822 0x33ec050401b8786) (w 0x1b0a079c6050c02 0x2fa2183c35f029a 0xb14166430983b2 0xc2e6378114859b))) (q (q (w 0xc363d386fd0ee5 0x206c4308c051909 0x4144ef430f900a 0xc4e2988a908623) (w 0x277218bcadd1251 0x1a2414743218626 0x7fa189c3130642 0xc3c54c41ff8d0a)) (q (w 0x5fc10281c30dfa 0x2e940d281a71692 0x329c57b8a2282ff 0xa0462a815706f2) (w 0xcc41958ba502fe 0xc6203bc1a500ee 0x5fe0d2883b0d02 0x7d20d3c3130341)))) (q (q (q (w 0x384199854b0ae6 0xc4c0a789b283eb 0x740094281834e 0x7636683230402) (w 0x26cc0fa828113ba 0xa0629381a70626 0x38432382631255 0x2b74613892a84c7)) (q (w 0xc3e0fa80e10666 0x264454c847b0685 0x14d40a880a50cf6 0x2854556868f132a) (w 0x1e743cf85110ad2 0x22941aa88bb050e 0xccc4b589d1061e 0x276418989b301c2))) (q (q (w 0x69c4ee81a70502 0x69c18989b3029e 0x69e14780f4829f 0x69a140c28b0cb1) (w 0x1ab20d3c6850d12 0x1bd20d8c5030362 0x77c0a980b500f6 0x1a3c633428b8022)) (q (w 0x69c4ee81a71366 0x16400a892a834f 0x7c13882668627 0xfb405a85cf07d6) (w 0x99e0f281df054e 0x9c64a2831313b9 0x69c09381a7029e 0x1cb40138130829f))))))))) (q (q (q (q (q (q (q (q (w 0x1b520d3c8050952 0x9961af82651bda 0x51401384bb16a1 0x69a013c0e102fa) (w 0x9c56d414581c2 0x27440a784dd1522 0x5f64ee89b312d6 0x8cc133828b1305)) (q (w 0x7a0bec17d1256 0x6d40dc82410286 0x27c04e81eb008a 0x8640c281990176) (w 0x260c44180f90902 0x229472c858b137e 0x13745988145004e 0xb8c4b589d1029e))) (q (q (w 0x1164ec8a8f0022 0x3442ad8c0d1149 0x3844ec814f0c5e 0x1a3c4ca89b30466) (w 0x27244d980451256 0xc9a022c9dd02fa 0x6cc70e409d987a 0x9c2c589bf0902)) (q (w 0x53c4e8896b028a 0x66c347899509ba 0x27e4ee8377191e 0xdb417b8309073d) (w 0x2ee00882330242 0x296c0ec83391d3d 0x24c257807d0412 0x260c00882330336)))) (q (q (q (w 0x323c67680bb031e 0x44119819b06ee 0x26cc04f892b13ba 0x329c2c34045808a) (w 0x1e9440283af1886 0x396204fc72b0e5a 0x1ea40398a470ff6 0x1c1c37881150006)) (q (w 0x2f422640bb8092 0xebc3cf8aad148e 0x4dc43e80490176 0x36da04fc0e9013e) (w 0x27e074809f06aa 0x10205dc68f13b9 0x12401186fd061a 0x21f409b87e104be))) (q (q (w 0x119c135837f0706 0x161c2c5879f0e4a 0x2ec4ca82ad014e 0xccc4b589d1029e) (w 0x215a011c0e1128a 0x13542c58033087e 0x291c4028b21099e 0x3a4392872d155a)) (q (w 0x11401189b28083 0x291c37f84ce808b 0x2fbc05987250082 0x161c2c585591952) (w 0x3a40a28c43182a 0x2c392887c8167 0xd0a005c0e9014e 0x291c26786811c3e))))) (q (q (q (q (w 0x265407489dd155a 0x22c39c815a814f 0x9ac38880c30fc2 0x1ac2ac8bef0e3a) (w 0x310c60a85870b16 0x1fec63c887d026e 0x2c19b80a70e4a 0x265405980e9009e)) (q (w 0x13740a789d112d6 0x1eb405387fa809f 0x387a027c14f009e 0x29e5568a471626) (w 0x2ec4d9804f13b1 0xdb40f6404f808a 0x2ce0088b8b190e 0x26fc44180a70e75))) (q (q (w 0x2c194868d0166 0x25ac4e884dd02c6 0x323c4a2814f01d2 0x265402289b313ba) (w 0xc12027c04f0176 0xd6c1b1872d066e 0x1eb463a8805055a 0x53c02788a50ab6)) (q (w 0x1144d9896b13a2 0x8a022c0bb132a 0x8e4d9804506ee 0x8a022c3551839) (w 0x2434009404f84e2 0x1392059c4ff142e 0x4458f40bb8022 0x51600883388287)))) (q (q (q (w 0x17da0bec0111d29 0x441c641858022 0x69e00881e0831f 0x54a01ec0110079) (w 0x4413b41538022 0x52c0218d7c8023 0x10e049801f00f6 0x54445282631329)) (q (w 0xccc01183510622 0x2a6203dc2c3009e 0x264423d84d30772 0x1a0450a8aad148e) (w 0x1e7c2b085690cf6 0xa1c16681510f3a 0x52e07483551176 0x53c0a5830f1149))) (q (q (w 0x265427f896b13a2 0xccc01189830042 0x1a344df89d9009e 0x1f640a180508297) (w 0x14627f86cd0402 0x97401ec03d069d 0x144128818d0ae6 0x12ac04980cb0d1a)) (q (w 0x13c1bb814b0d9a 0x8c4c184ff0042 0xfbc4e440cb93ba 0x1064225803b01ee) (w 0x4e401684d30cfe 0x287c4f780a505be 0x2ab4523815d02c2 0x1e743cf8ac10e6a)))))) (q (q (q (q (q (w 0x274403d8bf91256 0xccc04280cb09fe 0x844ca80e913b2 0x53c02780231306) (w 0xb40dd89be805b 0xb602780cb13b2 0xfd40ea81f504b9 0xb402780231306)) (q (w 0x22ac70f402393ba 0x13e2ad80d0805b 0x8a005c3330015 0x2164c2807b8d0a) (w 0x296074829901a9 0x1bf43c781c7040d 0x1f8440d82688197 0x272a068c0cb038e))) (q (q (w 0x9c4cb40d5801a 0x275434386891382 0x26d43428d3309ba 0x13c45340278d0a) (w 0x265c074862f185a 0x1a2406a80f7925a 0x6c206ac0270d0a 0x1a1436f8915045e)) (q (w 0x4e406a89b48273 0x9e09380270d0a 0x53c011808511fe 0x247c04f891a81ab) (w 0x1b7c0d8822f1a66 0x354050807b0d12 0x214013837709ba 0x8c093814f0046)))) (q (q (q (w 0x3841998316804f 0x27e013803505c6 0x8bc34286df0361 0x9c210809f1252) (w 0x8c0938023010a 0xb0c0168bf4804f 0xb434989c0805b 0x38400689cb0c5e)) (q (w 0x265c07480d0805b 0x272c4ea862f005a 0x34cc01a800d0d0a 0xb60138023029e) (w 0x1aaa04fc6851381 0xef45eb82d3177e 0x5fc40a885b0c1e 0x34cc48d80a7025e))) (q (q (w 0x34631784dd0142 0x1edc1a3846d04ad 0x216c3078bc307de 0x29c097804f102a) (w 0x18bc26e80a1126a 0x1a1407b404f8b46 0x27c0e480d1009e 0x1a144cb404f8a06)) (q (w 0x1a24343804f01d2 0x53c01681a1006a 0xb601380850046 0x20d44b883ab0b69) (w 0x15642a78b4f13d2 0x23c52c879f0f46 0xe040d2861503ce 0xa6409e89c3136e))))) (q (q (q (q (w 0x13e1a88d330586 0x23e4e380eb1379 0x26aa027c351009e 0x23c006813d024e) (w 0x343438351009e 0x18bc16e80a4809f 0x340dd89b6811f 0x6ec344898a813f)) (q (w 0x284343809f011e 0x1da047c04f09ba 0x29c22487fb182e 0x264c1c3812f02fe) (w 0x259c34389bd0f5e 0x340a7808f138e 0x8c013804f0142 0x3d2006c02d09ba))) (q (q (w 0x36006802300f6 0x8c006864d0161 0x50c03382b2804f 0x37e42788137003e) (w 0x1564586804114de 0x307407d81090a96 0x27541c4835113f6 0x1a1428185ef132e)) (q (w 0xb63428997167a 0xe2464f8045114d 0x2c4cb4041932e 0xb426e80a112de) (w 0x1040b186890d0a 0x9c07a86850d12 0x340428685029e 0x594087400b8046)))) (q (q (q (w 0x4ca006c1df0456 0x7942e7402389be 0x2c0c0402783be 0x18ec0c8402d93ba) (w 0x1ba43778763047e 0xafa020c06900da 0x7fa005c02d0016 0xa0a016c02d03b6)) (q (w 0x42c08081290dd2 0xb4005404582b2 0x210c031805e8017 0x5a016c00b0d42) (w 0x5e6998763018a 0x29ec5ae860d12ad 0x6541838c350a32 0x2854699832f002e))) (q (q (w 0x356442588351086 0x2c350884f0f1e 0x53413240178496 0x2854427878f0586) (w 0x1a8442588351086 0x934662404f8016 0xb6401780d719aa 0x17e69982c315ea)) (q (w 0x1312031c2470131 0x1d042d287bf1bd6 0xc544e54077835e 0x216064893c80f7) (w 0x24fa047c1f30015 0x2844ea8cfb00b2 0x24da04cc6050c02 0x11ac077409f8172))))))) (q (q (q (q (q (q (w 0x2c66a2894c814b 0x1d8c2dd8b5507fd 0xd5c16f40b98206 0xaf44cb40d1956e) (w 0x170402b85c281ab 0x27e04f89a681d7 0x346317806301a1 0x19ec33f819501d5)) (q (w 0xfb401c40ef8c5e 0x66c1198209042a 0x282201cc1df043a 0x1ec016892d03be) (w 0x2c350884309ba 0x3de273800a805b 0x4062ff86031709 0x72085c0b1011d))) (q (q (w 0x1d8a00ec4f90a82 0x334c2c0410f85aa 0x1fac4da41298586 0x4e6106892c825f) (w 0x2c0e38bfd0255 0x213c1258174827b 0x50e005869f116e 0x52e198823b1ae1)) (q (w 0x248c48e80db1241 0x9842c340db9232 0xa7c60f865a829b 0x295424e8ca71622) (w 0x1a944258835109a 0x1dc43b487670016 0x213452a81590e2e 0x5320a7c00b0d4a)))) (q (q (q (w 0x12242d28bef194e 0x1dc3a087470e92 0xb6401780d7035e 0xb1437e8e0705ae) (w 0x213c0a7832f0d62 0x213452a8843108a 0x922017c00b0d4a 0x38416a40779696)) (q (w 0x270206bc7630016 0x328a0a6c9a9002a 0x4d454c83ff0d5e 0xa7c05684871002) (w 0x1cb424e86550cae 0x20d44218a15109e 0x1d8c00586a51096 0x2b638b87930ee2))) (q (q (w 0x4d61b2856b0d85 0x9c4e580151355 0x1da0a7c0db029a 0x36a41ff806d053e) (w 0x105c20d81351a4a 0x3840a7862d015a 0x1fdc3b8879301ae 0x1cb43b487170ec6)) (q (w 0x20d44218a15109e 0xbc00586a51096 0x15ac25d877680ef 0x1d3c1d887cf0f7e) (w 0x14c0e9874b0ea2 0x35642388c091b92 0x211406083591476 0x210c50a884f0f1e))))) (q (q (q (q (w 0x1ac4162800b0d4a 0x18b40c18a1a80a7 0x1dc1628053029e 0x285442786fd005e) (w 0xbe00586a51086 0x156432b84891805 0xc1c61a804f0d5e 0x2854427878f00c2)) (q (w 0x1a9442588351086 0x26da029c6370016 0x25e203bc9cb0d1a 0x8cc03b802702a6) (w 0x123c0a3402781b6 0x1f046fa87050e36 0x1934013864908c6 0x313a013c04900ce))) (q (q (w 0x9c6d440778ab6 0x38464e8159182a 0x212c41a884d14aa 0x14c03b800b0d4a) (w 0x2c3528843142a 0x9e017863704b6 0x195c53d844312ad 0x1e3c61a8d59009e)) (q (w 0x20d44218a15109e 0x18dc00586a51096 0x408a80e4809f 0x1d0c39081af0006) (w 0x2b62b587f10fee 0x3f40818d1f1b51 0x38416d80ad1a4a 0x1a9442786fd0e5a)))) (q (q (q (w 0x53c32484630016 0x19ec35786c3009e 0x18dc013819500ca 0x2854326802f04b6) (w 0x9e00586a51086 0x32745c38167116d 0xbe161800b01c2 0xb62056c5a90f7d)) (q (w 0x181a060c2c5065e 0x3043b48767194e 0x295406bc0e102b2 0x1a9442786fd109a) (w 0x12c5b140db8016 0x29fc45b80170212 0x1cb43c780e1170e 0x2c352884f0dfa))) (q (q (w 0x158418d40178586 0x19fc563897100ba 0x1a0c56181ab01e2 0x1bf439680030002) (w 0x21144f48a47109e 0x2c3528843142a 0x56c06186e88003 0xa7c5b08069193a)) (q (w 0x111c225843f0cb6 0x20d442787390e5a 0x38400586a51096 0x2a644b8856b0136) (w 0x210c50a884513d2 0x1c5c3b887690fee 0x38406087630556 0x1a94427872d0dfa)))))) (q (q (q (q (q (w 0x1246d440038016 0x3840058c9d0097 0x211405682da80bb 0x16ca04dc84f0dfa) (w 0x57c04d867f05a2 0x124414f808b0cb6 0x21144f4884f0e72 0x196a045c84b106a)) (q (w 0x2a405582c70136 0x2d84034815b0dd2 0x144428d83bf0116 0x1abc3608d0d0a2e) (w 0x1cb400080030836 0x28544228a470e72 0x1d8c42588351086 0x1c3c3b487d10f66))) (q (q (w 0x1c5c3b887670de2 0x213c37e80e10182 0x1a0a000c00b0d4a 0x11c155897f0cfe) (w 0x38406087630002 0x27a442786fd0e5a 0x600586a5108a 0x213c396804b0261)) (q (w 0x27c4cc40038d4a 0x5c31a80008097 0x56a045c0db004e 0x134437485370186) (w 0x16b403480a9193a 0xb6c14f865516c2 0x19e453d8467170e 0x1cb435f86c30cf6)))) (q (q (q (w 0x291c42787390dfa 0x20d44218a15108a 0x105c00586a51096 0x19dc4bf4069883e) (w 0x11c06f82ab0d7a 0x1d8c3f7877100d2 0x30420b87690e2e 0x213c37e872d0002)) (q (w 0x210c50a884513d2 0x2622000c00b0d4a 0x384000406981aa 0x9c06d80170116) (w 0x1a0c13e8ca88003 0xb0c183835f0396 0x285442786fd0f1e 0x5e00586a51086))) (q (q (w 0x1ca045c48f0501 0x109c33d87090d06 0x213c37e846d1322 0x51a039c843142a) (w 0x19645f787090e42 0x36a402e807304be 0x213452a8c9d182a 0x22c4218a1500ee)) (q (w 0x20d431b87c7002e 0x1ce00586a51096 0x1344051408b81c2 0x15a423386550b5a) (w 0x183465a86548137 0x212c41a884513d2 0xb6c04d82448147 0x213c37e872d0d06))))) (q (q (q (q (w 0x212c41a8845148e 0x384013800b0d4a 0x1abc361804f0146 0x19433d86770cf2) (w 0x431b808b032a 0x1a944218a15004e 0xc7c38040018016 0x1a94427872d1b52)) (q (w 0x1c427740278016 0x1472027c3e509fe 0x24e406d808b00a6 0x24f449b8933009e) (w 0xac17540018002 0x2029c22b0f0a 0x844c64001811e 0x3382038c97b00f6))) (q (q (w 0x5c01385330916 0xbc060805d000a 0x1bf434989b701c2 0x5e00586a5109e) (w 0x248c00b80cd1319 0x2c4e5893d0012 0xc7c00289fe802f 0x1e3c01780c100ba)) (q (w 0x1a9442786fd0e5a 0x160058a7f0586 0x504299808902b5 0xb54013872f1952) (w 0x213c3c78d590e72 0x1abc604800b0d4a 0x184183835f0396 0x210c50a8005044e)))) (q (q (q (w 0x2c352884f0f1e 0xe448c400581c2 0xbe41780279266 0x18649b80091239) (w 0x140308373005d 0x400b800b006a 0xe4002891a805f 0xd40178987126a)) (q (w 0x20ba002c001002e 0x26144d3899706e6 0x400b800b000a 0x3740198ad2800b) (w 0x1b9402e8b1519c2 0x213c39682590a62 0x213452a8845148e 0x5e074800b0d4a))) (q (q (w 0xfc44e4005800a 0xbe4bd893d1356 0xce499808112ed 0x1d8c07d8abd060d) (w 0x38406082d50262 0x210c50a86fd0e5a 0xf9400586a5109e 0x1e3c6ac802f0066)) (q (w 0xbe00586a5109e 0x2c9427f84ab0e05 0x26144da8947114e 0x213c3c78d59005e) (w 0x248a017c00b0d4a 0xce4e5893d0012 0xe649c8039123d 0x20c0cd8b251ce9)))))))) (q (q (q (q (q (q (w 0x13fc01084ab009e 0x87401383e50072 0x14025802f0066 0x23c00080350016) (w 0x39340728c888003 0x263c07d82cb16c6 0x1af42a58c2309ee 0x1e3c39686fd142a)) (q (w 0xf9434f884f1086 0x2844be899f0586 0x8a430086031386 0x600580010c0a) (w 0x246a002c0590571 0x2448d40278436 0x37438e402f926a 0x12429880bd0f5a))) (q (q (w 0x1cb40708d25026e 0x2114523884f0dfa 0x2c350884d14aa 0x15dc00d80128067) (w 0x262a00dcc230af2 0x14d472f4027804e 0x31c06e81af09a2 0x12405e871d023e)) (q (w 0xe60748131026e 0x32000cd330001 0x4e403f82330c9a 0xb4097894701ee) (w 0x2c26e807b0456 0x360128031011e 0x137411e807b011a 0xcc4c640018002)))) (q (q (q (w 0x24f400289ab0d1e 0x13744e58d33000b 0x213c3d386fd06ce 0x2c07086a10286) (w 0x1260708142805b 0x24cc0a283730551 0x90c047800b1232 0xb469980490446)) (q (w 0x12400040818002 0x3ec498800a8107 0x24ea044c0e1105e 0xcc3468921029a) (w 0xcdc16f81a9004e 0x2c350884f0dfa 0x22e0a28220804f 0xf9426e8d33004d))) (q (q (w 0xa9c48d4027805a 0xf94115802701d2 0x88c044808f005a 0x401680811a66) (w 0x6c45340278106 0x3a43c789971ab2 0x2c3508143109e 0x24b200dc9850456)) (q (w 0x8ac1f2801b054e 0x40168027130a 0x77c04589368037 0x88c0474027923a) (w 0x20c5ff8243004e 0x6c03d80011a66 0x400689a68003 0x600d807b011a))))) (q (q (q (q (w 0x402006c375105d 0x349407f89ff0d1a 0x27a43c78d330182 0xb0c37e8293108a) (w 0x213c39683931ac2 0x3840058a7f0d42 0x1200dc0490002 0x23c00d895d09ba)) (q (w 0x137400d80a112ba 0xb1c70f8c02800b 0x1dc32c871d0906 0x394c142863716ba) (w 0x35c0ac805d182a 0x1bf439680a11a4a 0x29544218a15109e 0x1a844258835109a))) (q (q (w 0x252426e80278016 0x544bb800b0012 0x6c00080e11232 0x126050808e805b) (w 0x24ca02ec94909ba 0x2844a4802d011e 0xba016c4dd0036 0x13740708033004e)) (q (w 0x1a844228a470162 0x1a3449040778016 0x2060748845014e 0x149c3468a4b1241) (w 0x245448f80810da2 0x5ba040c0e9108a 0x54004864d020e 0x32449c40838016)))) (q (q (q (w 0x1dc03480810106 0x1a84427872d001a 0x219418240778016 0x1dc347810a8103) (w 0x21145238005005a 0x137405080010d42 0x3812016c00b0036 0x7f40eb811b00de)) (q (w 0x67c10f800b0522 0x2402e893280ef 0x1d744a4891900ee 0x1a8442786fd023e) (w 0x24ea02ec19f0016 0x93c57b89210012 0xbc074868d05be 0x291c00680b100ee))) (q (q (w 0xd9c0cf800b023e 0x1cb43ae86fd00ba 0x1442788450f4e 0x6c000800b0d42) (w 0x1ac3f34005805a 0x7f40fb811f00de 0x1a94427875d0dfa 0x67c10f800b0522)) (q (w 0x8c423989c0801b 0x265c0748b211ac2 0x1e3c4ea896f0112 0x2c350884f0dfa) (w 0xb44b78032805b 0x261426e8089132e 0x229c05c813280bb 0x10340aa819500ce)))))) (q (q (w 0x149c33d82c5110a 0x29c70f829b076e 0xec4e081a50a1e 0x1fc5ca802b0c9a) (w 0x1744da84ff0f0a 0x1cb41f289d512de 0x291c42786fd0eba 0x1a844218a15108a)) (q (w 0x265c074802d125a 0x26144e5800b0112 0x392400289470002 0x3a4350884f0dfa) (w 0x272c0058089132e 0x1240028001130a 0x26144b789cb005a 0x1600084dd000a))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,6845538344),(1,8120336391),(2,14429241397),(3,1026874047126208553),(4,1139516820878729328),(5,983093),(6,34155917837171576711520297),(8,869298644212678696),(9,14631420108),(10,139103321989303),(11,58280626528309),(12,139103322218702),(13,139095066468405),(14,9335137992517187461333),(15,9798992004),(16,123709488275657),(17,10330604571075469803528),(18,712771),(19,2292152471574600456835146631684116),(21,123709689569481),(23,76472380055109681350705206),(24,876631),(25,3579055706601280684085),(26,16107044928),(27,8855450585157940641993),(28,3791545958151260836631858568507878631555792926),(30,42041541450294679814041758599604732105),(31,8892344071655152689311),(32,17614360265091988498042205729108140041),(33,4888617852787141672361697098121256),(34,871543943722458467426633965572),(35,262462633466165444101101944862),(37,117654187327552),(38,1612442605139566599),(39,8523409190180961648704),(40,76473450466227646342176944),(41,8523409190180961189928),(42,8120885333),(43,262464748901864310168371920935),(44,139103321989175),(45,49183484575408754852618190178480177158),(47,500947157939720048122089950495753736986670),(48,76472453842085976323129398),(49,1657386792661786669),(50,66526896447535),(52,116554675683392),(56,126458937524308),(57,18777495625973131341740930815867813908),(58,1040455223880638665),(60,869295344537747508),(61,15436791910),(62,110510650499112),(63,1013416031312355440),(64,53174799168554637821301400384380936223),(66,1013428126544085056),(67,169329153204277),(70,127007955943477),(71,58278545989685),(72,108210888641608759284252750),(73,132506789158952),(74,1720571877149515823),(75,479135186863251998177054035993411761356806),(76,210021821276246),(78,487303127007551872439725255637095915380780),(79,123709420126272),(80,7181353014),(82,462801633230767016998571435021587091537940),(87,123159597318240),(88,186931204350005),(89,1013428127350202518),(90,968375087236694163),(91,1182076985717175573915747223606686069387878420),(93,106115557081140),(94,12545173125540526235653),(95,210014103412795),(96,169328750534676),(98,262474118076930293647676858374),(101,1072088114355771227175840555049),(102,4464589500730231504951),(103,277332120254983152427275223071),(104,111232539107858675455598612),(106,123709285892160),(107,7140170785705653334221122219393068),(108,122416283436329225825599492),(110,1531274456545533971),(115,106114751766568),(117,59485184138905808780370772040410824744),(118,132503030833192),(119,4259929637375645414919488669333462766577877032),(121,210013902258241),(122,16913473632),(124,9150490359409638965264),(131,72543813863213859053412393),(133,1531340428652585013),(135,299613528181351853868676644884),(136,1139543211977056444),(137,11437373169107428777991),(139,767554863178799545422083964932),(140,9335065932723051700289),(142,1135007722082852996),(143,169328347742227),(145,968374534258720808),(146,4538394494720771809318),(147,2040033),(148,421967749342159461738392851299188777082884),(149,36573917216993208154103849),(151,15033172055),(156,14362787894),(157,1720437186975219763),(158,463907049194299433),(159,4501501006573352706089),(161,30240126902292),(164,14094924821460748320806),(165,11807303351597162471469),(166,1026926830194294880),(170,8302025743298309906577),(171,4132561606655657517102),(172,193521630584909),(178,1040437629144195247),(180,841829452995734164010535272452),(181,262463237744553761983627837444),(182,299615343341157876765944872966),(184,15237519568273341603919),(185,72544072545535533589348484),(187,124829560837006695655596094),(188,95118829191208),(189,70125999554385140944257157),(190,105015642783903),(194,999917878961758340),(196,66527835906079),(199,869295344940531764),(201,139103255052384),(202,14093861977996674203695),(203,115465624137406451385163814),(204,106114751537192),(206,1612345298226110534),(209,1860047125753815062),(211,574474001664461020513143545988),(214,1441218405574623277),(219,106115288719412),(222,933472079547999775444389257257),(224,1396198901975277618),(230,8302039252440206442526),(231,2150190459327278751542655389589525),(232,10846928735012546469894),(237,712789),(238,11806461201007503663135),(239,127005875298344),(241,1035951622306848870),(244,7139687986974379796695730595487748),(252,128461577598983638876569647),(257,10603626526),(258,419245490406791950403391823703690264518660),(261,463924093772111927),(263,105785547547719982138376222),(264,108209191496115227516272647),(265,6789194543930004275240),(267,41210936217158603273843025604647125033),(274,210013029670971),(277,128108608430120),(278,1540287703919812615),(281,106115288719400),(282,1080982120351064196),(283,106115287646248),(284,266419146156111500072265350838932442476713902615109636),(287,1819512527936544812),(297,101717106917416),(298,1697919188838514735),(299,63477898173746689206588640032519995436),(300,106398017173123666428043349),(302,76473450434700800018800841),(309,841883855432555732500457570324),(310,14906410425567597305911),(311,16913186868),(312,136354542321728),(313,1071984270166909129),(314,66526158069777),(316,495441593105834006),(317,1616852743728062486),(327,138552692973661),(329,1387137825644027909),(337,688180),(338,9298203975270985703590),(343,7748182559818357654923888069771280),(344,138546585804853),(346,2072628),(347,487330874560826815898086101087275444224004),(349,139103322046657),(352,1441214007528054801),(359,96722551783079508793892919),(361,115465624614849586819555411),(368,846777896022474804),(371,59489565604899147464664388465146118184),(372,4169428067157797126191),(373,70126220946838673564442760),(375,13134590742771008184397),(376,8302003217600772972637),(377,15089981635682510209041),(378,6490633536406537384372883351977988),(380,96723363592961481585279031),(383,36572035423903963441954825),(384,1697917537020731414),(385,11806425149669825126431),(389,7261790963902596487460364975530002),(392,292766964819312671),(398,14093821435703147896863),(399,1261074419808641029),(418,139096341798967),(420,828762948294140054),(422,6490650879657268016648745269076023),(435,1441321209911746605),(436,1876020),(437,983092),(440,846777894210412596),(446,968380035038961716),(458,1445691218205130783),(459,15237519568273341603878),(460,1396161518579933222),(470,4095636590559383044100),(477,12544168821175965876229),(485,76472860093845647872565441),(487,10331190109404900433940),(494,1468220762757849094),(510,139101106503744),(531,15053020595190753755202),(535,1441249191900184631),(538,6247244621162532862840330308976646),(551,8301967182756440096913),(588,62569327548896197049720968),(591,8892371093253319286929),(596,194069977014277),(608,188022797295635),(612,1842018981268070406),(613,6247705145132758223095811149037572),(628,841829452995864751357164568580),(638,13209309965288424874031),(645,139101174472756),(678,1744948),(714,299613528476544799992709480470),(731,1612356293946564646),(734,4169428085852112347175),(772,1612345298024652847),(799,13503521126143398363182),(851,11437445232199360487465),(857,1333122117302255623),(882,186923486978116),(883,1769950938648330244),(886,1751958533056086060),(887,1823994134176776196),(888,3318039),(889,1842008532686258180),(892,2629753),(894,3547445),(896,19948751844240868136501252),(905,963886881375723584),(906,14094924823110016024646),(910,212945636025492529259076435972),(915,3449113),(916,16913187028),(917,3514649),(918,3547417),(927,3547423),(938,128462463042699176935047215),(940,3449129),(941,51177549730057503375559536530027610128),(942,3547433),(944,153935319212039),(945,1783483730447679532),(947,1819512527466643500),(949,7748690115536696318428627797114946),(957,2292182186367927534890498210152492),(961,55617339755601603964158039),(962,1040455223679312073),(967,3547447),(972,68010158000121807321170079),(979,3547457),(990,1013428127148531847),(992,14610298737421724516418),(998,210014103388219),(999,3318111),(1004,9335137996365679403184),(1030,10920927384338698674214),(1035,4501501006573151379494),(1044,1333121018260430853),(1050,3481969),(1066,68010047270111171421732997),(1074,175926222905385),(1079,544968543817842708),(1086,153937332576278),(1093,792318199318128296975080546326),(1104,13909308957866978517030),(1117,175926223011871),(1121,1787965339640979460),(1126,1396149423549374486),(1131,1261054627659563013),(1150,66524815990832),(1163,66524815990815),(1176,8120352788),(1189,544997681681383441),(1195,2150173131189928875084353894891550),(1199,32040223973969267557703684),(1224,1720442135448633391),(1232,66526292385823),(1255,495449840583925815),(1257,544997681681383465),(1268,3416421),(1273,3383639),(1275,3383607),(1281,1720442135448969278),(1282,544997684231782462),(1284,124830151204892793897754711),(1286,1720545488266518559),(1290,3383679),(1291,1013428127551529110),(1300,1134995623226376222),(1301,1612349146651205702),(1304,14610298718178458845228),(1308,2793793),(1309,210014103363639),(1315,3416405),(1316,32038969482772916761436166),(1322,3514721),(1333,66526158282805),(1338,66524816064560),(1345,175926222970928),(1348,2039860),(1356,262470492037476332793191841836),(1364,1720437186975481918),(1375,1819512527936528430),(1376,3383655),(1379,210013029646387),(1386,18790817797),(1391,1396151622304153638),(1397,175926222913567),(1407,13134545706772720951337),(1413,1441214007528054825),(1426,141303419248704),(1427,170427993702431),(1429,484580867889622867328777785284236453191721),(1431,1387155418031472676),(1435,11437445230550092947487),(1452,292768063860949012),(1454,1657386792527462447),(1457,1396146124611698710),(1467,1445707161794961430),(1476,1720442135448969310),(1482,972895730301067411),(1483,175926222889001),(1487,77379554463065167451390111),(1490,33551491928950896100589612),(1503,2150190453584401461496005454520324),(1511,77380587521266241387331744),(1515,1612349146651205670),(1520,1612345298226036774),(1526,66524815949855),(1529,1720437186975457367),(1535,139103723774005),(1539,53332421550142),(1540,170428463505427),(1541,13578406981846893895725),(1546,23623114843),(1549,153937332396051),(1554,1612350795918647334),(1559,1612350795918647366),(1560,886440029462153668466274345061),(1562,1720545485649223727),(1566,13208377720165357772847),(1569,1585329197751640141),(1571,14647975849154721423391),(1572,1396149973036711967),(1574,968378385771577503),(1588,1040453574210543817),(1589,153935184994321),(1590,3099395315889445421062),(1594,53332622876734),(1596,153937332477957),(1599,6896281739058667973788143892611076),(1614,8120606742),(1618,1616826354777866278),(1621,1585320400853245969),(1628,574473094970082794893887996036),(1630,574473094970082798742581878982),(1637,193520556744735),(1638,66526158184479),(1639,1396151622304153631),(1667,86441664509200697687007254),(1668,1603340847884836900),(1675,554009278781251606),(1680,53332018757654),(1682,18790916118),(1683,1441187618577842207),(1689,67),(1691,77380144799411771899830473),(1692,3579051193655737417783),(1695,76473450434700800018350225),(1717,1387144422915194900),(1721,1396151622304178198),(1727,1612380482732572742),(1731,65289853509024612403519621),(1746,8120868886),(1748,8120336392),(1757,153934379515921),(1759,1540284404713701431),(1771,1261055728110698504),(1788,999917878961758355),(1792,1720563081526566943),(1793,14093857468346309992470),(1798,262460819745340580137078677510),(1807,11363649242107862130708),(1815,66526292402196),(1828,1387137825308483604),(1832,1720442134777831503),(1833,153935184994309),(1835,13134536697925339521029),(1856,13209003790337181524038),(1863,153937466794015),(1874,544997681681326127)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2695665 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x12c0708951004d 0x2ffc4a88061001a 0x6c002800b00f6 0x267c4a8808f0002) (w 0x6e002807b17fe 0x36fc14983ad0345 0x1e3c1618113021a 0x1554260884f0dfa)) (q (w 0x2c350884313e6 0x349456a81e8805b 0x213452a884f0e5a 0x25bc01dc00b0d42) (w 0x1d6a024c9a713aa 0x20341628ac704be 0x28244e081bf1c3e 0x1244ed85df0d26))) (q (q (w 0x1cb439489d51b76 0x285442786fd0eba 0x155400586a11086 0xb409c80e1134e) (w 0x269c03d808d0002 0x375a016c01b000a 0x4345b1872d05fe 0x2c350884f0f1e)) (q (w 0x11a024c9a701c2 0x387c33d8ac7032a 0x16642a586931382 0x30428289d50016) (w 0x361c08e405d9452 0x14fc00983e3089e 0x2214256879900ba 0x229c514836d18d6)))) (q (q (q (w 0x213c37e872d1342 0x14143508843142a 0x4e403f800d0e52 0x25bc4d38947025e) (w 0x23400d802d0092 0x4002800b00f6 0x27544b7808f01c2 0x394c02240018036)) (q (w 0x2954427872d1a4a 0x1600586a1109a 0x28ec02f806301ad 0x295450a86fd0c5e) (w 0xb0c0fc8835109a 0x213c3c788431582 0x3600586a11096 0x42407f831f02d5))) (q (q (w 0x38469280c10286 0x1cb437e8d330016 0x1d5400586a1109e 0xb0c4258843142a) (w 0x4e350884f0f1e 0x1dec5ae401b8016 0x35c12a809500e6 0x3840ac8c1501a2)) (q (w 0x2854560884f0dfa 0x20d44268a551086 0xb600586a11096 0x4e00580130001) (w 0x26e443e82e517ad 0x18044c786bf0d1a 0x213c39680130c0a 0x1a844218a151582))))) (q (q (q (q (w 0x4e34780010016 0x211452380b10059 0x28400580010d42 0xb4019802e805b) (w 0x2114523868f0162 0x4e009800b0d42 0x4e401782330f05 0x1a3c1fe8555068a)) (q (w 0x400984dd03b6 0x392401340138016 0x2c409e402781c2 0x2c3508845148e) (w 0x213c37e8026805b 0x1a844228a470162 0xb426e80278016 0x11600080130d1e))) (q (q (w 0x2840228017005d 0x1a3c016800b09ba 0x9a00bc0010026 0x291c0588005005a) (w 0x1600586a1108a 0x22013c0310141 0x5c3898139000a 0x4c347802d004e)) (q (w 0x4a2002c0010016 0x35cc0a5837f0656 0xc7c69980f306a2 0x2114523810a8027) (w 0x82c00940178d42 0x1bf4396878f0f4e 0x1a844218a15109e 0x1a3c00b40138016)))) (q (q (q (w 0x4c01380050016 0x267a002c0050002 0xaec4bb40138062 0x30408740179266) (w 0x50c3aa800b01d2 0x1e3c42580e90586 0x210c50a884f0dfa 0x1a3c034802d8d42)) (q (w 0x294361402f8016 0x2f5c5158e0d00ca 0x14d41258ba50072 0x47c06e82d90a5a) (w 0x2854560871d058e 0xc64e80c11086 0x1cb40748137017a 0x2114523884f0dfa))) (q (q (w 0x2cba018c00b0d42 0xe607481690996 0x2f5c361806503a1 0xe417386390ad2) (w 0x1b9c3a387510f6a 0x2f40188c1b0dde 0x1cb407481370006 0x2114523884f0dfa)) (q (w 0x1a844218a151582 0xbc26e80318016 0x26b2017c68f00d2 0x285401780398132) (w 0x2c26e86a11086 0x11634780d4805f 0x1260c9804b00aa 0x1a3c0178a6b00d1)))))) (q (q (q (q (q (w 0x2ba017c00b0092 0x247c004864d020e 0x844d689390256 0x171a004c00b002e) (w 0x14d45d2895f032e 0x31c06e84d10a5a 0x1d9c31d85c28097 0x12c27486ef0cfa)) (q (w 0x4dc0018e53040a 0x2114523872d193a 0x39244218a151582 0x213c37e80e90182) (w 0x4f4013800b0d3e 0xbc024800900d2 0xadc406404b8016 0x395c70f811f177e))) (q (q (w 0x30402581a50b46 0x1bf43ae872d1c92 0x2b0442289e9109e 0x9c074869f1086) (w 0x1240048069027a 0x522004c00b005e 0xbe31d81c300ca 0x4b2004cd330011)) (q (w 0x1bc435d80410616 0x25411f82af01d6 0x19ec33f82c701de 0x245c06088fd06fe) (w 0xccc04383671ad6 0x1bf439687a701c2 0x28540798ac1109e 0x1374005869f1086)))) (q (q (q (w 0x10600080050012 0x104009808f0011 0x2532009c001000a 0x29ac4aa89510042) (w 0x9600580251292 0x10d433f806b0421 0x1cb407083331ad6 0x210c560884f0dfa)) (q (w 0x1a9c013800b0d3e 0x2854017884f0f1e 0x9434f88431582 0x9400980090016) (w 0xbf2002c001000a 0x3ec27a83d71afe 0x2b04427872d1a4a 0x8cc00586a11086))) (q (q (w 0x27042d1801b125a 0x44ea89470d26 0x144cb898509f6 0x27544b7808e8013) (w 0x55c3b580908027 0x387c33d82c51ca2 0x112402d8c6d012a 0x2bfc359811f1a12)) (q (w 0x2434989c1034a 0x27544b784dd0026 0x27a442786fd0eba 0x210c50a8ac1108a) (w 0x265c00580010d42 0x34402b4009800a 0x16f404b86b10c12 0x345c48aa90e2a))))) (q (q (q (q (w 0xd41cb817117e6 0x213c37e89d512de 0x213452a8a151582 0x1304116884b106a) (w 0x1a8442189f30aaa 0x3840b6400d8016 0x25bc006864d0016 0x244d3822d13aa)) (q (w 0x14350884313e6 0x25bc047800b0002 0x5b2006c00513aa 0x155400580e10076) (w 0x244d3822d001a 0x27cc00289d512de 0x2c00086a11086 0x2c06680328013))) (q (q (w 0x25bc4ea800903b6 0x38bc0054009800a 0xbcc213400d81c2 0x66432c8885091a) (w 0x21bc194839d04fe 0x1e0c068856301de 0x1fc1b6862f17e6 0x25bc006892d0466)) (q (w 0x285456089b513aa 0x30442588351086 0x3a3c45386fd01c2 0x2c350884f0e5a) (w 0x213c3968e8f1452 0x261401089a70d42 0x23c4a3800b136a 0x8a006c9d512de)))) (q (q (q (w 0x16dc16d85c103e2 0x1afc361867b0cee 0x38472480c1008e 0x2b0442786fd0e5a) (w 0x210c4f98a151c02 0x1fc317800b0d42 0x2b0401789d5128e 0x24b43508843142a)) (q (w 0x269c006896f027a 0x2c4da89850042 0x2c00089970562 0x2a006c0050012) (w 0x27544b78031005a 0x311c453401383b6 0x31ac3b1888502aa 0x3a44ea896f0182))) (q (q (w 0x133c29384c70e52 0x251c03f82d301a2 0x1cb44c284ff01d2 0x2b044228a470dfa) (w 0x212c41a8843142a 0x1a8442780cb125a 0x1ca44b789d50016 0x4c01782b1098e)) (q (w 0x1a844218ac1142a 0x2c00489b5001a 0x612000c0050002 0x73444a800582f6) (w 0x843c283e509fe 0x24cc03f89188013 0x24f402789368017 0x2474010891a801b))))))) (q (q (q (q (q (q (w 0x24dc01089348027 0x2ca00dc01300fe 0xf9400240238242 0x13fc11580058f0a) (w 0xca421740258ae6 0x552013c1110fb2 0x41b4402d8032 0xc0407d81768063)) (q (w 0xce31783511086 0x415a40358d4a 0x1060008a888077 0x1532023c62f027d) (w 0xd440de40498002 0x11c0e381248097 0x3cc06640478c5e 0x15e3508843142a))) (q (q (w 0xd3202dc9d50199 0xa462186e51472 0x3fc08487010952 0xa62988131026e) (w 0x1e944028c430699 0xa6014872b0e5a 0xb8202ec001036d 0x4285405f8002)) (q (w 0x196000836a80c3 0xdc2035c0010175 0x4151406f8002 0x1e000800680e7) (w 0x9ba03bc001031d 0x403c407b8002 0x20e000837c80f3 0x80a043c001046d)))) (q (q (q (w 0x412940898002 0x23600081788117 0x42047c0010245 0x16444740018002) (w 0xec4a34011914e 0x2561cc84d08123 0x285c44e802d10f5 0x29d407d8105053a)) (q (w 0x272c4c680e31262 0xb627f8351006a 0x95c3c5883500c5 0x15a4667831105d2) (w 0xd445018aa90cf6 0xd6317810504f6 0xd444fb81c102ed 0x61c24c811880c7))) (q (q (w 0x3e4441827f02aa 0x1644a282c11506 0x1b9c26483ba812f 0x255c2b587f10fee) (w 0x19e435785c108d6 0x302455481090cee 0x213c3c78e030d7e 0x28545608845148e)) (q (w 0x18bc0c486a51086 0x5e00b89848133 0x16da04dc0f513b9 0x28e40b867b194a) (w 0x95a052c3950605 0xd542b482950512 0x29e317831d17da 0xd22054c29915d5))))) (q (q (q (q (w 0x9ac2c540ab8242 0x2b639187d70ff2 0x4da057c35b0f99 0x1dbc52482a100da) (w 0x1d8c37681091186 0x3cc123832d0b2a 0x2854541837f186a 0x210c3d3878f0e5a)) (q (w 0x1b63508351109e 0x2652058c03b132d 0x96449040b38092 0x213c3968d3300ae) (w 0x213452a8845148e 0x1a844218a1501e6 0x34cc03640578062 0x1cc02b891f00db))) (q (q (w 0x31e43b082f48173 0x1a84427872d0f4e 0x1e3c6048d330172 0x213c02b891f06a2) (w 0x1a844218a1501e6 0xef404a40b980e6 0x25619686ef018a 0xdfc4d480e304da)) (q (w 0x6b4084803106a2 0x291c3c78ea51116 0x213c3d38351108a 0x30246998b0b0d42) (w 0x1e9c48f83510f1e 0xd4404c86a1109e 0x3cc05c8057123e 0x1cc3508843142a)))) (q (q (q (w 0x12a465540579a66 0xcb455f8a990dde 0x2dc69c40b98a62 0x348205bc35118ea) (w 0x2e454c81090772 0x96205cc335065a 0x291c39380bb94aa 0x2f63cf87a10f4a)) (q (w 0x2e43b780290541 0x2f41c08c350dda 0x302405b832d066a 0x156405689f7142a) (w 0x301c071853118ea 0x26fc4d98351000e 0x1cc02b892b13a2 0x24e2014c0311a66))) (q (q (w 0x245449f8945019a 0xa60398d330052 0x213452a8ccb0111 0x156413540578d42) (w 0xa3c06985870b16 0x23401d832900be 0xbec1a3817d06fe 0x291c52a80570242)) (q (w 0x211442687a70e5a 0x1c350808b109e 0x1cc17180a1098e 0x202003c0310052) (w 0x1cb43d38355035a 0x2f82014c6a1109e 0x1bcc0f787bb07ba 0xee42d1804d0b66)))))) (q (q (q (q (q (w 0x20ac3e080af0c7e 0x311c01485690ac2 0x27a40548aeb1836 0x210c50a8ac1108a) (w 0x1e9c432872d18f2 0x26d202fc6a1109e 0x1e04880070076 0x1e003803b13b9)) (q (w 0x21343968a470175 0x2664350884f108a 0x1c4d2899b133e 0x84a003c03100e6) (w 0x20604380e7011a 0x1cc01d8d3300b5 0xec041892c80b7 0x1c039805b00ae))) (q (q (w 0x2caa003c03b136a 0x18d42b0867f0592 0x235c08b8d171322 0xd840c48a0d1892) (w 0x213c396878f020a 0x210c50a884513d2 0x1c03d40578d3e 0x10401d89dd0076)) (q (w 0x1c0ed8072800f 0x24c01e8d36800f 0x7436684ff0956 0x894014403d8062) (w 0xc401d89c08053 0x127c00c8d3e80b7 0x1e9c0ee407b830e 0xa3446680ce8107)))) (q (q (q (w 0x62445d8a0d10ca 0x1e3c3d3810517da 0x1a7c4218a15109e 0x1c42ef8008810f) (w 0x15cc2ef80048013 0x1627f82f91396 0x177c1f280271979 0x1c25584ff0042)) (q (w 0x61c43d40278062 0x9c1678b9f04ea 0x21c00480050d9a 0xddc27f84ab0096) (w 0x285401c884f0f4e 0x15fc036869f1086 0x2cdc0434005800e 0x1a7c427878f06a2))) (q (q (w 0x742b988928013 0x28c200ec007130a 0x2b7c17688a11186 0x168c0e3802f1cae) (w 0x34cc1a880070afe 0x21144f4884f0f1e 0x1a7c4218a151582 0xbe14b8a82804f)) (q (w 0x224c438857300f5 0x9c4bd802f130a 0x14004801d12e6 0x210c3d38a150072) (w 0x15fc036869f109e 0x2c2002c05b000e 0x3a02004c0070042 0x2e5405a81a707ae))))) (q (q (q (q (w 0x22c0478043001e 0x12ac27f8051125a 0x22c055400f8126 0x2fb401d892d114e) (w 0x1c007827f01da 0x34cc02f8028801f 0x7634f8843142a 0x67463f82f11109)) (q (w 0x272c0718275009a 0x31e427883d707ca 0x24b445385730242 0x2114523884f0e5a) (w 0x13fc34f88431582 0x38c1e74027800e 0x22200cc25d0032 0x7401380190ae6))) (q (q (w 0x2840038009001e 0x210c560884f0e5a 0xec4c240098d3e 0x16c0028009001f) (w 0xf413a886c800b 0xfc5cf8947030e 0x35466680110ae6 0x13fc0108005164a)) (q (w 0x5a004c0070956 0x2400280070afe 0x5c01080688013 0x6c00540198afe) (w 0x6e0048005000e 0x38c08883cf0795 0x1cb403f892d00c2 0x244003869f109e)))) (q (q (q (w 0x2c00280090036 0x160048005000e 0x14004c03b134d 0x1401d89da800b) (w 0x15fc01d809a800b 0x1ca002c007000a 0x194002800b80aa 0x226a00dc047000b)) (q (w 0x1a84012884f0106 0x26e40028021005a 0x24844bc8031000e 0x8ac209401d8062) (w 0xb4256807d07ca 0x1400384ff0042 0x940ee8862804f 0x1c010802d004e))) (q (q (w 0x1c2013c0050582 0x1c26384f90066 0x2644bd4029800a 0x285401c802912e6) (w 0xd44003857f1086 0x6b404a4029800a 0xdfc13680031d4a 0x34cc002835101c6)) (q (w 0xa42dc804912e6 0x34cc1a88c09004e 0x291c427878f0f4e 0x210c50a8039108a) (w 0x1c2bf801d0d3e 0x38c07d8b58804f 0x15cc278828906a6 0x2fc44683d701d6)))))))) (q (q (q (q (q (q (w 0x168c0538c2f1816 0x2b0442289e90c5e 0x212c41a8843142a 0x4c27f80050d3e) (w 0x252c4354029800e 0x2234175835500fa 0x1e14012822b0056 0x1400380291246)) (q (w 0x285401c80271232 0x15fc00e869f1086 0x144e9801d800e 0xbc406c402786a2) (w 0xc1c0823f10d6 0x4c0718b9704ea 0x22340508d33000e 0x211452387a717da))) (q (q (w 0x1a7c427875d1052 0xc400282991242 0xe00e80271232 0xedc2b48d0709a5) (w 0x291c206809d039e 0x216c61889cf0e7e 0xa5413d827910c2 0x41445d8035095a)) (q (w 0x229444180f91a4e 0x26c4e880970582 0x844ca84ff0afe 0x28c4df85a3000e) (w 0xc400283510c5e 0x285409d80628027 0xd4400280130f3a 0xb02009c00709fe)))) (q (q (q (w 0x31a407c854b16ee 0x5ec4528cb9020a 0xf943c280250456 0x13fc01080131392) (w 0x24ac6998005000e 0xc4c180310006 0x7658580048027 0x158437982ef084d)) (q (w 0x28340e2867f0ad2 0x9e00280a5164e 0x22942b9823909e1 0x1c9c6048829004e) (w 0x27dc50a89e90eb2 0x743ce879f0f42 0x13fc01083e5132a 0x27444df8d33000e))) (q (q (w 0x6c4e4829906a2 0x260c018892b000a 0xa92001c0030026 0x3aa009c1df0456) (w 0x168c27e8c0b017e 0x2b0442289e90c5e 0x212c41a8843142a 0x261200dc0050d3e)) (q (w 0x270400d89cb0026 0xb8c05080490076 0xf1c10b40138062 0x13c4250801f07ca) (w 0x13fc01187bd1bf2 0x1c2b980050c9a 0x19c00780310242 0x6fc427875d03f6))))) (q (q (q (q (w 0x2241a38c4d0d3e 0x4c14c80a90702 0x19437c8003000a 0x2482001c0090082) (w 0x270449d814d00b2 0x83a004c0310afe 0x15fc50286bf08d6 0x2854002862f000e)) (q (w 0x4c2007c69f1086 0x302c04f8019039e 0x1c0018009000a 0x1d9c3e7800f05ca) (w 0x168c61e81891476 0x27a4605884f0e5a 0xe44258835108a 0x2f5c617857f142a))) (q (q (w 0x2434f88431582 0x1431780070006 0x3c01d892c801f 0x3400b400f9a66) (w 0x36003857f0006 0x18b44c2822b04e5 0x1c02c89cb0312 0x4401280168027)) (q (w 0x3402c89cb0026 0x15fc001800f013e 0x114496400d800e 0x19c02980168027) (w 0x248c00980e31b52 0x27c2bf800f001a 0x36003800304e2 0x403b806f0101)))) (q (q (q (w 0x193417e82350122 0x12000c08b000a 0x78c042401b984a 0x40df81df0036) (w 0x3434f88431582 0x1c04f800904e2 0x600381270006 0x3c49e804f002d)) (q (w 0xc003809f0afe 0x6600c809e801b 0x4400b857300e9 0x1644e5801900ae) (w 0xe4699809f001a 0x434f8843142a 0x15fc0018009000a 0xf2a006c00f000e))) (q (q (w 0x21ac1e7818b179e 0x18427f827501c6 0x5c48a80070da2 0x1cb4006892d0026) (w 0x27c2bf869f109e 0x19400380030002 0x3600180908003 0x3ec0248da501a9)) (q (w 0x6c0df800d00f2 0x1a7c4218ac10002 0x2600380030012 0x5cc0378855006d) (w 0x13fc3c283e5172a 0x5c002864d000e 0x1744e5816500d6 0x15fc0048085002a)))))) (q (w 0xc003809f0002 0x26c34282708003 0xc003857f0002 0x2ca001c00b0003) (w 0x104000800303b6 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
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
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h14 h16 h28 h36 h44 h52 h58 h59 h62 h63 h64 h122
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2695665 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3762,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1022,Z1854,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R Z189 u76 76),Z3914,(R Z189 u76 76),(R Z189 u76 76)⟩,Z1187,Z2011,(R u57 Z2928 57)⟩,⟨⟨(R u12 Z516 12),Z4039,(R u12 Z516 12),(R u12 Z516 12)⟩,Z1421,Z2255,Z3351⟩,⟨⟨Z775,(R Z4110 u36 36),Z775,Z775⟩,(R (R (R Z1631 u16 16) u28 28) u64 64),Z2437,Z3569⟩⟩,⟨⟨⟨Z35,Z3813,Z35,Z35⟩,(R u21 Z1046 21),(R u37 Z1880 37),Z2796⟩,⟨⟨Z335,Z3976,Z335,Z335⟩,Z1205,Z2048,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z557,Z4057,Z557,Z557⟩,(R u21 Z1467 21),(R u101 Z2311 101),Z3430⟩,⟨⟨Z896,Z4128,Z896,Z896⟩,Z1655,Z2487,Z3616⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3854,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1907 37),Z2838⟩,⟨⟨(R u1 Z415 1),Z4000,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1231,(R u57 Z2080 57),(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨⟨(R Z644 u5 5),Z4074,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1541,Z2367,Z3488⟩,⟨⟨Z941,(R Z4146 u62 62),Z941,Z941⟩,(R Z1735 u36 36),(R (R Z2615 u52 52) u59 59),Z3665⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3886,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1133 21),Z1957,Z2889⟩,⟨⟨(R u14 (R u12 Z471 12) 14),(R Z4022 u36 36),(R u14 (R u12 Z471 12) 14),(R u14 (R u12 Z471 12) 14)⟩,(R Z1335 u89 89),(R (R Z2191 u44 44) u59 59),(R Z3315 u127 127)⟩,⟨⟨(R (R u14 Z697 14) u16 16),Z4091,(R (R u14 Z697 14) u16 16),(R (R u14 Z697 14) u16 16)⟩,(R u63 Z1572 63),(R u63 Z2398 63),Z3519⟩,⟨Z980,Z1796,Z2680,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3767,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1029,Z1864,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u14 Z262 14),Z3963,(R u14 Z262 14),(R u14 Z262 14)⟩,Z1191,Z2025,(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨(R u12 Z520 12),Z4043,(R u12 Z520 12),(R u12 Z520 12)⟩,Z1429,Z2266,Z3359⟩,⟨⟨Z813,Z4115,Z813,Z813⟩,Z1637,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3575⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3820,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1052 21),(R u101 Z1889 101),Z2802⟩,⟨⟨Z365,Z3982,Z365,Z365⟩,Z1216,Z2052,(R u122 Z3090 122)⟩,⟨⟨(R Z562 u76 76),Z4061,(R Z562 u76 76),(R Z562 u76 76)⟩,Z1500,Z2330,Z3436⟩,⟨⟨Z901,Z4133,Z901,Z901⟩,Z1659,Z2548,Z3620⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3861,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1080 21),(R u37 Z1911 37),(R Z2856 u127 127)⟩,⟨⟨Z429,Z4007,Z429,Z429⟩,(R u57 Z1248 57),Z2124,Z3302⟩,⟨⟨Z663,(R Z4079 u36 36),Z663,Z663⟩,Z1554,(R Z2380 u78 78),Z3496⟩,⟨⟨Z946,Z4151,Z946,Z946⟩,Z1753,Z2630,Z3689⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3901,(R u12 Z146 12),(R u12 Z146 12)⟩,(R u21 Z1143 21),(R u37 Z1961 37),Z2901⟩,⟨⟨(R u12 Z475 12),Z4026,(R u12 Z475 12),(R u12 Z475 12)⟩,(R (R Z1364 u28 28) u59 59),Z2201,Z3321⟩,⟨⟨(R Z746 u16 16),Z4096,(R Z746 u16 16),(R Z746 u16 16)⟩,Z1582,(R u63 Z2402 63),Z3525⟩,⟨Z985,Z1801,Z2685,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3783,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1035,Z1868,(R Z2777 u62 62)⟩,⟨⟨(R (R Z295 u69 69) u78 78),Z3968,(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,Z1195,(R Z2033 u36 36),(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z531,Z4047,Z531,Z531⟩,(R Z1444 u76 76),(R u37 Z2278 37),Z3380⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4119,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1643,Z2468,Z3606⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3825,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1061 85),(R u101 Z1894 101),Z2812⟩,⟨⟨(R Z378 u16 16),Z3988,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1221,Z2057,(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),Z4066,(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,Z1511,(R u14 Z2342 14),Z3446⟩,⟨⟨Z920,Z4137,Z920,Z920⟩,(R u37 (R u1 Z1678 1) 37),(R (R Z2563 u52 52) u58 58),Z3639⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3866,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u85 Z1106 85),(R u101 Z1932 101),Z2869⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z4012,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,Z1293,(R (R Z2141 u44 44) u58 58),Z3306⟩,⟨⟨(R u14 Z678 14),Z4083,(R u14 Z678 14),(R u14 Z678 14)⟩,(R u63 Z1560 63),Z2386,Z3505⟩,⟨⟨Z957,Z4156,Z957,Z957⟩,Z1761,(R Z2643 u113 113),Z3696⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z3906 u36 36),(R u12 Z158 12),(R u12 Z158 12)⟩,(R u85 Z1159 85),(R u37 Z1972 37),Z2909⟩,⟨⟨Z479,Z4030,Z479,Z479⟩,Z1373,(R Z2218 u105 105),Z3326⟩,⟨⟨Z751,(R Z4100 u62 62),Z751,Z751⟩,Z1591,Z2413,Z3546⟩,⟨Z992,Z1817,Z2691,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3789,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1039,(R u37 Z1874 37),Z2792⟩,⟨⟨Z309,Z3972,Z309,Z309⟩,Z1200,Z2044,(R u122 Z2998 122)⟩,⟨⟨Z551,(R Z4053 u36 36),Z551,Z551⟩,(R u21 Z1452 21),(R u37 Z2290 37),Z3422⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4124,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1650,Z2483,Z3612⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3833,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1066 85),(R u101 Z1901 101),(R u63 Z2823 63)⟩,⟨⟨Z402,(R Z3994 u36 36),Z402,Z402⟩,Z1225,(R u57 Z2067 57),(R Z3208 u125 125)⟩,⟨⟨Z618,Z4070,Z618,Z618⟩,Z1527,Z2356,Z3458⟩,⟨⟨Z925,Z4142,Z925,Z925⟩,Z1729,Z2594,Z3649⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3881,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1128,(R u101 Z1937 101),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u12 Z463 12),Z4018,(R u12 Z463 12),(R u12 Z463 12)⟩,(R (R Z1311 u28 28) u58 58),(R u122 Z2163 122),Z3310⟩,⟨⟨(R (R u14 Z692 14) u16 16),Z4087,(R (R u14 Z692 14) u16 16),(R (R u14 Z692 14) u16 16)⟩,(R u63 Z1566 63),(R u63 Z2390 63),Z3510⟩,⟨⟨Z967,Z4162,Z967,Z967⟩,Z1782,Z2676,Z3708⟩⟩,⟨⟨⟨Z180,Z3910,Z180,Z180⟩,(R u85 Z1169 85),(R u101 Z1996 101),(R u57 Z2924 57)⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z4035,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,(R (R Z1389 u89 89) u123 123),Z2250,Z3333⟩,⟨⟨Z764,(R Z4106 u36 36),Z764,Z764⟩,Z1608,Z2426,Z3563⟩,⟨(R (R Z1013 u28 28) u52 52),Z1849,Z2695,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3763,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1023,Z1857,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R Z192 u76 76),Z3915,(R Z192 u76 76),(R Z192 u76 76)⟩,Z1188,Z2019,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u12 Z517 12),Z4040,(R u12 Z517 12),(R u12 Z517 12)⟩,Z1422,Z2257,Z3352⟩,⟨⟨Z776,(R Z4111 u36 36),Z776,Z776⟩,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R Z2456 u44 44) u64 64),Z3570⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3816,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u21 Z1048 21),(R u37 Z1882 37),Z2797⟩,⟨⟨(R Z347 u69 69),Z3977,(R Z347 u69 69),(R Z347 u69 69)⟩,Z1206,Z2049,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z558,Z4058,Z558,Z558⟩,(R u85 Z1481 85),(R u101 Z2317 101),Z3432⟩,⟨⟨Z897,Z4129,Z897,Z897⟩,Z1656,(R u57 Z2490 57),Z3617⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3858,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1076,(R u37 Z1908 37),Z2839⟩,⟨⟨(R u1 Z417 1),Z4001,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u57 Z1239 57),(R u57 Z2083 57),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨Z656,Z4075,Z656,Z656⟩,(R Z1547 u78 78),Z2369,Z3489⟩,⟨⟨Z943,Z4148,Z943,Z943⟩,Z1749,(R (R Z2616 u52 52) u59 59),Z3666⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3897,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1140 21),Z1958,Z2893⟩,⟨⟨(R u14 (R u12 Z472 12) 14),Z4023,(R u14 (R u12 Z472 12) 14),(R u14 (R u12 Z472 12) 14)⟩,Z1341,(R (R Z2193 u44 44) u59 59),Z3317⟩,⟨⟨Z724,Z4092,Z724,Z724⟩,(R u63 Z1573 63),(R u63 Z2399 63),Z3521⟩,⟨Z982,Z1797,Z2681,Z3716⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3775,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1032,Z1865,Z2753⟩,⟨⟨(R Z270 u5 5),Z3964,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1192,Z2026,(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨(R u12 Z521 12),Z4044,(R u12 Z521 12),(R u12 Z521 12)⟩,Z1431,(R Z2272 u76 76),Z3372⟩,⟨⟨Z823,Z4116,Z823,Z823⟩,Z1638,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3577⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3821,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u21 Z1057 21),(R u101 Z1890 101),Z2804⟩,⟨⟨Z366,Z3983,Z366,Z366⟩,Z1217,Z2054,(R u122 Z3091 122)⟩,⟨⟨(R u12 Z567 12),Z4062,(R u12 Z567 12),(R u12 Z567 12)⟩,Z1501,(R u14 Z2333 14),Z3437⟩,⟨⟨Z903,Z4134,Z903,Z903⟩,(R u37 (R u1 Z1666 1) 37),Z2551,Z3632⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3862,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1081 21),(R u37 Z1912 37),(R Z2858 u127 127)⟩,⟨⟨(R u65 Z434 65),Z4008,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u57 Z1251 57),Z2135,Z3303⟩,⟨⟨(R (R Z665 u69 69) u78 78),(R Z4080 u36 36),(R (R Z665 u69 69) u78 78),(R (R Z665 u69 69) u78 78)⟩,(R u63 Z1557 63),Z2382,Z3500⟩,⟨⟨Z953,(R Z4152 u62 62),Z953,Z953⟩,Z1754,Z2639,Z3690⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3902,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u21 Z1144 21),(R u37 Z1969 37),Z2906⟩,⟨⟨(R u14 Z476 14),Z4027,(R u14 Z476 14),(R u14 Z476 14)⟩,(R (R Z1365 u28 28) u59 59),Z2205,Z3322⟩,⟨⟨(R Z747 u16 16),Z4097,(R Z747 u16 16),(R Z747 u16 16)⟩,Z1584,Z2404,Z3540⟩,⟨Z988,Z1808,Z2686,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3784,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1036,Z1869,(R Z2778 u62 62)⟩,⟨⟨(R (R Z297 u69 69) u78 78),(R Z3969 u36 36),(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,Z1196,(R Z2034 u36 36),(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨Z532,(R Z4048 u62 62),Z532,Z532⟩,(R Z1446 u76 76),(R u37 Z2281 37),Z3384⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4120,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1644,Z2469,Z3608⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3827,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1062 85),(R u101 Z1895 101),Z2813⟩,⟨⟨(R Z379 u16 16),Z3989,(R Z379 u16 16),(R Z379 u16 16)⟩,Z1222,Z2058,(R u57 Z3124 57)⟩,⟨⟨(R (R (R u12 Z589 12) u28 28) u44 44),(R Z4067 u36 36),(R (R (R u12 Z589 12) u28 28) u44 44),(R (R (R u12 Z589 12) u28 28) u44 44)⟩,(R u14 Z1512 14),(R u14 Z2344 14),Z3451⟩,⟨⟨Z921,Z4138,Z921,Z921⟩,(R u101 (R u65 Z1692 65) 101),(R (R Z2565 u52 52) u58 58),Z3641⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3868,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1109 85),(R u101 Z1933 101),Z2875⟩,⟨⟨Z459,(R Z4013 u62 62),Z459,Z459⟩,Z1305,(R Z2142 u58 58),Z3307⟩,⟨⟨(R u14 Z681 14),Z4084,(R u14 Z681 14),(R u14 Z681 14)⟩,(R u63 Z1562 63),Z2387,Z3506⟩,⟨⟨Z959,Z4157,Z959,Z959⟩,Z1762,(R (R Z2644 u113 113) u123 123),Z3697⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3907,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u85 Z1166 85),(R u101 Z1985 101),Z2910⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4031,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,Z1375,(R (R Z2219 u105 105) u123 123),Z3327⟩,⟨⟨Z754,(R Z4103 u36 36),Z754,Z754⟩,Z1596,Z2415,Z3551⟩,⟨Z995,Z1845,Z2692,Z3755⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3792,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1040,(R u37 Z1875 37),Z2793⟩,⟨⟨(R Z326 u5 5),Z3973,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1201,Z2045,Z3052⟩,⟨⟨Z554,Z4054,Z554,Z554⟩,(R u21 Z1458 21),(R u37 Z2291 37),Z3425⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4125,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1651,Z2484,Z3613⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3835,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1068 85),(R u101 (R Z1904 u69 69) 101),(R u63 Z2824 63)⟩,⟨⟨Z404,Z3995,Z404,Z404⟩,Z1226,(R u57 Z2070 57),(R u63 Z3231 63)⟩,⟨⟨(R u14 Z619 14),Z4071,(R u14 Z619 14),(R u14 Z619 14)⟩,Z1530,Z2358,Z3460⟩,⟨⟨Z931,Z4143,Z931,Z931⟩,Z1730,Z2606,Z3651⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3882,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1129,(R u101 Z1939 101),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u14 Z465 14),Z4019,(R u14 Z465 14),(R u14 Z465 14)⟩,(R (R Z1312 u28 28) u58 58),(R Z2165 u105 105),(R Z3311 u127 127)⟩,⟨⟨(R (R u14 Z693 14) u16 16),Z4088,(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,(R u63 Z1569 63),(R u63 Z2392 63),Z3512⟩,⟨⟨Z969,(R Z4163 u62 62),Z969,Z969⟩,Z1785,Z2677,Z3710⟩⟩,⟨⟨⟨Z183,Z3911,Z183,Z183⟩,(R u85 Z1170 85),(R u101 Z1997 101),(R u57 Z2925 57)⟩,⟨⟨Z512,Z4036,Z512,Z512⟩,(R (R Z1390 u89 89) u123 123),Z2251,Z3337⟩,⟨⟨Z772,(R Z4107 u36 36),Z772,Z772⟩,(R (R Z1627 u16 16) u28 28),(R Z2432 u127 127),Z3564⟩,⟨(R (R Z1014 u28 28) u52 52),Z1850,Z2699,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3764,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1024,Z1861,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R Z193 u76 76),(R Z3916 u62 62),(R Z193 u76 76),(R Z193 u76 76)⟩,Z1189,Z2020,(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨(R u12 Z518 12),Z4041,(R u12 Z518 12),(R u12 Z518 12)⟩,Z1425,Z2260,Z3353⟩,⟨⟨Z811,(R (R Z4112 u36 36) u62 62),Z811,Z811⟩,Z1634,(R (R Z2457 u16 16) u44 44),Z3572⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3817,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1049 21),(R u37 Z1885 37),Z2799⟩,⟨⟨(R Z349 u69 69),Z3978,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1213,Z2050,(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨(R Z559 u76 76),Z4059,(R Z559 u76 76),(R Z559 u76 76)⟩,(R u85 Z1487 85),(R (R Z2325 u105 105) u125 125),Z3433⟩,⟨⟨Z898,Z4130,Z898,Z898⟩,Z1657,Z2511,Z3618⟩⟩,⟨⟨⟨Z87,Z3859,Z87,Z87⟩,(R u21 Z1077 21),(R u37 Z1909 37),Z2842⟩,⟨⟨(R u1 Z420 1),Z4002,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u57 Z1242 57),Z2086,(R u63 (R Z3237 u59 59) 63)⟩,⟨⟨Z657,Z4076,Z657,Z657⟩,(R Z1551 u78 78),Z2372,Z3491⟩,⟨⟨Z944,Z4149,Z944,Z944⟩,Z1750,(R (R Z2618 u52 52) u59 59),Z3668⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3899,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1141 21),(R u37 Z1959 37),Z2896⟩,⟨⟨(R u12 Z473 12),Z4024,(R u12 Z473 12),(R u12 Z473 12)⟩,Z1358,(R (R Z2194 u44 44) u59 59),Z3318⟩,⟨⟨Z737,Z4093,Z737,Z737⟩,Z1574,Z2400,Z3522⟩,⟨Z983,Z1799,Z2682,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3776,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1033,Z1866,Z2765⟩,⟨⟨Z289,Z3965,Z289,Z289⟩,Z1193,Z2027,(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨(R u12 Z522 12),Z4045,(R u12 Z522 12),(R u12 Z522 12)⟩,Z1438,(R Z2273 u76 76),Z3375⟩,⟨⟨(R (R Z824 u76 76) u78 78),Z4117,(R (R Z824 u76 76) u78 78),(R (R Z824 u76 76) u78 78)⟩,Z1640,Z2463,Z3578⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3823,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1891 101),Z2806⟩,⟨⟨Z372,Z3984,Z372,Z372⟩,Z1218,Z2055,(R Z3103 u123 123)⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R Z4063 u62 62),(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,(R u14 Z1503 14),(R u14 Z2336 14),Z3439⟩,⟨⟨Z904,Z4135,Z904,Z904⟩,(R u37 (R u1 Z1672 1) 37),Z2560,Z3633⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3863,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1083 21),(R u37 Z1913 37),Z2859⟩,⟨⟨(R u65 Z437 65),Z4010,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1256,(R (R Z2138 u44 44) u58 58),Z3304⟩,⟨⟨(R (R Z666 u69 69) u78 78),Z4081,(R (R Z666 u69 69) u78 78),(R (R Z666 u69 69) u78 78)⟩,Z1558,Z2383,Z3501⟩,⟨⟨Z954,Z4154,Z954,Z954⟩,Z1756,(R (R Z2641 u113 113) u123 123),Z3691⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3903,(R u12 Z152 12),(R u12 Z152 12)⟩,Z1154,(R u37 Z1970 37),Z2907⟩,⟨⟨(R u14 Z477 14),Z4028,(R u14 Z477 14),(R u14 Z477 14)⟩,(R (R Z1366 u28 28) u59 59),Z2214,Z3323⟩,⟨⟨(R Z748 u16 16),Z4098,(R Z748 u16 16),(R Z748 u16 16)⟩,Z1585,Z2409,Z3543⟩,⟨Z989,Z1811,Z2689,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3786,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1037,Z1870,Z2790⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z3970,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,Z1197,Z2042,(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨Z538,Z4050,Z538,Z538⟩,Z1447,(R u37 Z2284 37),Z3399⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4121,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1646,Z2474,Z3610⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3829,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1064 85),(R u101 Z1896 101),(R u63 Z2814 63)⟩,⟨⟨Z384,Z3991,Z384,Z384⟩,Z1223,Z2060,(R u122 Z3202 122)⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z4068,(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,(R u14 Z1514 14),(R u14 Z2347 14),Z3452⟩,⟨⟨Z922,(R Z4139 u62 62),Z922,Z922⟩,(R u101 (R u65 Z1698 65) 101),(R (R Z2567 u52 52) u58 58),Z3644⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3875,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1111 85),(R u101 Z1934 101),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u14 (R u12 Z460 12) 14),(R Z4014 u62 62),(R u14 (R u12 Z460 12) 14),(R u14 (R u12 Z460 12) 14)⟩,(R Z1309 u28 28),(R (R Z2143 u44 44) u58 58),Z3308⟩,⟨⟨(R u14 Z688 14),Z4085,(R u14 Z688 14),(R u14 Z688 14)⟩,(R u63 Z1563 63),(R u63 Z2388 63),Z3508⟩,⟨⟨Z960,(R Z4158 u62 62),Z960,Z960⟩,Z1763,(R (R Z2646 u113 113) u123 123),Z3703⟩⟩,⟨⟨⟨Z177,Z3908,Z177,Z177⟩,(R u85 Z1167 85),(R u101 Z1987 101),Z2911⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z4032 u62 62),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,Z1384,(R (R Z2220 u105 105) u123 123),Z3328⟩,⟨⟨Z762,(R Z4104 u36 36),Z762,Z762⟩,(R Z1605 u127 127),Z2417,Z3557⟩,⟨Z1001,Z1846,Z2693,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3810,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1041,(R u37 Z1878 37),Z2794⟩,⟨⟨Z331,Z3974,Z331,Z331⟩,Z1202,Z2046,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z555,Z4055,Z555,Z555⟩,(R u21 Z1461 21),(R u37 Z2296 37),Z3427⟩,⟨⟨Z883,Z4126,Z883,Z883⟩,Z1653,Z2485,Z3614⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3837,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1069 85),Z1905,(R u63 Z2826 63)⟩,⟨⟨Z406,Z3996,Z406,Z406⟩,Z1227,(R u57 Z2074 57),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨(R u14 Z621 14),Z4072,(R u14 Z621 14),(R u14 Z621 14)⟩,Z1537,Z2361,Z3465⟩,⟨⟨Z934,Z4144,Z934,Z934⟩,Z1732,Z2610,Z3661⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3883,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1130 21),(R u101 Z1940 101),Z2886⟩,⟨⟨Z469,Z4020,Z469,Z469⟩,(R Z1313 u58 58),Z2170,(R Z3312 u127 127)⟩,⟨⟨(R (R u14 Z694 14) u16 16),Z4089,(R (R u14 Z694 14) u16 16),(R (R u14 Z694 14) u16 16)⟩,Z1570,(R u63 Z2394 63),Z3515⟩,⟨⟨Z970,(R Z4165 u62 62),Z970,Z970⟩,(R Z1787 u36 36),Z2678,Z3712⟩⟩,⟨⟨⟨Z186,Z3912,Z186,Z186⟩,(R u85 Z1171 85),(R u101 Z1998 101),(R u57 Z2926 57)⟩,⟨⟨(R u12 Z513 12),Z4037,(R u12 Z513 12),(R u12 Z513 12)⟩,(R (R Z1391 u89 89) u123 123),Z2252,Z3339⟩,⟨⟨Z773,(R Z4108 u36 36),Z773,Z773⟩,(R (R Z1628 u28 28) u64 64),(R Z2434 u127 127),Z3566⟩,⟨(R (R Z1015 u28 28) u52 52),Z1851,Z2700,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3765,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1028,Z1862,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u14 Z258 14),Z3962,(R u14 Z258 14),(R u14 Z258 14)⟩,Z1190,Z2021,(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨(R u12 Z519 12),Z4042,(R u12 Z519 12),(R u12 Z519 12)⟩,Z1427,Z2263,Z3357⟩,⟨⟨Z812,Z4114,Z812,Z812⟩,Z1635,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3574⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3818,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1050 21),(R u37 (R Z1888 u5 5) 37),Z2801⟩,⟨⟨Z353,(R Z3979 u62 62),Z353,Z353⟩,Z1215,Z2051,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R Z560 u76 76),Z4060,(R Z560 u76 76),(R Z560 u76 76)⟩,(R (R Z1496 u89 89) u125 125),Z2329,Z3434⟩,⟨⟨Z899,(R Z4131 u62 62),Z899,Z899⟩,Z1658,Z2541,Z3619⟩⟩,⟨⟨⟨Z88,Z3860,Z88,Z88⟩,(R u21 Z1078 21),(R u37 Z1910 37),(R Z2853 u127 127)⟩,⟨⟨(R u1 Z421 1),Z4004,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u57 Z1245 57),Z2117,Z3301⟩,⟨⟨Z660,(R Z4077 u62 62),Z660,Z660⟩,Z1553,(R Z2377 u78 78),Z3495⟩,⟨⟨Z945,Z4150,Z945,Z945⟩,Z1751,(R (R Z2619 u52 52) u59 59),Z3670⟩⟩,⟨⟨⟨Z141,Z3900,Z141,Z141⟩,(R u21 Z1142 21),(R u37 Z1960 37),Z2897⟩,⟨⟨(R u12 Z474 12),Z4025,(R u12 Z474 12),(R u12 Z474 12)⟩,(R (R Z1363 u28 28) u59 59),(R (R Z2195 u44 44) u59 59),Z3319⟩,⟨⟨Z743,Z4095,Z743,Z743⟩,Z1580,(R u63 Z2401 63),Z3524⟩,⟨Z984,Z1800,Z2683,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3780,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1034,Z1867,Z2766⟩,⟨⟨(R (R Z294 u69 69) u78 78),Z3966,(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,Z1194,Z2031,(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨Z528,Z4046,Z528,Z528⟩,(R Z1443 u76 76),Z2276,Z3378⟩,⟨⟨(R (R Z825 u76 76) u78 78),Z4118,(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,Z1641,Z2465,Z3579⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3824,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1060 85),(R u101 Z1892 101),(R u63 Z2811 63)⟩,⟨⟨(R Z375 u16 16),Z3986,(R Z375 u16 16),(R Z375 u16 16)⟩,Z1219,Z2056,(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z4065,(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,(R u14 Z1506 14),Z2340,Z3445⟩,⟨⟨Z906,Z4136,Z906,Z906⟩,(R u37 (R u1 Z1677 1) 37),(R (R Z2562 u52 52) u58 58),Z3635⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3864,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u21 Z1085 21),(R u37 Z1914 37),Z2863⟩,⟨⟨(R u65 Z443 65),Z4011,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1288,(R (R Z2140 u44 44) u58 58),Z3305⟩,⟨⟨(R (R Z668 u69 69) u78 78),Z4082,(R (R Z668 u69 69) u78 78),(R (R Z668 u69 69) u78 78)⟩,Z1559,(R u63 Z2385 63),Z3503⟩,⟨⟨Z956,Z4155,Z956,Z956⟩,Z1759,(R (R Z2642 u113 113) u123 123),Z3694⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3905,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u85 Z1156 85),(R u37 Z1971 37),Z2908⟩,⟨⟨(R u14 Z478 14),Z4029,(R u14 Z478 14),(R u14 Z478 14)⟩,Z1372,(R (R Z2217 u105 105) u123 123),Z3325⟩,⟨⟨(R Z749 u16 16),(R Z4099 u62 62),(R Z749 u16 16),(R Z749 u16 16)⟩,Z1587,Z2412,Z3545⟩,⟨Z990,Z1814,Z2690,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3787,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1038,(R u37 Z1873 37),Z2791⟩,⟨⟨Z308,Z3971,Z308,Z308⟩,Z1199,Z2043,(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨Z550,Z4052,Z550,Z550⟩,(R u21 Z1449 21),(R u37 Z2287 37),Z3410⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R Z4122 u62 62),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1649,Z2482,Z3611⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3830,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1065 85),(R u101 Z1898 101),(R u63 Z2815 63)⟩,⟨⟨Z400,Z3992,Z400,Z400⟩,Z1224,Z2061,(R u122 Z3203 122)⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),Z4069,(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,(R u14 Z1517 14),(R Z2350 u62 62),Z3454⟩,⟨⟨Z923,Z4141,Z923,Z923⟩,Z1712,(R Z2590 u113 113),Z3645⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3880,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1112 85),(R u101 Z1936 101),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u12 Z462 12),Z4017,(R u12 Z462 12),(R u12 Z462 12)⟩,(R (R Z1310 u28 28) u58 58),(R u122 Z2160 122),Z3309⟩,⟨⟨(R u14 Z689 14),Z4086,(R u14 Z689 14),(R u14 Z689 14)⟩,Z1565,Z2389,Z3509⟩,⟨⟨Z962,(R Z4159 u62 62),Z962,Z962⟩,Z1765,Z2674,Z3707⟩⟩,⟨⟨⟨Z179,Z3909,Z179,Z179⟩,(R u85 Z1168 85),(R u101 Z1995 101),(R u57 Z2923 57)⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z4034,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,(R Z1388 u89 89),(R (R Z2222 u105 105) u123 123),Z3331⟩,⟨⟨Z763,(R Z4105 u36 36),Z763,Z763⟩,Z1606,Z2421,Z3559⟩,⟨(R (R Z1011 u28 28) u52 52),Z1847,Z2694,Z3757⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3811,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1044 21),(R u37 Z1879 37),Z2795⟩,⟨⟨Z334,Z3975,Z334,Z334⟩,Z1203,Z2047,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z556,Z4056,Z556,Z556⟩,(R u21 Z1462 21),(R u101 Z2304 101),Z3428⟩,⟨⟨Z894,Z4127,Z894,Z894⟩,Z1654,Z2486,Z3615⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3841,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1073 85),(R u37 Z1906 37),Z2829⟩,⟨⟨(R u1 Z408 1),Z3998,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1228,(R u57 Z2076 57),(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨⟨(R u14 Z622 14),Z4073,(R u14 Z622 14),(R u14 Z622 14)⟩,Z1539,Z2366,Z3467⟩,⟨⟨Z936,Z4145,Z936,Z936⟩,(R Z1734 u36 36),Z2613,Z3663⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3884,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1131 21),(R u101 Z1941 101),Z2888⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z4021,(R u14 (R u12 Z470 12) 14),(R u14 (R u12 Z470 12) 14)⟩,(R (R Z1314 u28 28) u58 58),Z2188,(R Z3314 u127 127)⟩,⟨⟨(R u14 Z696 14),Z4090,(R u14 Z696 14),(R u14 Z696 14)⟩,(R u63 Z1571 63),Z2395,Z3517⟩,⟨Z971,(R Z1788 u36 36),Z2679,Z3713⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3913,(R Z188 u76 76),(R Z188 u76 76)⟩,Z1182,Z2009,(R u57 Z2927 57)⟩,⟨⟨(R u12 Z515 12),(R Z4038 u36 36),(R u12 Z515 12),(R u12 Z515 12)⟩,(R (R Z1393 u89 89) u123 123),Z2254,Z3341⟩,⟨⟨Z774,(R Z4109 u36 36),Z774,Z774⟩,(R (R (R Z1629 u16 16) u28 28) u64 64),Z2435,Z3568⟩,⟨Z1020,Z1852,(R u37 (R u21 Z2710 21) 37),Z3761⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
