import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1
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
private def s2720568 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 876628) (lf 57349) (lf 57349)) (lf 15906218149) (lf 7449731087) (lf 2072701)) (node (lf 11745239183) (lf 522450545680990228) (lf 8389369933) (lf 3260709)) (node (lf 6241296397) (lf 106115557138605) (lf 7047274537) (lf 3309935)) (node (lf 88859811084653856798556166) (lf 1728707) (lf 974931) (lf 11275165736))) (node (node (node (lf 873787397950718084) (lf 1925216) (lf 873787397950718084) (lf 873787397950718084)) (lf 12819226791) (lf 14027448465) (lf 2089087)) (node (lf 3422740499) (lf 279253416822489110) (lf 53332689952801) (lf 3211569)) (node (lf 1319057) (lf 11732696719070832541742) (lf 1925347) (lf 13087408144)) (node (lf 22542605918217) (lf 12027736546106338197510) (lf 2023635) (lf 12080513076))) (node (node (node (lf 1105927) (lf 1925232) (lf 1105927) (lf 1105927)) (lf 62126769446957) (lf 531476438915366982) (lf 9408965512754617893054)) (node (lf 12147925139) (lf 8254890043) (lf 4280131071041755430948) (lf 3342661)) (node (lf 29139809902597) (lf 17114325167) (lf 139104127393965) (lf 548899)) (node (lf 1044928033423917192) (lf 876635) (lf 7852564533) (lf 13087801408))) (node (node (lf 9731907719) (lf 3691421747) (lf 1810525) (lf 3211529)) (node (lf 1319061) (lf 4094124085) (lf 4353927054535982596134) (lf 3277139)) (node (lf 125906229502117) (lf 141300197744817) (lf 1076488969238724782) (lf 917539)) (node (lf 1532067) (lf 6241755205) (lf 17114783975) (lf 1597536)))) (node (node (node (node (lf 155655) (lf 17046683732) (lf 155655) (lf 155655)) (lf 3288719399) (lf 16040714439) (lf 563017031416119356)) (node (lf 1187857) (lf 103915996881045) (lf 69825498701915) (lf 3211559)) (node (lf 855771900466610318) (lf 1135012671898730668) (lf 7584161833) (lf 3187075)) (node (lf 127005338443943) (lf 46734412128261) (lf 1007667) (lf 139649252048936))) (node (node (node (lf 4630585349) (lf 126459138850916) (lf 4630585349) (lf 4630585349)) (lf 16040452239) (lf 5704933395) (lf 69826438225983)) (node (lf 14161191059) (lf 531458844581478422) (lf 53332622835744) (lf 3309875)) (node (lf 1335331) (lf 106115691372719) (lf 62129722662989) (lf 15771762704)) (node (lf 468400752277372936) (lf 1908935) (lf 1859763) (lf 13087719478))) (node (node (node (lf 4764917767) (lf 17047576702) (lf 4764917767) (lf 4764917767)) (lf 62126769446929) (lf 531476438915268630) (lf 17249042624)) (node (lf 47832446984211) (lf 8254873627) (lf 9003074085041039229092) (lf 3260743)) (node (lf 55528894341157) (lf 35738356260897) (lf 69826572574823) (lf 704547)) (node (lf 483373) (lf 1794253) (lf 16443547829) (lf 125357211287616))) (node (node (lf 11342520453) (lf 3691405331) (lf 68725718605909) (lf 3244303)) (node (lf 12550627475) (lf 4362575925) (lf 9076870068535266394310) (lf 3318163)) (node (lf 8412490009117514285188) (lf 869299194305052832) (lf 62129856946225) (lf 17046683683)) (node (lf 3288703013) (lf 15906611405) (lf 8523849851) (lf 876611)))) (node (node (node (node (lf 1106053) (lf 876630) (lf 1106053) (lf 1106053)) (lf 7449468967) (lf 1712209) (lf 563013732344234044)) (node (lf 2951695233922430500872) (lf 1098977826827436180) (lf 69825364451415) (lf 3326247)) (node (lf 999903581619536014) (lf 69823350956091) (lf 15638241449) (lf 3309947)) (node (lf 127005875364007) (lf 15369609413) (lf 4501537042519412064306) (lf 13087703092))) (node (node (node (lf 4630814725) (lf 138553766936676) (lf 4630814725) (lf 4630814725)) (lf 26941189333009) (lf 14698569875) (lf 572024230268092478)) (node (lf 1220629) (lf 1107989974220161190) (lf 106993846205060452603936802) (lf 3244351)) (node (lf 811043) (lf 140200686117039) (lf 62129722466349) (lf 11274616867)) (node (lf 97318121824393) (lf 1908945) (lf 1024117) (lf 125356540198966))) (node (node (lf 11208351879) (lf 106114751766697) (lf 6376087635) (lf 3227907)) (node (lf 1237139) (lf 16845873339) (lf 9003074085041038983332) (lf 3195211)) (node (lf 88255274414894044026257412) (lf 35738289143856) (lf 69826572574767) (lf 15301640227)) (node (lf 876603) (lf 1925327) (lf 974935) (lf 12885819456))) (node (node (lf 1187977) (lf 12148170899) (lf 68725987057749) (lf 3293463)) (node (lf 1812111373) (lf 8389140541) (lf 9076870068535266164902) (lf 3228003)) (node (lf 25841275035655) (lf 1153027620231053472) (lf 508967238281003088) (lf 105564391079976)) (node (lf 7315234853) (lf 5436465223) (lf 8523833403) (lf 1597552)))) (node (node (node (node (lf 1335431) (lf 17046683734) (lf 1335431) (lf 1335431)) (lf 11879702695) (lf 62128917192721) (lf 9445872513900345000124)) (node (lf 7674638256168252850312) (lf 34638307680295) (lf 17114587343) (lf 3260715)) (node (lf 6509830161) (lf 69823216705591) (lf 876643) (lf 92368640737296)) (node (lf 8486285992611741450374) (lf 56630687948871) (lf 2007251) (lf 125356405981236))) (node (node (node (lf 11074183301) (lf 15435956326) (lf 11074183301) (lf 11074183301)) (lf 35737416605737) (lf 522468140014780436) (lf 9445881521099734106302)) (node (lf 3556941829) (lf 9076653868811560468630) (lf 55531981545509) (lf 3350935)) (node (lf 1859747) (lf 17114325179) (lf 110016824881924623630434348) (lf 12214255651)) (node (lf 128104447385737) (lf 745549) (lf 8389566565) (lf 12214730806))) (node (node (lf 7305658333200028598407) (lf 864788446912544936) (lf 14967087323) (lf 3318163)) (node (lf 12282159239) (lf 1548349) (lf 61029808365607) (lf 3342667)) (node (lf 99517145063557) (lf 35738154827808) (lf 110621361578709332567638062) (lf 876579)) (node (lf 1925293) (lf 1679437) (lf 8523800631) (lf 1597524))) (node (node (lf 112711552868493) (lf 1482805) (lf 8389402717) (lf 3211553)) (node (lf 4093911061) (lf 8389107757) (lf 7047274597) (lf 3309933)) (node (lf 56627600613383) (lf 680003) (lf 1007733) (lf 11274993704)) (node (lf 12685025453) (lf 7449731143) (lf 16980598971) (lf 704596))))) (node (node (node (node (node (lf 155653) (lf 1925204) (lf 155653) (lf 155653)) (lf 15906349229) (lf 4058707078566841466894) (lf 68727732019293)) (node (lf 13892722831) (lf 522446697188851732) (lf 14832845004) (lf 3309861)) (node (lf 6241624085) (lf 139101174472885) (lf 7584161893) (lf 3342703)) (node (lf 88859811120685952352403462) (lf 1859779) (lf 974899) (lf 15771959336))) (node (node (node (lf 1089541) (lf 917600) (lf 1089541) (lf 1089541)) (lf 11745419407) (lf 14027432081) (lf 69827243663455)) (node (lf 3025491222364862709779) (lf 531458844581576742) (lf 53332622934096) (lf 3309873)) (node (lf 1581217) (lf 106115691405495) (lf 2056427) (lf 9664364560)) (node (lf 26940786663433) (lf 15503843527) (lf 2023603) (lf 138550545711156))) (node (node (node (lf 1543577607) (lf 16912449643) (lf 1543577607) (lf 1543577607)) (lf 35737416572945) (lf 423386199232135190) (lf 141304359002305)) (node (lf 12147925125) (lf 4228341811) (lf 4280113054993776934948) (lf 3162439)) (node (lf 55528894308389) (lf 9371810785588751548590) (lf 1067481769849749676) (lf 1597475)) (node (lf 1044931881915957384) (lf 12175328519692063703106) (lf 7852433461) (lf 12885590080))) (node (node (lf 11342520455) (lf 3959857203) (lf 53332555817045) (lf 3293449)) (node (lf 87970997764232) (lf 68723570860085) (lf 4353900032388126785574) (lf 3162463)) (node (lf 125905692565637) (lf 106115557105825) (lf 1144045712696787118) (lf 1335408)) (node (lf 1925307) (lf 7315497029) (lf 17114783927) (lf 15301640259)))) (node (node (node (node (lf 286727) (lf 786518) (lf 286727) (lf 286727)) (lf 4228259887) (lf 16040845519) (lf 563017031415988284)) (node (lf 26940249612297) (lf 846776247694688404) (lf 53332690001999) (lf 3227943)) (node (lf 999887088542466190) (lf 1135011022429913260) (lf 15638257893) (lf 3195259)) (node (lf 100616656707719) (lf 55531042021381) (lf 811091) (lf 100067638165556))) (node (node (node (lf 4630618117) (lf 15301697636) (lf 4630618117) (lf 4630618117)) (lf 8781505959783715618958) (lf 6107619411) (lf 572024230805094494)) (node (lf 14161207443) (lf 4353710854812276670486) (lf 53332488618016) (lf 3326259)) (node (lf 303139) (lf 12953575607) (lf 62129722662957) (lf 9664593936)) (node (lf 468400752277356552) (lf 1630345) (lf 1728691) (lf 12214501430))) (node (node (node (lf 4765048839) (lf 16912449648) (lf 4765048839) (lf 4765048839)) (lf 91882494649641645491191824) (lf 1794139) (lf 3162371)) (node (lf 47832446984199) (lf 4501284810151336230938) (lf 8707908163813707907236) (lf 3293511)) (node (lf 55528894275589) (lf 35738356162593) (lf 62129856897103) (lf 1335382)) (node (lf 385059) (lf 1925325) (lf 2023543) (lf 126456722931776))) (node (node (lf 1122437) (lf 92484965266054652776169490) (lf 6241869909) (lf 3211543)) (node (lf 14698373275) (lf 68723839311925) (lf 9076870068535266394278) (lf 3342687)) (node (lf 8412526040113556504708) (lf 1153027620231151792) (lf 62129856716849) (lf 17046986878)) (node (lf 4094042157) (lf 14832738445) (lf 8389615707) (lf 1925187)))) (node (node (node (node (lf 1335429) (lf 1925206) (lf 1335429) (lf 1335429)) (lf 4228243471) (lf 62128917192783) (lf 141304224653501)) (node (lf 2951695242168969052172) (lf 9002857884217955877012) (lf 69825364418639) (lf 3162411)) (node (lf 999903581216882830) (lf 35738356211759) (lf 1925227) (lf 3342715)) (node (lf 127005338427527) (lf 15369543813) (lf 2023669) (lf 12080283700))) (node (node (node (lf 10000343173) (lf 139653278580836) (lf 10000343173) (lf 10000343173)) (lf 62125695688745) (lf 119860928987282) (lf 572022031244836926)) (node (lf 3556941843) (lf 1107989974220161174) (lf 15504023779) (lf 3277119)) (node (lf 1351843) (lf 17114341567) (lf 68726792429645) (lf 11275624488)) (node (lf 128104984289447) (lf 1908873) (lf 958565) (lf 126456051843126))) (node (node (lf 11208417415) (lf 106114751766673) (lf 8255168603) (lf 3252619)) (node (lf 12282159251) (lf 12819325083) (lf 1892455) (lf 3244363)) (node (lf 99517413531813) (lf 35738289143840) (lf 69826438291535) (lf 15302156388)) (node (lf 10994736881380318609442) (lf 1794243) (lf 974903) (lf 138551351017536))) (node (node (lf 11342585993) (lf 12550856883) (lf 6510321749) (lf 3326231)) (node (lf 4093861909) (lf 4094074925) (lf 9076870067985174806694) (lf 3309923)) (node (lf 56628003282983) (lf 1153027620096835744) (lf 508967238281003056) (lf 11274838056)) (node (lf 7315365933) (lf 6376005711) (lf 8255135803) (lf 16912449603)))) (node (node (node (node (lf 1597575) (lf 15301640288) (lf 1597575) (lf 1597575)) (lf 12819243183) (lf 12396716473473078771788) (lf 9445872513899808129212)) (node (lf 7674638256168252833928) (lf 34638307680279) (lf 139652943790286) (lf 3309867)) (node (lf 6510092321) (lf 69823216672815) (lf 1007723) (lf 98965710602256)) (node (lf 8486322024707295297670) (lf 56630151012359) (lf 2007219) (lf 126455917625396))) (node (node (node (lf 13221666949) (lf 138553901154406) (lf 13221666949) (lf 13221666949)) (lf 26941055115281) (lf 522464291522641940) (lf 9445881521099733975230)) (node (lf 5704425477) (lf 1531963) (lf 59930430971973) (lf 3178821)) (node (lf 1351717) (lf 12819292335) (lf 110016824868412175078228012) (lf 12215148598)) (node (lf 792726454291169416) (lf 876621) (lf 8389566549) (lf 138550679928886))) (node (node (lf 1122313) (lf 797232803100295312) (lf 14967070875) (lf 3326211)) (node (lf 12282159251) (lf 35738222026805) (lf 56631493189671) (lf 3178833)) (node (lf 125906229469349) (lf 106115691421873) (lf 110621361574202983892762670) (lf 1925155)) (node (lf 1433763) (lf 5436448837) (lf 7986798679) (lf 704579))) (node (node (lf 112161729912964) (lf 33538661720085) (lf 68725718556749) (lf 3178789)) (node (lf 6241394709) (lf 106115557187765) (lf 57731273498665) (lf 3342701)) (node (lf 56628540203047) (lf 811075) (lf 958547) (lf 11275075624)) (node (lf 11879686285) (lf 5302181903) (lf 17114816731) (lf 786516))))) (node (node (node (node (node (lf 286725) (lf 917588) (lf 286725) (lf 286725)) (lf 15906218125) (lf 14966989007) (lf 68726792364093)) (node (lf 11745222791) (lf 522450545680875540) (lf 1826911) (lf 3326245)) (node (lf 414364153214615564) (lf 139101174472877) (lf 62129454227497) (lf 3252619)) (node (lf 100617059377319) (lf 1613893) (lf 1007715) (lf 11275206696))) (node (node (node (lf 1409359877) (lf 16912449632) (lf 1409359877) (lf 1409359877)) (lf 16040452263) (lf 5839167571) (lf 69827243663423)) (node (lf 10134659219) (lf 531458844581576726) (lf 436900847076114464) (lf 3227955)) (node (lf 12953329809) (lf 12953575611) (lf 1941613) (lf 9664380944)) (node (lf 468400752277372964) (lf 15503777927) (lf 2056419) (lf 139650057355316))) (node (node (node (lf 4764803079) (lf 16913358972) (lf 4764803079) (lf 4764803079)) (lf 62126769446953) (lf 531476438915366934) (lf 17249059068)) (node (lf 98966046916740) (lf 4228341787) (lf 4280131071041755185188) (lf 3211591)) (node (lf 55528088969221) (lf 1581121) (lf 1135037413930401964) (lf 688163)) (node (lf 1044931881915941000) (lf 1695949) (lf 16980549861) (lf 12885606464))) (node (node (lf 1122439) (lf 3557187603) (lf 68725987057755) (lf 3326217)) (node (lf 1269787) (lf 8389107771) (lf 4353927054535982366758) (lf 3211615)) (node (lf 125906229436549) (lf 141300197728433) (lf 62129856946281) (lf 16912449571)) (node (lf 1053944579064430754) (lf 5167947789) (lf 16577781943) (lf 15302418532)))) (node (node (node (node (lf 286739) (lf 15301640278) (lf 286739) (lf 286739)) (lf 7449485359) (lf 16040714383) (lf 563017030879117372)) (node (lf 1771031555610981269512) (lf 1098981675319574692) (lf 69825498701911) (lf 3260711)) (node (lf 999903581619568790) (lf 1564735) (lf 128108608659625) (lf 3219847)) (node (lf 127005875314855) (lf 11953868503918561476612) (lf 811059) (lf 105565196386356))) (node (node (node (lf 2483200005) (lf 15772450916) (lf 2483200005) (lf 2483200005)) (lf 1450033) (lf 5839151123) (lf 572024230805094462)) (node (lf 14161240211) (lf 105015642742935) (lf 1859683) (lf 3162431)) (node (lf 319523) (lf 140200686117047) (lf 68727060930637) (lf 138548129792016)) (node (lf 97318121824421) (lf 1712325) (lf 9224480056518695862450) (lf 12214517814))) (node (node (node (lf 10134560903) (lf 17046683760) (lf 10134560903) (lf 10134560903)) (lf 106114751783081) (lf 6376104027) (lf 3187075)) (node (lf 1252030384766599174) (lf 12819341499) (lf 9003056068993060733092) (lf 3342663)) (node (lf 88253503491431971867082756) (lf 35738221944865) (lf 62129856897071) (lf 786467)) (node (lf 483375) (lf 1695939) (lf 1040503) (lf 12885778496))) (node (node (lf 11342520453) (lf 12282405043) (lf 8389369947) (lf 3227927)) (node (lf 119859250946194) (lf 4362575917) (lf 8781695141208057757862) (lf 3162467)) (node (lf 1368103) (lf 1153027620231151776) (lf 62129722695729) (lf 98967321215016)) (node (lf 7315267629) (lf 15906480269) (lf 8389615675) (lf 1925315)))) (node (node (node (node (lf 1597573) (lf 917590) (lf 1597573) (lf 1597573)) (lf 7449600047) (lf 62128917192781) (lf 9445872513900345131228)) (node (lf 6493974569610265067656) (lf 1098981675319459988) (lf 12913288357932669026382) (lf 3195179)) (node (lf 1318945) (lf 69823350956087) (lf 893035) (lf 9663963152)) (node (lf 127005875298439) (lf 1026932878448541828) (lf 2056437) (lf 12080300084))) (node (node (node (lf 11074084997) (lf 15435915366) (lf 11074084997) (lf 11074084997)) (lf 35737416622097) (lf 51132995510293) (lf 140204578824383)) (node (lf 5704425491) (lf 1107986125593821334) (lf 1876069) (lf 3309887)) (node (lf 1368227) (lf 12819325111) (lf 68726792429613) (lf 12080021539)) (node (lf 97318121808009) (lf 1044949476048404616) (lf 958549) (lf 12214689846))) (node (node (lf 13355901063) (lf 106114751733905) (lf 8255135771) (lf 3260675)) (node (lf 1237127) (lf 16845889723) (lf 61029942616135) (lf 3260747)) (node (lf 95119098552453) (lf 292768064666468384) (lf 69826438291503) (lf 15435874339)) (node (lf 1433773) (lf 1925339) (lf 8523800679) (lf 139650862661696))) (node (node (lf 1384585) (lf 12282388627) (lf 68725987057741) (lf 3244315)) (node (lf 6241345557) (lf 68723570810925) (lf 1908841) (lf 3342691)) (node (lf 30239321546759) (lf 565315) (lf 508967238012370992) (lf 13087604776)) (node (lf 3984766962290204639244) (lf 7449747535) (lf 114248139091603012690067514) (lf 16913031292)))) (node (node (node (node (lf 1335443) (lf 15435874400) (lf 1335443) (lf 1335443)) (lf 11879702671) (lf 12396644407632502292496) (lf 9335178535360133824700)) (node (lf 1543675923) (lf 30239992635415) (lf 53332690051153) (lf 3326251)) (node (lf 53330676293649) (lf 11732417495893935570990) (lf 1941739) (lf 100065222246416)) (node (lf 1384489) (lf 56630687883271) (lf 2056439) (lf 12080472116))) (node (node (node (lf 13221798021) (lf 139653412798566) (lf 13221798021) (lf 13221798021)) (lf 62125695672361) (lf 522468140014665748) (lf 9445881521099197104318)) (node (lf 5704687637) (lf 4228358203) (lf 59930162274341) (lf 3227973)) (node (lf 29140078370853) (lf 140200551833775) (lf 139104127590605) (lf 12885426211)) (node (lf 1044931881915957412) (lf 745551) (lf 8389566517) (lf 139650191573046))) (node (node (lf 1188959098322862084) (lf 864788446912544912) (lf 14698569883) (lf 3350935)) (node (lf 12282159239) (lf 4362575931) (lf 61029808136231) (lf 3211601)) (node (lf 125905424130181) (lf 141300197744829) (lf 140203773452495) (lf 1335403)) (node (lf 1532079) (lf 6241787981) (lf 7986798647) (lf 1597526))) (node (node (lf 1216014783430647814) (lf 270245118056103956) (lf 6241820749) (lf 3195173)) (node (lf 6241624097) (lf 139101174472891) (lf 7584161895) (lf 3211631)) (node (lf 56628540137479) (lf 1614019) (lf 958515) (lf 125355600674856)) (node (lf 15906250925) (lf 7449862223) (lf 17114816699) (lf 15301640276))))) (node (node (node (node (node (lf 548869) (lf 16912449620) (lf 548869) (lf 548869)) (lf 1433647) (lf 16040730831) (lf 563017031416119388)) (node (lf 927837190414786694) (lf 99517816152213) (lf 53332690034775) (lf 3162407)) (node (lf 12819030159) (lf 139100905971885) (lf 7047258153) (lf 3162491)) (node (lf 96218610196615) (lf 55531042086981) (lf 1007699) (lf 138549740404776))) (node (node (node (lf 2483101701) (lf 17046683744) (lf 2483101701) (lf 2483101701)) (lf 16040583343) (lf 6107603027) (lf 69827243532351)) (node (lf 10403094675) (lf 531454995955236886) (lf 53332622934048) (lf 3277107)) (node (lf 12953329809) (lf 140200686117051) (lf 68727060930661) (lf 9664462864)) (node (lf 468396903785332744) (lf 1630405) (lf 2056371) (lf 105565330604086))) (node (node (node (lf 2617434119) (lf 17046683755) (lf 2617434119) (lf 2617434119)) (lf 62125695639569) (lf 531472590289027094) (lf 17249059008)) (node (lf 1237015) (lf 8254906427) (lf 9003074085041039229124) (lf 3227975)) (node (lf 29140078338053) (lf 35738356260913) (lf 1957999) (lf 1335380)) (node (lf 385069) (lf 1679555) (lf 16980549813) (lf 12885688384))) (node (node (lf 11342520455) (lf 3959873587) (lf 6510321755) (lf 3211535)) (node (lf 1270064576834265106) (lf 35738221977645) (lf 135805189808295) (lf 3277151)) (node (lf 6641602578041397330052) (lf 141300197728417) (lf 62129856946257) (lf 16912769148)) (node (lf 1417261) (lf 7315628109) (lf 2056315) (lf 15436636262)))) (node (node (node (node (lf 9518817198302440767492) (lf 15435874390) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 4228243495) (lf 8781650092566125265038) (lf 4612235521360850026556)) (node (lf 2951623176328392572936) (lf 1098981675319574676) (lf 69825498701903) (lf 3309863)) (node (lf 999903581619568782) (lf 35738356244535) (lf 15638257833) (lf 3277179)) (node (lf 127004935774343) (lf 11953940561512599404548) (lf 679987) (lf 12080144436))) (node (node (node (lf 4630683653) (lf 15301738596) (lf 4630683653) (lf 4630683653)) (lf 35737416622121) (lf 102157552558725185994768402) (lf 572024230804963390)) (node (lf 7748434236364146507923) (lf 855784546461073558) (lf 6913040483) (lf 3211583)) (node (lf 417827) (lf 12953575599) (lf 68727060930605) (lf 139647641436176)) (node (lf 128104447402149) (lf 1908933) (lf 2007157) (lf 12214599734))) (node (node (node (lf 11208302727) (lf 139654889193596) (lf 11208302727) (lf 11208302727)) (lf 106114751783057) (lf 8255152219) (lf 3195139)) (node (lf 1252047976952643590) (lf 12685107355) (lf 9003074083391570215076) (lf 3162443)) (node (lf 88255274378863047984037892) (lf 292768064666468384) (lf 69826572574799) (lf 1335392)) (node (lf 876591) (lf 1794255) (lf 974951) (lf 15772155968))) (node (node (lf 11342585993) (lf 12550840499) (lf 53332555767885) (lf 3277079)) (node (lf 2214813717) (lf 68723839311917) (lf 9076843046387410583718) (lf 3195235)) (node (lf 30239724216359) (lf 9445602264933595480224) (lf 62129722499121) (lf 100066832859176)) (node (lf 4094009381) (lf 1695823) (lf 8523833435) (lf 917571)))) (node (node (node (node (lf 1204359) (lf 16912449622) (lf 1204359) (lf 1204359)) (lf 7449468943) (lf 53331750395921) (lf 9445872513900345131196)) (node (lf 7674566190327676371080) (lf 1499191) (lf 17114587355) (lf 3244331)) (node (lf 4362346513) (lf 69823350956079) (lf 909419) (lf 10939924496)) (node (lf 6715398561535624495238) (lf 1630279) (lf 2007267) (lf 12080382004))) (node (node (node (lf 11074117765) (lf 15772467302) (lf 11074117765) (lf 11074117765)) (lf 62126769446959) (lf 522468140014780484) (lf 9445881521099734106334)) (node (lf 46732801122323) (lf 1107989974220062870) (lf 59930162520133) (lf 3326271)) (node (lf 1466531) (lf 140200551866551) (lf 110016382146554406048989228) (lf 12080930868)) (node (lf 128104984289445) (lf 647245) (lf 958517) (lf 15772074038))) (node (node (lf 13356032135) (lf 7084346957107568115856) (lf 4501428942933745877018) (lf 3293443)) (node (lf 1499287) (lf 9224227824150620029082) (lf 61029808365639) (lf 3293515)) (node (lf 125905692598437) (lf 35738289045536) (lf 110620845065368920025317422) (lf 15436374118)) (node (lf 1532077) (lf 1053962173398220994) (lf 8523800663) (lf 688195))) (node (node (lf 95117487743109) (lf 12550824083) (lf 6510321741) (lf 3277083)) (node (lf 6241624091) (lf 8389107765) (lf 62129454243941) (lf 3178861)) (node (lf 56628540153895) (lf 581699) (lf 508966138500743216) (lf 11274977320)) (node (lf 11879686309) (lf 6375989319) (lf 17114833147) (lf 17047249022)))) (node (node (node (node (lf 1597587) (lf 876640) (lf 1597587) (lf 1597587)) (lf 16040468655) (lf 12396716465226540220432) (lf 9445872510601273245884)) (node (lf 3422724115) (lf 34638307581975) (lf 53332690051105) (lf 3178801)) (node (lf 1297089473536073744) (lf 11732696719620923932718) (lf 1958123) (lf 105562780467216)) (node (lf 26940786663461) (lf 12027664488512300269574) (lf 2023651) (lf 15772057652))) (node (node (node (lf 7231862348606289805445) (lf 917611) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 35737416605713) (lf 52232641372183) (lf 9445881518900173848766)) (node (lf 46732801122309) (lf 4094124083) (lf 4280131071041755430980) (lf 3293509)) (node (lf 55528357437477) (lf 17114325175) (lf 139104127590573) (lf 12886237248)) (node (lf 8560081976655523119240) (lf 876623) (lf 7852564565) (lf 12885450816))) (node (node (lf 1188972292462395396) (lf 1466419) (lf 16846119067) (lf 3178761)) (node (lf 1237141) (lf 68723839311931) (lf 4353927054535982596166) (lf 3342673)) (node (lf 99517413499013) (lf 106115691323553) (lf 140203773452463) (lf 1925283)) (node (lf 1925295) (lf 7315529805) (lf 7986667575) (lf 786499))) (node (node (lf 9731956871) (lf 522450545680990244) (lf 8389369941) (lf 3227941)) (node (lf 4093812749) (lf 139100906021045) (lf 62129454243881) (lf 3285391)) (node (lf 88858040197222780681601030) (lf 1630403) (lf 1007735) (lf 126455112319016)) (node (lf 12684992677) (lf 6375989263) (lf 16846119099) (lf 15435874388))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11022fac51b0be9 0xada428c3990916 0xa52157c2af0b46 0xaca145c28b0b36) (w 0x17a431742b784da 0x2156212844490a7 0x215e3038587086d 0xc9e193833103c9)) (q (w 0x21662c085870c5d 0x110a42dc50f0769 0x186a221c4490b02 0x1342224c61f0b2a) (w 0xa8a265c4cb0b2e 0x74c18d84d182de 0x194c33d8697029e 0x3c32586510c9a))) (q (q (w 0x8a4043461b8bb2 0x168c2d484ea8c3f 0x217e2a4862c90bb 0x1112430c5890549) (w 0xa92431c5830b1e 0x109421c486584c2 0x21a62f4860a90cf 0x21ae06880d50041)) (q (w 0x21b613a827301d9 0x792346c6ff0d19 0x1862437c325065e 0x1b42438c5f70c86) (w 0xf0c33388738e1a 0x1e003800100fa 0x21c243ac3330211 0x15d243bc3030b8e)))) (q (q (q (w 0xcfc157487989fa 0x178c19f82b290f7 0x115416480e690fb 0x11562f4862a8593) (w 0x18aa43fc2610505 0x220e22088818b0e 0x21d2442c48d0951 0x16d421e48758246)) (q (w 0x22262fb8616910f 0x54c0ad882d03c9 0xc54317488b8266 0x223e2fc82d6911b) (w 0x332448c5cd0c59 0x168c14748938cd6 0x225e12881e4912b 0xd5a43fc5b710fd))) (q (q (w 0x149430e4899861a 0x15f413e489b88c2 0x1964338427d850a 0x19662e6862e850b) (w 0xf0c34d86e90dad 0x1004441467183a6 0xccc1b8440187f6 0x197434e48838246)) (q (w 0x178c159469d83a6 0x227e0c582ae913b 0x109421d48a18656 0x54c193836a9147) (w 0x1c1433648a58606 0x229e24284a88cdb 0x334339c65d0ce5 0x22ae0fb81e49153))))) (q (q (q (q (w 0x792456c31506ad 0x4d40e04337866e 0x16d445148af8266 0x22c62f7862e9147) (w 0x74a459c12301c5 0x1524319469b8d36 0x143c0c781c2916b 0x9440a981c4916f)) (q (w 0x1d2c3ee886a9173 0x1f643a3886a9177 0x11e417b860a90d7 0x22fe2938610917b) (w 0x23062ec83150545 0x9fa461c45b0935 0xa02462c5bd05ee 0x21cc37e48c78b1e))) (q (q (w 0x23262ab88738786 0x1942465c13b0349 0x3c34b88cd8e0a 0x13341008544919f) (w 0xc1c0f248d1898e 0x233436948d385fe 0x9fa466c3c3001e 0x1c1436948d584c2)) (q (w 0x175c246844091af 0x236e08e84aa91b3 0xa3a46ec53d098d 0x98415148df85b2) (w 0xd0a471c5d911c3 0x2396088810b05a6 0x12fa32dc65d0cb5 0x79232ec4370b16)))) (q (q (q (w 0xa44147833503fe 0x16b2473c26d056e 0x50c0d248e984e6 0x792282c50511d7) (w 0x175c22048ed84e6 0x17a430348ef884a 0x238e18a88e291e3 0x11cc479c0bd0871)) (q (w 0x177c22048f58b86 0x17f40f248f7884a 0x23ee175835891f3 0x182247ec52f0c11) (w 0x106425448ff8ad2 0x194c328800e9203 0x194e2dd860a8ca3 0x240e141858f0871))) (q (q (w 0x181a482c2eb0ca5 0x8b41ab490787c6 0x64447682b29213 0x9b4146490b826a) (w 0x243e0c481e4921b 0xa02467c8cf03a5 0x241417589118b12 0x16ec14049058b76)) (q (w 0x1a5e34b81d29227 0x181a48ac58d0545 0x12fa48bc4390b0e 0x1b4c1e149198b0a) (w 0x246e17d81e48da7 0x10dc48ec5870c15 0x24862428640923f 0xa3a21ec4730879)))))) (q (q (q (q (q (w 0x14fc26441ff83fe 0x24962c4862e9247 0x192e326864b001d 0x10e2326c32b06d1) (w 0x11cc253492788e6 0x24ae19686389253 0x110a477c48d11dd 0x148c47c492d818e)) (q (w 0x24be24b864091f3 0xda2498c4310b59 0x17dc31c4933824a 0xaa42c182a0926b) (w 0xaa613082a68543 0x181a49bc0a701d9 0x24ee2dc89398a4e 0x24f614085890c15))) (q (q (w 0x170c49fc47310cd 0x31c0714941817a 0x22362ec888c9287 0xbdc4a2c0bd0501) (w 0x2c421c49478b7a 0x14bc17a86089293 0x253611180869297 0xaaa4a7c0c7088d)) (q (w 0x161c22049518bbe 0x246e180891a92a7 0x129a4aac0ab0865 0x163426049578232) (w 0x11fc43349598506 0x16b24adc5bd017a 0xf5429087ed12aa 0x162c26f49558a46)))) (q (q (q (w 0xdb4127891a92bb 0x14fc193495f86e2 0x17dc181861706da 0x169c0fb828c92c3) (w 0x2624b1c1fd0c2e 0x152431549658102 0x25a623f843892cf 0x246a4b5c55f03c9)) (q (w 0xa3a4b6c303108a 0x12bc270496f8162 0x17a423f860a92e3 0xa324bac5bb12e7) (w 0x25de0eb826f02d2 0x25e602a80570569 0x158a4bdc13b0515 0x1554338497d8812))) (q (q (w 0x162c271497f8aa6 0x260e25984ea9303 0x6624c2c54909c1 0xacc09a821901b2) (w 0x149c30449878562 0x151c1cb84f29313 0x21bc10c83709317 0x21ba4c6c3011236)) (q (w 0x263e1b6837304a6 0x21bc12780810455 0x263c180891b131a 0x26360c882b08457) (w 0x111a4c8c5b110d1 0x173442949819302 0x178c19682b09327 0xcc01a828a932b))))) (q (q (q (q (w 0x10942d88438932f 0x16d4403499988fe 0x14c0cb499b8b62 0x22d2156c221055a) (w 0x86c45548b58b9a 0xa3c14a826f1157 0x16d44b4429586e6 0x267e2e88854933b)) (q (w 0x25924d0c54908a9 0x16a4146496586ca 0x178427749a38b2e 0x269e4d184c8934b) (w 0x26a62cb85a90521 0x133a32dc65b001d 0x141c41749ab83fa 0x65415a49ad8a12))) (q (q (w 0xcde19e8336935f 0x26c62e481650521 0xac24d9c5470c71 0x88415a49b5844a) (w 0x2632110c26d056e 0x179415b498d8bca 0x26e616c8974936f 0xa424ddc46110cd)) (q (w 0xc3415741ff83fe 0x26fe31989bd82da 0x25ea4e0c5490ae5 0x151c320497b85b2) (w 0x271617889749387 0xada4e3c219055d 0x12bc27149c9866e 0x14942f3861c9397)))) (q (q (q (w 0x239e11088e6939b 0xada4e4c5e31391 0x103a4e7c32d0bc6 0x91c402440f8106) (w 0xbf40f249d18e46 0x2f44b449d3860a 0x87c49a49698b86 0x169c31c49d593a6)) (q (w 0xca44e3837093af 0x276619582ae938f 0xe3c1e188d70d79 0x235e293852d0d7b) (w 0x276e13680d710f9 0x169630a85a5099d 0x23e40f283390c75 0x169c28e861693bb))) (q (q (w 0xc0c1b6828f052a 0x18f42ce863e852b 0x187e206861e8c7b 0xab231fc0511299) (w 0x147c2b042ad826a 0xe061c084328ac3 0x65a1cac37d0729 0x4d40cd4197826a)) (q (w 0x66609a81988337 0x150a219c51f0ac5 0x14742a245438a3a 0x5a609981688a8b) (w 0x5aa0b3c13302cd 0x4cc455416b8266 0x22ae28f897c8ac7 0x14e229dc5150a75))))))) (q (q (q (q (q (q (w 0x145429b45398a2a 0x5fe096817e8a6f 0x6020c1c12d0305 0x4bc1354181825a) (w 0x10be1bc842e84d7 0xe7a1c7c375071d 0xddc1d0439f86ee 0x536095814c8743)) (q (w 0xe322acc5170ab1 0x145c2ad438d86ea 0x155e28b85568ab7 0x53a258c5190961) (w 0x4ac0a8414f8256 0x228606e88a082a3 0x248a45bc067116d 0x175442f49238b8a))) (q (q (w 0x21462ed885090bf 0x258a2d2c5c50b49 0x1794485494d860e 0x7860f089769217) (w 0x10024b1c125131d 0xd944ea44018926 0x235e28a88d692ef 0x8aa4bec51712fd)) (q (w 0x4cc452422b824a 0x25862e28960914b 0x3a30dc12b0c35 0x193c00746578cae) (w 0x3e32a800e8c9f 0x74a32ac69303a5 0x1a640e946938d2a 0x1a56352826a83a7)))) (q (q (q (w 0x9aa34cc6a704d5 0x1aac13546a58d52 0x1a9e36783c284d7 0xf0a354c6d10785) (w 0x1b5c1e146ab8daa 0xf0e36c83c28d9f 0x12c2217c6e1085d 0x1bd425846d18de2)) (q (w 0x1b5e37784b08dab 0x12c236cc6f30961 0x1c3c2fa44b18dda 0x1bb638985f48dc3) (w 0x17d2377c70b0be9 0x1c1c2fa46f18e22 0x1ab638486ac8beb 0x1b0a343c7090d0d))) (q (q (w 0x1c2437146c38e12 0x195638486548dc7 0x12c2353c7090d4d 0x1c242fa44b18e12) (w 0x19f6386867c8beb 0x1a4a327c70d0c9d 0x1c3435446938e1a 0x1b5e38686d68d53)) (q (w 0x19fa377c70d0ddd 0x1c14345467f8e0a 0x1b1e38286c68d17 0x1b4234ac7050d29) (w 0x1bfc34046d18e0a 0x1b2637f86c88d03 0x74a007c6ff001d 0x1bfc35541d38dfe))))) (q (q (q (q (w 0x198e37486628d57 0x1b2a35fc6e90d7d 0x1ba432b46cb8dd2 0x1b3e37486ce8caf) (w 0x1a1235bc6b90d6d 0x1ae434846858d72 0x199635c86648d23 0x82135c6b904d5)) (q (w 0xf3401046b98fda 0xdf61be8020879b 0x82374c7430041 0xe0c010437f86fe) (w 0xf1e1e380208707 0x821e9c3d30041 0x1f9401046f38eea 0x1bfe3ec80208deb))) (q (q (w 0x82382c7c10041 0x1fdc01047078fea 0x1c2e3f880208e13 0x82386c7dd0041) (w 0x1f9c010470f8f52 0x1c4e3f080208e23 0x823a1c7910041 0x7c1eb40218e42)) (q (w 0x5600a83d6803f 0x1ae200dc01b07ad 0x4a437443d78ebe 0x4e609c83828d73) (w 0x1b621c1c1310da9 0x4c425846d58262 0x1b5e09886d68963 0x1bca368c1310da1)))) (q (q (q (w 0x1d4c37a46d98e66 0x1bce3a386fe8dd3 0x1c1a37ac73f0e09 0x1dac38446ff8ece) (w 0x1c1e3b1870a8e0b 0x1c3a384c74b0e19 0x1d5c388470b8e76 0x1c3e3a787128e1b)) (q (w 0x82388c7370e85 0x171c4a640218e2e 0x1c5e48582ae8e27 0x25da200c5d70801) (w 0xdd446b472186b6 0x1d0e32189608e77 0x1bd23b5c14312b1 0x133a3bac0d901a6))) (q (q (w 0x233a3c8c6110a4a 0xa040a0826504c6 0xd40b447a984fa 0xd6201ac29103fe) (w 0x16f44c447c185d2 0x1f762dc89888fb3 0x6343f0c5e509dd 0x15244df89708fcb)) (q (w 0x7040fb816a8fcf 0x1fb60c7850f116e 0x22723f8c2610501 0x2f421d47f5866e) (w 0x7b41f186708fef 0x235e26084c30a2a 0xa42485c24906ad 0x171c136894d82b2)))))) (q (q (q (q (q (w 0x1e84281879892b3 0x20cc281884c92c3 0x1ec428187b892ef 0x20c4281884a92ff) (w 0x13e428188389313 0x16c42d98830931f 0x27560c684ea937f 0x277e0a185c104fd)) (q (w 0x274c390833106e1 0x16244ef433186da 0xe414647218fb2 0x7860f0826f0fb3) (w 0xdb4389821b03ca 0x181a4f0c29506e6 0x278e2dc84c10b0a 0x233621484271199))) (q (q (w 0x150a4f2c4150955 0xa344f3c3e90402 0x16742d186170c32 0x194c2c489128b3b) (w 0x244e2fb863a8ca7 0x278618185c713c1 0x78613781e1051d 0x93e129824f03c9)) (q (w 0x1382129c30d06d1 0x27a6257854902ee 0xf0a458c4891161 0x18724f5c413082a) (w 0x5dc4b849ed8b4e 0x12ac44d857693df 0x27c612283589137 0x27ce28a85170ae5)))) (q (q (q (w 0x27d6096812b0349 0x14ea4fbc4730955 0xa924fcc6cf0df2 0x12dc2c849fb84d2) (w 0x27fe231843693fb 0x118c500c489094d 0x28160c181a49407 0xccc3de4a078972)) (q (w 0x11bc4f24a098656 0x28062338a0093cb 0x7dc0b44a0b93d6 0x283e1768358941b) (w 0x27a2508c3330c79 0xfa430c49e98bb2 0x6c00f86f49427 0x27343154a15802a))) (q (q (w 0x5d415349cd8ae2 0x28663218912942f 0x1d4250dc5250ae1 0x287609581310982) (w 0x12fa50fc3fd0ae1 0xdec3f187f30a4e 0x182442147f386ea 0x1f72510c5150a36)) (q (w 0xcb43224a238bd2 0x278a512c37306d2 0x1d94513c52708e2 0x278a514c12b0ea2) (w 0x17ac4f54a2b88f2 0xc7c0e986b2945b 0x146c3034a2f857a 0x15be2b784aa9463))))) (q (q (q (q (w 0x182a519c2670b21 0x28de1728a358bda 0x28e6105820d0c59 0x28ee1bc8375086d) (w 0x28f6105820d0c65 0x18b251fc6431111 0x14e2520c51b0a2e 0x1bde28a86a70dee)) (q (w 0x195434f4a4383da 0x1a9c36d469f8496 0x1fbc523c41f148b 0xc641514a49907e) (w 0x9b41474a4b84ce 0x293e19f8912949b 0x4d428f822511a5 0x294e2c684e294a3))) (q (q (w 0x295610582090541 0xa8a52bc2bf0b21 0x14545184a598416 0x296e25785909463) (w 0x2976096812b034d 0x197252fc1eb0c21 0x28d2530c533070e 0x1242714a3585be)) (q (w 0x834104897094c7 0x299e181829294cb 0x29a62d984af0981 0x10e444383871199) (w 0xff426f4a6b9476 0xc0c5264a6d87ee 0x11c5314a6f8b8e 0xe361ed838c94c7)))) (q (q (q (w 0x2432538c2c7063d 0x18aa539c5c70606 0x196253ac51b0a2e 0x211a53bc3110be2) (w 0x29e642187cd10ee 0x29ee2e784af14c5 0xd4a4e5c5cf1395 0xfd43154a7d85ba)) (q (w 0xdf253fc48f0952 0xb40d34a81807a 0x7c00d86e89507 0xf8c1e14a85802a) (w 0x297e0f68a5e950f 0x201a544c5cf12e1 0x1d9c4b64a8b8b8e 0x4cc540496d8606))) (q (q (w 0x28563e78a149503 0x1972546c2f106b1 0x12fa32ec3db07be 0x18b2547c5150a32) (w 0xf7c42b4a918be2 0x1c0c2ab4a9387b6 0x2a5e36386d2952b 0x182a54cc471094d)) (q (w 0x8e434d4a9b8bd6 0xc5c1ab4a9d845e 0x27be2e989ee953f 0x7c00a801b0e11) (w 0x1acc1904aa19026 0x3ce07984569547 0x18c2552c427086d 0x22322bfc6330afe)))))))) (q (q (q (q (q (q (q (w 0x129a318c2a50b12 0x1224367463388f2 0x109c4ff4aa7891e 0x2aa62ec862c93ff) (w 0x15da555c5470afd 0x89c48d4aad8a4e 0x4944b1822b12be 0x11bc20b84aa8457)) (q (w 0x148c31b8848882f 0x4dc099828c92bf 0x257e28f895e92c7 0x1c8a557c5a70521) (w 0x2ac63a388030456 0x181a318c5d90c61 0xc543184ab38bd6 0x13a411281968c63))) (q (q (w 0x1f641474ab589de 0x2ade0bb81a48fb3 0x10ca55cc2270ac1 0x4bc1534407880e) (w 0x29941ab4abb825a 0x2afe51d87d6957b 0xe7a536ca6d0951 0x1afc37c439f8096)) (q (w 0xbc29bc537071e 0x215a37cc43903e6 0x215e2dc8533070e 0x1774189817b0545) (w 0x2b0e0be82a69583 0x2b161fa83f109bd 0x151c2704a6d94da 0x182c2f385850c82)))) (q (q (q (w 0xbac3044ac78b9e 0x2b2e181828e9593 0x2b36007866f0199 0xd4a567c11b1251) (w 0x31c1574ad1862a 0x26862ea89a095a7 0xa5256ac5610c71 0x26ec30e42958b8e)) (q (w 0xcb42f183309377 0x26be2f289ae8663 0x1e12167c2cf01d9 0xcc256bc77d0a06) (w 0x190c49a43318c86 0x2b6e08a892895b3 0x12aa56ec4190aed 0x87c12d4adf8832))) (q (q (w 0x2b8e4d484cc95c3 0x2b9632586bb071d 0x219a30fc61f0c81 0x17940cc4ae78162) (w 0x16d45734ae98446 0x2bb61fc83a095d7 0x19c2577c115094d 0x18bc1fc85510be2)) (q (w 0x18ba578c4410afe 0x169c30f4af38be2 0x2bd616c89908c3f 0x2bd257bc4711321) (w 0x175c4294af588f2 0x26d611389b490a7 0x265257cc5db10a9 0x275e0c8855f13ae))))) (q (q (q (q (w 0xdaa57dc54f0c55 0x10042014afd83fa 0x100e2ea89668803 0x259e092824f06d1) (w 0x1302089c0ed0225 0xd6257fc4af09ee 0x2242580c2ef14be 0x114421c48918bd2)) (q (w 0x4bc1514451889a 0x140c3f94b03825a 0x11fc21b47e38fc6 0x2a02582c5b50fe7) (w 0x2c1e145828f04e2 0x164247fc8ff0c59 0x12345674b0984c2 0x18f411481109617))) (q (q (w 0xdd41bc843a961b 0x2f44514b0f817a 0x2c4e17b87f09623 0x1f5c2da8473157d) (w 0x2c561748280957f 0x2afc3ef4b178b6e 0x253e4a78110957f 0x17842ae83a309d1)) (q (w 0x2c6e0ad828a9633 0x28ca58ec11b06a5 0xddc2234b1f8582 0x6b42754b2186f2) (w 0x2c9605e8b149647 0x185a593c5b504c2 0x14fc2e285f7060a 0x2cae1a081109653)))) (q (q (q (w 0x2cb6090806f01c5 0x22324a2c5c31289 0x2ae431d4b2f8bd2 0x123459746378c6e) (w 0x9842de82809573 0x2cce05882809663 0x3b2430c5d310c1 0xda222fc5f908be)) (q (w 0x45c1ab4b3590de 0x12cc0c789a4966f 0x92454649a5874a 0x15244484a8d822e) (w 0x2ce60ad82909123 0x1332102c2050a89 0x16dc5874b3b8966 0x2cf618a8350961f))) (q (q (w 0x23f2589c0b11625 0xc5415248fd85de 0x80c2a24b3f84c2 0x2d0e0fb89229683) (w 0x9fa5a2c2450ae9 0x4ec2654b4785d6 0x2d2e08d87c09693 0x10da456c11b1159)) (q (w 0x16c45894b4d88e2 0x251613089449627 0x18425a7c9a30999 0xba41a84b5185d2) (w 0x2c862e88b2096a7 0xaba5aac16d09c5 0x63415a4b57865a 0x2bf657e888896b3)))))) (q (q (q (q (q (w 0x9b45adc5c90521 0x56c060829096bb 0xb1c1a84b5f8b92 0x2d8e163835296c3) (w 0x2d72074c0e905ad 0x143c3f24b6582b6 0x2da643182a696cf 0x6c00a801f0de5)) (q (w 0x30c3794b6b9006 0x2744674b6d8182 0xa8c56082a7061e 0x2dbe10f8432919f) (w 0x2dc60ad826f0519 0x225a5b9c39911dd 0x17941584897849a 0x2dde212844696eb))) (q (q (w 0xf0a5bcc5e109d1 0x23a25bdc3e7089a 0xc6c33848e98bca 0xf40b34b7d8632) (w 0x2dfe25987e4807b 0x196a207c421081d 0x247a5c0c0b7017e 0xb340f24b8388e2)) (q (w 0xb432d8b7a970b 0x9fc30582810c12 0x2e2606b82ae970f 0x38a45ec5e91179) (w 0xc45664b8b80e2 0xa0413e826104ca 0x14345bf4acd886a 0x32c50b814e96ff)))) (q (q (q (w 0x1a6c34b86570cfe 0x2e3e0f88610971b 0x8a6114840d0ac1 0x103617a8b8f04fd) (w 0x32c153804b088d 0x2e461f883a0971f 0x1cc25c9c6cf0de1 0x924122871500de)) (q (w 0x1cc45b28750972b 0x110a5cbc50109f2 0x30c4d84b99872e 0x2e6e2938a1c9363) (w 0x1d525cec7610ea2 0x2e7e3b08985930a 0x13d4098812d0a16 0x16c42e684f5173a))) (q (q (w 0x6bc19b82b09743 0x1d6c094829103fe 0xad25d1c5e304da 0x37635c818b01ba) (w 0x27d45d2c2450ec1 0x46c3194ba789ea 0x2eae12289f49753 0x2e9c39885111739)) (q (w 0xa325cec5b109ea 0x4a40c281af1236 0x2e7439e89950eb6 0x6be1368ba10ed2) (w 0x184408a82d91449 0x15ac3a684710956 0x8644fa84e10ad2 0x1d843aa81990b9e))))) (q (q (q (q (w 0x17240d787310a16 0x180427a8131025a 0x265402987450b62 0x2e7439e89cf04da) (w 0x1d820d7cba10ed2 0x180427a874d1452 0x26120d7c1af0e8a 0x13d4098812d0a1e)) (q (w 0x3724c2c7690b9a 0x178c5d180c10186 0x6bc3b285c704da 0x1cc206ec761130a) (w 0x1d2206ec0dd174e 0x29bc058847310ce 0x1d942da80dd0e7a 0x27d206ec745035e))) (q (q (w 0x3743a641af848e 0x2566061895881bb 0x261606c80d30d71 0x70c0e083350ac5) (w 0x1ae40c58063055e 0x3743ad80c10186 0x1044442874c944b 0x1d407183b5022a)) (q (w 0x130c2718385072e 0x374098812b025a 0x1d242f187690b96 0x16cc2f28755172e) (w 0x22165128b650ea2 0x22144c280c31299 0x2e12442c26d0b26 0x1a414581c503f2)))) (q (q (q (w 0x25363ad812902b2 0x7e44c2c0750389 0x171c48d82cd0612 0x1d6c09482910516) (w 0x35c15b822101ba 0x2ba512c88504da 0x79416988e70b32 0x253435c8a2502a6)) (q (w 0x88406e875b0252 0x35c15a818b056e 0x1ae2057c88504da 0x2bc06ec0c10186) (w 0x221406b82b50316 0x121422240af84da 0x260a110c5d10c82 0x14243b042d38322))) (q (q (w 0x219a35cc0af0e62 0x2e9439e48858b6a 0x1cc435c89f50656 0x1da2057c2b7015e) (w 0x172c2f185e5173e 0x1ae40968131015e 0x220422240af81ae 0x4bc09688c08d73)) (q (w 0x239e05787391103 0xa424a6c5091755 0x37458349838b56 0x13340c4818f11a6) (w 0x6f2512c4b30382 0x2dc40f288970312 0x13f4398875502b6 0x4a429f87610a12))))))) (q (q (q (q (q (q (w 0x13d418185c70eb6 0x2c1e0b089229453 0x21ba5c2c12306d9 0x48c1b9836d0e26) (w 0x2e5e181875b0252 0x90c381866500b9 0xe640d389f50ab2 0x4b428084e109c6)) (q (w 0x4c4095800b000a 0xc3458140058396 0x1d40ad8a24973b 0x140c39887550ea2) (w 0x4a427a850909fa 0x28963b085c70eb6 0x8b439e830306d5 0xc343b089f5129a))) (q (q (w 0x2bc39c85d31606 0x2e5c39e4b9f944a 0x2e5e05787391102 0x1cf408d856f06b1) (w 0x185416c830308c2 0x16cc26085251112 0x1d842e381310256 0x1da42fb8a250e9a)) (q (w 0x374596456f972e 0x9240dd8715030e 0x46c1ac822d172a 0x1d6c09482d911a6) (w 0xa9c06387610e9a 0x1d440ad812f025a 0x174c5cf87310ade 0x1d1206ec0af0e72)))) (q (q (q (w 0x18640588461110a 0x171c3a480dd1636 0x1da42fb8b9f0e62 0x3762b78751172e) (w 0xc0c1b58b71112d 0x15bc3a880dd0e7a 0x2c0c1868b9f0e62 0x174c2e3875b0252)) (q (w 0x27aa06ec0af0e72 0x46c06784ab0ce6 0x11cc21c842710ce 0x3400580b10e8a) (w 0x1d843a687590e82 0x1cf405787391576 0x1872005c0dd0c86 0xd64230852505b2))) (q (q (w 0x106408e84ab0aee 0x14444d3456f8492 0x2c59649a782b6 0x25343988abb018e) (w 0x2bc39c856f0e2a 0x17dc321873d0ec2 0x2e2e3874d01ba 0x24024f5c4610945)) (q (w 0x95438a8a258232 0xc0c3a6812306d2 0x1aac2174b958ec2 0x1c541168932885f) (w 0x2e5439881af13ea 0xc0c581830d0c52 0x1da4440873d0ec2 0x6be05787390016))))) (q (q (q (q (w 0x9542ba84190e29 0x240438a46ab845a 0x1cc25cac115024a 0x1aae11686ab13ea) (w 0x27d60578b9d0e71 0x11cc1f3842f0b21 0x2c0c2b884ab0c4e 0x1224246848f0832)) (q (w 0x4540928b950e2a 0x6bc35589f506d2 0x220439e83030ec2 0x34097800b0ed2) (w 0x1ce43ac87410262 0x1d12005c74d015e 0x1da2005c00b0b6a 0x28a44d3400d91ce))) (q (q (w 0x142428187310ea2 0x6be2e383030ec2 0x7942af818910b9 0x1d6c0948b71051a) (w 0x1324491861302b6 0x1d543a884b302b6 0x142427e85030e62 0x6bc39e800d0ec2)) (q (w 0x3742e3800b09ea 0x2e05787390ba6 0x16ec006c4250b21 0x18aa06ec131025e) (w 0x219a0d7c5e9091a 0x2c43a2842f88e2 0x1aae06e87448913 0x1ce42e9800b0eca)))) (q (q (q (w 0x121431948e7815e 0x1da41a286490c76 0x1d94581830d1102 0x2bc39c85d30016) (w 0x239e08d88e70bce 0x17843aa894d0009 0x174c440876911ce 0x24a2002c0af0e72)) (q (w 0x13e42718745087e 0x1c540ad811d0ea2 0x31c0988b2d0522 0x164c096812f054e) (w 0x239c2f087550b46 0x1439888810ed2 0x122405787390ba6 0x1600587650b62))) (q (q (w 0x1d9405889990e89 0x178431d44898016 0x1d24002874c8e2b 0x1d442818b9a800b) (w 0x1d3600587650b62 0xeac03a80651569 0x1784091848901c6 0xa9c2f480c70ed2)) (q (w 0x4b4285874501ba 0x2bc39c85d3025e 0x1d943a480050e7a 0x1d843a684b30016) (w 0x1d360918b3481bb 0x1d862e482fb16e1 0x225c0ad85111309 0x4a4002873d0ec2)))))) (q (q (q (q (q (w 0x122445941298eb6 0x1d2406380050e7a 0x174c55d8a5d00b6 0x1cc428080af0e72) (w 0x1606e87550252 0x17a42f588730ab1 0x14cc3ac87410396 0x1d942d88a1d0a4e)) (q (w 0x138c27083f90016 0x2bc39c85d30262 0x1d54002875109f2 0x1d24355812d01ba) (w 0x1ce400587650ba6 0x18c0714005815e 0x151c2b8400b81b2 0x37613982b0815f))) (q (q (w 0x4ac09780bd0505 0x4ae174827e8253 0x1439a85c30251 0x4a603a80e2800b) (w 0x129a002c0050e89 0x161c46c412d891a 0xb4a097ca7f07e2 0xcb456c41318bca)) (q (w 0x262c35c41cb8bc6 0xac406385a90886 0xb4e24685e5055e 0x272a244c1fd0a85) (w 0x174c153454389f2 0x1cc6058887e8d57 0x1b5239ac0bd10fd 0xdec36846d586f6)))) (q (q (q (w 0xe0e1bd83828da3 0x1b5a258c37b0961 0xfb4102437b86f6 0xfb63218b28840b) (w 0x29ea36bc4f91511 0x14545bd473989f2 0x1d062e48b708e7b 0x29a23a2c4ff13d1)) (q (w 0x11ec42b474989f2 0x1d562de88bc8ea3 0x1fb23acc6431149 0x164c2ce475b8022) (w 0x1d962dd891e8b3b 0x29823b4c51513f1 0x16fc32e47ed8b76 0x15ee2bd891c8b7f))) (q (q (w 0x275a32ec9bf0fc5 0x17445bb47e38bca 0x21ce2ef8b8e90af 0x2a4a3b5c5c10ed5) (w 0x177c5b448818b76 0x1ae62eb86b8914b 0x2b1a169c5d105a5 0x167c27848bd8b62)) (q (w 0x9c45af44ed89da 0x239e27d89ee89e3 0x1d6a0d7c5d7035d 0x16dc3f8475b80ce) (w 0x1fb623d87ec8fe3 0x1f8a2dfc3dd0b7d 0x11ec440433d867a 0x140428388288fc7))))) (q (q (q (q (w 0x247e0a1887e9103 0xf0a4a6c15314e5 0xa024c2c46308de 0x52c14149a78b6e) (w 0x272e0028ae4937f 0x293a4ebc177054d 0xafc15149e98bc6 0x245427049ef857a)) (q (w 0x2074473877a922b 0xcac15b49f58f5e 0x17dc321871493f3 0x28764168a848e2b) (w 0x28a62fb85e30b59 0x1e8c3dd89db109d 0x5c00880c4949f 0x1aa43728494818b))) (q (q (w 0x14a629484be94bb 0x272c1e18469086d 0xa9a530c0050cb6 0x10da534c0c904d2) (w 0x54253dc47b120e 0x4642554a7f83d2 0x2a262af84ec950b 0x2a4e2e885d30f59)) (q (w 0x38a55dc55f0c81 0x3443874ac781aa 0x1d40e14ae581aa 0x2ca62bd84449607) (w 0x13cc4b5c51f12d5 0x7c0104b358bc2 0x86394801b002a 0x2d7e10482110ae9)))) (q (q (q (w 0x2bee2c3858115f5 0x15c42ba81ed0ed1 0xa8c02380ce96d3 0x14ac33840cf854a) (w 0x1426184c107c6 0x17bc248862a96e3 0x2dee430862c96ef 0x19c25c7c6cd0741)) (q (w 0x2e5600284910926 0x2e5e25483dd094d 0x1ea24bec00512f9 0x1446b47a9800a) (w 0x192e002864a91af 0x193a007c005001d 0x14466464f800a 0x196e002865a919b))) (q (q (w 0x195a328c0050ca1 0x1434d4657800a 0x1a76002869c8d37 0x195234bc0050d2d) (w 0x143494655800a 0x74e00281d28d27 0x19c2535c00514d5 0x1454e4671800a)) (q (w 0x1a7e002869e953b 0x2bc2517c005145d 0x144674af1800a 0x2df60028b7c919f) (w 0x2e1a566c0051599 0x145c04b87800a 0x160028b8c9703 0x70a2c1c5831249))))))))) (q (q (q (q (q (q (q (q (w 0x602492c0630316 0x1a6a5c6c6570d1e 0x8fc3384b9b8cae 0x2e5c5ceca47047f) (w 0x14342754b9f8952 0x1de25d0c4b3031a 0xf0a5d1c80d0286 0x192c32f4ba59702)) (q (w 0x53c32b8682974f 0x1a5c345817e9757 0x2ebe249857e975b 0x1644535844f1725) (w 0x5400d870e94d7 0xf0a5c9c821003e 0xc3c54e4bb18cb6 0x15ea5d9c35306b2))) (q (q (w 0x2ed6238888704f6 0x19c25dbc1430505 0x18442f685eb0a66 0x164c30a4bb98c16) (w 0x20f25ddc5f7126a 0x13aa5dec5cd0b9e 0x2efe2d485a30a1e 0x13b4487c135121d)) (q (w 0xa040168baa9783 0xfcc2b84bab84fe 0x224a5e1c54f0c56 0x74c55148938c9e) (w 0x16dc0a4827e9547 0x122c24386d2978b 0x2f262eb88b0978f 0x23b25e5c20d0aad)))) (q (q (q (w 0x23b615787f5030a 0x24f623f80bd1279 0x2c925e6c3370c81 0x17945ac4b258b86) (w 0x2f3e0c684f296b3 0x219e2db88671025 0x21225e8c5031081 0x171430b4bd38666)) (q (w 0x10e25eac51d0a46 0x11244224bd788e2 0x2f6628e846108e2 0x2124429c48d10a5) (w 0x132a5edc30d0666 0x13ac27481ad074e 0x2f76290851d0a3e 0x131c0d683a709d9))) (q (q (w 0x147c5ee85930992 0x21025eec5210a3a 0x2f863c18bdf8a12 0x13d45e8882d17ba) (w 0x50c265882c97c7 0x5b41d381a50276 0x147428f84eb09d2 0x2f6c41043a78a42)) (q (w 0x164c30b8be5908a 0x14742918813074e 0x84432a86ba874f 0x15cc0148435071a) (w 0x6ac3b584c50aee 0xbd417189e30a0a 0x50c2db85270e42 0xab405880e2871b))))) (q (q (q (q (w 0x164c40184f310ce 0x2114224861708c2 0xecc50e8841071a 0x1e0c1d3850b0752) (w 0xf441e5851f0a46 0x148428e851307aa 0x9840638950855b 0x6340d887b701c6)) (q (w 0x219c27580b102da 0x185c23085931006 0x204c28e85230892 0xe3628f85210a1e) (w 0x2f921d3c32b0f6d 0x8b41568813071a 0x2f8c1ad835f061a 0x17944ea42ad86c2))) (q (q (w 0x68439880e2871b 0x98415288e1018e 0x6dc59144c580b6 0x13a232ac5210a3e) (w 0x148428f84eb00ae 0x6544bc84f280af 0x2112398c5210a3e 0xa2c2e380b1133a)) (q (w 0x6942c7813b051a 0x5b40d987830546 0x174c27a879f045a 0xea427948678f6e) (w 0x15c398886712a3 0x200c18685210a3e 0x16b405483d68e63 0x148429187d9051e)))) (q (q (q (w 0x2756058899890cf 0x13aa591c28b1026 0x148428f895192a2 0x65c0d68b2297c7) (w 0x200c0ef829717c6 0x1cc443385c7108a 0xe9c156879f06b6 0x1cc6058899c874f)) (q (w 0x219e36986c70741 0xa3c40989d51089 0x148c1d385930c2e 0x1e7c1ad83610a3a) (w 0x5a21d3c803055a 0xa2a591c1d90caa 0x1b4425a8b2313aa 0x12442c88a7b0da6))) (q (q (w 0x134c3f58513084a 0x16d431683fd0022 0x2a844c985e90ba6 0xc341ea83d10796) (w 0x97c4018bd30f6e 0x2114156879f04da 0x148c1ad859b0c2e 0xe9c2d1851d06c2)) (q (w 0x19540cb89509647 0x2c8c1eb80c30516 0xe9c2d1827104da 0x77c28f82ad0f3e) (w 0x257a156c35b0a42 0x2e4c4cf8485091a 0xe9e1ea83d10796 0x19562c985a30fb1)))))) (q (q (q (q (q (w 0x2a8432a83a71005 0x265c06180e3018e 0x25461ea83d10796 0x148c4afc5c70c2d) (w 0x27544014b238a3a 0x18b426c82a293ab 0x2f4c2d885e90b22 0x97c21285db061a)) (q (w 0x275452687b7051e 0x211440982ad106e 0x13661ad83611646 0x200a5f1c1770545) (w 0x6d44a144d989b2 0x27541458169074e 0x13642c985c91006 0xd7c4a881d91026))) (q (q (w 0xd841ad8b23108a 0xe9e0bb81a886bf 0x23ca26cc26117c5 0xf5a4a8c5b7084a) (w 0x2f960698be381b2 0x23bc5e4839d1749 0x214450e838717a6 0x22144228bd5086e)) (q (w 0xc343f5851317b6 0x2e4c5ec84250b6e 0x21461ea83cb07a2 0x200a5d2c0cb1761) (w 0xf441e58aa110a2 0x20dc1ad836107aa 0xab61af879f055a 0x2e4c1adc11913ed)))) (q (q (q (w 0x200c1ea83cb07a2 0x214655b87b686bf 0x5dc5e9c2b10f6d 0x2ed421b4bd582da) (w 0x9ec3054bb588e2 0x1af421385eb0872 0x128c20a8413176a 0x19142388641090a)) (q (w 0xf2c28f85231726 0x1fac28983d507a2 0x6940a088451082 0x17145ea879f1006) (w 0x164c2cd85af0b92 0x210427f82ad045a 0x133a2d7c82d0f06 0x69409d84c9075e))) (q (q (w 0x210427f85210a3a 0x228c4014bb58f06 0xf452680b11026 0x7641c283af0992) (w 0x5dc3db85210a3a 0x2945f143af8f06 0xabc0ec8167149a 0x5b43c181770f6e)) (q (w 0xf7c522841c97ab 0x15d45bb848d0926 0x144c2a489c10d72 0x2312522c5cf0fd6) (w 0x190c4ca884504be 0xabc0638a451092 0x2f540b2879f1026 0x5dc3db808909fe))))) (q (q (q (q (w 0xebc267816d0f06 0x2104290851d0342 0xe4c5f243af8f06 0xebc0d5813b099e) (w 0x5b40bb87b7055e 0x147411685af176a 0x76412d82ad0a42 0x20b442084ff03be)) (q (w 0xdb21d7c3650f06 0x16be4c882d9024a 0x221406380b11715 0x1214409899f024a) (w 0x11c42d788490c7a 0x1852092c8030a3e 0x49442285c50906 0x14741ea83cb0a46))) (q (q (w 0x76412d82ad1042 0x4961d7882d03be 0x25b21d7c52f0ce1 0x1e7c146829113aa) (w 0x8b40d2813b0286 0x1edc0bb85af83be 0x164c2d185e31026 0xab43c184fb0c72)) (q (w 0x185609285230a3e 0x50c3cf89d50515 0x1e0c57f813b06ca 0x16cc32188450a4e) (w 0x2a8430a8841024a 0x18561ea83cb07a2 0xf2c1e883d51541 0x17c4133800c918b)))) (q (q (q (w 0xe7432886971006 0x29a44b884e30aaa 0x5dc0d28145027e 0x13ec25787eb0a26) (w 0x2112006c5b30baa 0x9b4539829113aa 0x25b44ba8802828b 0x5140b4865505b2)) (q (w 0x1edc13689870b26 0x77c0ec822d001a 0x49425a84d3055a 0x231430a88490f06) (w 0x6940b68b88801b 0x50c27d82ad045a 0x343cf8783024a 0x343cf814310a2))) (q (q (w 0x1e0c09284fb045a 0x1fc405e8802801b 0x10641af412585b2 0xf541e883cb1726) (w 0xf541e882550042 0x3600688410796 0x21144b686431645 0x267c401402183be)) (q (w 0x5a643682b2828b 0xa421afc5e10c71 0x2e3a27dc5a30b26 0xe5c49646158cb6) (w 0x2f7441b46558572 0x164c2644851801a 0x4ec0a184eb105a 0x147c0d481ab02da))))))) (q (q (q (q (q (q (w 0x131a436c5210a3a 0x14740ec84c9007a 0x21443c1403d8a42 0x23165e88509105a) (w 0x31c496c8571005 0x5ac01c812301c6 0x76427681c1072e 0x147c409807504f2)) (q (w 0x42449b80e2930f 0x98415380c70246 0x261c0b6818d0f6e 0x1d6c40980870ba2) (w 0x77c12a885100ea 0x3441b82ad03c6 0x1d6e13c83d107aa 0xacc06388571025))) (q (q (w 0x15c4018397032e 0x13242c9859b09d2 0x694282813b105a 0x1e0c28e81df02da) (w 0x24b2428c51f0a42 0xe5c2e584c5053e 0x204c2f287b709da 0x16bc28f852109d6)) (q (w 0x164c01e8813143a 0x21b442884eb10ba 0x1d6c3c1825b024e 0x7641168841118a) (w 0xf441e581df0a3e 0x20dc156852107aa 0x200a262c279001a 0x1d6e32785af816e)))) (q (q (q (w 0x1414428c50b1059 0x1d6c33048c5906e 0x68443f802500ba 0x23140ba80890fd6) (w 0x21040ef81d904b6 0x1e0c116800d098a 0x1d6e31385908cc3 0x28c24280e50219)) (q (w 0x1764064842d088a 0x21460a1885081cb 0x20dc11686610356 0x13143c184f5001a) (w 0x23165c487b68cc3 0x692330c2ad0cc2 0x1e0c330816d10a2 0x13d40068837045a))) (q (q (w 0x3242224661898a 0x24b62f08ad890a3 0x20dc262850f0cc1 0x35c15b44c5801a) (w 0x20dc15686618bca 0x24de262879f001a 0x12141cb88f71005 0x17843208b79130f)) (q (w 0x1edc290851f0a46 0x1094242894e9323 0x95431f880311ee 0x13a402b8397032e) (w 0x174c09181df09d6 0x1edc28f83d10a42 0xab40068837126e 0x30406183d680af))))) (q (q (q (q (w 0x14c0288112929f 0x3041674aff802e 0x18fc27d828d021e 0x2bfc0cb8255035a) (w 0xf541e881e303be 0x24dc262879f055a 0x43e2d185930246 0xe5c5c988ef1005)) (q (w 0xf441ea810f09da 0x2644424851f0796 0xab40068837126e 0x1784409849b00ae) (w 0xf541e8851f09d6 0x43e00688370a42 0x43c27380571025 0x3b202bc00d106e))) (q (q (w 0xea402b410f8182 0xea61af884880af 0x139e16c897312d9 0x2664230861d1089) (w 0x139c14780b10872 0x212440985b5084a 0x148c2c985a30bc2 0x187227dc51d03be)) (q (w 0x148c42285c70906 0x25ce28e83d50796 0x1e7c4b989d51025 0x139c1d44991898a) (w 0x77c291899106ca 0x13143cf85b5055a 0x200c00688370a3e 0x38c1b1828a855b)))) (q (q (q (w 0x1e0c0d2813b055a 0x65c029804f09ea 0x13cc274816d0366 0x131449b879f09f6) (w 0x8b429081df0a3e 0x200c02b800d106e 0x7642878258801b 0xd4202bc00d03be)) (q (w 0xbc4422419785e2 0x340ec8258855b 0x224c223436383be 0x11ac23e86d28753) (w 0x46c3e744c58ca2 0x3448487ce89cf 0x20b444584c889f7 0x148428e81e303be))) (q (q (w 0x148428f838c9117 0x242608d8356871b 0x21241c688ad0f6d 0x1f3c410822d00ae) (w 0xa8a456c363001a 0xc3448449378b06 0x22b42f086411323 0x8b428f85231042)) (q (w 0x65a456c00d0f9e 0x8b45a94197861a 0x1902591c00d0f9e 0xc3418a88490bc2) (w 0x1a4a5c7c51f0a46 0x6045b8868903de 0x153c2a885850bde 0x29dc2bf888d008e)))))) (q (q (q (q (q (w 0xc5449b8631167a 0x134c11687eb0a26 0x13d44568485033a 0x143441685b30ba6) (w 0xd8c00687cf1082 0x212418a8936976b 0x147c2f28bce97ab 0x2ed44244bcf8a42)) (q (w 0x147c0ec84ed166a 0x1edc29081e30ebe 0x2f525dac363179e 0x6cc2748b790b96) (w 0x2f3c3db8bb502da 0x343e785210a3e 0x172e456848506c6 0x1edc45689871025))) (q (q (w 0xd8c2e58057071a 0xd8e1738bc480af 0x7cc5628ac10ce1 0x16242c285ef07be) (w 0x217c4e085751522 0x1fac28984fd0a92 0x15c41b85cf045a 0x210400687cf062a)) (q (w 0x343e7822d167a 0x137c21f8a448b97 0x152442f857f0b0a 0x173c116884109fa) (w 0x2cda42fc057106e 0x217c00687cf045a 0x8b452248ad9026 0x261e02b883709fa)))) (q (q (q (w 0x22b4522c30d1711 0x21122e5c5cb0f6e 0x2c417888031376 0xb6428e8523051e) (w 0x2cde00687cf1377 0x210409d848716e1 0xe6403a81c11042 0x1fac289899f10ae)) (q (w 0x200c189830f095e 0x16cc02b883709f2 0x1f3c2f187b71116 0x172c4248813001a) (w 0x11cc4104b798b26 0x1d407180b10872 0x200c2128b79018e 0x8b459b8359022a))) (q (q (w 0x343e788130b46 0x2cde2c9888b0b66 0x16cc59b89bb06a1 0x204c2d1822d1116) (w 0x2cde00687cf0b26 0x1b8424a849f1771 0x11142c8839908a6 0x5f4328842d088e)) (q (w 0x12bc2e787eb054e 0x1a4c37281d30d2e 0xa7c4674b798a26 0x5240a58b790196) (w 0xd6413f8281061e 0x8b43f5851306a2 0x98456085b70b9e 0x343e78057106e))))) (q (q (q (q (w 0x343e782e9119f 0x132409d812a96f3 0x16dc1308b79105a 0x204c3db8b370f3e) (w 0x164c2e588490bc6 0x343e785210a3a 0x97c1308bd28257 0x21122e5c13b04fe)) (q (w 0x13242e28803127a 0xba41a8830d0b96 0x4ac11685210a3a 0x172e00687cf0b6e) (w 0x2cde00682e90f9d 0x23125dac5771081 0xc3400687cf062a 0x2cdc46788c4978b))) (q (q (w 0x204c591830d178a 0xf5a2e5c5cb105a 0x233e06888c582b2 0x8b4591c11b06b1) (w 0x2f16410800d0f9e 0x222e41685c91115 0x150c5e9c43f0541 0x1f3c2e382ac97ab)) (q (w 0xad2156c79f001a 0x26ea4aac26d12aa 0x343e7888b0b66 0x2f6609d81c09377) (w 0x190424284a91041 0xc3418a83491092 0x7025edc51f0a46 0x45406380e3050e)))) (q (q (q (w 0x1f3c1168357054a 0x1edc4dd825f001a 0x15c41b85cf12aa 0x1e7c4098bc5055a) (w 0x1102143c12b0b96 0x1b3c24283970856 0x10445628641076a 0xc545ed869b1092)) (q (w 0x7cc143830d061e 0x130c260838507c6 0x144c28f852317b2 0x97c56084af0fd6) (w 0xab44aa87b71376 0x222c2d984f9178a 0x1e7c02b88370b9e 0x343e7812b0b96))) (q (q (w 0x19c1eb412b9026 0x26ec138812b132e 0x204c5e282ad05b2 0x1302095c5cb0f3e) (w 0x15da143c1ef03e6 0xc2414642ad893a 0xac2184c1e303b2 0x294c46045cb8b36)) (q (w 0x1b324aac5d502ee 0x2e9c02e49bb8cb6 0xe74065898094a7 0x204c5348a531303) (w 0x20dc2e780890fd6 0x962562c02700ae 0x77c0ec800d0256 0xe9c56281a48257)))))))) (q (q (q (q (q (q (q (w 0x178c562c7b702ee 0x77c0ec8257045a 0x340ce8057106e 0x18e419f8ac4974f) (w 0x7640ce8257174e 0x8b40ef851f0a46 0x13d402b8837001a 0x8b44c842578256)) (q (w 0x2c8a4c8c00d0f9e 0x1e7c1468ac585b2 0x178c40987b716f2 0x264431c85930b46) (w 0x147c2918511105a 0x1e0c0db8621045a 0x343e7812b04ae 0x168c49084a684af))) (q (q (w 0xb6430e828d08c2 0x1f043cf83590b8e 0x139c27d830d0c92 0x76412b8259036e) (w 0x14740ef851f0a46 0x4ac00687cf045a 0x6de33f86968257 0x11a43034257829a)) (q (w 0x4ac41044e78bd6 0x13ee05b88928257 0x217c4c3830d15a5 0x764420825d0112) (w 0x4ac424800d03be 0x22b442440899026 0x2243db83150256 0x343e7812b1092)))) (q (q (q (w 0x25545e989368113 0x4ae0bb83150baa 0x6c602781b10331 0x14740d981ad0991) (w 0x1c0a12ec0890a42 0x6b426547c18d3a 0x6cc12c485f8366 0x22400681df03b2)) (q (w 0x138c1cd86bc915b 0xf8c2c285eb1396 0x182c308802f016e 0x144c17586531706) (w 0x173c044816d0fd6 0x12d42da8057106e 0x200c238800d0f9e 0x232c264439b9042))) (q (q (w 0x147444585c90f06 0x2240b6822d0a42 0x97401e48cb896a 0x1e7c1cd88450b8a) (w 0x2e0a01ec8ad1196 0x17141c2884505d6 0x222c12e885f0f3e 0x22b401e85010f06)) (q (w 0x20dc044851d096a 0x208440185b500ae 0x2ed201ec00d0f9e 0xf441684f9045a) (w 0x9762088057106e 0x1bdc1cdc54d0ce1 0x2c8a37bc7eb0a26 0x1f3c410822d166e))))) (q (q (q (q (w 0x46c410485f801a 0x232e00687cf115b 0xaf423184710ded 0xd641ab84ab050e) (w 0xe141da84111196 0x8b43a484c307c6 0x200c2da81df0362 0x173c4b883f9095e)) (q (w 0x208427c8543072e 0xf4416800d0f9e 0x6cc0b68057106e 0x9741da44c38112) (w 0x77c0d88385097a 0xf44168543072e 0x6cc0b68057106e 0x228c409403d8112))) (q (q (w 0x2c42618803007a 0x6b442f879f0516 0x20841168ac50112 0x76412c800d0f9e) (w 0x1822006c00d03be 0x4ec13e403d8bd2 0x148c2f1892a80af 0x98c13f40898a3e)) (q (w 0x4fc11c81aa835b 0x5e41ce85428363 0x9661888a908367 0x110212ec4bd0349) (w 0x19421dac3f115f6 0xd42261c69702ea 0x113430346f7848a 0xb8c304485f8bd6)))) (q (q (q (w 0x11d433848cb8bda 0x20dc1cb8bce9243 0x2556287838c9257 0x112623082d90891) (w 0x261e177824106a1 0x18e2044c6430111 0x178c28f8523067e 0x25b44b949919092)) (q (w 0x105423b84aa958b 0x2bee349868895a7 0x15c2185c30b06d1 0xf76296860707ba) (w 0xdaa57dcafb0301 0xc4434d436b95ea 0x2cb40cc4b37862e 0x179457f863f129e))) (q (q (w 0x77c15b82af0222 0x35c1ea83d103c6 0x18fe39c8856856f 0x16c453dc42514f5) (w 0x38c031808695ff 0x43c1e881df165a 0xd0c1ea88e5021a 0x1ea2043c1df03c6)) (q (w 0xd4a087c27d027a 0xfe41e1434381f6 0x239617886108f53 0x257a49ec5b71279) (w 0x2cbc59e884505b2 0xada4afc51d0a46 0xd5c394830d0242 0x1edc08d88211202)))))) (q (q (q (q (q (w 0xd14122864712be 0x25ca480c8211092 0xdaa4afc6010606 0x257c42286450656) (w 0xdae4108849001a 0x5d446c8a971721 0x22d45e484150826 0xc34251893710b2)) (q (w 0xc0c30e836908c2 0x147428985230b8e 0x48c246800d0fd6 0xdca4afc8210ba2) (w 0x34422864515ea 0x48c4af88491042 0x24043e7836b0f6e 0x12341ea83d10936))) (q (q (w 0x94a1b5c8211092 0x2084006899315ea 0x1e0c1b5884084a7 0x15bc090872886d7) (w 0x211418682b70b8e 0x208429189a1116a 0x35c5ac88371082 0xf541e8849b04da)) (q (w 0xdac4108849091a 0xd5c11f8728856f 0x45409083f9172e 0x2f24043821111b2) (w 0x31c49b88590afe 0xadc3db8631062a 0x1fac289834514ee 0xf541e8849b0ba2)))) (q (q (q (w 0xdac4108849091a 0x94c08a8a98810f 0x200c5628821091a 0x21240ef80870f9e) (w 0x129c2248358810f 0x208408d88210a3a 0x252c2a78920847f 0xbac0d7886908ca)) (q (w 0xc5c11f88450bd2 0x144c122864716a6 0x21c3cf85b70fd6 0x21242468a77068a) (w 0x6be42087831042 0x1524201858509c1 0x25540b68837047f 0x208424685d11712))) (q (q (w 0x22d449588d884a7 0x1234129830d10b2 0x9fa129c8411042 0x1a4c32782e7028e) (w 0x84426e81810d12 0x32c42c857f11b2 0x18c447183150192 0x16dc3f5851304c2)) (q (w 0x51e410848d14ee 0x6740a382530f6d 0x21c3cf8849035e 0x6642f28168828f) (w 0x44408682af00a2 0xf540ef832b01ae 0x16bc00241698246 0x9fc0168143027a))))) (q (q (q (q (w 0x17443f585130fe2 0x120d7c2610b6e 0x21fc48f80e50282 0x17443f5851301f2) (w 0xc6c18c830d04c2 0x39450584a881cb 0x1fac28982f30d3a 0x21c3cf8821091a)) (q (w 0x396424831b0632 0x5d421680231735 0xa9c22283d705e6 0x39406380d101aa) (w 0x12342e887eb0a26 0x51c3e781231042 0xc64043879f04c2 0x6ba072c8490636))) (q (q (w 0x21020d7c31b0632 0x1e7c42481af01ca 0x50c5b840e5810e 0x144c2858841105a) (w 0xfe427685b70fd6 0x16142f88837072e 0x13640b6816f11b2 0x21642bf8bc90c5e)) (q (w 0x5a43db80e511c2 0xf4424d85d10a3e 0x2084424848d07aa 0x51c3e780870f3e) (w 0x4941b440e58f06 0x143c0e14125801a 0x238445a816d106e 0x21240068125061a)))) (q (q (q (w 0x1edc091884100ea 0x212424685d104a6 0x394043879f1042 0x2082043c1470f9e) (w 0x1e0c12280e59696 0x276c3cf87cf024b 0x2c520a3c841010e 0x15bc3948b2d0162)) (q (w 0x6be4ed808682d3 0x21f412f859b02d1 0x16dc0a3852301ae 0x21043e781af0f3e) (w 0x264432480871042 0xc2a0a3c0870c42 0xcb404489db0246 0x340f181d9028e))) (q (q (w 0x7bc55b4089810e 0x121c5c78671106e 0x118420984a7090a 0x2b4c16c861d1136) (w 0xc3c18988ad06b2 0x1fac28e85130a46 0x171c41080890f6e 0x91448482450f3e)) (q (w 0x46c25541479042 0x51e0a3884082d3 0x294c16c811d1765 0x4ec01382930cae) (w 0x26041d38a69034a 0x20dc2c985a302ee 0x147c291835f0c72 0x21c2e887eb0a26))))))) (q (q (q (q (q (q (w 0x65c41080890f6e 0x27544208649048a 0x2cd20cbc7cf108a 0x7640b6829f1732) (w 0x6be29081e30ebe 0x129c20984670ce1 0x2b4c3f585130952 0x121c33841d99042)) (q (w 0x90418781d90916 0x144c1ac83530416 0x2243db8ad30fd6 0x233c14541d99042) (w 0x26403f894f165a 0x187423084ab0822 0x1bc45681d905b2 0x15bc3c187290242))) (q (q (w 0x147429185c7028e 0x51e410879f001a 0x34406a88c50611 0x18e459685930b46) (w 0xd4c124830d0e52 0x21c28f852306b2 0xbc43e7884513aa 0x65c3248783115a)) (q (w 0x1e7c4208147108a 0x31c5c541478f9e 0xb642e889d51652 0x34199836908f2) (w 0x21c0a380210246 0x15d20cbc8210f3e 0x2d7c11982a3042a 0x65c24584a10ce2)))) (q (q (q (w 0x1fac28981190e52 0x14bc2968a370f6e 0x182c2f585890c22 0x20842d885d108f2) (w 0xccc1b482d90112 0x51c0108123001a 0x20da0cbc79f010e 0x19c42f0816f09c2)) (q (w 0x121424585670c82 0x17ac0cb84a70956 0x182c296852f0b0a 0xb6423c8611146e) (w 0x148c199812306d2 0x343f585130a3e 0x842e885b10f6e 0x20843cf8087028e))) (q (q (w 0x6bc41b41978112 0x65c42041af82ee 0x17ac245873a832f 0x21043058611088a) (w 0xda409482d9018e 0x174400683330246 0x200c2388425086e 0xbc41080210b62)) (q (w 0x10942388885086e 0x27540cb87831006 0x1e7c0a380210b62 0x494010c0871042) (w 0x2eea092c8410f9e 0xf2c28f86430906 0x19420a3c51d07aa 0x29a445281978196))))) (q (q (q (q (w 0x15d420c8a5283b3 0x20820efc8210fd6 0x28b430541e388f2 0x32c32d81e30946) (w 0x1fac2898a69114a 0x21b20f1c8210ba2 0x6840cf88370a16 0x50441681e302ee)) (q (w 0x1edc130827f0e42 0x94e01085b70112 0x6a40d2814103bd 0x229411982150196) (w 0x144c0d78a2f14d2 0x1edc01086210ba2 0x94a0d7c0870112 0x2e1a0efc02105ee))) (q (q (w 0x161410a82b7945e 0xa9c21f84e309ca 0x13640bb898114d2 0x190420685e1106e) (w 0x77c242848b093e 0x1fac289851f0a46 0x16dc13086210ba2 0x21c04487b70042)) (q (w 0x134434e41df9042 0xf0c17182f5035e 0x2e5c12984650826 0x1fac28984a70952) (w 0x2243db82610ba2 0xada0d7c8210042 0x13942c282151296 0x29a4153843f09c6)))) (q (q (q (w 0x20dc26c81771302 0x121424586410bc2 0x51c42281df035e 0x210409283450666) (w 0x1fac289851f0a46 0x1e0c13086210ba2 0x1edc41080210b6e 0x512092c0870112)) (q (w 0x51604487b7053e 0x76434b824101c9 0x144c1878313028a 0x9fc01685d10fd6) (w 0x2243db82610502 0x208458e80210b6e 0x39601082e91082 0x78c42286431105))) (q (q (w 0x1d40dd4145801a 0x21c006814502da 0x4ec09280e50f9e 0x984140827f005a) (w 0x842db80890f6e 0x51e0068882828b 0x210442282f70289 0x3943e781470c86)) (q (w 0x53a072c021010e 0x19fc370842d14b6 0x1a6c34b81d30cae 0x5162e887eb0a26) (w 0x7c41ac84a10aed 0x5f44c041478482 0x19243008145035f 0xc4c5c7863d106e)))))) (q (q (q (q (w 0x174428f830d061e 0x4940ce80870c42 0xa040168487090a 0x98413f8841028e) (w 0x842db80e50f9e 0x2c7441080890f6e 0x53a0a2c8210f9e 0x1a5c23a867f1772)) (q (w 0x20843f585130ce2 0x1f3c1748144828f 0x1a1439e41458042 0x1f74304860b029e) (w 0x85427041d98fd6 0x17b40a381df841e 0x6742e881d90b0a 0x211442084870916))) (q (q (w 0x178441b863d0c86 0x147c29184850c82 0xb64140827f005a 0x34072812306d2) (w 0x4940a280870666 0x2243db82611042 0x10320f1c0210b6e 0x94e0f881e9055a)) (q (w 0x17b4151817b028d 0xb412981d903c6 0x211441b828104fe 0x190c2f082d91082) (w 0x48c31e864106d2 0x122c24381450666 0x4940ce80e5090a 0x1edc01085b704c2)))) (q (q (q (w 0x148c2e880870112 0x86410800d0a3e 0xd44470819f04fd 0x3c337408784c2) (w 0x23d2072c0cf0113 0xda2092cb250b1e 0x8440941458246 0x222a0a3cbe10043)) (q (w 0x13d4092879f17a2 0x7660a388210042 0x4a20f1cbdf0041 0x22dc4a782538246) (w 0x3444584f9106e 0x78c3c1802109ea 0x1e7a0ecc1d90f9e 0x764410842511ea))) (w 0x14c46741d99026 0x13d400681c3038a 0x78e0a381d90042 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,10779756650938334606390874889960962898313741484036),(3,32039854985043496312889349),(5,824251651279978631),(6,1925297),(7,1805979735667294212),(10,1053962173398220933),(13,1053962173398220935),(15,1053962173398220947),(16,1925224),(26,73752887527039391577047177),(30,572025879938302012),(43,90713736257556),(67,292188910518474554870438731817),(68,1256540581128093700),(87,1076422440597127248),(98,12080816263),(103,84024698282161779601981458),(110,1107989974488637606),(114,2393537278867217863065048172249092),(116,9224227824150620029075),(121,36875705900513246224818197),(135,2353021977261412141442458062061574),(137,67103426624814250410000526),(146,53332018733109),(148,92919471194260),(149,38387232159450402621153321),(150,572010485164728352),(151,38387748641262869798314016),(152,8781695141208258961583),(156,124804368744580),(162,106115624304816),(163,1925288),(166,10773132750418941878276),(167,10773348923201055662084),(168,10773348927599370608644),(179,810742502202318980),(180,53332488618049),(181,1026919682631049348),(191,10846928735012546469894),(192,10847144907794660253702),(193,10847144912193109417990),(203,119989097627488584571437060),(204,1035923583082487942),(205,1035927981531652230),(214,522450546083668004),(215,4353900032387388465159),(216,3837377666631099293704),(217,463926292795170823),(219,1319612968828518444),(229,1148557009173881015),(233,1806001728584532012),(236,15771811925),(239,4353900032388126728239),(240,9003038032051945513128),(241,129204764082261),(255,1098977826827509908),(258,16913375373),(272,631424986976139899957829845014),(276,16040902799),(277,9445786914167115235473),(287,38387748713329811161595942),(295,8633945523490613641361),(297,106114214707348),(299,262460819671553603842240454660),(300,572022031244599355),(302,32947065962167475334619174),(309,15089697890763104739346),(318,32988905898004),(322,3318039),(323,4280113054993776877613),(325,103366241058964),(330,77380587377131808972079252),(336,34088551759894),(340,531454996156563478),(343,104465886920854),(356,155039394127890),(359,119859452272786),(361,69822476669742844266422359),(403,9408893426020367302818),(408,77078356106882334879662240),(411,9408893424920318804130),(414,9445881510650816422063),(417,418870503634599957),(429,53332018855953),(433,454899300049502253),(445,216060880781411),(446,887298196832829572),(447,896305396087570564),(448,14631461010),(449,224307217989731),(454,1058473471284535465),(455,1459221259950268420),(458,125358017388676),(461,18777597050402363529304283675741339692),(463,1468220762757849127),(464,1468229558850871302),(467,3837386668332997222408),(468,2393539759583294909731088946479108),(471,20771479616327491572077834781940203566),(474,38387748713324312529608783),(481,15053020595190753755202),(483,923326993851793540),(486,932334193106534532),(489,986377388634980484),(494,37783433390990833404936269),(502,1148557008569901229),(512,38387453479846891496267846),(513,572024230469492830),(515,139654017458350),(518,4612208486565254938669),(519,1071978770998018193),(523,436895898266763281),(535,4612208489316315996180),(537,139654017433774),(542,522470888793735188),(545,51682885550102),(552,522469789684899860),(554,572025880072536158),(559,139105066508434),(580,130307430383793),(600,213861857525859),(609,17613609726801645310645872814238875652),(610,262471398990104467993576652804),(613,1062977070777794724),(627,563013732344225877),(630,1071984270166769830),(632,125906229469331),(637,210469755947025351500909035524),(642,4169419053361002782758),(660,35063018201414797586178116),(667,33853944789819434383802372),(668,13429788193594314162220),(669,13429788191944442740780),(673,56631627399206),(674,138554371571884),(683,13503521126143398363182),(684,13503584177088541343790),(685,13503584176538181550126),(688,131407076245678),(689,1053947328648847525),(695,626473226744648405331644784657),(701,68725651431484),(703,69826371108926),(705,69825297104947),(718,9445872512250003554485),(722,77380587570812985120686244),(735,468429892288651341),(741,1108020211259728038),(762,14352134411077055889466),(778,30830486412040401280090116),(781,1416241616446957777358985134688689933623803908),(783,631423777164660390964994629766),(793,68725987065888),(795,77380661420849021262217422),(798,1153061708313116862),(799,3800484190580992688135),(805,1751936540138848260),(806,869298094457880736),(807,1769950938648330244),(808,1787965337157812228),(809,4612100396326377136148),(810,609126650398519927660924878935),(811,1823994134176776196),(812,69827176415294),(813,1842008532686258180),(814,138553766846531),(816,127006345191605),(817,3318025),(818,3350793),(822,3252503),(824,262470492037476332793191841836),(825,3350807),(830,3219749),(831,3252517),(832,3285285),(834,3350821),(835,3186983),(837,3252519),(838,3285287),(840,3350823),(841,1769972931565568044),(842,14646976032994075500562),(843,1783483730447679532),(844,14757656497436332810258),(845,1819512527466643500),(846,1842030525603495980),(847,277330607695589446404865884176),(850,14905230450026009223186),(851,14352044320389790793794),(852,14499618272979467206722),(853,30239925518358),(854,3187007),(859,3350847),(860,572017632124526614),(862,262473514794756239832709087236),(863,3318085),(865,3187015),(867,3252551),(868,3285319),(869,3318087),(871,14942340130748496445506),(872,218259904036963),(873,14610298737421724516418),(874,222108194734179),(875,60480052568102),(876,756685010740740136),(881,3187039),(884,1026900988382969956),(886,15053110685878018850874),(887,14499708363666732302394),(888,14905536733288342437946),(889,80273342496852),(890,864771401797632064),(891,508942496182009897),(892,19276077838658044248479710739547332669),(895,1134987379439861884),(898,1143994578694602878),(899,80273342496880),(900,80273342496854),(901,819735405523927094),(902,1035908187637710950),(903,80273342496864),(904,810728206269186100),(905,1153060604975915181),(906,9408979015306088816830),(907,8634116662475879710870),(920,81922005573714),(922,46732935602212),(924,56631627014151),(925,37783101318059662709923844),(926,15053034108739421585474),(928,1031427681311695017),(929,631425893227742222419611631776),(930,4685981958111746252841),(932,59380540940324),(934,8633945524590058242210),(936,68726255427661),(938,69827377766453),(940,631425893227580086235621040293),(941,314472437570251251481435430962),(944,1031430430090764457),(946,563000536661000252),(948,307042076661112988414421516332),(949,3984965149811403989012),(954,864791743903596608),(968,4949474988140540958171541778694204),(980,123314529255307582965866562),(992,1652879341253935148),(1004,1098981675319574661),(1006,563017031214735420),(1008,8560329705973257527462),(1009,68725181653069),(1010,8560329705973257527465),(1011,3712052377867790014994627884261470),(1014,563007134804648013),(1016,32989040254996),(1017,563013730800648260),(1018,77077654900915705845399702),(1019,522464291522641973),(1064,4353854987594686193683),(1065,572025878663061566),(1066,531476438915391510),(1067,47834460635158),(1068,69825297276990),(1069,8523332619641111781512),(1070,1071984270166614182),(1071,563013732344258651),(1072,67624126308374),(1073,51682885394454),(1074,531458844581601302),(1075,262474119257666047147430658054),(1076,572025879938170940),(1077,10134519892),(1079,1053948428495978658),(1080,9408979022452780179644),(1081,391858251249369095),(1082,1148524018187550862),(1083,1148557007965921461),(1084,508967237945262128),(1085,140200014823574),(1086,140200014921878),(1087,30240126828564),(1088,126459138875433),(1089,140754602696880),(1090,50583374045204),(1091,50583239688212),(1092,9445881522748867313852),(1094,572024229194113079),(1095,9334908288592877338778),(1096,572025879736934462),(1097,2435213424755130548228),(1098,1112523260997050516),(1099,8633945523490613698722),(1100,105007722922016),(1102,1148522370866495638),(1103,855784545856962695),(1104,106115154387079),(1105,47834460618772),(1107,122602056712224),(1108,1842001935952134150),(1109,139654017376430),(1111,127554691555464),(1112,572022030372397118),(1113,106112939622536),(1114,572019281996005438),(1115,127005405552775),(1116,8560158544446727987336),(1117,10134519894),(1118,42374132388109497791028127430919815206),(1119,4612208498113348599868),(1120,571992890495352870),(1121,139652943691931),(1123,522463190534496276),(1124,2271904730338006202848682145497134),(1125,563013732343963701),(1126,262468981064678267941168398340),(1128,623995532908949338447685451972),(1129,9335106447525834768546),(1130,522450545815232548),(1131,157908300264026684373581145366796356141092),(1132,572010484829143110),(1133,436899746759057425),(1134,76473561146694288360972484),(1135,1098977826827305021),(1136,531458844581601318),(1137,571992890495377446),(1138,563013732344234049),(1139,495452590638030889),(1140,75566866777478066511241399),(1141,3837377660034230853670),(1142,631420149206578397316054794390),(1143,572010484829167686),(1144,572025879938302044),(1145,522468140014780469),(1146,53332018872373),(1147,423386199433461815),(1148,1148555905367113890),(1149,562985691106377760),(1150,4612235521361185349677),(1151,2576175541550174941237294320287793),(1153,4280059002999135305748),(1154,4612100396326712680468),(1155,4612235521359776161861),(1156,53330676531248),(1157,508942496181780497),(1158,1098981675453816996),(1159,8634116660276118233255),(1160,554006529867948052),(1161,9445881522749001416894),(1162,35667370430758767011749926),(1163,4612208495363965493268),(1164,4538421519069932724292),(1165,8633945525140149616802),(1166,563013731270418492),(1167,454893802491289620),(1169,9335097462319832473764),(1170,1044935730676441223),(1171,522470888793849876),(1172,53332622876704),(1174,9408979019154983493822),(1175,9408965512754617868478),(1176,75566940623001157109170323),(1177,869299194305052817),(1178,9445881522749001547966),(1179,4686004471159463534630),(1180,4612235521361185644636),(1181,563017031214735452),(1182,68725181481013),(1183,522470888928092180),(1184,53332153114677),(1185,87970863448087),(1186,46733271162933),(1187,68725181423666),(1188,671100122327326802),(1189,4612235521361185251373),(1190,9334921796642577686697),(1192,50583374045237),(1193,554007631661555782),(1195,53332622934033),(1196,1139511323186765957),(1197,68725315903541),(1198,4353927054535982473286),(1200,125356406022196),(1201,134153036538019),(1202,636364051456599911014700556424),(1203,70729281746455554384216209),(1204,68725181661237),(1205,9408915964908889538722),(1206,869298644079460476),(1207,1098981675319574549),(1208,4353927054535982620710),(1210,69827377668156),(1211,139653278580841),(1212,1107994922022486151),(1213,99515734925349),(1214,314470321470415540720478142508),(1215,125356540239926),(1216,35667149065317486306836487),(1217,1098994319703179412),(1218,123314344747336099095494722),(1219,563012080190865453),(1220,138553766936681),(1221,9076838540034976899143),(1222,1040435979809603759),(1223,15435898981),(1225,69827377741886),(1226,1148524020133937318),(1227,103366240837765),(1228,68725315903508),(1229,2064501),(1230,68725181661204),(1231,51682885672982),(1232,572025879736934494),(1233,124807187701924),(1234,9408884439714383601799),(1235,32988906012692),(1236,124806717800596),(1237,73752924623199418436657316),(1238,15301681193),(1239,1040432131183132807),(1240,125906229543045),(1241,9445881521099733713007),(1242,1108016912255041711),(1243,1040435979809628310),(1244,103912372674645),(1245,1472713363241877508),(1246,100615380787239),(1247,4280099517803394138117),(1248,4685981960860727042096),(1249,9408965512753543889007),(1250,69827377668161),(1251,9445602261084432236694),(1252,77077654900917355112841366),(1253,30225949706249592599789572),(1254,344406301240456781604946178421155097722960),(1255,1148524020133961878),(1256,79170474745897),(1257,9335106449725394895010),(1259,4353895502396998885398),(1260,106115154362518),(1261,17114259637),(1262,633902378211967181993612247202),(1263,454896551270432809),(1264,5192923326925279062997258722361504),(1265,4612172464368527310884),(1266,508960089911697440),(1267,130307430523045),(1268,1153061709319749815),(1269,121502545199184),(1270,9335151509363249086643),(1271,531458295094239270),(1272,508942496047636512),(1273,62129588469808),(1274,8486322021404934709344),(1275,53332018855968),(1276,1107991623487627414),(1277,531458844581347347),(1278,302093037177446991626880196658),(1279,522470889196527684),(1280,69825498669088),(1281,572010485097603104),(1282,5963285945831363328468749115490310),(1283,400189345532024710323142247254707551936518),(1284,106115690905654),(1286,1026918033095172228),(1287,35737349496864),(1288,1153061708313116865),(1289,77380587633871627382005948),(1290,981897982156210240),(1291,4353679326865501896711),(1292,9408979023552426025150),(1293,1067415241476603984),(1294,1026940575633997924),(1295,4169450606599095320655),(1296,138546250604604),(1297,572025879736918076),(1298,62128917299217),(1299,37783101295547713162223652),(1300,77078356151936474907336882),(1301,4612172464368527351844),(1304,68727262240860),(1305,36876591452319023630868535),(1306,563013731270271035),(1307,68727262117947),(1308,572024230804594735),(1309,63777849122883),(1310,572022030170726447),(1311,9408979022453853921468),(1312,69826908086334),(1313,307042983687519092713074475057),(1314,12282282047),(1315,277330608654923736974124138512),(1316,4132476041012858945552),(1317,572022027821965350),(1318,1098981675453816980),(1319,1134976383651856436),(1320,1139542110049312935),(1321,2435051291319650533380),(1322,30239858483222),(1323,36876591452319023630884923),(1324,4353679326866038972454),(1325,36876591452321773685194802),(1326,311992929976338370547801489474),(1327,563013731270139949),(1328,1393954483540714657378122416727341194811588612),(1329,4353900032388126400519),(1330,4353900032388327940143),(1331,76473560971027511392895124),(1332,531472588476825619),(1333,51839621163964200392717820839492286358452670355097974089562767364),(1334,35667149065323536439697440),(1335,1139516820879220884),(1336,11732696752056584101934),(1337,1139516820879220900),(1338,69826908086366),(1339,69825297129531),(1340,8117382613242311696448),(1341,4612235521359440683085),(1342,35738289135648),(1343,10773348927599706152964),(1344,108312969494662),(1345,3837107435808439205893),(1346,53332488618001),(1347,123314455468331288261861442),(1348,9408884439712303276198),(1349,134702322122836),(1350,68727060570129),(1351,522476387627212868),(1352,572022031244574779),(1353,1491063),(1354,15053047628335000698926),(1356,563003286044188704),(1357,563013731270484028),(1358,14905446628855839596585),(1359,571992890025566240),(1360,119860593524822),(1361,38085074311363111413989420),(1362,522468140417458244),(1363,122408425186410819356295234),(1364,572024230267830327),(1365,131400163115070),(1366,4612194982366664065072),(1367,1130537659036631188),(1368,1153027619626319888),(1369,563013732344234075),(1370,609136625549358428175966994566),(1372,4686035998007800373303),(1373,77078245480481981489201327),(1374,292185285143143903719556767776),(1375,67),(1376,463906499438460975),(1377,4353895502396998729735),(1379,87970863448199),(1380,4612235521360849805365),(1381,9335151485721131761812),(1382,2352989796563120464672618579156998),(1383,53332622876737),(1384,571992890830938144),(1385,62128917159968),(1386,633902378359595182179011248302),(1387,125355600715816),(1388,9408979023553499766974),(1389,88517196365909),(1390,4169450606599229276177),(1391,508960090381090833),(1392,1076457629264707728),(1393,73753035317174659844440212),(1394,10134519904),(1395,671100122327343189),(1396,9113515823514512384134),(1397,81919790997589),(1398,1468234508263809030),(1399,88517196365916),(1400,1416257952161376861082128031654718503565901868),(1401,572022030170832955),(1403,572025878663045180),(1404,463922444504834070),(1405,262474118076930293647676858374),(1406,633902378470266619079974944941),(1407,563017029469773901),(1408,4612208486566060204064),(1409,127555161366694),(1410,68725181661252),(1411,9335097462319832539309),(1412,36876591452319023630835765),(1413,572010484829167681),(1414,77380661294717441678770326),(1415,5704802357),(1416,47834460618805),(1417,81922005327925),(1419,35737685082132),(1420,1148545463832297679),(1421,1031427680908943508),(1422,53330676531260),(1423,35667591764654508822978615),(1424,5839020054),(1425,53330676514864),(1426,46733606690866),(1427,46733606707253),(1429,9408839372927153651854),(1430,92918800089233),(1432,562982942461566996),(1433,671100120179580978),(1434,631419243840446821342454792354),(1435,14905541226988472623148),(1436,9003042531802678108308),(1437,9003056070092773687460),(1438,571992890830938160),(1439,4686004455216075153430),(1440,138554371571901),(1441,9335097462319832506541),(1442,4169459613797343305769),(1443,4612208471721847963684),(1444,1062977070777794597),(1446,4612208489316181753924),(1447,73753035317174660314341540),(1448,4612208495363965329461),(1450,6161744002556537618502),(1451,1148524020133838998),(1452,1040432131183288470),(1453,1031423832416878740),(1454,1031424932129833108),(1456,553978492321488944),(1457,553978492321488928),(1458,1031424932129874068),(1459,1040455772025577641),(1460,20605326119329653072614739004164243522),(1461,119860593524820),(1462,99515802632276),(1463,139654017433777),(1464,1293597046759004971236982133828322460260745252),(1465,4685936918815998386255),(1466,1040435979809603750),(1467,572022031244812375),(1469,4686004479955556556822),(1470,2576128490155799620174094440783916),(1471,1040457421293019305),(1472,15089819494550180372486),(1473,4612208489316181639228),(1474,140750441922748),(1475,1393962651979177473847603705964290427169423366),(1476,12752183462),(1477,87970997764241),(1478,252559716987521837668862312452),(1480,1468229559052197894),(1481,119860593524832),(1482,2576128491667288936085707345477676),(1483,53332622811168),(1485,262463237744553761983627837444),(1486,152464114477142015958780054190553332850734),(1487,1248986026960085592082140470194289306891567136),(1488,9076870067985376010409),(1489,1026913079789002789),(1490,17614096576439607659654618920056406020),(1492,68725987065921),(1493,19275834343267866352692088810019897350),(1494,262460819745340580137078677510),(1495,572017631654699070),(1496,262470492037476332790507159556),(1497,122105418783588137889505312),(1499,4280099517803394310164),(1501,77380661434355422500454590),(1502,17047535735),(1503,1071983716921057446),(1504,589330189420618157237992784041),(1505,38387896309805347112812623),(1507,119687567288493311217205314),(1509,13503521126143398363185),(1510,5172633493308538258687149508755618),(1514,31133566525269388095316006),(1515,4612208489316181753876),(1522,129204898422916)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720568,get4 s2720568 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720568 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20dc0ae84f91059 0x8427a838d17ca 0xab415487b6855b 0x7140b681e30f3e) (w 0x8427a800d0386 0x51c2e881d9018e 0x200c409814700ea 0x861fc8574801b)) (q (w 0xd420a3c13f0d35 0x6a20ecc35701fa 0x78e1d080450096 0xab61fe83f30ae9) (w 0xd6415bc2ed166d 0x16fc2958b948613 0xc5c31485750ae6 0x281a185c9f30622))) (q (q (w 0x17bc5bb85910aa2 0x193c35486910142 0xdd40f186c50d9a 0xed401043118092) (w 0xc4622089f30622 0x821afc0310355 0x196c36681e31722 0x17444cf84410092)) (q (w 0x3e41a84021884a 0xfdc223436b86ae 0xed64dd8b90871b 0x821e5c24506d5) (w 0xf4655f899f0192 0x2a921eac0cb0cb5 0x1b041e1838f089a 0xb0c15f835087af)))) (q (q (q (w 0x1a642c844498d4a 0x1152268c51b03a2 0x1366249844107f2 0x1102289c39d0c7d) (w 0x16d449f451d9722 0x124c5e58a908a3f 0x1a5c290c5d1166e 0x16d42348a9a8a47)) (q (w 0xfc423186d28acf 0x12a42208b97094e 0x12aa2d7c4250ba2 0x145c5d846318b7e) (w 0x18fe0bb88e714d2 0x21c441e89b70f79 0x171c3e383031412 0x1c8616186a48dc3))) (q (q (w 0x1eec3e985e513f1 0x8240c147299076 0x1b823afc1a70356 0xfdc2498447018e) (w 0x1e0e02581a68dc3 0x2dda38ac3330e29 0x724352479f8ba2 0x17b430447b782a2)) (q (w 0x6a40e381828f9f 0x1fae3af8a7f02a2 0x71c0f78321069d 0xc8653f81510392) (w 0x272a401c3030c99 0xf6c255481386ea 0x17c426e862c9043 0x2a741a581a7105b))))) (q (q (q (q (w 0xd4241bc68314fe 0x5442c881ef0c4e 0x6a40d5844909b6 0x195c30a8683106e) (w 0x135c52b444987ee 0x2cdc2f88a9106a6 0x185241bc239153a 0xc5409582a102ea)) (q (w 0x174422383f71642 0x2bc3204841884a 0xe9c53f81a6815f 0x195c30a868302ee) (w 0x1eec43b87bc908b 0x69c53f81a89093 0x222e10a831e90db 0xd5a44dc0291395))) (q (q (w 0x29dc54e83098612 0x22b626e857e914b 0x19c2462c4dd0ebd 0xddc22a8a7507f2) (w 0x24061cc8670919f 0xf0a490c6570d49 0x124424985e914f6 0x231249fc5b51257)) (q (w 0xddc1e18b690d22 0xfe44e64691834e 0x253e2da8926918b 0x1ea24aac3db1395) (w 0x2cdc32c857f089e 0x85446747a98cae 0xc72467c4551326 0x257e10a83c30d6e)))) (q (q (q (w 0x1741a881b1166d 0x2a74452811701fa 0x2afc1e186cf0cca 0x4fc0d240fd94ee) (w 0xc46122831092e7 0xc543d789b71039 0xfe41cc8baf061a 0xf8406387c701fa)) (q (w 0x10942e884410092 0xe824c8c38b133e 0x196c36380a114b6 0x17a41fc83c30da6) (w 0x1e824ddc04908aa 0xe645d783150622 0x26443c680fd07f2 0x12421c83e108d6))) (q (q (w 0xe2c4cf85d10882 0x3f62da84250876 0x15643a4819f12e1 0xd44188c2451486) (w 0x29ac0e682dd058e 0xe8425787c70b22 0x196c36386fd0142 0x17441e186d30d52)) (q (w 0x12421c83e1157e 0x16d4212843b0716 0x654060870e9323 0x27565a28822939b) (w 0x26441f883f90f8e 0x11ac2e88441133e 0x10942da843901fa 0x15244fa40fd9332)))))) (q (q (q (q (q (w 0x27324c8c4d30fce 0x29342f282b50fb2 0xc6457849cd84da 0x28f411e869b077a) (w 0x3241e886570c2a 0x264440e89cd0f5e 0xc0c43b88271046 0x31c55f88250b8e)) (q (w 0x10942e884410092 0x26643cb838b133e 0x10e41f0846101fa 0x3f62da84250876) (w 0x3c268863f0c29 0xf0428c85910142 0xe2c07e851b077e 0x10e421d83e1157e))) (q (q (w 0x174422080490b6a 0x164207ec99f084a 0x113c5bb83a109ae 0x45c02e43d1877a) (w 0x1af41cc88a50fd6 0x1b0c342866507a2 0x1aec36086bf0d0e 0x2afc4e5838f0142)) (q (w 0x1744220804907c2 0x134406489ca89a3 0x110402483e1157e 0x267c2da87c70ba2) (w 0x22b43e544d1884a 0xabc15a830d0bca 0x13b2452c16d04da 0x5dc3e5850b1556)))) (q (q (q (w 0x1f2445287a7053e 0x11041cb80c70f1a 0x22960b684250ba2 0x1a540c183d11201) (w 0x60e34986890d2e 0xc540958aed0afd 0x8e454e86cb0306 0x69c10488a514ee)) (q (w 0xc01480310356 0xf8455f85b509a2 0x10942e884410092 0x11ac35e4183933e) (w 0x28121e8c3e10732 0x45c2fa8321039a 0xef402e85910486 0xf441d087eb0daa))) (q (q (w 0x32435f80a1084a 0x1ab455f80491396 0x1a1435d86c30d0e 0xf841c786c10cca) (w 0xf464ed87ae8643 0x332190c3210f8d 0x1b2c36a44d1850a 0xef422783a10b22)) (q (w 0x1f1c1228822877b 0xc8401480310356 0x1744220899f0b6a 0x6920c1c183084a) (w 0xb7c3e7432182a2 0x272c01881a68ccb 0x60a343c89b02ee 0x16d421c843b1332))))) (q (q (q (q (w 0x21b20c1c0fd084a 0x1b042c8868509b6 0x1af41c780a1089e 0x1ab602483e11396) (w 0x6ac34882470839 0x1a9c36d88230d23 0xc40d384dd0f3e 0x1241f085b50d5a)) (q (w 0x17442208399133e 0x135c3cf46ad884a 0x1af4050844f0b22 0xe6435680291136) (w 0x110402483e10b6a 0x113e4cf84250ba2 0xc0c3d789cd1039 0x1e5c1a287290b8e))) (q (q (w 0x113e4cf80c7089e 0xef443383f9175d 0xc40d3829f053a 0x1a1c44d85d11396) (w 0x113c1f080490192 0x10942e884410b6a 0x273c41343bd933e 0x2d5c3c5444f9092)) (q (w 0xe3a227c44f0f4a 0x1ca634186ad8d7e 0x1e5c4128877104d 0x118455f83bd0fd7) (w 0x10e421d81831332 0x3f607e84250b6a 0x20fc0c1c24513e5 0x3f640f80fc877b)))) (q (q (q (w 0x19c23d4c65b0f51 0x1a5a0b9c39902e6 0x1c04188484992e6 0xc4611786cf10ce) (w 0x2d82452c9db0f71 0x1302456c6f10582 0xb2c1518585033e 0x2a741a5834d04ce)) (q (w 0xd441608590869b 0xa7c14e84b90d36 0xd340d481ab02de 0x3320d8c1b10a72) (w 0x261435e86730006 0xd3623183e1157e 0x286a1afc02906bd 0xaca480c3f107f2))) (q (q (w 0x11cc07e4973865a 0x3f621285b50872 0x264611f89bd1169 0x13124e6c19509dd) (w 0xfc446244c58176 0x27d60128a82918b 0x224a4fcc47f0fa5 0x281604e8abf0176)) (q (w 0x10942e884410092 0xb40d54a07933e 0xfe42624a0b804a 0x27455f83150afe) (w 0x267c21284410092 0x2a7250dc5d114ea 0x12404e8a0b09a2 0x14642c844d19126))))))) (q (q (q (q (q (q (w 0xe641c14a2d8a36 0x16442628697027e 0xa7c3788a2d034a 0xd3c18783130536) (w 0x11ac08180fb084a 0x195c328865b08fe 0xd3e024809d0176 0x40c07d881f1765)) (q (w 0x12404e80bb0cae 0x2afc4cf84250882 0x3f43e38a070ba2 0xfc41fc8570945f) (w 0x208c48084c49487 0x97c2d38a2d0c3a 0x16d42e38303051e 0x110423080b1157e))) (q (q (w 0x11fc41284250ba2 0x28bc04e84410092 0x3f421285d1133e 0x124449490184f2) (w 0x2afc52bc5d10882 0xc5454e836a94b7 0x1852535ca7514ee 0x29ac3e34a8382ee)) (q (w 0xbc04e865714b6 0x12455f8901086e 0x3f44cf84250882 0x296e2da85d104f2) (w 0x28dc17c82150d2d 0x25d64ba84551326 0x2afc4cf842514ad 0x29ae53787ae94af)))) (q (q (q (w 0x1c3a54bc2310d2d 0x1d34071815f00ca 0x9c414589630246 0x342e38303051e) (w 0x5dc279881c9537 0x96c0d2821f0432 0x2a6c11681f7049e 0x4ec2d185a904de)) (q (w 0x29ac4b1828b051e 0x3f405885c70606 0xe5c4cf80c704f2 0x296c21285d10882) (w 0x25d44124a5b801a 0x1454478884292eb 0x1243288a5b12ea 0x27421b8441005e))) (q (q (w 0x10942e885b5133e 0x240413c80fd157e 0x4f4173827c9203 0x6ac1a3858292eb) (w 0xa4018828304fa 0x13ee05f84fa94b7 0x296c3d44aab957e 0x16d421d897507c2)) (q (w 0x12455f84d08f53 0x1852268ca77013a 0x10dc1fc8a5b805e 0xc540958a1b0afe) (w 0x1e743c6809d09a2 0x240455f85b501fa 0x10942e884410092 0x7ac13e44d1933e))))) (q (q (q (q (w 0x17bc1e14a1b827a 0x17be2bf862f07f2 0x133255bcabf1125 0x17141c284b30a16) (w 0x15245bb86bc958b 0x2b143e54aed8732 0x17443e487d115da 0xa0c09d8143164a)) (q (w 0x110455f8a5704ca 0x10ec1f085d114ea 0x2b1621285b50872 0x21fc578c1431395) (w 0x174422080490192 0x10e421d83e1133e 0x2b1457ac4250b6a 0x100c3af4ac5957e))) (q (q (w 0x82434b87d10d16 0x69c2c4826303d6 0x21fc141827d0356 0xc0a080290f52) (w 0x16d421c843b158a 0x10942208049157e 0x1ea62e88a75133e 0x13443d480bd09a1)) (q (w 0x1ea6480879689a3 0x240643f814115e9 0x6ac562c09314a5 0x2bce18c8af295eb) (w 0xe2c141826514ad 0x16d4212843b0286 0x1c5c29f84ce962b 0x208c576881d0966)))) (q (q (q (w 0x2afc09d81410656 0x1744220899f018e 0x10e421d83e1070a 0x17143d784250b6a) (w 0x3440f8b151036 0x69c4de858295db 0x2bb414182651136 0x31c55f87af162a)) (q (w 0x267c2e884410092 0x16d421c843b07c2 0x2f455f8901084a 0x233a268c4d10f52) (w 0x210a2c1c46905c6 0x5ca44dc51708aa 0x1a5c345875f08d6 0x98c467c2091436))) (q (q (w 0xa414181a70356 0x174422080490282 0x10e421d83e1133e 0x20924dec4250b6a) (w 0xa0c140813d0b06 0xf844de8a5704ca 0x2afc2da84390876 0x174444d84250882)) (q (w 0x11040248abf09f6 0x13ee2e8899f084a 0x24022c1c07f00b1 0x13443d484fb017a) (w 0x1d1420f44d1957e 0xfc41ed89cb1722 0x1b7c21b84a30232 0x196c23989290d9a)))))) (q (q (q (q (q (w 0x16d42208049157e 0x267c04e84250ba2 0x1c045e5441f940e 0x17c434e86cf047a) (w 0x15fc31785ef07f2 0x28f414f817708de 0x282c0d3843713fe 0x107c012802f005a)) (q (w 0x267c55f80fd140e 0x16d453a84250882 0x18ba012c4d10ba2 0x9215ec5f1057a) (w 0x96268842511ea 0x2bc220fc5e312e5 0x13461f08abf0282 0x11ac0d281730041))) (q (q (w 0x181429c86970466 0x1bec4e5876b050e 0x10ec1f0865b0ca2 0x174422080490872) (w 0x163413e899f084a 0x862da828304c6 0xa40d388cf0355 0x134414182630042)) (q (w 0x10e421d83e1157e 0x174422080490b6a 0x1b52010c99f084a 0x1b542c841738d9e) (w 0x1afc1cc85f509a3 0xb841c786bd0d76 0xa040a1896908d6 0x8400182650506)))) (q (q (q (w 0x10e421d83e1157e 0x10942e884410b6a 0x13ee1de87cc8043 0x28b42f1825f12e6) (w 0x31c01087b5108e 0x17442da80fd133e 0x1a5a010c025084a 0x1b4a29cc23d0466)) (q (w 0x2a5a2fac47b08d2 0x294c0d3423b8476 0x194434b823b0412 0xb8c0d64605957e) (w 0x17b4172860e835b 0xb2e2c282ca8e8b 0x283a3d4cac50351 0x27455b489b8472))) (q (q (w 0x24062208049119f 0x1ea2010ca070041 0x17cc2c847a9957e 0x6940b786968be7) (w 0x10ec1f089ca92e7 0x50443f49bd8872 0x247c4de4a1b817e 0x247e50d84250b6a)) (q (w 0x2bd2109c21300f9 0xf8c3084a3d957e 0x19442fa8a61086e 0x2afc05e891e8beb) (w 0x41248fc0cb0192 0x21140738a53022e 0x10dc4e583b70772 0x10942e885b5069e))))) (q (q (q (q (w 0x32c06486510cea 0x45407140e7957e 0x10dc4e583db0f52 0x1f4262817700b6) (w 0x31c2da8615108a 0x2c421285d10882 0x32c06486510cd2 0x17ca33acabf133e)) (q (w 0x17ce2a6869704ce 0x11843f5c7eb0f8d 0x294c0d584bd086e 0x295e55f84250b6a) (w 0x2a5e08080fb0125 0x247c07e80b11285 0x250e02d8021133e 0x1c0c30a855911cd))) (q (q (w 0xb1c2c84ab78cb6 0x67c25c82c78546 0x2a6c412419f84ce 0x183a54dc7c70f2e) (w 0x6942f584bd01e6 0x110430a81770c7e 0x1d1434b4ac58ba2 0x6a409f84bd02de)) (q (w 0x16c4594aed8356 0x2b141df87d115da 0x32432880b1018e 0x1fb455f899f0196) (w 0x16d4212847f086e 0x18545328ab6958b 0x2bc608f810495db 0x1a5c1f281ef01cd)))) (q (q (q (w 0xc3c4e581a5145a 0x10dc14f829b0626 0x17442da834f06d6 0x32c0648651084a) (w 0x71c19040e7957e 0xf9430a867502ee 0x11044e583b70776 0x195c34184250ba2)) (q (w 0x267c0658abf0192 0x19d653c879c838f 0x5442c881c90dd9 0x1ea451e86d5053a) (w 0x13141f883fb0732 0x40423580fb0cea 0x39c0e3843708c2 0x10942e884410b6a))) (q (q (w 0x32432b86830cb6 0x39e4cf80cb157e 0x211421b83b71395 0xd141218a53145e) (w 0x32c0648abf0b6a 0x110448f80fd01ce 0x844cf84250ba2 0xb1408241c7804a)) (q (w 0x8ec13389ef0546 0x21140bb8a530116 0x272c1db83e50c2a 0x22e55f8651086a) (w 0x39c11681c71535 0x247c07e80b1018e 0x39e0108025133e 0x10942b385eb01e5)))))))) (q (q (q (q (q (q (q (w 0xbe419040f388fe 0xedc0f185f502ee 0x10dc51889cb0116 0x3f42da80e708fe) (w 0x10942e88441123e 0x195c341865b0d9a 0x267c0658abf0192 0x3c422b408b8042)) (q (w 0x85c15187a90b12 0x1b7c55b841b042a 0x185447381770cb6 0x250c08a85f3157e) (w 0x18fc0d28517027e 0x5dc47384af074e 0x32406586510c2a 0x3f421a85b5157e))) (q (q (w 0x10942e88441123e 0xe1c0128021133e 0xc3c42440e78116 0x3c61b5829f0626) (w 0x4ec14583031095 0x22cc3d0805b0356 0xfe42ba80f10fa2 0x31c07383bf07e2)) (q (w 0x3f404586510162 0x10942e88441123e 0x844cf80c90196 0xb2c25f40e7957e) (w 0xa7409f8a570d2e 0x1ea451e816f053e 0x13141f883fb152e 0x40407a80fb069e)))) (q (q (q (w 0x39c21b8a8f0206 0x247c07e808b0ca2 0x10942e88441004a 0x844cf80c90196) (w 0x1d22073c5b5157e 0x145c2b48697033e 0x2bb44738a65047a 0x6c207ac6510c2a)) (q (w 0xc3c16e835301de 0x90c1228a9d14a6 0x2afc32d86fb0cae 0xe1c07a83bf1536) (w 0x3f404580b1018e 0x17442208025123e 0x267c06480cb084a 0x8b42da8abf0042))) (q (q (w 0x2ecc54d40ef81ce 0x10dc547810301f6 0x31c073822d01de 0x3f404586570162) (w 0x3240658425123e 0x16d455f8021133e 0x3c42ba8ac481cf 0xf0c1fc83f10ca2)) (q (w 0x196c2da847f1462 0x267c0648abf0196 0x1744220875101e6 0x162430340ef884a) (w 0x12f4079c2a301e3 0x1a7c302816f0416 0x297c29c823b153a 0x10dc5188a3701de))))) (q (q (q (q (w 0x195c04580e708fe 0x32455f85b50ca2 0x174448f80fd0196 0x2ec010899f084a) (w 0x844cf891f01fa 0x82045c9410043 0xbc46740e788e6 0x46452940ef8092)) (q (w 0xedc1ed8845094a 0x1240778abf1396 0x27421b8441005e 0x10942e885b5133e) (w 0x39c04580fd0042 0x4064b6828a81df 0x2e4452980f5074d 0x129c251811907e2))) (q (q (w 0xe2c32d86cd140e 0x2afc2da80e7086e 0x2740778021004a 0x1104024808b01fa) (w 0x864cf84250ba2 0x208a012c2631539 0x1eba045c42511ea 0x1143c140e793d2)) (q (w 0x11c02181a681df 0xd42077c0ef088e 0x2cdc1748b25004a 0x1b9424e84950d9e) (w 0xf843b486a90aee 0x10e421d845112ea 0x91415681830b6a 0xf6c1f18576804b)))) (q (q (q (w 0x39c41340f58d7a 0x109405e802481cf 0x960458021157e 0x3f62f1832d1431) (w 0x39e412848501cd 0x67e3e38643104d 0x6a2073c0e7104a 0x23d407341b180b6)) (q (w 0x39e0128021084a 0x9f20e3c48d0f8d 0x27b210bc13d05e6 0x179438b82b30a7e) (w 0x144111819913a6 0xcac06b82af0222 0x206c3a781230b8a 0x10e423081c70f5e))) (q (q (w 0x9424284250b6a 0x340738021091a 0x39c2468825017a 0x99432d40258042) (w 0x1dac141838b0e7a 0x39e0a184390876 0xe2c13283f70751 0x109421d828301ce)) (q (w 0x3bc05e8143157e 0x17442da80250286 0x28a012c021084a 0x3dc4de80a38192) (w 0x98414088731436 0x39e21285b50872 0x66621f8a83054d 0x9455f80bd01cd)))))) (q (q (q (q (q (w 0x39c0a1873481cf 0xcb431d4025804a 0x9ec30840e78bc6 0x10944b48024838f) (w 0x88e0bb84e4804b 0x33424a882d088d 0x1aa4372866b0ba2 0x2afc367868f0ebe)) (q (w 0x2da412542c5834e 0x111c1a9808f09ba 0xd3424e849f000e 0x7240e682bf058a) (w 0x1c840d381ab0ebe 0xc4014802b0d4a 0x1a8c35d838f0006 0x174436786a70d1e))) (q (q (w 0x10ec1f08451157e 0x1e21285b50872 0xc4014868d0ebd 0x28406688930cde) (w 0xfdc1fe844709be 0x163455f85d1000e 0x1e2da84250876 0x3bc35686830f6d)) (q (w 0xf8400380090002 0x17442da84390876 0x29cc3cb4007884a 0xae41287af0f8e) (w 0x82047c0d90e1d 0x207a003c025000e 0x10942da843908e6 0xf8452e4007800e)))) (q (q (q (w 0xfcc1fe89d4858b 0xb1655f82c50597 0xc2215bc2b706ad 0x2a42121c243022e) (w 0x8e454e84dd166e 0x1d7c0d581a7088e 0xc0188029019a 0x152426843098d1e)) (q (w 0xc2435e43218c46 0x124c36786a90cd6 0x1c5168abf058a 0xf8401084510ba2) (w 0x10942da84390876 0x11c394886c858b 0x41fb84470086 0xd3e00086bd0613))) (q (q (w 0x2afc51683e10d79 0x10ec22884390ba2 0x200a1d4c4250b6a 0x1f443d087b90246) (w 0x6ac223822d0d22 0xc0188029019a 0x1aa436e866b0752 0x2afc51683e1069e)) (q (w 0x10ec22884390ba2 0x2ba21d4c4250b6a 0xea4412405180a2 0x10e41f0834f058a) (w 0x1c516843b08a2 0x2afc01080250b6a 0x113a1d4c5d1084a 0x1b843e384e502da))))) (q (q (q (q (w 0x111c3cb8a4f018e 0xea41fb83fd0926 0x11841f0834f058a 0x28b421c843b08a2) (w 0x2afc21285d10b6a 0x147c00380250042 0x40c07d8358800f 0x1e5c1e88826858b)) (q (w 0x1e342fb80e68753 0x3d2073c7a50f16 0x10da07aca0b157e 0xb1612280f5058a) (w 0x10942da879d0f42 0xf461d484930922 0xbc1fdcabf0d79 0x2d7409d80ee8837))) (q (q (w 0x28b4415809f1242 0x7460588abf03a2 0xe8422488370355 0x1b14121844700ba) (w 0x193c32b88930cbe 0x2d409d80ef0c96 0x124c0588abf0522 0x174421281d104da)) (q (w 0x1ee401785c70b6a 0x113e05a84c48893 0x1094148813b01de 0x174413685c70162) (w 0x16d42128437157e 0x124c22487b9107e 0xb121e8c3d10752 0x10942da83d10306)))) (q (q (q (w 0xb161d484930922 0xf463cb8a6b0f8d 0x8441282c50162 0x10da162c007004a) (w 0x2d14122849d01ea 0x19043c685470f42 0x17dc2f1833f1432 0x10943d2879d0f16)) (q (w 0x121c246848b090a 0x11261ed816881eb 0x10940e884578836 0xbc21a84870916) (w 0x12943da8456894b 0x115e243848b086a 0x115c252c473086d 0x16d42e880f5084a))) (q (q (w 0x12fe4ed87d488af 0x190c1b644d194de 0x1ef450483030246 0x3d422b84d10f4e) (w 0x3d624680b10b6a 0x1e943c6864301cd 0x123407a8a4e81cf 0x940108007058a)) (q (w 0xb2c1de8a5c800f 0xb1606489fa81eb 0x8e412285211539 0x196c01880290356) (w 0xd3c36783c30e02 0xb1452084930ba2 0x174407a83150256 0x209c43b87c681eb))))))) (q (q (q (q (q (q (w 0x9a43ad82c488af 0xe8414e844689a3 0x196c0188029034e 0x109436a84d10b22) (w 0xa40d344e58926 0x69e534865b0062 0xa40d5823d1045 0x17c432d8b950062)) (q (w 0x5dc36a84e509a2 0xf0c36281a702de 0x10941a786cf0d52 0x115c40f8493157e) (w 0x11442e8879701ea 0x10e421d83e108c2 0x209455f84250b6a 0x115e022886c81eb))) (q (q (w 0x115c22344e582ea 0x19f432780cb02ea 0x59e29f816688af 0xe82290c2450aed) (w 0x69c361853f82ee 0xe3c34286bb09ca 0xf5e1dc83c107ae 0xbc55f85d10b6a)) (q (w 0x27406589ca8be7 0x17441dc85f3088e 0x940108abf084a 0x14fc22345f3805e) (w 0x1b2400480c914d2 0x125437286e708ae 0x2afc21285d10be6 0x14fe01780250042)))) (q (q (q (w 0xc24223809d1395 0x14fc2f9c3b707ee 0x2afc21285d1005e 0x84012800701ea) (w 0x60c23e8a5c8a7f 0x60e1fb8823089a 0x125437280bb08ad 0x60c223809d089a)) (q (w 0x174455f85b5086e 0x14fc16580f5084a 0x60e0108025000e 0x174418a82c51081) (w 0x148c28d862c8a7f 0xdac11782391796 0x32c1e586510cae 0xbc22b86fd0a7e))) (q (q (w 0xb142498abf084a 0x4ae09585d1062a 0x10dc11cc1030685 0x10942da83150256) (w 0xf5c24a434381ea 0x148e22b86e50797 0x1b0424a83b9071d 0x32c22b865b0dca)) (q (w 0x60a2fac447013a 0x8401280070686 0x2afc21285228307 0x10942fa802f016a) (w 0x10942f9802f157e 0xc9a1a1c02f157e 0x340f24327801a 0x148e006886e83cb))))) (q (q (q (q (w 0x1c5a2f9c00d0eb1 0x3446845f5801a 0x19be006891a8c47 0x158a341c00d0e85) (w 0x3419b4563801a 0x1a1600689d2866f 0x2772346c00d11a5 0x344e44691801a)) (q (w 0x1aa600687f48d47 0x278200ac00d0029 0x3412746ad801a 0x6e006801a849f) (w 0x8aa00fc00d003d 0x34198422b801a 0x1b0e00689668663 0x1d3236ec00d112d))) (q (q (w 0x345e646df801a 0x1c060068bc08dc3 0x23b238bc00d121d 0x7a434f400d801a) (w 0x99c33f8a550476 0x21cc07784e503c6 0x109422b86c514b6 0x1b2c1d0469f805e)) (q (w 0x2426886d50e6b 0x2afc212881f0d3e 0x14e239ec43f0926 0x13940f182670cfe) (w 0x296c272c6c510e6 0x1d0e017842508ae 0x14e436785310ae5 0xc6436a86d10d2e)))) (q (q (q (w 0xb14268816f0c52 0x1cf440f874314d2 0x124c2488abf084a 0x16d42e880f50686) (w 0x1f1c43b879689a3 0xd0c21b8461104e 0x8401280f50306 0x67430080070ba2)) (q (w 0x13121a1c5b5084a 0x111c04e80cb103e 0x9407a8abf0ba2 0x10dc01083430926) (w 0x10940ce8601000e 0x17c451945318b6a 0x1b14365869b06f6 0x282c1d08a55047a))) (q (q (w 0x139430a423d8002 0x1744411823d08ae 0x10941a18493157e 0x207c298843f0b6a) (w 0x94300800701ea 0x3d405a819d0042 0x843008007004a 0x99c29c423d833a)) (q (w 0xc862b885770642 0x294c0d18a4b0475 0x2bc20d1cabf0ca2 0xb24302823b03d6) (w 0x21b414e85910be2 0x19dc3288a7f0346 0x2afc325867b001e 0x28f407c81f489cb)))))) (q (q (q (q (q (w 0x5bc0d0807d0d36 0x16442f886270546 0x1f420d0cabf0cae 0xa740d2813b14ce) (w 0x47a0fac5c704be 0x7bc03e81050122 0x6ac0d4861b02de 0x16440d085f10592)) (q (w 0xf9419084e503ea 0x207c1e183db07c6 0x196c21a80b10b6a 0x3c33b86570ca2) (w 0x24655f802f013a 0xf0c1ed83e30641 0x24408fc79d0f42 0x195c33386790706))) (q (q (w 0x32c22b865b0ca2 0xbc2688447013a 0x17442da8425047a 0x9400380f5157e) (w 0x124c24886010306 0x2460ce80210686 0x66415186290445 0x1f44181829304be)) (q (w 0x68c19081a50276 0x207c1e183db07c6 0x60c2da84250b8e 0xd0c24984910162) (w 0x21b432b8651034e 0x2afc4c0864b0cf6 0x2440bb85d114d2 0x8401280f5005e)))) (q (q (q (w 0x47c0ce8601000e 0xbc0d386510cae 0x3d455f85b5084a 0xd0c2498491004a) (w 0x5dc4c08a690042 0x67430080070122 0x207c227411f8ba2 0x5dc4c0811f086e)) (q (w 0x3d41a184930122 0x842e885b5084a 0x18040038abf004a 0x99c1634091833a) (w 0x8ec0fa8590823f 0x21b4529811f0dda 0x19ec328865b0c02 0x6aa0cccabf0c96))) (q (q (w 0x41408c8a530496 0xb240e482c102a2 0x5bc14e85910dda 0x19dc32d86010332) (w 0x2afc325867b001e 0x15dc106855a801f 0xf8c1f2800f0ae2 0xe0c1e1844707b6)) (q (w 0x122c2da865b14b6 0x840488487091a 0x1bf435084350162 0x1804003802f08ae) (w 0x10940ce8abf004a 0x1d0c34f400f8ba2 0x109400780cb088e 0x1c55f80250ba2))))) (q (q (q (q (w 0x84048848b0c02 0x48c341400f833a 0x20ac42387cd020b 0x244246800f0eba) (w 0x1e6a007c19d0042 0x6663c687a50e2a 0x1adc0d0ca710b21 0xe8436286cd06f6)) (q (w 0x29a4162844702de 0x3c00480c9013e 0x17442da84250332 0x18040038485004a) (w 0x84048848d0916 0x854151400f833a 0x88c27185590b1a 0x2a1452941a382ee))) (q (q (w 0x121c24583c307b6 0x69c21a80210122 0x2604325867b10da 0x9455f85d114d2) (w 0x1804003802f02ee 0xeec34341c9833a 0x5dc53489810392 0x1c55f85d1001e)) (q (w 0x1094252819d0c02 0x109449380910b6a 0xf0a007c0910b6a 0x2afc32d811b1042) (w 0xd2c0f141c9805e 0x111c15083db0956 0x7240658175069e 0x174421284570d8a)))) (q (q (q (w 0x18040038abf004a 0x67401084870916 0xbc21a8091001e 0xdec377859083eb) (w 0x8ec36283a08477 0x27c1628447061e 0x10940fa80090192 0x180400385d10b6a)) (q (w 0x244243848d0916 0x7d6007819d0042 0x1bc41ab82990b21 0x129211dcb1f153a) (w 0xef42da842503ea 0x69a0fac091001e 0xd3c36a8bb30476 0x127c23789850d9e))) (q (q (w 0xef40fa84390876 0x942e885b5084a 0x122c3008007157e 0x6740108487091a) (w 0x12aa0fac091001e 0x11cc08d843712aa 0x1a1a11dcabf13ea 0x8ec21c843b08de)) (q (w 0x7d40bb8a691302 0x18040038091001e 0x2afc2e885b5084a 0x142c311400f833a) (w 0x12cc2e4838507b2 0x27c0d082c48123 0xbc0d3865b02de 0x1b441a781a18d6e))))))))) (q (q (q (q (q (q (q (q (w 0x123424583c3178e 0x24441d41a7890e 0x12aa048c7a31062 0x2440fac61101f2) (w 0x942da83db07c6 0x24621a819d001e 0x69a11dca311085 0x842e884250122)) (q (w 0x8ec0ce8abf004a 0x2462da800f086a 0x69e1ed83e303e9 0x8ec04880070836) (w 0x121c245800f0b6a 0x24621a819d0042 0x2d320a8c1f102a1 0x24425241f58b6a))) (q (q (w 0x23a048c5b5084a 0xafc34c423d81a6 0x19ec34084b10b22 0x114c42f856702a2) (w 0x1c2da8a310836 0x3bc004802f086a 0x67401080250612 0x1642125c5d1084a)) (q (w 0xe3c04f86bb0962 0x109420d845314c2 0x2afc01085d10b6a 0x92c017819d000e) (w 0x1e740e887b48533 0xa64467838c83a3 0xbc0e880210496 0x16d42e8819d004a)))) (q (q (q (w 0x10c436424b884a 0x78c22380470533 0x111a15fc0ef14fe 0xafc46782c18742) (w 0x1b94373867d0d92 0xee41f188f1092a 0x16d4212824b076e 0x1c01280210ba2)) (q (w 0x2440178435033a 0x16d421280070fe6 0xf5c223424b833a 0x16d421280cb069e) (w 0x2afc01280210ba2 0xb1e55f89cb033a 0x2d416383091395 0x2afc01285d1084a))) (q (q (w 0xbc125819d0042 0x209421a85b51462 0x682163c091001e 0x19f41bd86c9057e) (w 0x125437286e70dd6 0x34437f41a1805e 0x6844788824857f 0xb1c1db83b907c6)) (q (w 0x842e885b5084a 0x3c0ce8abf004a 0x68621a824b0122 0x183c12f85c911bd) (w 0x146c3ce8a2d1056 0x684582424b8a2a 0x2440078825084a 0x6862f68a328123))))) (q (q (q (q (w 0x1af2163c0f90c21 0x121c2458abf034e 0xbc238819d0042 0x69e2da842503ea) (w 0xda409d822d0349 0x92c0d342c98516 0x17442da842508e2 0x69e0ce80b1004a)) (q (w 0x212c08c82470125 0xf6c1f2807d14a6 0x10dc1e1820710da 0x196c4b686670cf6) (w 0xb2422b864b098a 0xccc534898113ea 0x1f4c42781770246 0x69c00388430f46))) (q (q (w 0x1094245848d090e 0x9401085d10b6a 0x2c4007819d157e 0x12fc3d3407d8122) (w 0xb2416c85668127 0x272a164c1231412 0x8452e82c902f2 0x2d4058819d157e)) (q (w 0x109423f84370176 0xa6422342c98b6a 0x19f4327839d02f2 0x12541dc82c88533) (w 0x2ec14c86e50042 0x6740128abf016a 0x111a14cc4250ba2 0xedc1fb8309119e)))) (q (q (q (w 0x24414c80928593 0x11fc21b82c900fa 0x8401280bb0b6a 0xa6621285d1033a) (w 0xb2631e82290221 0x67401282990f2d 0x29ec20d429980fa 0xa6424884930bd2)) (q (w 0x16d4212847f086e 0xc7a14cc19d0042 0x68c51b82a30a9a 0x88c27183fd0b1a) (w 0xfdc1e541a382ee 0x1b94357807d0346 0x196c49f84570dfa 0x27d423f84370042))) (q (q (w 0x26040ce8025157e 0xa64048817714d2 0x2462da84250ba2 0x1094048847f0495) (w 0x67401285d10b6a 0x3c03e88250162 0x2212048c99900fb 0x8b41b441a388e2)) (q (w 0x1c49380f48447 0x842da84250122 0x1e03e819d004a 0xabc15980510221) (w 0x14613680d70656 0x18441f1834f1395 0xbc40e884370ace 0x109405a80bb08fe)))))) (q (q (q (q (q (w 0x9401085d10b6a 0x1f6003819d157e 0x5441b5829f0349 0x195c223867b153a) (w 0x125443983f70c96 0x182c30886e50b12 0x28dc17884570ace 0x109405a80bb08fe)) (q (w 0x9401085d10b6a 0x69c003819d157e 0x11fc518409180fa 0x2462da809101eb) (w 0x24403e812b0fe5 0x9401085b5084a 0x1a6a03ec007033a 0x1f44cc40918626))) (q (q (w 0x2d41a781c880fb 0x12ac21c843707b6 0x16d4212811b08e6 0x210c55f80250ba2) (w 0x60c01084870916 0x3c003819d00fa 0x8cc1188a46800f 0x1f64ca870a801f)) (q (w 0x78c0d48043088d 0x5c407c84ab001e 0x4fc25e86710c22 0x1b1c32881b301de) (w 0x2afc2458487178e 0x1842007c5d1146e 0x10e29389e312f6 0x84012800f0751)))) (q (q (q (w 0x1fb405d80b5033a 0x16d42128437000e 0x23c413589fc801f 0x28dc00785e91256) (w 0x17442da8425086e 0x67455f80250042 0x3e44280b5000e 0x3a095c60313f9)) (q (w 0x3e2da80f508fe 0x6840b8c60512e5 0x2afc32884b70a6a 0x2afc32881708307) (w 0x161417c860e82e3 0x60c3a284c102e2 0x1b4a0c1c5d101de 0x843f684bd10be))) (q (q (w 0x2ec0c18abf0ca2 0x11fc21b899d016a 0x1c21285b5033a 0x11fc30841a7801e) (w 0x82c07941d18b6a 0x74407c80ff0f52 0x5bc0d383f307fe 0x8455f86510d2e)) (q (w 0x174425c81a1027e 0x2d405d8183097a 0x109421b819d133a 0x16d4003800f08fe) (w 0x3cc078887281e7 0x2d405d8183097a 0x109423f899d086e 0x3d4003800f0b6a))))) (q (q (q (q (w 0x2d421c400f8b6a 0xa2a079c5b5084a 0x3bc049813b0606 0x2f1c527865101ce) (w 0x24e2428abf091a 0x174404983d1149d 0x3bc09d802a81cf 0x124424986d30ca2)) (q (w 0xe1c079809301ce 0x9401085d10716 0x3c003819d157e 0x10942da84390162) (w 0x24e2da8425086e 0x24064863f0581 0x78c105869a81cf 0x111c13382a1027e))) (q (q (w 0x21cc0ba80ef0366 0x1b1c07386510196 0x122c2438bc70d9e 0x6643d140f38ba2) (w 0x47c4458bd48307 0x174425788e702ee 0x171c4b186ac823f 0x48c412819f0606)) (q (w 0x109408f87c70306 0x12d4242819d0b6a 0x47a0c1c6b1023f 0x78c10586930d5e) (w 0x99c150813f07ee 0x5d407781b3088e 0x1b1c32880cb10e6 0x3cc05a85d10306)))) (q (q (q (w 0x10dc1c38abf0716 0x1c21285b50872 0x84012800f0126 0xc6c5ca411f833a) (w 0x3bc13382a1027e 0x1944065887302ea 0x47c24884930da6 0x10dc1c58387016a)) (q (w 0x16d421280930872 0x67455f80210ba2 0xe45064093800e 0x29ac3d7802b1006) (w 0x1f1c3cb8123104a 0x6740128473096a 0xe6049800f000e 0x1faa08fc4730125))) (q (q (w 0x47c230800f004a 0x209209fc19d0126 0x60e08f8175801e 0x3bc12f813b0519) (w 0x39c328419990e6 0x664227843b0716 0x109423e86d30d8e 0x113455f85d10b6a)) (q (w 0x124c00380390126 0xc0c0ce8021027e 0x943cb81830b8e 0x47c3e3819d023e) (w 0x12bc45685908073 0x111c04f831110ce 0x1b3c2e888cf0392 0xb745b14093957e))))))) (q (q (q (q (q (q (w 0x1c8453e40e78de2 0x46c07385910d2a 0x24c00480ef0972 0xe2c1c38bc70d9e) (w 0x16d42128439086e 0x1c55f80250ba2 0x121c246848b001e 0x11cc01c819d0042)) (q (w 0xe2c1c380f28127 0x842da8425086e 0x24c0ce8007157e 0x26d4346409388e6) (w 0x17dc0ff828f0dc2 0x1d3c413826d0bc6 0xea2073c5c70f5e 0x3ce0ce8093004a))) (q (q (w 0x90c07181210e4d 0x1ebc13680d7006a 0x1ee201ac5c7033a 0x107407784bd0a42) (w 0x174405a82430ca2 0x1b6c36786d30716 0x10dc1c384930d4e 0x10e40798abf0922)) (q (w 0x1c21280390b6a 0x47e0ce80210126 0x4ec07780b50ca1 0x171c08f826d0522) (w 0x124c369838b0ba2 0x2afc2488437070e 0x10e405880f3104a 0x24c00384250b6a)))) (q (q (q (w 0x1e5c0ce8021001e 0x47e049819d004a 0x76209fc09302e9 0x18620bac2450616) (w 0xcec22f868d0c8e 0x48403f81110216 0x30406187270e1e 0x11f436780350486)) (q (w 0xd143d7874f01ae 0xd62e3862108c2 0x1c55f81750041 0x2afc01a410b833a) (w 0x24c00384b5090a 0x84249811f089a 0x4fc01c80f3033a 0xd408587a0806b))) (q (q (w 0xe4012811f01e6 0xb2c52e4035833a 0x69432b814681e7 0x5c2085c1770366) (w 0x15cc25e852b01de 0x20742f086410a8e 0xc34189830f0216 0x2afc2e8824506d6)) (q (w 0x209c2fb80b51046 0xd40498021090a 0x10dc1c58439027e 0x16d4212819d0072) (w 0x11f407940ef800e 0x840778abf089a 0x24e049819d0072 0xe2c1c38ba50a7d))))) (q (q (q (q (w 0x124c2488007157e 0x24c18a82c50042 0x174401a819d0072 0x10dc11c843a81df) (w 0xd4049831501de 0xd62da84250072 0x1d7432181230d59 0x1c25a884709f6)) (q (w 0x210c0ce80250f3a 0x207a003c00f006a 0xd4003800f891a 0x532003c19d0042) (w 0x149c513861103de 0x9619f8b748043 0x2ec05a839d0ca1 0x1fb421c86d3088e))) (q (q (w 0xd62e885b5084a 0x229201cc67f0041 0xe1c5e3867f0042 0x109452781f50716) (w 0x1c13c8abf0b6a 0x2f1c01c87848127 0x1e1c0fa838b070e 0x2afc00385b5084a)) (q (w 0x17b434e403984f2 0x184430582070a6a 0x56414582d90cde 0x4a406880d50e0e) (w 0xe1c1e187630246 0x2afc2da842503ea 0x260441d40ef9096 0x2d40b681890ca2)))) (q (q (q (w 0x564080824d0376 0x4a406880d50dfe 0x19fc010812300ea 0x10dc1c58387178e) (w 0x16d421280b101de 0x122c13c8abf0ba2 0x1c01c8093090e 0x10c4124039910a)) (q (w 0x16d401c8aeb1046 0x24e05e876c8073 0x98443940ef800e 0x42e05e87a081e7) (w 0x149c51381c70041 0x35c07987ba8043 0x2e04091807501c6 0xf0c33f80210f46))) (q (q (w 0x10dc1c58387178e 0x16d421280ef0216 0x122c01c8abf000e 0x3be44280b1090e) (w 0x217c52e83f3143d 0x10dc1c388250a4e 0x10940858abf0b6a 0xe644280ef0072)) (q (w 0x1f42077c0bd0f19 0xe1c5e3867f0042 0x10940fa81a30716 0x1f4c0038abf0b6a) (w 0x2e0201cc0390f8e 0x84426411f81e6 0xe2c1c38bc70cfe 0x16d421281f50346)))))) (q (q (q (q (q (w 0x213c4138007157e 0x1c3bd40218072 0xdcc18083268073 0xc9c1b6413f86e2) (w 0x4fc12682510cde 0xdd44f286bc827f 0xbc39d82c6828f 0x2b8a0b8c147029b)) (q (w 0x94419341758b92 0x1e120c1c36d06e6 0xe4245848702e2 0x1c21c8437005e) (w 0x1c3c384250b6a 0x1a438341718042 0x89409481bb01aa 0xc9c31d864106ce))) (q (q (w 0xc0433785a30b4e 0x172458d86dd0522 0x1d8c278876102b6 0x1d4a0ccc485105e) (w 0x68609b813316b6 0x16d421b814d1061 0x149405741a3884a 0x133c1ae85a30b4e)) (q (w 0x172458d89a90522 0x128409f81a302b6 0xe140178147022a 0x10942458487086e) (w 0x2c40d084850b6a 0x10dc1c28790815f 0x172458d89a905b2 0x2bc40d882502b6)))) (q (q (q (w 0x66405885b5084a 0x2f43cb40af8162 0x5c4057810a827f 0x5343d1410b8042) (w 0x10dc0178147017a 0x16d4212848b090e 0x42c0108171015e 0x5c401080af027e)) (q (w 0x42e05e87a4815f 0x2c6c4d482d90f21 0x42c0a6c15b0b92 0x213c4198437070a) (w 0x16d421280b1015e 0x1f2057c1710042 0x4dc0098019026a 0x2bc442407d803a))) (q (q (w 0x3619f800c815f 0x169c31d417181ae 0x178c06b833f10fa 0xe140a680ee8333) (w 0x2cb430f81108343 0x2c06b833f10fa 0x68421b400b8bc6 0x1f4c3e480b1084a)) (q (w 0x2bc2da80070ee2 0x1b72010c8850042 0xa2c14785f304de 0x2be2e3830312c6) (w 0x220c0c182fd0db9 0x190c39b81230307 0x68e36e83708343 0x24a0c1c6430305))))) (q (q (q (q (w 0x48c21c80b1052a 0x1c2da84250e66 0x2bac05740938c86 0x69c4a881a0834f) (w 0x1c12049c0210126 0xa2c13880d502b2 0xc0c575828f0252 0x48c00387890b8e)) (q (w 0x1b7c0ab81c48343 0x22140d0810a834f 0xdb419186dc8217 0x24c08541b386e6) (w 0x2b7c3e840938042 0x42e08a81210e3e 0x88410f8a510375 0xa4434685a30682))) (q (q (w 0x1bd403481590516 0x4a406380d101aa 0x17dc39f85c70216 0x109405880ef0faa) (w 0x3be44280070ee2 0x82085c34103c9 0x24c3e3809301de 0x24e2c988948043)) (q (w 0x2952077c425023d 0xb141ab86510196 0x1a6a08fc5d10626 0x47c0e3ca351602) (w 0x7663c3876f03a3 0x78e01083450c91 0x103433f84bd029d 0xf8c2c48bc704fe)))) (q (q (q (w 0x1db417586110c16 0x82c1a941f58f0e 0xbac110c1c706b2 0x8ce3c587bb0463) (w 0x3bc08f81c70f45 0x10dc0178a3b0466 0x71e44285b5084a 0x5b40c688bd0f35)) (q (w 0x35c19f887b05e2 0x494119c5e30f46 0x2f1c1e186cf038e 0x122c24283db0942) (w 0x221401781f5090e 0x1c21284371476 0x2d443dd41c78b6a 0xd2443042398f16))) (q (q (w 0x5a2121ca7b0c22 0x46c0ec4169838e 0x121c2458bc70d9e 0x1c0cc8449005e) (w 0x109421b8a3b090a 0x78c01088850b6a 0x71e08d81d08333 0x2c43dc8043028d)) (q (w 0x16d42128437005e 0x76608d87bb110a 0x20ec28980b50cb5 0x31c223839710b6) (w 0x51c396806f165a 0x744208884b0832 0xe1451d80b10956 0x10942e88437005e)))))))) (q (q (q (q (q (w 0x76408d88850b6a 0x122c5e383c30d9e 0x842da8a3b090e 0x5343d841478332) (w 0xf8c12141d18f76 0x7662da8425086e 0x5d60ad851102e9 0x7440ec81e39062)) (q (w 0x12ac08a8129018e 0x2c40a3838707b6 0x8421b8385110a 0x276c0cc85b5084a) (w 0x6662c4827e828f 0x51e010814702d1 0x122c5e386cf038d 0x20ca0b4c02f090e))) (q (q (w 0x2c40b48387029a 0x109421b83851476 0x53642787890b6a 0x1e940778a8716a1) (w 0x51c42787bd029a 0x109421b8885000e 0x122c24385b51476 0x1ce40e4414d8042)) (q (w 0x2d6441e80b5006a 0x1e245b280d71066 0x9e41368a4f028e 0x10dc44280b1000e) (w 0x121c2da8a3b084a 0x53414b80210916 0x2cb408e872e806b 0x213c3d280d70462)))) (q (q (q (w 0x7d40a680b1028e 0x28ec442802f006a 0x1c0108425086e 0xf8c5a8411d8b6a) (w 0x47442787a50d9e 0x10dc51d8035028e 0x16d4212848b090e 0x10c3dc40358042)) (q (w 0x2c4003876f03a2 0x109421b8385110a 0x454094411d8b6a 0x195c1108039028f) (w 0x31c04e80cb05e2 0xbc05883f7088e 0x16d421285d1086e 0x1a741c1414d910a))) (q (q (w 0x2974178856682d3 0xd4010811d029a 0x47601a8825157e 0x109421b83e311c9) (w 0x1444571414d8b6a 0x2c40a681e2838f 0x109421b8387070a 0x5343c341d18b6a)) (q (w 0x84003811d03a2 0x143459d411d910a 0x137c28687b283a3 0x1ec41fb83fd0996) (w 0x9fc09d84bd14ba 0x182c2b385890b0a 0x1e2c11c82eb0a4a 0x2afc01a80070ede))))) (w 0x8408e8437070a 0x7662da84250ba2 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,10779756650938334606390874889960962898313741484036),(3,57180443811881),(5,9408839377325804224660),(6,9408663730893022838934),(7,69826169790551),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,311992930271486276827269996608),(18,1148544910854865062),(21,6051090555311380414516),(26,5111479213050492442120383451816021),(28,756661918446051413),(30,572025879938302012),(33,448179029088841898906497097820),(40,8191223664072585445536),(43,90713736257556),(62,140200685887542),(67,292188910518474554870438731817),(68,1256540581128093700),(69,61578490322997),(71,824241754735673440),(72,122105418783589787358388268),(73,135802303979668),(81,26297162090371741957390355),(87,9408978994412616229012),(98,12080816263),(103,84024698282161779601981458),(110,1107989974488637606),(114,2393537278867217863065048172249092),(115,76472749260226927212101686),(116,9224227824150620029075),(119,123615875171906914477318165),(120,563013732344234035),(121,391858251249393671),(122,68727262240853),(126,1148557008100139191),(128,7121258459652959666300),(130,9408979014204630933666),(133,1148522920823586978),(135,2353021977261412141442458062061574),(137,67103426624814250410000526),(142,41874373713945093896290771351699644501),(143,982950687764431538399618531332),(146,53332018733109),(148,92919471194260),(149,2535593389368600766685292511404082),(150,572010485164728352),(151,38387748641262869798314016),(152,8781695141208258961583),(156,124804368744580),(159,98962489647125),(162,106115624304816),(163,92918800089121),(166,4612100397427566682177),(167,10773348923201055662084),(168,10773389486384832880644),(179,76473302878739515617616004),(180,32040297805993102333558828),(181,1026919682631049348),(184,1148518521837527202),(185,262474119626695511910847709250),(186,1031432078955454612),(191,10846928735012546469894),(192,10847144907794660253702),(193,9408978994411810865312),(203,119989097627488584571437060),(204,554006529867948068),(205,1035927981531652230),(207,1157564200911634496),(208,5152358495324751775372975148818517),(209,77378373754334914192621728),(211,574473396352879371023644115080),(214,563013729055580196),(215,4353900032387388465159),(216,617050326775963686),(217,77378373745326065670439072),(219,1319612968828518444),(227,73752924488083182741389460),(228,17614238565689860465460725778475008006),(229,1148557009173881015),(232,9003051565391419875492),(233,1806001728584532012),(236,2810141641515853456322507201212210124987924534),(239,4353900032388126728239),(240,9003038032051945513128),(242,102266259734690),(255,1098977826827509908),(258,16913375373),(265,1216014784571498502),(267,29140078370836),(273,869299194304921649),(276,16040902799),(277,1153027619626958993),(281,42374254082565006110300928146957410356),(285,138546250604636),(286,100615448461408),(287,38387748713329811161595942),(295,869296994543485073),(297,106114214707348),(299,262460819671553603842240454660),(300,572022031244599355),(302,32947065962167475334619174),(318,32988905898004),(322,3318039),(323,4280113054993776877613),(325,103366241058964),(336,34088551759894),(340,531454996156563478),(342,508963938873499696),(343,104465886920854),(347,122106193731489567594643488),(350,572022030170824763),(351,1134990128218931324),(354,531472588946726931),(356,77380661330763831890411670),(359,119859452272786),(361,69822476669742844266422359),(403,1148524020670759074),(408,9408978994412750389408),(411,1148522920622260386),(414,9445881510650816422063),(422,17614299425298978765985462970919084038),(429,53332018855953),(431,468412297619251205),(433,454899300049502253),(437,35738289045525),(446,887298196832829572),(447,896305396087570564),(448,14631461010),(455,1459221259950268420),(458,125358017388676),(461,18777597050402363529304283675741339692),(463,1468220762757849127),(464,1468229558850871302),(467,3837386668332997222408),(468,69275675443252),(471,20771479616327491572077834781940203566),(474,30830597092504843537399812),(481,15053020595190753755202),(483,923326993851793540),(486,932334193106534532),(489,986377388634980484),(490,123615875086332472095555588),(494,37783433390990833404936269),(502,1148557008569901229),(509,32040223973969267557703684),(512,38387453479846891496267846),(513,572024230469492830),(515,139654017458350),(518,4612208486565254938669),(519,1071978770998018193),(523,436895898266763281),(525,32040223973969267557703701),(527,1148524020133937302),(535,4612208489316315996180),(537,139654017433774),(542,522470888793735188),(545,51682885550102),(551,32039965697034236815646726),(552,522469789684899860),(554,572025880072536158),(580,130307430383793),(609,17613609726801645310645872814238875652),(613,1062977070777794724),(620,4686036009552672604239),(627,563013732344225877),(630,1071984270166769830),(632,125906229469331),(642,4169419053361002782758),(649,463926292795531271),(654,807172572689305748030863581190),(655,53332153114644),(657,106115691282594),(660,35063018201414797586178116),(667,33853944789819434383802372),(669,13429788191944442740780),(673,56631627399206),(674,138554371571884),(683,13503521126143398363182),(685,13503584176538181550126),(688,131407076245678),(689,105015844151461),(691,68725584339004),(695,626473226744648405331644784657),(701,68725651431484),(703,69826371108926),(705,7305658333200229924999),(718,9445872512250003554485),(722,77380587570812985120686244),(727,980480551227332701892322541600),(735,468429892288651341),(741,1108020211259728038),(759,8275537590727082831315641160974398),(762,1040435979809554582),(778,30830486412040401280090116),(785,76171329691790631067287748),(792,31435797989182994966487072),(793,68725987065888),(795,77380661420849021262217422),(798,1153061708313116862),(805,1751936540138848260),(806,869298094457880736),(807,1769950938648330244),(808,1787965337157812228),(809,4612100396326377136148),(810,609126650398519927660924878935),(811,1823994134176776196),(812,69827176415294),(813,1842008532686258180),(814,138553766846531),(816,127006345191605),(817,3318025),(818,563013732344012859),(822,3252503),(823,869298644079460514),(824,262470492037476332793191841836),(825,3350807),(826,8117134914162153488436),(833,77078356084364336608592032),(834,1139516821281816738),(837,3252519),(838,1139514621721690274),(840,77380661402821424854696098),(841,1769972931565568044),(843,1783483730447679532),(845,1819512527466643500),(846,1842030525603495980),(849,9408663735841026490518),(850,14905230450026009223186),(851,14352044320389790793794),(852,9408663734191759048854),(853,30239925518358),(860,572017632124526614),(862,262473514794756239832709087236),(863,3318085),(865,7121298999747663904913),(867,3252551),(869,3318087),(871,14942340130748496445506),(873,14610298737421724516418),(874,222108194734179),(875,60480052568102),(876,756685010740740136),(878,869296994543542434),(881,3187039),(884,1026900988382969956),(889,80273342496852),(890,864771401797632064),(891,508942496182009897),(892,19276077838658044248479710739547332669),(895,1134987379439861884),(896,71939646596761015184359593),(899,80273342496880),(900,80273342496854),(901,819735405523927094),(902,1035908187637710950),(903,80273342496864),(904,810728206269186100),(905,1153060604975915181),(907,1040433780048076967),(916,1319609671501783044),(920,81922005573714),(922,1824013929413140486),(928,1031427681311695017),(938,69827377766453),(944,1031430430090764457),(946,563000536661000252),(954,864791743903596608),(975,69826371084375),(992,1652879341253935148),(999,563013732343971899),(1004,1098981675319574661),(1006,563017031214735420),(1008,8560329705973257527462),(1009,68725181653069),(1010,8560329705973257527465),(1011,3712052377867790014994627884261470),(1013,8117134914161415290932),(1016,32989040254996),(1017,563013730800648260),(1019,522464291522641973),(1025,9334921796642577711264),(1033,3689691126247949647876),(1064,4353854987594686193683),(1065,572025878663061566),(1066,531476438915391510),(1067,47834460635158),(1068,69825297276990),(1069,8523332619641111781512),(1070,1071984270166614182),(1073,51682885394454),(1074,531458844581601302),(1075,262474119257666047147430658054),(1076,572025879938170940),(1077,10134519892),(1080,9408979022452780179644),(1081,391858251249369095),(1082,1148524018187550862),(1083,1148557007965921461),(1084,508967237945262128),(1085,140200014823574),(1086,140200014921878),(1087,30240126828564),(1088,126459138875433),(1089,140754602696880),(1090,50583374045204),(1091,50583239688212),(1092,9445881522748867313852),(1094,572024229194113079),(1095,9334908288592877338778),(1096,572025879736934462),(1100,105007722922016),(1101,35737148137504),(1102,1148522370866495638),(1103,855784545856962695),(1104,106115154387079),(1105,47834460618772),(1107,122602056712224),(1108,1842001935952134150),(1109,139654017376430),(1111,127554691555464),(1112,572022030372397118),(1114,572019281996005438),(1115,127005405552775),(1116,8560158544446727987336),(1117,10134519894),(1119,4612208498113348599868),(1120,571992890495352870),(1121,139652943691931),(1122,344406301240456781604946178417855891628103),(1123,522463190534496276),(1124,2271904730338006202848682145497134),(1125,563013732343963701),(1126,262468981064678267941168398340),(1130,522450545815232548),(1131,157908300264026684373581145366796356141092),(1132,572010484829143110),(1133,436899746759057425),(1134,76473561146694288360972484),(1136,531458844581601318),(1137,571992890495377446),(1140,75566866777478066511241399),(1141,3837377660034230853670),(1143,572010484829167686),(1144,572025879938302044),(1145,522468140014780469),(1146,53332018872373),(1147,423386199433461815),(1148,1148555905367113890),(1149,562985691106377760),(1150,4612235521361185349677),(1151,2576175541550174941237294320287793),(1152,292182262238213482345062899716),(1153,4280059002999135305748),(1154,4612100396326712680468),(1155,4612235521359776161861),(1156,53330676531248),(1157,508942496181780497),(1158,1098981675453816996),(1160,554006529867948052),(1161,9445881522749001416894),(1162,35667370430758767011749926),(1163,4612208495363965493268),(1164,4538421519069932724292),(1166,563013731270418492),(1169,9335097462319832473764),(1170,1044935730676441223),(1172,53332622876704),(1174,9408979019154983493822),(1175,9408965512754617868478),(1176,75566940623001157109170323),(1177,869299194305052817),(1178,9445881522749001547966),(1179,4686004471159463534630),(1180,4612235521361185644636),(1181,563017031214735452),(1182,68725181481013),(1184,53332153114677),(1186,46733271162933),(1187,68725181423666),(1188,671100122327326802),(1189,4612235521361185251373),(1190,9334921796642577686697),(1191,53332018872340),(1192,50583374045237),(1193,554007631661555782),(1195,53332622934033),(1196,1139511323186765957),(1197,68725315903541),(1198,4353927054535982473286),(1199,18445188599786478742658568088633950262),(1200,125356406022196),(1201,134153036538019),(1202,636364051456599911014700556424),(1204,68725181661237),(1205,9408915964908889538722),(1206,869298644079460476),(1207,1098981675319574549),(1208,4353927054535982620710),(1211,139653278580841),(1212,1107994922022486151),(1213,99515734925349),(1214,314470321470415540720478142508),(1215,125356540239926),(1217,1098994319703179412),(1218,123314344747336099095494722),(1219,563012080190865453),(1220,138553766936681),(1221,9076838540034976899143),(1222,1040435979809603759),(1223,15435898981),(1224,453131393782689210814773911646),(1225,69827377741886),(1226,1148524020133937318),(1227,103366240837765),(1228,68725315903508),(1229,2064501),(1230,68725181661204),(1231,51682885672982),(1232,572025879736934494),(1233,124807187701924),(1234,9408884439714383601799),(1235,32988906012692),(1236,124806717800596),(1237,73752924623199418436657316),(1238,15301681193),(1239,1040432131183132807),(1240,125906229543045),(1241,9445881521099733713007),(1243,1040435979809628310),(1244,103912372674645),(1245,95044101763248154378202649927988943824723844649902084),(1246,2353007127724150075320391033733124),(1247,4280099517803394138117),(1248,4685981960860727042096),(1249,9408965512753543889007),(1250,69827377668161),(1251,9445602261084432236694),(1253,30225949706249592599789572),(1254,74357498236005667501957255),(1255,1148524020133961878),(1256,79170474745897),(1259,4353895502396998885398),(1260,106115154362518),(1261,17114259637),(1263,454896551270432809),(1265,4612172464368527310884),(1266,508960089911697440),(1267,130307430523045),(1269,121502545199184),(1272,508942496047636512),(1273,62129588469808),(1275,53332018855968),(1276,1135012665455452224),(1279,522470889196527684),(1280,69825498669088),(1281,572010485097603104),(1282,382835656684118022),(1283,423386199433330709),(1286,1026918033095172228),(1287,35737349496864),(1288,1153061708313116865),(1289,77380587633871627382005948),(1290,981897982156210240),(1291,4353679326865501896711),(1292,9408979023552426025150),(1294,1026940575633997924),(1296,138546250604604),(1297,572025879736918076),(1298,62128917299217),(1299,37783101295547713162223652),(1300,77078356151936474907336882),(1301,4612172464368527351844),(1302,531488534885449778),(1304,68727262240860),(1306,563013731270271035),(1307,68727262117947),(1308,572024230804594735),(1309,63777849122883),(1311,9408979022453853921468),(1313,508966138500735047),(1314,12282282047),(1315,277330608654923736974124138512),(1316,4132476041012858945552),(1318,1098981675453816980),(1321,2435051291319650533380),(1322,30239858483222),(1324,4353679326866038972454),(1326,311992929976338370547801489474),(1328,1393954483540714657378122416727341194811588612),(1329,4353900032388126400519),(1332,531472588476825619),(1334,35667149065323536439697440),(1338,69826908086366),(1339,69825297129531),(1341,4612235521359440683085),(1344,108312969494662),(1346,53332488618001),(1348,9408884439712303276198),(1349,134702322122836),(1350,68727060570129),(1351,522476387627212868),(1352,572022031244574779),(1353,1491063),(1354,15053047628335000698926),(1356,563003286044188704),(1359,571992890025566240),(1360,119860593524822),(1361,38085074311363111413989420),(1362,522468140417458244),(1363,122408425186410819356295234),(1364,572024230267830327),(1365,3136189716049103593478),(1366,4612194982366664065072),(1367,1130537659036631188),(1368,1153027619626319888),(1369,563013732344234075),(1370,609136625549358428175966994566),(1372,4686035998007800373303),(1373,77078245480481981489201327),(1374,292185285143143903719556767776),(1375,67),(1376,463906499438460975),(1377,4353895502396998729735),(1379,87970863448199),(1380,4612235521360849805365),(1381,9335151485721131761812),(1382,2352989796563120464672618579156998),(1383,53332622876737),(1384,571992890830938144),(1385,62128917159968),(1386,633902378359595182179011248302),(1387,125355600715816),(1388,9408979023553499766974),(1389,88517196365909),(1390,4169450606599229276177),(1391,508960090381090833),(1392,1076457629264707728),(1394,10134519904),(1395,671100122327343189),(1399,88517196365916),(1401,572022030170808375),(1403,572025878663045180),(1404,463922444504834070),(1405,262474118076930293647676858374),(1406,633902378470266619079974944941),(1407,563017029469773901),(1408,4612208486566060204064),(1409,127555161366694),(1411,9335097462319832539309),(1412,36876591452319023630835765),(1413,572010484829167681),(1414,77380661294717441678770326),(1415,5704802357),(1416,47834460618805),(1417,81922005327925),(1419,35737685082132),(1420,1148545463832297679),(1421,1031427680908943508),(1422,53330676531260),(1425,53330676514864),(1426,46733606690866),(1427,46733606707253),(1429,9408839372927153651854),(1430,92918800089233),(1432,562982942461566996),(1433,671100120179580978),(1434,631419243840446821342454792354),(1435,14905541226988472623148),(1436,9003042531802678108308),(1437,9003056070092773687460),(1438,571992890830938160),(1439,4686004455216075153430),(1440,138554371571901),(1441,9335097462319832506541),(1443,4612208471721847963684),(1444,1062977070777794597),(1447,73753035317174660314341540),(1448,4612208495363965329461),(1450,6161744002556537618502),(1451,1148524020133838998),(1452,1040432131183288470),(1454,1031424932129833108),(1458,1031424932129874068),(1459,1040455772025577641),(1461,119860593524820),(1462,99515802632276),(1463,139654017433777),(1464,1293597046759004971236982133828322460260745252),(1465,4685936918815998386255),(1466,1040435979809603750),(1469,4686004479955556556822),(1470,2576128490155799620174094440783916),(1471,1040457421293019305),(1472,15089819494550180372486),(1473,4612208489316181639228),(1474,140750441922748),(1475,1393962651979177473847603705964290427169423366),(1476,12752183462),(1477,87970997764241),(1478,252559716987521837668862312452),(1481,119860593524832),(1482,2576128491667288936085707345477676),(1483,53332622811168),(1485,262463237744553761983627837444),(1486,152464114477142015958780054190553332850734),(1487,1248986026960085592082140470194289306891567136),(1488,9076870067985376010409),(1489,1026913079789002789),(1492,68725987065921),(1493,19275834343267866352692088810019897350),(1494,262460819745340580137078677510),(1495,572017631654699070),(1496,262470492037476332790507159556),(1497,122105418783588137889505312),(1499,4280099517803394310164),(1501,77380661434355422500454590),(1502,17047535735),(1503,1071983716921057446),(1505,38387896309805347112812623),(1507,119687567288493311217205314),(1515,4612208489316181753876)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720568 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x103413f84bd1755 0x3cc1308b5105d6 0x109421b8439016e 0x1c0ec87970b6a) (w 0x8408e8abf006a 0xd420a6c021029a 0x76613f8bab03d2 0x1e8a0f1c4db0301)) (q (w 0x47421c814d017a 0x1e2208ec4250b6a 0x474003814d93b6 0x10c01a882283eb) (w 0x8862da88850162 0x2d9411089db1065 0x47444280b103ea 0x8860cc860a83eb))) (q (q (w 0x8c65a882eb097a 0x16d43d082f1117d 0x1dfa118c5b50462 0x4ec26f84cb0a16) (w 0x297413f83f707fa 0x182c2b385890b0a 0x2d44175852507c6 0xe1451d876d0efa)) (q (w 0x109421b81f50462 0x8401a85d10b6a 0x8cc3d24239800e 0x8e401081f5090a) (w 0x1ca40a7411d823a 0x182c2c4840d04fe 0x4745a882eb07c6 0x10dc01781f50462)))) (q (q (q (w 0x1c2da8425110a 0xd601a88250042 0x81c260852b0d2d 0xa3c148868d0276) (w 0x1644328825f04ce 0x16d421284af0a26 0x235a08ec5c70ba2 0x19c4143835903d2)) (q (w 0x724439858d04ce 0x1dbc08d80b5023e 0x122c442802f000e 0x10dc1c38bc7090e) (w 0x2afc2da84250042 0xe7442d87b283eb 0x10643dc4231872e 0x111c0638b2d0e3a))) (q (q (w 0x12ac0e484110462 0x2c403a811b016a 0x10944428437070a 0xd62118c5d10b6a) (w 0xa4416c813b11ae 0x97c2c68267051e 0x2d408f81c910e6 0x2c401a85c70236)) (q (w 0x121c2458885005e 0x8421b8387178e 0x8c455f85b5084a 0x84243848b03ea) (w 0x12ac1ed86bc823f 0x122c55f81f58236 0x109421b802f090e 0x47c01088850b6a))))) (q (q (q (q (w 0x1c9a118c039023f 0x208c59682ad0492 0xfdc22380c70467 0x2a2211cc5d1084a) (w 0x7fc17f868d0e2e 0x21cc287825f051e 0xe5c2e38615103a 0x47441142438e9e)) (q (w 0x10943a780b50486 0xa4208ec0b1157e 0x232121c1370266 0x924109835901fe) (w 0x45439388231216 0x17c0588129165a 0x194432586690cbe 0x111c063809d0196))) (q (q (w 0x1c2e88425023a 0x29742298827157e 0x121405880e70472 0x47c55f80350042) (w 0x22141c3838b0462 0x17e2da8425086e 0x1a342d183411225 0x171c1218b1b0522)) (q (w 0xce4164408d82b6 0x39e34881e50bc2 0x133a07fc3411619 0x2c6c04689a90c26) (w 0x23640d85c702b6 0x234419815b038d 0x2c42e384850072 0x17c21c8437070a)))) (q (q (q (w 0xd42da8425023e 0x61419d8b8880bf 0xa3c121868d029a 0x171c00388850162) (w 0xd601a805f04da 0x17e2f083411575 0x216a046c1250f15 0x1044223879b072e)) (q (w 0x12ac03a80cb0a26 0x46c05a876d0392 0x17441c383c301de 0x10dc1c28abf000e) (w 0x10942da80350872 0x3be01084870916 0x23407781250f31 0x7d2046c021006a))) (q (q (w 0x121c04684b5005e 0x10e421b8abf0916 0x8621285b50042 0x16d401a813f0871) (w 0x39a010c021084a 0x25443d0408d81fe 0x45456f871a81cf 0x2f43b6800b0242)) (q (w 0x1c44280b101ce 0xd40108797090a 0x1e92005c885017a 0x109401a800b11e6) (w 0x86239800b8b6a 0x1a3201ac1290ef5 0x1c3c090807f1656 0x30406187270c3a)))))) (q (q (q (q (q (w 0x15c411982490a4a 0x208c42b80c7055a 0x20943f585f70b8e 0x1214003877b0e9e) (w 0x29741fe83f307ee 0x1134230847f08fa 0x39e55f80210016 0x54c0ac823d0d45)) (q (w 0x31c42b40ef8e9e 0x47623f800a81ff 0x39c00584730f2d 0x39e06c889e8017) (w 0x44a03ec07d0661 0x9d41148561079e 0x19040ea81d7031a 0xcfc0b8887b10fa))) (q (q (w 0x178c2fb874f01ae 0x1dec24281138f5e 0x4740108825000e 0x4fe0918182823f) (w 0x47c1308b250f8e 0x843bd874f104a 0x2e0058007023a 0x243208ec1e30b21)) (q (w 0x79208fc5c902b6 0x209a0a6c33b066a 0x129a005c0210016 0x8644280b1028e) (w 0x48c5c581190e31 0x10e40588771094e 0x31c23985b5084a 0x5c60058007133e)))) (q (q (q (w 0x864cf80c70041 0x5c623981710016 0x1660c3808500b1 0x2aaa042c49915a9) (w 0x72622081c78092 0x5c60058acf02e1 0x75e3cb8b651035 0x4a20f1c13b0981)) (q (w 0x1f1c09188850162 0x20920fac99f018e 0x1f1c230887708fe 0x2c0b8803903ea) (w 0x10e201cc1710f2e 0x7d62da8425140a 0xc4c1b582090545 0x272c29a869703ea))) (q (q (w 0x184430583e30b12 0x27405d82f10ca2 0x2afc21c8437146a 0x17442da84410092) (w 0x22620fac99f084a 0x11fc0fa4213845a 0x3bc183828c83eb 0x171c3a7826d0d46)) (q (w 0xc3c50786968453 0x208c124890b0626 0x2cb432881150e4e 0x10dc058802f006a) (w 0x1ebc06480cb0872 0x20944cf80c70452 0x1c2da84250ef6 0x5c401c81f5157e))))) (q (q (q (q (w 0x8c60b887970016 0x256414880a5011d 0x171c13680ef0452 0x3be1c58650811f) (w 0x2c6c21d86971036 0xd6416c810305da 0x242c1248313061e 0x2cb441181150e4e)) (q (w 0x2afc2da8425006a 0x1c3bd808f0f5e 0x56c2888b4e8207 0x1b4c328838b1036) (w 0x187441185251486 0xe1403180590d1a 0x304061843b0e1e 0x11f423581030162))) (q (q (w 0x3240658441072e 0x23c3d7899f018e 0x1d3c41285f70b8e 0x17442da84250ef6) (w 0x7d42308abf000e 0x8c400581710072 0x209201cc1710f2e 0x1f1c091818312d2)) (q (w 0x1d3c003877b084a 0x2e4c2a0861c811f 0x125c24c82d90b36 0x1f7c0898acd10fa) (w 0x31c3a7800d0bee 0x10e421d84610f5e 0x1244ad88251556 0x1dec21285d10882)))) (q (q (q (w 0x5c44cf85b5000e 0x23c593800b0072 0x79201cc03902e2 0x11c4010408f8646) (w 0x213c23981a08207 0x1e2400588270206 0xe43d287d5000e 0x44e4a088268207)) (q (w 0x209a081c0390206 0xe40058103159e 0xc4c11b83568017 0x2d642d487e48073) (w 0x46454c41038a1e 0x1e1c2e38aca82e3 0x19436c827102e2 0x2e2c071871900d6))) (q (q (w 0x12344cf80c70246 0x1dec05880070eda 0x147c3bd406b800e 0x602035c00700d6) (w 0x29a41628171841e 0x1c03587708343 0x2d9c386406b8016 0x1b74053888e83eb)) (q (w 0x200c18181590e1e 0xac450832b04da 0xae3a787af104a 0xa9c313831b0239) (w 0x135c36a411d854a 0x1f3c161812b0b22 0x4ae2f4862b057a 0x8a62c884d710cd))))))) (q (q (q (q (q (q (w 0x18ac1fc837512bd 0x8c621285d10882 0x4ac118829b0451 0xdd402483f90d9e) (w 0x11a421d84410c56 0x264c442899f08f6 0x17442da84250bd2 0xb5c0f2412b8016)) (q (w 0x56457280348453 0xd609180070516 0x8c6005848d1372 0xd6005848d0069) (w 0xd4119c3031049 0x12340588231006b 0x8e64cc82318016 0x8e4005848d0069))) (q (q (w 0x1b5c0bd8b70806b 0x79440d82bb095e 0x8f609d815302b6 0x6ec186816d0555) (w 0x97c13786dd06d2 0x1642a4823d051a 0x1744223839710ce 0x10424684930922)) (q (w 0x144436e81c480b3 0x3ba11ec15b0ec2 0x1b4c02c843b0192 0x206c411888508fa) (w 0x10403180d5047a 0x1094412870f0b8e 0x124c2488abf0b6a 0x8c4005848d0246)))) (q (q (q (w 0xd406180c10472 0x2c24688250606 0x171c4b140598472 0x1640ed876712da) (w 0x48c11c80350056 0xae005848d00d6 0x1f1a01ac063158d 0xae005848d0056)) (q (w 0x2e141b982510a45 0x1234015879680b3 0xca4047402b8016 0x3be4a680e7011f) (w 0xe2c32888c50da5 0x8c6239802083b7 0x6d614581b506d1 0xc3406380e31372))) (q (q (w 0x48c0058993133e 0x6d211cc06b0056 0x4cc06380e30a46 0x8cc4cf828b02a6) (w 0xac09182310472 0x76c40d41b580d6 0x10ec220823d1046 0x324230847d08d6)) (q (w 0x16d4212899f110a 0x171c55f800b0ba2 0x3bc3d780630082 0x2094118874f0e1e) (w 0x18c0dd40ef8462 0x1d9c37f86dd030e 0xc0c17d896d0512 0x304061812b01de))))) (q (q (q (q (w 0xac03581b50162 0x1ac11887c681df 0x1e5a077c0ef0056 0x3bc035802b0462) (w 0x60439a868e8057 0x1374108804b00d7 0x10942238b7b0542 0x1c00583150926)) (q (w 0x2c2c01540ef8ba2 0x844035412b8016 0x15fc49b83f909ba 0x11040248007062a) (w 0x2c4cf85d1084a 0x1c095877a80d7 0x164404f86a48257 0x1af451a88f1096e))) (q (q (w 0x17a42da802f086a 0x4e40fa409f8d9e 0x1744212809e836b 0x1fcc2f485b514f6) (w 0x2afc2498491084a 0x26642da800b0056 0x6140a68b88813f 0x9b452681ff0d1a)) (q (w 0x20943d785c70486 0x2c246809f03b7 0x54c0a6409f8256 0x7d634680e7121a) (w 0x7fe0c7850d0381 0xcec2e3801903e9 0x1ebc412870f01ce 0x304061899903eb)))) (q (q (q (w 0x2c246809f0162 0x51c1a9409f8256 0xe1c40d8b1b05b2 0x196c1e1844f086e) (w 0x2afc2da84250176 0x206a118c0cb018e 0xf0c32d838b02ea 0x221421d838507c2)) (q (w 0x4ac24684250462 0x17442da8315058a 0x27c01580ef0196 0x2c2488493157e) (w 0x20742568b5482eb 0x14440ff84cd0382 0x18c40d85c902b6 0x196c1c583850e1e))) (q (q (w 0x221421d83e10786 0x5d405880c10186 0x3bc162843f0196 0x124c55f809f062a) (w 0xac212848d0922 0x4ac2e885b50016 0x2612077ca07013f 0x75c3d741759152)) (q (w 0x16d423489ba83af 0x75c1c581db06ee 0xf8421285d10882 0x2e7c143835483af) (w 0x12bc2bf855512fa 0x18940bf897083b7 0x22d40ed417f862e 0x284257859102fe)))))) (q (q (q (q (q (w 0x118c1f080cd069a 0xfc4336868b10ce 0x4a408a84a90b5e 0x10ec1f081d708c6) (w 0x29dc00380ef110a 0x11040248377018e 0x267c2e885b5084a 0x4ac005802b013e)) (q (w 0x2c2c23f81f48143 0x2c406080c3110a 0x2c015812b0142 0x3360ad8b3a8143) (w 0xac04f806b0141 0x2dfc4558ba0813f 0x12343cb40a18bca 0x4ae04f800b01df))) (q (q (w 0x1e6c3cb8b7302e9 0x1c3b6878f0206 0x1241cb80c70f16 0x267c21d809d0882) (w 0x10942e8800b086e 0x5d604f812b0b6a 0x1db421a80210f2d 0x1f9c3d04021800e)) (q (w 0x31c1cb81030f36 0x17442128441133e 0x4ac003876d0f16 0x1e5c1a6800b013e) (w 0x1e6c1cc8021110a 0x1241cb80c70206 0x17442128441133e 0x27c003876d0f16)))) (q (q (q (w 0x1aa010c12b02ea 0xac04f802101de 0xae58880218016 0x2072035ca3906a1) (w 0x2d6432d86bd0a26 0x9f412f82650062 0xdd41e182e9164a 0x1b5c011838e813f)) (q (w 0x29c40e870f0a92 0x2764086816d031a 0x27c41187c70656 0xdd435386bb0016) (w 0x9e406b8129018a 0x27c3e340a78042 0x10d41f080a70246 0x124c24884850042))) (q (q (w 0x2544005848d01ae 0x12343d7802b0042 0x15442b9402b8016 0x1234015877a813f) (w 0x1d5a015c00b000e 0x208a053c13716b2 0x31c081881d1322 0x1094220839708e6)) (q (w 0x1744005802b133e 0x31423987ae818b 0xac0e4899e818b 0x10942da84390ba2) (w 0x1dea015c021018a 0xac010842511ea 0x136c1d0402b800e 0x1a3c31386cb0b22))))) (q (q (q (q (w 0x10fc08e82a7054a 0xc45d840c58926 0x2f421d828307c2 0x124c06284470192) (w 0x98400385d10922 0x16d455f842501e6 0x31601580210016 0x194434b831b0bdd)) (q (w 0xaf401881ef0cb6 0x10d41f08acd0506 0x23dc4cf80c90fee 0x3cc13085d1018a) (w 0x2c2da8abf084a 0x1094479802b0042 0x18aa005c0210b6a 0x145c28d85d1001e))) (q (q (w 0x138441a400f8016 0x146428b816d031a 0xae19f82b08043 0x1c3c085d10042) (w 0x9b400788470bc6 0x316005879d0f6a 0x267c06380210569 0x1c00587810ba2)) (q (w 0x2c2da80f481df 0x20ac0588b38821b 0x272a08eca8f0876 0x2c4017829103c6) (w 0x125437186da8257 0x15c4124849d083a 0xefc28a883f13e6 0x5d628b83c10776)))) (q (q (q (w 0x171c08e812b110a 0xeec28a810d1086 0x1e7400387810fd2 0x1644134825f001e) (w 0x31400585190a36 0x43621285d10b6a 0x2a3c08e85c91055 0xd1c4f9883e823b)) (q (w 0x2c28d85150c12 0x1a344b7412b8b6a 0x171c0ba805f0872 0xa8409588430bee) (w 0x111c1ce804b106a 0x211c3ae810d0196 0x97c24280c5001e 0x109428c851b0b22))) (q (q (w 0x2c3ce85d10b6a 0x11844a480ae80bf 0x1f3407a86751086 0x1e042da842500be) (w 0x3c423879d000e 0x171c066400f8016 0x3d41c588431056 0xe1441a86150a1e)) (q (w 0xa74220811d09c2 0x324065859104be 0x17442da8425133e 0x146428b83bf0a36) (w 0x1e74062800f0fd2 0x3e003800b0f02 0x123442385e30055 0x1c3c08021103e)))))))) (q (q (q (q (q (q (q (w 0x164412f82610f6a 0x174400785190a36 0x1e00584250b6a 0x18ac07785e3108d) (w 0x1ed412f8517000e 0x146c2e8859104c2 0x3c28c85b5084a 0x22ac27540078016)) (q (w 0x3e102803e8017 0x89c45540218996 0x40c5ac8bbf055e 0x12144e1402b831a) (w 0x17e0ab8922807f 0x1d044d1892303c9 0x7040e282190d1a 0x56c03a8511015f))) (q (q (w 0x33648c8938818b 0x2ba077cb6f09d1 0x27a057c15b115e 0x12c30a409f9472) (w 0x40e10381e481eb 0x101c1e2839510b5 0xe94276821f16de 0x19e033818f116e)) (q (w 0xa2c137815303c9 0x16ec5eb410d851e 0x15340bd84e0823b 0x5d629683ae8257) (w 0x10da0bdc0d10e21 0xfd42b9417f8b76 0x1164241418f8aee 0x1ae18b806a8393)))) (q (q (q (w 0x13b20ebc0d5057d 0xe4c26541db8a8e 0xe4c007851102ba 0xfdc07a400f82ba) (w 0x10942238855054e 0x78e4bc837e81eb 0x128a0fac2190335 0xe645d841ff8a3a)) (q (w 0x5f45cd4205873a 0x76e1cb81da82fb 0xa0c4de80310875 0xd8449242198b86) (w 0x25ac42e40e781ce 0x2692118cb7504e6 0x11bc35e42338a22 0x10ec21c80030473))) (q (q (w 0x8e2001c5c30432 0x6dc0a740018002 0x2461878090829f 0xc1417e85230345) (w 0x7120d1c12300b2 0x148c1b6407380e6 0x111406389908473 0xfb419342438bae)) (q (w 0x18e420589128497 0x170c58442658bee 0x9ae03280e284d3 0x171426381670999) (w 0xe4c0b284cc82cf 0x7fc5c086cc84fb 0x16d42e884250872 0x164c2cb80ee83ff))))) (q (q (q (q (w 0x179c08a861906de 0x2ebc31584a9061a 0x219c1f783f907e2 0x7fc230846f08c6) (w 0x23644cf83970092 0x18842e88425091a 0xa1e4d68ad681df 0xa2641185090ef5)) (q (w 0x1c27a8abf01de 0xe1402b84cc81df 0xb6405e80579146 0xa1c2e284b301de) (w 0x68a077c00709ea 0x13d414ac075115e 0x70a077c00701de 0x207214cc8af0dba))) (q (q (w 0x142441c429b91ea 0x1d5c0d1829d8efe 0x3be00380ef0543 0xaae3c485091099) (w 0xaee39985090ec5 0x7c00a837d02cd 0x244c13284590036 0x22241f482bb0496)) (q (w 0x12cc15585e110e2 0x59e27a82870b8a 0x1a1415fc55f1259 0xa1c15582bb0496) (w 0x140c40d416782ce 0x1d445742c19046 0xb1e2af84ea8587 0x9e427a829502cd)))) (q (q (q (w 0x1c21280ef0536 0x1e84284876c81df 0x12cc58382388537 0x13d4239848d15de) (w 0xa6c4b18289050e 0x3bc00382870b8a 0x8e4181829a8473 0x4b2077c0ef000e)) (q (w 0x1c5c0de412d88e6 0x1d840ad805f0dba 0xa5407742398966 0xa62077c00709ea) (w 0xa82164c71700ea 0xaaa077c00701de 0x171c4b18287020a 0xa740b3830302ce))) (q (q (w 0x1c27a80ef052a 0x23c06985f481df 0x2ec02483b4820b 0x23644cf84a3013a) (w 0x12342da84250872 0xaac411809d88e6 0x2743bd41678c86 0x2742848166813b)) (q (w 0x1c55f86430556 0x5740e8409d81de 0x250440d41678726 0x28a045c08b0a06) (w 0x10e410c828101ee 0x21cc1308425017a 0x16d4051c42504c2 0x41438740f7896a)))))) (q (q (q (q (q (w 0x3dc4a087af01ce 0x12cc02f85c502ce 0x1c6a045c08b09ea 0x11cc0d3825512ae) (w 0x1e5c03a848d0f2e 0x22e27a808b12c2 0x22c0cf88f50f49 0x1ba2045c643084a)) (q (w 0x19c06087070a06 0x19e27a87d9051e 0x19c13787170531 0x171c11c80751172) (w 0x3bc3218abf0116 0x1c27a809d0586 0x8f44a0879a80cf 0x263c40e80751052))) (q (q (w 0x2c0a045c4f50586 0xc141b282fd0e2e 0x13d404e808b00ce 0x20fa033c0ef000e) (w 0x68c3c0408b8a12 0x19c003875d0116 0x211c2468a74813b 0x174404e8643103e)) (q (w 0x22c3c0406780ce 0x31447a87a08117 0x1e143b1882f1046 0x1c28084fd09f2) (w 0x13ba033c067084a 0xc9c15f400b8016 0x20a204ec685060a 0x1f42073c82f09fa)))) (q (q (q (w 0x140c3e840ef8a12 0x28a07bc067000e 0xaa051c5b50f7e 0x59c05187a70eea) (w 0x1e343e884fd0f96 0x188400380ef0ee2 0x19c07b87c90b8a 0x79438b82c68057)) (q (w 0xe4446e40a38bc2 0x16b42188a1501ef 0x17c58c80a304ee 0x178425981670dea) (w 0x1f243e585c50466 0x17dc3e8850309fa 0x3bc3b8802b0faa 0x19c00384f50e7e))) (q (q (w 0x1dc439f80c48057 0x1f4428485030f92 0xae03380070056 0x42a033c16d03b5) (w 0x158449a40ef8672 0x42e0a685f4820b 0xc21c80010875 0x99408240018b86)) (q (w 0x4162a5839a8007 0x2b6056845d0701 0x29a20cfc26d1361 0x173422a41a38bbe) (w 0x7462d888f0834f 0x2cfa0edc5df0589 0x172413e42198bb2 0x9961bc88cc8473))))) (q (q (q (q (w 0xe9a13ec5c1137d 0x2afc52942958a02 0xa861bb86148533 0x1f2155c5bd1295) (w 0x16f4564407d852e 0xb162de8b50857f 0x3a095c5dd0255 0x143c164400f80da)) (q (w 0x4364b1810c80db 0x1032163c5bb1705 0x170c48142c98b7a 0xc262ec89368597) (w 0x219a0d7c5df035d 0x48c02c430b86ee 0x5d628a817480b3 0x8fa102c3770409))) (q (q (w 0x145c082423f8baa 0xc3e2d8860a820b 0x10a004c0090341 0x177c00240438b66) (w 0x6861328a60800b 0x2e1a07acabf01e9 0xbdc49e43118b7a 0x14609180508643)) (q (w 0x10a004c5df0011 0x16ec0d040438a06 0x3d62ef80f48343 0xc8e30b848906e5) (w 0xc9e2a785490541 0x22220f9c1f30ae5 0x157420743359426 0x9c14c43398932)))) (q (q (q (w 0xb5a0d4c1a9034a 0x13fc0d240eb81d6 0xb5e3e0855a8533 0x7862e382ff03c1) (w 0x1dfa086c68d0219 0xbfe440877d09f2 0xcee27e85010f09 0x24421a1c5091045)) (q (w 0x18ac2bf8aab0692 0x16d41f883f90952 0x123422288d90092 0xc2a1a3c5d1084a) (w 0x1240ff846f08c6 0xd1c2e88425088a 0x7fe212848d11b2 0x236418480670afd))) (q (q (w 0x2aac0004067891a 0x13543cf862b0b12 0x23641a38af90092 0x17440038425091a) (w 0x123453a81fe8003 0xba402b41ff8ba2 0x15e00384f5017a 0xfcc1ed848707f5)) (q (w 0x10e42558929005e 0x1094239811b086e 0xa1c25a802b0b6a 0x22e14480070116) (w 0xaca144c31500cd 0x17d21a3c59f0b52 0x13bc113839701fe 0x13d42f281910262))))))) (q (q (q (q (q (q (w 0x1a07fc4b3000e 0xc342bf408b8116 0x13b42d485470572 0x11141cb80c709de) (w 0xd2e24685e511b2 0xa263c582890f2d 0x4321a6c4d50881 0x263c073410d8b8e)) (q (w 0x1c28f82c081cf 0x16a413980a2869f 0xd560c6833716ea 0xd763b185030ea5) (w 0xd3c00380bd12c1 0xd64063814686cf 0xe5c14782d910ae 0x8b410f8701177e))) (q (q (w 0x7540ee81890386 0xd741b385c7021a 0x39c03a834f0162 0x22c00384f50056) (w 0x51e0ff883c821b 0x13f441f80011099 0x1e6a000c007028e 0xd520a3c7a109fa)) (q (w 0x215c05080c7014e 0x134c00384f501fe 0x12cc02f8b7f072e 0x22c086800709ea) (w 0xd1c10981c48143 0x4a402f8157022a 0x43403a80d7001a 0x1c27a82c30056)))) (q (q (q (w 0x147c05880010116 0x2afc14b810d096a 0xac00380a1028e 0x207427e88228003) (w 0x1c0508001001b 0x9dc498801e8003 0x3dc58c82330e22 0x17dc2f080a302ce)) (q (w 0x109439b82890f4a 0x17c01580010b8a 0x13d4086808b0966 0x17142598057000e) (w 0x32000c02b021a 0x1c00081471282 0xae06a817a8003 0x1c27a82c30189))) (q (q (w 0x6000810d0116 0x15e09b81350569 0x17e22183270d71 0x42a045c22f153d) (w 0x44202bc5e500ae 0x101404c40a18106 0x792041c0830222 0x90459b40a38436)) (q (w 0x13b442e8654814f 0x2164315830d0a8e 0x1794246834b0b0e 0xb74176869a818b) (w 0xd4c053835881ef 0xb84179869a814f 0x13cc2d48b7481ff 0x21641cb8547061a))))) (q (q (q (q (w 0x179422284430d72 0x4362e08bb68217 0x19e246885900cd 0x32c153804b0885) (w 0x4f400241298bbe 0x91415b40058286 0x98400240a7814e 0x10ac2224005957e)) (q (w 0x4f62168850826f 0x51e18d816f11c1 0x11020b3c4770ce1 0x2cc32b417b9316) (w 0x21640bd857e83ff 0x84e0658a1682f7 0x17d2119c69d1529 0x2e432b4277811e))) (q (q (w 0x3fe07f82898166 0x21ea13ec0b904f9 0x9844eb42b781ae 0x16842d582b085db) (w 0x42446181108563 0x6c2041c0810106 0xb645994109845a 0xd2e07b8bb28363)) (q (w 0xd2c189822f06ad 0x4be2e8812e8697 0x2e5c0538a010d9d 0xddc1bc8440814f) (w 0xd5606b89d8869f 0x90e20185870485 0x2421aec177047d 0x2461ac83530482)))) (q (q (q (w 0xf52030c06101c5 0x128a1a7c34f027a 0x12a21b3c41508ee 0x155a097c48d025e) (w 0xc2a1b5c62b042a 0x12622084450092 0xc2e2438467094d 0x1b3c048803901ed)) (q (w 0x326064819686df 0x2842048c0f70121 0x144405741978c86 0x1f4427e87ca815f) (w 0x1f4428187c886e7 0xdde12a893286eb 0x277a1bcc31706a1 0x9fa086c10d01fe))) (q (q (w 0x1a240a5869305b6 0xd8c2e08181171a 0x23840ed82a50196 0x11c418740cb84c2) (w 0x1e7415f87cc8297 0xd8e46384388303 0x130a1bdc2451645 0x43ca438382de)) (q (w 0x164c2e5438b8f26 0xe5600086f2871b 0x2daa1cbc5cd1031 0x1aaa1cdcaa10002) (w 0x16dc3c9439d84c2 0x15f407843a18b6a 0x18342bc861081e3 0x123c2a7857e874f)))))) (q (q (q (q (q (w 0x14bc2938baa875f 0x17e417e80e8876b 0xede08c863281d3 0x9921ddc525074d) (w 0x8dc52340298052 0x43d54235846a 0x1c3e243bd8f5a 0x1a7437d853a877f)) (q (w 0x182c2f581748783 0x1fea0bac479146e 0x16c45a343cb8002 0xf561c8854487a3) (w 0x1bca1ebc2eb06a1 0x743a583e5800e 0xaea009c0190026 0x4e00984f50586))) (q (q (w 0x2bda00cc11b15a1 0x2fc07242bb85d6 0x33a072c261016e 0x10a421c42c38852) (w 0xfe618c8a9087df 0xe7e270839f09bd 0x10a1ffc4730595 0x11e41d3440388e2)) (q (w 0x101e2328ab2880b 0x102e23885b1122d 0x2cf2206c57b1339 0x16c42f4831511fe) (w 0x10562968606881f 0x13bc27482250865 0x10ae363839e883b 0x28721aec4ff06b9)))) (q (q (q (w 0x10c627a85030c46 0x140c21885c91439 0x2a8428483e48863 0x4c1e983c7079a) (w 0xbd40a481988877 0x251a0a4c5c10556 0x13f40da870b04c2 0x10ec36c837f000e)) (q (w 0xe6c37f8aa10de6 0x4c1e683c707a6 0xe5421883e48333 0xf4c550837d0272) (w 0x1c4400983c7079a 0x7dc4d541398332 0x269c2c4830e8333 0xbe404f8670836b))) (q (q (w 0x1f74240846d05ca 0x273c0298994813f 0x2f0c04f405384da 0x27e29385e903a2) (w 0xaae06080c30e11 0xb9606980d90e11 0xe5603180690e11 0x77e25781df1579)) (q (w 0xf4e0008471109d 0xf4214cc2450531 0x17fc07543e584c2 0xbe429783a681d7) (w 0x10c61818b4085f3 0x10ee23887e30955 0xd5a215c42b0d2d 0x1e4a21fc57f093e))))) (q (q (q (q (w 0x2aa2224c795000e 0x298c561444f862a 0xd6e20c835a88af 0xc721b5c36b0c5d) (w 0x85415e867105de 0x1ad42f4862f08aa 0x16c401e42bd8d9e 0xc761138432807b)) (q (w 0x294019804d0de5 0x161422b83b48067 0x1fc4059860b0c22 0x9842e985b109fa) (w 0x34c37943b585ee 0x7e4051443381b2 0x17441cb40a3859a 0x101e2dc8406872f))) (q (q (w 0x115e2f283a51399 0x58426482031219 0x116628585c90966 0x64409882270571) (w 0xb3452641318bca 0x89c05589b6844f 0x26da055c5c90152 0xb4416a8a4d014a)) (q (w 0x12cc2f280ab0b5a 0x1f0a055c5c904da 0x11640f2422785e2 0xb36055801d0322) (w 0xae42d686350639 0x172413680a50152 0xb3427587e10812 0xa4a052c5e50966)))) (q (q (q (w 0x17240b084c90406 0x79406d81308153 0x7405580a50152 0xf3200ec26d0966) (w 0x78c277841d032a 0x9b425985e50472 0x12cc22b40a5803a 0x36e11c837e8157)) (q (w 0x13ac2748135032a 0x4d600e84b30bca 0xcdc056868d0451 0x29451485f70abe) (w 0x172413684b3160e 0x115c54040a5826a 0xf242a286230992 0x179447c85ad0702))) (q (q (w 0x742e4826d0966 0x115c1be40a5814a 0x58405484cd0076 0x742e4826d0966) (w 0xdfc1e6841c8077 0x7425985e50156 0x12cc11c803b014a 0x1f8402a80da8077)) (q (w 0x12cc01d81910262 0x76009801d04da 0x7201dc1390e0d 0x584486401d8a16) (w 0x2962e4808f0cde 0x1de2054c0d9135d 0x205a055c7770002 0x1fe43ca80ad928e))))))))) (q (q (q (q (q (q (q (q (w 0xff422688c881b7 0x1964316820d0ad2 0x180451085cd06a2 0x21a42f482bf07ce) (w 0x158a098c5b105d6 0xf7c338413584e6 0xd641a986110416 0x126a0b0cb01146a)) (q (w 0x1820f1c3c50792 0x9c409c406181aa 0xa2c2e48165051e 0xa940b882a68417) (w 0xd440f6860882e3 0xcec14e41ed85de 0xd60918034841b 0x232a09ec5df0279))) (q (q (w 0xc9407442298b7a 0x8e62ec8af281d3 0x292149c5d907f1 0x16ec27340a58652) (w 0x84e2ef8212853b 0x8ca15cc5150781 0x4c04642338a2e 0xb362ef834e811b)) (q (w 0x8d2110c5bd0441 0x175c06241cf839e 0x27e281809e818b 0x42a11ac5cd081d) (w 0x73c5ce410b8bae 0x39655f80e4839f 0xaf2065c5df0195 0x28c40b042bd94ea)))) (q (q (q (w 0x29e08d80a682c3 0xb463c385091095 0xb1411085251691 0xb561758385086a) (w 0x10dc21c8a310835 0x60628a8180863b 0x159c14e86f91549 0x16d421283b908d2)) (q (w 0xcee1a68454864b 0xcda06ec33701b9 0x2bfc18e434d8026 0xc9425d8aa4869f) (w 0x16d40038469053a 0x5600a803a864b 0x5ce51681730b21 0xbd401e81f111a9))) (q (q (w 0x113430541f18b62 0x43fe437d8bd6 0xe0652c81a486ff 0xee628583930999) (w 0x1ffa1e0c0c30515 0x10521e4c80f0002 0xfcc0d343cd87c2 0x95403941a787ea)) (q (w 0x13d410680e702b6 0xf9e1f5809a80e7 0x20921f5c4ff1381 0x1a1fcc0b10a3e) (w 0x2b3c41243fd9312 0xf6c1fd44098fa6 0x253c21b88db0176 0x210c596872d08e6))))) (q (q (q (q (w 0x121c2da83f9084a 0x102424583fd096a 0x75a204c7d3104a 0xff420481d7801e) (w 0xfe40eb43fd87f2 0xff412980071312 0x75e00382d107f2 0x16dc46a80ff10fd)) (q (w 0x186090806085a3 0x260a1fcc595155d 0x75c40b43fd8b32 0x11cc4034409900e) (w 0xc161828afc881f 0xf0c5be8673019d 0x10562c784270852 0x15d220dc4790f45))) (q (q (w 0x27a01fc4a3007e 0x175c26c441d8b9a 0xa6e14d8448886b 0x10de0f288f911d1) (w 0x2ea2226c5f70c91 0x5842554455891a 0x181a0b0c47905e2 0x116623a84a307be)) (q (w 0xb0a20dc38b0835 0x122c25142c38b1e 0x1e5c3d0845d8826 0x1e5c1c587a308f2) (w 0x106e20d879688bf 0x46c5d4848702c1 0xe2c3d185b10f1e 0x58222fc45f0f2e)))) (q (q (q (w 0x2b9c3c944618236 0xe2c3d185b101c6 0x118e14d80750836 0x10e44b080b1001d) (w 0xa6c3c98449084a 0x106c1c587a30b62 0x1e3409184630056 0x582007c79508be)) (q (w 0xae1be84ab07e6 0x1dc5c580c10e11 0x26404d810700fe 0x1d2c11583610a46) (w 0x221c020802880ef 0x4ec38481ab0872 0xa3407485090162 0x8b43bc828f0fb2))) (q (q (w 0x1b0c1b4837704de 0xd9c209807100ee 0x1d2c2e38303102a 0x2b3c3e285b51022) (w 0x1c942518411022a 0x202c23984a70232 0xbcc1fa8b7c8053 0xf6c3f888590c56)) (q (w 0x23d44438587084e 0x11cc25185cd017a 0x994284835e8137 0x8b412a84130ef2) (w 0x10403f8099102a 0x10e4443870907b6 0x204405880c10186 0x3a603884110b6a)))))) (q (q (q (q (q (w 0x2052083c9650cdd 0xa2c0b2880d0086 0x3a45c588bb020e 0x8ac208880b00e2) (w 0x1c9401484090e96 0x128c3e281150232 0x202c2398acf094e 0x1b0c13780ea8053)) (q (w 0x10c265880c81d3 0x25403d80c3006e 0xd9421880810812 0x48c33783010606) (w 0xde40a874b0456 0x2e2c080815f1175 0x1041c480888103 0x1c2421484150586))) (q (q (w 0x3040618439110e 0x18041d780810162 0xcbc40c864503ce 0x3a418683330a46) (w 0x20443d68a93006e 0x1c43a5822b0fb6 0x48c3fc880b0b6a 0x100c2044081902a)) (q (w 0x1b0c1bb880d03c2 0x202c3fc874b0416 0xda008c0c30022 0xeb421183b108e6) (w 0x1c43a5822b020e 0xde091880b0ff2 0xf04008815f0a45 0x463a58815006e)))) (q (q (q (w 0xde08884850051 0xeb41d880810735 0x191404a80790842 0xcac1b0852300ee) (w 0x11cc03f80370666 0x22ec5c580c10e12 0x1c43fc880b0022 0x463a5822b0246)) (q (w 0x3a01bc16f0701 0xc0c00740778cde 0x2061f0890680f3 0x2262f085fb0c75) (w 0x12624684d90091 0x201204ac0d10075 0xf8c29b40eb8002 0x8841d384bd0203))) (q (q (w 0x161c05f817f0592 0x984238814b0ca6 0x212c17b884b100a 0xa9c107817c820f) (w 0x5be13085d310ca 0x41c0bec0eb1029 0x46452441079046 0x129c47b87e307e2)) (q (w 0x212c23883250946 0x46439541e181d6 0x2c441180c71716 0x162426980f483cf) (w 0x3e4395814b00e6 0x41c0078119016a 0x16c4217802f000e 0x212c238842502fe))))) (q (q (q (q (w 0x10bc0f3882301d6 0x3ac42581230b62 0x3d2039c823102a 0x141c25d800901e2) (w 0xc7434780c909f2 0x1cc21d86cf0da6 0x10bc01781e10916 0x1fbc41f832502fe)) (q (w 0x212c41184710b62 0x2054212800701d6 0x94c01a80948013 0x1ce1458159006b) (w 0x12aa004c0091009 0x279c14540c987e6 0x3d61818a3f10ee 0x201207cc0750479))) (q (q (w 0x9d401d41078642 0x2944d6800683c3 0x6cc1b688050f0a 0x3ac32289c70cde) (w 0x6ce4e78013102a 0x3ac00781071095 0x48c06b88150366 0x6ce1068006820f)) (q (w 0x1ee20f3c0eb1095 0xf2004c009020e 0x173c407403d85ee 0xc843fc41078ba2) (w 0x13c02682ae841b 0x13e2168204809b 0x202a0afc15f0781 0xdfc40642058796)))) (q (q (q (w 0x8ae2c482be841f 0x5c211ec32d0609 0x1f8c3384171818e 0x5861be816084cb) (w 0x33209bc487026d 0x32a066c5270b72 0x11c07240cb8412 0x864471828301cb)) (q (w 0x170c13083150bb2 0xa9407282a28413 0xc4c16b40e584c2 0x84c0864219862a) (w 0x50c1308abf006e 0xe8c19c410d8bbe 0x289c4bd83a68537 0x1e1a151c4710a4e))) (q (q (w 0x1f12153c77105e2 0x7ec03d42bf85e2 0x5203dc099012e 0x1f1200ac01f0036) (w 0x2cc200dc7c30002 0x175419d401f85d6 0x2660bb8298812f 0x19445d585330da5)) (q (w 0x17ac05980b910e6 0xc3c3f883a70b0e 0x16c413082f70592 0xc3c1f8895283f7) (w 0xa662e982f703f6 0xf6407888731025 0x172426386230a4a 0x2d405d85030966))))))) (q (q (q (q (q (q (w 0x147c3c281b3050e 0xc840bf800f070a 0x1c21281d709ea 0x1ddc23987790156) (w 0x2ac23c87868177 0x3c190877681e3 0x14607e878700a2 0x161c05c89010889)) (q (w 0xbdc12f830f0502 0x1e1c007841f0b62 0x121405589db01ae 0x1744078876f00a2) (w 0x126405040518ef2 0x1e2405d80508143 0x1c3bc40518ef6 0x9c400740b98eee))) (q (q (w 0x22d445b83c88177 0x1c8a078c30d06c2 0x3c41bb8271944a 0x4181807316da) (w 0x218a078c205091a 0x1a141408083018e 0x1c8c1bb825505b2 0x43a380b1144a)) (q (w 0x1d4102848d0c42 0x20e00783a10246 0x1eac2168129064d 0x110c22288630d72) (w 0xd406380d70046 0xd624685d104a6 0x1eac1e4850f00cd 0x20c186832b116a)))) (q (q (q (w 0x123400080f1006a 0x13f41214035840a 0x3c60a9800e8107 0x3a0a9c28d001d) (w 0xa3c00742538522 0xa3e17d800e851b 0x3a148c301001d 0x304007428b8516)) (q (w 0x30e061800e8183 0x3a161c5c7001d 0x56400742d78b92 0x9b6136800e82b3) (w 0x3a137c26f001d 0x594007415b82b6 0x5ae13c816a82cb 0x3a17dc307001d))) (q (q (w 0x1a0c0074301921a 0xc164e7800e8607 0x3a183c997001d 0x1c4c007431d93b6) (w 0xcbe346800e864f 0x3a19cc9a3001d 0x2a2c007433b9352 0xd9643b800e86c3)) (q (w 0x3a1bbcab1001d 0x2db4007437d8b3a 0xe265ae800e8703 0x3a1c5c741001d) (w 0x67c007439b89e2 0x10e021800e833f 0x3a08fc11f001d 0x2bc00740938126))))) (q (q (q (q (w 0xe86330800e815f 0x3a029c053001d 0x9e40c040a5814a 0x36e13c80da8303) (w 0x3a105c20b001d 0xfe4007401d803a 0xe8e1fe800e84f3 0x3a1d6c3c1001d)) (q (w 0xa4007407380e6 0xaae155800e8053 0x3a008c011001d 0x57c00740e981d2) (w 0x3e607c800e82bf 0x3a07ac0f5001d 0x12cc1dc400f8546 0xebe13080da8547))) (q (q (w 0x4261b8810901c5 0x1784320844d0c79 0x7ee23c81fa86e3 0x7ec24582990945) (w 0x2afc23c830f0a36 0x9bc2d641fb85ee 0x123411f42998bfa 0x14bc0db8150847f)) (q (w 0x226c59b41518a4e 0x6de08d86cf163a 0x20221d8c0090fa1 0x201402c813f006a) (w 0xd63fc80790e8e 0x31c094802300bd 0x2e2c12f80bb0de6 0x1fe409e828d00c2)))) (q (q (q (w 0x2dac210807a80b3 0xc3408880e903c6 0x1fc2c1816d0612 0x30c1c0886b074a) (w 0x18843a3807100b2 0x1ffc03c82c30246 0x9c401a877706ba 0xedc1bb4059900a)) (q (w 0x16431088070c8a 0x1fe43fd848d0ff6 0x28dc018825680b3 0x17e29389e3019a) (w 0x75a03dc2f70441 0x168c12940cd8002 0x190c11e40e98b26 0x75e2e18362827f))) (q (q (w 0x10e444383e30829 0x8f6238880a83c7 0x205212bc2e50609 0xb5416342718832) (w 0xb56238890505d6 0x1fe2172c5271455 0x1dc3f88305817a 0x2382184c74b05b2)) (q (w 0x8562e98211042a 0xebc1c58aad1019 0x1b7440587250832 0xc241b4822d04aa) (w 0x60c40b8333102a 0x1032184c8190e96 0x1fe440680430162 0xb643a580f908f2)))))) (q (q (q (q (q (w 0x17b40b7435d9016 0x52c05b80bf0592 0x38c3fc80c7047a 0xd7413087f10162) (w 0x20440368075101e 0x5be40582d90fb6 0xe9c2f68527029d 0xda20a7c30f0592)) (q (w 0x7540ee824d02de 0x1d2c0c188170612 0x5be40c8333102a 0x140c40683af01f1) (w 0x1d2c0c1881502de 0x1acc18f416f9032 0x1804056418383a6 0x422056c7f904c2))) (q (q (w 0x5dc05882a9018e 0xb6404e880f0fe2 0x2b440b864306da 0x174c3a588150a12) (w 0x5bc3bc88190666 0x2d418f80ce815b 0x74c14286b30ff2 0xbe451b85890d36)) (q (w 0x205c40584790c16 0xb6403b8079040e 0x20542e983451022 0x2cd2084c74b015a) (w 0x12cc02a828d04de 0x203202ac20b05ae 0x38c407805505ca 0x69402d816d02ee)))) (q (q (q (w 0x7dc40588170356 0xa2c321822d0276 0x42402ac36d06d2 0x205428483330162) (w 0x1de440c874b015a 0xccc02a405b82de 0x1de43a588150a12 0x161c4a787f880ab)) (q (w 0x205c40584790c16 0x15602a82d900f2 0xb6403c814b102d 0xf3449d81a08213) (w 0x8b440b82ad06be 0x4241b683690c86 0x253c44385870852 0x1fe4014880b08e6))) (q (q (w 0x16c02a82ab0082 0x142419987db1022 0x1de440c80ad102a 0x16d43fc405582de) (w 0x2ec146405580aa 0x2bc15f881680b7 0x202a056c39b072a 0x121401440af8ade)) (q (w 0x1c94090807f0222 0x17dc40a8509015e 0x30c45d87f905ae 0xd1415f88170556) (w 0x5b428081a4815f 0xc04157880f0276 0x206418a87ad0742 0xb6416b830d015e))))) (q (q (q (q (w 0x202a057c0c31176 0x2bc1ab81098236 0x5be13884aa815f 0x38c405811508e6) (w 0x1c2403080650e4a 0xa340b280bb1176 0x1fe416b80af0516 0x91440a40af85b2)) (q (w 0x2b43bc40af815e 0xd62056c345015e 0x14440e240af8212 0x56c05680af045a) (w 0x2052057c39b072a 0x2bc3bc80ad13e2 0x443e240ad8212 0x4640b740ad815a))) (q (q (w 0x1c943fc880b08e6 0x122c0b040ad815a 0x1de43bd82a7094e 0x11e40da40af8b62) (w 0x119c0b3410985ee 0x59e20c8a8482c3 0xaf20b7c3bb0995 0x16c430341a188b2)) (q (w 0x6ae0e78358834b 0x1102052c0a5055d 0x122c2a5839912ba 0x12342a486b8836b) (w 0x1dcc057878683a7 0x2be3bd87710236 0x18b20eec78708f2 0xfcc5d4420b842a)))) (q (q (q (w 0x182c2f584ab08c2 0x2eb2138c479042b 0x7a446a404b8096 0x7442b2862a83d3) (w 0x17a405c877b08e2 0x1e142e680ab0f0e 0x1dea05cc77700a2 0x2e605c80ab03ba)) (q (w 0x12342388051015d 0x33405580b90ef6 0x2192028c7770ef2 0xd3a023c8e1008e) (w 0x2ae06685bb084a 0xb1416384bd0441 0x2c5a057c47105d6 0x176410540b98162))) (q (q (w 0xc5c5ca41d18636 0x22444d083dd04b2 0x7762f488fd0a92 0x69c2a984930801) (w 0x47e08f8050834f 0x103a105c3150261 0x440c422188f2 0x59c39142859012)) (q (w 0x5fc2c381a4854f 0x1c8c00087248553 0xf141e78482857b 0x13842a381ca857f) (w 0x43c2c687ad02f2 0x1f6c40882810fe2 0xf24342820705b2 0x14243a5809d020e)))))))) (q (q (q (q (q (q (q (w 0x27618285b7102a 0x1eb41e4838309c1 0x18f407e80890a8e 0x21c41f481c90906) (w 0xb842e2824b147e 0x162c21481411746 0x85c16581d70b02 0x1f6c4088473129e)) (q (w 0x202c321819d0e96 0x205428487f9013a 0x1fe2044c7f9017a 0x1c9420c809d93ee) (w 0x205408a880b024e 0x11e4021410f8f8a 0x1f412b88170186 0x205402a87ad1016))) (q (q (w 0x1f14056880d0c42 0x272087c819021e 0x4439284190232 0x142008c80b102a) (w 0x1e4146409d838a 0xfa451f41798586 0x716161807906ca 0x72e2cb85a90519)) (q (w 0x94a0adc15b00a1 0x57a10bc0c10176 0x2ec0bc415f8522 0x5941d642538182) (w 0x95e24289ea82cb 0x9aa02dc0c100b5 0x48c01d826b81aa 0x1fec42988088503)))) (q (q (q (w 0x2ad418682ff000e 0xeac1d983690c9a 0x102416b80e3141a 0x5c129805b01a2) (w 0xa2c00881230502 0x5e03981cb0126 0x414280590779 0x48c1b680110c8a)) (q (w 0xc1c29180e301ae 0x4cc091801702be 0x169c14640178516 0x88402140d18b2a) (w 0x57e3fd87fd100a 0x57c0038073050d 0xb5c0bc84090022 0x92c56c4179851a))) (q (q (w 0x1c0af40f581ea 0x35401d8165135a 0x2ec00880ed10ea 0x24bc2cd80f50812) (w 0x87402880d10126 0x1b0c03981f704b6 0x5e4137828b0266 0x2b82049c333028a)) (q (w 0xccc0a286c303ee 0x9bc145813300e6 0x5e00b809302f2 0x3e403680e7000d) (w 0x4c14782910022 0x1ce284800680db 0xd141d8806d00a2 0x5d2036c0170022))))) (q (q (q (q (w 0x1fec23c83a708ba 0x4400485b1157e 0x81c03c840905b2 0x1b400b874700ee) (w 0x1b60d98808802f 0x24e27f80070021 0xda405dc22d0351 0x21d4088845b059e)) (q (w 0x59c391807f0346 0x11e40bb81230666 0x24c3fd87ab10d6 0x14c02084ff0022) (w 0x5c06180c10272 0xdf4070830280ff 0x71415f81c90c6e 0x1e432183650bee))) (q (q (w 0x4c269807f0812 0x1eaa03fc051002e 0x1234121409380b2 0x1b400387fb0126) (w 0x4426984ff00fe 0x1404003406d80a2 0xd1403683b080ff 0x24e27e800680db)) (q (w 0x1eaa068c0090022 0xbe4029805f0256 0x13dc257809f1012 0x1ff411084090b72) (w 0x3443fd8801006a 0x67407c80090272 0x3040618abf00da 0x442ed8013002e)))) (q (q (q (w 0x3343988016806b 0x142029c011084a 0x9b4054405f80c6 0x1dc05d814480c7) (w 0x5b40c983330346 0x1c8c1bb85830c8a 0x1043a3850902ce 0xe9403280630f56)) (q (w 0x180400887ff0702 0x14c3fd8479006a 0xa9a008c01701be 0x4402888b704aa) (w 0xd43ff838108f2 0x4600b80530ff6 0x17dc0e283030645 0x1e402c88090c86))) (q (q (w 0x1d1c008840906c2 0xd43ff80630f56 0x48c00b80530702 0x1012008c053100a) (w 0x704028401785ee 0xde01b82d0806b 0xae2020c0cb11c1 0x2714204405387be)) (q (w 0xc7441387fb040a 0x17dc19a40598236 0x196066880080c7 0x51a036c9990199) (w 0x146c0c040798bb2 0x2a62de81ac813f 0x33205dca990199 0x174c02340c195fe)))))) (q (q (q (q (q (w 0x32e19280cc808f 0x862068c5171191 0x176c0da40d58a2e 0x3b628a815081c3) (w 0x69a035c5e900d5 0x50400240f58732 0x3e61288050800b 0x142088c15500a1)) (q (w 0x93402840f181e2 0x4e612a80508267 0x1420a0c50d00a1 0x143c02841458a22) (w 0x1be0378050828f 0x14203ac07500a1 0x564028406980d2 0x5560c2805082a3))) (q (q (w 0x1420acc18700a1 0x634028415f8312 0x55e0ab805082cb 0x1420aec15d00a1) (w 0x62c02841758372 0x6060de805082f3 0x1420c2c1bb00a1 0x6fc02841878386)) (q (w 0x6262ea81dc80a3 0x1332024c5d70091 0xf420c5c2d702b6 0xb64146418d8456) (w 0x6762da83ee8327 0x23a0d1c0750069 0x23e01a8b750222 0x69e1a0855f06e1)))) (q (q (q (w 0x6a60aa821b055d 0x820d6c4710589 0x2652010c15d0726 0x16a40bd41b382ca) (w 0x31c15782b5061a 0x42e2f281650216 0x1b5a088c1110309 0x107c0b685a71366)) (q (w 0x5ee19685e316ae 0x36606c817916ad 0x5ac0f28273011d 0x61c01a80f90266) (w 0xa2a047c14702ca 0xd2061c0c302a2 0x61a0a8c09d03ea 0x4d615782b5026a))) (q (q (w 0x9cc157815503c9 0x1fea0b5c6a9066e 0x11fc05541b5800e 0x13e42f480cb01ea) (w 0x1fec102882509fa 0x56c1c440ab836a 0x6e60ae803481eb 0x5943ef8a450261)) (q (w 0x35c15a41bb903a 0x20740b285e504da 0x5941aa41bd8156 0x6ec3e3881d037f) (w 0x81441280ab037a 0x4c419587c68377 0xad4186826d037b 0x81441287df055e))))) (q (q (q (q (w 0x6d20e0c81d0bca 0x7440d81c38a0e 0x716055881d0376 0xa8a0ddc1c30375) (w 0x166c13a870f02c6 0x65402b81bb1036 0x2ac40e80d70382 0xacc18681bc80af)) (q (w 0x17943ef80d700ae 0x81441280ab103a 0x76c1884057838a 0x17a411c831905c6) (w 0xbc4035416384c2 0x5cc1e182670d3a 0xc5444681ed0922 0x207c3ef80110f8e))) (q (q (w 0x17a406080ab096a 0x1ebc3fd8425086a 0x20942d885d100ae 0x58c0b44173840a) (w 0x7c40e880f304d2 0x1fec212843502e6 0x17a440f87df096a 0x174402b87af0156)) (q (w 0xdaa0b1c205104a 0x17a42998527172a 0x207c01e869d0e06 0x7440f881631036) (w 0x2ac3ef85d10bd2 0x15c3d78205104a 0x10d421287fa807b 0xf61028825007a)))) (q (q (q (w 0x124c0ed80470621 0xf411c831905c6 0x17a440f87df04c2 0x81441280570f5e) (w 0x8d429980d0807b 0x16c40e682df0cca 0x8ca068c5e9089e 0x7b4227823500d6)) (q (w 0xbc418a85b10bd2 0x2234248849301a2 0x206c01e80110f8e 0x2ac02b87af02c6) (w 0x20942e887df0bd2 0xb04003403d840a 0x9b414687fb05ae 0x31c03780e280af))) (q (q (w 0x45c52a822f0e4e 0x1ae1a98351022a 0x15c3d7831305e2 0x1fea02bc205104a) (w 0xea2036c0b100da 0x1aa055c03d052e 0xb6405587af0626 0x76202bc06d00ae)) (q (w 0xd440ed8ac10082 0xc4c1308087008e 0x8dc41140418ba2 0xec03480e280d7) (w 0x5e412f82750172 0xc3406b82af10fa 0x1ac47d8351022a 0xd0c0da406b85d6))))))) (q (q (q (w 0x1043d7806b010f 0x1f7c3e3805705d6 0x81441285b1103e 0x42020c03d104e) (w 0x10410288250642 0x1cc3fd40418ff6 0x1ae13a841e80af 0xec07c80690221)) (q (w 0x16a42d58275086e 0x6cc06c81650b36 0x2e658980e28157 0x21fa068c205104a) (w 0x342018c031005e 0x1d400880c70246 0x52411481828223 0x5040dc41158a4e))) (q (w 0x34457281151036 0x208c1a2881f0246 0xa940088205104a 0x98402085d10222) (w 0x34603a8011007a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16979255381),(1,77380661434359820144066734),(2,2150150837085366486082543937691666),(3,6980034645),(4,1581168),(5,76775866388575340004229286),(6,15435898976),(7,366468034729768109083302993972),(8,1581108),(9,163),(10,14631420108),(11,68726725287989),(12,572010483352567863),(13,16980115520),(14,127008962437172),(15,562985691240636436),(16,76170886956377526894633000),(18,1148544910854865062),(20,51682818564148),(21,2535588431865529432613399273373728),(24,37936842579973),(25,83023128240212),(26,1044926384022028328),(27,19608263130756973679159397487015657478),(28,508942495712141344),(29,9798992004),(30,8523612247),(31,42374213577169033840686215347518963760),(32,6443163695),(33,5460799257900634308660),(35,34088551882759),(36,2576175536713881281387383289954380),(37,262464748901864310168371920935),(38,104465886683271),(39,262474421489161487049996951556),(40,8560081975006121230376),(41,37480722248666069948809260),(42,869282697469149239),(43,62128850133033),(44,100609676443681),(45,134153036259380),(47,9195020328),(48,9933299847),(49,9445881522748867059900),(50,8322375767),(51,70126220505421030774784055),(52,9195003944),(53,1148524020133707923),(54,10000007255),(55,9731907624),(57,62128246136873),(58,1122344),(59,869298643609600052),(60,571987392802971689),(61,68725651185700),(62,1148557006153900192),(63,56630687997993),(64,563017031415865413),(65,6752080350259691896919),(66,633902378359595182180152098990),(67,6443163689),(68,9408978994406239936553),(69,571992889958408224),(70,9445881505701604622486),(71,571997214042831181119618457640),(72,122105677222655503324528672),(73,62129319895125),(74,10134536324),(75,38388006931717495716503634),(76,4169428067157797052452),(77,314468810091798112895806922805),(78,1044931881580167208),(79,105561505751093),(80,9408771827179080302737),(81,105016045478050),(82,69218124440399974285623348),(83,2576145826152753951302651254153257),(84,68723436593188),(85,77077544265490008775082024),(86,15368634420),(87,4612140935321771057205),(92,5903633718306341838901),(93,436900846740611104),(96,67076048461901),(97,103363018915880),(98,70126220757660545743331415),(100,436901396831920160),(101,61578758774869),(102,8322211925),(103,84024698282161779601981458),(104,69822587273607607266762792),(106,274853519207739438184538759212),(108,1148524020133584936),(109,138544236896306),(110,77078097640790622163222690),(112,4169432591650964299855),(114,35666484901452295575085077),(115,15436906601),(116,135800693096500),(117,16979460183),(118,309519165997400627436425879556),(119,140200551743650),(120,95118829191208),(121,391858251249393671),(122,1031424929914322984),(123,1819512527936528430),(124,106114751766568),(126,1148557008100139191),(127,32038969464754120205443078),(128,4132561619850535206916),(129,102266125434927),(130,279808000370424893023302664236),(131,1884279),(132,68725986730004),(133,69822218163097842706210856),(134,32040371597466399528099881),(135,69275004436532),(137,1143983580423823413),(142,563003285440184340),(143,1031427681042202664),(146,53332018733109),(148,423386197420032007),(149,4169432591651031146543),(150,572010484829167648),(151,572010484829118496),(152,38388006918186353922916405),(153,106114751782952),(154,609136623778200762978118205480),(155,531478088451285014),(156,106114751537192),(158,51682885427219),(159,9408979022450968158381),(160,128108608659496),(162,15638241320),(163,15638257704),(165,563017030140862524),(166,105015642783906),(167,170159960956072910758540519196124294455300),(168,70126183859667699789512744),(169,1098981675118133300),(170,100617059360808),(171,125905692565544),(172,96218475716648),(173,125905154768936),(174,125905155432488),(175,127005338427432),(176,262472608211071987804788867116),(178,127005875298344),(179,62128917282833),(181,9408663730892552978472),(183,70126147029229946415054908),(184,727954384403385052689401708550),(186,128104178720808),(188,100616522227752),(189,77380661164109202516140133),(190,2072688),(191,563000536661114948),(192,1044931881714614312),(194,792724804889280552),(195,1044931881714384936),(196,21104030021522241120941442157502808129),(197,8560320698773867495464),(198,563009331411722276),(199,508966138500735024),(201,1098976175545884724),(203,1148557009174118593),(204,9003042556542897758381),(205,1035927981531652230),(206,50583239294995),(207,125906363392052),(208,1416267481563275586003856790237101527988150326),(209,127554490236968),(210,68727664902236),(211,1148544913472225455),(212,824256050333138984),(213,152464114477142015958780054190553467142176),(214,4612172460519162650677),(215,468430991934283783),(216,851262250974355506),(217,9408879915220948369448),(218,6980108375),(219,21103644608691097889752363336064270377),(223,127006546518056),(227,3136266277794537988117),(231,18611342099260499994968268333807779889),(233,4685981958111478079510),(235,414377898989232148),(239,35667149065325183559393312),(240,100617327526020),(241,11601985148189886352928340442184709374491052310548),(242,102266259734690),(243,8322416727),(244,4279914871318385139757),(249,4169459613796068098093),(253,4612122915423690072104),(255,14942159966418610733060),(258,2072672),(260,38386567995586860485615652),(261,38388006918186353922859061),(262,8389312565),(263,16980410468),(265,391843407506776071),(266,309520072249196610724464918560),(267,134151425646644),(272,16912228445),(273,869299194304921649),(275,105561505562685),(280,631419546256333135290557579426),(284,69825297080375),(285,138546250604636),(286,68725718564949),(287,38387564205356127261220902),(289,55313042229327946379411543),(293,9408979014204631015586),(295,869296994543485073),(299,122610378350672),(300,572022031244599355),(302,32947065962167475334619174),(306,20771337592412197324946041076980236332),(309,10738630791),(310,12282388532),(311,12550823988),(312,37783211944467714426765344),(315,8523265057398753345686),(316,137999716352052),(318,55528894382085),(322,17047724158),(324,1823994136525709318),(325,103365100077108),(326,1098981675118002228),(329,69826370822199),(330,463901001410486280),(332,77078097897519442973646900),(333,140203236384913),(334,68726725238869),(336,3763487110841554223108),(337,1099005318040682629),(340,563009333223923780),(341,81922609561652),(342,508963938873499696),(343,104465886920854),(344,116011228913830),(347,17114259622),(349,4686035998007666155573),(350,16979722256),(353,16980549684),(356,563000534513369133),(357,414377898519330836),(358,15089860038491833032708),(360,32038969437732522441342982),(361,69822476669742844266422359),(362,70126146709437536547643445),(363,16443547700),(374,4353895502397200211990),(381,139100905906228),(384,1098981675453677620),(389,53332421566496),(398,17114259508),(400,8389304373),(403,1153060604707446836),(407,1139514621251829812),(408,9408978994412750389408),(412,124807187562548),(413,124805576818740),(414,9445881510650816422063),(419,124807321936022),(421,14905446628855638204448),(422,140200551833772),(426,12953510054),(429,62128917225489),(431,468412297619251205),(435,62128917299277),(439,2292174755704676234238833056997408),(441,126456722956352),(442,125357211328576),(444,571992890830880815),(445,508960088569380905),(447,139103522553943),(449,2150098843603716459575852614696964),(452,1031424930988851252),(454,134702926586022),(455,1459221259950268420),(459,2080887),(462,30240126844950),(463,807172572984498698003656917070),(465,116009483796532),(467,68726725247036),(472,917568),(474,309519165776192828636427362344),(478,16980033590),(479,105560096284736),(483,923326993851793540),(484,16980426854),(489,9371513496330056687701),(490,1135037413594800300),(491,562985691710398512),(498,562985691240636452),(499,66800826302577616448790664),(501,4685981960860659482665),(502,1148557008569901229),(509,32040223973969267557703684),(511,436895896656183316),(515,563009333828001883),(516,2064508),(517,563009333559468052),(522,172883050658922936315089959724831226650668),(523,436895898266763281),(526,4686036006805168758850),(527,1148524020133937302),(533,160631556221817937996669470358062225539116),(537,100615448461396),(539,5172618633494152180603390147264674),(542,522470888793735188),(543,38387453493360987906490416),(545,51682885550102),(552,522469789684899860),(554,572025878663061569),(555,1044962122311065735),(558,508960090381541455),(613,1062977070777794724),(642,4169419053361002782758),(655,53332153114644),(660,35063018201414797586178116),(673,56631627399206),(695,626473226744648405331644784657),(722,77380587570812985120686244),(735,468429892288651341),(785,76171329691790631067287748),(792,31435797989182994966487072),(807,1769950938648330244),(814,138553766846531),(817,3318025),(834,1139516821281816738),(863,3318085),(865,7121298999747663904913),(869,3318087),(891,508942496182009897),(902,1035908187637710950),(938,69827377766453),(946,563000536661000252),(1016,32989040254996),(1077,10134519892),(1084,508967237945262128),(1087,30240126828564),(1089,140754602696880),(1091,50583239688212),(1101,35737148137504),(1102,1148522370866495638),(1107,122602056712224),(1112,572022030372397118),(1114,572019281996005438),(1117,10134519894),(1120,571992890495352870),(1130,522450545815232548),(1137,571992890495377446),(1141,3837377660034230853670),(1143,572010484829167686),(1146,53332018872373),(1149,562985691106377760),(1154,4612100396326712680468),(1156,53330676531248),(1162,35667370430758767011749926),(1166,563013731270418492),(1181,563017031214735452),(1184,53332153114677),(1186,46733271162933),(1191,53332018872340),(1211,139653278580841),(1215,125356540239926),(1219,563012080190865453),(1222,1040435979809603759),(1229,2064501),(1231,51682885672982),(1235,32988906012692),(1238,15301681193),(1256,79170474745897),(1266,508960089911697440),(1272,508942496047636512),(1276,1135012665455452224),(1279,522470889196527684),(1280,69825498669088),(1281,572010485097603104),(1292,9408979023552426025150),(1297,572025879736918076),(1298,62128917299217),(1299,37783101295547713162223652),(1306,563013731270271035),(1334,35667149065323536439697440),(1338,69826908086366),(1339,69825297129531),(1350,68727060570129),(1353,1491063),(1361,38085074311363111413989420),(1363,122408425186410819356295234),(1372,4686035998007800373303),(1375,67),(1376,463906499438460975),(1383,53332622876737),(1385,62128917159968),(1389,88517196365909),(1390,4169450606599229276177),(1405,262474118076930293647676858374),(1415,5704802357),(1419,35737685082132),(1422,53330676531260),(1433,671100120179580978),(1438,571992890830938160),(1441,9335097462319832506541),(1466,1040435979809603750),(1474,140750441922748),(1476,12752183462),(1477,87970997764241),(1483,53332622811168),(1492,68725987065921),(1496,262470492037476332790507159556),(1501,77380661434355422500454590),(1502,17047535735),(1505,38387896309805347112812623)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2720568 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xe7406381230171 0x209403a80d102da 0x208c02b8011040a 0x111c1fb84448173) (w 0x16a40a384ea81a3 0x2ac0d981650abe 0x1ebc04380ab8bc2 0xf4413874f0172)) (q (w 0x1aa006c1b5001a 0x85c01d406b81a6 0x2e602f806902ea 0xf5a069c5e301b9) (w 0x14bc05483e51546 0x15b40da40a9831a 0xf440f818d0152 0x81441288230082))) (q (q (w 0x272054c00d0f8e 0x1c9c037822d028a 0x343e388230492 0x206c04380a90276) (w 0xb407d814e81bb 0x10440f8261003e 0x208c04380a905d6 0x81441280dd11f6)) (q (w 0x18ea00fc00d0f8e 0x7542d38165010a 0x35c0b5889d055e 0xc3400f87af0bc6) (w 0x1d3c04380dd07ae 0x20943e3803d104e 0x7e00682050c92 0x1c9c0c280610335)))) (q (q (q (w 0x132454681410172 0xb5c0ea81f90406 0x56c145833b0712 0x61405c81808083) (w 0x79431c821f044a 0xcec14c804101de 0x56c1d180e904f2 0x209401e88270e9e)) (q (w 0x1b410286491046 0x7c16b800d0f8e 0x3641180571036 0x208c00685030369) (w 0x7e09a8034801b 0xf60a180bd07fd 0x272020c1771229 0xc0202bc1fd0402))) (q (q (w 0x1b616182fb01e2 0x202a042c3bf0f85 0x1c3d64087801a 0x89c10a40a98f56) (w 0x2e608d87d708f2 0x201c3eb82210769 0x2ec238802a81bb 0x494043402b819a)) (q (w 0x3a619084088177 0x3a2077c4fd1029 0x5aa078c0bb0036 0x2740ab815d0866) (w 0x46c1748359045a 0x3ee0a280750026 0x46c0488289162d 0x1eac1308ac1035e))))) (q (q (q (q (w 0x1f5c400880501f6 0x2cca07dc7fd0ffe 0x48455180e304c6 0x904124872301ae) (w 0xba458e835903be 0x200431087ab0236 0x44603a87fb0b6e 0x24458b827d03fd)) (q (w 0x98456081af0236 0x1fec3eb88010222 0x1fec3ff80fb100a 0x2e605c87c281f7) (w 0x41c3e180fb0ff1 0x13f440240fb81e2 0x3c607887ff01f6 0xc7207dc3870a51))) (q (q (w 0x64c1ac411181e2 0x2c42c8856b04be 0x109c2288453073e 0x2441b784ab0d96) (w 0x2044536802908e6 0x3ec054812b0fb6 0xb0c056880d095e 0x1c40580850b6a)) (q (w 0x1c042880b0236 0x3ee058840a8123 0x244204800f0a4e 0x1c40580ad101a) (w 0x1c40780f10222 0x3e0038815020e 0xa740c782650aed 0x11c448e811c8123)))) (q (q (q (w 0x407783c8820f 0x1d941c2816e81df 0x3bc204847f05e2 0x13d407880e702b6) (w 0x3e0078373001e 0x1eaa088c11b0615 0x2b4c088836f063a 0x3c43fd811b01c2)) (q (w 0x1fe43eb88010f86 0x3c3ff880509fa 0x4cc1128186801f 0x17dc12580030c72) (w 0x1c92001c0130c86 0x15602a812706b6 0x24c070c0870152 0x3c004862109fa))) (q (q (w 0x9ac010809481e3 0x147c09180b101c6 0x3c440e83c9101e 0x2560078075028a) (w 0x254073800701c1 0x25600780090c42 0x38640e80931015 0x12c0ab80d30205)) (q (w 0x138426f84cb02da 0x2040d281050a4a 0xe142c3858b084e 0x221c08e82e305ea) (w 0x173c2388297020e 0x102401080b10b6a 0x1ac06c80030076 0x2542f1801300ea)))))) (q (q (q (q (q (w 0x3c00480e1161e 0x514003880f1022 0xcc42428ada8097 0x9ec21c408181fa) (w 0x149c51383a70b0e 0x1c2da823d1276 0x34c040840881a7 0x4c003804b101a)) (q (w 0x3c00480e1012a 0x37c07c816a8097 0x860ae8021013a 0x1d403580d90e1a) (w 0x13f407380ef0026 0x3c004804b09ea 0x1bc04e404b812a 0x12c00840818272))) (q (q (w 0x4ec04e404b801e 0xb6434288d50266 0x92c3218075170a 0x1ffc00987ab01ba) (w 0x5142db800f0012 0xea04ac04b0ff6 0x1ac06c80030042 0x178c0a2801300ea)) (q (w 0x1a12001c00f012a 0x48c441836d0266 0x4c06e86430666 0x12c3fd87ff0012) (w 0x4dc0274021801e 0x31c1b38443088a 0x190c07e817b090a 0x149c00b404f8b9e)))) (q (q (q (w 0x20043fc804f100e 0x1ac06c803b0046 0x3c00480210f56 0x1fec00187fd0ffe) (w 0xe00780110096 0x8c2007c4970029 0x68c0c381f7069a 0x860b2814700ea)) (q (w 0x1f4c01081fb0f4d 0x2ec3e3801b0f8a 0x10da010c0030026 0xe3415885a9027e) (w 0xcb40b281b3067a 0x188402a40238c86 0x202c40a80230f5a 0xc00980cd0812))) (q (q (w 0xaa2010c3210042 0x13242668525070a 0x8e259815b05ae 0xdba025c26f02a5) (w 0x2afc2398acf0192 0x504011404f93ca 0x1b41a68b748047 0xf1a02ac26d02ca)) (q (w 0xcbc00a80c300b6 0x2c40d3829b00c2 0x13c392844b08a2 0x11cc08d8167090a) (w 0xb0c40888150052 0x1f142da8055077a 0xc00980cd0812 0x25fc05440158042))))) (q (q (q (q (w 0x9b40b2802480ab 0x1560118054804b 0x20bc08d8111009d 0x3ec021405b901a) (w 0xaa021c4710a4e 0x16d440a811b05e2 0x8c11d805b0086 0xae23886010b6a)) (q (w 0xac042802306e9 0x11c40128abf00aa 0x21c0108003002a 0xada00ac0210022) (w 0x12a2010c00302ca 0x2b4c1b784130916 0x1eac012c11b0222 0x1f5c40080210057))) (q (q (w 0x863fd87f9100a 0x2862021c0150f86 0xccc20c8119114e 0x190c44181390e46) (w 0x20143fd80030bc2 0x1fe202ac043002a 0x201c05587ab03f6 0x1fec001801300aa)) (q (w 0x1f0a021c043002a 0x200401240558022 0x15400a8020804b 0x1f1200ac043002a) (w 0x2dc0ce40218112 0x202c09280208087 0x86074801500e6 0x13d44d682d50761)))) (q (q (q (w 0x205400380cd1046 0x15ca010c0150042 0x24202ac38304ba 0x1534013805b81da) (w 0x9140208099052a 0x16a020c509130e 0x27c401c82ef05be 0x10201cc2450a12)) (q (w 0x1062e786f705be 0x54039831d0f59 0x3b41d3405b8042 0x10451a83490626) (w 0xa5401384710072 0xe62da8099048a 0x1741c780450a85 0xd2c4ff86630d7e))) (q (q (w 0x5dc08d8ad3009e 0x2641228295004e 0x16d42fb856f1022 0xb0c039880b0a12) (w 0x1f6c01080390812 0x16c039880b1022 0x1884407810f002a 0x9e00a80730042)) (q (w 0xd7c05a8055071d 0x114435f82dd01aa 0xd2c4f8835713fe 0x46c569804f1136) (w 0x20443ed8029055a 0x14242da80731016 0x5402d8021048a 0x1884087802709a6))))))) (q (q (q (q (q (q (w 0x9e00a80730042 0x122c06882cd0d81 0xbc1ec83fb071e 0x5fc1c2851f0c46) (w 0x12cc00e87b90196 0x26b4238883905ae 0x208c27a85010a0e 0x1c06684250002)) (q (w 0x9c41f88150ba2 0x1fea000c0150042 0x54000880506f6 0x89c1bd402185d2) (w 0x98401b4027868a 0x48c03e402f8ba6 0x1eac40380210f86 0x9c40240378002))) (q (q (w 0xdc00080150ff6 0x106423c803e804f 0x2014284872313a2 0x107c2d380150ff6) (w 0x419f85e301ae 0x2e2c0d886c28073 0x107c12f82730072 0xdc01387c30246)) (q (w 0x16dc009833f01ae 0x65a013c0010f56 0x151c1998bbb04ae 0x106456e85750a4a) (w 0x2014284872313a2 0x190c00080150ff6 0x169412783e6806f 0x18c29e839105fa)))) (q (q (q (w 0xe62e286430846 0x3e050800f0119 0x21ac17682a30ffd 0xfb401c800f018e) (w 0x43409d87fd0b8a 0x49c1998071005e 0x843e18643006e 0x1f5c4008013100e)) (q (w 0x98410988050a12 0x1fe42e88015004e 0x17ac5d8400f8002 0x182c01680b30a5a) (w 0x42400b807b08ba 0x200400782f708f2 0x16dc3fd88050fae 0x5401382610426))) (q (q (w 0xc74007c0010ff2 0x1fe43eb88010056 0x3c00887c30ff6 0x6b2000c001100a) (w 0x9c2007c2c90202 0x57404e401585e2 0x5200bc069028a 0xc432740158236)) (q (w 0x33c072866b110e 0x10c1308abf008e 0x79413982b28043 0x1f0a013c013029a) (w 0x4ac215402b93f2 0x4c0f2402d8bba 0xc60098076805f 0xcba01bc0130d09))))) (q (q (q (q (w 0x4c0a640398026 0x1060098276807f 0x292022c0130145 0x4c04740558026) (w 0x263400b81e08027 0x115c00583290266 0x17940b281470966 0x1d94057800e8017)) (q (w 0x11c448280bf05d6 0x9fc07f8282801f 0x8fc14f88b4802f 0x11c57d405b83a6) (w 0x1760f581f2808f 0x1862a7848f0c55 0x269a031c3c91075 0x1eea035c2db04c6))) (q (q (w 0x7bc43f4071877a 0x7a459e40778fe2 0x238a03dc2e70b6e 0x2042023c315008e) (w 0x4142406580ca 0x226000880880fb 0x2e22046c425012d 0x4c43d6830d02ca)) (q (w 0x23e4078abf0416 0x17940b280d7003d 0x2460fd8086803f 0x19c09d831b05a1) (w 0x9840948abf0102 0x21c24685cd14ea 0x25e0df87ac812b 0x1f52047c08f0f89)))) (q (q (q (w 0x9840008809001e 0x32c0608048801f 0x82c3e187c5084a 0x27c55f800f0bd2) (w 0x1c16a8976801f 0x440487d51032 0x3cc05f82a08093 0x1094477851f0086)) (q (w 0x1843e1802b0f8a 0x3c02485e90416 0x3e2e98abf0c02 0x11c1168211087d) (w 0x8409d806b00a2 0x5b43fc820901ca 0xc5403d88c100ce 0x1024032801b050a))) (q (q (w 0x21c03a8147001e 0x174c130800109a6 0x20240898818801f 0x24406d402b8002) (w 0x5c2023c2610c02 0x2fc32780e30d12 0x3cc02181230162 0x206421283d30a3e)) (q (w 0x9840008abf1012 0x134c043800f0ba6 0x289415e404380ea 0x10c004848d012a) (w 0x10240078087028e 0x20415e4043808e 0x11cc14181670276 0x2413085b7017a)))))) (q (q (q (q (q (w 0x10240078087028e 0x3e02187f9008e 0x42c3d382bb0f55 0x12340008397001e) (w 0x7c3de4043810e 0x51c03a800f0002 0x11c0218408808f 0x11c2698409011e)) (q (w 0x10c00f83bc8087 0x7e0078075028e 0x1d4000800b0025 0x147c0e3899e8017) (w 0x1eac009c8ef091a 0x7c00780870016 0x3c00f80970056 0x20f4049884c8017))) (q (q (w 0x3e00580031012 0x16a00fc0870eaa 0x1fec246880509fa 0x7c03180cd00e2) (w 0x1ffa015c00b001e 0x23404240138026 0x2e2021c48d0f86 0x4c02182eb0296)) (q (w 0xac14b800b0b6e 0x4e043800f0bd2 0x4bc2548b970355 0x29dc08d8a0105d2) (w 0xac55f848d0106 0x1940058063001e 0x81400984090036 0x22009c0130812)))) (q (q (q (w 0x3343fd848d0106 0x3c009801f00c6 0x834007c00b0056 0x3c09287f88027) (w 0xb200fc00f1016 0x253c03b848f0b16 0x152414980bd0136 0xc40c8abf102a)) (q (w 0x2c40788110ff2 0x2c077800f1016 0x3c00984090ff2 0x15d420c82bc8057) (w 0x15241b4822d0272 0x48c0aa8815006e 0xc40c83550656 0x102400d880b101e))) (q (q (w 0x2c009802b00e2 0x22001c00f003e 0x7c00d800309fa 0x3c40780130812) (w 0x8bc1bc40038016 0x1400b40098006 0x84c2468239027a 0x9840328abf0b6e)) (q (w 0x2054002c00300f2 0x2a40008409050a 0x3e106800b810e 0x1c009c7551011) (w 0x4043800b001e 0xf6c31485708017 0x221c01081e3082a 0x23d4239848f05e6))))) (q (q (q (q (w 0x2afc04d8945017a 0x2c05485b71526 0x20643fc8811010e 0x1d54002400f8002) (w 0x21c00780731012 0x2c05480010006 0x23ac0b68354800b 0x2e0028003048e)) (q (w 0x10429283eb00c5 0x20541168199099e 0x35c0918369068e 0xb641c2813b0656) (w 0x75c44382cb0b8a 0x2f4239801b041e 0x140438125007a 0xc3fc881700fa))) (q (q (w 0x584253400f841a 0x46c004889b025e 0x29dc4008abf05d2 0x20240018087091a) (w 0x2600780070002 0x5e00780071009 0xcac0138b4306d1 0x64401b80d70246)) (q (w 0x12cc2f2850b018a 0x21400b82430792 0x440487fb091a 0x1c40380050012) (w 0xdc111401f801e 0xb4c0b681910a0a 0x1fec24682430792 0x1400180011012)))) (q (q (q (w 0x1ff400582bd024e 0x1c4038017003e 0xcac0048085001e 0x160048085000a) (w 0x3c00380010025 0x1022002c087000a 0xc002850902fa 0x2022002c7550007)) (q (w 0x410680051282 0x6da001c0870006 0xc056400581ee 0x2e19c84c88013) (w 0x60401a80450099 0x1a40a8400f82f2 0x12c01740138076 0xd419381590072))) (q (q (w 0x5e001805f013a 0x30c01a815f0071 0x5c01d801300d2 0x2422009c003042e) (w 0x5140094017848a 0xc0ad82d70812 0x8c41e401388aa 0x21341e984090126)) (q (w 0x4009807d1012 0x5c07540138006 0x5e55c83150812 0x7e3d580730f71) (w 0x5c40480731099 0x243238013003e 0x2a009c001068a 0x27416b81f900ae)))))))) (q (q (q (q (q (w 0x13241ea800302b6 0x12cc0ad80750316 0x13d43e8837300e6 0x443e1801b010a) (w 0x24005c00305ae 0xc14640138026 0x6e00182c2802f 0x9b200fc00305ad)) (q (w 0xc01840218006 0xae0018038804f 0x72016c003033d 0xc014401d8006) (w 0xbe00182aa8053 0x56a018c00300a9 0xc00840358006 0xde00180588023))) (q (q (w 0x47a01cc003042d 0xc07a403d8006 0x10e00180c28083 0x8a022c00300d9) (w 0x33400440038006 0x11e00988228047 0x1fec070847f0005 0x4c02382050812)) (q (w 0x4c3fd880b00e6 0x44134003808e 0xb401c803a8027 0x7e0018035003e) (w 0xd400384f5001e 0x1e0048003007a 0x6a40c2400f900a 0xb400f843300be)))) (q (q (q (w 0xac0018155006a 0x62200fc003007a 0x200404484fd1336 0x743ff87f90fae) (w 0x3c00f88070006 0x382011c023003f 0xf416c801d020e 0x3c00180410162)) (q (w 0x3e00f80230b76 0x5540c280330061 0xd43e180270266 0x3c0018041007a) (w 0x1740294007800e 0x22c12c887907d6 0x91401b84b513e2 0xc00e8bbd09fe))) (q (q (w 0x3e2a480070002 0xc00e807f1079 0x7e0008089000e 0xc01b812d010d) (w 0x7e0048805003e 0x13fc00785b10311 0x1ffc0448007003e 0xc00e88010fae)) (q (w 0x1c00480730012 0xe004800b003e 0xd5c24785bf039d 0x6416e8acf0956) (w 0xc5445884730236 0x262378630800f 0x48407180b10879 0x105c45d872500de))))) (q (q (q (q (w 0xb740e78043070e 0x123c1ab84ab05b2 0x11cc08d804f163a 0x20443ed880d0052) (w 0x18841cb83151162 0x2e001880b0b6a 0x141c08d804f000d 0x204440687db0016)) (q (w 0xe5c3e283151162 0xc40587f90c42 0xac0178016800f 0xfc157815502f2) (w 0x54204801b008a 0x1f6c06b80210b6a 0x123c55380048017 0x141c04580090052))) (q (q (w 0x204440687db0016 0xc40580371406 0x1fe43e280070f5a 0x2ae420440058022) (w 0x1e00187c906fe 0x1f42004c1e70009 0x26002800908aa 0x22005c10b00c5)) (q (w 0x943e140098022 0x140668009157e 0x175c041800a801f 0x1f5c01b812f014e) (w 0x3c03887c31002 0x24002848d019a 0x2ae43e6841c8017 0x240028007157e)))) (q (q (w 0x101c0d040078016 0x3e2818bc31446 0xc2468ba90f91 0x175c32e800e802f) (w 0x16e42f48601091a 0x1c00b80030a4e 0x440058009000a 0x2064002c005001a)) (q (w 0x260028088800f 0x16cc06680150025 0x2400180051066 0xe0008abf000e) (w 0x1400180110fa9 0x2 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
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
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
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
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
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
  intro h14 h15 h28 h44 h60 h64 h76 h79 h92 h100 h108 h120 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u108 (R u100 (R u76 Z2258 76) 100) 108)
  have u106 := (R u108 (R u100 (R u76 Z2264 76) 100) 108)
  have u112 := (R u108 (R u100 (R u76 Z2267 76) 100) 108)
  have u124 := (R u108 (R u100 (R u76 Z2269 76) 100) 108)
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
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2720568 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4118 u106 106),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1109 85),(R u37 Z1974 37),Z3158⟩,⟨(R u79 Z334 79),(R (R Z1311 u28 28) u154 154),(R u14 Z2349 14),Z3493⟩,⟨(R u14 Z689 14),Z1537,(R u60 Z2656 60),Z3824⟩,⟨Z959,(R u101 (R u65 Z1703 65) 101),(R u57 Z2921 57),Z4028⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4136 u112 112),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1166 85),(R u100 Z2044 100),Z3211⟩,⟨(R u1 Z420 1),(R (R Z1362 u28 28) u155 155),Z2444,Z3546⟩,⟨(R u79 (R u76 Z808 76) 79),(R Z1579 u15 15),(R u101 (R u85 Z2745 85) 101),Z3905⟩,⟨Z992,(R Z1788 u36 36),(R u121 Z2937 121),(R Z4046 u120 120)⟩⟩,⟨⟨⟨Z88,(R Z4155 u120 120),Z88,Z88⟩,Z1197,(R (R Z2191 u44 44) u171 171),Z3263⟩,⟨(R u76 Z488 76),(R u21 Z1456 21),(R Z2563 u178 178),Z3641⟩,⟨Z897,(R u79 Z1599 79),Z2799,Z3989⟩,⟨(R Z1039 u92 92),(R u37 Z1885 37),(R u57 Z2955 57),Z4066⟩⟩,⟨⟨(R u76 Z172 76),(R u57 Z1239 57),Z2329,Z3352⟩,⟨(R u108 (R u76 Z604 76) 108),(R u14 Z1506 14),(R Z2616 u179 179),Z3703⟩,⟨Z927,Z1641,(R Z2855 u120 120),(R Z4009 u120 120)⟩,⟨(R u85 Z1069 85),(R u37 Z1910 37),(R u121 Z3036 121),(R Z4086 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4123 u106 106),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1130 21),(R u101 Z1996 101),(R (R Z3180 u64 64) u190 190)⟩,⟨Z353,Z1331,Z2385,Z3500⟩,⟨(R u79 Z771 79),(R Z1550 u78 78),(R u60 Z2665 60),Z3866⟩,⟨Z969,Z1730,(R u57 Z2925 57),Z4033⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4141,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1171 85),(R u57 Z2074 57),Z3231⟩,⟨(R u65 Z441 65),(R (R Z1366 u28 28) u155 155),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3560⟩,⟨Z830,Z1584,Z2765,Z3913⟩,⟨(R (R Z1014 u28 28) u148 148),(R u108 (R u100 Z1852 100) 108),(R u121 Z2943 121),Z4052⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4161,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1202,(R (R Z2195 u44 44) u171 171),(R (R (R Z3316 u112 112) u120 120) u124 124)⟩,⟨Z528,(R u21 Z1467 21),Z2589,Z3647⟩,⟨Z901,Z1609,Z2811,(R Z3997 u107 107)⟩,⟨(R u21 Z1046 21),(R u101 Z1891 101),(R u121 Z2981 121),Z4071⟩⟩,⟨⟨(R u76 Z181 76),(R u57 Z1251 57),Z2335,Z3385⟩,⟨(R u79 Z656 79),(R u14 Z1512 14),Z2641,Z3756⟩,⟨Z932,(R Z1653 u92 92),Z2863,Z4015⟩,⟨(R u21 Z1077 21),(R u101 Z1939 101),(R u57 Z3106 57),Z4091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4127 u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1142 21),Z2011,(R (R Z3184 u64 64) u190 190)⟩,⟨(R Z376 u136 136),(R Z1338 u92 92),Z2394,Z3506⟩,⟨(R u79 Z775 79),Z1557,(R u100 Z2689 100),Z3871⟩,⟨Z980,(R u100 Z1750 100),(R (R u57 Z2929 57) u185 185),Z4037⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4146,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1188,(R u121 Z2109 121),(R (R Z3235 u64 64) u191 191)⟩,⟨Z459,(R Z1389 u92 92),Z2511,Z3609⟩,⟨(R u21 (R u1 Z849 1) 21),Z1588,Z2769,Z3981⟩,⟨Z1021,(R u108 (R u100 Z1861 100) 108),(R u60 (R u57 Z2947 57) 60),Z4057⟩⟩,⟨⟨(R u65 Z126 65),Z1219,(R u37 Z2287 37),Z3321⟩,⟨(R u79 (R u76 Z539 76) 79),(R u85 Z1482 85),Z2593,Z3663⟩,⟨Z908,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2815,Z4001⟩,⟨(R u21 Z1057 21),(R u101 Z1896 101),(R u60 (R u57 Z3002 57) 60),(R Z4075 u120 120)⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),(R u121 Z1271 121),Z2341,Z3428⟩,⟨(R u14 Z676 14),(R u14 Z1516 14),Z2645,Z3769⟩,⟨Z942,(R Z1657 u92 92),(R (R Z2880 u64 64) u184 184),Z4019⟩,⟨(R u21 Z1083 21),(R u37 Z1959 37),(R u57 Z3118 57),(R Z4096 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4132 u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1156 85),Z2031,Z3207⟩,⟨Z404,Z1352,(R u79 Z2428 79),Z3522⟩,⟨(R u14 Z792 14),Z1566,(R u37 (R u21 Z2719 21) 37),Z3900⟩,⟨Z985,Z1782,(R u121 Z2933 121),Z4042⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4150 u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1193,(R (R Z2140 u44 44) u170 170),Z3259⟩,⟨(R u14 Z476 14),Z1393,Z2551,Z3613⟩,⟨(R u85 (R u65 Z875 65) 85),(R u79 Z1595 79),Z2777,Z3985⟩,⟨Z1031,(R u37 Z1875 37),(R u57 Z2951 57),(R Z4061 u120 120)⟩⟩,⟨⟨Z139,(R Z1230 u120 120),(R u101 Z2304 101),Z3326⟩,⟨(R u76 Z546 76),Z1500,Z2607,Z3670⟩,⟨Z923,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2830,Z4005⟩,⟨(R u85 Z1064 85),Z1905,(R u57 Z3012 57),(R Z4082 u106 106)⟩⟩,⟨⟨Z289,Z1288,(R u14 Z2345 14),Z3470⟩,⟨(R u14 Z683 14),(R u14 Z1520 14),(R u60 Z2649 60),Z3816⟩,⟨Z946,(R u37 (R u1 Z1677 1) 37),(R u57 Z2915 57),(R Z4024 u107 107)⟩,⟨(R u85 Z1104 85),(R u37 Z1970 37),(R u121 Z3138 121),(R (R Z4114 u106 106) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4119 u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1111 85),(R Z1983 u167 167),Z3166⟩,⟨(R u79 Z335 79),(R (R Z1312 u28 28) u154 154),(R (R (R Z2377 u78 78) u106 106) u112 112),Z3495⟩,⟨(R u14 Z690 14),Z1539,(R u60 Z2658 60),Z3825⟩,⟨Z962,(R u101 (R u65 Z1704 65) 101),(R u57 Z2922 57),Z4029⟩⟩,⟨⟨⟨Z35,(R (R Z4137 u112 112) u120 120),Z35,Z35⟩,(R u85 Z1167 85),(R u100 Z2050 100),Z3225⟩,⟨(R Z429 u137 137),(R (R Z1363 u28 28) u155 155),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3550⟩,⟨(R u79 (R u76 Z809 76) 79),Z1580,(R u101 (R u85 Z2746 85) 101),(R Z3907 u106 106)⟩,⟨Z995,(R u100 Z1797 100),(R u121 Z2938 121),Z4048⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4158,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1199,(R (R Z2192 u44 44) u171 171),Z3294⟩,⟨(R u76 Z499 76),(R u21 Z1458 21),(R Z2565 u178 178),Z3642⟩,⟨Z898,Z1601,(R Z2802 u120 120),Z3990⟩,⟨(R Z1040 u92 92),(R u37 (R Z1888 u5 5) 37),(R u57 Z2956 57),(R Z4068 u106 106)⟩⟩,⟨⟨(R u76 Z175 76),(R u57 Z1242 57),Z2330,Z3357⟩,⟨(R (R u76 Z612 76) u92 92),Z1507,(R Z2618 u179 179),Z3750⟩,⟨Z928,Z1646,(R Z2856 u120 120),(R Z4010 u120 120)⟩,⟨(R u85 Z1073 85),(R u37 Z1911 37),(R u121 Z3038 121),Z4087⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4124 u107 107) u112 112),(R u1 Z10 1),(R u1 Z10 1)⟩,(R u21 Z1131 21),(R u101 Z1998 101),(R (R Z3181 u64 64) u190 190)⟩,⟨Z370,(R Z1335 u92 92),Z2387,Z3501⟩,⟨(R u79 Z772 79),(R Z1551 u78 78),(R u100 Z2676 100),Z3867⟩,⟨Z970,Z1732,(R u57 Z2926 57),Z4034⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4142,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1180,(R u57 Z2076 57),(R (R Z3232 u64 64) u191 191)⟩,⟨(R u65 Z447 65),(R Z1367 u155 155),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3561⟩,⟨(R u21 (R u1 Z836 1) 21),(R u79 Z1585 79),Z2766,(R Z3914 u120 120)⟩,⟨(R (R Z1015 u28 28) u148 148),(R u108 (R u100 Z1853 100) 108),(R u121 Z2944 121),(R Z4054 u106 106)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4163 u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1206,Z2276,Z3317⟩,⟨Z532,(R Z1470 u157 157),Z2590,Z3649⟩,⟨Z903,Z1614,Z2812,(R Z3998 u107 107)⟩,⟨(R u21 Z1049 21),(R u101 Z1892 101),Z2999,Z4072⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),Z1256,(R u14 Z2336 14),Z3424⟩,⟨(R u79 Z660 79),Z1513,Z2642,Z3757⟩,⟨Z934,(R Z1654 u92 92),Z2869,Z4016⟩,⟨(R u21 Z1078 21),(R u101 Z1940 101),(R u57 Z3111 57),Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4128 u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1143 21),Z2019,Z3199⟩,⟨(R Z377 u136 136),Z1339,Z2399,Z3517⟩,⟨(R u79 Z776 79),Z1558,Z2700,Z3872⟩,⟨Z981,(R u100 Z1754 100),(R u121 Z2930 121),(R Z4039 u106 106)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4147,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1189,(R (R Z2112 u106 106) u107 107),(R (R Z3236 u64 64) u191 191)⟩,⟨(R u14 Z465 14),(R Z1390 u92 92),(R u121 Z2516 121),Z3610⟩,⟨(R u85 (R u65 Z862 65) 85),(R u79 Z1589 79),Z2770,Z3982⟩,⟨Z1022,(R u108 (R u100 Z1864 100) 108),(R u60 (R u57 Z2948 57) 60),Z4058⟩⟩,⟨⟨(R u65 Z128 65),Z1222,(R u37 Z2290 37),Z3322⟩,⟨(R u76 Z541 76),(R u85 Z1487 85),Z2594,Z3665⟩,⟨Z920,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2823,Z4002⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1898 101),(R u60 (R u57 Z3003 57) 60),Z4077⟩⟩,⟨⟨(R u100 Z186 100),(R u121 Z1274 121),(R u14 Z2342 14),Z3430⟩,⟨(R u14 Z677 14),(R u14 Z1517 14),Z2646,Z3773⟩,⟨Z943,(R Z1658 u92 92),(R (R Z2881 u64 64) u184 184),Z4020⟩,⟨(R u21 Z1085 21),(R u37 Z1960 37),(R u57 Z3124 57),Z4099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4133 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1157 85),(R Z2032 u36 36),Z3208⟩,⟨Z405,Z1353,(R (R Z2429 u107 107) u112 112),Z3524⟩,⟨(R u14 Z793 14),Z1571,(R u37 (R u21 Z2720 21) 37),Z3901⟩,⟨Z988,Z1784,(R u121 Z2934 121),Z4043⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4152,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1194,(R (R Z2141 u44 44) u170 170),Z3260⟩,⟨(R u14 Z477 14),Z1447,Z2553,Z3632⟩,⟨Z883,(R u79 Z1596 79),Z2778,Z3986⟩,⟨(R Z1036 u92 92),(R u37 Z1876 37),(R u57 Z2952 57),Z4063⟩⟩,⟨⟨Z141,(R Z1231 u120 120),(R u101 Z2317 101),Z3327⟩,⟨(R u79 Z550 79),Z1501,Z2610,Z3689⟩,⟨Z924,Z1634,Z2832,Z4006⟩,⟨(R u85 Z1065 85),(R u37 Z1906 37),(R u57 Z3013 57),(R Z4083 u107 107)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z1305,Z2346,Z3488⟩,⟨(R u14 Z684 14),Z1527,Z2651,Z3817⟩,⟨Z954,(R u37 (R u1 Z1678 1) 37),(R u57 Z2917 57),(R Z4025 u112 112)⟩,⟨(R u85 Z1105 85),(R u37 Z1971 37),(R u121 Z3143 121),(R (R Z4115 u106 106) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4120 u106 106) u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u85 Z1112 85),(R u101 Z1986 101),Z3178⟩,⟨(R u79 Z343 79),(R (R Z1314 u28 28) u154 154),Z2382,Z3496⟩,⟨(R (R u14 Z695 14) u142 142),Z1541,Z2660,Z3854⟩,⟨Z967,Z1712,(R u57 Z2923 57),(R Z4030 u120 120)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4139 u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1168 85),(R u57 Z2067 57),Z3226⟩,⟨(R u65 Z434 65),(R (R Z1364 u28 28) u155 155),(R (R Z2457 u44 44) u176 176),Z3557⟩,⟨(R u79 Z811 79),(R u79 Z1582 79),Z2753,(R Z3908 u107 107)⟩,⟨(R (R Z1011 u28 28) u148 148),(R u100 Z1801 100),(R u121 Z2939 121),Z4049⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4159,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1200,(R (R Z2193 u44 44) u171 171),(R (R (R Z3311 u112 112) u120 120) u124 124)⟩,⟨(R (R Z510 u78 78) u106 106),(R u21 Z1461 21),(R Z2567 u178 178),Z3644⟩,⟨Z899,Z1606,(R Z2803 u120 120),(R Z3995 u106 106)⟩,⟨(R Z1041 u92 92),(R u101 Z1889 101),(R u121 Z2977 121),(R Z4069 u107 107)⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),(R u57 Z1245 57),Z2332,Z3359⟩,⟨Z618,(R u14 Z1510 14),(R Z2619 u179 179),Z3752⟩,⟨Z929,Z1647,Z2860,Z4013⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u37 Z1912 37),(R u121 Z3040 121),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4125 u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u21 Z1133 21),(R u101 Z2000 101),(R (R Z3182 u64 64) u190 190)⟩,⟨(R Z374 u136 136),(R Z1336 u92 92),Z2388,Z3503⟩,⟨(R u79 Z773 79),Z1553,Z2677,Z3868⟩,⟨Z971,(R Z1734 u36 36),(R u57 Z2927 57),Z4035⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4143,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1182,(R u57 Z2080 57),(R (R Z3233 u64 64) u191 191)⟩,⟨(R u65 Z450 65),Z1384,Z2488,Z3606⟩,⟨(R u21 (R u1 Z842 1) 21),Z1586,Z2767,Z3916⟩,⟨Z1016,(R u108 (R u100 Z1855 100) 108),(R u121 Z2945 121),(R Z4055 u107 107)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4164 u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1213,(R u37 Z2278 37),Z3318⟩,⟨(R (R Z533 u12 12) u15 15),(R u85 Z1475 85),Z2591,Z3651⟩,⟨Z904,Z1620,Z2813,(R Z3999 u112 112)⟩,⟨(R u21 Z1050 21),(R u101 Z1894 101),(R u60 (R u57 Z3000 57) 60),Z4073⟩⟩,⟨⟨(R u100 Z183 100),(R u121 Z1265 121),(R u14 Z2339 14),Z3425⟩,⟨(R (R Z669 u69 69) u78 78),(R u14 Z1514 14),Z2643,Z3765⟩,⟨Z936,(R Z1655 u92 92),Z2872,Z4017⟩,⟨(R u21 Z1080 21),(R u101 Z1941 101),(R u57 Z3112 57),Z4094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4129 u107 107) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1144 21),Z2025,Z3205⟩,⟨Z400,(R Z1340 u92 92),(R Z2406 u15 15),Z3519⟩,⟨Z777,Z1560,(R u37 (R u21 Z2710 21) 37),Z3898⟩,⟨Z982,(R Z1763 u106 106),(R u121 Z2931 121),(R Z4040 u107 107)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4148,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1190,Z2135,Z3252⟩,⟨(R u14 Z466 14),(R Z1391 u92 92),Z2541,Z3611⟩,⟨(R u85 (R u65 Z868 65) 85),(R u79 Z1591 79),Z2771,Z3983⟩,⟨Z1027,(R u100 Z1867 100),(R u60 (R u57 Z2949 57) 60),Z4059⟩⟩,⟨⟨(R u65 Z129 65),Z1225,(R u37 Z2296 37),Z3323⟩,⟨(R u79 (R u76 Z543 76) 79),(R u85 Z1488 85),Z2600,Z3666⟩,⟨Z921,(R (R Z1630 u64 64) u160 160),Z2824,Z4003⟩,⟨(R u85 Z1060 85),(R u101 Z1901 101),(R u57 Z3010 57),Z4078⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),(R u121 Z1277 121),Z2343,Z3445⟩,⟨(R u14 Z678 14),Z1518,Z2647,Z3774⟩,⟨Z944,(R u37 (R u1 Z1666 1) 37),(R (R Z2884 u64 64) u184 184),Z4021⟩,⟨(R Z1102 u150 150),(R u37 Z1961 37),Z3129,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4134 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1158 85),(R Z2033 u36 36),Z3209⟩,⟨(R u1 Z408 1),Z1355,Z2437,Z3525⟩,⟨Z797,(R Z1574 u15 15),(R u101 (R u85 Z2736 85) 101),Z3902⟩,⟨Z989,Z1785,(R u121 Z2935 121),Z4044⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4153,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1195,(R (R Z2143 u44 44) u170 170),Z3261⟩,⟨(R u14 Z478 14),(R u21 Z1449 21),Z2560,Z3635⟩,⟨Z894,Z1597,Z2796,Z3987⟩,⟨(R Z1037 u92 92),(R u37 Z1879 37),(R u57 Z2953 57),Z4064⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),(R Z1232 u120 120),(R u101 Z2320 101),Z3328⟩,⟨(R u79 Z555 79),(R u14 Z1503 14),Z2613,Z3690⟩,⟨Z925,Z1636,Z2849,Z4007⟩,⟨(R u85 Z1066 85),(R u37 Z1907 37),(R u57 Z3014 57),(R Z4084 u107 107)⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R (R Z1309 u28 28) u154 154),(R u14 Z2347 14),Z3489⟩,⟨(R u14 Z687 14),Z1530,(R u60 Z2652 60),Z3820⟩,⟨Z956,(R u101 (R u65 Z1692 65) 101),(R u57 Z2918 57),Z4026⟩,⟨(R u85 Z1106 85),(R u37 Z1972 37),(R u121 Z3144 121),(R Z4116 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4122 u106 106),(R u1 Z7 1),(R u1 Z7 1)⟩,Z1129,(R u101 Z1987 101),(R (R Z3179 u64 64) u190 190)⟩,⟨(R Z349 u69 69),Z1322,Z2383,Z3498⟩,⟨(R u79 Z767 79),Z1544,(R u60 Z2662 60),Z3865⟩,⟨Z968,Z1729,(R u57 Z2924 57),Z4032⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4140 u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1170 85),(R u57 Z2070 57),Z3227⟩,⟨(R u65 Z437 65),(R (R Z1365 u28 28) u155 155),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3559⟩,⟨(R u76 Z820 76),Z1583,Z2764,(R Z3909 u112 112)⟩,⟨(R (R Z1013 u28 28) u148 148),(R u108 (R u100 Z1846 100) 108),(R u121 Z2941 121),Z4050⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4160,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1201,(R (R Z2194 u44 44) u171 171),(R (R (R Z3315 u112 112) u120 120) u124 124)⟩,⟨Z512,(R u21 Z1462 21),Z2588,Z3645⟩,⟨Z900,Z1608,Z2806,(R Z3996 u106 106)⟩,⟨(R u21 Z1044 21),(R u101 Z1890 101),(R u121 Z2979 121),(R Z4070 u112 112)⟩⟩,⟨⟨(R u100 Z177 100),(R u57 Z1248 57),(R u14 Z2333 14),Z3384⟩,⟨(R (R Z644 u5 5) u15 15),Z1511,Z2640,Z3754⟩,⟨Z930,Z1648,Z2862,Z4014⟩,⟨Z1076,(R u37 Z1913 37),Z3105,Z4090⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4126 u107 107),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1140 21),Z2009,(R Z3183 u190 190)⟩,⟨(R Z375 u136 136),(R Z1337 u92 92),Z2390,Z3505⟩,⟨(R u79 Z774 79),Z1554,(R u100 Z2683 100),Z3870⟩,⟨Z972,(R Z1735 u36 36),(R u57 Z2928 57),Z4036⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4144 u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1187,Z2086,(R (R Z3234 u64 64) u191 191)⟩,⟨Z455,(R Z1388 u92 92),(R u57 Z2490 57),Z3608⟩,⟨(R u21 (R u1 Z847 1) 21),(R u79 Z1587 79),Z2768,Z3917⟩,⟨Z1019,(R u108 (R u100 Z1858 100) 108),Z2946,(R Z4056 u112 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4167,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1216,(R u37 Z2284 37),Z3319⟩,⟨(R (R Z534 u12 12) u15 15),(R u85 Z1481 85),Z2592,Z3661⟩,⟨Z906,(R (R Z1627 u28 28) u160 160),Z2814,(R Z4000 u112 112)⟩,⟨(R u21 Z1052 21),(R u101 Z1895 101),(R u60 (R u57 Z3001 57) 60),Z4074⟩⟩,⟨⟨(R u76 Z184 76),(R u121 Z1268 121),Z2340,Z3427⟩,⟨(R u14 Z672 14),Z1515,Z2644,Z3767⟩,⟨Z941,Z1656,Z2875,Z4018⟩,⟨(R u21 Z1081 21),Z1958,(R u57 Z3117 57),(R Z4095 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4131 u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1145 21),Z2026,Z3206⟩,⟨Z401,Z1341,(R u79 Z2424 79),Z3521⟩,⟨(R u14 Z791 14),Z1562,(R u37 (R u21 Z2716 21) 37),Z3899⟩,⟨Z983,Z1765,(R u121 Z2932 121),(R Z4041 u112 112)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4149,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1191,(R (R Z2138 u44 44) u170 170),Z3258⟩,⟨Z469,(R Z1392 u92 92),Z2547,Z3612⟩,⟨(R u85 (R u65 Z873 65) 85),Z1592,Z2776,Z3984⟩,⟨Z1028,(R u37 Z1873 37),(R u60 (R u57 Z2950 57) 60),Z4060⟩⟩,⟨⟨(R u65 Z130 65),Z1229,(R Z2299 u173 173),Z3325⟩,⟨(R u79 (R u76 Z544 76) 79),Z1496,Z2606,Z3668⟩,⟨Z922,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2829,Z4004⟩,⟨(R u85 Z1062 85),(R u101 (R Z1904 u69 69) 101),(R u57 Z3011 57),(R Z4081 u106 106)⟩⟩,⟨⟨Z285,(R u121 Z1280 121),(R u14 Z2344 14),Z3446⟩,⟨(R u14 Z681 14),(R u14 Z1519 14),Z2648,Z3810⟩,⟨Z945,(R u37 (R u1 Z1672 1) 37),(R (R Z2885 u64 64) u184 184),(R Z4023 u106 106)⟩,⟨(R u85 Z1103 85),(R u37 Z1969 37),(R u121 Z3132 121),Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4135 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1159 85),(R Z2034 u36 36),Z3210⟩,⟨(R u1 Z414 1),Z1358,Z2439,Z3545⟩,⟨(R (R Z802 u12 12) u15 15),(R Z1577 u15 15),(R u101 (R u85 Z2742 85) 101),Z3903⟩,⟨Z990,(R Z1787 u36 36),(R u121 Z2936 121),Z4045⟩⟩,⟨⟨⟨Z87,(R Z4154 u120 120),Z87,Z87⟩,Z1196,Z2188,Z3262⟩,⟨Z479,(R u21 Z1452 21),(R Z2562 u178 178),Z3639⟩,⟨Z896,(R u79 Z1598 79),Z2797,Z3988⟩,⟨Z1038,(R u37 Z1880 37),(R u57 Z2954 57),Z4065⟩⟩,⟨⟨(R (R Z165 u12 12) u36 36),Z1235,(R u101 Z2322 101),Z3351⟩,⟨(R u108 (R u76 Z595 76) 108),Z1504,(R Z2615 u179 179),Z3696⟩,⟨Z926,Z1640,Z2850,Z4008⟩,⟨(R u85 Z1068 85),(R u37 Z1908 37),(R u57 Z3015 57),(R Z4085 u112 112)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z1310 u28 28) u154 154),(R u14 Z2348 14),Z3491⟩,⟨(R u14 Z688 14),Z1533,Z2654,Z3823⟩,⟨Z957,(R u101 (R u65 Z1698 65) 101),(R u57 Z2919 57),Z4027⟩,⟨(R u85 Z1107 85),(R u37 Z1973 37),(R u121 Z3150 121),(R Z4117 u106 106)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
