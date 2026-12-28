import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2755178 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 138548935098396) (lf 286727) (lf 286727)) (lf 8781505959783715618958) (lf 186922480205844) (lf 136905641238745)) (node (node (lf 9961593105863934074886) (lf 819267) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 12685107381) (lf 139103053652125) (lf 3293443)) (node (node (lf 10404368998033204142098) (lf 138554572243056) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 47833655336967) (lf 131407277777095) (lf 3244351)) (node (lf 319495) (lf 14832771277) (lf 110620845065368920025317422) (lf 3342701))) (node (node (node (lf 4630585349) (lf 138549069316126) (lf 4630585349) (lf 4630585349)) (lf 483379) (lf 9076798002144061571270) (lf 16980599003)) (node (node (lf 12013756563) (lf 123158724870216) (lf 12013756563) (lf 12013756563)) (lf 4228341791) (lf 52232641437727) (lf 3522833)) (node (lf 14832345243) (lf 7896134315035445444742) (lf 62129454243913) (lf 3195211)) (node (lf 1333122667527847972) (lf 14966989007) (lf 7584194609) (lf 3449251))) (node (node (node (lf 4764852231) (lf 15436374118) (lf 4764852231) (lf 4764852231)) (lf 9002857885867424645268) (lf 8255152219) (lf 1139544861982818492)) (node (node (lf 3556941829) (lf 138552827412566) (lf 3556941829) (lf 3556941829)) (lf 12819308721) (lf 122609976598687) (lf 3227941)) (node (lf 14966841503) (lf 8560262142083443769540) (lf 132506789404873) (lf 3473751)) (node (lf 1532067) (lf 62128917192721) (lf 811059) (lf 3244417))) (node (node (node (lf 73733) (lf 117659824472116) (lf 73733) (lf 73733)) (lf 94905178124558541550665754) (lf 6241869853) (lf 8523849825)) (node (node (lf 5838659591) (lf 17046683748) (lf 5838659591) (lf 5838659591)) (lf 1859779) (lf 6913040483) (lf 3260721)) (node (lf 1351843) (lf 1925325) (lf 68727060930661) (lf 3539297)) (node (lf 15906218125) (lf 8855378520966094717072) (lf 1859763) (lf 138548129792016)))) (node (node (node (node (lf 1335429) (lf 98966650126366) (lf 1335429) (lf 1335429)) (lf 7583703085) (lf 52232641372183) (lf 1121531563521933496)) (node (node (lf 44531361898505) (lf 876611) (lf 44531361898505) (lf 44531361898505)) (lf 139100906021021) (lf 53332690034775) (lf 3457285)) (node (node (lf 102814874558611) (lf 139654889193596) (lf 102814874558611) (lf 102814874558611)) (lf 56630687883271) (lf 9076870068535266394310) (lf 3178821)) (node (lf 6912532487) (lf 15906611405) (lf 132507192058031) (lf 3342703))) (node (node (node (lf 78582687194285503361908741) (lf 548899) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 837768498751226002) (lf 9076798002144061472918) (lf 16846119099)) (node (node (lf 1946329107) (lf 15772221512) (lf 1946329107) (lf 1946329107)) (lf 8523341855) (lf 123710025195735) (lf 3424537)) (node (lf 1302559) (lf 44535120453701) (lf 7047274569) (lf 3342667)) (node (lf 483373) (lf 13893165199) (lf 132507192107185) (lf 3187075))) (node (node (node (lf 79187223900077411688054791) (lf 1925283) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 170428463464486) (lf 104576584825608357357961242) (lf 8523604031)) (node (node (lf 1237015) (lf 15033262176) (lf 1237015) (lf 1237015)) (lf 1548473) (lf 9371954918371161129118) (lf 3457321)) (node (lf 15100797085) (lf 8560262142083443769480) (lf 131957033582792) (lf 3490139)) (node (lf 3288703013) (lf 114912858284177) (lf 2056437) (lf 10939924496))) (node (node (node (lf 4899086345) (lf 12080472116) (lf 4899086345) (lf 4899086345)) (lf 12550824091) (lf 53332555702301) (lf 8389599345)) (node (node (lf 153933104447496) (lf 136354877866086) (lf 153933104447496) (lf 153933104447496)) (lf 6778593349) (lf 57731139018789) (lf 3473717)) (node (lf 1351717) (lf 1794243) (lf 68726792429613) (lf 3424613)) (node (lf 4228259887) (lf 679955) (lf 16712114357) (lf 98966515908636)))) (node (node (node (node (lf 1597575) (lf 117658348077086) (lf 1597575) (lf 1597575)) (lf 16174686383) (lf 1540282755446259734) (lf 1121530463204868280)) (node (node (lf 1543675923) (lf 16107724912) (lf 1543675923) (lf 1543675923)) (lf 12684992669) (lf 69825498701911) (lf 3383707)) (node (lf 981886983952629915) (lf 118211393167559) (lf 9076870068535266164902) (lf 3342663)) (node (lf 2617548809) (lf 6376005711) (lf 140203773452495) (lf 3391859))) (node (node (node (lf 11074183301) (lf 13423108168) (lf 11074183301) (lf 11074183301)) (lf 1387137825643986964) (lf 136903762043081) (lf 139105067180253)) (node (node (lf 1946329093) (lf 139651399532616) (lf 1946329093) (lf 1946329093)) (lf 17114325179) (lf 140202833862871) (lf 3277083)) (node (lf 10551960965571011592206) (lf 99135754491495030974873608) (lf 66527500738633) (lf 3375445)) (node (lf 10994736881380318609442) (lf 53331750412361) (lf 1085498367919587504) (lf 3441021))) (node (node (node (lf 11208351879) (lf 16644333688) (lf 11208351879) (lf 11208351879)) (lf 1396149972701069334) (lf 14698569883) (lf 1148555360443678942)) (node (node (lf 2080563207) (lf 138553498501216) (lf 2080563207) (lf 2080563207)) (lf 1597507) (lf 6510321745) (lf 3195179)) (node (lf 15100780689) (lf 876621) (lf 909419) (lf 3318163)) (node (lf 7315365933) (lf 132505178579145) (lf 2056439) (lf 109960827043856))) (node (node (node (lf 24740957921293) (lf 138550545711156) (lf 24740957921293) (lf 24740957921293)) (lf 33539064504349) (lf 8389369885) (lf 1729451534465302640)) (node (node (lf 18790662152) (lf 16108052592) (lf 18790662152) (lf 18790662152)) (lf 6778560517) (lf 13134568224772871192612) (lf 3408183)) (node (lf 6778429477) (lf 5436448837) (lf 132507057627309) (lf 3359079)) (node (lf 7449600047) (lf 14698602707) (lf 16712130791) (lf 117658213859356)))) (node (node (node (node (lf 1089541) (lf 10604077086) (lf 1089541) (lf 1089541)) (lf 1080961229026328720) (lf 122610110881991) (lf 8389615675)) (node (node (lf 10134659219) (lf 16913031292) (lf 10134659219) (lf 10134659219)) (lf 139100905971869) (lf 69825498701855) (lf 3211535)) (node (lf 10478164998020038606868) (lf 127007083520135) (lf 66527500755045) (lf 3457353)) (node (lf 3288637449) (lf 7449731143) (lf 1974385) (lf 3539315))) (node (node (node (lf 1543577607) (lf 15033720928) (lf 1543577607) (lf 1543577607)) (lf 9002857885867424759972) (lf 136354006221000) (lf 1139548161054703804)) (node (node (lf 172037) (lf 14362173526) (lf 172037) (lf 172037)) (lf 140200551866527) (lf 140202699612375) (lf 3359007)) (node (lf 12819095707) (lf 114912455614661) (lf 8121098345) (lf 3539285)) (node (lf 1925293) (lf 53331750395921) (lf 1007715) (lf 3408255))) (node (node (node (lf 13356032135) (lf 17046986878) (lf 13356032135) (lf 13356032135)) (lf 4228358203) (lf 6510321755) (lf 1148553160883421374)) (node (node (lf 5838659591) (lf 1925220) (lf 5838659591) (lf 5838659591)) (lf 811075) (lf 15101305049) (lf 3326251)) (node (lf 303139) (lf 12175328519692063703106) (lf 1958123) (lf 3440993)) (node (lf 12684992677) (lf 132506252353737) (lf 2056419) (lf 126453501706256))) (node (node (node (lf 25840603766799) (lf 14362001475) (lf 25840603766799) (lf 25840603766799)) (lf 68723570810909) (lf 139103053766813) (lf 3195139)) (node (node (lf 50029859676187) (lf 16913358972) (lf 50029859676187) (lf 50029859676187)) (lf 1630279) (lf 13208364209916567371814) (lf 3359035)) (node (lf 94569074278532) (lf 7315497029) (lf 1957999) (lf 3539303)) (node (lf 12819226791) (lf 6241689621) (lf 16577781975) (lf 10469859356))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 139648446742556) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1450033) (lf 1531274456344330260) (lf 136905641238713)) (node (node (lf 9961593105864873598982) (lf 1597540) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 12685107357) (lf 1008927827197264028) (lf 3326211)) (node (node (lf 10404369013426501156891) (lf 139654083887216) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 56629748359175) (lf 128108608413863) (lf 3277119)) (node (lf 843815) (lf 15906513101) (lf 110621361578709332567638062) (lf 3211631))) (node (node (node (lf 2483200005) (lf 139648580960286) (lf 2483200005) (lf 2483200005)) (lf 417811) (lf 8191327264458147414166) (lf 16980598971)) (node (node (lf 14161240211) (lf 13422592072) (lf 14161240211) (lf 14161240211)) (lf 8523341883) (lf 69825364418591) (lf 3358995)) (node (lf 121506572230805) (lf 8486430125394151096454) (lf 7584161895) (lf 3244363)) (node (lf 1333122666856742920) (lf 16040730831) (lf 111225344864161882050265136) (lf 3473785))) (node (node (node (lf 2617434119) (lf 876579) (lf 2617434119) (lf 2617434119)) (lf 4228276263) (lf 6376087635) (lf 2089087)) (node (node (lf 85771907383428) (lf 139652339056726) (lf 85771907383428) (lf 85771907383428)) (lf 1564857) (lf 140202699579551) (lf 3309861)) (node (lf 105014032031895) (lf 7969930299079227113608) (lf 136904835915977) (lf 3490135)) (node (lf 1925307) (lf 101553901283135817486237712) (lf 679987) (lf 85771570872336))) (node (node (node (lf 4899020805) (lf 123157382692916) (lf 4899020805) (lf 4899020805)) (lf 12819341499) (lf 6510321741) (lf 8523817073)) (node (node (lf 118208171532423) (lf 15435915366) (lf 118208171532423) (lf 118208171532423)) (lf 1613893) (lf 106993846205060452603936802) (lf 3375413)) (node (lf 1368227) (lf 1695939) (lf 62129722662989) (lf 3342691)) (node (lf 8707709976289488437388) (lf 1728595) (lf 1728691) (lf 139647641436176)))) (node (node (node (node (lf 1597573) (lf 10603749406) (lf 1597573) (lf 1597573)) (lf 7583703057) (lf 1540282755446358086) (lf 1121531563521802424)) (node (node (lf 10035244958226898321416) (lf 1925187) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 12685058221) (lf 69825498701915) (lf 3482023)) (node (lf 102815008776339) (lf 98530627489893313900199942) (lf 9076870068535266394278) (lf 3227973)) (node (lf 95668720124038) (lf 14832738445) (lf 140203907735759) (lf 3375473))) (node (node (node (lf 13221568645) (lf 1335363) (lf 13221568645) (lf 13221568645)) (lf 1482805) (lf 9076798001593970114710) (lf 2072701)) (node (node (lf 3556941843) (lf 131954818023496) (lf 3556941843) (lf 3556941843)) (lf 69823216607263) (lf 140202833862875) (lf 3473689)) (node (lf 34636696870935) (lf 40136939708425) (lf 66528037642341) (lf 3178833)) (node (lf 876589) (lf 16040845519) (lf 132507192074449) (lf 3219847))) (node (node (node (lf 10134560903) (lf 16107044899) (lf 10134560903) (lf 10134560903)) (lf 170428463464470) (lf 14967087323) (lf 69827243532351)) (node (node (lf 2080563219) (lf 15772418144) (lf 2080563219) (lf 2080563219)) (lf 1548465) (lf 9371950412022486253726) (lf 3506473)) (node (lf 1302673) (lf 8560262142083443753096) (lf 136355080093896) (lf 3277149)) (node (lf 4094042157) (lf 132506252353743) (lf 2007267) (lf 98965710602256))) (node (node (node (lf 598025) (lf 15772057652) (lf 598025) (lf 598025)) (lf 16845856923) (lf 68725987057693) (lf 8389599329)) (node (node (lf 153933104447496) (lf 138553901154406) (lf 153933104447496) (lf 153933104447496)) (lf 4899512325) (lf 13134568226422340206660) (lf 3506485)) (node (lf 3557138469) (lf 1925339) (lf 110016824881924623630434348) (lf 3457381)) (node (lf 3288719375) (lf 6107619411) (lf 16980549813) (lf 10469531676)))) (node (node (node (node (lf 1335443) (lf 123155906297886) (lf 1335443) (lf 1335443)) (lf 11879686289) (lf 12617996332616565440534) (lf 2056315)) (node (node (lf 3422740499) (lf 16643981379) (lf 3422740499) (lf 3422740499)) (lf 16980091053) (lf 53332690001951) (lf 3490055)) (node (lf 981886983818403986) (lf 127007486189767) (lf 9076870067985174806694) (lf 3375433)) (node (lf 7046750245) (lf 7449747535) (lf 140203773452463) (lf 3424627))) (node (node (node (lf 13221666949) (lf 14362001443) (lf 13221666949) (lf 13221666949)) (lf 11363464594523139899412) (lf 136904298930377) (lf 139105067049149)) (node (node (lf 3557007381) (lf 123159664394326) (lf 3557007381) (lf 3557007381)) (lf 12819226783) (lf 123710025162911) (lf 3293467)) (node (lf 10551960982613777399830) (lf 12101532526851584983048) (lf 8121032805) (lf 3391829)) (node (lf 1433773) (lf 53331750412305) (lf 1085498367919390896) (lf 3539325))) (node (node (node (lf 13355835527) (lf 16912449571) (lf 13355835527) (lf 13355835527)) (lf 16711622837) (lf 16846119067) (lf 1148555360443678910)) (node (node (lf 253975) (lf 139653010145376) (lf 253975) (lf 253975)) (lf 565315) (lf 1585320401457348688) (lf 3244331)) (node (lf 1843357) (lf 745551) (lf 876643) (lf 3342687)) (node (lf 7315234829) (lf 132506252353741) (lf 2023651) (lf 117657408552976))) (node (node (node (lf 9887797121270329483268) (lf 139650057355316) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 68723570860085) (lf 105181121531399715726917660) (lf 1729451534465237088)) (node (node (lf 18790645768) (lf 16643981419) (lf 18790645768) (lf 18790645768)) (lf 97926681079912863791333380) (lf 13134568226422339960868) (lf 3473719)) (node (lf 6778298373) (lf 6241787981) (lf 139104127393965) (lf 3408231)) (node (lf 91277957943850287122137102) (lf 14430134419) (lf 16712130775) (lf 123155772080156)))) (node (node (node (node (lf 872488965) (lf 15771877406) (lf 872488965) (lf 872488965)) (lf 1466419) (lf 122610110881943) (lf 8523833435)) (node (node (lf 10403094675) (lf 17046683715) (lf 10403094675) (lf 10403094675)) (lf 139100905906333) (lf 69825364451415) (lf 3244303)) (node (lf 10478164998020038557708) (lf 127008023109831) (lf 57731273498697) (lf 3490121)) (node (lf 7046733833) (lf 7449862223) (lf 7584211053) (lf 3252619))) (node (node (node (lf 2617319431) (lf 819235) (lf 2617319431) (lf 2617319431)) (lf 9002857885867424759956) (lf 136354476007624) (lf 1139548161054572732)) (node (node (lf 434197) (lf 15772336214) (lf 434197) (lf 434197)) (lf 140200551768223) (lf 122610245099679) (lf 3440927)) (node (lf 10671546511) (lf 119311039013063) (lf 7584161865) (lf 3359063)) (node (lf 1433763) (lf 62128917192777) (lf 1007699) (lf 3441023))) (node (node (node (lf 1122313) (lf 12080144436) (lf 1122313) (lf 1122313)) (lf 4094124083) (lf 68725987057755) (lf 9408965512754617893054)) (node (node (lf 712727) (lf 16107044964) (lf 712727) (lf 712727)) (lf 1614019) (lf 15101272273) (lf 3408175)) (node (lf 319523) (lf 1695949) (lf 1925347) (lf 3473761)) (node (lf 11611185293) (lf 132505178546321) (lf 2056403) (lf 15771762704))) (node (node (node (lf 43432789811215) (lf 14362894422) (lf 43432789811215) (lf 43432789811215)) (lf 68723570745373) (lf 139103322218701) (lf 3227907)) (node (node (lf 50029859659795) (lf 17046683755) (lf 50029859659795) (lf 50029859659795)) (lf 47834058006599) (lf 13208337187768711561254) (lf 3277117)) (node (lf 98967120789636) (lf 7315628109) (lf 69826572574823) (lf 3178861)) (node (lf 11745419407) (lf 186923151409220) (lf 2039929) (lf 15771861020))))) (node (node (node (node (node (lf 1106053) (lf 10603487262) (lf 1106053) (lf 1106053)) (lf 3288719377) (lf 186923151294484) (lf 136904835801273)) (node (node (lf 113811198828687) (lf 15435874371) (lf 113811198828687) (lf 113811198828687)) (lf 16980091067) (lf 1135028616763637916) (lf 3350935)) (node (node (lf 10404369013426501148690) (lf 138555109113976) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 56630687948871) (lf 127008828350631) (lf 3350935)) (node (lf 6912532487) (lf 14832738501) (lf 140203907735783) (lf 3285391))) (node (node (node (lf 4630683653) (lf 12080021539) (lf 4630683653) (lf 4630683653)) (lf 12550840499) (lf 9076798002144061571222) (lf 17114816731)) (node (node (lf 7748434236364146507923) (lf 126457259802696) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4228243487) (lf 105785658228184424664121374) (lf 3375385)) (node (lf 14832345237) (lf 8486466154191170060422) (lf 66527500755017) (lf 3260747)) (node (lf 1333122667527847944) (lf 14966972615) (lf 132507192107241) (lf 3506553))) (node (node (node (lf 4764917767) (lf 1925155) (lf 4764917767) (lf 4764917767)) (lf 3422871575) (lf 6376087579) (lf 8523735135)) (node (node (lf 98966516703378) (lf 15033204832) (lf 98966516703378) (lf 98966516703378)) (lf 1564849) (lf 140202699514015) (lf 3375401)) (node (lf 8191210140077751713934) (lf 8560226109437932765320) (lf 136905372803273) (lf 3539287)) (node (lf 1053944579064430754) (lf 123709085573321) (lf 1666398938913718322) (lf 86871082516496))) (node (node (node (lf 139273) (lf 12080414772) (lf 139273) (lf 139273)) (lf 12685107355) (lf 8389402717) (lf 8523817057)) (node (node (lf 86871553228934) (lf 15772467302) (lf 86871553228934) (lf 86871553228934)) (lf 5167980613) (lf 1053968771877191842) (lf 3391797)) (node (lf 1466531) (lf 1794255) (lf 62129722662957) (lf 3375461)) (node (lf 1433647) (lf 712787) (lf 9224480056518695862450) (lf 86871887822876)))) (node (node (node (node (lf 1204359) (lf 13087522846) (lf 1204359) (lf 1204359)) (lf 11216124826914795126800) (lf 1540282755446358038) (lf 9187586568371679461560)) (node (node (lf 10035389073414974177288) (lf 1597547) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 12685058205) (lf 53332690034719) (lf 3514795)) (node (lf 837756402579759250) (lf 98531217785703672605851654) (lf 8781695141208057757862) (lf 3211591)) (node (lf 126455045701766) (lf 1695823) (lf 140203907735727) (lf 3482023))) (node (node (node (lf 11074117765) (lf 1597603) (lf 11074117765) (lf 11074117765)) (lf 1387141674136125476) (lf 123709622509769) (lf 8389501021)) (node (node (lf 172051) (lf 136352864600136) (lf 172051) (lf 172051)) (lf 11732696719070832476190) (lf 123710025195679) (lf 3490073)) (node (lf 52231030431771) (lf 12101532530700077023300) (lf 62129454227529) (lf 3244369)) (node (lf 385059) (lf 8781650092566125265038) (lf 132507057856721) (lf 3391869))) (node (node (node (lf 11208302727) (lf 16107462768) (lf 11208302727) (lf 11208302727)) (lf 170427658059798) (lf 14832853147) (lf 69826438225983)) (node (node (lf 188435) (lf 131956428636256) (lf 188435) (lf 188435)) (lf 1515697) (lf 1843297) (lf 3522857)) (node (lf 1843359) (lf 647245) (lf 1925227) (lf 3211615)) (node (lf 7315267629) (lf 123709085573265) (lf 2007251) (lf 9664225296))) (node (node (node (lf 79174032212100) (lf 131953475846196) (lf 79174032212100) (lf 79174032212100)) (lf 9224227824150620029082) (lf 8389369933) (lf 8389533793)) (node (node (lf 18790662164) (lf 139653412798566) (lf 18790662164) (lf 18790662164)) (lf 55530236715013) (lf 13134568226422340206628) (lf 3522869)) (node (lf 6778363941) (lf 1053962173398220994) (lf 139104396091597) (lf 3506533)) (node (lf 7449485359) (lf 5839151123) (lf 138555110105268) (lf 13087506460)))) (node (node (node (node (lf 1597587) (lf 10604019742) (lf 1597587) (lf 1597587)) (lf 16174686381) (lf 122610110882003) (lf 8523849851)) (node (node (lf 5570224147) (lf 16644595832) (lf 5570224147) (lf 5570224147)) (lf 16980091037) (lf 69825498701903) (lf 3178765)) (node (lf 981886983952621714) (lf 127008023060679) (lf 1908841) (lf 3408201)) (node (lf 3288653833) (lf 5436465167) (lf 9372026984762366017742) (lf 3473779))) (node (node (node (lf 13221798021) (lf 14362632278) (lf 13221798021) (lf 13221798021)) (lf 1387141674136010772) (lf 123159866687688) (lf 139104664527069)) (node (node (lf 237589) (lf 14362116182) (lf 237589) (lf 237589)) (lf 17114325167) (lf 140202833862863) (lf 3440925)) (node (lf 10551960982613777367054) (lf 12101532530700077023240) (lf 7047258185) (lf 3473749)) (node (lf 1417379) (lf 53331750395977) (lf 1085498367650955440) (lf 3359103))) (node (node (node (lf 11208417415) (lf 16912769148) (lf 11208417415) (lf 11208417415)) (lf 16644513972) (lf 9224371956933029675162) (lf 1148555360443547838)) (node (node (lf 5838725143) (lf 15435874404) (lf 5838725143) (lf 5838725143)) (lf 581699) (lf 15101321437) (lf 3260715)) (node (lf 1843345) (lf 876623) (lf 1007723) (lf 3375457)) (node (lf 11879686309) (lf 123709085556881) (lf 2023635) (lf 123154966773776))) (node (node (node (lf 9887797121271134789636) (lf 13422362691) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 33538661785629) (lf 139103322218715) (lf 3162371)) (node (node (lf 1269787) (lf 16644923512) (lf 1269787) (lf 1269787)) (lf 109964384813188) (lf 1892455) (lf 3506487)) (node (lf 55528894275589) (lf 7315529805) (lf 1080994218401956012) (lf 3457383)) (node (lf 11879702695) (lf 6241804357) (lf 17114783975) (lf 10469802012)))) (node (node (node (node (lf 1409359877) (lf 131951999451166) (lf 1409359877) (lf 1409359877)) (lf 434227) (lf 119311441649815) (lf 8255135803)) (node (node (lf 10403111059) (lf 17047249022) (lf 10403111059) (lf 10403111059)) (lf 9298010295745849426076) (lf 52232909938719) (lf 3293455)) (node (lf 10537361557) (lf 118211393151111) (lf 7047274597) (lf 3539273)) (node (lf 7046832137) (lf 6375989263) (lf 62129856946225) (lf 3375481))) (node (node (node (lf 4764803079) (lf 1335396) (lf 4764803079) (lf 4764803079)) (lf 9002839869819446395028) (lf 1794139) (lf 1139548160517701820)) (node (node (lf 29139004465157) (lf 131955757547606) (lf 29139004465157) (lf 29139004465157)) (lf 1144019321196232862) (lf 140202699612319) (lf 3490079)) (node (lf 12819095703) (lf 114912455614601) (lf 8121032777) (lf 3408215)) (node (lf 1532079) (lf 53331750363153) (lf 1007667) (lf 3506559))) (node (node (node (lf 73735) (lf 13087703092) (lf 73735) (lf 73735)) (lf 8254906427) (lf 53332555816989) (lf 8523849849)) (node (node (lf 5838659603) (lf 16643981412) (lf 5838659603) (lf 5838659603)) (lf 1630403) (lf 1013431976714764496) (lf 3178801)) (node (lf 417827) (lf 1679555) (lf 2056427) (lf 3490145)) (node (lf 15906218149) (lf 132506252353681) (lf 2056371) (lf 131951059927056))) (node (node (node (lf 43432789794823) (lf 15033172035) (lf 43432789794823) (lf 43432789794823)) (lf 11658900734477227884572) (lf 123709890863261) (lf 3252619)) (node (node (lf 50031738740763) (lf 17047576702) (lf 50031738740763) (lf 50031738740763)) (lf 56630151028807) (lf 13208364209916567142438) (lf 3326269)) (node (lf 1368103) (lf 7315496973) (lf 69826438291535) (lf 3195245)) (node (lf 16040452263) (lf 1531274456344330260) (lf 25233924200) (lf 131951865233436))))) (node (node (node (node (node (lf 1204357) (lf 10940039198) (lf 1204357) (lf 1204357)) (lf 3288702993) (lf 1761367) (lf 1121531563521933528)) (node (node (lf 927828394321764486) (lf 15436636262) (lf 927828394321764486) (lf 927828394321764486)) (lf 139100906021045) (lf 1826911) (lf 3416479)) (node (node (lf 120407194837147) (lf 139654620758136) (lf 120407194837147) (lf 120407194837147)) (lf 56630151012359) (lf 131407143297191) (lf 3547567)) (node (lf 6912598055) (lf 15906480325) (lf 132507192058063) (lf 3309935))) (node (node (node (lf 4630814725) (lf 12080930868) (lf 4630814725) (lf 4630814725)) (lf 12148170899) (lf 9076770979996205891734) (lf 17114816699)) (node (node (lf 1220629) (lf 13422649416) (lf 1220629) (lf 1220629)) (lf 8523341871) (lf 105785658223678075989245982) (lf 3408153)) (node (lf 8117414155484147122316) (lf 1646665) (lf 8121032807) (lf 3293515)) (node (lf 1333122667527831560) (lf 16040714439) (lf 132507192107217) (lf 3539321))) (node (node (node (lf 4765048839) (lf 1335403) (lf 4765048839) (lf 4765048839)) (lf 4228177943) (lf 8255135771) (lf 8523735103)) (node (node (lf 98966516703364) (lf 126458870415456) (lf 98966516703364) (lf 98966516703364)) (lf 12685090993) (lf 8265145767599913156766) (lf 3408169)) (node (lf 1302685) (lf 8560262138234951729288) (lf 136355549880550) (lf 3391835)) (node (lf 1417261) (lf 132505178595529) (lf 2023669) (lf 9663963152))) (node (node (node (lf 4899086345) (lf 126455917625396) (lf 4899086345) (lf 4899086345)) (lf 12819325083) (lf 6510321693) (lf 8523751521)) (node (node (lf 1543675913) (lf 131956831289446) (lf 1543675913) (lf 1543675913)) (lf 55530505183301) (lf 55531981545509) (lf 3424565)) (node (lf 1859747) (lf 1925327) (lf 68726792429645) (lf 3391845)) (node (lf 3288719399) (lf 745555) (lf 16980582645) (lf 10940022812)))) (node (node (node (node (lf 1335431) (lf 109961766567966) (lf 1335431) (lf 1335431)) (lf 11879702673) (lf 1540278906820018198) (lf 1121531562716496056)) (node (node (lf 7674638247921714299016) (lf 16107044931) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 16980091061) (lf 53332690001999) (lf 3547567)) (node (lf 981871590655615122) (lf 98531217821735768159698950) (lf 9076843046387410583718) (lf 3227975)) (node (lf 3288653861) (lf 5436465223) (lf 132507191861423) (lf 3359091))) (node (node (node (lf 13221601413) (lf 13422362659) (lf 13221601413) (lf 13221601413)) (lf 1387141674136125460) (lf 136904298930391) (lf 14020088513050138345532)) (node (node (lf 3556941843) (lf 138551887888456) (lf 3556941843) (lf 3556941843)) (lf 12819325087) (lf 123710025162959) (lf 3522841)) (node (lf 52231030431767) (lf 12101424440460528091144) (lf 7584161893) (lf 3342673)) (node (lf 876591) (lf 1712209) (lf 1085498367919587536) (lf 3416479))) (node (node (node (lf 13355786375) (lf 16643981347) (lf 13355786375) (lf 13355786375)) (lf 170428463366166) (lf 14967070875) (lf 14093884496544365527102)) (node (node (lf 5838659603) (lf 136354475212896) (lf 5838659603) (lf 5838659603)) (lf 104466222612656) (lf 6510338129) (lf 3162411)) (node (lf 1286289) (lf 745549) (lf 893035) (lf 3277151)) (node (lf 4094009381) (lf 123709085556937) (lf 2007219) (lf 13087408144))) (node (node (node (lf 24740152582149) (lf 136351522422836) (lf 24740152582149) (lf 24740152582149)) (lf 1548349) (lf 6241755165) (lf 8121098337)) (node (node (lf 153933104447496) (lf 16107044971) (lf 153933104447496) (lf 153933104447496)) (lf 6778626117) (lf 13134550210374361710628) (lf 3359031)) (node (lf 3557072901) (lf 1679437) (lf 139104396091565) (lf 3539301)) (node (lf 4228243495) (lf 6107586579) (lf 17114800375) (lf 109961632350236)))) (node (node (node (node (lf 873787397950718084) (lf 126454441230366) (lf 873787397950718084) (lf 873787397950718084)) (lf 16174686353) (lf 119311441748167) (lf 8389615707)) (node (node (lf 82814444134824463330082835) (lf 16912449603) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 139100905971885) (lf 53332689936415) (lf 3244301)) (node (lf 1286173) (lf 118210990497927) (lf 62129454243941) (lf 3424585)) (node (lf 7046750217) (lf 6375989319) (lf 8855513644349823500462) (lf 3506547))) (node (node (node (lf 7231862348606289805445) (lf 15033172003) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 6936804533563976614036) (lf 136354476007638) (lf 1139548161054703836)) (node (node (lf 3556941829) (lf 126458199326806) (lf 3556941829) (lf 3556941829)) (lf 17114325151) (lf 140202833862815) (lf 3490077)) (node (lf 10671579287) (lf 12101532530700077006856) (lf 66528037642313) (lf 3490133)) (node (lf 1532077) (lf 62127843418185) (lf 1085497268139327664) (lf 3383707))) (node (node (node (lf 13355901063) (lf 17046683683) (lf 13355901063) (lf 13355901063)) (lf 1531963) (lf 1810525) (lf 1148555359906676926)) (node (node (lf 188423) (lf 876644) (lf 188423) (lf 188423)) (lf 680003) (lf 15101321433) (lf 3309867)) (node (lf 1335331) (lf 876635) (lf 1941739) (lf 3408225)) (node (lf 15906250925) (lf 132505178579089) (lf 2023603) (lf 9664495632))) (node (node (node (lf 17043571204103) (lf 13423370312) (lf 17043571204103) (lf 17043571204103)) (lf 68723570810925) (lf 123709890977949) (lf 3187075)) (node (node (lf 32437673631771) (lf 16912449643) (lf 32437673631771) (lf 32437673631771)) (lf 112163408068740) (lf 13208364209916567371846) (lf 3522871)) (node (lf 88255274414894044026257412) (lf 6241755205) (lf 1135037413930401964) (lf 3506535)) (node (lf 12819243183) (lf 5570600981) (lf 17114783959) (lf 126454307012636)))) (node (node (node (node (lf 2483101701) (lf 136350046027806) (lf 2483101701) (lf 2483101701)) (lf 3959857203) (lf 122609976533143) (lf 17114833147)) (node (node (lf 12013723795) (lf 117661166649416) (lf 12013723795) (lf 12013723795)) (lf 1564735) (lf 69825364418639) (lf 3457297)) (node (lf 12684861595) (lf 127008023044231) (lf 66528037642343) (lf 3162443)) (node (lf 1333091880531165192) (lf 14027448519) (lf 7584210993) (lf 3408249))) (node (node (node (lf 2617368583) (lf 15435874339) (lf 2617368583) (lf 2617368583)) (lf 9002857884217955877012) (lf 6376104027) (lf 9335178535360133824700)) (node (node (lf 3557007381) (lf 136353804124246) (lf 3557007381) (lf 3557007381)) (lf 12819341497) (lf 140202699579599) (lf 3522847)) (node (lf 14966579343) (lf 128107668906183) (lf 136905372803303) (lf 3424599)) (node (lf 1925295) (lf 62127843385361) (lf 811091) (lf 3211649))) (node (node (node (lf 4899020807) (lf 109963242962996) (lf 4899020807) (lf 4899020807)) (lf 8254873627) (lf 8389369947) (lf 8523849841)) (node (node (lf 5838725143) (lf 16912449636) (lf 5838725143) (lf 5838725143)) (lf 1728707) (lf 1859683) (lf 3211569)) (node (lf 811043) (lf 1794253) (lf 1941613) (lf 3514795)) (node (lf 15906349229) (lf 8265082710607389065360) (lf 1859795) (lf 136349106503696))) (node (node (node (lf 43433863667727) (lf 15033983072) (lf 43433863667727) (lf 43433863667727)) (lf 11658900734476825231388) (lf 139103322218653) (lf 3260675)) (node (node (lf 10404224882845128286226) (lf 136355548954736) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 56630687899719) (lf 13208364209366475784230) (lf 3211583)) (node (lf 385063) (lf 14027432133) (lf 69826438291503) (lf 3244397)) (node (lf 16040583343) (lf 186923151409172) (lf 136905775456441) (lf 136349911810076))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x902485c2ff0815 0x103211bc2370b9e 0xad40e2490d87ca 0x1ebc3b3490f8562) (w 0x1a4439d84109223 0x124c07889138d4a 0x19042e4863c922b 0x190624984108c7b)) (q (w 0x87448bc0bb045d 0x17dc25f84209233 0x24763db873a9237 0x2486208891f8e26) (w 0x248e27d85c10499 0x1a2c34687750dea 0x60c20887410e86 0x1bba492c2ff0a52))) (q (q (w 0x24a635289278f6e 0x24ae10e80ed0496 0x1ebc3d6492d8176 0xa9c0bf82488f5b) (w 0x19ec33e86d30362 0x36c076492f8006 0x17542ed86509263 0x47404d810c9267)) (q (w 0x24d61328114823b 0x103249bc91d0d49 0x87412549398b86 0xffa49ec0df1277) (w 0x17dc212493f87ca 0x1ed63db87b49283 0x250e1f280df081d 0x108e21185d50851)))) (q (q (q (w 0x8ba214c4af0622 0x35432049458166 0x17a42f589048c83 0x25262e88636928f) (w 0x252e468814d1041 0xabe15782b30389 0x18ea159c4e109ed 0x1edc398494d8c3e)) (q (w 0x53440f494f8e76 0x1e8435a4951919e 0x151448149538dce 0x182c30885ef1162) (w 0x243c2c6820092ab 0x171c3074957838a 0x1eac39046118c22 0x256e1ec84dc92b3))) (q (q (w 0x25324aec28f1299 0x2586147895f8bd6 0x102c4b1c94f0801 0x1e3c2e2496587ca) (w 0x179c303478f8d22 0x17c42a1860692cf 0x231c45088cf12d3 0x1b9e3d086e692d7)) (q (w 0x1d024b6c2b70ca9 0x1b8a4b7c7750f1a 0x1ebc3994971924e 0x1d763af875c92e7) (w 0x416223825f0209 0x97e34386e50461 0x182a223c315084d 0x12cc21249758bce))))) (q (q (q (q (w 0xff61f283fc92ef 0x108a4bcc61f0c71 0x1514308497b862e 0x25fe2eb823a92fb) (w 0x8c24c0c6ef0491 0x17cc4614983843a 0x1edc3c549858bde 0x179c438478b8ee2)) (q (w 0x177431c49878bd2 0x1a3435b49898b9e 0x1b5c3a887268d6f 0x182a4c5c1b106b2) (w 0x22b444f898d8be6 0x17ac2f3886e931f 0x264e18b80169323 0x17ac4cac28f0c75))) (q (q (w 0x6c434286d8932f 0x26662e684268db3 0x266e37287af0f3d 0x267614c85eb0c75) (w 0xdfe1a3837f0691 0x5a4cfc7af0dc9 0x18f244ac851112a 0x1baa4d0c4810ada)) (q (w 0x269639b89a38ebe 0x1cd24d3c4010462 0x10044d4c76b0f1a 0x170c20149ab89de) (w 0x1d7c39b42338466 0x26be2f78608935b 0x18f24c9c2dd1325 0x1edc3b849b18abe)))) (q (q (q (w 0x11524dac7651367 0x11ec26e49b78c42 0x26ee23c836c9373 0x6c24dec5c30801) (w 0x17bc30546d78dae 0x270623f899c937f 0x1bc24e1c3870b5d 0x874372824b0d0e)) (q (w 0x203400b49c59306 0x11ac08d480d900e 0x1b9e37387b0938f 0x1b1a4e4c21d0459) (w 0x1d124e5c6e50f5e 0x273637b84130d1e 0x8ba314c6290bc9 0x25643c149cf8b86))) (q (q (w 0x1e8439f49d186b2 0x1e8438b473f8f76 0x274e30f86508e2f 0x1b4c4eac79b0cf5) (w 0xa5c0e249d78006 0x27543914287850e 0x1c8a4eac3590006 0x1ebc38a49d98f36)) (q (w 0x11e422a49db8e66 0x87412449dd820e 0xa2414d81c493bf 0xa6e24089ba8513) (w 0x1a0a4ddc17109dd 0x16fc27546838d0a 0x1ccc3b383fb0d0b 0x1d7c3a147678d0e)))))) (q (q (q (q (q (w 0x6824f1c6f513c3 0x18842f249e582e2 0x119c05f83fe93cf 0x27ae129860893d3) (w 0x14d427749ed8bd2 0x7d40c549ef82e2 0x27ce0fc818a93e3 0x58c2e489f58ca6)) (q (w 0x27cc32c49f780b2 0x27dc303841913e7 0x27e60b1818a93ef 0x27d24fdc1f900b2) (w 0x19b445e49f58c3e 0x1fc24ffc3e513fb 0x9e405d81471262 0x1a9c375821d045e))) (q (q (w 0x1ccc39b86870d1a 0x27fa500c0bb07fe 0x28040c581f50b6a 0x21b24ffc46502c6) (w 0x280e1298a018cda 0x280a502c3e50815 0x27fc0c581f50b6a 0x106421a833b098e)) (q (w 0x172431286070c12 0x17c41d289fb0ca6 0x140c02c8163099a 0x58c2f889f30a0e) (w 0x16ba4f9c50700b2 0x19424fdc5b503ae 0x18442e489ff8832 0x17243034a038c12)))) (q (q (q (w 0x281e32c86530832 0x28262d789fb0aed 0x932505c6270389 0x8742088a0d93c6) (w 0x35448a4a0f81b6 0x28463af871a922b 0x1a3c3574a138d96 0xfea50ac0f30d5f)) (q (w 0x2d43f44a1785d2 0x19f433d80029433 0x19f634889808cf7 0x23824c0c17111c1) (w 0xc5450dc8b105d2 0x10141ff83e51186 0x8c4375868d0e6e 0x260605d821d1302))) (q (q (w 0x287620289db065d 0x26064f984651301 0x1fba50fc1711169 0x170c1ff4a21829e) (w 0x2602512c2311447 0x276c19949818cc2 0x16d41c18576944f 0x27b443945778b62)) (q (w 0x28ae29a83329453 0x28b62f4866110e5 0x1984517c25310e5 0x27cc4c08a2d0c12) (w 0x3c24c0c5030be2 0xfc431449f380ca 0x28ae0358a2a8c53 0x28b642f82e910c9))))) (q (q (q (q (w 0x1fba518c6d90f11 0x1a3c3664a3380d6 0x1bde34786f68d9b 0x1bb251ac0bb1305) (w 0xbac451468f8d1e 0x275c0d84a3785e2 0x28e61dd832c93af 0x922369c6d30361)) (q (w 0x1ac1994a3b8b82 0x28fe29a88da947b 0x712391c72306b1 0x14b41964a418502) (w 0x27fc3034a4385d2 0x22bc4ffc5e70c3e 0x27c42da4a459162 0x177411f4a4782c6))) (q (q (w 0x5a44398299133a 0x3cc0d180a70176 0x1a2c34686ab0d96 0x14d419987190e36) (w 0x200c2f382e900d6 0x5f417c890911c2 0x29144fb846708ae 0x140c02c81630be2)) (q (w 0x28ba345c3150a0e 0x1a1c39984050176 0x1ac29a83330e2a 0x27fc30488e105d2) (w 0x140c2f882f90bce 0x27dc48446cb8a0e 0x17c4522868b0d96 0x141c281805902c6)))) (q (q (q (w 0x1ebc353468b862a 0x244438a46cb8dca 0x1cce05a87ee8e37 0x8ea4fbc9110d8d) (w 0x2ec11841d983b2 0x34c154892c93ff 0x1c663c68718948b 0x2ec50c4a498d56)) (q (w 0x292e05082289433 0x8fa526ca4901e5 0x199c3454a4f8436 0x93a529c98114a3) (w 0x5144074a5581a6 0x94c42f8a4b148a 0x15b41b686210bca 0x7ec0fc81f50b62))) (q (q (w 0x18240b1818b037a 0x107420b88a90bce 0xb7445586070832 0x141c28180590be2) (w 0x179c18d83150a0a 0x29662f8860894af 0x5bc4974a5b8bce 0x9c406680d702d6)) (q (w 0x1ff412689ff045e 0x1a1c0a386ef0dca 0x207435286a70d22 0x23bc4478a4501e6) (w 0x21b410e80bb1096 0x2052343c06b04a6 0x28741748a2d148a 0x115c14d8a1900d6))))))) (q (q (q (q (q (q (w 0x94c5258455028a 0x6fc0de82f905ba 0x58c0c581f903f6 0x18842f2862100b2) (w 0x16c41d7856d06da 0x106420e8687148e 0x141c0be85f105ba 0x6fc2f3831b062a)) (q (w 0x1640b1818b03ea 0x1a2c5298a5714b6 0x7ee28185051302 0x3c214dc45913a9) (w 0x7ec30344199252 0x7ee2f385030be2 0x179c0fd84170c0d 0x1a9a0fdc5030be2))) (q (q (w 0x19d4001441792e6 0x7d42bb45058cee 0x1640b1818b0366 0x240447c85070a06) (w 0x7d61548a548367 0x237a0d9ca510365 0x19d64c3857782e2 0x6ce4c081fb0365)) (q (w 0x8ec0fdc28d1001 0x94c07680a7016a 0x1a9437a824d0436 0x1cec3a186910d1a) (w 0x5f417c80db081e 0x19de0d988c107ca 0x103c343c91d0dc5 0x1a2e1f280db146a)))) (q (q (q (w 0x1aac364c78d0d91 0x1a2e17c868a8dcb 0x36c4988937081d 0x15dc3454a4787ca) (w 0x19dc43881b31182 0x292e506840e8cef 0x261c528c0db043a 0xbe446083e50cee)) (q (w 0x27fa33bc1b302fa 0x15745054a538d1e 0xffc20b80ec9417 0x296e20b83fe94af) (w 0x29760ac815d13fd 0x19da52fc0d701e1 0x1e8435446779302 0x260630f86528d53))) (q (q (w 0x28ba4f8c16313e1 0x1bd4127829f1302 0x294420787430d1a 0x230a346c3e501b6) (w 0x5f40b1868d13ea 0x21b2346c5e70c12 0x5f42488a0f0cce 0x27d633388bc8e87)) (q (w 0x179c30482530e86 0xcec34689f10b6a 0x19dc2f38607086a 0x13342f882f90366) (w 0x6ce283850300b2 0x93219dc6cb0461 0x2dc0794677843a 0x5c429a81a28d1b))))) (q (q (q (q (w 0x1a44377824c8e87 0x8ba517c0d30d23 0x3c24d1c6ad1346 0x1ac4074a619492) (w 0x28ac509874294c7 0x1edc3894a1380d6 0x1d7c3b684f294cb 0x29a63db86c494cf)) (q (w 0x129c1ac89590e99 0x29061458a4092b3 0x22cc507825310c5 0xe9430383210866) (w 0x194c32c85c9090e 0x5f40c581f9140e 0x16416e82f902c6 0x6cc28385030be2))) (q (q (w 0x22cc5078862940f 0x121c1d283210866 0x280c2e485e90ca2 0x5f450386090c1e) (w 0x16416e82f90be2 0x141e0d985070a06 0x17a41f28a5110e5 0xc5421988c30c0e)) (q (w 0x284a307c2f90be2 0x22c417c88e105d2 0x5f44698a290c1e 0x17c428181b30a0e) (w 0x141e36681a08a07 0x1d92307c4c30849 0x1bbe3778a038f6e 0x8c4503c5c109d9)))) (q (q (q (w 0x1e843768769141f 0x1bb63d987b10e0e 0x1da62da83830b61 0x13da3d8c06b0349) (w 0x24fa509c40f0b7e 0x2632514c0b508e2 0x75411c498d885e 0x75c31c85dd03ab)) (q (w 0x294623883fe83af 0x3de07b80f91315 0x193a07cc41701d5 0x182239fc90d0e7e) (w 0xcda535c5f10a7e 0x3e420049db93b6 0x2632537c0b514db 0x12bc2104a718bd2))) (q (q (w 0xa760a9829c94e7 0x29d61f884a90841 0x29de21584d7084d 0x29e603580650fa1) (w 0x29ee14788f91481 0xa0e14182910389 0x3aa148c4b70ca9 0x25bc2074a7d94b6)) (q (w 0x8e2540c4fd14ff 0x2a0e0db822502f2 0xcca075ca4901d5 0x16fc27d4a858e36) (w 0x9442e18412950f 0x8ca128c6f30e82 0x8ce05f827908e2 0xaa406f84a304a1)))))) (q (q (q (q (q (w 0x22a42a288f084a3 0x26a64d484ea9513 0x102a545c55f0c71 0x1e343ba4a8d8e82) (w 0xf9451684008eeb 0x60c27d4a8f864e 0x29a653487709523 0x1942549c07901ed)) (q (w 0x299c39b4a958af2 0x1cd437482328e6f 0x299e4d284028467 0x18423b5c78d0ed5) (w 0x177411d4a978a7e 0x2a2c2794a998c76 0x90411d81690bba 0x14f429388a48483))) (q (q (w 0x2a7617488dc9537 0x62e0fc80550315 0x8da0fcca030e75 0x13c287473b814e) (w 0x2a7e23887fe9407 0x2432550c52f11b9 0x128c551c93f129e 0x2a9e2ec8652954b)) (q (w 0x8e2554c5f50a26 0xcda555c5cb0bc2 0x17e42894aad877e 0x1a0e3418002955f) (w 0x46408d807101ed 0x2ac62fa850a80e3 0x1c2559c4b10845 0x1ec03c80f704f6)))) (q (q (q (w 0x1ad435d81350266 0x1e62fc850e80e3 0x3de29c853311b5 0x13e213dc5790ca5) (w 0x76411e46b589c2 0x1aee258894083b3 0x18ec0ee847b0ae9 0x175c11c85d10c72)) (q (w 0x13ea55ac5e90c16 0x2ae617f8ab789c2 0x2a0255dc1dd0c79 0x194a55ec57b05fe) (w 0x15041a44abf9416 0x82c3e84ac187b2 0x29941994ac39156 0x1406147718ee2))) (q (q (w 0xcac2004a65801a 0xa4c14281c4958b 0x2b2605f8a50958f 0x25f235fc7070d7d) (w 0x16345054acb8866 0x1c2a566c6590caa 0x1c2e179835913b2 0x276629e85391155)) (q (w 0x282c0e282b90ca9 0x19a433189088573 0x195c2e88658959f 0x196617488de8caf) (w 0x76c0bc4ad1915e 0x58c0c5402d805a 0xb60b0802c8317 0x8a20c6c1630319))))) (q (q (q (q (w 0x15642ca41db82ca 0x16562ac85968453 0x1392191c2dd0645 0xb7419044e585c2) (w 0xbde16d82f68643 0x10a217ac2db05e9 0xb741924429885a 0x15d62ab8574864b)) (q (w 0x5ea0bcc16102f1 0x179c33a417b82c2 0x15ae2a7856a8b2f 0xc2a179c2d305e5) (w 0xb54187430b85aa 0xc3616a830c861f 0x16022c1c5510b05 0x154c27145818aa2))) (q (q (w 0x5de0ac817689c7 0x75a33ac51b1571 0x70454141d7852e 0x2ae62908abc9507) (w 0x24ba120c5eb0481 0x1a04001492f82b2 0x19e633c80028d03 0xa2001c67f0005)) (q (w 0x1a4c02440298d12 0x25e35180968093 0x6c233fc6cf0361 0x1b540d846898da2) (w 0x7ce36d81f28363 0xd62130c6f904c1 0x1c841ac46938e3e 0x1b3e39283588d47)))) (q (q (q (w 0xd62368c72706b1 0x1d1c22443598e52 0x11263a484488dab 0x1712271c76309c5) (w 0x1e4c2e246db8f22 0x1c7e3cc85c48df3 0x1712390c7970b89 0x1edc35c45c58f2a)) (q (w 0x25e3db80968d73 0x1b52130c7b704c1 0x1ebc36d46d58f5e 0x1a7e3c6869e8db7) (w 0x1be2014c78d0051 0x1d7c35646f98f42 0x1af63af86bc8d5b 0x1122024c75f0091))) (q (q (w 0x1c1c35044498ebe 0x19fe3d4867e8d43 0x1df2349c7a90d25 0x1eac33c47078f56) (w 0x1a263d586888cf3 0x1b02351c7ab0d45 0x1e6c38746c18f36 0x1b863c286e08e1f)) (q (w 0x6c2001c7850005 0x1e1436741b18f0a 0x1a763a8869c8d9f 0x1a02359c7510d65) (w 0x1d4436846818ea2 0x1bf638286fc8da3 0x5a1b1c363002d 0xb6c00b42df85be)))))))) (q (q (q (q (q (q (q (w 0x1c16446801685b7 0x5a168c2d1002d 0xb8400b42dd85ba 0xd761ae801685c3) (w 0x5a1b4c369002d 0x21dc00b47259106 0x1ca644c80168e4f 0x5a3a3c89d002d)) (q (w 0x21ec00b47499122 0x1d7e44380168ea3 0x5a3b1c87f002d 0x1f3c00b477d90ba) (w 0x5e3f680168f0b 0xdb200ac01506d9 0x2c1b6478d905a 0x46008836c8017))) (q (q (w 0x13921b6c8490f19 0x211c38244e582ce 0xb4641582d08e0b 0x138a170c16705c1) (w 0x20f439244e382be 0x1c9e41887268e4b 0x1d1a394c8550e51 0x21343a4474790b2)) (q (w 0x1d4641a87508e93 0x1d8a3afc8410ebd 0x209c3be47639072 0x1e163e487848efb) (w 0x75a00bc7e7002d 0x5c450741d78bd6 0x1e460b884f28f1b 0x1e4e29e85331145)))) (q (q (q (w 0x2c00880151129 0x1bdc125479591ea 0x15d40ef863a8f2f 0x1e6e4cd822e8f33) (w 0x153c0e683791315 0x19ea3d0c4ed09de 0x103420883ed0602 0x21b42bd88668823)) (q (w 0x238429589028f53 0x2054298880e8f57 0x146429588e68f5f 0x1e663cc86368f6f) (w 0x4d23e4c3cb09b9 0x4d403d81331526 0x1ba43b584ec80f7 0x8e23f6c5b90f9f))) (q (q (w 0x2a0c112882d8062 0xfa41f389d49093 0x21de05a840490bb 0x22bc03583bb066d) (w 0x293419b487b95a2 0x220e20b840490ff 0x119c05a888781e6 0x8dc0b484ee911b)) (q (w 0x10141fd80a70b7e 0x22660ee85749123 0x22464b989111121 0x18ec11c83891131) (w 0x22662e885d70c72 0x267c4b989bd045d 0x26f630f8654913b 0x8ec01881dd02f1))))) (q (q (q (q (w 0x18f431d85dd0472 0x894424823a8063 0x84c10781c49093 0x84e066867a841f) (w 0x283e2e082210f41 0x13842bd818309f1 0x2a0e2ed8426949b 0x120a549c1830d69)) (q (w 0x91c0d24abd8712 0x8844eb4ad381e2 0x2b560d1824902e6 0x2b5e0ad81590341) (w 0x188425d83f113b9 0x1b343578ad293bb 0x20540a587d695a7 0x2b6e06b868295b3))) (q (q (w 0x3cc07880b9015a 0x33405680ec95bb 0x18402e868295bf 0x2b8e56f8add15c3) (w 0x1a0c11080cd0495 0x5b40c0817f0db2 0x2b960d381a502e6 0x2b9e06682230495)) (q (w 0x2b865738ae115c9 0x2a82572c0a70801 0x130c4de4aa18a72 0x17dc4de4ae98bee) (w 0x2bb622b89b095d7 0x32e05680cb01d9 0xeac577c4b90f29 0x2bc62fb898115d6)))) (q (q (q (w 0x2bce05382c3046d 0xffc57ac5c30495 0x1a9c3528973124e 0x2bcc57bc0d301da) (w 0x2bc414f82b7103e 0xe2422b857503ba 0x241c30f89790c76 0x166433788bf0cce)) (q (w 0x5a411f4af38bd6 0x188c31d4af9814e 0x2bf615b8aea95f7 0x34c0784aff8986) (w 0x33405480ec9603 0x2c0e1c4863a8153 0x2bc630f897915e2 0x1e52582c3111235))) (q (q (w 0x2bca25dc4c10976 0x63c5074af3851e 0x2c1e1748336941f 0x6041264b0980d6) (w 0x2c362bd84f69617 0xbc40144b0f89c2 0xa60b980610172 0x34602e80d101e1)) (q (w 0x5640af84ed1075 0x84e06b82129623 0x92a589c06b01e1 0x38c4bd4b1581a6) (w 0x3c40588ada92f7 0x4ca054c0f30152 0x158427540b18d7e 0xb4c16c8881112e)))))) (q (q (q (q (q (w 0xab40d8870295b7 0xacc4754b1784b2 0x196a58cc2f9062a 0x19b44824b1b8bee) (w 0xfea579caf30cde 0x25e258ec2d705a6 0x15e42d94b1f8ade 0x6ac0d7820c9643)) (q (w 0x2c8e4878aea8357 0x3ca592c9790ade 0x10c0d14b27814e 0x1b34357805d01e2) (w 0x2cae2b7890e9653 0x8342b587070dbd 0x15aa383c1cd06ea 0x68a596c6930ef6))) (q (q (w 0x153c5964b2f80c2 0x2cc60b481a2965b 0x2cce106867f0db9 0x1a4e1e186930e55) (w 0x1cae2fc83150841 0x93259ac1cd0ad5 0x1abc37b80f1032a 0x141436e820c966f)) (q (w 0xb541698a2a8dbb 0x1d3c37081aa9673 0x293a0d5c4a712b2 0x13b436d86e182d2) (w 0x154c276474f9222 0x293e2e084fa92b3 0x2cee0f481e7049d 0x2cf60ad81590345)))) (q (q (q (w 0x2cfe2b382ef0ecd 0x1ad2022c04509f5 0x2cda5a0c1ed03ce 0x1b7c110867901ae) (w 0x1f8a5a1c20d1666 0x16144754b458296 0xadc57586571202 0xa3c11f4b47968a)) (q (w 0x2d265a388210bd6 0x2d2e03080b901e5 0x29c0738b311691 0x93c10d85c307fe) (w 0x7b40f38a930492 0x2c745a58b4303d2 0x1b344b989b315be 0x1e7c3ce86f70d5e))) (q (q (w 0x2cc624385fd0f4e 0x17f4276876b0f45 0x201c5914b4d89c2 0x2d1c41088231036) (w 0x71c0e681c9169a 0x215c57e88049647 0x22240d54afd90a6 0x2cc41aa835106ae)) (q (w 0x6ae2438b2315fa 0xffc20282ef10b9 0x2b44ea4351963a 0xfec1ff82ef06ab) (w 0x25cc5a580d1163a 0xd5e3d3879f0d5e 0x6641ab81af0f41 0x17042e18221163a))))) (q (q (q (q (w 0x2cdc4b9891101e2 0x17f43d3879f0d5e 0xa3c59241af81a6 0x214c42b884b0bd6) (w 0x1a0a0abc157108a 0x5cc07980f10122 0xa3c0fd43578332 0x123424b81ae83f7)) (q (w 0x199424381570356 0x1120d5caf30cd6 0x1d404640438086 0x129c041834f008b) (w 0xd341ce804480eb 0x1d4c34b869b00ea 0x2c7405a8ae30cf6 0x33406b80f31696))) (q (q (w 0x1a844b9806501e2 0x17f43d3879f0d5e 0x814103848702ae 0x1d635787a6808b) (w 0x34c046c5fd01e2 0x6ac032804502af 0x19943358af3099e 0x2e405686dc808b)) (q (w 0x1c1c27641ab9646 0x2cdc59d81990b82 0x6be35786f701e2 0x16fc1b88b3509d9) (w 0x3cc1ff84050332 0x86c0b48b48873b 0x79c5a082490346 0x1b3437b81ab03d2)))) (q (q (q (w 0x2c743ce89b30f4e 0x29c2fe879f12e6 0x129e5a288228357 0x205c48785851301) (w 0x208440e881b100e 0x2d3425385f70986 0x1c1c10681c70392 0x1a8626188208d37)) (q (w 0x5a411f85eb094e 0x79c12481a30436 0x6ac0fd869b03d2 0xe7405380e7016a) (w 0x2b8c33c87810dbe 0x1abc37b8b4b163a 0x33406b89730d9a 0x1e9c3cf8911035e))) (q (q (w 0xdd459a41ab8bfa 0x17ac147874e83cf 0xe762e185c10b7a 0x6aa34dc6a11211) (w 0x2c420d5c66b0cca 0x19ac0d581ad0e0e 0x6ae2fe879f1222 0x1c8c369861d0e9d)) (q (w 0x1a8648488fb0bd6 0x2bac36ec29f0491 0x51c4004707873a 0x1a8438387539042) (w 0x1a860fd818f09ce 0x1e62a0831500f1 0x1c1e48188b111da 0x155c40e88071655))))))) (q (q (q (q (q (q (w 0x17ac5758979056e 0x137c38387531113 0x1a840d184ed02fa 0x1a8659e891103f6) (w 0x9243a7825d0559 0x16d20c7c18f09ce 0x205c2a0874f8b0a 0x1c1c261880f103a)) (q (w 0x68c276817d09be 0x7ec2f5839d031e 0x2a4c1fb86a10d36 0x1c0459a85830ece) (w 0x2d433d87810f12 0x80c5a58b1d15c6 0x35c59e891112e6 0x3cc05380f1019a))) (q (q (w 0xfde27084ea831f 0xef41d983b9031d 0x6ac0328207040a 0x26cc3ae84d3075e) (w 0x1e9437b86af0d9a 0x17f43d3879f0f3a 0x68a0c7c6650cd6 0xd5c59741ab80d6)) (q (w 0xd5e3bd87810a0a 0xece2f5828f12f1 0xd3e1a9834f0785 0x134c0d7c065035d) (w 0x1abc488875d01e2 0x17f43d3879f0f4a 0x19ac022818f01a6 0xdec279404595e6)))) (q (q (q (w 0x177431d418f86ee 0x17ac1478353847e 0x13ac14789b08787 0x23dc4b088fa8d43) (w 0x7a40f581348e03 0x1d4e1bd84ea83d7 0x2bf622c846306b1 0x195a1a9c5eb06a5)) (q (w 0x23ac34d8b238b0a 0x2a4a592c9011212 0xadc59286570af2 0x2cae48488210d36) (w 0x3cc06980a70786 0x1e7435789b301e2 0x5a40cc85fd0f4e 0xfe42774b2f88ae))) (q (q (w 0x1abc59b80ed0b82 0x2cd41fc84f29663 0x63c594867b0efe 0x1abc0798b31019a) (w 0x1e7c48886af1696 0x2d0a59bc5fd0f4e 0x9240f482ad0352 0x1c0c59a84ed0b82)) (q (w 0x1940ca800306ae 0x3340698b3700c2 0x2ca4488818f1662 0x1e7c37b86af0d9a) (w 0x1c0459785fd0f4e 0x2bcc022866508ae 0x214c4b08856831f 0x225c4b0889a832b))))) (q (q (q (q (w 0x115c0ca818f0353 0x14220c7c665008a 0x16142a08357862a 0xc541ed83448e07) (w 0x22c447687e30a82 0x1ac19a4b2f9206 0x25662a789589663 0xcda59bc3b10669)) (q (w 0x11940c74b43877a 0x15bc0bc4045808a 0x2be657c80f2831f 0x2ca6357805d1652) (w 0x238252fc05d14bd 0x8c0d14b458cca 0x2b404a83fe8047 0x540088724812b))) (q (q (w 0xeac25c8b478016 0x15bc4878981137a 0xa3c2fb89790ada 0x199446f88e10bd6) (w 0x2d2646c883d0cd6 0x2bcc0228b4f91b6 0x2d460c8824c808b 0x2c641ed85410689)) (q (w 0x240445787e111d6 0x3cc37281a69633 0x2d5650887a496a7 0x29ee147885514f5) (w 0x2d5e2fb85850a21 0xb4c16c86a1112d 0x2d661d8830e8d43 0x2d6e36487a30bf9)))) (q (q (q (w 0x53c3f04b5d834e 0x2d860328b5f9002 0x1c5b1c1470229 0x18840168179024e) (w 0x26741e1856f0c46 0x53c3ee402d8c7a 0x1994253402d805a 0xb405380ed01a6)) (q (w 0x1abc5b0894d00ca 0xb60fd85fd0f4e 0x253401686651005 0x2d7a016c1fb16c2) (w 0xb6032802d0bd6 0x16e42a982610da5 0x40413f856b09d6 0xfe40b6817f048a))) (q (q (w 0x3cc0d381a501a6 0x1dfc0168ad301e2 0xc33d86b10df6 0x2d2c56f8ad70d42) (w 0x1abc366891114be 0x17f43d3879f0f3a 0x1194231846708b2 0x115c0228af30456)) (q (w 0x4060b484f2805b 0x49e457894d1161 0x9161b883750ecd 0x986401814f0fc5) (w 0x1940fd8b61129a 0xfe6147888884ff 0xe6c5498b2f1632 0x10141a882e3092e)))))) (q (q (q (q (q (w 0x25cc4d9827f016a 0x1c040ca879f0f3a 0x19402e805b1696 0x2c621cdc5fd090e) (w 0xb8c27b8b2f12ba 0x10142df8393071e 0x134c05a83ff06a2 0x25cc4d9875d04fe)) (q (w 0x6543cf879d0f4a 0x17402d8b4b0e02 0x6561cd85fd00ca 0x208448482b71649) (w 0x6940b481830786 0x17f43d386cd034e 0x3c407980a701a6 0x1e942fe4195832a))) (q (q (w 0x6560ca827f8d5a 0x2424410869b12d9 0x19405a8b5e8737 0x9fc22cc0f101da) (w 0x17242f5839b01a6 0x19ac33281950b8e 0x656016804515e6 0xccc388818316b1)) (q (w 0x297c57181a51612 0x1e9435786cd1422 0xf0c44b85fd0f4e 0x29c0b481590cd6) (w 0x1ac174888716ba 0x6560168045032a 0x9141d8804713a9 0x2c2419983e707d2)))) (q (q (q (w 0x25cc50881a507f6 0x1e9c3cf87a50d9a 0x92a231c2e900d6 0x153c23146a184b2) (w 0x1e7c4b98767163a 0x154c275446385d2 0x34c12648898a9e 0xa7c1ce824a92bb)) (q (w 0x17dc4bc89bd0abe 0x1b844ae496d851e 0x15045ab46e18342 0x1c9c3a4875f05ba) (w 0xdb40058011002a 0x25e425f85570712 0x1dd43d14b198896 0xa5c58f47a38bfa))) (q (q (w 0xe244bc42978bd6 0x4400a880c963f 0x130c2ab83890016 0xfe44bc844b097e) (w 0x129a1fcc28f0bd6 0x178438344a780ca 0x5a40be8183047e 0x3cc0d381a5014e)) (q (w 0x17ac14783f9094e 0x1e9c36686af1656 0xfe62fe879d1366 0x9842f58b1912d9) (w 0x17ac370817d0306 0x2d403281fb08b2 0x34c07680f1014e 0x2d2c56b846307f2))))) (q (q (q (q (w 0x1e7c37b86af0d9a 0x19ac33285fd0f4e 0x654016804515e6 0x11642481c4805b) (w 0x1c8a0cac01505b9 0xfe618782618e1e 0xb6579802d169d 0xb42998b4901ed)) (q (w 0x274c2c68286805b 0xa644af445992be 0x119423388c10fe2 0x129e54988b688c7) (w 0x14cc4e985790b0a 0x118e22b84628bc3 0x195c2fa8579094d 0x1d42253c5330bc2))) (q (q (w 0x22ec00a800b0022 0x34c0d780f08bc3 0x134c2f084c51022 0x1d7425384870896) (w 0x1e9435789111366 0x17f43d3879f0f3a 0xa5c48784630a66 0xe2445d8835117a)) (q (w 0x25842f5828f12f2 0x1e8c25341af9182 0x20d414b890f0a66 0x29c37044639176) (w 0x1bdc35786cd01da 0x22dc3d3818301a6 0x204432985f50bfa 0x112c2f084c50b16)))) (q (q (q (w 0x243c1c481af08c6 0x258430f829712f2 0x19ac46085eb051e 0x14cc41a88bb117a) (w 0x199446141af916a 0xb60168af3035e 0x161421585df0a11 0x196a0d7c541062a)) (q (w 0x6bc284818b0bb2 0xc542fc858516ae 0xbe451383fa8317 0xba4212842307c6) (w 0xfea0d7c8ad0876 0xa1c022443b87ce 0x118e0698a60808b 0x292458444a7866e))) (q (q (w 0x6bc06484cf01e2 0x237429a84cd08ca 0x241c2fb88ad00d6 0x243c566465b890e) (w 0x1c1e53481a48dc3 0x161447481831526 0x196c45f47a38af2 0xa5c482465b805a)) (q (w 0x214424386e10cb6 0x241c45f85f711ea 0x196e579802d11fe 0x257e3558719066d) (w 0x72c27685b90c5d 0x1eb448881cd0392 0x4cc07e86a28b73 0x2ccc10682a10dbe))))))))) (q (q (q (q (q (q (q (q (w 0xef41d883b50b72 0x1ae43ac81eb09a6 0x3c435386a50d52 0x1d7426940fd81a6) (w 0x1f7c54983bd0eee 0x15e42c288e90296 0x207c26182b70cae 0x23cc427846501fa)) (q (w 0x1ac46e85351126 0x2afa07ec8ff115a 0x4ce10a8211121e 0x18943ca831b0a25) (w 0x1b8432885710bb2 0x7ae2fb88f510a2 0x2aa417c82e90665 0x12fc3ca8571121e))) (q (q (w 0x23a42d981eb0972 0x134c0be8183075e 0x1b2438c8759034a 0x1e8c09986ab0d52) (w 0x214447a85f70a6a 0x130c15b865683d7 0x7ac07880d3103e 0x14d407e87a308ca)) (q (w 0x23fc456806b11ba 0xa5c4878af081fb 0x3f44828947051e 0x23d442889070cb6) (w 0x2bcc01688ff117e 0xbe4176833281fb 0x33406b842b0cf6 0x27dc0d141eb8192)))) (q (q (q (w 0x836270818309de 0x262a1dac66101f9 0x7ac103824d0442 0x249c3648719034a) (w 0xd6405486a50d56 0x1ffc3ef84690e46 0x8040a3814b02fa 0x79410880850b1e)) (q (w 0x188415781c50f2a 0x15bc2e885db0c46 0x115c31e863b0ada 0x23d4479884f10a2) (w 0x2a603585351126 0x1ac46e8535035d 0x29a40d141af915a 0x5a40c18a9303d7))) (q (q (w 0x175c2fc823f11d2 0x14d407980a7035e 0x6be456806b11ba 0xcdc17682e713a9) (w 0x35c0d786ab0e32 0x23cc42780c9019a 0x1ac46e85351126 0x2cec50741af915a)) (q (w 0x249c12784698496 0x3c435386a51222 0x13343248645035e 0x1ac29a8893109e) (w 0x122c24c881f0152 0xa3c24380fd092a 0x22b41da8905128e 0x237445f8af311fe))))) (q (q (q (q (w 0x52c3ef45b9805a 0x22b42dc83bd0cb7 0xb407e8499103e 0xcdc17383588b73) (w 0x249c364871915c2 0x6bc07886a50d56 0x213c26686490c8a 0x237429a889311e6)) (q (w 0x125424388ad00d6 0x2a42dc84cf0916 0x12542458499103e 0x237445688bf090e) (w 0x2414147894701fa 0x2bcc01688ff076a 0xddc176829a835f 0x2b9c19b83350082))) (q (q (w 0x1ae44938719026a 0x34c07886a50d56 0x10603585350552 0x2a422e81470ffd) (w 0x15b43ca838d0976 0x115c31d863d0c42 0x207c26880408153 0x18843ca838d0152)) (q (w 0x115c31e863b0ada 0x22fc44988f3109e 0x2a60c181a28083 0x134c3ac87171611) (w 0x1e1c2c0429b8a6a 0x16f4040864f0d3a 0x92c01f818302fe 0x249c3da813503ea)))) (q (q (q (w 0x34c07886a50d72 0xba4446403f8552 0xbb60a5881e8103 0xef41d887df007e) (w 0xa3c0d780410536 0x3f41da8905128e 0x23fc46e88ad00d6 0x62a01fcaf3005a)) (q (w 0xa9459940418a82 0x157c59040fd8542 0x24443ba84ed1526 0x3f412786f10de6) (w 0x3f60c184e10332 0x162c312836f0f29 0xa9432b86551316 0x23cc427829f0542))) (q (q (w 0xb0c11c418b9126 0x194432b85c90bba 0x68454981690af2 0x66637986c90eea) (w 0x125c07e818b049e 0x52c40f80d3091a 0x213c03287df07b6 0x85414581c711e6)) (q (w 0x214447a84870dc2 0x68a0d7c18311fe 0x1de435786cd15f2 0x17242ee829b9526) (w 0xadc32b86550af2 0x23d42fb86e10516 0x104474818310a2 0xec645f8487120e)))))) (q (q (q (q (q (w 0x62c1dac419049d 0x207c069848d092e 0x1b840e381af0762 0x60c42888f50bee) (w 0x121c483804111d2 0x23a428e88bf11fe 0x23fc45f89070082 0x19432d418b890e)) (q (w 0xbc405c8886835f 0x213c06680d70cf6 0x7ac27d43b19126 0x35c341830b02e6) (w 0x7ae0c184e1019a 0xeb220cc2a30dad 0x163c0428311078e 0x188c31081c50f2a))) (q (q (w 0x18f431d856d0ade 0x2b82042c8f510a2 0x249c364824f08d2 0x1a9c35286ab1222) (w 0x1c8c1ac83b115c6 0x117644988f3109e 0xfec2af81690e6d 0x178c1f18639047e)) (q (w 0x2bd41fd44698bb6 0x1a9c3528973124e 0x11a421580c901e2 0x1ffc4ee87950622) (w 0xbbc443888d014e 0x1254324845d06de 0xa3c04284570916 0x23fc2438499103e)))) (q (q (q (w 0x93c3268a9288bb 0xd6438781ea88d3 0x29c1ce41eb8e46 0x1bdc357824901e6) (w 0x191454987790ee6 0x23a42af81830c92 0x11742e885f90c72 0x19844828947051e)) (q (w 0x2121cec18b117e 0x11944828947051e 0x1bc42e445d88ae 0x20c26f808b0db6) (w 0x5f40c082430a1e 0x1b5c103816d033e 0x20e151864b054e 0x88436b806f0051))) (q (q (w 0x92c0bf81810cf6 0x1a7c041824f15ce 0x1a9435589270d92 0xec434c8ae30d4e) (w 0x1c8c35183590da2 0x17e444988f3109e 0x1444f84029862a 0x161c2da8511075a)) (q (w 0x1ffc4ee8795078e 0xa41b782ef111a 0x1984482814b0fbe 0x23a42fc831508ba) (w 0x6bc1ce85150a3a 0x12542458499103e 0x22fc46e84870316 0xfc579802d11fe))))) (q (q (q (q (w 0x2a4c1cc84fa8053 0x1be0c184e10a3a 0x88411182a513ad 0x20e069895d049e) (w 0x1f7c1ed80fd0332 0x213c030805d00ca 0xa2c0e3889311e6 0x1b840c1851d042a)) (q (w 0x34c47f885111ea 0x19542e4823e8117 0x86c14f80a702d2 0x257412780e90346) (w 0x34c37b86af0d9a 0x195c14f83b481fb 0x3f43bc8a930af2 0x1b8414580d30116))) (q (q (w 0x147442888f50bee 0x23fc02088e90306 0x1774032829a8117 0x19543ef85790b92) (w 0x207c15b814b0cae 0xa2c28e81830116 0x214402086e111d2 0x22e47f85f711ea)) (q (w 0x3f62a085850ed1 0x5b40d081cd09d9 0x1bdc36689110106 0x1c82041c7790ee6) (w 0x185c22d80fb0892 0x1a8c482822307de 0x16cc386856d0cf2 0x13ec03785790616)))) (q (q (q (w 0x23cc42780831526 0x60c270836f1126 0x3f447480fb8a3a 0x17403287df042e) (w 0x62e1e8832700c2 0x6662c2813301f9 0x3ec03e83070091 0x6940d1820302e6)) (q (w 0x1bc3bc87770d9a 0x28c2024c18301a6 0x884152858302da 0x25741278a930346) (w 0x1aac49389b30d92 0x1f60c180d30d4a 0x23a4078851d0092 0x34c1e8818b0332))) (q (q (w 0x130c25f881f0f2a 0x241c2fb808b0972 0x23d4479884f10a2 0xb447f88bf11ba) (w 0xa401f832715e6 0xcc01a823e8093 0x15b40e282f7044a 0x16dc1a285890ade)) (q (w 0xce2a083150b6a 0xd6233814f0ffd 0x1bc27d87110615 0x1d5435789b315c6) (w 0x22e0c184e10ec2 0xc2c122877309f5 0xd3c38884e10d26 0x20c17640fb8e5e))))))) (q (q (q (q (q (q (w 0x224c479884f00de 0xd420c5c18309c2 0x2b8c05686a712e6 0x134c0c580fb0d06) (w 0x23a40c180350116 0x24144a3828f0066 0x23cc42788510cc2 0xc9c46e889311ea)) (q (w 0x16c02488bf0052 0xf6c10b805d00c2 0xb447f80650fbe 0x23a01ac03f15e6) (w 0xbc21580e50276 0xbdc1f88007000a 0x16dc2c383870f2a 0x17e418a83450b6a))) (q (q (w 0xd428a851d11d2 0x1943ef821707b6 0xfc47f88dd00b6 0xbe579802d117e) (w 0x7d2047c4651209 0x71209dc0f11252 0x188c287850903fa 0x18f431d856f0bb2)) (q (w 0x14242c387948317 0x1ffc2ef83f10902 0x3cc06480b50856 0x207a0cfc5f901e2) (w 0x2d414f82af15ee 0x113411287ff04da 0x16243ca81c508f2 0x15bc2b686310b0e)))) (q (q (q (w 0x23d442885b70b6a 0x18e20d7c457051e 0x5f431185110b52 0x85410881a5038a) (w 0xebc26942438406 0x90c3ac81af0537 0x67c35586a90d92 0x150418a818b08ae)) (q (w 0xa3c47a88510bf2 0x4ee069813a8487 0x1b542e2822101fd 0x7ac3b987750c36) (w 0xc2c1dc84fb10ba 0x12043ca838d01f6 0x1c443ff86b113ba 0x2d2c56e80b50006))) (q (q (w 0x3c452f80f315be 0x22fc44988f3109e 0x60c09d881f09c2 0x93c06b8ad481f7) (w 0x15fc323816d15ce 0x26cc3648a930346 0x3ec35286ab124e 0x224c479884f09a6)) (q (w 0x1abc52f40fb8306 0x21407d87610116 0x60c09d881f08ba 0x251c147824311d2) (w 0x224c4278661120a 0x21619388ff117e 0x14441d6805113f1 0x11342b685a90f2a))))) (q (q (q (q (w 0x188c112826d0c72 0x84402281c50582 0x134c1d781af042a 0x115c0cf86a90eb2) (w 0x24144a3828f0316 0x23a42fc83150cc2 0xbc04285150a3a 0x22fc46e88f510a2)) (q (w 0xfc579802d11fe 0xd22017c0490052 0x1462a08045862a 0x24144a3828f0065) (w 0xd428e88e90cc2 0x1943ef821707b6 0x237447a885100b6 0x2bcc47f803f0092))) (q (q (w 0x1e52019c02d117e 0x4ea01ac3c707a2 0x12ec288881f02fa 0x188c31c856d0b52) (w 0x6bc10a8211038a 0xa3c0c5844b006a 0xc543308905128e 0x23d442885f90a82)) (q (w 0x1d84594808a810b 0x18f42ee845701f6 0x251c147856d0c72 0x207c25d8661120a) (w 0x23a428e81830276 0x224c4278033010a 0xa4017832711ba 0x22fc57988ff007e)))) (q (q (q (w 0x1062014c049005a 0x8140b98ad50d02 0x1bdc36681a50346 0x274c0ff82b8805b) (w 0x2b9a017c29715d6 0x157c3b340339252 0x12637281a2807f 0x714143856f0c71)) (q (w 0x108402b80e4810b 0x32c5a5867a8117 0x176428540d181a2 0x3ee29f85850ca2) (w 0x6cc32885d90a11 0x3ee29f80fb0b0a 0x2b3207fc6f70ef1 0x122c391419f8576))) (q (q (w 0xcc07841af892a 0x205a019c2130cf6 0x23ac4728841005e 0x13ac0f38b08805f) (w 0x1bc437989110e32 0x1dfc36982210492 0x138410681730066 0xed406b82e90a6a)) (q (w 0x17cc07d802e83cf 0x7ae33e86c4805f 0x79c36981a50442 0x8340b9803302da) (w 0xed406b82e90a6a 0x2cf44fb84ee8067 0x1a9a0f3c15902be 0x3c422b8979007e)))))) (q (q (q (q (q (w 0x1fdc06984590532 0xbc47588e51082 0x22342f985e901f6 0x5dc02480f0805f) (w 0xed201fc6c10426 0x90e40a804981a6 0xaee45884c3101d 0xb064d9806f00f9)) (q (w 0xbb644d84c31015 0x13840c1870709f5 0x1ab407443078a3a 0x28fa1d6c6f5073b) (w 0x1b9407843b18a76 0x1d9a1f7c1a50773 0x25e431d855f08ae 0x2d457b44198c3e))) (q (q (w 0xa7c5318a330893 0xb3c0a5814f08ca 0x1b8414b828b115e 0x116610b88a91062) (w 0xc2c3568ae30e21 0x7d403784fb0dea 0x22c40a58a630106 0x17453c818308b2)) (q (w 0x229c417851500c2 0x14fc45284e110ea 0x17cc2f482530c12 0xed4069880e88b3) (w 0x854167829f056e 0x22a441886e10516 0x119c0a387ee88b7 0xb3c1018ad288bb)))) (q (q (q (w 0xa7c3238a930ef2 0x26cc03783508917 0xbc435386a512e6 0x2d444680d701e6) (w 0x51c24587ef076a 0x117433088af051e 0x116c458813b101e 0x229c45284590306)) (q (w 0x14fc28a88a3105e 0x17cc2f482530c12 0x8440e244598052 0x51c4014211842a) (w 0x194447e445b856e 0x58411c445d8aba 0x1cec443448b82ca 0x83424ac46502d2))) (q (q (w 0xba25dc8171042 0x1a9c0c1889108ca 0x12ec06980f1076a 0x14fc28a86e1052e) (w 0x94c24585f30c12 0x60c024402f8bd2 0xbc024c8ed1046 0x844167829f08b6)) (q (w 0x17cc304853f111a 0xbe2f482530916 0xba22ec55908b9 0x117412985e91092) (w 0x1b84401402f8be6 0xbc146828b0fce 0x117403582e9111a 0xadc121402f8be6))))) (q (q (q (q (w 0xa2c10a82cf053e 0x235447081830dc2 0x14fc22e802f107a 0x17cc2f482530c12) (w 0x60c019402f80d6 0x206440b862b03ca 0x79c25d82bd1016 0xce14f806b05d2)) (q (w 0x1c7406680d70059 0xef40c18b09076a 0x1fdc3fc87eb038e 0x52c0a382af0f86) (w 0x1ac17481e7111a 0xef43ec402d853e 0x1fdc38c814f1612 0x4ec07881830d56))) (q (q (w 0xb3c016803301a6 0x223432185990422 0x23e2016c06b05d2 0x239431c820d092a) (w 0xba4016855d0aae 0x134a016c48b00d6 0x1aa401f8759035e 0x22340798a3705ca)) (q (w 0x1fd40e38467016a 0x2b640a382af077a 0x60c167813b102a 0x20ec44088d50422) (w 0x122c01688d911ae 0xb6035822b1092 0xba4446866103f5 0x198446f403380d6)))) (q (q (q (w 0xb6016828f0066 0x14fc28a8459005e 0x17cc2f482530c12 0x28bc352402f8052) (w 0x19e457182230067 0x13ec185870d0e22 0x18402e808300de 0x1a9201fc18309c2)) (q (w 0x34c01f80f10582 0x229c43a88a50576 0x14542cc88a3105e 0x119447540838a7e) (w 0x1a9c0c18891035f 0x12ec06980f1076a 0x79614b890e838f 0xa7c22d81c70092))) (q (q (w 0x1264468211059e 0x18e4261829f038d 0x15642ab88fd0ca6 0x212424580490aba) (w 0x29c2ee823c8093 0x1634443865302d2 0x714232890f041a 0x200c3fb87fb0fce)) (q (w 0xa34140828b03f6 0x1ac174888d0092 0xbf43c485828093 0x72427d84f90db2) (w 0x25740d181a50b82 0xa8449389b30d92 0xed435286ab054a 0x130c40a80d301e2)))))))) (q (q (q (q (q (q (q (w 0x20ec46a88e10306 0x20c035804911ae 0x182429f85150b32 0xa42f985e904a6) (w 0x52c5314049805e 0x229c4178a79007e 0x844167403f90ea 0xa3c42481410107)) (q (w 0x4ec4078661115e 0x22a44528183007e 0x94c2f488a31062 0xb4014853f0a2a) (w 0x145429f802f0092 0x94c2f985e90c12 0x164c32b402d8052 0xbe1458a41121e))) (q (q (w 0x28cc14f84670891 0x2124107814f059e 0xfe53c814b14c6 0x2bac024c66d115d) (w 0x119409341419156 0x2d451041c788ae 0x8dc0b481a71586 0x1b240e38af7014e)) (q (w 0x203c06980f10d56 0xfc0a0829f056e 0x145441888b1005e 0x17cc304845d0a92) (w 0x7120a0c5e904a6 0xb3c2c985dd03aa 0x75601786570caa 0x83e246849707f1)))) (q (q (q (w 0x2084480846310f5 0x90e22b846512c2 0x324157c2f90855 0x3c419985e3057b) (w 0x29c35387150476 0xb0617488871122 0xcd426982e5041d 0x60438c8759066e)) (q (w 0x3c41da86ab0d52 0x236c40a83bb01a6 0x90c16088d71102 0x122c0ea829f056e) (w 0x1ac27a85151092 0x18242a4845d0282 0x17cc01682530bd2 0x30c11e41d58052))) (q (q (w 0x4c0b2800902c2 0x11740ea828d005e 0x17a412986090a92 0xbe01680290be6) (w 0x119405382411211 0x1abc488889101e6 0x200c38e8715051a 0x286c1dd888d066e)) (q (w 0x1ac017890311c2 0x17a430485150282 0xb401482530be6 0x50633388aa805f) (w 0x75633386611201 0x115c160866711b5 0x75603581d50062 0x20646d80810ff9))))) (q (q (q (q (w 0x1ac0ea828d0cce 0xbc30485150282 0xa412985f30bd2 0x2af44bc402f805a) (w 0x1f444578127029e 0x1d6426983c10cda 0xfc0e380f10d52 0x22c44548831099a)) (q (w 0xfc1478048807f 0x22c415d84b901a6 0x1a9a01fc4871156 0x34c12180f11122) (w 0xba4261828d103a 0x1ac46d89030102 0xc4069869a824f 0x1abc44880f108ae))) (q (q (w 0xba4584871d0e2a 0xe245a341c780d6 0x12e425f897912c2 0x71c46c88e111be) (w 0x756568888c838f 0x19b40e381fb051e 0xfc03581270776 0x17cc2f486090a2a)) (q (w 0x1d5c269403f84a6 0x1f7422b83bd1122 0xba4146814f0062 0x198446d80811202) (w 0x50428a806b0cce 0xbc243803f0c12 0x17cc2f48253005a 0xa3411b402d8052)))) (q (q (q (w 0x203c0a587d0805f 0x1f9c146848a807f 0x49e0a587dc8103 0x65618883170329) (w 0x23c400a80110e91 0xdfc17b8346838f 0x14240fe89f883f7 0x82c18341fd8a1e)) (q (w 0x9062ad84e4841f 0xae1a4802b0681 0x8ea121c2f70681 0x7fc2ca42c1905a) (w 0xf0657589d3060f 0x25021fccb0312f1 0x9bc545408b8116 0x116e07f824e88b3))) (q (q (w 0xd0a231c3f305bd 0x94c305448d85ee 0x10c42f985e9092b 0x194a016c029005a) (w 0x17bc30344978b1a 0x133e17c83488977 0x17a430486611309 0x2042268c02904a6)) (q (w 0xadc1da84e581a6 0x2124041457f853e 0x1abc593823c8107 0x134c002876102f2) (w 0x1f4c4ab83bd031a 0x844232814b027e 0xa2c37084870502 0x29042c686530bba)))))) (q (q (q (q (q (w 0x15fc41a88bb0106 0x1ac29f88b70306 0x230c4c28545113e 0x13442f482530cc2) (w 0x3c209fc02d0052 0x131c069838d00fa 0x194c312813f1022 0xa2c52086e10b1a)) (q (w 0x2614461857f0106 0x22dc03581830cc2 0x14542a2853f113e 0x20d445d84cd09a2) (w 0x166445a88b91066 0xa42f4802d04a6 0x20e2a2843480fb 0x18e4160818f0471))) (q (q (w 0x182a09fc5d10bae 0x4fc30480838106 0x133403e88c1051e 0xa4129802d0bd2) (w 0xa0601689fd00fb 0x29c145caf71021 0xb3c11b829f056e 0xfe42ba81d703ba)) (q (w 0xa3c22b861f12f2 0xc3a0ebc2530bd2 0x199c46144d18e22 0x2304147803103ae) (w 0x94c03e88bd0502 0x75e01485e9005a 0x932140c0671685 0xe3c27b457f8312)))) (q (q (q (w 0xcb443a45818726 0x10822dcc2d505a6 0x17dc38145c58972 0xbc405c84048c37) (w 0x1424281850a8c8b 0xc8a281c5ef0c86 0x19f62808649874e 0x15c1d2841f0641)) (q (w 0x107e2dd862e874b 0x4ce2fa85850265 0x280a349c67d0ca1 0x16a44bc4699809a) (w 0x26042c68ac7059e 0x4fe09f88988b53 0xbce282870905e5 0x142a34dca871215))) (q (q (w 0x16a20d9c5090366 0xba443b469d83ca 0x1ae64b784f68d3f 0x26f2360c96f09f5) (w 0x19c55646d58bde 0x24744d98a128dbf 0x1c261ec85b68e07 0x2ae238bc9a90801)) (q (w 0xba4202472f87ca 0x138428b84ec8e6f 0x10fc22183fe8e77 0x1d6606d840e8887) (w 0xcbc3aec0670f99 0xb4c16a83af07ba 0x5443ae80f08ec3 0x1d76493879c82a3))))) (q (q (q (q (w 0x22023c4c06b1119 0x1cd438c87a39672 0x1ed609b80e48f5b 0x2202416c25310b5) (w 0x3c435587191456 0xb54083880b01a6 0x10c443a806b05a6 0x41c44687ea820f)) (q (w 0x10bc43a887d00d6 0x3b2083c2d30862 0x2d423388779106 0x109404e87b490f7) (w 0x1ed622885f3089e 0x1ed2441c6611135 0x119458e4107820e 0x9bc48c885a8f6b))) (q (q (w 0x25d431d8253111b 0x2cc07648998bce 0x1abc06d8b129217 0xb5c3ac89298e8a) (w 0x2ec200494785aa 0x1fac05a8a4692af 0x10124b6c2d502a6 0x22324d4c0b508ce)) (q (w 0x1fac2f3863b133a 0x25cc3da89a9112e 0x1d643a2873d0d1e 0xb5c16a896d10fa) (w 0x21e4226845305a6 0x14fc5488884911b 0x145419683bb111e 0x1c6416c82d305aa)))) (q (q (q (w 0x1cd43da49d58eea 0x41e083888c93bb 0x223616b82d50eb1 0x8ba501c4711639) (w 0x163432b4a0f934a 0x19bc44d888f056a 0x15bc3704a138cca 0x28860a987ea9437)) (q (w 0x1cc4513c401016a 0x202a517c2d305ae 0x195414f82b715ee 0x1974238889b0bee) (w 0x265c44b4a31816a 0x114c0a987eb1462 0x223443c844d089e 0x17f2517ca2f123a))) (q (q (w 0x1372519c91d0f3a 0x21d451fc3d9085a 0x22042958531111e 0x1e7c44685fd10f2) (w 0x10043988973123a 0x292616982d70176 0x2922530c75910f1 0x28bc42d844d089e)) (q (w 0x286a517c1071126 0x2b1c31d863d0b8e 0x284c44d8897111e 0x21f4332866b0cde) (w 0x114c445882b145e 0x41c449844d089e 0x284e1ec8874820f 0x194250dc53309dd))))))) (q (q (q (q (w 0x1d12517c5f50b0a 0x17e41ab40b18162 0xb54058841286af 0x2c16840b185ae) (w 0x2a1e1e58a63802a 0x17f2545c1711101 0x5c450d4aad96aa 0x220250dc2d905a6)) (q (w 0xa5431e4ab98a66 0x111e2fc8446957b 0x2afe16c82d51521 0x2b0e42d8a1b1101) (w 0x2a1a55ccab90bf9 0x19940d44a8787a6 0x28cc3ac41a98cd6 0x21f444081d70a66))) (q (q (w 0x89411381131382 0xb5c16a823f0bba 0x89614785eb020e 0x13bc488879f0bf9) (w 0x5a416c82d30a66 0x1d3a112c2251102 0x2afa566c3d90266 0x14642fe879d1366)) (q (w 0x284459c4ad39102 0x220429885fd0f4a 0x226c2a08acc95ab 0x19ac32e888f10fa) (w 0x21d456988850cd2 0x225c445882b15aa 0x1e7c55c4225844a 0x29c20089731573)))) (q (q (q (w 0x89616982d7044a 0x2b362c584c50cad 0x286a121c02b0485 0x2ec20087350ed6) (w 0x216c16982d71102 0x1d845094225844a 0x1e5e3cb87448ec3 0x2c606f84930161)) (q (w 0x26ea509c5431109 0x220450dc2d905a6 0xb5c1fd87350ed6 0x1dba569c51505a6) (w 0x184c3c745078a0e 0xb0256ac2d905ae 0x188c5b142c184a6 0xa542f381210c76))) (q (w 0x2b54398840095b3 0x87416982d70176 0x224c0838ad895ab 0x2a2c1184ad9844a) (w 0x2fc20187390d1e 0x115c3f582d305ae 0xa8b843a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372529668),(5,1053962173398220933),(8,1053962173398220935),(10,1053962173398220947),(11,702641815212294172),(17,10920940886889431367685),(20,136351589343318),(21,8560262142083443769477),(22,118209647485014),(23,828761848245624980),(24,9335151500565008548021),(25,154484739457055),(26,9150670547930928717944),(31,109955994861584),(32,9408924972110560551113),(33,13208337187768711176199),(34,70126220906306276918108296),(36,1135017064844238920),(40,72846304000439192561197192),(55,196819494412367),(56,314292731255246468189317730161955249549109068986220561),(58,3088665),(60,8892371099301170454694),(61,3189150858733424164177580376735060671508693009),(62,132503298646102),(64,1098979476296196124),(65,616568497505122280182604546232),(66,5132068673496882688476591332638882),(69,631423777164777504350944870546),(70,66527432982536),(71,1135043453593067613),(74,186923150925843),(75,124824616366432827151122451),(84,1333122671218819080),(88,3579060200305034780698),(101,18790735891),(104,1788082988123439135),(117,180871139328008),(123,16107118697),(124,187468209094664),(125,77078208586999332232478817),(126,9408924972109419585712),(127,2941239),(128,13134824933800324931652),(130,1270082716897075218),(131,120406926213187),(142,102265185853589),(147,131952066560016),(153,9408924973760431661218),(157,69821538754568),(159,9335165024558030192821),(160,1080973870255317064),(168,10331190077510069542934),(171,66527433056264),(187,10773348927599370608644),(188,11544076420),(189,12080947332),(197,344406634034364812308690808682165185249442),(198,15436406918),(199,1139543212782035076),(202,579421832775745762476176982148),(204,631423777865834852740958331042),(207,631423777865780778756889395359),(212,990891431944790083),(213,1333122669205569572),(215,1135033556780458077),(216,14794766160564486242338),(217,75264709141079201391853665),(227,8855419053362740494448),(234,9298059801251318833160),(235,12147499094),(236,9002839869819446468756),(237,102266662445202),(242,77078356138430072796651682),(243,468429891147423752),(245,163281637883942),(249,125732343802867218601263118),(250,170432825442335),(252,2924887),(253,8560262138234951237764),(254,9076843046387410583686),(262,3837386693623106797576),(263,4169428086950012788744),(264,1085496165540438178),(265,1787965338231693316),(274,85221144731715),(276,1144046262788341966),(281,15643401961846073491485),(283,846777897163456660),(288,1884387),(289,8560262142083645120710),(290,15385052987366524461133),(296,15643410979491829563423),(303,1878030185027371028),(304,12064648055249806393410),(317,1148555360443285615),(319,18858582120),(320,12101532540045925842961),(321,1053946228331790493),(323,9335106447525834768546),(324,9335106447525364908189),(325,7895918082872119377940),(328,9408965512753745215647),(331,1148557009375109293),(333,1585381974309847132),(334,9298172426982104924332),(343,9076798001593969721415),(345,13208364209916567396422),(348,631423777607526361175199858847),(349,8228216240753963761694),(350,9076798001593969074199),(352,9187577530382676279429),(360,80273342496835),(365,887298196832829572),(366,896305396087570564),(367,950348591616016516),(368,124804368744580),(374,1004420922859872286),(377,2028429149014349121198275170451460),(378,13423386756),(379,13691822212),(387,1080995317645164735),(389,12027664488512367419398),(390,12027736546106405347334),(391,12027736550504854511622),(400,963883583378350214),(401,1035941177416278150),(402,1035945575462789254),(413,1265540635704983572),(423,12396716470724299653136),(424,6896281739058667942238757245206532),(425,9335043396581295685780),(426,2150158270771006118228631750754308),(427,8781695141208057897161),(428,15053020595190753755202),(430,923326993851793540),(433,932334193106534532),(436,986377388634980484),(438,119860593524899),(447,8560262140434176327816),(461,76171551115762207072157726),(462,235846720716808),(466,122608969900183),(470,170975534678024),(472,16106987593),(473,140204713017525),(474,34087410778120),(476,19931512840),(480,631425893670513640128258957518),(481,1139531664151838868),(503,468400752075915272),(507,13134568226422474448964),(508,9408979025752925774012),(510,1531274456679874580),(520,8052963392049551181626759792738308),(523,2793753),(524,1032519071120159064842941800516),(527,14020088505352483135548),(529,999917878962077846),(532,1013428127551529110),(541,186923151482948),(545,186923352809492),(547,8523368657784919367830),(548,50581695881245),(556,1139548161053663293),(557,197366498246678),(558,135255702618238),(561,968389929234120836),(564,7261870199318887107001654633086998),(581,1098981675520925859),(582,65289669023569476798447748),(586,1121531563521802421),(587,9408965512754818957487),(595,3837283095438514446344),(605,1148554810553598168),(615,8560262142083443261511),(616,15053002578593220976646),(625,1837524729771876418),(626,117658348077079),(641,9408961004756541432034),(642,14351864145614343290884),(643,1607842244797448228),(693,13429788193594314162220),(698,131957301805228),(699,138546787033125),(703,1396172512689307655),(704,13208337187768711651407),(705,13503584177088541343790),(714,1080995317645164718),(715,136905640345637),(724,5172640920948995363429478349340834),(732,1477290635920277571),(738,77078097784923955066978502),(752,981902380337037398),(775,77078097771412606093090966),(776,136904768684216),(781,9408924972110828986569),(788,74357940935341591244529842),(798,139104060407996),(800,1540284404713701407),(802,186923755470853),(804,1076486768202145926),(811,140203706269886),(812,138546787196997),(813,136350113136656),(826,13208332683068834390054),(827,170427859386390),(828,14499438098204019703812),(829,14647012050793696116740),(830,1076488417469587590),(831,14352044302795457003554),(832,14942159955973048942596),(833,15089733908562725355524),(834,13134568226422340083780),(835,2810165),(836,14499618255385133416482),(837,109407245869092),(838,153935184723973),(839,3547445),(840,227052506890262),(841,631424986976117399559463297158),(844,9076843046387410083975),(845,7261949420530040974526888299511846),(846,5172640920948995363429477946663074),(847,1531279404817784861),(848,1396149423549333526),(849,14499618272979467206722),(852,3449113),(854,3514649),(855,3547417),(857,3318043),(858,13208364209916567396390),(859,3514653),(860,12654961887705280823366),(861,9408852906269715611798),(862,3514655),(863,3547423),(864,12654934865557425012774),(868,3481897),(869,2531609),(870,3547433),(871,14794766178158820032578),(872,14942340130748496445506),(873,14610298719827390726178),(874,1148557009912316094),(875,14905446625006743552034),(876,15089914065743839068194),(877,1878068121400131634),(878,170437120507942),(879,12101573076290862874641),(880,77078097884013042943230114),(882,2433305),(883,3121461),(886,115154169283443240294711316),(887,2924855),(891,3547447),(892,1896082519909613618),(894,3350845),(896,990891432280555627),(897,124825649627337670324174870),(898,80273342496875),(899,1616849444052189192),(900,8892393620598513279152),(901,2150183033198643116711202311913476),(903,3252551),(907,32644834507279763241467924),(908,3481929),(909,2924873),(911,1945622115810689074),(912,1927607717301207090),(913,14610298737421724516418),(914,80273342496868),(915,900800198816596040),(916,1134987379439861884),(917,8523395679932775022793),(919,38387564200843729929814038),(921,109961632350229),(923,1531279404817784852),(925,13134590746619634556964),(927,38387896273766103323754518),(929,10920927395334150471688),(931,1143994578694602878),(932,1080944183911415920),(935,9408924972660920287408),(936,963850593599782998),(937,107598235323386772811522116),(940,188022327492678),(942,3088695),(943,1035908187637710950),(944,1477313184029876291),(945,1008886589873487968),(947,15385071003414905454660),(948,1085498367650930864),(949,3481957),(952,13245230659421577183240),(954,3481959),(958,810728206269186100),(962,657604719426961424),(964,53331213451293),(965,3023207),(966,107605761626497342771732500),(967,1860053722890649650),(968,13134568226422339960885),(969,13422764137),(970,1117012568181407864),(971,188570405322774),(972,9335178535360402260172),(973,1697890048424689684),(976,3969674219586581375372662935562599130225475618),(977,22012305475),(980,8855473082259450224692),(981,1144046255204147305),(982,22884720707),(983,900806795013726238),(984,1333122669205651494),(986,186925366124611),(987,1080990362527146085),(996,8892344075504718643407),(999,11400574283493642354724),(1014,11400641839687277518884),(1030,711649014467035166),(1046,136901613346868),(1060,1098981675722277045),(1070,262468376417292007190525165572),(1083,50582098460692),(1085,53330877587478),(1087,3837283095438514356232),(1089,139646366130243),(1091,50582098444296),(1092,1603340298196131908),(1094,22951944259),(1096,1032498819066746064676133240900),(1098,1116972980930379896),(1100,762647537982378443049847685187),(1102,1878038432035807252),(1157,153935184896022),(1158,188022797295638),(1159,1148546560659128482),(1160,3416421),(1161,1265563178176659478),(1162,436896997308620808),(1163,169328817643570),(1164,20670021685),(1165,9408812373322977894598),(1166,3383639),(1167,2810185),(1168,1481735960290443286),(1169,108210298305266001851498518),(1170,463922444504735766),(1171,3383607),(1172,23019053129),(1173,34088417411092),(1174,4161183766),(1175,421971238626495623837598853285389619216388),(1176,18791194644),(1177,140203706269907),(1178,981888633220063378),(1179,2810137),(1180,1540282755446104086),(1181,170428463489046),(1182,1396163717401845791),(1183,186923151450132),(1184,9408839395470833500310),(1185,188022327394335),(1186,1387141674136125469),(1187,5839069251),(1188,1139546511787262172),(1189,138546787385374),(1190,1148557009576755388),(1191,2810197),(1192,136347495694366),(1193,2531613),(1194,75264635254997319425065032),(1195,186922480205877),(1196,1603340298196131876),(1197,8892344075504718643401),(1198,170427658059807),(1199,10367538587771379154952),(1200,140204712886453),(1201,188571747647508),(1202,423386198426812436),(1203,1139547611433074904),(1204,1121530463137759433),(1205,73752740110680898591785032),(1206,15100207171),(1207,2941271),(1208,2548021),(1209,3416405),(1210,1139547611432943800),(1211,74357239914028594648834198),(1212,1148557009576886460),(1213,8191327264457543114887),(1214,1121528812863561912),(1215,9113790554088039424148),(1216,1148557009711120574),(1217,169328347742228),(1218,136905774579798),(1219,136905640345652),(1220,139104060145843),(1221,2150158270771006118241827568320546),(1222,1121530462735098040),(1223,73752444890753310780997704),(1224,139104663568436),(1225,7933005284632488460420),(1226,1139548161054572725),(1227,139104999932085),(1228,9076901584935490994326),(1229,3088693),(1230,1139548159443640477),(1231,3416373),(1232,1139543210634739869),(1233,1265544484197122068),(1234,2793781),(1235,3025572302003441532948),(1236,186923486838813),(1237,31435797993681095894532116),(1238,3514709),(1239,1148554810553598136),(1240,139102986403949),(1241,3383655),(1242,2941285),(1243,9335052421375286984858),(1244,9335065933273479381197),(1245,13134550210374361710645),(1246,1148557009710989502),(1247,1148554810553467064),(1248,1139548159779184797),(1249,8892402627796627202245),(1250,279252316371206164),(1251,85838345315539249942134796),(1252,169328817643556),(1253,2531625),(1254,11474298200046573240342),(1255,1387154318989631508),(1256,13540387581146570522690),(1257,1148557009711120606),(1258,15680853987059948920899),(1259,2150098843603384418178676142686212),(1260,131954818097257),(1261,12581147876616525348872),(1262,233104854491203),(1263,170428463489062),(1264,3514711),(1265,2810167),(1266,10920940921526195453990),(1267,76473634987712128990462130),(1268,1531277205123276829),(1269,1121531563521933493),(1270,136905708339381),(1271,13134536697924534435893),(1272,11879637126),(1273,18790662161),(1274,1080981566836711510),(1275,2924841),(1276,11678310534),(1277,1085498367650955437),(1278,1080981566702493782),(1279,169328347856932),(1280,1080962875004821556),(1281,186925365878813),(1282,188022797295686),(1283,13134568226422339821604),(1284,76171219038350535755956428),(1285,1148555905367113890),(1286,188569599918102),(1287,1535760461839351828),(1288,3514697),(1289,1121524413809606723),(1290,29058301960),(1291,1531279404817858633),(1292,12080873493),(1293,1603338648727085109),(1294,27808245658989524815085576),(1295,117653515968549),(1296,15100043292),(1297,186923151155220),(1298,12545173129388817154068),(1299,1531347573867577411),(1300,186925366042653),(1301,1477236208014245956),(1302,109963242938420),(1303,1148555360108077278),(1304,75566055048625697942167581),(1305,23019331688),(1306,20669964324),(1307,13422338053),(1308,99136086640987943144570948),(1309,170430946590758),(1310,1477237857281687620),(1311,8892344075504718635209),(1312,1053946228801650850),(1313,12101573074642065236038),(1314,8523259935),(1315,5839044628),(1316,8302034753240974254133),(1317,3210102802481169088534),(1318,13208440776058102145125),(1319,13208337187766832357414),(1320,1531292598285869076),(1321,238047824592932),(1322,170428463366175),(1323,50583037984788),(1324,1121530463204991160),(1325,154487558389780),(1326,20669964323),(1327,2293767),(1328,1540348725808382019),(1329,8634058124478225891395),(1330,10470203527),(1331,1391662867895844884),(1332,2941225),(1333,1121530463808970936),(1334,369332554316283912),(1335,369332554786062344),(1336,1121520016703291573),(1337,74357239914028594649227462),(1338,9076811514592278274246),(1339,9076811512392852226198),(1340,13422952457),(1341,103915996954748),(1342,414376247171383304),(1343,1616840100485316630),(1344,272378244514514778272773226518),(1345,9261373529272213880982),(1346,13171443683126738976776),(1347,72846414721437680798842947),(1348,1121525515468800072),(1349,121506504400949),(1350,1909577924890738758),(1351,12544596665889076969492),(1352,1612345848116297798),(1353,1612349146718330981),(1354,1148555360443547759),(1355,1121528813870317752),(1356,76473561092628550025388180),(1357,126457259958377),(1358,136347495505989),(1359,1116978477884440669),(1360,16643924073),(1361,423388948346355732),(1362,4685887373718780559380),(1363,1148553160883462334),(1364,9408911461310067622054),(1365,1022420481855627428),(1366,22079807592),(1367,8781690634858913120422),(1368,9408911461862038323366),(1369,9408852906269715513494),(1370,5132066196407620003168476923887797),(1371,13208337187768912887846),(1372,27918278723),(1373,1139531664621674661),(1374,139104060407965),(1375,196819561537603),(1376,72846304040972138493558920),(1377,195725150330947),(1378,12544155305428878786569),(1379,1139539361270186146),(1380,1531292598286065693),(1381,1121528813467541688),(1382,1148550410023714975),(1383,139654889152625),(1384,138551887888453),(1385,128099279200309),(1386,16844873781),(1387,162734700625955),(1388,9334759651660480430147),(1389,1603420013393150019),(1394,186926976614468),(1396,1148557007630352543),(1397,1148557008100319422),(1398,139100838273117),(1399,77078171589914098054824056),(1403,50581695881236),(1405,1139544860908814523),(1406,15053020599040051101762),(1407,140204712845471),(1408,18790735880),(1410,9408812373322977894601),(1411,12101532542245418901512),(1412,1477237859160817737),(1413,170427657928711),(1414,108203546837467972772839494),(1415,108203546837467972772864070),(1416,195720318353443),(1417,18791079958),(1418,170428463464479),(1419,311992928758700115104102629406),(1421,9408965508355497582782),(1422,22817767491),(1423,9408979022452847386812),(1425,1148550411634589886),(1430,307042983687519092713074475052),(1432,1477237857751474246),(1433,277330607474187983474303189008),(1434,13429788193594314162225),(1435,99135754568059523376398344),(1436,180326685548611),(1439,15385147564608570753101),(1440,13208337187768912715823),(1442,139646097719393),(1443,1053962173398220900),(1445,2293765),(1446,4464598511778985189412),(1448,1396143374758756361),(1449,468400751941681160),(1450,3088713),(1451,77077913376038259464388774),(1453,19932323944)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755178,get4 s2755178 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755178 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8c456ec68f0edd 0x18ec545885a95bf 0x9a4132826b0582 0x41c1688ad90226) (w 0xb0611288930bce 0x2d406982d310ed 0x42c084880b0fd6 0x534241410988ae)) (q (w 0x42e1c481210222 0x21de16b82d5081d 0x18ec31c81090215 0x151425d41098bce) (w 0x8bc4a981188217 0x2a2e129823a92a7 0x2a2c56acad510b5 0x25de217897695b3))) (q (q (w 0x179c04d80a115b1 0x28610e8b148137 0x181a04dc09b0211 0x299c11741098be2) (w 0x299e16982d7017e 0x1cf256cc6c7034d 0x2cc169888d113a 0x21f42338a6695c3)) (q (w 0x2b8443c85f312ee 0x1fac088885b043a 0x9bc1328295051e 0xb04051809d0136) (w 0x26e1128893020e 0x87413c80b312a5 0xb062948abe8147 0xb024a9c21d0f1d)))) (q (q (q (w 0x2214570c7311366 0x10c418d87b510ea 0x17cc25f89410856 0x2b8e16088849283) (w 0x220a4a0c9411105 0x26c44b8431160a 0x220a573c2251126 0x148427b4af19236)) (q (w 0x162c2c8888f110a 0x198444d86570af2 0xb5420d80e50286 0x1cc44d9809d05b2) (w 0x250457388750f6a 0x225c43e82251126 0x50c32b441b8136 0x224c04e85f30116))) (q (q (w 0xe941d38883044a 0x2504573841b15e2 0x224c04d889710fa 0x87442d43a5844a) (w 0x99c32a441b8db6 0x2b9e15b81149283 0x17cc25f865504ce 0xe9444183f30bb6)) (q (w 0x21f41128893020e 0xe9643c809b112e 0x223a441c661112d 0x9ac4a04af18cda) (w 0x220428e8abe9283 0x2bc407d888515e7 0x225a578c5f3112e 0x2bc444d4af58cda))))) (q (q (q (q (w 0x1cc44d988791106 0x2bc644b887d0f6a 0x53c3e6808901e1 0x134c07a80d30262) (w 0x1afc35784650222 0x1ed44b987570e72 0x2b6c44740899016 0x4c60c184fe8223)) (q (w 0x19b44478585110a 0x9ac13386530af2 0xb6416a84c90112 0x1ed439889b30be6) (w 0x226243889710fa 0x224094888305d9 0xe9443c887d15e2 0x26c1128893020e))) (q (q (w 0x4a62978ada8113 0x247444642679102 0x224135c7b50e62 0x22604d889710fa) (w 0x1d92176c88b150d 0xe9656d885b12a6 0x132616c82d70bd2 0x13fe3bb8a111455)) (q (w 0x21d4441c881157e 0x254e16982d50a8a 0x106a543c21d0db5 0xb6416b877304a6) (w 0x2afa20dcabf0c2a 0x21e420587410eea 0x254c20d8611085e 0x106e24382d705aa)))) (q (q (q (w 0x21e443a89290815 0xb5c16a842f0866 0x1e3c3b28a1a9253 0x17a442d8881043a) (w 0x17c429f89290c0e 0xb5c243841b110a 0x1faa20dc61505b2 0x1abc4b98a2902a2)) (q (w 0x36c3ac87450e7a 0xb5c16a842f10f2 0x2a5c441888482a3 0xb54565887502a2) (w 0x14fc303488385a6 0x28c41649298be2 0x137409084570fd6 0x54443a40a381ea))) (q (q (w 0x106c44180a30866 0x244456d412185da 0x10bc43c87590e7a 0x21da0a8c2d705aa) (w 0x221406d857b0d72 0x182c4c685f110f2 0x185426482d905aa 0x2b6a0a8c151112e)) (q (w 0x94c1d246b98eca 0x225c30a82d905ae 0x4844478151074b 0x26c44b81070112) (w 0x104a090c2251126 0x10bc530415181b6 0x220e297888090ef 0x21de16b82d510ed)))))) (q (q (q (q (q (w 0x54616b82d502a1 0x202c4a9c2a90141 0x1bdc0a888790966 0x874390871f13c2) (w 0x121c30a82d905ae 0x21d429488849453 0x17a41298acb14d6 0x220c4478a2910b6)) (q (w 0x28865018a2094c3 0xb6416b821d0e41 0x25cc5104a978c2a 0xbb40514a218e7a) (w 0x220e441888e95e3 0x288443b861115e2 0x41c090851514c2 0x26c44b82251126))) (q (q (w 0x50c07241078112 0x1aec258809d0caa 0x50e4b1888c8243 0x173405d812110f2) (w 0xb4c16b86070b92 0x224083889b0bde 0x258a090c2251126 0x10bc43c888d0176)) (q (w 0x44243bc2d305ae 0x15e427b88850b0a 0x92c309829f0ca6 0x1bdc48886db0eea) (w 0xb543a2873d0e82 0x14542f782d905ae 0x2b6c4da8abe8223 0x36c088875892c7)))) (q (q (q (w 0x2a52088c2d705aa 0x26cc3c784f70c26 0x184e16c82d705aa 0x12c428a85ef0d72) (w 0x216c10e811110f2 0x286c0b88ade8223 0x145405d88810d73 0x216c10e88770242)) (q (w 0x48611288930112 0x21d456d806b1509 0xb5429f8543111e 0x21d243bc51505a6) (w 0x2b6c44785451456 0x1dcc3bb89111422 0xb5443b8885157e 0x2ce24dac51505a6))) (q (q (w 0x21e443a8759123e 0x26d4303842f0866 0x17a42f782d705aa 0x41c44d81211102) (w 0x894449809b0112 0xfc457386548113 0x22a04dc9410bb6 0x12c404d86bb01c6)) (q (w 0x10bc2f98089001a 0x108402b84248117 0xf4c1e580108137 0x223a051c88b0146) (w 0xfc44c680a3074a 0x14542f9809b0b9a 0x2632051c897085e 0x106c44783a50992))))) (q (q (q (q (w 0x225c30a85150146 0x22e044808b1136 0x119456981d710b5 0x225c203808b10fa) (w 0x15144b1888e8117 0x29c11f885a8147 0x1abc48880ef1436 0x41e199871d0e2a)) (q (w 0xb4c16a80c900d6 0x1ac06981068243 0x9940bc82d305aa 0x202c08a81b704d2) (w 0x14540448005001a 0x150c43a808b0bce 0xa641a941079102 0x13bc3f5885b02d2))) (q (q (w 0x29c22b84671436 0x1c542008a171222 0xeec4ea8a430e6a 0xb5408384b310fa) (w 0x145416c82d305ae 0x21d429f888f0116 0x21f2083c8810a86 0xb6203842f005a)) (q (w 0x48408a81b702f1 0x26c21185e301c6 0x4564408005001a 0x216c10e80bb0d71) (w 0x24d2016c881005a 0x41c211811501c6 0x22c2f385f3001a 0x150c43a8089063e)))) (q (q (q (w 0x26a083c515005a 0xb40838451089e 0x41e28a85f30112 0x4562f382650c71) (w 0xa6411f81230c7d 0x178c1f881150226 0x216c0b4855f0bb6 0x286c27784eb0136)) (q (w 0xb641698881005a 0x179c28a85f3001a 0xb4c16a8a38822b 0x38c18e84228243) (w 0x11fc23d810f0022 0x7d440540e3801a 0x60c25884b31136 0x22641298ad48247))) (q (q (w 0x202c26080110902 0x20b2112c5f31116 0x25d4112895d043a 0x17cc16989a90fd6) (w 0x48e091887d0306 0x48c2188a3d10e9 0x24445088115089e 0x1ddc37b868f12e6)) (q (w 0xb5455f87790ee6 0x41c442851505a6 0xb02045c0890116 0x21d403585290ee2) (w 0xb542f386070862 0x2b843da410785a6 0x10bc218887d10ea 0x48e2e68606822b))))))) (q (q (q (q (q (q (w 0x220405d851d0d71 0x94c42d821d044b 0x225a08ac1150c22 0x22c2f98115020e) (w 0x21d429a8880820f 0x17cc3038431022b 0xfc400842698bce 0xdfc21384230742)) (q (w 0x1542f984310692 0x222c08a804d809a 0x10bc3034115863e 0x198443e43498be6) (w 0x2d5c2e5889b0692 0x225c44181150a1e 0x45618f85f304d2 0x172c2f9802d0c0d))) (q (q (w 0xb4091842684d3 0x454134850f00aa 0x22c0838885063e 0x44a045c5f30112) (w 0x17c44a0800d0292 0x114c09c8654820f 0x432083c5f1020e 0x2504083811582a6)) (q (w 0x41e2f88089001a 0x113c25b8153021d 0x41e0448107001a 0x3ec44786d515e9) (w 0x4e615b81238be2 0x4e414f80b11015 0x22c43c80f50246 0x2a32058c10710fa)))) (q (q (q (w 0xb542a1887513aa 0x253c3da40f585ae 0xb542f38897140a 0x121c07a86070247) (w 0x21e4083887d0162 0x1d62058c5f10116 0x1ac07ac333123e 0xb4c16b82d50a76)) (q (w 0x172c34c81fa820f 0x142a183190c0e 0x52440541398be2 0x278450189430fd6) (w 0x198454b887d135a 0x17a42f3885b112e 0x41c447853f0c0e 0x2c444d813910ea))) (q (q (w 0x22c43c808905aa 0xb5c4ab40b18be2 0x526416810785a6 0x133421a854313d5) (w 0x28f20fdc5e90be2 0x21d412986090a2a 0x17a42f882d30866 0xb5c3ac87410e32)) (q (w 0x7ec43e426985aa 0x27ba0fdc87904d2 0x223c44081210e36 0xb6416985150a7e) (w 0x1cf44b9810684d3 0xb540fd885b0eb2 0x2b6a0fdc87905ae 0x7ec05843198e36))))) (q (q (q (q (w 0xc1c32a40b18116 0xc1e2f781fb8ca2 0x4c220dc5e91515 0x2b2c55a41318af6) (w 0x28a228c253051e 0x223443c40a38a2a 0x1d043ba8af28983 0x21e416b82d50eb2)) (q (w 0x22e05888850116 0x2c631184530225 0x2c7422b81a91585 0x6a655c89731222) (w 0x50a264c08b1126 0x50e16982d7016a 0x14cc275463f8fd6 0x157c16c82d31102))) (q (q (w 0x244423f82950c7a 0xb5431f87590e7a 0x21f4045889305ae 0x12cc087463f8992) (w 0x292442d471b889e 0x434132863b0bd6 0x3438d80b1029a 0x113426c80e28163)) (q (w 0x222c0a9871b0162 0x176c04d40b1801a 0x2c404440e38ba2 0x132443e808b1126) (w 0x223a058c63f10f2 0xebc3b085b90a6e 0x87411745b990ea 0x19a44ad888e8c7f)))) (q (q (q (w 0x25ea3b0c44f089a 0x43c0a188790e36 0x225c00687eb0ec2 0x224c264887d0162) (w 0x21f40a980890116 0x25cc501471b8992 0x1c642dc84dc8ec3 0x1f3403380f10d56)) (q (w 0x43c227844d02aa 0x202c069815310ea 0x21f4006871b029a 0x22c44980890992) (w 0x10b40a188788b73 0x50c51884388287 0x1fac08784531126 0x53444b84d702a6))) (q (q (w 0x132443e80b10b72 0x226044800d0116 0x289a045c96d10f1 0xbb2058c2d305ae) (w 0x25cc05841438022 0x1372176c79f0163 0x14cc2fe44538962 0x14cc17685fc8993)) (q (w 0x4453142ed9102 0xf2c44581428b73 0x16e644585b88287 0x26da0fbc1f70b65) (w 0x12bc2dc471b8952 0x189422a47718952 0x9e453347b58956 0x11f444b88838fd6)))))) (q (q (q (q (q (w 0xeb244cc45708f6 0x28606980a100ca 0x226c4df82c91299 0x1fac05980a10552) (w 0x5340a987cd1016 0x224c2f3847b02aa 0x2c439e40a185da 0x226c258887902a2)) (q (w 0x137444b84871452 0x28610e80a11132 0x5344c689bf0995 0x2632265c5e904a6) (w 0x2474446887904a6 0x1fac05a84030e62 0x132a201c45708fa 0x21d2265c35f06b6))) (q (q (w 0x22662a2853f15c6 0x17a4265840309b9 0xb4c16b80a110b6 0x1faa050c2ed1126) (w 0x87435c81530166 0x224c440825310b6 0x224c305851505da 0x281443c440385da)) (q (w 0x226c30984870ee2 0x26cc48e82d5161e 0x21dc44244cb9102 0x179c42d821d0996) (w 0xbb444984030bd2 0x2212201c5150142 0x17bc2f8889b161a 0xb6416a85150806)))) (q (q (q (w 0x100e4d982ed1126 0x17c444d81311109 0x4c616c82d50bde 0x132e4d98517157d) (w 0x184e22b84771105 0x140c2c885b90f6a 0x226c30a878e8d73 0x87426588850d72)) (q (w 0x179c42d88971102 0x181c2e585cd0bd2 0xb5c4d984030262 0xbb4449808905b2) (w 0x179c13344038142 0xbb444985f10c0e 0x2b6c28b888084cf 0x4c430344cb8bce))) (q (q (w 0x1d9413388850996 0x1ae617688930806 0x60c43bc0db0499 0x87435c87790dee) (w 0x132c30385f310f2 0x99c44282ed1126 0x184441684030eca 0x202a133c2ed1126)) (q (w 0x4444ae861f0522 0x1de437b89df053e 0x8742f78183157e 0x132c4df825310b6) (w 0x100c13385150eca 0x44644d82ed1126 0xaa435cc14d1015 0x1de437b818313be))))) (q (q (q (q (w 0x1454088857b09ee 0x20b416c82d504ce 0x1ae2441c2ed1126 0x21e416a818304a2) (w 0x13dc3ba8883131a 0xb5426581110af6 0x1d94176889305b2 0x44613385150806)) (q (w 0x22142a187a310e9 0x100c38982670222 0x202a088c2ed1126 0x121c256864f0552) (w 0x1be43dd861309ba 0x16142dc889b0c2a 0x282410e85790b0e 0x17a42f3885b112e))) (q (q (w 0x222c2f8853f0c0e 0x24f2128c2d905ae 0x202c15480df139a 0xb5425584ad1136) (w 0xeb2133c48705ae 0x2cc032895d01a6 0x5343f587cd1016 0x8740a9818302aa)) (q (w 0x944442825310b6 0x224c0508111111e 0x2634260440385da 0x27844f7885b0bd2) (w 0xb043b987771222 0x100c56588751102 0x4444478251110a 0xbb444982d905a6)))) (q (q (q (w 0x2c438a40a18142 0xb4c05083af065e 0x26a058c06b05aa 0x2c443a411187e2) (w 0x28e0518a128163 0xbb444980b10c0e 0xc6419840b18c56 0x21d43e6853b00d2)) (q (w 0x50c1e283cd111e 0xebc16982d50b72 0x148c1d242518c56 0xf64051888f0c22) (w 0xb043b087728147 0x11dc3f580a310ea 0x17c422a889b110a 0x2242e885d50bde))) (q (q (w 0x18ac05082ed1126 0x216c10e86128147 0x17242e685e908aa 0x22412880a30162) (w 0x28e05082ed1126 0x1c544b98a171101 0x21d43e680690662 0x11d42dc83c5079a)) (q (w 0xb4c16b82d508ae 0x179c3038515075e 0x144c2ec87988163 0x694160817d110a) (w 0x1c7438986cd1366 0x1f3410580690662 0xe8c1cf888f10ea 0x16e40a183c5079a)))))))) (q (q (q (q (q (q (q (w 0x179c1d782d305aa 0xc66164863a84a3 0x145405882510c42 0x179c05089750c0e) (w 0xbb444980a3112e 0xb043c585a28163 0x1f3429d820b0af6 0xf141e6888f10ea)) (q (w 0x11542af85b90286 0x179c1d780890c6e 0x1c1a044c2ed1126 0x14ec10582c100d2) (w 0xf3444788750f9a 0x11d42dc8143078a 0x226c44281830112 0x17442ea85ef0be2))) (q (q (w 0x224c05188970162 0x223a044c0a105da 0x145444c84eb0b36 0x193c2f886071102) (w 0x92c0c185bd110a 0x24443ba87bd049e 0x1cf43a089e10dee 0x37c15484130e8a)) (q (w 0x216c44d880b0bd2 0x16e413384ab095a 0x121c3b883a110f2 0xb4c16b82d50112) (w 0x284176889305b2 0x22044f7882c8113 0x2b6c4ba82d905a6 0x26cc16088850be2)))) (q (q (q (w 0xcc438a87131222 0xb4c16a853b00d2 0x21d41d782ed1126 0x1f341e9888f079e) (w 0x226050808907aa 0x224c044842f0115 0x48443e408985da 0x22e38c85150112)) (q (w 0x21d42a18abf1109 0x22e28a87750116 0x22443e888d03ad 0x17cc218860a8143) (w 0x182c147813e8147 0x286c050885a8163 0x220455f87731222 0x1d0428a8543110a))) (q (q (w 0x1d0405041438116 0x2844090408b8116 0x21d428a82c10eee 0x286044887d0286) (w 0x216c05082691109 0x21f40a188750116 0x4c4304408b8112 0x1d044b987750292)) (q (w 0x286045888d0e7a 0x10c443a853b0059 0x28443c85f30c0e 0x1dac094402d8116) (w 0x277401685e71102 0x22443e85e7112e 0x134287402d805a 0x150c18a85f303fa))))) (q (q (q (q (w 0x17a4129860c809b 0x17cc016888f0a8a 0x894442408b8862 0x222c30385cb009a) (w 0x17cc016888f0a8a 0x22c42d821d0862 0x224135887c8117 0x1822050c08b10f2)) (q (w 0x223c2a285e70292 0x223439e8973005a 0x225a090c08b10f2 0x21f42f7812104d6) (w 0x4a604588790112 0x2a2c22b80a707f9 0x216c3f58995051a 0x17442eb81071352))) (q (q (w 0x48c05088970242 0x25cc094889b0922 0x21f4169888d0e7a 0x22e04588790112) (w 0x286045894710e9 0x216a083c7ad020d 0xb4447810700fa 0x21d4044887d0142)) (q (w 0xf1c2da402d8116 0x22e191842080fb 0x224c04481a910f9 0xfc4212402d805a) (w 0x28625886508113 0xbda083c299047d 0x4861a0802b070e 0x932091c0bb1261)))) (q (q (q (w 0xc7c23141299272 0x4c62fc8423084a 0xcca0a1c5f50a11 0x52633a82ff0322) (w 0x6a62c285f50a21 0x89615182a71315 0x1a0a128c5e90145 0x1c6a057c0af0182)) (q (w 0x42060c47507e2 0x92a133c3c5079e 0x247449380db1272 0x77c13181c484d3) (w 0x8da131c63b0c6e 0x2c0e34125824a 0xfc42e241c791e2 0xa5431c426b8bee))) (q (q (w 0x2c2a160c5cb0bb2 0x1b5c34082ed81c2 0x934023840e863f 0x1e9c3ce86f7123a) (w 0x2784486432f81c2 0xcc649e80df0dea 0x26fa13fc27f01d9 0x29fc27d43a58866)) (q (w 0x1ac17f8914879b 0x56c17f84fa87ab 0x158427643fd82be 0x104e488883b0807) (w 0x6aa22ac2e909dd 0x11520d5c15902b6 0x3ca231c15f02b2 0xf6c1a5407580ea)))))) (q (q (q (q (q (w 0x130603280f2895b 0x932265c77509f1 0x56c27bc5fd0eba 0x13ec41f45a382ba) (w 0x12cc21182f9062a 0x26cc4198805085a 0x1e7406480db01a6 0x57c0ad85fd0b46)) (q (w 0x16f636681aa8b73 0x20bc2e2c5fd0f4e 0x16e641d85330b72 0x174430884d91329) (w 0x213c2f589ed04a6 0x11422eac5150b72 0x16e442788450866 0x263443b883288a3))) (q (q (w 0x68c362892704a6 0x56c228882f00d6 0x213c2f5815902ba 0x2432228c5d50b72) (w 0x20cc24880db141a 0x18242f785f310ae 0x16e6129815d02b6 0x175622888370bd6)) (q (w 0x20fc425859f09f1 0x1ac41785430a8a 0x1b243ba81a315ae 0x56c06d824d0de6) (w 0x14540af815902ba 0x75c41b45d58baa 0x17562ea845188a2 0x1e74306c4c91075)))) (q (q (q (w 0x114406d824d124e 0x5740ad85d5109e 0x17562fa898088a3 0x36c2d146138b0a) (w 0x121c32b45a3909e 0x176c21246758af2 0x1be621789be8d73 0x20da383c40703ad)) (q (w 0x17a41298707131a 0x5741f2878e8e27 0x296441f471b82be 0x1d94276873b0a2a) (w 0x57c0ac85610e36 0x20fc397882e8e37 0x17c421980db10ae 0x56c30486110bde))) (q (q (w 0xefc0338b068e5f 0x55421987c7105e 0x1db442b8a11137e 0x158438d84ed0c2a) (w 0x56439785151076 0x17a4228885302be 0x1d6238dc7131066 0x18541f286db0e7a)) (q (w 0x57430485ef10ae 0xbfc228885302be 0x29ac41f8acb105e 0x20cc2f4871b1096) (w 0x16f43bc472f8e26 0x20fc397851507fa 0x212c5658a6b105e 0x1c4c41985e90e36))))) (q (q (q (q (w 0x5741f286da8b7b 0x94c2de471b82be 0x1dbc37b88768b7b 0x212c41d856109da) (w 0x5640ae815b0a8a 0x20cc228885302be 0x1bc2397c5150e26 0x14540af81590826)) (q (w 0x5740ad88768827 0x1dc638988330ec3 0x104e22888530826 0xff43bc86f70ee1) (w 0x104c425853f107e 0x20bc28a87131066 0x17bc4f643fd8e5e 0x16f42dc88368827))) (q (q (w 0x24fa1fec5e907fa 0x14f442745b988ca 0xff442785c507fa 0x114433488528b7b) (w 0x171642583fd109e 0x2b04171805b03cd 0x20dc21683d90682 0x150441d80290a66)) (q (w 0x16f441783150b8a 0xa61fe884f080e 0xa441983fd0b45 0x20ec1fe884f0a66) (w 0xff4306884e8053 0x20ec2b08b1083cf 0x185c1f386da8b47 0xba4185870d0d46)))) (q (q (q (w 0x20a4000815d080e 0x13bc58885671086 0x214c0ac879f1222 0x13ec27c839908a2) (w 0x57c0f3879d1366 0xa441f883b0a32 0x60ad83fd109e 0x185430b89d10b05)) (q (w 0x159c4218829035a 0x1e7c4888b110ac2 0x13e41cc845110a6 0x79c3ce89b309f6) (w 0x20fc41d851902be 0x56c1fe884f0052 0x1e7c00088330e36 0xe9c190400183ce))) (q (q (w 0x162c03e40298a16 0x5762c2850280fb 0x56451a89710ec1 0x181a0d6c001104a) (w 0x1e7c30641e78866 0x44128a5d133e 0xff613789b08643 0x18ea190c321109d)) (q (w 0x1634563445188fe 0x18242e585028b7b 0xffa281c53f0b0a 0x14fc0ae45c5934a) (w 0x118e29a846282bb 0x20cc218882f1076 0x1836374876b035a 0x44128159146a))))))) (q (q (q (q (q (q (w 0x16c17c83468e27 0x13bc0d184fb05c6 0x20bc026883f0a3a 0x181c2e5883b08c6) (w 0x26cc364876b0e26 0x56c51a86e30dd2 0x17cc0af8159108a 0x441281ad1066)) (q (w 0x1b3428a81aa868f 0x151441784630ede 0x20921a3c3471076 0x168a000c00114ba) (w 0x179c41d88530a5e 0x1ba43b583471096 0x20cc2f9860688c7 0x6b6231860d035a))) (q (q (w 0x2c4441f859d09f1 0x6ac0d0882f0a86 0x212c0af815902b6 0x1b2437189b3068e) (w 0x6b428a86e90ed6 0xa544d040018002 0x6000832082b3 0x25e20adc2d909c5)) (q (w 0x17bc4ba415f8bce 0x6b62fa85028357 0x3ea16cc519156d 0x17c40d940fb8bea) (w 0xc862f989768367 0x29321a3c5ef0ca9 0x14645a644638a46 0xfe630f83f889c7)))) (q (q (q (w 0x662281c5351611 0x17dc1e041998bea 0x4fe2e3813e8783 0x492018c5eb0061) (w 0x17ac0424125851a 0x83628e820c810b 0x3160628007018d 0x31e28685d30a21)) (q (w 0x662286c51d1525 0x11b459f419986c2 0x9161b982448a23 0x10622d1c5eb0d39) (w 0x14cc46a44198bce 0x13844dd45d38a4e 0x17f444e879e8c1b 0x1c4e3cd85fc8d3b))) (q (q (w 0x964048804313ad 0x684118822d03d2 0x1b3434789df049a 0x40c1821d0dee) (w 0x6840e5822c8e37 0x874366868f0e36 0x7ac0d041cb8306 0x60c28e8b4103e2)) (q (w 0x24434041eb8a1a 0x13bc12680250086 0x267c48889270462 0xb410e86c70d8a) (w 0x60c28e817109c2 0x7411840258002 0xb410e868f0396 0x185c1f4871e8397))))) (q (q (q (q (w 0xde42ce8b350d02 0x13bc27687a10042 0x68401e81cb0ede 0x19fc3bd80250346) (w 0x13ec037802d0dae 0x7ac27081830a3a 0x14342a88171043a 0x217438f46178002)) (q (w 0x41bc8b2d0c32 0x18741f3871e86f3 0x16740e6861706f2 0x72c3b784ef09da) (w 0x14342a8806f005a 0x13ec0d1803d0342 0xde627081830a3a 0x8c20adc15b0f1d))) (q (q (w 0x276c1fd459d82ea 0x18761f282e90c2f 0x932179c00105e5 0x11e44ce467f8306) (w 0x524277471b8c42 0x1cbe1c3863c8293 0x4a6493891d0251 0xfb43b0c0cf081d)) (q (w 0x8c456e84ee8ee3 0x1e2e49b890c8ef7 0x96c124479b81da 0x28ec27c425984b2) (w 0x7b60f681e90f43 0x240a3d1c0db01dd 0x1eb656789010cba 0x2d1a3ddcb451189)))) (q (q (q (w 0x1d3425247c791b2 0xbfc20744a58d46 0x17dc1f8842a8e9b 0x374111824c8f9b) (w 0x5de0e4817681bb 0x36c26481290f39 0x202e519890c900b 0x209624c84931185)) (q (w 0x209440884911045 0x13b42df840c904b 0x19ac33789009053 0x2c00a8784905b) (w 0x10aa417c7db0022 0xa42419c5f70962 0x24443c64291856e 0x15402c8422906f))) (q (q (w 0x12c02784229077 0x17e418a8a74809f 0xaa406f824e907f 0x35424e840c9087) (w 0x212e388830c908b 0x3b401e80b90d06 0x1d6400080cb01e2 0x1e9c3ce86af123a)) (q (w 0x213e06a83e50bfa 0x424d849f1315 0x87e10f891690a7 0x1c242bc5f312cd) (w 0x428240718002 0xe00080028a0b 0x217233cc0010cf1 0x4341485d8002)))))) (q (q (q (q (q (w 0x19ee000867a8d07 0x1b5a340c0010d01 0x403d46d78002 0x1b6600086d880f7) (w 0x1a22369c0010da5 0x40d846898002 0x104600084108363 0x262a1a8c00106a1)) (q (w 0x459948818002 0x34600080d09107 0x2c5a1aac00106a9 0x410948858002) (w 0x89600082248427 0xc7a057c001015d 0x112c26340018002 0x1b0e34086c2863f))) (q (q (w 0x25d2446c5ef13a5 0x17c4476488f885e 0x36c3cd48998bde 0x1d8a48bc0b5113b) (w 0x232c00a800b0022 0x24d63418358923f 0x26cc12685c109f1 0x1e7449cc6f7126f)) (q (w 0x24f62fe81830f4e 0x8c2397c3850e5d 0x16f44c0494382e2 0x251e54284ea8b7b) (w 0x253e09883230845 0x247a172c2e51269 0x36c125495783ae 0x354206495b843a)))) (q (q (q (w 0xba446c49638946 0x1a3c4b98a2492cf 0x17f44b6c7a70f3e 0x25ee4fc851292ef) (w 0x155c2ac83d90b5d 0x26560b888d89317 0x156428580590a11 0x1c3c18640598ab6)) (q (w 0x17ac31c45098e46 0x131a4cec5570aba 0xd9c47e845d056e 0x179c31c49a186d6) (w 0x26d60c189de9363 0x26de2fe87a70dee 0x115c3e3817112d9 0xdac1b383610c7a))) (q (q (w 0x60c52a496d8aae 0x17f24e6c81b1377 0x1bdc4dd496d92da 0x20da4e8c5fd0f4e) (w 0x15744d84837933e 0x2ec07749b18aae 0x275e35780ee93ab 0x20124eec5ef0ca5)) (q (w 0x121c45d88058306 0x23d432986570bee 0x15742ac82c513ba 0x60c0d249eb91b2) (w 0x280e33288fc93df 0x23c2502c51d13dd 0x286e10b8a138cc6 0x27ac47e80650fb6))))) (q (q (q (q (w 0x28845ad8a049443 0x281646c851d0406 0x267443580bb12d9 0x2886332891e92db) (w 0x26cc4da86470a19 0x684323c6c5124e 0x21ac512c18302e2 0x74413986d6944f)) (q (w 0x8b4276802503d6 0x1b144cf89111366 0x23e40b881a10d8e 0x26c44358183043a) (w 0x153410182c704a6 0x9646c851d09c2 0x23644f5864711f9 0x7ac0c181a083d7))) (q (q (w 0x236428e820302e2 0xb1e28384ec83d7 0x17842f4898d12ad 0x141e1b0836706d6) (w 0x9428381eb10d5 0x26c2012ca0511ea 0x7ae0df88f914f6 0x249c4d984690251)) (q (w 0x36c03281a50d8a 0x85c41781830a3a 0x80c0f5865f11e2 0x23641b5836706c2) (w 0x9601289eb11fa 0x289c0128a0511e9 0x23f446c851d0406 0x29ec4ce402593d6)))) (q (q (q (w 0x247a234c1bf11f2 0x145c46c45078cce 0xd84219848292af 0x27c4285499d86d6) (w 0x156c2ac81390a86 0x27ae01288e50be2 0x8740d389cb0459 0x26c4435826f02e2)) (q (w 0x1ac32f88f903d6 0x145429f88f10f8e 0xdac1b383610406 0x277447e802511ca) (w 0x22a42ae8559058a 0x142c02c89f0940b 0x17c42ad8559140a 0x27aa4f8c02511ca))) (q (q (w 0x150c0d988cb0866 0x23942ad855913e2 0x17d432949eb804a 0x28160a6881a93e3) (w 0x23944f8866311f9 0x15742ac82c5004a 0x27ac47a898b11e2 0xdac4f588f51442)) (q (w 0x27c447e836106ce 0x1564162802511ca 0x14f4598498b8aba 0x2882513c9eb11ea) (w 0x23f41b5836706c2 0xb1401288e513e2 0x27ac47a855d0ab2 0x1bdc0fa8a049453))))))))) (q (q (q (q (q (q (q (q (w 0x31c0be85fd0f4e 0x9447289f111fa 0x14f42ae8559058a 0x28a44f588f51152) (w 0xefc0aa87da940b 0x289c1d785af11e2 0x155c2fe87a51422 0x23d4454853d0ab2)) (q (w 0x281417c8a2913d6 0xba43e3498b9316 0x1e94508806b0666 0x692502c8a90bfa) (w 0x150410c4a2780ca 0x6fc0dc84390433 0x27c447e84071436 0x1564162802511ca))) (q (q (w 0x27ac47a898b0aba 0x22a40be87b09437 0x17842fc842d0a26 0x1b342ad82031436) (w 0x9447285fd0f4e 0x23d44c585150ab2 0xd841b3836b13d6 0x286e0eb886a8f63)) (q (w 0x2882425c6831095 0x23944f888fd0f62 0x15742ac82c5004a 0xd9c1b589eb11ea) (w 0xba451547b186c2 0xdac1b383610f8e 0x1ec417c833f1152 0x14542fe87a51422)))) (q (q (q (w 0xcfe4f588f51316 0x23d44c585151409 0xd841b3836b13d6 0x1ec42a08a128f63) (w 0x23f44f588f505f2 0xb1401288e513e2 0x1ec64c5855d0ab2 0x144c40d817d03e9)) (q (w 0x156c2ac85f90966 0x202e06d880a940b 0x6fc0dc81550431 0x20ba10cc02511ca) (w 0xd840aa80f100ce 0x1abc06d836b06ce 0x23d428a85fd0f4e 0x86610c88a913d6))) (q (q (w 0x2814289883b13f1 0x1ec410c85e10bf2 0x1e9c37b855b037e 0x23944f888fd0bfa) (w 0x15742ac82c5004a 0x27ac47a898b0a2a 0xcfc1b0836706d6 0x23944f888fd1442)) (q (w 0x15742ac82c5004a 0xd9c1b589eb11ea 0x1644fc402586c2 0x9342e1875880b3) (w 0x15742f386368433 0x16428542c58aae 0xcfe02a89f880b3 0xdcc21f83911269))))) (q (q (q (q (w 0x102c207832d0122 0xf94174840107f6 0x93a048c88b0a9a 0x13b21b9c2d90812) (w 0x2821c8c1cf03a2 0x2862ac855d0bee 0x2892162c2c511f1 0x26c04544098a3a)) (q (w 0xc2c34187108117 0x142e174860c8817 0xb122a6c2ff0d35 0x1532162c45708ca) (w 0x17dc24388bb0306 0x15642ae86530cae 0x26cc52782488a9b 0xdcc402469b8dee))) (q (q (w 0x26cc3d386f70306 0x29a435a43738f3a 0xafc32946b593ca 0x15744d885590bde) (w 0x1662f880588f63 0x1b8c4d9846311ca 0x23640598171046a 0x7ac14a886b0ff6)) (q (w 0x16c4478855b037e 0x9bc2ab8559004a 0x23e43d888fd1362 0x6fc2ac80588f63) (w 0x26cc28640598ab6 0xb1c2cf8765037f 0x5c42b084e10e76 0x23940c1852311b2)))) (q (q (q (w 0x166129886b00b2 0x15742f784b70ca1 0x1643d8459f8ab2 0x156401285b111e2) (w 0x1b8c48c40598aae 0xbfc2bd80db0e06 0x22a44ab88fd1176 0x267447285ef0be6)) (q (w 0x21ac52c860904de 0x179c4d88637052a 0x23c42ae88f903d6 0x155c2ac80250b62) (w 0x23f202cc0590c22 0xcc443541eb93ba 0x121c14f88bb1036 0x2774050859f0826))) (q (q (w 0x23f446585ef0ca2 0x157402c865f0cda 0x156401285b111e2 0x133424140598aae) (w 0x232a198c36b06c2 0xa54305833109b2 0x15742ab86371362 0xf942e243318bce)) (q (w 0x22ec10e80b3045e 0x1fec43583310be6 0xa54147826f08ae 0x15742f389b10c6e) (w 0x101c21a43318aae 0x23c22cfc1d706d7 0x171602c853f0cda 0x27723d8c33111f2)))))) (q (q (q (q (q (w 0x15642ae88fd1342 0x201626684070cc2 0x21ac448828d0ff5 0x34c49686f110f6) (w 0x179440d821b162a 0x277420a84c3053e 0x15642ae88fd08ba 0xb1402c85150ab6)) (q (w 0x22ec05188a905d2 0xcc447c860b100a 0x21ac488850a858b 0xebc28181d70e2a) (w 0xb1432f88f10b66 0x201445d80a31152 0x145401285570ab2 0x239419888f900b2))) (q (q (w 0x1bbc4da42c58f62 0x142e174860d082b 0x19b402c85151512 0x157447e89dd053e) (w 0x21ac2e288e50ab2 0xcc447c82c50bd2 0xb1619888f90cc2 0x23c432f84d708b9)) (q (w 0x135e30580590a7e 0x155c2ac84db0b65 0xb14465860b004a 0x28444d6809089b7) (w 0x1db4031805f123a 0x158427589470eca 0x138417f84db11e2 0x22a417484d711ca)))) (q (q (q (w 0x263430588bb0866 0xcc447c80590a2a 0x1fea048c2c51196 0x13cc3b5823302a6) (w 0x23c40b882e90ac2 0x14542a1853f1152 0x232c19888f900b2 0x2442f4886b058a)) (q (w 0x1f6c034820c89af 0x16cc17483dd02e2 0x155c2ac88f11512 0xb3a26dc059004a) (w 0x940e181b9053a 0x5c420a873a8373 0x136c2b081b9053e 0x17a443584d711ca))) (q (q (w 0x23e416288cb0122 0x198447e40918662 0xcc447c80910bde 0x1ddc50883348373) (w 0x60c3ed84fb00d2 0x16cc17f83af07ba 0x155c2ac88f11512 0x138402c8515004a)) (q (w 0x22ec0dc88cb0cbe 0x17c42f988fd11ca 0xcc447c80910bde 0x1c0c352406991b2) (w 0x94c285886a8123 0x2a2414f80690a2a 0x23c446c853f11ca 0x5c411641b980b2))))) (q (q (q (q (w 0x60c32387428387 0xa76034825310d6 0x8b437589ad0d3d 0xa5413784570ff6) (w 0x155c2ae89b10c6e 0x5c410e80590c06 0xb16034825310d6 0x7aa029c0530645)) (q (w 0x15642ae81b9053a 0x236429f88e51512 0x2a24035805911e2 0x158441441b980b2) (w 0x121c28a88d902e2 0xadc40d80d308ba 0x1bd44f086f11222 0x232c05088bb12b6))) (q (q (w 0xafc4d888f90cda 0x23f4329829f0372 0x15642ae80590bfe 0x7ae034825310d6) (w 0xa7627081710805 0x150c46c82c51151 0x7ac32f88f900b2 0x118c46c40598372)) (q (w 0x1b8c4d9805911ca 0x23e44d8826f1232 0x94c43581eb0cbe 0x140a02cc1b900d2) (w 0x22a426487a51422 0x16447a854111b2 0x15642d983af0b62 0x22ea034c0250aae)))) (q (q (q (w 0x19c050833505fe 0xd9c1b087db07be 0x286a050c8a9075e 0x68c078817101b6) (w 0xf6c46c87db00ca 0xadc4e641b98a2a 0x6e4454854d053e 0x1abc366891d1366)) (q (w 0x17f43d3879d0dee 0x942d885150b66 0x16447a85570ab2 0x6e603488e50306) (w 0xf641ee8aad0141 0x1a447281b91196 0x15642d885b30a2a 0x16447a80250aae))) (q (q (w 0x23d446588f11406 0x84c369406980b2 0x28444b383368143 0x16c428a85fd0f4a) (w 0x19c02c88f5075e 0xf6445483dd0fb6 0x942ab85590b66 0x24ba012c8f100d2)) (q (w 0x117c21d4069819a 0x13ba0f5c2e90373 0xb620b9c17305e2 0x1a720c2c1850612) (w 0x265411a42c58176 0x9bc14a87fb0166 0x18ac234886b12da 0xcda198c05911ea))))))) (q (q (q (q (q (q (w 0x60433d436180d6 0x1a3c19843678da6 0x9429c85fd0f4e 0x23e2198c05911ea) (w 0x23d401283310cd2 0x364341402580b2 0xec10c4059819e 0x2af201dc0db007a)) (q (w 0x7c427c40cf88fe 0x72c0d1421983de 0x22420e5c17109c2 0x364077433185d2) (w 0xc2420743df80ba 0xfea02cc0590d06 0x11ca201c2ef0ea6 0xd5220ac6cf0e96))) (q (q (w 0xc041228889087e 0xf9428182e9142e 0x28443cf891112e6 0x9161cb80b90f4a) (w 0x2bf41ac82ef07f5 0x3742a8893486ab 0x1a8a21dc1830a1a 0x374386819112b2)) (q (w 0xec21d884b061a 0x110c1bb82e905e2 0x1bdc1ff84010f46 0x24444b987a70d5e) (w 0xe5c01689b30f3e 0x36c48683e50eb2 0xee2fe879d123a 0x2e41cb82451095)))) (q (q (q (w 0x187c4e04245815a 0x117603281a6887f 0x17420780470345 0x2114156404781b2) (w 0x19341ac82210dfe 0x100c126867903e2 0x6141b9850d00b2 0x1e9c37b84e10306)) (q (w 0x26cc3cf891112e6 0x24341f28759072e 0x17f43ce891d01b6 0x16601d80ad0172) (w 0x214c06cc6ff0559 0x213c0f484030d12 0x170411081a502da 0x1740238301049e))) (q (q (w 0x1641228181065e 0x25cc3d386cd0dee 0xe5c01d879f1222 0x36c48683e50eb2) (w 0x1662fe879d123a 0x15442868a5f0489 0x1d6401d890d00b2 0x24744d9802d01b6)) (q (w 0x17f43d3879d0d5e 0xa3c018403b87ca 0x18446b870a80b3 0x103c077839700d6) (w 0x110c169837701b6 0xec1f283ff0802 0x1e7c4b987a70d5e 0x202c2fe879d123a))))) (q (q (q (q (w 0x51c0a98812830b 0x1fd40a988c483d3 0x5dc0d24245816a 0x51c40a41778346) (w 0x124c197c7f5055b 0x202c0c280b5048a 0xcac385403b8076 0x103c07783970042)) (q (w 0x10041bb890d0886 0x1bea0c2c3e507fe 0x21c20d8c27d0362 0xf641a042458cd6) (w 0x88436b432b8a82 0x11a60a6880886e7 0x18f41a9855f0201 0x8e00e80228203))) (q (q (w 0xd4e2aa85530f1d 0x1b4a0d4c5410351 0x19744574205840a 0x8740b5892e88e7) (w 0x135e32e88708993 0x136e236845f0e45 0xbca102c2070409 0x81e1ff840106ee)) (q (w 0x1e3a277c5830a19 0x21a212ec24904ba 0x11fc3fc45038e02 0x9d411a450b9192) (w 0x192c0ad454d82d6 0x56e126824b0306 0xc3227ec18309f9 0x16440e345578306)))) (q (q (q (w 0x15662fa89d30b0a 0x7122adc025121d 0x9414441c5804a 0x15760128a408513) (w 0x2822141c0250505 0x9456345c5804a 0xa1e01282868bff 0x2a15cc0250571)) (q (w 0x94008400b804a 0x5601280148023 0x2120c5c0250315 0x943704085804a) (w 0x168e01285a28c1b 0x8422d4c0250b51 0x940f24211804a 0x4ce012813283cb))) (q (q (w 0x98a0cac0250329 0x940264263804a 0x99e0128266809b 0x1e3a012c0250b79) (w 0x88412e45bd8442 0x16f630c85bc84bb 0x129230cc00b0ef9 0x89611288810542)) (q (w 0x2c252c0150e51 0x192e1e783c504ce 0x2c00a80110ebd 0x11d423d85590c9b) (w 0x1a260a387fc8ab3 0x1f9234ec5790b69 0x1a8e0f487f3029a 0x186600a80110c31)))))) (q (q (q (q (q (w 0x25fa367c4e109d9 0x4425246e18b8e 0x2ec43144a58016 0x1bee05d886c8ddf) (w 0x194237fc5790cad 0x4400b4701874e 0x13b2381c00b002a 0xa3c54c470b8abe)) (q (w 0xbac172470d8bd6 0x2b405c868285cb 0x25cc27084028e77 0xa428747439222) (w 0x1d2e05a87fe8053 0x200a3a9c96f0e99 0x2d43f94777816a 0x1ec605a87e48f1f))) (q (q (w 0x24c220ac3770829 0x1f6e1f28401082e 0x1f9606f84931219 0x16ca360c6c10eb1) (w 0x12f43ca47fb8b1e 0x1ab44f08184900b 0x202e37886f512e6 0x206e1fc857502bd)) (q (w 0x1d12414c73b06b1 0x24743ac482f93ae 0x212e2328a569077 0x2024427c2b7068d) (w 0x21ae2f389ae90a7 0x3c2440c2950fd1 0x67c15c488992be 0xae606a8aa4833f)))) (q (q (q (w 0x222e2c885f513a5 0x13aa262c4c51009 0x197c455462d8c5a 0x10d44df4805915e) (w 0x29c551489191a6 0x124c4294825904a 0xf42844853890e 0x3bc486840f093e)) (q (w 0x127e1f286a70e7a 0x24d2454c05f01dd 0x26b40c248bb8602 0x1b8c375891d0d5a) (w 0x139e2738400830b 0x295a442c1ef1109 0x19c53e48cb88e2 0x9bc48c48d988e2))) (q (q (w 0x23c61e885b691cb 0x24d247aca150e71 0x243247cc309060a 0x294c39c47978f2e) (w 0x11d423d879491fb 0x6241848a4a921f 0x24d60578afc925f 0x295a4abc1cf0361)) (q (w 0x1a3c472495f88ce 0x103422b87450c76 0x239605d83e51546 0x121c32a829f1259) (w 0x179c30f85ef11ca 0x259e4d9837891cb 0x8c43bd86e305e2 0x8740b884e10c8e))))) (q (q (q (q (w 0x13260b784c892db 0x24ba4b7ca0d0819 0xba44d3492f81c2 0xa54228497f82e2) (w 0x26562f8860a9317 0x1dbc3b286cd12cd 0x874270817109da 0x267614a894c92cf)) (q (w 0x112c32885a5060d 0xfe44a6848306ca 0x268630f85e712f2 0x26be4d585c112fd) (w 0x26f212ec92704b9 0x26c630f86530756 0x244438c87750291 0x526270873d0e82))) (q (q (w 0x26d614784d90061 0x273605d84911139 0x21b24ebc0d50f35 0x27cc3e549e5939a) (w 0x1d140a786af13d7 0x36c48b890d0fd2 0x27c605d889c922f 0x12442a189ed122e)) (q (w 0x14fc33389e493f3 0x10d44ba860704a6 0x13342f3840713f2 0x94c04189ec93cb) (w 0x85c1ed869c8107 0x27cc2a287cb09f2 0x249435285c110be 0x36c0c1812912de)))) (q (q (q (w 0x36c48687410eea 0x101c04188670d3b 0x2072492c4cd07ca 0x27cc37b81271086) (w 0x4a448686a50e8a 0x199c473818301b6 0x132c3a041278922 0x36c4b7890d0b82)) (q (w 0xf9443387a90306 0x124449281268997 0x49e4f289cd0bce 0x26b424f82ef0801) (w 0x127e51a86eb133e 0x267c492c1711469 0x256c4f2c6f11016 0x127a4fcc0bb01b6))) (q (q (w 0x2ec1f2817112fe 0x3ba24fc21d01b6 0x1d1451a86af0322 0x874486818512de) (w 0x25fe05d83e501b6 0x1a92417c82f1219 0x64436c80ef02b6 0xa9c1268a3502d6)) (q (w 0x27e440581850546 0x2ec1f280db043a 0x79e2a181e682b7 0x26be0b882e9135d) (w 0x127a4bfc15b12fd 0x27c424d815b12da 0xb920adc02d0176 0x27b443142e585a6)))))))) (q (q (q (q (q (q (w 0x1a8a501c54303ce 0x295c37b80b503ea 0xc423184570ef2 0x36c0c188cd118a) (w 0x231c129828f0106 0x280c1f2840710c6 0x5cc47c4a058bce 0x1bdc488874301ba)) (q (w 0x126c27087790ee6 0x60c06d850d1502 0x219c3d484cb10ca 0x25d430382530a8a) (w 0xf945018a050866 0x1ea6016815b0bce 0x218c21a825312e9 0x94c0a98a1891f3))) (q (q (w 0x54c02c8a18940b 0x25d2504ca0509b2 0x2a3a502ca09140a 0x217c06d806b01f2) (w 0x94c4da860a81f3 0x3e62f380f91413 0x1ea447c8a05940a 0x49e093815b080e)) (q (w 0xf94433869d0995 0x36c55144cb8922 0x94c147813e8d3b 0x49c2f884cb0f53) (w 0x128c3cd44cb939a 0x295a506c0d511f3 0x18ec22884571432 0x114606d85e707ca)))) (q (q (q (w 0x284e50c8a0d08d1 0x1ea44318451052a 0xaa43cb44518ba2 0x11440934a158946) (w 0x48a093c15b0996 0x5c451a86eb0d5a 0x36c472815b91c2 0x1a3c3b5878c88a3)) (q (w 0x275a265c7390e6a 0x257c40149d78926 0x286e093845092bf 0x106a472c0db11c9) (w 0x177430f8873051e 0x21cc42989168bbb 0x29c2ee82531443 0x28a62a18434944b))) (q (q (w 0x101c512860b0c12 0x2892518c4cd0bce 0x2882512c1271436 0x15142ba81dd046e) (w 0x28943058609086a 0x101c31d86390712 0x29c2ee84cd0bce 0x28622eec1271436)) (q (w 0x17762ee8295051e 0x257e411814712bd 0x2682510c8531545 0x10d40ee8543024a) (w 0x20c305881b144b 0x115c510825313da 0x179c2038979129a 0x2882519c61f099a))))) (q (q (q (q (w 0xa5414787e908ce 0x275c4af861f1466 0x286c09383e50bba 0x28942ba45dd81b6) (w 0x257e1fc89790c16 0x114450dc7a910e5 0x177609385dd0bde 0x79c493867f11d9)) (q (w 0x26bc51a88b10dc6 0x26f446988e102e2 0x179c1f289f1090e 0xa7c10e80db0176) (w 0x1774093802d13f2 0x234c50488728cff 0x179c4c549f98bce 0x26cc184843a9317))) (q (q (w 0xbbc1788867124e 0x280c3528397093a 0x24c4523889d0fb6 0x20244c58a1901f2) (w 0x179c43188650522 0x268207cc61f005a 0x77444881251406 0x182c4bc881b09b2)) (q (w 0x122c4f680310b46 0x27e407c8253051e 0x49c018c5e7080e 0x93207cc67f0bba) (w 0x49606d821d13ca 0x262c40180b51436 0x226444d88d30306 0x49c07c85d10bde)))) (q (q (q (w 0xff43c640f98bba 0x2ec0924127846a 0x23bc0418868824b 0x13342038667139a) (w 0x20c47288fa8107 0x257a1fec0f90bce 0x94c14789ed0b46 0x23ec1fe88690a06)) (q (w 0x179c31584070106 0x20e26680f9108e 0xff646b82e90e2d 0x1bc40778b511469) (w 0xd4c36d86a50dc6 0x2ec2a98555043a 0x1c32281c3e50877 0xff405380b50a16))) (q (q (w 0x94c4ba8433114e 0x23242a9854f07ca 0xff4281886887fb 0x20e07c808301b6) (w 0x103427c82470c9d 0x91e39e87730f72 0x94c37080a707fd 0x21a4147899708ae)) (q (w 0x12441238973150e 0x154c2a8855507ca 0x238c2f788fb0ba2 0xaa439f42478be2) (w 0x36c0a688190946 0x17bc47d82471192 0x3e42aa85510106 0x3e62c380c68107)))))) (q (q (q (q (q (w 0x245a123c2f70689 0x273428a89ed0922 0x15bc2ad43458106 0x11461a2845087fb) (w 0x14544f68a3110cd 0x187c429889d0106 0x20c28a89ed10e6 0x140c28e88648a07)) (q (w 0x14544f6834508a2 0x13a420043458106 0x1cf43478973146a 0xf9406d890d0e8a) (w 0x126c24f44518176 0x126e016845188a2 0x127e43184331409 0x127c24d802d12fd))) (q (q (w 0x179c1a289ed0c0e 0x217a24dc0830a2a 0x14a44bf88630866 0x181c24d851d005a) (w 0x14542f3834513da 0x1b2c077449b8106 0x5c40cb8a35093f 0x36c01880bb024a)) (q (w 0x126c0418345005a 0x6140c98a348063 0xb405d80db024a 0x21940418031030b) (w 0x20c28a89ed0062 0x64e29a88a48063 0x22644e687a910cd 0x114443343458be2)))) (q (q (q (w 0x10cc0c9445184a6 0xd1446384510c22 0x17c404185151132 0x217a0c9c031005a) (w 0xd16431886d1596 0x64e041851d0325 0x64c0c287a910c9 0x10ea018c0310106)) (q (w 0x17c44f6886901b6 0x147446b418587ca 0x1454018818511c6 0xff44bc40318106) (w 0x161c2da40838c26 0x188c3ca80350422 0x23fa0c2c8510c42 0x121c3cb41938cce))) (q (q (w 0x16444d889d3053e 0x28520c9c193120e 0xff42d8443b81be 0xff609985850c26) (w 0x23fa228c53511b9 0x14cc462449b8a76 0x140e299883c89d3 0xff4285c53311c1)) (q (w 0x164e2c985d48aa3 0x15422d8c53310c9 0x1d5414d45518a2a 0x1dd40b983788537) (w 0x1bc437989110d92 0x175610e817109c2 0x207a2eec51d11b9 0x54c0a388cf13ae))))) (q (q (q (w 0xffc576878c8cff 0x1b864cf89731222 0x1f7c39c86af0981 0x207c4a8814b13d2) (w 0xf9433f87ff141a 0x15041fe467f8176 0x1b8435381228e1b 0x23fc55080bb07ca)) (q (w 0x19fc48388dd0e1a 0xc447488ad10a2 0xc4c21b81208247 0x6143ca86391382) (w 0x1c6c2a08159006a 0x54c33388ce806b 0x1d2c01a88ff0e96 0x128c4a84035880e))) (q (q (w 0x1b8644e81858922 0x264447488ad006a 0xd6018812310de 0x86c3ca8193119d) (w 0x1d2c11f871b087e 0x15d40ee85f5014e 0x64e4bc89610712 0x36c38bc3e514ad)) (w 0x1c3422b80db0326 0x214401a890712c2 0x21bc4c888e9115a 0x1ac0310246)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,51509734987504993403814789031726825476),(1,1805979735667294212),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(17,1333122666856620037),(18,77078356160951919157158050),(20,609136625549358436973267959942),(21,8560262142083443769477),(22,67),(23,828761848245624980),(24,16980582487),(25,154484739457055),(26,9334899244004522254408),(29,8121024599),(31,109955994861584),(32,9408924972110560551113),(33,13208337187768711176199),(34,70126220906306276918108296),(35,103374078517964625997496327),(36,1135017064844238920),(38,1121523315976626377),(39,999917878961578119),(40,72846304000439192561197192),(41,1035941177416278159),(44,139102986371253),(52,421971238626495623837598853285389954760708),(55,196819494412367),(56,38365811920806453636391324482660539411576364630033),(58,25300205576),(60,8892371099301170454694),(61,389300641935232441916208542080267184160785),(62,9408924972659309617328),(64,1098979476296196124),(65,77078356151944722653872290),(66,76473782548131927001776290),(68,9076798003793396162710),(69,609136020754362200886062203080),(70,66527432982536),(71,1135043453593067613),(72,84931097580054907558871062),(74,186923150925843),(75,124824616366432827151122451),(77,9076798002144061571207),(80,32038969451239472898433028),(81,1121530462063894712),(84,1333122671218819080),(87,1842008535035191302),(88,9335174031759163982005),(96,1139534415481462938),(98,12080873621),(99,1071984270166769830),(101,18790735891),(103,139104060448925),(104,218271849136159),(108,14462814841979846115358),(110,170430141087763),(113,1130525566757953671),(117,180871139328008),(122,31435281412784490321313800),(123,16107118697),(124,8892375605649039999142),(125,9408961006405741690977),(126,9408924972109419585712),(127,2941239),(128,7221164283057729943153543209590852),(130,1270082716897075218),(131,76473560916982665657426068),(132,1121530463204991192),(133,9408961008055680172233),(136,9076798003793396162695),(138,1013412181344215186),(142,102265185853589),(144,8744801644813093511366),(146,477429393686700070),(147,7221300466436869591622176962019348),(148,1860038328989302806),(152,69823657410009289765077124),(153,1148550411634221218),(156,1121523315305422983),(157,69821538754568),(159,1139546508028739765),(160,1080973870255317064),(161,9408911461862038323398),(164,103669226418648076113223748),(168,188022797295683),(171,66527433056264),(172,139104395829405),(173,139646433157173),(174,1148554810352263394),(175,1148557009912430780),(185,1603338648727339013),(187,732948758679150146554211401732),(188,11544076420),(189,12080947332),(194,1116962534630088791),(197,42041825443648048303734247538453610658),(198,15436406918),(199,1139543212782035076),(202,65894390187793823386845316),(204,9408924972109419585698),(207,77078097884006442517938335),(212,9408924972109151125670),(213,1148557009912266936),(214,1148554810352263352),(215,1135033556780458077),(216,37480611392548597035008028),(217,9187550532977523703905),(220,186925366075460),(223,227056533954661),(225,1387164214594281522),(226,102266259734690),(227,1080983771162443888),(229,8783169812913723455503165806780454),(234,9298059801251318833160),(235,12147499094),(236,9002839869819446468756),(237,102266662445202),(242,9408979020801566482594),(243,9187586568371612426441),(244,10536878110),(245,1531292599561445449),(246,108210298305266000442286118),(249,125732343802867218601263118),(250,170432825442335),(251,8892402629995650343087),(252,2924887),(253,77078245480486929828659406),(254,9076843046387410583686),(258,1783483730447704081),(259,6896266878035060950692129249738756),(262,463926291520061448),(263,4169428086950012788744),(264,132503634845858),(265,218257487486980),(268,13208337187768711503919),(271,169328817692725),(274,17614218290707897049534109230584676396),(276,1144046262788341966),(281,15643401961846073491485),(283,846777897163456660),(288,1884387),(289,8560262142083645120710),(290,1135006070264832052),(291,70125372302027993497272452),(296,1121514518205628597),(300,170428396429350),(302,1860040527677186086),(303,1878030185027371028),(304,12064648055249806393410),(305,76473782561661418252648610),(307,1013429776953188487),(308,227055460081726),(309,1148538315999994054),(317,1148555360443285615),(319,66527432982548),(320,12101532540045925842961),(321,103915527094429),(323,1139514621721690274),(324,1139514621251829917),(325,7895918082872119377940),(328,1148555360443572383),(331,1148557009375109293),(333,1855597951952076892),(334,107599010140684363347304501),(342,10536910878),(343,9076798001593969721415),(345,13208364209916567396422),(348,572007736049655828),(349,8228216240753963761694),(350,9076798001593969074199),(352,139104060465309),(354,544992734080368693),(355,32644834507279760959520804),(360,80273342496835),(364,13208413748962578186278),(365,887298196832829572),(366,896305396087570564),(367,950348591616016516),(368,124804368744580),(370,32039854985041848588976134),(374,170430141186055),(377,247610980104290664207699984388),(378,13423386756),(379,13691822212),(387,77078245493997728710770894),(389,12027664488512367419398),(390,12027736546106405347334),(391,12027736550504854511622),(396,1139548161054572729),(399,8265145769249180598430),(400,9187491976835109216406),(401,1035941177416278150),(402,1035945575462789254),(405,72846304040972138493558980),(407,6711132188),(408,1032498819066746064676133240905),(413,1265540635704983572),(415,11678310551),(418,75262421483539303261339700),(419,1148555360644874430),(420,1121530463204942039),(423,12396716470724299653136),(424,841831266974935051541877407748),(425,227056332455986),(426,8276064949556856490546619770060866),(427,8781695141208057897161),(428,15053020595190753755202),(430,923326993851793540),(432,1477237857751474244),(433,932334193106534532),(435,262463237744553761985037221892),(436,986377388634980484),(437,123159866572887),(438,119860593524899),(441,1819512526996881452),(444,886454532439467931273647128580),(447,8560262140434176327816),(456,13134550210374361653293),(461,76171551115762207072157726),(462,235846720716808),(466,9408961008054606307512),(470,170975534678024),(472,16106987593),(473,140204713017525),(474,34087410778120),(476,19931512840),(480,77078356133924276226678990),(481,1139531664151838868),(486,257522661627167870579594543126),(490,463924093772177439),(495,153937466523655),(503,468400752075915272),(507,13134568226422474448964),(508,1148557009576632508),(510,9408979020804318355618),(513,107606942200102012205023309),(516,572013784303312944),(517,212949263467218831024366600196),(520,983027757818548728225922727940),(521,140204444549301),(522,2515281263158786803703399991230492),(523,2793753),(524,1032519071120181582841078652996),(525,1121499673456427156),(527,14020088505352483135548),(529,999917878962077846),(532,1013428127551529110),(541,69824827244575),(543,1148557008301367453),(545,186923352809492),(547,8523368657784919367830),(548,50581695881245),(552,136347495768137),(553,9408852908468806017232),(554,13134550210374361751588),(556,1139548161053663293),(557,197366498246678),(558,1333122667527831569),(561,1612358493171146853),(564,123707138146334),(569,1135017065783959624),(581,1098981675520925859),(582,65289669023569476798447748),(586,1121531563521802421),(587,9408965512754818957487),(589,1117024657037140041),(591,169876023050248),(594,1135026966690889852),(595,3837283095438514446344),(598,72846340893919642593140872),(605,1148554810553598168),(608,18790645777),(610,9408956492908697215096),(612,6287861445940965769256792995545094),(613,12581165904211053289492),(615,8560262142083443261511),(616,15053002578593220976646),(619,1135006070667681844),(621,14610384314611744227394),(625,544994935452770340),(626,117658348077079),(627,12544240888116188323860),(628,123153423343712),(631,906280312266837836901995102254),(635,544992732872228886),(638,1612349146718330950),(639,1616847796462731332),(641,10939736169),(642,1751936540138848260),(643,8265123243004034801777),(644,2150187984958800258232302042628102),(645,139646433435753),(646,196819964190821),(648,1878069771070382157),(678,1387137825308385300),(680,76473450461689406125187177),(683,12027628456416746201094),(684,631425892895669319290288210022),(685,140200551743650),(686,103915996954786),(693,13429788193594314162220),(698,131957301805228),(699,138546787033125),(703,1396172512689307655),(704,13208337187768711651407),(705,13503584177088541343790),(713,1148557008704094383),(714,1080995317645164718),(715,136905640345637),(718,11363649242107861958661),(719,1008925626965860449),(721,77078356160951918754439330),(724,631425893670531660571934654626),(728,98964167532596),(732,1531292599292977172),(734,1860055372158091323),(738,9298244511517264969932),(745,15436030057),(746,1400676665629909045),(750,136347495768167),(752,981902380337037398),(767,139100905914530),(774,9408947495606255190178),(775,77078097771412606093090966),(776,136904768684216),(777,1148557009375518910),(779,31435465880229075908853768),(780,981897982156111924),(781,9408924972110828986569),(782,31435797966662247714988040),(788,74357940935341591244529842),(790,107599010100150317097918532),(798,139104060407996),(799,169328817643540),(800,1540284404713701407),(802,186923755470853),(803,1337638915230441525),(804,1076486768202145926),(805,9298172442926567202940),(806,1035947774888738918),(811,140203706269886),(812,138546787196997),(813,136350113136656),(826,140200484135007),(827,170427859386390),(828,1769950938648330244),(829,1787965337157812228),(830,1076488417469587590),(831,1116962534630023221),(832,1823994134176776196),(833,1842008532686258180),(834,13134568226422340083780),(835,2810165),(836,131952066560028),(837,109407245869092),(838,153935184723973),(839,3547445),(840,227052506890262),(841,631424986976117399559463297158),(844,9076843046387410083975),(845,130881457452319483045068838),(846,51683221233684),(847,1531279404817784861),(848,1396149423549333526),(849,6442696732),(852,3449113),(854,3514649),(855,3547417),(857,3318043),(858,33249297426095924404682790),(859,3514653),(860,9261373532570816012438),(861,9408852906269715611798),(862,3514655),(863,3547423),(864,31435871780660140451610662),(865,1319590975911280644),(868,3481897),(869,2531609),(870,3547433),(871,13134568226422474448932),(872,14942340130748496445506),(873,1783483730447679532),(874,1148557009912316094),(875,1819512527466643500),(876,1842030525603495980),(877,1878068121400131634),(878,170437120507942),(879,12101573076290862874641),(880,1116962534630023188),(882,2433305),(883,3121461),(886,115154169283443240294711316),(887,123157382692885),(891,3547447),(892,9408961008054606422200),(893,131953475846165),(894,3350845),(895,140202632265839),(896,9408965512753544028359),(897,981897982155915292),(898,80273342496875),(899,14429888609),(900,8892393620598513279152),(901,13135149190774271000612),(903,3252551),(905,4464580473187864035348),(907,50583373529108),(908,3481929),(909,139102919237789),(911,1945622115810689074),(912,1927607717301207090),(913,14610298737421724516418),(914,80273342496868),(915,900800198816596040),(916,1134987379439861884),(917,8523395679932775022793),(919,139101979844796),(921,109961632350229),(923,1531279404817784852),(925,224854557237254),(929,15385052988466640076877),(931,1143994578694602878),(932,1080944183911415920),(933,136349911810069),(934,12618036865013211799574),(935,9408924972660920287408),(936,963850593599782998),(937,13245226163519336554518),(940,188022327492678),(942,3088695),(943,1035908187637710950),(944,1540278906820018195),(945,1008886589873487968),(947,15385071003414905454660),(948,1085498367650930864),(949,3481957),(952,188022327394323),(954,3481959),(955,139648446742549),(957,257522057164172478927826354196),(958,810728206269186100),(962,657604719426961424),(964,53331213451293),(965,154487692648470),(967,123155772080149),(968,13134568226422339960885),(969,13422764137),(970,1117012568181407864),(972,9335178535360402260172),(973,51682885156884),(976,108210298332288151586324518),(977,153937466523656),(981,1144046255204147305),(982,139654890127481),(983,900806795013726238),(984,86871887822869),(986,9408852908469007302810),(987,1080990362527146085),(989,139653010104420),(995,119860593524836),(996,8892344075504718643407),(998,9408839397120100843670),(999,11400574283493642354724),(1010,188022998622239),(1014,11400641839687277518884),(1021,8892393607403165581487),(1026,1135039060915511368),(1029,93997893635188840680570900),(1030,711649014467035166),(1037,77078356174464370662146220),(1042,628938223318164779278787076118),(1044,32039854985043497655115782),(1046,138554572218465),(1047,423386195205193736),(1049,9408852905719624155286),(1051,15385071003414905135124),(1053,227054990278726),(1055,8523409192380991725769),(1057,1396185709312000031),(1058,1540281106178916383),(1060,1098981675722277045),(1061,563003285238366228),(1063,1148555360644874399),(1065,631424987086559104494945886260),(1067,1139547610493419735),(1070,32039596730626465721270276),(1077,1148557009912398008),(1083,170430141186086),(1085,53330877587478),(1087,3837283095438514356232),(1088,1139514621653581852),(1089,33853833920188962826453008),(1090,38085074311364760010285086),(1091,50582098444296),(1092,3837283095438514372616),(1093,1148557008704356559),(1094,1148557009912447198),(1095,9335174032859279843512),(1098,1116972980930379896),(1108,1261048029314711559),(1117,17614096576439607659686152916426702852),(1125,562995035344388116),(1132,37781957457763967269240849),(1144,8892393620597171101872),(1146,22884286472),(1148,572004983512416276),(1150,187470289715236),(1157,153935184896022),(1158,188022797295638),(1159,9335169517714511872120),(1160,3416421),(1161,1265563178176659478),(1162,436896997308620808),(1164,20670021685),(1165,9408812373322977894598),(1166,3383639),(1167,1008926177124515936),(1168,1481735960290443286),(1169,108210298305266001851498518),(1170,20670357557),(1171,3383607),(1172,1121530463808970968),(1173,34088417411092),(1174,4161183766),(1175,463918595878305799),(1176,18791194644),(1177,140203706269907),(1178,262472608211071987804453117958),(1179,124833028351989302738337814),(1180,130881457479341632779501590),(1181,170428463489046),(1182,544996035031523350),(1183,186923151450132),(1184,1148553159809392795),(1185,1387164214124494868),(1186,1387141674136125469),(1187,267426484283635815526437519368),(1188,1139546511787262172),(1189,138546787385374),(1190,1148557009576755388),(1191,4503229787095005882048728666259588),(1192,136347495694366),(1193,170432825565215),(1194,75264635254997319425065032),(1195,37480611392548597034950684),(1196,1603340298196131876),(1197,170430141284405),(1198,170427658059807),(1200,140204712886453),(1201,1540300897388216351),(1202,423386198426812436),(1203,3984965150914136940548),(1204,1121530463137759433),(1205,73752740110680898591785032),(1206,4685941425715099901972),(1207,3468379744108309430294),(1208,2548021),(1209,3416405),(1210,1139547611432943800),(1211,4464580490780049965076),(1212,1148557009576886460),(1213,74357719596934552016502918),(1214,1121528812863561912),(1216,1148557009711120574),(1217,169328347742228),(1218,136905774579798),(1219,136905640345652),(1220,139104060145843),(1222,1121530462735098040),(1223,73752444890753310780997704),(1225,7933005284632488460420),(1226,1121530463137759416),(1227,139104999932085),(1228,9076901584935490994326),(1229,3088693),(1230,1148557009576755357),(1231,3416373),(1233,1265544484197122068),(1234,2793781),(1235,3025572302003441532948),(1236,186923486838813),(1237,31435797993681095894532116),(1238,3514709),(1239,3837377675978827276308),(1240,1148557009710866622),(1241,3383655),(1242,1139534415346991285),(1243,544992736429195317),(1244,9335065933273479381197),(1245,170431215026207),(1246,1148557009710989502),(1247,1148554810553467064),(1249,8892402627796627202245),(1250,279252316371206164),(1251,85838345315539249942134796),(1252,169328817643556),(1253,2531625),(1255,1387154318989631508),(1256,544992736429195295),(1257,1148557009711120606),(1258,153935184838664),(1260,131954818097257),(1261,12581147876616525348872),(1262,1148555360645005502),(1263,170428463489062),(1264,3514711),(1265,2810167),(1267,76473634987712128990462130),(1268,1531277205123276829),(1269,1261106861374341142),(1270,136905708339381),(1271,1333122671218917384),(1272,6308945973),(1273,18790662161),(1274,1080981566836711510),(1275,2924841),(1277,1085498367650955437),(1278,1080981566702493782),(1279,169328347856932),(1280,1080962875004821556),(1283,13134568226422339821604),(1285,1148555905367113890),(1286,69824827088916),(1287,1535760461839351828),(1288,3514697),(1289,8301845566872655421492),(1291,1531279404817858633),(1292,12080873493),(1294,27808245658989524815085576),(1295,117653515968549),(1297,186923151155220),(1299,1333122667527847953),(1300,9187528014429161201878),(1301,1477236208014245956),(1302,109963242938420),(1303,1148555360108077278),(1306,20669964324),(1307,13422338053),(1311,8892344075504718635209),(1314,8523259935),(1317,3210102802481169088534),(1320,1531292598285869076),(1323,50583037984788),(1324,1121530463204991160),(1325,154487558389780),(1327,2293767),(1330,10470203527),(1333,1121530463808970936),(1334,369332554316283912),(1335,369332554786062344),(1336,1121520016703291573),(1337,74357239914028594649227462),(1338,9076811514592278274246),(1339,9076811512392852226198),(1340,13422952457),(1341,103915996954748),(1342,414376247171383304),(1345,9261373529272213880982),(1347,1878068121400131637),(1352,1612345848116297798),(1357,126457259958377),(1358,136347495505989),(1359,1116978477884440669),(1360,16643924073),(1361,423388948346355732),(1363,1148553160883462334),(1364,9408911461310067622054),(1365,1022420481855627428),(1367,8781690634858913120422),(1368,9408911461862038323366),(1369,9408852906269715513494),(1373,1139531664621674661),(1378,12544155305428878786569),(1380,1531292598286065693),(1381,1121528813467541688),(1382,1148550410023714975),(1384,138551887888453),(1388,1873554622812291080),(1394,186926976614468),(1396,1148557007630352543),(1397,1148557008100319422),(1399,77078171589914098054824056),(1403,50581695881236),(1405,1139544860908814523),(1407,140204712845471),(1408,18790735880),(1410,9408812373322977894601),(1417,18791079958),(1418,170428463464479),(1421,9408965508355497582782),(1423,9408979022452847386812),(1425,1148550411634589886),(1430,307042983687519092713074475052),(1432,1477237857751474246),(1434,13429788193594314162225),(1435,99135754568059523376398344),(1445,2293765),(1449,468400751941681160),(1450,3088713)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755178 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd4147867f10dd 0x156c2c941238062 0x241a0c9c5ff0526 0x214401a81930246) (w 0x49201ac03111d2 0x23cc43781238306 0x1d2a092c0311126 0x210c40f86e1028e)) (q (w 0xc448687450dee 0x1d2a2c9c18301b6 0x6142c9467f82a6 0x16c1a141858062) (w 0x5a417c83c90346 0x8fc27d87df05c6 0x17043ba89f307f6 0x1a9436287310436))) (q (q (w 0x2434094896f0e82 0x1e5421b80db0306 0x29c3a5871b087e 0x115c2ee83e5080e) (w 0x25842f589790712 0xe264b084570d3a 0x233c2498147103d 0x1cc21e4c74b0cfe)) (q (w 0x10de1ff87391272 0x93c37a86ad1261 0x10dc2bc8657053e 0xf941c484870792) (w 0x36c4b084570bba 0x4940c289070306 0xc445680350062 0x224c4798122824b)))) (q (q (q (w 0x494147886f006a 0xb4c4b240358062 0x54c3fa412385aa 0x19944628533024b) (w 0x236a0c2c03b0a66 0x6141c4c5d30aa2 0x140c29c8533016a 0x37410341858076)) (q (w 0x1740cb86f712e6 0x20bc3a2873d00c2 0xec29983e5121a 0x48e0c280db0246) (w 0x128c0c2c14d1029 0x14cc0918491118a 0x14e429983890076 0x9b2091c03b0a06))) (q (q (w 0x443934207889e 0x21a21c4c0150016 0x48c01a43c9950e 0x236c28f88d4806b) (w 0x10de29a89ae8247 0x40221fc53d0075 0x25cc4888a1708ae 0x1a9c078410185d2)) (q (w 0xba453680a70202 0x237406d806b07ca 0xf9421b88dc8203 0x40221bc86f0176) (w 0xc421b828f08a2 0xc601a843f006a 0x71201ac31301f1 0x150445640f98ade))))) (q (q (q (q (w 0x147436741018a7e 0x10de23f894c8627 0x260221fc51d12d9 0x17c40f3444f8b2a) (w 0x1b1c39e804683cf 0x11464f1840c808f 0x113a1c1c3830f31 0xe0c31b444f9362)) (q (w 0x40e22281028707 0xfe2116c16b0459 0x10b441f44458bce 0x154625c87cc8a07) (w 0xd22c9c5f3111d 0xb5c42e40358a82 0x17761f5884485af 0x27ba179c2d305e5))) (q (q (w 0x145c14e467f8a4e 0x145e2f3881a853b 0x142234ec53b0dbd 0xb4c20a450985aa) (w 0x61e0c381ec85a7 0x259a0f6c51d0d69 0x5c41bc44158a3a 0x1ad605a8a0c86f3)) (q (w 0x1e8a2eac51d0ba9 0xba420046c780d6 0x14ec29488e68d9f 0x18f431180f88a77) (w 0xde207cc2890c76 0x26cc364876b02e6 0xa2637186e9043a 0x1b864d986c906f1)))) (q (q (q (w 0x2a267c05b099d 0x13ea386c3cf078a 0x1a44352473f81fe 0x1b042e08a4a8d23) (w 0x116c23146c181b6 0x2d43f3445b8306 0x37c22888428ee7 0x2fc3fb44518946)) (q (w 0x1e5e2f384ba8f1b 0x7123d1c0b50fed 0x1ea62f5828715f6 0x1f3641e85191081) (w 0x2ac23edc0151019 0x58c0b388590b0a 0x48e3db81229037 0x1ede2ec85cb0c75))) (q (q (w 0x20be426852b1079 0x49a41fc53510c9 0x49e0b8899f1222 0x2d4a422c91301d9) (w 0x64c4a6485d82e2 0x224603287c4911f 0x226613882750dad 0x22ea44dc2170b69)) (q (w 0xcd619b833505ce 0x228a000c16b0001 0xec61d888ab0a5e 0x6016821d0001) (w 0x277a1f5c3eb0819 0x70a153c2a702fe 0x267c4a1489d843a 0x21b433388729177)))))) (q (q (q (q (q (w 0x7b42cd82c691cb 0x241a163c4e102e2 0x240a2cdc8ff0cce 0x166e2cd86650cde) (w 0xde247dc1830251 0x1b243ba8943017a 0x87437886f3133e 0x20e0c98082817b)) (q (w 0x18fa1d0c3a10b65 0x13da489c0ed0d96 0x13de10e85270306 0x13da47dc0df11f5) (w 0x36c4f944f781b6 0x1f7c03388ac922f 0xa4c2ad80249273 0x156c2b7815e92bf))) (q (q (w 0x250a0afc5ef12be 0x1dbc366868f0046 0x14740b884150626 0x70a011c183043a) (w 0x70e10e802308b2 0x60c01185a1058d 0x9342df873e858f 0x57442044159496)) (q (w 0x170c20a445982ce 0x3fc28645a18d82 0xa7c2bc824f0e7f 0x25960c186d5111a) (w 0x1fea058c2530161 0xa1614285ff0422 0x2b323fdc4ab145d 0x2cc31f4967856e)))) (q (q (q (w 0x168606d85a092db 0xbfc2d0497f8306 0x198c42c498b8306 0xf1426e4991909a) (w 0x25344af87989343 0x1b1a4d7c61f0bde 0x148c452433b8676 0x1a9229dc53b1156)) (q (w 0xaa422d49c18252 0x12d625a888a88b7 0x262a445c5bb0c9d 0x60c0e5498b8a52) (w 0x14bc16341cb8d9a 0x19d614f8674858f 0x25660b889590395 0x209a440c28f1101))) (q (q (w 0x184346448b8916 0x273606d890a8d1b 0x13ea4ebc0b304fd 0x82c22e47538ea6) (w 0xa1c55d87a888bb 0x20f4298883093c7 0x57e0af85a893cb 0x16a6258842d0841)) (q (w 0xba43bd85c31355 0x12ea4d5c1710a6a 0x1d42fe49ef885e 0x27e62e6842080eb) (w 0xffa097c12f01d9 0x2ec07649cf939e 0xd9e0bf83669407 0x9321bec37d00e5))))) (q (q (q (q (w 0x2ac05b83670426 0x1b9c3174a05843a 0x9e405f8471045e 0x285c29a862c845f) (w 0x283c564462d85d2 0x14bc27946e7817e 0x99408f810c89e7 0xda08fc137013a)) (q (w 0x6dc0f081dd023a 0x15d419c833d05ba 0x18f42e384210136 0x27409b811f0c76) (w 0xdc0e0810c806f 0x34c13f411d813a 0x204445a852b0383 0x265c0a98a19117a))) (q (q (w 0xc40a684750c42 0x10942e3838283c3 0x54c26e83d9023a 0xd7c0f083f10182) (w 0x13741ec814d0c42 0x34191411d88ea 0x99408f810d0846 0x47e04d8322821b)) (q (w 0x43431d85c70115 0x26c04e80e48117 0x30404585f90112 0x534310836507e2) (w 0x21fa045c47502a6 0x227c033853105d2 0x286404587d3116a 0x18841ee899702a6)))) (q (q (q (w 0xc423a84dd075e 0x5541f0410d823a 0xd7c1b2811d021a 0x1842086c47509ba) (w 0x18dc31d85ad0592 0x15d431084750bce 0x179c31d863703be 0x18841af808b117e)) (q (w 0x434018847509ba 0xf642f383828117 0x254c4b88918823b 0x18ec137899710de) (w 0xf0421289070b8e 0xfc40608503006e 0x474428881f117e 0xd7c1b2808b07b2))) (q (q (w 0x53423a84dd0c42 0x18f201bc10d0062 0x3062b7808b8526 0x22fa086c03110c1) (w 0xb2431e411d8062 0x78625789a083bf 0xfda132c2e9128d 0x19c03a433985d2)) (q (w 0xe9c2d9433d8a6e 0xf863e789428707 0x18f4200855f0d09 0x1d21fbc9731222) (w 0x654195453794f2 0x2c0e3864d05b6 0x16b62168011002a 0x22d2326c0311069))))))) (q (q (q (q (q (q (w 0xc42f047cf8a66 0x26863ae89de90ff 0x274a2efc5df0841 0x441914a098bee) (w 0x171c4a44a0d873e 0x283e25480369293 0x16a24fcc5c713f1 0x12cc07245a98bee)) (q (w 0x17e42238421142b 0xaa44dd4447885a 0x392259c4b3101a 0x12cc2118a1b829a) (w 0x12ce223875f085a 0x147c1a083d9038d 0x249c3ce85fd0a2a 0x1d7c2168a0f0966))) (q (q (w 0x28542134341888e 0x1e542f984210967 0xb6c3a383630682 0xd062168a0f032a) (w 0x12bc246c04f0919 0xd04510c2670022 0xd062168a0f032a 0x3c1b68a1b0851)) (q (w 0x241c16288729437 0xd0451082de944b 0x10b45078a1b032a 0x54c50c827e8683) (w 0x254c09386f09437 0x207c43788dd1443 0x289450c8a1b1463 0x9bc164828f0b26)))) (q (q (q (w 0xd0c28a82e30e5e 0x11ec064804b06fe 0x10b40a9814d079e 0x176c18c437f862e) (w 0x179c2f9898d084e 0x10b40a6847b1462 0xc6618b81531432 0xc6250dc5d11505)) (q (w 0x10b418b8a1b132e 0x266431b431988f6 0x1d24ccca1b1292 0x265c0a983191432) (w 0x16c09085151436 0x11ec4cc83870686 0xc6618b83cf085a 0x82c41b817115b1))) (q (q (w 0x21cc3f188e11432 0x145402d83191206 0xe1c2b681210686 0x286c4cb89990abe) (w 0xf3c23d831706fe 0xc66216815302aa 0x27fc48c81cf00f5 0x1bc437a899f0d7a)) (q (w 0xf0c3be821d12a6 0x5c0b080d30552 0x1c143a3880d0f0a 0x121c061831906ba) (w 0x13740a6815502a6 0xd041b7847b079e 0x2c18cc42d005a 0x140724341802a))))) (q (q (q (q (w 0xc9620e832486ff 0x50e2c8831b0285 0x3b220ec27912d9 0x16824ccc0f1003a) (w 0x26f22d0c1890612 0xd42512c5f70962 0x191407680f30072 0x8b613b822c8c8b)) (q (w 0x178e2eb85e30841 0x28c616e82df0841 0xd82519c4710e2d 0x28e6516885f107e) (w 0x26ae4d585bf0d9d 0x28ee0b181670a1d 0x28f641a85f9062a 0x290625f84b90c31))) (q (q (w 0x164c32640418082 0xc4c0e681a08c9b 0x24443d386cd02da 0x24c20543138f3e) (w 0x19fc1278249007a 0x1bdc0c181870432 0x58c557403d8d9a 0x3c014409382ce)) (q (w 0x2822014c16702c6 0xbf419641638962 0x13d43e641878b02 0xcb629385fc8493) (w 0x122a205c5610045 0x122e413828f0bd6 0x21522c0c65f10b1 0xc442a4a438cda)))) (q (q (q (w 0x21ec00b4a478cda 0x203414a82e901a6 0x216442a8aff0a2e 0x6d42cc86670cda) (w 0x19bc4288a470ea2 0x3c00480130e4a 0x145e05d89aa836b 0x209a43dc66f1129)) (q (w 0x29c05d8773020e 0xc2a083c16102ca 0x986423882b04c2 0x2ec08385eb104d) (w 0x4c004887a820f 0x281c2ce430b801e 0x21ee0ba899f1222 0x2dc43d86a70d19))) (q (q (w 0x94c245487b907a 0x21ec503c8270917 0x21ee185866d10aa 0xc2c245c22b0915) (w 0x291c2b08854948f 0x3c00480130e4a 0x28f4420487b90f6 0x68c077818301b6)) (q (w 0x1ba437586c90d5a 0x5d405b821d0b3a 0x272c0d14a4780c2 0x1d7c10e81830b3a) (w 0x5d40308a470a86 0x21ec3be80b70e4a 0x20c400780090026 0x1ba22cec30b036a)))))) (q (q (q (q (q (w 0x1b8610e86e30dc2 0x21ee2a180311479 0x20f40b886e11469 0x122c3be887b0ebe) (w 0x290c00780090026 0x167418581b51062 0x6d42978724836b 0x6d600780090026)) (q (w 0x7f2185c6870eb1 0x59c2f88a3d0d16 0xb1c3af448b801e 0x1df40b8848b0b3b) (w 0x4c007800904a6 0x122c2a1859c8917 0x3c00482530efa 0x102c42a448b8026))) (q (q (w 0x18442a1875f0c9a 0x6d441c84330916 0x1a2e00780090026 0x209c2f483a50b01) (w 0x122c32688550d16 0x992245c1b51072 0x1844217883505fe 0x13d4270854900d6)) (q (w 0x2400987250e4e 0x10bc3084265801e 0x20a2014c5f10052 0x25cc28880ef03d6) (w 0x20ac38e87150d5e 0x8f441341eb908e 0x1dac0778791014e 0x285c3b387350d4e)))) (q (q (q (w 0x1ac174816102ca 0x1df426586ce8b03 0x11c41ac80810e76 0xd841db858108be) (w 0x3d417d830103d6 0x20d403583e501b6 0x211c415842f0c02 0x193442a85610a5a)) (q (w 0x1c9c0da883905d2 0x4c00780090916 0x8cc0a987e68103 0x1df40b887910ed6) (w 0xa4040860b0bd2 0x99442085f105d2 0x122c393852d0b32 0x20e432688550ac2))) (q (q (w 0x240098725036a 0x269451a4029801e 0x1df4040c1710a2e 0x122c393802904a6) (w 0x3c00480130e4a 0x29ec061823e8053 0x18ac0dd816102ca 0x6ee00980090bd6)) (q (w 0x3c01486691129 0x21540f5c0090026 0xea0ddc1bb0467 0x240148895105e) (w 0x9962cc800f0026 0x26421dbc315088d 0x21542f58299086e 0x6d441c859903d6))))) (q (q (q (q (w 0x2401488950376 0x22520ddc00f0026 0x4c00480290a72 0x1d7458a41eb801e) (w 0xa7c406821d0bfa 0x7ac1198a2515fe 0x6ec3be82650ea2 0x6d441c8029112a)) (q (w 0x26440098009001e 0x2401488950b32 0x1082014c00f0026 0x22520dac5f3085e) (w 0x2e434041bb8cc6 0x1ac4ea41eb815a 0x6d421784b28467 0x17cc01482df05ba))) (q (q (w 0xd741b483630a0e 0x1e120ddc1bb0052 0x106438a814f0dbe 0x14544d78483052a) (w 0x1c9c17485f70c12 0xda40dd87470146 0x1ca2051c02906ba 0x133405182658cda)) (q (w 0xd741b483630f8e 0x181421340a38052 0x130c2ca80e503fa 0x6f4158865513ba) (w 0x28c2fb825303b6 0xb7417085990bca 0x17dc014836305be 0x992051c1bb0e8e)))) (q (q (q (w 0x6ec3a380a30c3e 0x28c2f382648147 0x6f625881b48147 0xb740de80a3123d) (w 0xd741b4836305be 0x28e0dd87470052 0xd8c258866f123d 0x1d1c014835d06d2)) (q (w 0x76e05188950376 0x19a43948aff01c9 0x28c44a81db0856 0xb740dd87470bee) (w 0x2362051c02905be 0x55400b8785016a 0xe94393801782a6 0x6ee1f280db0b92))) (q (q (w 0x76e1f280db002d 0xe24132c54303f9 0x16640dd830703b6 0x19b448f82dd05c2) (w 0x1d1c33487950bde 0x178401887290cbe 0xda41ae83630146 0x20439241bb8052)) (q (w 0x6ec129877d03b7 0xc439486690f2a 0xda41b180a30bc2 0x1c9214cc02906ba) (w 0xa641c481e70b3a 0x1df416183470b92 0x19b448f81bb04a6 0x197c3a386690f2a)))))))) (q (q (q (q (q (q (q (w 0x28c2f080310e52 0xa41b4835d06c6 0x8c132875e8377 0xa6617082530efa) (w 0x1d7c14e81f91219 0x18442f485430efa 0x1c942b08299074a 0x1e542f782dd0866)) (q (w 0x203406a84870cd2 0x197c3a381bb096e 0xc4394866d123e 0xd741b180a30bc2) (w 0x5a0fcc02906d2 0x12dc40680d507ca 0x247c32f87470376 0x1c9c01887290cda))) (q (q (w 0xd8c05185e103f2 0x5e014836906ba 0x1b3a051c5f104c9 0x6ee1f286c7082e) (w 0x26a0fcc17f0449 0x12a404d4225895e 0xa66018890484cb 0x19e216fc0d313e5)) (q (w 0x2c00b44198156 0x99c00a8427838e 0xc2c48c4267879e 0x9e4373430b87ca) (w 0x69e1dc81a6886f 0xcea1dcc1830ced 0xbfc20a433b843a 0xeac21144158306)))) (q (q (q (w 0x1ac05443ab874e 0x17e418d8a728153 0x120e0358074888f 0x8d2245c4e10ef5) (w 0x1422259c0b304f2 0x5c424544b7872e 0x141e25480888917 0x215a195c3150655)) (q (w 0x237228bc4310a8a 0x15c447845818bce 0x654188800a8b2b 0x167623c8618832b) (w 0x2bdc4338a190b22 0x223422b80d312ca 0x2bfc404829f10ca 0x290430f82b504c6))) (q (q (w 0x156c149810d088a 0xa4e4c38871104e 0x34c07681bf0d49 0x64c14a88671432) (w 0x26042bc8865104e 0x111457488090bde 0x43414986d51482 0x116c43341bf90e2)) (q (w 0x181c2a180d310ca 0x17cc0df8873130e 0x21c428b886d0862 0xa560df88e48527) (w 0x217c438810d0a2e 0x218c149846888b7 0x217c438810d08b6 0xa4e34f8864821b))))) (q (q (q (q (w 0x43403588f508ce 0x69222dc7e91432 0x80c0be84eb13ee 0x16d4063855f09be) (w 0x31e29f85af0366 0x162407c84810b39 0x28e207cc8270b0e 0xbe438a80c7075e)) (q (w 0x157c22b89470ece 0x6cc26f82c10f6e 0x3e4432883f145a 0x45c44083270a7e) (w 0x261c438806b08b6 0x2022063c295021a 0x115c26981470932 0x1d6c19c855f0c7a))) (q (q (w 0xa0438a87191222 0x22040a787cb077a 0x116c08b81bf10e6 0x21c406388670a52) (w 0x21940868327145a 0x14a427f84fa818f 0x4ec40440f989c2 0x1ac0df8873029a)) (q (w 0x60c0638863021a 0x20241df84a6837f 0x21b40aa814d0f96 0xc9c4948a2d0a2a) (w 0x261c217810900d6 0x219c0188861021a 0x21c40638863037e 0x4363f48471018f)))) (q (q (q (w 0x6fe0a68b011011 0x6fc35389730525 0x43403581530fd2 0x54c08641bf82a6) (w 0xefc0aa87ca8527 0xb0632f80c6852b 0xb0c30543af90da 0x12c432b86510b92)) (q (w 0x24a42e5815c88b7 0x13fe1df8888894f 0x35453781530fd1 0x17242f782911012) (w 0xf94035886505d2 0xa5450c8a1c8b3b 0x6d417c81530526 0x1ac2ce88610962))) (q (q (w 0xba4253886d0b9a 0x19f40de41b590ca 0x12c421785db01c6 0xa5616186548527) (w 0x12c425d89bf0526 0xa4e21785f308b6 0x6d44fc809b0c91 0x12c442f82930b9a)) (q (w 0x6d621785f308b6 0x2024433873f1375 0x1954148804d053e 0x15e425885c90b96) (w 0x219421785f308b6 0x26ec4044293836a 0x83a253c29f056e 0xbe40aa87cb00ca)))))) (q (q (q (q (q (w 0x129c1a385db037a 0x219c28687790dee 0xa4c08581e710da 0x15e42588865036a) (w 0x6d621785f308b6 0x1514107c1bf10bd 0x17cc30382c110da 0x1ac4434293885e)) (q (w 0xd14516810d1432 0x13342cc854502a6 0x4361498603075e 0x1ab427d84cf01d1) (w 0x34c37986f50eea 0xf640a6880903ea 0x54c0df8a1910be 0xb040c1851d10da))) (q (q (w 0x10bc43284e1021a 0x1144234410d90ce 0x43443083e50306 0xc0c199410d90ce) (w 0x28640328074837f 0xa4e0aa81530f96 0x2a8a160c0650cfd 0x19b406343458922)) (q (w 0x84410384c6868f 0x1954167858b028e 0xbbc41442078ca6 0xfec269839500ee) (w 0x1afc4b98755026a 0x10f43a2873d123a 0x1f430c8aa3121a 0x844404859501b6)))) (q (q (q (w 0xa7c15882b70ab6 0x216c0a787cb040e 0xf94431882710d2 0x54c431407790c2) (w 0x16344368347026b 0x17242f782b50ca6 0x28b42a28076840f 0x2a8c1fd866d0df6)) (q (w 0x17bc063886308ca 0xa0c1f288650b92 0x1cf44b98827040e 0x21842e780db121a) (w 0x4d203bc86f02a6 0x21842e4807710a6 0xd1c437407790de 0x51c1ea8808840f))) (q (q (w 0x15140d6885f10ce 0x81c436428390de 0x21bc2f786090506 0x1de4308077026a) (w 0xa0e2f78aa70365 0xa0a09ac2070269 0x218c2c2853f0586 0x27cc42989c0840f)) (q (w 0xf4430c87cb0c4a 0x36c43783c707b6 0x16342ca8a0a8563 0x84403e85b50c32) (w 0x1f641386270c4a 0x4a40a786a513d5 0x1514158807d10a6 0x219c4c5818310be))))) (q (q (q (q (w 0x21b40a98863040e 0x218403b80db026a 0x1434432407790de 0x194c2bc858510ce) (w 0xed4352829f1366 0x1f2c069806513e6 0x17bc0a3814f1012 0x9ec286407d90de)) (q (w 0x4d649389b3094e 0x4cc29f87691481 0x218c413858501f6 0x10c40854207836a) (w 0xc0c01386808217 0x220c27d86d70502 0x6942e082230392 0x1b2438c824d0152))) (q (q (w 0xa8415289271366 0x14a41da86a50d56 0x42c42f806b1626 0x34c0c1807d0b92) (w 0x219c2cc886910b6 0x218c0a38809040e 0x9e4378077036a 0x1f60da866d10c5)) (q (w 0x31c013886d00ee 0x28b43c4402790de 0xc9c01387e900ef 0x69643781b510c6) (w 0x217c218897d1401 0x31c0da8863034a 0x60434841a590de 0x7262e18a5f01ae)))) (q (q (q (w 0x1f6437807d018d 0x1de085807710bd 0x1f2c17184ad1459 0x3cc26089a900b6) (w 0x219409a86a50e62 0x286403b85c90c06 0x218c0d280270fd2 0x81c43385ef036a)) (q (w 0x1de437807d10da 0x5dc1f481c90d85 0x1aac4b986c914a2 0x3cc17482eb0d4e) (w 0x1ac3c485291432 0x60c03b843110be 0x1f4436820710ce 0x31c42d81b510c6))) (q (q (w 0x1de01387e910de 0x31c50c80db1465 0x218401387e910de 0x82c513402780ee) (w 0x21bc33080c680ef 0x284a03ec02710e6 0x21cc03e886302a6 0x134107410b804e)) (q (w 0x43421789290b96 0x9c439807d10c6 0x9c43983af10de 0x42c430402790de) (w 0x105c49f4027804e 0x16c401d407d8d8e 0x3f4020410b804e 0x218a020c8270266))))))) (q (q (q (q (q (q (w 0x9414988710cd6 0x209c12a84a7059e 0x42c43088730bee 0xcb43d386f70a4e) (w 0x9601388670bf6 0x80c10b82c10f95 0xcb43d386cd004a 0x912012c02710ce)) (q (w 0x28b43c487e902b2 0x9c2588a4110c6 0x21cc012804110be 0x202207ec10b10c2) (w 0x3f432b82b702ae 0x10442f853d00d6 0x9c43980250b0a 0x19ea012c10b10c2))) (q (q (w 0x21b2020c06300be 0xbf4172405f804a 0x24cc48d40fd8606 0x4361d1839f0217) (w 0x21ba021c0430afd 0x4d631580c70b62 0x20220bbc4b10781 0x4d40a68a190382)) (q (w 0x54c31580c710de 0x6943378862834b 0x17c31580c710de 0x218c09a829280bf) (w 0x4d631580c710de 0x31c437866500bd 0x282202fc1350c56 0x183209ac58b097e)))) (q (q (q (w 0x18940fd41a58bee 0x98c0ff89d283f7 0x1b3a0ffc61f0caa 0x25cc17485610d0a) (w 0x2dc20c42079222 0x9161f980e4841f 0x17dc25884211566 0x98e53c80ee84ab)) (q (w 0x257213dc0b30fe1 0x252c0c180bd043a 0xddc17940bd899a 0x1d22140c40107fe) (w 0xa44264293802e 0xb061f889e68563 0xb3e4ec849b1159 0x22a175c0b301e5))) (q (q (w 0x2d54515408b8ae6 0x145417c82e90bfa 0x206c2c28093107a 0x24e014884d0c86) (w 0x24c420852513a1 0x249c3ce832c8127 0x186c42082f39376 0x4c14f80930e4e)) (q (w 0x201c0b3800f0012 0x24e014884d056e 0xa442685411035 0x145440d87cc82cf) (w 0x190c04988350076 0xa62ad8029109a 0x472049c4590561 0x179c49443038bce))))) (q (q (q (q (w 0x74e0e9837c868f 0x29c202bc0570649 0x12ac01b432584a6 0xdf60b089e2806f) (w 0x9920f0c42d03c1 0x10b4195426587e2 0x43625f810c8657 0x42a058c5e70161)) (q (w 0x8741bc410b897e 0x57e2f3815e86f3 0xc4a1cac36d0b59 0x14a405443138a3a) (w 0xe7e28e848a8153 0x10520a8c1510821 0x28ec0c543a38a52 0xebe28e89588317))) (q (q (w 0x28ca0e5c51d0395 0x19c27f43b5816a 0x205c28c88148783 0xf5607b803a878f) (w 0xf262aa85530791 0x9321edc0bb10e1 0x1fea1fdc21d1016 0x174c01d44118c4a)) (q (w 0x105e29988de882b 0x142c20cc1330e9d 0x270c2e2443d8a2a 0xf640b3843c88b3) (w 0x59c32e841682cf 0x10541ea803b0062 0xe2429887c682cf 0x10444fd83cb07a6)))) (q (q (q (w 0x105654d85150b0a 0x10f60b387930075 0x7fe25889f903fd 0x251222dc0311169) (w 0x96c350446984f2 0x8400e877a84b7 0x191c4e481a30dc2 0x5c4270821d0306)) (q (w 0x17dc258809a803b 0x11c439987168137 0xe5c0fc4117822e 0x1d644ad824d081a) (w 0x36c10e8927123a 0x117c0c184b683f3 0x9343ac840d08da 0x249c48e83ff05da))) (q (q (w 0xf9435386a512e6 0x122e05d821d01b6 0x228c4d684db06a1 0x28d418686eb0e1e) (w 0x10340c18191072e 0x249c48e824d0eb2 0xf7c10e83e510ea 0x22bc24580ef00c2)) (q (w 0x2ec06d88a70062 0x64440580dc861b 0x1cc451a89430502 0x3bc030830d0dc6) (w 0x87405d848b07be 0x36c1f28875114e 0x10320c8c031115e 0xc3606d8759096e)))))) (q (q (q (q (q (w 0x45e0a981170fdd 0x278406885dd0e45 0x1bc437a85110d5a 0x203c06a811687bf) (w 0xf3c19140d5915e 0xd6c26e80e30842 0x3b208bc5db0ba2 0x127a253c0bb0d4a)) (q (w 0x1f8446f894300ca 0x55405d821d01a6 0x1ac5688886895b 0xc9406344b7915e) (w 0x250404e81148977 0x2241f887b5026e 0x137408685f3094a 0xa52044c42f0962))) (q (q (w 0x27e40de86f90bb6 0x276258842f0be6 0x11f425b80b51001 0xc1c2d584dd08ae) (w 0xd6c21789ef0a02 0x45625885f30ca2 0x1aec09e84ad1041 0x10bc08a85cd130e)) (q (w 0x12c42f98655013a 0xc1c1618aca822b 0x17cc32a8115062a 0x4561ad809d0962) (w 0x12ea09bc4ad0975 0x23ac23e8801017a 0x192c18a88df09ba 0x27421784b106be)))) (q (q (q (w 0x4f409b8820817b 0x1aec05e867d0cae 0x17242ed80e313de 0x12c4217809d022a) (w 0x2f60a98484813b 0xc941cd84ad0369 0x2f431286430be6 0x1b7a044c09d0112)) (q (w 0x1040df409d81d6 0xfa40c3872305ae 0x47c4fc404187ce 0x3ae04088de817b) (w 0x45626680d31295 0x47e37a86ad0465 0x87408a8137849a 0x262c460832510e2))) (q (q (w 0x1dd41bc41878306 0x9340d186f300c2 0x87428e81710c8e 0xc94484887111be) (w 0xde2044c1830112 0x1bc44cf8943016e 0x6d637987750d92 0x6f606389870929)) (q (w 0x8740dfc1b50499 0x10cc0c188df037a 0x252a1cdc187115e 0x23040c184cd1086) (w 0xe6c2f789090112 0x240423188de8113 0x24240c388af1596 0x1bcc3ba839b0bde))))) (q (q (q (q (w 0x6d446f41878112 0x61c1298871043a 0x20ea044c1150112 0xbe446086e307ca) (w 0x165c051804d146a 0x79c09c81bd0b96 0x22447585f10866 0x17c407581bc8147)) (q (w 0x28c457808911d6 0x2d40a988008113 0x10bc46088df0376 0x22605188af0112) (w 0x1e7437b89b31245 0x149c0c1832d0f4e 0x45615488208147 0x24120c3c18303d9))) (q (q (w 0xea0f6c089087a 0x31a1cdc905082e 0x1d1437b895b0826 0xa0c14f80db121a) (w 0x240407d8585090e 0x7b446888df0a5e 0xfea063c5150736 0x237a07dc0db0306)) (q (w 0x31e06388eb0a3a 0x2434141c6871285 0x21c41ed80db043a 0x2424248851513da) (w 0x17c40f688d1018e 0x237c1cd851d11d6 0xfee49288de818f 0x105e50b89351355)))) (q (q (q (w 0xbbc34185090ec1 0xf9405789a705e2 0x11c20b8355043a 0x1bac4cf891d135a) (w 0x237c0b883fb0dc6 0x23dc4f8848f0912 0x7b446883e5112e 0x1b82023c871018e)) (q (w 0x175443b40af85e2 0xa02177c21d0306 0x26b406e81a30042 0x1ba437589270d92) (w 0x60c4d382310dc6 0xf6c1f2821d125e 0x21c402380c705de 0x21c42bb80471316))) (q (q (w 0xa0629f89ec808f 0x101c4f68a290379 0x17c4023822b03da 0x1a0a023c39b11d6) (w 0x249c0b9835901ba 0x1a9c35289110e86 0x6f6270818307ca 0x93c33c821901b1)) (q (w 0x249c4d9825d01ba 0x24c206cc4e10306 0x1d9420183590e76 0x6f44cc80d90e62) (w 0x36c24984910912 0xf9436083050b42 0x2cd206cc4e10306 0x5b427681a10aca))))))))) (q (q (q (q (q (q (q (q (w 0x1a0410c87810dae 0x1dd44cc824f0d06 0x1b143b286f70e86 0x1d0411182210d4a) (w 0x25bc09487450e7a 0x237c27080d9121a 0x225c47b80db0b42 0x31c0f688d107ca)) (q (w 0xf32023c0470306 0x1952063c30901c2 0xb9206cc625097a 0x10141ff83e707d2) (w 0x6f61548b1481c3 0x1014367837b05ad 0x54c21a41ed85d2 0x26d44304219864e))) (q (q (w 0x94c19384350102 0x10e404088611182 0x11c4443425d864e 0x97410c87f105af) (w 0x22ca10cc06b05d2 0x2ec43081d702a6 0x22fa12ec0b50fe2 0x1ac29a80b100ea)) (q (w 0x97410c808110c2 0x54c3f842199182 0x864174840508e2 0x20443081d71166) (w 0x134210cc06b11ea 0x97410c42e58e76 0x9762fd80268433 0x9a177c05f10e1)))) (q (q (q (w 0x2cda013c2ef0cd2 0x173405e42ef85f6 0x1c441c7830e817b 0x39c39d8333066e) (w 0x9e013886c81cf 0x20ca178c5df06ad 0x17c26b430985f2 0x96012825d10de)) (q (w 0x23202fc0d71151 0xd940fd425d80ce 0x96012802683f7 0x1ff2013c3a900a5) (w 0x27d44614053816a 0x17ac4248210861f 0xa1431c4337851e 0x1fc4137896c850b))) (q (q (w 0xadc4dd881086ab 0x15740124357853e 0xe6e4d085fc86f7 0x24444d983af1169) (w 0x17f43d3879f0f3a 0x22dc29381d7004a 0x1f3c13f43a98c26 0x34c0a987f1016a)) (q (w 0x25321e6c14d1022 0x2584012899d06aa 0x72e45c81ca86ab 0x156c0e58613116d) (w 0x171c4af863d0ade 0x1e7434789b306aa 0x9441a85fd0f4e 0x22da0e5c961116a))))) (q (q (q (q (w 0x72c28a851907fa 0x19944618835116a 0xc7a0e5c3cd1166 0x28bc15b86350742) (w 0x184c04185850266 0x26cc1d7431f8c3e 0x1e9c3cf879d1222 0x14641d980250bfa)) (q (w 0x230c0e5831f116e 0x20d41e688b30cca 0x15bc2ad83a88397 0x22cc33288c30396) (w 0x72e45a83cd106a 0x2d413f852b1169 0x5343f8881101a6 0x22f433788b302a6))) (q (q (w 0x11c422441cb8396 0xf642a08418863f 0x54c05a87f086ab 0x72c460866b1166) (w 0x34c293827e8743 0x22cc0a688110742 0xe860e588c10cd6 0xea645a8219113d)) (q (w 0x22f41d088b706aa 0x19ac33488c31166 0x20d40e588c10cba 0xebe14780248743) (w 0x89613282250021 0xece2fa86250ca9 0x17e418a842d05e1 0xf3625f8aee85e3)))) (q (q (q (w 0x23021edc59f1141 0x172c0fe43fb808e 0x4e40f383fd862a 0x79e2f984330a86) (w 0xe7a201c4b903f5 0x2be10e8943015e 0x32426186b9109d 0x6d44ae824d103a)) (q (w 0xe7e2f9821d0306 0xa9c20bc0651105 0x6d412c81d10346 0x8c00e86470812) (w 0xe7c481821d0306 0xe7e0b888ef0a3a 0x150c09c83fd12d1 0x17cc46d839f11ce))) (q (q (w 0xff605788b4873f 0x10341a9812f1109 0x256c13b8345049a 0x119410e863f01b6) (w 0x1a3c35786f707ca 0x16e4398891d0e72 0x287c51a412f8176 0x20440a587d284ef)) (q (w 0x249c35689530982 0x287c51a86e30dd6 0x6fa1a2c0310176 0x96420b41bf8306) (w 0x68c2a781cd054e 0x102432381b5003a 0x8740b8851d0046 0x2ec057401d8306)))))) (q (q (q (q (q (w 0x61a12cc8e1039b 0xcc16f41878406 0x1f5c40a821d0306 0x1f1a019c217030e) (w 0xcc2db83d1039a 0x277425c84c30af2 0x173458285c90caa 0x10c42f985450c0e)) (q (w 0x32430788148067 0x213a0c3c24d12ba 0x1a9448b42038986 0x85e24880db0252) (w 0xb7e23486cb05d5 0xbae30385f3116d 0xd4e35388bb1145 0x1fbc3e880b30982))) (q (q (w 0xf4610e81470296 0x87405d83531405 0xd4e1e8880f01a6 0x250c22b85c314ad) (w 0x280c353899f024e 0xd1446143d18176 0x22d405788b70106 0x145c05d8031106a)) (q (w 0xf2424540838bce 0x2ec1f280ed0d4e 0x22ca1a2c0db0456 0x254c408814d0cc2) (w 0xb0c2ec89dc8793 0x5760d6815d0b0a 0x249c45b83c91186 0x27fc05d86e3015e)))) (q (q (q (w 0xd1450f88b5043a 0x6b61a9808307f6 0x742af803304b1 0x198447043c98046) (w 0x10c44be82c30066 0x2914117832e8067 0x129a204c21d0c2a 0x61c40a892701a6)) (q (w 0x157c20482590406 0x17240c183c90066 0x15142f986070b9a 0x874218897d0586) (w 0x1f640a588168067 0x1ab450184c101a6 0x235405d89430dd6 0x181c2e5804d0066))) (q (q (w 0x87421885450be6 0x34c032839c8067 0x250c40b87d90dd6 0x231c05d814d02aa) (w 0x204a0c3c21d11aa 0x9644ae87090406 0x8c00e81b50abe 0x15142f986070b92)) (q (w 0x9660c1821d0862 0x2054234897112b9 0x23140a9814d0fea 0xcc0c3818304b2) (w 0x172c026897d059a 0x10c42a285f30c0e 0x7344754033843a 0x134019818791be))))) (q (q (q (q (w 0x17cc21886070b96 0xd4c0418545035a 0x1a9c2e1825e8067 0x20e05d8a031096) (w 0x1c5c23888f90d45 0x1fca0d6c23b014e 0x6b41468259876a 0x17a4565866101b6)) (q (w 0xfec2a289ed0bae 0x200a0d6c40704a6 0x8ea12fc0db076a 0x97c1468147104a) (w 0x6b4469846501b6 0x104c565840707f6 0x27b42eb82530bd2 0x6b601280310a8a))) (q (q (w 0xfc0a682171141 0x55453c403f901e 0xfc330813b1142 0x22940588183115e) (w 0xfe12985e914d6 0x1ccc40784710571 0x11c0a9814d0fde 0x101c01f84350062)) (q (w 0x10d40a680d4807f 0x22c441885ef0b46 0x6b401f8955080e 0xcc01282530bd2) (w 0x263c19283da807f 0x94c2f485fb113e 0x2b2c0eb88b281ab 0x94c01f80d504a2)))) (q (q (q (w 0x245a019c033004a 0x20743ee84930f16 0x212c0298147029e 0x36c01883e51202) (w 0x1ff435a881c807f 0x10cc0a9814d12aa 0xcc455803f119a 0x233201fc5e904a6)) (q (w 0xfc45e83250e0e 0xd14480403f8066 0xcc01f80250062 0x6b610e81be81ab) (w 0x1340dfc5cb12d1 0x10c41cf404d8862 0xfc01280d5117a 0x1c4a01fc0331156))) (q (q (w 0x1a2448080b304f2 0x240c4ae881d15fe 0x60c10e801d036a 0x48c46d84f7117a) (w 0x7601f88e711fe 0x71c2e58b1f0f6d 0x26f44d8850f0972 0x2c544ae829f02fa)) (q (w 0x9fc3528515124e 0xc5440e80d301da 0x64c45e8aff0176 0x22ac158882d0062) (w 0x17d410e803f11fe 0x3dc13f40d5803a 0x2acc3fe80c90166 0x3de18a8153085a))))))) (q (q (q (q (q (q (w 0x233407b843d1179 0x22ac01f88ff01aa 0x291440e401d803a 0x22f206ac903029a) (w 0x255a07bc42d02ce 0x934125825b03de 0x35433288cc838f 0xfc47f801d1206)) (q (w 0x3561ea88bc803b 0xc7a0f7c43d11fd 0x26c48142178552 0xc7c52b82a907c6) (w 0x1ff4069805308e2 0x95418a81228137 0x2074315809b0f5a 0x143a04dc167117a))) (q (q (w 0x2bdc0be84570f6e 0x1a9449382a903ea 0x156212dc0d301da 0x240c25881ff096a) (w 0x13d42fc831504b6 0x26c480828f0246 0x14c45e827f0a2a 0x53440e80d302ce)) (q (w 0x7401282b102a6 0x3dc01f88ff1156 0x26e455803f11fe 0x35601f80d511fd) (w 0x7140148a0b04d9 0x233438380d481ef 0x7600e80250136 0x26e2a083150055)))) (q (q (q (w 0xd6c1b2848503c1 0x48e10a859481ab 0x1fc20b3c43d1185 0x12a451f41ff887a) (w 0x97e2a08a3c84b7 0x92136c43d116d 0xc40e54085810a 0xae601888b28397)) (q (w 0x234218fc42f141d 0x115c1fb43458112 0xd4e07988870d4e 0x1fc21cec7ed0c5d) (w 0x20444f439f8062 0x2043fa43c9916a 0x2c4c45743d58fde 0x199c336890887b7))) (q (q (w 0x12cc238839c87ef 0x10c44b5439d84f2 0x23442f385fb1142 0x105e040880e8813) (w 0x2044584419902a 0xc41e4443991c2 0xc444f4449804a 0x4bc0234463915e)) (q (w 0x17a44ca448b8062 0x17c4140449184a6 0x94c2f48a588503 0x6ec0a98776892b) (w 0x150c458843511c2 0x12564618491092a 0x5ac236845f03f1 0x8cc19d807d0d4a))))) (q (q (q (q (w 0xc402383e5005a 0x230a0fcc0bb01b6 0x56e24a802502b6 0x56a22fc66d0039) (w 0x11b621c8025064a 0x10e4012870702b5 0x56c026846d11a6 0x56e24483ea809b)) (q (w 0xcc2017c253005d 0x197c02643318a5a 0x11b6336803e87d7 0x1a4a244c25300b1) (w 0x44613584b90222 0x1392015c70d0055 0x44213426b81b6 0x86610c88b4884f))) (q (q (w 0x3ca213c015084d 0x1c540788a5f01ce 0x39e035802d0d4e 0x1f2248c4910049) (w 0x274a03ec0b508e2 0x27b224ac591097e 0x17c420384350a86 0x81a252c0250922)) (q (w 0x12240178345014e 0xcc422e845702d2 0x1a7438e87150d9a 0xba4129814f0faa) (w 0x22cc21888a10a5a 0xa044668491094a 0x39a017c025051a 0x14b417484f5040e)))) (q (q (q (w 0x10c4450802f0f1e 0x233424884a51166 0xd4a073c0250502 0x1ac0738345051e) (w 0xba4296802f0f1e 0x22840128281119a 0x124425288b30862 0x1f4092402f918a)) (q (w 0x39e19288a3116a 0x18741df81550f85 0x19ec02987f909b6 0x2b417d830102a6) (w 0x1ac0dd80f50172 0x17c44f68515005a 0xd1407382e907ca 0x10cc1298281136a))) (q (q (w 0x2b6012802f0922 0x10cc05681530fdd 0x36c1da802f0922 0x9412989b5068a) (w 0x10cc1d48491005e 0x1244012802f064a 0x2b601281d7005f 0xbc266849106d6)) (q (w 0x248417740e7864e 0x22ba07ac48f05f6 0xfa092c3fb0862 0x104c012420781ce) (w 0xbc33682068503 0x49401880ac805f 0xbe24880e7005e 0x137c3b5870b12f1)))))) (q (q (q (q (q (w 0x21ac0d986e9057e 0x287c2a189430a5e 0x179c10e8449116a 0x2604017822b0062) (w 0x34c1e840ad8be2 0xaec1d888a301cf 0x2ec44680ad0862 0x2b60178599009a)) (q (w 0x228c57f80e7082d 0x109a073c5990762 0x10c407341b3888a 0xa7c14540e7805e) (w 0x109c22583b3109e 0x223c0c98457088a 0x179c056859101ce 0x24c01780310176))) (q (q (w 0x1664026861f09ea 0x18ec2258426815b 0x39e30f85e7088a 0x22ca056c0ad007d) (w 0xc431584630866 0x81c2178408840f 0x2b631584f5015a 0x2b40a085990065)) (q (w 0xa2e21784311142 0xa2c1038667007d 0xc9c1e440ad815a 0x81e0178031015a) (w 0xa2e23c8481084d 0x72448c82710991 0x249c11889e907d2 0x1a9c352899f12e6)))) (q (q (q (w 0x20446b806b01e6 0x72605d821d005a 0x7245228081065d 0x23120e4c02f015a) (w 0xbc0e4828f8102 0x726103842f015a 0x2b215dc08111b5 0x2052056c02f0102)) (q (w 0x1b5414f8af715fe 0x64c22287c70972 0x2ec056888f08ae 0x13d404985e7005e) (w 0x81c0e4804d092a 0x127c4a140938be2 0x179c4b483c8815b 0x726049802f0062))) (q (q (w 0x1b4c1b38213026d 0x25a209bc21d005a 0x22aa103c0930bce 0x81c109c6670576) (w 0x24c1a3802f009a 0x4440c981b2840f 0x1e5c30f84950a86 0xac42f881c9040e)) (q (w 0x6ca103c093068e 0xf240c984950222 0xc42f887970c3e 0x24c1a382b1005e) (w 0x231404088a08223 0x115c52d82628327 0xf8c21187990192 0xc6c25781550bb6))))) (q (q (q (q (w 0x283c05d8427088e 0x2ec51084168367 0x47c4a9426388f6 0x2054451811f81a6) (w 0x64c0d9814d04c6 0xbc08481c90a2a 0x81c04983470bce 0x24c4b48111009a)) (q (w 0x4e40fe40938bce 0x103a084c5430be2 0x2ec088c3e50506 0x87445988c501b6) (w 0xbe418a83fb08da 0xc9c049802f0212 0xfac0444109837e 0x424193803f0126))) (q (q (w 0x5c4297839c8367 0x874234868f0f66 0x4240448561005e 0x6fe193803f0126) (w 0x9e40df830b1169 0x79c0498089005e 0x17c409c81fd05f2 0x150c08489690b96)) (q (w 0x1fc408887f4837f 0x9ac0a98a19037e 0x7f417c81b30522 0x25a409c85c90b96) (w 0x8ac2f8810903ce 0x4262a1802f043a 0x269c1ff83770619 0xf9417684431192)))) (q (q (q (w 0x2ec10e89f1025e 0x26b4371891d124e 0x22ca088ca350dd6 0x10cc27a811108da) (w 0x24c08481250862 0x4460178171064e 0x2de05b80610159 0x42421881111169)) (q (w 0xbc09788c48273 0x24c08481250866 0x42609c8111064e 0x19b40e98067007d) (w 0x1ac434a81050c5e 0x35c00d80030a0a 0x271c08c80d3019a 0x1adc3d980f301da))) (q (q (w 0x11ac375868f0d5a 0x874016846904f2 0x22ba001c02f0166 0x754049810900d6) (w 0xe08480930006 0xf240c983210831 0x324069843707c6 0x1ab4059810901de)) (q (w 0xc1a284690dd6 0x6e017821d0126 0x1ac4518561007d 0x42421b85bb045e) (w 0xd1400d802f043a 0x22ba001c0930006 0xbc049810901d6 0x19e03580ac8037)))))))) (q (q (q (q (q (q (w 0xa941f4816b026d 0x2bdc52b80830542 0x20e23280bb01a6 0x28dc0b788fd0809) (w 0x20c15640ad8176 0x228c017821d015a 0x1fd423288d70212 0x20423640838036)) (q (w 0xc00d802f0106 0x64c0a983d48107 0xc041802f0212 0x25c09681028007) (w 0x5bc000815107da 0x1b5c50286b30676 0x256c48e802d0da6 0x36c493824d02fe))) (q (q (w 0x9cc10f4001843a 0x1a944cf822d0002 0x11a2000c21d0d4e 0x8ca041c0b3093e) (w 0x36c03580830002 0xbc00188d7043a 0xba000c02f0102 0x400181090322)) (q (w 0x1c5448884f28003 0x1c8c19a856305ce 0x2474176815b0cf6 0x3d41dd802d124e) (w 0x1a941ed40838a5a 0x2dc0b880ab0106 0x23dc46f806b00ce 0x8740008345115e)))) (q (q (q (w 0x36c0848093005e 0x198400d40018006 0x3bc562840e80cf 0x1c84357873d135a) (w 0x2ec1f2871f0db6 0xbc06d821d0aa6 0x7e400140838006 0x6c30a8083005e)) (q (w 0x401f804d00ce 0x6c097802e809b 0x574026401b8006 0x13447781f8809b) (w 0xbc00080030036 0xeaa000c001007e 0xe0bb8163027a 0x17244fc87010179))) (q (q (w 0x179c01882ea8037 0x29d2017c00111d6 0xa34012404d8be6 0x20e129802480cf) (w 0x7ea049c0550319 0x25e00085ef0956 0xaa055c0d304b9 0x139c4ff402b8a06)) (q (w 0x1e9c34785c10b7e 0x2b605d879f12e6 0x2de2c681f70ca5 0x9205ec4c3033d) (w 0x8e401240ef844e 0x40e11e802481eb 0x92082c23b0049 0x8dc0124109847e))))) (q (q (q (q (w 0x4962f480248223 0x17b2096c5eb0049 0x8ac0bd41378456 0x4f60ec80248273) (w 0x920a8c2870049 0xa5c012415b9556 0x5ee4b0802482bb 0x920c8c3c30049)) (q (w 0x4fc012419f83ae 0x6ce0f28024827f 0x920dfc41b0049 0x94401241c9932e) (w 0x75638d802483a7 0x92062c22b0189 0x8ac377405980b2 0x7661158a1883af))) (q (q (w 0x92058c0b10049 0xdf401241e58f52 0x7de192802483cf 0x920fdc3370049) (w 0x170c4ff402593da 0x7e010801f0802 0x282010c3a1117d 0x28610e824d054e)) (q (w 0x7f61ff85bf09f1 0x282103c2770105 0x6840d1820900c2 0x1784164844480c3) (w 0xd5c40889b101b2 0x60c041821d12ba 0x230c4c28001116e 0x6860da88b481b3)))) (q (q (q (w 0x22dc041821d01b2 0x8740d040d98002 0x68600088b70106 0x2a401f852300c1) (w 0x132410386e90d92 0x93415180cd01ae 0x22e406c81a113be 0x60c041821d10f2)) (q (w 0x22d2030c001116e 0x2304054803f053a 0x1ba43b586c900c2 0x287c00088b70106) (w 0xeb412640618106 0x18451a80828153 0x282030c083143e 0x5bc0b589df0546))) (q (q (w 0x54c13d83fc8143 0x1f6a066c001116e 0x123206cc0110016 0xc2588255000a) (w 0x5dc1d383c506b6 0xe5128163085a 0x1120b5c3c504cd 0x54c3ff4045885a)) (q (w 0xe542cc842682df 0x1e9c34d879c82ef 0x68e4cd889c8343 0x17dc31284b90ca1) (w 0x11e0188046840f 0x13f20d0c1830341 0x6844d9829f0dfe 0x7fc3ff41a18f3a)))))) (q (q (q (q (q (w 0x8264d180ec83ff 0x87e4cf8973139d 0x1ce039867b0d2d 0x26b43d9841f07fd) (w 0x1e02113c6eb0d1e 0x8ae2b5827d0dfa 0x22ca116c9fd1181 0x19b4460422f8cda)) (q (w 0xce10c80328467 0x86645e83a1117e 0x234a019c0331179 0x242211bc8d10cba) (w 0x8de11b86650cd6 0x9e405980db1225 0x8ee33682988473 0xc8a11ec16b09b9))) (q (q (w 0x17cc217804d04ca 0x137408b8a0c809b 0x13208bc5db0842 0x42a026c00106ca) (w 0x422085c1950b16 0xdc11e4195814e 0x70201bc42d0962 0x14f403a423d8f26)) (q (w 0x266c4c1423f80d6 0x164421342518bfa 0xdc0b1800308f6 0x145c2858906806f) (w 0x54c3bb80ec82c7 0x58c2fe87a70d5e 0x145c483882301a6 0x2c51840ed829a)))) (q (q (q (w 0x26e400a836d0022 0x3b42fb84b1026a 0x3b62168a0f07b2 0x23820b1c51f0381) (w 0x58c48381f7035a 0x58e0a9877701a6 0x448387ab0381 0x54c3bb816311da)) (q (w 0x7401b814d1046 0xc9c2168a0f01da 0xdc01888c2806f 0xe94018806081db) (w 0x3b40e58303023a 0x13542104037806e 0x18e431e85d10bb6 0xedc003806c80c3))) (q (q (w 0x10b42ed8a1b0096 0x20dc37840ed862a 0x1d44a888dd12a6 0x16c07681c90176) (w 0xc5409083430a2a 0x157c01b84cd0002 0x5541c3847b079e 0x21c10040ed885a)) (q (w 0x286c0e280930096 0xb34161863b0c46 0x151c2c985e70592 0x4841a182b102aa) (w 0x11ec1c3808b029a 0xd6c114842d079e 0x3b42b680370c86 0x1f5c2a6807a8127))))) (q (q (q (q (w 0x49c35e88d70fea 0x2c5437886f5133e 0x87401680d30552 0x205c011881480f7) (w 0x2a8203dc0bb00f6 0xbe28a8523005e 0x16416682c30401 0x634017807b03ca)) (q (w 0x8a40498317010e 0xac400e848701da 0x15b426e815302aa 0xf3c0a6847b0116) (w 0xc9c315835b06de 0x157c21680370c86 0x10b4507834080b3 0x34036834280f7))) (q (q (w 0xc440aa831905ee 0x21e216807b078a 0x21c049c00706fd 0x16403d8429029a) (w 0x2c5202cc0370c86 0x254448c82a912e2 0x743318087843a 0xb2400982850b26)) (q (w 0xc6413783af0c66 0x5344fc809300c2 0xf1421484af03c2 0x190c19384cd0622) (w 0x18602c842d006e 0x145433187090039 0x18fc4cf879f0bfa 0xb2c4ba80bb010e)))) (q (w 0x252413783af0592 0x18403d847b0c7a 0xc9c266842d00b2 0x72c01bc0370c86) (w 0x47401880cc80b3 0x10cc058803700b2 0xde01b8059023a 0x2cc0a11469)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2040039),(1,77078356133924276428005577),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,80273342496881),(13,631423778013390785985061249224),(14,16107044936),(15,12545173107946125598725),(16,16644751446),(17,59380540940341),(18,136905708339252),(19,126457260597391),(20,140200551743609),(21,574474001996506921287833665669),(22,67),(23,118755578224745),(24,2072663),(25,136903559872598),(26,1085494517682479270),(27,16980385993),(29,8121024599),(30,39555880058372044848439827320181399053591023837188),(31,16711024712),(32,3992279858616762383393142445859266240516210692),(33,108210298305266003730644999),(34,70126220946838673564442760),(35,1015895),(36,1135017064844238920),(38,1121520016971981000),(39,999917878961578119),(40,72846304000439192561197192),(41,131951865233429),(43,1035947224730230935),(44,93703114786498597345468454),(47,153936526999559),(51,12684861492),(52,421971238626495623837598853285389954760708),(55,196819494412367),(56,38365811920806453636391324482660539411576364630033),(57,188186834870795995242748231684),(58,66527432966152),(59,1333127619088269329),(60,8892371099301170454694),(62,68725315805213),(64,6778593333),(65,16711622708),(66,76473782548131926531915828),(68,138555177050236),(69,139102986543277),(70,66527432982536),(71,1135043453593067613),(72,84931097580054907558871062),(73,10604437637),(74,186923150925843),(75,1148554810285105371),(77,72846304000439192561197189),(78,279805883643336814117970386952),(81,66527366266902),(84,225200873566011400),(85,544992734415675409),(86,207264720642101),(87,56631627259924),(91,77078245480487479987011759),(94,77078097884002594227241119),(96,139104395952301),(98,10470203445),(99,31435871780660140451348487),(101,18790735891),(102,1121520016635379765),(103,139104060448925),(104,218271849136159),(106,9298172441277165543580),(108,981897982155931678),(110,170430141087763),(112,102762605791361157845647366),(113,1130525566757953671),(115,77078356174462170498187452),(117,138546787196981),(119,12013690932),(122,9002857885867223318580),(123,631406246116890438914400272505),(124,3800484182883404644390),(125,32040334699474653219823636),(126,32040334654430960700399634),(127,2941239),(128,1085495618804056136),(129,9002839868169239298100),(130,9002857885867223187508),(131,16979877909),(132,9002857882567748780084),(133,5172611201924538642223916033581218),(134,1148536666665394383),(136,846777896022474804),(138,1134993976039800895),(139,41709518410034662163254767391113666760),(142,139104865665144),(143,69823887745055),(144,8744801644813093511366),(145,1085495067304075437),(146,16712114228),(147,126039851738175487900819476),(148,1860038328989302806),(150,16980549684),(151,68725987008565),(152,69823657410009289765077124),(153,1148550411634221218),(154,1148557009375387855),(155,138555110105141),(156,11074043957),(157,69821538754568),(158,9002839868169843277876),(159,1139546508028739636),(160,1080973870255317064),(161,9408884439714182652111),(164,103669226418648076113223748),(168,1139514621251829812),(171,66527433056264),(172,139104395829405),(173,1022420481855488052),(174,1148557009375043636),(175,77078356174465470240850082),(179,1144038014772559993),(181,1080987620258488521),(183,136354542321692),(185,1603338648727339013),(187,68010121102126211715899494),(188,11544076420),(189,140204712886324),(194,15100313630),(195,138553901154357),(197,5132058769976568396451934513971388),(199,1139543212782035076),(200,1139531663010857012),(201,123158724870197),(202,9002857882567747993621),(204,9408924972109419585698),(207,6510264372),(208,13909993571534752243782),(209,207264720322613),(210,9408924967162288111778),(211,468400751941697544),(212,9408924972109151125670),(213,1148557009912266936),(215,1135033556780458077),(216,37480611392548597035008028),(217,9408979020801566326836),(218,1400676115739484210),(220,186925366075460),(221,55531176271892),(222,170432825540639),(223,1121499673254854708),(224,66527433056276),(225,93096623288861797659746357),(226,102266259734690),(227,767560304968328314635841404950),(228,139104999931956),(229,16980295801),(230,6913040437),(233,1121514518205628468),(234,139102919041076),(235,123151745196053),(236,10469416981),(237,657599221734121525),(239,139104060407993),(243,1139531663682084916),(244,10536878110),(245,222655533981702),(246,6896289168210392970453460357005316),(247,1117024664083628119),(249,125732343802867218601263118),(250,170432825442335),(251,136904298913844),(252,477434342898475061),(253,9335137969974178758708),(254,886467830881751647515994013716),(255,1117016417008582684),(257,1148555360644817055),(258,1783483730447704081),(259,140203706245335),(260,270245118055989268),(262,463926291520061448),(263,1769950940997263366),(264,132503634845858),(265,1080973870255317045),(267,69827377225757),(268,14362214486),(271,1878051626175340564),(274,74357239914028594649202823),(275,11400650846885726617620),(277,307042983687456032971234312220),(278,1135039061854789718),(279,1008923972664696918),(281,1135024761425633366),(283,139654889996409),(284,68725315641373),(285,1116958685869645911),(286,109959283204116),(287,8120770580),(288,1884387),(289,8560262142083645120710),(290,968389928965824646),(291,70125372302027993497272452),(292,89618318696551),(296,544992733073539092),(298,77077323008161509486608518),(300,8264843975289668821014),(301,8892344074405139898569),(303,1085494517279514710),(304,403595656811166602008797437958),(308,227055460081726),(309,14362591255),(310,1035951623715627110),(315,169339152678965),(319,66527432982548),(320,140204444549172),(324,11400556268545377058869),(325,1139542661952815261),(327,123151745359925),(329,131951194325124),(330,1148555360443547833),(333,1855597951952076892),(343,9076798001593969721415),(344,1966243),(345,13208364209916567396422),(348,139103255052384),(349,131948912123957),(350,9076798001593969074199),(352,76473634987712128990503090),(354,544992734080368693),(355,62129320009781),(359,136355549610089),(360,80273342496835),(361,307041169819187842248950194204),(363,562987338762977288),(364,13208413748962578186278),(365,887298196832829572),(366,896305396087570564),(367,562979093835128840),(368,124804368744580),(370,30830781591473530024927238),(376,71939646596775861007605961),(377,66527366201375),(378,13423386756),(379,13691822212),(387,77078245493997728710770894),(388,9408852905719623761991),(391,1144046261109530710),(393,1697913691145871398),(399,1139547610023682263),(401,1035941177416278150),(405,8892371098751414640836),(406,25233924199),(412,13134568226422474448969),(414,544997682217910289),(415,11678310551),(418,138555176222816),(420,1121530463204942039),(423,12396716470724299653136),(424,841831266974935051541877407748),(425,76471494534826901238874120),(426,9408924972110761762978),(428,15053020595190753755202),(430,923326993851793540),(432,1477237857751474244),(433,932334193106534532),(436,986377388634980484),(438,119860593524899),(441,1819512526996881452),(444,13209201878897367883780),(445,103915527094324),(449,8892393607403165769904),(452,981897982156275784),(456,13134550210374361653293),(461,544992733677658150),(462,940872212773717115896447926301),(463,139102583488540),(464,14362288214),(465,463918595274326038),(466,9408961008054606307512),(468,14362935382),(469,1076479072627450006),(471,16980090932),(474,68725315444758),(476,170431214952470),(480,4169432575156343193617),(483,1035914783834841118),(486,9408956492909435781240),(490,109961632194588),(495,6308138903785862444382721002717215),(496,267426484283635804529978802196),(503,468400752075915272),(507,139654889087073),(508,1148557009576632508),(509,16913186940),(513,9408947495057036632279),(517,563012082741321781),(520,1148550411634614491),(522,77077913344496016823361641),(524,109961766412318),(526,169333179719709),(529,999917878962077846),(531,131956026753228),(539,562995036955230237),(540,139651399532597),(541,69824827244575),(542,15100485719),(543,572013784303312916),(546,1148557009912176828),(547,8523409190731657134287),(551,77078356160951372085706926),(552,572004986935099423),(553,9408852908468806017232),(554,13134550210374361751588),(556,9298244511517264969925),(557,16980295780),(559,131949784735816),(564,1387177408264028189),(569,1135017065783959624),(577,66527433400340),(581,6510272565),(586,9408979023553030185167),(587,9408965512754818957487),(589,1117024657037140041),(591,169876023050248),(601,1387177408263913501),(608,18790645777),(610,9408956492908697215096),(613,12581165904211053289492),(625,544994935452770340),(628,123153423343712),(631,906280312266837836901995102254),(635,66527366406197),(638,1612349146718330950),(641,1040455223679312073),(643,9076811514592278274198),(648,1878069771070382157),(651,1139547611097391305),(667,900799098432323604),(669,131956832010345),(680,1148538315932745878),(683,12027628456416746201094),(685,140200551743650),(693,13429788193594314162220),(698,131957301805228),(704,139104663568484),(705,13503584177088541343790),(713,1139547610023649464),(717,139654621692001),(724,9408852905719624179910),(734,1860055372158091323),(745,15436030057),(751,9076820523440800456902),(753,999917878962077875),(767,139100905914530),(774,9408947495606255190178),(777,1148557009375518910),(779,31435465880229075908853768),(781,9408924972110828986569),(788,74357940935341591244529842),(790,107606942294677604379803721),(798,139104060407996),(799,169328817643540),(800,1540284404713701407),(802,102769025321361849212059668),(804,1076486768202145926),(811,140203706269886),(812,138546787196997),(813,136350113136656),(826,140195182403647),(828,1769950938648330244),(829,1787965337157812228),(832,1823994134176776196),(838,18790916101),(839,3547445),(844,9076843046387410083975),(847,1531279404817784861),(849,6442696732),(852,3449113),(854,3514649),(855,3547417),(859,3514653),(867,153937466957844),(869,2531609),(870,3547433),(871,1531279404146696212),(872,14942340130748496445506),(876,1842030525603495980),(878,170437120507942),(880,1391668916484743172),(882,2433305),(886,115154169283443240294711316),(891,3547447),(897,981897982155915292),(898,80273342496875),(900,8892393620598513279152),(903,3252551),(905,4464580473187864035348),(908,3481929),(913,14610298737421724516418),(914,80273342496868),(915,900800198816596040),(916,1134987379439861884),(917,8523395679932775022793),(919,139101979844796),(921,109961632350229),(923,1531279404817784852),(931,1143994578694602878),(933,136349911810069),(934,12618036865013211799574),(936,963850593599782998),(937,2109625644049759195789689912344598),(943,1035908187637710950),(945,1008886589873487968),(949,3481957),(952,188022327394323),(953,10940022805),(954,3481959),(955,139648446742549),(965,154487692648470),(966,1035913683047718933),(967,123155772080149),(969,13422764137),(971,1148557009912398040),(973,51682885156884),(976,108210298332288151586324518),(977,126454307012629),(982,139654890127481),(983,900806795013726238),(984,86871887822869),(989,139653010104420),(995,119860593524836),(996,8892344075504718643407),(998,126454776930409),(1010,188022998622239),(1026,1135039060915511368),(1030,711649014467035166),(1046,138554572218465),(1049,9408852905719624155286),(1058,423386198426435604),(1070,3837377660034230681608),(1087,1139530566855147724),(1091,50582098444296),(1092,3837283095438514372616),(1093,14093884489946221928510),(1096,86871082516489),(1098,1116972980930379896),(1100,14905446626656480772125),(1101,1085498367650955409),(1125,562995035344388116),(1149,1860043277261791263),(1157,153935184896022),(1159,9335169517714511872120),(1160,3416421),(1161,32988905783316),(1162,436896997308620808),(1163,18791194641),(1164,20670021685),(1166,3383639),(1167,1008926177124515936),(1171,3383607),(1173,34088417411092),(1174,4161183766),(1177,140203706269907),(1179,124833028351989302738337814),(1180,1117002668415320073),(1181,170428463489046),(1182,544996035031523350),(1185,1387164214124494868),(1189,138546787385374),(1191,4503229787095005882048728666259588),(1192,136347495694366),(1193,170432825565215),(1195,37480611392548597034950684),(1198,170427658059807),(1199,9408979023553701060770),(1201,1540300897388216351),(1203,140203907473567),(1208,2548021),(1209,3416405),(1211,4464580490780049965076),(1212,1148557009576886460),(1213,74357719596934552016502918),(1215,57181517570118),(1220,139104060145843),(1221,6912925769),(1222,1121530462735098040),(1225,7933005284632488460420),(1228,18790662149),(1230,1148557009576755357),(1231,3416373),(1238,3514709),(1240,1148557009710866622),(1241,3383655),(1243,544992736429195317),(1245,170431215026207),(1246,1148557009710989502),(1247,1148554810553467064),(1250,279252316371206164),(1254,153937466794013),(1256,544992736429195295),(1257,1148557009711120606),(1258,153935184838664),(1259,544992733073481750),(1260,131954818097257),(1261,12581147876616525348872),(1264,3514711),(1266,109962102513769),(1273,18790662161),(1276,1103503968993730758),(1277,1085498367650955437),(1281,18790916118),(1283,139104932356148),(1287,1139534415481471191),(1288,3514697),(1290,8302039254093836468358),(1293,1130522268155822230),(1297,186923151155220),(1303,1148555360108077278),(1304,609133602681357510002217107588),(1306,20669964324),(1310,1044962120633180246),(1311,8892344075504718635209),(1314,8523259935),(1327,2293767),(1330,10470203527),(1339,9076811512392852226198),(1340,13422952457),(1342,414376247171383304),(1347,1878068121400131637),(1352,1612345848116297798),(1357,126457259958377),(1358,136347495505989),(1359,1116978477884440669),(1360,16643924073),(1364,9408911461310067622054),(1394,186926976614468),(1397,1148557008100319422),(1403,50581695881236),(1407,140204712845471),(1418,170428463464479),(1421,9408965508355497582782),(1423,9408979022452847386812),(1425,1148550411634589886),(1430,307042983687519092713074475052),(1432,1477237857751474246),(1445,2293765)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755178 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4d440a811f0871 0x10bc3038549029a 0x116c46e88a30be6 0x1862c0803709ea) (w 0x237403dc00111a9 0x22b4040806180c2 0x7344524087806e 0x18404380810002)) (q (w 0x17c0f64061806e 0x1abc4b9891109d6 0x1e9c3cf80ad02ea 0x1ebc17485fd04a2) (w 0x53405d8819102a 0x17e0308037071a 0x17c0e0853d00c1 0x2a1a02fc0610176))) (q (q (w 0x13ac1fa82d30882 0x228c056817506a2 0x71c06780d70abe 0x1c4c1c684cd0fde) (w 0x1e9c37b8251043a 0x17f43cf891112e6 0x18ac05d8061114e 0x1a2043c03700be)) (q (w 0x1d44eb8039003e 0x2bfc458808704e2 0x73c37b868f12e6 0x9443d3879f101e) (w 0xb42fe81c10e26 0x1840e588a7043a 0x1e4c01b805f0176 0x275200fc03700c2)))) (q (q (q (w 0x1bd44e286ad0336 0x34c05d89530552 0x10544ec4039901e 0x22c42588aeb0ab6) (w 0xc444f88310072 0x179c1a44039806e 0x53401c405f8a2a 0xc444f805f115a)) (q (w 0x17e29e8039806e 0x14d42c0834911b9 0x17c01c80618a2a 0x17c29a845a80bf) (w 0xc410c40398072 0x156c575405f8b32 0x29144a840698962 0x3040348907099a))) (q (q (w 0x17c428801f121e 0x7c04087c6810f 0x11ec2b681de8143 0xfc2c9831f0142) (w 0x17e2cc805f010e 0x18f413781d90c7d 0x1a3c23d856d02b2 0x17c01c85fd0f4e)) (q (w 0xba405684ea810f 0x1e7c488880f102a 0xdc31e855f0382 0x1a3c48c826f0176) (w 0x17c01c85fd0f4e 0x11d40e080d88143 0x17c01c801f0142 0x17e043814d0176))))) (q (q (q (q (w 0x181a043ca45120d 0x42f385f30a92 0x21e04389508143 0x1a4043842f0141) (w 0xdc266847b0116 0xf02034c05f0562 0x1f7c4a880d3153a 0x109c02688ad11fe)) (q (w 0xdc266815500d2 0x7e02f8039003e 0x17e456808111b9 0xe405d81c10309) (w 0x87405d8943003e 0xe42fe87a70d1e 0x33445f401f803e 0x7e00f80310396))) (q (q (w 0x17442578447022d 0xba41a940398bb6 0x272034c8dd115a 0x1d2c17480d30936) (w 0x22b447f87df1272 0x1f12043c8dd103e 0x704407881d067a 0x1ddc33180528117)) (q (w 0x21c4ec808b00a7 0xdc0a98155029a 0x286a045c01f02f6 0xdb416e8a31142a) (w 0x15b4112800b002a 0x17442ed80390116 0xebc01b81c90c7a 0xe6507801f03ee)))) (q (q (q (w 0x1c0c06c80b50479 0x7c0fb84af121e 0x11ec23f8a0f006e 0x3944a7408b8072) (w 0x44005801506da 0x5940b08108813b 0x16d2056c3630186 0x3361d580b18a96)) (q (w 0x1082067c18f0c71 0x33c2e886310706 0xebc0828109059a 0x36607783f3025a) (w 0x109406682cd027d 0x111c06c8099075e 0xf2c00f81f707e6 0xe423d808b013a))) (q (q (w 0x42204cc037141e 0x38c18e85e3019e 0xebc04c80c3015a 0x27423f801f025a) (w 0x283c01c847b0116 0xb340fd4099806e 0x108c1d5831b0162 0xf2c04c80090126)) (q (w 0x7dc01b808b013a 0xe423d8a0f003e 0x34c3d8408b829a 0x21c53c808d00ea) (w 0x7c0fb8037059e 0xe4045815508fe 0x1d2c0344039829a 0x22b403583af02a6)))))) (q (q (q (q (q (w 0x1a600f803703ee 0x7dc03480611159 0x14da030c037003e 0x136401c40698e66) (w 0x22e05a8074810f 0x13ac0c885bf15c9 0x1f1c00582e902f2 0x72431080c10ada)) (q (w 0x24e1d7863d0abe 0x14a04cc23f00c1 0x5ec049809902a6 0x24444b9801f010e) (w 0x18429e85fd0f3e 0x152c18d8a7680a7 0x140a685b501ca 0xf2c108858f000e))) (q (q (w 0x5841ad857502f2 0x29c0c881e703ba 0xebc31e81f7006e 0x72431185db0ba2) (w 0x1e029801f010e 0x14f400381550a6d 0x1a2003c061006e 0x1c3c9815302aa)) (q (w 0xc41d4803700c2 0x11bc0204007806e 0x3cc34f86cf00c6 0x1abc4d98a11135a) (w 0x146c3b787650eda 0x7e05a82e909c2 0x11a01bc0db1089 0x150417840418cc2)))) (q (q (q (w 0x18628d833880a7 0x22d2031c3150b51 0x1bac356868d0dc2 0x67c00088b704ee) (w 0x5ea034c0071166 0x21e09683af163e 0xea049c0ff1521 0xea04cc7250a66)) (q (w 0x14f4393409d89d2 0x2c632f8046815b 0x200a061c65f11d9 0xe042d940cd8cbe) (w 0x50c2ec8a2e819f 0xcfc28940d9897e 0x24cc15a85d90856 0x12fc18d8b23145e))) (q (q (w 0x1f52076c5f50b0a 0x204c2d983d70156 0x2c8c30682b70ae2 0x233c09984e90bea) (w 0x247c0cc88a10002 0x20e42c2820701da 0x233c035815681df 0x446784e90002)) (q (w 0x3b448f81991142 0x204c41c8585040e 0x4a2076c0ef0986 0x27445940df81be) (w 0x3be00088cf01da 0x17d430d83150bbd 0x8c42e0839081ff 0x250a082c9570362))))) (q (q (q (q (w 0x15b448f41098b82 0x25e425c89b1089e 0x173c2eb88d3137a 0x78a09fc1650bfe) (w 0x12fc2134143842a 0x2ec12841578972 0x586299819f02e2 0x5840b1c0070ec5)) (q (w 0x145c44a8725080e 0x88402141758526 0xd6401e82610db2 0xc4c03782d902e6) (w 0x6e4392851109c2 0x1bdc4b989111366 0x17f43d3879f0f3a 0xb8c16887050a4e))) (q (q (w 0x97c3af8183064e 0xf616d84070526 0xc9c01e803f10a1 0x1ca417a82db002e) (w 0xfa01ec2f502ea 0x214417a806f864e 0x5c01e8751087a 0x5c01f403d85b6)) (q (w 0x22520b9c2f5064e 0xb120c2c1730132 0x2154397817b04de 0x1f34332866b10b2) (w 0x5cc44a818504be 0xa4c17a82f7070a 0xf43b182db05c6 0x279451e87cc807b)))) (q (q (q (w 0x20450341738a2a 0x5c3328851007e 0x1ca400387630e4a 0x41c0b981c082f7) (w 0x41e3a88aff101a 0xb041b68081010d 0x41c42885e7007e 0x1c940b282e1002e)) (q (w 0x1d442fb8293026a 0x1ca40bd8859008e 0xda40ba887e820f 0x1ca4083836306ba) (w 0xda41ae83630712 0xac20b2c1db020e 0xf640b5417384be 0x5d6018806882d7))) (q (q (w 0x8ea083c013020d 0x17dc201417b8cde 0x6362fa8494830b 0xc1a0c7c2b5092d) (w 0x17bc0af41918002 0x2f62fb80bc82bf 0x31a0cdc2d505c9 0x171c00d40c78312)) (q (w 0x6260e8822a8037 0x45a03ec07d008d 0x5243a641178ba2 0x526174851b07ca) (w 0x5943948031033d 0x6520b1c72902c6 0x734392416582d2 0xcac30d8236832b))))))) (q (q (q (q (q (q (w 0xf414980810e4e 0x22540b1862b05c2 0x1c940ca875f0002 0x65404c8750832b) (w 0x1c94040803e832b 0x65600b8195112a 0xfc000898b0ebd 0x1d8a00bc895002e)) (q (w 0x5c3a8819f03ee 0x1d7a00bc195112a 0xcac2168a310492 0x1d1c05685f70962) (w 0xf4149808d0cba 0x2032046c01702c6 0x23604680d3029a 0x34c28a877304fd))) (q (q (w 0xd2c5188153101a 0x1c9c1ec842d029a 0x23402d803d0526 0x19743a384b10bee) (w 0x234035801702c6 0x101c0ca819e807b 0x5a046c03d0ec6 0x5e04687510132)) (q (w 0xd82046c675049d 0x26648085390cb2 0x25ea022c3d90089 0x2b651785850bb2) (w 0xffc2e185bf07c1 0xe820b1c1710996 0x2bfc1a241ad887a 0x8c4ae85611026)))) (q (q (q (w 0x8744628183036a 0x4463803f0106 0x1b7458d41b1864e 0x13f454885790b82) (w 0x6d60c189271366 0x231a0dcc083137d 0x71e4628001015e 0x72e20783970819)) (q (w 0x233446980ed118d 0x115c3c783fe81db 0x2c540e481d50b86 0x1e7c37b89731276) (w 0x32414f85fd0f4e 0x187c25c855115d6 0x73615c8aff1026 0x87446281d71285))) (q (q (w 0x73e2fe87a70d1e 0xc540e6891f010e 0x234c27482b9031a 0x233433488d10cc6) (w 0x1f540a787f2839b 0x1abc06980ab1216 0x2bfc40985fd0f4e 0x1e3c13f41d18572)) (q (w 0x7440e480d30516 0x13a40c681cd1142 0x234c57f88130c3e 0x19a446882b90cc6) (w 0x34c49e418d919a 0x247c25f89d30af2 0x2bfc40985f7010e 0xb1c46241c98572))))) (q (q (q (q (w 0xae40c281c9039b 0x198c469818d118e 0x13a4466866911a2 0x83c0828712830b) (w 0x242c02182a1054a 0x1384069821d1276 0x1e9c34786af0dee 0x1e744d9879f1222)) (q (w 0x4fc31440438bfa 0x4b40d980850392 0x1efc46282410086 0x3b43398813031e) (w 0x3bc30f8aff0bee 0x20e4464887d0c86 0x18ac0c2859909d2 0x59422a40438572))) (q (q (w 0x75448f40858d9e 0x18e41ff856d0f1e 0x1e40c585d908ae 0x228418a8541006a) (w 0x17042e188c5010a 0x7d4125817d0436 0x1bdc4b989110bf2 0x27443d3879f118e)) (q (w 0xae415480d30bfa 0x22a01ac3af025a 0x52c3ea86a300ca 0x234c0e780351026) (w 0xd60c284e90086 0x19e2021c5f712bd 0x160c3c1899914be 0x93c1cc81f10446)))) (q (q (q (w 0x1664051893d049a 0x17f43d386af0dee 0x176c15740798306 0x130c15b86550342) (w 0x1e406480d31026 0x3bc463887d0bfa 0x23409440798bee 0x1e740c1893d0dee)) (q (w 0x231c06d85fd0f4e 0x197403c88b301de 0x13a401a88d1046e 0xe0405b4035830a) (w 0x15b41fc863702a2 0x41a03cc12d0c3e 0x702042c009001e 0x119c4bb408d816a))) (q (q (w 0x28e0b88533017e 0x138c19681890345 0x71430982570fee 0x4e40b881430052) (w 0x187c0c787f5010a 0xe2c043815906de 0x205205ac56d0c7a 0x2d405f80a30382)) (q (w 0x50c01486130ba6 0x18f41c580870272 0x17dc04280430ada 0x324496408795fe) (w 0x11344c480c5014a 0x6cc060856f08f2 0x12e457581a5053e 0xfcc0218087002a)))))) (q (q (q (q (q (w 0x21e0428135002e 0x205c051c0bb0381 0x60c4ae8814814b 0x1b344d980a506f2) (w 0x17f43d3879d0dee 0x6426185d3043a 0x1a3c05d89428033 0x17f40c187a711aa)) (q (w 0x2bac14f85d30736 0xe84043821d0032 0xd4337866b0062 0x2c25c81a48033) (w 0x17dc00c815d00f2 0xe840438085026a 0xd4337866b0062 0x4cc067863c8033))) (q (q (w 0x2c052c56d0086 0x21c00c8585040e 0xc41d081350cde 0x6601a866b010a) (w 0x161410380a50021 0x4e40a14087826a 0x2624087838b01ee 0x15b403c81590c7a)) (q (w 0x187c0c78aff06be 0x1cda021c0430bee 0x264c15988a50f1a 0x92c064855105f2) (w 0x1e7437b89731366 0x8742fe87a70f3e 0x14643c68af680f3 0x235203cc079078e)))) (q (q (q (w 0x11e403c85d3136e 0xa7c0d980c108ae 0x81c57581a50af2 0x2bfc02180110972) (w 0x21c002800d026a 0x21401883a10032 0x208200cc0350cd6 0x58446f40438146)) (q (w 0xd43358019008e 0x154402582468033 0x3400289930022 0x37a025c5a70b4a) (w 0x5843dd40798926 0xd400c82370062 0x21615d801c8033 0x67c01a80190cde))) (q (q (w 0x6401a882d0062 0x1bdc0c187a08033 0xd63ce89b30f4e 0x14a043c0070031) (w 0x22ba029c4af0b0e 0x28e043801d0cd2 0xc22052c1ad0031 0x2d649e81a10192)) (q (w 0x2de47582f31041 0x26205fc1471039 0x640aa87e1077e 0x1e9450880871202) (w 0x2fc3fe40998bfa 0x5543ee808b0156 0x276404c86690032 0x2d2045c0a300d6))))) (q (q (q (q (w 0x15e42fb86550bb6 0x26600c84b10cae 0x24cc41940a3853e 0x93c17c85790192) (w 0x12c40c181a1006a 0x120a01ac7a70dee 0x26405ac8a50f46 0x2d204cca9b0bfa)) (q (w 0x17f404c829f006a 0x6b400c8a9b02a6 0x2c00b40998032 0x6b2005c0150022) (w 0x22c04c8b230962 0x15441940118032 0x24cc2fa80ad0a26 0x12c451785d90b0a))) (q (q (w 0xf4c2b885b2802b 0x29400a831b0016 0x4401482b5042a 0x2642c280190822) (w 0x3c0ca40118116 0xfea00ac0130012 0x21c00c81670cba 0x21c23988b08053)) (q (w 0x70441140558022 0x2da045c65d0eee 0x1f8204cc909022a 0x13340aa894b0156) (w 0x15429e8019010e 0x208c05587e2814b 0x29432e814d02aa 0x6400880550a7a)))) (q (q (q (w 0x15627b826c8023 0x7433485390085 0x5340088327010e 0x70444840438032) (w 0x39203ac51500ea 0x4dc12085e5013e 0x121431283f10a0e 0x48c4fd87090096)) (q (w 0x114c10a80bb00ea 0x17dc21681a501aa 0xf640aa814d0962 0x17ec008801506aa) (w 0x10c043801902a6 0x12c02a83a08097 0x54008804306aa 0x291441040158032))) (q (q (w 0x9e448940439212 0x1974411880301a6 0x5340a980bb0086 0x5600a8019010e) (w 0x54c021c08d1001 0x7433485391296 0x21c0088327099a 0x28c01a404b8032)) (q (w 0xd62938019065a 0xd440b87a30381 0x12c407f8153029a 0x64008804b085a) (w 0x10b425880ff0ba6 0x6b400c80110096 0x10c4a540358032 0x640a98087099a)))))))) (q (q (q (q (q (q (q (w 0x54c01a814d0116 0x197447685270032 0x64043814d0132 0x56c34c4043806a) (w 0x5e4036837b059a 0x48c0aa85890b6e 0x5cc0bb84590242 0xcac18a804500a6)) (q (w 0x140c2a0809b0bf2 0x101c216804309ea 0xd43d6802907b2 0x5400880870032) (w 0x38c32484208023 0x17dc32a86570bb6 0x24007803c802b 0x2bfc40940198026))) (q (q (w 0x130c00a402991a2 0x42c0054035856e 0x10b400c847d08ee 0x5a00cc4b1147e) (w 0x260098009001e 0x2a007c0d31405 0x364005401387a6 0x44a005c585040e)) (q (w 0x15c1918145001a 0xaf40da400d804e 0x13200bc5f70772 0x642009c01304b6) (w 0x13740b5810d022e 0x10bc00080970962 0x13743e48012804f 0x4e21784b1004e)))) (q (q (q (w 0xa3a013c11f1029 0xf601f80eb08ca 0x51c462846707a9 0x145c01f8081004e) (w 0x9e2cc803d0b32 0x9e01386670109 0x4463843f1189 0x1fd2013c02703ae)) (q (w 0x1fda01ec8e1133a 0xf405788ed133a 0x422b84670176 0x2bc46f403d8bce) (w 0x40d780bb08ca 0x71a013c027007a 0x207a013c0270176 0x119c3ff8147148a))) (q (q (w 0x69201ec027119e 0x240608159079a 0x12e353800e8087 0x10c47f8aa1024e) (w 0x267457f8581103e 0x2ec3ff803d120e 0x9c467845708ce 0x9e01388cf011e)) (q (w 0x9c0038a9f1209 0x1ff201ec02702a6 0x2240098471019a 0x9c01e8457000e) (w 0xf52009c02702a6 0xc9c003808908e2 0x4c2cc803f02a6 0x3f2009c027007a))))) (q (q (q (q (w 0x250a013c3e907ce 0xf64cf89731446 0x2374550856102c5 0x237401e804a8087) (w 0x12a026c81f0097 0x2bfc40f80130166 0x166c47f866d120a 0x19442e404b919e)) (q (w 0x1f7c46e8aa10416 0x12c3ff814f0176 0xe4c445404b91fe 0x46432283ff0256) (w 0x8d437586b7135a 0x42427840538166 0xdd41b8868f0ed6 0x191439187390e6a))) (q (q (w 0x15601e86a702e2 0x58c0ce819703e5 0xd341c9807f0ad6 0x9d444c82ab00aa) (w 0x1264269834f00a6 0x1dfc3e086810ce2 0x207c06880cb0e5a 0x3cc3ef805d0296)) (q (w 0x1ee45a58a030982 0x5c401e86a70eae 0x23cc009862b11ba 0xc9c05985991126) (w 0x233c02587ff00be 0x46c04a8072807b 0x1adc4d685690ace 0x5c425986eb044e)))) (q (q (q (w 0x1304079805d11ba 0x87c3538b4b1406 0x4c01e890504f2 0xf63ff80b31126) (w 0x2ec00981470099 0x127c31f403d807a 0x23fa025c2790166 0x241400980bb0086)) (q (w 0x662021c03d000e 0x24099404d8012 0x156004813080a7 0xd5202bc00902bd) (w 0x2405e406d8012 0x1ce03280e88013 0xee2025c0d30095 0x34c20e807592e2))) (q (q (w 0x16c02888e880ff 0x24143ff804b00fe 0x207c1ec842d000e 0xf402f8043029a) (w 0xaa01ec03d02a6 0x276c202402b862a 0x84c21781928087 0xffc0138b308097)) (q (w 0x1a9c35589730e32 0x162013c06b0086 0x10e34786f70306 0x12e01e804b0871) (w 0x9bc4de89b101cd 0x34c4958209053e 0x55c00b4051843a 0xffc13783e3088a)))))) (q (q (q (q (q (w 0x1a944b9821f124e 0x2354079861f0d4e 0x403580bb0102 0x23aa00bc0010a76) (w 0x9a02cc8e70cda 0x17e1dd866d11ee 0x23bc01383291521 0x26cc1ff85bf00be)) (q (w 0x221c35386a512e6 0x2ec02c806b01e6 0x5c000853b0002 0x2bfc028880e802f) (w 0x22ac02480bb0be6 0xb7c3514017802e 0x60c05480d30052 0x9e00088c7043a))) (q (q (w 0x10bc02580170325 0x38200bc03d0026 0x2841fb402981ae 0x208406983b88097) (w 0x1a94336892711d6 0xd405d806b01e6 0x21405080010096 0x1662a487968097)) (q (w 0xf201ac0010069 0x504025c0170096 0x17c02c88b080bf 0x12c00b803d0002) (w 0x12602588ab0092 0x60c39c877903f9 0x15ec0eb804b8086 0x232446388cd11a6)))) (q (q (q (w 0x166000853b10fa 0x17e01e80170141 0x2a4069814d1045 0x197c05d821d0306) (w 0xaec03580010186 0x4c02c805f068a 0x201202cc03d0092 0x16445088b10072)) (q (w 0x9a02cc049002e 0x12401e806b03ae 0xb0c4c6402780b2 0x4258801b002a) (w 0x5401388a0802b 0xf400b804900b2 0xb446b804a802b 0x23b416388e0802f))) (q (q (w 0xe40e688c68037 0x6c333865f068a 0x7401e84310002 0x3a00dc015064e) (w 0x205c0b88a350d96 0x14440a400f91aa 0xa240e140278176 0x4007802709c2)) (q (w 0x187c101861f0bce 0x7421885f3005e 0x61a007c62b064e 0xc9c00e80010cda) (w 0xc0d8400f801e 0xe21880010356 0x54c40a807f0fe9 0x9e46a88c5029a))))) (q (q (q (q (w 0x54c376839d0fed 0x5c401188c70176 0xd1401385610a5e 0xc9c00e80010006) (w 0xf400a801b001e 0x404088d48007 0x1ce42be8028801f 0x2ec02180170152)) (q (w 0x87446b88e100d6 0x14a40408183005a 0x4c2cc803f001e 0x10aa009c03d0006) (w 0x6dc2ed8625001a 0x259c01a8203056e 0x40a380090986 0x32406984190be6))) (q (q (w 0x2405d80a88013 0xfc035821d0306 0x166401f800f0b32 0x1bc01e80030026) (w 0xe0018599007a 0xc45f812f1209 0x241421b816e8013 0x22fc1f2821d0062)) (q (w 0xc400488cf0006 0x2c8a004c003117e 0x3615b804d098a 0x200a007c0071209) (w 0x5d2009c7fd0cce 0x240a00ac0090006 0x240200bc66107ee 0x242200bc0170cce)))) (q (q (q (w 0xc3c00980170472 0x262c45840138006 0x273406d8090802f 0x8e4c588c68037) (w 0x22ca009c0150025 0x4c46688d30162 0x401140138006 0x9e001822c8047)) (q (w 0x24aa014c23911d5 0x36c00d80370cea 0xa429082ff0166 0x9c00980090002) (w 0x8e44804013802a 0x4e00a80270026 0x24000898b0fed 0x4e00980030fe2))) (q (q (w 0x1fbc0018239113d 0x4e0098015115e 0x4c45080231165 0x8ca009c0090006) (w 0x22f4004800300d2 0x117a00ac0470006 0x4e00a8013064e 0x36c023807508d1)) (q (w 0x1fcc00088c7043a 0x2400180131166 0xee40a6826a8027 0x2cc31f86e3124e) (w 0x230413c8001116e 0x56004800300d2 0x133400480070689 0x1b1c452401b8026))))))) (q (q (q (q (q (q (w 0x1bac49386ad0772 0x2cc06d863f0dc6 0x9e40048001002a 0x22d2009c0130036) (w 0x400188b70816 0xc9c00e82390012 0x3ea009c01b0026 0x20040ec80158816)) (q (w 0x1fdc00187f1073e 0x1fe43f580090002 0x2302009c0130ffa 0xc00dc04700d2) (w 0x5c47640238012 0x8c001822e802f 0x52014c48b004f 0x231c43e88c903ae))) (q (q (w 0x2400080270052 0x122c45e40158046 0x5600a88cd0006 0x4e00a81530025) (w 0x2400985990065 0x238c0fc40038006 0x542458002802b 0x262c00480010006)) (q (w 0x1664004803f0006 0x205a001c0110026 0xdca004c7f7028e 0x4e127824b02fe) (w 0x4c15082a50db1 0x4e01683590da2 0x3743b881cb0aad 0xb4387867b07da)))) (q (q (q (w 0x170c3a9401581b6 0xbfc0c183a30b82 0x9e49389368047 0x40a014c00301e9) (w 0xc041402f8006 0xd600181108067 0x4f201bc0030249 0xc0cf40398006)) (q (w 0x10e00181be807b 0xa02024c00303a5 0xc0fb404b8006 0x96001802480a3) (w 0x6e202cc00300cd 0x262c45640038006 0xf7444d405f917e 0x27cc32787df0af2))) (q (q (w 0x9a44f086a50f7a 0x36c15484a312c6 0x1a61a2890480cf 0x472037c05111d1) (w 0x1ca00dc3fb0036 0x1d2c3ef80770dca 0x1d6069815302aa 0x22ca03bc19b0d9d)) (q (w 0xf4467407f807a 0x24c12740818022 0x109421080c905f2 0xbf459640838306) (w 0x1840b6846108de 0x7c106888701f2 0x21f4462878f05d2 0x1ac0c187f31192))))) (q (q (q (q (w 0x1860c1813a803f 0x446381471026 0xf4040803f00d6 0x221c238801e810b) (w 0x1fcc46282e900d6 0x231c01f80850f1e 0x7e0408001007a 0x401280490a91)) (q (w 0x166401980258be6 0x7e03f8081003e 0x7a01cc03902f1 0x27400f40418082) (w 0x52401f40498082 0x1244678001118e 0x7c02088c501b6 0x104058801e8083))) (q (q (w 0x4402888dc803f 0x7a020c8b5003e 0x2160208049887a 0x2354020898b007d) (w 0x10604288dd0002 0x1334008800700d1 0x13c1224085803e 0x1f7a027c72b00aa)) (q (w 0x1bd4356807302aa 0x34c0a9874b1376 0x1c202ac14d103e 0x3a424387df0d52) (w 0x13c038c36f02aa 0xc54022824300b6 0x15403781010056 0x207c23880d30552)))) (q (q (q (w 0x54c0a687ff0e96 0x7c193842d07b2 0x1da02ac8f3005a 0x6f419985c3071e) (w 0x1aac4b989270e32 0x22240c086a70d4a 0x1ac09d80f100c2 0x22b440f82e901a6)) (q (w 0x44020808500aa 0x221a02ac01f029a 0x14402a406185d2 0x11c40304055803e) (w 0x7a030c7ff0e96 0x11c4038407782a6 0xbdc02d804f0e96 0x10b401580450656))) (q (q (w 0x14d428e88ad00de 0x145400f80d30552 0x1ffc40f889311e6 0x4400f8077029a) (w 0xae02a8041010a 0x145401580370691 0x2042015c01f00aa 0x1dc3f88085042e)) (q (w 0xae00f814d0056 0x7c008805111fd 0x124015c02b117a 0x23a43168100808b) (w 0x60c2e087310eca 0x19c228843b04d2 0x207c25182a907ca 0x241430a802b0082)))))) (q (q (q (q (q (w 0x534022801f000e 0xe40174007803e 0xe63c580f0805f 0xe43cd805d03d5) (w 0x10ec10d8042808b 0x29c3d1800900b2 0x44c581bb00fa 0xac003803f0082)) (q (w 0xac0f7801e800f 0x36c0a44009800e 0x2400088e7003a 0x1e020802b000e) (w 0x1e003865f0109 0x5f447482f90351 0x124c03c88fb0c82 0xa7c5544009923a))) (q (q (w 0x1a9403c826902fa 0x24542c280f105f2 0x17c40f88e90926 0xf200fc40704d6) (w 0x148c03d402b9316 0x23b2020caa10a5e 0xae00388d30056 0x25fc4dd830507bd)) (q (w 0xa7c04140438a3a 0x13ba024c6571266 0x11415287750f0e 0x1f9424980430e82) (w 0x14744bf830501b6 0x2e400a4043800e 0x249c48e85bd040a 0x19435283ef14fa)))) (q (q (q (w 0x5606d83e5122e 0x1ca022c01111b9 0x15e43ef80270d4a 0x207c024815501a6) (w 0x640a684b10e96 0x22fc04085f7085a 0x114270851d0306 0x166401f8011120e)) (q (w 0x207a00cc007064e 0x119402180150cb6 0x444798183005a 0xf9428e80c7008e) (w 0xfc00c804509c2 0x233a00ac3270b32 0xfc008801502a6 0x7fa013c3270b32))) (q (q (w 0x233c013802d876a 0x101c02380db002a 0x166401f80110032 0x444834015864e) (w 0xc9c2cc803f0033 0x119414d4027800e 0x16d424980090036 0x207c00588cf0102)) (q (w 0x1b402985850a82 0x44474800d009a 0x166401f8015004e 0x1c00c4009864e) (w 0x240bd801c8017 0x4404088cf064e 0x10403a8950801b 0x60c1938009003a))))) (q (q (q (q (w 0x56008800d099a 0xba00cc1530019 0x176c0028a65052a 0x53412a89f90bc6) (w 0x12c40318153062a 0x4a002c5f5085a 0x12740b68511124e 0x69c35386a50942)) (q (w 0x19410589f30072 0xb2009c0db0082 0x1401080db0032 0x54474800d001e) (w 0x234a002c00b0022 0x1c461803d00a2 0xe94012807e8017 0xcc01b80090016))) (q (q (w 0xc41fb400d800a 0x341938009003a 0x1ddc4658802802b 0x36c00a88d302a6) (w 0x1c006804707ca 0x7433688c4802b 0x3402383270012 0xcc01b8015074a)) (q (w 0x19b40234019800a 0x232400987d48037 0x2400e80190036 0xe940068047064e) (w 0x140198037002a 0xc9c004845e8027 0x7a4004c00d008e 0x962009c14f0026)))) (q (q (q (w 0xe9406d80130012 0xcc0068047002a 0x241a002c005006e 0x14d401e80010076) (w 0x238445888d30056 0x7a004c007000a 0x185c47f83bd0cb6 0x11c1f2866d08ca)) (q (w 0x204174853500d6 0x1402288ad119e 0x2a2006c0090022 0xa406980a70436) (w 0xcc02c81e9006a 0xba410681690306 0x166401f806b118e 0x2314000804b0a92))) (q (q (w 0xc21a8407007a 0x14004800d006e 0x1fcc3c782d68027 0x231403482e90026) (w 0x101c01f803d00d6 0x152421a859900ae 0xdc019804b0006 0x24008800d0002)) (q (w 0x1840a98003800a 0x22b40358003001e 0x2602280050022 0x400280170015) (w 0x1fda003c0070012 0x8640a9802300fa 0x14542a48599007e 0x1c0a6804b04d6))))))))) (w 0xc004800100a2 0xa 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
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
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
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
  intro h12 h20 h27 h28 h32 h42 h44 h58 h59 h64 h80 h96 h106 h114
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u16 := (R u80 Z777 80)
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2755178 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z3959,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1180,(R (R (R u42 Z2141 42) u44 44) u58 58),Z3092⟩,⟨⟨(R Z323 u5 5),(R Z4087 u114 114),(R Z323 u5 5),(R Z323 u5 5)⟩,(R u96 Z1527 96),Z2375,Z3325⟩,⟨⟨(R Z640 u5 5),Z4163,(R Z640 u5 5),(R Z640 u5 5)⟩,Z1774,Z2626,Z3609⟩,⟨(R u27 (R u20 Z944 20) 27),(R u101 Z1933 101),Z2829,Z3817⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3979,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u57 (R u27 Z1248 27) 57),Z2217,(R u121 Z3137 121)⟩,⟨⟨(R u65 Z449 65),Z4105,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u27 Z1565 27),Z2400,Z3399⟩,⟨(R u80 Z701 80),Z1813,Z2653,Z3663⟩,⟨(R (R u20 Z1011 20) u28 28),(R u101 Z1986 101),(R u64 Z2874 64),Z3861⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4004,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1340,(R u37 Z2284 37),(R Z3210 u128 128)⟩,⟨⟨(R u42 Z479 42),Z4131,(R u42 Z479 42),(R u42 Z479 42)⟩,(R u96 Z1637 96),Z2426,Z3491⟩,⟨(R u80 Z760 80),Z1865,Z2679,Z3721⟩,⟨(R u85 Z1069 85),Z2031,(R u57 Z2927 57),Z3889⟩⟩,⟨⟨⟨(R u20 (R u12 Z155 12) 20),Z4040,(R u20 (R u12 Z155 12) 20),(R u20 (R u12 Z155 12) 20)⟩,Z1470,(R u42 Z2336 42),(R u64 Z3267 64)⟩,⟨⟨(R u27 Z532 27),(R Z4147 u114 114),(R u27 Z532 27),(R u27 Z532 27)⟩,(R u101 (R u65 Z1704 65) 101),(R u57 Z2490 57),Z3548⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1892 101),Z2764,Z3764⟩,⟨(R u85 Z1112 85),Z2060,(R u121 Z2943 121),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3964,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u20 Z1195 20),Z2188,(R Z3100 u128 128)⟩,⟨⟨Z360,Z4091,Z360,Z360⟩,Z1536,Z2383,Z3334⟩,⟨⟨Z650,Z4167,Z650,Z650⟩,Z1785,Z2641,Z3632⟩,⟨(R u27 Z956 27),(R u101 Z1939 101),Z2839,Z3825⟩⟩,⟨⟨⟨Z61,Z3989,Z61,Z61⟩,(R Z1282 u91 91),Z2221,(R u121 Z3150 121)⟩,⟨⟨(R u12 Z460 12),Z4109,(R u12 Z460 12),(R u12 Z460 12)⟩,(R u27 Z1572 27),Z2409,Z3434⟩,⟨Z724,Z1819,(R u20 Z2657 20),Z3670⟩,⟨(R u21 Z1046 21),(R u101 Z1997 101),Z2889,Z3866⟩⟩,⟨⟨⟨Z113,Z4008,Z113,Z113⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),Z2299,(R u64 Z3221 64)⟩,⟨⟨Z512,Z4135,Z512,Z512⟩,(R u96 (R u80 Z1644 80) 96),Z2432,Z3512⟩,⟨(R u80 Z807 80),Z1869,(R (R Z2696 u84 84) u114 114),Z3739⟩,⟨(R u21 Z1077 21),Z2044,(R u121 Z2931 121),Z3899⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4044,(R u20 Z160 20),(R u20 Z160 20)⟩,(R u85 Z1490 85),Z2344,(R u64 Z3275 64)⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4151,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,(R u42 Z1726 42),Z2557,Z3568⟩,⟨Z883,(R u101 Z1898 101),Z2771,Z3778⟩,⟨(R u21 Z1131 21),(R u57 (R u42 Z2074 42) 57),(R u121 Z2976 121),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3971,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u96 Z1217 96),(R (R Z2195 u44 44) u59 59),(R Z3104 u128 128)⟩,⟨⟨(R u1 Z408 1),Z4096,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u96 Z1540 96),Z2388,Z3341⟩,⟨(R Z668 u69 69),Z1796,Z2645,Z3651⟩,⟨(R u20 Z992 20),(R u37 Z1960 37),Z2849,Z3835⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3994,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R Z1312 u28 28) u58 58),Z2257,Z3192⟩,⟨⟨(R u12 Z470 12),Z4113,(R u12 Z470 12),(R u12 Z470 12)⟩,(R u96 Z1583 96),Z2414,Z3446⟩,⟨(R Z746 u16 16),Z1841,Z2661,Z3707⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2016,(R Z2907 u128 128),Z3876⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4012,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R u27 Z1367 27) u59 59),(R u101 Z2320 101),(R Z3258 u128 128)⟩,⟨⟨(R u12 Z517 12),Z4139,(R u12 Z517 12),(R u12 Z517 12)⟩,Z1659,(R u64 Z2449 64),Z3519⟩,⟨(R u80 Z818 80),(R u37 Z1876 37),(R u37 (R u21 Z2716 21) 37),Z3756⟩,⟨(R u21 Z1085 21),Z2049,(R u121 Z2935 121),Z3906⟩⟩,⟨⟨⟨Z261,Z4048,Z261,Z261⟩,Z1506,(R u42 Z2348 42),(R u64 (R Z3286 u32 32) 64)⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z4155,(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,(R u42 Z1732 42),(R Z2566 u58 58),Z3574⟩,⟨(R u20 Z898 20),(R u37 Z1906 37),Z2795,Z3784⟩,⟨(R u21 Z1144 21),(R u121 Z2102 121),(R u121 Z3027 121),Z3951⟩⟩⟩,⟨⟨⟨⟨Z35,Z3975,Z35,Z35⟩,(R Z1231 u84 84),Z2201,(R u57 Z3112 57)⟩,⟨⟨(R u65 Z434 65),Z4100,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1545,Z2392,Z3384⟩,⟨(R Z694 u16 16),Z1801,Z2649,Z3656⟩,⟨(R u20 Z1001 20),(R u37 Z1970 37),Z2859,Z3841⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4000,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1336,(R (R Z2273 u76 76) u106 106),(R Z3206 u128 128)⟩,⟨⟨(R u42 (R u12 Z474 12) 42),Z4127,(R u42 (R u12 Z474 12) 42),(R u42 (R u12 Z474 12) 42)⟩,Z1595,Z2420,Z3460⟩,⟨(R u80 Z753 80),Z1845,(R u20 Z2665 20),Z3715⟩,⟨(R u85 Z1064 85),Z2026,(R u57 Z2923 57),Z3882⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4016,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1449 21),(R u42 Z2330 42),(R Z3262 u128 128)⟩,⟨⟨(R u12 Z521 12),(R Z4143 u114 114),(R u12 Z521 12),(R u12 Z521 12)⟩,(R u37 (R u1 Z1678 1) 37),(R u80 Z2474 80),Z3525⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 (R Z1888 u5 5) 37),(R u101 (R u85 Z2742 85) 101),Z3760⟩,⟨(R u85 Z1107 85),Z2054,(R u121 Z2939 121),Z3911⟩⟩,⟨⟨⟨Z308,Z4083,Z308,Z308⟩,Z1519,Z2365,Z3319⟩,⟨⟨Z622,Z4159,Z622,Z622⟩,Z1765,(R Z2616 u59 59),Z3589⟩,⟨(R (R Z932 u84 84) u114 114),(R u37 Z1911 37),Z2806,Z3792⟩,⟨(R u85 Z1166 85),(R u42 Z2135 42),(R u121 Z3039 121),Z3955⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3960,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1182,(R (R u42 Z2142 42) u58 58),Z3093⟩,⟨⟨(R Z326 u5 5),(R Z4088 u114 114),(R Z326 u5 5),(R Z326 u5 5)⟩,(R u96 Z1529 96),(R Z2377 u106 106),Z3327⟩,⟨⟨(R Z642 u5 5),Z4164,(R Z642 u5 5),(R Z642 u5 5)⟩,Z1775,Z2630,Z3610⟩,⟨(R u27 (R u20 Z945 20) 27),(R u101 Z1934 101),Z2830,Z3820⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3980,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u57 (R u27 Z1251 27) 57),Z2218,(R u121 Z3138 121)⟩,⟨⟨(R u65 Z450 65),(R Z4106 u114 114),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u27 Z1566 27),Z2401,Z3401⟩,⟨Z704,Z1814,(R u20 Z2654 20),Z3665⟩,⟨(R (R u20 Z1013 20) u28 28),(R u101 Z1987 101),Z2882,Z3862⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4005,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u27 Z1352 27),(R u37 Z2287 37),Z3211⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4132,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,(R u96 (R u80 Z1638 80) 96),Z2427,Z3495⟩,⟨Z762,Z1866,Z2681,Z3722⟩,⟨(R u85 Z1073 85),Z2034,(R u57 Z2928 57),Z3896⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4041,(R u12 Z156 12),(R u12 Z156 12)⟩,(R u85 Z1475 85),(R u42 Z2340 42),(R u64 Z3269 64)⟩,⟨⟨Z556,Z4148,Z556,Z556⟩,Z1712,Z2511,Z3563⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1894 101),Z2765,Z3774⟩,⟨Z1128,Z2064,(R u121 Z2944 121),Z3917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3967,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u20 Z1201 20),(R (R Z2191 u44 44) u59 59),(R Z3101 u128 128)⟩,⟨⟨(R Z374 u16 16),Z4092,(R Z374 u16 16),(R Z374 u16 16)⟩,(R u96 Z1537 96),Z2385,Z3335⟩,⟨Z656,Z1787,Z2642,Z3635⟩,⟨(R (R Z983 u84 84) u91 91),(R u101 Z1940 101),Z2840,Z3826⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3991,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1288,Z2222,Z3158⟩,⟨⟨(R u12 Z462 12),Z4110,(R u12 Z462 12),(R u12 Z462 12)⟩,Z1573,Z2411,Z3436⟩,⟨Z736,Z1822,Z2658,Z3689⟩,⟨(R u21 Z1048 21),(R u101 Z1998 101),Z2891,Z3868⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4009,(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R (R u27 Z1364 27) u28 28) u59 59),(R u101 Z2304 101),Z3227⟩,⟨⟨(R u12 Z513 12),Z4136,(R u12 Z513 12),(R u12 Z513 12)⟩,(R u96 (R u80 Z1646 80) 96),Z2434,Z3514⟩,⟨(R u96 (R u80 Z811 80) 96),Z1870,(R (R Z2697 u84 84) u114 114),Z3746⟩,⟨(R u21 Z1078 21),Z2045,(R u121 Z2932 121),Z3901⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),Z4045,(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,(R u85 Z1493 85),Z2345,(R u64 Z3276 64)⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z4152,(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,(R u42 Z1727 42),(R Z2562 u58 58),Z3569⟩,⟨(R u20 Z894 20),(R u101 Z1901 101),Z2777,Z3780⟩,⟨(R u21 Z1132 21),(R u57 Z2076 57),(R u121 Z2979 121),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3972,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u96 Z1222 96),(R Z2196 u59 59),Z3105⟩,⟨⟨(R u1 Z420 1),Z4097,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u96 Z1541 96),Z2389,Z3347⟩,⟨(R Z669 u69 69),Z1797,Z2646,Z3652⟩,⟨(R u20 Z993 20),(R u37 Z1961 37),Z2850,Z3837⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3997,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1313 u58 58),Z2266,Z3194⟩,⟨⟨(R u12 Z471 12),Z4124,(R u12 Z471 12),(R u12 Z471 12)⟩,(R u96 Z1587 96),Z2415,Z3447⟩,⟨(R Z747 u16 16),(R Z1842 u44 44),(R u20 Z2662 20),Z3708⟩,⟨(R u85 Z1060 85),Z2020,(R Z2909 u128 128),Z3879⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4013,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u96 Z1433 96),(R u101 Z2322 101),(R Z3259 u128 128)⟩,⟨⟨(R u27 (R u12 Z518 12) 27),Z4140,(R u27 (R u12 Z518 12) 27),(R u27 (R u12 Z518 12) 27)⟩,(R u37 (R u1 Z1666 1) 37),(R (R Z2457 u16 16) u44 44),Z3521⟩,⟨(R u96 (R u80 Z819 80) 96),(R u37 Z1879 37),(R u37 (R u21 Z2719 21) 37),Z3757⟩,⟨(R u21 Z1086 21),Z2051,(R u121 Z2936 121),Z3908⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4049,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1507,Z2353,(R u64 (R Z3288 u32 32) 64)⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),Z4156,(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,Z1735,(R Z2567 u58 58),Z3577⟩,⟨(R u20 Z899 20),(R u37 Z1907 37),Z2799,Z3786⟩,⟨Z1154,(R u121 Z2106 121),(R u121 Z3028 121),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3976,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1235,Z2203,(R u57 Z3117 57)⟩,⟨⟨(R u65 Z437 65),Z4101,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1546,Z2394,Z3385⟩,⟨(R Z697 u16 16),Z1808,Z2650,Z3658⟩,⟨(R u20 Z1005 20),(R u37 Z1972 37),(R u64 Z2861 64),Z3854⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4001 u114 114),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1337,(R (R Z2275 u76 76) u106 106),(R Z3207 u128 128)⟩,⟨⟨(R u42 (R u12 Z475 12) 42),Z4128,(R u42 (R u12 Z475 12) 42),(R u42 (R u12 Z475 12) 42)⟩,Z1599,Z2421,Z3463⟩,⟨(R u80 Z755 80),Z1849,(R u20 Z2666 20),Z3716⟩,⟨(R u85 Z1065 85),Z2028,(R u57 Z2924 57),Z3883⟩⟩,⟨⟨⟨Z141,Z4036,Z141,Z141⟩,(R u21 Z1452 21),Z2332,Z3263⟩,⟨⟨(R u27 (R u12 Z522 12) 27),(R Z4144 u114 114),(R u27 (R u12 Z522 12) 27),(R u27 (R u12 Z522 12) 27)⟩,(R u101 (R u65 Z1692 65) 101),(R u80 Z2479 80),Z3538⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1889 101),(R u101 (R u85 Z2745 85) 101),Z3761⟩,⟨(R u85 Z1108 85),Z2056,(R u121 Z2940 121),Z3913⟩⟩,⟨⟨⟨Z309,Z4084,Z309,Z309⟩,Z1520,Z2369,Z3321⟩,⟨⟨Z631,Z4160,Z631,Z631⟩,Z1770,(R Z2618 u59 59),Z3602⟩,⟨(R (R Z933 u84 84) u114 114),(R u37 Z1913 37),Z2811,Z3810⟩,⟨(R u85 Z1167 85),(R (R (R u42 Z2138 42) u44 44) u58 58),Z3052,Z3956⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3961,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u20 Z1188 20),(R (R (R u42 Z2143 42) u44 44) u58 58),Z3098⟩,⟨⟨Z346,Z4089,Z346,Z346⟩,(R u96 Z1530 96),(R Z2380 u106 106),Z3328⟩,⟨⟨(R Z644 u5 5),Z4165,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1782,Z2636,Z3613⟩,⟨(R u20 Z946 20),(R u101 Z1936 101),Z2837,Z3823⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3983,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u121 Z1268 121),Z2219,(R u121 Z3143 121)⟩,⟨⟨Z455,Z4107,Z455,Z455⟩,(R u27 Z1570 27),Z2406,Z3432⟩,⟨(R u80 Z710 80),Z1815,Z2655,Z3666⟩,⟨(R (R u20 Z1014 20) u28 28),(R u101 Z1995 101),Z2886,Z3863⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4006,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u27 Z1355 27),(R u37 Z2291 37),(R u64 Z3219 64)⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4133 u114 114),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,(R u96 (R u80 Z1640 80) 96),Z2428,Z3508⟩,⟨Z776,Z1867,Z2690,Z3724⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2042,(R (R (R u57 Z2929 57) u58 58) u59 59),Z3897⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),(R Z4042 u114 114),(R u20 (R u12 Z158 12) 20),(R u20 (R u12 Z158 12) 20)⟩,(R u85 Z1481 85),(R u42 Z2341 42),(R u64 Z3270 64)⟩,⟨⟨(R (R Z559 u76 76) u91 91),Z4149,(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,(R u42 Z1723 42),(R Z2537 u114 114),Z3564⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1895 101),Z2766,Z3775⟩,⟨Z1129,(R u57 (R u42 Z2067 42) 57),(R u121 Z2945 121),Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3968,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1206 u32 32),(R (R Z2193 u44 44) u59 59),Z3102⟩,⟨⟨(R Z375 u16 16),Z4093,(R Z375 u16 16),(R Z375 u16 16)⟩,(R u96 Z1538 96),Z2386,Z3337⟩,⟨(R Z665 u69 69),Z1788,Z2643,Z3644⟩,⟨(R (R Z986 u84 84) u91 91),Z1958,Z2841,Z3830⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3992,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R Z1310 u28 28) u58 58),Z2254,(R u64 Z3172 64)⟩,⟨⟨(R u42 (R u12 Z463 12) 42),Z4111,(R u42 (R u12 Z463 12) 42),(R u42 (R u12 Z463 12) 42)⟩,(R Z1577 u32 32),Z2412,Z3437⟩,⟨Z740,(R Z1839 u44 44),Z2659,Z3691⟩,⟨(R u21 Z1049 21),Z2009,Z2897,Z3874⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4010,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R (R u27 Z1365 27) u28 28) u59 59),(R u101 Z2311 101),Z3231⟩,⟨⟨(R u27 (R u12 Z515 12) 27),Z4137,(R u27 (R u12 Z515 12) 27),(R u27 (R u12 Z515 12) 27)⟩,(R u96 (R u80 Z1649 80) 96),Z2435,Z3515⟩,⟨(R u96 (R u80 Z813 80) 96),(R u37 Z1873 37),Z2700,Z3752⟩,⟨(R u21 Z1080 21),Z2046,(R u121 Z2933 121),Z3904⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4046,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,Z1496,(R u42 Z2346 42),(R u64 Z3278 64)⟩,⟨⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),Z4153,(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,Z1728,(R Z2563 u58 58),Z3570⟩,⟨(R u20 Z896 20),(R u101 (R Z1904 u69 69) 101),Z2793,Z3782⟩,⟨(R u21 Z1133 21),(R u57 Z2080 57),(R (R Z2998 u106 106) u114 114),Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3973 u114 114),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u96 Z1223 96),Z2197,(R u57 Z3106 57)⟩,⟨⟨(R u1 Z421 1),Z4098,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u96 Z1542 96),Z2390,Z3372⟩,⟨(R Z670 u69 69),Z1799,Z2647,Z3653⟩,⟨(R u20 Z995 20),(R u37 Z1962 37),Z2853,Z3839⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3998,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z1314 u28 28) u58 58),(R (R Z2271 u76 76) u106 106),Z3201⟩,⟨⟨(R u42 (R u12 Z472 12) 42),(R Z4125 u114 114),(R u42 (R u12 Z472 12) 42),(R u42 (R u12 Z472 12) 42)⟩,(R u96 Z1588 96),Z2416,Z3454⟩,⟨(R Z749 u16 16),(R Z1843 u44 44),(R u20 Z2663 20),Z3712⟩,⟨(R u85 Z1061 85),Z2022,(R Z2910 u128 128),Z3880⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4014,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R (R Z1444 u76 76) u84 84) u91 91),Z2325,(R Z3260 u128 128)⟩,⟨⟨(R u12 Z519 12),(R Z4141 u114 114),(R u12 Z519 12),(R u12 Z519 12)⟩,(R u37 (R u1 Z1672 1) 37),(R u80 Z2465 80),Z3522⟩,⟨(R u96 (R u80 Z823 80) 96),(R u37 Z1880 37),(R u37 (R u21 Z2720 21) 37),Z3758⟩,⟨(R u85 Z1103 85),Z2052,(R u121 Z2937 121),Z3909⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4079,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1517,Z2358,Z3317⟩,⟨⟨Z618,Z4157,Z618,Z618⟩,(R (R Z1762 u106 106) u114 114),Z2594,Z3578⟩,⟨Z903,(R u37 Z1908 37),(R Z2802 u114 114),Z3789⟩,⟨(R u85 Z1156 85),(R u42 Z2122 42),(R u121 Z3036 121),(R Z3953 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3977,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u57 (R u27 Z1239 27) 57),Z2205,(R u57 Z3124 57)⟩,⟨⟨(R u65 Z443 65),Z4102,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1551,Z2395,Z3388⟩,⟨(R u80 Z698 80),Z1809,(R u20 Z2651 20),Z3660⟩,⟨(R u20 Z1008 20),(R u37 Z1973 37),Z2863,Z3858⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4002 u114 114),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1338,Z2276,(R Z3208 u128 128)⟩,⟨⟨Z476,Z4129,Z476,Z476⟩,(R Z1605 u91 91),Z2424,Z3465⟩,⟨(R u80 Z756 80),Z1851,(R u20 Z2667 20),Z3718⟩,⟨(R u85 Z1066 85),Z2029,(R u57 Z2925 57),Z3885⟩⟩,⟨⟨⟨(R u20 (R u12 Z149 12) 20),Z4037,(R u20 (R u12 Z149 12) 20),(R u20 (R u12 Z149 12) 20)⟩,(R u21 Z1462 21),Z2333,(R u64 Z3265 64)⟩,⟨⟨(R u27 Z528 27),(R Z4145 u114 114),(R u27 Z528 27),(R u27 Z528 27)⟩,(R u101 (R u65 Z1698 65) 101),(R Z2482 u128 128),Z3545⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1890 101),(R u101 (R u85 Z2746 85) 101),Z3762⟩,⟨(R u85 Z1109 85),Z2057,(R u121 Z2941 121),Z3914⟩⟩,⟨⟨⟨Z318,Z4085,Z318,Z318⟩,(R Z1524 u32 32),Z2370,Z3322⟩,⟨⟨Z634,Z4161,Z634,Z634⟩,Z1771,(R Z2619 u59 59),Z3604⟩,⟨Z936,(R u37 Z1915 37),Z2823,Z3811⟩,⟨(R u85 Z1168 85),(R (R u42 Z2139 42) u44 44),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),Z3957⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3962,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u20 Z1194 20),Z2170,(R Z3099 u128 128)⟩,⟨⟨(R Z348 u69 69),Z4090,(R Z348 u69 69),(R Z348 u69 69)⟩,Z1533,Z2382,Z3331⟩,⟨⟨Z648,Z4166,Z648,Z648⟩,Z1784,Z2639,Z3620⟩,⟨(R u27 Z954 27),(R u101 Z1937 101),Z2838,Z3824⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3984,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u121 Z1271 121),Z2220,(R u121 Z3144 121)⟩,⟨⟨Z459,Z4108,Z459,Z459⟩,(R u27 Z1571 27),Z2408,Z3433⟩,⟨Z722,Z1818,(R u20 Z2656 20),Z3668⟩,⟨(R (R u20 Z1015 20) u28 28),(R u101 Z1996 101),Z2888,Z3864⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4007,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u27 Z1358 27),(R u37 Z2296 37),(R u64 Z3220 64)⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4134,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,(R u96 Z1643 96),Z2430,Z3509⟩,⟨(R u96 (R u80 Z806 80) 96),Z1868,(R (R Z2695 u84 84) u114 114),Z3735⟩,⟨Z1076,Z2043,(R u121 Z2930 121),Z3898⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4043,(R u12 Z159 12),(R u12 Z159 12)⟩,(R u85 Z1487 85),(R u42 Z2342 42),(R u64 Z3272 64)⟩,⟨⟨(R u12 Z567 12),Z4150,(R u12 Z567 12),(R u12 Z567 12)⟩,Z1724,Z2551,Z3566⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1896 101),Z2770,Z3776⟩,⟨(R u21 Z1130 21),(R u57 (R u42 Z2070 42) 57),(R u121 Z2973 121),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3969,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u96 Z1216 96),(R (R Z2194 u44 44) u59 59),(R Z3103 u128 128)⟩,⟨⟨Z402,Z4095,Z402,Z402⟩,(R u96 Z1539 96),Z2387,Z3339⟩,⟨(R Z666 u69 69),Z1791,Z2644,Z3645⟩,⟨(R u20 Z990 20),(R u37 Z1959 37),Z2842,Z3833⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3993,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R Z1311 u28 28) u58 58),Z2255,(R Z3183 u58 58)⟩,⟨⟨(R u42 Z469 42),Z4112,(R u42 Z469 42),(R u42 Z469 42)⟩,(R u96 Z1582 96),Z2413,Z3439⟩,⟨Z743,(R Z1840 u44 44),(R u20 Z2660 20),Z3696⟩,⟨(R u21 Z1052 21),Z2011,(R Z2906 u128 128),Z3875⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4011,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R (R u27 Z1366 27) u28 28) u59 59),(R u101 Z2317 101),(R Z3237 u59 59)⟩,⟨⟨(R u12 Z516 12),Z4138,(R u12 Z516 12),(R u12 Z516 12)⟩,(R (R u96 Z1654 96) u128 128),(R u64 Z2443 64),Z3517⟩,⟨(R u96 (R u80 Z817 80) 96),(R u37 Z1875 37),(R u37 (R u21 Z2710 21) 37),Z3754⟩,⟨(R u21 Z1081 21),Z2048,(R u121 Z2934 121),Z3905⟩⟩,⟨⟨⟨Z259,Z4047,Z259,Z259⟩,Z1500,(R u42 Z2347 42),(R u64 Z3281 64)⟩,⟨⟨(R (R (R u12 Z589 12) u28 28) u44 44),Z4154,(R (R (R u12 Z589 12) u28 28) u44 44),(R (R (R u12 Z589 12) u28 28) u44 44)⟩,(R u42 Z1729 42),(R Z2565 u58 58),Z3572⟩,⟨(R u20 Z897 20),Z1905,Z2794,Z3783⟩,⟨(R u21 Z1140 21),(R u57 Z2083 57),(R u121 Z3026 121),Z3949⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3974,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u96 Z1228 96),Z2198,(R u57 Z3111 57)⟩,⟨⟨Z429,Z4099,Z429,Z429⟩,Z1544,Z2391,Z3375⟩,⟨Z671,Z1800,Z2648,Z3654⟩,⟨(R u20 Z999 20),(R u37 Z1969 37),Z2855,Z3840⟩⟩,⟨⟨⟨Z87,Z3999,Z87,Z87⟩,Z1335,(R (R Z2272 u76 76) u106 106),(R Z3205 u128 128)⟩,⟨⟨(R u12 Z473 12),Z4126,(R u12 Z473 12),(R u12 Z473 12)⟩,(R u96 Z1589 96),Z2418,Z3456⟩,⟨(R u80 Z751 80),(R Z1844 u44 44),Z2664,Z3713⟩,⟨(R u85 Z1062 85),Z2023,(R Z2911 u128 128),Z3881⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4015,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1447,Z2329,(R Z3261 u128 128)⟩,⟨⟨(R u27 (R u12 Z520 12) 27),(R Z4142 u114 114),(R u27 (R u12 Z520 12) 27),(R u27 (R u12 Z520 12) 27)⟩,(R u37 (R u1 Z1677 1) 37),(R u80 Z2468 80),Z3524⟩,⟨Z830,(R u37 Z1885 37),(R u101 (R u85 Z2736 85) 101),Z3759⟩,⟨(R u85 Z1106 85),Z2053,(R u121 Z2938 121),(R Z3910 u114 114)⟩⟩,⟨⟨⟨Z305,Z4080,Z305,Z305⟩,Z1518,Z2359,Z3318⟩,⟨⟨Z621,Z4158,Z621,Z621⟩,(R (R Z1763 u106 106) u114 114),(R Z2615 u59 59),Z3579⟩,⟨Z908,(R u37 Z1910 37),(R Z2804 u114 114),Z3791⟩,⟨(R u85 Z1157 85),(R u42 Z2126 42),(R u121 Z3037 121),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3978,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u57 Z1242 57),Z2214,(R u121 Z3132 121)⟩,⟨⟨(R u65 Z446 65),Z4104,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1553,Z2399,Z3395⟩,⟨(R u80 Z700 80),Z1811,Z2652,Z3661⟩,⟨(R (R u20 Z1010 20) u28 28),(R u101 Z1985 101),(R u64 Z2868 64),Z3859⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4003,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1339,(R u37 Z2278 37),Z3209⟩,⟨⟨(R u42 Z478 42),Z4130,(R u42 Z478 42),(R u42 Z478 42)⟩,(R u96 Z1633 96),Z2425,Z3467⟩,⟨(R u80 Z759 80),Z1852,Z2678,Z3719⟩,⟨(R u85 Z1068 85),Z2030,(R u57 Z2926 57),Z3888⟩⟩,⟨⟨⟨(R u12 Z150 12),Z4038,(R u12 Z150 12),(R u12 Z150 12)⟩,(R u21 Z1467 21),(R u42 Z2335 42),(R u64 Z3266 64)⟩,⟨⟨(R u27 Z531 27),(R Z4146 u114 114),(R u27 Z531 27),(R u27 Z531 27)⟩,(R u101 (R u65 Z1703 65) 101),Z2488,Z3546⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1891 101),Z2753,Z3763⟩,⟨(R u85 Z1111 85),Z2059,(R u121 Z2942 121),Z3915⟩⟩,⟨⟨⟨Z320,Z4086,Z320,Z320⟩,(R Z1526 u32 32),Z2371,Z3323⟩,⟨⟨(R Z639 u5 5),Z4162,(R Z639 u5 5),(R Z639 u5 5)⟩,Z1773,(R Z2620 u59 59),Z3608⟩,⟨(R u27 (R u20 Z941 20) 27),(R u101 Z1932 101),Z2824,Z3813⟩,⟨(R u85 Z1170 85),(R (R (R u42 Z2140 42) u44 44) u58 58),Z3087,Z3958⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
