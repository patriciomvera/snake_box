import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2687362 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 117657408552976) (lf 155653) (lf 155653)) (lf 26941055115281) (lf 14698586323) (lf 2023635)) (node (node (lf 927828394321764486) (lf 126456722931776) (lf 927828394321764486) (lf 927828394321764486)) (lf 11658900736126696767532) (lf 14698569883) (lf 17249050817)) (node (lf 119859250946194) (lf 1630279) (lf 194620404039779) (lf 3473717)) (node (lf 26940786663461) (lf 15906513101) (lf 132507057823949) (lf 3440993))) (node (node (node (lf 13221568645) (lf 131951596797976) (lf 13221568645) (lf 13221568645)) (lf 8855301943827497320616) (lf 121510330671253) (lf 16443547829)) (node (node (lf 12013756563) (lf 123159664394326) (lf 12013756563) (lf 12013756563)) (lf 4228341791) (lf 123709890928845) (lf 3326211)) (node (lf 53328528744465) (lf 127007083520135) (lf 9003074083391570215076) (lf 3440961)) (node (lf 385069) (lf 100949364644900102929432590) (lf 7584211023) (lf 3424615))) (node (node (node (lf 1122313) (lf 105563719991326) (lf 1122313) (lf 1122313)) (lf 12148170917) (lf 1108007568621101254) (lf 1007675)) (node (lf 117108257235077) (lf 1441187619047604256) (lf 105784551419033653416149022) (lf 3375385)) (node (lf 55528357437477) (lf 1477224663142137864) (lf 15638257893) (lf 3457353)) (node (lf 15906250925) (lf 53331750395977) (lf 1657386792662171728) (lf 3482023))) (node (node (node (lf 110512261111943) (lf 126455112319016) (lf 110512261111943) (lf 110512261111943)) (lf 1531963) (lf 14564368537) (lf 141304224653533)) (node (lf 712711) (lf 55530236715013) (lf 1585320401457348640) (lf 3375401)) (node (lf 1026915284316102788) (lf 745551) (lf 16175145129) (lf 3490133)) (node (lf 11879702695) (lf 114912724066449) (lf 9445818464107209818288) (lf 3506557)))) (node (node (node (node (lf 1204359) (lf 138548129792016) (lf 1204359) (lf 1204359)) (lf 62126769446953) (lf 14698569875) (lf 1859795)) (node (node (lf 6493974569610265067656) (lf 117661166649416) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 139101174472877) (lf 53332555817045) (lf 17248952545)) (node (lf 855771900802187406) (lf 47833655336967) (lf 55531981545509) (lf 3408183)) (node (lf 10920688686960707141640) (lf 13758931085) (lf 132507057627309) (lf 3539297))) (node (node (node (lf 13221666949) (lf 1474612) (lf 13221666949) (lf 13221666949)) (lf 3557187603) (lf 9002984002601856041108) (lf 16577781975)) (node (node (lf 29138736029715) (lf 138552827412566) (lf 29138736029715) (lf 29138736029715)) (lf 516127) (lf 1008927827197329612) (lf 3457285)) (node (lf 88521357598865) (lf 963883583378350214) (lf 1612349146651181094) (lf 3547567)) (node (lf 1433773) (lf 14966972615) (lf 7449731119) (lf 3178861))) (node (node (node (lf 22541129293829) (lf 123155906297886) (lf 22541129293829) (lf 22541129293829)) (lf 12148056213) (lf 14564384981) (lf 16846119099)) (node (lf 204819) (lf 17248559295) (lf 123710025162911) (lf 3490073)) (node (lf 55528894341157) (lf 110514274869385) (lf 132506789404873) (lf 3195211)) (node (lf 15906349229) (lf 62128917192777) (lf 1657386792527724592) (lf 3391859))) (node (node (node (lf 110512261111941) (lf 109963242962996) (lf 110512261111941) (lf 110512261111941)) (lf 94905178124558541550665754) (lf 14564270233) (lf 9445872513899808129212)) (node (lf 1677893641) (lf 11953940561512800755716) (lf 141302345490653) (lf 3506473)) (node (lf 2751782919) (lf 1794255) (lf 1941613) (lf 3424599)) (node (lf 11745419407) (lf 123709085524113) (lf 1007699) (lf 3408255)))) (node (node (node (node (lf 2483101701) (lf 98966247473176) (lf 2483101701) (lf 2483101701)) (lf 91882494649641645491191824) (lf 51132995510293) (lf 2072821)) (node (node (lf 7674638256168252850312) (lf 131954818023496) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1564735) (lf 68725987057749) (lf 3162371)) (node (lf 999903581552459918) (lf 12027664488512367419398) (lf 1603336999258325028) (lf 3522871)) (node (lf 1333091880732491784) (lf 5436465223) (lf 139104127393965) (lf 3375461))) (node (node (node (lf 122887) (lf 1753174) (lf 122887) (lf 122887)) (lf 12550824083) (lf 1540282755446358086) (lf 2105577)) (node (node (lf 46730922074117) (lf 138553498501216) (lf 46730922074117) (lf 46730922074117)) (lf 1581121) (lf 6510338139) (lf 3383707)) (node (lf 123705863954577) (lf 44535120453701) (lf 127008828350631) (lf 3342661)) (node (lf 3288703013) (lf 14966972559) (lf 131407143362735) (lf 3211631))) (node (node (node (lf 22541666230281) (lf 138549069316126) (lf 22541666230281) (lf 22541666230281)) (lf 170428463464486) (lf 14564384969) (lf 1711436586065690716)) (node (lf 204807) (lf 17248559265) (lf 1008928926708973774) (lf 3359007)) (node (lf 10773348927599370608644) (lf 119310502125705) (lf 128108608430249) (lf 3342667)) (node (lf 4228259887) (lf 101553901350691461298487312) (lf 141303419363537) (lf 3449251))) (node (node (node (lf 6198790635083801870468) (lf 125356405981236) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1548349) (lf 6376087579) (lf 7449862207)) (node (lf 10805780629) (lf 117111478853765) (lf 141302345474257) (lf 3244331)) (node (lf 6912532487) (lf 6241787981) (lf 68727060930637) (lf 3178845)) (node (lf 8781505959783715618958) (lf 8855378520966094717072) (lf 679987) (lf 3539327)))) (node (node (node (node (lf 4630814725) (lf 117657945423896) (lf 4630814725) (lf 4630814725)) (lf 132503030833297) (lf 12544200348022960848916) (lf 16980549861)) (node (node (lf 679955) (lf 125358553464916) (lf 679955) (lf 679955)) (lf 4362592287) (lf 12839492372788973043788) (lf 3252619)) (node (lf 53328528793625) (lf 127007486189767) (lf 9003074085041039229124) (lf 3309885)) (node (lf 11879653541) (lf 7449731143) (lf 1957999) (lf 3506533))) (node (node (node (lf 11208302727) (lf 1966192) (lf 11208302727) (lf 11208302727)) (lf 1387141674136125476) (lf 9076798002144061571270) (lf 1024123)) (node (node (lf 10182981044251920580612) (lf 131956831289446) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 11806208975238779502624) (lf 6376087639) (lf 3178773)) (node (lf 123708011454609) (lf 1477224663142154308) (lf 9076843046387410583718) (lf 3342663)) (node (lf 7315365933) (lf 53331750412361) (lf 1974385) (lf 3375473))) (node (node (node (lf 79791760533807327459983364) (lf 116559507521576) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1581225) (lf 15101272277) (lf 141304224768237)) (node (lf 712723) (lf 55530505183301) (lf 53332690051153) (lf 3227941)) (node (lf 125906229502117) (lf 8560262138234951729288) (lf 15638241481) (lf 3375445)) (node (lf 4228243471) (lf 132506252353743) (lf 141303419347153) (lf 3391869))) (node (node (node (lf 87420906365063) (lf 116561118134336) (lf 87420906365063) (lf 87420906365063)) (lf 35738221977645) (lf 14832853147) (lf 210014103650366)) (node (lf 1270064574955216914) (lf 125908377182341) (lf 9445746397715736690848) (lf 3178801)) (node (lf 127005338427527) (lf 7315497029) (lf 13429734148748914294828) (lf 3211615)) (node (lf 62125695688745) (lf 5704933395) (lf 2007267) (lf 92368640737296))))) (node (node (node (node (node (lf 141838207991812) (lf 125353990062096) (lf 141838207991812) (lf 141838207991812)) (lf 62125695672361) (lf 14295916691) (lf 2056419)) (node (node (lf 18143082831881) (lf 131954281152576) (lf 18143082831881) (lf 18143082831881)) (lf 11658900734477227950124) (lf 16846119067) (lf 141304224686305)) (node (lf 1302559) (lf 47834058006599) (lf 15504023779) (lf 3506485)) (node (lf 22542605918217) (lf 14027432077) (lf 132507057823917) (lf 3473761))) (node (node (node (lf 11074117765) (lf 138548666662936) (lf 11074117765) (lf 11074117765)) (lf 1466419) (lf 9003002018649834406084) (lf 16443416757)) (node (node (lf 14161240211) (lf 125358687682646) (lf 14161240211) (lf 14161240211)) (lf 516155) (lf 139103322218709) (lf 3350935)) (node (lf 53330676293657) (lf 127008023109831) (lf 9003074085041038983332) (lf 3473729)) (node (lf 483373) (lf 14027448519) (lf 7584210991) (lf 3457383))) (node (node (node (lf 22541666164743) (lf 109961766567966) (lf 22541666164743) (lf 22541666164743)) (lf 12148170901) (lf 1108007568553951430) (lf 8255135803)) (node (lf 117110136316053) (lf 1441187618913386528) (lf 123710025195735) (lf 3408153)) (node (lf 29139809902597) (lf 114912455614661) (lf 128108608659657) (lf 3490121)) (node (lf 12684992677) (lf 62127843418185) (lf 1657386792662171696) (lf 3506545))) (node (node (node (lf 84122371432581) (lf 131952670539816) (lf 84122371432581) (lf 84122371432581)) (lf 4228358203) (lf 15101272265) (lf 9445872513900345131228)) (node (lf 10256777031044749737990) (lf 55531042086981) (lf 12986944728738600452128) (lf 3408169)) (node (lf 1368103) (lf 181425459019852) (lf 132506789159081) (lf 3539285)) (node (lf 11879702671) (lf 132506252353741) (lf 9445818464106941382832) (lf 3539325)))) (node (node (node (node (lf 9798992004) (lf 1245208) (lf 9798992004) (lf 9798992004)) (lf 62125695639569) (lf 981902380739747986) (lf 1859763)) (node (node (lf 7674566190327676371080) (lf 123158724870216) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 139100905971885) (lf 68725987057755) (lf 17248952513)) (node (lf 999887088878043278) (lf 56629748359175) (lf 59930162274341) (lf 3424567)) (node (lf 1333091880732508196) (lf 15906611405) (lf 139104127590605) (lf 3228003))) (node (node (node (lf 13221798021) (lf 1572928) (lf 13221798021) (lf 13221798021)) (lf 483379) (lf 9003002017000365523092) (lf 2105591)) (node (node (lf 46730922074131) (lf 125359358771296) (lf 46730922074131) (lf 46730922074131)) (lf 106115691405471) (lf 1135030266232520908) (lf 3482023)) (node (lf 106113677910169) (lf 1035941177416278150) (lf 1612345298024710182) (lf 3178821)) (node (lf 1532077) (lf 16040714439) (lf 13503521126143398363182) (lf 3244397))) (node (node (node (lf 22541666164741) (lf 125354929586206) (lf 22541666164741) (lf 22541666164741)) (lf 9002857884217955877012) (lf 123709622509769) (lf 138555311210682)) (node (lf 5838675987) (lf 12953559217) (lf 123710025097375) (lf 3522841)) (node (lf 55528894275589) (lf 119311039013063) (lf 132506789404841) (lf 3244363)) (node (lf 15906218125) (lf 53331750363153) (lf 141303419363565) (lf 3506547))) (node (node (node (lf 110511187435657) (lf 116560312827956) (lf 110511187435657) (lf 110511187435657)) (lf 12685107355) (lf 8265118743802991411352) (lf 9335178535360133824700)) (node (lf 2214797321) (lf 117111747322053) (lf 123710025212065) (lf 3522857)) (node (lf 6912548903) (lf 14631420108) (lf 68727060930661) (lf 3473751)) (node (lf 16040452263) (lf 132505178546321) (lf 1007667) (lf 3441023)))) (node (node (node (node (lf 4630585349) (lf 105563317338136) (lf 4630585349) (lf 4630585349)) (lf 132504104607919) (lf 1531274456545771588) (lf 2007269)) (node (node (lf 7674638256168252833928) (lf 138551887888456) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 4362592315) (lf 68725987057741) (lf 3187075)) (node (lf 1318945) (lf 12027736546106405347334) (lf 1603340847750348836) (lf 3359035)) (node (lf 11342766245) (lf 6376005711) (lf 1080994217999302828) (lf 3391845))) (node (node (node (lf 319495) (lf 1835104) (lf 319495) (lf 319495)) (lf 102266662445202) (lf 119311441748167) (lf 2105561)) (node (node (lf 46732801155093) (lf 126459138850916) (lf 46732801155093) (lf 46732801155093)) (lf 35738356260913) (lf 6510338135) (lf 3178761)) (node (lf 123708011454623) (lf 40136939708425) (lf 131407143297191) (lf 3211591)) (node (lf 4094042157) (lf 16040714383) (lf 131957436235982) (lf 3285391))) (node (node (node (lf 40133852274697) (lf 98967321215016) (lf 40133852274697) (lf 40133852274697)) (lf 1581237) (lf 119311441666201) (lf 1711436586065690684)) (node (lf 5838675975) (lf 9445602264933595480224) (lf 1008928926708908190) (lf 3244321)) (node (lf 125905692598437) (lf 119311039013061) (lf 16175145189) (lf 3359055)) (node (lf 7449485359) (lf 123709085573321) (lf 141303419363505) (lf 3187075))) (node (node (node (lf 7379454317793297612932) (lf 126455917625396) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 35738222026805) (lf 14967087323) (lf 210014909087838)) (node (lf 14563942553) (lf 125907571875973) (lf 9445746397716005191888) (lf 3309867)) (node (lf 10847144907794660253702) (lf 7315529805) (lf 68727060930605) (lf 3277149)) (node (lf 1450033) (lf 1728595) (lf 1666398938913718322) (lf 83572547584016)))) (node (node (node (node (lf 78582687194285503361908741) (lf 123155503644696) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 132504104607913) (lf 1531274456545656852) (lf 16980549845)) (node (node (lf 10403094675) (lf 126458065109076) (lf 10403094675) (lf 10403094675)) (lf 532543) (lf 123709890978005) (lf 3260675)) (node (lf 35736342749201) (lf 113812943986823) (lf 9003074085041039229092) (lf 3350935)) (node (lf 11342749833) (lf 5302181903) (lf 7584211047) (lf 3539301))) (node (node (node (lf 13355786375) (lf 2064508) (lf 13355786375) (lf 13355786375)) (lf 1387141674136125460) (lf 999917878962176198) (lf 8389615707)) (node (node (lf 10182981059645083369476) (lf 138553901154406) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 1441187619047702576) (lf 6376054863) (lf 3277077)) (node (lf 864779649745617040) (lf 12101424440460528091144) (lf 9076870068535266164902) (lf 3375433)) (node (lf 11879686309) (lf 62127843434569) (lf 62129856946257) (lf 3408241))) (node (node (node (lf 79791760605864921497911300) (lf 117659019165736) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1581209) (lf 123709622493337) (lf 141304224768221)) (node (lf 253959) (lf 42336097181701) (lf 53332690051105) (lf 3309861)) (node (lf 125906229436549) (lf 8560262142083443769480) (lf 15638241449) (lf 3391829)) (node (lf 7449600047) (lf 123709085573265) (lf 9445818464107210014928) (lf 3416479))) (node (node (node (lf 96217938911367) (lf 117660629778496) (lf 96217938911367) (lf 96217938911367)) (lf 68723839311925) (lf 14967070931) (lf 1720442135247568958)) (node (lf 1270064576834265106) (lf 954875284611965060) (lf 9445746396616225063072) (lf 3375413)) (node (lf 95668787273862) (lf 7315628109) (lf 13429788193594314162220) (lf 3318163)) (node (lf 35737416622097) (lf 6107619411) (lf 2007251) (lf 105562780467216))))) (node (node (node (node (node (lf 1106053) (lf 126453501706256) (lf 1106053) (lf 1106053)) (lf 62126769446957) (lf 14698602707) (lf 2056403)) (node (node (lf 26940249612297) (lf 138551351017536) (lf 26940249612297) (lf 26940249612297)) (lf 139101174472891) (lf 9224371956933029675162) (lf 141304224686273)) (node (lf 86441664369572614550798350) (lf 56630151028807) (lf 15436906723) (lf 3522869)) (node (lf 26940786663433) (lf 14832738501) (lf 139104396091597) (lf 3490145))) (node (node (node (lf 13221601413) (lf 1294366) (lf 13221601413) (lf 13221601413)) (lf 434227) (lf 8117540287063797563540) (lf 2023655)) (node (node (lf 945853788618653843) (lf 126458199326806) (lf 945853788618653843) (lf 945853788618653843)) (lf 4228243487) (lf 139103322218701) (lf 3416479)) (node (lf 53330676293649) (lf 127007486173319) (lf 1892455) (lf 3506497)) (node (lf 483375) (lf 14966989007) (lf 7449927759) (lf 3506535))) (node (node (node (lf 40133852209159) (lf 116558836432926) (lf 40133852209159) (lf 40133852209159)) (lf 12685058213) (lf 123709622509781) (lf 16980599003)) (node (lf 117110136283269) (lf 12953575601) (lf 123710025195679) (lf 3424537)) (node (lf 55528894308389) (lf 119310502125765) (lf 128108608659625) (lf 3539273)) (node (lf 11611185293) (lf 62128917192781) (lf 13577312605488510795824) (lf 3539313))) (node (node (node (lf 110510650499205) (lf 138549740404776) (lf 110510650499205) (lf 110510650499205)) (lf 4094124083) (lf 123709622395033) (lf 9445872513900345131196)) (node (lf 1253401) (lf 55531042021381) (lf 1585320401457250336) (lf 3424553)) (node (lf 3154452519) (lf 1695949) (lf 15638012073) (lf 3359063)) (node (lf 16040468655) (lf 123709085556881) (lf 9445818463007429755056) (lf 3359103)))) (node (node (node (node (lf 1089541) (lf 86871619387416) (lf 1089541) (lf 1089541)) (lf 62126769446929) (lf 1744981) (lf 1728691)) (node (node (lf 7674638247921714299016) (lf 125357748158536) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 864795044787683500) (lf 68725718605909) (lf 17248821441)) (node (lf 8191210140627843104910) (lf 56630687948871) (lf 1603340847750594628) (lf 3473719)) (node (lf 1333088032240467976) (lf 15906480269) (lf 139104127590573) (lf 3309923))) (node (node (node (lf 73735) (lf 1638472) (lf 73735) (lf 73735)) (lf 417811) (lf 9003002018649834291348) (lf 2023641)) (node (node (lf 46732801122323) (lf 126458870415456) (lf 46732801122323) (lf 46732801122323)) (lf 106115691307167) (lf 1826911) (lf 3514795)) (node (lf 123705863954585) (lf 1035945575865442438) (lf 1612349146650951718) (lf 3227973)) (node (lf 1532079) (lf 13893165199) (lf 132507192058063) (lf 3309933))) (node (node (node (lf 40133852209157) (lf 126454441230366) (lf 40133852209157) (lf 40133852209157)) (lf 417831) (lf 15101272279) (lf 2072701)) (node (lf 253977) (lf 12953559201) (lf 122610245099679) (lf 3277083)) (node (lf 10773132750418941878276) (lf 128107132035271) (lf 15638257865) (lf 3260747)) (node (lf 1433647) (lf 62127843385361) (lf 132507192107217) (lf 3539315))) (node (node (node (lf 110512261177481) (lf 117659824472116) (lf 110512261177481) (lf 110512261177481)) (lf 12819325083) (lf 6376104027) (lf 9445872510601273245884)) (node (lf 18143619751945) (lf 125907840344261) (lf 123710025113761) (lf 3162411)) (node (lf 56627600613383) (lf 1679437) (lf 62129722662989) (lf 3490135)) (node (lf 16040583343) (lf 132506252353681) (lf 811091) (lf 3473791)))) (node (node (node (node (lf 2483200005) (lf 109961363914776) (lf 2483200005) (lf 2483200005)) (lf 132503030849681) (lf 1531274456545771540) (lf 2007253)) (node (node (lf 1204243) (lf 117661971955796) (lf 1204243) (lf 1204243)) (lf 4362592315) (lf 68725718556749) (lf 3195139)) (node (lf 18144022437905) (lf 12027736550504854511622) (lf 130307766132933) (lf 3178813)) (node (lf 11879653543) (lf 7449747535) (lf 1135039063399170220) (lf 3424613))) (node (node (node (lf 581639) (lf 1867876) (lf 581639) (lf 581639)) (lf 1482805) (lf 122610110881991) (lf 1153056760913527000)) (node (node (lf 46732801122309) (lf 131956697071716) (lf 46732801122309) (lf 46732801122309)) (lf 35738356260897) (lf 6510338127) (lf 3293449)) (node (lf 123705863905425) (lf 44535120453641) (lf 9076870068535266394310) (lf 3227975)) (node (lf 7315267629) (lf 8781650092566125265038) (lf 131957436039342) (lf 3309935))) (node (node (node (lf 40134926016521) (lf 105564391079976) (lf 40134926016521) (lf 40134926016521)) (lf 1482921) (lf 14564384921) (lf 1711436586065559612)) (node (lf 712729) (lf 1613893) (lf 1004422578034032798) (lf 3293473)) (node (lf 125906229469349) (lf 8560262142083443769540) (lf 132506789388489) (lf 3211601)) (node (lf 3154436111) (lf 132505178595529) (lf 132507057856721) (lf 3219847))) (node (node (node (lf 112161729912964) (lf 131953475846196) (lf 112161729912964) (lf 112161729912964)) (lf 68723839311931) (lf 14832853203) (lf 210014909087806)) (node (lf 14563877001) (lf 125908377247941) (lf 8302034753247350751392) (lf 3326251)) (node (lf 127005338443943) (lf 5436448781) (lf 68726792429645) (lf 3293533)) (node (lf 35737416622121) (lf 5839167571) (lf 2023669) (lf 1179664)))) (node (node (node (node (lf 10000343173) (lf 125354526933016) (lf 10000343173) (lf 10000343173)) (lf 132504104607889) (lf 121510330785989) (lf 16980549813)) (node (node (lf 12013707411) (lf 131955623329876) (lf 12013707411) (lf 12013707411)) (lf 4362592303) (lf 139103322218715) (lf 3293443)) (node (lf 53330676293663) (lf 127008023060679) (lf 8707908163813707907236) (lf 3375425)) (node (lf 11879653513) (lf 7449862223) (lf 62129856897103) (lf 3359079))) (node (node (node (lf 13355835527) (lf 92369580261406) (lf 13355835527) (lf 13355835527)) (lf 1387137825643986964) (lf 1108007568621101266) (lf 8389615675)) (node (node (lf 117108257235091) (lf 138554572243056) (lf 117108257235091) (lf 117108257235091)) (lf 1441187619047702560) (lf 6376054815) (lf 3277079)) (node (lf 1351717) (lf 1477220814650114056) (lf 9076870067985174806694) (lf 3408201)) (node (lf 12685025453) (lf 62128917192783) (lf 62129856946225) (lf 3441009))) (node (node (node (lf 84122371432583) (lf 123156577386536) (lf 84122371432583) (lf 84122371432583)) (lf 1384601) (lf 14564368585) (lf 139105067180253)) (node (lf 5838725127) (lf 55531042054213) (lf 53332555735073) (lf 3211559)) (node (lf 810742502202318980) (lf 8560262142083443753096) (lf 128108474212521) (lf 3424597)) (node (lf 7449468943) (lf 123709085556937) (lf 9445818464107210014896) (lf 3441021))) (node (node (node (lf 113810124955783) (lf 123158187999296) (lf 113810124955783) (lf 113810124955783)) (lf 68723839311917) (lf 16846151899) (lf 17249050865)) (node (lf 102815008776339) (lf 1026932878649892996) (lf 1859683) (lf 3391797)) (node (lf 126455112851590) (lf 14027432133) (lf 13429788191944442740780) (lf 3375457)) (node (lf 62126769446959) (lf 6107586579) (lf 2056439) (lf 109960827043856))))) (node (node (node (node (node (lf 1204357) (lf 131951059927056) (lf 1204357) (lf 1204357)) (lf 35737416572945) (lf 14430134419) (lf 2056371)) (node (node (lf 44533509398537) (lf 116561655005256) (lf 44533509398537) (lf 44533509398537)) (lf 139100906021045) (lf 1810525) (lf 141304224555201)) (node (lf 122606352326799) (lf 56630687899719) (lf 1876069) (lf 3359031)) (node (lf 26940786647049) (lf 15906480325) (lf 139104396091565) (lf 3514795))) (node (node (node (lf 11074183301) (lf 1376296) (lf 11074183301) (lf 11074183301)) (lf 3959857203) (lf 9003002018649834406036) (lf 2023639)) (node (node (lf 1220629) (lf 131955757547606) (lf 1220629) (lf 1220629)) (lf 516143) (lf 139103053717709) (lf 3449251)) (node (lf 10625612834976808763408) (lf 127008023044231) (lf 1612349146651181126) (lf 3522881)) (node (lf 163831125229612) (lf 16040730831) (lf 7449927727) (lf 3539303))) (node (node (node (lf 40134925950983) (lf 117658348077086) (lf 40134925950983) (lf 40134925950983)) (lf 12685058197) (lf 119311441764553) (lf 16980598971)) (node (lf 810731505810817156) (lf 12953575585) (lf 123710025162959) (lf 3473689)) (node (lf 55528088969221) (lf 128106595147973) (lf 16175145191) (lf 3162443)) (node (lf 15906218149) (lf 53331750395921) (lf 1657386792661942320) (lf 3359091))) (node (node (node (lf 110511187370117) (lf 105565196386356) (lf 110511187370117) (lf 110511187370117)) (lf 8254890043) (lf 15101272217) (lf 9445872513900345000124)) (node (lf 2214797333) (lf 11953868503918762827780) (lf 1585320401323032608) (lf 3457321)) (node (lf 56628003282983) (lf 1794253) (lf 8855486620552901755048) (lf 3408215)) (node (lf 12819226791) (lf 132506252353737) (lf 1007715) (lf 3383707)))) (node (node (node (node (lf 1409359877) (lf 92369177608216) (lf 1409359877) (lf 1409359877)) (lf 91882494582086001678942224) (lf 51132995624981) (lf 9224480056518695862450)) (node (node (lf 7674638256168252850316) (lf 126457259802696) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1135012671898730668) (lf 53332555767885) (lf 1157563658807279808)) (node (lf 999903581619609742) (lf 56630687883271) (lf 1603340847750594596) (lf 3506487)) (node (lf 1333091880732508168) (lf 1695823) (lf 130307497500845) (lf 3342691))) (node (node (node (lf 4764803079) (lf 1736788) (lf 4764803079) (lf 4764803079)) (lf 12148170899) (lf 1761367) (lf 2105589)) (node (node (lf 29138736029701) (lf 131956428636256) (lf 29138736029701) (lf 29138736029701)) (lf 105565935583406) (lf 53332690034775) (lf 3547567)) (node (lf 106113677910161) (lf 1646665) (lf 128108608413863) (lf 3293509)) (node (lf 12483674284) (lf 16040845519) (lf 132507192058031) (lf 3342701))) (node (node (node (lf 40134925950981) (lf 131951999451166) (lf 40134925950981) (lf 40134925950981)) (lf 516135) (lf 123709622509721) (lf 68726792364093)) (node (lf 5838725145) (lf 12953460897) (lf 122609976598687) (lf 3326235)) (node (lf 10773348923201055662084) (lf 114912455614601) (lf 15638257833) (lf 3293515)) (node (lf 3288719399) (lf 62128917192721) (lf 132507192107185) (lf 3252619))) (node (node (node (lf 110512261243017) (lf 123157382692916) (lf 110512261243017) (lf 110512261243017)) (lf 12550824091) (lf 6376087635) (lf 8255299679)) (node (lf 1261025489527668744) (lf 125908377215173) (lf 141302345490593) (lf 3195179)) (node (lf 6912598055) (lf 5436448837) (lf 62129722662957) (lf 3539287)) (node (lf 16040452239) (lf 8855446076609906966728) (lf 811059) (lf 3506559)))) (node (node (node (node (lf 4630683653) (lf 116558433779736) (lf 4630683653) (lf 4630683653)) (lf 132504104607917) (lf 1531270608053633044) (lf 2007221)) (node (node (lf 172051) (lf 123159530176596) (lf 172051) (lf 172051)) (lf 4362592303) (lf 12839492374438441861196) (lf 3227907)) (node (lf 35736342749209) (lf 118211393167559) (lf 130307497435301) (lf 3244349)) (node (lf 11342766217) (lf 6375989319) (lf 1135037413527748780) (lf 3457381))) (node (node (node (lf 4765048839) (lf 1884262) (lf 4765048839) (lf 4765048839)) (lf 33538661720085) (lf 122609976631495) (lf 2056315)) (node (node (lf 10182836929063844724740) (lf 138553766936676) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 35738221944865) (lf 6510338079) (lf 3244303)) (node (lf 123708011454617) (lf 44535120437257) (lf 9076870068535266394278) (lf 3293511)) (node (lf 4094009381) (lf 1712209) (lf 131407076245678) (lf 3342703))) (node (node (node (lf 40134926082057) (lf 109962437656616) (lf 40134926082057) (lf 40134926082057)) (lf 1482905) (lf 123709622493385) (lf 14020088513050138345532)) (node (lf 253971) (lf 46734412161093) (lf 1843297) (lf 3178789)) (node (lf 125905424130181) (lf 7969930299079227113608) (lf 132506789388457) (lf 3342673)) (node (lf 7449468967) (lf 114912858284177) (lf 132507057856689) (lf 3375485))) (node (node (node (lf 9961593097067841052678) (lf 109964048269376) (lf 9961593097067841052678) (lf 9961593097067841052678)) (lf 68723570860085) (lf 16846135515) (lf 210014908956734)) (node (lf 972865490711117960) (lf 125907840311429) (lf 9445746397716005191840) (lf 3457327)) (node (lf 127004935774343) (lf 6241755205) (lf 68726792429613) (lf 3342685)) (node (lf 26941189333009) (lf 6107603027) (lf 2056437) (lf 86871082516496)))) (node (node (node (node (lf 11074084997) (lf 126454038577176) (lf 11074084997) (lf 11074084997)) (lf 7084346957107568115856) (lf 117112149942421) (lf 16443547861)) (node (node (lf 14161191059) (lf 138552693194836) (lf 14161191059) (lf 14161191059)) (lf 4362592287) (lf 139103053766869) (lf 3318163)) (node (lf 35736342700049) (lf 118210990497927) (lf 9003056068993060733092) (lf 3408193)) (node (lf 8560081976655523119240) (lf 7449731087) (lf 62129856897071) (lf 3408231))) (node (node (node (lf 13356032135) (lf 98966650126366) (lf 13356032135) (lf 13356032135)) (lf 1387141674136010772) (lf 1108004270019068102) (lf 1007707)) (node (lf 117110136283283) (lf 11806208975238779502624) (lf 6375989279) (lf 3293463)) (node (lf 29140078370853) (lf 1477224663142154248) (lf 132506789404901) (lf 3424585)) (node (lf 11879686285) (lf 53331750412305) (lf 62129856716849) (lf 3457393))) (node (node (node (lf 110511187370119) (lf 125355600674856) (lf 110511187370119) (lf 110511187370119)) (lf 105565197238424) (lf 119311307448473) (lf 139105067180221)) (node (lf 712735) (lf 46734143692805) (lf 1585320401457348688) (lf 3309863)) (node (lf 1026919682631073957) (lf 647245) (lf 16175145161) (lf 3473749)) (node (lf 91277957943850287122137102) (lf 132505178579145) (lf 8892402629997261095088) (lf 3473789))) (node (node (node (lf 113811198828687) (lf 125357211287616) (lf 113811198828687) (lf 113811198828687)) (lf 68723570810925) (lf 14967070875) (lf 17249050849)) (node (lf 102265185853586) (lf 1026937276964839556) (lf 6913040483) (lf 3424565)) (node (lf 1384489) (lf 14832771277) (lf 139104396091621) (lf 3408225)) (node (lf 35737416605737) (lf 14430150867) (lf 2023651) (lf 116557896908816))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e0245fc3070861 0x230e36288c18fa2 0xaa4462c6390ced 0x19442f48412918f) (w 0x1aac3ee875f1193 0x144c3ca87970d4e 0x19da465c56b05ba 0x19c00548cd8bd2)) (q (w 0x1f6c3c948cf80be 0x172428987bb11a3 0x19b42fb866891a7 0x19a6059823a8bef) (w 0x1f9c3b2466d844a 0x1c1a46bc73b11ab 0x236e36088d98fce 0x1f6246ec4b7118d))) (q (q (w 0x23863bf88df8fb6 0x239627088e38ca2 0x147628e85f90a45 0x69c153816504a1) (w 0x1a6436b86f1029e 0xc34886970d26 0x239e2cd86748a47 0x109c2bf802905f9)) (q (w 0x186c32286630846 0x26c07f48e98802 0x132c262836a91d7 0x10b42fd842491db) (w 0x198c3028426884b 0xfd420a442d8c36 0x10f4314832a91df 0x1f9c3f248f18876)))) (q (q (q (w 0x110247ac7d711e7 0xc5c21dc43b0c02 0xbc42144441898e 0x237c3dd48f7818a) (w 0x23ee2e0865111f3 0x215233dc5e70cf5 0x1f9433c48fd84ba 0x15fc44c48ff8d62)) (q (w 0x21f2480c89d113e 0x2212481c6810cfe 0x241648188b10d1a 0x6ba483c5fd0cc5) (w 0x221a155c2ab055a 0x205a484c46108d2 0x2426484881508ba 0x242e23484671115))) (q (q (w 0x242c40a84631035 0x19ee33d8526921b 0x23f2487c7db0e3d 0x1f543a448fd84b6) (w 0x4dc09588489223 0x1f943f3877c9227 0x17ca48bc4e5122b 0x18d23e3c6b10f8e)) (q (w 0x185431a49198c22 0x1ac43f286769237 0x1f4437f491d8e3a 0x24863ea86ee923f) (w 0x248e3d187c10ed5 0x1442492c8d90df5 0x1f6c3ad49278bda 0x2072495c77f1253))))) (q (q (q (q (w 0x1462496c8150ab2 0x23fc3be492f8aba 0x24c618e853891ff 0x1c943c2c7870f09) (w 0x1bf249ac4e51267 0x1e142714937921e 0x24ee18e843e9273 0x23f440782591025)) (q (w 0x24fe31c8672927b 0x1d724a0c00f0479 0x1c0c11e49438fa2 0x10f24a2c7610d5a) (w 0x17a433949478992 0x1ab43f749498862 0x1a943bf84e69297 0xbac211494d8eb6))) (q (q (w 0x254631c8674929f 0x19da4a9c31f0875 0x255e31c89558536 0xb024acc7e70e39) (w 0x256e3f286b10e3a 0x209a4aec8d90e39 0x11a4434495f84ba 0x7640ea825092c3)) (q (w 0x76614d82c083ab 0x13ea4b1c70704a1 0x89411e496587ce 0x25a63f387b892cf) (w 0x15fc2fb496b8f3a 0x1a7e34f86be92db 0x177235fc95d0581 0x1dec3a7421b8436)))) (q (q (q (w 0x25be0d383630de6 0x2a4b8c61710d1 0xe7c4a44973817e 0x1a8c37a439b8736) (w 0x233420b439f834e 0x25262fd843e8deb 0x14424bac8cd0861 0x191c0d749778bde)) (q (w 0x25ee2cd867892f3 0x25f61ac837d06b5 0x17da4bfc7db0df9 0x97442b49818b0a) (w 0x1d843c387029307 0x261e4a28416930b 0x11544444989844a 0x1f043af498b88d2))) (q (q (w 0x144420b898d8f2e 0x264618f843e931f 0x19e24acc9590fc9 0x24dc161495b92b6) (w 0x25364a6841a9327 0x199a4cac7870ec1 0x15a42fb44ef89de 0x2666264843a932f)) (q (w 0x1e444cdc7e70f39 0x267e31f8676933b 0x12124d0c5eb0ced 0x129427949a38c8a) (w 0x269e2f88416934b 0x1f92379c6f3034d 0x26a62e3896992d2 0x11e427b49ab8cf2)))))) (q (q (q (q (q (w 0x26be4b48674935b 0x176a4d8c3ab0b6d 0xe141b549b3870e 0xea44dbc473136b) (w 0x19e24dcc4f909f6 0x17ac11e49bb8b32 0x1a943f286fd0cee 0x1e7429349bd8d62)) (q (w 0xc6444449bf8d62 0x6b411949c18646 0x270e12c825302f6 0x1f724e2c95d0579) (w 0x1f443ee491f923e 0x272648f8654938f 0x8fa4b9c0c512e5 0x264e0a282091326))) (q (q (w 0x1c7c4e5c29b0579 0x89411d86fd0d4a 0xd7400f824a939b 0x1094253837f051e) (w 0x100c1b5800b05d6 0x183a4e7c60d0802 0xdac117847788ee 0x109c17882eb0016)) (q (w 0x273e4b989cf0852 0x274606080bd0015 0x19524e9c06b01ed 0x1bfc35386390fba) (w 0x514112827b0472 0x97412d885b10f6 0x184c451861710da 0x225430888a90922)))) (q (q (q (w 0x18e432a49d58c2a 0x7cc08982c293af 0x10a44db842693b3 0x192a4edc9d1136f) (w 0x194a4eec1ad08fa 0x23643eb49df91ea 0xffc4ed843c93c3 0x19544f0825093c7)) (q (w 0x9ec4f0c6390536 0x205c12b886a93cb 0x23c4256895490d7 0x1c1c3f282510bd6) (w 0xa6c160871d0d62 0x27a614d825093cf 0x1bec4f5c6b10e0e 0xa6c4e2825093db))) (q (q (w 0x243e48787d893df 0x1b8a4f8c22513c9 0x27d637e89f38fb6 0x51410482390316) (w 0x1b943e8872093ef 0xea423f84d093f3 0x1c724fdc10f0212 0x147a4fec1d913d6)) (q (w 0x192430749ff85de 0x6a40d689ce9403 0x12cc21849cf82f6 0x281635887651407) (w 0x11741298255139d 0x17c411d49cf8c2a 0x28260d6864a940f 0x16ac1b189110f61))))) (q (q (q (q (w 0x1fac3b689749417 0x1c2c38786a70d5a 0x25d614d84b304a2 0x28363f587d10ed1) (w 0x17c44aa8a0f8862 0x25d625989750bd6 0x284608e829f0581 0x1e04509c7d10e7d)) (q (w 0x285e272833f142b 0x28663f587d10e15 0x203250dc67704a2 0x1543f94a1d81be) (w 0x28863e78696943f 0x146428f81c70b29 0xa2e14581ae9447 0x1b92512c02702b9))) (q (q (w 0x28a63de8a278fa2 0x1d2a145c2870515 0x28861b180031442 0x1952471c8e309bd) (w 0x288a515c6a50fb2 0x89411c4a2d85f2 0x28c65028758945f 0x28ce3ad87db0e79)) (q (w 0x1cec4b1c6b112c5 0x28de2c58518946b 0x94251cc58b0a35 0x8941284a3b8bde) (w 0x28fe0a28510947b 0xaba520c9150ced 0xabe087810b04da 0x942350c6a30d41)))) (q (q (q (w 0x1432351c4130be2 0x1d6c3c984130bda 0x1e1426f4a438d4a 0x237425b8a458fde) (w 0x29263c3876c948f 0x97a032c06506b9 0x5140c54a4b8482 0x293e240860e949b)) (q (w 0x138432a82b51189 0x1a9c3be87d70fd6 0x10c43b287690d62 0x2946248863907ea) (w 0x1942529c1451195 0xa6c51e4a558c72 0x296614d8a1a94af 0x286a52dc6450c1d))) (q (q (w 0x297631c84b70552 0x139a52fc1450a25 0xaf2470c65111c2 0x21da499c4e11266) (w 0x18d2530c87f05ba 0x9c41694a638c26 0x48404887fa94cb 0x1ac43be84e10226)) (q (w 0x21ec1fa84310eca 0xfd42184a678922 0x29ae49b82bc94d3 0x48c13d8a6d8476) (w 0x21c443f80b3044a 0x1ac43838a3c94df 0xf242734a718fae 0xc74091886914e7))))))) (q (q (q (q (q (q (w 0x1dfc538886d10ce 0x29ba53ac7d90d4a 0x19442b4856b0a36 0xdaa537c49114ea) (w 0x178c2ee83a30b12 0x178c0e085da94eb 0x1854224863494ef 0x29ee10482c094f3)) (q (w 0x29de2ed8a770b2d 0x29f60f0819502f5 0xb0c53fc90f0ca5 0x9ec4f74a8184f6) (w 0x21ec541c2250246 0x5ec12a825910da 0x5144364a8582c6 0x21ec28d82531146))) (q (q (w 0x63c0c68209027a 0xcfc3a186ad0dd2 0x229c2ca80570792 0x7840ba85e310b6) (w 0xd941d18a850352 0x225422e83291112 0x14cc01f81630602 0x189431a864d0a62)) (q (w 0x15cc3294a878a5e 0x2a1e06a8a869513 0x1ba4545c7870e85 0xf240c7833f151b) (w 0x1b2a548c209151f 0x2a4e07786cb8d5e 0x29e44174a958fc6 0x2a1e2978625150e)))) (q (q (q (w 0x202c5438615105d 0x15ac2ee8874950f 0xb742094a978ad2 0x2a6e30b88289533) (w 0x178c3bf83b709cd 0x29bc3ec88750d4a 0x25d414d8a6f8ca2 0x219c54b86390246)) (q (w 0x95412c8193032a 0x14bc0b183011536 0x2a7624885310a66 0x25d414d856914dd) (w 0x654433851b0246 0x18e430982590326 0x14bc0b1830110e2 0x2a7424885310a66))) (q (q (w 0x2a764a187dc94df 0x15a416a86510836 0x21da54fc51b0a3e 0x35416e8a85063a) (w 0x1f74353875d0836 0x220a542c491007e 0x19442b4856b0bba 0x2a0c54f887f150a)) (q (w 0x14c429981630c72 0x2a1629780b30922 0x1d8432a85e90829 0x1c0c35386ad0fba) (w 0x5d45424aa18dfe 0x64c12c825514de 0x1bc40d34a85832a 0xc34b86991547))))) (q (q (q (q (w 0x29c415380d1154b 0x8f413f82770032 0x10542f883f90476 0x1a9c37f875d0836) (w 0x2242538c0b30fba 0x20c418e88770436 0x14cc29782dd0ad6 0x10541fa841b0ad2)) (q (w 0xa10dc4910166 0x2a92553c6990d2e 0xa9c06480d10296 0x1c1c3818251047a) (w 0x1d643b086b10d5a 0x2cc11288350436 0x195413b827f1506 0x12440b18a710ca2))) (q (q (w 0x29bc54286130c72 0x184c54f421b84aa 0x1a9c3ae841494df 0x195411d87dd0be2) (w 0x184c28c4a719542 0x106c519833a950b 0x17740f0817a9553 0x280c4514aab807e)) (q (w 0x15a42b5813d0a3a 0x1f743818651047a 0x1ac435386ad0eca 0x10543ac875d0ec2) (w 0x228a556c6390922 0x2abe2b4856b150a 0x4f40a28a6f1145 0x1a9c37f823d1563)))) (q (q (q (w 0xfd455786510fba 0x2ab631c8491155a 0x28c61fa8a310829 0xb545558aad114d) (w 0x1d84328841b0ad2 0x1c0c35386ad0fba 0x894558823d0dfe 0x14c4299852f063a)) (q (w 0x124431c83011462 0x6344f9875a8dff 0x2a524f9c2dd0836 0x15a416986510226) (w 0x79c0f085dd04be 0x8f42f88414952b 0x632555c6fd0eb6 0x7841694aad82c6))) (q (q (w 0x15c4164ab183ce 0x1a943718aad1567 0x2cc37f84911556 0x2aae543880b0436) (w 0x15a41e4851d1169 0x106c32884e705aa 0x1a9c3ad87d90f02 0x3bc36186c50d4a)) (q (w 0x44c2488057152a 0x223443f817b1562 0x2aac09e814514de 0x29c4138827b0dfe) (w 0x14c4299852f007e 0x2cc11a821b0922 0x1bfe31c8a871016 0xce454ac3b70bb5)))))) (q (q (q (q (q (w 0x19442b4856b10c6 0x1a94353873d0fba 0xb7420d875b0eba 0x2aae09e8a6f10be) (w 0x2a1c10d86ff104d 0x120c05246ff9016 0x56c307800b0c96 0x2ab60d682410492)) (q (w 0x178c41f83b7148d 0xd9c2418a230222 0xac4e1860f0c96 0x2ab412f815d000e) (w 0x6b40f481e703c2 0x184c326817b0352 0x11ac21984351563 0x18943098a6f0c6a))) (q (q (w 0x14cc297803f09ae 0x86c248840d0a62 0xcbc37f880b150e 0x15c4f94ab58c72) (w 0x2ade429887113e7 0x17742f183810b2d 0x2aee02b8a909573 0x2af642f887f116a)) (q (w 0x2af446589f310c5 0x78455b82531572 0xc0455a817b0352 0x14cc297803f02c6) (w 0x2a1c10d84910c9a 0x29ba465c6ff1016 0x21fa4f9c4910c72 0xcf255ac87104a6)))) (q (q (q (w 0x3bc0918ab505ba 0x2ad602b86c30e7a 0x2af40d481e11571 0x58c438825302f6) (w 0x2ad431c8aaa956f 0xb7420d875b0d4a 0x232c09e89f3156e 0x14cc297803f0602)) (q (w 0x86c248864d0a62 0x232e37f880b150e 0x218c1e4856b11c1 0x6a40f081231572) (w 0x94c31c817b10aa 0x220a470c64d10a6 0x15ac2ee825313d2 0x7cc2868569152e))) (q (q (w 0x104c0c785ed0be2 0x1c1c3ad87930dd2 0x1d0c35886a50d5a 0x15c19e873b0e7a) (w 0x58c55b82dd11c2 0x146a3c9c4910c9a 0x18e432885691562 0x27ce24887d911c3)) (q (w 0xcec2ca83b70bc5 0x146c28f82d5070e 0x5ec55881a903c2 0x3a4326803f0602) (w 0x10d44f986a50e7a 0x189431a846b0866 0x1244206853109ae 0x1bfc3c988cb065e))))) (q (q (q (q (w 0x14cc4058a870436 0x184c180803f0a5e 0x14bc01f83010f26 0x202c543821b0a66) (w 0x142c0c647938dfe 0x104c270865101da 0x1b843ac877d0fae 0x28c450187650d62)) (q (w 0x18e443683f50966 0x25c44298871063a 0x58c18086170c26 0x2abc45340ed8922) (w 0x12cc4ba8a669197 0xd141a8834b1196 0x103426b830108d6 0x22342b588909197))) (q (q (w 0x14c40b188cb063a 0x2ae40f482530c6a 0x20a40bd81a903c2 0x189437f879301da) (w 0xfc4058a870436 0x232e29785330c9a 0x2244091829b14f5 0x216a4b8c85710ee)) (q (w 0x48c4ba829b14f6 0x21ec2598a6694f7 0x12cc53d88a694cf 0xd2c533812309c2) (w 0x1dfc4b8831d06a2 0x19443ec86a50e3e 0x7a40f08ab91196 0x20a4129817b0352)))) (q (q (q (w 0xfc0b183010c72 0x18d4248864d0a66 0x86c37f879301da 0x14bc312880b150e) (w 0x12cc25b88469197 0x28c270811114f7 0x192c352860f0efe 0xd9c09187d909a2)) (q (w 0x165453386510016 0x178c2b4824102b6 0xd441a585190a3e 0xc042358319068a) (w 0x1244206864d09ae 0x1d7435143458c72 0x1a9c38482d50697 0xa6c3ee86a50a3e))) (q (q (w 0x21dc47089f3155a 0xd1418e84350866 0x6b40f481e703c2 0x20a4129817b0352) (w 0x1e4c07686351196 0x2a1c248821b0dfe 0x14bc01f81630c4a 0x193440585310a66)) (q (w 0x1a9c383834a81db 0x86e3eb87dd0d62 0x5721a2c4051401 0x15c19e434b8056) (w 0x21a416e887086a3 0x2cc13d8a708d47 0x1e4e158825e8dff 0x177a3dbc39f0f6d)))))))) (q (q (q (q (q (q (q (w 0x139c32883b70ad2 0x1a9c3bf87dd1197 0x12443ad875d0d4a 0x286c256843c8ebb) (w 0x23861f985f10536 0x12443be87d71195 0x1ec43ea86949197 0x34425a85ab0006)) (q (w 0xa6c34ac9550cea 0x2c446586b10fca 0x1d7447084150156 0x14940bd81cd03c2) (w 0x14bc01f81630c4a 0x48c24886390a66 0xac434785b91016 0x3b431984d70c9a))) (q (q (w 0xb5428f86a28f63 0x1c1c12885f10826 0x1d74465829b0d62 0x1ec412a8193032a) (w 0x14bc0b1862f0dfe 0xc7431c85310a66 0x1a3c40581230922 0x135c076864d0562)) (q (w 0x23861bc86508f63 0x1c7446581f30581 0x27ce053841a9197 0x1b9627388c10dc9) (w 0x1c42375c6af0dd5 0x299e12888c18d5e 0x6ba543c29b1469 0x1a2c43a4a9782ea)))) (q (q (q (w 0x2aae43888670ad6 0xcfa556ca3f10c5 0x2ac602b8aaf8792 0x1c124b3c0b312cd) (w 0xf245544ab58d5e 0x52c45a888d0032 0x1a6434b80030022 0x34406481a70de2)) (q (w 0x1c0c1288967054e 0x1d8435886ad0e0e 0x9dc13f82250eb2 0x1244059863914e2) (w 0xb9416f888c8d2f 0x1a9439e83388d33 0x194443a87d90792 0x219c55586a30d16))) (q (q (w 0xcf2378c49110d2 0x97c0ca875d01d6 0x1a94345873d10ee 0x58c20d875b0d2e) (w 0x18e437880b30922 0x194448f89668d2f 0x215c2b581450eb7 0xb7434582591122)) (q (w 0x14cc297869714c2 0x3b431c86f10922 0x137a34bc80b0602 0x1bc635384ad0f02) (w 0x1ec418e86971069 0x2a142b4875a8d2f 0x5ec0d4815d0056 0x2cc5378193027a))))) (q (q (q (q (w 0x1bc4087475b8c72 0x291c19f883f0e7e 0x5ec1e4805703d2 0xb2412c887510a6) (w 0x21a4433868b05a2 0xfc18086970eb6 0x3b440585310a5e 0x1a5e3d88491063a)) (q (w 0x5ea378c5690ca1 0xd9c307864b035a 0x2c17d8407045e 0xfc542851b0056) (w 0x784046475b8c26 0x94c0bd87fb03d2 0xedc1e58021004a 0xb541c3833b05f6))) (q (q (w 0x5fc206803f0602 0x1f64352873d00ae 0x18e424885690ca2 0x237408888408ebb) (w 0xd9c2418a230d16 0x7a40f389dd0c96 0x184c326817b035a 0x2c203822f0c1e)) (q (w 0x184c312851f02b6 0x21dc3ae885491bb 0x5ec0d485950d16 0x1ac43f288dd070e) (w 0x15a412a86510fae 0x202c298852f007e 0x3b4248864d063a 0x1d7634b87b10c72)))) (q (q (q (w 0x1d7428d81550eb5 0x14c429786250d2e 0x184c326831d081a 0x1d6e50a84e68d2f) (w 0x81c1e586e50311 0x48c02b8a91100e 0x17ac550823a8dcb 0x1bfc13d80b30ebb)) (q (w 0x194454e84148dff 0x291e2f3850c91bb 0xd8a537c68b1055 0x237c39e474b8e96) (w 0x15ac16e83390ca2 0x20d441c882d0792 0x29bc31c83010922 0x1a5c076831d0f62))) (q (q (w 0x1ec63e087be8d2f 0x285419c47bf8f06 0x29be1e482dd09ce 0xb7419c4a9d90be) (w 0x2aae53e85e29543 0x1b0a55bc3c91541 0xbea55fc6fd0fb6 0x70c0ae4ac18056)) (q (w 0xe142fb82451587 0x2b16542802b05f6 0x1b92525c1931495 0x1774243837f011a) (w 0x234439e46e58bee 0x2b261a88ac78a26 0x15a42c288b505ba 0x58400f80230dca)))))) (q (q (q (q (q (w 0x2b12372cabb027a 0xf3c4694acb8b16 0x1b943fc8863041a 0x78400f82dd011a) (w 0x6bc0b08abd03d2 0x161432f838d0702 0x4f40b185690b22 0x20e232fc6470562)) (q (w 0xdfc2ed8abd14de 0x57a372c301090e 0x17dc469c2450386 0xdac565865f0dca) (w 0x48c525860f0c8a 0x10340b183010562 0x5ea32fc6110326 0x64c129815f0352))) (q (q (w 0x1034562882b02bf 0x2b2442a46e58326 0x4f40af887f14c2 0x1c4e1415f8326) (w 0x183c1208a4b02ba 0x57c2c5836b0c8a 0x197c3728569038e 0x18440c9803f0602)) (q (w 0x189431a8433105a 0xc7429885330a5e 0x57e308880b0646 0x63232fc2091499) (w 0x15c55787450dd6 0x1b9643b88551106 0x279a4e1c9a70479 0x29be42b88910412)))) (q (q (q (w 0xdf41c480730119 0x2a2c19c4ac58056 0x6341db86e905ba 0x2af400f8023011a) (w 0x201c5628a8502c2 0x15c55d89e7040e 0x4f4372812314de 0x7a40f088270602)) (q (w 0x19141b5817b0352 0x14bc01f86250c1e 0x18cc30883230a62 0x1a0433e81931496) (w 0x202c0b1831d02be 0x29be54e885693cf 0xc045378abb1059 0x19ac41c84870246))) (q (q (w 0x2c0158a8511a6 0xfc4f38605080e 0x1b9430885310a5e 0x57c340867d0326) (w 0x58c405831d027a 0x234437148d38602 0xb740c6851313cf 0x224443188b500ae)) (q (w 0xb745638aa094df 0x1f1254ecabd0792 0xf3c39385c90d5e 0x215c3fe89710412) (w 0x7840468a6f153a 0x162c1c0817b03d2 0x2c1b5801f0046 0x19643078407080a))))) (q (q (q (q (w 0x292c37288d30ad2 0x58c31283010326 0xc8c18e8531007e 0x1a0409e86111016) (w 0x209a0afc15f0cfa 0x27b44b346e59576 0x234e4418875044a 0x1df2525c0b30479)) (q (w 0x27ae09184e713d6 0x15fc53087610835 0x2cc4b387030f0e 0x121424389eb10ce) (w 0x191c307822304de 0x16141db81af06d6 0x6542ee85e30b0e 0x19f431a84350866))) (q (q (w 0x656308816311a6 0x12b433386330879 0x184427384e5090e 0x1bd2469c60d0c0e) (w 0x22444788337095a 0x20e237ac67d0c66 0x234c1db86f50bc6 0x29d441c46f58c1a)) (q (w 0x183c3228647035e 0x27ae30886350866 0x74c20b85e90ce9 0x1be40a7820f05ba) (w 0xc34886930dae 0x27ac33e889100a6 0xb0400881f30dea 0x1d643be87eb01de)))) (q (q (q (w 0x1ac435386c10e3a 0x1c1c38580d10192 0x27bc4f4827104f2 0x2cc0bf829b044a) (w 0xfc0b1882b0246 0xc741918175032a 0x14bc29985311016 0x96412a88290c4a)) (q (w 0x1a9e091882a832b 0x1b1c37ac7c10e81 0xb5428f88348e17 0x1d041e48aa10676) (w 0x21a219dc6c70d56 0x1ac4383833b14ae 0x2cc41446ab8d82 0x1d0435580ee8e83))) (q (q (w 0x28605082328d57 0xf245508225150d 0x1c2e38580ee93d7 0x1b5c02d8ab7029d) (w 0xc34886930d66 0x1bec39d80ef1496 0x81410686b10d82 0x27f406480d10e0e)) (q (w 0xa6c0598225147a 0x27a42f5895494df 0x1ac453ac7070fca 0x48c272877d150f) (w 0xf241e787fc953b 0x1aac0268a6e956f 0x1a9c416882b1052 0x5fc12c819504aa))))))) (q (q (q (q (q (q (w 0x14c429781630602 0x57c308880b063a 0x1aae372882a832b 0x1aaa372c7210581) (w 0x654405830102c6 0xcee19d80ee8d57 0xcec02b80530ff1 0x20f219dc10f025e)) (q (w 0x1c2c5574a6f819a 0x2cc19d8a6f00ae 0x46408788248677 0x79c414833b0226) (w 0x10d4129817b03d2 0xc0435586810c6a 0x14c4297803f0c4a 0x6540af86111016))) (q (q (w 0x46408788428677 0x230c27346ab8226 0x163428d4ac581de 0xcec18e882c958f) (w 0x234c35787888677 0x27bc4f482710e22 0x44442146af8446 0x21dc12980a1019a)) (q (w 0xdac322860f0d5e 0x78435585dd0b0a 0x5ec0d681e903ce 0x19f455583b702c6) (w 0x18d421a84330c22 0xfc31288910cfa 0xc7429885330a5e 0x148a355c6110646)))) (q (q (q (w 0x33442547118286 0x15c55482dd11a7 0x444243874114de 0xc0412980a1090a) (w 0x5ec0f381e9035a 0x20aa554c645007e 0x183c55486a70d5e 0x16142bf836b0c8a)) (q (w 0x20e455585dd076e 0x58c31284350c66 0x78430883230a66 0xcec355803f02f6) (w 0x14bc298880b032a 0x2aa64d089e88d5f 0x2c406884891441 0x1df407784e10156))) (q (q (w 0xee453a86b10d82 0x29d60918a9d0782 0x15c53a84ad11e1 0x1a0433e888310c6) (w 0x58c31286af0c6a 0xc8c18e852f007e 0x65419d86ab0c22 0x8b434a46af9016)) (q (w 0x1c1c3f289e90bd6 0xa6c1a8873b0d62 0x2af4441886305ba 0x3451c86810cfa) (w 0x10cc005836b0c6a 0x7343578407080a 0x65419d86ab02f6 0x1494180861102be))))) (q (q (q (q (w 0x14bc01f81630c4a 0x57e40583230a62 0x104a0cac9290d85 0x1a44001433b891e) (w 0x1a4e06886918d26 0x20ea34ac1450e21 0x1b9a0afc69702be 0x252c33946978f82)) (q (w 0xfd450146ab8eda 0x1c46502877c8d5f 0x1db643384b314a1 0x232a3f2cab51495) (w 0x1a3c14d89e911b2 0x275a465c87b09ae 0x272c38f86a50fb2 0x1b163e886c48d4b))) (q (q (w 0xc044ba47d98e42 0x35441848f182c6 0x57e405815f1397 0x1124528c0d510f5) (w 0x2aec4534a7590f2 0xc8c4e085e310b6 0x1eda4e0c3010746 0x19dc0ed85ab052a)) (q (w 0xfc0bd4aab8ce6 0x2af606a880a9577 0x20c2564c15f105d 0x18d455e8ac90892) (w 0x2b2e308852f0c4a 0x34415182030d29 0x9440c7818d0192 0x1ac435687070dd2)))) (q (q (q (w 0x15c557873b0e86 0x12cc4184695844a 0x29c24384268d5b 0x129c24f836a8d63) (w 0x2b3e1ff843c959b 0x1ab43128ad18892 0xc744e54ad3895a 0x20e41e48a9c95ab)) (q (w 0x19f40b1882b105a 0x2b2456a868115a6 0x273a564c80b1596 0x14bc01f86250632) (w 0xbe428f49cf8a62 0x2b24129828e9597 0x10f2147c1ad0352 0xc8c22483ff136e))) (q (q (w 0xfc4b986170c4a 0x29d406a89c0936f 0x14cc29781630c66 0x202c01f832902be) (w 0x29d6015800a9383 0x109430684030496 0x185c4e08973084e 0x273c0f08255007e)) (q (w 0x2b2425589b7051e 0xca41b4836509ae 0x94c01f89cf136e 0xa3e01f825502f6) (w 0x20ba4dbc4b309c1 0x3ba0afc15f051e 0x5140c6428f815e 0x27164e28a3c9383)))))) (q (q (q (q (q (w 0x1a2c41386951071 0x58c180882b04b2 0x1a54541883a8d2b 0x202c18e882d02c6) (w 0x1a5640589cb1592 0x20a24e7c4b310b5 0x20ea0afc15f0d2a 0x3b6564815f01da)) (q (w 0x13840538a930f11 0x1a5612b882882bf 0x28c2054a8381da 0x1e1c3cc85129527) (w 0x2b4e308883a9593 0x21ec40080551521 0x2b5e42d898b114e 0x1bf43ed86e31381))) (q (q (w 0x164c33582710472 0x134c020836708e6 0x28404e810901ee 0x58c30782230466) (w 0x88e0a28507046a 0x19cc52685bd0a25 0x1e1c3f586e90f32 0x2a8439f87430fa2)) (q (w 0x21dc53088830792 0x296237ec1450a0e 0x1bf637e8a59844a 0x135c0b182230c6e) (w 0xd2c28c4223895a 0x21fa51cca3915b3 0x162c51c4adb94b2 0x57417d851e9473)))) (q (q (q (w 0x19143078233000e 0x8ca56eca3906d6 0x10430780f7013a 0x22d456d8a910c6e) (w 0x88c56e888d10fe 0xc040b184ad086e 0x7a40d681a9046a 0x88e01f817b03ce)) (q (w 0x244044838307dd 0x2a4402080551006 0x135c446887f116a 0x10de202836a8707) (w 0x295a51cca3915ba 0x197c37387c10e1a 0x179c3c88aac8dcf 0x12dc3838a590fce))) (q (q (w 0x22444278a5705ba 0x28d45504a918dce 0x21041e482250552 0x43c54888771106) (w 0x28e41c181e70446 0x8d40d481ad13c6 0xfc53e817b03d2 0x19f412d81630602)) (q (w 0x88e22a825d0c6a 0x1afa51ac6e71071 0x22d414d8a570412 0x20ac35fc113146a) (w 0x19f412d81630446 0x6b431a89e31472 0x97401f817b0352 0x1b82111c23508aa))))) (q (q (q (q (w 0x1c1e3838a358fce 0x226443c86e71139 0x19f412d81630446 0x6b431a89e31472) (w 0x97401f817b0352 0x217a111c23508aa 0x260c42a886313d6 0x278c51c822310b2)) (q (w 0x19f40bd81a9035a 0xc8c31a825d04b6 0xc04312816308aa 0x3b4298852f007e) (w 0x20c2111ca83046a 0x178a373c22311e2 0x37c42048f18cfa 0x1d24f5c1291307))) (q (q (w 0x27ac048808f00c6 0x23e1d683a306ca 0x1fec02a820b151d 0x21ec43b8883011e) (w 0xca418081630d02 0x5fc0bd81e10352 0x43c4c1408f807e 0x18d412d80f310f6)) (q (w 0x7840f388f1011e 0xe8c1d4817f02f6 0x23f401f8329075a 0x14cc29786250dce) (w 0x20c2047c22301da 0x23c1808975063a 0x3b412d882b02c6 0x404051860e811f)))) (q (q (q (w 0x2b4c047883a8147 0x88e1128a5c811f 0x8e2373ca591055 0x1bbc0d348f194d6) (w 0x1edc2d546ef8faa 0x260e248882e8f6f 0x183a4f5c56b0ca1 0x9b4050864b1526)) (q (w 0x232a136c9fb0216 0xeb413681130256 0x11a4194822506d2 0x135c01f816308aa) (w 0x4ae20682350c9a 0x9b632682251195 0x10f420284070201 0x43c088811304da))) (q (q (w 0x5ec0d681e903ce 0x58c095825d04b6 0x27944204101807e 0x12cc080822504b6) (w 0x14bc3128163095a 0x18bc07685330a62 0x40604784910c72 0x1b9a095ca591081)) (q (w 0x9b631c816304b6 0x9dc1ca81db0f6d 0x19cc46281b90b76 0x1fac328865509be) (w 0x1f9c3e887d70efa 0x18e435787650ed2 0x40413646e78922 0x28a080c08f01da))))))))) (q (q (q (q (q (q (q (q (w 0x120c52740a38c96 0x28e08880a10146 0x4ac0d681e903ce 0x58c12e825b02f6) (w 0x21e2088c235007e 0x11544f1825b14b2 0x25d443c412b82c6 0x11a44ed889504b6)) (q (w 0x4ac268832908f6 0x135c01f830102c6 0x14c431281110752 0x18e4317864d01da) (w 0x278a088c101011e 0x28c423412b8646 0x6b40f481e70256 0x1894230825d02f6))) (q (q (w 0x19340768531007e 0x44c4f740a3811e 0x7a40f3827b021e 0x96c0bd8879044a) (w 0x12cc051884504ba 0x58c0808111095a 0x8d404780ed007e 0x12cc37340a38c5e)) (q (w 0x23c0b182228203 0x24443bc40a38146 0x81c161411186c6 0x28e0518a828257) (w 0x5ea136c7e113d5 0x11ee076803f04ba 0x146a241c4611235 0x120c41744d19582)))) (q (q (q (w 0x1b9e080876c8a63 0x3cc07a809115ae 0x178c22a825704b6 0x115423483290746) (w 0x220a07ac3010a4a 0x219c43f887714a6 0x1da6256810e8ecb 0x1afc1c186fd1522)) (q (w 0x15ac10d86508707 0x21d443886a30536 0x18e424887650706 0x23f44f888528437) (w 0x275418e83230436 0x96c3098ab90dce 0x58c07a863504ae 0x7a432683010a4a))) (q (q (w 0xfc0f385310922 0x11ec0d481e102ea 0x14bc29980ed0146 0x146a047c08f0c4a) (w 0x28a40c740a3870e 0x3d600f835c81db 0x8f40f0c5ef0a1d 0x1f4438287950437)) (q (w 0xe0e3f187dd0e52 0x144c2f784110479 0x1bec3c886510a1e 0x11ee2b581450fae) (w 0x14be191831908d5 0x170a298c057031d 0x17b42934533935e 0x1afe2cd86728d47))))) (q (q (q (q (w 0x1faa373c9a90ce5 0x248436e46fd8fa2 0x252c4624705834e 0x140c29c47658d92) (w 0xd023b6c6250a82 0x271c3ca47799466 0x244626384389197 0x248620284c30871)) (q (w 0x14344a5c5e70ca1 0x15c02887fc9353 0x1d0c3c387a48ffb 0x26be1d585b48e87) (w 0x271e2d285a712dd 0x25ae2e1896b0a4d 0x1ef246bc8d70679 0x1ee42e349d58fa2))) (q (q (w 0x278e25e88c693b7 0x149a4f2c59b0a4d 0xf7427d49f18bce 0x1f443ca4a29894a) (w 0x26364c6850c8f2b 0x1e8251cc5690cc9 0x18e437346fd8dfa 0x1e8e3e087a28dcf)) (q (w 0x13e2527c3d909f1 0x131c27c4a538992 0x28d43ce4a5987b2 0x28d62b586528f3b) (w 0x1d8219bc3370a25 0x232c32b47619592 0x1f043cb4a6b8a26 0x1cfe4ea873e8f2f)))) (q (q (q (w 0x226a4eac57f0cc9 0x14e2541c89d0b36 0x30c2144a8f8076 0x194447c85c89523) (w 0x2a4e1c084fa91f3 0x2ab62aa83e70bc5 0x23e2350c6a10005 0x13fc29448f98c72)) (q (w 0x2b26190835a9573 0x2b5e1048207100d 0x14aa393c7290e4d 0x1992394c30709fe) (w 0x82c4104adb8c6e 0xbbc0b047f38fe6 0x2b7637e867882c3 0x109a3d0c7d10f41))) (q (q (w 0x12b427b47d18946 0xa2414281ae95bf 0x2b862818534850b 0x1fec571c20b1105) (w 0x277e4ef88c495cb 0x14823b0c7610825 0x199a573c6630c06 0x112c220497992f2)) (q (w 0x29e63138a788883 0x27fa050c26f0141 0x1864563426f8c3e 0x2b1e30f8aca93ff) (w 0x2b9a548c6231521 0x12ec1cd4acb8c32 0x28b630f8a2c8737 0xa34ec69d0005)))))) (q (q (q (q (q (w 0x1aa400d40038d36 0x69e37681a68037 0x9a20efc6f703bd 0x1d1c1b142698e26) (w 0x1aa63a483628d37 0xd8a376c74d06c5 0x1d441b146f78e9e 0xe863a983a086c7)) (q (w 0x1402389c78b0a01 0x1e3428047478f1e 0x1d263e485f28a03 0x17ca3a6c7cd0be5) (w 0x1f9c36845f38f96 0x9a63f382688da3 0x1d221d0c7e70741 0x1f0400d47498fb6))) (q (q (w 0x77e3e081de8037 0x69a364c7870d91 0x1f4c34d41a78fa6 0x1aa63ea86a88d37) (w 0x1cb236cc7cf0db1 0x1f3c39a472d8f9e 0x1c4e3e787128e6b 0x1bb2001c7b30005)) (q (w 0x1dec35a46ed8f66 0x1b563bd86d48d6b 0x1cda397c77b0e5d 0x1dec3ba47378ef6) (w 0x1a763bd869c8e9f 0x1b3a37bc77b0ded 0xd9c47446cf8e36 0x86e0a2821a8e37)))) (q (q (q (w 0x1d460a289770471 0x20ea3a9c2f10015 0x89c552477584f6 0xbbc1ae477b8452) (w 0x1d423c3c3e70aaa 0x8e23a8c97f11a2 0x1f7455a879503c2 0x5142b586530fc6)) (q (w 0x164c0e4866683c3 0x10941c386050f17 0x128c216861b084e 0xf9c2b1835a8f1b) (w 0x6d41bc896e8f1f 0x21ca3d9c50f0a22 0x20a23e0c869060e 0x1e2c33147c984f6))) (q (q (w 0x1f2e1ec84f28f17 0x1c043e6c7970a1d 0x8e43e9c5e70f9f 0x1f562b5814503c2) (w 0x1f523edc2d50855 0x29ca0f0c1e10bd6 0x7bc04447d58246 0x1f9e39582e68113)) (q (w 0x234446f894b0a1d 0xfe41fb8a2091d3 0x25de1e483409297 0x65607781950835) (w 0x8ea3adc75b0681 0x2b9e4bf8929134e 0x2a923aec75d14e1 0x2a9a0b6c16702da))))) (q (q (q (q (w 0x5ac2944a718192 0x226c574c4ff0b36 0x2bb60a086f295d7 0xd8a4cfc4b1133d) (w 0x10fa577c3bd078a 0x5ac55c4af18c0a 0x2bd6127818e95e7 0x2a9257bc0c91441)) (q (w 0x63412881470456 0x69c38a828295f3 0x2bf610482c295f7 0xd8a57fc4070149) (w 0x1bac57a4b018912 0x2c0e00186bc95eb 0x2c1637b87ad0af9 0x1a82583c94b0825))) (q (q (w 0x3bc05880ab01a2 0x12c02186a09613 0x2c360648b091617 0x139424784b506c5) (w 0x2c34587caef09ce 0x2c4e48a84e09623 0x2c5624484b1133e 0x171c2b685a106c5)) (q (w 0x2bbc3c187b10b92 0x1a8258bcb0d1622 0x51c0b48b198192 0x3245858191031e) (w 0x1e0458786971617 0x2c5458b86c70d8a 0x122425884e08f03 0x2c7624389969637)))) (q (q (q (w 0x63c12685090e91 0x233420a424d8322 0x1dfc3be892911e6 0x1b1458b450989c2) (w 0x2c3a58bcb150e42 0x1e40874b0f9636 0x1aee00186ba963f 0x32400a80bb01a2)) (q (w 0x1bac36580ef0322 0x1a6c3b884989643 0x2c9614d882a9647 0xd8a593c16b0a55) (w 0x1bac5854b299616 0x2cb6253894e9657 0xdaa597c0c5084d 0x2792598c4cf099a))) (q (q (w 0x142c2e449e589fe 0x15c1e483410322 0x2cd62f582509667 0x2cde02b82dd0681) (w 0x2c4259cc3c509cd 0x3445384b3b8d96 0x2cf624884e694e3 0x2bba59fc6391469)) (q (w 0x133c21d4b41873e 0x2d1631e86549687 0x295247bc62311ed 0x18a421c4a558ad6) (w 0x7440e98674968f 0x10c019818c9693 0x1aa43aa40438dd6 0x2d2e073841a8eab))))))) (q (q (q (q (q (q (w 0x2d3634d87a90af5 0x2cd45a44b4f836a 0x1be25a8c1d1039e 0x84610886f9834e) (w 0x9425a9c0170a25 0xc7421c4b558546 0x6d42bd4b578c52 0x2d6618b836a8af7)) (q (w 0x10f25aac22b16a9 0x3ba5adc3ff088e 0x17bc2954b5d802e 0x2d860a3818c96bf) (w 0x2d8e2ba82e31485 0x26a25b2c2751689 0x2ea4d4c57506de 0xd429540bb8d76))) (q (q (w 0x74c0e78ab88d77 0x12c05880ee96cf 0x106c171894a96d3 0xe742934b6b882a) (w 0x15c1734b6d872e 0x1a8405d873101de 0x2d760258b5c8e63 0x51c07780970d41)) (q (w 0xcc35d4b6f830e 0x2dc61b9857a8d77 0x2d4a5b9c4ff0a19 0xdec2894b53828e) (w 0x2d7457b4b7586ee 0x10c5ba8b4f0a26 0x190433b40438d96 0x14d25aec295169f)))) (q (q (q (w 0xe543394b75863a 0xaf25bbc4b509ca 0x291c3294b79852a 0x2ee04b80ba96f7) (w 0x6321e5c3cb0681 0x26420a4b7d802a 0x13825bfc0ab0133 0x6425c0c785096e)) (q (w 0x24ea5c1c1470096 0xc525c2c3ff088e 0x179c5bb4b878e6e 0xc04256843a9713) (w 0x2e3632086749717 0x2e3e37b87ad0af1 0x15a42f24b9186e6 0x9d45bc4b938ca2))) (q (q (w 0x7d40ff86f296f3 0x139450a8340972b 0x2d944878b78972f 0xb044fc818e9733) (w 0x2a8c5b08aa69737 0x34414980c9049e 0x1f8c39386eb057a 0xa5c5cd4b618caa)) (q (w 0x32407c4b9d82ca 0xaf438e8269019a 0x9d431e82930456 0x3e45ca8b2a81f3) (w 0xd8c1a086cf0e8a 0x124c25a84d90dee 0x6a07cc0570916 0xdd40a3804b16a6))))) (q (q (q (q (w 0x3442738aa706de 0x1f843ca87850192 0x15d432887dd0fbe 0x7d40ff8aa312de) (w 0x2c2c2ba83628037 0x1c8446f8a270ca2 0x12c400d82c10e3e 0x2e6414d8639096a)) (q (w 0x12e39382bc8037 0x104a1bacb5d12dd 0x29c43a544d987ee 0x1d6c17082d91617) (w 0x1b2c5864b5380ae 0xdd41b18b230fe2 0x2ca25aec1ff03ea 0x1f640774b29944e))) (q (q (w 0x2e6634e8b948fb3 0x6325cfc79d031d 0x13fc0b5851113ce 0x2e8619e831513cf) (w 0x2d4e25884b516a5 0x14aa5d1c16b0319 0x5ac27f8af30732 0x111c1ff8b56974b)) (q (w 0x2e9e2cc867296af 0x2e9429587390621 0x1df4365899b161a 0x2c360b584ff0f12) (w 0x2c325d4c3010875 0xf7c1b54b0d81a2 0xe1417e4bab87aa 0x2fc5d6c4270852)))) (q (q (q (w 0xda42554baf800e 0x2ece32386649763 0x6c589cb131189 0x13825dac4910536) (w 0x3245cc4bb78726 0x1fc43938b790582 0x2b425ccc29b118a 0xb5419e4ad18c4e)) (q (w 0x9f42bb8a6a9773 0x26d42144a6b8282 0x23043d349b5884e 0x32406887309777) (w 0xaf25dec6e90d92 0x12c437b4a7f94fe 0x3445cc4bbf896a 0x9d45ca8bbf1783))) (q (q (w 0x63c0c6850b14fe 0x18e417082d9177a 0x3e400d4bbd8536 0x3445c3833c81f3) (w 0x8ac5908a13172a 0x286c3f887eb0772 0x2ef407c8677153a 0x2bda5c3c29b0c72)) (q (w 0xb645cc84b50962 0x193c2704bc385c2 0x23443c282bd0a26 0x1fa43f781470e4e) (w 0x3e433b8b990fe2 0xa6c5c381691786 0x51c5e04b878c72 0x5ac5de89e701f2)))))) (q (q (q (q (q (w 0x2dbc0c640f9970e 0x1b2c3758b2b01a2 0x2e1e0fa8b9c96df 0x2e7625a84b10e95) (w 0x8ac3758b950499 0x286c3f887e90be2 0xee43a5863f133e 0x29c434e8b9d153a)) (q (w 0x34406482e105b2 0x1fc433a424d8536 0xd8c3da8b6f0b56 0x2ef625884b5177e) (w 0x230437581ff15f1 0xf041a087451642 0xa6c06880c9170e 0x1d145d04bc1849a))) (q (q (w 0x1cd45388b6f028e 0x12c45e08b9d06c6 0x2dbe12680d1096a 0x2344288814115f1) (w 0x1fa42f788c10dd6 0x2be633b8a1b0fe2 0x27bc4fe81b312dd 0x2be42f586410c7e)) (q (w 0x2dbc54e83b90782 0xa6c06480d1049a 0x324398424d970e 0x285a398c7f10d96) (w 0x19e43a583990772 0x29c45ce8731133e 0x1cc614d82e105b2 0x2cac4798b8d1729)))) (q (q (q (w 0xc541a887450e76 0xd8c3da87350b56 0x12d414d8bbf173a 0x6040214b2b8962) (w 0x1d1439e8b2111a2 0x2cac1e08b530682 0x5ac5c384b50962 0x10e12681690e62)) (q (w 0x16bc0d7826115f5 0x7cc2f285e30b0e 0x98615e82c10366 0x267c590cb2309c1) (w 0x1c7439288f30f0a 0xedc1dc83c104c2 0x151c3988043172e 0x9340b581691136))) (q (q (w 0x3e444f867d170e 0x2b4444388990536 0x21e2021c5b9046a 0x10e559804315a2) (w 0x27ba00dc4910035 0x2e62591c64115f6 0x124400d85090162 0x18ec535401b8536)) (q (w 0x1a7435086f306c6 0xee41e080ab0162 0xb74248875b032a 0x9d431e8b6094d7) (w 0x2d865c3849114d6 0x1bd42868b71166d 0x944384870d11a2 0x29c43d58aa30456))))) (q (q (q (q (w 0xb7427f89e7028e 0x258e4b186e096df 0x2dbc551818f0456 0x279c0a38a710282) (w 0x27e415c4b6f85ba 0x6940fa8283031e 0x504538871716de 0x69616e89e7028e)) (q (w 0x2ef424783c116a5 0x34406482dd15f2 0xa0c2f58b228507 0x2e1c5cd81a503fe) (w 0x3442dc82350036 0x68c5b0401b8536 0xee45ae41a394d6 0xb742478b2b172e))) (q (q (w 0x2c457b42838346 0x1d6c0ca83b90782 0xee459442b9962a 0x2cac1608b970e42) (w 0x2c5415c848f0506 0x1bd41a8428385ba 0x16e414142b98ebe 0x93c0b4816502d6)) (q (w 0x20ac41a882d0036 0x57a00dcab30086 0x11242118429090e 0xc0419e404387fe) (w 0x3bc363843f0dea 0x23644798aa882bf 0xffc224842693f3 0x29ac126888694d7)))) (q (q (q (w 0x3bc27080a7090e 0xa6c4fc86c10efa 0x9362568617046a 0x29c07789f90d81) (w 0x212c1d484cd136a 0x112414d80cd087e 0x185c126889907fe 0x2c82126c4ad0c4e)) (q (w 0x23cc3c1899f118a 0x19e2554c73b0dea 0xc0421f4af98fe2 0x2c8455483509643) (w 0x2aa65cb83b90782 0x1124021882d05aa 0x12b4313861707fe 0x14ec47989ba9643))) (q (q (w 0x18d413084350e3a 0x227c5cb867d076e 0x226c07c87310a8e 0x185c11a8b21110e) (w 0x58c0b281690c4e 0x12b4126816b0536 0x3bc3b288b681f3 0x26d431a80a70cfa)) (q (w 0x133c1ff84490a8e 0x212c44c88b3099a 0x189c30b80cd01f2 0x9340b5829b095a) (w 0x26d4053815e81f3 0x33442084cd099e 0x12b4313804305aa 0x21e41ff844910ee)))))))) (q (q (q (q (q (q (q (w 0x6c55980f90c2e 0x20b41dc8af681f3 0x1df45b484e1091e 0x2a744fc80d10d82) (w 0x57e256829b162a 0x16e414d82831059 0x20d40b4816502d6 0x6c07c882b02be)) (q (w 0x2e7c295401b9566 0x2e5a07cc4ff02d6 0x25c20afc04305aa 0x8240bf829b162e) (w 0x2ea126c89110ee 0x289c077824d1706 0x2e6c39081690d8a 0x2244104829b12e2))) (q (q (w 0x5fc11a888d10ee 0x5ac0d240bb9566 0x34414d81a30506 0x22740d1c235170e) (w 0x2cca0d2c8b515a2 0x1c8c5138a130f62 0x82444c81d90e42 0x98657a82c0849b)) (q (w 0x3bc1a084110fa9 0x1c943628a130f0a 0x9340ec83c90e42 0x69656881a50412) (w 0xd0437a8783161d 0x1d143658b090792 0x21e453083c90682 0x2acc56881a51106)))) (q (q (q (w 0x2aa20d2c01b0176 0x189c02182d50536 0x22741ff8449095a 0x22d444181a30c2e) (w 0x69400d80bb1566 0x1e2439382608087 0x57a0d1c20909ca 0x57e1e484ad0c2e)) (q (w 0x57c43c82dd172d 0x10c1e481a310fe 0x2acc05d81a5095a 0x84c0d7401b8036) (w 0x230c2724043842e 0x94c00d40bb81de 0x12442b58a428037 0x68e12986a682bf))) (q (q (w 0x334412401b8036 0x85e1ff88f6834b 0x93618b84cf0871 0x10fc23f82eb16b1) (w 0x2fc052842916b6 0xd62052c3ff045e 0x2a130c97d05fe 0x189c22880a5042e)) (q (w 0x11441ff89910c2e 0x7ac0bd40a58c4e 0x1b92141c5390a6a 0x2ed441d453b8d8a) (w 0x1b96415882f106a 0xa6c41c82090f01 0x20bc41588350e63 0x6c05286e50cfa))))) (q (q (q (q (w 0xd6c0108354814b 0x1d96066884c8dcb 0xd523c0c0cd1081 0x5ac5cd48c385fe) (w 0x81c57149718536 0xa7c25b895a9323 0x27e605f84289377 0x290e270892b0829)) (q (w 0x2c343d38b1b1675 0x21e4441888115d2 0xd1c4fc800a953b 0xd1e10b83ff063e) (w 0x10fa51cc2711471 0x22721a3c3ff068e 0x157c1a388b50e62 0x6c22880a50c6a))) (q (q (w 0x2262398c6170c4e 0x1e144cf8b1115d6 0x1c944cd88f30d8a 0xa6c160871d0e42) (w 0x15341a387310412 0x6c22880a50c6a 0x21fa398c6170c4e 0x15341a38731153a)) (q (w 0x185c05286350abe 0x6c228832f0c4e 0x296203800a8037 0x13841a3c9150ce5) (w 0x68c129801a8e63 0x334423401b9062 0x2a761d385b48347 0xf2a554c7390629)))) (q (q (q (w 0xe5c272405380a6 0x14321e5c3b90672 0xbf2559c2d90aea 0x11418a4ae3870e) (w 0x1392574c3410672 0x26542094aeb96da 0x2edc2734af58f32 0xa5c0b7825095ef)) (q (w 0x2c3e5388aa2961b 0x2bac1ca83910a4d 0xb94058841a95d7 0x2c5e13d86529623) (w 0x13e2590c49b06d5 0x2ca62658b2387a6 0x2cae2cd863911f5 0x10a2599c3a90659))) (q (q (w 0x18e42994b3b8c2a 0x17c00545338ad6 0x13be27584ee96a7 0x10925aec6830cc5) (w 0x15fc3314b618946 0x195e2ba865696db 0x2a3a5b7c44f128d 0x28ac3f44a8f8072)) (q (w 0xea41954a2b8c72 0x101c21f8b71887a 0xc142934b878c4e 0x1efc2734b998b3a) (w 0xb744a647bf8b8e 0x24a43bf89b6973f 0xbc40b049b7882a 0x1a4439582e882c3)))))) (q (q (q (q (q (w 0x160c0ac851a85d3 0x2e862b588f88e57 0x14da3b0c2dd0ec1 0x146a5dac535011e) (w 0x140c5424bb78a06 0xffc21f4bbd8a82 0x11740b084249783 0x290652084e082c3)) (q (w 0x18942a085031769 0x2f162d086729787 0x2f1e06580d30d41 0x1684181839b0741) (w 0x149a1cdc8f311aa 0xb5421143a19246 0x2f261ff84229247 0x2f2e22b82ef0845))) (q (q (w 0x17925e6c4a30bed 0x1bf433a4bcf87ce 0x2f4e16e841a97a3 0x13e25eac4ff0a1d) (w 0x140c3074bd787ce 0x8ea5edc61317b3 0x9ec0f04bdd844a 0x2f8637a833c97bf)) (q (w 0x2f8e2118029084d 0x261411d4be58c2a 0x2fa618c853497cf 0x10fa502ca050e75) (w 0x71c0ae4beb8c52 0x24ee314893a97db 0xd625f7c2ef0851 0x1b944614bf1863a)))) (q (q (q (w 0x2fce30d87d09187 0x1e6a5fac3db09f1 0xea421f4bf7956a 0x4a44e94bf9887a) (w 0x1f1c37d823a93a7 0x251e226894697f7 0x18d2253c4a714d5 0x2ffe2a68bfd8c4a)) (q (w 0x129a20cc4870831 0x11643e844a78c22 0xe1421447d18c22 0x1f8c4eb4c01884e) (w 0x301610382c09807 0x301e18e854d12f9 0x30263d28a8b06a1 0x18d2605c2250e91))) (q (q (w 0x2ff2606c6250a8e 0x2ad411e4c0f8a82 0x5e41d785b49823 0x10da609c5390a6a) (w 0x25f421f843b074a 0xe4313845106b6 0x11343448634886f 0x17ec609897d8c4e)) (q (w 0xc9c226843f0876 0x15fc28d4c138c4e 0x184c5478260982b 0xc8431a85f90c2a) (w 0x305e31280050a9a 0x18d260cc2450a35 0x10b45b086010a2a 0x307646089e89837))))) (q (q (q (q (w 0x5ac4ba4c1f8f4e 0x3086259895692eb 0x2cb25f7c61f17dd 0xffc2238b2d8c36) (w 0x120423c84269847 0x309619083588903 0x10f25b6c61916d9 0x17da613c5fd0c0a)) (q (w 0x13244a94a939526 0x11fe23f89ac92a7 0x10924d6c1170579 0x15fc5d94c2985de) (w 0x72e0e585949767 0x2fba615c49d0909 0x140c28f4c2d8806 0x30c626189a2985f))) (q (q (w 0x105a4eac61913a9 0xa6c15d4be797ce 0xffc2638b469867 0x18143314b478646) (w 0xdf41c08423186b 0x4b426a4c378c36 0x2a2613e8a889873 0x2be261dc2090b8d)) (q (w 0x10dc29c4af99182 0x153418e86270506 0x30f648b8678886f 0xd5261fc503086d) (w 0xf542aa8c4185de 0x4f428e4c43862e 0x311e18c835a988b 0x10f25e4c2ef1791)))) (q (q (q (w 0x182428c4c49880a 0x147c5f685189897 0x31362fd860917db 0x30b2627c3e706b9) (w 0x1a0c4b64c2d817a 0x128c30d842298a3 0x31560e2815c98a7 0xbfa62bc27b0579)) (q (w 0x31661aa86e5070e 0x10ec21e83270149 0x25c55240a58c52 0x316e1288b0d0526) (w 0x27bc4f084db1435 0x16d262ec29b0c72 0x108417f4c5f83ca 0x60c19e44218052))) (q (q (w 0xd8a0c1c729060e 0x2e12630c37b08da 0xa9c4b74b858c52 0x116448d4c638546) (w 0x124431c88e49237 0x2a140e1834a91cb 0x198c301834b8a36 0x319633e857f12da)) (q (w 0x319e24886390e61 0x31a6092811d0fed 0x31ae05680b50d41 0x30c624e84051861) (w 0xf761e983dd06d5 0x31b604e82430465 0x3182637c8c10ec5 0x8ec32980150d42))))))) (q (q (q (q (q (q (w 0x8ea638c2390caa 0x187c5e4477b8ef6 0x31ce13f86549793 0x1a724a7c4a1129d) (w 0xc4a63ac6f301c2 0x44c07b4c778722 0x31ee3ce852898f3 0x144210bc447042d)) (q (w 0x15a42874c7d85ba 0x320602880ee98ff 0x2fba641c15913fd 0x2dd2642c3ff088e) (w 0x2b742944b758a06 0x321e50c867495bb 0x322631c84b30ce5 0xca2477c49111dd))) (q (q (w 0xe0428c4c8b8756 0x323e2318634991b 0x265a232c46512c9 0x123c59c496584e2) (w 0x2ce625984de932f 0xb5418083b706a9 0x324e55a87a69923 0xaf264ac3a509f5)) (q (w 0x18fc3a44c97853e 0x12661b884988e93 0x32661f3845709f5 0x326e1bd83710b91) (w 0x13ea64ec9850829 0x1d724eccbcf13b2 0xe9c2db4c9f8922 0x1792650c5dd0bca)))) (q (q (q (w 0x2a4a651c58507c6 0xfb427c4a93894a 0xe340e54ca5826a 0x10861c284208397) (w 0x254a535c61514d5 0x111c5e449538896 0x30b622f8c2c9793 0x2ed23c3c4570f0d)) (q (w 0x187c5e54bb58c4a 0x301e2288c069797 0x251a61bc37f186d 0x18645d949478c4e) (w 0x2f6e3128bda9767 0x310a597c623165d 0x127c38d4c43888e 0x2ebe3118bae8e37))) (q (q (w 0x2e1a5b1c49516c5 0x4744dd4b878012 0x31963098c649377 0xe6a5d8c3651761) (w 0x100c5d7439b8976 0x31962a98c64975f 0xe6a4d4c3711351 0x2c04209439b8776)) (q (w 0xee4023894b18d6 0x2d419c833d0782 0x122424783629603 0x28fe27f8a3e994f) (w 0x287e3fe8a1f1029 0x98c04b86bb1549 0x62c11e823903a2 0x23043758ab5147a))))) (q (q (q (q (w 0x8e2654c16b044a 0x2ad4654818b0366 0x32a60b582250dd6 0x2d9c0ed89630315) (w 0x1a724b1caf302d6 0x144400b86bb012e 0x1b8c4bf88d1047a 0x2d9e0a284ff044a)) (q (w 0x89455a89411951 0x18ec1fc874c9283 0x16f42bd869d05ce 0x1ecc009833306f2) (w 0x25043cd85110a1e 0x2d9c0c6818b005e 0x1bcc0d3872f0f52 0x13fc0b5852b174a))) (q (q (w 0x2bcc0a2822512c6 0x190c1fe874c8af7 0xb9c4a5874c87fb 0x1d2c5a6872d0c7a) (w 0xfdc3f342e786f2 0x190c1fe874d0d22 0x16f40da857b05ce 0x1444287833306f2)) (q (w 0x2bcc5d289410f36 0x14ac0c6802f0316 0x8f2017c4ff02d6 0x1de420942e78296) (w 0x10544c2823e8667 0x198c332848704e2 0x1e5c0c1851086f3 0x1d643af899b0dea)))) (q (q (q (w 0x60e27f83f51532 0x2b021fec3870bed 0x190e28d863b870a 0x2a6420b8c6b194d) (w 0x8f45fb85108e5b 0x98c13282508e5f 0x1d3651d852884cb 0x149a0e8c1d303a2)) (q (w 0x1ea627f8527860e 0x14323d9c30d1441 0x17b416c87e78ada 0xd8c24684129283) (w 0x104a4b1c6a105d2 0x237c494849511c2 0x1a4435c80b6930b 0x28ee0d88150816f))) (q (q (w 0x2d36112827b18b9 0x2da5b3cc9509ed 0x2de06a80d901c2 0x2e960e781d70b8d) (w 0x86a5e2c5e91789 0x6d45824c5d91a2 0x38a64ac5c10b8e 0x292654c2510066)) (q (w 0x2482655c0070992 0x19ca656c629063a 0xc4a657c63f0972 0x25ba658c6a10e72) (w 0xaea659c4b90976 0x19a265ac7e30e4e 0xdc42704669844e 0x19f448c4cb789ca)))))) (q (q (q (w 0xa7c4d649198c4e 0x11242308818935b 0x225422a88169973 0x227c33e889c9977) (w 0x16842d288b8997b 0x268408e8a6c997f 0x5ca660c29f096e 0x41236fc69d0dbe)) (q (w 0x2b463580fb0062 0x1a6c36787710932 0x139465b839506c6 0x1e1438e86d109c2) (w 0x150c5ba40318e4a 0x47401882bc872b 0x19044cf88c50cf2 0x330414f84b70cee))) (w 0x126665c8cba8063 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,220453289377796),(13,8412530502476195242009),(23,7261835529744121292993717613133828),(24,14093749357216107241503),(33,132504104681649),(37,1950094376940568608),(41,12101501001654058819601),(50,70125667467947571225436293),(68,72239811764105944402854024),(71,127006949040225),(76,1531274456545263635),(80,12081062043),(81,73753035317191154129739940),(82,1040453574210543748),(91,47832245641220),(93,29319919473846178935898120),(118,1661854653530554376),(122,70125667467947571225600133),(124,3800484181232660586504),(128,37782695435645196773670965),(136,192970331111500),(149,11806208974137992675345),(175,126035128889805808591347780),(176,66498779297098099254927508),(182,31131979875570177766735876),(193,255046176864326375480163336233),(202,27808430103891370167140360),(209,117658348077081),(210,1294361),(211,213858904293420),(229,138554573168781),(232,13209264929288661360678),(234,170427658133519),(236,175926222913568),(239,128452426897000134244352014),(240,4612194980714644938793),(264,33852284393686771224117264),(267,968391031363379333),(269,107605761626495690282967060),(273,563003283292340255),(294,74356907868128919269482655),(304,574473094970082794893887996036),(306,170428396429350),(308,124826092160020613624643610),(310,15790975944126590918748),(311,8560320698775009566884),(321,74357498236005667501834374),(322,139101174472878),(325,139100905971886),(327,10330415389651463372805),(341,106115691282591),(343,8191219155523746390158),(348,12581008259530182959129),(371,11363649242107861958661),(372,30225949719762040749342724),(409,27808430166968156451012616),(411,107598382897330015296585737),(413,12544222866021097775172),(418,74357940935341591244529842),(419,194071990485086),(421,604186074354943536045479067816),(424,12101392913613734617113),(433,224306412503116),(442,945814603091556729632995000364),(444,42540427933790804630471768255534235668),(449,14056905428455328612372),(458,9076870067985376272585),(461,1860048774350102601),(463,224854020571180),(464,1544795152240623686),(485,106397573627092320303743008),(494,123709689569481),(510,9445872497405053149372),(524,12544781312374891642900),(528,125359158239381),(530,990910679573102740),(534,77380587570808037050065044),(539,1040455773166575784),(541,122060287959238),(544,123709488226505),(562,77380144799410671112683673),(571,74357940935342691024781490),(573,1020100375804530819952653279273),(575,9445746396066468855963),(576,9002997515050206584980),(577,1153056760108064921),(588,119302783664152),(595,1139528917520588948),(616,4949492321115697447297210518143173),(620,1531274456948449348),(631,76473782561664169179316385),(640,222108194734179),(644,29319919527918514005606420),(654,1062977070777794724),(657,6287794582671144164476847489335300),(659,13208364209366475923529),(663,69823731201487537983512728),(664,10920801280799883444249),(665,4612194985665198800944),(669,1265547233580154912),(701,108202661339683947062591529),(761,1927607717301207090),(763,1153060608667254972),(797,995412079304810661),(801,4949492321115697447302158857339077),(811,114852565098902885036040252),(815,89464680070542517336350758),(820,11363577188362718978073),(822,1387155418501259289),(829,115465624137406452391788606),(840,213856219611140),(841,213856689471492),(842,1253428),(843,3481897),(844,1026930671908069381),(846,222652312633348),(847,3318039),(848,224851335888900),(849,1612349146651058246),(850,563000535318757408),(851,105559626096665),(852,216060075294796),(853,188574432346206),(854,14362091615),(855,1540284404713824326),(856,9002984002601855197205),(858,3318025),(861,196819494387719),(863,1720442135448969310),(866,3449113),(868,3514649),(869,3547417),(872,3383583),(874,3318049),(876,3252517),(879,30829305680793252013326340),(882,8560262142083443769477),(883,4612194985664729186352),(885,3547433),(886,220458121805900),(887,216057927548972),(888,1711498158918287452),(889,222105241501740),(890,3481929),(891,222657145061452),(892,167679415926828),(894,3137895),(895,4612100396326712680473),(898,162181857787948),(899,2548009),(901,1481701871268823048),(904,1589824000614875206),(905,218259904036963),(909,77380587593325485431103688),(915,3547457),(916,13208332683068834390054),(917,73753367372096930460377261),(918,56494238584414953737772551930726752262),(919,30528992813381748808515604),(920,4501501003276764282912),(922,3252551),(923,3318087),(927,3023177),(928,98961750958101),(929,2941257),(931,224307217989731),(932,1878054926790836274),(933,217709342736460),(934,13209264933140576059430),(935,3318109),(936,15385039458423552778281),(937,959377234770149510),(938,185273749717068),(941,29319845686892426971840520),(942,4612100396326377136148),(944,32644723786275777512284196),(946,126454441230361),(948,855771900802089055),(950,127008962560166),(954,138542827675701),(956,1535771458297954312),(957,762589200042650530362150666244),(960,105563719991321),(962,3514721),(963,8892362091552025682056),(965,633901773896676373164203933900),(966,633901773527669425848832401556),(967,72846082639502610793832584),(969,98967322034241),(970,3449189),(971,3481957),(974,2941225),(976,3449191),(977,3481959),(980,13208364209366677250121),(984,3481969),(985,255042852133805447216663412740),(987,33854018585804027250196524),(991,34156213124709237045723168),(992,8486403092793753395252),(995,1860053722890649650),(996,98964435640381),(997,77380144799411771899838671),(998,1914089222039158820),(999,1391671665264181284),(1000,1139534415078768788),(1001,1391679912071176228),(1002,106389641527147772022104089),(1004,1445673074249859080),(1005,9003002017000365129797),(1010,15975263202941212065817),(1011,13134590742771008118852),(1017,8855121781692070961176),(1022,900799093062967305),(1077,116553870114840),(1119,12618036868861838114889),(1120,3547447),(1121,574473094970082798742581878982),(1122,210015110283326),(1123,210015110283295),(1124,114860497212369227316109380),(1125,3121509),(1126,210013029818430),(1127,110511187443849),(1128,3416421),(1129,125354929586201),(1130,3383639),(1131,1544774809060671496),(1132,3383607),(1133,2547993),(1134,37783433354950489835978772),(1135,3416445),(1136,14020088513049064480837),(1137,37783433354953239219109968),(1138,4612172460519766794272),(1139,1720442135448969278),(1140,15385147566807594008612),(1141,102265185853589),(1142,123710025072799),(1143,12544348973408069525524),(1144,19647332235247982129479712),(1145,3383679),(1146,3137917),(1147,7969952822025367494789),(1148,4612194984565083340848),(1149,37783433377478385121067088),(1150,10268180520),(1151,194071185047614),(1152,8744711522236567945300),(1153,141304223498304),(1154,141295566454848),(1155,9445872512251077689564),(1156,119302649348120),(1157,119307280056392),(1158,119303454654488),(1159,3121473),(1160,74357239914028594649227462),(1161,869283249036984350),(1162,3137889),(1163,1724931989905735712),(1164,1139543212446908631),(1165,1153056760108163285),(1166,176479804309566),(1167,3121461),(1168,9076811514592278274246),(1169,9003002018649834405957),(1170,2548021),(1171,1603336998251692068),(1172,3416405),(1173,2892117),(1174,1049422282772512792),(1175,73753182891143743537709225),(1176,74357498236005668642955430),(1177,29319919527907518889558048),(1178,1445708813008764960),(1179,2629941),(1180,15827743316089871400992),(1181,1040450275608510665),(1182,4295295000),(1183,210015110414430),(1184,13134590742770001485897),(1185,3449173),(1186,1535756613347213332),(1187,123709488251039),(1188,1108020213004820678),(1189,3136320334185749331972),(1190,29319845709414273399390228),(1191,73752777004220180550230217),(1192,210015110414398),(1193,1013428127148531847),(1194,210014908956737),(1195,210015110283329),(1196,3137857),(1197,4058707070319363227680),(1198,2629943),(1199,1253416),(1200,977380085454143540),(1201,462804790228361884578406481622531705978884),(1202,1153060607592603709),(1203,1387155418031357977),(1204,3137905),(1205,34156213174254881468891184),(1206,9445872508951536042172),(1207,3320765255823988736044),(1208,3800322039550977507336),(1209,117110136283270),(1210,3800466176181476532265),(1211,12101573072442572177416),(1212,77380587606836832189661356),(1213,1720437186975481918),(1214,1099010815800647895),(1215,3416373),(1216,9445872508950931939516),(1217,116556621946973),(1218,15385147574503101579341),(1219,25692699239112873404039188),(1220,3136315825087020564500),(1221,119307279974472),(1222,1535786853340037188),(1223,30528992889958886600376340),(1224,1080969466973855761),(1225,279804976653788186213557207060),(1226,3514709),(1227,12987016787981436035104),(1228,1013428677844189343),(1229,3383655),(1230,2941285),(1231,210013231210558),(1232,210013029646387),(1233,9335052421375286984858),(1234,77380587521269540660576461),(1235,1531270607113969684),(1236,14021128846212858519629),(1237,4169459608299785142320),(1238,1441187618913247257),(1239,131957435981998),(1240,131407076188334),(1241,77380144857964063808397509),(1242,73752518749803148616515732),(1243,29319845718424222372724756),(1244,77379554463061318557016224),(1245,495449289687171103),(1246,126045754128802428943106068),(1247,1860047126156558406),(1248,10920927384338228887560),(1249,102770058244436240212721684),(1250,2398355985748044595232),(1251,4095641104608263618604),(1252,1391681012522254396),(1253,1753113),(1254,292766964684947476),(1255,963862685744357416),(1256,117108257235078),(1257,7969898750789071044753),(1258,9445872513900143747260),(1259,208915598639164),(1260,3568467720956407339791542307979041972538581052),(1261,1855545176266244144),(1262,138555311251631),(1263,4612235516961863745596),(1264,4612100385331260833830),(1265,210015110225951),(1266,1612350795918647366),(1267,3800484180132679155720),(1268,170428664791078),(1269,14020088513050473963612),(1270,169878908977190),(1271,292766964483670048),(1272,1612356293946564678),(1273,1531305793096949828),(1274,2531625),(1275,279804976653788186214161260582),(1276,73752444949314404689027219),(1277,67707742001203571661725838),(1278,292761466791313440),(1279,9335097462319832473764),(1280,74357940935341590908985522),(1281,1540284404713799750),(1282,1481737609557983302),(1283,1387154318989631508),(1284,138555311210671),(1285,33854018585810625662386222),(1286,3137879),(1287,1724930340168548422),(1288,1441205211434975263),(1289,3449161),(1290,2892105),(1291,29319919473868721944264712),(1292,3137847),(1293,549490835746865190),(1294,86871619854360),(1295,900803498021822473),(1296,3320765255821304053764),(1297,623995533130310267332200071364),(1298,810742502202318997),(1299,3449129),(1300,77380587521266241387438240),(1301,210564866080828),(1302,623994323909329235074650570885),(1303,169328817643556),(1304,3579082729299831734292),(1305,2793801),(1306,14020088513050473963580),(1307,76473561146694288360972484),(1308,9445872513900344090685),(1309,10773348927599706152964),(1310,170428463489062),(1311,13134545706772720951337),(1312,4501442454832206561312),(1313,29319919527918515347783700),(1314,1724931989905834064),(1315,1603349094557589572),(1316,3514711),(1317,11363577184513824161817),(1318,10920927384338698674214),(1319,77380144799411771631329440),(1320,117660629598233),(1321,77379554463065167451390111),(1322,1711436585461653596),(1323,170428664815654),(1324,77380144799408473029337248),(1325,76473634987712128990462130),(1326,563003283091013663),(1327,13134568224770857803817),(1328,8412616123095850721344),(1329,1153056760108196056),(1330,9445602264932790042685),(1331,238048428572710),(1332,1540282755446382662),(1333,120960709206164),(1334,19647332235247982129446932),(1335,92369580261401),(1336,26642423812),(1337,12987016787981905764384),(1338,108312969494662),(1339,633901471333153050184327495884),(1340,140753059373269),(1341,117658348167263),(1342,11879637126),(1343,37783433354935644885319712),(1344,37783433354935644281241632),(1345,1080990368634101844),(1346,1062977070778040516),(1347,227055459901478),(1348,14020088513050473668653),(1349,3514697),(1350,2695465),(1351,9076843046387410083975),(1352,7969952822025031950489),(1353,77380587521266241387331744),(1354,9445818464107210014801),(1355,1040433780048076967),(1356,12544240884268099321929),(1357,2007092),(1358,131957436063918),(1359,40546159957512829663711936759556907028),(1360,12101519022650443767878),(1361,217707194990636),(1362,2140029502323630850052),(1363,218254266122244),(1364,15053002578593220976646),(1365,945823066384058867567972327468),(1366,77380144857962415681773744),(1367,12101573072442572193800),(1368,99136086609449551411879961),(1369,13134644785966536564809),(1370,3547445),(1371,900799097895395409),(1372,1612349146651205670),(1373,109413085282471),(1374,1245271),(1375,2531609),(1376,954875284611965093),(1377,851279296895164548),(1378,29319845686869884097691656),(1379,8560320698775009263749),(1380,70126220906302428157116551),(1381,77380587570812985120686244),(1382,139103053717710),(1383,1108007568621101269),(1384,14899929301),(1385,2007164),(1386,127007083520025),(1387,1080943079768596521),(1388,4949492321115697447279616184352933),(1389,9445872510601272983675),(1390,4058747620860099018790),(1391,9445746396616224669791),(1392,9076870068535266418886),(1393,1067478469435760772),(1394,8855301925678172479529),(1395,15384967400829514850324),(1396,6653437517734143567478510691319833),(1397,108211847827261846859669536),(1398,14905424107008606674981),(1399,1837530776884428881),(1400,1130538760897487046),(1401,1612349146651205673),(1402,1607835650211070020),(1403,1585320401323024416),(1404,170981440864318),(1405,4575067281746565644332),(1406,11806425149670160670752),(1407,968371786755506323),(1408,56498842691394982334881363083191984149),(1409,153383080083460),(1410,37480722248671019093557292),(1411,841827035144207538489986695172),(1412,15090697706921468829704),(1413,405366852517306372),(1414,1396172513696170031),(1415,261234070107922436),(1416,12544240884268098854917),(1417,4612122919274463871008),(1418,436899197338763296),(1419,14020088513050138124341),(1420,224851805650948),(1421,1585320401255964704),(1422,1153060605445120093),(1423,8191210140627843031175),(1424,1013431426489106636),(1425,77379554490087314904653984),(1426,1572927),(1427,1612345298024710185),(1428,77379554463060768935116959),(1429,4612194984565821636688),(1430,9335025395928628043977),(1431,8117540287063797440645),(1432,122609976574111),(1433,1035950524204638342),(1434,170432557203494),(1435,99135643833552435346219033),(1436,1585320401323090000),(1437,972894631594852500),(1438,12987070831176964505632),(1439,1711436585461653564),(1440,34155733477832074415423532),(1441,972895730905170079),(1442,1711436584052031547),(1443,8523409190731657158863),(1444,210014908588079),(1445,12544200348022021038105),(1446,563003284097769510),(1447,210013029646395),(1448,210027525054511),(1449,905307647540011140),(1450,20804231206),(1451,1040453574143418569),(1452,981902929958609095),(1453,1108007568553976009),(1454,76473782561672966145056988),(1455,1612345296145506342),(1456,9335065929974743072916),(1457,1878069770868924493),(1458,1711436584052072507),(1459,9445746396616225054880),(1460,10330559509787811454981),(1461,841829755485587614731245502468),(1462,9445872513900143747292),(1463,9076811512392851906713),(1464,609136020532996765652469997702),(1465,1603340847884836932),(1467,14094897806459651350560),(1468,1441220604597854240),(1469,114861087508179586625601596),(1470,10920657160112907026437),(1471,1531274456545304595),(1472,1932097572630167583),(1473,10920927381589449711621),(1474,127008023158985),(1475,1035946675981058195),(1476,14094897793815267631136),(1477,118761684983879),(1478,210014103388219),(1479,33853944789827131569438764),(1480,33853944789827131770781740),(1481,7707949547534089733677800754200668),(1482,1819489987478298665),(1483,29319919473868721810046984),(1484,13208377720165357969481),(1485,19647332181198188725927944),(1486,217709812637772),(1487,250093207781356229803358027796),(1488,4612194980716792643632),(1489,1333122117302255624),(1490,1657386790648406055),(1491,210022760923230),(1492,122060287959111),(1493,132505782591689),(1494,604183655912936430039030988932),(1495,8412688192242479177875),(1496,138553499295951),(1497,9445872508951535780027),(1498,1071984270166999137),(1499,9003074085041173471396),(1500,1477288984572379144),(1501,2941239),(1502,129757876101316),(1503,222657614962764),(1504,1108004270019092678),(1505,130857387728993),(1506,1720437186371412047),(1507,224855966556164),(1508,1031445275377049801),(1509,8449622216635707965641),(1510,9445872506202488479932),(1511,77380144848956865694474416),(1512,197370525368382),(1513,12544240884268099248148),(1514,1603340847884836900),(1515,77380144799411771631280288),(1516,75566940623003906559590578),(1517,1126026915805282482),(1518,169328817643540),(1519,4612194980714980483113),(1520,1914069978505052168),(1521,9003002018649834406021),(1522,990910679573217413),(1523,25692699239116721896177684),(1524,74357719601440902302261449),(1525,1040450275608510662),(1526,604184865318429929681886445700),(1527,8449581680390569533588),(1528,70126220906306276448305288),(1529,9335065929974743187604),(1530,77379554490087314904318097),(1531,2924853),(1532,1108004270019068111),(1533,36875853429412795251048468),(1534,1153055660596584664),(1535,1153055660529352905),(1536,9002984002601856114836),(1537,237502900961340),(1538,11806208975237504303121),(1539,1040449725181534344),(1540,13245091046183726817305),(1541,1878068121400131637),(1542,1153055661200564440),(1543,1153055660529459416),(1544,1950087779065298964),(1545,8560329705975069728903),(1546,76473561187228334476247204),(1547,1153048512697016455),(1548,73753182904656193364926645),(1549,42540427918930990282003340103442391188),(1550,238048629899302),(1551,197366699671590),(1552,1720443783642538049),(1553,1139528917520589001),(1554,70126220906298579530875015),(1555,138003609223383),(1556,8449599696438547783828),(1557,76473782476094126723580058),(1558,1031441426146336915),(1559,9003056070092773687460),(1560,1139534415481462938),(1561,175926223011888),(1562,9445872510601273245907),(1563,9445872495206566863053),(1564,68010305583082145873928345),(1565,13577312605486631624745),(1566,4058720597062372016160),(1567,1040457422434017448),(1568,70126147119328882568274118),(1569,8892362086054467592393),(1570,1062977070777794597),(1571,70126220906302428560302216),(1572,1108007568822436055),(1573,9003074085041039106244),(1574,70126147096801536703266948),(1575,72846340934460285912645768),(1576,9335137994716412084412),(1577,9335065929974743187652),(1578,810740302977540228),(1579,11806479192865823432736),(1580,586853704731496090487578239174),(1581,6287802012427000061084647896956932),(1582,126041880375618785197236244),(1583,131957436039345),(1584,1837528577726980174),(1585,405366852517617708),(1586,9335137994716076212392),(1587,4612181467719021535264),(1588,711647912471830561),(1589,1842018980395655174),(1590,12483715221),(1591,2793783),(1592,517280375533267470266346813816649917022214),(1593,14020088513049064284205),(1594,3209994702895569846276),(1595,12027736547755672788998),(1596,972861642084778017),(1597,1337629569381580838),(1598,13134536697925339783204),(1599,1603411766250586148),(1600,10330361346455935025169),(1601,9335097462319832539309),(1602,1031442526463664276),(1603,170982246301758),(1604,1720443784515035223),(1605,1076477972109123718),(1606,73753035317191154398240964),(1607,9445840985403613257929),(1608,8560262138227098968133),(1609,2941237),(1610,7464233777429770628539699872514124),(1611,1441187618913255455),(1612,77380144799410671918325920),(1613,1657386791521067056),(1614,1391662868097286164),(1615,4612122914324513988628),(1616,77380144848956866029813934),(1617,77380587593332632860598448),(1618,77380144799411771630887057),(1619,1837521980522930254),(1620,767606847874518218509843103762),(1621,8523409190731656716435),(1622,8523409192380991725769),(1623,210014103625815),(1624,30830486416546749686530052),(1625,3505273228957730586668),(1626,1715907196317302832),(1628,119311306506264),(1630,1157541660789178452),(1631,131956831281231)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2687362,get4 s2687362 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2687362 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x216a34dc0b314d9 0x1fc2367c8a3028a 0x47414f80310096 0x71c0dd85de8063) (w 0x177e34886b28097 0xb9c0a2805b80b6 0x1a7436d46b3847a 0x61c008814f829e)) (q (w 0x61e0598a4b0d66 0x290a359c3c90b8d 0x19e2257c4af0912 0xc0c19c47718966) (w 0x321c51e4b758772 0x321e0b785a7054e 0x8f21fec38507f9 0x32ee1128cb7828a))) (q (q (w 0x25ba660c797147d 0x2cc4174cc38aea 0x294195843a998b 0x8ec00a814e998f) (w 0x31ac3a34cc98472 0xa32665c3070612 0x14e2666c1a9035a 0x333e3148177064e)) (q (w 0x28822d5c1d30b55 0x741ab4cd185ae 0xca21abc2f1084a 0x1cd41894cd38076) (w 0x5ac51e4cd58e96 0x336631c88e699af 0x15ea2b9c57312dd 0x335c11c82a30372)))) (q (q (q (w 0x266c46c897f044a 0x1b8c468850f0dc2 0x60a66dc4ff028a 0x336c0c54cdd85ba) (w 0x33862b585c299bf 0x2a56ccad90a35 0x2f8a671c0290136 0x3396251861b07fe)) (q (w 0x339e0db81b90a1d 0x33a61398279073d 0x337a49bc9370575 0x5b266fc16b028a) (w 0x1bfa675c2270452 0x15c5cd4ced8922 0x9f44b74cef8246 0xb7451f4cf184ea))) (q (q (w 0x177e2ef805899e7 0x94267ac1230581 0x23044cd8b5f96be 0x33e602b819099ef) (w 0x25ba67dc4570f1d 0x1e7455c4cfd8b3e 0x26742bd479d949a 0x9fc13b814517aa)) (q (w 0x2d3267fc56b03c2 0x25c6644d0182d6 0x5c41128cd70476 0x9ec52b8a89146a) (w 0x1fc455a88c10c72 0xa6c66c87e911be 0x33261808ab09513 0x239a66cc3c91671))))) (q (q (q (q (w 0x1fb451a85c30566 0x266c3d188df0f72 0x18e42cd856b0f3e 0x15bc2b6896e8567) (w 0x283e50786be9a07 0x1722159c2b313c9 0x1e842934d058786 0x1afc50787eb0bda)) (q (w 0x8e2293c3070b36 0x32d451a4a0f828a 0x342601e832a9a0f 0x942685c2dd082d) (w 0x16943394d0d8456 0xb745734d0f896a 0x123426c4d118166 0x12e421844d985ba))) (q (q (w 0x6421fdc30707f6 0xf420a0c14103fe 0xb9428847558eaa 0x16842e34d13828e) (w 0xd0268bc3931a2b 0x5a45534d1980ae 0x82415d4d1b9546 0x347e1de896e9a3b)) (q (w 0xaea690c6390d7d 0x1702691c27d040a 0x315a692c5c7036a 0x1dcc24b4c578246) (w 0x1dce1bb86ed8dda 0xce2693c48f09cd 0x5ca1c9c393072e 0xa5437943978e0a)))) (q (q (q (w 0x27c44734705853a 0x26161fa89849a53 0xcca695c5fb0879 0x179c2944333876e) (w 0x34be2cd86bf1a5b 0x69e0d387150501 0x8e238ac0e1154d 0x2ad415d8a3d0302)) (q (w 0x32a2698c7271182 0x5a434e4b039606 0x34d60dc85c89a67 0x3012493c2dd124d) (w 0xf40854d37824a 0x34ee05a8aa69a73 0x1a82576c6f715d9 0xd8424b4d3d81c2))) (q (q (w 0x15de2bb865286c3 0x64269fc63f0f8d 0x2f1c6534d4180a2 0x350e31e8652978f) (w 0x19d26a2c59b1929 0x28ec0c74d478536 0x52411f4a3b831a 0xad44d04d4984f2)) (q (w 0x15de13e8576856b 0x352e16f83031441 0x2df26a6c2670f8d 0x540c84b7d801e) (w 0xe642e04d4f801e 0x7dc5514d518722 0x4fc13c823e83ef 0xe6431f83629aa7)))))) (q (q (q (q (q (w 0x34fa6aac6790cee 0xb7416b8d4b1996 0x2d3a665c0ad07ea 0x4fc2914b4f8546) (w 0x19da69fc145044a 0x62a6abc64104c6 0xa6c12782810366 0x356e1c884e49ab3)) (q (w 0xf646aec3e306d5 0x140628087c69abf 0x358610181f91545 0x358e24a848d0e95) (w 0x6320fbc20103ed 0x2a8c0fb81cf0bbe 0xd7c1b04201954e 0x5b4100818a86bf))) (q (q (w 0x105c1bb82e88403 0x93c15d4361882a 0xb5c1848d4a9acb 0x359e09688249a97) (w 0x35a6019802d0319 0x1dce20a8773082d 0x315264dcc9b0dd9 0x11b464d40238046)) (q (w 0x19c42964c559a2e 0xcf2338c16b19ae 0x14b264dc309008e 0x166c2804d6b82d6) (w 0x180c28c45018cde 0x35b629f85188cdf 0x35b26b7c58d02b9 0x2d540fb4d6d8a06)))) (q (q (q (w 0x7de55385df030a 0x20322efc22b1a99 0x244e489881b0266 0xd525aac2090b91) (w 0x4cc4124d4d8aa2 0x160c28d4d719066 0x30ba6b9c55702a6 0x9e43794c2f8a8a)) (q (w 0x2cc4374d7584e6 0x2cc43a4d779036 0x1d0440548759042 0x21c4059881c9af3) (w 0x359e6b388329af7 0x35f641281290fe9 0x17da6bfc563179d 0x158c2f14d818386))) (q (q (w 0x641b04d8387ce 0x9e40a482389b0b 0x36261f2836a9b0f 0x53e00c8279029d) (w 0x33422cfc59f0b8d 0x2c43504cd185be 0x168c33a4d8b8156 0x1d263a387489b1b)) (q (w 0xc3435f863f0dd9 0x3646265836a9b1f 0xaea6c9c2351af1 0x2d45524d959692) (w 0x235c2184d97815a 0xf542db48d7860e 0x334435087489b33 0x14da3a4c2df05ba))))) (q (q (q (q (w 0x54c4ff4d9b935e 0x8ae1158cb29b3b 0x2db26cfc5af0a6d 0x166c4f84da18d06) (w 0x15fc2ab851a93e3 0x291e52389ea8aaf 0x13ca46bc4ad11ad 0xd9c1c084fb1872)) (q (w 0x30e63c5866306ca 0x14426d1c7270f89 0x24ac66c451195ea 0x1c463888cd895eb) (w 0x1ea419c85991529 0x2eec55c47a9860e 0x15ce2b88572952b 0x9b24c6c98d0825))) (q (q (w 0x104c4c689950bce 0x368c160426d8ad6 0xe6c39d8b749b4b 0x36a60eb86749b4f) (w 0x20a26d5c013082d 0xbec5114dad84aa 0x1e8c3f7867a9b5f 0x1694218876b1492)) (q (w 0x263233dc30d0976 0xb7427f87a90ad2 0x1d7c37a87591336 0x14723d4c3f51532) (w 0x12a24c6c58105da 0x2a5c6cf4db188e6 0x180c3238d9f835e 0x36d6252836a9b67)))) (q (q (q (w 0x52c4c44db7893a 0x28365068a689b73 0xcb2534c29d1b29 0x36561ac835d0746) (w 0x147a6ddc5bd162d 0x2a826dec5f50bfe 0x2f4455c4aa18e7a 0x36fe06a881a9573)) (q (w 0x25ba6e0c1c10b29 0x12344b74dc38b42 0xb741364dc5892a 0x32c62d08cb084db) (w 0xc1c45f85e70741 0x166c25983a18a4e 0x105449584de9b8f 0x37261f184fa9257))) (q (q (w 0x2f5a3ecc7d90579 0x9744054bd788c6 0x2f3a6e6c0d51b97 0xc3c3d94c5998b2) (w 0x373e37e897a8f67 0x1bd429180110679 0x1d7c13c82731182 0x262420b8be70ec6)) (q (w 0x18fc2934523844a 0x3642918cd10972 0xfd4183867b01c2 0x6420b467b8536) (w 0x25fc494823d06c2 0x49410682c09313 0x374e2c5836a9ba3 0xfd411280d91311))))))) (q (q (q (q (q (q (w 0x36e61728db89bab 0x104c357848f1aa9 0x23044948a490fe2 0x1abe1fa87090e1e) (w 0xf3c09289351ba1 0x8ec0a78a4a9493 0xb945e3414f8166 0x2f1e1fa8417082a)) (q (w 0x4126e8c3290a79 0x3ee07d871d0da2 0x24a45738d85047d 0xb0c38f810592fe) (w 0xbb433786628da3 0x2992337c6190b16 0x6dc0d34a658522 0x20ca6ebc2631b0b))) (q (q (w 0xc2419c4dd98cfe 0x37761e186ec9bb7 0x1d6439d83390826 0x378623384f89bbf) (w 0x1cb21d0c59b0741 0x1dac49486f51bb6 0x376e16e83f50ece 0xb743a3c6a10e8d)) (q (w 0x378e5f38bfb05be 0x6742ab8ca305fd 0x1e3c37283550336 0x2e9c5da455787ce) (w 0x328e4cd802e974f 0x8f439786fb05ca 0x8940a284ff19b6 0x34fe0a18d3e9bcb)))) (q (q (q (w 0x6340178bbb03ed 0x8940a28cdf19b6 0x19c42184de782d6 0x19c646c88d51336) (w 0x37a60a282dd130d 0x18fc46a8d4b1405 0x8ec5f38de30df6 0x177c69f4d4b87ea)) (q (w 0x177e3b187591182 0x177a4a2c9450829 0x8ec11e81430e8e 0x177e1128763156a) (w 0x8e23a3c25b1015 0x335c1518d3f1ab2 0x89446086eb156a 0xba41b784de9ab3))) (q (q (w 0x7dc4ca8daa85d3 0x8f40c5818d0e06 0x1b8c66b82a31a7e 0x5ac11289890e12) (w 0x11a431a41f79bca 0xaba6d5c6250a9a 0xabe2d883af0766 0x7b40f789fb0ed9)) (q (w 0x20aa6f1c5b503d6 0xd46584deb8e8e 0x329c3bf8cd89963 0xc243968c6b1252) (w 0xf246d38ddb1406 0x10526edc2dd07ea 0x328a57ac3f515ea 0x143c3cd87910dd6))))) (q (q (q (q (w 0x328e11284ff028a 0x378a557c055155d 0x322c1414de3855e 0x37b606a8dea9917) (w 0x2792640c1211901 0x263a3d9ccaf0f66 0x37a66f48caf8bde 0x37a26f7c54d191d)) (q (w 0x13e26f4c14505ba 0x94c4144df18226 0x2ad43cb821a9be7 0x10546fac7630ebe) (w 0x37e62cc8bb49bef 0x86a6fdcab5047d 0x323a6fec23f12ca 0x11fc6154c8f8ab2))) (q (q (w 0x11a442b447f898a 0x32741734c2b901e 0x354466a4c9d816a 0xb946578c9c9aa3) (w 0x35bc28f4c9d816a 0x147a6b7c6190a32 0x30526ffc2f302b6 0x55c6174c158c32)) (q (w 0x1dfc26f4c2f85e6 0x1e8c689802e9c03 0x1c2438688d10d2e 0x344e112814509fe) (w 0x286a701c7f11a5d 0x23cc6974e058c6e 0x3640fb4d2f9336 0x86a0fbc3f501c2)))) (q (q (q (w 0x24a44688415163a 0x366c29c421b92fe 0x381e2c2836a963b 0x28da021cbb30085) (w 0x36ac12f4a3785da 0x35566aa8a029767 0x6ba704cdab1015 0x180c3238bb50b5e)) (q (w 0x1d045214e0b8b0e 0xfd47058667090e 0x1cc2705cded0246 0x180c31b8bb50b32) (w 0x382c2fb8665090e 0x20cc6f684b30246 0x20b470486251bde 0x356c5e34e098a8e))) (q (q (w 0x23544ca87851406 0x2cc11f86fb0e06 0x2f1e25983f5028a 0x9c46f681231052) (w 0x202c3128def1066 0x48c5e34e0b9b56 0x38247058834978f 0x77407d4e09905a)) (q (w 0x1bcc36689bb1422 0x37434e8003172a 0x47413c8273162a 0x2d4259829f0062) (w 0x23cc6aa40dd815a 0x8f435086fb11aa 0x36411283f51b72 0x382207dc4b30536)))))) (q (q (q (q (q (w 0x16b45f441dd8cfa 0x77630881dc8d9b 0x290a485c90b04bd 0x335a5f4c0b30246) (w 0x36e614d8d559a26 0x242c31a4e09903e 0x382e4928cd69217 0x1c042b4879717a9)) (q (w 0x38360a2823f06f2 0x20d46f68db9106d 0x25644d041dd83ba 0x7760ee88289343) (w 0x179202cc12500b1 0x2b6428d83530376 0x190c2a98503177a 0x154c2818bbd17fa))) (q (q (w 0x17fc1a589d486a7 0x19f42bf86190bfa 0xa4c63a434b8aa6 0x230466b8b0d01b2) (w 0x25143b1813f0286 0xa4e11283f5082a 0x1c3c357878505d1 0x31ac14d8a570966)) (q (w 0x38414980b5015a 0x97c234888f02d6 0x141c6f682b11216 0x15fc6328353090e) (w 0x19f41a58635081a 0xba60ee85530c32 0x26da321c00502b9 0x21bc091848707ea)))) (q (q (q (w 0x204464787411bda 0x18d4174896110d2 0x19f42a98c650696 0x146a0eec1dd0c32) (w 0x209a0ddcad90376 0x337441a41dd83ba 0xa544e342e9906e 0x1d82357c6770ce6)) (q (w 0x121c1744761828a 0x14442f7823885d3 0x1a843b18ca7156a 0x1cf45ba8c9b0e5a) (w 0xfd40a282dd0ea2 0x2aaa288c0ad016a 0x2a2c31b88bf16ea 0x1e6433388d511e6))) (q (q (w 0x1d8428984870f22 0x5146f684b307ea 0x23cc4aa472d85ba 0x18dc54c87590ec3) (w 0x15a42fb8665090e 0x37a428882790e5a 0x19f430885b907ea 0x25d2396cded0966)) (q (w 0x1cb441a4811860e 0xfd42888de88e5b 0x24a437a8b008a23 0xc0c50187670ed6) (w 0x352c6358411194e 0x89407080d91022 0x144441a430387ea 0x774414872d04e2))))) (q (q (q (q (w 0x1541b883d08a23 0x60c19e833906be 0x79c4fd4183860e 0x20dc24387a883cf) (w 0x2ff431a85fd0cce 0x19f4308879308ce 0x359a1afc8331bda 0x17dc2ea84fb01be)) (q (w 0x151c704846705d2 0x2cc33e883306be 0xd7e1fa8ded1bd2 0x297c3cd8ab5145d) (w 0xba42fe86630ad2 0x1e4c2338bfd0c6a 0x37b416e81450c22 0x151c0c1883685d3))) (q (q (w 0x1d5c3bb883305d2 0x1d4439e8c9b18d6 0x37a416e835f04e2 0x19f42dc864d07ea) (w 0x20a441a81dd0a22 0x146c1fe8ac08307 0x18444ea8603150a 0xba62a9857f0cfa)) (q (w 0x4f42958c930471 0xd7e28c851d09fa 0x37b41b8c811106d 0x104c338875887a3) (w 0x8940b5835f05aa 0x97c23388ad060e 0x37b415883f507a2 0x15fc6328353090e)))) (q (q (q (w 0xd2c30885530c6a 0xcbc17482710cfa 0x2044437435f881a 0x21cc12f846707a3) (w 0xd2c1a9863506be 0x60c2bf855318ca 0x7746f682b1081a 0x60e413867d0c22)) (q (w 0x37da0eec53f176d 0xad4521435387ea 0x10543ac88f30966 0x36ac41042b587ea) (w 0xad44a2435f9122 0x10543b18ab5047e 0x15bc62d42b587ea 0x35a46a88a028a23))) (q (q (w 0x86c37187670f76 0x123c24480d506be 0x514292861107ea 0x1534485472d8ad2) (w 0xac42fb872d1116 0x1cb66f686250c22 0x264c66a84dd1a29 0x280c1af80350412)) (q (w 0x14941fa8489178e 0x644075881a89bb 0x222c10489931b56 0x105c17184dd115e) (w 0x235434b87b1132a 0x8fc37d87010e06 0xfd40a2872d04e2 0xd8226ecded0c22)))))))) (q (q (q (q (q (q (q (w 0x1fa4365892916d2 0x18dc5d343618fe2 0x9c46fd472d8c06 0x1dde6f288b88eaf) (w 0x35a450186bf1aa1 0x1b8c3b387bb0fd2 0x123c24487770436 0x1dde0a283f50966)) (q (w 0x86c3d4c7bb0b85 0x22bc45682090b36 0x15a431b83530eee 0x37b41fa85f70cce) (w 0x280c01a80fa86a7 0x105c17186fb11aa 0x51411f8703132a 0x31546c7477787ea))) (q (q (w 0x22bc456820913ca 0x105420b82e30eee 0x266c47987b1132a 0x8fc37d87010e06) (w 0xfd40a2835304e2 0xd4e6f686110c9a 0x20ca3bbcdb91171 0x121c26e490b856a)) (q (w 0x20d46f681451216 0x121c1a944dd8306 0x20d46f681451216 0x14421a9c18309ba) (w 0x344c0b58ca301c2 0x20d46d58837044a 0x2d46bc8839105a 0x18440c1835309bb)))) (q (q (q (w 0x1ddc6f643539bda 0x86c2b487a88a23 0x8a43d9421b8bee 0x1bec5fd899b11e6) (w 0x9c4706823f0c6e 0x263c17282e30436 0x5141fa84ff0b36 0x20b210dcded0412)) (q (w 0x1dde30886251bde 0x15bc32f816d106d 0x37d411482270dd6 0x10544a28c9d0ec6) (w 0x86c41b47a9828a 0xfd428887a9090e 0x1ddc41a86111bda 0x60c26e83530306))) (q (q (w 0x37ba10dcded0c22 0x132c27943538c4a 0x86c41344dd87a6 0x22c0f182208437) (w 0x38407d41e38126 0x20d40a282b5091e 0x86c33f88331bda 0x197c3838a3c81f7)) (q (w 0x3592288c29702ca 0x8e44fb897f0e3e 0x824070869d1aea 0x1dde2888225028a) (w 0x1dda3d4c5a31b85 0xaea3bbc0b5015a 0x1ddc41c47b38e3e 0x274c401490b9bda))))) (q (q (q (q (w 0x37c14d884b1492 0x22ac6bd84b308d2 0x29c485888d116a 0x19fc6f6818301f6) (w 0x274c3fc40fb8436 0x37c14d883d1492 0x3ee07d88268437 0x162c1c28c4506f1)) (q (w 0x7344b743798cde 0x1b42485c1af071e 0x1b461fa80d30196 0x18dc39686af1171) (w 0x184413882790cce 0xdd46ad8a028d5f 0x7d40ff87670efe 0xd8435786d1020a))) (q (q (w 0x2fa42478487095e 0x48c06580d307ea 0x1c121bac4b31bda 0x19cc33b8cbf0dee) (w 0x18dc09183610e5a 0x1b4413882790cce 0x123c06980cb0412 0x2fa41ba84af090e)) (q (w 0x12cc30883f50246 0x262438443619bda 0x5ac0708a3d01b2 0xdd645c82250536) (w 0xdaa357c3f506be 0x1914323858d1216 0x207a396c6670bee 0x242e2cc859b1786)))) (q (q (q (w 0x34fa0fbc1f7103d 0x28c43b180351182 0x199c2438415056a 0x37b41fa827104e6) (w 0x3844c487b2856b 0xad41fa82250536 0x3646f682090c22 0x7dc23486350bfa)) (q (w 0xac41b086af1766 0x15646f685070c22 0x9e4139872c83ef 0xa5468f436184e2) (w 0x1c7c3bf82bd09ca 0x1b4408281fd040a 0x34c065866f06c2 0x2fa42578487091e))) (q (q (w 0x12cc28383f50246 0x37543f440cb9bda 0x218414d80e112f6 0x218c065880f1b56) (w 0x141c308855903ee 0xad2065cded0966 0x1fa415d89550c6e 0x38406c89890e3e)) (q (w 0x12cc1fa82250536 0x215c44882091bda 0x141c6f686110196 0x3943c98dec8197) (w 0x37b41fa837481a7 0x20dc243829283ef 0x18446f682710cce 0x11fc1b542938bfa)))))) (q (q (q (q (q (w 0x41438f8c32856b 0x31e2082cded07ea 0x35bc161801f004e 0x25fc16a871f1b7a) (w 0x414114823b17ce 0x17fc0fb820901c2 0x37b4158825f07ea 0x156431a8bfd0526)) (q (w 0x243441685070c22 0x60c07d80cb01a6 0x4b459482b481a7 0x18041bc80df107a) (w 0x118c647825f0bfa 0x34c42b885d0ab2 0x60c15883f50196 0x32e07d8ded0c22))) (q (q (w 0x274c38e8d37100d 0x11a414d8cd711b2 0xd7c06e88b9109e 0x34e05980a710ea) (w 0x207c33c8d590fe1 0x1ac3fa40dd9216 0x3742348d7d01ee 0x384524869d0e32)) (q (w 0x19345d980df0536 0x2d405386110562 0x37b425980b3015a 0x34e6f6861101a6) (w 0x59433c8a1914ad 0x20b206ecd750b46 0x30ac10d40d381a6 0x215c4318105901e)))) (q (q (q (w 0x29c6f684b301a6 0x28644bd40d38166 0xa6c41b81f799ae 0x37b4308855917fa) (w 0x335c38382008437 0x9e4139883701c2 0x34fc11c4229846e 0x23cc280897f171a)) (q (w 0x1c7c34e829391b2 0x8a415d80e10e3a 0x82410d82250536 0xfd42ac8bfd1072) (w 0x2d42838ded0c22 0x20b441380b3015a 0x32c05980d3121a 0x2f0a065c0fb0306))) (q (q (w 0x329c20a40d39bc6 0x5942ef85a1073e 0x295c33c827904e6 0x1c7c38487e90576) (w 0x3840fb80d91312 0x20e410482250536 0x12cc2838ded07ea 0xdcc582421b904e)) (q (w 0x20ca114cc3b0b86 0x37210dc67f0436 0x12cc05680b50d3a 0x32c206ecded01c2) (w 0x23cc501867912f6 0x37415d871d11aa 0x12cc05680b507ea 0x37b414d8ded0412))))) (q (q (q (q (w 0x374082885681bb 0x29c6f684b31072 0x35ba06ec21b0166 0x189429a80670692) (w 0x22b46f180f70a06 0x22bc158842f03ee 0x212414d855910ba 0xb02082cded01be)) (q (w 0x1c740c480770106 0x1c3446c869703be 0x1adc2d1816514ae 0x82434e8aa71aea) (w 0xc0414140778536 0x62611b80768107 0xaec38e82930e3d 0x12ec070869d0312))) (q (q (w 0x37c14d8d67020a 0x222c4868209044a 0x374457885d1aee 0x29c05980b5015a) (w 0x141c065867f0436 0x60c6f683f501f6 0x37651488ec8197 0x2ea065c0cb1051)) (q (w 0x1e2a07dc12300ae 0x33446ef41058702 0x41608286628313 0x207445a83c901f5) (w 0x3ee197846b181e 0x26aa10dc0df109d 0x86c1e482090536 0x2f0c2cc80f301a6)))) (q (q (q (w 0x12cc158842f181e 0x103407d883501a7 0xfd46f48611085e 0x25ba07dcded0966) (w 0x86e55a839b1aa6 0x3ec41c8dc7106d 0xe3c3a440fb87ea 0x295c19485230e12)) (q (w 0x58c180803f01b2 0x21246f185370a6a 0x3cc11280df01c2 0x303c2a0850308d6) (w 0x10bc20685250c4a 0x22ac19782b107ea 0x1ec46a98228846f 0x8243b1875f156a))) (q (q (w 0xe8425d84b90ee6 0x22bc11b88ad0b36 0x37a4308864d01f6 0x35ba07dc3f51bda) (w 0x8de002822985f6 0x27fa149c0070451 0x97a15ac58d1b02 0xac441a8c0f08ce)) (q (w 0xfd46f68de90c22 0x70c29040fb81f6 0x20e433d88368387 0x37b41fa8de901f6) (w 0x303c6ed8d7a81f7 0x103443a8d7708d6 0x332a1afc32f085e 0xc244948413044a))))))) (q (q (q (q (q (q (w 0x3364388877f0efa 0x281464d436187ea 0x369c1b18c6b0612 0xd84208848f0912) (w 0xeb40f3430987ea 0x14d401f832902f6 0x37c4248de30a6e 0x150428180d301e6)) (q (w 0xcbc158842f181e 0x1ddc41a40d38c4a 0x18441af80d31072 0x622069cded01f6) (w 0x12ec25c867101c2 0x22b4079c3070742 0xfd406988390612 0x34e07d80ad0c9a))) (q (q (w 0x3ea0c4c7771bd9 0x62441a41e79af2 0x79c2338c0f1072 0x62606980fb0c22) (w 0x62441c80f3106d 0x3ec05680d309ae 0x34e413864d07ea 0x1ee414a829d0435)) (q (w 0x82435989ab0f8a 0xc0a079c3c90966 0x168c2d086f71aea 0x2bd4247848901e6) (w 0x3ce33f88331bda 0xeec1cd85a113b5 0x3cc184883281f7 0x34e069867f1072)))) (q (q (q (w 0x209a079c1fd1ae9 0x2a344bb40d381a6 0x79e0078d4f0313 0x60c06580d31051) (w 0x34e2ce8cfc8197 0x29b20c1c13f0471 0x24dc11d421b9342 0x3742181c2250536)) (q (w 0x1ee03f807b03de 0xe5203fc44b1959 0x111467243098c52 0xd862aa898c86bf) (w 0x323a1bac613181d 0x1a245eb43798c26 0xe6e3108dfe872b 0x1ea208c5490d99))) (q (q (w 0x5bc0e8407b83d2 0xbe0a2802e83a3 0x258a0f4c6830aad 0x158c0f4446b9296) (w 0x184433f835283d3 0x12be0898ade88ff 0x35425cc2571015 0x299a065c0cb0a03)) (q (w 0x25ec56e87f10bde 0x204445545238b36 0x22bc40888b88a93 0x158e62a841a8aaf) (w 0x1062065cdcd0195 0x1a5c017441985aa 0x33dc3ac459d9336 0x50c11e45df8ec6))))) (q (q (q (q (w 0x1b8c4de86e08cdf 0xaf233dc1450ce3 0x48c405421b8436 0x197c6998d748d5f) (w 0x5ac29146b78a22 0x6260c481908a47 0x7da366c2a91aa9 0x168c4ad46d18536)) (q (w 0x1c66681850c8e23 0x1dac46087a316bd 0x34b4473472d8ede 0x169c57c8b0c8e93) (w 0x19f4606476b8536 0x8140fe839e8edf 0x1dde14d86788ee7 0x13da3c9c1ff15f5))) (q (q (w 0x25e23d9c49d098a 0x18d2145c61d0516 0x23446fe461d88ba 0x20ba43ac14512fe) (w 0x1c4437948d58196 0x1c4613982790e0a 0x352411f814b0ef5 0x1c4607987108ef7)) (q (w 0x246a473c97f18b9 0x30dc1b5490b8cfe 0x1ece3d984fb16ce 0x1e2a486ca9306d5) (w 0x9c0b049458c8a 0x2a146b781c70cc2 0x586177826f0c3a 0x10924b0c3011771)))) (q (q (q (w 0x258e17c8ac7004e 0x3ce15e80f30581 0x150c13749798e0a 0x1aac21849898a06) (w 0x1aae10287048863 0x26362818157158d 0xb0a3bdcd750ef5 0xbf2355c2bd0d56)) (q (w 0x6846ba499386fa 0x8ea355c9790d56 0x366c3b64979844e 0x8fc0d882c29343) (w 0x153430e41b184f2 0x81418149b78c4a 0x244c3d949bd84f2 0x37c25184d7101a))) (q (q (w 0x242c2a7825f0f67 0x32c40b867f08b2 0xe8c1b549db8c4a 0x280e22b8c2893ef) (w 0x1e32502c2f506d5 0x28c633f845906ea 0x28c2524c2591055 0x28c630884590ede)) (q (w 0x2e634886b90171 0x1ae605c80150471 0x2e20f3c01703cd 0x8240f380e1012e) (w 0xa9c0b28a3c83cf 0x82410687f894cf 0x2a36023869c8ff3 0x3572555c0790115)))))) (q (q (q (q (q (w 0x2b0627d8b670e36 0x1a0c22d84a308ca 0x1d4405387da88b7 0x2f72232c61b10ea) (w 0xbf462946b98d72 0x30e461b86050ea3 0x304078854109f6 0x242c251867f08fe)) (q (w 0x11843b786251462 0x18640ee47db8c36 0x24de49b8a0e9463 0xbbc2aa8c4b17dd) (w 0x108a56ec61b0afe 0x2b7e30d849f0802 0x2bd62c381bd0bc1 0x2be606f80d51019))) (q (q (w 0x198c5f28ae30845 0x2df465b4afb8c36 0x2f543cd86eb156a 0x5ac11281451946) (w 0x2ca62af861c9603 0x283a5afc25b1579 0x2dd61128b011472 0x17f4300862d15f5)) (q (w 0x2bee129882a8c5b 0x297a09bc13708b5 0x15a42158a5f85aa 0x32645604bb38c0a) (w 0x17bc63f8b5c9583 0x186c2328a0f0c0a 0x11960a288d10946 0x9c45e68bb30ccd)))) (q (q (q (w 0x186c43a80a708ca 0x2b02232c8d10946 0x108a507c4a3059a 0x2fdc11f4ac18c0a) (w 0x1484512842a9767 0x11964bf84648857 0x10b2512c16b0e51 0x1d425dbc71b1c0e)) (q (w 0x1d46251861b17c6 0x1356279813309a9 0xf4e22b83d309e5 0x25b463286031831) (w 0x25b62a9857f16da 0x1ece22c825b0f65 0x21dc232879f1449 0x1ece49e87b310ce))) (q (q (w 0x2ee640f81371101 0x1dbc5dc8afb0f65 0x276a3d9c4590c36 0x159c3ed881304a6) (w 0x18b431a842f0f66 0x1ece22c861b0946 0x16144edc6050ea1 0x186c5078bcd0cce)) (q (w 0xb3427d4a0f8946 0x2ee6333810515f7 0x108c61b8afb07f9 0x283c5dc86050ea2) (w 0x314a507c4a30c36 0x199c5718afb8c0a 0x2ee612380c5179a 0x2f1e65180df1079))))) (q (q (q (q (w 0x20dc5e380df107d 0x2d842b48ae3001a 0x116c09680f1085a 0x1dbc15884a304be) (w 0x330241fc61b08b2 0x2f1e211870105aa 0x13cc26580cf1079 0x128c2c285d506d6)) (q (w 0x16dc2f040cf8e36 0xa341b28c37037a 0x18143238ccd0ea2 0x186c0678bcd16ba) (w 0x632067c2b10946 0x287c11c814119d6 0xec43cd808d156a 0x34010802504e2))) (q (q (w 0x2b8c33384f317aa 0x18141ec85690bae 0x1f445db842d16c2 0x186c251862d0c6a) (w 0x1194371814508b2 0x18143ab84ee837b 0x1d4427984fb0f36 0x15a42c285d517aa)) (q (w 0xec60a284a30c36 0x9c43028bc7047d 0x29c1d88bcd16ba 0x18d40678145037a) (w 0x1dbc07284a30c5a 0x1dbc41b861b08b2 0x13ca067c61b08b2 0xfcc1ec82d511ae)))) (q (q (q (w 0x128c3e88bb716c2 0x186c5dc41bd88b2 0x41461b89da8763 0x242a277c4a30c36) (w 0x154c5b685d78bfa 0x306c3e847518946 0x1d5e22c84a30c36 0x2f34333851515f5)) (q (w 0x314a28ac4a30c36 0x186c5028dd3186a 0x14542eb479b8946 0x1164251861b0cce) (w 0x1e9c55a8b748a2b 0x1f603e83b48baf 0xb021dace0b16e9 0x47441248d783ea))) (q (q (w 0x235e14e88d693b7 0xe8210ac215035d 0x108a1d0c5270bd2 0x199a293c2ef08be) (w 0x34ba560c61b1582 0xb844bb4afb82d6 0x36469e42e1809e 0x2dd62a1835c96c3)) (q (w 0xc1c1f989230679 0xf041b148bf917e 0x1c5606c87149247 0x9ba1ebc3d7188d) (w 0x4c2894bb78aba 0x2b7c1b545138022 0xe041be85189773 0x70c2154bc787de))))))))) (q (q (q (q (q (q (q (q (w 0x10ae0608c4c8387 0x2f361ae803b06a9 0x35025eac19b06b9 0x145c1254bd78416) (w 0x2fa612d887697cf 0x28925fbc3a11105 0x219c2fe85d78bae 0x120c47e888110fe)) (q (w 0x23f630d8be904b6 0x12cc4408bf710ed 0x23f433e89030d02 0x21bc408885291fb) (w 0x175c2a44bf790e6 0x17f430d8827106e 0xa6c1da454997ee 0x223c446885710d2))) (q (q (w 0x120c2fe8549076b 0x218a2a4c8fd0c36 0x217443089cf0742 0x336c32f45d7885e) (w 0x5ac40885571156 0x64402780768aaf 0x36407d830300ef 0x82406f867101c2)) (q (w 0x12cc0a2829b03ce 0x155c45688b31172 0x155c1e888728aaf 0x12cc36843d18bae) (w 0x222c42b88691122 0x152433e83d1111e 0xf4647e80e50196 0x5ac5128bbb14ad)))) (q (q (q (w 0x209c1b888ad1156 0x214c3e0897486e3 0x37b41b8887310de 0xa6c2598e0486e3) (w 0x21a41da816b044a 0xdc4447888b10ae 0xf442b3867d0c36 0x2d7c40943719bda)) (q (w 0x203a1dac37101aa 0x35440f43d181aa 0xf466df83d11022 0xed41e880d51029) (w 0x1be4107437186e2 0xed63d9887e841f 0x4dc1da883f1069 0x18d209bc80b0d06))) (q (q (w 0xf4622c83b58c5a 0x186c09b85670cfe 0x215209bc3710946 0x217c22c80cf141e) (w 0x12bc45f40cf8d06 0x1b0c39e876701de 0x20d40de8465014e 0x1a0c251861b08b2)) (q (w 0x4dc1b880cf00ae 0x128c30d83d0819f 0xdc406785670cfe 0x4de41f8566819f) (w 0x18b4507890b1102 0x33c459867f08b2 0x21da067c3710946 0x18b4507890b026e))))) (q (q (q (q (w 0x33c446867f08b2 0x219a067c3710946 0x18b4507890b026e 0x33c438867f08b2) (w 0x35425c83710946 0x18942418abc819f 0x4de33e80cf0a8e 0x1da0dec1250fe9)) (q (w 0x24dc33d80e101b2 0xa6c06f822503ce 0x514104882d01f6 0x20d441480e50966) (w 0x32c55e88271072 0x1de4198501026e 0x37b207dc25b1055 0x1f6c55e407780ee))) (q (q (w 0x1de03b80cf085e 0x52c37782730471 0x361c0b986df0dba 0x2ad451e80d901c2) (w 0x57a067c2251182 0x154429c413785ba 0x17c44c7415f863a 0x5ce0a282dd0e5e)) (q (w 0x10e20f3c5ad15c1 0x23d458b43718bf6 0x1196503841487a3 0x12a280c54d0a69) (w 0x6a41b283df0b6e 0x5960b28d1a8097 0x146c31c8569162d 0x4f441a88370a06)))) (q (q (q (w 0x24dc318862f0472 0x1c7c46f897f044a 0xaec38e88d919ae 0x1da22a4c7750412) (w 0x26bc33c81ed03de 0x58c3b685370b32 0x22ec281812d14ae 0x152445b88b110a2)) (q (w 0x24dc2dc86310c56 0x236466b88f3044a 0x1dd410482bb0e3a 0x12fc63845498d2a) (w 0x18e44ab80db01ae 0x358c05c40d7844a 0x35c41d40b9954e 0x23cc4bf88df0a92))) (q (q (w 0x82415d871d0e3e 0x20e206bc6950eea 0x35e06b88330d12 0x23cc3f18dbb0ce9) (w 0x8ec18186fb156a 0x209a06dc639044a 0x108a06bc25d01ae 0x35a215c4250856)) (q (w 0xc441240d78536 0x12fe06b86950eea 0x10f421f84cf0655 0xa9c0b78ab88a93) (w 0x14dc55d85348aa3 0x17d42ff8a228aaf 0xda438d83f08baf 0x2f2c082462b86ce)))))) (q (q (q (q (q (w 0x1274322862b07ce 0x20c2317c4010c5b 0xda41f885d51232 0x1274308866306ce) (w 0x368c2e245d58c8a 0x83414d82c10b8b 0x229c40088a50b36 0x4141bc862710f6)) (q (w 0x15a41db835307ce 0x1754318c6110cc6 0x205a2eac645093a 0x18ae315865f81aa) (w 0x8342cd85c5057d 0x1ffc44d889d0536 0xde4300862d10f2 0x18ac1a983e7020a))) (q (q (w 0x9c42b485d50196 0x191430886670cc6 0x4cc27983b70226 0x127427b8131025a) (w 0x171630d862e857f 0xcaa315c0cb1061 0x9ac07f843b0012 0x199c2fa843c81ff)) (q (w 0x239c39e40ff81fe 0x3fc3148c488c5b 0xda407fc4051862 0x18be24e82bf0c8a) (w 0x44c1f682cd0ba9 0x191424e86110cce 0x1f1439389ac87db 0x21ec452859b0b82)))) (q (q (q (w 0x164c453813906ea 0x15a40e483ed07e2 0x1844333866304e2 0xda431788471032) (w 0xedc27b864506ce 0x32c15f849d09e6 0x18c4166866687db 0x164e1f481130c22)) (q (w 0x13cc27b864507da 0x164a1f6c0cb093a 0x32c27984f70c8a 0x95c4364593893a) (w 0x216c45285691602 0x184412e876f0cc6 0xfc407f8da11146 0x32c1f681350b26))) (q (q (w 0x13dc322836706d2 0x3fe15f849d09e6 0x23aa1f6c5c5105d 0x10045f9848504d6) (w 0x2252135c49d0c8a 0x199c135884501be 0x1274322862f0c22 0xfb2135c0ff057e)) (q (w 0x13cc13580ff07d2 0x45c3fb40ff893a 0x4543fd426b823e 0x17da08ac26b1082) (w 0xfb62c382bf8512 0x10e21abc3a906ad 0xb342fb43f1862e 0x17162c585f68b27))))) (q (q (q (q (w 0x17561d1838106d5 0x2b62317c2dd16e5 0x32da318c51b038a 0x112c1f846718f9e) (w 0x131c59143f1898e 0x5144f3467b8896 0x1b762638bf48da3 0x3fa377c5f5120d)) (q (w 0x17d41b840ff8986 0x17d607f836a86e3 0x198a37cc5fd15e1 0x1bbe37c86ef1292) (w 0x17d622586870be9 0x1c6e25a85a10cf1 0x2c407780130835 0x1dfc49487890d96))) (q (q (w 0xbbc2ae851c8ecf 0x9f413a8cb28ed3 0x3bc0168b6a8f67 0x840cf47c19622) (w 0x14d23e7c1570a3e 0x1f6e31285030a82 0x36ca0c1c27f0305 0x4c4a5454b8a96)) (q (w 0x3bc20d8415005a 0xa6c31c8d06907f 0xe7c3d7857c90a7 0x21862a0851e8f5f) (w 0xc2433ca13155d 0x9ec15d486984f6 0x21be00d885a90db 0x21c60b985ed1a15)))) (q (q (q (w 0x2fb2439c6891819 0x1b7a45fc5530c26 0x560198097002a 0x28c2475c5411341) (w 0x44426048fd8afe 0x13062c585208223 0x89405680b51605 0x241e0568d3a8a43)) (q (w 0x3802485cda50d65 0x25261e48491026e 0x21c24c7c2a31719 0x4844a648718166) (w 0xb5c2b888c88243 0x26862cd89ba9193 0x1c023e6c5e70f99 0x167611286fb0b3a))) (q (q (w 0x7da4f3c13314a5 0x189447541f78552 0x281e1bf84f691d7 0x13da518c0c70f19) (w 0x47c1614aaf8936 0x18a40af4ab9841a 0x113e227899882bf 0x1a72464c4951191)) (q (w 0x1942055c0ab0162 0x7ac2da49998ae6 0x23255dc5390a6a 0x1e8c701407580ea) (w 0x108a570c70d1182 0x15341414af1888a 0x23743e6875e9607 0x189455d47cd882a))))))) (q (q (q (q (q (q (w 0x2c0e3128b029623 0x2a82591c45d0845 0x288a09bc3c9026e 0x3042144aa1991a) (w 0x153418c88c28183 0x496092812a96bf 0x4ae22c87570f19 0x24a446889270825)) (q (w 0xf0424984e68eaf 0x2dae19181e6924f 0x14625f6c2ef1899 0x2fba5fac5530b02) (w 0x13346244bed97da 0x303e13d88f097ef 0x21b260cc2091215 0x6a42da4c1b8412))) (q (q (w 0x126c25089f69853 0x2812615c4f709f2 0x29421f84730752 0x10e2618c62907fe) (w 0x30ce3148535075e 0x30d61d583af0875 0x24425d1c0571745 0x24a488c6290646)) (q (w 0x27e2083c08d020e 0x12846e449f98c46 0x27e620189f89873 0x28c2622c27702c9) (w 0x29e42b0854f170e 0xd7e1af825f0cfe 0xd7c507c687141d 0x28c61dd8ddc86bf)))) (q (q (q (w 0x13ca5c3c4c31891 0x2182623c3d90d12 0x2812430c6130a06 0xbc40604c4b899a) (w 0x31362ec835c8183 0x188c20180bf084d 0x11442af89188c47 0x19c5ba832c98a7)) (q (w 0x46c6024b75800a 0x235c5df86f28237 0x31062ac8c40980b 0x2aec1b283a716bd) (w 0xf645904b5f8a02 0x30e44768de109ee 0xf66344812d08ce 0x1f263e48a2b12ad))) (q (q (w 0x27aa476cbd115e5 0x231e31c88c711ea 0x168413a827d1b89 0xa6c104853310a6) (w 0x5ac59a88ec90a7 0x23b657987a71182 0x148a47ac67d1651 0x1406345238536)) (q (w 0x23043d0874c9457 0x13fc604852a8e9b 0xd7e226835e8a57 0x13dc27d84c31abd) (w 0x2f4639f8b54966b 0x2cd452c8c391641 0x84c2db4b21888a 0x1341a04b358bb6))))) (q (q (q (q (w 0x2ac43a1852c9813 0x2ca630a8b2898b7 0x18d24dbc615136d 0x179262ec68b0aa6) (w 0x1d343f54b35966a 0x10a3a6c6750fe2 0x3082021c213050a 0x11f4307421391e6)) (q (w 0x10a204ec09d087a 0xffc04e84271862 0x11f628186290c3e 0x35b25b5c62916d5) (w 0x1145534c318b02 0x11546244c75809a 0xffc21c4c798c4e 0x2d5263fc6270892))) (q (q (w 0x23cc6944c8d8ad6 0x351a647c59b1336 0x1a140214c9b8bd2 0xbbc5ac83548087) (w 0x14e2223c4471846 0xc74281854303d6 0x32762d985b50c52 0x2daa19dc2d70675)) (q (w 0x1745554b6b8a7e 0x12d41dc84de80bb 0x140c2a28cce9557 0x12f625e88c69947) (w 0x2c1a463c2a91879 0x263c4b74b078162 0x2fae1938bea995b 0x10f418084ad142d)))) (q (q (q (w 0x12841b54cb1887e 0x3f607e8afe9967 0x1212515c0091455 0x2c8a57fc42319c6) (w 0xa6c69b4b238c2a 0x140c2a28d9c997f 0x941c482fa9983 0x75c1dd896e804b)) (q (w 0x8242988d190b86 0x14e41a488609997 0x140c2ac81970336 0x172c6e043498c4a) (w 0x8f2667c537033e 0x1c343808ca9012e 0x1cba66ac29b044a 0x102423b4cd98bda))) (q (q (w 0x28062048a0099bb 0x56428d81c90495 0x48c63341c98c42 0x1cae310872a98cf) (w 0x2c0ad8ac70015 0x296e2028a5a958f 0x56c1b582f70981 0x45c41244c18c42)) (q (w 0x33961388afc99c7 0x33ae40b80cb1031 0x216a67bc62b105d 0x2b9267ec8590196) (w 0x287c0c78ae595ae 0x187c50285189a0f 0x100451584289a27 0xe341c48bbc9a2b)))))) (q (q (q (q (q (w 0x282650489ae871b 0x28d42d189a90f65 0xd723d9c639191a 0x4e436e49a987be) (w 0xafe2c882be991b 0x15fc6b6863b11f9 0x18ee34483748b23 0x342a47ec61f17b1)) (q (w 0x1b6c34880ab07f2 0x1a46022804d0dae 0x170236dcb070835 0x6d432947af8f5e) (w 0x24fa583c27d0576 0x1dba0edc8c503b6 0x15144c6476f8c22 0x13362668c788a8b))) (q (q (w 0x28da07ec23101f9 0x185430e46198c32 0x145633f85148c3b 0x253a293c61f0a4d) (w 0x1894280494f88ae 0x79e29f81e68a03 0x2fd24c6c61318b9 0x19fc0954a378c26)) (q (w 0x2f6622e8c408257 0x25b247ac61111e9 0x17f42a5496d8c26 0x2fd61918c328a97) (w 0x23aa017c225005d 0xb743ab48eb8a06 0x10ae30f842a8eaf 0x70a0b0c61302c1)))) (q (q (q (w 0x18945af41c38c3e 0x30c61768c3096bf 0x30ce2cb81a90b6d 0x231a4d9c9b314ed) (w 0x32c44c48c7896e 0x31d45844c419146 0x317625a8b9d06c6 0x2c6263cc3c11a4d)) (q (w 0x116584804d008a 0x24c258cc4ad0149 0x18a631485030a86 0x28dc1b5832503cd) (w 0x1cba0f3c6250a06 0x6342ce8013001e 0x8940b58cdb145e 0x25f2007c14509fe))) (q (q (w 0x281c529459d8aa6 0x214c52a49318992 0xa7c48e8c96940f 0x1660918058923b) (w 0x30ca262c4c5155d 0x67453b8d7f075e 0x11646068cfb17b2 0x180430a894f07ce)) (q (w 0x25f251bc5611236 0xdfc27c4a538abe 0xfd46854aaf89ee 0x47c10681d897b3) (w 0x2f465e88b369867 0x59264bc64b17b5 0x346e1048b830282 0x347e1aa83851185))))) (q (q (q (q (w 0x349e0b5859b0e99 0x25fc65b80af005d 0x1c343d186970e12 0x1d8c2f787e49a53) (w 0x2cc0a2887102e6 0x21c665789868fcb 0x32be200849b1795 0x274a699c727197d)) (q (w 0x5ac3ce49d388a6 0x1ec0f689fa8f3b 0x146d7407b935e 0x140c55d828306ca) (w 0x261c1728b609a6f 0x8941fa80e118d6 0x14446ba4b61828a 0x34ee194828298d7))) (q (q (w 0x334269ec3dd0dc9 0x106c20a83f707f2 0x20b45c2882e9a83 0x23246a18cca970b) (w 0x1eec54582dd0ad6 0x13643cb87df11a2 0x2aa23efc799132a 0x12cc0ed4aa99b16)) (q (w 0xa5465a8d4283b7 0x37142094cb584ea 0x1e643ef899504ea 0x14f44a584fd0a1a) (w 0xc0401b859903ae 0x5041a88ce102c6 0x1cf43dd8b830a62 0x15c104856b0dc6)))) (q (q (q (w 0x5060918b3c806f 0x4f43b6896110c1 0x289c0c78cf902c6 0x35fa29ec0571426) (w 0x86410a4799833a 0xe2c3cc8c4e842b 0x184c2ce4219870a 0x47425b8a408b3b)) (q (w 0x34cc3f84799853e 0xc0415c8a988fbf 0xae621e843b07e6 0xa0a4b0c3890115) (w 0x308254cccd3151e 0x14f43de47df8fbe 0xf245e185991876 0x1dfc63c453d8412))) (q (q (w 0x2cf602283628f7b 0xcda3decb630f79 0x15bc16185c9036e 0x74c2964337840a) (w 0x1a440a64ccb839e 0xeb61d68d08829b 0x157449785d506b1 0x17561bb88e08abb)) (q (w 0x289c6a780970d6d 0x82438f872111ce 0x144c1e480588d23 0x62c0c88b5502d2) (w 0x335434b87970f62 0x51434882c11422 0x24dc6ba869f0d6a 0x144414d8209044a)))))))) (q (q (q (q (q (q (q (w 0x2ad404b8cb68a27 0x1684681899f0fe2 0x9cc35b80590d66 0x89449b8d750d6a) (w 0x5a40c885110536 0x1660a282090316 0x353c654892505cd 0x1a5c3d880590002)) (q (w 0x1a7c0a2811d19aa 0x82411289371aea 0x628985110536 0x1684479899f1a05) (w 0x4160895b0e3a 0x35d4289856d177e 0x894288893704e6 0x1caa000c29b0412))) (q (q (w 0x269202cc5030a7e 0x16f45c741918d06 0x19d415d8b17073a 0x23cc38f87e3118a) (w 0x144e37d897f156a 0xa0a29fc9f10d7d 0x305c1a9831d0bf2 0x118c34682590a9a)) (q (w 0x156431a43538c4e 0x144108456d8c26 0x9940dc818d14ce 0x3c66d8cdf1a52) (w 0x124420a40519602 0x16f631c89de84cb 0x2c3a34fc0b3193d 0x2a7c28188a5190e)))) (q (q (q (w 0x1b3c0a186130c72 0x259c0c18277027a 0x1244059855f17ba 0x1ad6112825910b6) (w 0x17a410e83eb1725 0x320420a8801043b 0x2ad436489950fc6 0x35442d86b50e06)) (q (w 0x9642af868b0922 0x18ac41d46b58166 0x1ad641786b50d6f 0x2fbc1378027117d) (w 0x1afe22e855f05de 0x28f40f98a65001d 0x8940b58cdf1a52 0x354451885b114a))) (q (q (w 0x2ca42ff86010d7e 0x1a2c11a86b5136e 0x1ad66f9883904b2 0x5ac112814500a1) (w 0x1cae158883500a3 0x3662470c3830ca1 0xb142ee85e503da 0x8946948cd683db)) (q (w 0x11444c6872a924b 0x87440249a58c4e 0x26543f18c8104ca 0x32dc3818ab50d92) (w 0x22ec05982250922 0x314c4d2889b1166 0x17e421b898d14f2 0x157c34584510c6a))))) (q (q (q (q (w 0x1ad441382590c4e 0x87641c8df304b2 0xaac15685831941 0x173c0dd42ab858a) (w 0x87610e882c855b 0x185444d84371129 0x189c45242c58bf2 0xb161628bff0c6a)) (q (w 0x7cc13881ed05a5 0x2c0466f800f0ad2 0x203c34589b7103e 0x31ca0f6c55f04b2) (w 0x261a169c183123e 0x2d445f82d50286 0xb4c5518715001a 0x124450d8c870546))) (q (q (w 0x5ac31c84b307ea 0xd2c40f88191076 0x26341ba85ff0c4e 0x894407868b046a) (w 0x1c5455a866e8697 0x38448388ef0ec6 0xdcc2bc4583844a 0x173e248892b11ba)) (q (w 0x15e44c283731c01 0x250c23543738922 0x49c3ee83bf078e 0xdcc472865111c6) (w 0x1eac2e780ad016a 0xb4c07085830da6 0xfd431c84b301be 0x33ac41d8491044a)))) (q (q (q (w 0x10341a584511032 0x37cc40e880f0562 0x96c10e881504b2 0x180435f434b9072) (w 0x242440b898d0bfe 0x37cc11a881d0696 0x96c10e881504b2 0x7b440b434b9072)) (q (w 0x1e7c01741ed902a 0x336c31c8c0b016a 0xfd441d84ff1bca 0x189440c8ceb103e) (w 0x8021b9c40d0c4e 0x286c06c80b50546 0x5140b58de519b6 0x305c0414201844a))) (q (q (w 0x384100881f0202 0xb4c2fc88150966 0x184441186390922 0x20e40782250c6a) (w 0x2d40c6802d1bcd 0x5ac6f28cdb015a 0x20c40c8437103e 0x17e44078145102a)) (q (w 0x157c34583730c6a 0x7b440a8259101e 0xe641a38b388107 0x804080831318ee) (w 0x2d8416980e10e72 0x12cc31c8491044a 0x114440c8ceb1076 0xd2c0f6840d0106)))))) (q (q (q (q (q (w 0x87440a8259101e 0x20e41c8df304b6 0x26e4599803b189d 0xe2c5ac410187ce) (w 0xd4c53c8d1f166a 0x11cc4e5867b0b3a 0x118c1f3839509f6 0x202c419855f0d16)) (q (w 0x20b412d88390106 0x7b606a88948107 0x272a100c0d51145 0x157c345863508a2) (w 0x189c418421d8c26 0x876416821d01aa 0x334402812f1099 0x32dc38186c91902))) (q (q (w 0x1cac16288b30166 0x18d42fc8437085e 0x11442af868b0c4e 0x4cc3b2412f844a) (w 0x10dc097872b115a 0x1a2c31386350bf2 0x20b44e584510abe 0x20e413821d0106)) (q (w 0x20a097c9c70f6d 0x37cc12d880b04b2 0x63210ec8390107 0x7440ef42c581d2) (w 0xa9c0ea85a702de 0x193c52f842483a3 0xc6c1aa41d5890e 0xc4e57b87c083bf)))) (q (q (q (w 0x13ea18dc741105d 0x226a1a3c4f908e6 0x23cc644434b8166 0xdce34585b486a7) (w 0x218428d82f50b29 0xbd62a085030c26 0xbd21cacdd31a25 0x243c58b42f582ba)) (q (w 0x6a456c43bf90da 0x16445b6446b8b6a 0x25b22c1ccc10a96 0xd4c3ac45918b22) (w 0x28cc20d435391de 0xdcc2f285b48b9f 0x6a417d836506fa 0x2a140dd8ad90056))) (q (q (w 0x184c2c8464f8c26 0x19a613986688b23 0x2ef235aca0106d5 0x258c51682f90716) (w 0x2b62369c5410a06 0x18e4540472b8b2a 0xfbe1d383ee8e83 0x270a436c45117e1)) (q (w 0x1f143dd8ab51252 0x19fc22680fe917f 0xbde17b836a91cb 0x2282477c5eb162d) (w 0x2c5a483cabd0cfe 0x11d45ed490f923e 0x23fc27044758c92 0x23fe5df86aa8c93))))) (q (q (q (q (w 0xc0425683f30871 0x124409b894904da 0x239c05381d4826f 0x7560a288d111d2) (w 0x13ea3a9c75306b1 0xf961b584a507ca 0x239e19184c70875 0x124431c838313d5)) (q (w 0x332463f43838ad6 0x238c3ee84ad1426 0x18e42b583c914aa 0x1e5c3f08b7a91c7) (w 0x8ea474c75f132a 0x9ec2f885e9121e 0xb744748d0a921f 0x23bc11d48e98ad6))) (q (q (w 0x1d8c4ca8ab50fc2 0x18245af48ef84f6 0x153418e891f9276 0x20d45ef882a9287) (w 0x22543f288889293 0x25b667e88a319d6 0x21fc43c87e510ed 0x26963f28834930b)) (q (w 0x15c65849b7905a 0x270e3f288b69373 0x1f3647085e90f99 0x26e21c1c0b30705) (w 0x24d450849df8792 0x32da49ac11d096e 0x27ae371897f0636 0x20a24f8c449105d)))) (q (q (q (w 0x1dc4174a018036 0x1dc4184a118196 0x5cc2f68870945b 0x21c6304893a82e7) (w 0x204a519c9b71015 0x28cc4174985930a 0x29964c2885494bf 0x210a540c9b7104d)) (q (w 0x15a44ec4abd8fca 0x1f8c4eb8b17090e 0xf9c4bf8ab50e3e 0x20f24ecc27b0c72) (w 0xd4c43d4abd957a 0x209a1a9cced0166 0x5140b94af78fca 0x33dc41d417385ba))) (q (q (w 0xd6c2e88a9c962f 0x2c0c0f58039153b 0x8da581c5030eda 0x26bc2da828306ca) (w 0x19f42c842378a06 0x9ec48788e8966b 0x2ff2474c0b30ad6 0x353259cc6110cfe)) (q (w 0x1cba5aac2eb06fe 0x30325b0c225028a 0x24444da4b7b8d16 0x1a9c4dc4b8f8936) (w 0x234446f8a469727 0x11242114a478ad6 0x33a5f8c61507fe 0x1482067c2bb039e))))))) (q (q (q (q (q (q (w 0x9e43d445218066 0x89429082508f53 0x191c1188bda8a43 0x1fc464d841298e7) (w 0x31cc54b862898ef 0x3304003840705f6 0x23044948c769903 0x20ca63bca570e12)) (q (w 0x232c52a4c9b976a 0x327e1ba88349197 0x4ac1ba83b104bd 0x21cc33f847f0946) (w 0x2c0a1d8c61508b2 0x140c3128557135e 0x97a650c3750a82 0x281a654c8730c2e))) (q (q (w 0x82414d85330b46 0x168c2d08718940f 0x19e45a785e70c7e 0x234438e88f312aa) (w 0x1d1c59247198e3e 0x32c61128d30964b 0x6840fa89370af1 0xe7437b8a0b0f5a)) (q (w 0x255c33a846d06f6 0x1f8c3f889d70ca6 0x340c68241a19962 0x168c2d08ce712de) (w 0x19dc33c85e70c7e 0x5a46cb41f5969e 0x9e45268511196e 0x20bc104822504e6)))) (q (q (q (w 0x20d44138225126e 0x1c7c390897f144e 0x3c43fc812b0582 0x13ea095c113026a) (w 0x243209ac4a309de 0x25543f88cb104e2 0x12b408286370c8a 0x4165b384f709f6)) (q (w 0x199408d85690d21 0x113c30287f5104a 0x33dc19189110dba 0x20d449b827106d6) (w 0x894082849d094a 0x4ac09a895f0412 0x1dbc23f86111072 0x119c33f869506ea))) (q (q (w 0x89431c81a0820b 0x11c4134411b84f6 0x4ae1ce87b71416 0x41441d85250235) (w 0x372c4058b251066 0x20e20d0c80b12be 0x684414861710e6 0x686405883308ce)) (q (w 0x295c2d0816918e1 0x23644bf89571a8e 0x1c7c3f187f1012e 0x18e460d8cb10e3a) (w 0x9a613d80db044a 0x2cfc42f80d706e9 0x95c414827b08ce 0x363400a40d79076))))) (q (q (q (q (w 0x2ad44798a570472 0x35c3f187d71182 0x89413d80db04d2 0x149431c82571052) (w 0x20cc082883b0342 0x566e5880b164a 0x18f451e809702c9 0x1d1c00a882a812f)) (q (w 0x2f45f5800a802b 0x2f61ff8a6b17ca 0x179c27e88f3174d 0x29c65b872f0df6) (w 0x894591842705aa 0x9fc62240d7828a 0xc8c2678c7e820b 0x18942d882368343))) (q (q (w 0x6a417a42378a82 0x143c24388ca85eb 0x2ed430484fd01ae 0x7543f48c890b32) (w 0x18542a6856b03c2 0x1abc00a41d58966 0x4a402e41e19bd6 0x1ac2e9809280bb)) (q (w 0x2f0c645846917fe 0x372c31286130a06 0x6ea1bdc547002a 0x95c04981e30382) (w 0x15045e18c8b00d6 0x372c31286130a06 0x6ee6f582b1002a 0x20a40e0c29b0235)))) (q (q (q (w 0x20d41bd81ba83c7 0x6ee405812900ba 0x95c31885cb0395 0x140c309846917fe) (w 0x95c15641cb8a82 0x2440f281bf0442 0x72c6458a8f00f2 0x184c28185411786)) (q (w 0xac400a8dcb0c4a 0x6ec41a81291bd6 0x1a3a048c80b0c9a 0xbec24181bb8b96) (w 0x135c31288610a36 0x140c3098deb0562 0x6fe00a8bc30a82 0x72e11c82130df5))) (q (q (w 0x564414822504f6 0x84e09e80151bd6 0x84c110c25702b9 0x84e3268dcb037e) (w 0x325a110cdcb0441 0x5641198d130816 0x140c11081ab0b1e 0xd9c1b280090a82)) (q (w 0x28e051886082b3 0x1894645821302b2 0x184c405864d1b96 0x545e185410a06) (w 0x6ae5478ac882b3 0xac426b81bb0a35 0x545e185031bd6 0x1504234861317fe)))))) (q (q (q (w 0x84c09e81ca8427 0x95c414822504f6 0x202c3268deb02b2 0xbcc5ba41cb802a) (w 0xa0c645831908d2 0x15045e181cb000a 0x546e586250a06 0x1f7c40141cb9016)) (q (w 0x372c04881cb10be 0x562048cdeb002a 0x36ac5de851b0056 0x184c40585d10b9a) (w 0x545e185410a06 0x11a43478bfe82b3 0xe9c0ac8bc70397 0x184c28185411786))) (w 0x5426b8091106a 0x202c3268deb0562 0x123 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,279804977834496907119155290136),(1,220453289377796),(7,463926290983329833),(10,15502934040),(13,8412530502476195242009),(17,98967322140813),(18,116561655931021),(23,108209781791927237704228868),(24,436884902009806879),(27,311310629901963867377548237928605773278709997208150041),(33,1139543212245393585),(34,15090697706924220350489),(37,72846340956972236735357093),(40,33853723433387551353020441),(41,12101501001654058819601),(44,1085494519158710445),(45,21762140573662811898560516),(46,7674561691126296838279),(50,70125667467947571225436293),(58,515044718053547153251739172996),(59,9335079439123485098071),(61,334877730738144887407620718386919809220767),(62,71939277558301698171330695),(63,1040455223679312073),(65,132504104075336),(68,72239811764105944402854024),(71,127006949040225),(72,69823362005349449467617304),(75,6287856499318595764622332044419076),(76,1531274456545263635),(78,4990076945549871644891738849583251),(80,12081062043),(81,73753035326200004061274276),(82,1040453574210543748),(85,1824004580007124998),(91,47832245641220),(92,309513120224451282288920018948),(93,29319919473846178935898120),(94,8523386672733520306329),(96,73752444949314405024342149),(101,16979255381),(103,589422230695952685110421935016315604762663),(105,34156250045217882449068076),(107,22290487170196764241249737590423894593070405427241),(109,37783101119885884734742548),(110,633901772974244580690599608479),(118,1661854653530554376),(121,122113314206227216940310560),(122,70125667467947571225600133),(124,3800484181232660586504),(125,1253440),(126,968376734893375635),(127,9445872500154771898583),(128,348489191426502555652731212554983773364384),(130,37781182604447477131264004),(131,67405289081771194986889352),(136,29017724957496355706208286),(138,864777999537676313),(141,37783064393032572930007081),(144,240188176051521727687334985745),(146,11806353092076122742801),(149,4605269959903074637720606312798449234463801388),(151,277332119812184743360990658604),(154,5192923328738667936553635033972896),(155,4990007617579657207836815506710601),(160,106390084249001693230407705),(166,462800802240108666146871676859985887830020),(167,419244493120719170118102331269154959671302),(175,8523413693780588830886),(176,5132058766349348188718783316525224),(178,2140020493476518051844),(182,31131979875570177766735876),(185,3726625148993387438100),(193,11363757328498919055401),(195,3434430468542596136456129449275492291059982342),(196,279803768023152502811975254024),(200,76473450434700799750308045),(202,27808430103891370167140360),(208,1040449725718454431),(209,117658348077081),(210,1294361),(211,4575080794195117850668),(213,609136625549358438073316745351),(216,96725429056282854917668884),(221,9482761492400353050816),(222,79171347292193),(223,5111739217636901137851400164769816),(224,4612190477665108926505),(225,39216871107069651019518920144669016232),(228,70126147164347284642439316),(229,623995533130305760982115811481),(232,15681344921750932439087),(234,2576030109790079125302692620399165063611883556),(236,175926222913568),(237,1720443783642538031),(238,9003096605238333579428),(239,70125667467950870096281735),(240,127003793825816),(241,6641390878068356685865),(243,8892371100950639181959),(244,42041784871396667034535587710961762473),(246,117661971939353),(250,63478101606911340598133350109859520560),(251,4169428083100581437471),(256,125358687682585),(263,33852062992223840661471248),(264,33852284393686771224117264),(266,132503634845841),(267,968391031363379333),(268,5192893615759762749718937801924777),(269,28412155116929533650141204),(270,12952928328),(273,563003283292340255),(276,42041541452770861791971978035911262340),(277,3505273228957260824620),(283,42041703736808003575542824551149109416),(294,74356907868128919269482655),(304,574473094970082794893887996036),(306,12544348973407935283220),(308,4612194960923569856553),(309,711647910324084761),(310,37783101282031965672456265),(311,8560320698775009566884),(321,74357498236005667501834374),(322,139101174472878),(325,9445872497403442348204),(327,10330415389651463372805),(329,42041541452770861791971978035911262355),(341,633898146455071686178689769631),(343,8818584112559427944607),(345,4612194981816908169281),(346,77380587552798587014054061),(348,334874739508619298597858748474649884303385),(351,9445872497405053116589),(354,10920657160113913798677),(361,37783433282871452972195881),(368,99136086627477144262221829),(371,11363649242107861958661),(372,9335137994715539505340),(378,5111761501162993580262941139468420),(379,1031444175261311109),(385,292766964685078548),(388,1071983720276877513),(393,58492928527078490931552604244706271252),(397,116560312344597),(409,63169768658624990138630152),(411,61151709136240811171864640603254161417),(413,12544222866021097775177),(418,74357940935341591244529842),(419,9445746396066469249184),(420,1040457421494231177),(421,8486457093106046279701),(424,12101392913613734617113),(425,529896369865665727575628357657),(427,552187756411311228135876927621),(431,626466576952123677162509598872),(432,1085493418036633764),(433,224306412503116),(440,1103503968993730758),(441,1157556509699743918),(442,140752992379096),(444,1153056759906836681),(449,309519165702428380784952115225),(454,127008962617485),(457,1477232909882040388),(458,76473118411324070645375182),(459,30829748429675369062522886),(461,8560320698774204096645),(463,224854020571180),(464,508963389050642505),(470,126457260597391),(472,76473081499814376146010264),(474,5192923329947741343633851991892168),(479,37783433354935644885262384),(485,106397573627092320303743008),(488,14130768977492395434037),(489,77379554490089514330611913),(491,70126220906301878401376392),(492,1085491219549905049),(494,123709689569481),(498,633901772974222062692798300305),(502,9445872508950931841197),(503,8855513638850856059080),(504,9076811512392852299977),(509,1540287703517159497),(510,1153060606586691772),(520,9076883578784056991945),(524,12544781373947744239636),(528,125359158239381),(530,990910679573102740),(533,4706086071084070274140598082797721),(534,77380587570808037050065044),(536,4501501001627026997318),(539,1040455773166575784),(541,122060287959238),(544,123709488226505),(547,626467786025530756280627101897),(557,9335137992516583030937),(562,102770058275970783923052564),(565,40546322241551484486557595976487829672),(570,8523427207879213932722),(571,74357940935342691024781490),(573,1020100375804530819952653279273),(574,571997517233665424539738333316),(575,139103724904649),(576,9002997515050206584980),(588,119302783664152),(595,1139528917520588948),(599,9445746396616224137249),(604,1482776),(606,4612194980716792700959),(607,1157563653303771201),(608,76473007717344430653874309),(610,77379554476576516424859807),(614,120410952949913),(616,4949492321115697447297210518143173),(618,42539859952037641271460856831965405345),(620,12544348975607361216585),(622,77379554481080115649912991),(631,5192923328738667936553635034046664),(640,1071983720075436230),(644,29319919527918514005606420),(649,420609777176415667008241143743951820726316),(650,1139536614907355324),(654,1062977070777794724),(656,767548819398283229811305545749),(657,508963389050462249),(659,8449599694789079015577),(661,255046176163273530137538510873),(663,69823731201487537983512728),(664,10920801280799883444249),(665,4612194985665198800944),(669,1265547233580154912),(670,571997513322419674482397749273),(671,14094924823110016024646),(674,1040457422299537541),(676,609136020532996765652469670022),(677,9335183037310157815977),(680,549499634591768623),(683,74357719601440902301991080),(686,40546099102853962540188883482240688264),(689,61151384132414657160900439138143436820),(694,1153056759906762953),(697,37783101318059662709833774),(699,14020088513049668362285),(701,108202661339683947062591529),(705,5192923329948073398542925179715753),(712,633901773564576426993888329896),(713,9445872506202152771745),(718,132506520920279),(719,13577312601638340788271),(725,13503521126143398363185),(734,563009333357953084),(738,9445872502353862172860),(743,1481734860644581396),(746,1711436586065436741),(747,76171440408285519812329668),(751,1535784102480298022),(761,1927607717301207090),(762,76472860093845647872565441),(763,1153060608667254972),(780,9335097462319832735945),(782,1153056760108064969),(785,990910679572979859),(788,1040457422434017446),(789,16980295765),(790,12138444044789535285268),(791,13134568225872584286281),(797,1085494519159070936),(801,810742502202318983),(804,4058720597063177322528),(807,325349159708378898986548158074556425502885),(811,114852565098902885036040252),(815,116558433804372),(820,11363577191111498047513),(822,1387155418501259289),(823,11363433067675876753413),(824,267425577478387965482737369108),(829,9445746393866841956512),(841,213856689471492),(842,1253428),(843,3481897),(844,1026930671908069381),(845,210469454010749894714980565017),(846,222652312633348),(847,4612122914324513988633),(848,224851335888900),(849,1612349146651058246),(850,563000535318757408),(851,105559626096665),(852,216060075294796),(853,14906410425564845744160),(854,14362091615),(855,83569393803297),(856,9002984002601855197205),(857,13577312605487772540976),(858,609140252142259762632718696595),(859,14362312789),(860,762596453855854163665327636486),(861,196819494387719),(863,596756318277613933521188323496),(866,3449113),(868,3514649),(869,3547417),(870,3800484189479333339167),(871,8412679160296561352741),(872,3800484180133484503048),(873,76171182113334441092489349),(874,3318049),(876,3252517),(877,841827035144207538489986850822),(879,30829305680793252013326340),(882,8560262142083443769477),(883,4612194985664729186352),(885,3547433),(886,4575224926977527496780),(887,77380587570808037050081478),(888,1711498158918287452),(889,222105241501740),(890,3481929),(891,222657145061452),(892,138003206561990),(894,3137895),(895,4612100396326712680473),(898,222105711403052),(899,2548009),(901,1481701871268823048),(904,122105677168612308198793248),(905,218259904036963),(906,26642931716),(908,97020466443149893603696702),(909,1720437186572705854),(915,3547457),(916,13208332683068834390054),(917,41875631369449486008200257408884637864),(918,1544791301735039014),(919,30528992813381748808515604),(920,4501501003276764282912),(922,3252551),(923,3318087),(927,3023177),(928,4612172442924828983328),(929,2941257),(931,1581080),(932,115465624150921100168511526),(933,217709342736460),(934,549499634591449126),(935,3318109),(936,9445872508951536083157),(937,574469468081893945315448389766),(938,33853465129440271045066768),(939,15385039471619370197028),(941,29319845686892426971840520),(942,4612100396326377136148),(944,227057339187265),(946,126454441230361),(947,13023815693936053395461),(948,8707894644217054830756),(949,463922443028152367),(950,127008962560166),(951,139104396042456),(952,1720435537305329726),(953,1842034374364053553),(954,138542827675701),(955,210014103650369),(956,1535771458297954312),(957,1000348642757232654570198564870),(960,105563719991321),(962,3514721),(963,8892362091552025682056),(965,633901773896676373164203933900),(966,633901773527669425848832401556),(967,72846082639502610793832584),(969,307028777038107060260615602217),(970,3449189),(971,3481957),(972,549492487027695647),(973,633901773121827541580049457358),(974,4058747622506614882345),(976,3449191),(977,3481959),(980,279807999890746490664421638197),(983,61147003104704680988952183158996320300),(984,3481969),(985,517290349428479908660549030628439527792681),(987,33854018585804027250196524),(990,37782658542155949306093600),(991,34156213124709237045723168),(992,6896712542192339286123809593303060),(995,1860053722890649650),(996,810716658712412225),(997,77380144799411771899838671),(998,309517654545131344500346880020),(999,604184865318429918686031954053),(1000,1139534415078768788),(1001,1391679912071176228),(1002,106389641527147772022104089),(1004,19647332235236435579535368),(1005,130857387729094),(1010,3726625148993387438105),(1011,13134590742771008118852),(1017,8855121781692070961176),(1020,756683909819277361),(1022,900799093062967305),(1032,3800466176181677858857),(1055,6896712539471997906047565113270292),(1065,309519165702410366387248021545),(1072,127008962543780),(1075,127243611915489679723798545),(1076,563003284097769503),(1077,116553870114840),(1078,8560329699926145007752),(1079,68916667739741308687400985),(1080,1040456322989613257),(1081,1099010815733539032),(1082,1032519373351505834276999733268),(1119,13614079969752927993876),(1120,3547447),(1121,574473094970082798742581878982),(1122,210015110283326),(1123,495449290693672991),(1124,114860497212371975625351241),(1126,210013029818430),(1127,110511187443849),(1128,3416421),(1129,125354929586201),(1130,16980279383),(1131,1441187618040913952),(1132,3383607),(1133,2547993),(1134,37783433354950489835978772),(1135,3416445),(1136,309521886043794948979329105940),(1137,35727322849484357592518500144143212569),(1138,139103322202327),(1139,1040455223477985487),(1140,309519165702374330993159348249),(1141,1080990919531282598),(1142,495452590638088233),(1143,12581242467601325924372),(1144,19647332235247982129479712),(1145,3383679),(1146,1139545961829933257),(1147,7969952822025367494789),(1148,4612194984565083340848),(1149,37783433377478385121067088),(1150,75566940564456010818404530),(1151,792315780876143723259682529312),(1152,8744711522236567945300),(1153,141304223498304),(1154,141295566454848),(1155,1157564206817673312),(1156,119302649348120),(1157,279807697917532493240246599712),(1159,4612172452821238980628),(1160,8523409190731657134287),(1161,869283245211238424),(1162,3137889),(1163,1724931989905735712),(1164,1139543212446908631),(1165,1153056760108163285),(1166,4501428928088258117663),(1167,4868352778878508089133071137841350),(1168,9076811514592278274246),(1169,15052980062794308763721),(1170,3800484176834949619737),(1171,12987070831176427577376),(1172,3416405),(1173,29319919527918515348176916),(1174,1049422282772512792),(1175,73753182891143743537709225),(1176,77379554463065167250063519),(1177,29319919527907518889558048),(1178,436893148682518559),(1179,250083535267882063511752671273),(1180,15827743316089871400992),(1181,1040450275608510665),(1182,4295295000),(1183,210015110414430),(1184,13134590742770001485897),(1185,72544072599579281021632713),(1186,633901773675297423283573186764),(1187,123709488251039),(1188,8412580057467071143977),(1189,3136320334185749331972),(1190,29319845709414273399390228),(1191,9003024534998502449353),(1192,210015110414398),(1193,1013428127148531847),(1194,210014908956737),(1195,210015110283329),(1196,3137857),(1197,4058707070319363227680),(1198,2629943),(1199,1253416),(1200,62871706672328035255042184),(1201,70126147164368727669645445),(1202,1153060607592603709),(1203,1387155418031357977),(1204,3137905),(1205,34156213174254881468891184),(1206,5132014195067140420346216924758069),(1207,3320765255823988736044),(1208,3800322039550977507336),(1209,117110136283270),(1210,3800466176181476532265),(1211,12101573072442572177416),(1212,1387141674538803220),(1213,1720437186975481918),(1214,1099010815800647895),(1215,3416373),(1216,9445872508950931939516),(1217,116556621946973),(1218,564564738362135384879714967593),(1219,25692699239112873404039188),(1220,1040457422299799716),(1221,119307279974472),(1222,1108018014853988545),(1223,25636487227),(1224,1080969466973855761),(1225,1026935627428962436),(1226,3514709),(1227,12987016787981436035104),(1228,7707625171273862982956177433247790),(1229,3383655),(1230,2941285),(1231,210013231210558),(1232,4169428084750654242847),(1233,9335052421375286984858),(1234,8412098143715613548569),(1235,1531270607113969684),(1236,72846340893921841952358536),(1237,4169459608299785142320),(1238,1441187618913247257),(1239,131957435981998),(1240,131407076188334),(1241,633901471333153050184327495877),(1242,73752518749803148616515732),(1243,8412616064269830922265),(1244,40878142403238240929875604352962658329),(1245,495449289687171103),(1246,508942495577907220),(1247,1860047126156558406),(1248,10920927384338228887560),(1249,623990693146725068796143673369),(1250,2398355985748044595232),(1251,4095641104608263618604),(1252,1391681012522254396),(1253,1753113),(1254,292766964684947476),(1255,963862685744357416),(1256,117108257235078),(1257,7933005262641651941521),(1258,9445872513900143747260),(1259,208915598639164),(1260,51346624230808135353636740391286349877),(1261,86867928686625),(1262,138555311251631),(1263,40878142403238241520247975905333608473),(1264,4612100385331260833830),(1265,210015110225951),(1266,1612350795918647366),(1267,77379554463065167451660447),(1268,170428664791078),(1269,735400463045238217874556133401),(1270,169878908977190),(1271,292766964483670048),(1272,14564384852),(1273,1531305793096949828),(1274,2531625),(1275,119860794851527),(1276,972894630655205523),(1277,67707742001203571661725838),(1278,292761466791313440),(1279,9335097462319832473764),(1280,8412152194057900466201),(1281,8449622216635707891860),(1282,1031444175731146949),(1283,114852565058370487919845417),(1284,9298289548613520146631),(1286,1724930340168572998),(1287,76472970819351584565690561),(1288,1139536063473451095),(1289,3449161),(1290,2892105),(1291,29319919473868721944264712),(1292,3137847),(1293,549490835746865190),(1294,86871619854360),(1295,900803498021822473),(1296,3320765255821304053764),(1297,623995533130310267332200071364),(1298,13208332683068834390057),(1300,77380587521266241387438240),(1301,98966248267911),(1302,9335079439674113589416),(1303,169328817643556),(1304,37480869804610860333277257),(1305,8412616101105618034729),(1306,14020088513050473963580),(1307,5192920853160710131223450944585897),(1308,9445872513900344090685),(1309,732948758531360015135107252228),(1310,170428463489062),(1311,13134545706772720951337),(1312,4501442454832206561312),(1313,29319919527918515347783700),(1314,1724931989905834064),(1315,15385147569556373078084),(1316,1384512),(1317,11363577184513824161817),(1319,77380144799411771631329440),(1320,117660629598233),(1321,1099010815330803913),(1322,1711436585461653596),(1323,170428664815654),(1324,77380144799408473029337248),(1325,76473634987712128990503090),(1326,563003283091013663),(1327,8412670170693921841193),(1328,8412616123095850721344),(1329,1153056760108196056),(1330,564564738362135393681713659957),(1331,170427859460137),(1332,14094753691269427855407),(1333,120960709206164),(1334,19647332235247982129446932),(1335,92369580261401),(1336,26642423812),(1337,12987016787981905764384),(1338,108312969494662),(1339,633901471333153050184327495884),(1340,140753059373269),(1341,117658348167263),(1342,11879637126),(1343,37783433354935644885319712),(1344,8412616109901711056921),(1345,1080990368634101844),(1346,1062977070778040516),(1347,227055459901478),(1348,563012082741026869),(1349,3514697),(1350,14942191485018731257860),(1351,9076843046387410083975),(1352,7969952822025031950489),(1353,77380587521266241387331744),(1354,1400679964164792358),(1355,1040433780048076967),(1356,4990047236500344315688311944708233),(1357,2007092),(1358,636373422070669573626290094216),(1359,40546159957512829663711936759556907028),(1360,623995533130310267332200112324),(1361,217707194990636),(1362,2140029502323630850052),(1363,218254266122244),(1364,252565763055637102942576877574),(1365,1585320401323024457),(1366,77380144857962415681773744),(1367,9445746397715736666272),(1368,99136086609449551411879961),(1369,13134644785966536564809),(1370,3547445),(1371,900799097895395409),(1372,11806425149670160539665),(1373,74357793388417197140459718),(1374,495226796428201961972371275801),(1375,2531609),(1376,77380587498748243787415740),(1377,851279296895164548),(1378,29319845686869884097691656),(1379,70126147164364877029589126),(1381,77380587570812985120686244),(1382,139103053717710),(1383,1108007568621101269),(1384,14899929301),(1385,2007164),(1386,127007083520025),(1387,1080943079768596521),(1388,604186074354943536044875022504),(1389,9445872510601272983675),(1390,76473450452711899523522708),(1391,1139531116745236676),(1392,1400681613432176678),(1393,1067478469435760772),(1394,1080969473349263401),(1395,15384967400829514850324),(1396,6653437517734143567478510691319833),(1397,108211847827261846859669536),(1398,250091091644622525645348741157),(1399,1837530776884428881),(1400,73752777022235678772707524),(1401,1612349146651205673),(1402,77380587593335930254500013),(1403,6198560919062917324825),(1404,10604445783),(1405,1860048775423967273),(1406,11806425149670160670752),(1407,41543324325933788479261859339272626310),(1408,486445391383273513),(1409,5213171073603478675579466721837224),(1410,37480722248671019093557292),(1411,114859759342613973703311405),(1412,15090697706921468829704),(1413,405366852517306372),(1414,1396172513696170031),(1415,261234070107922436),(1416,8855482117502896029894),(1417,4612122919274463871008),(1418,436899197338763296),(1419,14363033724),(1420,1040450275607871583),(1421,1585320401255964704),(1422,74357793388417197140197542),(1423,8191210140627843031175),(1424,9445818456958974992544),(1425,990909030104375492),(1426,516120),(1427,1612345298024710185),(1428,1153056760712044745),(1429,4612194984565821636688),(1430,9335025395928628043977),(1431,8117540287063797440645),(1432,122609976574111),(1433,1035950524204638342),(1434,76473450461726245536727208),(1435,99135643833552435346219033),(1436,1139538264577548504),(1437,972894631594852500),(1438,693273625967052098187840192537),(1439,1711436585461653564),(1440,34155733477832074415423532),(1441,972895730905170079),(1442,1711436584052031547),(1443,8523409190731657158863),(1444,210014908588079),(1445,12544200348022021038105),(1446,563003284097769510),(1447,25636356155),(1448,210027525054511),(1449,905307647540011140),(1450,571995099271332214541886472361),(1451,1040453574143418569),(1452,981902929958609095),(1453,1108007568553976009),(1454,76473782561672966145056988),(1455,4868352778878508134169617167360198),(1456,3726683693039764185108),(1457,1878069770868924493),(1458,1711436584052072507),(1459,9445746396616225054880),(1460,10330559509787811454981),(1461,1085494519158989007),(1462,9445872513900143747292),(1463,9076811512392851906713),(1464,609136020532996765652469997702),(1465,1603340847884836932),(1467,14094897806459651350560),(1468,1441220604597854240),(1469,1099010815733465281),(1470,1333088032240345093),(1471,1531274456545304595),(1472,1932097572630167583),(1473,10920927381589449711621),(1474,127008022102088),(1475,1108009218089877719),(1476,14094897793815267631136),(1477,118761684983879),(1478,210014103388219),(1479,4949479939599389216229334716137620),(1480,33853944789827131770781740),(1481,40878142403238244434833543401881018393),(1482,1819489987478298665),(1483,29319919473868721810046984),(1484,13208377720165357969481),(1485,19647332181198188725927944),(1486,217709812637772),(1487,250093207781356229803358027796),(1488,4612194980716792643632),(1489,10920936402532599889945),(1490,1657386790648406055),(1492,122060287959111),(1493,132505782591689),(1494,604183655912936430039030988932),(1495,8412688192242479177875),(1496,138553499295951),(1497,1607818055877165076),(1498,1071984270166999137),(1499,8449626716386238996644),(1500,9335025395928359600324),(1501,2941239),(1502,129757876101316),(1503,222657614962764),(1504,1108004270019092678),(1505,130857387728993),(1506,1720437186371412047),(1507,4949502224636011730346007116497096),(1508,1031445275377049801),(1509,8449622216635707965641),(1510,8560262142083443753095),(1511,77380144848956865694474416),(1512,2292179710789637652135441617723417),(1513,12544240884268099248148),(1514,70125667467947571225632933),(1515,10920981420936351916049),(1516,12544240881519320178708),(1517,1126026915805282482),(1518,169328817643540),(1519,4612194980714980483113),(1520,1914069978505052168),(1521,9003002018649834406021),(1522,990910679573217413),(1523,604186376475573839181181763732),(1524,109961431023680),(1525,1040450275608510599),(1526,4706086069875033720009534223843460),(1527,8449581680390569533588),(1528,120960709206212),(1529,9335065929974743187604),(1530,70126220951342823417462991),(1531,1108005919353659551),(1532,1108004270019068111),(1533,36875853429412795251048468),(1534,1153055660596584664),(1535,1153055660529352905),(1536,9002984002601856114836),(1537,237502900961340),(1538,6490611262250948313148962162155552),(1539,1040449725181534344),(1540,12101424440460393521157),(1541,1878068121400131637),(1542,1153055661200564440),(1543,37781330218939061262123040),(1544,1950087779065298964),(1545,8560329705975069728903),(1546,9335137996365948010660),(1547,1153048512697016455),(1548,279807697917532493240246542368),(1549,96718677764131257546350633),(1550,238048629899302),(1551,197366699671590),(1552,1720443783642538049),(1553,1139528917520589001),(1554,70126220906298579530875015),(1555,138003609223383),(1556,131957436039341),(1557,77379554490087315307290784),(1558,1031441426146336915),(1559,9003051565391755419781),(1560,9003096602489420095689),(1561,1441214007527809041),(1562,131406136795343),(1563,9445872495206566863053),(1564,77380144799408472895103136),(1565,13577312605486631624745),(1566,4058720597062372016160),(1567,1040457422434017448),(1568,1139536064413335652),(1569,8892362086054467592393),(1571,8892344075504718643407),(1572,1108007568822436055),(1573,69219231389185426411004063),(1574,636374026718118887518549606536),(1575,72846340934460285912645768),(1576,9335137994716412084412),(1577,139104395911369),(1578,111225750706035704868872240),(1579,96718677692073663508422681),(1580,348489191426497603892315798599155198771376),(1581,2292184663154700393794776561139737),(1582,46524947481439421195116757617077329938),(1583,131957436039345),(1584,1837528577726980174),(1585,405366852517617708),(1586,9335137994716076212392),(1587,37782990583554224417153049),(1588,711647912471830561),(1589,122105677200137505590386729),(1590,12483715221),(1591,2793783),(1593,9335092958719131476115),(1594,1787969185918369801),(1595,33248854623155220946264102),(1596,12986944723789791436832),(1597,1337629569381580838),(1598,13134536697925339783204),(1599,122060220833990),(1600,5132021627240958690710157740286099),(1601,9335097462319832539309),(1602,1031442526463664276),(1603,67077121941551),(1605,4990064567963310287404148496597126),(1606,77379554463065167384551569),(1607,1860048775423770686),(1608,8560262138227098968133),(1609,2941237),(1610,7464233777429770628539699872514124),(1612,77380144799410671918325920),(1613,1071984270166999264),(1614,8855513641600037798089),(1615,140752992272484),(1616,72544072604082879709167784),(1617,1040457422433755271),(1618,77380144799411771630887057),(1619,1837521980522930254),(1620,72846304040972137889333400),(1621,8523409190731656716435),(1622,115456474462260154803273772),(1623,1031448024424554697),(1624,15975173135897138208809),(1625,1013431426824708302),(1626,563009331411771440),(1627,11363649242107862130708),(1628,119311306506264),(1629,1387164214124421140),(1630,1157541660789178452),(1631,1441205211434917905),(1632,1139537714687090857),(1633,309517956776577237110430744620),(1634,116551789518869),(1635,67103352950438944727679108),(1637,1612345296145489967),(1638,105565801316527),(1639,2865988803515609755594741450668489226658807944),(1640,27203967239142594794635270),(1643,1396172513494868009),(1644,30528439411059537521967124),(1645,1337625720956297257),(1646,74357940935342691024519315),(1647,463926290513526825),(1649,86865780940825),(1650,11806767449630455439392),(1652,1842007985816510510),(1653,1139528367697231896),(1654,4612122914324849532953),(1655,240182432915927719463038009369),(1656,37782252628212986168188974),(1657,107598198429891477224464425),(1658,11806353092076257017881),(1659,16980295892),(1660,10920801280799883427865),(1661,72846082625991811911721096),(1662,1139528367697362984),(1663,4612194981816908029993),(1664,4612149942519683522601),(1665,34156176249234388490338350),(1667,732933046185684404675587416102),(1669,12544240880419607224340),(1670,170428463538214),(1671,1720442134777831503),(1672,126034243319974085320417305),(1673,71335183677961896652873934),(1674,604180935829842289425464361095),(1675,1657386791655301168),(1676,12101424440460393652249),(1677,49183728006410635056421302100664926216),(1678,11806425149670295044137),(1679,574473095154568256077478568134),(1680,1720443784716410974),(1681,11806479219254303899693),(1682,1657386792661942317),(1683,549501283858890793),(1685,1108020213407482071),(1686,1612356293946564646),(1687,1860048775423967270),(1690,13577312588992682000429),(1691,343045504566678581970258927184829140746408),(1692,8191250673024489439367),(1693,4990047236500344315688311944708230),(1694,70125999554385140944257157),(1695,93693891081159634069897222),(1696,102762089251001896586608646),(1698,7464233777429512374122667938791500),(1699,210014909087809),(1707,210013029638203),(1711,132506252427473),(1712,1783487578738401321),(1713,1783494178157273166),(1715,88520954478622),(1717,1612349146650951721),(1720,106113677393950),(1721,9003096601389706879145),(1722,1819489987679658030),(1723,8264952076524132671509),(1729,77380144857960215047700649),(1730,4575080794195117850661),(1732,1013429776953229457),(1734,1720442135448633391),(1736,1013432526336262303),(1737,83568588398613),(1738,574473699433001609407595872390),(1743,609139345669368582630597296297),(1744,9335178533710396661980),(1748,1720442132025958439),(1750,1384500),(1751,41875631369449486008200261808541991044),(1752,1008928926910283980),(1754,1139534415615705294),(1755,139103322218702),(1756,3800484189480138743849),(1758,1112516666678870180),(1765,1384472),(1766,1384535),(1767,1616854395545960510),(1771,4575080795294830805029),(1772,17249050720),(1778,3800484189479333339156),(1781,524312),(1784,9445746397715736690721),(1785,1581108),(1786,12581165902558564524052),(1788,1044962122310475873)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2687362 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24604880df1049 0x21840df8bc712c1 0x200409e82af00f2 0x2bf40928a2f0226) (w 0x2a3c3e28727156a 0x222464586b3000a 0x193415884d70c4a 0x150428186131016)) (q (w 0x544518bc30b32 0x82425c882904f6 0x24442d8deb114e 0xac426b81cb1b96) (w 0x184c6f5880b0c9a 0x24442380151146 0x14942dc81c080f3 0x25c2b483be824b))) (q (q (w 0x50c09f88d90a36 0x303c536871d027a 0x82414c811d1836 0x9ec09288a700f2) (w 0x150425c8829044a 0x216c45186130a06 0x37ac00a8dcb0122 0x372c5ef882680f3)) (q (w 0x202c12b882900f2 0x1c9c06740919bd6 0x30845a6811b0fe2 0x37ac00a852504f6) (w 0x2c94048883100f2 0x217a03cc80b0d2a 0xdd413480918ad6 0x12b4347829b0b7a)))) (q (q (q (w 0xac400a84d7014a 0x37ac13d864d1b96 0x252204bc07908aa 0x209c014802710c2) (w 0xac46e5806301ee 0x1e422a8deb0226 0x37ac00a8097037a 0x372c158882904be)) (q (w 0x95c0f040299bd6 0x46c41440298052 0x2084431829b04ae 0x37ac6e585250052) (w 0x37ac29281e28053 0x29fa031cdcb10c6 0x18e41ba82690122 0x18c13d868f0536))) (q (q (w 0xac426b82571052 0x37ac00a864d1b96 0x202c014807908aa 0x114443884368053) (w 0x2de446b87b680c7 0x149408d882680f3 0x2c9425c88290b72 0xa66e58deb0052)) (q (w 0x212a048c0771131 0x9440b1876d055e 0x230447986750bd6 0x30643e287b90226) (w 0xeac14d82b10d66 0x37ac00a82091376 0x29444440978b32 0x44c4ad84b31316))))) (q (q (q (q (w 0x150414182af000a 0x25c44688430a06 0xac431282091376 0x546f5829b1b96) (w 0xeac1d785991016 0x33e22a8b42812f 0x4a43fc895b139e 0xa6c15882af0226)) (q (w 0x166440580151bd6 0x231a07bcdcb0756 0xf2407b883d023a 0x37ac6e5809710ae) (w 0x27fa04bc599002a 0x2b5c0468075038a 0x33c45340f783e6 0xabc089895b0966))) (q (q (w 0x1407b89bb109e 0x15043b682830072 0x22f443188b50a06 0xecc1d583a7012e) (w 0xac431285990b5a 0x37ac14d80291b96 0xe61b2880b002a 0x25e22a84611881)) (q (w 0x212a048c0cb0121 0x228c1918b43126a 0x22d410483c90122 0x217c44680970ede) (w 0x372c01c8bc3116e 0x202c00a8deb0052 0x95c3b7846a8073 0x2462a085030c26)))) (q (q (q (w 0x184c56c8c651851 0x2ef41c28257012f 0x372c41d836b0b16 0x140c01c880b0052) (w 0x5441a8bc30a82 0x1864618868e8073 0xdd458183ab06d6 0x372c30985031786)) (q (w 0x37ac158801509ae 0x202c23488350a9a 0x1afc51140398072 0xd9c177840102c2) (w 0x189412b8b170c26 0xe440580291b96 0x33e41a85410a06 0x10040d6823317b5))) (q (q (w 0x1dbc32282290b6a 0x1504281836706d2 0x32fc02e88088237 0x1fc406f872710a2) (w 0x6fc3b885d10046 0x46c45488650d1e 0xac426b837504ae 0x202c6f5829b0052)) (q (w 0x545e1859906ce 0x33c69d80050012 0xda441a85030a82 0x8e3128dcb0072) (w 0x222445388671001 0x256c16084b30e42 0x44c03d8c6880bb 0xf403a80f700ba)))))) (q (q (q (q (q (w 0x2aec62f83ef0602 0x8a45de8c830afe 0x118441d8cfd05f6 0x34ec54c80050046) (w 0x372c26b8625019e 0x202c6f5829b0052 0x140c01c836706d2 0x20d45e185990a82)) (q (w 0xa4c1194023802a 0x16d433081ad017a 0x18943b7809114b6 0x184c01c836706d2) (w 0x30fc00a8bc30a06 0xdd42a082571b96 0x20d4405802308aa 0x29d423e82fa80bb))) (q (q (w 0x172c28d8bbd0056 0xdd45f5805d0d1e 0x8c22a8c3f080a 0x184c28185411786) (w 0x202c01c8367106a 0xac400a84d71b96 0xa441d40239bd6 0x2d45468c6a8073)) (q (w 0x5cc49b8189015a 0x17614d8225028a 0x1d642b82dd10b1 0x1ee01c876f1071) (w 0x1a5441782dd00b9 0x1ec6f580150412 0x20b46e588270046 0x127c5fc836a80bb)))) (q (q (q (w 0x1741ff80bd094e 0x274203dc0390c4a 0x2bb2048c3ff17d6 0x179c2e4850f078a) (w 0x267c4aa8b4f1a06 0x168447988d10f62 0x1c7438f87230b46 0xa6c10482c112b6)) (q (w 0x1ec048805c817b 0x33dc2838a2c80bb 0xe40118dcb00ba 0x11542308b1680bb) (w 0x176405802900ba 0x12b42598b571031 0x203c41086af017a 0x8c6e58deb002a))) (q (q (w 0x1ee02e862511ea 0x642d8001114d 0x2b341b5840101ad 0x20a430a8023002a) (w 0x153422e807b04ae 0xf841ae409180ba 0x1ac1eb809105d6 0x15346f58015037a)) (q (w 0x2f403d805d08ba 0x209c6f58023002a 0x5425988391b96 0x1ae312805d11ea) (w 0x20a403580630001 0x372c47a807b04ae 0x18940118deb002a 0x6014883b00ba))))) (q (q (q (q (w 0x33da00acdcb104d 0x402e8dcb00c6 0x8e06a80018072 0x2e0c0b240298036) (w 0x17601188308073 0x1ae414825500c6 0x20d203dc0d50345 0x20e43f488df14aa)) (q (w 0x21fa048c6391a8e 0x2104441887b097a 0x35403188a0817b 0xa400040cf8002) (w 0x35400d4029904e 0xa207bc82701af 0x354450402984aa 0x49606a886e8237))) (q (q (w 0x109417c81598236 0x2c59780c507fe 0x58631182550002 0x59612a81590001) (w 0xa20c4c3ff17d5 0x492014c8330a82 0x592092c00104aa 0x6ea0b2c1610312)) (q (w 0x9245ed851b0cb2 0x94c5fe84270486 0x79a0c4c5030c2e 0x2f9a0d1c5ad140a) (w 0x21820ddc60d083e 0x19aa0dec4250492 0x6bc34782870376 0x68c0de841f0392)))) (q (q (q (w 0x624302860d0802 0x140c3ed876d02f2 0xa45fe825302ca 0x6f2014c1610c2e) (w 0x49408d4179940a 0xc9c192840102f2 0x496000802902c2 0x140c2a081890a6d)) (q (w 0xa401f812502ca 0x272a014c62502c2 0x140c2a08ac71826 0x49601486230002) (w 0x82429882750071 0x209c41a8d23167e 0x32414d882d1072 0x1fa439386eb11be))) (q (q (w 0x5864ab80398fe2 0xec441d84ad1056 0x272a0b2c00101ca 0x21cc0b2817995a2) (w 0x412981250c2e 0x20a4035802904aa 0x1f603e88248053 0x1f2092c3ff1395)) (q (w 0xe404889e30b32 0x20c41b583251056 0x40628ad10016 0x1f45c789ca80fb) (w 0x128424d8487024a 0x20ec5d784e909e2 0x21cc00082550946 0x244402e407d8c2e))))))) (q (q (q (q (q (q (w 0x1504511841d140a 0x185c439807d0a06 0x1f625184a10936 0x1fec2b5899111f1) (w 0x20e2062c87f1106 0x31456b82011742 0x2f2092c3b707b6 0xf34062416582c2)) (q (w 0x31643b88830ff6 0x1ec441c87b31061 0x1c7c39188d111be 0x58456b820103b2) (w 0x2092048c0c50122 0x2f401c883113c6 0x13e408980910262 0x9540008827024a))) (q (q (w 0x185c1ba883b10e6 0x12b426581648073 0x95424380010072 0xdd4251883b10e6) (w 0xdac5a3861700fa 0xe612984a10936 0x20ca03ec01b104d 0xe4413800101ae)) (q (w 0x90447e409184aa 0x19845de851b083a 0x140c30b86250cb6 0x2441ba868f0a82) (w 0x11d2048c2530072 0x77468981af0482 0x151c30b85af0b96 0x20ca05ec0590a06)))) (q (q (q (w 0x2ec405e80c59786 0x2f407b8832817b 0x185c048876f181a 0x403580290072) (w 0x20ea014c82904aa 0x222c45788ab04da 0x4dc4314039912e 0x215c42c885f10ca)) (q (w 0x27a2048c42f0036 0xfe438486e31a36 0xb7401c8a470be2 0x32d4000888b00ae) (w 0x225c2a088ab0ad6 0xe645782091076 0x14cc01c85a310a5 0x21f441d82090536))) (q (q (w 0x225c42e88af1156 0x95400086250122 0x31546ab40398a82 0x347406485311a36) (w 0x1c7c37187bb0fd2 0x24614d820900ae 0x1f0c68e8c5503e9 0x1cec545872711e6)) (q (w 0x2f614d82090e8a 0x11b40b485ef1435 0x28c4554850d0c7e 0x2f459b83510b76) (w 0x244468829b05ba 0x250437640d78b42 0x168406b841707ee 0x244468892905ba))))) (q (q (q (q (w 0x342c073895a81af 0x3de14d83f708da 0x234405e8a31166d 0x24a406b80f70122) (w 0x22ac43e82090122 0x225c42e888b115e 0x4292807d0123 0x1934217854104aa)) (q (w 0xcdc0a640398072 0x24a446887570f62 0x1e0c3b3875b0e4e 0x1f541e487890efe) (w 0x216443180750246 0x1f642e885510ae 0x1c9c4948b4b03b1 0xb7459b87450e7a))) (q (q (w 0x7d425682b8817b 0x23cc3cb87b11a3a 0x1d8c3ac875f0e4e 0x35e14d820905ba) (w 0xeec06b80d10db5 0xb7410480bd0786 0x225c44588af10fa 0x10bc414807d0036)) (q (w 0x22ac00d885e80fb 0x189401c807c817b 0x10bc05e802900d6 0x441482550a82) (w 0x20a412a800102b2 0xe6455440398a82 0x1ec419f80ef1876 0x1c8c0b48a130d8a)))) (q (q (q (w 0x15c1608b9b0e42 0x13dc1db81130412 0x362427d40d789e6 0x1c640ec8113022a) (w 0x35c25684c90986 0x3de10482dd0536 0xf0c50388df006d 0x15ac2998bd10b42)) (q (w 0xde10482dd0536 0xa6c06b84c701ed 0x35c4738db481af 0xdc41d867f11ca) (w 0x20e400086250a4a 0x20bc4168831106a 0x8c4158541006f 0x209c01c802900d6))) (q (q (w 0x218201cc82904aa 0x155a06bc15b05ee 0x101c5ed89dd1412 0x35c0058cc7045e) (w 0x189412a88e7170e 0x1a3c69b85031826 0x185c5fe82550c4a 0x20ac217803681ef)) (q (w 0x1a3c07b8255104e 0xa4035861717fa 0xde02e88290072 0x2e743a585a11879) (w 0x3458c8b9681ef 0x3dc0648a7118ea 0x48c24784890792 0x2164431829b00ea)))))) (q (q (q (q (q (w 0x1f4048801b10aa 0x20a421780bd0a4a 0xa40358625105a 0x193402e82550002) (w 0x20a430b8bfd0cfe 0x288203ec039006e 0x2465b480d1132e 0x1b143c284b50192)) (q (w 0x1664390872512b6 0x8245e18b1519ea 0x221c445829b0246 0x443b88571122) (w 0xd8c1dc8c3c822b 0x49658a804518ba 0x19e467a81ff1809 0x1b244798725131e))) (q (q (w 0x4de091829b0d82 0xa6c09b80c90249 0x263c3c941258246 0x23cc67a82bd11ae) (w 0x31e43c4877d0e4e 0x14f42cc889d024a 0x19340008bc30246 0x2ff433f807d022a)) (q (w 0x95403580290c2e 0xe401b829b1052 0x185c5fe867f1066 0x4de01c80371052) (w 0x10ec1918c490981 0x166461e84ad014a 0x21741e48bc30246 0x189414d813710c6)))) (q (q (q (w 0x454281805d0002 0x2ff401b867f00fa 0x1ac01486170072 0x2e4a09bc82904aa) (w 0x1a9c50b414d880a 0x2aec0528301095a 0xf240a68c350982 0x21544418bc300ae)) (q (w 0x140c08a813710fa 0x17401b867f00fa 0x4312803917fa 0x1ac41482550c2e) (w 0xde41482530052 0x1e201cc1591051 0x351c1ce8111022e 0x2d8c4798b0709b2))) (q (q (w 0x1cec393892911be 0xc041a887450e7a 0x10bc29284ad0876 0x1e614d82dd0c72) (w 0x1d541b1811f0089 0x13641a88b370722 0x1b2c4948b631426 0x255c3f887e90fd6)) (q (w 0x217443e82dd00f2 0x4445883b112e 0x2940068a7080f3 0x1ef452084ad173a) (w 0xa6c09184910c72 0x215442b885910ca 0x10bc05e80790036 0x16e4014806b0072))))) (q (q (q (q (w 0x94c3b780e51952 0x20a401b82550002 0x29462480d68073 0x1e631284ad16d6) (w 0x94c0728ca91065 0x41a03ec2550002 0x3f400587f5151e 0x256c10380a509a6)) (q (w 0x94415829b0246 0x21646338864817b 0x6bc1a280bd10aa 0x7740ad82490482) (w 0x16bc2e885cb177a 0x1f45e185990ba6 0x3946548b6b00f2 0x18942a382530ede))) (q (q (w 0x185c60682550002 0xe402e80590a06 0xdc014882900d6 0x150428180a28053) (w 0xe6086807a806f 0xa402cc44d1065 0x2da4552406b80ba 0x2de446b80c901a2)) (q (w 0x203cc7270d96 0xf04092407d8a7a 0x1fbc3c284e7105e 0x1a9c31c89831a8e) (w 0x16640008df31076 0x20e2051c06b1786 0x112419780a3166a 0x10bc00d807d0052)))) (q (q (q (w 0x1ac414800100ba 0x6e4138df31056 0x1dfc63a8b9d09c1 0x253449480c90782) (w 0x1ae16e8bd3032a 0x20c200dcdad0035 0x8c416802908a2 0x16fc656401b8036)) (q (w 0x76438d820503fa 0xa6c58d899709ce 0x1fa43bf871f0246 0x1f6228882c8053) (w 0x8ca051c18701dd 0x1f44e540bd800e 0x7ec551407d8002 0x3240688a7100b6))) (q (q (w 0x48c0ec827301de 0x6dc367825910f6 0x19b45258cb705ce 0x23644bf86c90e3a) (w 0x2cc11287090e1e 0x400d80d51146 0x1e14653831280b7 0x1c9425a89290d8a)) (q (w 0x7644ad871f0e42 0x1b7c35081cf03ae 0xa6c4f480c901a2 0x1b3c12c887b0246) (w 0x14945258cb705ce 0x35445180b3044a 0xe5a06bc0010036 0x3bc13c8b51030a)))))))) (q (q (q (q (q (q (q (w 0x27a415e827303b2 0x3f611281230536 0x41e0e781d71215 0x2ef2086c37715d1) (w 0x4562a0850309a2 0x1db40c9864302f5 0x6c11a83ab0b62 0x100432288fc822f)) (q (w 0x31ca08fc233072a 0x6bc0bb800b0806 0x163454b876c824b 0x268c08a8229086a) (w 0x1f4197861106ce 0x1504281805d0892 0x8cc00380a10c1a 0xa3209bc01b046a))) (q (q (w 0x25c33586811982 0x4dc1b5858b0cc6 0x184400d82350c0e 0x4de5e185410a06) (w 0x23cc5258d4710f1 0x89436186c112fe 0x9cc0198396829b 0x76415e89e90366)) (q (w 0x351c3f887271182 0x1a9c41582250536 0x7342198bdb0c6e 0x16d455d817f04b2) (w 0x296c1b5858b012e 0x43128525026e 0x2f0c2cc801b046a 0x1742a085030c22)))) (q (q (q (w 0xa44948d408067 0x12d441780d11072 0x20ac091829b0c92 0x2f0c2cc807d04b2) (w 0x4019831b090e 0x174224801b046a 0x8a405e8bda8053 0x10cc56c858b0cba)) (q (w 0x18942da8abb0352 0xcbc308801b046a 0x140c02e844900fa 0x2f0c01980290a82) (w 0x19f42c185908053 0x112403e832f0c22 0xa4419403380ba 0xa602e844d0066))) (q (q (w 0x6b422685b50189 0xa602e80330052 0x2cc52b8c6f082d 0x199a04bc89710fa) (w 0x48c4f782710c66 0x7ac0d78647044a 0x18441b281150b1a 0x55c43082d5012e)) (q (w 0xfcc65184070016 0x8dc12c876d02c6 0x394226852f0a6a 0x150428186250002) (w 0x174224807d065e 0xcc014801b046a 0x14d411b82591056 0x4072844d0a5e))))) (q (q (q (q (w 0xcbc2a085030c4a 0x8d402e844900fa 0x2f601980290036 0x1fec05983c90241) (w 0x1ffa062c8791106 0x31dc4fe889d041a 0x29f404680c50246 0x8404b80bd090e)) (q (w 0x55c43082d5004a 0x8941f984070016 0xe9c2cc876d02c6 0x8dc65182590766) (w 0x394226852f0a6a 0x150428186250002 0x1124019807d065e 0x174014801b046a))) (q (q (w 0x14bc29a83af0886 0x189428185410052 0x1124226800101ca 0x1ce4086402580ba) (w 0x29cc27288ff0e36 0x1e1438e87f1073e 0x9cc13c81fd0dea 0x1c3438788d91182)) (q (w 0x89452b89ef13fa 0xa614d81230792 0x20d2019c9f100b9 0xcc03e8af7004a) (w 0x23612c801b0002 0x152a04bc7e510b9 0x9c433385f70b0e 0xa6c0358a6d090e)))) (q (q (q (w 0x20ac05982250246 0x113403e86111066 0x97c33e803300ba 0x39400d8235011a) (w 0x23601288350002 0x2f61478abf05cd 0x3240688aa718ea 0x123c1e4822501ee)) (q (w 0x316059806b0912 0x170205ec04d0179 0x16842b78149117e 0x2f4538874b1546) (w 0x122406282a3054e 0x2cc112806b091e 0x33644c340c58792 0xa8c1538b0e821b))) (q (q (w 0x25044a541158292 0x23443f88d0b0e36 0x48638488c11252 0x1b7c1a0873f1749) (w 0x4840648a3d01d6 0x3141e4811501a2 0x52c11280b3021a 0x298444180c5821a)) (q (w 0x2cc197822510fe 0xee42d48c3c822b 0x2e743a58aa30243 0x2f42478a71026f) (w 0x9e41398b1500d6 0x48c059829b14da 0x1c9447f406b844a 0x31d414780bb0d92)))))) (q (q (q (q (q (w 0xa6c091813714e2 0x253209bc3c90192 0xf2409b848f05ae 0x9cc13c806b116a) (w 0x48c14d8a6d162a 0x4520acc0b3044a 0xcbc0728159130a 0x5660a5810c822b)) (q (w 0x218c42f80750189 0x1d619780b3044a 0x106c6c284db169d 0x23cc53380ef047a) (w 0x1b2c55a892915ce 0x1d1439e873b1182 0x15c05982251a32 0x269403e40c58792))) (q (q (w 0x400d8033004a 0x23408a825900ea 0x17422480250066 0x1494000801b00fa) (w 0x5863f2886282b7 0x1c8c49487b10ac5 0x1aac38881fd0e3e 0x344538869d1546)) (q (w 0x89453682730192 0x36320b2c29b0166 0x106c2f48c5512d2 0x1d2a0bdc2dd1a16) (w 0x2e94538863f0786 0x1ec44f48d8d0726 0x1d7c46088f30dea 0x52c0bd87630eb2)))) (q (q (q (w 0x89405982dd021a 0xfdc685417b8536 0xeec3f4874b1252 0x5ec4d586790786) (w 0x9cc15b8aa30b46 0x52c0a481650536 0xb7411280b3021a 0x32406886de82cb)) (q (w 0x1c240fe89e902f7 0x29c40b28d110606 0x43412c814b10fa 0x22bc3f282dd10ba) (w 0x2cc046815b1156 0x6c11285250066 0x113403e864d0002 0x2f2012c02500ba))) (q (q (w 0x41c0bd4033815e 0x25fc0738cb680fb 0x15c11289c10dc6 0x2a9c16c874a811b) (w 0x267c38d82e11a32 0x1bec38088f30dea 0x324073824f196e 0x2f604683c9044a)) (q (w 0x3945fe854f04bd 0x184400d82350002 0x9cc5364107804a 0x2bc0a286de821b) (w 0xa6c53688f10192 0x5a405e415b844a 0x209c5ff882d011a 0x1a9c41c82590d02))))) (q (q (q (q (w 0x1dbc000801b0c22 0x2adc272408d804a 0x24c56884ad011a 0x2fac03989930596) (w 0xbf41c4825901ca 0x8ec3818785059a 0x2fc457185f704e2 0x18445ff83ff17c6)) (q (w 0x89400086810a0e 0x6845668a6b014e 0x87205ec01b004a 0x1bd405e880700a6) (w 0xb2c11d80930e02 0x17dc1c48271059a 0x264c571807305fa 0x2fc45f180a705aa))) (q (q (w 0x2fac0d08acd14d6 0x1dbc000822501ca 0x2ffc12c801b0a0e 0xffc30880250d02) (w 0xf244dc8a6e80a7 0xffc0298839105a 0x2343b780010c4a 0x943408bff04b2)) (q (w 0x406a88310c22 0xa44dc807c80a7 0xa6c11283c90066 0x18942928839170a) (w 0x1dbc41883ff011a 0x400d80d5004a 0xa641780531056 0x14e09c8c8d07c9)))) (q (q (q (w 0x14c3ff89eb17ad 0x153c0838859028a 0x225c4728b390cfe 0x3541128895113a) (w 0x1dbc000801b046a 0x20ca029c029004a 0x18443408bff141e 0x41a039c507004a)) (q (w 0xa402980731bb2 0x2c23e8a048053 0x328c2a2805397e2 0x15045fa825f159a) (w 0x241c45583ff0a06 0x407281070cfe 0x1ce012801b046a 0xdd45ff8a0f1155))) (q (q (w 0x9430880730d02 0x943408c9e80e7 0x186408b8bb880fb 0x1504281898905de) (w 0x47a046ccc1004a 0x16d419481ad0012 0x2c72004c5031576 0x189400485b1024a)) (q (w 0x943b7801b046a 0x151466085410a06 0x2b340294009811a 0x241ff8bf51946) (w 0x15045e1825f0a8a 0x1cc03e88350a06 0x6c11a800101ca 0x2c6461e4009804a))))))) (q (q (q (q (q (q (w 0x23c3e788870792 0x189455d8c5f193a 0x227406a88950c22 0x8d412f85030ede) (w 0x409180e50036 0xdd434088790536 0x2ce444b8bc30b32 0x2444c80250a82)) (q (w 0x225c5e18c350052 0x225444c85411672 0x406a80290012 0x9461a4009804a) (w 0x21dc26d8c5c8053 0x26546a386730836 0x1bec381814d11e6 0x261c4b385e907ee))) (q (q (w 0x32041b68037027a 0x2cc206822505aa 0x2c04a8c9d0b32 0x23c3088c5f0f9e) (w 0x245e180291576 0x328c28185410c4a 0x8d41ba868104be 0x1dbc00080e50036)) (q (w 0x1ddc3c04053804a 0x12145fb88f3095a 0x2f6c4b380a10df6 0x198432c813d06d6) (w 0x14c5de88610b16 0x23c3e7800b080e 0x328c0148abb18be 0x243b786110c4a)))) (q (q (q (w 0x15045e185990a06 0x8d41ba868104be 0x407280250036 0x23641cb8a568053) (w 0x259c2da86fb039a 0x1dbc292813d022e 0x97c660817f0012 0x6c11a83750d02)) (q (w 0x14e00080e5004a 0x58c1cb81cd1639 0x4dc05140738a4a 0x834247897f0d92) (w 0x27f463b87090e1e 0x218416a8073147a 0x9cc06480d100a6 0xa6c4de8b150d36))) (q (q (w 0xa4453887b0246 0x1a042cc825f02fe 0x140c2a083751786 0x8d406a82250c4a) (w 0x2cc012876f01ca 0xa600080090036 0x23cc364871f01f9 0x35c37d870312fe)) (q (w 0x1494035805b01a2 0xa445180090166 0x14e000801b01aa 0x9643408bff12d9) (w 0x39400d80d50c22 0x2420680250002 0x16c029887a80b7 0x14e014800101aa))))) (q (q (q (q (w 0x29c43508aef01ed 0x32458a869905c6 0x17a43b0406b81a2 0x2944c386fb095a) (w 0x894006814b05ce 0x3dc247894c80e7 0x1cc53886a115de 0x2c54059888d00d6)) (q (w 0x48c14d80d10192 0x943b7894280d7 0x240298029081a 0x1cc035889080e7) (w 0x6c29282b1022a 0x2420680250ede 0x14e02980290002 0x4fc67c89f512cd))) (q (q (w 0x1c6c3a5406b8406 0x6341278a71133e 0x1bec38088f30d2e 0x2d3a03ec05712ce) (w 0x299c5878a71173a 0x23637d88d911e6 0x286c3d881810b91 0x2d3c32082a30fda)) (q (w 0x1eac5ce82810afa 0xf241128a710e2e 0xb5c03e806b0fca 0x19b203ec0c505be) (w 0xb5c035807d011a 0x96403a80c505be 0x6c292882d022a 0x1034012876f0c9a)))) (q (q (q (w 0x14c01480010012 0x22d412c816080d7 0x1cc03588911106 0x943b780010036) (w 0xa602980290012 0x14e45580971115 0x1ae07f88e706d5 0x2af2039c1331261)) (q (w 0x1ac03988d3019a 0x1a041ba805b00a6 0x94000801b04b2 0x20ca004c0290012) (w 0x41c33f80258052 0x11fc01240098012 0x5d454e40098012 0x30fc18486290692))) (q (q (w 0x961ba854d063a 0xdc1c080f502b9 0x6a43958ad905da 0x8d434782591942) (w 0x184c2a680090036 0x2ef2014c3750a06 0xd241ba854d189a 0x8d43098b7b04be)) (q (w 0x14e00080e50036 0x16e1a185d10fb5 0x367c035c2310d69 0x14c02d81ab0016) (w 0x104412f8c2f1ae6 0xdd40148b7b1862 0x39431286130a06 0x1534000801b046a)))))) (q (q (q (q (q (w 0x14e18e805c8053 0x14e40cb85d106b5 0x2dec12f80530a02 0x6c11a800101ca) (w 0x14e2a6862517fe 0x16e029854d1621 0x1ea03ac0090d1d 0x1f6000809b0212)) (q (w 0x109c24084730071 0x2ed44d781ef00fa 0x1d416482d11066 0xbfc029805b063a) (w 0x2ffc2a680290002 0x1e1b58409000e 0x2c8c2148c6d19b9 0x7b201cc4090c4a))) (q (q (w 0x2441d800106a6 0x65c43640538036 0x14a02dc54d02be 0x16c03ac11b1bf2) (w 0x8d400080e504be 0x20f202dc54d0036 0x23cc422884b08f6 0x18e453d893f019a)) (q (w 0xdcc0f789fb00fb 0x6c0008bb50b32 0x10dc06780091076 0xb24168883916be) (w 0xe402d8b7b04b2 0xa41b5806b000e 0x1e5ff854d0c4a 0xe6200847717c9)))) (q (q (q (w 0x27ec01c807d1075 0xdcc0d681ef0466 0x2c4198bb50b32 0xdac55d84370642) (w 0x96416482d11072 0x6c11a800116f6 0x153431280290012 0x46a01cc00717fe)) (q (w 0x230a029c00100a6 0x16e2a685010ba2 0x1a3c02d831d00e9 0xe45ff80290012) (w 0x1a3a02dc0010a9a 0xd7464d80090ba2 0xc84005806905e2 0xe412f800717fe))) (q (q (w 0x3942a6801b046a 0x1d4a034c05b0002 0x1a429c8177032e 0x1c01c825f00b6) (w 0x6c11a800101ca 0xa0a003c54d0c4a 0x140412c83a70356 0x1c20883190d1e)) (q (w 0x1534004862517fe 0x96460b8282800f 0x189429c81eb06e6 0x14e201cc5010a9a) (w 0x24ec029405b832e 0x230c2cc83a70072 0x1c30a85fb0a02 0x1f3201cc54d0052))))) (q (q (q (q (w 0x8742b582590d9e 0x2cc2488ced10f6 0x8c029c8951146 0xe418e883b0236) (w 0x400d80070c2a 0x1e014832f0012 0x400d80531141 0xa401180091076)) (q (w 0x75201cc93b065e 0x209c4188835028a 0x21c402e40538036 0x2441d4007800e) (w 0x2c8c56a8b5480d3 0x57c0cb8c0680d7 0x1aa03ac00700ba 0xe4003800105d6))) (q (q (w 0xe0a003c0750c12 0x8c44a88a30d9e 0x1c00d80290002 0x1a4419832f043a) (w 0x874003802900a6 0x18c0348833065e 0x394003825f000e 0x1e000801b046a)) (q (w 0x247a011c3ff1275 0x1c012802310e6 0xa62a6805d063a 0xa42fc805b086d) (w 0x1fc69e802304c2 0x189402e831d004a 0x195a003c0070a9a 0x114402e40238926)))) (q (q (q (w 0xb5c6314007800e 0x99420d8aab08de 0x26543c2893f0cea 0x8f437d870311e6) (w 0x9fc31c8a9f027a 0x15045e185990d3e 0x2cc11286130a06 0x33b400388770922)) (q (w 0x330a012c01b0002 0x19d432884b1054e 0x166431c8aab127e 0xfdc5854029976a) (w 0x2aac32885f30aea 0x1f84494877f0c72 0x2ad411282e7132a 0x12440598bd30ec6))) (q (q (w 0x1d64479802909fa 0x26543f089290efe 0x19b413b89670292 0x21dc5e98763156a) (w 0x1244059800719da 0x29942a7801b0002 0x1034676802510fe 0x1c00d800101ca)) (q (w 0xe2c5f8402580d2 0x11f4502836b1a26 0xffc2a28bf50016 0x328c2a085030892) (w 0x39412f8025105e 0xa6000801b046a 0x142c24583cb1615 0x18e453f80230caa))))))))) (q (q (q (q (q (q (q (q (w 0x303c00388870066 0x237c112812304f6 0x1e143908a130e3e 0x6c0008c570e4a) (w 0x1a92011c8990536 0x29b40538a6b090e 0x9ec01480230536 0x894012882b0246)) (q (w 0x8e00d80690002 0x18542248b7b1071 0xa64718826804b 0x1b4c61a82f506e5) (w 0x6c11a8bc306ea 0x112412c8b7b0012 0x15ac31640398c2a 0x2e1441a88271562))) (q (q (w 0x2f04053840d0602 0x400d8625175a 0x112412c83ff000e 0x1a401c80250c2a) (w 0x20b4014883480a7 0x940298be5090e 0x11241ff82590072 0x9603480070002)) (q (w 0x209a014c27f1545 0x39412c882f1466 0x400380250036 0x8d4327851a8073) (w 0x140c30980070036 0x30443f140538a82 0x15a454f8651027a 0x184c11280530c72)))) (q (q (q (w 0x2cc5e185410a06 0x964248801b0002 0x20bc01c802500d2 0x2a02011c023004a) (w 0x96400d8001000e 0x11343468374804b 0x692012c0251066 0x14e56880398992)) (q (w 0x40128833105e 0x14e0298000804b 0x29a42bb812b1a8d 0x106c31c8957092a) (w 0x1fa44ca87e30536 0x1bec3818ab50e3e 0x23a416e866d1a22 0x9ec029882f0636))) (q (q (w 0x1494416882b106a 0x1c0008225046a 0x94004883b0036 0x1f8c583405b9066) (w 0x25fc55a85130e3e 0x9ec3368495091a 0x9aa02ec29b0c72 0x23ac29b81130112)) (q (w 0x6640c9819b181e 0xdc1c68cab027a 0x8943128daf0016 0x1c00480010036) (w 0x11342818c130c76 0x1e30985410536 0x194c0b18c1d0fc5 0x146c0108569199e))))) (q (q (q (q (w 0x1c0ab8861006e 0x894312827b00a6 0xdd4281801b0012 0x184c2a08639089a) (w 0x16c419825f1056 0x394011883b004a 0x2400d82350002 0x256462b40079062)) (q (w 0x2631c829b1a8e 0x2d340eb80d102b5 0x26091827b0012 0x600080d5000d) (w 0x1b440f8ab91009 0x2a2441b400780de 0x96441588290002 0x6e41c82551076))) (q (q (w 0x35442184c91111 0x8612e8815019a 0x2004423813101b9 0x1fc43938c33019a) (w 0x229414d859b0cf2 0x12b443d88a71032 0x2f2c596878a8047 0x8c065865f0946)) (q (w 0x18d42fe86010c4e 0x159412c846304ba 0x6c308867f0042 0x132c2db401b8002) (w 0x1b40ce813b1b06 0x28ac6668b3319f6 0x128c21386671932 0x313c2c282fe8047)))) (q (q (q (w 0x140308b5d16da 0xea4080832d09d6 0x17fc300802303d2 0x184448c86350bfa) (w 0x9542b0825d0002 0x204a011c68908c6 0x7cc3a0802594a2 0x9742b48517033e)) (q (w 0x95441480231076 0xfc2b08c4f12fa 0x87423180610f1e 0x146a01bc01b0b72) (w 0xbfc01b85e50332 0x1a2431a85ff07ce 0x118c0308c4f000a 0x26c201bc01b0ac2))) (q (q (w 0xe1c4d985e503ca 0x313c3c7803705da 0x1a242b0800100c2 0x87401183e708c6) (w 0x19ca01bc01b0b72 0x20a4256863907a2 0x874011883b04aa 0x15a4012801b0b72)) (q (w 0x6746c18bcf0b32 0x401b8b330f1e 0x25f42dc821d04ba 0x118c00d85610d12) (w 0x1e3c0ce8aac804b 0xd941d483af1186 0x8641b5403787ce 0x9408984fb068e)))))) (q (q (q (q (q (w 0x1a24231803707ce 0x402012c01b0ac2 0xd1c10c8d1f16b2 0x2f3a01fc3e709f6) (w 0x14e0f281a90b2e 0xf9c4618a771362 0x18e414d8a7e80b7 0x874011883b04f6)) (q (w 0x44c12a88290b72 0x118c0128613007e 0x400d85610d12 0x7945e785691056) (w 0x1a242dc821d1362 0xfe00d85610002 0x178c4d9819d189d 0xfc62c406387ce))) (q (q (w 0x184c03185b703ca 0x15840008037004a 0x8c1f384630d12 0x9600d85b9043a) (w 0x1e1c03180530b6d 0x2ccc1d4894f00c2 0x187453c8a370c02 0x118c01180250c2a)) (q (w 0x87434485610002 0x210a00dc01b0b72 0x6c0104023819a 0x8600088368037) (w 0xfa427a841906b9 0x1c42688050262 0x2dcc64885c0800f 0x1e54003859b0566)))) (q (q (q (w 0x2ae448788ef0fba 0x18e4059856b146a 0x9ec38f89ad0f76 0x15942318839000f) (w 0x86427940258002 0x434483e700b6 0x269a01bc4630aca 0x8fc11d86530a16)) (q (w 0x944bf892911be 0x20d413d86390166 0x9641d8613006e 0x272201fc4070879) (w 0x18e40598bdd00ba 0x189c21e405384f6 0x37345fd88a707e6 0x445c84ff044a))) (q (q (w 0x9ec31c80b308c6 0x6c4168dcb00a6 0x28d446f800680bb 0x6c000805300ba) (w 0x372c41684630aca 0x2a7a003c27b0c72 0x17fc2438053827a 0xdc1bc84f3047e)) (q (w 0x1c34483e713b2 0x20ec31c827b004a 0x20b423185650036 0x33da003cdcb0166) (w 0x184433f86350c4e 0x20b42318565000e 0x18d2003cdad1492 0x20ba012c6110cfe))))) (q (q (q (q (w 0x5e46e54007800e 0x1a92003c0070036 0x2f541b0401b84f6 0x30f201bc3df05da) (w 0xa6c2cd876b1682 0x18e54a8a5680bb 0x95c6ca800517d9 0x15642348001119e)) (q (w 0x2482034cc2d05de 0x2bfc213406b8c4e 0x1b6322849f0c36 0x1be3138d2b0c69) (w 0x31fa03aca050845 0xcb203ec44d1856 0xffc1f8407f9a72 0xd9c4a240898c4e))) (q (q (w 0x23e5228d20811b 0x24e172814b0e5d 0x1cc2046c49f0119 0xc5c5a140958bd2) (w 0x117c177842a812f 0x2862638c468137 0xcea051c3e30321 0x1a141f640a59252)) (q (w 0x30e0618828817b 0x31a062c24b1051 0x2fc41440c7846a 0x33e1238828817f) (w 0x20a206bc2491051 0x90c41440dd8c42 0x3de0aa882881eb 0x57207ec23504bd)))) (q (q (q (w 0x9144144101846a 0x4265488828820f 0x20a208ac8f71051 0x85c414411792e6) (w 0x47e11a8ccc8237 0x20a2092c2351aed 0xa2c414412b8736 0x4ee11a81c2826f)) (q (w 0x2b0a0a5c2350f91 0x27e4414414d846a 0x55e11a835e82ab 0x28aa0adc2351a29) (w 0x8d45f6415d846a 0x26e11a809a82bf 0x4420b85f11495 0x444d40118026))) (q (q (w 0x23141ce81108027 0x1bca088c6390cea 0x1af407182a1054a 0x25da001c0030d3a) (w 0x299c58740e38e16 0x58e2f6852882c3 0x5962cd8c7b0319 0xde20b1c1630829)) (q (w 0x124402941698d1a 0x19ba029c0b312ce 0xa8c0b04175815e 0x50e0a1813f147a) (w 0x1c0446c86971746 0x7f44fe41618df6 0x1d9c4cb417782de 0x17425a8bbf194e))))))) (q (q (q (q (q (q (w 0x35d41398ce90d3a 0x1a6c06480d1137a 0xed202ecb150166 0xb6c07141798c22) (w 0x2c3c4b780af009a 0x12c425a88f3131e 0x38e2cd83c9187a 0x1f542e08ce918c1)) (q (w 0x1c743be87b9057a 0x30f410284b501c6 0x166c09181771216 0x38e11283c90536) (w 0x11141ff861f00e9 0x60657d877c82f7 0x2b420c2c2eb1645 0x614044836b0986))) (q (q (w 0x2241b5418587fe 0x2260c284a10936 0x2c9a0c2c20712e1 0x61e4cd82510bde) (w 0x294a0c4c8d51129 0x96c40b41919536 0x32c41d4193819a 0x6660a28756832f)) (q (w 0x6764bf892908c9 0xbb42c085550a31 0x9c0e38100833f 0x18046de8a851676) (w 0x307c69640278bfe 0xa6c3a681a18bd6 0x1d343d18d2c8347 0x295c2cd81a98e1a)))) (q (q (q (w 0xa6c3a641ab8536 0x2e646a241b782d6 0x6f613d89c48377 0x32dc51f8017005d) (w 0x6a466b4017844a 0x15641ae41a982d6 0x233c22f82ef037f 0xdfc25541c3985a)) (q (w 0x7142ac809a838b 0x26e20081c307ba 0x54c5d583810b29 0xbbc30f8bb7125e) (w 0x26c0e184010c12 0x54e0fc859e8137 0x117c177861f0ab9 0x30b446784010c12))) (q (q (w 0x18644fb41c98386 0x26c2ac860906b2 0x70c467845f05de 0x1a204dcc2d0802) (w 0xffc0e4809b0186 0x26e2a18c2480d3 0x15b412d84bf1055 0x11cc23c80f10216)) (q (w 0xf4566836b0bae 0x2c5f7834d0746 0x187c22f80c1185a 0x1a4293837f05de) (w 0xf42ac8358807b 0x304616800b00be 0xbbc034861f08be 0x30b4005805f037e))))) (q (q (q (q (w 0x117c30f80c105de 0x2d4c1ae403d80d2 0x304616800a8217 0x6fe30f845f00d2) (w 0x220443e816b0445 0x12fc42a8841110a 0x9c31a80f100fe 0x424197808304ba)) (q (w 0x26c1f385b917de 0xdac24f847908e6 0x30408583d506fe 0x1a42938c2d0c3e) (w 0x117c02f8359063e 0x6fc177803d0aaa 0x15540cd826e807b 0x1a62ec8b2880bf))) (q (q (w 0x17fc034819b0ed1 0x2fbc00e807100be 0xfac1ea836b0802 0xbbc1ac835506fe) (w 0x2ee200ec555007a 0x17e62182ef1846 0x402034c0891065 0xd842aa804b006e)) (q (w 0x7141b0835d003e 0x17c56884730956 0x15541778089063a 0x9c5944037803a) (w 0xbbc19780070d12 0x19f42ed40278aaa 0xeac0138bb10afe 0x46ca832d069e)))) (q (q (q (w 0x1554177801d006e 0x67c3c384aa803b 0x2b740af860900c2 0x140ae815b17de) (w 0xf4177861f003a 0x258c063401d8aaa 0x108c21286090806 0xf4177861f003a)) (q (w 0xf540ef401d8aaa 0x554005402786d6 0x2f3201bc2ef003a 0x452013c02707be) (w 0xda02fc12b0c12 0x7402f82ef004e 0x35c28e40378aaa 0x2f342ff86350bb2))) (q (q (w 0x2fbc0aa805f0016 0x155400e80370802 0x9ba02fc61f05de 0x10045f7805f01ae) (w 0x762aa801d006e 0x7201bc07b1439 0x2fc005401d88ba 0xaea02fcc850236)) (q (w 0x18610285c30372 0x2e1a038c0b30a41 0x34b203dc627089a 0x31203fcb49039e) (w 0x189c012408393e6 0x260204dc44b0ab2 0x13ac21c40bf894a 0x19942fb85fd0c0a)))))) (q (q (q (q (q (w 0xb3437c86668183 0x28a425286870c22 0x1a062c6870896 0x2c044254007865e) (w 0x7c206bc0cd109a 0x35c09b82cf058e 0x204003882702fa 0x42d980c5063e)) (q (w 0xafc2c2858b0272 0xd9403984a51452 0x15a422587470d0e 0x1cc22085f480e7) (w 0xdc416680c080e7 0x1a1c18b84c70cf6 0x28a2040c0730896 0x2042fa84a50b26))) (q (q (w 0x1ce343844b00e6 0x32bc3cd408199ee 0x135427d40c188ae 0x128c343808d07ba) (w 0x872046c4570c36 0x1fda062c32f0b72 0x21d437180cd17ae 0x29c09c8201028a)) (q (w 0x2343c68b6709ba 0x1d1c34380c51072 0x20422b84a300e6 0x1e00388271be6) (w 0xf741e98357018d 0x32bc50180c10806 0x115c6f980071796 0x1d1c07280810946)))) (q (q (q (w 0xb3428a40078d0e 0x1a1c22c8a0f16ce 0x14b2039c0070946 0x1b84040c99b1752) (w 0x20843f9859b031e 0x207c0b584c70b3a 0x11346468a1f0002 0x1b42046c0070d0e)) (q (w 0x287c046881d05ba 0x113440f8c8d127a 0x205467588170002 0x1cc00386870562) (w 0x2364e5807384b6 0x131c4f383a30875 0x259a060c1a5089a 0x1a1c06040c58286))) (q (q (w 0x209a039c08d00e6 0x281409d408d84b2 0x368430186050c8a 0x235403b857f18a2) (w 0x1cc00388311b6e 0x1cc1b5407784b2 0x16142c984fa8183 0x23946af80c1094a)) (q (w 0x1de3438077089a 0x3066628d93102d 0x128c1fe84591581 0x1e6c09a40d78d0e) (w 0x1c34382cd08b2 0x35c1b3807700e6 0xb34262803681af 0xdac322866708b2))))) (q (q (q (q (w 0x1cc343883101ae 0x283a01bc61b0946 0xdc22280ff0f36 0xde03980070d0e) (w 0x18d416685c50acd 0x4308862704b2 0x1c22684a50d0e 0x1ec1b540d780ee)) (q (w 0x35e03980d70213 0x534002832b0ddd 0x162c27d837d1596 0xdac2b384a51526) (w 0x113447282590c6a 0x1a1c00086110c4e 0x35c03b8073000e 0x1c0c4862b000f))) (q (q (w 0x1e6f9825b006e 0x35425683a11041 0x158427784f3106e 0x19fc22c825d02f2) (w 0xde251832f0002 0x20c2039c12d08b5 0x20c201bccf7006e 0xde01b832f1422)) (q (w 0x23644798da91479 0x23cc3a44077854e 0x195206bc59b1336 0x324349410b8d62) (w 0x46e4c1883a822b 0x199209ac0d70dc1 0x154c33e851b0c06 0x41c17441378afe)))) (q (q (q (w 0xd941b484a8820f 0x25604a8a428273 0x8940bb829b00b9 0x3dc413405d8246) (w 0x4ee5dd8b2681ef 0x53641b8cff1069 0x166c69086fd1ad5 0x2d44cd802e82ab)) (q (w 0x33cc6f28cdb0f22 0x237c0858bdc805f 0x1084013410b92fe 0x98c5c64027893e) (w 0x308c0368b5882b7 0xe7a036c31f07fe 0xaf4161829503fe 0x2caa0afc8d719d2))) (q (q (w 0x202a0bbc5710926 0x1abc419417999c6 0x6261de831082fb 0x35d205fc683017d) (w 0x114c04b419b8ed6 0x1ae226806a812f 0x2720cfc5a70aa1 0x2d4049409d813e)) (q (w 0x1fe0e9807e8127 0x55a04fc27b01b5 0x2c400840db8112 0x2c62b088268023) (w 0x209a0abc55b104d 0x36b441341b98aca 0x4060bf8100837f 0x159a0e1c17f043d)))))))) (q (q (q (q (w 0x5fc07e41c582fe 0x147c0e3810081fb 0x1a544af8613150a 0x21dc01e887882ff) (w 0x267463e403d90fe 0x83a0e3c4ff0e52 0x26434e41c99692 0x14ec58440998156)) (q (w 0x314c43b41cb852e 0x20e410e888510f6 0x17c42f68670839b 0x74e0a28df5082a) (w 0x440f825b1101 0x1fbc3d2853e83ab 0x77613d8bdc83af 0x2b4c4ab84ad00dd))) (q (q (w 0x113434480b112fa 0x2abc52c810880df 0x282084c44d0d12 0xffc57840a1889a) (w 0x14414d892483bf 0x78e5b88bc083c3 0x5520f2c31f1781 0x2b44256843f0602)) (q (w 0x43a0f3c3ff0c4e 0x335a0f4c43b075a 0x12c080413b8276 0xbb42aa89a88097) (w 0x25ec5c58c8e83d7 0x1b840c741ed91e6 0x12b46e789e483e3 0x189c5e08ad10602)))) (q (q (q (w 0x78e1ff81e283eb 0xffc2a4803b1781 0x7c201dc6270002 0x4d40c741f19a5e) (w 0x2b405c41358412 0x4da056c0e1016a 0x8f44588271027a 0x184c11281dd0476)) (q (w 0x2e61e18b04816b 0x343209bc27712f1 0x63e0ff8b950e0a 0x7ee14e85a712a1) (w 0x1f2a0fec16b0355 0x70c2f04201898e 0x21e20e1c5b715ea 0x5c46a04205800e))) (q (q (w 0xae0158100841b 0x40644f89c31045 0x83e1f185890bc1 0xd8a109c4c51b21) (w 0x33a41b142178ee6 0x6ce0d98d348433 0x1f9a0d8c1b1161d 0x182c041421f85c6)) (q (w 0x37428e851b05aa 0x88606987ae8107 0x41629880c90209 0x4160828a711ac1) (w 0x88e11683f90f8d 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,231),(1,25994229609639393611530244),(3,16980385985),(4,37782695453665091498975257),(7,463926290983329833),(8,102770058244427991996243973),(9,14227914836),(10,327704),(11,886472673890805450350734516265),(13,563000535318700064),(14,132506520821961),(16,102),(17,109961766567961),(18,1139545961226051800),(19,42041724001885539687723326195690020999),(20,14610384289870383587374),(21,887303695665373225),(23,3800484189480675614761),(24,436884902009806879),(25,30528070408622418444886021),(27,1139536065151549513),(28,123710025162777),(29,7969961830873822388361),(30,7084238830028674629696),(31,1108007568621101203),(33,1139543212245393585),(34,15090697706924220350489),(37,4888635188179079686844482884902953),(40,33853723433387551353020441),(41,419268422206553699815102368730405400911897),(44,14564384864),(45,348491019297543399616420413118836977008841),(46,34155954870288355814711321),(47,8449577176790337634356),(48,111232981829720293580980269),(49,4058747622507420229670),(50,70125667467947571225436293),(52,118211795820640),(53,123709756727494),(54,76472749417889753648931015),(55,14094397963533780787240),(56,93694924242954495826575381),(57,9335137992516583022745),(58,604183958291987807583545737422),(59,227057338851375),(60,1072093856089241525922761539609),(61,15101288663),(62,9445746397715669622944),(63,1720571877149515823),(64,124829782202474913724162086),(65,6896603643066257636832965005320244),(68,123709488275657),(70,1581096),(71,37783101291041914310328400),(72,479164097896686301396210441315409404829714),(73,3726683702385613094917),(74,33249039131141550169653268),(75,968387732828315801),(76,122416283436329223074136068),(77,1139536614907371721),(78,609140252142318316026823090323),(79,4612194960923569856532),(80,1085491220020125903),(81,9335137992517187469517),(82,15385021453372368724041),(85,1824004580007124998),(86,309513120556767426531391897621),(88,16175145000),(90,762643910430043675602062843924),(91,47832245641220),(92,2515298598248603967193475201966124),(93,29319919473846178935898120),(94,1139543211641413805),(95,1139543211977056444),(96,116558433525781),(97,117108257234996),(98,93703114597318274259927065),(99,684629066775560245),(101,16979255381),(103,12684795956),(105,34156250045217882449068076),(107,1860048775423705126),(109,76472970819351034809483317),(110,16443547700),(113,34155954870281758744944665),(118,1661854653530554376),(121,122113314206227216940310560),(122,12013707316),(123,125905154768936),(124,3800484181232660586504),(125,1253440),(126,105563317248041),(127,9445872500154771898583),(128,623990696393653794982947364905),(130,49183971425038857781711778657186553860),(131,76473450452709699627556916),(132,1085491220154343584),(133,8458368984751771350350179674325045),(134,19647332230744382502076436),(136,945823972488073720587438506014),(138,26105552900),(139,117107988676660),(141,138552692973661),(143,105565801275445),(144,29319919469365121780146208),(146,8264825944947502260245),(149,8560320698774203703348),(151,277332119812184743360990658604),(154,34155954726160521744400392),(155,1387177408666705940),(156,123160135106767),(157,3800470670434718097449),(160,106390084249001693230407705),(161,11437220039022711447577),(165,563001636642365493),(166,8486529163348494688297),(167,419244493120719170118102331269154959671302),(169,13577312601638340780073),(170,4612194981816438407209),(171,15638241320),(172,30528513198035832360042501),(173,210014103380027),(174,83572884037685),(175,15090877839912856789024),(176,93393319923301200521642009),(177,886467830881747137868582928404),(178,34155954874767764374192136),(180,1108011417515663553),(182,31131979875570177766735876),(185,3726625148993387438100),(186,11363433067675876794373),(187,4612194981816639815757),(188,86871619674145),(189,69219305198682468769243342),(190,123155503390753),(191,8560320698773868322948),(192,1589832797781737513),(193,11363757328498919055401),(194,3800322035702082707464),(195,124833028320445410897633318),(196,807171061347527756911074664454),(199,14906365363179219132454),(200,1085491219684466740),(201,116561185243167),(202,27808430103891370167140360),(203,8322211925),(204,126034243351505880654192681),(205,122105308233730834007760946),(206,15384998935372755279892),(207,67077122334767),(208,554003234218844198),(209,60480052273190),(210,1294361),(211,4575080794195117850668),(212,495452588020768809),(213,508963387104206886),(216,53175366974504296117688761014464708612),(217,1657386790648520749),(219,549499634591473705),(220,15638011944),(221,500955129575731389638615141310786748121161),(222,4611978786491584528416),(223,426024),(224,4612190477665108926505),(225,2854839791215024343043939154267191047443578921),(226,8855486620552901754921),(227,31133566489239492302782500),(228,945823066383860684443074494480),(229,1012660644207400803942472556552),(230,558507932217049152),(232,15681344921750932439087),(233,32644723786275775565864980),(234,6845628440),(235,1927602769834524742),(236,175926222913568),(237,1720443783642538031),(238,1387177409069359124),(239,9003024538847128756420),(240,4132534598801453031449),(241,74357424381469331946012806),(242,9076770979996407242887),(243,65289927318477118232125481),(244,569519521424225362099119063199),(245,8892362086603686486152),(246,15237983500608685793342),(248,34155954856757214356750344),(250,65289927318470520491253822),(251,4169428083100581437471),(253,1720443784045010991),(254,508963387104206889),(256,77380144799410672119767247),(258,1139534415010627648),(262,841830359948497422049389895700),(263,77380144857960215316136109),(264,33852284393686771224117264),(265,633893310419688775145080750239),(266,132503634845841),(267,34155475169369098644045873),(268,27203708975713965023076398),(269,28412155116929533650141204),(270,12952928328),(271,13134590742771008184397),(272,500916249433723415501315242020418378645548),(273,1860053722890674195),(277,3505273228957260824620),(294,74356907868128919269482655),(322,139101174472878),(341,633898146455071686178689769631),(346,77380587552798587014054061),(354,10920657160113913798677),(361,37783433282871452972195881),(371,11363649242107861958661),(372,9335137994715539505340),(409,63169768658624990138630152),(421,8486457093106046279701),(432,1085493418036633764),(433,224306412503116),(463,224854020571180),(470,126457260597391),(492,1085491219549905049),(494,123709689569481),(509,1540287703517159497),(534,77380587570808037050065044),(536,4501501001627026997318),(541,122060287959238),(547,626467786025530756280627101897),(557,9335137992516583030937),(588,119302783664152),(599,9445746396616224137249),(607,1157563653303771201),(610,77379554476576516424859807),(614,120410952949913),(644,29319919527918514005606420),(654,1062977070777794724),(657,508963389050462249),(661,255046176163273530137538510873),(664,10920801280799883444249),(694,1153056759906762953),(697,37783101318059662709833774),(701,108202661339683947062591529),(718,132506520920279),(725,13503521126143398363185),(743,1481734860644581396),(746,1711436586065436741),(751,1535784102480298022),(763,1153060608667254972),(780,9335097462319832735945),(791,13134568225872584286281),(804,4058720597063177322528),(820,11363577191111498047513),(822,1387155418501259289),(842,1253428),(843,3481897),(845,210469454010749894714980565017),(846,222652312633348),(847,4612122914324513988633),(849,1612349146651058246),(850,563000535318757408),(851,105559626096665),(852,216060075294796),(854,14362091615),(855,83569393803297),(857,13577312605487772540976),(859,14362312789),(860,762596453855854163665327636486),(861,196819494387719),(866,3449113),(868,3514649),(869,3547417),(870,3800484189479333339167),(874,3318049),(876,3252517),(882,8560262142083443769477),(883,4612194985664729186352),(885,3547433),(888,1711498158918287452),(889,222105241501740),(891,222657145061452),(895,4612100396326712680473),(899,2548009),(905,218259904036963),(906,26642931716),(909,1720437186572705854),(915,3547457),(918,1544791301735039014),(919,30528992813381748808515604),(922,3252551),(923,3318087),(929,2941257),(933,217709342736460),(935,3318109),(936,9445872508951536083157),(942,4612100396326377136148),(946,126454441230361),(949,463922443028152367),(954,138542827675701),(956,1535771458297954312),(957,1000348642757232654570198564870),(962,3514721),(971,3481957),(972,549492487027695647),(974,4058747622506614882345),(976,3449191),(977,3481959),(980,279807999890746490664421638197),(984,3481969),(991,34156213124709237045723168),(992,6896712542192339286123809593303060),(995,1860053722890649650),(1000,1139534415078768788),(1001,1391679912071176228),(1004,19647332235236435579535368),(1010,3726625148993387438105),(1022,900799093062967305),(1032,3800466176181677858857),(1055,6896712539471997906047565113270292),(1076,563003284097769503),(1077,116553870114840),(1120,3547447),(1122,210015110283326),(1124,114860497212371975625351241),(1126,210013029818430),(1128,3416421),(1132,3383607),(1133,2547993),(1134,37783433354950489835978772),(1135,3416445),(1136,309521886043794948979329105940),(1138,139103322202327),(1142,495452590638088233),(1145,3383679),(1146,1139545961829933257),(1149,37783433377478385121067088),(1151,792315780876143723259682529312),(1152,8744711522236567945300),(1153,141304223498304),(1154,141295566454848),(1156,119302649348120),(1161,869283245211238424),(1162,3137889),(1163,1724931989905735712),(1164,1139543212446908631),(1165,1153056760108163285),(1166,4501428928088258117663),(1169,15052980062794308763721),(1171,12987070831176427577376),(1172,3416405),(1173,29319919527918515348176916),(1174,1049422282772512792),(1177,29319919527907518889558048),(1180,15827743316089871400992),(1183,210015110414430),(1187,123709488251039),(1189,3136320334185749331972),(1190,29319845709414273399390228),(1191,9003024534998502449353),(1193,1013428127148531847),(1194,210014908956737),(1195,210015110283329),(1197,4058707070319363227680),(1198,2629943),(1199,1253416),(1202,1153060607592603709),(1203,1387155418031357977),(1205,34156213174254881468891184),(1207,3320765255823988736044),(1208,3800322039550977507336),(1210,3800466176181476532265),(1215,3416373),(1222,1108018014853988545),(1223,25636487227),(1226,3514709),(1228,7707625171273862982956177433247790),(1229,3383655),(1231,210013231210558),(1232,4169428084750654242847),(1241,633901471333153050184327495877),(1242,73752518749803148616515732),(1243,8412616064269830922265),(1244,40878142403238240929875604352962658329),(1247,1860047126156558406),(1251,4095641104608263618604),(1252,1391681012522254396),(1253,1753113),(1254,292766964684947476),(1257,7933005262641651941521),(1258,9445872513900143747260),(1259,208915598639164),(1261,86867928686625),(1263,40878142403238241520247975905333608473),(1264,4612100385331260833830),(1268,170428664791078),(1270,169878908977190),(1271,292766964483670048),(1278,292761466791313440),(1280,8412152194057900466201),(1286,1724930340168572998),(1290,2892105),(1292,3137847),(1293,549490835746865190),(1298,13208332683068834390057),(1308,9445872513900344090685),(1309,732948758531360015135107252228),(1311,13134545706772720951337),(1319,77380144799411771631329440),(1321,1099010815330803913),(1323,170428664815654),(1326,563003283091013663),(1327,8412670170693921841193),(1328,8412616123095850721344),(1329,1153056760108196056),(1331,170427859460137),(1333,120960709206164),(1336,26642423812),(1337,12987016787981905764384),(1339,633901471333153050184327495884),(1340,140753059373269),(1345,1080990368634101844),(1347,227055459901478),(1348,563012082741026869),(1349,3514697),(1357,2007092),(1360,623995533130310267332200112324),(1361,217707194990636),(1363,218254266122244),(1365,1585320401323024457),(1368,99136086609449551411879961),(1369,13134644785966536564809),(1370,3547445),(1378,29319845686869884097691656),(1382,139103053717710),(1383,1108007568621101269),(1384,14899929301),(1389,9445872510601272983675),(1391,1139531116745236676),(1392,1400681613432176678),(1394,1080969473349263401),(1397,108211847827261846859669536),(1399,1837530776884428881),(1401,1612349146651205673),(1404,10604445783),(1405,1860048775423967273),(1408,486445391383273513),(1411,114859759342613973703311405),(1413,405366852517306372),(1414,1396172513696170031),(1415,261234070107922436),(1417,4612122919274463871008),(1418,436899197338763296),(1421,1585320401255964704),(1423,8191210140627843031175),(1424,9445818456958974992544),(1427,1612345298024710185),(1428,1153056760712044745),(1429,4612194984565821636688),(1430,9335025395928628043977),(1432,122609976574111),(1438,693273625967052098187840192537),(1442,1711436584052031547),(1448,210027525054511),(1452,981902929958609095),(1453,1108007568553976009),(1454,76473782561672966145056988),(1456,3726683693039764185108),(1458,1711436584052072507),(1462,9445872513900143747292),(1463,9076811512392851906713),(1467,14094897806459651350560),(1470,1333088032240345093),(1471,1531274456545304595),(1472,1932097572630167583),(1476,14094897793815267631136),(1477,118761684983879),(1480,33853944789827131770781740),(1481,40878142403238244434833543401881018393),(1482,1819489987478298665),(1484,13208377720165357969481),(1485,19647332181198188725927944),(1486,217709812637772),(1487,250093207781356229803358027796),(1489,10920936402532599889945),(1492,122060287959111),(1497,1607818055877165076),(1503,222657614962764),(1504,1108004270019092678),(1506,1720437186371412047),(1508,1031445275377049801),(1510,8560262142083443753095),(1513,12544240884268099248148),(1516,12544240881519320178708),(1518,169328817643540),(1520,1914069978505052168),(1522,990910679573217413),(1524,109961431023680),(1528,120960709206212),(1529,9335065929974743187604),(1531,1108005919353659551),(1532,1108004270019068111),(1536,9002984002601856114836),(1537,237502900961340),(1540,12101424440460393521157),(1541,1878068121400131637),(1546,9335137996365948010660),(1548,279807697917532493240246542368),(1553,1139528917520589001),(1555,138003609223383),(1563,9445872495206566863053),(1564,77380144799408472895103136),(1565,13577312605486631624745),(1566,4058720597062372016160),(1573,69219231389185426411004063),(1577,139104395911369),(1581,2292184663154700393794776561139737),(1594,1787969185918369801),(1596,12986944723789791436832),(1599,122060220833990),(1602,1031442526463664276),(1603,67077121941551),(1609,2941237),(1610,7464233777429770628539699872514124),(1618,77380144799411771630887057),(1619,1837521980522930254),(1624,15975173135897138208809),(1625,1013431426824708302),(1627,11363649242107862130708),(1628,119311306506264),(1629,1387164214124421140),(1630,1157541660789178452),(1634,116551789518869),(1637,1612345296145489967),(1640,27203967239142594794635270),(1643,1396172513494868009),(1645,1337625720956297257),(1647,463926290513526825),(1650,11806767449630455439392),(1653,1139528367697231896),(1654,4612122914324849532953),(1655,240182432915927719463038009369),(1656,37782252628212986168188974),(1663,4612194981816908029993),(1664,4612149942519683522601),(1667,732933046185684404675587416102),(1671,1720442134777831503),(1675,1657386791655301168),(1682,1657386792661942317),(1683,549501283858890793),(1695,93693891081159634069897222),(1696,102762089251001896586608646),(1699,210014909087809),(1712,1783487578738401321),(1713,1783494178157273166),(1715,88520954478622),(1717,1612349146650951721),(1720,106113677393950),(1722,1819489987679658030),(1737,83568588398613),(1752,1008928926910283980),(1755,139103322218702),(1756,3800484189480138743849),(1771,4575080795294830805029),(1778,3800484189479333339156),(1781,524312),(1784,9445746397715736690721),(1785,1581108)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2687362 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x45407486d71475 0x3a4001411596fa 0x11c6684003805a 0x11e1128182805b) (w 0x32c2074c2771689 0x2c340d8418384f6 0x329a0d8c123044a 0xb419f415f82be)) (q (w 0x375c11e402d8672 0x89c08642298476 0x3bc19a8cca821b 0x1fac4b786cb0f42) (w 0x256c33c83b90fe2 0x86c13c89c7187a 0x85a113c123021a 0x1ea461e895b077a))) (q (q (w 0x2c3210dc10d0436 0x329c6ba804511b6 0x89c4e684b5177e 0x123c24480b30246) (w 0x42113c29b044a 0x1c7c538897f1252 0x85c4b780f30396 0x122465386f70e96)) (q (w 0x9e4059810d091e 0x4611281230d36 0x122400884b50435 0xa6c09180b3091e) (w 0xaf44ae80708023 0x2ea079c29b0062 0x2a8c5df83b918ea 0x9e40918d7512de)))) (q (q (q (w 0x1b1c18a8be08177 0x3344022873318ea 0x122465386a90e96 0x12d409041cb891e) (w 0x122411380bb0396 0x434112869b091e 0xa6c06880c90166 0xb940ac40bb8246)) (q (w 0xee42d28c3c8243 0x2e245754159896a 0x72e3c487a70fe2 0x202a079c0f31399) (w 0x314c416842f0176 0x202a05dc95f105e 0x2ec41c895f0022 0x2c448c4011905e))) (q (q (w 0xdac282809c8163 0x2fe46118bc9013b 0xffc0ae80c703c6 0x29ac5f2895f0177) (w 0x184400883ff0892 0x4624380010c4e 0x12b44aa810b0fd1 0xffc56884490c2a)) (q (w 0x4408d863904f6 0x28fa008c0111076 0x312a10bc1451766 0x21a4412821b899e) (w 0x29c41b8217106a 0x2b445f88a6b05aa 0x1244417800104f6 0x20e210bc011090e))))) (q (q (q (q (w 0x84008822783fa 0x1c940e5815e845b 0x57e09186c90d96 0x180c60a802b0a31) (w 0x154c48c402b96da 0x29ac5f280ba8397 0x189c00083ff0892 0xad40d740bb8c22)) (q (w 0x2db408f86030c8e 0x2ec44c82e90aa6 0x78a117c67d18a6 0x1124535801d02ba) (w 0x4117889f116e 0x154c41a422f8c4e 0x29e2118c4551232 0x2fc42a9821b097e))) (q (q (w 0x8c444f88b715a2 0x2d8210dc2b1045e 0x2fc453582d5014e 0x121c10d882f09fe) (w 0x8b401082170022 0x154c2bf802a842f 0x3ba015c67d0c22 0x202c02b812302be)) (q (w 0x36e4118415f9b26 0x46c629882d02be 0x841168217081a 0x1f9445540118022) (w 0x85e228856c82bf 0x1a720f6c29b03d9 0x5c437d877b0192 0x6ac0f680930ed6)))) (q (q (q (w 0x125a049c4ff044a 0x1e443bd821f0e9e 0x7b40b8816f0df6 0x33920b8c4ff0356) (w 0x309c3e286670e4e 0x13cc08983b71876 0x2a2441d41ab89ee 0x77210dc001115a)) (q (w 0x1fa455a8c0b081e 0xbac04e422d8fe2 0x31c0f18bf91792 0x29ac5f2861502ba) (w 0x41ff8bf10892 0x31e417809d8c4e 0x6bc2db8215041d 0x2d7408f81c30c8e))) (q (q (w 0xdac2c283e3017e 0x19fc30880010142 0xac407e40bf91ca 0x24c236817082bb) (w 0x202c41c8837106a 0x9405881571b26 0x113431380011076 0x1ba049c15d1066)) (q (w 0x167441a84ff045a 0x5c631c8001106e 0x20dc0b88a891071 0x31c419815d0126) (w 0x24e0008011090e 0x12b4089891d1acd 0xf8c31c84f309f6 0x2fc1b5883b0eea)))))) (q (q (q (q (q (w 0x121c050868900f6 0x89c41984550562 0x24c4af8001106e 0x8041b540118022) (w 0x24e34180a301fe 0x207a050c487018d 0x28e00087e5005e 0x73405880a1106a)) (q (w 0x16e421780110c9a 0x27205fc9190aa6 0x124444240c7890e 0x57c40d40ff90fa) (w 0x87404681010922 0x28420680ff131a 0x16e43138011017e 0x11240158a5e8143))) (q (q (w 0x23424380bd08a2 0x2f605080111056 0x2f405fc11b1065 0x582050c0a10892) (w 0x121c05d40bd82d6 0x75c5458ab08177 0x6a4153822881ff 0x20dc2cd8225017a)) (q (w 0x4080c839105a 0x189c340856d0c9a 0x1934080411b8166 0x2cc08d800108a2) (w 0x28405d882b105e 0x44415808d0022 0x2c044b2800e8143 0x20da080c0131132)))) (q (q (q (w 0x40405988351bca 0x2343408001090e 0x4405d882b0142 0x4580881e8143) (w 0x28440540bb903a 0x40631382168143 0x28605080c7017d 0x2fe44f8cff1131)) (q (w 0x31e1dc89171a1d 0x46e26184c702f5 0x20aa0afc2df1811 0x4cc0d24161811a) (w 0x202c346844d09ee 0x202c01c80a1090e 0x13f44b540398142 0x7c28e851f0ad2))) (q (q (w 0xbcc372835d0602 0x1ee418089be803f 0x2a842e3806b09fa 0xbcc00f83b707ba) (w 0x7e22686130ab2 0xe600880391055 0x20aa035c4b703ed 0x4601c825b0022)) (q (w 0x2ad447982291199 0x17a43c4877d00ee 0xe6112892b09be 0xa2050c9c917b9) (w 0xf045ce402984ee 0x5ee538802882e3 0x2aac0e783c10431 0x267c15e81d909ce))))) (q (q (q (q (w 0x23cc392878914ae 0x1b0436486cb11b2 0x139a0d2c29b0246 0x1c945ce87850782) (w 0x48c15e893314e2 0xdbc4a541af8536 0x105420d84e70032 0x25fc494878912ce)) (q (w 0x73e05986c30d96 0x1dfc5588b8b09bd 0x74a0ebc3c90e7a 0x173c0af41d38ad6) (w 0xb7c04c415f85be 0x1dc4ca86f30836 0x78e05986fb0e06 0x4120fbc175161d))) (q (q (w 0x259c0ba8d3f0e0e 0x89406880c903c6 0x2cc3ae827f04ee 0x3b435941058c72) (w 0x1d20f1c59b02d6 0xffc5fc8bf7159a 0x6060c084de80eb 0x1c3a100cc93196d)) (q (w 0x83e1548cd71702 0x7ac1b080670095 0x82c0f1404b8aaa 0x2454555406780aa) (w 0x1c410641e39a1e 0x7ae14d8a5702b2 0x1dfc2d380a512dd 0x9e413981590bd2)))) (q (q (q (w 0x1e6458a84e10c92 0x47425b8031053e 0x1b9c0bb8bbe8063 0x2962cd820b079e) (w 0x6640b9870900e1 0x3a4464896e80e3 0x15ca074c92911be 0x1f4c65d417384ee)) (q (w 0x2f120ccc14511c2 0x82e20a883f11fe 0xfdc10581bb103d 0x23cc3d884150bda) (w 0x1c9c36589291336 0x1e243bf877d0f06 0xf244a684e705ae 0xf240598123173e))) (q (q (w 0x230449481ea8377 0x48c27387890efe 0x2c541b140318062 0x48c14d81a5008a) (w 0x2ad43348b0e83d7 0x34940748c948417 0x266c47987b100fe 0x12d425882dd05ae)) (q (w 0x1efc3bf877d0f06 0xf245398095129a 0x234353407f8b36 0x202c000883700fe) (w 0x30441c882d0022 0x6ea03fc449105e 0x1fc41940958dfe 0x59c076407f889a))))))) (q (q (q (q (q (q (w 0x6a2060c15303f2 0x30411280bd0452 0x441b80ed8b36 0x25432680570792) (w 0x112441780b30002 0x408288ba82a7 0xf2405980ed0377 0x12c40b940ed80ae)) (q (w 0x23c595875d03c6 0x6ec06080ed0c72 0x2cc02b809502a6 0x41e48449105e) (w 0x23e41c882d1016 0x56c0d983f70441 0x67447987b1082a 0x1b0c36086c71252))) (q (q (w 0x2cc0ca80ef05ae 0x1de420d40958b36 0x266c351841482a7 0xcc436186c11252) (w 0x1620adc19501de 0x1d0c0164059811e 0x17b41fb830b0d76 0xb620a8b7f1a82)) (q (w 0x2ad4460816b0189 0x4402c807e811f 0x84071882a80b3 0x298a03fc839011a) (w 0x1fc40540c582ae 0x12b407f884c80ff 0x2f0456880750602 0x46430886270002)))) (q (q (q (w 0xffc1e486271372 0x12c416b8b0a81c7 0xe40af8153096a 0x15c56281231136) (w 0x166c62d40398792 0x3fe0b5843b0602 0x3fc08cc4ad0301 0x193400083c90072)) (q (w 0x38c01cc82f0166 0x189c1ff8b9281c7 0x18d434080390792 0x431380e3038a) (w 0x3446a040398c22 0xe601c883881c7 0x12b45588a1509bd 0x189c5e08ad10602))) (q (q (w 0xc1462d40ff8792 0x4dc074816d01a6 0x8f409f83f907ee 0x25fc49484150be2) (w 0x6ec06080ed0166 0x54c56282d70246 0x20bc0eb80b302be 0x3fc1e4803900ae)) (q (w 0x321c0ba817a8073 0x18e411280bd17ba 0x202c01c88388183 0x20b402c801100fe) (w 0x33403a88488073 0x18443138157004a 0x34e14d81f480ff 0x1fe03f80db1065))))) (q (q (q (q (w 0x189c012815701b5 0x36c03f881a81b7 0x10541fc814e80ff 0x34437d87590836) (w 0x225c112812503da 0x3140128903115a 0x189c000850702ae 0x15a456d87c6818b)) (q (w 0x87c317894b04e2 0x1e5c068866d1732 0x1d643af8ab51336 0x13fc20d81210ec6) (w 0x21e443f8a610166 0x36e11286111206 0x3a644b812517a5 0x20d46628bd3105d))) (q (q (w 0x23406d81ed0eb2 0x202c03f80c50042 0x20e402c80390022 0x6c07380a080ff) (w 0x20ac062c27b0c72 0x39e41d808d01b7 0x207c0468a891025 0x39e41d800101ce)) (q (w 0x208404680c51105 0x1fc008883b01ce 0x46c568407f905a 0x3b641980e78946) (w 0x1f63468d7100f9 0x3fe2638cb30235 0x36c07f80cd00f9 0x20ec419807b0022)))) (q (q (q (w 0x3f203ec03901da 0x18d441980db8d1a 0x164313807d038a 0x1854000807f0072) (w 0x1e9c0b1407d9016 0x3b6047816b0ec6 0x22bc44b859b024a 0x3f208dc001115a)) (q (w 0x37c40ad413f800e 0x24a4016414f876e 0x30ec6db87bb071e 0xb602b814f0356) (w 0x59c0bc815b0129 0xb425684c903e2 0x18443268057105e 0x824010859b0cfe))) (q (q (w 0x44003882b198a 0x940e285071072 0x1f408d80010c4e 0x4402c803900fe) (w 0xe6082889a805b 0x7da02cc17514e1 0x6a41518225017a 0x2cc07640958b36)) (q (w 0x321c1698094820b 0x401c8639044a 0x11c09b81f68073 0x89407680bd0b4e) (w 0x22e444e80478166 0x44016883b0072 0x202c03e800100fe 0xe64af802d905a)))))) (q (q (q (q (q (w 0x1fec094811903d1 0x6a403388410522 0x166c1e4845500d6 0x19e12d80011102) (w 0x19c03ec1fd0041 0x4b40f440679066 0xaa4420807f8992 0x115444081a90522)) (q (w 0x96c00088810b36 0x9ec0c18c02812b 0x1f404a40bd8536 0xe4033802d0072) (w 0x20ea033c011005a 0x19c41c407d817a 0x40fe888e80cf 0x19c448825b10ee))) (q (q (w 0x1a3a016c02d0072 0xe60dc8a79011a 0x111c5ac83a518fd 0xbbc5e48adf159a) (w 0x19e22883ff165a 0x1b40668b311095 0x2cb4033843f103a 0x114431383ff01a6)) (q (w 0x19e01681b9105e 0x19e033805d1015 0x189c1268acd0139 0x82036c3ff08a2) (w 0x19e419816100ce 0x207c45d80091165 0x208c02e889e8013 0x86c00080091512)))) (q (q (q (w 0x19c01c868f0ada 0x58415884510c4e 0xd2c40f4009805a 0x20ec14d8a89013e) (w 0x5840048089004a 0x6e422886270002 0x2bca004c839005a 0x1a0407e40258402)) (q (w 0x209201cc6110c6a 0x4036883700d6 0x3b444c405d9072 0x8942cd802500cf) (w 0x632036c8390042 0x23b42b7816b0006 0x2a0c0a28b0119b6 0x2cc05788991136))) (q (q (w 0x156402e806d0152 0x189c000842f0072 0x92001c83908a2 0x12b45ad4025844a) (w 0xc41d405d95f6 0x3c2b781a68007 0x24b415182a70176 0x1a0401c81a90ada)) (q (w 0x207c40988230b36 0x189c00080110006 0xb4197883908a2 0xb1401240038012) (w 0x5ac2cd814519b6 0x4fc40d88ad1156 0xc41d89050ada 0x20e422886270002))))) (q (q (q (q (w 0x2b82001c009005a 0x1bcc2b88143177e 0x1bec1518651047a 0x6a41698c870fae) (w 0x8942cd863900ba 0x189c000883702d6 0x1760e988b28073 0x1d62036c0010ab2)) (q (w 0x23604c8aa70446 0x1f1c3f183f71331 0x2340ba86fb156a 0x168c01486f30e26) (w 0x89431c82d30b42 0xf144a5408d84ee 0x25647d88dd077a 0x14741768bf706d5))) (q (q (w 0x182412680950ad2 0x259c0ba8053027a 0x184c11284510c4e 0x106c2ea8bbe80a7) (w 0x26543f1893f0de6 0x1c0c55a88f300ee 0x23402986390df6 0x18e416987650a0e)) (q (w 0x34434f8277044a 0x226c02e806d0002 0x89402c40538002 0x18e464380a10052) (w 0x343c068831080b3 0x1bec4cd88f31ad6 0x166c014873500b2 0x10bc31c80a1190e)))) (q (q (q (w 0xcbc41c803900a6 0x4642814c8073 0x4401c80a7198a 0xc004802d1072) (w 0x2efc57781768073 0xd40c440538962 0x2bec0aa877d09c6 0x1cdc052812700a6)) (q (w 0xa8c379839f0daa 0x18e40d482d3190e 0xe440f806b0b36 0x20e40008011085e) (w 0x24112802d065e 0x15ac0cc40358006 0x1a34059856d1166 0x445688811136))) (q (q (w 0x21e40b480be8073 0x36c2b64053912e 0x41202cc4510c4e 0x1a401c80530b36) (w 0x193441c84510c4e 0x33fc02c881c8073 0xd401c881f1036 0x2400080110006)) (q (w 0x192001c02d1072 0xbcc00f8ae507d2 0x2200fc55908a2 0x2b92001c00302ba) (w 0x1040c5835d07c2 0x4f43d381650dd6 0x162c27e851d0a52 0x26176859b0c32)))))))) (q (q (q (q (q (q (q (w 0x7c5b7860902fd 0xdac17680090d1e 0xaa44208097099a 0x15b42ac816b0352) (w 0x96c2cd84510c4e 0x2607281d51072 0xaa405389d31081 0x1e740d4802515ca)) (q (w 0x2443f88390b36 0x96c4af80e503aa 0x257c11380208013 0xe01680030012) (w 0x142004c1931089 0xc41a880b0b72 0xc2a9802102c2 0x22cc3f2889a803f))) (q (q (w 0x38a012c00103aa 0x23c03387630b4a 0xb640e88990166 0xb40f0802f102d) (w 0x36c4087402d804a 0xb3401581ef06fe 0x17942ee8289050a 0x227c155804305d2)) (q (w 0x16e400080091202 0x26345850714f2 0x1694015c7631a81 0xd606880ed011e) (w 0x16e410e84d70012 0x16e410e80c10042 0x1a2c53c8cc50042 0x16e410e802d1016)))) (q (q (q (w 0x4400f868b14f2 0x22aa004c00302c2 0x13ac568401f80a2 0xb63458b21013a) (w 0xb4456801f1035 0x2262016c5b90002 0x784003883b008e 0x16e410e8025003e)) (q (w 0xb44db882e803f 0xd2012c80b0aa6 0x16744568897024a 0x7c2dc821d0002) (w 0x207200fc68b14f2 0x206c40b859d0146 0x240128a79003e 0x16e4008821d0d16))) (q (q (w 0x2641581610006 0x66a00fc0c51175 0x2b440d7869d095a 0x69407780c9009a) (w 0x96112812301a2 0x20ea016c0c51125 0xd622480b1018a 0x3cc45d827105d1)) (q (w 0xe6000889b0036 0xa6c0d7804d0fb1 0x2bc0d740418246 0x11449140418082) (w 0x6940188b1502b2 0x9ec091889f0536 0xe4020827105d2 0xe621780350246))))) (q (q (q (q (w 0x224c174827101e5 0x48c01c888719da 0x351a01cc035085e 0x10546a085e90b4a) (w 0x1c0c479899501a2 0x167445680b50df6 0x222c44b81250002 0x202c2ce80350072)) (q (w 0x5bc031403982ba 0x6bc34e8d750b4e 0x34401280330152 0x7c09188b7044a) (w 0xb4091801b0002 0x142200fc4490162 0x2cc4a68a7102e2 0x22cc44d82dd0066))) (q (q (w 0x9614d82250246 0x20bc01883c103d5 0x48c217802502b2 0x6c2012c0010536) (w 0x1c9c4608ab505ce 0x12d40e787c10ec6 0xa6c086850901a2 0x223444380b3044a)) (q (w 0x48c0008025111e 0x82a00fc039003e 0x23044cd81d10292 0x1d643af81210e5e) (w 0xb7409282250ec6 0x22b444b80e909fe 0x2c422688ab1116 0x7c01a80390002)))) (q (q (q (w 0x1bfc0378896804b 0x9ec4eb87d711e6 0xd4012883b005b 0xc0ae880b003e) (w 0x26d2004c0090022 0x874415401f97f2 0x2400185b9065e 0xc6629883a804b)) (q (w 0xb200dc1230036 0x314c00d883b006a 0xb610e80fc8037 0x4401280fd0035) (w 0x16e4004832f043a 0x21fa004c80b0006 0x1a5c3d18553002e 0x1c3448c897f11a2))) (q (q (w 0x297412888850e12 0x2204112816b0552 0x22c0e1401b8002 0x108c2fb8389023e) (w 0x2b342c28c3701e2 0x300412d80010cfa 0x52c41d40258c2a 0x12b41d6836b004a)) (q (w 0x2b445e0803b17f2 0x1154313800107fe 0x96266895f01f6 0x223c45980711135) (w 0x4ec2f38a1a8067 0x1e8c00b8834806b 0x1c344bf88d10d2e 0xcc00bccd70e12)))))) (q (q (q (q (q (w 0x154c000842f0536 0x94081895f01f6 0xce0e088ba804b 0x24640198d011075) (w 0x11542dc8001004a 0x20d2012c0fb12be 0x9e413987a30af6 0x5ac66b89ef0e1a)) (q (w 0x20dc01cc2250536 0x448c855313b6 0x474107403b88aa 0xec0198d0110a2) (w 0x257c07d85b90002 0x3c400f4025804a 0x189c03d86891642 0x20cc30a83ff08aa))) (q (q (w 0x1674017887e803f 0x21dc440887d10f2 0x5a017c25b0002 0x115448c85530536) (w 0xbc00bc07d0042 0x7e4af8025003e 0x21c3d28bbf1271 0x6342bd86f3010a)) (q (w 0x337c66d82770422 0x12c43f8145001e 0x25c266836b06da 0x5ac64382d31082) (w 0x257c22a82250036 0x96c31c80011102 0xcbc21785b9039a 0x314c03e401b803e)))) (q (q (q (w 0x257c00b801a804b 0x2dbc3668840802f 0x257c43c85fb10fe 0x21f40448a530b3a) (w 0x96c31380011102 0x257c00f8017004a 0xe00880030012 0x894183816b0069)) (q (w 0x76c50c8a668013 0x5e38a8d628023 0x1cb420983fb19a1 0x6e18383f50bbe) (w 0x7e411825b1109 0x9640b825b10f1 0x441b81fd0029 0x354405825b1056))) (q (q (w 0xbe41c80031062 0xd6441825b1041 0x20c201dcbe91029 0x96c42040418006) (w 0x2032021c0df15f2 0x772023c84104b6 0x12e112816b13da 0x2212026c4b5018d)) (q (w 0x102028c67d0d16 0x180c60a404181aa 0x42c384405396da 0x84c527836a80b3) (w 0x17622c8c39098a 0x154c44586891235 0x1a24594401d803a 0x7600e888d1156))))) (q (q (q (q (w 0x12ec2d2830d0861 0x19611286b880c7 0x202a00ac0410029 0x1a607d80678082) (w 0x8400188111061 0x1ab2035c069002a 0x16e4016406d8006 0x28e4007402d805e)) (q (w 0x157c31a8b010bfa 0x754028801f007a 0xbc2dc821d0076 0x20d200fc0411212) (w 0x25fc032827113aa 0x286c06c87090c6e 0x25d414d89e9061e 0xc0208831044a))) (q (q (w 0xbc33e801502d6 0x3c15b80388077 0x8401d850719be 0x1b40168615003e) (w 0x7e41d806b002a 0x440f8d011025 0x12438a40398082 0x63413b80290422)) (q (w 0x3c0a28b01036a 0x5ac66f8cdb0022 0x10441881d5007a 0x16e410e80390006) (w 0x40194011805e 0xce01780298b72 0x7c32680111a02 0x46417801500d6)))) (q (q (q (w 0x7e01b86890ea1 0xc419802f1076 0x4b409988128073 0x104418804300ba) (w 0xee01786890006 0x2424384af0379 0x9ec112829b13c2 0x20c401d803302d6)) (q (w 0x116401786890006 0x20cc00a80390c9a 0x37c42640098022 0x2c0400188310002) (w 0x10b43008569003a 0x1cc22d80f117e6 0x1a2441d802d0946 0x544198459005e))) (q (q (w 0x20c406f80468073 0x16201dc0030082 0x7431c89e90c02 0x89422c8615005e) (w 0xcc0b5827b1066 0x9ec00780150c9a 0xb41ec803b0066 0xbc00a80390c9a)) (q (w 0x20bc00480111066 0x2406580288013 0x19c4af80031062 0x2f2007c069005e) (w 0x19c4af804b015a 0x18e403483f500c6 0x1044188009032e 0x172001c00f0006))))))) (q (q (q (q (q (q (w 0x2634580471226 0x3e1aa8bcd0659 0x24a008c205113d 0x1a5200ac4450946) (w 0xa6405801d8006 0x17a016c003037d 0xc313844903ca 0xa6c2cd8c18805f)) (q (w 0xce000881f0d5e 0x208401980e71035 0x204c01788150396 0x20ec217801d1972) (w 0x1d44214033805a 0x224444782091342 0x189c00080dd10ee 0xc22481cb005e))) (q (q (w 0xe44ef88388073 0x72c1ff86270d4e 0x8244b840398892 0x5f445688af00ae) (w 0xe4073888b10fa 0x4224802f0396 0xb441d801d0066 0xa2019c0031be6)) (q (w 0xcc418803981aa 0xee2cd81b68067 0x33c201ec8d9030d 0x7ec4cf82bd124e) (w 0x1b2c47987250f12 0x18e402686c10d92 0x18e401d88368083 0x63c4938bbe8087)))) (q (q (q (w 0x1ba446c8a870f0a 0x10407781150dc2 0x48c02b816b12e2 0x2b42020c0030536) (w 0x2c9a023c8c5095a 0x9442f78bc10602 0x1fc43f588c10f42 0x207c14d816b008e)) (q (w 0xc31380010d2a 0x263434a8812808f 0x752024c0030c4e 0xcc024803503ce) (w 0x11c0194035805a 0x12644188035005a 0x10441b4035881a 0x4283882d1066))) (q (q (w 0xbe019802d005e 0xbc03d80ff15a1 0x20aa017c0351062 0xbc019c0031be6) (w 0x6419e402f8072 0x1cec370804f031a 0xd6017882e8033 0x166c01d816b0341)) (q (w 0x5ac5bb85aa8073 0x2e540c78267131e 0x48c14d81d9057a 0x48c0ec82090f6a) (w 0x139c2588b908083 0x2cf2023cb7709c2 0x1bc404140499636 0x12e001892911be))))) (q (q (q (q (w 0x2d440e483c7025d 0x1fa40ec81411a8e 0x12c38f87090efe 0x9f45898b15096a) (w 0x1a9414d827104ea 0xc31c80f70246 0x1fc402386508097 0x9f403c87890fc6)) (q (w 0x11e09186390d4a 0x236447987250081 0x1245df86c10d92 0x48c2708aab18f2) (w 0x126001886a8083 0xbc65e81011395 0x65c0188830809b 0x110a018c029009a))) (q (q (w 0x225417d80050656 0x182409c83851b62 0x14c28e80d50bfe 0x32f444f8107182a) (w 0x426b85071202 0x16001802f0aa6 0x1bdc02288db031d 0x116091848f194e)) (q (w 0x6543c486eb0229 0x34466880450082 0x5ac0ac8cef0192 0x48c58a80571176) (w 0x102022c0030536 0x121c15e87250f0a 0x19f4083805304e2 0x141c14d804505d2)))) (q (q (q (w 0x48c01785530002 0xb40028003105a 0xc40018df31056 0x124402540058052) (w 0x11a018c0350aa6 0x141c01a80310922 0xc6f940319056 0xd40188004806b)) (q (w 0x35a002c8390052 0x27f2018c29b02d6 0x5ac104803b0bd6 0x48c01780130083) (w 0x242022c003037e 0x1b143c280c90e36 0x1c74390872511e6 0x48c14d81d9162a))) (q (q (w 0xc0df80450412 0x1601980050052 0x2a6a022c003019d 0xc07a40478006) (w 0x13600181508097 0x2da027c0031401 0xc09540518006 0x166001811680a7)) (q (w 0x64202ec0030185 0x1441940038006 0x1c2446f8b64800b 0xf202fc18f172a) (w 0x6400b403d82d6 0x18c14d803d0036 0xc1c1fa816b0c72 0x2c1a00bc0d901c2)))))) (q (q (q (q (q (w 0x1674002401991be 0x1e4055802a8037 0x2e6c0ff805f01a2 0x1e2015c0570536) (w 0x1fc43f487270032 0x18e414d80cd0222 0x272a00cc48d092a 0x20ea00dc0290036)) (q (w 0x6c41c403d800e 0x18468b80b88037 0x1ee461d85c30c7e 0x166c291803b0e3a) (w 0xc6104829b0062 0x207a01ec03d1055 0x26c416405f803a 0x1400d85070062))) (q (q (w 0x204a018c83b005a 0x1c02f8031003a 0x4d2018c0051076 0xa6c0b5804101d6) (w 0xc4016801b106e 0xc60008005007a 0x4016801b0086 0x10601a8878807b)) (q (w 0x251a021c0351101 0xfc00580530c12 0x21042ac84c912a6 0x189c226803510ee) (w 0x1401e8deb019a 0x2c006804c80a7 0x35840988b1f0db2 0x2e8c2988d070406)))) (q (q (q (w 0x1fc40980810dc2 0xd442084c9007e 0xa8c1548627089a 0x5ac2cd8d270522) (w 0x142dc85070086 0xcbc01e80310c72 0x4016801b00a6 0x360d180108017)) (q (w 0x3431c803b0081 0xbc009816b0b36 0x18e401d8020801b 0x14016800d0d6e) (w 0x16019800b0036 0x13c405400b906a 0x20cc0168005003a 0x1140138666801b))) (q (q (w 0x19f42af88f50bfa 0x11c02e80591042 0x3540064011800a 0x2ea407c400d8052) (w 0x15c09887ff040e 0x4c443844d0212 0x2ea4295401b8992 0x20b416e883702d6)) (q (w 0x5400d8001089a 0x33400188250992 0x20ec014800b005a 0x20ec003882b001a) (w 0xa2003c831001a 0x33442240158046 0x6dc2d2802a8037 0x2104426801902d6))))) (q (q (q (q (w 0x135c00a801b019a 0xd400086390052 0x25c44264015801a 0x20b402b80cd1082) (w 0x6b42db85e103e6 0xe1c025860f0c96 0x13ac1b589b503be 0x2c8456784c709da)) (q (w 0x1934014801507fe 0x11c01a8627000e 0x1ec2268689005a 0x4282800d0006) (w 0x5e44154007800a 0xd401480e5000e 0x20dc0c287f4800f 0x44c098882b0ffa))) (q (q (w 0xb400384c90212 0x3400080350006 0xe41c88310052 0x1e0cb8a0d1189) (w 0x4622c80110fa1 0x29dc31c8599036d 0x18044a780111076 0x742af8b29103e)) (q (w 0x1a24023800107ce 0x46002802d001a 0x27a44ab81fb0455 0x1fb431c8ab3160e) (w 0x1c9c46088d111be 0x1e9c3cf87a31076 0x28940b5829b003e 0x20b400e881f09fe)))) (q (q (q (w 0xc217800b0022 0x46016800d0002 0x6dc00785991365 0x65c02d863906ca) (w 0x74024881f19d6 0x10bc23183e70abe 0x3434480010006 0xda007c005005a)) (q (w 0x8ac4ab4005800a 0x1fb458389e91566 0x1c9c46088d111be 0x67c3d3879f0f46) (w 0x4c27f8a2502d6 0xa6c00586390006 0x1c18388368027 0x121c19940078002))) (q (q (w 0x201427b84f900aa 0x21342338ca5025a 0x1c2568017103e 0x4c1fa82dd01be) (w 0x1a2400080030536 0xb4006800f105a 0x20b4002883b0016 0x10bc0068011001e)) (q (w 0x87440940058006 0x204a003c32f003a 0x135c00e80df0012 0x2f62004c00d0006) (w 0x1e7c0a3892900a2 0x1c4168a25038e 0x7540b58009004a 0xb4001800b000a))))))))) (w 0x1406a8002800b 0xb441b80391072 0x330002 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h11 h14 h27 h28 h44 h52 h58 h59 h63 h64 h78 h92 h188
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u75 := (R u11 Z512 11)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3941 u14 14) u78 78)
  have u81 := (R (R Z3942 u14 14) u78 78)
  have u33 := (R (R Z3947 u14 14) u78 78)
  have u97 := (R (R Z3948 u14 14) u78 78)
  have u53 := (R (R Z3955 u14 14) u78 78)
  have u117 := (R (R Z3956 u14 14) u78 78)
  have u124 := (R (R (R Z3958 u14 14) u60 60) u78 78)
  have good : Claims4 f s2687362 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3908,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1194,(R u121 Z2096 121),(R u121 Z2937 121)⟩,⟨⟨(R Z348 u69 69),Z4072,(R Z348 u69 69),(R Z348 u69 69)⟩,(R Z1524 u14 14),(R u101 Z2320 101),(R u124 Z3303 124)⟩,⟨(R (R Z669 u69 69) u78 78),Z1765,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3568⟩,⟨Z990,(R u101 Z1934 101),Z2791,Z3760⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3936,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1230,Z2161,(R u121 Z2981 121)⟩,⟨⟨(R u65 Z449 65),Z4124,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u27 Z1565 27),Z2366,Z3327⟩,⟨Z795,Z1801,Z2592,Z3616⟩,⟨(R u21 Z1044 21),Z1983,(R u63 Z2814 63),Z3787⟩⟩,⟨⟨⟨Z141,Z3966,Z141,Z141⟩,(R u92 Z1316 92),(R Z2221 u75 75),(R u63 (R u57 Z3118 57) 63)⟩,⟨Z500,(R (R Z1631 u28 28) u64 64),Z2404,Z3432⟩,⟨Z896,(R (R Z1844 u44 44) u52 52),(R u124 Z2675 124),Z3656⟩,⟨(R u85 Z1106 85),Z2022,(R (R Z2880 u52 52) u64 64),Z3830⟩⟩,⟨⟨⟨Z177,Z4027,Z177,Z177⟩,Z1447,(R u124 Z2265 124),Z3198⟩,⟨(R u27 (R u11 Z532 11) 27),Z1728,(R (R Z2458 u44 44) u64 64),Z3508⟩,⟨(R Z932 u81 81),(R u37 Z1879 37),(R u124 Z2691 124),Z3713⟩,⟨(R u85 Z1156 85),Z2050,Z2909,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3916,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1200,(R u121 Z2109 121),(R u121 Z2942 121)⟩,⟨⟨Z400,Z4104,Z400,Z400⟩,Z1541,Z2330,(R u124 Z3307 124)⟩,⟨(R Z771 u75 75),Z1774,Z2551,Z3574⟩,⟨(R Z1010 u28 28),(R u101 Z1938 101),Z2795,Z3764⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3944 u14 14) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u57 Z1245 57),Z2167,(R u121 Z3039 121)⟩,⟨⟨Z462,Z4131,Z462,Z462⟩,(R u63 (R u27 Z1572 27) 63),(R Z2377 u78 78),Z3334⟩,⟨Z808,(R Z1813 u97 97),(R (R Z2616 u52 52) u59 59),Z3620⟩,⟨(R u85 Z1060 85),(R u101 Z1995 101),(R u63 Z2826 63),Z3810⟩⟩,⟨⟨⟨Z153,Z3972,Z153,Z153⟩,(R u92 Z1328 92),(R u124 Z2252 124),(R u121 Z3150 121)⟩,⟨(R u27 (R u11 Z515 11) 27),(R u92 Z1639 92),Z2415,Z3437⟩,⟨Z901,Z1848,Z2679,Z3663⟩,⟨(R u85 Z1111 85),Z2028,(R (R Z2885 u52 52) u64 64),Z3835⟩⟩,⟨⟨⟨Z183,Z4038,Z183,Z183⟩,Z1470,(R u124 Z2269 124),Z3208⟩,⟨(R u11 Z567 11),(R Z1735 u33 33),Z2464,Z3514⟩,⟨(R u27 Z944 27),(R u101 Z1895 101),Z2753,Z3719⟩,⟨(R u85 Z1167 85),Z2055,(R u57 Z2924 57),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3923,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1206,Z2135,(R u124 (R u121 Z2973 121) 124)⟩,⟨⟨Z404,Z4110,Z404,Z404⟩,Z1553,Z2341,Z3317⟩,⟨(R Z776 u75 75),(R Z1787 u33 33),(R (R Z2565 u52 52) u58 58),Z3579⟩,⟨(R (R Z1015 u28 28) u52 52),(R u37 Z1959 37),Z2799,Z3775⟩⟩,⟨⟨⟨(R u11 (R u1 Z99 1) 11),(R (R Z3951 u14 14) u78 78),(R u11 (R u1 Z99 1) 11),(R u11 (R u1 Z99 1) 11)⟩,(R u121 Z1280 121),(R (R Z2191 u44 44) u59 59),(R u124 (R u92 Z3096 92) 124)⟩,⟨⟨Z474,Z4139,Z474,Z474⟩,Z1606,(R u63 Z2385 63),Z3341⟩,⟨Z812,Z1819,Z2636,Z3641⟩,⟨(R u21 Z1077 21),(R u101 Z1999 101),Z2851,Z3820⟩⟩,⟨⟨⟨Z158,Z3979,Z158,Z158⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),(R u124 Z2257 124),(R (R Z3179 u58 58) u64 64)⟩,⟨(R u27 (R u11 Z520 11) 27),(R u92 Z1651 92),(R Z2429 u127 127),Z3460⟩,⟨(R Z908 u17 17),Z1853,Z2683,Z3670⟩,⟨(R u21 Z1131 21),Z2035,Z2893,Z3861⟩⟩,⟨⟨⟨Z188,Z4042,Z188,Z188⟩,Z1500,(R u37 Z2291 37),(R u63 Z3231 63)⟩,⟨(R u92 Z603 92),Z1753,Z2475,Z3521⟩,⟨(R u27 Z956 27),(R u37 Z1907 37),Z2767,Z3742⟩,⟨Z1180,Z2060,(R u57 Z2928 57),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3930,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1224,(R Z2142 u58 58),(R u121 Z2977 121)⟩,⟨⟨(R u11 (R u1 Z421 1) 11),Z4116,(R u11 (R u1 Z421 1) 11),(R u11 (R u1 Z421 1) 11)⟩,(R u27 Z1559 27),(R Z2354 u14 14),Z3322⟩,⟨Z784,Z1797,Z2588,Z3603⟩,⟨(R u92 Z1026 92),(R u37 Z1970 37),Z2806,Z3782⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z3957 u14 14) u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1310 u28 28) u58 58),Z2217,(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨(R Z481 u14 14),Z4150,(R Z481 u14 14),(R Z481 u14 14)⟩,(R Z1627 u28 28),(R u63 Z2394 63),Z3412⟩,⟨Z823,(R (R Z1839 u44 44) u52 52),Z2644,Z3651⟩,⟨(R u21 Z1085 21),Z2016,Z2859,Z3826⟩⟩,⟨⟨⟨Z163,Z4023,Z163,Z163⟩,(R u124 (R u92 Z1438 92) 124),(R u124 Z2261 124),Z3186⟩,⟨(R u27 (R u11 Z528 11) 27),Z1724,Z2437,Z3491⟩,⟨Z927,Z1868,(R u124 Z2687 124),Z3707⟩,⟨(R u21 Z1143 21),Z2045,Z2899,Z3874⟩⟩,⟨⟨⟨Z331,Z4068,Z331,Z331⟩,Z1511,(R u101 Z2311 101),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨(R (R Z640 u5 5) u14 14),Z1758,Z2486,Z3545⟩,⟨Z981,(R u37 Z1911 37),(R Z2776 u53 53),Z3752⟩,⟨Z1189,(R u57 Z2074 57),(R u121 Z2932 121),Z3900⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3910,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z1195,(R u121 Z2100 121),(R u121 Z2939 121)⟩,⟨⟨Z358,Z4075,Z358,Z358⟩,(R Z1525 u14 14),(R u101 Z2322 101),Z3304⟩,⟨Z724,Z1770,(R u121 Z2516 121),Z3569⟩,⟨Z992,(R u101 Z1935 101),Z2792,Z3761⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3938,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1235,Z2164,(R u121 Z2982 121)⟩,⟨⟨(R u65 Z450 65),Z4125,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u63 (R u27 Z1566 27) 63),Z2367,Z3328⟩,⟨Z796,Z1808,Z2593,Z3617⟩,⟨(R u21 Z1046 21),(R u101 Z1985 101),(R u63 Z2815 63),Z3789⟩⟩,⟨⟨⟨Z149,Z3969,Z149,Z149⟩,(R u92 Z1317 92),(R Z2222 u75 75),(R u57 Z3124 57)⟩,⟨Z501,(R (R Z1632 u28 28) u64 64),Z2409,Z3433⟩,⟨Z897,Z1845,Z2676,Z3658⟩,⟨(R u85 Z1107 85),Z2023,(R (R Z2881 u52 52) u64 64),Z3831⟩⟩,⟨⟨⟨Z178,Z4030,Z178,Z178⟩,(R u21 Z1449 21),(R u124 Z2266 124),Z3205⟩,⟨(R u11 Z534 11),Z1729,(R Z2459 u64 64),Z3509⟩,⟨Z936,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2692,Z3715⟩,⟨(R u85 Z1158 85),Z2051,Z2910,Z3879⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R Z3918 u14 14) u78 78),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z1201,(R Z2112 u97 97),(R u121 Z2943 121)⟩,⟨⟨Z401,Z4105,Z401,Z401⟩,Z1544,Z2332,(R u124 Z3308 124)⟩,⟨(R Z772 u75 75),Z1775,Z2560,Z3575⟩,⟨(R (R Z1011 u28 28) u52 52),(R u101 Z1939 101),Z2796,Z3769⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z3946 u14 14) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u57 (R u27 Z1248 27) 57),Z2168,(R u124 (R u92 Z3085 92) 124)⟩,⟨⟨Z463,Z4133,Z463,Z463⟩,Z1582,(R Z2379 u78 78),Z3335⟩,⟨Z809,(R Z1814 u97 97),(R (R Z2618 u52 52) u59 59),Z3632⟩,⟨(R u85 Z1062 85),(R u101 Z1996 101),(R Z2829 u53 53),Z3813⟩⟩,⟨⟨⟨Z155,Z3973,Z155,Z155⟩,Z1339,Z2254,(R (R Z3155 u117 117) u127 127)⟩,⟨(R u11 Z516 11),(R u92 Z1643 92),Z2417,Z3439⟩,⟨Z903,Z1849,Z2680,Z3665⟩,⟨(R u85 Z1112 85),Z2029,Z2887,Z3840⟩⟩,⟨⟨⟨Z185,Z4039,Z185,Z185⟩,(R u85 Z1481 85),Z2271,Z3209⟩,⟨(R u11 Z570 11),Z1749,Z2465,Z3515⟩,⟨(R u27 Z945 27),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2764,Z3721⟩,⟨(R u85 Z1168 85),Z2056,(R u57 Z2925 57),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3925,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1217,(R (R Z2138 u44 44) u58 58),(R u124 (R u121 Z2974 121) 124)⟩,⟨⟨Z405,Z4112,Z405,Z405⟩,(R u27 Z1554 27),Z2343,Z3318⟩,⟨Z777,(R Z1788 u33 33),(R (R Z2567 u52 52) u58 58),Z3589⟩,⟨(R u92 Z1017 92),(R u37 Z1960 37),(R Z2802 u117 117),Z3776⟩⟩,⟨⟨⟨(R u11 (R u1 Z102 1) 11),(R (R Z3952 u14 14) u78 78),(R u11 (R u1 Z102 1) 11),(R u11 (R u1 Z102 1) 11)⟩,(R (R Z1282 u81 81) u91 91),Z2198,(R u124 (R u92 Z3097 92) 124)⟩,⟨⟨Z475,Z4141,Z475,Z475⟩,Z1608,(R u63 Z2388 63),Z3351⟩,⟨Z813,Z1822,Z2639,Z3644⟩,⟨(R u21 Z1078 21),(R u101 Z2000 101),(R (R Z2853 u117 117) u127 127),Z3823⟩⟩,⟨⟨⟨Z159,Z4017,Z159,Z159⟩,(R u124 (R u92 Z1433 92) 124),Z2258,(R (R Z3180 u58 58) u64 64)⟩,⟨(R u11 Z521 11),Z1656,(R Z2432 u127 127),Z3471⟩,⟨Z922,Z1855,(R u124 Z2684 124),Z3680⟩,⟨(R u21 Z1133 21),Z2042,Z2894,Z3866⟩⟩,⟨⟨⟨Z191,Z4043,Z191,Z191⟩,Z1501,(R u101 Z2304 101),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨(R u92 Z610 92),Z1754,Z2482,Z3524⟩,⟨(R Z959 u17 17),(R u37 Z1908 37),Z2768,Z3746⟩,⟨Z1182,Z2064,(R (R (R u57 Z2929 57) u58 58) u59 59),Z3895⟩⟩⟩,⟨⟨⟨⟨Z61,Z3931,Z61,Z61⟩,Z1226,(R (R Z2143 u44 44) u58 58),(R u121 Z2978 121)⟩,⟨⟨(R u65 Z437 65),Z4117,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u63 (R u27 Z1560 27) 63),Z2356,Z3323⟩,⟨Z785,Z1798,Z2589,Z3613⟩,⟨(R u92 Z1029 92),(R u37 Z1971 37),(R u63 Z2811 63),Z3783⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z3959 u14 14) u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1311 u28 28) u58 58),(R Z2218 u75 75),(R u57 Z3111 57)⟩,⟨⟨(R Z484 u14 14),Z4152,(R Z484 u14 14),(R Z484 u14 14)⟩,(R (R Z1628 u28 28) u64 64),(R u63 Z2399 63),Z3417⟩,⟨(R Z824 u78 78),(R Z1840 u44 44),Z2645,Z3652⟩,⟨(R u85 Z1103 85),Z2017,Z2862,Z3827⟩⟩,⟨⟨⟨Z164,Z4024,Z164,Z164⟩,(R u124 (R u92 Z1439 92) 124),Z2262,Z3187⟩,⟨(R u27 (R u11 Z529 11) 27),Z1725,Z2439,Z3495⟩,⟨Z929,Z1869,(R u124 Z2688 124),Z3708⟩,⟨(R u21 Z1144 21),Z2046,Z2906,Z3875⟩⟩,⟨⟨⟨Z343,Z4069,Z343,Z343⟩,Z1513,(R u101 Z2313 101),(R u63 (R Z3237 u59 59) 63)⟩,⟨(R (R Z643 u5 5) u14 14),(R Z1760 u97 97),Z2487,Z3563⟩,⟨(R (R Z983 u81 81) u91 91),(R u37 Z1913 37),(R Z2777 u53 53),Z3756⟩,⟨Z1190,(R u57 Z2076 57),(R u121 Z2933 121),Z3903⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3911,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1197,(R u121 Z2102 121),(R u121 Z2940 121)⟩,⟨⟨Z370,Z4077,Z370,Z370⟩,Z1530,Z2325,Z3305⟩,⟨Z748,Z1771,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3570⟩,⟨Z995,(R u101 Z1936 101),Z2793,Z3762⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3940 u14 14) u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u57 (R u27 Z1239 27) 57),Z2165,(R u124 (R u121 Z3027 121) 124)⟩,⟨⟨(R Z455 u75 75),Z4126,(R Z455 u75 75),(R Z455 u75 75)⟩,(R u27 Z1570 27),Z2369,Z3331⟩,⟨Z797,Z1810,Z2594,Z3618⟩,⟨(R u21 Z1050 21),(R u101 Z1986 101),(R u63 Z2823 63),Z3791⟩⟩,⟨⟨⟨Z150,Z3970,Z150,Z150⟩,(R u92 Z1325 92),Z2250,(R u121 Z3137 121)⟩,⟨Z505,(R u92 Z1637 92),Z2412,Z3434⟩,⟨Z898,Z1846,Z2677,Z3660⟩,⟨(R u85 Z1108 85),Z2025,(R Z2883 u64 64),Z3832⟩⟩,⟨⟨⟨Z180,Z4032,Z180,Z180⟩,(R u21 Z1452 21),Z2267,Z3206⟩,⟨Z565,Z1732,(R (R Z2460 u44 44) u64 64),Z3510⟩,⟨(R u27 Z941 27),(R u101 Z1889 101),(R u124 Z2693 124),Z3716⟩,⟨(R u85 Z1159 85),Z2052,Z2911,Z3880⟩⟩⟩,⟨⟨⟨⟨Z35,Z3919,Z35,Z35⟩,Z1202,Z2117,(R u121 Z2944 121)⟩,⟨⟨Z402,Z4106,Z402,Z402⟩,(R Z1547 u78 78),Z2335,(R u124 Z3309 124)⟩,⟨Z774,Z1782,(R (R Z2562 u52 52) u58 58),Z3577⟩,⟨(R (R Z1013 u28 28) u52 52),(R u101 Z1941 101),Z2797,Z3773⟩⟩,⟨⟨⟨(R u11 (R u1 Z90 1) 11),(R (R Z3949 u14 14) u78 78),(R u11 (R u1 Z90 1) 11),(R u11 (R u1 Z90 1) 11)⟩,(R u57 (R u27 Z1251 27) 57),Z2169,(R u124 (R u92 Z3088 92) 124)⟩,⟨⟨Z469,Z4134,Z469,Z469⟩,Z1587,Z2382,Z3337⟩,⟨Z810,(R Z1817 u97 97),(R (R Z2619 u52 52) u59 59),Z3635⟩,⟨(R u85 Z1066 85),(R u101 Z1997 101),Z2838,Z3816⟩⟩,⟨⟨⟨Z156,Z3974,Z156,Z156⟩,(R u27 (R u11 Z1355 11) 27),(R u124 Z2255 124),Z3158⟩,⟨(R u27 (R u11 Z518 11) 27),(R u92 Z1644 92),Z2421,Z3446⟩,⟨(R Z904 u17 17),Z1850,(R u124 Z2681 124),Z3666⟩,⟨Z1129,Z2030,Z2888,Z3841⟩⟩,⟨⟨⟨Z186,Z4040,Z186,Z186⟩,(R u85 Z1487 85),(R u37 Z2278 37),Z3210⟩,⟨Z576,Z1750,Z2470,Z3517⟩,⟨Z946,Z1905,Z2765,Z3722⟩,⟨(R u85 Z1170 85),Z2057,(R u57 Z2926 57),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3928,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1218,(R (R Z2140 u44 44) u58 58),(R u124 (R u121 Z2975 121) 124)⟩,⟨⟨Z406,Z4114,Z406,Z406⟩,(R u63 Z1557 63),Z2346,Z3319⟩,⟨Z782,(R Z1791 u33 33),Z2579,Z3598⟩,⟨(R u92 Z1020 92),(R u37 Z1961 37),(R Z2803 u117 117),Z3778⟩⟩,⟨⟨⟨(R u11 (R u1 Z103 1) 11),(R (R Z3953 u14 14) u78 78),(R u11 (R u1 Z103 1) 11),(R u11 (R u1 Z103 1) 11)⟩,Z1288,Z2201,(R u124 Z3099 124)⟩,⟨⟨Z479,Z4144,Z479,Z479⟩,Z1609,(R u63 Z2390 63),Z3357⟩,⟨Z821,Z1825,Z2641,Z3645⟩,⟨(R u21 Z1080 21),Z2009,(R (R Z2856 u117 117) u127 127),Z3824⟩⟩,⟨⟨⟨Z160,Z4019,Z160,Z160⟩,(R u124 (R u92 Z1435 92) 124),(R u124 Z2259 124),(R (R Z3181 u58 58) u64 64)⟩,⟨(R u27 (R u11 Z522 11) 27),Z1712,(R Z2434 u127 127),Z3473⟩,⟨Z924,Z1865,Z2685,Z3690⟩,⟨(R u21 Z1141 21),Z2043,Z2897,Z3868⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u78 78),Z4046,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,Z1504,(R u101 Z2307 101),(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨(R u92 Z611 92),Z1755,Z2483,Z3525⟩,⟨Z969,(R u37 Z1909 37),Z2770,Z3747⟩,⟨Z1187,(R u57 Z2067 57),(R u121 Z2930 121),(R (R Z3896 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3932,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1228,Z2148,(R u121 Z2979 121)⟩,⟨⟨(R u65 Z440 65),Z4120,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u63 Z1562 63),Z2358,Z3325⟩,⟨Z787,Z1799,Z2590,Z3614⟩,⟨(R u92 Z1032 92),(R u37 Z1972 37),Z2812,Z3784⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3963,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1312 u28 28) u58 58),(R Z2219 u75 75),(R u57 Z3112 57)⟩,⟨⟨Z489,Z4163,Z489,Z489⟩,(R (R Z1629 u28 28) u64 64),(R u63 Z2401 63),Z3427⟩,⟨Z883,(R (R Z1842 u44 44) u52 52),Z2646,Z3653⟩,⟨(R u85 Z1104 85),Z2019,Z2863,Z3828⟩⟩,⟨⟨⟨Z172,Z4025,Z172,Z172⟩,(R u124 (R u92 Z1440 92) 124),(R u124 Z2263 124),Z3192⟩,⟨(R u11 Z530 11),Z1726,Z2450,Z3500⟩,⟨(R Z930 u81 81),Z1870,Z2689,Z3710⟩,⟨(R u21 Z1145 21),Z2048,Z2907,Z3876⟩⟩,⟨⟨⟨Z344,Z4070,Z344,Z344⟩,Z1515,(R u101 Z2316 101),(R u124 Z3301 124)⟩,⟨Z656,(R Z1761 u97 97),Z2488,Z3564⟩,⟨(R (R Z986 u81 81) u91 91),(R u101 Z1932 101),(R Z2778 u53 53),Z3758⟩,⟨Z1191,(R u57 Z2083 57),(R u121 Z2935 121),Z3906⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3914,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1199,(R u121 Z2106 121),(R u121 Z2941 121)⟩,⟨⟨Z372,Z4103,Z372,Z372⟩,Z1533,Z2329,Z3306⟩,⟨Z759,Z1773,Z2541,Z3572⟩,⟨Z1001,(R u101 Z1937 101),Z2794,Z3763⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z3943 u14 14) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u57 Z1242 57),Z2166,(R u124 (R u121 Z3028 121) 124)⟩,⟨⟨Z459,Z4129,Z459,Z459⟩,(R u63 (R u27 Z1571 27) 63),Z2372,Z3333⟩,⟨(R Z798 u14 14),Z1811,(R (R Z2615 u52 52) u59 59),Z3619⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1987 101),(R u63 Z2824 63),Z3792⟩⟩,⟨⟨⟨Z151,Z3971,Z151,Z151⟩,(R u92 Z1326 92),Z2251,(R u121 Z3138 121)⟩,⟨(R Z506 u78 78),(R u92 Z1638 92),Z2413,Z3436⟩,⟨Z899,Z1847,(R u124 Z2678 124),Z3661⟩,⟨(R u85 Z1109 85),Z2026,(R (R Z2884 u52 52) u64 64),Z3833⟩⟩,⟨⟨⟨Z182,Z4035,Z182,Z182⟩,(R u21 Z1456 21),(R u124 Z2268 124),Z3207⟩,⟨(R u11 Z566 11),(R Z1734 u33 33),(R (R Z2461 u44 44) u64 64),Z3512⟩,⟨Z943,(R u101 Z1891 101),Z2696,Z3718⟩,⟨(R u85 Z1166 85),Z2054,(R u57 Z2923 57),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3922,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1205,Z2124,(R u121 Z2945 121)⟩,⟨⟨Z403,Z4107,Z403,Z403⟩,(R Z1550 u78 78),Z2340,(R Z3314 u127 127)⟩,⟨(R Z775 u75 75),Z1785,(R (R Z2563 u52 52) u58 58),Z3578⟩,⟨(R (R Z1014 u28 28) u52 52),Z1958,Z2798,Z3774⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z3950 u14 14) u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u121 Z1271 121),Z2170,(R u124 (R u92 Z3091 92) 124)⟩,⟨⟨Z473,Z4137,Z473,Z473⟩,(R (R Z1601 u91 91) u127 127),Z2383,Z3339⟩,⟨Z811,Z1818,Z2630,Z3639⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1998 101),Z2839,Z3817⟩⟩,⟨⟨⟨Z157,Z3977,Z157,Z157⟩,(R u27 (R u11 Z1358 11) 27),Z2256,Z3178⟩,⟨(R u11 Z519 11),(R u92 Z1649 92),Z2426,Z3449⟩,⟨(R Z906 u17 17),Z1851,(R u124 Z2682 124),Z3668⟩,⟨(R u21 Z1130 21),Z2031,Z2889,Z3854⟩⟩,⟨⟨⟨Z187,Z4041,Z187,Z187⟩,(R u85 Z1490 85),(R u37 Z2287 37),(R u63 Z3225 63)⟩,⟨(R (R Z591 u28 28) u44 44),Z1752,Z2471,Z3519⟩,⟨(R u27 Z954 27),(R u37 Z1906 37),Z2766,Z3724⟩,⟨(R u85 Z1171 85),Z2058,(R u57 Z2927 57),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3929,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1223,(R (R Z2141 u44 44) u58 58),(R u124 (R u121 Z2976 121) 124)⟩,⟨⟨(R u11 (R u1 Z408 1) 11),Z4115,(R u11 (R u1 Z408 1) 11),(R u11 (R u1 Z408 1) 11)⟩,(R u27 Z1558 27),(R Z2353 u14 14),Z3321⟩,⟨Z783,Z1796,Z2586,Z3601⟩,⟨(R u92 Z1023 92),(R u37 Z1969 37),(R Z2804 u117 117),Z3780⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z3954 u14 14) u78 78),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1305,Z2207,Z3105⟩,⟨⟨(R Z480 u14 14),Z4146,(R Z480 u14 14),(R Z480 u14 14)⟩,Z1620,(R u63 Z2392 63),Z3385⟩,⟨Z822,Z1831,Z2642,Z3649⟩,⟨(R u21 Z1081 21),Z2011,(R (R Z2858 u117 117) u127 127),Z3825⟩⟩,⟨⟨⟨Z161,Z4022,Z161,Z161⟩,(R u124 (R u92 Z1436 92) 124),Z2260,(R Z3183 u58 58)⟩,⟨(R u27 (R u11 Z524 11) 27),Z1723,Z2435,Z3488⟩,⟨Z925,Z1866,Z2686,Z3696⟩,⟨(R u21 Z1142 21),Z2044,Z2898,Z3873⟩⟩,⟨⟨⟨(R Z322 u5 5),Z4067,(R Z322 u5 5),(R Z322 u5 5)⟩,Z1507,(R u101 Z2310 101),(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨(R Z613 u75 75),Z1757,Z2484,Z3540⟩,⟨Z972,(R u37 Z1910 37),Z2771,Z3749⟩,⟨Z1188,(R u57 Z2070 57),(R u121 Z2931 121),Z3897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3933,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1229,Z2152,(R u121 Z2980 121)⟩,⟨⟨(R u65 Z441 65),Z4122,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u63 Z1563 63),Z2361,Z3326⟩,⟨Z794,Z1800,Z2591,Z3615⟩,⟨Z1038,(R u37 Z1974 37),Z2813,Z3786⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3964,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1314 u28 28) u58 58),(R Z2220 u75 75),(R u63 (R u57 Z3117 57) 63)⟩,⟨Z495,(R Z1630 u64 64),(R u63 Z2402 63),Z3428⟩,⟨Z894,(R (R Z1843 u44 44) u52 52),Z2674,Z3654⟩,⟨(R u85 Z1105 85),Z2020,Z2869,Z3829⟩⟩,⟨⟨⟨Z176,Z4026,Z176,Z176⟩,(R u92 (R Z1441 u91 91) 92),Z2264,Z3193⟩,⟨(R u27 (R u11 Z531 11) 27),Z1727,(R (R Z2456 u44 44) u64 64),Z3505⟩,⟨(R Z931 u81 81),(R u37 Z1873 37),(R u124 Z2690 124),Z3712⟩,⟨Z1154,Z2049,Z2908,Z3877⟩⟩,⟨⟨⟨Z346,Z4071,Z346,Z346⟩,Z1518,(R u101 Z2317 101),(R u124 Z3302 124)⟩,⟨(R (R Z665 u69 69) u78 78),(R Z1763 u97 97),(R u57 Z2490 57),Z3566⟩,⟨Z989,(R u101 Z1933 101),Z2790,Z3759⟩,⟨Z1193,(R u121 Z2093 121),(R u121 Z2936 121),Z3907⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
