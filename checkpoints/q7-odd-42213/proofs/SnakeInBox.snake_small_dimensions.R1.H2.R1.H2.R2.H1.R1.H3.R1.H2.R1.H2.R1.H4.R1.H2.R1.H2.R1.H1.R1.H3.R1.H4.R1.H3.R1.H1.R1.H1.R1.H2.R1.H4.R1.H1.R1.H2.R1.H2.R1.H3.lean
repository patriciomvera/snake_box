import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s2752835 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1335403) (lf 57349) (lf 57349)) (lf 1925293) (lf 1098999269653364932) (lf 141303956185273)) (node (node (lf 918828892453707908) (lf 126458199326806) (lf 918828892453707908) (lf 918828892453707908)) (lf 1387137825643986964) (lf 8265136760400524181660) (lf 3293449)) (node (lf 1269787) (lf 811075) (lf 13134568226422340206628) (lf 3490135)) (node (lf 417827) (lf 7315497029) (lf 7315693613) (lf 92368640737296))) (node (node (node (lf 2483200005) (lf 11275165736) (lf 2483200005) (lf 2483200005)) (lf 11611185293) (lf 189124053827668) (lf 17114816699)) (node (node (lf 7674638256168252850312) (lf 138553766936676) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 16711622825) (lf 69825364353055) (lf 3408169)) (node (lf 1286173) (lf 117111747289221) (lf 57731273252903) (lf 3391845)) (node (lf 99517145063557) (lf 7449731143) (lf 69826438291503) (lf 98966515908636))) (node (node (node (lf 4765048839) (lf 139650057355316) (lf 4765048839) (lf 4765048839)) (lf 12819226791) (lf 53332555817045) (lf 1720444884832075838)) (node (lf 10537312403) (lf 368669) (lf 140202699579551) (lf 3408183)) (node (lf 10551960982613844549646) (lf 127008023044231) (lf 66527500755045) (lf 3457393)) (node (lf 6912548903) (lf 6510223437) (lf 1657384043480219696) (lf 98966650126366))) (node (node (node (lf 9731907717) (lf 16644595832) (lf 9731907717) (lf 9731907717)) (lf 97318524493969) (lf 139103322218715) (lf 141304291852512)) (node (lf 1302675) (lf 69823216705567) (lf 141302345490593) (lf 3211591)) (node (lf 6509830161) (lf 127557309071496) (lf 136904835899561) (lf 3391869)) (node (lf 10920940892388331929636) (lf 5839151123) (lf 1728691) (lf 12080930868)))) (node (node (node (node (lf 1335429) (lf 16912449571) (lf 1335429) (lf 1335429)) (lf 1532067) (lf 9003002017000365523092) (lf 140754200363192)) (node (node (lf 96217938927759) (lf 138552827412566) (lf 96217938927759) (lf 96217938927759)) (lf 1098979476296319124) (lf 69825498701915) (lf 3293455)) (node (lf 10404369013426501156891) (lf 1859779) (lf 130307766132901) (lf 3440987)) (node (lf 1466531) (lf 15906513101) (lf 110016824868412175078228012) (lf 116557896908816))) (node (node (node (lf 11074084997) (lf 139649252048936) (lf 11074084997) (lf 11074084997)) (lf 3288719399) (lf 6376087579) (lf 8389501021)) (node (node (lf 1220755) (lf 136354877866086) (lf 1220755) (lf 1220755)) (lf 8254906427) (lf 123710025195679) (lf 3162411)) (node (lf 6241394717) (lf 1630279) (lf 13208337187768711561254) (lf 3359079)) (node (lf 125906229502117) (lf 14966989007) (lf 131407143362735) (lf 117658213859356))) (node (node (node (lf 1171591) (lf 14362894422) (lf 1171591) (lf 1171591)) (lf 16040452239) (lf 68725718605853) (lf 141304358887647)) (node (lf 117108525670547) (lf 8389042205) (lf 9371954918370892693662) (lf 3522871)) (node (lf 12819095707) (lf 13356277897) (lf 66527500754985) (lf 3391859)) (node (lf 88859811084653856798556166) (lf 15101206735) (lf 811059) (lf 117658348077086))) (node (node (node (lf 11342520453) (lf 17047249022) (lf 11342520453) (lf 11342520453)) (lf 97318457376912) (lf 139103053766813) (lf 3195139)) (node (lf 1761415) (lf 140200551768223) (lf 141302345375905) (lf 3162443)) (node (lf 123705863954589) (lf 1695949) (lf 1925227) (lf 3539325)) (node (lf 128104984289445) (lf 14698602707) (lf 16712114389) (lf 1597603)))) (node (node (node (node (lf 1597575) (lf 98967321215016) (lf 1597575) (lf 1597575)) (lf 3288703013) (lf 1540282755446358086) (lf 8389615707)) (node (node (lf 18143082831881) (lf 15033262176) (lf 18143082831881) (lf 18143082831881)) (lf 4228276263) (lf 53332689936415) (lf 3293467)) (node (lf 102814874558611) (lf 11953868503918561476612) (lf 9003074085041039229092) (lf 3342687)) (node (lf 55528894308389) (lf 15906611405) (lf 1067481769849749676) (lf 15771762704))) (node (node (node (lf 13221601413) (lf 117659824472116) (lf 13221601413) (lf 13221601413)) (lf 3154436111) (lf 16846135515) (lf 9445872513900345131228)) (node (node (lf 12013756563) (lf 16644923512) (lf 12013756563) (lf 12013756563)) (lf 1126004372998078618) (lf 140202833862863) (lf 3309867)) (node (lf 121506572181645) (lf 12027736546106338197510) (lf 131407143297191) (lf 3539303)) (node (lf 8412526040113757855906) (lf 16040714439) (lf 1076488969238724782) (lf 10469859356))) (node (node (node (lf 1122313) (lf 15302418532) (lf 1122313) (lf 1122313)) (lf 3288719401) (lf 53332555702301) (lf 1153061708313116862)) (node (lf 14295474325) (lf 516155) (lf 53332690051153) (lf 3408193)) (node (lf 2214846493) (lf 14027366537) (lf 8121032745) (lf 3424633)) (node (lf 783718705347707014) (lf 14027432081) (lf 2007267) (lf 10604077086))) (node (node (node (lf 1384585) (lf 126458065109076) (lf 1384585) (lf 1384585)) (lf 483379) (lf 139103322218701) (lf 3326211)) (node (lf 1319061) (lf 516145) (lf 1153045214564843680) (lf 3178833)) (node (lf 10805813393) (lf 1794255) (lf 1007723) (lf 3441023)) (node (lf 8560081976655523119240) (lf 1744981) (lf 16980549813) (lf 14362632278)))) (node (node (node (node (lf 1089541) (lf 117659019165736) (lf 1089541) (lf 1089541)) (lf 892973) (lf 8120885333) (lf 17114833147)) (node (node (lf 6493974569610265067656) (lf 139653010145376) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 20804255782) (lf 69825364451359) (lf 3178789)) (node (lf 837756402579759250) (lf 15369674949) (lf 9003074085041038983332) (lf 3490145)) (node (lf 88255274414894044026257412) (lf 5436465223) (lf 7449927759) (lf 86871887822876))) (node (node (node (lf 7231862348606289805445) (lf 12080472116) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 91277957943850287122137102) (lf 14698569883) (lf 1139548161054703836)) (node (node (lf 46732801122323) (lf 17047576702) (lf 46732801122323) (lf 46732801122323)) (lf 8389091357) (lf 122610245099679) (lf 3391797)) (node (lf 990878240020267148) (lf 15503909063) (lf 1071984270166769830) (lf 3342703)) (node (lf 1368103) (lf 16040714383) (lf 1657385143260479568) (lf 139648446742556))) (node (node (node (lf 9731907719) (lf 1925187) (lf 9731907719) (lf 9731907719)) (lf 3288670225) (lf 68725718491165) (lf 141304358969569)) (node (lf 99516339626117) (lf 1040447) (lf 141302345490653) (lf 3522881)) (node (lf 6509830175) (lf 114362498449544) (lf 16712016103) (lf 3539321)) (node (lf 26940786663461) (lf 1728595) (lf 2056403) (lf 139648580960286))) (node (node (node (lf 112710479126669) (lf 138552693194836) (lf 112710479126669) (lf 112710479126669)) (lf 12550824083) (lf 121510330736797) (lf 3514795)) (node (lf 1515681) (lf 1597507) (lf 15504023779) (lf 3539285)) (node (lf 1008894837821505680) (lf 5436448837) (lf 2056427) (lf 85771570872336)) (node (lf 10994736881380318609442) (lf 5704818709) (lf 2039929) (lf 15302156388))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1925283) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1433763) (lf 990909030104334484) (lf 140754200461544)) (node (node (lf 9961593097067841052678) (lf 14362173526) (lf 9961593097067841052678) (lf 9961593097067841052678)) (lf 101716973740197) (lf 9298167940976811278492) (lf 3326217)) (node (lf 17044376608787) (lf 1614019) (lf 13134550210374361710628) (lf 3539287)) (node (lf 811043) (lf 7315628109) (lf 8389501005) (lf 98965710602256))) (node (node (node (lf 4630814725) (lf 15771959336) (lf 4630814725) (lf 4630814725)) (lf 15906218149) (lf 1794139) (lf 9372081034554964132026)) (node (node (lf 7674638256168252833928) (lf 139653278580836) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 136351858458792) (lf 105784551419033653416149022) (lf 3424553)) (node (lf 2214830107) (lf 125907840311429) (lf 56631493189671) (lf 3424613)) (node (lf 125906229469349) (lf 5302181903) (lf 110621361574202983892762670) (lf 10469531676))) (node (node (node (lf 1122439) (lf 14227767363) (lf 1122439) (lf 1122439)) (lf 11745419407) (lf 68725987057755) (lf 1720444884831944766)) (node (lf 12147925139) (lf 1024045) (lf 140202699514015) (lf 3424567)) (node (lf 10805829787) (lf 8486466157489704943750) (lf 57731273498665) (lf 3482023)) (node (lf 56627600613383) (lf 5436448785) (lf 1007715) (lf 10603749406))) (node (node (node (lf 9731907717) (lf 16912449603) (lf 9731907717) (lf 9731907717)) (lf 97318390276241) (lf 123709890977949) (lf 141304157634784)) (node (lf 1761427) (lf 8523341871) (lf 141302345474257) (lf 3227975)) (node (lf 10625756950164884652048) (lf 647245) (lf 15638241449) (lf 3416479)) (node (lf 10920940892388331929608) (lf 14430150867) (lf 1126034062429536434) (lf 548899)))) (node (node (node (node (lf 1597573) (lf 16912769148) (lf 1597573) (lf 1597573)) (lf 1925307) (lf 1098999269653250196) (lf 1153058410180968632)) (node (node (lf 113810124972175) (lf 139652339056726) (lf 113810124972175) (lf 113810124972175)) (lf 9002839869819446395028) (lf 69825498701911) (lf 3457297)) (node (lf 87421711769747) (lf 1613893) (lf 128108474179749) (lf 3178845)) (node (lf 1859747) (lf 14832738501) (lf 139104127590605) (lf 117657408552976))) (node (node (node (lf 13221568645) (lf 12080144436) (lf 13221568645) (lf 13221568645)) (lf 4228259887) (lf 104576584825608357357961242) (lf 1711436586065690716)) (node (node (lf 10403094675) (lf 138553901154406) (lf 10403094675) (lf 10403094675)) (lf 12819325083) (lf 123710025162959) (lf 3195179)) (node (lf 88521223397525) (lf 56630687948871) (lf 13208364209916567142438) (lf 3408231)) (node (lf 125905692565637) (lf 16040730831) (lf 140203773255855) (lf 123155772080156))) (node (node (node (lf 1368199) (lf 15033172035) (lf 1368199) (lf 1368199)) (lf 8781505959783715618958) (lf 53332555767885) (lf 1153061709118554334)) (node (lf 117110136283283) (lf 8388976669) (lf 9371950412022486253726) (lf 3277117)) (node (lf 14966579355) (lf 15638077639) (lf 8121032805) (lf 3252619)) (node (lf 96218610196615) (lf 14027448465) (lf 679987) (lf 123155906297886))) (node (node (node (lf 11342585993) (lf 117661971955796) (lf 11342585993) (lf 11342585993)) (lf 97318323159184) (lf 123709890928845) (lf 3227907)) (node (lf 14429708435) (lf 105015844126878) (lf 1153045214564942032) (lf 3195211)) (node (lf 10805829777) (lf 1679555) (lf 893035) (lf 3359103)) (node (lf 101716168319113) (lf 14430134419) (lf 16712114357) (lf 14227767331)))) (node (node (node (node (lf 1335443) (lf 11274838056) (lf 1335443) (lf 1335443)) (lf 7315267629) (lf 14967038151) (lf 8389615675)) (node (node (lf 44532435656713) (lf 15772418144) (lf 44532435656713) (lf 44532435656713)) (lf 170428463464486) (lf 69825498701855) (lf 3490079)) (node (lf 120407060603027) (lf 14295867589) (lf 8707908163813707907236) (lf 3375457)) (node (lf 55528088969221) (lf 15906480269) (lf 1135037413930401964) (lf 136349106503696))) (node (node (node (lf 11074183301) (lf 123157382692916) (lf 11074183301) (lf 11074183301)) (lf 7449468967) (lf 14832853147) (lf 1153060609606975724)) (node (node (lf 14161240211) (lf 16912449643) (lf 14161240211) (lf 14161240211)) (lf 483381) (lf 123710025097375) (lf 3326251)) (node (lf 720662262378037388) (lf 14430101703) (lf 1071984270166999238) (lf 3309933)) (node (lf 8412490009117514285188) (lf 13893165199) (lf 1144045712696787118) (lf 15771861020))) (node (node (node (lf 22541129293831) (lf 15435874371) (lf 22541129293831) (lf 22541129293831)) (lf 401455) (lf 68725987057693) (lf 1148555359906676926)) (node (lf 12147925125) (lf 8523341883) (lf 6510321745) (lf 3440961)) (node (lf 53328528793629) (lf 15637979273) (lf 136904835916005) (lf 3449251)) (node (lf 1035920284480454790) (lf 123709085556881) (lf 2007251) (lf 15771877406))) (node (node (node (lf 42333143965709) (lf 14227955796) (lf 42333143965709) (lf 42333143965709)) (lf 417811) (lf 123709890863261) (lf 3350935)) (node (lf 1220745) (lf 516129) (lf 1153045214430625952) (lf 3211601)) (node (lf 15100813469) (lf 1794243) (lf 1941739) (lf 3473791)) (node (lf 8560118005452542083208) (lf 5704933397) (lf 16443547861) (lf 15033172003)))) (node (node (node (node (lf 1409359877) (lf 123156577386536) (lf 1409359877) (lf 1409359877)) (lf 11879686309) (lf 8120967255) (lf 16980599003)) (node (node (lf 7674566190327676371080) (lf 126459138850916) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12416622761) (lf 69825364418639) (lf 3227941)) (node (lf 981871590655615122) (lf 14295801989) (lf 1892455) (lf 3514795)) (node (lf 99517413531813) (lf 6376005711) (lf 7449927727) (lf 10469269532))) (node (node (node (lf 1105927) (lf 15772057652) (lf 1105927) (lf 1105927)) (lf 11879702695) (lf 16846119067) (lf 1153060609204256988)) (node (node (lf 46732801187861) (lf 138555109113976) (lf 46732801187861) (lf 46732801187861)) (lf 434221) (lf 140202699612319) (lf 3473717)) (node (lf 990879889489035404) (lf 14430036103) (lf 1071983720075411622) (lf 3375473)) (node (lf 3154452519) (lf 8781650092566125265038) (lf 1657385143260479536) (lf 10603487262))) (node (node (node (lf 11342520455) (lf 1597547) (lf 11342520455) (lf 11342520455)) (lf 401449) (lf 105180088500219139439820828) (lf 141304224751841)) (node (lf 117108525670533) (lf 8523341871) (lf 123710025212065) (lf 3547567)) (node (lf 2214830097) (lf 1044949476048404616) (lf 136904835915945) (lf 3187075)) (node (lf 22542605918217) (lf 5839167571) (lf 2056371) (lf 11274616867))) (node (node (node (lf 95118293049477) (lf 139652204838996) (lf 95118293049477) (lf 95118293049477)) (lf 837768498751226002) (lf 139103053717661) (lf 3547567)) (node (lf 1515657) (lf 565315) (lf 8634112179769926238370) (lf 3359063)) (node (lf 1335331) (lf 6241787981) (lf 1941613) (lf 86871082516496)) (node (lf 1433773) (lf 12544200348022960848916) (lf 25233924200) (lf 15435874339))))) (node (node (node (node (node (lf 1106053) (lf 16643981347) (lf 1106053) (lf 1106053)) (lf 1532079) (lf 1098999269653364884) (lf 140754200461496)) (node (node (lf 9961593105863934074886) (lf 15772336214) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 828761849185206420) (lf 1826911) (lf 3211535)) (node (lf 32437673631771) (lf 1630403) (lf 13134568226422339960868) (lf 3293529)) (node (lf 1351843) (lf 14027432133) (lf 8389500973) (lf 9664225296))) (node (node (node (lf 9463472261) (lf 136350717116456) (lf 9463472261) (lf 9463472261)) (lf 15906218125) (lf 6376104027) (lf 2072701)) (node (node (lf 5570256915) (lf 15435915366) (lf 5570256915) (lf 5570256915)) (lf 516155) (lf 123710025195735) (lf 3457321)) (node (lf 6241361947) (lf 125908377182341) (lf 13208364209916567371846) (lf 3457381)) (node (lf 125905424130181) (lf 7449862223) (lf 140203773452495) (lf 13087506460))) (node (node (node (lf 11208302727) (lf 14228676692) (lf 11208302727) (lf 11208302727)) (lf 16040452263) (lf 53332555816989) (lf 1720444884026638398)) (node (lf 14295408787) (lf 1024029) (lf 9371954918371161194654) (lf 3473719)) (node (lf 105014166282395) (lf 14027382981) (lf 8121032807) (lf 3539313)) (node (lf 6912598055) (lf 6510223377) (lf 1007699) (lf 13087522846))) (node (node (node (lf 11342520453) (lf 16913031292) (lf 11342520453) (lf 11342520453)) (lf 97318457409704) (lf 139103053766869) (lf 3162371)) (node (lf 1302663) (lf 8523341855) (lf 123709890896033) (lf 3293511)) (node (lf 10805829789) (lf 745551) (lf 16712016041) (lf 3441021)) (node (lf 10920940892388331913224) (lf 14698586323) (lf 16980582645) (lf 1597475)))) (node (node (node (node (lf 1204359) (lf 17046683683) (lf 1204359) (lf 1204359)) (lf 1053944579064430754) (lf 1761367) (lf 2056315)) (node (node (lf 927837191354310790) (lf 125359358771296) (lf 927837191354310790) (lf 927837191354310790)) (lf 1098977826827436180) (lf 53332690001951) (lf 3490067)) (node (lf 102815008792731) (lf 55531042086981) (lf 130307497435301) (lf 3293533)) (node (lf 1351717) (lf 15906480325) (lf 139104127590573) (lf 123154966773776))) (node (node (node (lf 10000375941) (lf 13087703092) (lf 10000375941) (lf 10000375941)) (lf 7449485359) (lf 14967087323) (lf 141304224768237)) (node (node (lf 1269907) (lf 139653412798566) (lf 1269907) (lf 1269907)) (lf 12550824091) (lf 140202833862871) (lf 3244331)) (node (lf 121506840682651) (lf 56630687883271) (lf 13208364209366475784230) (lf 3424615)) (node (lf 125906229436549) (lf 14027448463) (lf 1144045712696983758) (lf 125354795368476))) (node (node (node (lf 1630343) (lf 15033983072) (lf 1630343) (lf 1630343)) (lf 1450033) (lf 68725987057749) (lf 1153061709118554302)) (node (lf 10537312389) (lf 11658900732827557789724) (lf 1843297) (lf 3350935)) (node (lf 8191210140627843104910) (lf 14027382921) (lf 7047258153) (lf 3375481)) (node (lf 127005338443943) (lf 123709085573265) (lf 1666398938913718322) (lf 125354929586206))) (node (node (node (lf 1187977) (lf 123159530176596) (lf 1187977) (lf 1187977)) (lf 1466419) (lf 139103322218709) (lf 3252619)) (node (lf 14429708423) (lf 139650796044446) (lf 1013431976714698912) (lf 3293515)) (node (lf 15100813471) (lf 1794253) (lf 909419) (lf 3383707)) (node (lf 128105521225897) (lf 14698569875) (lf 16980549861) (lf 14228414548)))) (node (node (node (node (lf 1597587) (lf 13087604776) (lf 1597587) (lf 1597587)) (lf 368677) (lf 122060220809414) (lf 8523833435)) (node (node (lf 82209907429036952849055752) (lf 136354475212896) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 20804255794) (lf 69825364451415) (lf 3522847)) (node (lf 120409073885339) (lf 15369609413) (lf 9003056068993060733092) (lf 3408225)) (node (lf 55528894275589) (lf 8707854109071898083468) (lf 1957999) (lf 138548129792016))) (node (node (node (lf 13221666949) (lf 125356405981236) (lf 13221666949) (lf 13221666949)) (lf 4228243471) (lf 14967070931) (lf 1153060609606975708)) (node (node (lf 1220629) (lf 16913358972) (lf 1220629) (lf 1220629)) (lf 483357) (lf 140202833862815) (lf 3457327)) (node (lf 990879889489084564) (lf 15503843527) (lf 1071984270166999206) (lf 3342701)) (node (lf 8412526037914533249156) (lf 16040845519) (lf 7449976881) (lf 136349911810076))) (node (node (node (lf 22541129293829) (lf 15436636262) (lf 22541129293829) (lf 22541129293829)) (lf 3288703017) (lf 68725718556749) (lf 141304359002361)) (node (lf 14295408773) (lf 516143) (lf 6510223393) (lf 3473729)) (node (lf 2214846481) (lf 15638077577) (lf 15638257893) (lf 3473785)) (node (lf 1035923583015338118) (lf 15101206673) (lf 2007219) (lf 136350046027806))) (node (node (node (lf 86321394720901) (lf 15772319828) (lf 86321394720901) (lf 86321394720901)) (lf 12550840499) (lf 139103322218653) (lf 3416479)) (node (lf 1515669) (lf 401441) (lf 1859683) (lf 3375445)) (node (lf 123705863938193) (lf 1053962173398220994) (lf 1958123) (lf 3506559)) (node (lf 8560118009301034123400) (lf 6241820741) (lf 16443547829) (lf 15033720928)))) (node (node (node (node (lf 2483101701) (lf 125355600674856) (lf 2483101701) (lf 2483101701)) (lf 11879686285) (lf 8120967253) (lf 16980598971)) (node (node (lf 7674638247921714299016) (lf 15772450916) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 136901614280873) (lf 52232641437727) (lf 3211559)) (node (lf 981886983818403986) (lf 15369543813) (lf 57731273482279) (lf 3539297)) (node (lf 95119098552453) (lf 7449747535) (lf 8523735119) (lf 10940022812))) (node (node (node (lf 2617319431) (lf 136351522422836) (lf 2617319431) (lf 2617319431)) (lf 11879702671) (lf 9224371956933029675162) (lf 2089087)) (node (node (lf 46732801122309) (lf 139654620758136) (lf 46732801122309) (lf 46732801122309)) (lf 434205) (lf 140202699579599) (lf 3522869)) (node (lf 1302559) (lf 15503777927) (lf 1908841) (lf 3408241)) (node (lf 56628003282983) (lf 1712209) (lf 1657385143260282928) (lf 10940039198))) (node (node (node (lf 1122439) (lf 1925315) (lf 1122439) (lf 1122439)) (lf 3288670225) (lf 105181121531399715726917660) (lf 141304291885304)) (node (lf 117110136348821) (lf 8523341855) (lf 141302345490641) (lf 3178821)) (node (lf 53328528777233) (lf 127556637982856) (lf 15638257833) (lf 3219847)) (node (lf 57727112241161) (lf 5704933395) (lf 1859795) (lf 11275624488))) (node (node (node (lf 112710479093893) (lf 123159664394326) (lf 112710479093893) (lf 112710479093893)) (lf 1482805) (lf 139103053652125) (lf 3383707)) (node (lf 12416458901) (lf 581699) (lf 1876069) (lf 3408215)) (node (lf 303139) (lf 7315529805) (lf 8389501029) (lf 9663963152)) (node (lf 1417379) (lf 121510330785941) (lf 141303956283577) (lf 15436374118))))) (node (node (node (node (node (lf 1204357) (lf 16644333688) (lf 1204357) (lf 1204357)) (lf 1925295) (lf 1098995421161226388) (lf 136905574121656)) (node (node (lf 87420906365063) (lf 136353804124246) (lf 87420906365063) (lf 87420906365063)) (lf 1098979476296319140) (lf 53332690034775) (lf 3244303)) (node (lf 50029859676187) (lf 1728707) (lf 130307766132933) (lf 3342681)) (node (lf 1368227) (lf 14832771277) (lf 68726792429645) (lf 13087408144))) (node (node (node (lf 10000343173) (lf 138549740404776) (lf 10000343173) (lf 10000343173)) (lf 1433647) (lf 6241869907) (lf 8389615725)) (node (node (lf 10109185075051814354963) (lf 15772467302) (lf 10109185075051814354963) (lf 10109185075051814354963)) (lf 483379) (lf 140202833862875) (lf 3522857)) (node (lf 2214830101) (lf 8412670172895966150788) (lf 13208364209916567371814) (lf 3539301)) (node (lf 99517413499013) (lf 14027448519) (lf 140203773452463) (lf 116558702215196))) (node (node (node (lf 13355786375) (lf 14362001475) (lf 13355786375) (lf 13355786375)) (lf 16040583343) (lf 68725718605909) (lf 141304358985951)) (node (lf 99516339626131) (lf 3557138461) (lf 9371954918371161129118) (lf 3506487)) (node (lf 12819112095) (lf 15637995717) (lf 7047274537) (lf 3359091)) (node (lf 6912532487) (lf 12396644407632502292496) (lf 1007667) (lf 116558836432926))) (node (node (node (lf 1122437) (lf 17046683715) (lf 1122437) (lf 1122437)) (lf 97318457409680) (lf 121510733455517) (lf 3187075)) (node (lf 1761439) (lf 140200551866527) (lf 141302345474209) (lf 3342663)) (node (lf 88521357631633) (lf 12175328519692063703106) (lf 1117020816129425576) (lf 3473789)) (node (lf 101716168335497) (lf 14295916691) (lf 16712114405) (lf 1335363)))) (node (node (node (node (lf 1335431) (lf 17046986878) (lf 1335431) (lf 1335431)) (lf 1417261) (lf 6376054855) (lf 8523849851)) (node (node (lf 1187857) (lf 126458870415456) (lf 1187857) (lf 1187857)) (lf 1098979476296204436) (lf 69825498701903) (lf 3178773)) (node (lf 120407194837147) (lf 55531042021381) (lf 9003074085041039229124) (lf 3318163)) (node (lf 55528357437477) (lf 13758931085) (lf 130307497500845) (lf 126453501706256))) (node (node (node (lf 11074117765) (lf 116560312827956) (lf 11074117765) (lf 11074117765)) (lf 4228243495) (lf 14832853203) (lf 141304224653533)) (node (node (lf 1466515) (lf 16643981419) (lf 1466515) (lf 1466515)) (lf 16845856923) (lf 123710025162911) (lf 3260715)) (node (lf 121506572230805) (lf 12027664488512300269574) (lf 128108608413863) (lf 3457383)) (node (lf 6641602578041397330052) (lf 14966972615) (lf 1144045712696983726) (lf 126454307012636))) (node (node (node (lf 13356032135) (lf 15301640259) (lf 13356032135) (lf 13356032135)) (lf 3288719401) (lf 53332555767837) (lf 1153061709118423230)) (node (lf 12147990677) (lf 1564735) (lf 6510338141) (lf 3375425)) (node (lf 1318945) (lf 15638077637) (lf 66527500738601) (lf 3408249)) (node (lf 127004935774343) (lf 15101206733) (lf 2056437) (lf 126454441230366))) (node (node (node (lf 11342585993) (lf 125358553464916) (lf 11342585993) (lf 11342585993)) (lf 434227) (lf 123709890928797) (lf 3293443)) (node (lf 117658348568710) (lf 139650795946142) (lf 1153045214564941984) (lf 3342667)) (node (lf 123705863954577) (lf 1695939) (lf 876643) (lf 3408255)) (node (lf 8560118009301034123428) (lf 8043744303020015894674) (lf 16980549845) (lf 14362001443)))) (node (node (node (node (lf 873787397950718084) (lf 116559507521576) (lf 873787397950718084) (lf 873787397950718084)) (lf 7315234853) (lf 6510272597) (lf 8523833403)) (node (node (lf 114910844690577) (lf 138553498501216) (lf 114910844690577) (lf 114910844690577)) (lf 20804157478) (lf 52232909938719) (lf 3293473)) (node (lf 120409073868947) (lf 13758931077) (lf 9003074083391570215076) (lf 3473761)) (node (lf 88253503491431971867082756) (lf 1695823) (lf 8523735143) (lf 139647641436176))) (node (node (node (lf 13221798021) (lf 126455917625396) (lf 13221798021) (lf 13221798021)) (lf 7449600047) (lf 14967070875) (lf 1153060609606910172)) (node (node (lf 46731190509587) (lf 17046683755) (lf 46731190509587) (lf 46731190509587)) (lf 1024059) (lf 140202699612375) (lf 3375413)) (node (lf 990879889489084556) (lf 13893165191) (lf 1044962122311188646) (lf 3285391)) (node (lf 8412526040113556504708) (lf 14966972559) (lf 7315529777) (lf 138548935098396))) (node (node (node (lf 1188959098322862084) (lf 876611) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 401453) (lf 68725718556701) (lf 141304359002337)) (node (lf 14295670933) (lf 516127) (lf 12986944728738600452128) (lf 3506497)) (node (lf 53328528793617) (lf 127557309087940) (lf 128108608659625) (lf 3506553)) (node (lf 1384489) (lf 1008921229322190992) (lf 2056419) (lf 138549069316126))) (node (node (node (lf 95118293082253) (lf 136353669906516) (lf 95118293082253) (lf 95118293082253)) (lf 12148170899) (lf 139103053717709) (lf 3449251)) (node (lf 1319049) (lf 175926021586976) (lf 6913040483) (lf 3391829)) (node (lf 15100813457) (lf 1679437) (lf 1925347) (lf 3539327)) (node (lf 8560118009301034107016) (lf 6241820693) (lf 16443416757) (lf 15301640227)))) (node (node (node (node (lf 4630585349) (lf 126455112319016) (lf 4630585349) (lf 4630585349)) (lf 15906250925) (lf 189124053827670) (lf 17114816731)) (node (node (lf 7674638256168252850316) (lf 136354743648356) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 16711622837) (lf 69825364418591) (lf 3375401)) (node (lf 981886983952621714) (lf 125908377247941) (lf 61029942616103) (lf 3375461)) (node (lf 125905692598437) (lf 6375989319) (lf 8523735087) (lf 92369446043676))) (node (node (node (lf 4764803079) (lf 138550545711156) (lf 4764803079) (lf 4764803079)) (lf 16040468655) (lf 1810525) (lf 1720444884832075870)) (node (node (lf 10182981059645553156100) (lf 139654889193596) (lf 10182981059645553156100) (lf 10182981059645553156100)) (lf 1024053) (lf 122609976598687) (lf 3359031)) (node (lf 10551960982613844549658) (lf 127008023109831) (lf 7047274597) (lf 3441009)) (node (lf 2751782919) (lf 6510223439) (lf 1657385142991847472) (lf 92369580261406))) (node (node (node (lf 11342520455) (lf 16643981379) (lf 11342520455) (lf 11342520455)) (lf 401425) (lf 123709890978005) (lf 141304291885280)) (node (lf 117110136283269) (lf 8523341883) (lf 123710025113761) (lf 3293509)) (node (lf 6509830173) (lf 127557309087880) (lf 16712016101) (lf 3375485)) (node (lf 10920688686960707141640) (lf 6107619411) (lf 1859763) (lf 12080021539))) (node (node (node (lf 918828891648401540) (lf 125358687682646) (lf 918828891648401540) (lf 918828891648401540)) (lf 3557072917) (lf 9298167940976811344076) (lf 3178761)) (node (lf 101165808386184) (lf 680003) (lf 13134568226422340206660) (lf 3424599)) (node (lf 319523) (lf 6241755205) (lf 7315693645) (lf 10939924496)) (node (lf 1532077) (lf 121510330671253) (lf 136905641238713) (lf 1925155))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2306435841b10d9 0x230420e841910f9 0x18e423d87b49183 0x175414748c3857a) (w 0xa3e0d08285850a 0x183c32148c581b2 0x4ca464c2e5118f 0x171432148cb8442)) (q (w 0x233e2ae835a919b 0x234602e8067002d 0x1cf4390c7630e41 0x23561c7807e91a7) (w 0x18de31d85cf0c6d 0x1bea31dc4bd0829 0x172414b46fb8eda 0x1db435f48d78a52))) (q (q (w 0x236e24988c891b3 0x14623b0c7630ec1 0x14d2289c5130ba2 0x165c32045198bbe) (w 0x237e2ec864a91bb 0x4ae09580ab0231 0x238632185c70529 0x19dc33c87710d8e)) (q (w 0xdd2471c6ff0e02 0x100a472c4b30952 0x1012201c40b0ba6 0x9bc14a440b8bb2) (w 0x23a63b6876a91cf 0x39400b48eb8ebe 0xc6c20348ed81c2 0x173c478c0df11df)))) (q (q (q (w 0x1d8439e48f38bb2 0x23de2dc862b11eb 0x23e62f585f11175 0x1d3247dc4f70a49) (w 0x101247ec76b0eda 0x179430548ff81ae 0x20fc32d82a10aca 0x182e41e88331022)) (q (w 0xd9c342875d0dd5 0x240630c86348d0b 0x1d1e33e87470b99 0x1822481c5e90c05) (w 0x2092482c5650caa 0x2402483c29b053e 0x195430149098cae 0x225c44a85591217))) (q (q (w 0x16fa486c88f1132 0x241444a490f8a8a 0x241644c881b112e 0x1822488c8d90d6d) (w 0x1d8c37b49138aca 0x24562b1850e8def 0x1c6248bc3390a6d 0x1ae414047198e36)) (q (w 0x179430249198cea 0x247618984009237 0x241c40882a11079 0x247e30c8632920f) (w 0x190a490c5f711fd 0x1db4367492385b2 0x249e2a0888c924b 0xa4c494c8d90d9d))))) (q (q (q (q (w 0x35c3d3492b85ee 0x8c4149492d8f42 0xc4c2014231846a 0x24be1378280846b) (w 0x205c498c0d71021 0x24d63b6873a9267 0x24de2f585e5107d 0x21da49cc5650c0d)) (q (w 0x21da49dc83d01ae 0x20fa49ec5e50bde 0x20ba49fc87901ae 0x35c43d49418bde) (w 0x17c44a049439082 0x1ac438786ec9283 0x20f24a2c1f906ce 0xa224a3c5f10bca))) (q (q (w 0x252e065894984ee 0x1ace0fc86730d65 0x18d24a6c3e30809 0xa6c418494f8be2) (w 0x34441749519032 0x1012496c92d019e 0x1efa4a9c47b0bde 0xe141af495582ca)) (q (w 0x1d8c35c495786ba 0x201c430801692b3 0x2496492876a90c3 0x138431a495b85ee) (w 0x5cc0b287ca89c3 0x6140c381f292bb 0x25862bd863692bf 0x1b4c4b1c7530ea1)))) (q (q (q (w 0x259e17b89658bf6 0x25a60b6846d09dd 0x1c7c394c76d0e51 0x25b6150882892d7) (w 0x10f24b7c6150c85 0x1ac40fc49718c36 0x5b425a84f08d63 0x206c150889492e7)) (q (w 0x24d649a876a92eb 0x19024bbc43309dd 0x73c0fa4979926a 0x11d44a7497b8aba) (w 0xfb4089843c92fb 0xa5433a86c08227 0x19d6497826f0d72 0x1ae63de87c5002d))) (q (q (w 0x1ef607380e901c6 0x1fc442488ed0f91 0x23b43e347c58f7a 0x1d92476c8450fda) (w 0x11e411a497f8ea6 0xd841c384029303 0xf9c1ba88d10626 0x194c32f498387ca)) (q (w 0xdd421684650862 0x260c20384050626 0x31400b4983860a 0x260e182898301aa) (w 0x1f124c2c2bd0f51 0x96c495498782b2 0x222432a888b05b2 0x1c4c3892b857e)))))) (q (q (q (q (q (w 0xa8413788190372 0x181c301829f1062 0x22224c4c52f0672 0x9bc495498b857e) (w 0x1ea403a80989257 0x53c0b0815f0f16 0x262446880171256 0x74441882430476)) (q (w 0x180c150829f1032 0x6e40c383050c0e 0x90e19c852f009e 0x22242f582bf1061) (w 0x57426b48d18bca 0xce446882429257 0x15f439e85c08487 0x262614f882e91a3))) (q (q (w 0x21e24c6c2d90525 0x26242f2898f857e 0x20ba4c8c6090c06 0x264e20b85eb057e) (w 0x1b4a4cac0cd01fd 0x90a4cbc6a30ea6 0x1afc14b49939326 0x266635b867d8cfa)) (q (w 0x264c30382bf1311 0x14bc121841710f2 0x1c0446684109327 0x1b1c33b86790ee2) (w 0x122c13782930d86 0x181c43d898905b2 0x26444c985e50caa 0x105c29781b90652)))) (q (q (q (w 0x19ec38142438486 0x260a33bc6c90822 0x14bc0278187066a 0x74410382410a62) (w 0x13c0c384cd0542 0x90c2f486030c0e 0xc6428a42438a5e 0x1bfe3a986fe8cf3)) (q (w 0x260e0ac82dd05ed 0x1b0a4c8c6190c95 0xa4c361c7710ea6 0x1d2c33549938c86) (w 0x164a4cdc0030d5a 0x267628785150446 0x10f2351c7530d45 0x8324cfc10f08d2))) (q (q (w 0x162c28749a184ea 0x9e430e85e29347 0x26962e4829284f3 0x140a4d3c26f0525) (w 0x19cc33849a98322 0x19ce30f85e28ce3 0x2522380c71b0e01 0x6440f040c7818e)) (q (w 0x183c31549498a9a 0x26b616c89a69357 0x178a4c9c2d91325 0x173c30149af8c36) (w 0x96c17b49b18c9a 0x1886310820c9367 0x19ae336866b0005 0x18aa336c5e70a1d))))) (q (q (q (q (w 0x19ec35349b58702 0x1b2633d86c88d4f 0x73410649b78526 0x26ee33d86bc9373) (w 0x7e24cdc99b03f1 0xb3c32946ad8d5a 0x26fe2e184fe937b 0x1c5c3a0c7430e81)) (q (w 0x228432a88a29383 0x27162ed828c9387 0x187c25d810f0879 0x98e131820c938f) (w 0x252213cc3eb04f1 0x1c84350494984b6 0x170433d87449393 0x9ea33dc3c50db2))) (q (q (w 0x1d409d49cb8162 0x273e136828c939b 0x190a4e8c58d0a21 0x27564c689d38b8e) (w 0x199633386650005 0x1882333c7430d49 0x12ec32946218af2 0x275e16b82988d4b)) (q (w 0x14524ecc6190c99 0x42c09a49db864a 0x2064245882893bb 0x2786030809a93bf) (w 0x1a7a4f1c5e90c0d 0x101235fc6bf0eda 0x43c09a49e588f6 0x27a612c879493cf)))) (q (q (q (w 0x18224f5c2a1104d 0xb5c4d349ed8542 0x27c616e864293df 0x278a4f9c57d0c55) (w 0x1d44f049f58542 0x27de03880fe93c3 0x17ac30349f98542 0x24d42dd49fb853e)) (q (w 0x167c12889fd8c7e 0x27fe307892284a3 0xafc45f4a018916 0x27ec2f288411407) (w 0xa840e84a058c06 0x28144d882410c12 0xa624d8c04f030e 0x26c2502c2f71252))) (q (q (w 0x280a298c52f0a62 0x14c412188990cb6 0x281e18584029363 0x14bc4d889fb1081) (w 0x28262f386069363 0x282e44b82bf1065 0x282a506c6a703c1 0x90c32a852f13f6)) (q (w 0x14be29889b10cb2 0x1c7a298c3e3080d 0x5944fc476d8eda 0x27c624f89f09363) (w 0x282e14085c90a01 0x1b6c3a986bd0e46 0x16ea35ec7690eca 0x177c28b497992f2))))))) (q (q (q (q (q (q (w 0x176c10d8286941f 0x18fa508c21f0c66 0x41c4a24a138b2e 0x1db43b54105820a) (w 0x1db649a85be8ed7 0x181250ac7530ee1 0x13e429b4a178bd2 0x25fc3914a198aa6)) (q (w 0x287625584149437 0x287e1f484a50829 0xa1a510c4b50c9d 0x288e0ff82750366) (w 0x16ca512c18d0509 0x88409d4a278762 0x28ae2ac86069453 0x16ec516c7530e7d))) (q (q (w 0x15f4517c5270e5a 0xa2a518c4f70b2e 0x28ce06980ff0052 0x16ea51ac49f1191) (w 0x170c2924a3791a6 0x28ee1e784f29473 0x1d4c3914a3d88e2 0x28fe2bd86328e47)) (q (w 0x1f0250aca150e59 0x2396416883b11ca 0x13ba397c7430e5d 0x2652520c4a508c6) (w 0x16543254a4380ce 0x22fc24f87d6948b 0x1d0c3924a479112 0x29262a98a088e4b)))) (q (q (q (w 0x1d42525c0cf0509 0x434158497f92fe 0x29361858358821b 0x293e01380290509) (w 0x2946120804b03a1 0x21c2529c6331169 0x11c29b4a558b2e 0x296606b840694af)) (q (w 0x296e31588f50b81 0x29762e885df050d 0x297e2e885df0515 0x29862fb83e314b1) (w 0x296a338c6710005 0x6b41454a638c1e 0xef42784a658bea 0x2496492864494cf))) (q (q (w 0xd7a534c4f70a4d 0x28b43a84a6b867a 0x1c00280ee8ea3 0x1dd43808410800f) (w 0x29b62cb85ba945b 0x29be16785950ca5 0x4ea36cc6db0db1 0x13dc2944a71805e)) (q (w 0x29d604583ba94e7 0x1012396c7530e59 0x1214277475388da 0x29e6015840694ef) (w 0x1a52039c0730129 0x183c32040958db6 0x1b6e16287988d2b 0xb143d74a7b8fae))))) (q (q (q (q (w 0xa2253fc8ab14fb 0x23fe47f8a818bc2 0xbda541c0d708da 0xb744ad4a858db2) (w 0x175c28b4a87946a 0x834173864e9513 0x9dc0774a8b8c42 0x2a3624f88c681df)) (q (w 0x2a3e01782210365 0x294246ac03111a9 0x6145474a51830e 0x74e0c381d2951f) (w 0x188a13dc18904f5 0x15d42d646238af2 0xd0e18283428b5b 0x16ba2d8c5750b61))) (q (q (w 0xc2427d45af8aea 0xfbe18383ee89f7 0x742193c303064d 0x61c0ea41d1830e) (w 0x16ce2ba85b283ab 0x164a2c8c5730b21 0x6140d945938ae6 0x6be0c281ae8367)) (q (w 0x6da0dac1850369 0x6140d841b7830a 0x272e15689ca8363 0x1622513c575144d) (w 0x5fc0e445898ad6 0xcbe17e832e8393 0x65a198c2fd0661 0xbec188419782fa)))) (q (q (q (w 0x168e2b685a28623 0x24220ccc17d0331 0x17c4bd4a918be2 0x19e62f9867892f7) (w 0x27824e8c5ed13a1 0x17cc4ed49e182e2 0x29662fb8a5893b7 0x28c2511c2091445)) (q (w 0x17bc4614a318a7e 0x19be33780029187 0x29a001c6690005 0x1aa40fc40a78d1a) (w 0x1a3635581f88cd3 0x8e20fcc6af03f1 0x1ba41b342398d6a 0x1aae37583668d53))) (q (q (w 0xd9a357c6ed06cd 0x1c2421543678dde 0x1d8c3a485cc8857 0x1a2e3a1868a8b9b) (w 0x1a4a11cc7430471 0x1c6c05346938e36 0x19a63ad8668814f 0xa354c75b0d51)) (q (w 0x1d7434640038eba 0x1aae3ae86aa8d1b 0x1b8a34dc74b0d35 0x1cdc0fc46b58e96) (w 0x1a06387868083f3 0x1a42344c70f0d11 0x1c3c34b46918e1e 0x1b7e38786de8d2f)))))) (q (q (q (q (q (w 0x1c12371c70f0dc9 0x1c3c38646e58e1e 0x19be387866e8dd3 0x1a0a357c70f0d5d) (w 0x217400b46838d9a 0xdbe1b780168d9b 0x5a183c307002d 0x1f9400b43038606)) (q (w 0x1bb642d80168dd7 0x5a17cc2f9002d 0xc2400b4305860a 0xdae1b580168613) (w 0x5a1b9c373002d 0x214400b46ef902a 0x1c2642280168e0b 0x5a386c865002d))) (q (q (w 0x212400b470f90d2 0x1cde42a80168e37 0x5a3a1c84d002d 0x1e1c00b4749905a) (w 0x5e3d280168e97 0xdd200ac01506e9 0x2c1ba475b8fd2 0x4600883748017)) (q (w 0x1b321bac8030eb5 0x62c27d46cd9006 0x1d6e0c489ca89f7 0x1bb2375c17b0dd5) (w 0x1f9c17c46ed9002 0xc260c5830885f3 0x1c12377c7dd0ddd 0x1fb438447058ff2)))) (q (q (q (w 0x1c36405870c8e13 0x1c6a387c80f0e1d 0x1ff439b471b8fe2 0x1d0e3fa87428e6f) (w 0x1d2a3a4c7e10e91 0x1e7400b474b8efe 0x1d762f88a10802f 0x14123b1c1911415)) (q (w 0xb744b3477f8322 0xf9c18d83068f0f 0x17bc23684050806 0xaf415f87b68f4b) (w 0x4400a88608fcb 0xa523f4c8b10016 0x1b2414a47ed85ae 0x4240ac7771007))) (q (q (w 0x18d2416c4a70962 0x17bc20288458bb2 0x18aa426c46d1093 0x2543b0813f024a) (w 0xb9451a87770ede 0x4962be860f093e 0x25ec0f9821b036d 0x239a428c1cf0aba)) (q (w 0x354377485585ca 0x91c175485b818a 0x217630c89910c9e 0x125e24e84970d5d) (w 0x1fb2432c597106d 0x97c4b3486984de 0x282e0d0828a9397 0x228a508c54b1069))))) (q (q (q (q (w 0x152c4504a938a96 0x2a5e2a5886e952b 0xafc54cc2c50f41 0x2a761f383029537) (w 0x170254fc4031242 0x1c9428047518ea2 0x11ec31b4aa18d76 0x2a9618584089547)) (q (w 0x248a553c99703c1 0x9b414a4aa98c2e 0x2ab601982869557 0xc42511ca2304ea) (w 0x2a3c09d46dd8dba 0x170c3154aaf850a 0x2ac639087610a02 0x266a559c2230b21))) (q (q (w 0x193a4cdc1bd0386 0x288c1444ab58c32 0x7042934a2384ea 0x25ba55bc4f70b2e) (w 0xf041b34ab98912 0x176c31c4abb877e 0x1e41468591157b 0x2afe09d8a8f00ee)) (q (w 0x29a2560c57f0b71 0x9d40864ac38382 0x15ac2b685ba821b 0x5fc0be81e0958b) (w 0x12e41f4899e958f 0xce429d499f8c36 0x1abc39985889593 0x2b2e13982948e67)))) (q (q (q (w 0x2b362a8854d113d 0x1642567c57b123d 0x12dc3f44ad18722 0x27e045809e95a7) (w 0x7e616681f90d95 0x13dc166c1c10a51 0xb9424986448d97 0x2b5e19b835895ab)) (q (w 0x11ec56cc0dd0809 0xe4431a4adb8be2 0x2b7e199863a95bb 0x149248ec4771239) (w 0xa4a570c4f70b2e 0x443874ae38b8e 0x28a572c8b90016 0x18c0058ae78796))) (q (q (w 0xb843214ae980ea 0x60c28087f685c3 0xce43d74aeb82fa 0x5fc0c0829695db) (w 0x2bc604a813e95df 0x1b24579c8e911c1 0x13fa57ac71d0e26 0x213c4318af78afa)) (q (w 0x2ac257cc2fb0602 0x18aa57dc57d089a 0x17dc4784afd8ae2 0x8ac116864091e3) (w 0x8ac1148ae315ff 0x2b8e35486f08457 0x1402580c3390829 0x15ac57e456f8ade)))))))) (q (q (q (q (q (q (q (w 0x26fe4df862a95fb 0x29a2581c58706f2 0x1d52114c22d0452 0xde4188422d8e4a) (w 0x2c1627b84fe8623 0x1412583c0850281 0x18d2584c37f0706 0x2c2e2f8828d0bb6)) (q (w 0x14ca586c5f710f1 0x15ec3184b0f8672 0x15be2b5856e9623 0x1c12589c0370605) (w 0x2c5600580150022 0x2c3258bc6630c9d 0x6145894b0d8be2 0x2c660c685049627))) (q (q (w 0x120a58dc6170c81 0xc1258ec4070716 0x64c2814b1f802a 0x93c12a86b09643) (w 0x2c008871a849f 0x78a591c885002a 0xa62592c2f7132e 0x17dc4a54b278d92)) (q (w 0x249649282f69297 0x2ca623e84690fd1 0x1912595c61d0c71 0x23645794b2d942a) (w 0x2cbe30d87e895e7 0xde43158a1b09fd 0xe842944a1b8b0e 0x70427b85431586)))) (q (q (q (w 0x2cce1f18b009663 0xd7a59ac5950c7d 0x445894b378672 0x192c2eb85329673) (w 0x2cf636487309677 0x2cfe24784890d5d 0x2b925a0c9c90a05 0x2752572c8b9002a)) (q (w 0x2d0e46c89d591d2 0xa1a5a2c655123d 0x2c7a5a3c189030a 0xa5258fc3330676) (w 0x135a5a4c6cf11b2 0x2d2e2e089c19382 0xd825a6c3e311e1 0x18aa5a7c3d1062e))) (q (q (w 0x12fc20a4b518c22 0x9d41464b538666 0x2d5e02c835e96ab 0xd725acc3cb06bd) (w 0x2bca5adc957064e 0x9140e84b5d85b2 0x2d3a5afc5370a66 0x255c1eb4b4f80c6)) (q (w 0x13ec2f14b6186be 0x2d961d4835e96c7 0x15dc27d4b6196c2 0xd7c015835689f7) (w 0x2da6193835696cf 0xb645ae86cf05ed 0x2db60e08a0496d7 0x2ab41444b6f85ae))))) (q (q (q (q (w 0x2dc60e081e0955b 0x26445b9c2470b61 0x2b745a24b75956a 0x2dde021835895bb) (w 0xd625bcc2d71409 0x2dee031831707a2 0x16ea5becb3d0531 0x1d042808a6903b2)) (q (w 0x2e06193835896ff 0x18fa5c1c6c91555 0xb744924b858c1e 0x1b4a5c4c493170f) (w 0xffc1464b8b8e5a 0x2e2e5c582f6971b 0xbda5c7c3ab0b65 0x1a6c0cb42298452))) (q (q (w 0x2e4e020832e9723 0x2e5616a81c50525 0x14925cbc1c7052d 0x10525ccc39d0732) (w 0x14bc29a4b9b896e 0x2e7e31e8533173b 0x6ca5d0c0ad023d 0xf242784ba38632)) (q (w 0x1dba5d3c4b3174b 0x183c4fe4ba98b9a 0x16c432649fd8b2e 0x2eb632d891a9757) (w 0xbba5d7c06d01fd 0x1812176c2ed040a 0xebc1a142ef8cb2 0x2ece2f484069763)))) (q (q (q (w 0x25e62be860f12f1 0x2ed603380d301fd 0x2ede07080e50ddd 0x178a270c4db09c1) (w 0x11b42014bb987de 0x2ef624289229777 0x13fa52bc04514ad 0x152c40e4bbf8af6)) (q (w 0x2f0e03080fe9783 0xc1a5e2c3c50b81 0x157c5044bc780ba 0x2f262cb86449413) (w 0x1bba5e5c2dd0926 0x2725e6cbb501c2 0x142c0d94bcf8796 0x10c07f4bd1806e))) (q (q (w 0x2e8e18d8ba297a7 0x1bba5eac5f70511 0x14d25ebc0c1019a 0x19b2121c5330486) (w 0x100a5ecc55309f2 0x32c3774bdb9746 0x13e41214bdd81be 0x13dc57b4bdf8aa6)) (q (w 0x12061b4848095ef 0x100249ac9350b71 0xc642004be187c6 0x2f96236863697c7) (w 0x14025f3ca150c81 0xa4a5f4c4f70a7e 0x1d325f5c17f0302 0x13e42f14bed91b2)))))) (q (q (q (q (q (w 0x151c2944bef8bce 0x1b14409872f0382 0xbf416b82950542 0xc6c2004bf18602) (w 0x2fd607387c297e7 0x105419c885317e2 0x2fc613784370872 0x2fca5fbc2d910cd)) (q (w 0xa7c4154bf98bd2 0x5cc5214bf197e2 0x2eb443182c50f46 0x70419c885297f7) (w 0xbdc36788d90532 0x290c0b8878504b2 0x2ffe2498b6a97fb 0x181432a825b10ce))) (q (q (w 0x1e8a600c1590bca 0x218c5fe8c03858a 0x2ff616b81591802 0x1ddc04a82e5027d) (w 0x212a600c8db0926 0x39c3e18bfb17fa 0x10e420a80ad05f2 0x26525fecbf1086e)) (q (w 0x54c3d1899580ca 0x2b45fa814f05f2 0x2f2c2ad885282a7 0x1a4c2f287750c0e) (w 0x124c600813f10c6 0x4040a980e70f86 0xb645fe881317e2 0x2b45fd82f882a7)))) (q (q (q (w 0x54e5f881531096 0x20ac5e5c2bf10c5 0x2fee4fd865517eb 0x204c5f885650c12) (w 0x54e0a9886717fa 0xa1414482771625 0x1e8c08787c297e3 0x13bc32c8bf697fb)) (q (w 0x3016471841097ef 0x2ac17c4c07893e 0x17a45fc84051813 0x2d8a605c4330872) (w 0xa7c2ac855f0eb6 0x10e421d86050c06 0x105c4214b6390b2 0x3f42774c0d8bd2))) (q (q (w 0x2ed40b98c02981f 0x218c15f882b053e 0x105c4254c118cb6 0x210c4238b631822) (w 0x211a608c1531816 0x54c6058843082e 0x44c601886282a7 0x30445b182f90cb6)) (q (w 0x10cc0a9884b0876 0x17945fa4153886e 0x54e0a98b638bd6 0xbf451a849f1459) (w 0x5b42774a2d85fe 0x302606a8c0897eb 0xa32605c0d305f1 0xc6c2014a0f941e))))) (q (q (q (q (w 0x210a609c0db1823 0x218c2f78c15883a 0x30666048404982f 0x305c2198439182a) (w 0x17ec11684fe982f 0x8b618082fb0a96 0x69441580d30519 0x45c3d182f9057a)) (q (w 0xa3208ac2ad022a 0x20ac05580b10346 0x2c609082bd0232 0x5d408bc3d509d9) (w 0x307621984371837 0x1e8c058816f022d 0x96c4098115183a 0xb644e582f70f0a))) (q (q (w 0x10cc21b890910ce 0x1b644318c171096 0x2c62bd822d109e 0x210c20c8b01108d) (w 0x4562a2885317c6 0x4542fd80b10eb1 0x10cc2bd822d109e 0x10ec31c8439086e)) (q (w 0x3062058c8630866 0x2ff208ac4330872 0x45a0b7c15502b6 0x1e14580c433086e) (w 0x212c058814f02de 0x1fb43e140b1982e 0x2ff620c884701ce 0x152c2fd87590d92)))) (q (q (q (w 0x210c427882b04de 0x2c42f785ed0be2 0x2c60a9885f10c6 0x214c60bc5450bf5) (w 0x105446c83390e9a 0x210c20c884717fa 0x8b25fec26f10be 0x30764278c198afa)) (q (w 0x10e442f8bfd0be6 0x2ff60a980b1086e 0x2ff441585f51839 0x2ff60a9885f0162) (w 0x1e140b785451395 0x214c60181731602 0x106442384150672 0x10dc21c81151086))) (q (q (w 0x217c05887c305ae 0x210a058cbfd02a6 0x211c08a816f8832 0x54c42f80b101ce) (w 0xc6c17c40b197fa 0x2c062018115815a 0x211a5fecc090866 0x2ff44214c038836)) (q (w 0x217c058884b083a 0xcd429940b182a6 0x68c14241538b4a 0x2bc43814bfd8536) (w 0x296418c8c1c95e3 0x307e1f182bf1056 0x218c2f78115080d 0x210c60483e3183e))))))) (q (q (q (q (q (q (w 0x212c20d8847083a 0x307e03e813a822b 0x216417c811b0016 0x5cc0b6811a9843) (w 0x30961e484ec9847 0x3346104c278956 0x309c17c80e70236 0x30a627c8b0e9843)) (q (w 0x308a610c0ad1841 0x301a610cc21015a 0x1042603c2ff05fa 0x2bc617f82fd15e2) (w 0x30ae20c82351085 0x211c0b78c091601 0x2c0608a80b11842 0x308600a800b05f1))) (q (q (w 0x2d9a616c419108d 0x106429e88470666 0x30be390874f0bf6 0x213c618c31d06b1) (w 0x2c60c83c90666 0x46c23a847310c6 0x1064423806701ce 0x30ce05682f910b2)) (q (w 0x6940d682a301fd 0x164c2ee85170052 0x47419281ff080e 0x17cc05882f91846) (w 0x30de18c8406986b 0x213c2f98c350166 0x11ac23788631832 0x17e4619884308da)))) (q (q (q (w 0x45605881151602 0x1e8c06982bd1055 0x454055812f05f2 0x13e45af41159602) (w 0x88c0d74b018672 0xc0417e82cc9867 0x302e0558c0a986b 0xa240d6827705f1)) (q (w 0x14342044c39850a 0x30ee19c835c8813 0x30f62f7847b0c71 0xbe261fcb6716d1) (w 0x1d4a06dc0ab01b6 0x12345784c418bde 0x35423d8c109887 0xbfc17e8c049823))) (q (q (w 0x2ab2602c8470916 0x31164158aad853e 0x24e2623c5e51559 0x1b3c4d94c498542) (w 0xb64625c29511b2 0x9bc2f28c491026 0x1f0c0738c04989b 0x311c4158c4d02b2)) (q (w 0x15644294c0585b2 0xc0417d89a8988f 0x28365068726989b 0x96c0c88c4d0382) (w 0x157c2ac884f10a6 0x180c150853d1026 0x311432a85e50c0a 0x301660288670bca))))) (q (q (q (q (w 0xbe2622c2a10c09 0x301608a885f180a 0x13cc25983890015 0x187408f816909de) (w 0x216423a86370c6a 0x2e9a627c65b0bca 0x11c40058c5182da 0x47408d82af0c6a)) (q (w 0x3014425865b189e 0x217c2f280b110b2 0x3fa602c2f9022a 0x364096829f149e) (w 0x30e44628aae949f 0x364527829f02ca 0x1d6c156811f023a 0x217c2f280b1180a))) (q (q (w 0x13c2462c2f9022a 0x26ec3934a4f879a 0x301614f8288955f 0x2ad23b5c76b09fd) (w 0x15643014c398caa 0x231605688c4989f 0x314e202838b080d 0x20aa58ecb1d0809)) (q (w 0x2c742f08c050592 0x17a443187a31812 0x1f0c16b8c429813 0x20aa621c14f02ca) (w 0x315e14f8c55857e 0x4040338c4301fe 0xbe406d88c510c6 0xf8c423811510be)))) (q (q (q (w 0x45442f85e911de 0x23ba06dc2f901b6 0x36c6044c438bd2 0x2c408a885f118a) (w 0xcfc31d40db9096 0x316616b8af09813 0x1e1206dc0ad01b5 0xea460089e102ae)) (q (w 0x1f0c08d8867076e 0xccc5a98adf082a 0x231443180b10202 0xede42580ad05f2) (w 0x46c0668c0518a9 0x231443180b101ce 0x17842e9811510be 0x1f9c1db83eb060e))) (q (q (w 0x39c42343b7908e 0x317612c82f698b7 0x317e19c855912ad 0x4fc24286530b62) (w 0x2c03382d702b2 0xbe410282af0556 0x236c43380ad1742 0x1be437a809511d2)) (q (w 0x1f0c431810110b2 0x3004329886691b7 0x1e1420981570b62 0x30120abcb4f12ae) (w 0x15940d88c018bd6 0xe462f81570abe 0x2c033807d062e 0x81415682af0556)))))) (q (q (q (q (q (w 0x2e8417c811b03fe 0x1f0c0808859015a 0x316c46d83fb016a 0xbec17f8847076e) (w 0x113408a885f0162 0x218c06d88431096 0xa8440940b1918a 0x210c20b80b082af)) (q (w 0x193a058c84b01b6 0x20aa06dc2af0556 0x6c643182bf13f6 0x19dc47343b78a7a) (w 0x12b43e1884705ae 0x121417f82fd096a 0x183c5d489fe91b7 0xbfc24288db10ce))) (q (q (w 0x180a62dc26f0602 0x318e2f38c618abe 0x315c17785eb18a9 0x217c46280b110c6) (w 0x285429240b1822a 0xc0417e859711ba 0x1d1c1368c0498cb 0x214c5248af90e3e)) (q (w 0x20ac2f58c0b18ca 0x219c30782d9057e 0xc0417f83b70162 0x217c462886318ae) (w 0x1c8457c40b1822a 0x12b442384110dfa 0x45617f82fd090a 0xede172849f15e1)))) (q (q (q (w 0x299a462c5530c05 0x10fc2764a67829e 0x1704315814f077a 0x1b6439e876705ee) (w 0x2be439387210e4a 0x2bc6431884f0afa 0x6b4602c31d0a29 0x2be44b58c349817)) (q (w 0x18345224c579026 0xbf439487470a4a 0x180a522c30105fe 0x13420a4c678cb2) (w 0x315e2b28c5698d3 0x31ae2af8c470a7a 0x31b616b815905ed 0x31a2637c2d91791))) (q (q (w 0x151c6324c7187c6 0x1a4e34986c698e7 0x1492313c62709fd 0x219c2cb82d9165a) (w 0x31d618082fd0caa 0x4263bc0e90161 0x12c29b4c798752 0x31f60b984ee98f7)) (q (w 0x180c29e855315e1 0x173c30682cf04be 0xf3432586510f0a 0x11d423980110b4a) (w 0x4740b484ef09e2 0x196406d800d10b2 0x193c0a284ee98ff 0x196463f843b0866))))) (q (q (q (q (w 0x193c2d382ea98ff 0x31fc08f843b0c96 0x1964058800d01b6 0x31660a78c5881b7) (w 0x1e1416b8155027d 0x25462c84f307a6 0x46c23984110e06 0x10dc25a882d0f86)) (q (w 0xbfc42c82fd090a 0x36c32c800d0202 0x36e63b88470162 0x3034301855917f5) (w 0x211c06d884b0ab2 0x153462640db98ee 0xa84427882b1026 0x19142ca8bdf13f6))) (q (q (w 0x1c04390877505b2 0x156460686070dfa 0x122c37ec4110916 0x27ea63fc2ff05fa) (w 0xafc4158c818ab2 0x31fc425865b10c6 0x295c5ad4c7f90ce 0x180c2e885e90bce)) (q (w 0x320e0028559067a 0x320a642c16909dd 0x211c05880db18fe 0xb6414a40db98ee) (w 0x1732643c26f18ff 0xaac5d54c898c1a 0x47c2658205055e 0x13bc27984370752)))) (q (q (q (w 0x121462c42ab801a 0x193a157c7c30202 0x219a5d5c64b16e6 0x4421d8bab076e) (w 0xabc27583cf0792 0x40442c82ab029e 0xaae42387c31096 0x13c44168a2d10cd)) (q (w 0x4b443180110792 0x10cc08d847508e6 0x212c00688590556 0x218a096c8470f86) (w 0x196432d8867145a 0x212c42387c3025a 0x14f414e8606825b 0x31942f582ab9026))) (q (q (w 0xafc16c882b18e6 0x196c43388630c1e 0x1b244c642af8cb2 0x31662e383b78e62) (w 0xbf42cb8c730a5a 0x14b616c81c10602 0x212c157860902ae 0x204a645c0db10a6)) (q (w 0x322c2b28c8d8a5a 0x2eaa645c0db10a6 0x5160a28c8f974e 0x324625a86191872) (w 0x315e29e855f18ad 0x180c2e781451441 0x219c25a8c9118ae 0x212c09682af1916))))))))) (q (q (q (q (q (q (q (q (w 0x36c4298c770162 0x5162f28602825b 0x275a157c0e50161 0x1c0c3648c8b8382) (w 0xbf417f848d0822 0xa74434882a9923 0x1b2464888131226 0x1f0c24684110e06)) (q (w 0x211c17f82fd055e 0x4b406d885318ee 0x1c0e2458c6e855f 0xa84637c5e91271) (w 0x324e20b88431923 0x151c3818a151869 0x195462b81b08e07 0x204c38181b190ce))) (q (q (w 0x214c09682af1926 0x36e63b884701b6 0x35c096ca8114b1 0x1c0e2f98c36855f) (w 0xf8c48ec5ef1239 0x187421d811c986f 0x17bc06889e4823b 0x101230ec3e30877)) (q (w 0x300a649c4390866 0x31de06d885f18ee 0x18d264ac0790275 0x4762f7846d023a) (w 0xb6460380e50f85 0x47464bc65710ce 0x31dc42580b1001a 0x47606d885f02de)))) (q (q (q (w 0x326606d841910bd 0xcf427c81cf0a6d 0x13bc1c68c789937 0x176464b863109e6) (w 0x34464984051776 0x5cc64c88430bde 0x47423a80b110b2 0xa5208ecc771096)) (q (w 0x211a349c13f0d26 0x476058811d01d2 0x315263cc26f0b99 0x218c20c88431242) (w 0x211c219843910be 0x39408d4c5581d2 0x211c20c884301a2 0xa32649c00d01d2))) (q (q (w 0x210c23785f717b6 0xafc415829b0832 0x46c08f81ff055a 0x211c64980ff01ca) (w 0x218c611805d01d2 0x47462a800d10be 0x2c406d8c771096 0x36e21b89768163)) (q (w 0x100a08dc3cf09d9 0x2f8a08ec0d70632 0xf8c49042ad87c6 0x308e3a685fa92ef) (w 0x204c61a8c558e52 0xf9c2024c7790a6 0x21640088c209927 0x35c14d80fe9843))))) (q (q (q (q (w 0x3a46164c9780e2 0x30841e48ad69933 0x47422f846b0632 0x326602e8c991086) (w 0x145c64ec2250b25 0xf9c18381ad0072 0x35c2368a590bba 0x17d408e846b0632)) (q (w 0x15542b18c76993f 0x32742898c778a7a 0xd641998c2c9943 0x118421e4ca38792) (w 0xe428a8ca10bae 0x129417c80d3035a 0x17d405880e307d2 0x327c4218ca31842))) (q (q (w 0x30b463b87e71932 0x1f9c64c8c9f1086 0xf3c63b83609943 0x38c6164c779942) (w 0x31dc18e8ca185f2 0x32643f38c9f1086 0x327e1f3870298ef 0x30c071884702de)) (q (w 0x326463b806705f2 0x31de27c851482df 0x5b464cc4b309d9 0x219c16c8c070f86) (w 0xc4c00886570792 0x11b45dd87a5109a 0xf944238c1910c6 0x213c42c87e707c6)))) (q (q (q (w 0x1d4c60c88629947 0x1d4e2fb884f1946 0x1d4a651c4a512e1 0xbe23a9c16f01ae) (w 0x211c06980c301d2 0x32963a988430832 0x6ec138815103f1 0xb5c14c829505ee)) (q (w 0x30b23f1c8570fc6 0x96c3f187c301ce 0x9f407f829b1026 0x1e1416b89ca8fc7) (w 0x53c0b681770f86 0x19c65047858a96 0x1b6436487e300ba 0x17ec11687590b02))) (q (q (w 0x1e1460c88430a96 0x32943a9816f109e 0x12942558c2082df 0x129c30f843c845b) (w 0xea41d586508ea7 0x12cc2548c208ca3 0x1f8e16487a28f0b 0x215e236886308de)) (q (w 0x1b02616c33506ad 0xaf43d14ca18b9a 0x218a653c173194b 0x32a623884730fc6) (w 0x14f41ac831d15f1 0xbe46178b6700ce 0x308419980e901c6 0x218c16487a308c6)))))) (q (q (q (q (q (w 0x210c6548419108e 0x11d4652485790ae 0xf24610485790ae 0xe1c655c461185f) (w 0xf242318c20995b 0x218c1c382c90f46 0xd7a42bc857195a 0x329c4154cad80e2)) (q (w 0x20ac42b83c909da 0x19de33b8854995f 0x12ac3e18867108e 0x32bc24284b30962) (w 0x32be41582ff05fa 0x19de17f82fd0ced 0x30ae61580d11949 0x20ac42b84a91842))) (q (q (w 0x219a652c16f195e 0x32943e1867711b6 0x19de242816f1056 0xbfc3078ba91191) (w 0x30dc43148db8602 0x1f0c4338c2111b6 0x211c25784ad094a 0x20ac13784850cee)) (q (w 0x18c233bc16f195e 0xe141c484010bb2 0xf944b848db8bde 0x3443d14ca59842) (w 0x173c20287a38592 0x100a658c3e5087a 0x3064427831f0f46 0x32bc33b8cb11842)))) (q (q (q (w 0x2c40b7882b10ae 0x306642b8c2a8f47 0x329460c8c37108d 0x32bc33b87a310c6) (w 0x5bc41588570162 0x1b0417282948cef 0x183407385cd0f86 0xfa43a9843d10ce)) (q (w 0x9bc058830105fe 0x211c0b7882b10ae 0x1e8e33b88430832 0x1e8c6108ca7184d) (w 0x211c0b7882b10ae 0x8b433b88430832 0x19dc4218419108e 0x306603383588f47))) (q (q (w 0x38c20982f9062e 0xf3c20c884701d2 0x104e33b88430f46 0xf3c2098ca709d9) (w 0x5bc41588570f46 0x214c62b89fa82df 0x104e2f5829f1456 0x11c42098ca91055)) (q (w 0xa7c2f586048cef 0x1e8c32d84128f47 0x215e32d8bca8827 0x20ac42b8ca709e5) (w 0x2daa209c6770826 0x3194429467784b6 0x13b25e5c53d0ab2 0x104c42f4c2b82d2))))) (q (q (q (q (w 0x30d4623441382de 0x14f4394816f10be 0x5bc42f860502ae 0x219c08a8a4498af) (w 0x213c39482fd15c2 0x179c415826f188e 0x217c62b85eb0bca 0x291208ac53d02de)) (q (w 0x14fc570886718b6 0x2916137872905fa 0x1d4c62bc4630fc5 0x1d4e5cf85a51842) (w 0x1d4c433860f0e8d 0x213c1378a4510a6 0x17942f3882b10c6 0x180c2e885d30bd6))) (q (q (w 0x2c418082ff022a 0x456209816f10be 0x5bc42f8b630c05 0x2be429f884e8603) (w 0x1f0a3a9c5e50bce 0x1b2441589ef12e6 0xa7c0e08c350e62 0x14f438f875305de)) (q (w 0x5bc42f81150602 0x1d4c43382ef02ae 0x5bc42f81150e3e 0x5bc150885e822b) (w 0x204a0abc115191a 0x4540ab852d1226 0xc04623816f10be 0x1f0a08ac16f10be)))) (q (q (q (w 0x8b44238a2d0f0a 0x319463982aa82af 0xaae2f588630c1e 0x156c409825b15e1) (w 0x214c4fd853d0aa6 0x183c16c81570556 0x215c43388631056 0x104c08a86590cb6)) (q (w 0x31a208ac16f10be 0x2f2c4fd415787d2 0x219c5fb882b0c1e 0x138c32c84e910ae) (w 0x217c3128c6b0c06 0x214a155c11502de 0x20aa180c8670a5a 0x174c2f5843d18ae))) (q (q (w 0x2c461782ab0b9e 0x2c608a816f10be 0x30bc155c61b0c69 0x196c2f281151956) (w 0x5bc42f80b110c6 0x1f0c1728c068163 0x308425384a910ce 0x2c411683a9108e)) (q (w 0x156c30340b1822a 0x4541e780b082df 0x45614f86048163 0x1cac3908c4d1056) (w 0x204c429884f186a 0x14f42b285590abe 0x96c2df422d8c06 0x8b65b1822c8827))))))) (q (q (q (q (q (q (w 0x214a3a9c7410b79 0xa84409852d0dfa 0x303417f82fd0c0e 0xbfe058884b0916) (w 0x14f42ac8c7510a5 0x18f4245865f05fe 0xbfe11680b11096 0x8b417f8bfb10cd)) (q (w 0xbfc0d846fd8ab2 0x6c637e8853045a 0xce417fcc7b16bd 0x1e1627c86fd8ab2) (w 0x1c7a3e1c6c9052d 0x15342428c4d15e6 0x1e142ee884f082a 0x14b442983390dfa))) (q (q (w 0x3124433881305b2 0xafc43185e50caa 0x6c60d88847045a 0x156440986550601) (w 0x17ac4fd8c4918d6 0x6c60d8882b045a 0xd7a116c0790145 0xea41ac4301866a)) (q (w 0x314074836e8a5b 0x38c17c484f81aa 0x219e18d885781d2 0x211c1f1884f080e) (w 0x119423b8c210836 0x2c442587e70bde 0x3072427c1b110be 0xf8c42788630e06)))) (q (q (q (w 0x2c4425841b108e 0x20aa516c1b110be 0x218c06b80d10fc6 0x212c60a8a2d109e) (w 0x1f8e0d8885f0162 0x100a427c1cf03e5 0x215a3f1c7e310ce 0x107442187e301aa)) (q (w 0x6c442f80b11096 0x217c058884b1806 0x15042fd40b18362 0x1454619850e8363) (w 0x327a3f1c5d30bba 0x165c4924857818a 0x195c256899090cf 0x179432a8604945b))) (q (q (w 0x2bc60388360948b 0x2bce23685ef0801 0x2a1257cc36d098d 0x30c1454a85859e) (w 0x6ba5b1c5f50346 0x543844bcb8442 0x2fde43a80110016 0x1c22086c2e70219)) (q (w 0x1c225fdc0c301a6 0x16ca601c0c1019a 0x9d41434c07847e 0x17943034c0d8346) (w 0x307601b81ae982b 0x83253ac3cb14e9 0xfa46514b2b9656 0xf3c0084c2188c2))))) (q (q (q (q (w 0x17cc1564c2f8792 0x2e6e1f48b9a855b 0x30ce12483b90b61 0x2b1a1ccc3990661) (w 0x153461ac98d0d7e 0x5fc32c880d04b6 0x96c61a4c478302 0x1df403587da986b)) (q (w 0x2372626c25f04b6 0x263416c86c90eee 0x6040bf8a490ff6 0x156c4fd4c5781f6) (w 0xafc3ed87df18b7 0x5fc51887fb188e 0x315c3fb8659101a 0x28c632c880d0c1e))) (q (q (w 0x1b143ed866703bd 0x384375829700ca 0x1440be818102fe 0x5fc5bc4c478086) (w 0x1fcc62387bb02b2 0x311a518ca31188f 0x313451888090cb6 0x165c2ac87fa9463)) (q (w 0x1fac194831b06ba 0x233432284170822 0x1e6a466c2d90916 0x3fc0b28c47858a) (w 0x202415f87df053e 0x1c04466880d0caa 0xa5c36487770d8e 0x1f7a466c18102fe)))) (q (q (q (w 0x202407f82bf053e 0x23343f9865b02da 0x38407287ef0dd6 0x19da466ca3101ce) (w 0x20343f9849302b2 0xafc40486550cb6 0x1df233bc2a10fb6 0xaf43cd817104be)) (q (w 0xa6446c86cf05ee 0x31360a7817f05ae 0x96c17b8997158d 0x14f416e8c490fb6) (w 0x179432a8607101a 0x28c462680fe932f 0x19de46687bb0cee 0x196c3f98159132d))) (q (q (w 0x1f7c14f88cd0f76 0x5c462349978cee 0x5fc5bc825f0efa 0x202446687bb029e) (w 0x1f7c14f80ff132e 0x19de05a8a310cee 0x7d23bec25b158d 0x165c29348cd8aca)) (q (w 0x17dc06f8a0a932f 0x199c3aa85fa9463 0x315e29e85fa989b 0x35c632c4190fd5) (w 0x34c3754c6b900a 0x2ac43a74c738186 0x31ee1f1870298eb 0xbda646c6bf1319)))))) (q (q (q (q (q (w 0x196c3024ca384be 0xeac0054ca5900a 0x38c07c86eb09e2 0x264431a847108c2) (w 0x1ffc32b84ad0c32 0x32a62a8877c994f 0x153c3fd8b010fed 0x1d342fd853d0a92)) (q (w 0x329c406898d11b2 0xa7c14d88050fb6 0x3a42f8818102fe 0x329e46c8c229603) (w 0xa1414482231341 0x264455a8247123e 0x1ffc0bd8657095a 0x2ff43fb417b8be2))) (q (q (w 0x32a42fd87db0a96 0x1b1446c86670e9a 0x5fc0bd880d131a 0x2c040748c730302) (w 0x5ee2f88b01194a 0x91e0c1817f132d 0x31923ffc5e10515 0x5ec3f785f11506)) (q (w 0xa5a4cbcbad100a 0x323465449a197da 0x6040bf8657101a 0x1fac25a89689507) (w 0x275c20c880d0f76 0x5fc34f88d9131a 0x1f6c5418ca90302 0x265c14f829b100a)))) (q (q (q (w 0x1df20bdc17b0fde 0x18123bec6c50cce 0x1baa302c29f0be2 0x2d344b4c0e901c6) (w 0x106c20e87ef0fd6 0x1fcc3028805132f 0x15ec31c460582f6 0x2c0629e86069507)) (q (w 0x17c44cb8805053e 0x2032632c17b0fe6 0x6040bf8655186a 0x1fdc3908502986b) (w 0x17ec18583190e9e 0x10743f787eb14c2 0x5f461a88050836 0x18140bd87f30306))) (q (q (w 0x3a45f8460598ca 0x1fac53080d718cb 0x17c420d841d0fde 0x1fcc30287db0536) (w 0x2cb4293417b82f6 0x1f6c2f88c48965b 0x5ee0bd88050c0a 0x2c02302c7850ff5)) (q (w 0x27ea580c29f0bd6 0x19f434f4c8d8aca 0x1f6c12d8ac70cfb 0x2c040c0817f191a) (w 0x329614f89e29603 0x32ae580841b1009 0x2012635cb0118d5 0x5cc6234caf8832))))) (q (q (q (q (w 0x5ec404829b13ee 0x311e65587f318d6 0x2014635c5510bf5 0x32ae62387db1602) (w 0x32ac3ac86a71951 0x2c044028c470fb6 0x20343078992988f 0x6040bf8485095a)) (q (w 0x311c3f7817b1012 0x2c042a2880482f7 0x26842fd49938ff6 0x20140c0817f1326) (w 0x265c3f949939602 0x1fba4cbcb01100a 0x282a4d0cc4701ce 0x31cc5af86eb0536))) (q (q (w 0x38c2e985e10bba 0x1fbc4c9841501d2 0x14f44cb817b188e 0x2fac46c874d0bf6) (w 0x20144d087bb05ae 0x1fbc4c983391602 0x31d42fd417b988e 0xafc3ef49938afa)) (q (w 0xcf429b499782f6 0x1fda505c1cf1343 0xd82580c3190a96 0xe242874c478712) (w 0xe4c112859098e7 0x2fac1788ac69953 0x26b25f5c6c90d4e 0x18642e6880d0d82)))) (q (q (q (w 0x60c0c0817f0c1a 0xa02655c17b0fbe 0x1f7c0be81810cee 0x11d431a4cb182f6) (w 0xa0405d879b1967 0x5ec3ef817d0302 0xb3c51087ba996b 0x26b44d389ef101a)) (q (w 0x32ac65a86b711b2 0x5fc20b87f30cb6 0x17940bd87df07b6 0x28864cb8809195e) (w 0x28843f585ef0c05 0x1b02655c9971012 0x6040bf898d1232 0x19dc0bd87df02fa))) (q (q (w 0x20246558655101a 0x24662af8677932e 0x2faa655c5650ced 0x32ac3ed86770a7a) (w 0x17bc2ec863297d7 0x202465587db186a 0x15ec51087eb132e 0x60c5f587270a02)) (q (w 0x30d633b853d02fa 0x2ecc05a89990501 0x1c9c281830b186a 0x5f40c0817f17d6) (w 0x14f451087eb0306 0x19de0bd87df0cee 0x19de33b89190fed 0x106c3f98b011775)))))))) (q (q (q (q (q (q (q (w 0x1fac4cb88090bf6 0x2d433b88051442 0x23644ac874d125e 0x1f7c0be8aef0d82) (w 0xea4279467782f6 0x34415e879a9233 0x26660bd87df109a 0x1e6e05a89e50f35)) (q (w 0x1fda4f2c9971011 0x2b1c4a485470c0a 0x1f7c0bf81d704b6 0x199c33b87ef02f6) (w 0xa8430346058d76 0x288615f88088d77 0x1f7c35d8b018bca 0x159430287db02f6))) (q (q (w 0x181665886050fb6 0x31143ed877d1359 0x14f40bd87df02fe 0x157c57546bb8c0a) (w 0x2d14350857b0e42 0x1aec12d880d158e 0x14f42f28c450fb6 0x5ec3ef8a210c0a)) (q (w 0x181458086028d77 0x18160bd87df0d76 0x5fc2fd8bed13dd 0x5ec3ef8605100a) (w 0x1fbc07387bb02ff 0x1814402854b0cee 0x3fa35dc5ed0fee 0x19c1ae477d80ca)))) (q (q (q (w 0xce44b4831d0fb7 0x91a4b4c6770fde 0x1814402854518aa 0x1fde4b487f6848f) (w 0x1fac1f98c891969 0x256414081831332 0x6040bd87df02fa 0x1fac1f188ee8307)) (q (w 0x1fbc0c187f3083a 0x256414080b50cee 0x1f7c0c08605100a 0x1b0435d817d02f6) (w 0x3a40718aef0dd6 0x60e40486770fde 0x60a1f9c4ad0829 0x28545094183932e))) (q (q (w 0x1bae2f7879a8d77 0x91c2a587f70ff5 0x39c3dd817f0a7a 0x181440286770fde) (w 0x1adc46c8aee82ff 0x1fcc32b89e4848f 0x5fc4068183083a 0x1baa0bfc605100a)) (q (w 0x5f40c08281057a 0x1fac1f1817b0fbe 0x91c33b87ef02fe 0xe4c64e417b93ca) (w 0x5fe2f28b4482fb 0x2fea0c0c5e91299 0x1504539418381ae 0x18162f98be2848f))))) (q (q (q (q (w 0x305233bc38711b5 0x17d460646eb8ab2 0x1eee14d8b628f37 0x2b823efc547156d) (w 0x186456e47eb8a7e 0x1fce00288508fdf 0x1cca3fbc0d7153d 0xdec50d47338ad6)) (q (w 0x20160ac8b888ff7 0x9aa157c5f7055d 0x1322134c26903f6 0x1eea135c4c506e2) (w 0x150c56144c584ee 0x1eee32a87ee8993 0x2c0a3f7c05f0fe5 0xd45ad47f386f6))) (q (q (w 0x153c44d480986ba 0x112c1b3480d8a92 0x13dc4d448518882 0x2c2c2ec840891b7) (w 0x2ce2204c6350c6e 0x102c4a748ef802a 0x25362f7847b01ba 0x192a4a7cca90275)) (q (w 0x25a62e785a50962 0x1f0e0e0826f0f85 0x19f60e0826f0cf9 0x1f0c39385b50a01) (w 0x150c33e81e10f87 0x13240c884f70382 0x7843e184c88cfb 0x1f0e27b81c10a86)))) (q (q (q (w 0x5ec2b685810d59 0x6560ca8280932f 0x13ca4ccc6571321 0x2abc28149a987aa) (w 0x8ec13149e58502 0x68c3cd81f303ee 0x1e6e4d2852684c7 0x269644784c91035)) (q (w 0x1c3a50dc89d1629 0xa5a510c0e901c6 0x1a640cc4a7384e6 0x2abe0698bc2953f) (w 0x13ba55bc0d717a9 0x19544c849199232 0x2b7623a8638958f 0x191247ec8fd0bf5))) (q (q (w 0x16044a2476d8eda 0x5ec28185010702 0x2bae19c8a1e95c3 0x2bbe00280591701) (w 0x2c0630a84950c7d 0x2512581c6e70661 0x2c560bd84950936 0x2ce61e983cd0015)) (q (w 0x266a082c17b0209 0x5ec332499b82f6 0xe0bd80028ccb 0x19aa338c17b0ce1) (w 0x5ec337466b82f6 0x1ac60bd86b08cdf 0x1ab2359c17b0d65 0x5ec33446ad82f6)))))) (q (q (q (q (q (w 0x1a360bd868c8cd3 0x93a4a2c17b1289 0x5ec0fc424f82f6 0x7e630e87ae82f7) (w 0x2d1606080cd10c1 0x1ac25b1c5551851 0x17946244b898cde 0x165c29f8b2c9787)) (q (w 0x199433f4bd589ee 0x19fe24d86448ccb 0x1d0a5f5c48b0c89 0x224c00a800b0022) (w 0x2fee338836697db 0xa02606c5c90a4d 0xe1c1ac4c298322 0x314c5f98027186b))) (q (q (w 0xa40f74c458626 0x89409d4c5583ea 0x26e60c389b89913 0x116e354870b08b5) (w 0x167431f839b0b71 0x1d543a0874d11d2 0x73c1a085368c7f 0xc6c06a84028683)) (q (w 0x2fc42f08a588e17 0x17dc06b8bd30512 0x14d40278532993b 0x3fa655c5770aea) (w 0x7044d34caf8152 0x32d630788dc9963 0x15cc18c85f30a1d 0x165c4bc4cb78aee)))) (q (q (q (w 0x32bc07486cc9973 0x2b8e57183c69977 0x182265ec5851289 0x7040f14cbf8abe) (w 0x1a7c394867c9983 0x283650685009987 0x21d2662ccc303c1 0x158c65b4cc788da)) (q (w 0x2c0e3388b029993 0x332e45a8c3d0f65 0x143a666c18d0a21 0x80460ec511183a) (w 0x1b32667c5770ae6 0x742668c0c301a6 0x5443c34cd38096 0x335e4b185fa99ab))) (q (q (w 0x122c5b5c15916d5 0xd4055830499b3 0x15e42f78630806b 0x1b244ea4cdb8ae6) (w 0x2bca4eac7590e9a 0xafc6654cdd87c6 0x332e2b98579057a 0x1b3266fc04d0685)) (q (w 0x194a670c0e901c6 0x194a671c8b90982 0x33962ba8579095a 0xb5c16c8ce30fa5) (w 0x338e2ba8579059e 0x339e10a82190a01 0x32de2a08cb71139 0x1aca485c5e51215))))) (q (q (q (q (w 0x4d2674c2b30576 0x32e2016c137005a 0x6840f94cb98a7e 0x6446624ceb80ca) (w 0xd7a662c5430382 0x19c43734ced80da 0x106443a4671865e 0x33c620d888499df)) (q (w 0x15a679c32919d9 0xb143d946658cca 0x1a6e34d86ac99eb 0x33de30884470c55) (w 0xb3c3e984b50ca5 0x33ee20e887499f3 0x294a4eac9d50bf5 0x294e2b98579057e))) (q (q (w 0x78267ec0d719dd 0x1064458499b9336 0x2c9e593875899ff 0x3392680c1c105b2) (w 0x39c105820705d6 0x1ce635987388417 0x742672c59b1289 0x22d2655c5351956)) (q (w 0x25ac33e4d03828a 0x32aa33ec19117d2 0x25ae2bb82070aea 0x333c44e857d0cf9) (w 0x229c14f88231076 0x25ae68182a112d6 0x17ac655c2bf1075 0x25ae3048d0312d6)))) (q (q (q (w 0x20ec12d8cc51139 0xa8414f8823199e 0x90c45385e5182a 0x15d44b5865b1126) (w 0x27ec655496b8aee 0x239a4b5c96b116a 0xb6465a87770d92 0x1ca43918b7e982b)) (q (w 0x13dc3af87650ece 0x16ec17888dc96ff 0x1ca4397873b0ee6 0x333e30785970afa) (w 0x2ecc681c0d10905 0x15944114d058802 0x32bc3664d0792d6 0x1ecc03680e51486))) (q (q (w 0x5640af87910fa6 0xa12684c14f02c2 0x342e06b82af17a2 0x21d46858cc51075) (w 0x96c0eb8201082e 0x22742ac88a71a0e 0x1eca685c96b0abe 0x2834162818d1496)) (q (w 0x15f427b825b0382 0x14f445a82bf1076 0x22742ac88a71a0e 0x1f7a686c96b0abe) (w 0x22e412d8ce31716 0x22146848d0d148a 0x157c453889d1a16 0x2e2e683896b0ab2))))))) (q (q (q (q (q (q (w 0x34262c0857f1289 0x29142f58cab1169 0x32ae5c5889305de 0x2e2e5c58bad1125) (w 0x2e2c45a8ccf0fbd 0x341c4b5853d114e 0x25aa5c5ccab1172 0x157c44e8b8b0ab2)) (q (w 0x294c41d4b8b92d6 0x2e2c2ff8601053e 0x9c414945ff92d6 0x64c187850292d7) (w 0x70c196824694a7 0x2e2e1698b1a8387 0x15cc2bc85f115b9 0x1ab40df866a9957))) (q (q (w 0x342e12d85c09a0f 0x343630884250c55 0x336a687c1c10531 0x183c5094cdb88da) (w 0x344e47e88c69a23 0x19aa68ac2531289 0x1a3434e4d17807e 0x34661bd85c08d3b)) (q (w 0x160c315837b0b71 0x1d543a0874f0ec2 0x72634e81c89a37 0xb4e16d82d30d61) (w 0x331a16dca3911b9 0x15cc2bc86390832 0x22d42f885ff1162 0x1a763ac85fa8ae7)))) (q (q (q (w 0x33ba51ccb5d1845 0x2abc65d4cc799b6 0x208c0bb806b0536 0x22c44e5825b0f22) (w 0x1f4c0a882f70bfe 0x17ec3ac86d901ce 0x22c416c8573110a 0x22d465587b30bfe)) (q (w 0x160c68c862a8ae7 0x21642b482b7162a 0x1d8416187550e82 0x183c320859f0e9e) (w 0x22c42fd874d11d2 0x10fc27747918bfe 0x19743c885b50c56 0x1d3c3b086250c7a))) (q (q (w 0x1d34474860f0c82 0x12142ff88b10bf6 0x27fc51a87d302da 0x22c42fd874d11d2) (w 0x16d62b982d90bfe 0x6fc33582c30d59 0x9cc13888590ad2 0xb6414c8233052a)) (q (w 0x3a407186cd0032 0x208c14d877c8ad3 0x38c66886cd0ad2 0x19043ac86c901d2) (w 0x1d34474860f05b2 0x17fc45885730bf6 0x33d22b4c5b5110a 0x15cc2b485b582e6))))) (q (q (q (q (w 0x17fc67e88b08ad3 0x1b362ff8cfe8ae7 0x1d643bec6c9190d 0x229a3d9c5fb0f23) (w 0x1ecc41d48599592 0x17fc45888930ad2 0x22c432b8cc68ad3 0x11bc67a4ac98bfe)) (q (w 0x14ec29a83470806 0xa62655c5770aea 0x229c0e089d719f2 0x334c2ba85791956) (w 0x81c41186cd10ea 0x17ec3ac86c90ae6 0x17fc4588ac9116a 0x81e44985691172))) (q (q (w 0x16d4103829b13ed 0x224c56488b50ae6 0x1d62103c5691172 0x9bc2fd85739006) (w 0x26f42ff88b10b6b 0x1f4c25a85750af2 0x17ec3ac86c90fda 0x224c13785ff1162)) (q (w 0x81c41d85691172 0x15e607382ea840f 0x22e4103820b1109 0x22c2103c8930ad2) (w 0x82e10385ff0aa2 0x81c2ff85451161 0x22746648cee8ad3 0x208c2ff88b10a96)))) (q (q (q (w 0x2212105c2070416 0x15dc2ba820b161e 0x81c29e8569114e 0x82e2e18526840f) (w 0x81a2b4c5971426 0x1b362ff88b10836 0x8be11782370a4d 0x33ea3e9c1bf0cdd)) (q (w 0x81c2ff88b101ae 0x6e40e088589127 0x273a42cc5770aea 0x29842fb82931746) (w 0x80420e887510b2 0x17fc4588823040e 0x1d643648ce31126 0x17ec41d86cd110a))) (q (q (w 0x3382100c5ff1162 0x221444982850342 0x20ec100829b0d9a 0x8046658cfa8403) (w 0x80610385ff1162 0x22c2366c16118b9 0x208e10385ff083a 0x81a41dc0bd0cd5)) (q (w 0x2c3c2ff88b119e2 0x208c43a8cb7114e 0x17fc45882010a7a 0x1ac2100c5750aee) (w 0x15d63578207831e 0xcc401f804103c5 0xe941cd85be8aef 0x17fe32b8ab4874b)))))) (q (q (q (q (q (w 0x29a222ec36508b9 0x9c435841d983b2 0x216612d8ac49047 0x21d619581bd1289) (w 0x18dc585857b1631 0x6c01081e4910b 0x5b40bb877a8037 0xb8630b82e08043)) (q (w 0x1622449c59f0c89 0x11d43d643838706 0xacc4cd4589911a 0xd8c22e489d8576) (w 0xa4c154874686c7 0x11762e3862a8553 0x1e62453c61b15c9 0xe042e048b182da))) (q (q (w 0x22d60178bca8703 0xe041b348b98a2e 0x70429543819576 0x40e08180a68a57) (w 0x6ba4cdc5d70a1d 0x80410649cf8b1a 0x2676100899c841b 0x2a545c2011515)) (q (w 0x804008400b8402 0x5610080148023 0x2ba2416c2011059 0x80458f4ac98402) (w 0x2c2e1008c2e95d3 0x98a587c2011655 0x80459c42638402 0x23be10088ee963f)))) (q (q (q (w 0xaa2100c2011371 0x85c0cc42a984e2 0x26e6070870c842f 0x2c3a44b2b97a6) (w 0x2e8e16a86b09673 0x18e41c98c890b21 0x5438643938276 0xf24585800b1797)) (q (w 0x17c41c94c2f879e 0x19bc10343938c32 0xf3c1e48ae4840f 0x5400887369913) (w 0x1bc1ac4cab8016 0x32ee2ae8356996f 0x54663c0111671 0x2c00a86ee9993))) (q (q (w 0x334627b85009997 0x2172669c2e90419 0x1d401c4cdb84ea 0x31de2ab8c7699c3) (w 0x2f2e00580111795 0x338e15982bb0d61 0x27da677c2c50f3d 0x6141454cf182e6)) (q (w 0x1e42c84cf58312 0x33e609d863900ee 0x22c64ae88b10f55 0x25760b2816b0ef1) (w 0x25743cc81710ef5 0x25543cf495d878a 0x33ee056813492ab 0x1d0a67ec65709dd))))) (q (q (q (q (w 0x1e0267fc0c1019a 0x4400b4d19822e 0x1ac268ec00b002a 0x446654d1f8566) (w 0x2f32690ca3d1997 0x167c3204bcd97a6 0x12a42598cc89a47 0x349e2cf85ba9a4b)) (q (w 0x29a2694c0cf19e1 0x14d2695c865199e 0x5f401c4d2d944e 0xd62698c5131a5f) (w 0x244a699c3cf062e 0x30cc0a64d358cb2 0x34e603d81329a6f 0x32ca69dc6551201))) (q (q (w 0x34ac41b4cb38cb6 0x34f60cf89d09a57 0x38469fc0e510c1 0x350e23187e89a83) (w 0x43610686210219 0x18860b68bb51a81 0x34fa6a2c4b30fd1 0x217269fc0c301a6)) (q (w 0xb143da4d4783fe 0x105c44a8d291a93 0x13dc3b58bc89a97 0x213e2ae884e8ed7) (w 0x1dac143857b1579 0x1dae42788a9093e 0xfd43b58a911179 0x34c43087d5087e)))) (q (q (q (w 0x225431082850186 0x1dae20c8071082e 0xc3418783a317f5 0x5041fd86150822) (w 0x1bdc2e686ff0206 0x1dc43ba826d012a 0x2f2414387770ede 0xec0a883db093e)) (q (w 0x40e42788a909ee 0xa1c238882d19b5 0x40c45e86571212 0x34c430876b016a) (w 0x2c416b82850186 0x1f5469487b500e2 0x23e420b88950c42 0x40e20c8d4b1176))) (q (q (w 0x2e021d1c3290821 0x92c2d683ab06d2 0x1245ad81e90aba 0x3bc106804b009a) (w 0x201c206828904ea 0x18f40d0819b00e2 0xf5402480a083d3 0x93412f879302ee)) (q (w 0xcf4404476b80e2 0x219c454484f8aba 0x30c430876b109e 0x18f424f82ed03d2) (w 0x1ed40a882d700e2 0x68427e87d51a52 0x247c23885908ed7 0x1dac45e86571212)))))))))) (q (q (q (q (w 0xfc427e81030336 0x18846a588bb11f2 0x40e20c8417112a 0x297413189d104cd) (w 0x98e0f981f70476 0x227c0d1876b8ac6 0x1c46a588bb0206 0x1daa081c419100e)) (q (w 0x2e7a3b5c1a300e2 0x1d12433c55b0b4e 0x16440bf4a5d8db2 0x165429a4a918f76) (w 0x257c1314abd8c82 0x323408142638346 0x2fee0dc81f28207 0x190257fcaff1a4d))) (q (q (w 0x23a43a385270522 0x165c5f4871f0e52 0x8442dd429189ee 0x183c2be82909a97) (w 0x9c45d48b1a8523 0x171c32046178c2e 0x1b244748ba9852a 0x353e58584ec9a9b)) (q (w 0x2e3c1b48327119d 0xcf429c823f180e 0x233e02f81cf12f6 0xa1413a819b0419) (w 0x1b04555497b8512 0x166c0e28526980f 0x32f62c18cbc9aa3 0x1d226a9c65b1225)))) (q (q (w 0x6345fd4d5581c2 0x118c239801497f7 0x35662e18ae09aaf 0x20dc6958bfb0521) (w 0x290c65787488523 0x34ae54c8bfb82e6 0xf6c41a82910fde 0x34d4420856500e2)) (w 0x148c419107a 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1769950938648330244),(3,14362591365),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(13,10920940892388331790341),(16,123705862897680),(22,990879889489084549),(26,7342691439533838475398),(57,673463562728653939856134774792),(74,3547423),(79,62871780364728738858016908),(83,15827675737901775355923),(88,67),(99,1098979476296147091),(109,1153045214363123867),(119,963869838073380998),(129,55617266184794243016089685),(130,2150128559605231334346751075393563),(134,77075699505508196780597405),(137,9224371956933029240979),(138,140754200461493),(139,1013431976714305681),(141,1013431976714674336),(142,125908847075509),(146,38388006913694296952791069),(149,837758051981418645),(150,9002970482455380140180),(162,140754468937960),(169,1148545463832297679),(171,122060489285767),(183,1121530463137497257),(189,37480611379034499618013212),(190,16913375373),(191,140204713124076),(192,1121517267924459668),(193,99515802632276),(202,11363649242107861958661),(203,10773132750418941878276),(204,10773348927599370608644),(215,810742502202318980),(216,206716307038309),(217,1026915284316102788),(218,1026919682362613892),(219,1026919682631049348),(225,108203325431501441642864647),(228,262474118076930293647676858374),(232,95668787273862),(233,126455112851590),(234,126455515504774),(236,886398317425758372751909134373),(244,185597922344271568863870996908971814915892804343234647),(252,9335088447423123341340),(256,1040433780048076967),(259,17614319630945720442027993338986151940),(261,13208422760010325221414),(262,102266259734690),(267,10773389486384832880644),(276,886461786031288140784453672992),(277,1720545490481061935),(278,62871706577752443885592712),(279,13208337187768711503919),(280,170427658133519),(282,120960574922900),(284,128452426897000134244352014),(289,9187550532977523703905),(291,13208413748962578186278),(295,1819512527466668073),(296,38387896264764402096791593),(305,76473118411300978417803400),(308,11879645328),(309,1144037465621446814),(316,9335151503865355395219),(317,102266662445202),(322,101167217803412),(327,828761848581095557),(328,37887561877647266358068992872962236468),(340,15238406774650147659814),(341,1153060609204125915),(342,125908847091925),(343,117111143202997),(358,13208337187768711561257),(361,1819524075560099884),(365,945894393560854487196821405758),(368,1720444882952609823),(374,17047216286),(375,1148554810553540792),(380,80273342496835),(383,1044962122311188648),(384,1044962121103302792),(385,887298196832829572),(386,896305396087570564),(387,950348591616016516),(388,124804368744580),(392,1459212464192790532),(403,1026937276964839556),(407,1468220762757849094),(408,1468229558850871302),(416,8560329705974398263431),(417,1035945575865442438),(433,12839492374438441771036),(435,15053020595190753755202),(437,923326993851793540),(439,932334193106534532),(441,986377388634980484),(442,119860593524899),(448,67798091974239577311694488451628417072),(449,13429788191944442880044),(457,631425893006340754539971584148),(460,1468229559052197894),(465,1540340480276619346),(466,1657381843852976176),(475,197370860421158),(503,981902380739747986),(505,1148541614467727558),(513,120960574849172),(516,633901773675247879289155526804),(517,1130537661654278292),(521,1657385142991847465),(533,126941712488478997090025498),(541,139102516822173),(557,2150173130585465956269840052797468),(558,1711436585126035507),(576,8265136760400524206236),(587,122407650373614628820762655),(610,125906229469331),(612,1612349146651205673),(624,9335178535359395651745),(637,15436906723),(649,1062977070777794724),(652,1071984270166614182),(661,13208364209916567142441),(662,1004416529646256264),(663,1121523314164293758),(664,1098996520874180756),(692,115465624213968196417077286),(695,1603340298196131876),(697,25300549682),(698,17614319690372888063741565640026431525),(699,807226369962101599172454383657),(700,118210319302830),(708,9335079443514820132892),(712,130307430383788),(713,138554371571884),(721,13503584176538181550126),(726,139654017630414),(727,139654017630382),(728,131407076245678),(729,139654017433774),(730,66527433310261),(742,1878068121400131634),(767,1148557008301703358),(770,125908847075538),(773,6641386378866373066792),(779,4685968444562810060859),(782,139102651064477),(784,9150598471643313725560),(785,1144052860663316666),(787,107599010185720359486767172),(795,140754468831452),(797,1148536116574019782),(799,13909417055807135875151),(808,1153061706366836926),(818,2435051291319650533380),(819,3481897),(820,1751958533056086060),(821,1787965337157812228),(822,9187541525778134745284),(823,1823994134176776196),(824,25994783133581884581265412),(825,9408938480160462225586),(826,34088417525780),(827,1153060607123661005),(828,1044961022799683748),(829,11843296141262402748433),(830,486445391383273513),(831,14093884489945752133694),(832,3318025),(833,3350793),(834,9998612718994336612418),(836,3318031),(837,3481873),(838,1769972931565568044),(840,3318043),(841,3468267136524231106586),(842,1720444885033402430),(843,3318049),(845,1319612968828518444),(846,28992020584),(849,3449129),(850,9408965508355296051359),(851,3547433),(852,14352044320389790793794),(853,14499618272979467206722),(854,1783483730447679532),(855,14942340130748496445506),(856,1819512527466643500),(857,1842030525603495980),(858,3252551),(860,711649014467035166),(861,1616862093402497118),(862,115154169283443240294711316),(863,2548009),(865,3137847),(868,3547447),(869,13208337187768912887849),(870,1441205211233591313),(876,3547457),(877,86871888601118),(878,1747442840008957956),(879,3318085),(881,3318087),(882,3318105),(884,3318109),(885,139104932913336),(886,80273342496875),(887,756685010740740136),(891,3416405),(893,3383639),(894,1121523315976626344),(895,3449175),(896,3514711),(897,125908377288852),(898,1026900988382969956),(900,954843394345042004),(901,14765695109),(902,1134987379439861884),(903,1143994578694602878),(908,3514721),(909,963850593599782998),(912,3416421),(913,3449189),(914,3481957),(916,3383655),(918,3449191),(919,3481959),(921,307042076661112988414421516332),(923,1035908187637710950),(924,1652879341253935148),(928,3481969),(929,1008886589873487968),(931,1860053722890649650),(932,810728206269186100),(933,657604719426961424),(936,1697916440126554160),(937,1914090322020401200),(941,12081062043),(942,9445872477612233072813),(944,3416445),(945,881506399244266231986032812052),(949,9335083926778918805666),(950,38387453524886736060530736),(958,29059178549),(959,107598382910851808959569961),(962,1121523316177952936),(963,4686017987454964072479),(968,25301082165),(973,108210298332288151586324518),(977,17181909173),(978,9335065928322052685958),(985,69827109388341),(989,1148557009912496333),(990,14429487134),(993,108209781791927237704228900),(994,8859074590),(1001,14942159959822749024260),(1005,127556637982853),(1007,1612358492500041769),(1009,70126147096801536703266948),(1010,16912711733),(1012,1117012568181407864),(1013,1612358492500041798),(1014,20804157471),(1015,8523422683936004055175),(1017,114861087508177387602452557),(1019,8117526758669507674244),(1021,37783433336941040001228877),(1023,9002961468658854166676),(1025,29058646066),(1026,572017632325533727),(1028,8560316187477793742984),(1030,1035953266741813289),(1034,25703202866),(1041,1819512526996881452),(1046,1148541615004549255),(1053,119989023840511190087385094),(1058,1153060609204125907),(1060,1153060607593455764),(1062,1153060607929000084),(1063,69823878752898486130245767),(1064,123314344747336099095494722),(1066,170432825565215),(1067,15369674899),(1068,202317321011241),(1069,959359089606967336),(1070,9445881522747390509214),(1072,1116972980930379896),(1074,1035926878865449012),(1075,9408961000907847622825),(1076,20804182047),(1082,144296839210555928168030771995941166981159),(1090,7221171720672784258876600706965572),(1097,1720444882952634415),(1102,402911936814960925253049617778424743608324),(1107,9372085538152712339582),(1112,88517128732700),(1114,98967322140813),(1116,604186074244249544311061151885),(1120,123159665344633),(1121,76473782579684614331105333),(1122,1153058410180960485),(1123,1720444885033271358),(1124,1720444885033271327),(1125,6383316631413488566420),(1126,9187307307807158878344),(1127,5152306513329631457036888829911172),(1128,15348254076461151551536),(1129,3023205),(1130,108313439240333),(1131,13209264929842041241638),(1132,3383607),(1133,107598235332395619655786537),(1134,1720444884832018494),(1135,1153061708313116883),(1136,1720545490481430590),(1137,188574767759422),(1138,8302039248048467902494),(1139,20804255797),(1140,3383679),(1141,3137917),(1142,116557091602462),(1143,981897982156251301),(1144,117112082702469),(1145,138003004956805),(1146,3121521),(1147,37783433363966486458892368),(1148,134702322122872),(1149,13208364209916567396422),(1150,25703686248),(1151,9003002016998620569748),(1152,1153061709319930076),(1153,140754200363221),(1154,67706634867760089721995304),(1155,101712879058984),(1156,1148557009576796380),(1157,140204713124072),(1158,73752739705359132359704672),(1159,13577348634285194215472),(1160,2548021),(1161,140754199969961),(1162,9003074083391570215081),(1163,1044962122311327910),(1164,1153045214430617760),(1165,140754468937912),(1166,139102516822221),(1167,1153061709319930092),(1168,120960574963893),(1169,210015244730462),(1170,4685968442362444513312),(1171,8412724170455587283040),(1172,2629943),(1173,106389051217826614903808017),(1174,81919253839900),(1175,169328347742228),(1176,959359089606295592),(1177,756686656652083240),(1178,1724939137671037008),(1179,136905640345652),(1180,136905573728425),(1181,1116974629257904180),(1182,139104663568468),(1183,1134989028035821620),(1184,139104663273524),(1185,1143996227424780340),(1186,262470492037476332793191841836),(1187,139104663568436),(1188,1333121018595975206),(1189,117110337872019),(1190,1153060607123431581),(1191,8744783632610385698964),(1192,963872030854643752),(1193,1139527817807241364),(1194,756693250768879644),(1195,127557107761288),(1196,3416373),(1197,210560637861920),(1198,725132871756660764),(1199,1044936279962443912),(1200,140754468700269),(1201,3449209),(1202,21542936680),(1203,544992733677617184),(1204,9445881518349948297423),(1205,170428463538214),(1206,1144051206965936168),(1207,1720444882952871998),(1208,9335052421375286984858),(1209,1153061707440586911),(1210,1008908029410410536),(1211,120960709206197),(1212,38388006954236044078727216),(1213,73751264213558706180472980),(1214,9445872513899069612189),(1215,3121529),(1216,117111746961556),(1217,1441221706256875551),(1218,117658213859381),(1219,72574277697569),(1220,1121512867863625780),(1221,138552827101237),(1222,170432825540646),(1223,138552692867125),(1224,1153061709319880926),(1225,4612231011163683127332),(1226,828755250907422853),(1227,14610321265866765189166),(1228,1148557009174143198),(1229,9261364533069216522436),(1230,76171329691790631067287748),(1231,1139531116677685405),(1232,1044962122310926471),(1233,76473561146694288360972484),(1234,108207347366681900420472928),(1235,170428463489062),(1236,1153045214430232721),(1237,1711437685778645084),(1238,170432825565222),(1239,9335151503865624019122),(1240,1121489226619396244),(1241,175926021529632),(1242,14020088513049064480837),(1243,238048428572710),(1244,1134994526265442428),(1245,3547445),(1246,1148555359906676799),(1247,940942028867007175288410570820),(1248,13614134027244725207072),(1249,9482747975546707083364),(1250,1130537659036631188),(1251,9408830389920510238877),(1252,2924841),(1253,544992733677486097),(1254,8117288054694178070661),(1255,76473302878739515617616004),(1256,9335097462319832473764),(1257,1720444882952634419),(1258,4686017987458051325990),(1259,20804059167),(1260,1153061709319880894),(1261,8560320698775009263749),(1262,8117288055794293702803),(1263,9371909852130196578344),(1264,936835043887792261),(1265,136904768659640),(1266,257522057164172478927826354196),(1267,8117553768722198667412),(1268,1134986279256465449),(1269,1135044007711178792),(1270,140754200363177),(1271,170427859386399),(1272,1720444884831887391),(1273,1711436586065633372),(1274,136904768659625),(1275,101166412464276),(1276,136900540366996),(1277,16712007861),(1278,38388006945228844958466096),(1279,210015244755038),(1280,1720444885033295959),(1281,139654889193525),(1282,34088081997856),(1283,120960574455877),(1284,16711983288),(1285,1044962122310951047),(1286,267426484283635801780595769380),(1287,73753182891127249520853140),(1288,1026919679208005684),(1289,1720444884832018526),(1290,3137895),(1291,140754200207544),(1292,1121523316177813670),(1293,1026940575633997924),(1294,1013428127752904902),(1295,123709756727494),(1296,139652406214782),(1297,9003038031501988372648),(1298,101167217672229),(1299,139654017376430),(1300,8117346605888185802900),(1301,136905574113464),(1302,1148557009174143191),(1303,33249445004553216239992870),(1304,7859141737249454235781),(1305,9002839869819446362245),(1306,1720444885033213983),(1307,1607845547359404080),(1308,69827109388382),(1309,1153045214430601376),(1310,1153060607928934560),(1311,1153060609606975597),(1312,9445746396066401747101),(1313,101165808459909),(1314,140204713124024),(1315,9372081014208897974367),(1316,136904701681848),(1317,101167217803421),(1318,114362497957957),(1319,9445746397715132317841),(1320,12819169447),(1321,107598235323386772274356229),(1322,1035944471051493460),(1323,1044962122310688903),(1324,117112082825397),(1325,37783433354957087375491120),(1326,3023169),(1327,1022418282630906004),(1328,118211795779765),(1329,38388006945228844220153904),(1330,8449437547608159715461),(1331,1153045214563803169),(1332,13208364209916567396390),(1333,1044962121102721159),(1334,13577375654783514107952),(1335,1148555358832025663),(1336,8117310574342186369157),(1337,20804059155),(1338,8781650092015765151889),(1339,1153045214430232671),(1340,9002970490149545255045),(1341,138549069578270),(1342,126454307201126),(1343,138553901416550),(1344,1098994319904645268),(1345,1139548161054572653),(1346,238057085599776),(1347,4686035992507624718367),(1348,9261364533069014925476),(1349,77380661294708645384437919),(1350,14093884498192089202719),(1351,125355601207437),(1352,9408979025203170148524),(1353,1144039658134380649),(1354,1135032458745421929),(1355,1026937271394050132),(1356,98966516506676),(1357,12080873597),(1358,7859263343234412232836),(1359,14315123789751604518916),(1360,11400574283493642354724),(1361,1153060608667197597),(1362,9003002017000365129797),(1363,11843278096073809510436),(1364,210015244501051),(1365,20805214270),(1366,1121530459782004869),(1367,828761847977091205),(1368,126035128867289459990429732),(1369,130307430383781),(1370,1153061709319749822),(1371,117110337872050),(1372,1720444883154198590),(1373,15053020599039849799746),(1374,945856316234981845352651374654),(1375,42041784839208411000856598761012625553),(1376,13577299091390624038989),(1377,13208364209916567396393),(1378,202317321011248),(1379,1148557009912447198),(1380,65893984233300869403254917),(1381,20804255763),(1382,136354743525417),(1383,1153061709319929965),(1384,130307430523052),(1385,77078171589914098054824056),(1386,1720444884026662943),(1387,936862535100989575),(1388,9003002017000365400221),(1389,1139527817807437981),(1390,9335178535360133865629),(1391,140202162667727),(1392,484579704875981214396874133141171615416356),(1393,262472305868950137102397882384),(1394,1144034165945630846),(1395,7637744768020833730696),(1396,8043748802220791185540),(1397,127008694296791),(1398,968383331761438748),(1399,68916594074382001775976583),(1400,127557309071529),(1401,1139534415078768836),(1402,194072325898302),(1403,13134644787616139747396),(1404,9371954918370355814558),(1405,126035128849273411945013284),(1406,208915598762076),(1407,115465993148859566548385839),(1408,1720444884026613847),(1409,30830486412040401280090116),(1410,13134568226422474448964),(1411,47525377332660032134062993429921660934),(1412,13134550210374026240036),(1413,123709689569415),(1414,134702322122836),(1415,76473561164703735578198178),(1416,9445872513900345000045),(1417,108312969494662),(1418,2576128491667288936085707345477676),(1419,77078319285482020820205758),(1420,13134824933800324931652),(1421,1720444884026376251),(1422,623995532539951397781544075412),(1423,1013429776952729733),(1424,107598235323386771133505541),(1425,981902380337037398),(1426,31434358922440823179313160),(1427,25300549670),(1428,9335169515514481582200),(1429,76169115758204124608364668),(1430,314470019275912684102266372134),(1431,9335183041156771053688),(1432,1612345298226110505),(1433,127008492937429),(1434,1720506457818873950),(1435,1044962121573073032),(1436,65894058146388948185825332),(1437,77380661366798129219485894),(1438,2941239),(1439,122408425186410819356295234),(1440,10957834409676634619940),(1441,1860056471401119782),(1442,1116979029250982008),(1443,134152768102563),(1444,21542453298),(1445,267426484136043858984283013152),(1446,118211795656837),(1447,127557107327109),(1448,1711436585126035547),(1449,118211594543263),(1450,1098981125563646100),(1451,1044949476047986823),(1452,1044948926292172936),(1453,8560316187477793636484),(1454,27717001310),(1455,8560329705973257404550),(1456,8560298179126598172808),(1457,130857387729111),(1458,1044957722989609096),(1459,127557309087877),(1460,70126110207823587592159364),(1461,572010485298626591),(1462,463904849701183520),(1463,463897152649953311),(1464,10920940922625371480100),(1465,131407076245695),(1466,9445881522747927675086),(1467,114362498449543),(1468,26390829465631),(1469,112713230590085),(1470,24092590118),(1471,115154243088435586265817129),(1472,68916594074382001775902852),(1473,29059604542),(1474,1720444885033402462),(1475,4685968442361504858143),(1476,262463237744553761983627837444),(1477,210015244632123),(1478,73752629416747993952305316),(1479,139654017458350),(1480,14646949005897947717636),(1481,1468220762757849127),(1482,170431214927919),(1483,170431214927879),(1484,13208337187768711651407),(1485,140202431144134),(1486,75264413966151874183225470),(1487,9408961004756541432034),(1488,119859250970779),(1489,1819512527802286124),(1490,1153045214564835488),(1491,1153045213557817503),(1492,1720545490481561662),(1493,9445881521098660233422),(1494,139104932864184),(1495,101165808386193),(1496,1035950524204638342),(1497,1121513419298078868),(1498,101167217770629),(1499,92369648123944),(1500,619043772456596853526675996818),(1501,1139534415078654100),(1502,210021687222394),(1503,13135149190774271000644),(1504,1026913082138239016),(1505,16980582569),(1506,13577290084191100600337),(1507,950348591616041092),(1508,1720444883556876350),(1509,1135026966690889852),(1510,55617266180320333894156328),(1511,7637744759774295195784),(1512,1049447026616762533),(1513,101165808386183),(1514,4685936921015491215398),(1515,756691059061342248),(1516,1121526065091354820),(1517,8117526753722108256404),(1518,7859128219301800099880),(1519,1121527164602982497),(1520,1098999269787607236),(1521,1099004217925476562),(1522,1153060608667295957),(1523,1616862093402554430),(1524,1603340847884836900),(1525,14093884489946423287870),(1526,1008926177124515936),(1527,9224493560170953719986),(1528,9002898418264070848646),(1529,1098999269653364869),(1530,1153045214564941983),(1531,981901280825409620),(1532,1121517267790217349),(1533,68008866565876269909590068),(1534,125906229469332),(1535,572010482211487775),(1536,136901345820820),(1537,954849442665644116),(1538,9003056068993060470917),(1539,27918753854),(1540,1148544913002610895),(1541,9003056068993060610181),(1542,13208364209916566986790),(1543,9445746397716004937877),(1544,139102516387973),(1545,120960574529669),(1546,69827377815605),(1547,25233924199),(1548,114362498449541),(1549,1013431976714281105),(1550,604186074354943536044875022504),(1551,8117490718327281188997),(1552,1139534415481462938),(1553,27649843304),(1554,1013431976714690720),(1555,1013430876867518624),(1556,11363649242107862130708),(1557,8302034753246813479069),(1558,1044962121103302852),(1559,1135030815786934396),(1560,1031438677165801605),(1561,16040902799),(1562,995408230879887496),(1563,139102651064525),(1564,1148557009912316094),(1565,1044962121572974728),(1566,1139548160517644445),(1567,8560316187478465282246),(1568,1139534415078768788),(1569,1121513419297685637),(1570,9002970490153370960005),(1571,1067480668794552456),(1572,16712106153),(1573,34088216240160),(1574,19932323944),(1575,140754200461543),(1576,140752589545631),(1577,1098995421161300116),(1578,8560118009301034123397),(1579,25234841721),(1580,197370861019174),(1581,136904701288617),(1582,1441185968370745361),(1583,1121523315238346888),(1584,140754200461541),(1585,17181909221),(1586,9002979490204390695060),(1587,1148554810553598177),(1588,122060220809351),(1589,25233924137),(1590,175928370397215),(1591,136903493353641),(1592,122060220833927),(1593,73753035317191154398240964),(1594,113945870671143168243367972),(1595,9003051565391419875492),(1596,1878068121400131637),(1597,125908511531156),(1598,1153045214564941981),(1599,20804788274),(1600,16711999669),(1601,140754200354951),(1602,9445746397716004724893),(1603,20804788277),(1604,1144038015041675390),(1605,170431214854175),(1606,16711590057),(1607,633902378359523121837267746975),(1608,16711852201),(1609,1098999269652856979),(1610,8117490718327281189009),(1611,117110136447136),(1612,8302025739450421870751),(1613,1044962122512277639),(1614,117110337872032),(1615,125908376780947),(1616,1400686560898859058),(1617,175926021455889),(1618,136904768659637),(1619,20871848040),(1620,15906668685),(1621,1035947774888738918),(1622,127557309087913),(1623,101165808377992),(1624,1396172513494868009),(1625,9335178538109449805981),(1626,1720444885033345086),(1627,936857587298934929),(1628,4686036001307274756144),(1629,1040445876421034153),(1630,309517956961044677848063229998),(1631,140754200338616),(1632,10920940922625371480072),(1633,1337625720956297257),(1634,463926290513526825),(1635,8043708269822869651508),(1636,981897982156111924),(1637,981897982156013608),(1638,9003074085041039228965),(1639,13245334270802591015013),(1640,13134568226422474448932),(1641,9408699767386824523935),(1642,4686017987454964064285),(1643,28253823080),(1644,572010484828864543),(1645,77380661434346622716108958),(1646,1139534415213011140),(1647,126458200178887),(1648,59243416400319521383055493),(1649,222108462784558),(1650,2251609940426824538008949281472556),(1651,1603338648727339053),(1652,224857241853998),(1653,8560118012049813192837),(1654,127557309087889),(1655,92369446740008),(1656,1013411082570801300),(1657,127557308653639),(1658,1098979476296196244),(1659,1711436585126027349),(1660,5132068673496403010065984839123089),(1661,990879889489035411),(1662,9408979012007554154656),(1663,1008892638194090080),(1664,207266465505321),(1665,76170591772482038597779605),(1666,5111783788012525185950839473799364),(1667,2150098843603384418182525842767876),(1668,269902968825080357342314709038),(1669,1657384043480219689),(1670,1711436585126060123),(1671,170431215026217),(1672,1720444885033345118),(1673,4686036011203080994878),(1674,262470492037476332793191866412),(1675,14647034586384019038212),(1676,68010268698575905854128144),(1677,13909408048608015351885),(1678,981897982155915292),(1679,1819512527131099180),(1680,633901772974222057192690024488),(1681,1720444884831682607),(1682,8302039248048468779060),(1683,13577375654783513657391),(1684,1013411083376205981),(1685,68008866565864724903206964),(1686,76775349875234925918404774),(1687,76171071275208273185276037),(1688,623991905946860888497117528197),(1689,1013422629388877957),(1690,1148554809278136489),(1691,72241804224151581202047130),(1692,6383294111765882896517),(1693,1148557009912496348),(1694,9335097462319832473769),(1695,1116992224061726840),(1696,136350113235064),(1697,74961702846348959168045176),(1698,74961702855362755492569208),(1699,9445881522747390402718),(1700,136349911851128),(1701,13577299093589848334373),(1702,1950285696326287422),(1703,8302034753247484575879),(1704,1612345848116297775),(1705,1139547610023395497),(1706,810735353094766644),(1707,1013431426018943123),(1708,484582529526044505097337471571690489495588)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752835,get4 s2752835 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752835 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x93424f83bd0ed9 0x1340fa87c106be 0x1c45fd804b01ca 0xa4452488651536) (w 0x159469a884105b2 0x20f420b88330c16 0x40e0eb84190206 0x17042dd839d15c5)) (q (w 0x17041ce85ba8523 0x1ee03d803895c7 0x194a69ac25305ed 0x11d464245ab8b56) (w 0x106448381029ab7 0x16944cc410383ae 0x350e2398d429abb 0x357e25384b10fd1))) (q (q (w 0x331e2318d57198d 0x11c46644d6188e6 0x94c6934d6388c2 0x26e607289b89acb) (w 0xd741b083a70685 0x35a61e787e89acf 0x4bc0878d4f10c1 0x2ae055816d019a)) (q (w 0x4be07280e10e1d 0x7cc11dc23b03a9 0x16744a24d4f83ee 0x35b61d983589ad7) (w 0x35be22a84471289 0x1fa234bc6970d61 0x12d46424d71894e 0x323e25a8c8e9ae7)))) (q (q (q (w 0x190a489c2a11225 0xf142df4d758b86 0x35e60b08ca29aef 0x2a64dc5631935) (w 0x13b41e483cf13ce 0x2ec3da8d4108ea 0x17024f3c16d016a 0x11c43f44d7b8e82)) (q (w 0x11843f44d7d88c2 0x35fe51e84ef174e 0x1fa26c0ca3d1129 0x2f126c1cba70952) (w 0xb445d14d8584be 0x361e2d289909747 0x35fe44a816d1afd 0x360a6c4c2dd1791))) (q (q (w 0x22540b68d7f1b02 0x360e2c6891e9aff 0x162c18a899b0c61 0x2ec3dc499b8bda) (w 0x1d6c0858bb89b17 0x2cd659a82429773 0xa0435b87290f85 0x363613781911986)) (q (w 0x32c26c7c3350a6d 0xaa26c8c6c905b2 0xed455a42a991b2 0x1d8a1dac6190c9a) (w 0x360c545464d92c2 0x27123b1cab505d2 0x18bc09d4961951e 0xbe28a850f005e))))) (q (q (q (q (w 0x35624e2c44f0f69 0x1914321859f0b3a 0x3340174a8b85c2 0x1452017c5ed063a) (w 0x273e2f6850f139e 0x2182547c05d10c1 0x233e06980c3119e 0x22325e0c5511781)) (q (w 0x1c44af4d598a96 0x360e2a8881092bf 0x31da6c9c551103d 0x2d6a63bc31d034a) (w 0x1cbc3e14d958652 0x1f0e0c886c50cce 0x15a639488e90ad1 0x1fa2696cd2d0a6d))) (q (q (w 0x17b444f4d978792 0x366e2a2889a9b33 0x213a4d1c3151345 0x19c547405f80be) (w 0x2a3e3e18cb0909f 0x150c6684d9d85b2 0x367e0b0805699a3 0x368630d84690c71)) (q (w 0x14e2669c2e719a5 0x24226d1c5950372 0x24644534da588ea 0x36443bb8bc8914f) (w 0x246430d8caa9b23 0x369e0b98635147a 0x22b26d4c5b113b1 0x229a6d5c4751202)))) (q (q (q (w 0x11d40b98635147a 0x369e23a8da6914f 0x332a51bca3717d1 0x356c51e89190952) (w 0x323a6adc47502d2 0x8f41324c8f82da 0x269a6d6c0a30136 0xb540dd89490d7e)) (q (w 0x269e2cf8d6a8d7f 0xbda6b5c5e518c1 0x1b3c0ef80830122 0x1b1446c86670472) (w 0x1a1c2cf81bb135a 0x96c337866b19c6 0x25cc42e408385b2 0x7fc6b183c90962))) (q (q (w 0x17946308a911212 0x1a1e0b984f28123 0x1eba6d4c3b51b51 0x5cc53b4daf857a) (w 0x36c61298ce294ef 0xe52672c59919c9 0xc5423e83d100f2 0x35c42774db38b16)) (q (w 0x1e4c23a89a89ae3 0x53c0a881550f6a 0x9fc44e4db5912a 0x273606689cc913b) (w 0x360431a8919165d 0x2cbe44a817308ea 0xfba6dbc437023d 0x1eea059c0b30872)))))) (q (q (q (q (q (w 0x34460143ef8bca 0x1eee2f388c48873 0x33aa462c54311b5 0x154442c48db8536) (w 0x300e14d8d2890b3 0x32ca675c177022d 0x17d46054d298bca 0x29b62a28a6c9817)) (q (w 0x33026dcc5e90229 0x14fc6674cc18a92 0x19960588664999f 0x29a581c2fd1605) (w 0x179454840a784e6 0x1dae14d876a9523 0x18824bdcb4712f5 0x15ac65e46218536))) (q (q (w 0x34262b58d08997b 0x185a672c56d19c9 0x14fc51b42df85be 0x28de2a38b7e8c2f) (w 0xe0217ec2fd10e9 0x15bc57042fb85f6 0x21d600d889c8703 0x23fa063c5f1018d)) (q (w 0x227606e85f108f6 0x29a570c65b142d 0x2b1417d40a787c2 0x179432d8c4e85f7) (w 0x2dfe14f86ea958b 0x21726ddc6a303c1 0x1cbc29547638ec6 0x28640258b5e90bb)))) (q (q (q (w 0x36f627c8559066a 0xdcc19e804b1431 0x2fb430d84690226 0x2b143fa8db31b7a) (w 0x1ddc2e489b69b7b 0x26de2cb8bc9165a 0x14ca596c4171035 0xf346654dbf874e)) (q (w 0x370e29f888c9b83 0x22322c4c5891211 0x19546b58dc59b1a 0x206c44c890d1066) (w 0x1ee26b5c5e50c4a 0x21044538dc7857a 0x20dc6d58dae9b93 0x1fb415e87989b57))) (q (q (w 0x372e13787c31b4a 0x372c15e8da50f3d 0x18646478dab0122 0x196c2f28ac51b92) (w 0x51632d8144991f 0x16226d2c55f1145 0x17942af8835057a 0x35ac64781451b4a)) (q (w 0x23646434589882e 0x64413782810d6e 0x35ae24f8d88991f 0x19142ca83a30a65) (w 0x1b243bb86c70e02 0x2ee60878bb89b57 0x10fc4e888d5026d 0xa041fd8dbd031a))))) (q (q (q (q (w 0x36ac4ac86f7090a 0xbc13783db0d82 0x13e42af85e50c06 0x18b466649d18616) (w 0x27444ac8bb90502 0xbc4e78c870d82 0x10341f887cb1162 0x1eac27c826f05b2)) (q (w 0x157c2f28603057a 0x36ac473462d9066 0xf6c27c862d093e 0x18b616c855f1066) (w 0x165c6c8840f0a55 0x32c4362872f0a8e 0x223416c862d111e 0x105c40d8833191e))) (q (q (w 0x27465d38d208c5b 0x5162c481450c59 0x179441b8da71b5d 0x18d25dccac50cb6) (w 0x2742666c61b08c2 0x1b0c6b549d182da 0x27443df8d2191ce 0x196c6668d9d05b2)) (q (w 0x2df426449d18bca 0x21946e4c2d90382 0x2b145dc89d11022 0x180a4e8c5890c5a) (w 0x103c42e4dcb8cb6 0x32c42cb8d910d8a 0xb645dc881d106a 0x27440a2853d0abe)))) (q (q (q (w 0xa620a2c5890c5a 0x2df43ef45898d82 0x217616c862d8382 0x103c14c8b3d0a55) (w 0x151c0e082d9136e 0x22645bf888f0b2e 0x206c20b829f148a 0xa7c5d6852b882e)) (q (w 0x39467f4145828a 0xb6469049b19362 0x2df615e87aa93a3 0x223c4e887cb1362) (w 0xa842f2816f120a 0x105c0a281d70c16 0x5141508d530c4a 0x98c6e181029363))) (q (q (w 0x15940388891111e 0x5bc14e827d1aa6 0x5144d8829d1773 0x35120a2c5e5082e) (w 0x1fc09b49b18952 0x348602e835e80ff 0x2a467c8cf1151 0x2a6a2c3cf0792)) (q (w 0x52c087807d184a 0x11d409d81351a82 0x29d2612c16d019e 0x1b326a9c4c30b4a) (w 0x7826e1c653059e 0x361c3f44dcd8a8e 0x14fc23084711152 0x201c3b5889f1202))))))) (q (q (q (q (q (q (w 0x361e44a86570be2 0xd822d1c7390b45 0x373e3188739871a 0x153452982070701) (w 0x2094647883c840f 0x29321c0c145117a 0x1e4c1fd806d07aa 0x1e4a526c15b0252)) (q (w 0x33c3ea8abf02aa 0x29343da8475184a 0x104417b8329029e 0x2d7447186cf0dea) (w 0x96c20b889507b6 0xe042f884fd104a 0x294e0a288bd05b2 0xfec1468b830df1))) (q (q (w 0x19c1ac830b006e 0x35f469f83351a82 0x17c41ed843f09c6 0x209442e88a905b2) (w 0x294c24f87d51afe 0xe0420b8895117a 0x9c468446f9828a 0xa6414a8d0b0376)) (q (w 0x1b3c36a88d90e82 0x1e4c1de815b05ee 0x1ed437c8ceb09da 0x12543ea816d184a) (w 0x294c242849f0936 0x217c2a6838105b2 0x96c45e8417112a 0x21821c0c145104a)))) (q (q (q (w 0x14e40258b4519f6 0x22a419485950aaa 0x20946c884110c8a 0x1be6521883d117a) (w 0x1be424f8d410fa9 0x1ddc23a81731486 0x1b1c36487b50e02 0xa8c16c8c87057a)) (q (w 0x225437cc3db107a 0xe0444f88bd082e 0xca45264a53828a 0x1b3c37a841105ee) (w 0x1ed416c8b5d11c6 0x105c44a83db184a 0x2c3a37ac145117a 0x36dc03b8507040a))) (q (q (w 0x4ec1ac835f015a 0x1b41ea8ceb026a 0x1ed43c98475019e 0xca40a7815102aa) (w 0x238c367841105ee 0x1bd43ea82dd16ba 0x105c44a880707b6 0x1bd62f68145117a)) (q (w 0x350418e81ad141d 0x35fc2f6862f1a7e 0x51420b849f0faa 0x7740398b14941f) (w 0x15ec14c8d0b0376 0x18e446c868b0e82 0xbdc30d86cf0daa 0xf3c1e4815b0fd2))))) (q (q (q (q (w 0x33ac2768793077a 0x22bc16082b5141e 0x17b4412825b10be 0x30943da816d090a) (w 0x225424f87d505b2 0x3502039c145082e 0x77627c85551816 0x227c52980730de9)) (q (w 0x22f4412825b0702 0xaf43da4073828a 0x1ed2345c1730703 0x283e15e86f5965e) (w 0x2e92526c9191ae1 0x29346be8a538962 0x293644a86571b02 0x5cc3da82bd1079))) (q (q (w 0x22540398abf949a 0xa32587c145082e 0x2cbe0c6828701fa 0x70427b8543141a) (w 0x15ec6be8d5d1152 0x138448f890919b6 0x1e4c12c86570c32 0x7825c1c5f102ee)) (q (w 0x275c3628667165e 0x357445481c10a8e 0x13844848cdb1afa 0x1e4c12c87d50c32) (w 0x138632b85f102ee 0x195c6bf8a4d161e 0x105c44a882500e6 0x365c1b04073828a)))) (q (q (q (w 0x3504018810f00fa 0x2c3e038813b026a 0x1574587805f1689 0x1df63be877680bf) (w 0x103c2928b3d190d 0x165c29f877d1792 0x2d6a597c2d909ee 0x238c2088329000e)) (q (w 0xfc420687d5093e 0x323e45e807107b6 0xaf43da847500bd 0xe3c018832680bf) (w 0x17c6474cdb8146 0x105c44a805f87e2 0x1cc2ae88bd05b2 0x2cbc454868b028a))) (q (q (w 0x22f420b889509fa 0xdca647c145107a 0x14e43f481cf0226 0x18342ca83c909ba) (w 0xca44f8864506be 0x238c36484110eee 0x35043ea849f0fda 0x201c63b84f91346)) (q (w 0xb642b185ed00e2 0x251269fc475117a 0x14741bd8c790c2a 0xe0c1b185bb0b7a) (w 0x8c39a824d07f6 0x1acc0c681f10dd2 0xa040dc8d1f0cde 0x1d044d68acb172a)))))) (q (q (q (q (q (w 0x1dcc36489bb0dee 0x9bc1ed87770ede 0x1fa1b1c59705b2 0x33ac055858b0b1a) (w 0x2f24306848515ba 0x33401d836311ba 0x27443ea8b0f168a 0x1ed423a8d3f1152)) (q (w 0x189415982bb057a 0x1c442f88af07b6 0x22f416c826f0ac6 0x227c2f68073141e) (w 0x105c44a883d191e 0x225441e868b028a 0xa1201dc145082e 0x188417685f103d2))) (q (q (w 0xec1f8876b0536 0x1cc4038417112a 0x233a03fc145117a 0xa6c1f8807f0a7e) (w 0x14f4403876b113e 0x22bc039827d0206 0x2afc01dc03b028a 0x1fe0a28417112a)) (q (w 0x136c26f8dcf0fd1 0x14f46c384b1094e 0x1fc13e85f10206 0xec30c8657149a) (w 0x105c44a807300e2 0xd7201dc145115e 0x77a039c31d0abe 0x36f40df878d00a6)))) (q (q (q (w 0x121424f849b0106 0x2c427c802f1b56 0x53c36286671122 0x20cc46c86cf05ee) (w 0x206c12d889905b2 0xbe2f28c4f0ab2 0x1afc4a487d319c5 0x223c2a3887480ff)) (q (w 0x199c03f888d005e 0x96c64386c504fe 0x20cc40d88910162 0x2e405e87ab1132) (w 0x105c29588330176 0xbda017c03b07b6 0x105c44a407f824e 0x1654264402f805e))) (q (q (w 0x19542f887628107 0x130c17485aa8157 0x154c2d28b9e824f 0x27244a4414589f2) (w 0x157c44681c1118a 0x14ac301890d1066 0x206c2f2865507f2 0xbc31e8417112a)) (q (w 0x2eb2017c03b0c4a 0x333426541df853e 0x229c42e8a1a83d3 0x246451e8da7199a) (w 0x7a213fc47502e6 0x2464562827f1ab6 0x103423a817309de 0x21020f4c5e50cb6))))) (q (q (q (q (w 0x2ec3d7427f9b16 0x2ec3d64363906e 0x21741b143fb906a 0xfec2f2865b189e) (w 0x1e7c05d860a89b7 0x18940f4827f09b6 0x7a601784cd0076 0x9fe2f286191965)) (q (w 0x2ec2bd867d0f3d 0x313c1b1809102fe 0x196c0f4827f07f6 0x77c01d85e5005e) (w 0x196c6314091805e 0x246017809103bf 0x1c844748d750a05 0x24920f4c6a10d3e))) (q (q (w 0x554356827f8b3e 0x79401e86650cd6 0xacc15d81e91292 0x96c0c8849f05ba) (w 0xa8c5218d40807b 0x22f4566803d0faa 0x1ed40b983f9149a 0x20f405d80b9017a)) (q (w 0x22bc01784cd0076 0x24444f882510be 0x4ec4b08adc807b 0x5cc23a85f1129e) (w 0xf4017803b016a 0x227c5c18a4c83d3 0xd8e41284cd1afe 0x170c30a8d0909fd)))) (q (q (q (w 0x23a4390864305c2 0x1b3c368859d0b3e 0x127c16e82f7124a 0x2b3412d8363117a) (w 0xfe46bf87d502a2 0x209442f802f099a 0x7a43da803d113e 0x81a01ec03b0122)) (q (w 0x172413881bf0376 0x126c24a82950532 0x1b4446c872116ba 0x2dc16c807f0d9e) (w 0xf432b88bd04b6 0xec44f81e90f6a 0x209442f88af005e 0x13346bf403d8122))) (q (q (w 0x1bd205bc091005e 0x133401d883d0176 0x24401e85ed005e 0x13342708a4c83d3) (w 0x23a44e987ec840f 0xbdc170c6cf11b2 0x13346da82dd04b6 0x7a410388bd093e)) (q (w 0x209401780b70faa 0x1be401e40b78122 0xbc05b8657117a 0x1d0436241e98122) (w 0x82c46e42079a16 0x165c2a381c106c7 0x1ca447481dd1152 0x96c16c807f0d9e)))))))) (q (q (q (q (q (q (q (w 0x77661287b5104a 0xd645d0850b16a9 0x33ac036843706be 0xca40aa879307aa) (w 0x238c367841105ee 0x11d40b9813516ba 0x1f5416e849f0bda 0x1ed4170807e87f3)) (q (w 0x1f5424f82dd07f2 0x22f412d81e903ba 0x209401e80b70cae 0x2d41ed802f0122) (w 0x5459c402f8076 0xf625884a7105a 0x223c4fc89d11161 0x2ec489865b120a))) (q (q (w 0xa8420b816f0c16 0x75c01d80b50c4a 0x2ee203fc5e5005e 0x179403f829d082e) (w 0x12144f3407f805e 0x22f416c805e8123 0x225448380f9149a 0x1fc01781d7082e)) (q (w 0x2f2404887d480bf 0x1b243bb82d913a2 0x3e452688bd190e 0x241c01d8417112a) (w 0x24601781d700fe 0xd7c1ea88d50275 0x127c208832906ba 0x13e46a08d3d0faa)))) (q (q (q (w 0x157402f85ed18ee 0x1b1c38080911152 0x11d452688bd190e 0x241c05d87b501f2) (w 0x75c01d80b507b6 0x1fc0388417112a 0x3bc144405f805e 0x14f40d08b5b009a)) (q (w 0x251c081876b050a 0x5b43da80bb107a 0x1c402f89f702e6 0x22bc4038417112a) (w 0xec05a802f00fe 0x207a017c3f1081a 0xee406881d0a82 0x326202fc5511035))) (q (q (w 0x1064017407f8792 0x2de19e83048123 0x25ea077c927111d 0x152c6cd41dd8be2) (w 0xa762a587ac83d3 0x20da170c54b0ff1 0x3946aa43f98a8a 0x2564390864c87f7)) (q (w 0xb4c13f86b0886f 0x9fe6d882b30576 0x2f6a26dc65b1205 0x273c111862f0066) (w 0xc6433c86030cda 0x273c0198bba89c3 0x13e42aa83190cf2 0x119423b8cca8a17))))) (q (q (q (q (w 0x3241f389528a3b 0x16ae01984028a57 0xbda305c5ef1201 0x11c45fb46219b62) (w 0x155433c464d88c2 0x11dc3f4466589f2 0x11dc68e468b88ca 0x276a374c47b08ca)) (q (w 0x1e9a37ac4f9034a 0x1ac237bc46d08ea 0x10aa37cc2b50582 0xf7e24a83df0c2a) (w 0x2fda215c0c913b9 0x15644f14763879a 0x20361bb89448fa7 0x2af243ac3e70801))) (q (q (w 0x254a453c5d70c1a 0x11ec2f78845908a 0x4400a8302919f 0xc7e192831f06ea) (w 0xf9c1f283750609 0xcd419e831b0626 0x15641af8361080a 0x295c0c3830691ab)) (q (w 0xd242ee83e70a6e 0x235420284030056 0xf2c1dd48d58ab2 0x3322493c08b066a) (w 0x26a4a3c46508ee 0x25124a9c0310056 0x97c3c0445188a2 0x272c3c6496184b6)))) (q (q (q (w 0x272615e801692f7 0x274e1c283ab0021 0x2a924edc0d116f9 0xa840b749dd816a) (w 0x279e1f2840082df 0x1dfa507c5ef08ca 0x2e3428b49dd93ba 0xdd41f285e2954b)) (q (w 0xbaa55ec1890316 0x285a55fc1fb03fe 0x28fc33e4b0f8542 0x2ce62f78634947f) (w 0x2fb25a2c5d90801 0x32b25aac46508ee 0xf242754b838aba 0x2e861e784ea971b))) (q (q (w 0x18d428385d915e5 0x141e23685ef17ca 0x136a5dcc375060d 0xb9431644db8a0e) (w 0x11b42f789088a0f 0x2f962588d5c8c5b 0x100c07280e10605 0x34423d8c258e16)) (q (w 0x17bc4ee843698f3 0x1b41b049dd8e42 0x2c463068b10991f 0x2d162f78b450c69) (w 0x10225a3cb470fc1 0x2c4453644098bde 0x1d043a688e91426 0x6bc3324b118eaa)))))) (q (q (q (q (q (w 0xb1c3994c998e16 0x29b458085bf06fa 0x1d043a688e90b2e 0x126c163c5fb0eaa) (w 0xdf62fd86251622 0x186431a847b16f9 0x1cce20d85ef1132 0x5443c6809f0f95)) (q (w 0xed204fc14f02b6 0xef404f82f7059e 0x1b643a0825b1a16 0x8942fd87590eaa) (w 0x17c40d8591043e 0x2d5448f83910af6 0x186431a847b0f56 0xd72588c41b0bde))) (q (q (w 0x6b43a1805d066e 0x29642f0828d0a12 0x2c4418c885701ae 0x2d5448f87331066) (w 0x17bc44c86190c6a 0xcd429d45098836 0x1f6c4e747338bae 0x13e418c8555066a)) (q (w 0x102606b84088fb7 0x18d42bd85d913b9 0xaf43d5847b0c6e 0x17ec3a7881b0bde) (w 0x22124eec41b00be 0x248c58a80d706f2 0x342c2f786350c1a 0x15ec16082b51aca)))) (q (q (q (w 0x1424448884b0c6e 0x23a43a787211036 0x17ec3aa87410e9a 0x20cc4a687ab00be) (w 0x221620d888d13ba 0x87c11283bd013d 0x27e2bd85911a16 0x16540f081b90e65)) (q (w 0x18341468641031a 0x35c04f86330bb6 0xb643ef82f7111e 0x223440d825b0bde) (w 0x11dc5aa894d0f56 0x1d044ee8833110a 0x1b64353872911d2 0x17ec3ac874d0eaa))) (q (q (w 0x106c284805f111a 0x32643ed8b54813f 0x15ec2c68a6d111e 0x27c40d825b0a12) (w 0x17ec3aa874104fa 0x223a399c41b00be 0x2d541cb87db058e 0x189413e87330c6e)) (q (w 0x96c284805f1096 0x27c27e841b1036 0xc642aa8c2c858f 0x342c53683bd111e) (w 0x335c39f47db84b6 0x1f6e2bd87db0e7f 0x18cc2ec80d70e05 0x20cc2048b550fb6))))) (q (q (q (q (w 0x142402f85ef058e 0x17e04f841b1036 0x253431b87331065 0x106c02f87ab08f6) (w 0x11ec06e839280bf 0x11ec4a78c3c813f 0x166419588fa858f 0x47438589ce8727)) (q (w 0x15541b044098632 0x1cce06884028a13 0x1f6e1e883cb1995 0x22161e883cb15c9) (w 0x1ee418c847b0e65 0x273e2ee851691f7 0x277637c82d51a69 0xc64038856306c1))) (q (q (w 0x30b61e583009623 0x338a64cc5dd1345 0x158c1314cad8d5e 0x19e62b1867884c7) (w 0x7e00e801f0a09 0x215c18c80b706b9 0x143a05bc6f500e2 0x2da659c389070a)) (q (w 0xc1205bc665030a 0x14e40bc833d01c2 0x236c0fa823f04c2 0x27dc44e81dd039a) (w 0x77606b829b00e2 0xd0c0088c991239 0x2c44507835d074e 0x8fe18c85ef00e2)))) (q (q (q (w 0xc1a46dc53d03d2 0xaf43cf49f78016 0x335e06b884c9933 0x1f8a17ecb8b05f9) (w 0xaf44994d1f81aa 0x1efc63c8c250f3e 0x23a431688291ad6 0x151404885fb0e9a)) (q (w 0x106c40d846d0fba 0x17402683589267 0x334269ac3071616 0x22342f781911506) (w 0x19ac4cb4d3f8e42 0x29cc0f08b05003a 0x33046a882a90616 0x269420183d90382))) (q (q (w 0x34fc41980d71242 0x1a9c36484f71096 0x70c3a787210eb2 0x15142fd874d0e52) (w 0x198430c893304b6 0x17c2fc841b111a 0x7433786f8934b 0x33046a88a7303c2)) (q (w 0x269423d87ab0382 0x1a9c39481c304b6 0x17ec3ac874d0d92 0x212c2a2888d09ee) (w 0x70e20d89331122 0x4743998b7d1065 0x20ca4d2c3190836 0x31340f04d3f857a))))))) (q (q (q (q (q (q (w 0x17842ee8aa5031a 0x96c69f8a590382 0x269423d862f0f56 0x15142f781c30632) (w 0x70e20d805f1266 0x34824d2c3e5138d 0x1fac3a483291616 0x335c4a180c5199a)) (q (w 0x11b42f780910e16 0x10dc3948909109a 0x17bc2fd874f0e9a 0x271e236884d016a) (w 0x20d4451837d0f59 0x271c66b862d01a2 0x15142f7884d04b6 0x2c42fc856708da))) (q (q (w 0xd0a1bec9330386 0xd841ae83c91616 0x7941858051141e 0xbf2462c191118a) (w 0x29a458085810afe 0x21044328a6d0fd6 0x1f6217ec85904b6 0x2c124e3c80f184a)) (q (w 0x2eec2ec830b1506 0x11b42f780d71242 0x23a43a088c505fa 0x1d5435387210e52) (w 0x17ec3ac874f0e9a 0x70c32b8545081a 0x17ea17ec93304b6 0xbf445188c59a02)))) (q (q (q (w 0x24cc2a2837d0cae 0xbf62fc85670386 0x11e1b0804706ad 0xdf623683191689) (w 0x70a47dc2bd11f5 0x29b21bec2fd06fa 0x1d543a088fb1506 0x96c2a285ef0bf6)) (q (w 0x442c5863891f7 0x1745858359066e 0x17bc385811d0e92 0xf9c2ec8319141e) (w 0x23ec541c46d0c0a 0x195c23686050bb2 0x24cc0e182fd06fa 0x348419b8caa8387))) (q (q (w 0x1e941f283131616 0xbf63fe8c411776 0x1ebc15e80d7106d 0x17e42b382fd01a2) (w 0xbf620d81c3111e 0x283c3fe870b1a69 0x11b430283e70632 0x106c0e1888f05fa)) (q (w 0xbf616387aa8387 0xabc1858a250a05 0x2e8c5cb866e855f 0x1f2c63c8b7c86fb) (w 0x106c3fa826f0fda 0x140e2fd87590d92 0x20cc06b829b055d 0x17ec3a787210a06))))) (q (q (q (q (w 0x3bc20d888d09ee 0x371a077c1c30836 0xabe3ec880f18f2 0x21043ec816d192d) (w 0x1e5a281c2d905ae 0x325c0a781771396 0xabc28148fb9082 0x239c47d42af85ae)) (q (w 0x17ec3ac86c9055e 0x140e24f8b5c855f 0x23a43f5840f1791 0x17ec3a688fb8e52) (w 0xa6c540493385b2 0x20d4552c0d71242 0x18b415787b31266 0x3bc23681c30bde))) (q (q (w 0x24ce12b8a6c81df 0x8fa077c1e901dd 0x70c077840d0ac6 0x223c31688ac81df) (w 0x8fe3d980ef0836 0x17bc11f8aa5106d 0x3bc447846d0386 0x103446d40ef8836)) (q (w 0xbf2077c0ef0386 0x276c3f682bd1162 0x5ea0e1c41b04de 0x27a11fcce702a2) (w 0xa3204fc7ab1162 0x15ec2f0830b1632 0x17bc31c89210806 0x8fc17b42fd81ae)))) (q (q (q (w 0xb5c2e482710376 0xbda11fc7ed13ae 0x29d4167878d02b6 0x169419a84c30ca6) (w 0x1f2c04f82fd16aa 0x18940e18833047e 0x1d6436486d91122 0x22342fd874f0e42)) (q (w 0x226412d80ef0c32 0x198204fc41b1036 0x17e402f809f0c7a 0x70e20d8d3e813f) (w 0x9bc3f68c790f95 0x17ec3ac86c90fea 0x106c0e187ab1066 0x3bc2ae81dc8387))) (q (q (w 0x27c0e1841b0fea 0x271a04fc41b1ab2 0x9bc49787ed016a 0x20a445188410322) (w 0x17ec3ac89bb0d92 0x31407287488387 0x7763f087c1184a 0x70c281870b190e)) (q (w 0x1b243a6846d0c5a 0x70e04f85fb0eb2 0x77211fc62d013d 0x8fc15785030f66) (w 0x11b42fd874d0e16 0x282a0e1c1c3013e 0xa320eec5dd0aba 0xc4c11fc6391566)))))) (q (q (q (q (q (w 0x24845dd85d90bc2 0x70c23685ef01ae 0x176416341c3813e 0xb1e1ef8944855f) (w 0x7743d2829b19e9 0xbf606b85ef1882 0x1e940c38d8f1579 0x17642ee81dd0626)) (q (w 0x15742f78c411776 0x284415e829c83bb 0x3bc5e081dd01a2 0x2f020eec09f0386) (w 0x27c0e181dd05fa 0xc9428b409f81de 0x18bc02f41c3835a 0x143c285805f8812))) (q (q (w 0x2dc27c85ef0632 0x77604f80ef0aaa 0xc642878a8300bd 0x155405b84f90bde) (w 0x77413e809f01de 0x57c0b0877880bf 0x3be4b78a8a813f 0x8fa0eec2d91051)) (q (w 0x17642f08c3d071a 0x11ec06e8adb0806 0x157429b423f8bde 0x25fc2fd429d8672) (w 0xc961f1841485fb 0x20121efc5d30829 0x1564299440984b6 0x1e9618c8bd88a17)))) (q (q (q (w 0x20fa46dc0e71061 0x25fe3d0896f858a 0x6ec68349c7853e 0x100c68f840093b7) (w 0x29d63f289c69417 0x2a0e2be854d0b75 0x14d4299804f03a1 0x2a2e32b8b74809f)) (q (w 0x894111812b0071 0xd141a6830503fe 0x17b420a8c690b22 0x2b40a186350c6e) (w 0xd162f78ccc8257 0x462552c46117e9 0x3084056812b0412 0x2a9430d836d07d2))) (q (q (w 0x1184277817309d6 0x17c415e88308233 0x1ea423082ab0122 0x13bc08c809102e6) (w 0x2a14327411988c2 0x1e1c2e0887b0e8a 0x2a5c31b857b04be 0x1f1c66685ed127a)) (q (w 0x4641ea83450f12 0x13ac0a783bd154a 0x466230861b09de 0x4ae41780911061) (w 0xbe443802f1279 0xd1602f80910e11 0x2e32542c3330829 0x1c845824aa58956))))) (q (q (q (q (w 0x2a865508c289567 0x2e92542c4ab1509 0x2445fb4abd8956 0x177429d4adb9646) (w 0x177420a4b01882a 0x243a58cc5ed0a2a 0x33725a2c7550e82 0x4400a83750606)) (q (w 0x2c7e1e98b1f17ee 0x462527c4ab149d 0x16743224b8d894a 0x119c4d24bbb891e) (w 0x169419f8532934b 0xb0c15b8b1497eb 0xb0c15b86ac9843 0x17fe25685fe987b))) (q (q (w 0x18dc31c86190cc1 0x13e42a985329883 0x1cb40ec8500989b 0x27f43b787710e42) (w 0x15f427b8d110b2e 0x101c217848283b3 0x1e0a64bc5f70806 0x11ac2004ccd80da)) (q (w 0x1784629431f863e 0x8540f04cd78baa 0xdec10a894499eb 0x341e12d85c103c2) (w 0x105268fc5e10829 0x31aa690c305060e 0x2b0269ac6d312c6 0x24b41444ac18782)))) (q (q (q (w 0x145269fc27d058a 0x96c5c34d558aa6 0x24402f886c970f 0x61c0c585369ab7) (w 0x33226aec7f10672 0x4aa6b8c4bd096e 0x1a326bac83100be 0x7826bec6e10552)) (q (w 0x1a9c0c78cd10426 0x84e3a787210eb2 0x33460c581870a75 0x242c6bfc2bf1015) (w 0x6242f582869b03 0xafc3a44d87830a 0x23742a3820a9b17 0x1b14364872f0eee))) (q (q (w 0x36026c7c1c11962 0x1ac1334d818abe 0x3c0fe81ef1a9e 0x1ae1018187030a) (w 0x1aa0f7c29f1b0d 0x146c035c2a10aca 0x363c37741fd900e 0x1d242cb82d903fa)) (q (w 0x4c004800f03de 0x36043fc41fd900e 0x32c436286671292 0x7bc3a481fd0e1e) (w 0x2400981c1100e 0x19546d447f9801e 0x80c3fc82cf1afe 0x1d240fe870f0a36))))))))) (q (q (q (q (q (q (q (q (w 0x24009880703de 0x1ac3ee41fd801e 0x1ae403851b03fa 0x313c2ac86551a59) (w 0x1794101818b030e 0x1ac3fe82bf1016 0x4c40381ef0e92 0x1902035c00f0012)) (q (w 0xa320f7c60f11fa 0x1f8449681fd8bee 0x6140c482bf058a 0x3c00980090e12) (w 0x96c39f8a828ff3 0x15542ae87050dde 0x34b600780090026 0x35746bfc4190ff1))) (q (q (w 0x19941704d2d9a5a 0x3c00480130e12 0x357420c8d2d030a 0xb863fe8d2d0a7a) (w 0x34b600482d70f89 0x1fd26c0c0090f89 0xbdc0ac82eb0bfe 0x80c2fd87590db2)) (q (w 0x241a2871b0412 0x360409e800f0026 0x2400983451a5a 0x35343a642eb801e) (w 0x203c2fd8d4d8eb2 0x1bbc12d8d2d05d6 0x1c6c6ae829d0a7a 0x1654170880b068a)))) (q (q (q (w 0x24009818b030e 0x33420c3c7fd001e 0x35fc405418b8672 0x62c3f882e1868a) (w 0x2400987fd030e 0x4c1704187801e 0x62e035800f0012 0x1fe4405861d1391)) (q (w 0x4c004871b0e12 0x60c0fe42e1801e 0x62438482e10fc2 0x3c0048013030a) (w 0x7f620e87f48313 0x257a170c0f5168d 0x14f42a487dd0536 0x17c4162880a85d7))) (q (q (w 0x1f8406782e1002e 0xb86009800f0012 0xa620c2c1850509 0xa6c37781c11a5a) (w 0x17ec3ac86c9030a 0x3c004801305c2 0x61c3f082eb0316 0x162c28b418580d6)) (q (w 0xbae2568a8a85c3 0x15e208dc4730235 0x62c38d82030412 0x15e600780090026) (w 0x17fc3f8c1730fc9 0x25123fcc41d0fea 0x170c30a8525073e 0xb6446e85971792))))) (q (q (q (q (w 0x1d2a3f3c8010fce 0xb5c09b8d7900f2 0x1fd426086b9023e 0x1fe430c85ff0ca6) (w 0x11f42d887e70e1e 0xacc15d880b0f3a 0x82410182bf057a 0xdb41bb83690a36)) (q (w 0x1d3447487290db2 0x17ec3ac86c9172a 0x3c004826f0a8a 0x6142bc81890026) (w 0x1ac0c3818b0e36 0x4de00780090026 0xc9c07f85630545 0x309c67683590262))) (q (q (w 0x28c050808d0766 0x3c00483d500da 0x93412f874b0406 0x17ec3aa8741121e) (w 0xef440785970a8a 0x12945c684ed0cae 0x61c2fc8375133e 0x11d4009800f0012)) (q (w 0x11d40b98c2702e6 0x20ea098c27d07e2 0x4c40fe41878172 0xafc15e880b0f3a) (w 0x1c6c0c48185026e 0x24009806b0316 0x11ac51d4009801e 0x4e2be8d7a801f)))) (q (q (q (w 0x1492035c5971009 0x2d42098c5271726 0x11bc20141378886 0x62622f84ee830b) (w 0xd5a0c5c47519d5 0x1d342fd853d07aa 0xf5434341fd96ba 0xdcc0fe87e90cb6)) (q (w 0xc0c1b5836f060a 0x62c24284750012 0x5440aa8d1d0e96 0xdbc1b980e70d72) (w 0x34820c5c00906d6 0x62c3878203895a 0x165c0f7418b8012 0x2469042098a8a))) (q (q (w 0x1fa414f8bae864f 0x321c3a480cf03fa 0x1d2c4ff87770d92 0x1ae40a881551a3a) (w 0x121425684af0e1e 0xdcc0c5870d064e 0xdac1b783050606 0x2fb20c5c14f0012)) (q (w 0xdbc1b9818b130e 0x62e206800906d6 0x242a0fec0090405 0x107443042038aca) (w 0x96c3778203064f 0x7f45f6818b05ee 0x241b9836b06de 0x5c15e874886eb)))))) (q (q (q (q (q (w 0x1c2430e8a610af3 0xdd6004830306ea 0xc242f28aab0bc5 0x236430c8009060e) (w 0x2fb419383750d9e 0xdcc1b5836f03fa 0x10e42bc43278012 0xc1c18184070306)) (q (w 0x1c242f787090012 0x29846c54183864e 0x2fb4181841d0e12 0xdcc1b5836f03fa) (w 0x7f60c1870d0012 0x1bba193cb4905ed 0x178c1368c491896 0x1d242f587a30c8e))) (q (q (w 0xc141848415057e 0x60c386818b060e 0xdcc1b781fd0fd2 0x34820c1c00906d6) (w 0x2416b86b90982 0xf5465b41838306 0x97c12d874b0dde 0xc0c5ae86cf05ee)) (q (w 0x1c3c0c58009060a 0x60c07384c70306 0x1214004837306de 0x1f120c5c0091a42) (w 0x60c387818b05ba 0x9142d94183881a 0x4c20c5c5370a66 0x267450d41fd8d6a)))) (q (q (q (w 0x286a1bac53d0a96 0xdd62a583750bea 0x5a263c55916bd 0x179c4ce40178592) (w 0x2bcc56d45338abe 0xc1c18182bf0e1a 0xdcc1b5836f0306 0x9742e045798012)) (q (w 0xafc38645b1878a 0xdac1b7818315b6 0x2a82323c00906e6 0x1af44f9845d0b86) (w 0x1c142be854d0322 0xdac18486250a66 0x100421f8bb3016a 0x2418183070bd2))) (q (q (w 0x11ec4e446b58c8e 0x17a420086b50e1a 0x2418383030c8e 0x191c20d88608c8f) (w 0x60c591857917da 0x241b5836f06e6 0x1c3439980168af3 0xc1c18184010bde)) (q (w 0x11bc00b46478012 0x1ad420d8bec8d6b 0x17a42f788610e1a 0xdbc1b981831646) (w 0x1ad6323800906d6 0xd5c1ae806f07ad 0x21841a28d0280df 0xc14181806f0aca))))) (q (q (q (q (w 0xdbc1b981831646 0x15e4377800906d6 0x5c386406f8c8e 0x101c0378af308de) (w 0x1ad432383070606 0x1c41ae40178012 0x60c20c8b2280df 0x241b5836f06e6)) (q (w 0x1ba00bc0170e12 0x1bbc00b87e90aca 0xdcc18283030af2 0x5e004836b06de) (w 0x1594182830300dd 0x2964384406f8012 0xd141ba81030af3 0x1bb4184806f10c2))) (q (q (w 0x60c59183070606 0x241b5836f06e6 0x15e2037c0170e92 0x2c8c00b87490832) (w 0xdbc1b583070306 0xd1600483730606 0x70439b85590a6d 0x342a1bac3090372)) (q (w 0x63c2648ce506f2 0x2ac4397874109fe 0xbe436086c50e42 0x64c1be43798afa) (w 0xa4c12d8a0d031e 0xdd417c86ed14e6 0x1bc26387370dde 0x15e61848009060a)))) (q (q (q (w 0x170c308861306f2 0x14cc382857d0b8e 0x1cdc37783030c4a 0x1bc1a287e9098e) (w 0xc141b5836f06e6 0xa5a1bcc3090012 0x29cc33786b104e2 0x1404196818f0326)) (q (w 0x1ca4391859b0a52 0x1d7c3b28a370d92 0xde427b89f30ed2 0x1bb41ba84c70e6e) (w 0x1bc377830505f2 0x1fa429987050afa 0xc241818625068a 0xdac1b781831646))) (q (q (w 0x188a1a2c00906e6 0x1d2414f8a2305de 0xc243128533002e 0xdac1b9806f0606) (w 0x184c2e643798012 0x63c2bc89450d82 0x28bc506859b0b32 0xf6c2be82f90dda)) (q (w 0x1bc377844708aa 0xc1c21f84010e12 0x13dc0c18b23068a 0xdcc31285330e0a) (w 0x24181836b06de 0x9b439b825b0612 0xc242f184c706ea 0xde403786ef060a))))))) (q (q (q (q (q (q (w 0x1004384844d17da 0xdac1b78303060e 0xd1421f800906e6 0x1064200870885f3) (w 0xd1421f82f910c2 0x60c59183070606 0x241b5836f06e6 0x1c3452c8ada85f3)) (q (w 0x60c183830305f2 0x241b5836f06e6 0x1c2217cc0170e92 0x17ac2fb88610832) (w 0xdbc0c18b2305f2 0x1d24004837306d6 0x2d7c39b4017802e 0x1bbc00b853d0a8e))) (q (q (w 0x24182830900de 0x1be2ad89f4802f 0x251217cc5e91a09 0x112415c82cb15fe) (w 0x55454342b988b2 0xc2632b81188607 0xd161ab8c731339 0xe240d7802906b5)) (q (w 0xd6e4ce850f0446 0xde61d2859d1709 0xe9616988930d61 0x15f44f988f50b79) (w 0x11665d182f68893 0xae22bcc0d5080d 0x15f430789ab0c7e 0x1d34474874f0ec2)))) (q (q (q (w 0x1c6a15cc7550e82 0x8a2311c05b00ca 0x5a114c4f7045e 0x2c2c00a86478016) (w 0x13cc25386b5879e 0x1ae632c84ef1232 0x1af62ac8335187d 0x1bb62f885db0511)) (q (w 0x4bc024826b0775 0x119400885af1442 0x335c5bf834f068e 0x88c144863917e2) (w 0x4b45e8803703f6 0x2b8464686ed13f6 0x197a096c29f0bd2 0x2adc2f0892109ce))) (q (q (w 0x36e4096829f193a 0x4b6420887b1286 0x3692043c0870139 0x13dc506412f89fa) (w 0x4b445e43478382 0xeee01b85aa825b 0x2622d5c3190fc5 0x11ec6e34099875a)) (q (w 0xeec50b84cd0cbe 0x16ae2d58702875b 0x9f41d6812f0369 0x2a8c3dc412f93c6) (w 0x88c15f82bd117e 0x37321d6c27d035e 0x59409d45af84b6 0xaf43dc847b01a2))))) (q (q (q (q (w 0x1a7c46c89ef0fb2 0x197c12d854703c2 0x1a7e26688290382 0xeb434f87a51159) (w 0x6d40d782230442 0xf5a0dac27d031a 0xd8419a8885070e 0x1334300835d1ace)) (q (w 0x101c1f183e5000a 0x22fa34fc0d50bd2 0x369415f88ad147e 0x20a434f8903189e) (w 0x3542f484070bb2 0x6d401480370776 0xeec1d6412f825e 0x4bc44c865b08da))) (q (q (w 0x22f2097c8bd1406 0x2eca097c12f1922 0xe1c1b041b587c6 0x21ec097812c875b) (w 0xcec62b835c825b 0xc6442b870f00ba 0x4b443d8c7b0066 0x6344978942825f)) (q (w 0xeee43d8c7b016a 0xeea34fc0b5125d 0x4be09787591376 0xeee23c84670015) (w 0x288219fc33f1439 0x264c45f46ed806e 0x100c203843f0bde 0x26ec34f89428e0b)))) (q (q (q (w 0x63438285fb0eb2 0x1bb454988a307c6 0x4be43d812d025e 0x1a7e05480ad0265) (w 0x2f6a376c433023d 0xb1445f470588de 0x21ec097888b00be 0x1743874709825a)) (q (w 0x300c15f88408e37 0x17c45f841b1132 0x4b443d812f1116 0x28a239bc7090f72) (w 0x2264237870502e6 0x1ee439b80d10836 0x21ec097888b0e12 0x76c14b412d825a))) (q (q (w 0x179c27c8d54825f 0x7cc0258d4e83b7 0x15e618d85788e0b 0x22fa384c4670809) (w 0xafc15e87b90876 0x189e2e186268e6f 0x13b20c2c0d10309 0x32c202474b88de)) (q (w 0x36623b4c5f707ce 0x2e74626479d8bca 0x14241a147a589f2 0x6ba284c00500ce) (w 0xbbc44b47e79196 0x1f9449f47f9948a 0x1ff657080d107e2 0x3fc202802b1539)))))) (q (q (q (q (q (w 0x5cc237818517a6 0x202c3fe87e50057 0x28ac45547fd95c2 0x139c1a980fe9003) (w 0x278c540840514b2 0x1ff441f893f1b72 0x31721a9cae107e2 0xdc424144e782aa)) (q (w 0xccc00547fd86d2 0xf2c3c1483b95d2 0x1d2413c82009127 0x31dc1a08d3d053a) (w 0x360c1fc85ed09f2 0x1af2100c53d1422 0x142c0c583690756 0xea41c38cc884f3))) (q (q (w 0x24b4202429d885a 0x114e1f8843f08a6 0x156441a81d9106d 0x25cc24288410abe) (w 0x40c408816d09e2 0x20fc41c86090a7a 0x142e07388310122 0x1e0c432825d0891)) (q (w 0x157c1ea8559106a 0x40c408860f077a 0x20fc41c86090a7a 0x142c07388310122) (w 0x33242318a9a8893 0xe1c32583ab1197 0x12d417784ef0b9e 0x20fc28584491082)))) (q (q (q (w 0x39c418816d0122 0x112450b882e8893 0x142e2378a9a8893 0x118c6928ba51991) (w 0x210246ec16d08e6 0x1a1c6b983bd14c6 0x15f42a68a9b11ba 0x17e4483825b106a)) (q (w 0xf3466444498892 0x246c41f48dd87a6 0x151c606898c91eb 0x181a48dc5970382) (w 0x2044483892f8ac2 0x1dc4364872d1236 0x17e416c8cb50eee 0x20fc32c88410bce))) (q (q (w 0x307a49fcc630cb6 0xc744ce495f88e6 0x1a7a4c3c95f09f2 0x2b43f3851102fa) (w 0x3d402689870e92 0x154c27c816f05fe 0x29244e381730bce 0x318c32d893f106e)) (q (w 0x27fc2128d068fcf 0x199c3a0877713e6 0x1b0436286c90ec2 0xadc2be860f0532) (w 0x96c4bc859d0b3e 0x116a212c54d05b2 0x27cc1ee842706fe 0x1c843b085cd09fe))))) (q (q (q (q (w 0x9cc27a82950d82 0x10940dc89db0a6a 0xadc16185950b3a 0x4844bc860f0afa) (w 0xb6412d854d107e 0x2104408865b138e 0x319c0b786030c0e 0x20d426688391056)) (q (w 0x33221eec0190fce 0x3fc2fe891901b6 0x4ec09a802500fa 0x1af2012c0cd02e6) (w 0x118c5318cc9077a 0x2a6c012843f08e6 0x96c49b857d0bd2 0x1f63f388350a9a))) (q (q (w 0x1e0c019817701fd 0x194126825f03ee 0x2a6c0b9899481b7 0x17e403e8811120e) (w 0x9203ec3dd126e 0x19644b48a9b1ac2 0xf7449b807d1082 0x33240338956804b)) (q (w 0x129c25684b11762 0x96c51785950c96 0x150c27b80050afa 0x924046407d906e) (w 0x241c0e0807c8493 0x196463386090b9e 0x20dc3f388350bf2 0x2f9c264407d804a)))) (q (q (q (w 0xb64213c86507bb 0x1f9c41a85f9120e 0x21043078025106e 0x333c56144c980fa) (w 0x17363f388350a7e 0x36c0f9818d0c2d 0x6e42e6881100ca 0x15f429f8ccf14d2)) (q (w 0x1f442084c910ca 0x9441b87e7106a 0x20fc49b8dca804b 0x1c2c0954025804a) (w 0x1bf4213883680fb 0x183430c884105b2 0x20d403e86350bae 0x23d448382a10fce))) (q (q (w 0x17e449b883f0cb6 0x36e07c8abc80fb 0x1f42368d630256 0x1f641f865b11ea) (w 0x109e066895f198d 0x132646488eb13e5 0x1469545cd8c1e 0x1a2ebc07d00ce)) (q (w 0x11240b9842701b6 0x10fc2eb86011536 0x109e03e80250fce 0x290a2ebc1731535) (w 0x115c27787a10c02 0x28dc0ec89f3090a 0x1ae4420860f10ca 0x20dc417857d0bae)))))))) (q (q (q (q (q (q (w 0x15942ac870b1022 0x20d403e80250a7a 0x4aa012c4270fce 0x1a1c54d883f0c16) (w 0x1f64208659079e 0x109e0bb88dd09e5 0x1f46b1847312fd 0x129c25684b11992)) (q (w 0x156441b407d9082 0x20fc40881d908af 0x20e4417812b0206 0x49230bc53d081a) (w 0x1e84472812582a2 0x11b4237846b107e 0x12143f388350c2e 0xebc5b4461780fa))) (q (q (w 0x2a6c265847308de 0x18f401287e70892 0x1034216829d087e 0x112626c861700fa) (w 0x112441f846d0255 0x13243e04449881a 0x1f9c41a860f095e 0x20fc21f848500fa)) (q (w 0x112441884ab1ac6 0x1d7c4748bbc8893 0x20d403e860f13e6 0x235441b44c98fce) (w 0x1d24585854d03b2 0xac1f383e5120e 0x1f842f480d1080a 0x943f388350bf2)))) (q (q (q (w 0x2a6c03e8449090a 0xadc1618d6e83b3 0x94416c89790b3a 0x241c128c54d04b6) (w 0x132e2be860f0bf2 0x94230bc59d1add 0x764417857d0c1e 0x20d4242807d0992)) (q (w 0x94641588390fce 0xef43c18ccd0459 0x16ec2dc824d04be 0x359415b8d6f0b3a) (w 0x23243b987410586 0x12bc25287c11992 0x20ac08188310956 0x5cc2be84851072))) (q (q (w 0x1c43f78bfa8207 0x2044081853f106e 0x76441784cb04a2 0x20d441c882b1536) (w 0x132403e84850fce 0x76612c83028207 0x18d433b861b1991 0x213407e84f31232)) (q (w 0x20fc32d88f50892 0x15d2116c103126e 0x248c55480ef0c2a 0x167c2ce88e90e42) (w 0x139c49286cf0da2 0x1f041bb878302aa 0x12ac2578cc9084e 0x1534116812b171a))))) (q (q (q (q (w 0x23d448382d904b6 0x1124081883f0cb6 0x20e4415848500fa 0x1f63f388350bf2) (w 0x13bc31280f911e9 0x13bc0b9897f00fa 0x15645b9410380fa 0x192c327822d8756)) (q (w 0x298c52d88410c1a 0x14f441a857d04be 0x18243f38783077a 0x1f421f85d709e2) (w 0x175c27883d50206 0x192a128c83f00fa 0x332430688410756 0xe1c2318a5b14c6))) (q (q (w 0x96c2788a9b077a 0x944483854d0bae 0x1f42fc883f0afa 0x40c21f87e7106a) (w 0x4ac06d88f484a3 0x40c12886251ac6 0x11b4607884c81b7 0x142c2eb84ee8207)) (q (w 0x36c03e8103107e 0x279a06dc0db142e 0x38c3a441038bd2 0x333c3f5425181d2) (w 0x17e43ef89068607 0x1c43ef8810884f 0x196c41f8837199e 0x20d406d86591082)))) (q (q (q (w 0x93446644498fce 0xb640e08cb91022 0x29a40dc84270892 0x20dc432853f199e) (w 0x1f9c41a865b107e 0x112606d86591082 0x20bc0c583db0745 0x15643e983c90ba2)) (q (w 0x5cc21f84ed1456 0x1dc454d85cd0dfe 0xfec3e08a35093e 0x196c41f82511062) (w 0x1f406d86591082 0x11243f38835004a 0x10fc202882e80fb 0x14d42e684cb0bba))) (q (q (w 0x10943e081b9093e 0x25e42ca80f507f6 0x17f42a6825b05b2 0x112403e89070c02) (w 0x210441f82511062 0x9406d86590cb6 0x20e441587e7106a 0x1343a440258bf2)) (q (w 0x1f62ee83e705fe 0x36e2328467138d 0x1e0c38e86d91af1 0xd7c1de83cb09ae) (w 0x10fc06d8cc9066a 0x56403e8c53080a 0x5bc4f180fb05ae 0x944418848d0bd2)))))) (q (q (q (q (w 0x9441983fb0f82 0x36e621807d8ab2 0x332419083ad0e15 0xf9417f82430762) (w 0x278c07d80db0bba 0x17a40b780251066 0x2bd426b407d80fa 0x1f62ac807c81b7)) (q (w 0x19c1e58d6d13c1 0xd0e1a18c348643 0xf041df8105027d 0x1db41608095037a) (w 0x35ac16e877717aa 0x5c40b587a10f82 0x20ac03680ff029e 0x165c245853f1072))) (q (q (w 0xb643b6410584b6 0x14fc0828783078a 0x20cc12d85970916 0x4165228841004a) (w 0x20fc0828c6f1021 0x6f616c8bd4820b 0x130c39480830c95 0x2a4417b8abf0d9e)) (q (w 0x33240af83b5059e 0x233c23b84650f42 0x13f430c86551092 0x210424581bc8107) (w 0x241c12d81c10106 0x9441985f9020a 0x1f441b4083907e 0x31641ee40838106)))) (q (q (w 0x7042cb842705b2 0x5fa082c5f9120e 0x13dc51783a38af6 0xeb60e0825b0a7e) (w 0x13041eecabf1521 0xeb42ca8ac713b2 0xeb6420865509fa 0x9cc53983e11941)) (q (w 0xc4422082fa87c3 0x1cec58289f31a16 0x1cac39487210ec2 0xf84337832d0a52) (w 0x28bc2cc83470326 0x70412d84f70afa 0x188c6df0a7e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1769950938648330244),(3,14362591365),(4,163),(5,119860593524869),(7,1153045213960839328),(8,119860593524871),(9,15680295469787923480624),(10,119860593524883),(11,9798992004),(13,10920940892388331790341),(15,13134568226422339477509),(16,123705862897680),(18,136904298627124),(21,73752776990693435527897236),(22,990879889489084549),(23,1139547061610004600),(26,7342691439533838475398),(29,1035953269896061033),(30,9408852910117267865652),(35,127557309071495),(39,8781695141208057561256),(47,139102516093015),(53,572013784034836511),(55,136904701550761),(57,1121522214585303173),(61,59243748473242993550229637),(62,9187518997331348455476),(63,1013430876330262687),(65,616558521505508323360106012724),(67,62870636590026727588167815),(72,16979255381),(74,3547423),(76,63174011819632395212128392),(79,85771571437601),(83,1932092070642745363),(85,631425893781144560574152482978),(88,67),(89,117661972979867),(91,1044962122512638121),(99,1139511872942481555),(109,38386973864503723826855968),(119,520010609877134895316269239687404719472671),(129,1121517268192895172),(130,9187311784464321650740),(134,77075699505508196780597405),(137,9224371956933029240979),(138,140754200461493),(139,1013431976714305681),(140,1153060607929073883),(141,1013431975707672733),(142,125908847075509),(146,4686036000206823350301),(147,1148555357825917087),(149,1139528367697461300),(150,139649050722388),(151,1396143375027314697),(152,886463599641382996314285588558),(155,1711436585126076507),(162,1148554809681158351),(169,1148545463832297679),(171,122060489285767),(183,136905574113449),(189,37480611379034499618013212),(190,16913375373),(191,140204713124076),(192,1121517267924459668),(193,118207298977924),(194,123709353918621),(195,14647097636781151133702),(196,9445746397715938058400),(197,9371990951566763475142),(202,11363649242107861958661),(203,10773132750418941878276),(204,10773348927599370608644),(215,810742502202318980),(216,206716307038309),(217,1026915284316102788),(218,1121514519011033236),(219,1026919682631049348),(222,572013784303648806),(225,73753182891143744342892677),(228,262474118076930293647676858374),(232,95668787273862),(233,126455112851590),(234,126455515504774),(236,4686035992507154948113),(237,1121523316177797284),(238,139649251532840),(239,139104932896993),(244,126459139006569),(247,4686036011203483729982),(252,9335088447423123341340),(254,983032594112199574789814927438),(256,9335020874181085306932),(257,140204713124009),(259,1400678864720101417),(260,572025880273805374),(261,13208422760010325221414),(262,102266259734690),(265,113945095885372421279391782),(267,10773389486384832880644),(276,108210667240147478122979360),(277,1720545490481061935),(278,1121527714492850367),(279,13208337187768711503919),(280,170427658133519),(282,120960574922900),(284,128452426897000134244352014),(285,126455716831366),(287,1139536064345972893),(289,9187550532977523703905),(291,13208413748962578186278),(292,1076473571243581574),(295,1819512527466668073),(296,118209580662836),(305,9335083926778918805640),(308,11879645328),(309,1144037465621446814),(316,628948804149573897389529006278),(317,102266662445202),(319,14905541226990418698272),(322,101167217803412),(327,828761848581095557),(328,61146678568818048475971737617760124944),(334,1004424226965717044),(340,1860040527677186086),(341,1153060609204125915),(342,125908847091925),(343,76472970765305636701053076),(348,933445177628112948919508942877),(355,4683329372747963837720755194552199719877443610),(358,13208337187768711561257),(361,1819524075560099884),(365,945894393560854487196821405758),(367,572017632392921147),(368,76473561133181838802059428),(373,9408979014756534509774),(374,17047216286),(375,1148554810553540792),(380,623997043697225916068012851396),(381,1010270297069634516180458315824),(382,25569468520),(383,1044962122311188648),(384,1044962121103302792),(385,572025879065829446),(386,896305396087570564),(387,950348591616016516),(388,1148557008301703387),(392,67798842470442074303943369704363016233),(399,604183958476455246671172452557),(400,932352885542494341),(402,122060220833990),(403,34088216297504),(407,1468220762757849094),(408,1468229558850871302),(415,1040455223410835663),(416,8560329705974398263431),(417,569519219118942952499522371718),(418,76171329691790631067238596),(419,32644834516288609481728036),(425,9187577550725788926076),(429,41875631349641538574462892408747393189),(433,945894393560854487196821340198),(435,15053020595190753755202),(437,923326993851793540),(439,932334193106534532),(441,986377388634980484),(442,75262937839263076841758759),(444,115465993148861215547187248),(446,6287809451552621441090624690470916),(448,136349911810101),(449,13429788191944442880044),(457,13208337187768913027151),(460,1468229559052197894),(465,140204713123949),(466,122115601665565293843791916),(470,5132066188849840936298592594198569),(474,1153061709319626942),(475,197370860421158),(477,995412629462950021),(494,9408979025202096103582),(495,134705074331846),(503,140204713124045),(505,1148541614467727558),(508,1035926878462746676),(513,120960574849172),(516,572017632325476383),(517,1130537661654278292),(521,1657385142991847465),(533,8117526747124434444435),(539,8458398706495535807934369781587988),(540,86321663098964),(541,139102516822173),(552,17614238568165740544017971682778382365),(553,73752334255292427660927028),(555,1121524412400320564),(556,14906410421715414122528),(557,2150173130585465956269840052797468),(558,1711436585126035507),(576,8265136760400524206236),(587,122407650373614628820762655),(610,125906229469331),(611,9187519004479382159494),(621,9445872513349582594261),(624,5132066197616472053826709005697192),(627,1441185968370737169),(637,15436906723),(641,227057674674207),(643,572013784303214623),(644,69218899316263053487014021),(649,1062977070777794724),(652,1071984270166614182),(654,9335047913926496157736),(661,139102516387987),(662,1004416529646256264),(663,1121523314164293758),(664,1098996520874180756),(665,9298280535366078922948),(692,15237582619218283315238),(695,1603340298196131876),(697,25300549682),(698,17614319690372888063741565640026431525),(699,807226369962101599172454383657),(700,134154714497157),(708,27917795366),(712,130307430383788),(713,138554371571884),(721,311994441502579288907440308268),(725,70126147105799939059515524),(726,139654017630414),(727,1333122117302272036),(728,13577290084191100542993),(729,139654017433774),(730,66527433310261),(742,4686036000207293612063),(747,123707139039357),(767,1148557008301646014),(770,125908847075538),(773,1153061709319733461),(779,21104030009140724628202379155176013868),(782,139102651064477),(784,14906410421716353720352),(785,963863238788849750),(787,13134644798061567320132),(790,140204712927445),(795,140754468831452),(797,1148536116574019782),(799,13909417055807135875151),(803,981897982155833478),(806,9335065932723455115348),(808,1153061706366836926),(818,127008962683044),(819,3481897),(820,1751958533056086060),(821,1787965337157812228),(822,9187541525778134745284),(823,1823994134176776196),(824,25994783133581884581265412),(825,9408938480160462225586),(826,34088417525780),(827,1153060607123661005),(828,1031448573777354916),(829,11843296141262402748433),(830,486445391383273513),(831,14093884489945752133694),(832,3318025),(833,3350793),(834,9998612718994336612418),(835,1153045214430625949),(836,3318031),(837,9335169515514951745656),(838,1769972931565568044),(840,3318043),(841,3468267136524231106586),(842,1720444885033402430),(843,1301598570319036460),(845,1319612968828518444),(846,28992020584),(847,87971467518092),(849,3449129),(850,9408965508355296051359),(851,3547433),(852,14352044320389790793794),(853,14499618272979467206722),(854,1783483730447679532),(855,14942340130748496445506),(856,1819512527466643500),(857,1842030525603495980),(858,123709689569486),(860,1148554809278431392),(861,1616862093402497118),(863,55528894357545),(865,3137847),(868,3547447),(869,13208337187768912887849),(870,1441205211233591313),(876,3547457),(877,86871888601118),(878,1747442840008957956),(881,3318087),(882,3318105),(884,1139532216055480348),(885,139104932913336),(886,995397782834733202),(887,756685010740740136),(890,8560329707623531487365),(891,1139534415614607388),(892,222108462727197),(893,3383639),(894,1121523315976626344),(896,3514711),(897,125908377288852),(898,8560325179281939660936),(900,9002997513400737833108),(901,14765695109),(902,1134987379439861884),(903,1143994578694602878),(908,3514721),(909,1143994578895929470),(912,3416421),(913,3449189),(914,3481957),(916,3383655),(918,3449191),(919,3481959),(921,120960574849181),(923,1144031417434357813),(924,1067480668995952776),(927,24764162152),(928,3481969),(929,1008886589873487968),(931,1860053722890649650),(932,810728206269186100),(933,8302034749398522790045),(936,1697916440126554160),(937,1914090322020401200),(941,12081062043),(942,9445872477612233072813),(944,3416445),(945,68010121088617062100770900),(948,120960574726291),(949,1139536611954204834),(958,25703735349),(959,107598382910851808959569961),(962,1121523316177952936),(963,4686017987454964072479),(968,25301082165),(973,108210298332288151586324518),(974,139104663568484),(977,17181909173),(978,9187550532977523728510),(985,69827109388341),(989,140754200355045),(990,14429487134),(993,1400676115739484201),(994,8859074590),(1001,136904701550776),(1005,981899629007347752),(1009,70126147096801536703266948),(1010,16912711733),(1012,1117012568181407864),(1013,1612358492500041798),(1014,20804157471),(1015,8523422683936004055175),(1016,138553565913141),(1017,114861087508177387602452557),(1019,8117526758669507674244),(1020,9408961008051854213216),(1021,37783433336941040001228877),(1022,1135030266232430748),(1023,9002961468658854166676),(1024,9298280543609596903526),(1025,29058646066),(1026,572017632325533727),(1028,8560316187477793742984),(1030,507587455961990950708201242668),(1034,25703202866),(1041,1819512526996881452),(1046,1148541615004549255),(1053,981902929958592674),(1058,77380587606836833867243668),(1060,1153060607593455764),(1062,1153060607929000084),(1063,136349240860792),(1064,123314344747336099095494722),(1066,170432825565215),(1067,15369674899),(1068,202318260559913),(1069,959359089606967336),(1070,69825901404201),(1072,1116972980930379896),(1074,1035926878865449012),(1075,9408961000907847622825),(1076,20804182047),(1082,1098999269653250195),(1090,1144034166146474110),(1097,941366133653930000),(1102,1139527816062607517),(1107,115461677083684206663426110),(1112,88517128732700),(1114,98967322140813),(1116,604186074244249544311061151885),(1120,123159665344633),(1121,76473782579684614331105333),(1122,572023680109699113),(1123,1720444885033271358),(1124,1720444885033271327),(1125,68010231742057156204011572),(1128,15348254076461151551536),(1129,3023205),(1130,75264635322571110884180116),(1131,13209264929842041241638),(1132,3383607),(1133,98966717513780),(1134,8302016732799110881332),(1135,1153061708313116883),(1136,1720545490481430590),(1137,188574767759422),(1139,20804255797),(1140,3383679),(1141,3137917),(1142,116557091602462),(1143,981897982156251301),(1144,117112082702469),(1145,138003004956805),(1147,37783433363966486458892368),(1148,134702322122872),(1149,15237582618668393226302),(1150,25703686248),(1151,9003002016998620569748),(1152,1153061709319930076),(1153,140754200363221),(1154,67706634867760089721995304),(1155,101712879058984),(1156,1148557009576796380),(1157,140204713124072),(1158,73752739705359132359704672),(1159,13577348634285194215472),(1160,2548021),(1161,17181909161),(1162,9003074083391570215081),(1163,1044962122311327910),(1164,1153045214430617760),(1165,1612459099424612393),(1166,139102516822221),(1167,1153061709319930092),(1168,120960574963893),(1169,210015244730462),(1170,4685968442362444513312),(1171,8781690632659352674449),(1172,2629943),(1173,106389051217826614903808017),(1174,81919253839900),(1175,1121530463003279529),(1176,959359089606295592),(1177,13577375661930608123949),(1178,1724939137671037008),(1179,136905640345652),(1180,136905573728425),(1181,1116974629257904180),(1182,139104663568468),(1184,139104663273524),(1185,1143996227424780340),(1186,262470492037476332793191841836),(1187,9335047913926496256052),(1188,1333121018595975206),(1189,117110337872019),(1190,1153060607123431581),(1191,8744783632610385698964),(1192,963872030854643752),(1193,7674732831760427630725),(1194,756693250768879644),(1195,127557107761288),(1196,3416373),(1197,210560637861920),(1198,725132871756660764),(1199,8301958159064376705157),(1200,11275468849),(1201,3449209),(1202,21542936680),(1203,544992733677617184),(1205,170428463538214),(1206,1144051206965936168),(1207,138550545121309),(1208,9335052421375286984858),(1209,1153061707440586911),(1210,1008908029410410536),(1211,120960709206197),(1212,38388006954236044078727216),(1213,67705159105705198093844512),(1214,9445872513899069612189),(1215,138550545973300),(1216,117111746961556),(1217,1441221706256875551),(1218,117658213859381),(1220,1121512867863625780),(1221,138552827101237),(1222,170432825540646),(1223,138552692867125),(1224,1153061709319880926),(1226,828755250907422853),(1227,14610321265866765189166),(1228,1148557009174143198),(1229,9445872504003733717197),(1230,76171329691790631067287748),(1231,1139531116677685405),(1232,1044962122310926471),(1233,9335151507164830122189),(1234,1148538315798208669),(1235,314470321581096005162735452204),(1236,1153045214430232721),(1237,1711437685778645084),(1238,170432825565222),(1239,9335151503865624019122),(1240,9150598493085333971064),(1241,175926021529632),(1242,14020088513049064480837),(1243,4685941425714630213670),(1244,138549136490620),(1245,3547445),(1246,1148555359906676799),(1247,940942028867007175288410570820),(1248,13614134027244725207072),(1249,9482747975546707083364),(1250,9150287688079015387221),(1251,1135044007711440948),(1253,544992733677486097),(1254,990879889489010821),(1255,9003074083390563582116),(1256,572013783363788831),(1257,1076480171736342663),(1258,4686017987458051325990),(1259,20804059167),(1261,262463237744544753136515039236),(1262,1819630178431926301),(1263,9371909852130196578344),(1264,936835043887792261),(1265,136904768659640),(1266,257522057164172478927826354196),(1268,1134986279256465449),(1269,1135044007711178792),(1270,140754200363177),(1271,170427859386399),(1272,1720444884831887391),(1273,1711436586065633372),(1275,65894242622850079749456006),(1276,136900540366996),(1277,16712007861),(1278,38388006945228844958466096),(1279,210015244755038),(1280,1720444885033295959),(1282,34088081997856),(1283,120960574455877),(1284,16711983288),(1285,604184865318402917431044898984),(1286,267426484283635801780595769380),(1287,139102919499972),(1288,1026919679208005684),(1289,1720444884832018526),(1290,3137895),(1291,140754200207544),(1292,1121523316177813670),(1293,1026940575633997924),(1295,123709756727494),(1296,139652406214782),(1298,101167217672229),(1299,139654017376430),(1301,136905574113464),(1302,1148557009174143191),(1303,33249445004553216239992870),(1304,7859141737249454235781),(1305,9002839869819446362245),(1306,1720444885033213983),(1308,69827109388382),(1310,1153060607928934560),(1311,633901773896676297839133237289),(1312,9445746396066401747101),(1313,101165808459909),(1314,140204713124024),(1315,9372081014208897974367),(1317,101167217803421),(1318,9408979024647776305248),(1319,9445746393866841620625),(1320,12819169447),(1321,1153061707440578720),(1322,1035944471051493460),(1323,1044962122310688903),(1324,117112082825397),(1325,37783433354957087375491120),(1326,3023169),(1327,1022418282630906004),(1328,118211795779765),(1330,8449437547608159715461),(1331,1153045214563803169),(1332,13208364209916567396390),(1333,1044962121102721159),(1334,13577375661930608123952),(1335,1148555358832025663),(1336,8117310574342186369157),(1337,20804059155),(1338,138555176722588),(1339,1153045214430208095),(1340,9002970490149545255045),(1341,138549069578270),(1342,126454307201126),(1343,138553901416550),(1345,13577366648683569217577),(1346,123709488251087),(1348,9261364533069014925476),(1350,14093884498192089202719),(1351,463926291117547561),(1352,1148557009912365228),(1354,1135032458745421929),(1355,1026937271394050132),(1356,98966516506676),(1357,12080873597),(1359,14315123789751604518916),(1362,1153045214430683343),(1363,11843278096073809510436),(1364,210015244501051),(1365,20805214270),(1366,1121530459782004869),(1367,828761847977091205),(1368,126035128867289459990429732),(1369,15385071003415039746116),(1370,1153061709319749822),(1371,117110337872050),(1372,1720444883154198590),(1373,15053020599039849799746),(1374,1153045214095073440),(1375,12819210398),(1376,13577299091390624178253),(1378,139104932913377),(1379,1148557009912447198),(1380,65893984233300869403254917),(1381,20804255763),(1382,136354743525417),(1383,1153061709319929965),(1384,130307430523052),(1385,77078171589914098054824056),(1386,1720444884026662943),(1387,936862535100989575),(1388,9003002017000365400221),(1389,9335034403677772824780),(1390,9335178535360133865629),(1391,140202162667727),(1392,1139547610023633080),(1393,1657384043480211504),(1394,1144034165945630846),(1395,7637744768020833730696),(1397,127008694296791),(1398,968383331761438748),(1399,68916594074382001775976583),(1400,127557309071529),(1403,13134644787616139747396),(1404,9371954918370355814558),(1405,126035128849273411945013284),(1406,208915598762076),(1408,8781690632659889864870),(1409,3763487110841554223108),(1410,13134568226422474448964),(1411,47525377332660032134062993429921660934),(1412,13134550210374026240036),(1413,123709689569415),(1414,134702322122836),(1415,140754200207529),(1416,125908377272489),(1417,108312969494662),(1418,2576128491667288936085707345477676),(1419,77078319285482020820205758),(1420,626467786025548770678129852580),(1421,1720444884026376251),(1422,623995532539951397781544075412),(1423,626465669999504546960073957460),(1424,107598235323386771133505541),(1425,981902380337037398),(1426,31434358922440823179313160),(1427,25300549670),(1428,9335169515514481582200),(1429,76169115758204124608364668),(1430,1008898681346891816),(1431,572013784303591477),(1432,1612345298226110505),(1433,127008492937429),(1434,7748497032860723172618638663098462),(1435,1044962121573073032),(1436,1153060609606779093),(1437,77380661366798129219485894),(1438,2941239),(1439,122408425186410819356295234),(1440,10957834409676634619940),(1441,1860056471401119782),(1442,13909390027611966144560),(1444,21542453298),(1445,267426484136043858984283013152),(1446,118211795656837),(1447,127557107327109),(1449,118211594543263),(1450,9335061429123894853728),(1451,1044949476047986823),(1452,1044948926292172936),(1453,8560316187477793636484),(1454,27717001310),(1455,8560329705973257404550),(1456,8560298179126598172808),(1457,130857387729111),(1458,1044957722989609096),(1459,127557309087877),(1461,572010485298626591),(1462,463904849701183520),(1463,463897152649953311),(1464,10920940922625371480100),(1465,131407076245695),(1466,9445881522747927675086),(1467,114362498449543),(1468,26390829465631),(1469,112713230590085),(1470,123155772080181),(1471,139104932913333),(1472,68916594074382001775902852),(1473,127007553274025),(1474,1720444885033402462),(1475,4685968442361035096095),(1476,262463237744553761983627837444),(1477,210015244632123),(1478,1153060607929049303),(1479,139654017458350),(1480,14646949005897947717636),(1481,1468220762757849127),(1482,170431214927919),(1483,170431214927879),(1484,13208337187768711651407),(1485,140202431144134),(1487,9408961004756541432034),(1488,1153045214564942029),(1489,222108462866476),(1491,1153045213557817503),(1492,1720545490481561662),(1493,9445881521098660233422),(1494,139104932864184),(1497,1121513419298078868),(1498,101167217770629),(1499,92369648123944),(1500,65894242622850078675615876),(1501,1720444883154100286),(1503,13135149190774271000644),(1504,125355600846953),(1505,16980582569),(1506,13577290084191100600337),(1507,950348591616041092),(1508,1720444883556876350),(1509,1135026966690889852),(1510,55617266180320333894156328),(1511,7637744759774295195784),(1513,101165808386183),(1514,4685936921015491215398),(1515,756691059061342248),(1516,1121526065091354820),(1518,7859128219301800099880),(1519,1121527164602982497),(1520,1098999269787607236),(1521,1099004217925476562),(1522,1148557008704381135),(1524,1603340847884836900),(1525,14093884489946423287870),(1526,1008926177124515936),(1527,9224493560170953719986),(1528,9002898418264070848646),(1529,1098999269653364869),(1530,9408884439714182652111),(1531,981901280825409620),(1532,1121517267790217349),(1534,125906229469332),(1535,572010482211487775),(1536,136901345820820),(1537,123707206213789),(1538,9003056068993060470917),(1539,27918753854),(1540,1148544913002610895),(1541,1044961022799421573),(1544,139102516387973),(1545,120960574529669),(1546,69827377815605),(1547,25233924199),(1548,114362498449541),(1549,1013431976714281105),(1550,604186074354943536044875022504),(1552,314474552821487180410968883246),(1553,27649843304),(1554,990909026882805908),(1555,1013430876867518624),(1556,11363649242107862130708),(1557,8302034753246813479069),(1558,1044962121035686024),(1559,1135030815786934396),(1560,1031438677165801605),(1561,16040902799),(1562,995408230879887496),(1563,139102651064525),(1564,1148557009912316094),(1565,1044962121572974728),(1566,217711691776046),(1567,8560316187478465282246),(1568,9335169528160879116508),(1570,9002970490153370960005),(1571,1067480668794552456),(1572,16712106153),(1575,140754200461543),(1576,140752589545631),(1577,1098995421161300116),(1578,8560118009301034123397),(1581,136904701288617),(1582,1441185968370745361),(1583,1121523315238346888),(1584,140754200461541),(1585,17181909221),(1586,9002979490204390695060),(1587,1148554810553598177),(1588,122060220809351),(1589,25233924137),(1590,175928370397215),(1591,136903493353641),(1592,122060220833927),(1594,113945870671143168243367972),(1596,1139527814586032285),(1597,125908511531156),(1598,1153045214564941981),(1599,20804788274),(1600,16711999669),(1601,140754200354951),(1602,9445746397716004724893),(1603,20804788277),(1604,1144038015041675390),(1605,170431214854175),(1606,16711590057),(1607,127557309071505),(1609,1098999269652856979),(1610,8117490718327281189009),(1611,623989487504961895271482228884),(1612,92369446150184),(1613,127008962322567),(1615,125908376780947),(1617,175926021455889),(1618,136904768659637),(1619,20871848040),(1620,15906668685),(1621,1035947774888738918),(1622,32039854985043497655377966),(1623,101165808377992),(1624,1396172513494868009),(1625,9003056068993060839629),(1626,1720444885033345086),(1628,4686036001307274756144),(1629,1040445876421034153),(1630,37782953658532082238308398),(1631,140754200338616),(1632,10921017483819036778504),(1633,1337625720956297257),(1634,463926290513526825),(1636,981897982156111924),(1637,981897982156013608),(1638,98965240840208),(1639,1616862093603823717),(1641,1148522919883980959),(1642,4686017987454964064285),(1643,117111747141780),(1644,572010484828864543),(1645,564564738657305821257787383944),(1646,1139534415213011140),(1647,126458200178887),(1648,59243416400319521383055493),(1649,222108462784558),(1650,33551491928950896100589612),(1651,1603338648727339053),(1652,224857241853998),(1653,123709958094993),(1654,127557309087889),(1655,92369446740008),(1656,1013411082570801300),(1657,127557308653639),(1658,10920940892388600389670),(1659,1711436585126027349),(1660,5132068673496403010065984839123089),(1661,990879889489035411),(1662,9408979012007554154656),(1663,1008892638194090080),(1664,207266465505321),(1668,32946955232168386186657838),(1669,1657384043480219689),(1670,1711436585126060123),(1671,170431215026217),(1672,1720444885033345118),(1673,4686036011203080994878),(1674,262470492037476332793191866412),(1675,14647034586384019038212),(1676,68010268698575905854128144),(1677,13909408048608015351885),(1678,981897982155915292),(1679,122060220711091),(1681,1720444884831682607),(1683,13577375654783513657391),(1684,1139548161390157981),(1687,76171071275208273185276037),(1688,623991905946860888497117528197),(1689,1013422629388877957),(1690,21542936617),(1691,72241804224151581202047130),(1692,6383294111765882896517),(1693,1148557009912496348),(1695,9002839869819446075476),(1696,136350113235064),(1697,9150598491985956544632),(1698,123709689569413),(1699,9445881522747390402718),(1700,136349911851128),(1701,13577299093589848334373),(1702,207266465562686),(1703,70126183868677649702387846),(1704,1612345848116297775),(1705,9408879922918536241297),(1707,1013431426018943123),(1708,1026943868463816800),(1709,1139533859148005463),(1711,9408956494009484279928),(1713,9335065932723052249140),(1714,1657394489109315631),(1715,8560325195776425787526),(1716,9150598490336890830968),(1717,1720444883556818975),(1719,2535563671855448907461402672087084),(1720,9408843898519966613556),(1722,1139528365549494324),(1723,13577299091390355341329),(1724,175928370511889),(1726,1022637306046628744474680197158),(1729,810740300024455220),(1730,1657384043480358929),(1732,1720444883556876319),(1734,463926290513469460),(1737,1035920281392980070),(1738,8560316187473632854087),(1742,572013784303312937),(1743,9740317738225044078596),(1744,1139544861982810269),(1745,1044962120431427623),(1750,62870489056614781230874760),(1751,126454307012661),(1753,1139536613564719249),(1756,140754200207541),(1757,15532626910815719833636),(1759,8781695141208057848015),(1760,68010121075103512023670824),(1761,792358703388087824163717586961),(1762,68917036323302426571776020),(1763,139648446742581),(1764,572017632728621097)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2752835 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x184414b8abb040d 0x39c41883110b8e 0xd1c0c78ba30d66 0x96c29f80b10afa) (w 0x20e42fc89070382 0xb5416880251066 0x81e14f82d70f82 0xed425d83ef1991)) (q (w 0x81c41f86551872 0x210416782d70f82 0x178a103c29f020a 0xa4c305826d07fa) (w 0x195417b86cf11b2 0x24b4420815f0c32 0x13ec041810504b6 0x24449b84fd0a36))) (q (q (w 0x20cc206883f0256 0x17e448381c1004a 0x157c4854083840e 0x19542af8902820b) (w 0x39c1ee4207907e 0x3322103c207107e 0x30e41da84b7186e 0x81e41f8655040e)) (q (w 0x81c418808308ad 0x20fc522890b106a 0x20fc32a893718c2 0x81e082883e8107) (w 0x115a101c203107d 0x180c408812b075a 0x81c41a89370caa 0x80c41f863d0106)))) (q (q (q (w 0x102462488108107 0x20c420893710ca 0x81e5ae86ce8407 0x28ac5ff825b120d) (w 0x210449b85f90406 0x4aa101c1590106 0x1f041f8883f01ce 0x7f4356412b8406)) (q (w 0x80e012883283fb 0x236c3e0412b8256 0x151c4db88050916 0x20cc16c886504b6) (w 0x210441b81c1004a 0x1f2188c8110106 0x4ac417831101ea 0xb640e089b68623))) (q (q (w 0x372441a43ad8a8e 0x1f4c41b88651412 0x20c42088110622 0x3122041c12b105e) (w 0x1e6a041c083126e 0x2372095c6c90e5a 0xc4627784f3094a 0x118c52784731991)) (q (w 0x2fa2188c1750622 0xf862c08a6d0422 0x10fc226870b105d 0x9443e084930b9a) (w 0x9c44ed43fb81ce 0x10262f48c4e87fb 0x1dc2212c4b11991 0x4ae32087770256))))) (q (q (q (q (w 0x109e12185d10c0d 0x3322224c5590c11 0x178a18fc5f3063e 0xa741ab4457815e) (w 0xab41fc8b330672 0x942264c53d0632 0x132450844cb8e16 0xbf617e89aa8993)) (q (w 0x922285c8c90f81 0xf8c2bc42498772 0x10741ef882f04a2 0x35d414e83c91066) (w 0x107441943b9874e 0xee44a38d63105e 0x182e20c88308773 0x1af61e48aeb1991))) (q (q (w 0x267236fc3c91991 0x284418c85f309f2 0xfec41a46ff8a7a 0x2b7c068884118f6) (w 0x20fc1c38cc90906 0x25fa1fdc3e3099a 0x20bc1dc83fb08ce 0xfee20d841d1062)) (q (w 0xfec41983c91195 0xee61dc883f070e 0x18ea1fdcd370ca5 0x80c41e476d91be) (w 0xe9c3b642038772 0xce45d5476d8756 0x2e6c14e843106e2 0x1f9e2ac8baa8fbf)))) (q (q (q (w 0x17a4464c417105d 0x1f9c3ef88310c06 0x20f410183710862 0x19023efc29d0772) (w 0x23a446347e785b2 0x124c16e84d70e26 0x23a450080829197 0x232c3e048cd8e26)) (q (w 0x135a467c08301ce 0x233c418848b119a 0x20bc20b88da919f 0x5643d087c108ce) (w 0x1f7c42088cf02be 0x20f4101843f077a 0x1b3448347df8772 0x21043288a17059e))) (q (q (w 0x332438e88cd0db2 0x80c26687df08fe 0x20f40418625070e 0xd3c17c46518772) (w 0x122c42088df1206 0xef40b0865109ae 0x133423f829d087e 0x20f404186250406)) (q (w 0x1f7c66483ab0772 0x1f7c6648893070e 0xc9441842f9870e 0x133423f829d05f2) (w 0x20f404186250406 0x1f7c66483a70772 0x119c46442f9870e 0x2a6c10183871992)))))) (q (q (q (q (q (w 0x19461dc883d0106 0x1c0c18c85dd0a65 0x1b244de82948a67 0x296c3a285c70c1a) (w 0x20d42be854d1b0a 0x312406888110a66 0x97c2f480830c4a 0x10fc1de83cb0f06)) (q (w 0x11fc3fe83ab053a 0x197c1c3865106e2 0x20c3128203099a 0xbe61dc883d05f2) (w 0xdc41d3832508fd 0x39c3e0447f870e 0x236a328c1590a67 0x26cc48347df85f2))) (q (q (w 0x322c483489385ae 0x224e44986cf11b2 0x2c14464c30d19c9 0x1b4439487210a4a) (w 0x233627b853f0d9e 0x93412d81f51021 0x165432982cf05ee 0x14a629485250372)) (q (w 0x1cec58288c90b71 0x14fc39587290e42 0x13dc16188cd0a52 0x282441a857d0a7e) (w 0x232c42082b71126 0x232641e882b0106 0x20bc23389c713c5 0x20dc3ef87c11192)))) (q (q (q (w 0xca41a5834d0672 0x10c42178651082a 0x20c423f8cc90846 0x189410184cd05f2) (w 0xe1c1dc883d0106 0x80e1de843f053a 0xa762f983e517c6 0x80c2be86051069)) (q (w 0x20c217cc82f07ca 0xee6101841b0996 0x97c217c73f0b81 0x20cc218c3d50f06) (w 0x20bc1de85450772 0x241c30343b985f2 0x2c14390873d1a16 0xd3c41a830b0a7e))) (q (q (w 0x20f42f4829d0802 0x80c1de82f90772 0x20c214ec82f07ca 0x23a416d42f98836) (w 0x35d216dc5970e52 0xf941018bf304a2 0x20fc0418941107a 0x2a6a14ec82f053a)) (q (w 0x2b7c420434f8242 0x119c23c89ab1992 0x20d42be84cb087e 0xb143d0892d18f6) (w 0x1d3c3b083e307e2 0x24aa1dcc4c90bf6 0x8046ba447f878a 0x8063128083107a))))) (q (q (q (q (w 0x2192075c0eb0e91 0x14da264c59516c6 0xce427c8555048a 0x5a265c5ad0b66) (w 0xb645d445ad96ee 0x80461188d911d2 0x1cfe3128083107a 0x20c41e82011471)) (q (w 0x6e458047df8c4a 0x1b243ef84850532 0x80416c85fb0eb2 0x1cfc43283390b2a) (w 0x1894041883d1aea 0x1e0c32b83108e7f 0x5440aa88330f42 0x20c41e8d7502b2))) (q (q (w 0x2c4c1ae43118c4a 0x96c408855d03e2 0x6e418882f7049a 0x25943ac86c90532) (w 0x1f0403382d70bf6 0x39c071825101d2 0x20f41008d750672 0x1cfc42086250106)) (q (w 0x9c41398b888fbf 0x94c14c8295038e 0x1d6417b86c904ae 0xb5c2fd831112ca) (w 0x39c12887c10032 0x8046ba88391056 0x1f7c41b873f1082 0x8063128083107a)))) (q (q (q (w 0x2be2188c067178d 0x127c2e6473f86d2 0x13c410184ee8b9b 0x232606a8a788fbf) (w 0x6d2465cab30e79 0x94406a883d0636 0xee6100883f0772 0xc12466c201107d)) (q (w 0x233e1928c710152 0x1412075c0ed01d5 0xd421e4215842a 0x187c5d540358802) (w 0x23762f4840091b7 0xf8c5fc88cf0301 0x237e0ba84ec919f 0x16ea472c2d90d99))) (q (q (w 0x232e2cb853f1196 0x23d60b980cd12bd 0x24ae6c48a150fd5 0x7ac29b834903b5) (w 0x79e27c855f03ce 0x321a0f5c8b90729 0xb5c17b43498d8a 0x209c12d839592ca)) (q (w 0x26a249fc05f1173 0x210a4a0c17508de 0x1e9a4a3c86300be 0x23044434969858a) (w 0x261e1f489ae92ff 0x6b4005832305c1 0x36401c42e18bea 0x264e23b86388647))))))) (q (q (q (q (q (q (w 0x20624d4c49f1249 0x20f24d5c8170122 0x221a305c82f0c16 0xdba4d7c8770122) (w 0x332a1b7c0c501aa 0x206a4dec45f08d6 0x14240d749c78836 0x171c653898c8a13)) (q (w 0x276659385fa9393 0x154c3d249e785ca 0xa2413b80168f4b 0x27d614285f5035a) (w 0x13c2500c3eb0e91 0x17940174a03894a 0x28562a28d92805f 0x2d52326c46d0c99))) (q (q (w 0x155c37a4a1788da 0xc2625383088deb 0x27323b5c0090ed5 0x17b44d149cd82e2) (w 0x136e32d84da9347 0x70a05bc563016d 0x17a41a941c38bea 0x287632d884c86a7)) (q (w 0x264a3b6c4bd0ed9 0x17a446a49938bde 0x288e1e68b1e91ab 0x84a35ec3cf0d79) (w 0x17cc50542138a86 0xd1e2a183469417 0xae2270c5e709c1 0x2bf461e42b98a96)))) (q (q (q (w 0x3be2b780ee8a87 0x28c04d823d0119 0x22ac2a088a0811b 0x15be2a88826847b) (w 0x4ea514c5451155 0x5f409d4a37916a 0x133445884ec9477 0x22842a788269493)) (q (w 0x43c085864694c7 0x21fc048886e8217 0x16a45c7835694f3 0x16a62ac8243066a) (w 0x27ca540c4750275 0x15546024a878c1e 0x38c07487429517 0xa9c15282948e87))) (q (q (w 0x13e42aa8916854b 0x245e2318c7c854f 0x33f2549c2d90255 0x197448c4a9d895a) (w 0x3260648c929543 0x32aa0adc15b18b9 0x17c4384aa387a6 0x29045114ab38122)) (q (w 0x288e0ba847509e6 0x21c466e83131955 0x45a55dcab31102 0x220455d8117894a) (w 0x2aee23a81751566 0x2444408475022d 0xf34551411782ea 0x95c1e3842e9547))))) (q (q (q (q (w 0x1aac4a28d090de6 0x191430a859f0b3a 0x22944298aa90c86 0x1f3c16e808f099a) (w 0x226c0f488fd115a 0xddc32d88a91b66 0x121425584af1956 0x45c55184ed09e6)) (q (w 0x22040ba8475153a 0x12ac276408f8122 0x196c4548abb079a 0x23c0ba84751446) (w 0x22a432d8940822f 0x21c408b888100be 0x10d421d408f811e 0x11d448c84ef1956))) (q (q (w 0x21c455988a90cb6 0x32aa08bc8810122 0x137c08c842f8792 0x22a432d8677022e) (w 0x220404888711566 0x1dbc21b881e822f 0x240c4f88b0f0a7a 0x2424306889b115a)) (q (w 0xbc05a8d2909b6 0x5a43e7894d106e 0x11d432d811709e6 0x2444388ab31152) (w 0x21c44548a1d1102 0x45e44080911566 0x1a1a21acaa51955 0x10d221bc65b08ea)))) (q (q (q (w 0x2e3423a8437079e 0x28f221bc1170cb6 0x11d45c6843502e6 0x239c41b4435822e) (w 0x2854367876b11b2 0x22a43c382f703d2 0x22b416e825f086e 0x23c3c781550cae)) (q (w 0x10bc27644db886a 0x136c3e78169133e 0x32aa217c11708ea 0x45c21784ab094a) (w 0x285418a8af0885f 0x5543c3853d03d2 0x45c26e84af0f9e 0x195c45684371152))) (q (q (w 0x23c3c7843504be 0x5cc08d408f885e 0x992047c08f085e 0x26a208bc1ff040a) (w 0x17c40b426585ba 0x24dc08a442f904e 0x12a40c441158106 0x10d615e87b68313)) (q (w 0x22aa21bc0d10fc9 0x156445088271b3a 0x13c226dc55f0aca 0x51c17644df8eda) (w 0x190e3f2811485db 0x2ec3db89eb19e1 0x17a443c8937016a 0x6344f24677904e)))))) (q (q (q (q (q (w 0x13dc28d826f0e0a 0x159429f893700e2 0xd82355c5e71142 0xc2c03889f909d2) (w 0x15944f586090d56 0x353a33bc8270cee 0x2024026870d0066 0x179c4f580f30152)) (q (w 0x146c41385650bd2 0x32bc38640f38cee 0x1f944ca80710fde 0x24dc2fc88f90fe2) (w 0x3cc45589eb0bce 0x24e441340f3904e 0x20543f340f381e6 0x19de16c85cb0b8a))) (q (q (w 0x3ca355c46f1909 0x11cc3f240f393d6 0x1e1e5e584f30ed7 0x1fbe08a84b1094e) (w 0x1fba404c1730869 0x4542538809185e 0x182411684f08fdf 0xbbc2e7864f0c96)) (q (w 0x1f92116c1151012 0x13c4617864f922e 0x1fbc08a822d01f2 0x20fc6178786845b) (w 0x12a43274787853e 0x2e9c14f883f0f0e 0x2ed4386464f82da 0x32bc66280e50106)))) (q (q (q (w 0x27a41aa88a11156 0xf543048cbf0892 0xd560b680f30c9e 0x11244508d8d1155) (w 0x20fc05d80f3197e 0x11cc3db846b10f2 0x13c425484b31796 0xd560b6835509e6)) (q (w 0x193c1aa827d0229 0xd5428387d686ab 0x8b445f8cbf1142 0x112607984491156) (w 0x1f0c4558c83098d 0x75c2e885e71142 0x193e6c488aa8a0f 0x10441948507189e))) (q (q (w 0x1b1c3808a4707b6 0x222447386c90eee 0xb94079829f107e 0xd543eb822d117e) (w 0x102432745078892 0x1b243bb850710f2 0x22fc1728a4711ce 0x20fc1aa87d7045a)) (q (w 0x190a283c449053e 0x1dac5e5464382e6 0x190c2788a030956 0x112414f883f0a0e) (w 0x190c34387e48c87 0x190e224829f107e 0x1fc427784a5185d 0x141c224829f107e))))) (q (q (q (q (w 0x290421a464f8c86 0x1e540aa8326886b 0x10d45e583cd13d2 0x190c327838709ca) (w 0x20fc172826f0a0e 0xd543eb8449053e 0x8b6079822d117e 0x273436784e70f29)) (q (w 0x321c38688d90fca 0x138c193c0e901c6 0x3cc1168659117e 0x1b3a1aac0e70fae) (w 0xf543ca84e70a06 0x22fc1aa888901e6 0x4d21aac22d0cb2 0xf3c066810b8216))) (q (q (w 0x38438687e50792 0x8b427484e301ca 0x22fa1aac3550fae 0x10d6116865905b2) (w 0x3a452383ad1001 0x196445f80f301ca 0x291c1d64449845a 0x1c3445580e101c6)) (q (w 0x22fc0798bb51456 0xa7c224822d0cb2 0xd54224c083126e 0xd5611684e9086a) (w 0x236414f891b1001 0xb7427386cf0e52 0x3cc1168659117e 0x5b40bb87d70f2a)))) (q (q (q (w 0x10d604189370892 0x33cc3ca44499012 0x1f5c52384e70822 0x34243bf44e59112) (w 0x126c45086bf0a9a 0x1044185831d092a 0x2d9c033832906c2 0x139407280e10e1a)) (q (w 0x218c44483db09b6 0x3cc15982d906aa 0x1b1c38086c10e42 0x10d464388d90d9e) (w 0x136e1168659117e 0x36b409981ff023d 0x1e54231806100ea 0x1c342738327019a))) (q (q (w 0x39c07480e30fae 0x23643f286cf09b6 0x10d422482d9190e 0x8b432c88bf03ae) (w 0x4d208fc35501e6 0x30bc46a40c18182 0x14444508cc51156 0x28ec51b85dd07ca)) (q (w 0x5cc068846f080a 0xa7c53a8601107e 0x47c43c85e906a6 0x3cc0eb822d04b6) (w 0xd5c1c58c3e81e7 0x8b62378c12823f 0x1d34364872911ad 0x46c41d43278eb2)))))))) (q (q (q (q (q (q (q (w 0x43c231843c86a7 0xf9422f860486ab 0xa3e069828e8717 0xa140d68a631395) (w 0x1e540a782d7051e 0x3fc0b687d702ee 0x5b407f428f81a6 0x21e45a68888886b)) (q (w 0x22ea224c41d0836 0x225a26dc0f30832 0xfea26dc4db082e 0xd1a1fdc61f021e) (w 0x1ac44cb8257031e 0x149c337866b045e 0x1ca41548a730532 0x8be27b81c111b2))) (q (q (w 0xa6c26d8c6f10f1 0x1fb41368ab68553 0x13962fd87590d92 0x13a651885e111e1) (w 0xa6c26d84e510f1 0x2a5405b8a288a0f 0x13a44dc87d70a0e 0x22ec14d84db10f2)) (q (w 0x178451940b78552 0x1c32274c9b91192 0x141e4a58bb517a6 0x21e2293c33919d9) (w 0x107444b4643883a 0x199418c835a8c9f 0x1c321adc5f309f2 0x225a335c0e901c6)))) (q (q (q (w 0x96c50246c78836 0x2dc413815105ae 0x22ec2b784e48e03 0x1c040e088ab0fa6) (w 0x136c43c89b90fae 0x19ac44480b7104e 0x1c062b7893e89cb 0x21e4272829f1176)) (q (w 0x19ac44484db016e 0x13964dc87d702a2 0x159c0d68d2f0385 0x30bc1ac8361066a) (w 0x11ac22f85dd1796 0x202c612831b11e2 0x26e414f80d70536 0x15bc4b341c381f6))) (q (q (w 0x70c3eb82d71176 0xa6c413825b053e 0x1fdc416865c8e1b 0x11bc38584ed09e6) (w 0xda438681510f6e 0x70c3eb829f1016 0xf9422f89208e1b 0x11ac06b82348ed7)) (q (w 0x24842f08ab68eff 0x1e541e6870c8f0f 0x1edc0b9896509ce 0x1dac3bf8bcb09ca) (w 0x22ec14d856f104e 0x70c3eb82d701e6 0x70c00388970f0e 0x1c3644b89770f0e))))) (q (q (q (q (w 0x3cc45d829b0e01 0x1edc0e187d702a2 0x1c0644b870d08de 0x70407989d91175) (w 0x22241f1833f1156 0x15bc3eb82d70e02 0x22ec14d81c3104e 0x1dac3bf8bcb01e6)) (q (w 0x96c4b341c3912e 0x22ec2b788b8867f 0x11bc3db815101e6 0x10d2380c8970e1a) (w 0x17dc06b816d09d2 0x1f5a21ac1c3112e 0x141a21ac4350e02 0x259427344e981ae))) (q (q (w 0x22246328a608a0f 0x70c21a80b70e03 0x19aa05bc5f701ae 0x106c44481c3969a) (w 0x13a414f88bb086b 0x112445d44e9816e 0x35c20d87008893 0x2812380c0b70bee)) (q (w 0x5c40e0879504b2 0x13943e987b71156 0x1c0445d81c3000e 0x3e43eb814f05ae) (w 0x2da272c82709d2 0xaa44444435886a 0x139421a88bb0386 0x1ff41a18c968387)))) (q (q (q (w 0x17dc385831b1456 0x3e407280b7099a 0x35c07389b901ee 0x112427481c302ca) (w 0x2de0e180b71372 0x35c46480290ffd 0x2dc32141c38bee 0xccc1248b008553)) (q (w 0x2344f088ab0956 0xf5403a81b90382 0x139c36487950532 0x15bc2fd89650eb2) (w 0x225c6018173104e 0x19ac03380e9083a 0x222407387d705ae 0x92605b887909b6))) (q (q (w 0xa6414a827313b5 0x1d6416082b50d92 0x22cc413856f0bf6 0x193a1a1c2d710c6) (w 0xd0c14d8435851e 0x6403382490f6e 0x2224073866b0fae 0x92605b887909b6)) (q (w 0x222414d84350cd5 0x1c405b887909b6 0x25e04b81788687 0xd0e64683431175) (w 0x238221ac5d30ffd 0x2ed4335444985ca 0x222412488bb053e 0x92605b887909b6)))))) (q (q (q (q (q (w 0x7040a78b790fad 0x23e451588ab04b6 0x209c12488bb053e 0x136c44480e70686) (w 0xa3a1a1c0b710f2 0x136c444866b01ee 0xd0c12480b710f2 0x3de1548342816f)) (q (w 0x2da147c2d70a0d 0x3dc44b824901f2 0x3de19b835e816f 0xbe20fecb8b03f9) (w 0x92620e882f0772 0x1aa436e42a99066 0x27cc0c986110c4e 0x1c842be854d1562))) (q (q (w 0x109427642f98ec2 0x108c49681731302 0xef417c843f08b6 0x92441987f3073a) (w 0x1d543a08a831a16 0x1d3c390876104b6 0x20bc2fd8a9b058a 0x20e4415854d0afa)) (q (w 0xa8c5214249919a 0x182c0eb85d704a2 0xd3c3d085f907e2 0x92612482a9119a) (w 0xb743e0816909e5 0x110c68688331a26 0x10fc1de87f3128a 0x1e845438d0b1a4e)))) (q (q (q (w 0x18fc39087610e82 0x31ac3a787550572 0x197430782c3056e 0x20e42fc82491082) (w 0x15f4312854d1056 0x13fa124c25b119a 0x24b403e42b991a6 0x2d5a03ec82f0242)) (q (w 0x1f454d42f9867a 0x20dc124883d119a 0x149c20b883080fb 0x9441983c50f06) (w 0x20f403e8559077a 0x78a1a7c8370492 0x14402e806706ea 0x20c419c80e306ba))) (q (q (w 0x296c313830b082e 0x15640128833089a 0x1cf439087450d4e 0x15f42a6825b0b82) (w 0x20f403e834f119a 0x1aca03ec8370492 0x153417d8a830b36 0x20ba17dc6130c22)) (q (w 0xd3e21f844d0e66 0x1f427b872f0599 0x333418583590652 0x15f468583bd1b0a) (w 0x94419854d119a 0x5a1bac249107a 0xb0c17d43b9809a 0xdd43b3834f13e6))))) (q (q (q (q (w 0x96c03e88390616 0x15f468583bf1536 0x94419854d119a 0x15a17dc249107a) (w 0xb340f18193007e 0x1a0c27b81c1068e 0x1ca43b3813706ce 0x1c9c38f87250d4e)) (q (w 0xefc1e082fb160a 0x20ac41c8d0b1b0a 0x20cc12d807d0a9a 0x15f4124883d004a) (w 0x2e5c1174057919a 0x1d14364882b1072 0x11745f481930e76 0x2a6c1a789f30b8a))) (q (q (w 0x1f43908b050616 0x94419854d0afa 0x1cf43b08249107a 0x15e41a88cd00ae) (w 0x1a41b0407d8abe 0xe24289422f863a 0xbee2f38c488493 0x86c0fd81d503e9)) (q (w 0x1c1419d8317036e 0xa8462f835f06c2 0x6de17d856500e2 0x354416184911289) (w 0x1ca45a582b7026e 0x1cf439d844d0ec2 0x14fc46e8bc5105e 0x60c41b83eb09ee)))) (q (q (q (w 0x20ac41c833b0672 0x20cc0b080830afa 0x255a0eac25f004a 0x3ac3e081d500e2) (w 0xddc17d88350aca 0x1e0c1c28203077a 0x3392075c1b707a2 0x4dc15b85250586)) (q (w 0x1cf439d87610e52 0xca427b853f178a 0x1a462f835d106e 0xe143c1825f01d6) (w 0x20ac1bb81b707a2 0x15f42b280251066 0x3ae04182fb106a 0x2bec368872b0a51))) (q (q (w 0x178c2fe8705031a 0x80c14e843d0eb6 0x187c29f84f707d2 0x20c41b83031082) (w 0x4de01288330ca2 0xdc0dbc2a11a9d 0x187c5d5813706c2 0x13ec18188411ae2)) (q (w 0xccc19c883b106e 0x20d42b287e10652 0x14075808305f6 0x146c0db413780d2) (w 0x10546b8865e836f 0x18942e885dd0c06 0x2a0eac0250106 0x90c13c85a51736))))))) (q (q (q (q (q (q (w 0xdc0db883703aa 0x1a409b835d0636 0x15940128833000a 0xde12880eb05f6) (w 0x224a034c5e700ad 0x17e407387c102b2 0x20dc50480251066 0x204402b80370f0a)) (q (w 0x5645bc4037806e 0x312450540eb8382 0x157c18c83610406 0x20ca09bc0570bd2) (w 0x20c44178025082e 0xe2428441b7806e 0x2f644ce83450446 0x327c02b41d583b6))) (q (q (w 0x4dc02e80670e92 0x241c20b882f125a 0x20c401288330bf2 0x1a43034025806e) (w 0x6da01bc02500fa 0x9401b881118de 0x178a012c083058a 0x20f201bc0b30eb6)) (q (w 0x18e2034c0250552 0x5a43ef407d8baa 0x4de16a86688107 0xa9a0dbc55506b5) (w 0xf403441db8372 0x28442be8430807b 0xf9420285f3106a 0x80c1de8d75107e)))) (q (q (q (w 0x20f44188419105e 0xe1436f8069004a 0x20c420c882f0806 0x80c012883d00d2) (w 0x24b46ba896e8407 0x20f441884190406 0x11bc46f4203804a 0x20bc0c28a9a8437)) (q (w 0x20fc03488310832 0xc4c012883d1aea 0x20c420c882f007a 0x2a6a01ec025107a) (w 0x1064417803d0436 0x35d441f80691062 0xf61018025107a 0x61616b81551395))) (q (q (w 0x6143e084b51855 0x20bc16287a108de 0x20fc03488310832 0x80c012883d1aea) (w 0x1d2201ec03d0f06 0x17cc117846b10ea 0x284437f83191936 0x35d429e8d8307f2)) (q (w 0x20f44188419105e 0xf41018069004a 0x1af4034403d9082 0xf540344203807a) (w 0x1e0c0c285328437 0x80c1fc803d0436 0x236a101c025107a 0x7b45b3421b86e2))))) (q (q (q (q (w 0x3fc05183b30546 0x184066807513c2 0x118c0748cc90e92 0x5dc2768a9908e6) (w 0x1a4256802501c6 0x28e1018841007a 0xf425682031855 0x28120f6c0691082)) (q (w 0xb5c1fc8a1103b6 0x7b43e0818502aa 0x9441e803d04be 0x76e54d80a30f06) (w 0x2d9c3e0853d0309 0x3a441d874901ce 0x38c54c847308c6 0x80c012883d0fc2))) (q (q (w 0x1a40ed80a30f06 0x279a01ec8cd007a 0x39c58087c10372 0x165401e8025107a) (w 0x20f42648a108147 0x142a0edc03d004a 0x1d3424284af11d2 0x1a40ed85fb0146)) (q (w 0x9441e88cd007a 0x20440db80568147 0x1a41e783131976 0x189437f88cd0c4a) (w 0x15e012883d119a 0x62c1178a011509 0x106441883410d7a 0x284427c8057105e)))) (q (q (q (w 0x9441e853d1b06 0x15e01e863d00d2 0x20f443283f903dd 0xf416c88cd004a) (w 0x2a6c04187c0836f 0x12144748831146a 0x7bc689874d0146 0x19740db80570bf6)) (q (w 0x1a4466862505b2 0x9441e803d0c7a 0x19743558a9a80af 0xf4312863d00d2) (w 0x2a343e080250c16 0x17ec3a688e91062 0x9441e8d13090a 0xb6402b8339007a))) (q (q (w 0xf9c3a44083807a 0x20bc37a838b063e 0xcd419e88310832 0x20f46c18a110672) (w 0x15e02b8069004a 0x20a034c2d903dd 0x20fa02bc8cd00ae 0xf4432820100d2)) (q (w 0x9441e805707f2 0xf61cf8524804b 0x15e23084711645 0x2c8a034c37f1369) (w 0x4aa041c4a70962 0x28e16c81c11392 0x9415086eb1315 0x1e2a0dbc55913f6)))))) (q (q (q (q (q (w 0x53c0b882f70cf6 0x9bc16c8b4883b7 0x6fc00f8d9e83db 0x199c39281e103ca) (w 0x15340f682f70692 0x96c67186810322 0x7e35f888305b2 0x1afc67186811b3d)) (q (w 0x96c0f081bf03ca 0x652100c1910a9a 0x80400d82951222 0x9bc2a683490cce) (w 0x6e44182d904b6 0x16744748ab91a11 0x6c17b89250d9e 0x338c00f857f167e))) (q (q (w 0x211c44186bf0566 0x21ba00dc2d904b6 0x227a00fc05f0832 0xea450d41958836) (w 0x80e25e8ad28403 0x5a117c27307f9 0xa76072825181c2 0xaa644484db10f1)) (q (w 0x1bf217dc4b70435 0x12a41aa431f8ba2 0x71411582388693 0x8ae17182310b42) (w 0x8c607183390b59 0x5a11ac46b0469 0xb8e071823981d2 0x2fc4298434f976a)))) (q (q (q (w 0x106443d43558bee 0x1e9a1bac88b06b7 0x2fda1bfc7a90832 0x21c21c2cb230832) (w 0x22021fcc8810832 0x356c43e43fd9566 0x7e00f887e884b 0x7ee2d981fb1839)) (q (w 0x225a218c65b1719 0x24443e444381e6 0x12462f2816e88b7 0x12be60980c9002d) (w 0x23a405882d701dd 0x3be36887210d9e 0x3ec1ae831b002d 0x156419c80e301d2))) (q (q (w 0x13961e984f28993 0x2d82274c4750c6d 0xce42ee841501f6 0xc7c51545078dfa) (w 0x142615f8024863f 0xaa285c5eb1455 0xb0c359402b81a2 0x1e9c04887a88a4b)) (q (w 0x156419c82788a4f 0x17441ef86090c92 0x15645158339084e 0x109e030801684f3) (w 0x1422294c417102d 0x1bb4099450b8a16 0x17942fc890c8a67 0x118c005456f912e))))) (q (q (q (q (w 0x2e3c1af45a188e6 0x131c12280450b5b 0x2a0a122c4f91432 0xafc26d44c784b6) (w 0x9444585b38122 0xa8413c45c59902 0x2e0a13cc5c507e2 0x9e444c8aeb1912)) (q (w 0x288213cc5c50672 0x313c2ac84dd16ce 0x1bf42ee84150ba2 0x13762e2833904f2) (w 0x1ee445f84690275 0xc415e82bf15ca 0x1cfc5b38c3b0752 0x3d407c80fb004a))) (q (q (w 0x137414f80e71442 0xc7c37e85dd082a 0x171419c855904f2 0x79c0e685ac84f3) (w 0x1e945048785054e 0x17142ac833904f2 0x734037887a839b 0xf9c39b802483cf)) (q (w 0x73443d855913f6 0x1376640850884f3 0x16b613b80cb0519 0x18e03180590e1d) (w 0x250c137819113c9 0x11942e2c405016a 0xf9432f854d09ea 0x22141ea830b0316)))) (q (q (q (w 0xcf417c835d0796 0x228c2ac84090bd2 0x73443d812d0cca 0x197a2eac1e71052) (w 0xd8444283d5141e 0x15642ea80170636 0x9e40e6887b0812 0xe1c27183d68bab)) (q (w 0xcf419a80170e16 0x197a2ebc36106ba 0xaf401245e389c6 0x1ee412185df051a) (w 0x178c232847b13a6 0x17a427183ff1132 0x5c19e835f025a 0x10242ea85d70636))) (q (q (w 0x73443d855904f2 0x177427a85c48bc7 0xf5c2a683ab0486 0x4b433288a30bd2) (w 0xd7c189830b1052 0x175c18d8017067a 0x156413c840903ce 0x22642f181cd10f6)) (q (w 0xae468545c58baa 0x62c2a6857d09ea 0x171456283c901e6 0x5c19e835f077a) (w 0x17542eb830b0636 0x199445184090ab2 0x20a40e6887b025a 0x32220f3c27903ce))))))))) (q (q (q (q (q (q (q (q (w 0xc1a081c4e30206 0x237438585dd14ae 0x9c38742b98ab2 0x177429c8bb3008a) (w 0xe1c1eb85a90756 0xd4408188990572 0x1564204880f069a 0x79c03181cd10f6)) (q (w 0x19c387404584f2 0x79c2ac8357067a 0x1c6a022c04504f2 0x9e40f380450636) (w 0x26fa022c1cd10f6 0x18e2be87210ec2 0xd7a081c5e917c1 0x7361ae853913a6))) (q (q (w 0x79e15f8c5b0049 0x79c037849110f1 0x79c248844280df 0x1bc20b81b683cf) (w 0x1df4322406f83ce 0x6de16c8415090a 0x99c07f81710fc9 0x31540f9819d0066)) (q (w 0x14bc071801700ca 0x2e7c4338649082a 0x18242f285d3008a 0x5bc2e883410542) (w 0xce40db419d8ab6 0xafc22141e78b2a 0x17940f3824304cf 0x156c0b785d10ba6)))) (q (q (q (w 0x6740378c5b004a 0x1be0378c5b004a 0x9120b7c45b10d9 0x154c27c804f144e) (w 0xb6416a85a2809f 0xa541178298833b 0xb6402241e78162 0x9e62f28c4e845f)) (q (w 0x1e8c01282bf0886 0xd0632a82668573 0xae41a08c810049 0x110a117c22f0573) (w 0x1e8c01243418a16 0xae432f82bf069b 0x27ec01243518c4a 0x27ec643802486af))) (q (q (w 0xc1c02682fe88b7 0xbdc0a7813b0062 0x177422d88d90d9e 0x11ec064843b0806) (w 0x9415e87ab01a2 0x244436855913f6 0x2646d640c98bca 0x2fb437681ff022e)) (q (w 0x1d4234847d0266 0x1f2c273878d139a 0x3ec073874301c6 0x96c17b814f01ea) (w 0x9415e87ab1036 0x21f42f289fb0c0e 0x236436780450192 0x2662ac881b04b6))))) (q (q (q (q (w 0xa54012826d1559 0x21f404c8743190e 0x96c2f280450192 0x2dfc01240999036) (w 0xd4404c84428193 0x8bc004806f0572 0x540c18ada8133 0x11c4236800b0022)) (q (w 0x2645628340822f 0xae614f8508845f 0x2645628443045e 0x8be0b98c988133) (w 0x170c27a88e91669 0x2d461489e50d6e 0x9bc46e84050616 0xd5401242ff8322))) (q (q (w 0x15644fd81d48683 0x51418c84f90bce 0x75607d8c5e828b 0x354a1a8c3e50e11) (w 0x295c5354355866a 0x12464fd850888b7 0x5ac0728aaf04a1 0x142e5128afa84a3)) (q (w 0x33c5578bd30305 0x9e20c1c29f01c6 0x137413cc8a11386 0x14be03787850c7a) (w 0x1bc48581450551 0x14bc13c855309ba 0x7ea0a2c63d09ba 0x154c27c85e713f6)))) (q (q (q (w 0x2f2c2708ada83f7 0x9e44d1865e84f3 0x1e143dd82450762 0x133403784f917be) (w 0x9e62ac84dd0132 0x31e4297c2bd0f59 0x24466c886f0f9a 0x9404c80450012)) (q (w 0x207426e88a104b6 0x5142ac89fb04f2 0x80420a455b80de 0x75428385dd19da) (w 0x156c43f86fd0672 0x27ec13c88a10dd6 0x264266806f0ab2 0x2daa100c14509ba))) (q (q (w 0x11407387cd0926 0x207412d8099028a 0x14bc012427980de 0x21bc5bf87cd18f2) (w 0x9e443f809119b2 0x24450881d04b6 0x51402284dd00de 0x13844ce42798132)) (q (w 0x13862f3836d0632 0x186c5f780af04f5 0x1384154804f040a 0x80427c855313f6) (w 0x9e4037814509ba 0x4e415e8526809f 0xc1c5458033116a 0xdc317804f07da)))))) (q (q (q (q (q (w 0x1384154861b03f6 0x9144fd833d004a 0x13740378009189e 0x179c1008371028a) (w 0x9e45ef855309f2 0x1bc13c87850132 0x124c69d80448067 0x92027c5e50132)) (q (w 0x1e62057c1710306 0x51617b898302be 0x170428083c10ae9 0x248c5548d090b86) (w 0x23a439087411572 0x1b542b6859f0b3a 0xbdc49286cf0da2 0x60e16c825b0162))) (q (q (w 0x20620fdc47b0f51 0xf9417f401b8036 0xcc04c86e91a3a 0x102432a80450bd2) (w 0x8062ac89fb004a 0x80418983d106c1 0x26404f806d185a 0x344157409f8ab2)) (q (w 0x60c0a7809f0876 0x13f404c854d057a 0x102432a80450066 0x27e2ac89fb004a) (w 0x235400883ab0485 0xd4425785dd0626 0x11ec21d873301a2 0x32642f485590132)))) (q (q (q (w 0x27ec012806f013e 0x11404c848b0ab2 0x6a04fc4090caa 0x27ec012809f0992) (w 0x2640378655008a 0x10242ac89e30066 0xc2c5a08948813f 0x13d429c8bb30372)) (q (w 0x54c19a85a50bba 0x3441a889811796 0x197c2a682bd0f6e 0x209c1a180250322) (w 0x17e42f48409013e 0x137404c84cd00de 0x4ea04fc5590066 0xea40188bcb085a))) (q (q (w 0x10545b38a751876 0x3e407a80fb03aa 0xce418f85dd0cd6 0x137403782a90dfa) (w 0x33e2100c09f0ab2 0x816234861b02e2 0x1e242a681610305 0x6c4d580910916)) (q (w 0xcc04c84cd0a0e 0x17940378607013e 0x8042ac890b008a 0xddc43989a68487) (w 0x6c56d809117d6 0x6e16c8ab90162 0xce40ea800b16b5 0x1ddc15d82b30036))))) (q (q (q (q (w 0x2641028c870d92 0x114019809f09fa 0x90c0368c2d1216 0x156410085e50c0e) (w 0x179430380f500de 0x326200dc5590402 0x3ba102c01b00de 0x51420a842d009e)) (q (w 0x15342ee8d1d0f32 0xce40ea80e704b6 0x64415e85270dfa 0x1b4616801b040a) (w 0x242c02282d90486 0x156403780990c0e 0xcc10085e5013e 0x53200dc2010192))) (q (q (w 0x432019c08905d2 0xce019813300ee 0x27da022cd4516cd 0x13e1e783c91616) (w 0x1be19e8a5706b9 0x209a044c00b1771 0x12c0e6409999de 0xb143d4409f8086)) (q (w 0x26c10e80808193 0x44323409b8142 0x11cc6ab84630143 0x28600a80a081df) (w 0x2220a2c17509c9 0x167465e40118022 0x18d421680a08113 0x186432a85e507de)))) (q (q (q (w 0x7260e4898c829b 0x736234847d0141 0x75623284770141 0x282100c3391735) (w 0x5142778919094e 0x1ae452980ee828b 0xb143dc42058cb2 0x17041bd8ce4843b)) (q (w 0x84416942438b76 0x32d45f485bb0dc6 0x23a439187410262 0x1d7c3b287671732) (w 0x333c27b8a8711ee 0x183c29f857d0b2e 0x91632d89ec8423 0xafc13ccc8d0049))) (q (q (w 0x9162b2824501e6 0x46210ec1730439 0x2c2c07b41198cb6 0x2f0c32f40f78142) (w 0x9ee31e82451226 0x20a2157c1c10b5d 0x812169c81b18ce 0x294c4de42e982e6)) (q (w 0x326217fc6590d72 0x4da174c81b05d2 0x142d5413785a2 0x2ecc18889fb1ace) (w 0x215c18c855f0036 0x174026835c863f 0x157c18c831f10b6 0xd0e20688170fba))))))) (q (q (q (q (q (q (w 0x332a1bbc31b1acd 0x13cc27783cf094a 0xd4202437b957a 0xd630d84650bde) (w 0x9413680d31801 0x1ddc3648c87052a 0x7743df86ef15aa 0x206c2cb80e701c6)) (q (w 0x209c32a865b1052 0x136026801b103e 0xfb600d84a70435 0x2bda204cdb90049) (w 0x23ac54344778a7e 0xaae23282aa894f 0x12f431d83b11321 0x12be19d8b7688cb))) (q (q (w 0x2c74200885b070e 0x205a264c31307c6 0x17ec20e803b055a 0x137606889808077) (w 0x101a1ddc3bb0e15 0x332a203c5cf0bb2 0x2f041e783c90716 0x3a437744e1904a)) (q (w 0x1da40d744e581c6 0xa42c7846b0dde 0x13e41b0850f133a 0x13842f983190cca) (w 0x209429e8bc1142a 0x16046a5850089eb 0x149e20c88188a0f 0x1064217452f902e)))) (q (q (q (w 0x207c00d8824885f 0x15661a88dc08aa7 0x1bba2adc3191415 0xf8c6298c450152) (w 0x1d345ae88288aeb 0x2f0466585fb15be 0x163e1f18c7b18a6 0x17bc2fb8509104d)) (q (w 0x10040218c348b53 0x2b7c66583130aea 0x14b4665440187c6 0x3a43778575004e) (w 0xf8c20a85310152 0x9c1ff858e804f 0x105424285a9085a 0x2f0451c402787c6))) (q (q (w 0x10542428027055a 0x1002013c82907c6 0x16a401380a99736 0x1b841cb832e804f) (w 0x141c413868d0a3a 0xffe21f8821150e 0x31ec1ae804317b9 0xffc40e83190abe)) (q (w 0x148c0e2852105be 0x1ddc36482990082 0x1d7c38f873b004a 0x2d740db86771792) (w 0x12141f1840d05b2 0x2a44148597064a 0x209400d881f0bd2 0x9216fc329004e))))) (q (q (q (q (w 0x6dc16f83259242 0x207c05488290b2e 0x9c412801b0bd2 0x3532013c3e30652) (w 0x28542fd42df85b2 0x10060748bd687ff 0x189404c80cf0a11 0x37606e80248a13)) (q (w 0x14863128099057e 0x207a291c6590f45 0x20a432e85970036 0x14c614480248a5b) (w 0x2074144850b180d 0x17ac4fd8a090a7a 0xb5c15f8025120e 0x17e407387bf0a12))) (q (q (w 0x13222bac827102e 0x314c1b684cd01a2 0xdb62ba85e907c6 0x17e44838cd71a7d) (w 0x24c401285e907e2 0x132641382bf104e 0x922c7c4171031 0x132429440cf819e)) (q (w 0x209a1b6c36d1032 0x39c3df44c98a12 0x187c22b86ee8a13 0x2a427d8ccb0676) (w 0xf8c63d8adf0636 0x6d42f4836d0036 0x332a0dac4c90aea 0x84440e436d897e)))) (q (q (q (w 0x10fc0da882918f6 0x208420685750302 0x132400d881f104e 0x84613b8024836b) (w 0x17a42fc890711fd 0x18c3604277804a 0x178452c830b0fda 0x278c29e828904da)) (q (w 0x9dc21f8343103a 0x942f585f9120e 0x1efc15f8417102e 0xd0e0da858e8513) (w 0x241c07f81c3176d 0x255415f81c3804a 0x205c090813d0bf2 0x6d440c82890686))) (q (q (w 0xa2604c88270992 0x21ca1a1c5cf1511 0x1d8a22bc8b300be 0x69c01244bf87a6) (w 0x66e0cd8024834f 0x9214fc29f0049 0xa2c0124287850e 0x35e06b80248517)) (q (w 0x92146c28d0049 0x3640124285850a 0x30e061802481b3 0x92065c0cb0049) (w 0x37c01240d381a6 0x13262f5802481bf 0x9227dc5f10049 0x17d401245298bee)))))) (q (q (q (q (q (w 0xa6e14d80248aeb 0x920d0c1a10049 0x9d401242838506 0x68e0d1802484eb) (w 0x920d4c1a90049 0x23cc01241ad835a 0xa8e13e82a28b1f 0x920d7c27d035d)) (q (w 0x9f43ad45a991f2 0x16be52c80248b57 0x922e2c75d0049 0x297c01245d194ca) (w 0x175e58680248bab 0x922f1c8f10049 0x2ed401245eb92fa 0x47608e80248be3))) (q (q (w 0x1f8a2facbfd0049 0x2d3401245f784fa 0x182e4bb80248c07 0x92262c4c50049) (w 0x2abc0124611994a 0x189e4a680248c27 0x92086c10d0049 0x2274012463b9496)) (q (w 0x2ae05580248c7f 0x92063c0c70049 0x98c01246439816 0x191e69f802484c7) (w 0x9211fc23f0049 0x252c0124649956e 0xc8e19180248c9f 0x7aa170c2e10049)))) (q (q (q (w 0x27d401241eb84fa 0x19963b580248ca3 0x9205bc0b70049 0x9f401b4435886a) (w 0xd3e1a78024806f 0x922d6c5ad0049 0x944012466b8efe 0x142e285802484a3)) (q (w 0x92019c0330049 0x9f42ad467b95b2 0x148e291802484fb 0x21c2012cbcd0049) (w 0xa322adc8770036 0x13e45454681831a 0x1d3447483788d57 0x33821bcc7550e82))) (q (q (w 0x18a414846b3819a 0x282148c44708aa 0x1f1a22ac46708f2 0x2db223cc05f0122) (w 0x24444046b784b6 0xf2435a46b98ab6 0xe743f989448d6b 0x15f42638d0b046e)) (q (w 0x25141868062846f 0x15f43b08cf71ade 0x1af613a828c873b 0x13c435a8aeb0435) (w 0x35a4279421b895a 0x1afe55e8d431482 0x14922b4c48b0ad1 0x30641184525856e))))) (q (q (q (q (w 0x294432942318672 0x54c2d2855d1602 0xce420a85dd0bb2 0x139c14889f28dbb) (w 0xb5c12d82950b8e 0x161434d82168523 0xf8c56f42178afa 0x314004836a8d37)) (q (w 0xc4c11a84af0e16 0x1c2c11c436b879e 0x10f236fc0c5095f 0x12bc00a84a5015a) (w 0x1b7c20285cf150a 0x282056c3e306d6 0x11ac22f83e3150a 0x11c441d40ad815a))) (q (q (w 0x1724166436b88c2 0xa7221ec7290526 0x24426d44af8be2 0x347c07c828a89b7) (w 0x5dc30940f987be 0x137e25684de8c27 0xb9624982e517a9 0x1ed236fc5cb052d)) (q (w 0x14cc09d46e986fe 0x1bae2f28d3a8a67 0xafc15e81fb1111 0x1bb632d898a83f7) (w 0xafc3d484e91111 0x19f4274c57b057a 0x6c44088190dda 0x1bb6443824510fe)))) (q (q (q (w 0x2204122885d1031 0xbbc445887f0036 0x221c376829f0992 0x171c1db820a848b) (w 0xede16c812b05df 0x1b14095872f0415 0xb644d685970257 0x165c0e08a928ddb)) (q (w 0x183c37ec5470deb 0x196c32c88891116 0x6c440881918c6 0x24ba37fc887048a) (w 0x9142f386ff0542 0xb5c3e44245910e 0xafc13c88868dff 0x291413d888a84f3))) (q (q (w 0x9e444488870542 0x9ee15b8ce484f3 0x21f44728b430d9d 0x9e440c81c1048a) (w 0x1c06443801b1102 0x9e440c8493170d 0x221c00d88810b2e 0x1c160a7824510fa)) (q (w 0x318c08a8a3f10fd 0x9e440c801b1102 0x222c32a8619005e 0x1c1644388890e0a) (w 0x322384ca0910fd 0x91443e82d703b6 0x221c00d88810a8e 0x15f413c881904b6)))))))) (q (q (q (q (q (q (w 0xae444387090e0a 0x3220edc705110e 0xae60ed87c902ca 0x1ea444382bd053d) (w 0x1c160ed87c902ca 0x221c00d85471101 0xb32384c2791032 0x1542e482730ce2)) (q (w 0x1c24592898d00a6 0x1b3c24788d90e52 0x70416c88e50e02 0x21f400d8881108e) (w 0x1e2c12c814f048a 0x1f2413c881902d6 0x1c14522888b03b6 0x76e44382b91112))) (q (q (w 0x28fc43f8c63110d 0x9e440c801b1102 0x222c32a8619005e 0x22040e086ed110e) (w 0x9e440c88870036 0x6c44085471316 0xbe13c8819110e 0x22042f880eb0f89)) (q (w 0xbc14f81db0036 0x96c122887d110e 0x1ea2017c2791032 0x4ac65840eb82be) (w 0x6b43e2412b8382 0x916108853083b7 0x9660178d3505ed 0x1b4139c0cf01fd)))) (q (q (q (w 0x5540a8878b0f52 0xb5c12c4279829e 0x324444425984f2 0x13143118263019e) (w 0x96c12c42638bea 0x1f1212cc2631032 0xa12131c25901a6 0x76e12c826303b6)) (q (w 0x26e1b483cd0135 0x3fa12cc0d10e05 0x98e00381470546 0x6ac28b82250071) (w 0x89613186528357 0x9a412582b10419 0x1c176816b0286 0x17840e982a301fe))) (q (q (w 0x17740d582250766 0xebc1b783050be6 0x157c2aa83b1066e 0x2c4418c835906c2) (w 0x17641f188570622 0x11bc44b41438012 0xa320d5c2bf0fca 0xdbc1828143035a)) (q (w 0xd642f085f3066e 0xc6442b80090622 0xd842aa83e319be 0x24188831906b2) (w 0xe1c241414390ae 0x22ec16487b483a7 0x13c0e9827d0abe 0x2442b83e50286))))) (q (q (q (q (w 0x67c1c4859283a7 0xc642f98679122a 0x22ea0cfc1430bba 0x34418f8225857e) (w 0x67c1f1800903a6 0x2e1d3800a833f 0xafc0e9c6c71111 0x215c1f28009009e)) (q (w 0x67e0cf83e30286 0x1ea2125c2c90f55 0x92e12582c90836 0x74a131c44508a1) (w 0xe9c00841d38496 0x158c48a835d0712 0xf942ee83190be6 0x50c42b80090622))) (q (q (w 0x17dc4d1800a8497 0x264a005c5dd06ba 0xf942ec80110712 0x9e62f9863884d3) (w 0x230a13ec05f1309 0x27042df42b18bb2 0xac215cc5970916 0x9e423d83e304fa)) (q (w 0x97415c42798bb2 0x22a43c987b502ba 0x9f60178825112a 0x1e2c2fd825d0ea1) (w 0x15a2158c05f1032 0x370c45e42c98382 0x1d1439d86d90592 0x22a43c9825d0b82)))) (q (q (q (w 0xac40178825112a 0xf2c1d482790af6 0x157c2aa82690756 0xc640cf800b0a7a) (w 0xef418883e30bb2 0xf940048143009e 0x2db2005c24b10ae 0x57445e8653059e)) (q (w 0x10fc23d87b504fa 0x1e4c12e88a9112a 0xae445e415d904a 0x57433181610c96) (w 0x2254017843f077a 0x20943c9825d1152 0x17ec2cb8b4482bb 0x206c447889904b6))) (q (q (w 0x222a0cfc3bd0836 0x67c40c8881118a 0x6340e08dba833f 0x1b3428b825b0da6) (w 0x109431788190f16 0x17cc331805f07fa 0x67c3258653059e 0xd7429e855502ba)) (q (w 0xeac1e583a70752 0x35c1c3831f0022 0x13c125800b023a 0xf941f183110286) (w 0xc6400485d90bba 0x17c0fd400b90ae 0x13e1c383d70ffa 0xcdc08ec1d503a5)))))) (q (q (q (q (q (w 0x282027c04f06b2 0xe2c2358b0b15ae 0x5c02e86050632 0x17cc005857910ae) (w 0x5761e58ad68287 0x3a402e804f023a 0x215c00b81430b5e 0x96430285f30af2)) (q (w 0xee2027c3190016 0x2c2f9857910ae 0xd742af8380823b 0x13c02e85af023a) (w 0x17cc2bc8857002e 0x2e18c800b04b2 0xd72027c46d0849 0x4202ec33b0086))) (q (q (w 0x21a08ec3e707ca 0x1640ae408780b2 0x2742d6842680b3 0x2ac6548223010e) (w 0x1e0415e824d02fe 0x334c6bc82f70756 0x30cc1678b7305ce 0x17bc3ee8ac71872)) (q (w 0x17c412815f0036 0xaf44838250810f 0x21c0ee8d790f02 0xcb4583408780be) (w 0x1ddc20880950656 0x165c6b588e30cee 0x318c2c8409d85ae 0x19540bf83ef157e)))) (q (q (q (w 0x1a2404e88291872 0xb0412f82530d62 0x1efc2468c6d056a 0x57c00d881f1042) (w 0x26204ec05f104a 0x2ae056881900be 0x27c43df81691541 0x13b20a1c63d0c1e)) (q (w 0x20a425881730d6a 0x23a4055846f0286 0x17c2fc85fb0e9a 0xdc40568819085e) (w 0x138418c80468157 0x17c2fc84f51782 0x2ac29e80ad1032 0x101415f8528808f))) (q (q (w 0x14844de8235023a 0x2b440c842f008e 0x2ae0d3828c808f 0x271a0a1c1a90519) (w 0x2c40e4047808e 0x44c0ab837282bb 0x44e23384b70c3e 0x1bba0abc4b906d9)) (q (w 0xf8c07480e30bc6 0xafc023881902ff 0x69e0738818833f 0x11ec3cf82bd02fd) (w 0x67c41380471032 0x5fc15e860a82ff 0xd20bfc0471032 0x2a419d883b096e))))) (q (q (w 0x2a648e85ef0fba 0x209c0bf861d0f3d 0x11e0238819033e 0x55c05080350829) (w 0x1f7448e8b5301da 0xf8c054415787c6 0x24ac381881c8153 0x2a4414849310b6)) (w 0x207c056881b004e 0x11c41283e30036 0xbfc1570f7e 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1769950938648330244),(3,14362591365),(4,163),(5,1876181),(7,1153045213960839328),(8,981900731069595794),(9,15680295469787923480624),(10,119860593524883),(11,9798992004),(13,2040039),(15,1139536064412590180),(16,123705862897680),(18,55616786528945069932052520),(19,968391029147885608),(21,9003024534996757266589),(22,990879889489084549),(23,14362280022),(25,42373645461717139747662525823989194804),(26,626464763342024317485643481222),(27,75566866754953471438577717),(29,931000430894769566620872089640),(30,108202919607636519910367311),(34,1044958823239434373),(35,117109263638568),(38,77682671357171964398501928),(39,9335047914476721348704),(43,9335065932723589333078),(44,113812608000135),(46,127557778833543),(47,139102516093015),(49,15385147564608570753092),(52,1711436586065436741),(53,572013784034836511),(55,1044962122311172231),(57,1121522214585303173),(61,59243748473242993550229637),(62,1139548160517701811),(63,1013430876330262687),(65,9408852910117939150934),(67,53174251830736117730194996563867402269),(68,314474553006017673191443873838),(70,515045321926098099812703469702),(71,1139537164662710374),(72,16979255381),(74,3547423),(75,8265082694661584437404),(76,138549740666920),(77,557135585493246925617446846596),(78,53174251830736117730190492964240031773),(79,1044962121774317703),(80,14631420108),(81,4686017990757257633833),(83,1932092070642745363),(84,9408979006509391609896),(85,9002812843821622140980),(86,15101255893),(87,1121514515252518964),(88,67),(89,117661972979867),(91,16912449588),(96,990879889489084563),(97,10000425012),(99,1139511871331786804),(100,117658214178902),(101,117107988783156),(103,10537312308),(105,10000310324),(107,14295408692),(108,86321663090740),(109,38386973864503723826855968),(110,117108525670452),(111,117107988668468),(117,963856088674517025),(119,123709890871453),(121,138555177050236),(123,8560302679977849061511),(124,67103315980366511281963060),(129,1121517267924459716),(130,140204713124069),(133,544755884492269719793700077702),(134,77075441242078467832651828),(137,77077101642727923417063556),(138,140754199478324),(139,1139534415615705294),(140,1139547610023706843),(141,1013431975707672733),(142,117112150016204),(143,8560316192426536075462),(146,4686036000206823350301),(147,1148555357825917087),(149,38387453524891682654822441),(150,139649050722388),(151,1396143375027314697),(152,886463599641382996314285588558),(155,213862125658156),(161,9003042530153074950196),(162,77380661308244732228640913),(166,1148557009912324302),(169,1148545463832297679),(171,9335020892326181724200),(173,1441185968370720785),(174,117109263466536),(183,1139533865390080096),(189,37480611379034499618013212),(190,16913375373),(191,9335020892326181519400),(192,1121517267924459668),(193,38387232150448702870593568),(194,66527433056273),(195,14647097636781151133702),(196,9445746396066267529375),(197,9371990951566763475142),(202,1117018058625130583),(203,10773132750418941878276),(204,10773348927599370608644),(205,95119098552372),(206,33551602663459633196646444),(208,92919806599220),(209,125905424130100),(211,92369647747112),(213,1135028616427208757),(214,125905155432500),(215,774711505958502453),(216,206716307038309),(217,1026915284316102788),(218,9298280527665604337704),(219,7933045816477029875765),(222,572013784303648806),(225,527413237523670068832086949928),(228,51510160965159271914114674032743088134),(230,139103053660317),(232,95668787273862),(234,139103053717710),(236,4686035992507154948113),(237,1031441974760751156),(238,139649251532840),(239,139104932896993),(243,11437458741348236861444),(244,126459139006569),(245,40546241087151246336802813209816137781),(246,21542985781),(247,4686036011203483729982),(252,9335088447423123341340),(254,4259929638372505564529667108889528488354496556),(256,140203236483287),(257,9408956492909435781240),(258,1148554809277939869),(259,21542985822),(260,572025880273805374),(261,13208422760010325221414),(262,102266259734690),(264,12013690932),(265,13909308957866978517030),(266,13134568226422339960877),(267,309517956960900548364993863684),(269,1153061707440644256),(270,1144038011215790205),(274,138555109081141),(276,108210667240147478122979360),(277,128462463042712374295805999),(278,123709353599109),(279,1013402285940056104),(280,127008023118020),(282,123709353992340),(283,34714767708308335775039008675479532493956261969961),(284,14429601924),(285,126455716831366),(286,9298194966416557285481),(287,1139536064345776180),(289,61146678563865985976694842920517632044),(290,1098979474081472564),(291,13208413748962578186278),(292,8560320689428623818916),(295,1819512527466668073),(296,101165741252660),(305,2150175606465101724096830399414301),(306,4685968438513214160927),(307,138555175993397),(309,1144037465621446814),(313,828750302903599156),(314,12550823988),(315,9187469457733299109928),(317,37783027504061769973252140),(319,14905541226990418698272),(321,101716839407668),(322,101166076821556),(323,1098979476094877748),(324,1135044006570106920),(325,9002839868169239298100),(326,1098976176620339252),(327,544992732268191761),(328,34714767659338413721197131252953697338825470451743),(333,12416524340),(334,1302660),(335,16711622708),(337,136351858360373),(338,2539579),(339,127008962699430),(340,138552828133500),(341,1153060609204117717),(342,125908847091925),(343,162734633459748),(355,4683329372747963837720755194552199719877443610),(358,13208337187768711561257),(361,75264635327046117369839656),(365,15237582619218283118654),(367,25301082222),(368,76473007717344430653481012),(369,1761412),(370,4685936921015692345375),(372,9408960966264506196008),(373,9408979014756534509774),(375,4686026997956512374822),(380,1044962121102794887),(381,1153061707776221399),(382,4686036011203349512284),(383,77078208492408342666543144),(384,1044962121103302792),(385,572025879065829446),(387,950348591616016516),(388,140204712927451),(392,116009349562505),(400,932352885542494341),(401,59243416400315122732539956),(402,120960574963764),(403,1697914241036107814),(407,1468220762757849094),(408,1468229558850871302),(415,544992733677559840),(416,7933059319580740075572),(417,1130533264211607716),(418,76171329691790631067238596),(419,3984960646211441074212),(420,9224385467181551575197),(422,17181909044),(423,118209849327668),(424,1098998719897116820),(425,557140121105158535093331165341),(426,1148544912465322129),(427,16712007732),(429,1144030862041358423),(433,945894393560854487196821340198),(435,15053020595190753755202),(437,9335065932723656384674),(442,1144031967324389497),(443,70126184003809825900249221),(444,13909417057456134676528),(445,77379554481079563276517416),(446,6287809451552621441090624690470916),(447,963886878959804444),(448,136349911810101),(449,13429788191944442880044),(450,8043744303019680432249),(457,13208337187768913027151),(458,544992732737962015),(460,1468229559052197894),(462,567611759361752436411184634296069907660844),(465,140204713123949),(466,122115601665565293843791916),(470,69825901346857),(474,1153061709319626942),(475,572017632795746342),(477,117111814070405),(494,9408979025202096103582),(495,134705074331846),(496,111234310058350045316292653),(502,1153061709051338971),(505,1148541614467727558),(508,1035945576267456614),(509,631418941461512542885877375133),(510,1139537163924217958),(511,206723622436985),(512,968366289398702120),(513,120960574849172),(515,138003005079700),(516,140754200207412),(517,1130537661654278292),(521,1657385142991847465),(530,1139533865389334624),(533,8117526747124434444435),(536,1139547610023682263),(538,950360687451996212),(539,138552760508469),(540,86321663098964),(541,139102516822173),(542,1022632168038130917407990292518),(545,138555176222816),(548,1720545490481430559),(553,73752334255292427660927028),(554,121510330744989),(555,558512881428783188),(556,14906410421715414122528),(557,1044962122311270535),(558,1711436585126035507),(562,9445881522746920943823),(571,1603350193733673028),(572,1139497575264215070),(575,12986944728738600034321),(576,8265136760400524206236),(584,16712007805),(587,122407650373614628820762655),(595,1724948484660699228),(599,101165808476212),(607,8302016734450324480084),(611,1657393389731881001),(612,16712114228),(613,1144045712361316558),(621,8322211925),(622,14295867549),(623,9445881507353758130336),(626,118208775356456),(627,1441185968370737169),(628,9445746393310508531765),(637,16980549684),(641,227057674674207),(643,111234309981779505667915821),(644,118208774602782),(645,8458220411392071066916766610006068),(649,1062977070777794724),(652,1071984270166614182),(654,9335047913926496157736),(656,959359089606893608),(657,140204444491828),(658,224858517356590),(659,963862687354888232),(660,16443416628),(661,139102516387987),(662,9482770506741801934888),(663,963886879765110824),(664,1098979476094746676),(665,56220954281838906400981132),(673,1783634368037355566),(681,92367030632488),(684,40546017941026386386086638083986563112),(685,116556286443604),(695,9187487424301442580576),(697,25300549682),(698,16443547700),(699,807226369962101599172454383657),(708,27917795366),(711,138003004563508),(713,138554371571884),(720,1013431426018943109),(721,311994441502579288907440308268),(724,134698496884788),(725,12013756469),(727,117112082825268),(728,13577290084191100542993),(729,5839167541),(730,66527433310261),(738,9445872477611964604468),(742,4686036000207159353375),(744,8449437545956878884916),(746,1022418281489924148),(747,134698496589876),(753,117112082309172),(757,9445872513899069415476),(760,101165808263220),(767,1148557008301646014),(769,118211795263540),(776,136904768659508),(777,1013411080959991860),(779,21104030009140724628202379155176013868),(782,139102651064477),(784,14906410421716353720352),(787,1153060607123234868),(790,140204712927445),(795,140754468831452),(797,101166076895284),(799,1139527816062410804),(801,1044961022799028276),(803,9002839868166621528116),(804,117110337847348),(806,1139534415615606868),(807,117110337593396),(808,1031425479670808628),(818,123709756710964),(819,3481897),(820,1751958533056086060),(821,123709353992244),(822,9187541525778134745284),(823,1823994134176776196),(825,9408938480160462225586),(826,34088417525780),(829,9003002017000365203508),(830,486445391383273513),(831,14093884489945752133694),(832,1098976175545810981),(833,3350793),(834,9998612718994336612418),(835,1153045214430625949),(837,9335169515514951745656),(838,1769972931565568044),(840,3318043),(841,3468267136524231106586),(842,1720444885033402430),(843,1301598570319036460),(845,140202162692303),(846,28992020584),(847,87971467518092),(849,3449129),(850,9408965508355296051359),(851,3547433),(852,14352044320389790793794),(853,1099005318040682629),(854,1783483730447679532),(855,14942340130748496445506),(856,1819512527466643500),(857,7231862353554427674757),(858,15101280465),(859,56629009915936),(860,9335088446873300566118),(861,1616862093402497118),(862,1098981124422664244),(863,77380403053824951515848824),(865,3137847),(868,3547447),(869,13208337187768912887849),(876,3547457),(877,86871888601118),(878,1148544913472413903),(879,20804427814),(881,3318087),(882,3318105),(884,1117010369560412188),(885,140204713124060),(886,572014334193344550),(887,756685010740740136),(890,572024229865513001),(891,1139534415614607388),(892,222108462727197),(893,3383639),(894,69827176489001),(895,117658348077119),(901,14765695109),(908,3514721),(912,3416421),(916,3383655),(918,3449191),(921,120960574849181),(924,1067480668995952776),(928,3481969),(929,123159731798112),(931,1860053722890649650),(933,8302034749398522790045),(937,1914090322020401200),(944,3416445),(950,1153061706769506511),(958,25703735349),(968,25301082165),(973,108210298332288151586324518),(974,139104663568484),(985,69827109388341),(990,14429487134),(994,8859074590),(1005,981899629007347752),(1010,16912711733),(1011,210015244730478),(1012,1117012568181407864),(1013,1612358492500041798),(1014,20804157471),(1017,114861087508177387602452557),(1020,9408961008051854213216),(1021,37783433336941040001228877),(1025,29058646066),(1026,572017632325533727),(1030,507587455961990950708201242668),(1041,1819512526996881452),(1053,981902929958592674),(1058,77380587606836833867243668),(1060,1153060607593455764),(1062,1153060607929000084),(1063,136349240860792),(1064,123314344747336099095494722),(1066,170432825565215),(1068,202318260559913),(1070,69825901404201),(1072,1116972980930379896),(1076,20804182047),(1107,115461677083684206663426110),(1112,88517128732700),(1120,123159665344633),(1122,572023680109699113),(1123,1720444885033271358),(1125,4685959440113609506864),(1127,9187478468785342161058),(1128,15348254076461151551536),(1132,3383607),(1134,1121517267790217412),(1137,188574767759422),(1138,1441221706256818193),(1139,20804255797),(1140,3383679),(1142,116557091602462),(1143,981897982156251301),(1146,123708816728197),(1149,15237582618668393226302),(1152,1153061709319930076),(1153,140754200363221),(1154,67706634867760089721995304),(1155,101712879058984),(1156,1148557009576796380),(1157,140204713124072),(1159,13577348634285194215472),(1167,1153061709319930092),(1169,210015244730462),(1170,4685968442362444513312),(1171,8781690632659352674449),(1172,2629943),(1173,4685936921015491280927),(1174,81919253839900),(1177,13577375661930608123949),(1178,1724939137671037008),(1181,1116974629257904180),(1182,139104663568468),(1185,1143996227424780340),(1186,262470492037476332793191841836),(1187,558512880086581315),(1188,1333121018595975206),(1191,8744783632610385698964),(1192,963872030854643752),(1193,7674732831760427630725),(1194,756693250768879644),(1195,127557107761288),(1196,3416373),(1197,210560637861920),(1198,725132871756660764),(1199,8301958159064376705157),(1200,11275468849),(1201,3449209),(1202,21542936680),(1204,116558702551124),(1205,170428463538214),(1206,1144051206965936168),(1208,9335052421375286984858),(1209,1153061707440586911),(1210,1008908029410410536),(1212,38388006954236044078727216),(1213,67705159105705198093844512),(1215,1117015867253227606),(1216,117111746961556),(1217,1441221706256875551),(1218,117658213859381),(1219,9335151503865624060082),(1220,1121512867863625780),(1222,170432825540646),(1223,138552692867125),(1225,1139548160517644493),(1228,1148557009174143198),(1229,9445872504003733717197),(1232,1044962122310926471),(1233,1139538264443338957),(1234,1148538315798208669),(1235,314470321581096005162735452204),(1237,1139528367697362984),(1238,170432825565222),(1239,1139547059529613432),(1240,9150598493085333971064),(1241,175926021529632),(1243,4685941425714630213670),(1245,3547445),(1250,9150287688079015387221),(1253,544992733677486097),(1254,120956816334981),(1255,9003074083390563582116),(1256,572013783363788831),(1257,1076480171736342663),(1258,4686017987458051325990),(1259,20804059167),(1261,262463237744544753136515039236),(1262,1819630178431926301),(1263,9371909852130196578344),(1264,936835043887792261),(1265,136904768659640),(1269,1135044007711178792),(1271,170427859386399),(1278,38388006945228844958466096),(1279,210015244755038),(1282,34088081997856),(1283,120960574455877),(1284,16711983288),(1286,267426484283635801780595769380),(1289,1720444884832018526),(1290,126455112474729),(1291,1139532216055480416),(1294,1139547610023633044),(1295,123709756727494),(1302,1148557009174143191),(1303,33249445004553216239992870),(1310,1153060607928934560),(1311,633901773896676297839133237289),(1313,101165808459909),(1314,140204713124024),(1316,8302034753246812422172),(1318,9408979024647776305248),(1319,9445746393866841620625),(1322,1035944471051493460),(1325,37783433354957087375491120),(1326,3023169),(1331,1153045214563803169),(1332,13208364209916567396390),(1334,13577375661930608123952),(1335,1148555358832025663),(1336,8117310574342186369157),(1337,20804059155),(1338,138555176722588),(1339,1153045214430208095),(1340,1139536064413335652),(1341,138549069578270),(1342,126454307201126),(1343,138553901416550),(1344,9335065899184659005580),(1347,1711437685778587740),(1351,463926291117547561),(1352,1148557009912365228),(1354,1135032458745421929),(1355,1026937271394050132),(1358,9408979012007419895968),(1359,14315123789751604518916),(1362,1153045214430683343),(1363,11843278096073809510436),(1364,210015244501051),(1365,20805214270),(1368,126035128867289459990429732),(1370,1153061709319749822),(1374,1153045214095073440),(1375,12819210398),(1376,13577299091390624178253),(1380,65893984233300869403254917),(1381,20804255763),(1382,136354743525417),(1383,1153061709319929965),(1384,130307430523052),(1390,9335178535360133865629),(1392,1139547610023633080),(1393,1657384043480211504),(1395,7637744768020833730696),(1397,127008694296791),(1398,968383331761438748),(1399,68916594074382001775976583),(1405,126035128849273411945013284),(1408,8781690632659889864870),(1409,3763487110841554223108),(1412,13134550210374026240036),(1417,108312969494662),(1418,2576128491667288936085707345477676),(1419,77078319285482020820205758),(1420,626467786025548770678129852580),(1421,1720444884026376251),(1424,107598235323386771133505541),(1425,981902380337037398),(1428,9335169515514481582200),(1429,76169115758204124608364668),(1430,1008898681346891816),(1431,572013784303591477),(1432,1612345298226110505),(1433,127008492937429),(1435,1044962121573073032),(1436,1153060609606779093),(1437,77380661366798129219485894),(1438,2941239),(1439,122408425186410819356295234),(1444,21542453298),(1445,267426484136043858984283013152),(1447,127557107327109),(1452,1044948926292172936),(1453,8560316187477793636484),(1455,8560329705973257404550),(1457,130857387729111),(1458,1044957722989609096),(1459,127557309087877),(1462,463904849701183520),(1463,463897152649953311),(1464,10920940922625371480100),(1466,9445881522747927675086),(1469,112713230590085),(1470,123155772080181),(1472,68916594074382001775902852),(1474,1720444885033402462),(1477,210015244632123),(1480,14646949005897947717636),(1481,1468220762757849127),(1482,170431214927919),(1485,140202431144134),(1488,1153045214564942029),(1489,222108462866476),(1491,1153045213557817503),(1493,9445881521098660233422),(1494,139104932864184),(1501,1720444883154100286),(1503,13135149190774271000644),(1504,125355600846953),(1508,1720444883556876350),(1511,7637744759774295195784),(1513,101165808386183),(1514,4685936921015491215398),(1515,756691059061342248),(1522,1148557008704381135),(1524,1603340847884836900),(1525,14093884489946423287870),(1526,1008926177124515936),(1529,1098999269653364869),(1530,9408884439714182652111),(1540,1148544913002610895),(1544,139102516387973),(1545,120960574529669),(1546,69827377815605),(1547,25233924199),(1548,114362498449541),(1549,1013431976714281105),(1552,314474552821487180410968883246),(1553,27649843304),(1554,990909026882805908),(1555,1013430876867518624),(1556,11363649242107862130708),(1558,1044962121035686024),(1560,1031438677165801605),(1563,139102651064525),(1564,1148557009912316094),(1567,8560316187478465282246),(1568,9335169528160879116508),(1571,1067480668794552456),(1576,140752589545631),(1577,1098995421161300116),(1585,17181909221),(1588,122060220809351),(1589,25233924137),(1590,175928370397215),(1594,113945870671143168243367972),(1596,1139527814586032285),(1599,20804788274),(1603,20804788277),(1607,127557309071505),(1610,8117490718327281189009),(1612,92369446150184),(1617,175926021455889),(1619,20871848040),(1620,15906668685),(1621,1035947774888738918),(1622,32039854985043497655377966),(1623,101165808377992),(1624,1396172513494868009),(1625,9003056068993060839629),(1626,1720444885033345086),(1628,4686036001307274756144),(1630,37782953658532082238308398),(1632,10921017483819036778504),(1633,1337625720956297257),(1637,981897982156013608),(1639,1616862093603823717),(1641,1148522919883980959),(1642,4686017987454964064285),(1643,117111747141780),(1644,572010484828864543),(1645,564564738657305821257787383944),(1649,222108462784558),(1651,1603338648727339053),(1652,224857241853998),(1653,123709958094993),(1654,127557309087889),(1657,127557308653639),(1658,10920940892388600389670),(1659,1711436585126027349),(1661,990879889489035411),(1663,1008892638194090080),(1664,207266465505321),(1669,1657384043480219689),(1671,170431215026217),(1672,1720444885033345118),(1673,4686036011203080994878),(1674,262470492037476332793191866412),(1675,14647034586384019038212),(1676,68010268698575905854128144),(1677,13909408048608015351885),(1681,1720444884831682607),(1688,623991905946860888497117528197),(1689,1013422629388877957),(1692,6383294111765882896517),(1693,1148557009912496348),(1696,136350113235064),(1697,9150598491985956544632),(1699,9445881522747390402718),(1700,136349911851128),(1704,1612345848116297775),(1708,1026943868463816800),(1711,9408956494009484279928),(1714,1657394489109315631),(1723,13577299091390355341329),(1724,175928370511889),(1726,1022637306046628744474680197158),(1730,1657384043480358929),(1738,8560316187473632854087),(1743,9740317738225044078596),(1744,1139544861982810269),(1745,1044962120431427623),(1751,126454307012661),(1759,8781695141208057848015),(1762,68917036323302426571776020),(1763,139648446742581)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2752835 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xab418c80590a39 0x24ac402881d12c2 0x206c41480270b2e 0x6c40f80ad0152) (w 0x31a424281570f7e 0xf8c023882502fe 0x6d4056881a804f 0x9e0238825004e)) (q (w 0x5b460a80d70385 0x11c412801b103e 0x2a606b827680b3 0x164414816d05fd) (w 0x13aa02cc047104a 0x11b408c81578d6a 0x209402c80f30cb6 0x8bc0544059808e))) (q (q (w 0x156208cc047104a 0x2584290809907a6 0x9c40c85e904ca 0x5fe0238825104e) (w 0x20a40bf81551a31 0x13bc32d86590a5a 0x11c412811909da 0x26202cc0590f7e)) (q (w 0x16602c846d08de 0xa2452282bd120d 0x11c41280591036 0x1b64043809c8233) (w 0x6c40f8bc90eee 0x277c41482891032 0x77402c881b004e 0x21e02388250232)))) (q (q (q (w 0x20a44e88c790f7d 0x34405488490caa 0x11ec00d881f0fba 0x206c14480870f3e) (w 0x2094013881900b2 0x3f42794059808e 0x11b450e82ab0d6a 0x20942f48ae10cb6)) (q (w 0xa7c1284087808e 0x1e7c6bc82bd0f02 0x2f243bb8c790db2 0x1f7431e82d904d6) (w 0x1214013801b103e 0x206c023882500b2 0x19542044027810e 0x11c41280271052))) (q (q (w 0x1bac23d8c98810f 0x20940138829010e 0x1df44634027808e 0x164242882903ba) (w 0x10241748027104e 0x11c41280270512 0x11dc2908a06810f 0x2e143b7872109b2)) (q (w 0x21c32c88290a5a 0x16424282891036 0x6c40f8027104e 0x9e0ae8047104a) (w 0x241c0678bd30ca1 0x11e04c82bf02e6 0x305c41282891036 0x34443b889630c4a))))) (q (q (q (q (w 0x21e0ee864480b3 0x18f460b874d11d2 0x165c043409d8b2e 0x8642dd40878c7a) (w 0x260c28440a984ae 0x1e7c67480ae81fb 0x135c1c1844f0e6a 0x1e0407e82f50b6e)) (q (w 0x18dc32d881b1af2 0x206427e88210af6 0x209c013881709b6 0x108c66540a98152) (w 0xd846568333062a 0x157c036835719da 0x204c41083c1077e 0x5dc27940af877a))) (q (q (w 0x2584057881b0cb6 0x2a42dc85bb077a 0x205c26d8819104e 0x26dc0e286d9004e) (w 0x1dd43a0871903ba 0x18f404387770ee6 0x16404e88250b2e 0x7743be8bc880b3)) (q (w 0x209402c853d06ae 0x205a02cc63d013a 0xa22054c027083a 0x2a441285e71a76) (w 0x2422057c0591052 0x12b45d040fd8bda 0xbec5528cca8233 0x33aa08cc51b0232)))) (q (q (q (w 0x108c13d415d895a 0x16142c188130d6a 0x25841de890f0b82 0x2640b9815d09da) (w 0x28542fd87550e82 0x146c08c8659104a 0x20a425680fd104e 0x3f6057881b00b2)) (q (w 0x209408cc65918c5 0x206c07e88190832 0x205c02c8829015e 0x36409d4059804e) (w 0x149c41240af80ea 0x3f601388170036 0x38c57580450ddd 0x107440d815d81d2))) (q (q (w 0x6c4128027102e 0x5720bfc3390aaa 0x2d7a0aec3390aaa 0x9241eb400d801a) (w 0xd743ed83ab0052 0x116a0cfc31d16ce 0x67c377806f13a6 0x2d8c2aa84f9001a)) (q (w 0x3f2006c15d0672 0x16602c881f02fe 0x3f631e81dd05b5 0x57624c84a106cd) (w 0x23a431e81dd1969 0x5fc40f85fb0e9a 0x105419480fc833f 0x82a07ec6390bb2)))))) (q (q (q (q (q (w 0x190416d86e11726 0x24cc178839b0d1a 0x15ec53685b91aca 0x12144108b8b01fa) (w 0x1d344748729081a 0x165c2fd87550e82 0x170c370813081fb 0x4c658d86410d1a)) (q (w 0x5fc40f80fd00b1 0x28540cf88270bda 0x13420a40fd82fe 0x13460a8906809b) (w 0x16424285dd033f 0x318c504817f103e 0x67a0d4c0fd104a 0x5fc40f8059090a))) (q (q (w 0x3f44128c631412 0x3dc249881a833f 0x3b402183150f7e 0xa458c404380ba) (w 0x157c2f38073068a 0xa4623405d863a 0x19b402e85151076 0xfa40218307063a)) (q (w 0x157c0d4819f07d6 0x1f7407e88250bce 0xb4a021c059090a 0x20a469d855f0512) (w 0xd84659883a80bb 0x174c28a802906ba 0x3b618e83e90bba 0x5844878a6f05ed)))) (q (q (q (w 0x1ad43c089611036 0xb8207bc3bd0fb6 0x26207ec58b03d6 0x2eac07e866311ea) (w 0xc742ee83331076 0x1b643aa874101ee 0x3b429e85fb0eb2 0x174c02e88250fba)) (q (w 0x10c41485d907d2 0x164242817f103e 0x1b643a080f71832 0x14f42fd87590eaa) (w 0x12143ee831d01da 0xfa42ec882900b2 0x10c2e9805d104a 0xc1a076c17f103e))) (q (q (w 0x1f741f580ed01d2 0x236429e8c2281db 0x9b42ef82950c86 0x3de2ba81ad051a) (w 0x5cc3a6803b1035 0xa8c4738a4311b2 0x1bbc2fc80cd01ee 0xb5c634817f01c6)) (q (w 0x39c3df8059090a 0x5fc1ff403b81da 0xa54136828c819b 0x34c06687590d92) (w 0x1e7c15e8575035a 0x39c3df82d70076 0x3b463480e30dde 0x17201dc059090a))))) (q (q (q (q (w 0x10c01d88250bce 0x10e013852f0077 0x209414481191035 0x9c01d89ab0086) (w 0x241c067802480bb 0x205c26d8169182a 0xa2440d801b103e 0x9c4d58043104a)) (q (w 0x174414849f0f7e 0x26402c803b1032 0x96013803b1356 0x209201dc2c509b5) (w 0x105c0d34043883a 0x209202cc027102e 0x207c0338073013a 0x157c1ab400d801a))) (q (q (w 0x20ec00684e480bb 0x2094144846908fa 0x1643df8493083a 0x205c3ee84171032) (w 0x172006c025004e 0x343cf8043057a 0xa22006c027102e 0x20a40548825020a)) (q (w 0x244023400d801a 0x136c006881b0832 0x332a023c027102e 0x206c012847308c6) (w 0xc7460c4059801a 0x1ce1e480e30dde 0x11c4230836b1996 0x206c07480250fba)))) (q (q (q (w 0x2640238819001a 0x16441d8072819b 0x3a4066847308c6 0x3440d80471032) (w 0x1d3a006c7dd004a 0xc2c41285fb00c6 0x19c52183590c02 0x47c071853d0dde)) (q (w 0x20ec1e480e9157a 0x11cc23188271996 0x9c3ee843f08ea 0x960b9800d103a) (w 0x3440e853f0309 0x17f460a82d2808f 0x11c4128907009a 0x13b440f8a1f0696))) (q (q (w 0x129457583e91a32 0x1bbc521895f1996 0x133407380e30f7e 0x5cc012837b184e) (w 0x205a012c0e917ae 0x206c023c0270086 0x1bac1444059804a 0x32a4200813a80e7)) (q (w 0xca40db40cd801a 0x284c3b8872d0fd6 0x1764306804d090a 0x3440e86390c6e) (w 0x207c2cb85e50c4a 0x20a414480cd0036 0x9440d805900e6 0x134483834e809b))))))) (q (q (q (q (q (q (w 0x20a2026c0590bf2 0x207c4b0806b0dd6 0x2554021801b0512 0x9c40b804d02e2) (w 0x136012881b0242 0x195454884bd1a8d 0x207c0e6806b1052 0x2584412801b0512)) (q (w 0x5c40b289550152 0x9440d8121001a 0xf741da4059809a 0xa240e6800d0caa) (w 0x1ce02680251036 0x1f6c5648aef0ddd 0x20a4035824d12c2 0x11f419980e300e6))) (q (q (w 0xa2440f81cd08d2 0x206c00680270036 0x4f402c804d004a 0x206c01388170086) (w 0x30fa012c509004a 0x3401386dd0ace 0x2512021c33306d2 0x12242478ac10a0e)) (q (w 0x21c3a082291716 0x1c5c36c872911d2 0x204c410871d0e26 0x3440e853f09ee) (w 0x14fc2a9404d8b2e 0x166006881d1782 0x13638a87210099 0x18342e18bbf0c71)))) (q (q (q (w 0x21e10c821480e7 0x232c38f82f111f5 0x2582054c57d08ee 0xc2c1ac89fd00da) (w 0x2a402c8329081e 0x8142be88290606 0x3440e8ccb0792 0x209400d881f09b6)) (q (w 0x9440c81730832 0x129a066c027102e 0x20a40548b8507ea 0x13cc24286590a5a) (w 0x207423983cf0236 0x207c26d89ab001a 0x5cc20c88250036 0x9c40b80251032))) (q (q (w 0xadc68a89fc81db 0xe4c207830d0586 0x20a466783030152 0x208402c82050afa) (w 0x136c006881d1026 0x1064412801b103e 0x205c012881902e6 0x3b40668423004e)) (q (w 0x205c0128819165a 0x24404c4025804e 0x2a60128027102e 0x45204cc0250131) (w 0x1e7c312865b057a 0x34ea066c099004a 0xbec2f28b750902 0x532076c01b0caa))))) (q (q (q (q (w 0x2a440c80ed097a 0x9440d80270512 0xcbc37186f881db 0x135c1298041077e) (w 0x124c035892b05ca 0x20a4026850902be 0x3440e882101da 0x2a440c801b103e)) (q (w 0x57c0138817089e 0x33440d80250f3e 0x7f2023c0470083 0x8a43f58597073e) (w 0x208427b809d07c2 0x164054800d103a 0x1d3c39087590db2 0x1d043a688e90e52))) (q (q (w 0x13602088250eaa 0xb8c66580671a65 0x12b457583390dba 0x10a035c0a91032) (w 0x10405488190756 0x195c18481568087 0x1b466d409d895a 0x3354126896102ee)) (q (w 0x1ad407382310f7e 0x943cf800d15d6 0x2064023881b00b2 0x10441280270152) (w 0x1340a88508801b 0x1e7c2fd800d103e 0x1640548819004a 0xbaa006c041104a)))) (q (q (q (w 0x1ac04c8a2d0086 0x20640068829095a 0x36023881b0152 0x32aa012c461022d) (w 0x1fa2013c7e90036 0xeac6df4041894a 0x11e32b884c8087 0x53c0b686ff05ed)) (q (w 0x16635d87ea809b 0x1ae3198ad10c69 0x201c0738c79135d 0x1ca447483628133) (w 0x27142ad40a98b2e 0x222a066c51b0036 0xfca076c87b0122 0x21a43eb40f78672))) (q (q (w 0x1e24048878a81fb 0x4562fc802e820b 0x19541da814d1871 0x47e49a8640822f) (w 0x1a9432984c31645 0x5fe0d883fc829b 0x67e2be8c7518d5 0xd620d3c1f70019)) (q (w 0x320d4c38d0712 0x84414541a38346 0x2c4c1ac41b18186 0x3e607480e301f2) (w 0x9120dacb3d0599 0x3a443040c38186 0x5a0e1c0e3036f 0xa65e980ff0052)))))) (q (q (q (q (q (w 0x3202dc05b0019 0x38c00b41d383e6 0x3564153888e83bb 0x172467341eb8a8a) (w 0x7de4ab8bec83e7 0xf8c61b80351075 0xe4459140358676 0xed43198635085a)) (q (w 0x222430c84fb156a 0x6c44041fb8192 0x1dc34f853283fb 0x10643c4407783fe) (w 0x10520ffc78b0f26 0x28201ac3e3006a 0x251a105c4b7097a 0x136c22b421589b6))) (q (q (w 0x4600a80108433 0xfb200ac4ad0105 0xff435c40838cb2 0x91629f8392845f) (w 0xaaa124c5290cf5 0x12f436e424b8bde 0x18603086b284b3 0x2c5a12ec56d0b45)) (q (w 0xafc32342658036 0x9ae294845284d3 0x5120cec56d0339 0x167c044414582ea) (w 0x5d62b582168113 0x28a10bc4bb07f5 0x59c01940a38a92 0x59e2a5819e8067)))) (q (q (q (w 0x18240cfc2a10019 0x66e0cd800c84ef 0x3213cc5610019 0x155c006427b8aca) (w 0xa262b1800c84fb 0x32150c55d0019 0x1c4006426184c2 0x196032800c80e3)) (q (w 0x320d0c1a10019 0x73c00641cb8396 0x6960d2800c839f 0x3214dc29b0019) (w 0x7c400641f583ea 0x7460eb81d0801b 0x6ba0d9c1d70365 0x75c2b341af83ae))) (q (q (w 0x75e0eb82a283e3 0x14542878223035d 0xa8e0cf8606835f 0x1c41ae42ab8bce) (w 0x90612081d0855b 0x2aa158c5290519 0x2ae2ed85cf01b2 0x51c66981491a71)) (q (w 0x6c452414981b2 0x200c3a242b9915e 0xa02164c2d704de 0x34356818d030e) (w 0x95c15981b9038e 0x31b45ca89ef049a 0x9bc36c86c91376 0x69418e8060830f))))) (q (q (q (q (w 0x24a463640618386 0x95e16b825b1962 0x1b3c28f88d913dd 0x97c6c28d790b7a) (w 0x95c0308793078a 0x26ba030c2d70592 0xb2645d83f101ce 0xb360d2831d1a61)) (q (w 0x102002c00506ed 0x16c00b40418956 0x132c1d58b6685a7 0x2d8c0e781dd0672) (w 0x15146ac81eb111e 0x5a0f5c53d0aa2 0x132c1d5845b16ce 0xce45b1855509f2))) (q (q (w 0xb86653885485b7 0x44e34d83bb0225 0x1fd4089869b17d9 0xb9615f88968227) (w 0x3444c08113084a 0xa342f085ae85cf 0x2ac4031818d0616 0x1412031c57d0a52)) (q (w 0x92418585e10d02 0x1c84031843f0e66 0x35642be85fb0e9e 0x109444b82e70a52) (w 0x34444689810226 0x53c64a40638016 0xb5c0c282f70f1a 0x39c5cd87cb17da)))) (q (q (q (w 0xabc447833904b2 0x17ec3ac86d90d4e 0xa6c0c6855104b6 0x25ea089c531051a) (w 0x19440a781711ab2 0x84414180e90052 0x1e344e6874285cf 0xa1414d8551051e)) (q (w 0x39c3e582d705ce 0x15cc63541138226 0xb5c17382850536 0xb9e13680e70f96) (w 0x22340e68167112d 0x223c0dc82a704b2 0x1d6435382af03c2 0x6342a8825b0bf6))) (q (q (w 0xb9c298828d0536 0x1f2a089c113087e 0xa4414d416781ce 0x1b243b08741069e) (w 0x1d3c3aa81710db2 0x6142fd878d0eb2 0x35643e588911096 0x15d40738897111a)) (q (w 0x21a2089c11309f6 0x1d643e582918d92 0x7da173c5fb01ce 0x223c19c82591736) (w 0x14f42a8854500e2 0x21b4173811283ef 0x44e03188c103ee 0x230408980e919fd)))))))) (q (q (q (q (q (q (q (w 0x9e4155406380c6 0x17432a82e48227 0x26ca0fbc89518c6 0x23641a786cf029e) (w 0xb5c5478299053e 0x223400d888f0382 0x59e0b3889503ee 0x67c13d84911209)) (q (w 0x18c44a863d02ce 0x9e603282d283ef 0x704517859b0a49 0x22441f884210e0e) (w 0x14f400d888f09ee 0xd5c13d825b0afa 0xe72155c063112a 0x29cc1be42d3856e))) (q (q (w 0x9b416986c10b12 0x63c2cd85990516 0x2834517818d0326 0x96c2be84f70382) (w 0x14f413d82ab10da 0xa7c06784c906ae 0x6c44788911096 0xaae15f8063112a)) (q (w 0xaac446855f0921 0x18d2155c063112a 0x5bc30c865508f6 0x225415584430bca) (w 0x278a031c1f700c6 0x2df20b7c90b14ea 0xb143fc41f780c6 0x14a43d5829f0557)))) (q (q (q (w 0x30241008bec85a7 0x96c5b7420187c6 0x544100888f05cb 0xf8c0738c530f96) (w 0x80629480d70f56 0xb9e21282c5112d 0x7dc16988950402 0x22520fbc0630f56)) (q (w 0xcfa100c01b0aa2 0x2254169c2d702a2 0x39c3e582010036 0x1eac00d88951182) (w 0x1f2a100c1f700c6 0x223c2a480e705a6 0x7dc03187ab1182 0x242c53a42d38402))) (q (q (w 0x2ec6e2855f1412 0x7dc43680630f56 0xb4c44a8201111e 0xa7c26482aa8177) (w 0x1eac16988950176 0x9ec0b740bb80c6 0xcf40e7853882df 0x80617387aa83ef)) (q (w 0x1c2c1628a17112d 0x1eac100869b0e86 0x8040b788948403 0xd5a0b7c0630176) (w 0x3c4142420184f6 0x3c40d0874281e3 0x1eac15e829b069e 0x802031c0bb00c6))))) (q (q (q (q (w 0x136c078c895057e 0x21b4031887d1182 0x2302031c0bb02de 0x18c0f540bb8016) (w 0x38c16d416f8176 0x70414d85d083d7 0x223c63f829904da 0x17ec3ac86ab0d92)) (q (w 0xb842ba80d3035a 0x1d0c031889905b2 0x5bc05d80e70f96 0xa620b7cd590177) (w 0x1b2416c82df1b46 0xce403188990eb2 0x31fc0f981e68557 0xb6444882ab0542))) (q (q (w 0x1d3c39087590d92 0x2ec446816f0bf6 0x7ce00c80631132 0x34c0d0829b0509) (w 0x18c3d988988557 0xb4c68082aa85a7 0x5bc2fd81f3111e 0x5be3a180631132)) (q (w 0x2c542c3806909fd 0xb0c2e482710466 0x1c843b08c7f0532 0x7bc3ac874f0d92) (w 0x183c16c85fb1a26 0x21f421288971ab2 0x212c05d888d02de 0x2ee03188991122)))) (q (q (q (w 0x225400d853f111d 0x151c089416f8176 0x6c447816f111a 0xd5a0b7c0bb112a) (w 0x165c2af82d90256 0x6c44780631132 0x4ac42e888c8257 0x6c44780631132)) (q (w 0x4ae0b780bb112a 0x4ac4ba827b0c0d 0x2ec44a88970bca 0x7ce13d82768257) (w 0x7d60dc824d03e9 0x1bd409580bb01e1 0x223c0b7812b0c1e 0x226405d88950036))) (q (q (w 0x68414240bb80c6 0x63400640f181a6 0x256c320400d8372 0x5be2ee81ae8257) (w 0x74a0d7c06501fd 0x346a119c1a70476 0x2e8c4b5423b84ba 0x58a127c255049e)) (q (w 0x58e16282b70d2e 0x1bb212ac27b13c5 0x2372138c5470382 0x17a42af831902de) (w 0x8f6005823c82df 0x1e6a13bcabf00d5 0x1ca43ac86c90382 0x30c400b42ab8e9a)))))) (q (q (q (q (q (w 0x9dc1f580e90622 0x94232876d0c32 0xdac0a384ad07be 0x86c2ff8009013a) (w 0x62425980a0813b 0x13bc22f86b4828f 0x86e25880a08313 0x5a0c4c18909e1)) (q (w 0x88c0d3427780ca 0x11d40a2421f843e 0xa6c0ed41458cae 0x3a413b80fe8447) (w 0x9de14d80cf02e6 0xb4e47382d70f8d 0x17ec3ac86c901ce 0xb9e012890085c3))) (q (q (w 0x18a174c25f1aed 0x195c04e4063883a 0x27407380fc813b 0xafc2fd87590d92) (w 0x164c07a821e81fb 0x6941b08513079e 0x3a400b82cd063a 0x27407e853d03d2)) (q (w 0x3f6031807101c6 0x3f4438854505c1 0x7fa10fc8c101fb 0xaf40c2837f028a) (w 0xc2435a89730f92 0x51632b84190bf2 0x514166c2bf0551 0x3f410f83f90a8a)))) (q (q (q (w 0x1ad44b982d281fb 0x1d6436486570612 0x87c4c781458bf6 0x3f4438854501fa) (w 0x68c074823281fb 0x87e14d80710512 0x2e42169c2c50f59 0xfd418785430586)) (q (w 0x15f423b822917d2 0x9dc0a782d314fe 0x38c14d834f043e 0x1d8439087590db2) (w 0x17ec3a687290e9e 0x3f4031809d016e 0x111c31482428453 0x1ac55f81fa8487))) (q (q (w 0xc242f586b512e6 0x88c32b861909f6 0x9ce0b9827283f7 0x10640fd80c90551) (w 0x7ee038829b04e6 0x7ea13bc6190bd5 0x8a607e80630452 0x8a407e821f03d1)) (q (w 0xbb614d863a843f 0x21fa178c54507f9 0x10641fc85410446 0x87e07e8229043e) (w 0x8a607e81a305d9 0xa6c07880c30471 0xd3a176c0fd09f6 0x36143c4829b02e2))))) (q (q (q (q (w 0x1d0417688790afa 0x8a443785fb0eaa 0x21b4438854501fa 0x25a443c4229843e) (w 0x87c11482ed05eb 0x1f1c0c287888453 0xa6c1a780e702ee 0x87c438854501fa)) (q (w 0x9ca114c8c10452 0x8a4176c0710536 0x12c11942ff81fa 0x1c414481a303a6) (w 0x12ba182c0fd0536 0x66c035430d82da 0x175c14386570c32 0x1fb4162826d10f2))) (q (q (w 0xc142fd87590d92 0xbfc3d388710a8a 0xa6c114830d0f8e 0x772035c21f01fa) (w 0xce415082ad063a 0x1aaa07ec2a7039e 0x255c05041a5834a 0xa840388b9b04b2)) (q (w 0x27c183421f8672 0xce407b804507d6 0x1ad4279409f95d6 0x94184822982e6) (w 0xaa41bf865717ca 0xa8404f82bf057a 0xbfe031800900d6 0x38607f80e104f1)))) (q (q (q (w 0xa1a04fc2a1013d 0x2f94173427984ea 0x27a143c65709f6 0x18c035809f8012) (w 0x7ee03182ff03f6 0x2304173c21f00d5 0x2844cd8a9685ff 0x2f940128309028a)) (q (w 0xa840fd82ff0cae 0x5160fd898f00d6 0xe12182c2c50dd1 0xc2431886b50e72) (w 0x186427d8be5004a 0xa8417f81450cae 0xbd4173807100d6 0x7ec17f814505da))) (q (q (w 0x51607387ce804b 0x23c0fdc2bf1155 0x16ea173c2bd0f5e 0x96c4cc859509d2) (w 0x137c17542f58cae 0x73431c42eb8cae 0xc3e148869c85ff 0x9463582910eb1)) (q (w 0xc6607387d68623 0xaf44588a430f31 0xb8c18881d701ce 0x9403184cd0bf2) (w 0x13e42aa89a28623 0x12d414887c8863f 0x1d643aa874105ea 0x9420c85510bf6))))))) (q (q (q (q (q (q (w 0xa461888063059a 0x1b7c01f8d7d065d 0x13dc59882471aa2 0xabc66081c1031e) (w 0x1ca42a887cf0f9a 0x29c414642cd84b6 0xa1c17540d981b2 0xbd62a8828e85d7)) (q (w 0xb5c42c82c303cd 0x1d043ac86c90623 0x3a400b80190eaa 0x942a885fb01c6) (w 0xa4403182eb016e 0x19c69980a08667 0xb8c19c8aeb04b2 0xb1468787ae866f))) (q (q (w 0x17ec3ac86c905ae 0xaac3c7433b8aa2 0x17fc17a8595059e 0x17ec1488287145a) (w 0xccc0bb80250aa2 0x1ad407c42f580c6 0x34c19c8aeb00ce 0xbd405b833b05c6)) (q (w 0x12b4012833302e6 0xfca033c0630522 0xe4194817d139e 0x15d418e81ad064e) (w 0x10343e782cd0382 0x1d6435386c90e9a 0x3d43e885510bf6 0xcdc07387bd01f6)))) (q (q (q (w 0xa4401282eb069e 0x17fa07cc06700c6 0x22c40ad8a7b059e 0x3e40b6802102e6) (w 0x17ec3ac86d900ce 0x9403184cd0aa2 0x19e2ba81428043 0x28207cc65704ed)) (q (w 0x8c41718b9b062e 0x1f120a1c33904b2 0x8c627c85550c86 0xa0c18a867311dd) (w 0x5f405985110a1e 0x54c077813b026a 0x15d40ed84f90aaa 0xf1a059c0cf01f2))) (q (q (w 0x6ec37881e30126 0x1ad400a84f08127 0x5632b8309147a 0x74097817508b9) (w 0x96c1578cc10486 0x1d843ac86a70d92 0x17ec3aa87410e9e 0x3e615b82c30aa2)) (q (w 0x21fc2be8cf7046d 0xb5c07c88810462 0xbdc16182b705aa 0x1d843908883108e) (w 0xaa43aa87410e9e 0x1d6436c804d002a 0x106412d85510bf6 0x166c07c412f804a))))) (q (q (q (q (w 0x3e62a885fb0556 0x1fcc35480930739 0x15f467b8d0b15c6 0x3e444080b310fe) (w 0x211c17982c3056e 0x1c8435384cd1106 0x1d543a0874f0ec2 0x1b6402680150552)) (q (w 0x96c2a885fb0eb2 0x18c0128419025e 0xaa406482910042 0x106412d804d002a) (w 0x17ec3ac86d90042 0x5601280630aa2 0x31b2010c3a10825 0x154407387c712ca))) (q (q (w 0x54012825b10da 0x1bc2d381d0809b 0x2d8c153855509f2 0x15441704063862a) (w 0x17ea037c025002a 0x165416788710556 0x21e451685ff050e 0x13401280150aa2)) (q (w 0x64188404d80de 0x39c3e380e9002e 0x1d043ac86c901c6 0x540268c6b0eaa) (w 0x43c019404d804a 0x13446040338976 0x1e9c37b868680df 0x24c0a883948127)))) (q (q (q (w 0xc2435a89730f8e 0x154443c865704b6 0x24e012806f002a 0x664059c01911d9) (w 0x131c571819c81f3 0x96c0e080f90afa 0x21cc09b869905a2 0x2fc05389da81f3)) (q (w 0x2bc04580ee814f 0xcc25f88ed13c2 0x5b400487a7125a 0x1042019c7890f8e) (w 0x2941b284290aee 0x15405389db0212 0xb1401980f903ca 0x1a3c16b82d11086))) (q (q (w 0x2e8c3718691026e 0xcc2019c1c110e6 0xf1a010c3990042 0x14c57185c10fe6) (w 0x7433781750332 0xcc53981e103c6 0x4dc5d186990de2 0xb44266884310e6)) (q (w 0x154415f82c305aa 0x1d6435386c90eae 0x1bec3a787610e42 0x31ac3aa87410e9a) (w 0x21ac012806f0126 0x125a019c015009a 0x84208849d0476 0x6fc29286b10dce)))))) (q (q (q (q (q (w 0x171c2e581bb0382 0x1d6436487ed13ae 0x1d543a0874d0df6 0x2cc4ed4021856e) (w 0xa6415b884310e6 0x210c43982c30042 0x1d643648acb0aa2 0x24c31e803318d6)) (q (w 0x54026886b004a 0x2a7a00ac02504b6 0x11741494025826e 0x13612784588067) (w 0x15606b80e90681 0x2461b820b0069 0x5c06a8406806b 0xf8c6348bab01c6))) (q (q (w 0x1a6c17d80a10626 0xd42fc8663002a 0x545998015015a 0x24e06b8c5280df) (w 0x5426e8c370fc9 0x1bc25e84b70142 0x2942948092814b 0x12dc050801507c6)) (q (w 0x1f9a037c06f097a 0xba2049c5710ada 0x181a052cd7914ba 0x179413d890b12da) (w 0x23645ca8ce8814f 0x214435786210d9e 0x564137844b0882 0x27340e140af85ae)))) (q (q (q (w 0x2bc2cc80a50f26 0x87c3ea88a905ae 0x29c45e88af01ce 0xa8a052c0b1087e) (w 0x2ce2f280a784f6 0x15ec5dd859d1269 0x133c13f86370d5e 0x112c220843f09a6)) (q (w 0x1f5205fc2d9115e 0x2fc0ac80d581ce 0x29431e80b30cc2 0xa02052c0b1099a) (w 0x1b244dd89ad001a 0x176c03e400d849a 0x1842bd8c4080fb 0x1e7444f84cd087e))) (q (q (w 0x1f52030c0a50a7e 0x18631280610592 0x18405fc21f1151 0x24941fb800c80c3) (w 0x2cfc5dd859d0eee 0x112c2208ce3128a 0xacc15d82d904de 0x1b542688752801b)) (q (w 0x94c2cf82f7124a 0x18dc038857b001a 0x217c457843f05b2 0x133403088bd0cc2) (w 0x1f52006c0a50a7a 0x3600681590132 0x342f2853d0545 0x187443b400d814a))))) (q (q (q (q (w 0x39c3e34061801a 0x20ec5ac80a08133 0x24f405340a58012 0x8e2006c00d00c2) (w 0x341c04061818a 0x67c12a400d8166 0x2ce0068224814f 0x240c189820b0cbd)) (q (w 0x10fc467810304f6 0x16fa062c009099a 0x1cc43a28a6903ea 0x2bc0c383bf0b32) (w 0x2284073853f0fae 0x218c4f58a0900e2 0x21e400d88ab1166 0x3415f827b018a))) (q (q (w 0x3443d7400d8166 0x2ce06887ac815f 0xfa44b885ab130d 0x155418f8bf50142) (w 0x2fcc03040c589f2 0x24f443b83e3080a 0x18615f88bb087e 0x3e63c9873d1b09)) (q (w 0xc7c16d82030189 0x182062c89f0f3a 0x1b44636406187ee 0x9bc614410384b6) (w 0x31408189590213 0x354087c8a901c6 0x22ec006843f00c2 0x3540068257057e)))) (q (q (q (w 0x6c09080ae80c3 0x4be00d81811b5e 0x201415d82b3134d 0x22b40a28853114a) (w 0x156c220844b0dd6 0x3421f825b025e 0x18400d82bf1156 0x4de12b8318825f)) (q (w 0x95c0bac0e70fb1 0x10fc09b86eb0303 0x18415f800d04e2 0x2c450400d825e) (w 0x23e047888e80c3 0x196404184ad02ad 0x4be00680ba8107 0x4bc32d84310451))) (q (q (w 0x4be0068267087e 0x290c0748caf002d 0x9c46d7413780e2 0x2ec0418dc70036) (w 0x2eb43f24083887e 0x4bc05d8083033e 0x23d40e14083801a 0x20c00688950082)) (q (w 0x97c0f682f6825f 0xb7460d879302aa 0x10fc09780e70faa 0x4be041800d112a) (w 0x4bc45e8a9d0449 0x20c44a843f02e6 0x360418381001a 0x185a041c597023d))))))))) (q (q (q (q (q (q (q (q (w 0x1940e1411f8b3e 0x55e2718360825f 0xc1a0c3c0090419 0x2408641d18012) (w 0x76e0048c78821b 0x334a0f0c0091849 0x241a941e58012 0xae004802a83eb)) (q (w 0x352004c0090291 0x2d246bc41498926 0x892101c2d704de 0x1d44e68ae71652) (w 0x35e4126879302e2 0xa5446c86cf18da 0x39c3ea82d70386 0x82e1c0807104de))) (q (q (w 0x22a4105825701a9 0x554651420b912a 0x1043678ceb0f26 0x70c63f88f511b2) (w 0x1afc45e865d08ea 0x1f5416b826f02e6 0x1061c0820b01ce 0x82c020809d0449)) (q (w 0x36e24980da8083 0x36a105c2411601 0xd7c1de800d02b2 0x3616c80410672) (w 0x3444a8aeb0d69 0xd7c45e80e70faa 0xce41508071043e 0x5640c1400d8082)))) (q (q (q (w 0x2b3407387d501b7 0x22f40f58149113e 0x83644a800d0082 0xacc4ed86a31291) (w 0x96c63682bb0da6 0x31405cc0bd0172 0x22bc42f81cd021e 0x225400680e30a36)) (q (w 0x137443b80e70faa 0x96419c8b9b0fd2 0x8941c08041041a 0x1fa447a81b6801b) (w 0x38c32e8475184e 0x2bac1c081730d7e 0x1ad40a18041001a 0x36020800d15d6))) (q (q (w 0xb9a020c58d03c9 0x5c409b40bd8036 0x1f5c10187950fca 0x181c07385e50886) (w 0x31615f819f04f6 0x273409984330149 0x3d400b8075169e 0x28240b880e301d2)) (q (w 0x239203ac06d0abe 0x1ebc03a878f03da 0x22b405e888f057a 0x60203ac0c50036) (w 0x9c444c40a584e2 0xafc052844303be 0x1f5a03ac0c500ea 0x39c12b80a5857e))))) (q (q (q (q (w 0x318c03a865503f6 0x4640b3801b018a 0x1d600680c500ea 0x1f3c06dc49301b5) (w 0x2f4447810f81ce 0x6c062854d115a 0x252205ec01b1136 0x9c40e088a31986)) (q (w 0x1d406280bd0233 0x2e408440bd801a 0x15bc3e7810312b2 0xd404e887101ce) (w 0x229444d82bf1156 0xd631e80b10036 0xafc33e83a30fad 0xd412b80e70f9a))) (q (q (w 0x27422140b9818a 0x110a081c88d057e 0x40c15f867d0746 0x2f406280b9006a) (w 0x26c2006c00d00ea 0xd627984ef1966 0x183c195849b00b1 0x1d62e7840a80b3)) (q (w 0x1ed423d80d11089 0x26bc2668661057a 0x221c26d88bb127a 0x89205cc2bf001a) (w 0x2f615e87b503b6 0x11ec6208ca90271 0x22ec0688101127a 0xb5c15f87b50d26)))) (q (q (q (w 0x2f43ea848d057a 0x9bc0068887099a 0xc8205ec00b07e2 0x26943f48d410636) (w 0x1e4c3da87d509ba 0x2f40b0815f02b2 0x105c43b40b98172 0x3444380b9017b)) (q (w 0x5cc52682248173 0xe92062c0b9112a 0x127c2108aa90dca 0x1ddc15d80c5117a) (w 0x35043ea88690d92 0x221c4578877045a 0x16cc00680b9112a 0x2e600688870702))) (q (q (w 0x242c15489eb04a9 0x2cbc3dc40c584f6 0x1e9c00587ad018a 0x1ebc00687a909b6) (w 0x2b3a062c0b90036 0x31408c867d0caa 0x1e9c2f2800b0f5a 0x343d484db0f6e)) (q (w 0xafc05c801b0f5e 0x196c0f940c5857a 0x40e1e580a08203 0xb6463f86c317d5) (w 0x2e2084c59704de 0x304c0b74133814e 0x76c66c87ce826f 0x212432a88ad0036)))))) (q (q (q (q (q (w 0x48405c801b015e 0x31423d80bb04b6 0x34432a8848815f 0x31423d81370232) (w 0x2e408a8133015e 0x330c15740af801a 0x2bc45580610322 0x18605c801b0266)) (q (w 0x8bc0848a4501d9 0x45426d88790036 0x2be05c819f001a 0x28fc53c8041022d) (w 0x1f1c30c8655123e 0x2bc138825701da 0x21e4117886d0bca 0x45426d801b00c2))) (q (q (w 0x2872020c00d0172 0x3b2030c0f301a2 0x5cc0808271040a 0x1334079808f00c2) (w 0x2e400d800d0082 0xaa006c2bf018a 0x22aa020c5e9033e 0x17c3d4406187fa)) (q (w 0x1f9c45b40af8f6e 0x22fa05cc5710ada 0x316206837500be 0x346456806f1101) (w 0x4263e4806f0fb1 0x45e43e806f1131 0x466441806f116d 0x23e455808f0f5d)))) (q (q (q (w 0x2bac099c6b5166d 0x228c037887e826f 0x40e1e881028273 0xf2076c01501d9) (w 0x1f9c09886450b86 0x21ea01ec2d90126 0x24e0378899015a 0x3e0c4800f028d)) (q (w 0x2b63dc806f0f51 0x282098c01510f5 0x1fc03a811d0692 0x1eb40b4846f046a) (w 0xaec01e40758f9a 0x51e20d800c8287 0x356443f8071026d 0x4de006854b0a7a))) (q (q (w 0x186c00b80370181 0x540c580a1067a 0xf241af40c1801a 0xb40604161866a) (w 0x17b400584f9006e 0x28430d847502e6 0xaf43d48161063e 0x2ec03882bf1112)) (q (w 0x4dc07e81370a7a 0xaf415f808e805b 0x1ecc006402d805a 0x1c41508132806f) (w 0x34401680368183 0x13c59c4133801a 0xafc44486570c32 0x3401b888b002a))))) (q (q (q (q (w 0x302016c02d0176 0xb4099804f95d6 0x2a542da402d8176 0x3402f82d9057e) (w 0x2a5c01b40c1805a 0x3401684190182 0x1c2c18d81568183 0x2a52007c00f053a)) (q (w 0x1064098805f057e 0xa840074133801a 0x304098816d00e2 0x3401680bb0832) (w 0x1d6436487ed014a 0x17c13781330bf6 0x3420c80c10262 0x296005800f805a))) (q (q (w 0xdfa060c1cf1341 0x342068173057a 0x3420c898e8267 0x10e209bc02d014a) (w 0x6341bf81d3039e 0x2d407a8675057a 0x3400a887b05b2 0x7dc67d8016816b)) (q (w 0x19141bf86f70b2a 0x694476849f057a 0x321c3648777016a 0x9f403881370bda) (w 0x4cc00a887b05b2 0x1064052840d001e 0x3e006802d0176 0xb420682bf00c1)))) (q (q (q (w 0x772007c00f001a 0xce407482ad0636 0x10c22d40a58542 0x30442ee811d03a2) (w 0x2bc26e843b0a56 0xaf415f800d1112 0x3420d82a1014a 0x2302021c51b001e)) (q (w 0x10c28d800f099a 0x107443d40b5801a 0x107454b40f5802a 0x3d2099c7910bf6) (w 0x3428d800f0086 0x3c05a80fd0266 0x10e00680430a36 0x100c01880e5002d))) (q (q (w 0x6ac3f2813b0856 0x1f5c0a380bb02da 0x10dc3ac86c910d2 0x10c15f823d0bf6) (w 0x1d1a018c00d00be 0x1ccc1ec830b00e6 0xaf4057847b0876 0x1c8415f88890bde)) (q (w 0x17ec3a684f70e9e 0x9bc00581390a82 0x34021803101a2 0xafc11e80368063) (w 0x3402f80310086 0xaec2cb803c80e7 0x1b2411587290a82 0x9bc3a688e90eb2))))))) (q (q (q (q (q (q (w 0x5fc3aa88810062 0xafc444800b10fe 0xc6021800d00e6 0x10c018806b06b5) (w 0x3054007403d801a 0xda007c03d028e 0x10c00780610a8a 0x2ea007c03d001a)) (q (w 0x3054440403d883a 0x34021806b1116 0x50a039c00f0062 0x7143a6872911d2) (w 0xbc42cb86ed0bf6 0x3c440806b1116 0xc403982a90086 0xc3c006400f801a))) (q (q (w 0x1ae20e800c8063 0xdc01880e70211 0x3c039c40d001a 0x3d62a2800c816b) (w 0x3d445581f910e1 0xaf4007804300d6 0x15140164043816a 0x3c206800d016a)) (q (w 0x1ca007c2bf0086 0xb6007800d0aa2 0x343e4805f0fad 0x76c4c24043805a) (w 0x2caa035c02d1112 0x10dc3f281651486 0x10c006806b00be 0x3c2fc81d70062)))) (q (q (q (w 0x1d2018c2bf001a 0xdd2021c00b0166 0xb40188015006e 0x106c05d402d801a) (w 0x342a8802c8063 0x2a9c636400d801e 0xbdc31380ea801f 0x133431e82d90cc2)) (q (w 0x165c16f402d801a 0x17e412d802c806f 0x34111402d80be 0x1e5c0bb8a4e80d7) (w 0x82039c06f0cba 0x10f2010c0b10586 0x6ec411407591b2 0xa2a059c299052a))) (q (q (w 0x82205ac2110196 0x3405a40cb85b2 0x2ce10780b2816b 0x922075ccbd1a15) (w 0xa6a07ac00d08de 0x1941194133801a 0x9e40c34065802e 0x69c0e985c50396)) (q (w 0x5a02dc00d00b6 0x340d8805b01e2 0x19402581d280b7 0x6c407e828900e2) (w 0x4cc00681a30aea 0x15245b8404b80d6 0x2754249809881fb 0x21c416c85490382))))) (q (q (q (q (w 0x1eba09bc41d10f6 0x7ac09b414382be 0x2304025800b002a 0x1ada09bc4cd0016) (w 0x9a0a3c2d702b2 0x96403183391736 0x51c06a40279152 0xbba013c8bd004e)) (q (w 0x165c37e81c10a8e 0x18f40f588a900c7 0x221c025802702af 0x2f420d8027826e) (w 0x172013c0270016 0x9e013804b801a 0x17616c81c10151 0x3431d80cf0051))) (q (q (w 0x2a626d81148053 0xa3205ec00d0a61 0x341424115801a 0x37600680dc826f) (w 0x37a069c00d01a5 0x340cb40df801a 0x59e00684fa82c3 0x15d20b4c00d0a51)) (q (w 0x3413a416f801a 0x606006819882ff 0x163a0c4c00d0359 0x34192418b801a) (w 0x65e00685a88323 0x25420ccc00d1275 0x344c441a5801a 0x6b600683568357)))) (q (q (q (w 0x17520dbc00d0b5d 0x342eb41cb801a 0x5ee006817a839b 0x17c20e7c00d0bc5) (w 0x341a641d1801a 0x776006860283af 0x189a0f6c00d0c21 0x3408641f7801a)) (q (w 0x31e00680c6821b 0x250a0fcc00d0c85 0x3411f41fb801a 0x81600686488407) (w 0x193a104c00d04d5 0x34191420d801a 0x35e00680d6841f 0x10d205bc00d016d))) (q (q (w 0x341a74211801a 0x88e006866a843f 0x142a112c00d0c7d 0x343324229801a) (w 0x8b600685228457 0x942117c00d053d 0x340674231801a 0x8ce0068612819f)) (q (w 0x68a11bc00d0d79 0x3406141a3801a 0x68600681a08187 0x6c20cdc00d0335) (w 0x3407841b1801a 0x8e600682ec81e3 0x80211dc00d04e5 0x341864201801a)))))) (q (q (q (q (q (w 0x8fe00682b0847b 0x2aa004c00d0011 0x3403340ab801a 0x36600680d880cf) (w 0x152012c00d0049 0x3a4032400d801a 0x5bc09981b10512 0x4a417b40558346)) (q (w 0x1524462406585b2 0x6c61178bac8253 0x422120c0270175 0x1034073829905ae) (w 0x1d60e080748487 0x61a0e8c1d10539 0x7ac02a4249844e 0x31fa128c63d049f))) (q (q (w 0x2954051425391b2 0x335404740a390e2 0x9c2a8825b0252 0x4a40a2425784a2) (w 0x55a094c25704a2 0x2dc128824103be 0x110c45d41298252 0x5c13680d8828b)) (q (w 0x11d407180e918fe 0x348c2e3898c82af 0x23a446c82d90376 0x18f40f5812883bf) (w 0x2af408d80a08253 0x121432e81eb14fe 0x299c68580890846 0x1d0417b82b7029e)))) (q (q (q (w 0x1d643aa84850db2 0x31ac0f7865d1a26 0x18f405885f90aa2 0x96c16c86250482) (w 0x4a430782510dfa 0x95c02588a884af 0x944094860f0dfa 0x296a094c63d03d6)) (q (w 0x13bc04483bd087e 0x27fc242849909e2 0x22616c860f0d2a 0x9340dc81511409) (w 0x69c0e987c7049b 0x1c416c837f047a 0xa240d181330472 0x106403542518016))) (q (q (w 0x946094824104a2 0x95e005811310ed 0x1f54133c1330479 0x44c11c830484d7) (w 0x4a4005802f09b6 0x946120825104ae 0x95e15480a9135d 0x7e4611850311d9)) (q (w 0x154405184f90aaa 0x2c094886b04a2 0xd8428681148147 0x1b40678add0a32) (w 0x4141bf859507aa 0x5bc1478cd505be 0xb642aa88a70016 0x9be2fd874d11d2))))) (q (q (q (q (w 0x9bc0bd81b919e9 0x220c3e28cd5054a 0x17ec3ac86a70d92 0x155400582a903f2) (w 0x220412d81df09f2 0x15442fd874d00ba 0x904051841904a2 0x2e9c3e4426f8252)) (q (w 0x574211831511de 0x160c65e850f0a22 0x197408f862b0af6 0xde416182b70a4a) (w 0x189430781ef1a26 0x53c27c855504de 0x1740ef82f71102 0x1d3c3a686d90ec2))) (q (q (w 0x17ec16c825b0eb2 0x154405184191106 0x18f4058816f0bf2 0x17612881290482) (w 0x18e00580630ab5 0x33ca051c1fd110d 0x7fc471841107aa 0x57616c81d9093e)) (q (w 0x1f546288d430069 0x2c0b7817302ba 0x22a437484f90aaa 0xb14312863d0cba) (w 0x183c37e80a307b6 0x174031800b04ae 0xd6120812904a2 0x1f3c03681d90f1d)))) (q (q (q (w 0x8bc0b981d10476 0xd400d87af0036 0x183c37e80a3058a 0x904128806304ae) (w 0xd6094805d0016 0x156a02ec4b3124d 0x21da031c5f90dfa 0x5412740a38262)) (q (w 0x2252094c06b0016 0x27c02a415d822e 0x5740358129117a 0x222a02ac035004e) (w 0x932035c887002a 0x1ba40e981a705ae 0x9ac099823900e2 0x22540d18289081a))) (q (q (w 0x9c01a80a30832 0x8ea02ac0550016 0x15204fc133025e 0x54417b40558226) (w 0x704121411385ae 0x7ac3ac80d10d92 0xd400a85510bf6 0x452094c0550016)) (q (w 0xe40be85170bbe 0x5c0698189063a 0x38c04e80e9109e 0xd40b78129117a) (w 0x3bc23a80728073 0x9c01c80ba80e7 0xe6005803500d6 0x1a6403b82490cd1)))))))) (q (q (q (q (q (q (w 0x63400e8181046e 0x199c0ff82af03c6 0x1b1415b82c302aa 0x1f5416b89d716da) (w 0x96c457816f09fa 0x151c0e0800b081a 0x28203bc173019e 0x4341a18127042e)) (q (w 0xc74107807b02fa 0xa7400480fb0312 0x1dc25a81d10236 0xc1428d80cf02e6) (w 0x2c206809109b6 0xd841c78d5e80ef 0x1b4675845b011a 0x4d203dc15307aa))) (q (q (w 0x19c00b81870222 0x14d4136833d0b4e 0x23640dc82950a6e 0x139c0aa86cf140a) (w 0x1f5416b807b03fe 0x15540fc800b081a 0xa740b980cf09f2 0x15540fc815301de)) (q (w 0xec374406789f2 0x1dc454806700f7 0x96c0518419117a 0xd405d8039081a) (w 0x12c02a800b004e 0x9e20b80ba8017 0x95a01ac8c110ed 0x5a01cc2a901da)))) (q (q (q (w 0x12e07480e303ba 0x112202ac1dd0385 0x23a43ac86c90926 0x264033c5fb0e9a) (w 0x12c43b800b152e 0xb4543888880ef 0x7440f081a5087e 0x5ac00580d710fe)) (q (w 0x1d3c3b080670f92 0x1d6436c8d790f16 0xb6443f854b0bf6 0x1dc43588870016) (w 0x19e01e802d8176 0x5c43c982071af1 0x3c40e1407785b2 0x1f5406d808d8266))) (q (q (w 0x39c0058895113e 0x39c04b81a68123 0x2d6c1af80770342 0x22a410f83390292) (w 0x2b3429f813300e2 0x227c1f880910a7a 0x19c016800b112a 0xb601683f112fe)) (q (w 0x5c06f81a1026d 0x8040164067841a 0xca40da829880ef 0xeda048c1c1082a) (w 0x226a04bc5970382 0x6b429e8097021e 0xb403b800b0036 0xb42fc802f0176))))) (q (q (q (q (w 0x1de0058194805b 0x21da04cc16503a1 0x41c342409d8836 0x1f540a0813f010a) (w 0x2b0417487930462 0x2543968741048a 0x7143bb87710ee6 0x165c5ea8bc9038e)) (q (w 0xb64058848b0a7e 0x282042c15f115e 0x40c6168c8f0626 0x16c0d08d4102f2) (w 0x3fc04288a90542 0x1dc26d81cd00e2 0x18f4330824b01ae 0x17c09982250f6a))) (q (q (w 0x60a02dc02d016e 0x7dc2a687b502be 0x2dc03b805b00be 0x18f4330802d0916) (w 0x16e01684db013a 0x2c44f801f1141 0x2a1c2f08208803f 0x27fc3b7876104d2)) (q (w 0x4cc0b483f10916 0x21602d802d00ee 0x60c3b984d50025 0x2b3424589ff04b6) (w 0x16c01680770016 0x105c01a4013810a 0xb40098035881a 0x8bc1d682548027)))) (q (q (q (w 0x16e005801b1136 0x60a03bc0a70025 0x1dc2a6885d0286 0x122c05b820300b6) (w 0x2c009801b005a 0x197c0eb801280b7 0x16e31e805b0c4a 0x1cb40d08d950fd5)) (q (w 0x1c40dc877103a6 0x122c16c81bd1792 0x156c13d819f10de 0x103400985f90152) (w 0xeb4005805b005a 0x122c20680a90ab6 0x16c00985f9005a 0x197c0f9801280ef))) (q (q (w 0x21631e80770c4a 0x4c016841700c5 0x21403b860f00b6 0xac16940138176) (w 0x2c00981690266 0xa60b98028805b 0xaa00cc01905c5 0x8e4009405b82d2)) (q (w 0x5b406b80e080c7 0x21611081b280ef 0x5a409d80d9047e 0x2562f0800b01ba) (w 0x1f406c80850229 0x33c0b98a81129e 0x4c23a81670266 0x4a042c00b016e)))))) (q (q (q (q (w 0x2dc04280c70052 0x21c152817a8053 0x13c1ac81df0616 0x23c576806d07aa) (w 0xdc3bc86c90e42 0x6143ac874f0e9a 0x1ed43d8854b0bf6 0x133401487ad0f52)) (q (w 0x107a014c00b0026 0x2e42fd86f90dca 0x1b4c47481df12c6 0x2b3412d81130d9e) (w 0x133431e8133010b 0x21e00580290026 0x1514047c0370bf5 0x23a04ec00b113e))) (q (q (w 0x171c129408f8a7e 0x97c089812b0d9e 0xbc10f81770f26 0x54416e8013011e) (w 0x226a04ec09d0b2e 0x29e005887f009e 0x5dc45489cb0f1d 0x2e6009821f009e)) (q (w 0xf5406182f9002d 0x272c150878b0466 0xb7405c802f1102 0x13c45440b98026) (w 0x29c05c854b005e 0x2140a8809d0026 0x133431e8029010e 0x2c05b81670026)))) (q (q (w 0x1e6445881568053 0x4c3e48167099a 0x6416081e6810b 0x1b2416c8013009e) (w 0x2142a585fb0eb2 0xdc3ac87cf0d92 0x1f543e8854b0bf6 0xa405b87cd0f92)) (w 0x198016 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,1769950938648330244),(2,8560325195777566638213),(3,14362591365),(4,1148522919011524741),(5,229),(6,14430150840),(7,31435650194525982847959071),(8,119860929085644),(9,1835135),(10,17114497145),(11,9798992004),(12,1116979577530318934),(13,2040039),(15,136353804157028),(16,933444875396658045261275537439),(18,3911160138226731360260),(19,15033098325),(21,1099002018432221341),(22,959336548007706664),(23,14362280022),(24,15033376855),(25,114859390407724804742823974),(26,1117015867118067799),(28,963886876946563157),(29,5839167517),(30,15033376853),(32,1121520016568852520),(33,1013427020857851932),(34,1044958823239434373),(35,1148557008301629588),(37,1761493),(38,1000352277245615163904899727392),(39,127008694263848),(42,136353871995000),(43,9335065932723589333078),(44,4686036001307274960975),(45,123709353820317),(46,8781690634308620116113),(47,139102516093015),(48,1035945570361876582),(49,10537132072),(50,1441221705988440093),(51,117110337486888),(52,1711436586065436741),(53,1117010369560166486),(55,17114521721),(56,1122344),(57,614086269717331180060668796944),(58,15237479035874883125289),(59,1013427026496053288),(61,9150548947438897127509),(62,139104060407987),(63,1013430876330262687),(65,38387896264764402701041726),(68,519993996514997429502173416251322765017119),(70,136353871233064),(71,69827109380197),(72,549710364953614070324035829801),(73,968343197238165588),(74,8117526775162048061481),(75,69825968529449),(76,12349333661),(77,557135585493246925617446846596),(79,9150598488684133023784),(80,14631420108),(81,136353669955668),(82,127008023158824),(84,136903559970901),(85,138000320405637),(86,702630819223224348),(87,7896165816038547464220),(88,67),(89,14906365422556672409641),(90,1098995419416133779),(91,2064508),(93,1835104),(94,134152768077972),(95,9408956488505013092392),(96,1044962122310672424),(98,1143983582907146327),(100,117658214178902),(101,69827377963111),(102,8523350610944776216669),(103,1286293),(104,1035897191648772182),(105,1220741),(106,136353871233054),(107,1745045),(108,9003001997755556274309),(117,61147023364825318566508913366994894889),(119,123709890871453),(121,138555177050236),(122,123709354033309),(123,1148544913673740498),(124,125737435473566318394671201),(126,10921017483819036778532),(128,139104932864040),(130,1139528367697166352),(132,711638018477965342),(133,544755884492269719793700077702),(134,1148513574035120285),(137,175925081923613),(138,134152365310100),(139,1008875593884500054),(140,69277353599062),(141,1013431975707672733),(142,117112150016204),(143,2576175538225186111841110736715820),(146,4686036000206823350301),(150,139649050722388),(152,116556689252436),(153,1515560),(155,12349374612),(156,1026889992394014806),(162,138546787582048),(163,56631358726175),(166,631424986680883916090914365526),(173,1441185968370720785),(174,1117015861346697302),(176,1315075283132653572),(177,309517049897546908324474372112),(179,2072821),(180,2007253),(186,139652406165534),(191,1532083),(194,66527433056273),(195,12483674284),(197,16846069893),(200,14765695186),(203,16442687608),(204,136349442048084),(205,11611185192),(206,4095636594410694066220),(207,16711622696),(208,11074052136),(212,130305886830728),(213,136903426252884),(214,2040040),(215,828750302299594792),(216,16980582625),(219,14295908548),(225,136353871331448),(228,51510160965159271914114674032743088134),(229,124806919127188),(230,16442687572),(231,14295908485),(232,12349341855),(234,139103053717710),(235,2097401),(237,139102516404381),(239,227057674346537),(240,120960574546068),(242,140200551743647),(243,11437458741348236861444),(244,126459139006569),(246,16712007893),(247,4686036011203483729982),(248,1117020816129425449),(250,68010268689594547740868765),(253,139647976980564),(255,1117010369560313872),(256,2039848),(257,139103523479709),(258,14295695538),(261,589329282357246507198218027049),(264,116010826104980),(265,13909308957866978517030),(266,68177841807427),(268,68177841971287),(269,1148541615004664012),(270,1144038011215790205),(271,14429913248),(273,15101239501),(274,139102516609181),(276,1032497608812508675160738111573),(277,15101288661),(278,17114800353),(279,2039993),(280,12349333649),(282,123709353992340),(284,15100780584),(286,15101001887),(291,13208413748962578186278),(299,963886876812312661),(300,140203236450511),(302,38085258954455229361668140),(304,97318524297256),(305,2150175606465101724096830399414301),(306,77078319285472674971369662),(307,15100796968),(308,1098979476094558292),(334,1302660),(336,15638257704),(343,162734633459748),(348,8053940326),(355,4683329372747963837720755194552199719877443610),(361,125354795573348),(370,56627600556063),(372,1657385142991986705),(382,4686036011203349512284),(383,9335178535360133709981),(384,1044962121103302792),(385,572025879065829446),(386,1117010369560412285),(407,1468220762757849094),(419,3984960646211441074212),(424,1098998719897116820),(426,1148544912465322129),(444,13909417057456134676528),(446,6287809451552621441090624690470916),(462,567611759361752436411184634296069907660844),(513,120960574849172),(554,121510330744989),(571,1603350193733673028),(572,1139497575264215070),(575,12986944728738600034321),(611,1657393389731881001),(621,8322211925),(622,14295867549),(641,227057674674207),(658,224858517356590),(685,116556286443604),(720,1013431426018943109),(728,13577290084191100542993),(742,4686036000207159353375),(790,140204712927445),(806,1139534415615606868),(820,1751958533056086060),(823,1823994134176776196),(831,14093884489945752133694),(833,3350793),(837,9335169515514951745656),(842,1720444885033402430),(851,3547433),(854,1783483730447679532),(855,14942340130748496445506),(858,15101280465),(859,56629009915936),(863,77380403053824951515848824),(868,3547447),(869,13208337187768912887849),(876,3547457),(877,86871888601118),(881,3318087),(884,1117010369560412188),(893,3383639),(908,3514721),(912,3416421),(916,3383655),(928,3481969),(933,8302034749398522790045),(944,3416445),(994,8859074590),(1011,210015244730478),(1014,20804157471),(1021,37783433336941040001228877),(1030,507587455961990950708201242668),(1063,136349240860792),(1068,202318260559913),(1070,69825901404201),(1128,15348254076461151551536),(1132,3383607),(1140,3383679),(1169,210015244730462),(1191,8744783632610385698964),(1193,7674732831760427630725),(1198,725132871756660764),(1201,3449209),(1204,116558702551124),(1212,38388006954236044078727216),(1216,117111746961556),(1225,1139548160517644493),(1234,1148538315798208669),(1254,120956816334981),(1262,1819630178431926301),(1279,210015244755038),(1282,34088081997856),(1294,1139547610023633044),(1303,33249445004553216239992870),(1314,140204713124024),(1316,8302034753246812422172),(1325,37783433354957087375491120),(1326,3023169),(1331,1153045214563803169),(1337,20804059155),(1339,1153045214430208095),(1342,126454307201126),(1343,138553901416550),(1347,1711437685778587740),(1365,20805214270),(1381,20804255763),(1382,136354743525417),(1392,1139547610023633080),(1393,1657384043480211504),(1397,127008694296791),(1405,126035128849273411945013284),(1409,3763487110841554223108),(1412,13134550210374026240036),(1418,2576128491667288936085707345477676),(1424,107598235323386771133505541),(1432,1612345298226110505),(1437,77380661366798129219485894),(1445,267426484136043858984283013152),(1458,1044957722989609096),(1462,463904849701183520),(1463,463897152649953311),(1469,112713230590085),(1472,68916594074382001775902852),(1485,140202431144134),(1511,7637744759774295195784),(1524,1603340847884836900),(1552,314474552821487180410968883246),(1558,1044962121035686024),(1576,140752589545631),(1589,25233924137),(1590,175928370397215),(1628,4686036001307274756144),(1632,10921017483819036778504),(1643,117111747141780),(1669,1657384043480219689),(1673,4686036011203080994878),(1675,14647034586384019038212),(1689,1013422629388877957),(1696,136350113235064),(1700,136349911851128),(1704,1612345848116297775),(1711,9408956494009484279928),(1724,175928370511889),(1730,1657384043480358929),(1743,9740317738225044078596),(1744,1139544861982810269)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2752835 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x253c03e80d90539 0x39c3d48475019e 0x2c0b3801302da 0x782014c019016e) (w 0x203201bc46d01ae 0x191405086150b3a 0x1fc24284a91246 0x1f616c801309da)) (q (w 0x22c1ac89530135 0xf5403e8057066a 0xb0415a878b00da 0x1b6447481df02b6) (w 0x22042fd87590e9a 0x25c0738883005e 0x5b40e88133159a 0x48400c80b70162))) (q (q (w 0x2c00982d90052 0x8e402787ae8033 0x1ad421184a28053 0xbdc0a784f10112) (w 0x1494388802904b6 0x121436c88e9056e 0x167c2ce87590e9a 0x7bc2fd8d130ada)) (q (w 0x4c16c84cd0196 0x1ed40b986be80af 0x15c2a8802880ff 0x1974009807f0196) (w 0xa6162863d0c4a 0x344c064843f14ed 0xbc2be854b05fa 0x2c416c802910fe)))) (q (q (q (w 0x18f400c86250cba 0x226a00cc00b0026 0x29fa014c00b012e 0x87c0b98057812e) (w 0x6c4117801b0402 0xbc0d6853d0026 0x6ba00cc0190bf2 0xb4a03fc1c301a6)) (q (w 0xadc08f40858016 0x1d8434a82c3150e 0x21e36786d111d2 0x582044c0970ab5) (w 0x7a045c6690d32 0x17e400c840d011e 0x29240a58134811f 0x5b40908475019e))) (q (q (w 0x17432640978026 0xb0415a810500fa 0x165404b86e902b6 0x85468585bb077a) (w 0x23a404780610432 0x96c02f87550e82 0x10640e8813303be 0x140c05b847902da)) (q (w 0x1d6436c80130e9a 0x103400f854b0bf6 0x17616c85f90032 0x4c04b8da10d69) (w 0x642ce867e80c3 0x2dc133847880fb 0x1d3428180190026 0x103400f854b0bf6))))) (q (q (q (q (w 0xb1a047c5f90032 0x1ba403282b50246 0x15ec2c0857f00c2 0x2dc02e805f08f2) (w 0x23c12d81df05ee 0x1b64474850300fa 0x17ec3ac874d12c6 0x73410c821505b2)) (q (w 0x103400f854b0832 0x21ba02ec5f90032 0x17400c8419005a 0x40e4402d8016) (w 0x2c2427f808b0b92 0x1b24390876100d2 0x1d3c2b6859f162a 0x344c15b82c30eb2))) (q (q (w 0x152c17e85fb03de 0x32c30780190afa 0x601682d900ba 0xbdc15b8a6701d5) (w 0x121424a86d90e82 0x1d643aa83790b3e 0x31ac12d81ef1a26 0x4c16c80010aa2)) (q (w 0x174312865d0032 0x6058863d0bf2 0x6c44d85470051 0xa60058001113e) (w 0x2b84079804105a5 0x444f8013033e 0x812016c0290016 0x11b409981910bc2)))) (q (q (q (w 0x8c001405d8026 0x2b2c23b85010de6 0x1fec3648721078e 0x20c3bb876f04be) (w 0x133416c87e71972 0x1642be860f0026 0xc0c19684f70b2e 0xb405880038032)) (q (w 0x4c266805d028a 0x10453f40238002 0x1ed2020c0130036 0x1dc01587d5024a) (w 0x51401681690032 0x4cc00984cd00ba 0x14fc01140598002 0x17401680590082))) (q (q (w 0x10602d80128047 0x44a001c53f0005 0x1ed43ea85030d9e 0x400c8203006e) (w 0x2c011825b0026 0x5cc04a80f4806f 0x51416287b508de 0x4c00084cd006e)) (q (w 0x10402b40378046 0xdc00d822f15c2 0xb4011854d0026 0x51408088768047) (w 0x6400984cd09b6 0x18c03d402d8002 0x400c840d10ee 0xc53f40378046)))))) (q (q (q (q (q (w 0x21400d802d0c4a 0x2c4016803700c6 0xf0c0b140038046 0xbdc3b789ff1842) (w 0x21c1ce85cd14b6 0xb0c2cf859d023e 0xb6442e89790572 0x136c307857d056e)) (q (w 0x96c014854d0112 0x4c26680230006 0x605880010032 0xe005811b1701) (w 0xb14446802b0f59 0x228c00a81690836 0x4cc000800b0272 0x227c451806f003e))) (q (q (w 0x812009c0010016 0x1b2400cc1331556 0x14fc00fc5fb0eb2 0x408482d70026) (w 0x8c006802e8047 0x9845e7400d8266 0x6440c3808103aa 0x17840bf8cd70336)) (q (w 0x19c10281370092 0x8e0388133044a 0x64420183130239 0xa61f881990d16) (w 0x3fc0bc80070045 0xfc40cc840d00e2 0x4cc112800d00be 0x17c0cc88bd008e)))) (q (q (q (w 0x41f880b7001a 0x68410881ce801b 0xae06b87c50047 0x3502016c133027a) (w 0xfc40cc81330046 0x34016805f0047 0x5dc01e400d816e 0xe40c28797043e)) (q (w 0x150405180150266 0x5d4000800d0026 0x340518039002a 0x28c01c808d0002) (w 0x62006c001001a 0x66099802b05ae 0x1b2400c841d0145 0x4c2a085fb0eb2))) (q (q (w 0xb1405640198002 0x6408b80010472 0x3e200cc001001a 0x15f406781710452) (w 0x14fc009800d1a92 0x4c03f80550146 0x400c88870266 0x57404f8d48805b)) (q (w 0x3400c8887005a 0xe7436040198002 0x106c11c80ba805b 0x4cc13440378032) (w 0x5a420c87ed04da 0x1062fd87590d92 0x10409980770db5 0xdc20d80bb0a82))))) (q (q (q (q (w 0x6420c80a3001a 0x35e201bc0010026 0x14fc2be8d8514ba 0x3400981710f26) (w 0xdc01187d505ae 0x35c03880ff1a92 0x6400684cd006a 0x3522009c0370266)) (q (w 0x4c00cc0bb0472 0xf2006c00d006e 0x29400080a3009e 0x4445800d115a) (w 0x73c06080168027 0x2d410881cb0542 0x28c09681fb02d2 0x4099800d115a))) (q (q (w 0x7a009c0130832 0x4e401582d70a96 0x2c0008133002a 0x1043e7401f8026) (w 0x2c02f80b703d2 0xac15083008057 0x8ac03b80a10d6a 0xc403881330446)) (q (w 0xc02015c015001a 0x7a018c0a10d6a 0x2fa009c0130056 0x4c45e8887001a) (w 0x2d9459d401f8002 0x198c05085a5066a 0x5a4112898106a2 0xa416288ba8057)))) (q (q (q (w 0xac3da8179185a 0x8c150807101fe 0x133400688a9117a 0x400980d70266) (w 0x8e00f84cd006a 0xa8403882350061 0x34454822b01ae 0xae0098023112a)) (q (w 0x156c01c80230031 0x7c206800d0056 0x3610080010026 0x1c845f4818d026d) (w 0x14c33740138afa 0xb3c05981e48033 0x2dbc006401f801a 0x1ad410d874a8047))) (q (q (w 0xae0b9822b0446 0x28a018c37d0525 0x222a01ac001045a 0x43ec80e70836) (w 0x17ec3ac86d918da 0x4451854d04b6 0x4da01bc00b001a 0x409681fb045e)) (q (w 0x444c8037117a 0x1a0c6cf804c806f 0xfc19786e70dc6 0x33043658b31003a) (w 0x4640e080fd0426 0x1d6435386c90db2 0x4e42fd874d0e52 0xe60058001001a))))))) (q (q (q (q (q (q (w 0x15ec2ca89930299 0x3430c85b105d2 0xd540ea81e0807f 0xbdc167803f0f16) (w 0x2dc0ed80af02be 0x1bc06b855104b6 0xd54050403f801a 0x16c44d284dd0f16)) (q (w 0x34401f857d0192 0x1d0463681090072 0x17ec3ac87550db2 0x1bc2a8825b0272) (w 0xe60058001001a 0x992002c0050539 0xa74261818b0012 0x106c01c403f88aa))) (q (q (w 0x8a01cc0370176 0x7400c402382b2 0x277453982af03c6 0x96c36c86c90d4e) (w 0x98a00cc00d0382 0x160423f8b6d05a2 0x1b2c6a885b1081e 0x6438e87310e8a)) (q (w 0x340af84f704b6 0x1603680048033 0x1ed400280190f25 0x7c401187d503b6) (w 0x22bc566825b1152 0x340148397113e 0xc2c59040198016 0x177420881b71606)))) (q (q (q (w 0x2b2c29d85c90b96 0x1c840dc81bf0fda 0x1b4450288d90df6 0x123463682d70d9e) (w 0x106006851b02b2 0x11fc24386af003d 0x15ec2bf8639087e 0x23643a087190b62)) (q (w 0x35e436786d50dae 0x1e4c32987b5059e 0x1f541aa84c303b6 0x6419a85a50082) (w 0x96c30c8029072e 0x227c4578acd02d2 0xa5a00cc00b001a 0x1d14364811504da))) (q (q (w 0x63400287930b62 0x70401183470faa 0x5a412d88a903e2 0x227c2be8acd01ae) (w 0x972002c00b001a 0x1d040dd84c715c6 0xadc36a82c3140a 0x96c0ac8c6d05ae)) (q (w 0x7e00680010afa 0x1f5406b803f03c1 0x1428d801f1a92 0x2b3444f8019016e) (w 0x2c006802f0176 0x64c5398030800b 0xd1c13686c1031e 0x1f342be80bd0026))))) (q (q (q (q (w 0x96c0e080230fa2 0x66005800d02d2 0x643e7801f1135 0x16c43bc40198016) (w 0x15f400982c50e7a 0x26453e800d010a 0x14f405b80190462 0x75c0f6822f0caa)) (q (w 0x2ec06b80050036 0xdc01c804b0162 0x151c00d889a800b 0x2c0068acd0a9a) (w 0x1f1c04c89688033 0x6ac52288790046 0x4c443d855b10da 0x3412d80050146))) (q (q (w 0x31443ec40058002 0x17c01080a10cba 0x17ec1158223018a 0x17e400c88b71116) (w 0x400284cd0126 0xac064401f801a 0x10c16580248047 0xd7c194824700ea)) (q (w 0xabc0108051003a 0x96c00c81c11982 0x1a9c2fc851b03e2 0x21643a687290eb2) (w 0x1ad463587550e82 0x2c000800d0456 0x7c31680b70046 0x400284cd0126)))) (q (q (q (w 0x6ec21f8032803b 0x840ce825d1492 0x131c16182b7058a 0xe5c25880850afa) (w 0x88c01586b50142 0x1d6436480190456 0x1d543a0874f0ec2 0x1d0442c8001001a)) (q (w 0x2dc63587550046 0x1334049800d0c5a 0x400f801d000a 0x1f643688112803b) (w 0x16c11e80130f72 0x6c11780b7115a 0x228c0fd88bd143a 0x34005800104b6))) (q (q (w 0x7e31680b68027 0x7c116802b1a91 0x4e002801d0026 0x14009803510f5) (w 0x4e1f880058002 0x4002803d1179 0x3a44e68016803b 0x1e5c05680e300e6)) (q (w 0x39c3ec81850226 0x1b6420c806b04b6 0x22f42a785fb0eb2 0x2c00680011146) (w 0x7600e8013000a 0x2dc0cb861905fd 0x79a00fc013002a 0xb5c57d82c30326)))))) (q (q (q (q (q (w 0x31b436886cf11b2 0x86002800d04b6 0x28400a8b7b0385 0x4c12c83391736) (w 0x194c074820a8047 0xba423f8595090a 0x1ed406680230f26 0x8405b801f0c32)) (q (w 0x2e6c42780a10352 0x38c12c87410e32 0x22a436a86d70672 0x227c457814718da) (w 0x3400a825b110e 0x221c06a800b0026 0x64009801d002a 0x4c00e8015112a))) (q (q (w 0x7400a8895082e 0x4200fc013000a 0xce457582591a66 0x7d4022401181ee) (w 0x53c0a883e90f6a 0x12b416b86b70122 0x5444f84f70032 0x354009800b001a)) (q (w 0x5c00888a903e2 0x5407180e9109e 0x7c009800b001a 0x166c0164011803a) (w 0xa6416182b70b32 0x6427b81c1145e 0x1416b857d04b6 0x1d045714017801a)))) (q (q (q (w 0x1b4436a81bb073a 0xadc16182f7140a 0x142be825b0032 0xcd40774023801a) (w 0xe00984ed0006 0x357c03c84730275 0xf5403680070006 0x22a4011815503fe)) (q (w 0x22bc09e82d7002e 0x5412b885f113e 0x1400980cf02e6 0x345c36540038016) (w 0x1a843958a7303c6 0x64c1ce86ad0d82 0x166c2cc8347031e 0x15f427b81c1145e))) (q (q (w 0xadc002800d0032 0x1ba2003c00d04b6 0x4c035803b0006 0x42a001c001000a) (w 0x1cf426340178b42 0x5c1cb825d073a 0x1400680190586 0x2ac32940198002)) (q (w 0x5c11385a5021a 0x2415b84b50032 0x33c08d80e51a82 0x227c42f80071152) (w 0x1f540b684b5115e 0xc140058013002a 0x1400a82570006 0x7c00e80110026))))) (q (q (q (q (w 0x22b40a381748007 0x400688990036 0x87410f40098006 0x40d8822f01e6) (w 0x226a004c0030012 0x3444687cd028e 0x63410840118016 0x70416b800f0122)) (q (w 0x8a4468400f801a 0x96c007877b078a 0x2dc29e80cf02e2 0x39c10f8009148a) (w 0x13dc001822f035a 0x32007c00d000a 0x3c36d8013828e 0x8bc52280b701ce))) (q (q (w 0x1f3a007c0090006 0x17e400782b90042 0x2452280b70a7a 0x8bc0d6801b01ce) (w 0xb943e5400f8006 0x53c0078015911e 0x8bc00d80e7043e 0x39c008800d0006)) (q (w 0x2572007c0030036 0x96c2be8b4b058a 0x14006844d029e 0x4c15c8020802f) (w 0x5400185f9002e 0x340a780030036 0x3c24284c10022 0x291429e80b7043e)))) (q (q (w 0xc00d822f035a 0xc004822d0012 0x17e4013802e8013 0x3600280090006) (w 0x34001822d1145 0x1a005c0010016 0x2400180a9116e 0x14000800b0162)) (q (w 0x160068003045a 0x14006822d1159 0x80030036 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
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
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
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
  intro h27 h28 h30 h32 h44 h56 h58 h59 h64 h75 h76 h100 h120 h123
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u94 := (R u30 Z1500 30)
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2752835 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4007,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1064 85),(R Z2164 u108 108),Z3096⟩,⟨⟨(R Z298 u69 69),Z4126,(R Z298 u69 69),(R Z298 u69 69)⟩,(R (R Z1312 u28 28) u58 58),Z2377,Z3357⟩,⟨Z618,(R u37 (R u1 Z1678 1) 37),(R Z2563 u58 58),Z3722⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1911 37),(R u56 Z2766 56),Z3900⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4028,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1108 85),(R u44 (R (R Z2249 u12 12) u36 36) 44),(R u121 Z3144 121)⟩,⟨⟨Z404,Z4146,Z404,Z404⟩,(R u76 Z1440 76),Z2402,Z3509⟩,⟨Z671,Z1756,Z2604,Z3776⟩,⟨Z923,(R u37 Z1970 37),Z2824,Z3944⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4049,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1166 85),Z2330,(R (R Z3233 u59 59) u64 64)⟩,⟨(R u76 Z486 76),(R u32 (R u30 Z1514 30) 32),Z2427,Z3574⟩,⟨(R Z749 u11 11),Z1811,Z2649,Z3829⟩,⟨(R u27 Z945 27),(R u56 Z2025 56),(R (R u56 Z2885 56) u64 64),Z3964⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4098,(R u76 Z178 76),(R u76 Z178 76)⟩,Z1214,Z2358,(R (R Z3315 u96 96) u120 120)⟩,⟨(R u76 (R u75 Z539 75) 76),Z1569,Z2471,Z3644⟩,⟨(R u32 Z797 32),(R (R u100 Z1870 100) u108 108),Z2688,Z3874⟩,⟨(R Z1011 u28 28),(R u57 Z2080 57),(R u121 Z2944 121),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4013,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1069 85),Z2168,(R (R Z3103 u108 108) u123 123)⟩,⟨⟨Z334,Z4131,Z334,Z334⟩,(R Z1337 u94 94),Z2385,Z3388⟩,⟨(R Z642 u5 5),(R u101 (R u65 Z1704 65) 101),Z2580,Z3737⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1934 101),Z2778,Z3907⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4033,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1130 21),(R u37 Z2291 37),(R u30 Z3178 30)⟩,⟨⟨(R u75 (R u65 Z434 65) 75),Z4151,(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,(R u21 Z1462 21),Z2412,Z3517⟩,⟨(R u30 Z687 30),Z1765,(R Z2618 u59 59),Z3784⟩,⟨Z927,(R u101 Z1986 101),Z2851,Z3951⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z4084,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,(R u85 Z1171 85),Z2339,Z3245⟩,⟨Z492,(R u30 Z1519 30),Z2433,Z3579⟩,⟨(R u75 Z762 75),(R u100 Z1848 100),Z2656,Z3835⟩,⟨Z959,(R u100 Z2042 100),(R u57 Z2927 57),Z3971⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4102,(R u100 Z183 100),(R u100 Z183 100)⟩,(R (R Z1233 u96 96) u120 120),Z2365,Z3319⟩,⟨(R u76 (R u75 Z547 75) 76),Z1599,Z2481,Z3661⟩,⟨Z807,(R u101 Z1889 101),Z2700,Z3879⟩,⟨Z1028,(R u121 Z2102 121),(R u121 Z2975 121),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4017,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1077 21),(R (R Z2196 u11 11) u59 59),(R u57 Z3111 57)⟩,⟨⟨Z358,Z4135,Z358,Z358⟩,(R u27 Z1352 27),Z2391,Z3447⟩,⟨Z650,(R Z1734 u36 36),Z2589,Z3757⟩,⟨Z898,(R u101 Z1939 101),(R Z2802 u120 120),Z3913⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4040,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1141 21),(R u101 Z2310 101),Z3205⟩,⟨⟨(R u65 Z449 65),Z4157,(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1496 u94 94),Z2416,Z3524⟩,⟨Z715,(R Z1788 u36 36),Z2639,Z3792⟩,⟨Z931,(R u101 Z1996 101),(R Z2855 u120 120),Z3955⟩⟩,⟨⟨⟨Z141,Z4088,Z141,Z141⟩,(R u56 Z1189 56),Z2344,(R Z3262 u123 123)⟩,⟨(R u76 Z498 76),(R u32 (R u27 Z1554 27) 32),Z2437,Z3615⟩,⟨(R u32 Z780 32),(R u100 Z1857 100),(R u56 Z2665 56),Z3860⟩,⟨(R Z983 u91 91),(R u100 Z2050 100),(R u121 Z2932 121),Z3975⟩⟩,⟨⟨⟨(R u100 (R u76 Z187 76) 100),Z4117,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,(R u57 (R u27 Z1248 27) 57),Z2369,Z3327⟩,⟨(R u76 (R u75 Z592 75) 76),(R u32 (R u30 Z1608 30) 32),(R Z2486 u108 108),Z3689⟩,⟨(R u76 Z814 76),(R u101 Z1895 101),(R u37 (R u21 Z2720 21) 37),Z3883⟩,⟨Z1038,Z2117,(R u121 Z2979 121),Z3998⟩⟩⟩,⟨⟨⟨⟨Z35,Z4024,Z35,Z35⟩,(R u30 (R u21 Z1085 21) 30),(R u44 Z2226 44),(R u121 Z3132 121)⟩,⟨⟨Z400,Z4140,Z400,Z400⟩,(R (R (R u27 (R Z1366 u11 11) 27) u28 28) u59 59),Z2398,Z3488⟩,⟨(R Z665 u69 69),(R u100 Z1752 100),Z2593,Z3762⟩,⟨Z908,(R u37 Z1959 37),(R u56 Z2812 56),Z3940⟩⟩,⟨⟨⟨Z87,Z4044,Z87,Z87⟩,Z1154,(R u101 Z2320 101),(R Z3209 u94 94)⟩,⟨⟨Z469,Z4161,Z469,Z469⟩,(R u30 Z1510 30),Z2421,Z3564⟩,⟨(R Z722 u94 94),(R u100 Z1799 100),(R Z2645 u123 123),Z3825⟩,⟨Z936,(R u101 Z2000 101),(R (R u56 Z2880 56) u64 64),Z3960⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4092,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u32 Z1199 32),Z2349,Z3296⟩,⟨Z502,(R u32 (R u27 Z1560 27) 32),Z2464,Z3619⟩,⟨(R u32 Z787 32),(R (R u100 Z1866 100) u108 108),(R u100 Z2681 100),Z3864⟩,⟨Z990,Z2064,(R u121 Z2940 121),Z3980⟩⟩,⟨⟨⟨Z288,Z4122,Z288,Z288⟩,(R u121 Z1280 121),Z2373,Z3337⟩,⟨(R u76 (R u75 Z597 75) 76),Z1659,(R u121 Z2516 121),Z3715⟩,⟨(R Z827 u96 96),(R u37 Z1906 37),(R u101 (R u85 Z2746 85) 101),Z3896⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u44 Z2132 44),Z3052,Z4002⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4008,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1065 85),(R Z2165 u108 108),(R (R Z3099 u108 108) u123 123)⟩,⟨⟨(R Z322 u5 5),Z4127,(R Z322 u5 5),(R Z322 u5 5)⟩,Z1316,Z2379,Z3359⟩,⟨Z619,(R u101 (R u65 Z1692 65) 101),(R Z2565 u58 58),Z3724⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1913 37),(R u56 Z2767 56),Z3901⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4029,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1109 85),Z2276,Z3155⟩,⟨⟨Z405,Z4147,Z405,Z405⟩,(R (R Z1442 u91 91) u96 96),Z2404,Z3510⟩,⟨(R u30 Z674 30),Z1757,Z2610,Z3778⟩,⟨Z924,(R u37 Z1971 37),Z2832,Z3947⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z4081,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,(R u85 Z1167 85),Z2332,(R (R Z3234 u59 59) u64 64)⟩,⟨(R u76 Z488 76),(R u32 (R u30 Z1515 30) 32),Z2428,Z3575⟩,⟨(R u75 Z751 75),Z1817,Z2651,Z3830⟩,⟨Z946,(R u56 Z2027 56),(R u57 Z2923 57),Z3967⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4099,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1220,Z2359,(R (R Z3316 u96 96) u120 120)⟩,⟨(R u76 (R u75 Z542 75) 76),(R u27 Z1571 27),Z2475,Z3645⟩,⟨(R Z799 u12 12),(R u37 Z1873 37),(R u100 Z2689 100),Z3875⟩,⟨(R Z1014 u28 28),(R u121 Z2093 121),(R (R u121 Z2945 121) u123 123),Z3989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4014,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1073 85),(R Z2169 u108 108),(R Z3104 u108 108)⟩,⟨⟨Z335,Z4132,Z335,Z335⟩,Z1338,Z2388,Z3395⟩,⟨Z645,Z1712,Z2583,Z3742⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1936 101),Z2796,Z3908⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4036,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1131 21),Z2299,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u65 Z437 65),Z4152,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1487 85),Z2413,Z3519⟩,⟨Z698,Z1782,(R Z2619 u59 59),Z3786⟩,⟨Z928,(R u101 Z1987 101),Z2852,Z3952⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z4085,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,Z1180,Z2340,(R Z3258 u123 123)⟩,⟨Z495,(R u30 Z1520 30),Z2434,Z3602⟩,⟨(R u75 Z763 75),(R u100 Z1850 100),(R u56 Z2658 56),Z3854⟩,⟨Z968,(R u100 Z2044 100),(R u57 Z2928 57),Z3972⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4114,(R u76 Z184 76),(R u76 Z184 76)⟩,(R (R Z1234 u96 96) u120 120),Z2366,Z3321⟩,⟨(R u75 Z551 75),(R (R Z1600 u91 91) u96 96),(R Z2482 u108 108),Z3663⟩,⟨(R u76 Z808 76),(R u101 Z1890 101),(R u37 (R u21 Z2710 21) 37),Z3880⟩,⟨Z1029,(R u121 Z2106 121),(R u121 Z2976 121),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4020,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1080 21),(R u75 Z2214 75),(R u57 Z3112 57)⟩,⟨⟨Z371,Z4136,Z371,Z371⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),Z2392,Z3465⟩,⟨Z651,(R u100 Z1749 100),Z2590,Z3758⟩,⟨Z899,(R u101 Z1941 101),(R Z2803 u120 120),Z3915⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4041,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1142 21),(R u101 Z2311 101),(R Z3206 u94 94)⟩,⟨⟨(R u65 Z450 65),Z4158,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u32 (R u30 Z1501 30) 32),Z2417,Z3525⟩,⟨(R Z718 u94 94),(R u100 Z1796 100),(R Z2641 u123 123),Z3816⟩,⟨Z932,(R u101 Z1997 101),(R Z2856 u120 120),Z3956⟩⟩,⟨⟨⟨Z147,Z4089,Z147,Z147⟩,(R u56 (R u32 Z1191 32) 56),Z2345,(R Z3263 u123 123)⟩,⟨(R u76 Z499 76),(R u32 Z1557 32),(R u44 Z2446 44),Z3616⟩,⟨Z781,(R u100 Z1860 100),Z2675,Z3861⟩,⟨(R Z986 u91 91),Z2052,(R u121 Z2933 121),Z3976⟩⟩,⟨⟨⟨Z262,Z4118,Z262,Z262⟩,(R u57 (R u27 Z1251 27) 57),Z2370,Z3328⟩,⟨(R u76 (R u75 Z593 75) 76),(R u32 (R u30 Z1609 30) 32),(R Z2487 u108 108),Z3690⟩,⟨(R u76 Z816 76),(R u101 Z1898 101),(R u101 (R u85 Z2736 85) 101),Z3884⟩,⟨Z1039,(R u44 Z2121 44),(R u121 Z2980 121),Z3999⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4025,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1103 85),(R u44 Z2229 44),(R u121 Z3137 121)⟩,⟨⟨Z401,Z4141,Z401,Z401⟩,(R u76 Z1434 76),Z2399,Z3491⟩,⟨(R Z666 u69 69),(R u100 Z1753 100),Z2594,Z3763⟩,⟨Z920,(R u37 Z1960 37),(R u56 Z2813 56),Z3941⟩⟩,⟨⟨⟨Z88,Z4045,Z88,Z88⟩,(R u85 Z1156 85),(R u101 Z2322 101),(R Z3210 u94 94)⟩,⟨⟨Z478,Z4165,Z478,Z478⟩,(R u32 (R u30 Z1511 30) 32),Z2424,Z3568⟩,⟨(R Z723 u94 94),(R u100 Z1800 100),(R Z2646 u123 123),Z3826⟩,⟨(R u27 Z941 27),Z2009,(R (R u56 Z2881 56) u64 64),Z3961⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4093,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u56 (R u32 Z1200 32) 56),Z2351,Z3302⟩,⟨Z503,(R u32 Z1562 32),Z2465,Z3620⟩,⟨(R u32 Z791 32),(R u100 Z1867 100),Z2682,Z3866⟩,⟨Z992,(R u57 Z2067 57),(R u121 Z2941 121),Z3981⟩⟩,⟨⟨⟨Z290,Z4123,Z290,Z290⟩,(R Z1282 u91 91),Z2374,Z3339⟩,⟨(R u76 (R u75 Z599 75) 76),(R u37 (R u1 Z1666 1) 37),Z2537,Z3716⟩,⟨Z830,(R u37 Z1907 37),Z2753,Z3897⟩,⟨(R u85 Z1060 85),(R Z2142 u58 58),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64),Z4003⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4011,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1066 85),(R Z2166 u108 108),(R (R Z3101 u108 108) u123 123)⟩,⟨⟨(R Z323 u5 5),Z4128,(R Z323 u5 5),(R Z323 u5 5)⟩,(R Z1335 u94 94),Z2382,Z3384⟩,⟨Z621,(R u101 (R u65 Z1698 65) 101),(R Z2567 u58 58),Z3730⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1932 101),(R u56 Z2768 56),Z3904⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4031,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1112 85),(R u37 Z2278 37),Z3158⟩,⟨⟨(R u1 Z424 1),Z4148,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u30 (R u21 Z1449 21) 30),Z2409,Z3512⟩,⟨(R u30 Z681 30),Z1758,(R Z2615 u59 59),Z3780⟩,⟨Z925,(R u37 Z1972 37),Z2849,Z3948⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4082,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1168 85),Z2333,(R (R Z3236 u59 59) u64 64)⟩,⟨(R u76 Z489 76),(R u32 (R u30 Z1516 30) 32),Z2431,Z3577⟩,⟨Z753,(R u100 Z1845 100),(R u56 Z2652 56),Z3832⟩,⟨(R u27 Z954 27),(R u56 Z2031 56),(R u57 Z2924 57),Z3968⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4100,(R u76 Z181 76),(R u76 Z181 76)⟩,(R (R Z1230 u96 96) u120 120),Z2361,Z3317⟩,⟨(R u76 (R u75 Z543 75) 76),(R u27 Z1572 27),Z2476,Z3649⟩,⟨(R u76 Z804 76),(R u37 Z1879 37),(R u100 Z2693 100),Z3876⟩,⟨(R Z1015 u28 28),(R u121 Z2096 121),(R u121 Z2973 121),Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4015,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 (R Z1075 u69 69) 85),Z2170,Z3105⟩,⟨⟨(R Z352 u69 69),Z4133,(R Z352 u69 69),(R Z352 u69 69)⟩,(R Z1339 u94 94),Z2389,Z3408⟩,⟨Z647,Z1729,Z2586,Z3747⟩,⟨Z883,(R u101 Z1937 101),Z2797,Z3909⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4037,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1133 21),(R u101 Z2304 101),Z3186⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z4153,(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,(R u85 Z1490 85),Z2414,Z3521⟩,⟨Z701,Z1785,(R Z2620 u59 59),Z3787⟩,⟨Z929,(R u101 Z1988 101),(R Z2853 u120 120),Z3953⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z4086,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,Z1182,Z2341,(R Z3259 u123 123)⟩,⟨(R u76 Z496 76),(R u30 Z1525 30),Z2435,Z3613⟩,⟨Z774,(R u100 Z1851 100),(R u56 Z2660 56),Z3858⟩,⟨Z969,Z2046,(R (R (R u57 Z2929 57) u58 58) u59 59),Z3973⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z4115,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,Z1235,Z2367,Z3322⟩,⟨(R u75 Z556 75),(R (R Z1602 u91 91) u96 96),(R Z2483 u108 108),Z3668⟩,⟨(R u76 Z810 76),(R u101 Z1891 101),(R u37 (R u21 Z2716 21) 37),Z3881⟩,⟨Z1033,(R u121 Z2109 121),(R u121 Z2977 121),Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4021,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u30 (R u21 Z1081 21) 30),(R (R Z2217 u108 108) u123 123),(R u57 Z3117 57)⟩,⟨⟨Z379,Z4138,Z379,Z379⟩,(R (R (R u27 (R Z1364 u11 11) 27) u28 28) u59 59),Z2394,Z3467⟩,⟨Z654,(R u100 Z1750 100),Z2591,Z3759⟩,⟨Z903,Z1957,Z2806,Z3916⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4042,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1143 21),(R u101 Z2313 101),(R Z3207 u94 94)⟩,⟨⟨Z459,Z4159,Z459,Z459⟩,(R u32 (R u30 Z1503 30) 32),Z2418,Z3540⟩,⟨(R Z720 u94 94),(R u100 Z1797 100),(R Z2642 u123 123),Z3817⟩,⟨Z933,(R u101 Z1998 101),(R u56 Z2863 56),Z3958⟩⟩,⟨⟨⟨Z153,Z4090,Z153,Z153⟩,(R u32 Z1193 32),Z2346,Z3291⟩,⟨(R u76 Z500 76),(R u32 (R u27 Z1558 27) 32),(R u44 Z2453 44),Z3617⟩,⟨(R u32 Z785 32),(R u100 Z1863 100),(R u100 Z2676 100),Z3862⟩,⟨(R Z988 u91 91),(R u100 Z2055 100),(R u121 Z2934 121),Z3978⟩⟩,⟨⟨⟨Z284,Z4119,Z284,Z284⟩,(R u121 Z1268 121),Z2371,Z3331⟩,⟨(R u76 (R u75 Z594 75) 76),(R u32 (R u30 Z1620 30) 32),Z2488,Z3707⟩,⟨Z818,(R u101 (R Z1904 u69 69) 101),(R u101 (R u85 Z2742 85) 101),Z3885⟩,⟨Z1040,(R u44 Z2128 44),(R u121 Z2981 121),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4026,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1105 85),(R u44 Z2235 44),(R u121 Z3138 121)⟩,⟨⟨Z402,Z4143,Z402,Z402⟩,Z1435,Z2400,Z3500⟩,⟨(R Z669 u69 69),(R u100 Z1754 100),Z2598,Z3764⟩,⟨Z921,(R u37 Z1961 37),(R u56 Z2814 56),Z3942⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4047,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1158 85),Z2325,Z3211⟩,⟨⟨Z479,Z4166,Z479,Z479⟩,(R u32 (R u30 Z1512 30) 32),Z2425,Z3570⟩,⟨Z724,(R u100 Z1801 100),Z2647,Z3827⟩,⟨Z943,Z2011,(R (R u56 Z2883 56) u64 64),Z3962⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z4094,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,(R u56 Z1201 56),Z2353,(R (R Z3312 u96 96) u120 120)⟩,⟨Z504,(R u32 Z1563 32),Z2469,Z3632⟩,⟨Z792,(R (R u100 Z1868 100) u108 108),(R u100 Z2683 100),Z3868⟩,⟨Z999,(R u57 Z2074 57),(R u121 Z2942 121),Z3982⟩⟩,⟨⟨⟨Z291,Z4124,Z291,Z291⟩,Z1288,Z2375,Z3341⟩,⟨(R u76 Z603 76),(R u37 (R u1 Z1672 1) 37),Z2541,Z3718⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1908 37),(R u56 Z2764 56),Z3898⟩,⟨(R u85 Z1061 85),Z2150,Z3091,Z4004⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4012,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1068 85),(R Z2167 u108 108),(R (R Z3102 u108 108) u123 123)⟩,⟨⟨Z331,Z4130,Z331,Z331⟩,(R Z1336 u94 94),Z2383,Z3385⟩,⟨Z622,(R u101 (R u65 Z1703 65) 101),Z2579,Z3732⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1933 101),Z2770,Z3905⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4032,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1129,(R u37 Z2281 37),(R u30 Z3167 30)⟩,⟨⟨(R Z429 u11 11),Z4149,(R Z429 u11 11),(R Z429 u11 11)⟩,(R u30 (R u21 Z1452 21) 30),Z2411,Z3515⟩,⟨(R u30 Z683 30),Z1763,(R Z2616 u59 59),Z3783⟩,⟨Z926,(R u101 Z1985 101),Z2850,Z3950⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4083,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1170 85),Z2335,Z3240⟩,⟨Z491,(R u30 Z1517 30),Z2432,Z3578⟩,⟨(R u75 Z756 75),(R u100 Z1847 100),(R u56 Z2654 56),Z3833⟩,⟨(R u27 Z956 27),(R Z2033 u36 36),(R u57 Z2925 57),Z3970⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z4101,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,(R (R Z1232 u96 96) u120 120),Z2362,Z3318⟩,⟨(R u76 (R u75 Z545 75) 76),Z1595,Z2477,Z3651⟩,⟨Z805,(R u37 (R Z1888 u5 5) 37),(R Z2695 u120 120),Z3877⟩,⟨Z1023,(R u121 Z2100 121),(R u121 Z2974 121),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4016,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1076,(R u44 Z2175 44),(R u57 Z3106 57)⟩,⟨⟨Z353,Z4134,Z353,Z353⟩,(R Z1340 u94 94),Z2390,Z3412⟩,⟨Z648,Z1732,Z2588,Z3756⟩,⟨Z896,(R u101 Z1938 101),Z2798,Z3911⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4039,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1140 21),(R u101 Z2307 101),Z3198⟩,⟨⟨(R u75 (R u65 Z446 65) 75),Z4156,(R u75 (R u65 Z446 65) 75),(R u75 (R u65 Z446 65) 75)⟩,(R u85 Z1493 85),Z2415,Z3522⟩,⟨Z704,(R Z1787 u36 36),Z2630,Z3789⟩,⟨Z930,(R u101 Z1995 101),(R Z2854 u120 120),Z3954⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4087,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u32 Z1187 32),Z2342,(R Z3260 u123 123)⟩,⟨(R u76 Z497 76),Z1553,(R u44 Z2436 44),Z3614⟩,⟨Z777,(R u100 Z1856 100),Z2662,Z3859⟩,⟨Z972,(R u100 Z2048 100),(R u121 Z2931 121),Z3974⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4116,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u57 (R u27 Z1239 27) 57),Z2368,Z3325⟩,⟨(R (R u75 Z564 75) u91 91),(R (R Z1604 u91 91) u96 96),(R Z2484 u108 108),Z3670⟩,⟨Z812,(R u101 Z1894 101),(R u37 (R u21 Z2719 21) 37),Z3882⟩,⟨Z1037,Z2112,(R u121 Z2978 121),Z3997⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4023,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1083 21),(R u44 Z2224 44),(R u57 Z3118 57)⟩,⟨⟨Z399,Z4139,Z399,Z399⟩,(R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59),Z2395,Z3473⟩,⟨Z663,(R u100 Z1751 100),Z2592,Z3761⟩,⟨Z904,Z1958,(R u56 Z2811 56),Z3917⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4043,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1144 21),(R u101 Z2317 101),(R Z3208 u94 94)⟩,⟨⟨Z466,Z4160,Z466,Z466⟩,(R u32 (R u30 Z1504 30) 32),Z2420,Z3563⟩,⟨(R Z721 u94 94),(R u100 Z1798 100),(R Z2644 u123 123),Z3823⟩,⟨Z934,(R u101 Z1999 101),(R u56 Z2875 56),Z3959⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4091,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,(R u56 (R u32 Z1197 32) 56),Z2348,Z3293⟩,⟨(R u76 Z501 76),(R u32 (R u27 Z1559 27) 32),(R Z2459 u64 64),Z3618⟩,⟨Z786,(R (R u100 Z1865 100) u108 108),Z2677,Z3863⟩,⟨Z989,(R Z2061 u120 120),(R u121 Z2939 121),Z3979⟩⟩,⟨⟨⟨Z287,Z4121,Z287,Z287⟩,(R u121 Z1271 121),Z2372,Z3333⟩,⟨(R u76 (R u75 Z596 75) 76),(R (R u32 (R Z1631 u28 28) 32) u64 64),(R u57 Z2490 57),Z3708⟩,⟨(R u76 Z821 76),Z1905,(R u101 (R u85 Z2745 85) 101),Z3886⟩,⟨Z1041,(R u44 Z2130 44),(R u121 Z2982 121),Z4001⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4027,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1106 85),(R u44 (R (R Z2248 u12 12) u36 36) 44),(R u121 Z3143 121)⟩,⟨⟨Z403,Z4145,Z403,Z403⟩,(R u76 Z1436 76),Z2401,Z3508⟩,⟨(R Z670 u69 69),Z1755,Z2601,Z3775⟩,⟨Z922,(R u37 Z1969 37),(R u56 Z2815 56),Z3943⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4048,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1159 85),Z2329,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R Z485 u12 12),Z4167,(R Z485 u12 12),(R Z485 u12 12)⟩,(R u32 (R u30 Z1513 30) 32),Z2426,Z3572⟩,⟨(R Z747 u11 11),Z1808,(R u56 Z2648 56),Z3828⟩,⟨(R u27 Z944 27),(R u56 Z2019 56),(R (R u56 Z2884 56) u64 64),Z3963⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4097,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u56 (R u32 Z1202 32) 56),Z2356,(R (R Z3314 u96 96) u120 120)⟩,⟨Z505,(R u27 Z1566 27),Z2470,Z3639⟩,⟨(R u32 Z793 32),(R (R u100 Z1869 100) u108 108),(R u100 Z2687 100),Z3873⟩,⟨(R Z1010 u28 28),(R u57 Z2076 57),(R u121 Z2943 121),Z3983⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4125,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u30 Z1305 30),Z2376,Z3351⟩,⟨(R (R u76 Z617 76) u108 108),(R u37 (R u1 Z1677 1) 37),(R Z2562 u58 58),Z3719⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1910 37),(R u56 Z2765 56),Z3899⟩,⟨(R u85 Z1062 85),Z2161,Z3093,Z4006⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
