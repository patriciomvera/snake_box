import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2611933 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12886237248) (lf 57349) (lf 57349)) (lf 24741763391493) (lf 118211393151111) (lf 16175177901)) (node (node (lf 84122371432581) (lf 117660629778496) (lf 84122371432581) (lf 84122371432581)) (lf 3288703013) (lf 8781650092566125265038) (lf 141304224653533)) (node (lf 7822230220957683957892) (lf 8855234388183685070992) (lf 51683221266458) (lf 3211559)) (node (lf 33537050976269) (lf 69823350956091) (lf 53332488618016) (lf 131951059927056))) (node (node (node (lf 872488965) (lf 16107044899) (lf 872488965) (lf 872488965)) (lf 56628540153895) (lf 745549) (lf 110621361574202983892762670)) (node (node (lf 113811198713999) (lf 876611) (lf 113811198713999) (lf 113811198713999)) (lf 3288719399) (lf 123709085556881) (lf 140204578824383)) (node (lf 84022336846697872777953286) (lf 103366241058964) (lf 123709890978005) (lf 3195205)) (node (lf 52231030448159) (lf 140200686117047) (lf 15637979301) (lf 126454038577176))) (node (node (node (lf 1543577607) (lf 15771959336) (lf 1543577607) (lf 1543577607)) (lf 127005875298439) (lf 5436448837) (lf 508967238281003088)) (node (node (lf 10134659219) (lf 2064596) (lf 10134659219) (lf 10134659219)) (lf 16040452239) (lf 121510599237781) (lf 141303419248833)) (node (lf 18143619751945) (lf 12819341499) (lf 8265136760400524181660) (lf 3277149)) (node (lf 18143888220177) (lf 106115557105825) (lf 1071984270166999238) (lf 117658213859356))) (node (node (node (lf 7305658333200028598407) (lf 17047126142) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1044928033423917192) (lf 6376005711) (lf 2056403)) (node (node (lf 117108257235091) (lf 15772467302) (lf 117108257235091) (lf 117108257235091)) (lf 132503030849705) (lf 122609976631447) (lf 3277077)) (node (lf 972865490711134344) (lf 139100906021021) (lf 105785658223678075989245982) (lf 83572547584016)) (node (lf 123705863938193) (lf 1459208065340948484) (lf 16175145191) (lf 1736734)))) (node (node (node (node (lf 9518817198302440767492) (lf 1597603) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11611218085) (lf 1035941177349128326) (lf 16980484269)) (node (node (lf 756683911430455428) (lf 15772155968) (lf 756683911430455428) (lf 756683911430455428)) (lf 7315234853) (lf 62128917192783) (lf 1153060609606910172)) (node (lf 47830433718291) (lf 12148170899) (lf 14967070931) (lf 3162411)) (node (lf 3394471141484863324172) (lf 35738356146207) (lf 141302345441489) (lf 10200793112))) (node (node (node (lf 4630683653) (lf 17046683683) (lf 4630683653) (lf 4630683653)) (lf 88858040197222780681601030) (lf 12175328519692063703106) (lf 140203907735759)) (node (node (lf 44533509398543) (lf 16107044931) (lf 44533509398543) (lf 44533509398543)) (lf 4228243495) (lf 1080978823360118928) (lf 1153061709118423230)) (node (lf 100615582834823) (lf 4161200150) (lf 121510733455517) (lf 3227975)) (node (lf 3468267126628559306766) (lf 864796144299327662) (lf 127558517031076) (lf 16912678936))) (node (node (node (lf 4764917767) (lf 12215287862) (lf 4764917767) (lf 4764917767)) (lf 8486322024707295297670) (lf 7315628109) (lf 132507192107241)) (node (node (lf 10403111059) (lf 14362173526) (lf 10403111059) (lf 10403111059)) (lf 62126769446959) (lf 972894631594852500) (lf 1157563658807279808)) (node (lf 17593863946248) (lf 12550824091) (lf 69825498701915) (lf 3195245)) (node (lf 53328528777233) (lf 1153027620231151776) (lf 1071983720075411622) (lf 15771861020))) (node (node (node (lf 2751537159) (lf 14228570166) (lf 2751537159) (lf 2751537159)) (lf 483373) (lf 5302181903) (lf 1728691)) (node (node (lf 86321931657349) (lf 16107044971) (lf 86321931657349) (lf 86321931657349)) (lf 106114751766697) (lf 999917878962077846) (lf 3277079)) (node (lf 120407060603027) (lf 106115557073053) (lf 140202833862871) (lf 10939924496)) (node (lf 123708011454617) (lf 14295801989) (lf 131957033582760) (lf 876574)))) (node (node (node (node (lf 1597573) (lf 14362632278) (lf 1597573) (lf 1597573)) (lf 99517413499013) (lf 5436399625) (lf 1957999)) (node (node (lf 112710479126669) (lf 1736771) (lf 112710479126669) (lf 112710479126669)) (lf 12685025453) (lf 7584096337) (lf 1153060608667254972)) (node (lf 30238247673863) (lf 6863008549520194945170) (lf 16846119067) (lf 3309867)) (node (lf 103914386186389) (lf 69823216705567) (lf 9445746397716005126304) (lf 12080840728))) (node (node (node (lf 11074084997) (lf 105564391079976) (lf 11074084997) (lf 11074084997)) (lf 96218610196615) (lf 1925325) (lf 140203773452463)) (node (node (lf 7674638247921714299016) (lf 17046683715) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12819243183) (lf 14698586323) (lf 141304359002337)) (node (lf 118209782145159) (lf 104465887019174) (lf 123709890928797) (lf 3195211)) (node (lf 35736342749213) (lf 35738221944865) (lf 61029808136231) (lf 10940022812))) (node (node (node (lf 11208302727) (lf 1736884) (lf 11208302727) (lf 11208302727)) (lf 468400752277372936) (lf 14027432077) (lf 141303419314353)) (node (node (lf 14161240211) (lf 139652339056726) (lf 14161240211) (lf 14161240211)) (lf 35737416572945) (lf 52232641372183) (lf 3227907)) (node (lf 88520954929289) (lf 35738222026781) (lf 53332690001951) (lf 3211631)) (node (lf 53330676293657) (lf 1597507) (lf 62129454243881) (lf 286750))) (node (node (node (lf 2751537157) (lf 12214689846) (lf 2751537157) (lf 2751537157)) (lf 1925293) (lf 14966989007) (lf 16980598971)) (node (node (lf 117108257235077) (lf 17046683755) (lf 117108257235077) (lf 117108257235077)) (lf 132504104607917) (lf 123709622509721) (lf 3326235)) (node (lf 119857237680274) (lf 139100905971885) (lf 1008928926708973774) (lf 105562780467216)) (node (lf 1335331) (lf 6912860231) (lf 1941739) (lf 17046683678)))) (node (node (node (node (lf 1335443) (lf 15436374118) (lf 1335443) (lf 1335443)) (lf 1368103) (lf 57179973926920) (lf 69826572574767)) (node (node (lf 1171471) (lf 15033172035) (lf 1171471) (lf 1171471)) (lf 15906218149) (lf 132506252353743) (lf 8523726910)) (node (lf 47832446984211) (lf 103366241173668) (lf 53332555702301) (lf 3277119)) (node (lf 8117414157133615939732) (lf 96114251522628260181950494) (lf 15906660549) (lf 13087473688))) (node (node (node (lf 13221666949) (lf 117659019165736) (lf 13221666949) (lf 13221666949)) (lf 127004935774343) (lf 1794243) (lf 9372026984762365821102)) (node (node (lf 1204243) (lf 15436775526) (lf 1204243) (lf 1204243)) (lf 11745419407) (lf 14698569875) (lf 141304358772929)) (node (lf 1253401) (lf 855784546461073558) (lf 139103053717709) (lf 3342667)) (node (lf 53328528793625) (lf 35738154827808) (lf 495453140528185382) (lf 105563585773596))) (node (node (node (lf 13355835527) (lf 1474667) (lf 13355835527) (lf 13355835527)) (lf 128104984289417) (lf 15906611405) (lf 9445818464107209818288)) (node (node (lf 15944596496389) (lf 131956428636256) (lf 15944596496389) (lf 15944596496389)) (lf 91880723694654925561987088) (lf 51682885550102) (lf 3318163)) (node (lf 720660063086346376) (lf 106115557187741) (lf 69825364451415) (lf 3342703)) (node (lf 88521223381137) (lf 1630403) (lf 925801) (lf 12214255646))) (node (node (node (lf 2751668233) (lf 139650191573046) (lf 2751668233) (lf 2751668233)) (lf 1532067) (lf 13893165199) (lf 9372081034554964132026)) (node (node (lf 117110136348821) (lf 17047715966) (lf 117110136348821) (lf 117110136348821)) (lf 132503030800529) (lf 123159866687640) (lf 3178789)) (node (lf 1286173) (lf 9298023808194401632412) (lf 53332689952801) (lf 117657408552976)) (node (lf 1368227) (lf 56630687948871) (lf 1941613) (lf 1474723))))) (node (node (node (node (node (lf 155653) (lf 548899) (lf 155653) (lf 155653)) (lf 10773096719422698307588) (lf 127007486173319) (lf 139104396091597)) (node (node (lf 92918464454789) (lf 123158187999296) (lf 92918464454789) (lf 92918464454789)) (lf 4094042157) (lf 1712209) (lf 141304224653501)) (node (lf 1237015) (lf 8855301943827497320592) (lf 14967087323) (lf 3227943)) (node (lf 51131384569877) (lf 35738356211759) (lf 141302345490649) (lf 16912613392))) (node (node (node (lf 1409359877) (lf 16107462768) (lf 1409359877) (lf 1409359877)) (lf 56627600613383) (lf 647235) (lf 140203907735783)) (node (node (lf 113261375783055) (lf 1925187) (lf 113261375783055) (lf 113261375783055)) (lf 4228259887) (lf 132505178579089) (lf 140203773386943)) (node (lf 84023517546408279781031942) (lf 1499191) (lf 139103322218715) (lf 3227973)) (node (lf 52231030431767) (lf 140200686117039) (lf 15906414757) (lf 10201423896))) (node (node (node (lf 2617319431) (lf 131952670539816) (lf 2617319431) (lf 2617319431)) (lf 6715398561535624495238) (lf 6241787981) (lf 508967238281003056)) (node (node (lf 10403094675) (lf 17047388286) (lf 10403094675) (lf 10403094675)) (lf 1450033) (lf 121510330671253) (lf 1157564759124345056)) (node (lf 144128933447761928) (lf 12685107355) (lf 9298167940976811278492) (lf 3211615)) (node (lf 35736342732825) (lf 141300197728433) (lf 1071984270166999206) (lf 123155772080156))) (node (node (node (lf 1122313) (lf 105565330604086) (lf 1122313) (lf 1122313)) (lf 1044931881915957384) (lf 7449747535) (lf 2056371)) (node (node (lf 99516339626131) (lf 131956831289446) (lf 99516339626131) (lf 99516339626131)) (lf 106114751783057) (lf 999917878962176198) (lf 3326229)) (node (lf 972865490711117960) (lf 106115557138605) (lf 123710025195735) (lf 85771570872336)) (node (lf 123708011454621) (lf 14295867589) (lf 15638257833) (lf 14362001438)))) (node (node (node (node (lf 1106053) (lf 1736739) (lf 1106053) (lf 1106053)) (lf 99517145063557) (lf 1035945575395639430) (lf 15906480301)) (node (node (lf 756688309476966532) (lf 131954281152576) (lf 756688309476966532) (lf 756688309476966532)) (lf 7315365933) (lf 6510223437) (lf 1153060609606910140)) (node (lf 17044108140551) (lf 12550856883) (lf 16846151899) (lf 3195179)) (node (lf 88521223397525) (lf 69823350956079) (lf 9445746397716005191888) (lf 10200834072))) (node (node (node (lf 4630814725) (lf 17046986878) (lf 4630814725) (lf 4630814725)) (lf 88859811084653856798556166) (lf 1695949) (lf 140203907735727)) (node (node (lf 2951695242168969035784) (lf 16107724912) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 7449468967) (lf 1080987069898670224) (lf 1153061708313116862)) (node (lf 118207768879239) (lf 3691298838) (lf 139103053766813) (lf 3293511)) (node (lf 1318945) (lf 1144019871287689390) (lf 129757540286628) (lf 139648178307096))) (node (node (node (lf 4765048839) (lf 12886376512) (lf 4765048839) (lf 4765048839)) (lf 1384489) (lf 14027432133) (lf 141303419363565)) (node (node (lf 12013723795) (lf 15772336214) (lf 12013723795) (lf 12013723795)) (lf 35737416605737) (lf 990909030104334484) (lf 3162371)) (node (lf 17593863929864) (lf 16845856923) (lf 53332690034719) (lf 3309933)) (node (lf 53330676293661) (lf 9445602264933595480224) (lf 1908841) (lf 131951865233436))) (node (node (node (lf 13745036271621) (lf 117659958689846) (lf 13745036271621) (lf 13745036271621)) (lf 10994736881380318609442) (lf 7449862223) (lf 137454121795762)) (node (node (lf 99516339658901) (lf 16108052592) (lf 99516339658901) (lf 99516339658901)) (lf 97318390276241) (lf 999917328870719638) (lf 3293463)) (node (lf 120409073885339) (lf 139101174472877) (lf 140202833862863) (lf 92368640737296)) (node (lf 123708011454609) (lf 954875284410613892) (lf 1925227) (lf 1925150)))) (node (node (node (node (lf 1204359) (lf 15033172003) (lf 1204359) (lf 1204359)) (lf 12148121765) (lf 7047094281) (lf 69826572574823)) (node (node (lf 112710479093893) (lf 1736899) (lf 112710479093893) (lf 112710479093893)) (lf 15906250925) (lf 6510223377) (lf 2089087)) (node (lf 47830433718279) (lf 103915996995749) (lf 9224371956933029675162) (lf 3326251)) (node (lf 121508719763613) (lf 69823216672815) (lf 9445746397715736690848) (lf 100065759117336))) (node (node (node (lf 13221568645) (lf 11274838056) (lf 13221568645) (lf 13221568645)) (lf 127005338443943) (lf 1695939) (lf 131407143362735)) (node (node (lf 7674638256168252850316) (lf 17047249022) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11879702671) (lf 14295916691) (lf 141304359002305)) (node (lf 819738705199775878) (lf 104465887019158) (lf 139103322218701) (lf 3244363)) (node (lf 53328528793629) (lf 35738289143856) (lf 60480119693382) (lf 92369446043676))) (node (node (node (lf 13355786375) (lf 14362771542) (lf 13355786375) (lf 13355786375)) (lf 468400752277356552) (lf 14832738501) (lf 9445818464107210014928)) (node (node (lf 7748434236364146507923) (lf 126458870415456) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 62126769446953) (lf 6308945990) (lf 3252619)) (node (lf 119307280507017) (lf 35738221912093) (lf 69825498701903) (lf 3244399)) (node (lf 53330676293649) (lf 565315) (lf 860263) (lf 1335326))) (node (node (node (lf 22541666230281) (lf 15772074038) (lf 22541666230281) (lf 22541666230281)) (lf 1433763) (lf 16040730831) (lf 17114816731)) (node (node (lf 117110136316053) (lf 17047576702) (lf 117110136316053) (lf 117110136316053)) (lf 132503030833297) (lf 123709622493337) (lf 3178785)) (node (lf 119859250954395) (lf 139100905971869) (lf 1144037465621479630) (lf 9664225296)) (node (lf 303139) (lf 6912925767) (lf 1958123) (lf 11274616867)))) (node (node (node (node (lf 1597587) (lf 1925155) (lf 1597587) (lf 1597587)) (lf 30239724216359) (lf 57179973910536) (lf 69826438291503)) (node (node (lf 9961593105863934074886) (lf 15033983072) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 15906349229) (lf 123709085573265) (lf 8523595838)) (node (lf 47830836371463) (lf 103366241173652) (lf 1567305453124927564) (lf 3326271)) (node (lf 8117414157133615939724) (lf 106115691405495) (lf 15235326117) (lf 14228324376))) (node (node (node (lf 13221798021) (lf 123156577386536) (lf 13221798021) (lf 13221798021)) (lf 100617059360903) (lf 1925339) (lf 9372022478413690945710)) (node (node (lf 1543675923) (lf 1736811) (lf 1543675923) (lf 1543675923)) (lf 16040452263) (lf 8043744303020015894674) (lf 141304224686305)) (node (lf 18143619768341) (lf 1531963) (lf 121510330736797) (lf 3178845)) (node (lf 35736342749201) (lf 106115691421873) (lf 131407277777063) (lf 10469531676))) (node (node (node (lf 11208417415) (lf 1925300) (lf 11208417415) (lf 11208417415)) (lf 792726454291169416) (lf 15906480269) (lf 9445818464106941382832)) (node (node (lf 1243008891726479364) (lf 16913268832) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 91882494582086001678942224) (lf 122610110881991) (lf 3326211)) (node (lf 7969714099905612644488) (lf 139101174472891) (lf 52232909938719) (lf 3252619)) (node (lf 106113677893785) (lf 1728707) (lf 7584161833) (lf 12885426206))) (node (node (node (lf 84122371432583) (lf 12885450816) (lf 84122371432583) (lf 84122371432583)) (lf 1925307) (lf 16040845519) (lf 141304224768189)) (node (lf 117110136283269) (lf 132504104607889) (lf 123159866671256) (lf 3309861)) (node (lf 33537319477275) (lf 1564735) (lf 53332622934096) (lf 123154966773776)) (node (lf 1466531) (lf 56630687883271) (lf 1639370194860736556) (lf 12214255651))))) (node (node (node (node (node (lf 155655) (lf 1597475) (lf 155655) (lf 155655)) (lf 1315075282931302404) (lf 127008023044231) (lf 139104396091565)) (node (node (lf 92919001325701) (lf 126456722931776) (lf 92919001325701) (lf 92919001325701)) (lf 7315267629) (lf 6510223439) (lf 141304224522429)) (node (lf 17044108140563) (lf 12282405043) (lf 16846135515) (lf 3309863)) (node (lf 2213753419977885646860) (lf 35738356211743) (lf 141302345474265) (lf 139647641436176))) (node (node (node (lf 4630585349) (lf 2064419) (lf 4630585349) (lf 4630585349)) (lf 56628540203047) (lf 745551) (lf 132507192058063)) (node (node (lf 113261375774854) (lf 1597547) (lf 113261375774854) (lf 113261375774854)) (lf 3288719375) (lf 132506252353681) (lf 1153061709118554334)) (node (lf 100615582834835) (lf 34638307581975) (lf 123709890977949) (lf 3293509)) (node (lf 3468132018089646800910) (lf 140200551866551) (lf 129757943185604) (lf 15771828248))) (node (node (node (lf 4764803079) (lf 16912810024) (lf 4764803079) (lf 4764803079)) (lf 8486322024707362447522) (lf 7315529805) (lf 508967238012370992)) (node (node (lf 12013707411) (lf 123159664394326) (lf 12013707411) (lf 12013707411)) (lf 35737416622121) (lf 990910679573217476) (lf 1157564759124213952)) (node (lf 17593863946260) (lf 16845873339) (lf 1826911) (lf 3244383)) (node (lf 53328528777241) (lf 869299194305052832) (lf 1044962122311188646) (lf 126454307012636))) (node (node (node (lf 22541666164743) (lf 12214362166) (lf 22541666164743) (lf 22541666164743)) (lf 1044931881915941000) (lf 6375989319) (lf 1859795)) (node (node (lf 117108525670547) (lf 16913317990) (lf 117108525670547) (lf 117108525670547)) (lf 132504104607919) (lf 999917878962176150) (lf 3162391)) (node (lf 1269787) (lf 106115557138589) (lf 140202833862875) (lf 9663922192)) (node (lf 106113677861009) (lf 117111747289221) (lf 132506789404841) (lf 15033171998)))) (node (node (node (node (lf 1204357) (lf 1736867) (lf 1204357) (lf 1204357)) (lf 12148088997) (lf 5436399685) (lf 139104127393965)) (node (node (lf 86321394720901) (lf 16913006656) (lf 86321394720901) (lf 86321394720901)) (lf 7315234829) (lf 7583965261) (lf 1153060609606779068)) (node (lf 30238650343447) (lf 12282388627) (lf 14967070875) (lf 3244331)) (node (lf 88521223397517) (lf 69823350956063) (lf 8302034753247350751392) (lf 10939990040))) (node (node (node (lf 9463472261) (lf 12080971816) (lf 9463472261) (lf 9463472261)) (lf 88859811120685952352403462) (lf 1679555) (lf 132507191861423)) (node (node (lf 6493974569610265067656) (lf 2064451) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 7449600047) (lf 1080987069898653840) (lf 1148555359906676926)) (node (lf 118209782161559) (lf 34088551759894) (lf 123709890928845) (lf 3342663)) (node (lf 18144022470681) (lf 1581121) (lf 129757942939812) (lf 10469228572))) (node (node (node (lf 9597689991) (lf 1474627) (lf 9597689991) (lf 9597689991)) (lf 468400752277372964) (lf 14832771277) (lf 132507192107185)) (node (node (lf 14161207443) (lf 131955757547606) (lf 14161207443) (lf 14161207443)) (lf 62125695672361) (lf 990910679573102740) (lf 3187075)) (node (lf 88520954929301) (lf 9224227824150620029082) (lf 53332690001999) (lf 3342701)) (node (lf 35736342700049) (lf 1153027620231053472) (lf 7584161895) (lf 16912711708))) (node (node (node (lf 22541666164741) (lf 123157516910646) (lf 22541666164741) (lf 22541666164741)) (lf 1433773) (lf 4058707078566841466894) (lf 17114833147)) (node (node (lf 117108525703317) (lf 2064491) (lf 117108525703317) (lf 117108525703317)) (lf 132503030833321) (lf 123709622509781) (lf 3326231)) (node (lf 120409073868947) (lf 139101174472861) (lf 140202699612375) (lf 12080775184)) (node (lf 1008894837687255184) (lf 1630279) (lf 893035) (lf 16107044894)))) (node (node (node (node (lf 1335431) (lf 15033720928) (lf 1335431) (lf 1335431)) (lf 12148056197) (lf 57179973926980) (lf 62129856897103)) (node (node (lf 918828891648401540) (lf 14362001475) (lf 918828891648401540) (lf 918828891648401540)) (lf 12684992677) (lf 7583965201) (lf 69826438225983)) (node (lf 47832447000599) (lf 103915996995733) (lf 1810525) (lf 3178801)) (node (lf 6936696433977169445004) (lf 69823216672799) (lf 9445746396616225063072) (lf 105563317338136))) (node (node (node (lf 13221601413) (lf 13087604776) (lf 13221601413) (lf 13221601413)) (lf 100616656707719) (lf 1794255) (lf 140203773255855)) (node (node (lf 7674638256168252850312) (lf 14363033686) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 16040468655) (lf 14698602707) (lf 141304358904033)) (node (lf 963853893275631750) (lf 100617260679318) (lf 123709890863261) (lf 3260747)) (node (lf 18144022437905) (lf 35738289143840) (lf 60480119693350) (lf 12080873500))) (node (node (node (lf 10134610055) (lf 15033860192) (lf 10134610055) (lf 10134610055)) (lf 97318121824421) (lf 15906480325) (lf 9445818464107210014896)) (node (node (lf 1220629) (lf 15033262176) (lf 1220629) (lf 1220629)) (lf 62125695639569) (lf 6308945942) (lf 3260675)) (node (lf 119307817394325) (lf 1423171021246398492) (lf 53332689936415) (lf 3285391)) (node (lf 87045020344130017658339344) (lf 581699) (lf 7047274537) (lf 11274616862))) (node (node (node (lf 1677860873) (lf 131953610063926) (lf 1677860873) (lf 1677860873)) (lf 1532079) (lf 14966972615) (lf 17114816699)) (node (node (lf 99516339626117) (lf 16913399920) (lf 99516339626117) (lf 99516339626117)) (lf 106114751733905) (lf 123159866687700) (lf 3211553)) (node (lf 981886983818403986) (lf 139100905906333) (lf 1144036915530088654) (lf 13087408144)) (node (lf 319523) (lf 5839052807) (lf 1925347) (lf 11275624488)))) (node (node (node (node (lf 873787397950718084) (lf 1335403) (lf 873787397950718084) (lf 873787397950718084)) (lf 56628003282983) (lf 647245) (lf 110620845065368920025317422)) (node (node (lf 96216999387271) (lf 15435874371) (lf 96216999387271) (lf 96216999387271)) (lf 15906218125) (lf 132505178595473) (lf 69826371108926)) (node (lf 47832447049751) (lf 99517749035156) (lf 12839366271999406604316) (lf 3350935)) (node (lf 8117414157133615890572) (lf 140200686117051) (lf 15906709701) (lf 117657945423896))) (node (node (node (lf 7231862348606289805445) (lf 126455112319016) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 127005875364007) (lf 1053962173398220994) (lf 1974385)) (node (node (lf 1812111379) (lf 1925332) (lf 1812111379) (lf 1812111379)) (lf 12819226767) (lf 117112149942421) (lf 141304224686273)) (node (lf 13745439023113) (lf 4228358203) (lf 139103053717661) (lf 3195229)) (node (lf 53328528793617) (lf 141300197744817) (lf 128108608413863) (lf 13087506460))) (node (node (node (lf 13355901063) (lf 16107602032) (lf 13355901063) (lf 13355901063)) (lf 1044931881915957412) (lf 1695823) (lf 9445818463007429755056)) (node (node (lf 86321931657363) (lf 139653010145376) (lf 86321931657363) (lf 86321931657363)) (lf 106114751783081) (lf 122610110881943) (lf 3350935)) (node (lf 972865490711134356) (lf 103916399665309) (lf 69825364418639) (lf 3187075)) (node (lf 123705863938201) (lf 1859779) (lf 7584161833) (lf 548894))) (node (node (node (lf 92918464454791) (lf 13087801408) (lf 92918464454791) (lf 92918464454791)) (lf 1053944579064430754) (lf 14966972559) (lf 139105067180253)) (node (lf 6641530511650192507012) (lf 7084346957107568115856) (lf 1794139) (lf 3326245)) (node (lf 51129505521685) (lf 35738356244535) (lf 53332622934048) (lf 126453501706256)) (node (lf 1859747) (lf 98531217821735768159698950) (lf 16980517101) (lf 12215148598))))) (node (node (node (node (node (lf 548871) (lf 1335363) (lf 548871) (lf 548871)) (lf 99517413531813) (lf 963883583311200390) (lf 16980484301)) (node (node (lf 92919001391241) (lf 12885778496) (lf 92919001391241) (lf 92919001391241)) (lf 4094009381) (lf 7583965263) (lf 139104127525053)) (node (lf 30238247673875) (lf 12550840499) (lf 14832853147) (lf 3326247)) (node (lf 3394471143134332141588) (lf 69823350956087) (lf 141302345474209) (lf 85772107743256))) (node (node (node (lf 2483200005) (lf 2064547) (lf 2483200005) (lf 2483200005)) (lf 56628540137479) (lf 745539) (lf 132507192058031)) (node (node (lf 1187857) (lf 1925315) (lf 1187857) (lf 1187857)) (lf 7449485359) (lf 1080987069898670284) (lf 1153061709118554302)) (node (lf 118207768879251) (lf 4161200166) (lf 139103053766869) (lf 3342661)) (node (lf 3468267126628559306774) (lf 140200551833775) (lf 129757943185572) (lf 131951596797976))) (node (node (node (lf 2617434119) (lf 139649252048936) (lf 2617434119) (lf 2617434119)) (lf 8486285992611741450374) (lf 6241755205) (lf 508966138500743216)) (node (node (lf 14161191059) (lf 126458199326806) (lf 14161191059) (lf 14161191059)) (lf 62125695688745) (lf 990910679573217428) (lf 1157564758318907584)) (node (lf 13745371906056) (lf 16845889723) (lf 53332690034775) (lf 3318163)) (node (lf 35736342732817) (lf 1153027620231151792) (lf 1071984270166769830) (lf 10469859356))) (node (node (node (lf 1677795335) (lf 13087719478) (lf 1677795335) (lf 1677795335)) (lf 385069) (lf 7449731143) (lf 1859763)) (node (node (lf 117110136283283) (lf 139653412798566) (lf 117110136283283) (lf 117110136283283)) (lf 132503030849681) (lf 972895731106496662) (lf 3211543)) (node (lf 10404369013426501148690) (lf 139101174472885) (lf 123710025162959) (lf 9663963152)) (node (lf 123705863905425) (lf 13758931077) (lf 16175145129) (lf 15435874334)))) (node (node (node (node (lf 1335429) (lf 14362001443) (lf 1335429) (lf 1335429)) (lf 11342749829) (lf 4765294601) (lf 9298240007368015970476)) (node (node (lf 95118293082253) (lf 139650862661696) (lf 95118293082253) (lf 95118293082253)) (lf 11879686309) (lf 62128917192781) (lf 1139548160517701820)) (node (lf 47830836387863) (lf 12550824083) (lf 14698569883) (lf 3260715)) (node (lf 103914654638235) (lf 69823216705591) (lf 9445746397716005191840) (lf 92369177608216))) (node (node (node (lf 10000343173) (lf 100066832859176) (lf 10000343173) (lf 10000343173)) (lf 100617059377319) (lf 1794253) (lf 140203773452495)) (node (node (lf 7674566190327676371080) (lf 2064579) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11879702695) (lf 14430150867) (lf 141304359002353)) (node (lf 118209782145171) (lf 105015642742935) (lf 139103322218709) (lf 3162443)) (node (lf 18144022470673) (lf 35738356162593) (lf 1892455) (lf 10469269532))) (node (node (node (lf 10134560903) (lf 1597620) (lf 10134560903) (lf 10134560903)) (lf 468396903785332744) (lf 15906513101) (lf 141303419347177)) (node (node (lf 12013756563) (lf 16913186902) (lf 12013756563) (lf 12013756563)) (lf 62126769446957) (lf 1761367) (lf 3195139)) (node (lf 84122774184073) (lf 1548349) (lf 69825498701911) (lf 3162479)) (node (lf 53328528744465) (lf 1153027620096835744) (lf 7584161895) (lf 139648446742556))) (node (node (node (lf 1677795333) (lf 126456051843126) (lf 1677795333) (lf 1677795333)) (lf 1532077) (lf 14027448519) (lf 16980599003)) (node (node (lf 99516071190661) (lf 2064619) (lf 99516071190661) (lf 99516071190661)) (lf 106114751766673) (lf 119311441764505) (lf 3293467)) (node (lf 102265051635858) (lf 103915996946589) (lf 140202699579599) (lf 100065222246416)) (node (lf 1008911880453062800) (lf 5839118407) (lf 909419) (lf 2064414)))) (node (node (node (node (lf 1597575) (lf 15435874339) (lf 1597575) (lf 1597575)) (lf 6641602578041397330052) (lf 57179302821896) (lf 69826572574799)) (node (node (lf 918828892453707908) (lf 14362894422) (lf 918828892453707908) (lf 918828892453707908)) (lf 11611185293) (lf 62128917192721) (lf 8523726942)) (node (lf 47830836371475) (lf 103915996881045) (lf 53332555816989) (lf 3277117)) (node (lf 8117288054694580748428) (lf 69823216607263) (lf 1892579) (lf 10201096216))) (node (node (node (lf 11074183301) (lf 14228455464) (lf 11074183301) (lf 11074183301)) (lf 127005875314855) (lf 1925327) (lf 8855513644349823500462)) (node (node (lf 7674638256168252833928) (lf 15034122336) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12819226791) (lf 14430134419) (lf 141304358904001)) (node (lf 963870385950048390) (lf 104465886920854) (lf 139103322218653) (lf 3293515)) (node (lf 35736342749209) (lf 35738289045536) (lf 57181517430822) (lf 100066027552796))) (node (node (node (lf 11208351879) (lf 15436513382) (lf 11208351879) (lf 11208351879)) (lf 128104984289447) (lf 13758931085) (lf 8892402629997261095088)) (node (node (lf 15944596496403) (lf 15772418144) (lf 15944596496403) (lf 15944596496403)) (lf 62126769446929) (lf 5839044630) (lf 3293443)) (node (lf 119307817394313) (lf 106115557187765) (lf 69825498701855) (lf 3309935)) (node (lf 87046200935750735069642768) (lf 1614019) (lf 7047274537) (lf 1474590))) (node (node (node (lf 2751602697) (lf 16912924726) (lf 2751602697) (lf 2751602697)) (lf 1925295) (lf 16040714439) (lf 16846119099)) (node (node (lf 117108525670533) (lf 139654083887216) (lf 117108525670533) (lf 117108525670533)) (lf 132504104607913) (lf 119311374647448) (lf 3326241)) (node (lf 119859250946194) (lf 7084401006900703232156) (lf 1843297) (lf 14228258832)) (node (lf 1351843) (lf 6912794631) (lf 2056427) (lf 1474595)))) (node (node (node (node (lf 1089541) (lf 1925283) (lf 1089541) (lf 1089541)) (lf 30239321546759) (lf 630851) (lf 110621361578709332567638062)) (node (node (lf 113809185431687) (lf 15436636262) (lf 113809185431687) (lf 113809185431687)) (lf 1433647) (lf 132506252353741) (lf 140204578824415)) (node (lf 47832446984199) (lf 846776247694688404) (lf 1567303803656044572) (lf 3178821)) (node (lf 34636831121431) (lf 106115691372719) (lf 15906709669) (lf 123155503644696))) (node (node (node (lf 1105927) (lf 11275165736) (lf 1105927) (lf 1105927)) (lf 127005338427527) (lf 1679437) (lf 62129722499121)) (node (node (lf 1812127763) (lf 16107864176) (lf 1812127763) (lf 1812127763)) (lf 16040583343) (lf 121510599237829) (lf 141304224555201)) (node (lf 18143619768329) (lf 4228341787) (lf 139103053652125) (lf 3244381)) (node (lf 53330676293663) (lf 141300197744801) (lf 131407143297191) (lf 14228357148))) (node (node (node (lf 13356032135) (lf 2064564) (lf 13356032135) (lf 13356032135)) (lf 8560081976655523119240) (lf 5436465223) (lf 2056419)) (node (node (lf 99516071190675) (lf 15435915366) (lf 99516071190675) (lf 99516071190675)) (lf 97318524493969) (lf 119311441649815) (lf 3211535)) (node (lf 972861642219094152) (lf 139100906021045) (lf 69825364418591) (lf 3219847)) (node (lf 106113677893777) (lf 1613893) (lf 860201) (lf 1597470))) (node (node (node (lf 92919001325703) (lf 14228652096) (lf 92919001325703) (lf 92919001325703)) (lf 1417261) (lf 16040714383) (lf 139105067180221)) (node (lf 7822122132367603810436) (lf 8855301943827497320616) (lf 6376104027) (lf 3162407)) (node (lf 51131384602653) (lf 35738356244511) (lf 53332622835744) (lf 15771762704)) (node (lf 1351717) (lf 127008023109831) (lf 16175177933) (lf 12885426211))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x6c447dc3850769 0x23fe1f984d291fb 0x142419c84e10ae1 0xdbc19044e18cd2) (w 0xcca108c0f50422 0x82c1904509860a 0xe5434d490181ea 0xe741d1827c9207)) (q (w 0x241613a8176873b 0x136204ac4570129 0xd9418d49078aa2 0x242e2b784e29213) (w 0x24361f985d7082d 0x240a487c3f309b1 0x86c19349118aae 0x1c34101826b0726))) (q (q (w 0x1b4436686d30df2 0x170a101c0090d96 0x4540a249138cce 0x245e3098698922b) (w 0x19a425e820d063d 0x246e33086a49233 0x19bc48ec5fd0d11 0x62c061816e923f)) (q (w 0x6741a181768317 0x19842634921832e 0xca2492c6891247 0x19b43444927823a) (w 0x24ae08e84d69253 0x474496c55f09a9 0x241e0878906925f 0x217a498c6b31251)))) (q (q (q (w 0x24d642e89338bfa 0x24de45f85fd1181 0x24e633686b30d19 0x24a249dc0f3098d) (w 0x223c445893d8bfa 0x24f4422493f911a 0x1cc249ec843108e 0x19b434649418ebe)) (q (w 0x25161b389389287 0x251e3ca87a90f56 0x1ac433683710d19 0x252e2e686449293) (w 0x1a2a4a6c2370b89 0xe1c34d494f8cda 0x254e358894292a3 0x9f2373c6e70241))) (q (q (w 0x3cc3df4955840e 0xba413e49578f6a 0x22f41ce88c292b3 0x17e4347495b901a) (w 0x3cc434495d8a2a 0x17f4348495f9092 0x1b6636c86ea92c3 0x230a375c6630d15)) (q (w 0x22fa4b1c86101e6 0x1cda4b2c85d01e6 0x9ac21487110e8e 0x25a611a833492cf) (w 0x25ae07383090635 0xf1a234c46909a5 0x81c190496d85ee 0x25c61b3868c92df))))) (q (q (q (q (w 0x1c4e13586dd0e25 0xcda4b9c4af098d 0xe741e34975846a 0x1a324bbc367040e) (w 0x19c413e497986e6 0x25f6076885092f7 0x255e4ab897f81d6 0xc6a4c0c53d098d)) (q (w 0x1b743764983860a 0x2616147827c8ddb 0x261e29e866d12f1 0x3e44c4c3730635) (w 0x263611783369317 0x212a4c7c3a504f9 0x9924c8c85503d2 0x7e4130499385ee))) (q (q (w 0x19a419a499583ee 0x26663378512932f 0x19524cdc5330b15 0x1c44135499d8bfa) (w 0x267e29789528e23 0x144a4bcc53712f1 0x58a0b4c4b902d2 0x7225cc1db01d6)) (q (w 0x49c3efc7d30fbe 0x1ff24d0c7e30256 0x268e0fc81fb066a 0x15fa4d2c3051311) (w 0xdb41e749a78a9e 0x6ac1dc49a983b6 0x26b61f484c89357 0xc9a4d7c3e30989)))) (q (q (q (w 0x19dc33549b1870e 0x26d60df87889367 0xeda4dbc1ff0b4d 0x26ee0df89b9871a) (w 0x1e224dec66d0d49 0x1dc3b049bf9222 0x1c343ad86d09383 0x1c7c1f049c38012)) (q (w 0x2716214872f0d9a 0x271e1af837104f9 0xc724aac9550639 0x153c26949c9860a) (w 0x273630385a69397 0xc624e7c091015d 0xdd413e49d18426 0x8342d3436186c2))) (q (q (w 0x275615c80a493a7 0x34a36dc6dd0db5 0xc2c33546dd8612 0xdec34d49d78cee) (w 0x9f24edc33313b3 0x14243c849dd8616 0x2786337866a93bf 0x15fa4f1c3df0b51)) (q (w 0x12442c049e58922 0x196c149865293cf 0x27ae33a827c93d3 0x5224f6c10f0291) (w 0x125c2bf49ef8206 0x27ce241858093e3 0x1b4636986d10011 0x1b4e15b82af078d)))))) (q (q (q (q (q (w 0x27d615b82af0795 0x1d624d9c4b51365 0x40c0a249f78e26 0x27ee241865693f3) (w 0x7e411e89dd0665 0x27fe182831893fb 0x1062500c23304f9 0x1e4501c4910bba)) (q (w 0x270e4e1826a940b 0x278a503c21313fd 0xc3c33549e383fe 0x124420a430f8cea) (w 0x1c36386826a9413 0x105a505c37b0d59 0x1ccc2144a0d80f2 0x283e1ab827c8e67))) (q (q (w 0x28461b7835d04f9 0x17dc331834512a9 0x284e2ab87d492ab 0xc6a50ac3ab0665) (w 0x6e43ed4a17852a 0xc4250dc1d11433 0x2340ce4a1d819e 0x1e403a876a943f)) (q (w 0x288e30485a69443 0x28960e881c50f71 0x1b2e36686cb0011 0x1362366c3a10d4d) (w 0x17dc4f54a278206 0x28a6039877893d7 0x27b2515c1110291 0x19b435349ed8372)))) (q (q (q (w 0x28be08a8874945b 0x27da518c10f0fb1 0x1a6c156861d0702 0x1bc0a549f78d2e) (w 0x35428a84c69467 0x28de25784e4946b 0x52251cc3e90b51 0x40c26b4a3b80f2)) (q (w 0x101e1ec8406947b 0x132a51fc2550b4d 0xfa42664a4187d2 0x20e42a788469487) (w 0x12cc186866a948b 0x29260dc87d6948f 0x20c2525c5510fad 0x1f2a526c863046e))) (q (q (w 0x40c0ac4a4f85a6 0x294e08e87da94a3 0x19aa52ac4b31301 0x5621a5c34b0692) (w 0x25043a14a5780c6 0x2b23a1c5610852 0xd8c50749418572 0x296614a8378941f)) (q (w 0x169a52dc2150639 0x133252ec5a908aa 0x11bc2c64a5f87be 0x298e2fc864294c3) (w 0x1a6a532c4af0991 0x1952533c55f071a 0x942534c65b089e 0x29b62ee8a6b80f2))))) (q (q (q (q (w 0x29be00c80150269 0xfcc538c55f09b1 0x198c147831894e7 0x1a5a53ac2930d16) (w 0x2c09a4a778c26 0x18c413e4a79801a 0x29f62b384e294f7 0x29fe09784b709cd)) (q (w 0x2a061e7828f0641 0x2a0e1b388ef141d 0x2a161ac836904f9 0x1db2543c3df0b55) (w 0x1d7c3904a89892a 0x2a2e08787da8e43 0x2a3602e805f0669 0x170a547c4770c71))) (q (q (w 0x1440b04a918b2e 0x58c018831c9527 0xb941e64a9581de 0xf3c1cf8a84952f) (w 0x168418e4a99879a 0x2a7609689a29537 0x7e41578129048d 0x132254fc3310666)) (q (w 0xfb42e44aa18b42 0x584017815c9547 0xc6c1a08a58954b 0x3ac1904a59863a) (w 0x2aa615783cc954f 0xe6c1cf82f104f9 0x9f2555c3c9079e 0xe841984aad8736)))) (q (q (q (w 0x2ac62768a36955f 0x1a2a559c5f90b55 0x1a2c4774ab58bfa 0x22e255bc5f70be2) (w 0x233255cc8bf0c26 0xac44c24abb87e6 0x2af602985c4930b 0xc6c19083071309)) (q (w 0x3cc2644abf879e 0x2b0e33383189583 0x106a562c3df0835 0x199c18e4ac7892a) (w 0x2b2e2578ac09593 0x1652566c2b50d4d 0x116c04b4acf889e 0x1b6e36d800895a3))) (q (q (w 0x1712569c56309d1 0x106a56ac5970bc2 0x90419a4ad780ee 0x21d408e87ec95b3) (w 0x2b7610a832095b7 0x91a56fc3410755 0x1a9c198862b0c46 0x263e1d3898e95c3)) (q (w 0xcc2571c27506f1 0xe9c3538ae58576 0xadc19a4ae78cda 0x1912574c3050a12) (w 0x2b7a575c4950c26 0xc7256fc50915d2 0x15a42724a17942e 0x2bbe309864295db))))))) (q (q (q (q (q (q (w 0x19aa578c6110d59 0x3bc52d4af3868a 0x2bde2c3816295eb 0x142257cc2af066d) (w 0x2b7c18d4afb931e 0xa643484adf860a 0x1d8416a87a695fb 0x2c061d0850895ff)) (q (w 0x2c0e1828ae7138d 0x22fa582c9eb0d4d 0x2b2583c77705aa 0xcc2584c05100ae) (w 0xc8c54e4b0b80b6 0x2c3629784c6953b 0x2c3e1b5835b04f9 0x28b2588c55f0fad))) (q (q (w 0x1702589cb0f056a 0x2be41e64b158b2e 0xcc2644af9873e 0x1aa431589ea962f) (w 0xbc41e74b198d56 0x197c2d54b1b86c6 0x17c43454b1d8d12 0xf2418d8abf0cc6)) (q (w 0xc2409b4abf86ce 0xd404a4b1f860a 0x275602b89d4812b 0xc42122c1f90489) (w 0x17dc33c431183f6 0x18ee2f9863a8cf3 0x102231bc5f30c6d 0xf6c25d440987b2)))) (q (q (q (w 0xfae1eb83ea8977 0x922121c1f90485 0x7e4123424983f2 0x102e1ec840a848f) (w 0x183a31cc5f30c71 0x7dc10b460f8be2 0x28761a48a1c842f 0x2612565c4ef1595)) (q (w 0x17cc547498583ee 0x24260758908951f 0x8a22fdc5ed0bf5 0x7d4116422983ea) (w 0x8ae0fa822a845b 0xff21f0c3d307c1 0x17bc30f43fd87aa 0x18862f786208c3f))) (q (q (w 0x81230ec5ef0c39 0x43c539420583e6 0x29d61b88a7494e7 0x2c4a234c55d08d1) (w 0x7dc4bb43c38786 0x2bae2e78aea92ef 0x22101c1f30405 0x1b3c00446d78dae)) (q (w 0x2636a80088d9f 0x9aa36ac70904d5 0x1c3c13547098e16 0x1c2e397842884d7) (w 0x10a2387c7310851 0x1cdc214472f8e6a 0x10a639c84288e63 0x1bfa372c75d0dc9))))) (q (q (q (q (w 0x1d743a746ff8eba 0x1b563ae86d48e6b 0x1cf2385c75d0e15 0x1d7c3a447378ebe) (w 0x1b3e3af86ce8e73 0x1c3a384c75f0e11 0x1d6c381470f8ebe 0x1c8e3ad87228e07)) (q (w 0x22394c75b0e51 0x1d5413540098eaa 0x1cbe3aa872e84d7 0x1c92377c7470ddd) (w 0x1d1c39547258e8e 0x1b5e3a386d68e57 0x1c6a398c7470e61 0x1c7437e471b8e3a))) (q (q (w 0x1bc638e86f08dfb 0x1b8a383c71d0e0d 0x1c7437b46e38e3a 0x1c76453801c8def) (w 0x72219c4330039 0xf5c00e43db87b6 0x1cf6402801c87af 0x723a3c8a50039)) (q (w 0xf6400e43d187a2 0xf761ee801c87b3 0x72216c42d0039 0x20d400e44398872) (w 0x1d3e449801c8e93 0x723aac87d0039 0x22cc00e475b915e 0x1d7e455801c8ebb)))) (q (q (q (w 0x72402c8970039 0x227c00e483590ce 0x1e663cc801c90cf 0x7243ec89b0039) (w 0x1dd400e484f909e 0x763de801c8eeb 0x10f200dc01b0879 0x4421e47bd9012)) (q (w 0x5e00b843c8023 0x1c7221ec81f0f79 0x7ec50e471d903e 0x1cf60f8873c8f7b) (w 0xf423a3c81d0e8d 0x7f41ee43d1900e 0x1d263fa874887bb 0x1d523a7c80d0e9d))) (q (q (w 0x209c3ad47559002 0x1d76415875c8eb7 0x20123afc8230ebd 0x1ff441a48059022) (w 0x20d640c88669013 0x21f23ccc78d0f31 0x1fe44274867902a 0x1da63b48774909f)) (q (w 0xcda00ec7b10039 0xeec1e1477593fa 0x21f600989048787 0x224e09481250ea9) (w 0x225e094812507ad 0xde244dc385124d 0xc742d383070c02 0x179c1068ac90642)))))) (q (q (q (q (q (w 0x17fc24f8652913f 0x15942b58016914b 0x22ae14d868c914f 0x19d450b83790635) (w 0xc2418e43798cc6 0x263c19948af841a 0x38407887489167 0x27f61f98856920b)) (q (w 0x28762f286230ca9 0x26f435482bf0751 0x184c42b4b138cda 0x82c18e4b2190ba) (w 0xf6a592c3051647 0x162a593c997046a 0x12cc1eb4b298932 0x2cb6266893b1657))) (q (q (w 0x2c3c1e183a30799 0xb8c1778aac8787 0xf32556c3cf0792 0x2c3c1718b2f873e) (w 0xf0c1e44aad955a 0x2cc658483348787 0x2b2599c1d113cd 0xc6259ac2b1057a)) (q (w 0x124420d4b37806e 0x2cee2a284ea9673 0x1a44346829312f5 0x87411189c292f7) (w 0x270e33686a8843b 0xbbe17782e304f9 0x1a6a59ec1070da1 0x123c2144b3f8a92)))) (q (q (q (w 0x38c3a74b418912 0x2d16331868e9687 0x52a5a3c66109cd 0x25743234b4981b2) (w 0x152c2be495d8b02 0x2d3616983b89697 0x2d3e2f685ef0c85 0x2d460fa81f30499)) (q (w 0x2d4e09180090dd1 0x1d2e398874b0bf5 0x15f25aac1070651 0x18c1294b578a92) (w 0x2d6e338868c96b3 0xd561aa826b0e2d 0x2d5a004c0090dc1 0x115c04b46e18a2e))) (q (q (w 0x1c5e11085b688af 0x2d5e07380fb07a1 0x2d7629e80f9098d 0x1d525afc0d70dad) (w 0x2d8600880170036 0x23cc00880170eb9 0x2d9635989c296c7 0x1a6a5b3c6130b65)) (q (w 0x17bc32043918722 0x44459e4b698bda 0x2dae06d8146967b 0x131a5b6c10d0651) (w 0xa9c34c4b6f81aa 0xa9c34e4b718546 0x1acc4a742a38546 0x2dd635789bc96e7))))) (q (q (q (q (w 0x271a5bbc6af1385 0x2de60fc85f30576 0xe841e383631631 0x4bc3ad4b7b8d6e) (w 0x2406d4b7d8262 0x36e02485b68013 0x2dfe1b383650f99 0x36a5c0c3671305)) (q (w 0x188c32d40db808e 0x2e1603c824e9707 0x1cca5c3c9c7063d 0xd9c4a74b89890a) (w 0x2e361b389fe9717 0x21d25c7c3a1078d 0x2e4643b88630d7a 0x1b443a080d70a3d))) (q (q (w 0x21ea5c9c7330e5e 0x2e5645688a90d7a 0xc7c5cbc6630d19 0x1a5a5cdc3671733) (w 0xe0434d4b9d8bde 0x221c4a288f0973f 0x1acc4454ba191da 0x1af447b4ba38d5e)) (q (w 0x23e25d1cba3111e 0x2e8c47a888d0d6e 0x2e9625784ca9747 0x1a5a5d3c0790831) (w 0x2ea62a9857f08c6 0xf5a5d5c0bb0011 0x124c20d4bad8076 0x2ec611e8338975f)))) (q (q (q (w 0x93a515c0651455 0x188c3644bb3804e 0x1d6a5dac6a90d5a 0x209c5414bb781f6) (w 0x3e42654a8386ce 0x7dc5d64bb9895e 0x2eee02f84ea975b 0x2d825dec54509d1)) (q (w 0xfb45de4b619112 0x2efe2a9869a977b 0x2f063c282fb11ed 0x150a5e1c10d0655) (w 0x26f25e2c4c908a6 0x18144a74bc78c52 0x1abc4a14bc986e2 0x2f3610c83389797))) (q (q (w 0x2f3e16282cb0e21 0x2f4607c83730641 0x2f4e313823d0b85 0x2c625eac6af1791) (w 0x1adc1d08b7b05e2 0x4400b880496f7 0xf1a5ebc8cb0036 0x1c641cc4bd9873e)) (q (w 0x2f6e32f86ac8e33 0x1abc5e4898f0d51 0x12bc2754bdd8cda 0x2f8610c824e97bf) (w 0x1a3a5f1cb9f12cd 0xe7458c4be58ce2 0xe745824be78d6e 0x2c1635b82f105ca)))))))) (q (q (q (q (q (q (q (w 0x260a5f4c3ff0b91 0x2f825f5c36501f2 0x8841274bed83fe 0x2fc6308869697df) (w 0x1a2a5f9c10d0291 0x18143454bf58ce2 0x105a5fbc27d138e 0x5c5d64bf987be)) (q (w 0x154c2a4873097f7 0x154c2a4873297fb 0x158627f856097ff 0x2d8e479801b16c5) (w 0x9f2600c5150af9 0x23ca178c2f105ca 0xc62601c5f70d4a 0x300a602c1fb03ee))) (q (q (w 0x2f241ce4c038be6 0x301e1f684ea9793 0x10142734c098206 0x3e407d801c9817) (w 0x303e1b28320981b 0x23ac00d80170ebd 0x304e07383d89823 0xeda606c0e71819)) (q (w 0x39c2644c15870a 0x2cde59b831a982f 0x26f460cc2bf0c6d 0x141433c4c1b9386) (w 0x307e25b83da983b 0x24a2610c0910339 0x271a611c6030a72 0x130c18f4c2595d2)))) (q (q (q (w 0x30a608687e2984f 0x15fa615c075175d 0x30b6242841508ca 0xca2617c0670291) (w 0x30ce0868c31870a 0x97a61ac3ed09c5 0x89c1954c3780c6 0x1c4438686d7167a)) (q (w 0x118c22f85b29873 0xf541e984149877 0x2d401680b2987b 0x30fe2aa857e805b) (w 0x138a620c22f0661 0x18442da4c438ada 0x311e248857a988b 0x31260e784930afd))) (q (q (w 0xcda625c11f0455 0x313e10c8c4d8206 0x1ae41ce83631501 0x314635f8abe9503) (w 0x17f4629c6bb0d11 0x315e29784cc98ab 0x58408080130111 0x316e149830098b3)) (q (w 0x1a421e1c3a10785 0x2cba62dc3cf18b6 0x2aac1ad8b0f05e2 0x2c163118b049557) (w 0x139c2b380530811 0x17e42d64c5d89ca 0x2af60288abc98bf 0x318619a805102bd))))) (q (q (q (q (w 0x2dca631c12d09c9 0x18ac58783c70c9a 0x1acc1e14c65945a 0x319e3598a2c8787) (w 0x1022555c6bd1555 0x184c34e4c6988ea 0x2c6c1ce83c898d7 0x31be08e84d498db)) (q (w 0x58a638c5d31079 0x296a639c15d009e 0x12c42654c75860a 0x180410985a698ef) (w 0x31ee2ec884298f3 0x1a3c63ec5a30995 0xc6c63fc6630cd2 0x6fc2a8857e9903))) (q (q (w 0x32162cb85a69907 0x296a572c2bf15c9 0x32261828c8781f6 0x1d22645c4af09cd) (w 0x1422646c0fb01ce 0x18da585c3051616 0x270c57385bb08f6 0x2abc1d08c6718ca)) (q (w 0x323e02d824698cb 0x32461b6853d1271 0x324e30882c30c85 0xcc4060805b0e91) (w 0x45426a4c958666 0x42408986da992f 0x11b264cc42909aa 0x11a630b83ef08d2)))) (q (q (q (w 0x1aac3548ae513d5 0xd8c4e8446d931e 0x326e276897293a3 0x261264ec075158d) (w 0x1a4264fc9ff0736 0x151426a4ca18a5e 0x2ab60f58aac9947 0x322a652c36f140d)) (q (w 0x7d41934ca78262 0x32ae08a84d69953 0x19aa656c6bd12c1 0xe1c4584caf8b2e) (w 0x131401c84c69963 0xc6c1848bac9967 0xf546554cb58642 0x32e60e88144996f))) (q (q (w 0x131a65dccb50995 0x30c1e84cbd96ae 0x6f44f84cbf81e2 0x3306279889093e3) (w 0x282249dc4f31275 0x330e1e983d50bb2 0xd9c4488b571975 0x141c287884d115a)) (q (w 0x33165ab884c9977 0xd3c3578cb10769 0x1f72658c68f0d12 0x17f46584cc7837e) (w 0x330c4548cc71963 0x331e45685070a22 0x32f64488cbd1099 0x13b43cb8cab1129)))))) (q (q (q (q (q (w 0x32f4448884d1276 0x2264283850f07aa 0x12942c84cbd998e 0x21ec65e8864998f) (w 0xf544954cbb9976 0x332666188a8997b 0xc7a665c66d0d59 0xc6a666c84d042a)) (q (w 0x32c44544ccf869e 0x33463368cb19986 0xc6c183830902e9 0xd3c668853d109a) (w 0xc82668ccbf076a 0x188c3524cd3841a 0xd0c1b9817499ab 0x6341a887ba99af))) (q (q (w 0x1b7c05880b50e12 0x2a43b9809b010e 0x200c211857f0906 0xa0c16180071142) (w 0x6a41528099076a 0x6fc1c283b702ca 0xd4428f857c8153 0x26c36f87370e12)) (q (w 0xa94054883305a2 0xed41db81a90506 0x1c45088030846 0xe140b28427083e) (w 0x3344448409b837e 0x26c2ab88b1115a 0x22643ee8385037e 0x26e65d886510f6)))) (q (q (q (w 0x2482054c56714c1 0xf5453840938126 0xfa45964165823a 0x13cc2668807109a) (w 0x6a6448809b197e 0x18a4152c56b0d55 0x6c00883d0883f 0x22b42978890884f)) (q (w 0x26e04d81a90dbf 0x2b741a1836502e9 0x22b20d4ccbf07a2 0x6a4067831b06ce) (w 0x177c20b41a9997e 0x200e1e983d50e6f 0x1a42450c299042d 0xf5438b4a6186da))) (q (q (w 0x32fe1b6868c94e3 0x26c44881a91099 0x1e4401409b9976 0x200e2fe894e8353) (w 0x20ca668cc7d1941 0x2d5c6698cd98352 0x336e45683671122 0x1e5a668c52f19a1)) (q (w 0x1a3a66dc09b19b6 0xdac3454cdd8a7a 0xf4266fc6090cda 0x2132670c0c301ee) (w 0x19b44bc4cdb99b6 0x33c061898899c7 0x339627688909313 0x30c0b983430635))))) (q (q (q (q (w 0x32ec4568989019e 0x333e66783b49313 0x29024c4c9891099 0x335c4264a41998a) (w 0x19a46628ccd999a 0x22441e8852f1482 0x29064c488ad1976 0x14f465886631999)) (q (w 0x32c61e887bb19c2 0xd0c4268b570635 0x32ec0bc81750692 0x224465889891122) (w 0x2624520889903a2 0x1e5c66d887b115a 0x26e65d88650136 0x139a1a4c49b0b25))) (q (q (w 0x5724c4c4e508ea 0x5943ee4a4183d2 0x2d5e303869082cb 0x32c627384750ae5) (w 0x32ee26384530991 0x195a5e2cbc5098d 0xffc4854cc58c4e 0x29c62eb8a70999b)) (q (w 0x15f266bc1bf0af9 0xb441db4cdb8372 0x339e1ca8b6c99c3 0x1332674c387122d) (w 0x1742724ceb8a5a 0x10042744ced89c6 0xe140df83b699df 0x33ce238801699e3)))) (q (q (q (w 0x16a267ac5fd0b4d 0x16c2734cf787d6 0x33ee30885c699f3 0x33f624185450b15) (w 0x1aa267fc0750291 0x26c260cc6a51832 0x32f43ee4d018442 0x22a417c865a9a07)) (q (w 0x124c24886110ee6 0xf5420a85b30906 0x1abc4564d0587a6 0x22c2683ccc31152) (w 0x34261ea8d071396 0xca41c38d071161 0x330c5ca4d0790ca 0x10042754d079a0e))) (q (q (w 0x19c428881749a17 0x343e08687dc9a1b 0x341e43287971a0e 0x5c24c0c0ed1301) (w 0x13bc4c04d118a0e 0x5c44568d13895e 0x12bc27784e50a1a 0x341c448812b0026)) (q (w 0x341e04d8d09112a 0x131a684c6610d19 0x15f268ac50f0a0e 0x346628a8d178356) (w 0x4c338851102ed 0x4c688868c9a37 0x1a242fe8cc89a23 0xd0c0ba85071a3b))))))) (q (q (q (q (q (q (w 0x22b468d80131a22 0x3472688c09b1a0e 0x346c68888910a7a 0x341e4568d070136) (w 0x1e5a688ccb71129 0x143c49d8cb7996e 0xd0c14d817506ee 0x14bc686868d0d12)) (q (w 0x5944584175875a 0x4c0ba81658d62 0x341c44c88650136 0x1afc4b8884c82eb) (w 0x2264297817510f6 0x26c0098d0d1a0e 0x115467941759122 0x59434485950b1e))) (q (q (w 0x34542638c570cc2 0x77444884f301da 0x14dc432809b1146 0x32dc683889902ea) (w 0x14340b8416590ca 0x32de1a1868c82eb 0x5ba679c36b0d19 0x4c0b84cb7996e)) (q (w 0x5d46728cec82e3 0x5c60b8850f0026 0x22640b28ce51129 0x2d7442641759a0e) (w 0x5d444a8891095e 0x22640b2889502e2 0x1a4204dc09b1a0e 0x7a42c74165959e)))) (q (q (q (w 0x26c45641718d7e 0x5d667284f68137 0xe1427bc1b70769 0x339661987dc959f) (w 0x1a22683c4ed1a21 0x5d2686c5fd0a2a 0x5d643281391a0e 0x1e5a683c2f70cb9)) (q (w 0x22520bac1751982 0x224449d84af197a 0x22b265ec8650fba 0x20cc10685a70bfa) (w 0x32f665e87970352 0x13142cc8c531159 0x32f432f86651122 0x29c44194cbd82ea))) (q (q (w 0x29c62f085e7113a 0x34a65ec865197a 0x49c06f8309096e 0x330625984c681a7) (w 0x32f2688c67105e1 0x5c21346df8dbe 0x2fd62fe8bf4884f 0x1962213c8a3084d)) (q (w 0x4ac6774cbd8562 0x345614e860e99df 0x266268dc5970b51 0x1afc4b849998ac6) (w 0x12bc68188949a3b 0x219444888ad161a 0x343c0a2417582ea 0xbd41e74d0f8386))))) (q (q (q (q (w 0x21ec1b386bf03d6 0x105c03a87731a1e 0x1eec45681a91066 0xf5407980f90f2e) (w 0x224406a85d907a6 0x219436f88a902ea 0x1b7e1c383b282eb 0x1eee2b286730a25)) (q (w 0x343e23884730d55 0xf620bac1751099 0x19843444d1f99da 0x112c22784c51a43) (w 0x34961ca83289a47 0x454693c3870651 0xb5c24a86449a53 0x34b614d860e9a57))) (q (q (w 0x1912697c4b519d9 0xe1c34c4d3185a6 0x34d604880b69a67 0xdcc4b04d378946) (w 0x34ee2f38cd89a73 0x34ec32e84730ca9 0x19bc29c82f1084e 0x17f455a896117ea)) (q (w 0x34f644888a3100e 0x2e5469e83671099 0x34f643d863d115a 0x332469e8ce510c9) (w 0x15fa664c1751132 0x2b2c4264ce58a8a 0x195269eccc90f2e 0x4ac2734d3f8c5a)))) (q (q (q (w 0x201c42680d30866 0x350666487970136 0x2132538ca7110c9 0x350420083d101a6) (w 0x13bc04d8d3d07d2 0x109c2578cc90f2e 0x194a04dc5390a4e 0x22c424186af0c52)) (q (w 0xf4c1ea89cb082a 0x34f62fe81751132 0x165c2d3820d1099 0x177c2e98833113a) (w 0x22a453885fd1a7a 0x34f60e583b494e3 0x29c26a0c4770d49 0x226404d88951986))) (q (q (w 0x14e4293842702ea 0x5d607889ac8137 0x15f204dc09b1159 0x10242714a718aa2) (w 0x351668786589a87 0x219204dc09b1121 0x13bc4b948659a06 0x2244426897381e6)) (q (w 0x225404d8cc90f2e 0x12d4272409b90ca 0xf4c1ea841690cb 0x16a445085a487a7) (w 0x15443ee48a18cca 0x340e11b82609993 0xc6a630c12918c1 0x213418280f3184a)))))) (q (q (q (q (q (w 0x228c4038891115a 0x3c463a4c258136 0xf4404d8891109a 0x26c6128129024a) (w 0x31d62fc8646984b 0x1aec4b04d478d1e 0x17f435786889a93 0x33242694d4b8cda)) (q (w 0x14bc2624cc987aa 0x14bc35889289a9b 0x354611b83349a9f 0x15ca6a9c0f30639) (w 0x3cc5c04d55885e 0x83406f831c9aaf 0x356e2b486a49ab3 0x8b25e3c56b178d))) (q (q (w 0x43c3ee4d5d8e06 0x30943cb83d509ae 0xc1419a4d5f912a 0x30940d487969ac3) (w 0x359608784d69ac7 0x9f42138677148d 0x169410483e3175a 0x26c45188070b4e)) (q (w 0x9f44eb84268cef 0x189c33b86010bfe 0x2b542e183ff080a 0x12bc45188070b2e) (w 0x20cc04d82370bca 0x109e61287970352 0x341432b85fd0d89 0x1d6430f86931a76)))) (q (q (q (w 0xaac24182290e0e 0x16dc61e82f90c22 0xf4c03a87730b66 0x20cc213889d0ba6) (w 0x226466181a91152 0x1c21183d509da 0x1e5c1d6809b0646 0x2722003cd5f184a)) (q (w 0x1c44841a9841a 0x2e341068cd8800f 0x1e5c003887b0136 0x1e456884d184a) (w 0x1d3a1e9c5e10b81 0x22f400b80110036 0x37c077874e8847 0x13942028c1e884f))) (q (q (w 0x3a43a7461f89d2 0x2440cb467781ba 0xad431c47738a6a 0x834183831893af) (w 0x256616e8958983f 0x85a61ec6230b8d 0x169414a8cd98076 0x34ee1b987b89a0b)) (q (w 0x15fa6afc5971299 0x26d209fc419027e 0x1af434849b583a2 0xd845f24d6786da) (w 0x6c3cc4d6984fa 0x35ae3d28011002e 0x1b7625980e70db9 0x266629184b51331))))) (q (q (q (q (w 0x35b62e985d911c5 0xca26b7c98f1459 0xd0413e4d71822a 0x35ce34686890536) (w 0x304647580111821 0x35d601b802f04b5 0x15fa621c4b51885 0x13a26bbc493037a)) (q (w 0x16aa6bcc12d09e2 0x178c6af460b8c16 0xb0423f86369abf 0x35f62a784d49af7) (w 0x4a40928af50e79 0x1e44f64d7f860a 0x36061cf8c4093db 0x16d26c1c5570af9))) (q (q (w 0x361641088170c26 0x2e160f981f51709 0x1fcc2f185e71b09 0x36162e581f5170a) (w 0x25a2591c0fb1645 0x285c57d4d878262 0x362e1698b509b13 0x15a46bc4d8d9042)) (q (w 0x363e1068b8c9af3 0x1f43b34d91904a 0x8c416182d704b6 0xd3c4e3873d0772) (w 0x8340d4831901ce 0x262c59187af0396 0x2094182881b03e2 0x179c4108d910ffe)))) (q (q (q (w 0xe343e84d919016 0xc6c0e5834f076a 0x355c07987af0ffe 0x2094182880b1316) (w 0x2c0c55a47af8f16 0x19b440d81f10d5e 0x4a41098afa9317 0xc6c18c80df0e7a)) (q (w 0xc1440d81f1166e 0xdc46bf8afa9b27 0x1e2c3d788291b26 0x1ebe412881b03e2) (w 0xb4c3ff86b318c9 0x7c44c5882116a2 0x20942e583051036 0x20a24c5cd910fe6))) (q (q (w 0x1ebe3d7898b1b0a 0x2e34405859f1941 0x204c41283670d7e 0x311432c459f8f5e) (w 0x12942fe85e1102e 0x2d4416182d10ece 0x20942e581f50d76 0x167c3ff87af1026)) (q (w 0x167c3ff85cb1b1a 0x20a43588b028b3f 0x7c41068d850632 0x204c41283051036) (w 0x1ebe2cf87f30f5e 0xcd2409c0ef1649 0x37c39e82350252 0x1ebc3c58813060a))))))))) (q (q (q (q (q (q (q (q (w 0x1fcc0d4859f0fe6 0x39c405459f8b3e 0x1cf4591880a8f5f 0xcd411a87af1317) (w 0xbc13047af860a 0x299c4144c458416 0x81c64f898f0ffe 0x98413187d1062e)) (q (w 0x1cf4098804f101e 0x206c0f8832f188a 0x262a2cfc0c10b3e 0x3042cf833100b6) (w 0x4d22cfc3050f5e 0x6a239ec2350192 0x8f4548459f8b3e 0x202e079880a8f5f))) (q (q (w 0x167c407c5df0fe5 0x12940f380b49317 0x79466787fe9523 0x1dc3b34c458356) (w 0xdec4058159188a 0x93c03183050a12 0x1fcc4c581f303ea 0x1e2a0f9cd7f0b3e)) (q (w 0x167c3f981f3170a 0x176c6c541f39316 0x1d9e29789728b3f 0x205c10685fd1909) (w 0xc723c5c5cb0ba6 0x307c4ac480b8cd2 0x17643c58820902f 0x84c511478b901e)))) (q (q (q (w 0x262e1b38ab4901f 0x1f425c2c6231459 0x7cc3fd8c45870a 0x20a4336898b0ffe) (w 0x31960f987fb1952 0x26c264fc37b1951 0x34441e341f583ea 0xd9c40d81f11316)) (q (w 0x333e0798cd29317 0x7cc3fd8c9f1315 0x262c0fa87fe9317 0x7d60f987fb18ca) (w 0xb0c3ff8367078d 0x7d44108b510b3e 0x7cc3fd8ca906f6 0x311465441f58f16))) (q (q (w 0xf1a2cfc1f30ff6 0x167c3ff8367102e 0x32a41bd81f50fe6 0x7cc3fd881b03e2) (w 0x7d61a7868e83e3 0x20a465483950fa1 0x7c40f987fb0d66 0x7c42cf87fe83e3)) (q (w 0x7ce248895c83e3 0x18442cfc5450d55 0x1f4624886448f17 0x20923f9c45507d5) (w 0xd5c60f41f183e2 0x283c1ce8a968ff7 0x101a3ffcc6d1636 0x56240bc5c308ee))))) (q (q (q (q (w 0x205c4a6481b80fe 0x20960dc8a709043 0x35f2414c6af1569 0x18ac587498b822a) (w 0x14bc6848b0c941f 0x11c42ca4a7189e6 0x2d461c683b4952f 0x15fa622c4430a3d)) (q (w 0x2140b14c658906 0x327e01d83ea98db 0x164a0b2c53302c9 0x2c32654c1e7094a) (w 0x28b2684c4af09da 0x7c43fb4d118c56 0x1e5e612879683e3 0x337a22dc45b1a29))) (q (q (w 0x1abc5c247f78d66 0x109e0798426970b 0x1dca612c44d1a45 0x149c48f477383c2) (w 0xde63368378923f 0x24fa43ec43510f9 0x1acc4bb493f9746 0x2cb60798b2c92ef)) (q (w 0x1ffa3a5c5ed0e95 0x1adc5e447ff8d6e 0x2ab635f8aac9793 0x12aa234c55d08d1) (w 0x3562255c4ad0856 0x121c23444ad8612 0x139c4d18b2688d3 0x81c5c649a394fe)))) (q (q (q (w 0x7c406c8b5e99bf 0x345629b8d3896bf 0x1a445cc866118f9 0xdcc29e8b998d1a) (w 0x6c5fd4c7d81f2 0x31c62ef8c7097f7 0x93a4e0c0791381 0x26f2032c22300ca)) (q (w 0x1ad46634d238d62 0x34e6110832a998f 0x17f455a865f0b4d 0x35fe22a86909ab3) (w 0x327a6c2c0e7115d 0x42426b4c9f88a6 0xcf41934d8b87e6 0x364615385b49b1b))) (q (q (w 0x51a6c9c3f30b65 0x19b43354d95822a 0x18141b886909b2f 0x366e08484d49b33) (w 0x367603f823504c1 0x367e09581270eb9 0x3686009800b0201 0x304a6d1c3f309ad)) (q (w 0x4641954c1381f6 0x369e15586209b4b 0x5726d4c2810409 0x58a6d5c12701be) (w 0x116a6d6c4f303d2 0x28e42d5803d0bce 0xc84564836707d2 0xf607980850416)))))) (q (q (q (q (q (w 0x10e41eb85430995 0x1544468445b885a 0x153c3f84daf8aae 0x2a0a6d7cdaf0fc6) (w 0x116c02d825b05ba 0x83418e81fb0cd2 0xf40798153095a 0x2a0a6d8c36506ce)) (q (w 0x5641e0825b0462 0x7ec334845b00fe 0x3cc256820d063a 0x36c41b28367007a) (w 0x96a1e0c0f319a6 0x1fc4ac827d0462 0xc245e2845b0876 0x83418e81fb0cd2))) (q (q (w 0xd8c1b3835706ca 0xf0401e80f3199e 0x17242f98a7a807b 0x4400d87688783) (w 0x163a22dc77f002e 0x14dc3474a7b952e 0x333e2768d4c952f 0x190432282850e95)) (q (w 0x13c02984e89b63 0x36d62ac86969b67 0x13526dbc10f1259 0x259a2adc10f0ab6) (w 0x36e60f885590aba 0x36ee250849b0021 0x5226dec6090d11 0x15f26dfc10f036e)))) (q (q (q (w 0x27da6e0c57f0886 0x7c410e49f783e2 0x1b2e0f886ca843b 0x1b6a367c1f10d9d) (w 0x7c436846db83e2 0x1b5e0f886d68da3 0x1c4a388c1f10e21 0x7c4386471383e2)) (q (w 0x1b560f886d48e1b 0x9aa384c1f10e11 0x7c45a9426b83e2 0x2f8e0f88be296a7) (w 0x2f3a4b3c1f112cd 0x7c41aa4bcf83e2 0x2e4e0f88b9286ab 0x2eaa004c1f10011))) (q (q (w 0x7c459e4bab83e2 0x30e60f88c38967b 0x19720f8c1f11931 0x13da64cc2c30906) (w 0x8d413144f7871a 0x1c141154dc380fe 0x1cbc3a04dc58dae 0x1c42622cc451b8f)) (q (w 0x2f40d34dc98dae 0x1b443a941a78176 0x272c23383f50c3a 0x46c26a446791fe) (w 0x372e2f185c28ea7 0x27ea6e6c597046e 0x21c12d49fb8586 0x374624987829b9f))))) (q (q (q (q (w 0x374e14c828f0cad 0x219a6eac54f0d39 0x235c00d8011002e 0x376636d84289baf) (w 0xed41dc837d179d 0x140c23d8d6a9bb7 0x11643598c671386 0x37761b38b73128a)) (q (w 0x35aa2dac2210b69 0x1fdc1ce4ddf8ad6 0x37763c687a51bba 0x378625b812f09c9) (w 0x319a6bfc4531afd 0x198c3444a0f941e 0x7a427885949bc7 0x28060fc8a009bcb))) (q (q (w 0x14726f3c12d146d 0x13a228ec70b0e76 0x134a39dc61f0812 0x1b3c37343ef87de) (w 0x9b413a83768dcf 0x37ae20285c49bd3 0x151c3994ded8472 0xa9c30e4def8a9a)) (q (w 0x22cc11789dc854f 0x263c35649dd866e 0x37ce60180109be3 0x2a8a6fac0fb0995) (w 0x8dc2e44df78432 0x23ac17b88409bf3 0x17c42fb868a9bf7 0x37fe10c85c89bfb)))) (q (q (q (w 0x17cc5d38df714d9 0xef455b4df78bea 0x17646fd43bb8776 0x14c20343bd8bbe) (w 0x37ee2f085c2956f 0xc6c65a86691581 0x1702700c0f318e6 0x1684701c5c300be)) (q (w 0x19a418484c9175a 0x17d42f983210636 0x17d42f98e029c0b 0x381e54685c89c07) (w 0x300a704c0f31179 0x300e21d84370ae2 0x382e0b080c102c5 0x383609281290e39))) (q (q (w 0x2a1a707c221064d 0xd9c3454a8783fe 0x17c42fb88ef10b6 0x384e35e88ee9c23) (w 0xcc44394e159c22 0x17a270bc2190442 0x9340ff85a70b5e 0x23ac2e885f50be2)) (q (w 0xc1470b4e199082 0x9c42f485a719b2 0x21cc2d785f50be2 0x169270bc8410442) (w 0x17d42f88e170bd2 0xeec1618e190b5e 0x14bc4944e159c2a 0x386612383309c2f))))))) (q (q (q (q (q (q (w 0x21cc11083950659 0x386e081812d0fd6 0xcca70ec22104a1 0x3862647c331191e) (w 0x37f270ccb0b060a 0x387e13b88ef1506 0x23bc54186b31bf9 0x1acc7084dfd84ee)) (q (w 0x125c4a54e2191de 0xb0c70886bf1bae 0x10ec21b82f508b6 0x388447986130862) (w 0x23bc70a82f711d6 0x17dc257866a892f 0x1dfa70ac3050bea 0x1064420807505ea))) (q (q (w 0x2382711c3bd174e 0xfb45134e258bc2 0x388a513c5c90672 0x10c417a845b092a) (w 0x105a713c43b086e 0x17c403c8253150e 0x389c42085cb0bea 0x17cc16185c907da)) (q (w 0x384432888eb0bea 0x10c421b843b1ad6 0x2102543c49711c2 0x2a1c10c825714da) (w 0x384432888eb0586 0x10c421b843b1ad6 0x389e66e87c8950f 0x125471183ed0b81)))) (q (q (q (w 0xbd417b845b11d6 0x238454385f50be6 0x10dc21d8d6b092e 0x26dc129445b8862) (w 0xef422d884100f2 0x35ac2fa85f10586 0x2a1c21884370876 0x17c42fb8688877b)) (q (w 0x169c66c85a488b7 0x17d42f88271136f 0x336608c84d4950f 0xc142848af51c19) (w 0x388e1dd83bd10b6 0x1a9c35686b90ae1 0x17cc2fb892f11e6 0x38a6267843b086e))) (q (q (w 0x1c72715c3ed09a5 0x21ca716c0df01de 0xeec4658e231c52 0x2a0c70243bb8fd6) (w 0x216c45e842709de 0x23841dd83bd04ee 0x24ac3f543bb892e 0x232c1f68e2310e6)) (q (w 0x125c47083bb080a 0x79403b877e8777 0x16c028815904a2 0x95c12185cb1082) (w 0x17cc2e485c10432 0x238416185f504ee 0x3cc71183bb092e 0x1a3a1ddc3bd10b6))))) (q (q (q (q (w 0x23bc70f86bf0a82 0x17c421d84310bee 0xeee1dd88bc877b 0x23ba24bc05b1525) (w 0x24ae25286530d76 0xbf417f85f10be6 0x2a4e1dd827704e2 0x1e43d284ef1179)) (q (w 0x101a702c5df04a2 0x21041618e05086e 0x17d42e18e030432 0x6fc3f54e058be6) (w 0x1faa714c3b71c47 0x17cc2e04e2f8aa2 0x26ec3f54e318bea 0x2a4c46b82c31c67))) (q (q (w 0x38d647983bb1112 0x380c21b84cf080d 0x3a406e83d89c6f 0x23ba06ec1d902b6) (w 0x72c1db837b170a 0x1e9409680dd0f92 0x177c128806300f2 0x8641218e371196)) (q (w 0x381471a85c31c06 0x17cc54988d71c62 0x222416185f5103e 0x9c417f82fd1082) (w 0xbfc2f082770776 0x3761dd827704e2 0x17c44e94a938bc6 0x3744e9c85b0bea)))) (q (q (q (w 0x12bc66740dd9526 0x14bc2578cb29527 0x380e4cb84e4999f 0x1dfc17c891711d5) (w 0x37448b88e09c0b 0x38c61dd8889070e 0x381606e8e0511c1 0x38d606e8da311c1)) (q (w 0x356a71bc3850fd5 0x2ffa6adc5f30bee 0x24ac46b4e398da2 0xbfc17e85f10be6) (w 0xeec4e9827704e2 0x2a1e1828a869257 0x9c5a94e3b8672 0x5240a582230176))) (q (q (w 0x1e470e825104a6 0xcd271ec5d503a2 0x38f43d28e1b150e 0x228c16189bb099e) (w 0x22244e988411256 0x26ee06e88e10776 0x21044dd8d0110e5 0x22244e980dd11c2)) (q (w 0x153c47f49bb8776 0x24ac4dd88cb1c37 0xce2495c0dd11c2 0x2a1c4ddc37b0206) (w 0x74403c83b70292 0x22244e988410586 0xdec7144a878776 0x38a61dd88890586)))))) (q (q (q (q (q (w 0x10ec21b812d0ae1 0x1e9471486ad1c76 0x17cc2fb8577150e 0x2a1e49588f313a6) (w 0x17cc25286b50ca5 0x17c42d34e3b8be2 0x88412681ff0bea 0x17541618a8710e6)) (q (w 0x235c06e88e11082 0xbfc49588f31c76 0x9dc13889d305fa 0x17dc353492b8776) (w 0x7441db4a878be6 0x2a1e7148a869c77 0xeec44482c3076d 0x38fe71188889c53))) (q (q (w 0x1ab4720c54513c9 0xdec47585f30bee 0x2a1c3288e3f1c52 0x23ba328c3bb1256) (w 0x2a1e32888d70d62 0x134a08ec11d121d 0x17cc2fb86a50a8a 0x23846ad88cb07e6)) (q (w 0x194446b8a8701ba 0xbe470788408ca3 0x38c40dd88eb0efe 0x37447082c3076e) (w 0x222432888f3070e 0x94a487c7eb0776 0x385445e4a8780f2 0x38c64398e2990b6)))) (q (q (q (w 0x382418d490f921e 0x222416183b3069e 0x7fc5434e098776 0xd3c70289ff1082) (w 0x1e941db83b3039a 0xb0c19b837b1c12 0xeec444892b0b96 0x2ba704c65111e6)) (q (w 0x40c6d14e3f811a 0x232c06e88e11c12 0xdec6264e09921e 0x3826704885a9c87) (w 0xc0c0538e0505fd 0x23cc1dd827104ee 0x21cc1c382718ca2 0x222432888f31c12))) (q (q (w 0x179c49543038776 0x340442043038606 0x238470488730606 0x23cc1dd888901ba) (w 0xc1442d43038ca2 0x23844208d0110e6 0x23cc1dd888901ba 0x24ac2f383030ca2)) (q (w 0x38d462688728607 0xc0c138837b070e 0x194447983bb1112 0x329a138c90f1196) (w 0x916123824500be 0x28fa181c05f19f1 0x8642db425784ae 0xeee1f985d304e2))))) (q (q (q (q (w 0x9c42fa85f104ad 0x3741dd88e084af 0x13bc03c87a48777 0x95c420824504a2) (w 0x9dc2e983bb1196 0x86406e88e10586 0x1c4c3ac40dd84e2 0x95e02f8408848b)) (q (w 0x136206ec0dd1179 0x12441f985cf027e 0x9c6079831a827f 0x29da1ddc3650f91) (w 0x153c2bd45cf8aae 0x17dc36646518922 0x1bc59e46cd8be6 0x24ae01b8216921f))) (q (q (w 0x222251fce111111 0x28fe51f88eb1c26 0xf82626c0291755 0x1dfa67cc6db0e4e) (w 0x7440e688d7094a 0xd3c1a88e269c0b 0x17c42fb8381076a 0x106c22385809c13)) (q (w 0x2f3c71e4e138916 0x228c2f5855717fa 0xfdc36c812297fb 0xed420b8bcf070e) (w 0xd3c1ef84f70772 0x15f428a868f0996 0x22f42578e0917fa 0x17ac2fb8e1b1196)))) (q (q (q (w 0x35435788f30be2 0x384c0a4814b0176 0x74442080790bbe 0x1aec46b87a5147e) (w 0x23ac71288eb11de 0x1240148e388247 0x120c5d3841b0afe 0x2ec70981230cae)) (q (w 0x1e42ef81490296 0x1aec47988d703a2 0x17c42f585f30d5e 0x28fc47580dd1146) (w 0x48e42088ef0f4a 0xa1c1c5818106a9 0x52c12980ab067a 0xb442f583b9076e))) (q (q (w 0x60670b88bc8157 0x1dfc4e080ab11e6 0x172c42088ef094a 0x28fc70284830caa) (w 0x17c42f981230cb2 0x2ae3d288eb01ba 0x2ac46b8d0d0b01 0x48c32c84831c0a)) (q (w 0x3742f885f30bee 0x23bc3d28a3f11d6 0x23ac2f389d28157 0xdcc42d40ab8156) (w 0x48e2f885f7152e 0x1f2227bc3810d31 0x235c091c1c30246 0x117c26946d98f4a)))))))) (q (q (q (q (q (q (q (w 0x17dc1b98a969383 0x14bc45e49d38be2 0xd3c2f885f70d1e 0xb4c46b86d90772) (w 0x1b6647780ab1082 0x106a51fc6bf1c21 0x28fc4774a9780f2 0x1b6646b86d91112)) (q (w 0x22243e4836d19b9 0x17c42fb81d1038a 0x184c6fb88e097fb 0x2ac2ed87a50c8a) (w 0x216a686c0ab0922 0x160428a868f1506 0x3434169863f1112 0x9dc2fb88bd17fa))) (q (q (w 0x21043d286d90be2 0x16aa31fc8ef0156 0xfb41ef85c917da 0x238403c8ba7152e) (w 0x17c42f986410c26 0x2ac2ed87a50bea 0x210436c863f0922 0xb4c1d9463f8156)) (q (w 0x17c4358818097db 0x135408787ea8303 0xee428a81f49a1b 0x17c42fb81d10afa) (w 0x22220fac6d90f4a 0x23cc2f981f518ce 0x7d6477837b0c7e 0x37de31f8e2111e5)))) (q (q (q (w 0x381608481130db5 0x38ec6fbcdf71111 0x7d43d286d91c13 0x17cc2fb8a0a83eb) (w 0x7d42a2863f11e6 0x7d636c87a51c12 0x21040fa82d31bed 0x14bc22d41f58156)) (q (w 0x18fe51f888888b7 0x1e9236cce371c61 0x1ac46ad4a3f9a1a 0x23cc36c869a9a1b) (w 0x28fc465863f1a1a 0x101a31fc8ef11ae 0xa1432046d980ba 0x2ff44f24a3f8c8a))) (q (q (w 0x1e9431f80ab117a 0x1acc366463f91de 0x17dc35886a48d9b 0x110c3224d0d8be6) (w 0x17ac0e183af0a3a 0x147605587a51146 0x110c6adc4490c81 0x14741dc82cf1b72)) (q (w 0x17ac34a838b0702 0x15642ae80ab1146 0x48c1da451d8c7e 0x23cc3d2851d0abb) (w 0xd3c31f85451a1a 0x17dc29785f10d1e 0x22f422d86bf1112 0x1e9228ec8d711de))))) (q (q (q (q (w 0x116c35f88890246 0x51405f81668247 0x1f240d480d5030e 0x1c44377885b13a6) (w 0xe0409183b9059e 0x7d405585eb0716 0x23cc2af85590f4a 0xd3c31f85451a1a)) (q (w 0x17dc29785f10d1e 0x157422d86bf1112 0x1afc1a788890a3a 0x22f4297845b0d1e) (w 0x235c47785f10bee 0x34a444441238f4a 0x116c35886bf11e6 0x1e940918873117a))) (q (q (w 0x1c42091c8d711de 0xc5433541878592 0x12bc34784c710b6 0x232c45e852f09da) (w 0x17d42f885f70246 0xcaa091c8d711de 0x18fa021c1150086 0x2cca0fac1231c5e)) (q (w 0xd3c347845b8a2a 0x17c42fb8e37076a 0x14763d28bfd0156 0x1a3c2aec51513cd) (w 0x21cc28e88891506 0x17dc0fa88cb1c2a 0x2ff405585f104ee 0x1e9409188ef117a)))) (q (q (q (w 0x2ae05585d910b6 0x48e23084650829 0xe0438841f587be 0x299c3f5451d8716) (w 0x4b41d585088bd7 0x9dc44485eb1196 0x17ae055869304f6 0x18fe47786bf1c3d)) (q (w 0x21cc1c389270fd5 0x17ae31f88890bd6 0x17ac46587671179 0x290a2f5c8ef0156) (w 0x17ac42d463f81ee 0x2c8c45e45eb91ae 0x1bbe18280ab1c1a 0x23cc46b818111dd))) (q (q (w 0xb4c71941818bd6 0xef22f5c18111e6 0x2ac1b38d571212 0x19421dec8ef060a) (w 0xd9c34786518a2a 0x17dc2f5888911de 0x17ae0c088f30be2 0x23fc1f683d311c1)) (q (w 0x153c2fa85f31396 0x17ac475818111e6 0x23fc47043d39082 0xf4c37783051aa2) (w 0xf4e0c088f30a9e 0xf4c439892f0fd5 0x259a1e9c85b11e6 0x15c4356446388c6)))))) (q (q (q (q (q (w 0x10dc2f985f706f6 0x15dc1e984cf0876 0x1abc47745eb8302 0x6fc1db82d311d6) (w 0x1a4c2678c030fd6 0x17ac42081810aee 0x2c9a2f5c3d31112 0x204c706866b095a)) (q (w 0x2ac2fa881f0bee 0x17ae42d85eb060a 0xf4c2f586cd11dd 0x222444d87ea8bd7) (w 0x216c6fe85eb10e6 0xdec2cf43d387a6 0x60471183b48b3f 0xf4c71488ca8bd7))) (q (q (w 0x21cc71b85ea8be3 0xfaa2f5c8890be2 0x5740ac84ef0066 0xf122f8c0ab0862) (w 0x3740d581c90776 0x25cc45e43bb8302 0x2ac1dd857d0a2a 0x2a0c1e243bb8302)) (q (w 0x9dc1dd877f03ca 0x2ac1e988cb01ba 0x3762f5837b10b6 0x17c21ddc3bd0bd5) (w 0x2b2c07989731a32 0x232c45e81810156 0x40c19443bd87a6 0xeec43980dd077a)))) (q (q (q (w 0x2b7438e40dd90b6 0xef409581271c5a 0xd3c1e988cb0156 0xa2c32340dd81ba) (w 0x37606e885a8777 0x1ab21dec1d319c1 0x3742a285f30bee 0x12bc27784e48bd7)) (q (w 0xf4c46580ab117a 0x23ca2f8c0dd0a8a 0x1fac1d485570bd6 0x3740c0827b04ee) (w 0x37cc35988ee84ef 0x4ac093871d0a8a 0x23cc21d8431086e 0x60406e87eb0aae))) (q (q (w 0x2ac2f8812d04ee 0x270a055c3d31196 0x338c47340dd8d62 0x60646987c511ca) (w 0x34ea13bc4ff1725 0x2c043dc427b86ce 0x8b21e9c7cf0f6e 0x10c612782530542)) (q (w 0x2e045c6803701fd 0x10ee0398252886f 0x23a22f5c6bb1a29 0x19b43e745f18c82) (w 0x17ce4b0891d06e6 0x17d61278da904a1 0xce22fbc28704a5 0x1afc1e5897b13ea))))) (q (q (q (q (w 0x1ac467146cd8156 0x1e7c3d587870f52 0x7e457d46ef8f22 0x1c760558305066a) (w 0x36223bfc0eb1349 0xf4c43180eb060a 0x2ac4258801111e 0x1e961b38cac87a7)) (q (w 0x1f261b386bf079d 0x1c323f5c2d3169d 0x1dfc43c48139aba 0x37743d5481f8f9e) (w 0x21da420c7910f52 0x171242dc8f91602 0x27641e448738482 0xe7c0fc827c9113))) (q (q (w 0x2ac19983350736 0x228e0118bb28667 0x9e011802704a5 0x1f2240fc81f0f55) (w 0x17f432c48bd83d2 0x1b365cb86cc9197 0x235e3c88b810f25 0x23862f086231629)) (q (w 0x28b46b783a11001 0x20044c748eb8156 0x17ea477c0ab0742 0xe2438648f38892) (w 0xd441da492786fe 0x274e34385aa934b 0x27d63f785370f59 0x237442a894511b5)))) (q (q (q (w 0x2c9e5d0885895bb 0x218442f8d4b10b9 0x20045c3888c969f 0x23625c3c0ab1096) (w 0x2d8a5cbc6b10d5e 0x1af44414ba18cde 0x15443f74bb38d76 0x300e1d08b6497fb)) (q (w 0xcc2656c6bf11b9 0x220a671c1fb03f2 0x223a686c6b30d62 0x1f6a656cd0d195a) (w 0x188c6fd4d158d66 0xe843544d198b2e 0xfd403484169a77 0x220c5c688549b13))) (q (q (w 0x1d6a6dcc8db10da 0x2bec0928df38252 0x272452d8a1703ee 0x1ea443b88f9060a) (w 0x34ea6fbc0ab10be 0x2184424884b0cda 0x37ee32f85a49a77 0x218442586b31a75)) (q (w 0x37f62f085a49a77 0x93a08cc1190651 0x369436d802b004a 0x215c68c885c9b4b) (w 0x7a455f4e0990c2 0x1eac41588dd111e 0xb4c3234e0d995a 0x60c0be83b49c23))))))) (q (q (q (q (q (q (w 0x60e706886082fb 0x21746fec5971bf9 0x385642b8e0d926a 0x9f21cec0ab0739) (w 0x2ac4bb427d8156 0x1dd6055877492ef 0x28421b0c0ab06c1 0x2ac5424a118156)) (q (w 0x2a660558a98950b 0x263a4c2c0ab1309 0x2ac587498f8156 0x271e05589c6961f) (w 0x2bea581c0ab1605 0x2ac4594afb8156 0x4605580109167 0xbba4bdc0ab12f5))) (q (q (w 0x2ac00b42ef8156 0x6e055801a802f 0x2f72453c0ab114d 0x2ac5fb4bdd8156) (w 0x2f9e0558be697ef 0xbc2540c0ab1501 0x2ac3ff42f18156 0x2f260558bc88fff)) (q (w 0x2aaa582c0ab1609 0x2ac1e14aab8156 0x11b6055846c8787 0x35ca556c0ab1559) (w 0x2ac6b74d738156 0x256605589589adf 0x36ea6b4c0ab1ad1 0x2ac5fd4dbb8156)))) (q (q (q (w 0x37c60558df097f7 0x283a500c0ab1401 0x2ac4ee4a0f8156 0x188416386468157) (w 0x4442742c78c82 0x385e4c1886c93bb 0x1c4270fc3250499 0x2abc4044e218706)) (q (w 0x38965728df09c47 0x1d6a56ecadd1105 0xe741e44e278036 0x6c00b89dc9c53) (w 0xf3c174839c93bb 0x18042d34e2d8792 0x7dc18e4e2f8412 0x7e47114e3183f6))) (q (q (w 0x640fd800f002a 0x25dc18389589c47 0xd9c60283210636 0x38ce5e4896c92ef) (w 0x38d6008801b0e91 0x38de1ce89590799 0x1acc716836b06b6 0x30143598e329c73)) (q (w 0x1fec4ac4e3386ce 0xe6c4ac47c98f92 0x2cba71ec3cf0792 0x38f41ad8b0f12b2) (w 0x391647786a8965f 0xc2c1a6873d0661 0x346a055c0ab04fa 0x5c713473d8bc6))))) (q (q (q (q (w 0x7343b14d1b8022 0x391e1fa84d69c4f 0x3892724c37319a5 0x21c0b14e258cda) (w 0x250e1b089429c97 0xed2726c20d13fd 0x83439e4e4f869e 0x31064c78c409ca3)) (q (w 0x394e0fc8a6f0669 0xe9c4c78a1112dd 0xd641b48e3692df 0x250a1acc6b91c5a) (w 0x2a2420d43698d62 0x25d609489749287 0x2a2617082ed04f9 0xd621e1ce230785))) (q (q (w 0x22121acc3a119c6 0x46c7234e239abe 0x38de6af88e68237 0x2aa723c8410f29) (w 0xe841e382dd05d2 0x39560d488768157 0x15c242dc85b10bd 0x395e4e18a2d08f6)) (q (w 0x20bc3d9877f1059 0x6c00b801c9cb3 0x6a442a4e5b8022 0x397e08787d69cbb) (w 0x1a32730c60716c1 0x3d43cc4e63938e 0x25a2732c78701c6 0x37cc43b4969860a)))) (q (q (q (w 0x23645cb891c9be7 0xc346a84b978cda 0x38d600b8e349ccf 0x35421cdc39b04f9) (w 0x199c4a64e69860a 0xaa4115494d9aa2 0x1e5446b87a89cd7 0x39b6060884e91af)) (q (w 0x39be4368b8111b5 0x39c60fb8b8d104d 0xe6a739c34d04f9 0x30143e4439b873e) (w 0x39d62f382628f93 0x8aa73bc9c713fd 0x39744364e798e0e 0x39ee4c689c69cbb))) (q (q (w 0x39f66af8a8f1b99 0x39fe35d84990b21 0x2532740c6190c85 0x17f46fd494d8bca) (w 0x316a6fdc91d0bce 0x110c20a4c5b961e 0x2a6416e8a849d07 0x205c2e24a859c7a)) (q (w 0x285c1998ade902f 0x36045414a99860a 0x2c09480fe9b03 0xc146c04e3d8182) (w 0x98e55b82629b03 0x170a55bc2091445 0x18b432c4e858c4e 0x271c34382e11d0f)))))) (q (q (q (q (q (w 0x17f42f385a69d13 0x1fec4ac88bc9d17 0x2a9e1b98aa69d1b 0xfaa511ca2304f9) (w 0x17e45a24e8f88a6 0x2b0c5114b458632 0x99415789c7183e 0x1fc3ad4a2384c2)) (q (w 0x1fcc2d34c1f810a 0x28441904e918b52 0xd9c58940eb81d6 0x288a749c32106be) (w 0x1fca4cac20d132a 0x1fce2d485a70072 0xc84183820704f9 0x10c0a44a238636))) (q (q (w 0x202407187b69d2b 0x149429a801a9d2f 0x3a6e16b876c9d33 0x3a763da836d1095) (w 0x2a1274fc2c9076d 0x39c44004a8583c6 0x21403f83dc9d43 0x12b42f389951d16)) (q (w 0x18bc6914ea3841a 0x3a9e2cb8e8a9d4b 0x1fca754c5030a81 0x38b2755ccd31586) (w 0x38b61b3897702aa 0x7840a480750ed9 0x2a241314ead8356 0x2534185891308ee)))) (q (q (q (w 0x1d7a131c2371aa2 0xb24740494d80fe 0x317e1ef8c5e9aa3 0xf62740c55119ad) (w 0xabc1244eaf951a 0x3ac610c832a8493 0x249a759c54f14ed 0x6dc0a24eb58da2)) (q (w 0x3ae609283349d6f 0x3aee0fb81f904b9 0xfe61fd83f91bb1 0x9f21fdc3ed19f5) (w 0x105216fc2eb05be 0xdf47104cfb8906 0xda629b83689bb3 0x1062055c66d0155))) (q (q (w 0x43c75b4e218926 0x7dc74588229d6f 0x3afe158897a9d7b 0xe72563c077158d) (w 0x3b0e3548ec18fee 0x1fdc1b681db1c51 0x1a9c23d89c28fef 0x84c1cd4e298cda)) (q (w 0x43c0d681449d8b 0xcc43698c8e9d8f 0x3b2e28189dc9d93 0x3b3658786271339) (w 0x33d2767cbf505e1 0x3b462e581f703fa 0x3b04587863118cd 0x270c2818e569da7))))) (q (q (q (q (w 0x170a72bcec11272 0x8347534ed58c62 0x2564500825c9d4f 0x165c3fd820d156e) (w 0xbdc75d8ecc9daf 0x3b661cd83309d9b 0xe6a76dc607129d 0x3b444114edd99be)) (q (w 0x8347554ed18bb6 0x9f45008ed49d57 0x280431985c29dab 0x19bc3388b6104fa) (w 0x9043aa4edf9002 0x224c18d833501be 0x181413e4893860a 0x35a432f8bd29dc3))) (q (q (w 0xabc32a4ee38d1e 0x3b9e31686529dcb 0x1f0a772c2bb1dc9 0xa3c2d34ee98386) (w 0x14ac3474eeb936e 0x8641fd4eed8cde 0x19c45e9827c87f7 0x17846424eef8cbe)) (q (w 0x3bc63188d6e990b 0x1fb2779c6371459 0x14fc3444ef58aa2 0x197c4db4ef78c0e) (w 0x11143a54ef98d12 0x3bf60f080b49df7 0xdda779ce291de5 0xa542d54eff8682)))) (q (q (q (w 0x1a5634a8644852b 0x249a780cb1114ed 0x249e1c283891aba 0x5da074c0e9143d) (w 0x143c25d450d8a1a 0x1a412840d181a2 0x143e20185c480d3 0x19da22bc03508ad)) (q (w 0xc14591467781da 0x2c8e2778de6943f 0x333a57ac30515e9 0x1ac45e34ccf89da) (w 0x1fae2ed87ea978f 0x3af21acc1e306b1 0x17345774d5d83fa 0x38762ea8e1c9bcf))) (q (q (w 0x394a373c7970dcd 0xc8c1e14e5383f6 0x2b1e2ee8ac68787 0x268a511cc051445) (w 0x9b471249a38646 0x1fde35987f69c4b 0x3b5a1fcc3d507f1 0x8946c84ebd8bc6)) (q (w 0x276e33189da9b23 0x98a055c6b30155 0x197c76f42638bca 0x27de5ce89f69daf) (w 0x3e4190853d1901 0xd9c3e44edf86e6 0x38961398e248f93 0xca2716c6b31c59)))))))))) (q (q (q (q (q (q (w 0x1e46ca4f0386f6 0x3c160fc89c69b2b 0x3c1e53b855f0fc9 0x3c2653b855f0f11) (w 0x1a3434886711dc1 0x3a2a1b0c3611dc3 0x198c19c4f0b841a 0x98c23b86d89e1b)) (q (w 0x190a131cdcd1abe 0x3bc44e346d98516 0x512787c9531292 0x9143104f118386) (w 0x72c0e88786848b 0x3c5649787e49e27 0x346278bc22111c5 0x32aa78ccb85056e))) (q (q (w 0xb243894f1b87e6 0x271c5114f1d859e 0x3c8631984069e3f 0x3c8e41d85d511a5) (w 0x3c9641d85db11b1 0x1fd263dc5df18f5 0xfec34e4ed19da2 0xfee2a789cb064e)) (q (w 0xfea1f5c44b07d5 0x34146424f27870e 0xdec34e4d058b2e 0x171c33386110672) (w 0x13541f681030b8a 0x1b9a794c54f1396 0x3c9c4e584d50092 0x95450e46e78a9e)))) (q (q (q (w 0x17f464286af1a32 0x271c5ad827c943b 0x3cae00d87de96b7 0x7f441586230b85) (w 0x15946ef4f2d83f2 0x3cbe32f868c9bbf 0x15fa73ec2bf1cf9 0x14e471a44138826)) (q (w 0x39452a4f318a4e 0x3cce1d08e2894ab 0x298279ac1ad0fc9 0x3b4c49c4a618a7a) (w 0x3ce601b84cc9e6f 0x25ee1e582e312f5 0x52a4edc54f13b5 0x22ac4944f3b80f2))) (q (q (w 0x10444e548ab8cda 0x1ec429e874e9253 0x3cf600c800f002a 0xdb41b082e50795) (w 0x3cfe03c814686c3 0x3d060fd81f90669 0x23727a1c23d04f9 0x108a7a2c6bb0d5e)) (q (w 0x16aa7a3c5230a66 0x3cfa7a4c60707c6 0xf3a72fc82d1cbe 0x1e4275fc3c91d7e) (w 0x9ac38c4e5f9cbe 0x1c66158827c84d7 0x269a410c2371041 0x14e472d49a78922))))) (q (q (q (q (w 0x26ec1da4f4b8a4e 0x30da4ddc1c31e22 0x30de1dc814b0586 0x28e27a6c2cf0a39) (w 0x1efa7a7c597041e 0x37327a8c52f0a6e 0x3adc3eb4e7d9cfa 0xda44558ef09ea7)) (q (w 0x212a1b4c52f0d62 0x61c1db4ef19ea6 0x26ec1bd835106a6 0x3c4408181c30672) (w 0xd441a98710830f 0xed47a683b89ea7 0x14062ac85009e9b 0x6ac3eb810f0289))) (q (q (w 0x2aa2acc6bf165e 0x272a7aace531da6 0x21544308d5f07da 0x3bc47298f550ab2) (w 0x15664248e5f099e 0x351e1a783b11a8d 0x1f5a2acc5590f21 0x397e2ac8e53925e)) (q (w 0x1ed429781c510a9 0x21840a28c911e6e 0x45442887f91cbe 0x213a2accef10ab2) (w 0x12447084e5f81ca 0xcac02584d89de3 0x15643c8404b823e 0x349c62589b0823f)))) (q (q (q (w 0x11dc00b84068ab3 0x28041f185c50b86 0x1984338866f0996 0x289a625c5e30b2e) (w 0x276432f866317e2 0x289e7158d5e93b3 0x10f400b801b07ad 0x1f925f8c3e907c6)) (q (w 0x7441da4e2b94ce 0x3d5e03c8dbe9eab 0x134a7acc04509b1 0x3c842e24f5b87aa) (w 0x2cfc1c584669e43 0x153c24281f11b6a 0x2ce427c8a5e88cf 0x1f5a2eec0790bba))) (q (q (w 0x43c26a4a5f94ce 0x2762588cb110fae 0xe045e749d9847a 0x298e1568a629ebb) (w 0x2772518c1151461 0x3d645af4f5f8a72 0x1aa438887b50a8a 0xdfc1c482cf06d2)) (q (w 0xee46df884906f6 0x213442c8acf076a 0xd3c358810f0cda 0x3cdc42581b712a6) (w 0xda63fc88510a5e 0x14bc1b48c5510b9 0x21843368851023e 0x279208fc7d71622)))))) (q (q (q (q (q (w 0x21542a883698372 0x3d6642e87d7023e 0x22ac6b78d711091 0xdec31186af0ff2) (w 0x2c444308f59170a 0x15c423a88e0970b 0x1abc66a8b850a4e 0x2144267811f1eb2)) (q (w 0x47e58888610cda 0xdda588c5271ebd 0xcc05743778686 0x1c0c2ac4035806a) (w 0x1d4c36845598e1a 0x15fc3708b888ea7 0x47c3c84b859b82 0x17e42418e10823f))) (q (q (w 0x3afa5c4c6890b2a 0x35c635f8af9161e 0x223c2afc55f0fb5 0x9427acc54502e2) (w 0xeda7afc2d500ee 0x250a7b0c38d0362 0x3d824a1c06300f6 0x5843eb81e71d36)) (q (w 0x265c6a683df1286 0x255c279885d0bb2 0x384078884f0482 0x213a4a1c861023e) (w 0x315c58684b307d2 0x19a4630811f09e6 0x47c2798943161a 0x212c4c88d709287)))) (q (q (q (w 0x14bc3fc811f1286 0x24b43eb494390aa 0x250e43089430206 0x3afa4cbce7d0661) (w 0x394c4244c618d7e 0x35324a1c94310c2 0x35c621e83db07ae 0x5c729c0110036)) (q (w 0x165453d891f093e 0x3a6e35d84f30a5e 0x215474d8a5f1321 0x250e08f894310c2) (w 0xadc5874a5f90a2 0x38a27b1c3cd079e 0x35142b84f659d82 0x352c35585270d0e))) (q (q (w 0x178468245718c56 0x17944ce4d058bfa 0x1e1424e8658933b 0xe7417885709ecf) (w 0xdac1ad87f9161e 0x2ad4267857706ce 0x189c13e45718cda 0x3b3c5fa8655101e)) (q (w 0x239c2fe85970bc2 0x21841b3882b023a 0x3b1676283c69ed3 0x1f6c2a8811d0fb5) (w 0x47478c8884823b 0x212c4458801138e 0x476445866d156a 0x16aa78cc2070631))))) (q (q (q (q (w 0xe745074c27984e 0x12c43354a0f86d6 0x7ec0fe843d1ed7 0x181414886589edb) (w 0x9bc1d4460588e2 0x283c4014f6f84da 0xf6c07e84ca9007 0x10f400d8011002e)) (q (w 0x3b227b8c60717e2 0x14f465f4f738736 0x37ec3378bf09eeb 0x3ac42e24dfb923a) (w 0x3de60f48e9a9eef 0x126473f847b0cb1 0x16ac49584ca9cff 0x2c3c1788e869257))) (q (q (w 0x18144de435b86b6 0x3352302c6291ade 0x352c4304d6f8aca 0xfcc20c4f7b8a5e) (w 0x19642f0848311a6 0x205413e862d0caa 0x1e7c03c8c270426 0x19bc29c8dd704e2)) (q (w 0x25842ef865f0cc6 0xd9c55a8ecf17ea 0x194a7bec5fd102a 0x2fc424c862d1536) (w 0x52a54dc6610996 0x70c03c8a9b01aa 0x24f441587ab16b6 0x366431e85f3127e)))) (q (w 0x19bc2fe8de31a96 0x198449d8d4906ce 0x3b8254dc52f123a 0x14e46eb4ee1961e) (w 0x34fc13e4f7f8a4e 0x197c3388ab71512 0x69fc5e70bfa 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1777731),(4,2435096330065307287556),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(19,468400752277233669),(22,7674638256168252850309),(26,7674732831760427630725),(30,8265100717857529208985),(33,391843405828792327),(37,51682885427207),(50,3837386660635610390535),(52,468400752277372935),(73,544759511306622050728527675525),(74,108313439240333),(77,1491011),(84,68010194893611054185111712),(85,5172640911275706999898107370815640),(104,117661972979867),(105,968373436022988947),(109,57181517045767),(110,1148557008301703358),(116,66497856775238581711151237),(117,6678505071188846551193),(140,47832917008403),(141,5838725127),(142,5192928284426505317276785068998711),(143,1139537711398584407),(145,57180980633668),(159,4169428084752600719385),(178,77380587521266241387331744),(180,9224371956933029240979),(184,76472860125378542650794137),(186,972894631594500229),(190,418870503634346005),(192,77379738772830982207438876),(193,76776124264632270153318424),(195,67129725908852548413880801820915474452),(197,102265387180181),(211,3468267126628559265811),(212,100617462030484),(248,2150168177918503742550628370685956),(249,626473224678613069076174864416),(250,108308875436111),(257,21103644531929143198807510734132527108),(258,160531650748420),(264,99517413433477),(267,810742502202318980),(270,2150190453584585897409895756611588),(276,10846928735012546469894),(277,10847144907794660253702),(278,10847144912193109417990),(289,819750800968704134),(290,311994441502579288907440308268),(291,1035923583082487942),(292,1035927981732978822),(299,126457663250599),(305,8892371092701952942242),(309,311992928758686608703401328670),(312,959370086871089305),(315,17614198003342906389431285462293594116),(317,1139514621720789020),(318,102266259734690),(330,1062973770028261549),(337,69825296998447),(338,9445881514501254799550),(339,13503521126143398363185),(355,7423673909982550660257605707481129),(367,837766848812695697),(375,869296994543485073),(376,1085473625552068770),(385,972895731106242695),(391,1148542163887808659),(392,837769598330101906),(409,869295345343234198),(420,77379554490087314904318097),(421,124258908332187),(426,3910984495092619116572),(428,9408852893623184072861),(429,5192923329041194462796328870584482),(432,5192923329040604099422627824926877),(436,508960090515300377),(443,7084401003601631346843),(444,9408969986663605567636),(456,69825297080351),(461,869299743725289634),(462,1148524020670759074),(477,4169432579004164341805),(478,436884902143926289),(480,631419243840446821342454792354),(481,1148557006153900192),(488,80273342496835),(489,58034084720797973142224924),(491,887298196832829572),(492,896305396087570564),(493,950348591616016516),(494,124804368744580),(496,178125984538628),(501,116562259910788),(503,6308945999),(508,262474421489161483201370275844),(509,70126220505421030774784055),(510,12027736550504854511622),(515,117661570228358),(516,126457663250566),(517,126458200121478),(521,472931293496344585),(527,9445881516150522241214),(529,119860996194508),(531,99516071190662),(532,15053020595190753755202),(534,923326993851793540),(536,727940178934492589958258294790),(537,932334193106534532),(539,626461740068109465145184551058),(540,986377388634980484),(541,3837138962656105013265),(542,119860593524899),(555,108313439338637),(557,995357646565941273),(561,2251609936497483573855380341899308),(563,1416249784221313703226889617849603408177283076),(564,69826572378191),(566,77380661294713593589498018),(587,972869339471618183),(597,131956429430928),(598,99517144965267),(604,7969862734086948462728),(605,981902380739747986),(624,67708074096648892068585638),(635,69826370871355),(640,572007736318550042),(644,104465887043734),(646,122608030015634),(647,8560329705973861367943),(654,14905541226988472623148),(684,21103644621069591108545038354844319784),(685,50033617788953),(686,121503618965536),(687,864760953819553856),(688,105785658223679725256687646),(696,633902378470253119276409692247),(719,1153061708312076351),(730,495453140528062505),(743,572019281996029983),(750,37222846541993165531313896024982233113),(757,1139543211976859805),(760,8854932610720404930640),(761,77380587593326032837394460),(762,10773366935950163247108),(763,3837197513300155637768),(765,200118431744044),(770,633902378470253115977607078050),(773,1017926228882333860),(775,1135039063399170220),(782,13503521126143398363182),(783,69823657410009289765077124),(784,13503584176538181550126),(795,1080995317645164718),(796,1144046262788145326),(797,1144045712428351662),(799,990910679572783237),(808,995365344221339735),(827,86321931657350),(828,1144052860663316666),(842,38387564205351728073662512),(869,1751936540138848260),(870,348491185126494597327568999548712610168982),(871,1769950938648330244),(872,1787965337157812228),(873,1153027620096827559),(874,1751958533056086060),(875,1823994134176776196),(876,4169459613796068098093),(877,1842008532686258180),(878,959366236768223379),(879,571992890830938160),(880,572010485097168925),(881,3350805),(882,3186967),(883,38552297428847093489716800440567480324),(885,1153060608666992819),(886,3350807),(887,684616419035545624),(888,3350811),(891,3350817),(894,3350821),(895,3186983),(897,3252519),(899,3350823),(900,1769972931565568044),(901,14352044320389790793794),(902,1783483730447679532),(903,14499618272979467206722),(904,1819512527466643500),(905,1842030525603495980),(907,468430990793433129),(908,860289795288826018),(909,3350847),(910,1148518522441531542),(912,3219781),(913,3252549),(914,3318085),(916,3252551),(917,3318087),(919,14794766178158820032578),(920,14942340130748496445506),(921,14610298737421724516418),(922,3187055),(923,38487470710792),(924,3219821),(925,549710667369995814319500083332),(926,127006747730084),(929,2555846082063747991168796903096350),(931,80273342496875),(932,756685010740740136),(933,4021795574921199894572),(935,116558031536260),(937,119989355976487256530763780),(938,864771401797632064),(941,138548264091780),(942,1143994578694602878),(943,1080944183911415920),(947,9335065929424987136153),(948,657604719426961424),(953,8301958157414907936913),(954,1040435979809554582),(959,1139511323186667673),(965,1153061705090981983),(971,548888),(972,684627416702812184),(978,1139543211641413813),(983,1071984270166646959),(989,9408852908469007302810),(990,100067639189659),(996,9335065917328211648672),(1000,508967238012510256),(1007,80273342496798),(1013,62129588150313),(1017,1044959372592316565),(1019,9408978994411341062297),(1021,106115422920873),(1023,9408924951217087725728),(1025,9445881522748665634978),(1026,963850593599782998),(1028,819735405523927094),(1029,116010624778388),(1031,1139538264241643693),(1033,262474118076966323544475885574),(1035,8560329705974331129990),(1037,6235720156976914792583),(1039,76776124413251055037677592),(1040,70126220951341721758015622),(1042,436899747228540953),(1044,1148557009979580604),(1050,1035908187637710950),(1056,106113073659928),(1063,98965845491844),(1069,1135013219036807222),(1074,999919528296767638),(1075,1008886589873487968),(1081,8560329705973257527431),(1086,113811198795911),(1092,9445602263832204402782),(1097,571986333525987219166452547648),(1099,7268841412844082880644),(1101,47833118335007),(1103,76171218831155811610493076),(1104,8560239617486827618436),(1105,468396903785209861),(1106,9445818464106941522125),(1107,1148541615004549255),(1109,1153061709319733421),(1111,99517144924307),(1113,9408663734191759048854),(1118,9335065917328211706009),(1125,9445872508952139923632),(1131,684628511516180504),(1136,140203907670214),(1141,77380661434355418943291456),(1143,1148522920622260288),(1145,200118431883308),(1149,292766964819165215),(1150,292766964819157021),(1151,6912983127),(1152,846776247090651269),(1153,69825297047583),(1154,7859069664260307075112),(1155,436896997308620825),(1156,869294245831483545),(1157,9408812373322977894598),(1158,463918594938707976),(1159,14647012062339038109705),(1160,69825498374175),(1161,1071984270166614182),(1162,391843406298685460),(1163,69826572509246),(1164,7859263343236157448361),(1165,1153061708313116883),(1166,1153060609606951132),(1167,1153060609002791125),(1168,66498963579883003948712076),(1169,1130524467246309524),(1170,77380587570808037050065044),(1171,262474118335261271873208705030),(1172,572010484829134857),(1173,4787208281858330549579496553808040),(1174,69824827088918),(1175,69824827285535),(1176,1148557009039884481),(1177,16175177908),(1178,15906275440),(1179,15906537584),(1180,1148557007965921468),(1181,8302025742199402438809),(1182,9445723850024745304104),(1183,990897479594410048),(1184,53199193175658590463164552),(1185,76776124638478873618284631),(1186,1148557007965921461),(1187,8117382627536096722968),(1188,9408979012007419617453),(1189,508967237945262128),(1190,72541784865505680842326128),(1191,1153061709319864508),(1192,69825297129527),(1193,1148557008301686972),(1194,75867068865325044331724948),(1195,10268876828),(1196,869296994543542434),(1197,954869236693827710),(1198,5132068656567198261872026636910624),(1199,100065827004470),(1200,1153060609002799292),(1201,139648245604478),(1202,131951664210032),(1203,262470492037476332793191841836),(1204,824258248953741447),(1205,117110606307475),(1206,9445818439365111021737),(1207,631407152995754114171500994708),(1208,9445872513898734166197),(1209,990910129817165977),(1210,855784545856987271),(1211,9408978994412616229012),(1212,9445872513899069612189),(1213,5192923322692747408753945948192913),(1214,98966583845013),(1215,10537345173),(1216,9335025395928627650713),(1217,103366375415956),(1218,105015844151461),(1219,9445881522746786488477),(1220,972895731106570390),(1221,572010484828921881),(1222,855784546259771542),(1223,1148522920622260386),(1224,810736453881167936),(1225,8892375584755768656008),(1226,1139538261221646472),(1227,76775645023116464361906342),(1228,1139534415481462938),(1229,77380587521269540660576461),(1230,77380587593335931797897385),(1231,1148557008301629628),(1232,689133764974657566),(1233,65289927250955013417255044),(1234,292768064599228445),(1235,572019281593294880),(1236,9445872482559699689625),(1237,88515048603696),(1238,972894631594459269),(1239,990910679573217485),(1240,69823350890534),(1241,1017933926738911410),(1242,83569393803297),(1243,8707908162161353261224),(1244,571992890025443359),(1245,453139857702033831045999304724),(1246,1153061709319880926),(1247,684616968858689560),(1248,51682885640271),(1249,1153061709319749822),(1250,32039854985043497856811012),(1251,1139514621721690274),(1252,100617461989524),(1253,69825498636358),(1254,1139538264241840292),(1255,62871706505693199774892168),(1256,106115020243117),(1257,9335070436322008604836),(1258,13825794191),(1259,1144046262788145329),(1260,75868618400834982125486167),(1261,9261089766205899415639),(1262,119860593524916),(1263,855784544716111896),(1264,1139534965237235890),(1265,127558515990565),(1266,62128917299232),(1267,62128917282848),(1268,9445818464106941382829),(1269,1148555905367113890),(1270,436896995362463769),(1271,83015275585544),(1272,508960090515300369),(1273,114905475416096),(1274,123709889429532),(1275,38387527302855831509803052),(1276,83015275585556),(1277,8892402629997260054577),(1278,126455917502535),(1279,103366375415972),(1280,1040433780048076967),(1281,508960088904769544),(1282,508960088904769561),(1283,103366375415981),(1284,508963939007643716),(1285,1148555359906676799),(1286,468412848717242393),(1287,9408979020801700765858),(1288,851279847053607069),(1289,756674562896945192),(1290,76773873933023405013319830),(1291,99517749108884),(1292,864744459064320025),(1293,105559626096665),(1294,1148557009375518889),(1295,959367338091946117),(1296,92368640614409),(1297,846776247426293908),(1298,864776896871931929),(1299,1040432130578694231),(1300,7895855029175781105673),(1301,247720521641435143),(1302,1153061709319880894),(1303,8855256872091256037399),(1304,100061396803607),(1305,17593863929861),(1306,972894631594008597),(1307,999917878962200726),(1308,1044959372659425413),(1309,22542136057878),(1310,10134151238),(1311,508967238012370989),(1312,8302007716801951219860),(1313,990910679572709509),(1314,9371909852130196578344),(1315,1126024165952250003),(1316,98962556330009),(1317,98962556837975),(1318,8523260544995784310824),(1319,8855139752659871146012),(1320,720660062952030231),(1321,864738961506361367),(1322,1139529467276009619),(1323,720660063086346249),(1324,76169411045732989051043988),(1325,99517748904069),(1326,127558517104804),(1327,9372085527155850346583),(1328,9445872506201683009693),(1329,8744265654875053228079),(1330,972895731307806868),(1331,69824827367455),(1332,9445818464106941358256),(1333,468400752277372953),(1334,508933148923707417),(1335,117658684162199),(1336,77380587521264590978752660),(1337,572013783363608601),(1338,1153060604975915181),(1339,69826572509278),(1340,117657945956485),(1341,9445746396616225054880),(1342,8302007728900404797638),(1343,972895730301067411),(1344,631417429234200762587020525716),(1345,106115557138606),(1346,77379554359464781218594973),(1347,468400752277356569),(1348,1085469776657326242),(1349,864738961506115607),(1350,109413689344135),(1351,1144046262788087982),(1352,72846082459332233862955144),(1353,1139534415213011140),(1354,7969808689242353901701),(1355,468418346275381273),(1356,1144014922813980820),(1357,633901773564549396597950447742),(1358,118209782243481),(1359,69520245214845787398537369),(1360,8597155632980245651604),(1361,1071983720075149383),(1362,972865490711134341),(1363,1139510222534189209),(1364,9445602264932722991264),(1365,9335137974922383736992),(1366,9335065917328345809041),(1367,1148524020133937318),(1368,1013431976379195542),(1369,124257968619629),(1370,1153060609606951100),(1371,1139538264241578153),(1372,1080990368634232943),(1373,1080981565830127687),(1374,1044962122310688903),(1375,77380587377131808972079252),(1376,7969952822025031950489),(1377,124807187701924),(1378,108308875313160),(1379,62126970707985),(1380,124806717800596),(1381,968391031027835033),(1382,9445881521095975510191),(1383,292766964819157017),(1384,1067447680156934276),(1385,8302021240249378193558),(1386,132506654916774),(1387,468418346275381265),(1388,1040432131183132807),(1389,1080963973643952151),(1390,1008927271266549824),(1391,9371810781190369230996),(1392,42540468498609103542788855944636022918),(1393,9298023808193663434908),(1394,131403921899695),(1395,9445881522744773197999),(1396,100617462079638),(1397,572019281995628561),(1398,9408852906269715611798),(1399,4685981960860727042096),(1400,1148555358832672879),(1401,1017928977191755954),(1402,100617461899397),(1403,77681785940487368946647176),(1404,9445602261084432236694),(1405,9408663735841026490518),(1406,9445872497403912102053),(1407,8855121781692070961176),(1408,1148524020133961878),(1409,77380661434328480908484770),(1410,9408924972108614082722),(1411,1080980468465541161),(1412,6494006103054195196039),(1413,104465887043719),(1414,9335065929974743187604),(1415,1139516821281816738),(1416,1139532216055480500),(1417,77380661434346623454363830),(1418,130857454854342),(1419,7969952822021810364549),(1420,77380661380303427791585442),(1421,9445818439364506919072),(1422,9445872506202152796324),(1423,963869838073323654),(1424,1080990366486749295),(1425,999917329071923353),(1426,824258248953725061),(1427,120954735648832),(1428,77380144799411771899838671),(1429,7859263343234412232836),(1430,544758907138954726934582444164),(1431,77380587377132908953485472),(1432,453139858071396603970599354503),(1433,508960090381361177),(1434,7047444454062500708488),(1435,103366241173637),(1436,508963939007627272),(1437,968389381894357087),(1438,14647012062339038109700),(1439,69825498669118),(1440,123314603042287727034376258),(1441,7822234725107067043972),(1442,9335043396581295685741),(1443,1130522268155822230),(1444,144131132672245765),(1445,436899747496984607),(1446,508942496047636512),(1447,120958359683184),(1448,571992890830749727),(1449,212945636025492529259076435972),(1450,34088551653395),(1451,1153060607593390268),(1452,617050326775963684),(1453,77380587498728999716487330),(1454,9335025395928627847325),(1455,14942159953224739758086),(1456,981897982156210240),(1457,1144034165945630846),(1458,1148557008100139198),(1459,572019282063188038),(1460,62129588469840),(1461,83416914683679627309809668),(1462,34088551702553),(1463,990910679573217301),(1464,8523227183),(1465,1148557009039663292),(1466,1148557009375576286),(1467,1148557009375445182),(1468,1139542110049312935),(1469,77077913330981370322133154),(1470,1135025315879510148),(1471,106115557138460),(1472,1139516820879220884),(1473,77380661380308928101482672),(1474,980486898419940586668159139869),(1475,7084351460706658451520),(1476,348491185633567224980462000901446343073833),(1477,9445881522748330090677),(1478,1139516820879220900),(1479,9445881489759759950000),(1480,1157525167309062198),(1481,17614157431096058850378155918396276740),(1482,141294760910912),(1483,9408979011457663238240),(1484,77380587498746592842129556),(1485,77380587498735597255950484),(1486,8523702366),(1487,69825297129531),(1488,9372085538152712339582),(1489,141295700803648),(1490,990910129817288852),(1491,468418346409599001),(1492,69825498570784),(1493,2435096331165020241924),(1494,108312969494662),(1495,468427692124020744),(1496,8523251546600273993878),(1497,1157564208629153856),(1498,631425591586592153365460287678),(1499,9298118379386046660742),(1500,8117535783463230546077),(1501,8191322758106854899847),(1502,972895727079120967),(1503,69825498570814),(1504,9371815281487770419216),(1505,30239120154649),(1506,623989487689483388551901184148),(1507,1148557009375469775),(1508,77078356138407532808282274),(1509,1148557009375428796),(1510,855784546460942375),(1511,14905446628855839596585),(1512,1139527815861141661),(1513,8892375605650314944687),(1514,1148557009375109293),(1515,981902380337037398),(1516,9445602263833748308143),(1517,1148548762098712766),(1518,77078356138423475190014114),(1519,999917329072046230),(1520,752158315127275528),(1521,21103644601263457654040081686669410348),(1522,1139540462862303419),(1523,9408924967160811716770),(1524,8781690634858913194150),(1525,959372835784401053),(1526,508942496182009897),(1527,3837386668332527419400),(1528,119861063303365),(1529,247715573772001288),(1530,1153060609002537147),(1531,633901773896662832675353378978),(1532,108308875231240),(1533,981897982156251301),(1534,138544975437911),(1535,119688342092277903713206338),(1536,121502545199136),(1537,1148557008100139191),(1538,12617949347),(1539,999917328870326343),(1540,999917328869679127),(1541,8523368657784918950023),(1542,959366236432547868),(1543,869294244891959444),(1544,1080983771162443888),(1545,7859209291242790887558),(1546,292764215570333727),(1547,7969952822025031950483),(1548,77380661420845722727334094),(1549,77380661434356521609445582),(1550,1144052860663341242),(1551,1135000025098764425),(1552,66498484090639526938181777),(1553,9445881522748665798861),(1554,9445872495206566863053),(1555,584376011005927966967250436260),(1556,963817602948472855),(1557,468427692124086289),(1558,468427692862636064),(1559,17593863946247),(1560,35737819144214),(1561,35737819144217),(1562,999917878962176071),(1563,4705937501956938335718928961183764),(1564,17614360195764928077432756407158063108),(1565,57181517520975),(1566,9408924972660920205478),(1567,436893149621911583),(1568,77075773310500540066898082),(1569,1148538315999994054),(1570,262471399174585426130516852764),(1571,62128917299292),(1572,53332622385169),(1573,5132071145447177492181350767468692),(1574,2545947935142031040518),(1575,104465885880343),(1576,76472859994752709356159124),(1577,9335178533710866424028),(1578,1139548160853287132),(1579,9335065929974743072916),(1580,294039193212828857576277033660397229572228),(1581,42540427909024748703827352296633925776),(1582,69521536635570077949935753),(1583,127554355568709),(1584,76472860116356498109776032),(1585,8191327264458147291289),(1586,114905475432480),(1587,1148557009173881022),(1588,126458804101254),(1589,572019281996005438),(1590,7969754636150751002757),(1591,51682885427231),(1592,15436415081),(1593,972865490711117959),(1594,1067415241073754160),(1595,990912328840544404),(1596,1085495068713197741),(1597,16107503721),(1598,1153060607123431581),(1599,76472675617387814239641748),(1600,76472675617387814373859476),(1601,436896997979987999),(1602,132506990731428),(1603,117110136520837),(1604,117110270763141),(1605,972895731307823254),(1606,7859128219301800099880),(1607,8486358058452854882472),(1608,1148557007496159389),(1609,1076457625304793192),(1610,57430728741758966143418408),(1611,51682885427225),(1612,9445818463007428714545),(1613,1013430876867567764),(1614,508963937061117969),(1615,121510263562405),(1616,9445872506202488479932),(1617,14965989398),(1618,100617462063261),(1619,7969961830873688367239),(1620,77380144799411771630887057),(1621,47833453879321),(1622,1157564200911634496),(1623,137454457340082),(1624,628941248031101359237451366550),(1625,990910679573217413),(1626,887312492832915590),(1627,77380587633858427806245010),(1628,436884899660742676),(1629,972894631594926228),(1630,77380144857966262831538351),(1631,9445872513898734166173),(1632,990910679572709523),(1633,7584096323),(1634,72846488539946319787458735),(1635,77077913344508114605703313),(1636,6510272579),(1637,1148557009174118590),(1638,9408879927867479834831),(1639,1139534415213011077),(1640,633901772974199541394918645908),(1641,103366241099924),(1642,9445881521099398504670),(1643,436900847075991583),(1644,51682885427219),(1645,436900847075713049),(1646,9335178530960543547549),(1647,9334921796642577686697),(1648,292768063391268881),(1649,12752183459),(1650,122602056712224),(1651,69822679605273),(1652,572019281995767863),(1653,8302007727800557535380),(1654,999917878962176135),(1655,8191327264457945718919),(1656,436884901674221599),(1657,9445872513898734166189),(1658,1139543212446990500),(1659,8560307180278941778052),(1660,2804215883863232135172),(1661,114905944997956),(1662,9445746396616224137297),(1663,17593863946257),(1664,572013781887410217),(1665,8560329682331811217544),(1666,9335137995813507465384),(1667,77380144848956864553558185),(1668,1139534415213011092),(1669,8191322758109539254407),(1670,1157565308946088000),(1671,1153061706366836926),(1672,9445881522748665610415),(1673,1139528917520195737),(1674,1157565308945825822),(1675,88517196365916),(1676,140203907670182),(1677,138553096519884),(1678,9335178524913699397813),(1679,549710667370013849059780083844),(1680,1153060608667254995),(1681,1148557009174143198),(1682,69822679605270),(1683,69823350890518),(1684,572004985794387993),(1685,508967238012248081),(1686,1135039063399170237),(1687,999919528296767623),(1688,4169459613797343305769),(1689,69826370871351),(1690,62871706577752443885592712),(1691,72845344589573134576918664),(1692,56628540153878),(1693,9335052399378812108854),(1694,436884902144081949),(1695,77380587638373575728373922),(1696,9445881521098123239623),(1697,69521425955105635693084806),(1698,633902378027517763353822347440),(1699,5132068666238604818779713179197473),(1700,1139543211977179324),(1701,140204713058524),(1702,9335065929974743187652),(1703,1148557009039925461),(1704,4685981960860726730799),(1705,959366238378950809),(1706,1144037465621381325),(1707,9335011874132817518745),(1708,9445872508951737106596),(1709,4169459613798215843917),(1710,139099563647088),(1711,127006882062505),(1712,100617462005910),(1713,548905),(1714,47833453682713),(1715,9335137998564367016093),(1716,76473265944715673285705885),(1717,981897982155882520),(1718,16108011625),(1719,77380661420846272550281435),(1720,42041399448665933088354105327849881732),(1721,77380587633858430155210914),(1722,792726454291046533),(1723,53332622434321),(1724,9408852905718818726041),(1725,131957436235919),(1726,69825498636310),(1727,1153060606586691772),(1728,869298644213735593),(1729,572010485164277791),(1730,117110136447123),(1731,968374537145360519),(1732,468422194566078471),(1733,56630687506451),(1734,33539064520742),(1735,1139516820879220905),(1736,468430989786751023),(1737,60480119693399),(1738,391843406902665236),(1739,1148557008368713906),(1740,9445872508950931742893),(1741,51682885181459),(1742,8560113501852780404871),(1743,9371914347487110922366),(1744,954862087519248519),(1745,6912925718),(1746,8295763045718387087059775989792774),(1747,13503584176538181550119),(1748,160531986292740),(1749,7969961813278951940243),(1750,8301994206003069091976),(1751,139652338819167),(1752,279807698175863479713256800322),(1753,999917878961578119),(1754,69826371084375),(1755,69824827088921),(1756,1008896482927444022),(1757,1013429776952729733),(1758,1153060609606779053),(1759,391848903789715464),(1760,53332622811168),(1761,8560113505701406646407),(1762,252559716987521837668862312452),(1763,12876304794493026664514),(1764,262463237744553761983627837444),(1765,1071983720075174054),(1766,130857387352233),(1767,6494015113553259995281),(1768,138548129570897),(1769,8892402627796626940069),(1770,572017632325853246),(1771,1008926177124515936),(1772,14905446628856175190060),(1773,122105418783588137889505312),(1774,9408978994412616089624),(1775,9408852910117267636248),(1776,999917878961954963),(1777,1153060608667254963),(1778,77379554481079565961142425),(1779,572019282331623472),(1780,864795044384989340),(1781,8560329705974398238855),(1782,8560329705974398263431),(1783,119687567288493311217205314),(1784,77078245444448234050519202),(1785,9297848146915528572982),(1786,8117526774614708363397),(1787,1134988478413979672),(1788,8781690634857772146857),(1789,77380587593326034985533609),(1790,132506990731460),(1791,1071983720075411495),(1792,7969952809929397239961),(1793,8191327264456335212694),(1794,15089828501747556081668),(1795,71939609680746622754275463),(1796,810739200848429158),(1797,972865490711109768),(1798,127006747820144),(1799,56629010030633),(1800,4169450606598088564777),(1801,468427692728123400),(1802,107764220035174),(1803,8264988121267559989302),(1804,8486358058453056209064),(1805,69825901371479),(1806,463901001410486280),(1807,31434395847458016482066455),(1808,468427692258238472),(1809,7305775444934093750336),(1810,9408979010355669123247),(1811,5756032705080064180249),(1812,1153061709319626942),(1813,1008876141962518593),(1814,631425892600390787729026465945),(1815,1085495068713132201),(1816,12148039828),(1817,9408979020801700700329),(1818,981897982156013608),(1819,9371837802787327950950),(1820,9408978994411810865312),(1821,436884902143983641),(1822,7822243731756700311687),(1823,62870046285209169761992837),(1824,122603130593312),(1825,100616454529047),(1826,77380661420835823968157760),(1827,83571339952152),(1828,1139510222869733524),(1829,7969754636150751002769),(1830,103366375415977),(1831,103908211408928),(1832,127006747828393),(1833,626465669999509052758725066886),(1834,1135006623242289206),(1835,633902378470176558632500953250),(1836,9334809190150695092252),(1837,981897982155915292),(1838,1008899235196436534),(1839,7859123709654858776708),(1840,9335119974269313351744),(1841,77380587633858429484122274),(1842,6678405983748827086872),(1843,1040432130579153043),(1844,1040432131384615062),(1845,10847144917140509089798),(1846,810730956054904964),(1847,8265010639265696841782),(1848,106115154485411),(1849,619027450555899340452879679642),(1850,1085464278562291848),(1851,9334876759546322518178),(1852,15089896044747857125382),(1853,626455090828527632095919751318),(1854,9372026980361433440425),(1855,5192923329041194539364670300881056),(1856,436899747228819487),(1857,468425493705179204),(1858,8892375605650314879142),(1859,77380144848943670346776751),(1860,42540427911500931567403969048862859426),(1861,1139543212043870372),(1862,76472859994752709825937561),(1863,121510263562372),(1864,1044959372592316548),(1865,633902378470167533840254664852),(1866,3209981184398831304711),(1867,55012803184930330922893340),(1868,1013431426018943123),(1869,9335137992516583030937),(1870,1139514621653680156),(1871,508942496181903392),(1872,100617461981248),(1873,1139543209023971481),(1874,9408979015306290381007),(1875,1139543212379513001),(1876,8265145769249046364316),(1877,1044951674400448681),(1878,8301845569623447248918),(1879,7342628397935618048132),(1880,11207630870),(1881,572019281996030039),(1882,2150098845719631791801134055735300),(1883,391848903789715476),(1884,824256599484997779),(1885,127555161366691),(1886,9335092938925975871650),(1887,77380587498735597725696160),(1888,1148557006153965730),(1889,77380661434362018630475938),(1890,633883637721711136570246209698),(1891,391830211957825556),(1892,633894820470041541673359917224),(1893,1004424226764587188),(1894,633901773564580931691752169641),(1895,77380587593311189900599458),(1896,139099496538217),(1897,9408979015304142626978),(1898,631419546256495266526410383522),(1899,5132071145749814730407088525484096),(1900,7121267469051774681250),(1901,1153061709319610556),(1902,76471679394125893476884642),(1903,139102516584605),(1904,77380587593326033643094178),(1905,344405803104585886079212463322358718152861),(1906,9445818463007429484711),(1907,77380144848956864553672879),(1908,8264843959344669401113),(1909,8707908162161353302184),(1910,1139540462795194525),(1911,626473528865958842727098843298),(1912,4169450606599229415465),(1913,77380661434356521609183406),(1914,1080925489730412631),(1915,1153060609606656157),(1916,633901773380113484906470146216),(1917,4021795576570601553964),(1918,68009751991577410062631048),(1919,7084410015749225414812),(1920,810717759499198551),(1921,12818243606),(1922,1139514621721690279),(1923,8264713364303875145815),(1924,5608382217689699639320),(1925,1139543212043968681),(1926,1130507972356915350),(1927,5192928284427944672288918715408546),(1928,292749920375586836),(1929,702645111263600673),(1930,1008876141962518583),(1931,8855473044871222468647),(1932,846776247694762153),(1933,56630687752217),(1934,15089945617330784911409),(1935,9334867748498441519252),(1936,591805464999363113123002499206),(1937,1035951070872674400),(1938,1080987067146379360),(1939,70126220505421030774808631),(1940,70126220757660545743331415),(1941,8043708269819782529054),(1942,1085495069048594558),(1943,1153060608063275196),(1944,9335047913926496157736),(1945,9445881522746383933623),(1946,1008859095303954457),(1947,9408979015305954599074),(1948,8117540287062857785477),(1949,22542136057876),(1950,139103053307932),(1951,22541666271252),(1952,12282257558),(1953,8523233532201361793186),(1954,1157564208629399648),(1955,1139534415615656142),(1956,1139534964834541732),(1957,9335047913926496059420),(1958,122106193763037305243140128),(1959,1044962121438535813),(1960,139103322218524),(1961,14905446628856040898589),(1962,436884902144081945),(1963,391848904460853273),(1964,5152358504997597583678662591045696),(1965,6308945987),(1966,122106193731489567728869417),(1967,508963935249285137),(1968,571992890025435165),(1969,77380587377129060528570528),(1970,9445881522746383933602),(1971,5192925804921346946633961932046352),(1972,42540448223627140237254426725351612447),(1973,1126024166355148978),(1974,1126017018657079459),(1975,105565935550637),(1976,5132036479801457706109681142038680),(1977,5192866369290506499891122285117602),(1978,9445872513898264404125),(1979,8560329705973256478742),(1980,9335137992516583301273),(1981,9335137992516583194750),(1982,42540427911501838446173065959304781865),(1983,9335061429123894853728)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2611933,get4 s2611933 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2611933 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x33fa1d1c3a30549 0xd9c18c41c18382 0x37ea7c0c1f703f6 0x14bc6ae891d1a7e) (w 0x38a47bf8adc9bf7 0x220c46e88151d82 0x15944538e529f07 0x181c29784f302e2)) (q (w 0x27f465541719a9e 0x391c3fc8d3b1e6e 0x3dc42b283ad0d26 0x25146488d4f02e2) (w 0x26041bb4d3b8a5e 0x254c25887bb1276 0x21721bbc4f30a5e 0x2606297866f1a3a))) (q (q (w 0xd9c32f86611255 0x181c650868906d6 0x14bc4c08c1117e2 0x13cc0f48a7a9303) (w 0xe8e31a83a29ca7 0x25141d187f9161d 0x3bfa7c2c52f12a6 0x11cc687891b1276)) (q (w 0x13cc53d858b03ba 0xd9c42e4eff8ad6 0x133c55d8caa9f0f 0x19846688b9a9577) (w 0x1722668c52f0d1a 0x8fe319823f0806 0x238c55d8f7310e9 0x3ec0738433047e)))) (q (q (q (w 0x19c413e885d19a2 0x1a3479786090cc6 0x208c3d38f871942 0x218255dc52f1ca6) (w 0x18442d94cd186ce 0xe7442b89fd0d56 0x251445587f91e6e 0x35b47b68f369ca7)) (q (w 0x181c7b885651ca6 0x353c648894502e2 0xc620b8c52f0cda 0xd9c4b8820d0cc6) (w 0x39140878ca29ca7 0x22ac33688630fb6 0xddc77f8c109947 0x3dce29788ab12a6))) (q (q (w 0x35327c4c0c101f9 0x3284346859d0cc2 0x15ac7304f8b8a5e 0x34846a64e619a9e) (w 0x34862978bf11ee2 0x3bdc00b843d07b5 0x353452a863f0cc2 0x34862978bf11a42)) (q (w 0x51a555c1e91555 0x15ac7524ef781aa 0x36666cc8b5a9d4b 0x133c6d78f690fe1) (w 0x3e367a98dda9ed3 0x122c7c7c5190b01 0xb1616283b69f23 0x26927c6cf8d0706))))) (q (q (q (q (w 0x18f408e49a58702 0x7143d8411d8ae2 0xe2c1624f938f1a 0x20c42b88846858b) (w 0x25841b3882c9f2b 0x3e660d987d49f2f 0x153c7cb85150afa 0x20c453087b31f2a)) (q (w 0x33444b04a618bfa 0x24fe31e893f1a96 0x3e56425857110c1 0x20045b0860510c5) (w 0x4762b8811d129e 0x2e345ec821304f9 0xd9c43c8bf51d9e 0x474447882b1ed2))) (q (q (w 0x149c29c8f950bfa 0x27f467d411d927e 0x24ac17883df0cb2 0xd9c1b58d050ff2) (w 0x198432f89610bfa 0x2fc249fc91d0ce2 0xb9c2658659093a 0x7243ca877101e6)) (q (w 0x124c3b84cfb944a 0x15fc241865905ce 0x31f46cc827b19f6 0x184449f88011096) (w 0x2584330866f0d2e 0x4742a785fd123a 0x1fe41ad89dc927f 0x309c3fc435b86ce)))) (q (q (q (w 0x184432c8ecf03ee 0x2ad432f86630d2e 0x14e429385fd06b6 0x1ee40d987da99f7) (w 0x15ec2418cfb1ed3 0x24fc28a853d0afa 0x29842ef811d0a9e 0x2c7418b84ca823b)) (q (w 0xb0c1688f66862f 0xc5c5f8862d0772 0x20ac6cc85f30396 0x17f431e893d10c2) (w 0x247433786611a96 0x19622f9c961069e 0x24f61dc82c318ca 0x341449fc8ff10ad))) (q (q (w 0x29862f9854f12c2 0x24f4632c1cb0f59 0x153c53386970c22 0xd3c2f98a6118fa) (w 0x35122f9c5fd12c2 0xee41da82c306f6 0x17f443089dd0c52 0x167c49e4a61869e)) (q (w 0x10f44e3862b076a 0x167e1a785fd16c6 0x18b4314882b138d 0xb0c4f98658927b) (w 0x167c49e89f38772 0x149c28a85fd14c2 0x167e2f9834f0a72 0x14f449ec1bf18c9)))))) (q (q (q (q (q (w 0x151c245896694c3 0xd4c1a8857d0b02 0x18b445888f113e6 0x1174109827d053e) (w 0x1f3c5b18861184e 0x253c32f86631056 0x29842cf8ab517ea 0x149c29e85150bfa)) (q (w 0x15f22cfc5f30a72 0x14f42cf893d0a9e 0x47608e85f30a2a 0x47441d8f7d10a9) (w 0x17ce44d87e48b3f 0x3dfc40a860510da 0x17f431e8b97129e 0x27ce08e859f1106))) (q (q (w 0x220a530c2e704f9 0x27cc46e859f1c56 0x15443ed411d823a 0x25ee0f2897a8b3f) (w 0x1fb24f9c1c51229 0x2e5e43a8b63925e 0x190a632cc7d0f95 0x1d2c4b38cfb855a)) (q (w 0x3196632885c9a8b 0x366608e8f871115 0x154452583670fb5 0x3a7613d8e9c9ecf) (w 0x36666cc8f6713c9 0x6cc3ed83670fad 0xf744e94f679d3a 0x5c0088bf10036)))) (q (q (q (w 0x1fc24e9c5390a4e 0x36627bec7cf0366 0x38a47984d999ece 0x20c44238ec11272) (w 0x15146234f678fea 0x324c3554c478a2a 0x311c3e98ec10796 0x1a344a785f90366)) (q (w 0x3d92623c1ab0cda 0x14f46238f4b1e7a 0x222a623c66d0d1a 0x47426788231cae) (w 0x1f4c72b4c939b32 0x14542be8551099e 0x395e6cc866d0d1a 0x145472b859f0af9))) (q (q (w 0x395e6cc866d0d1a 0x3d9c64985db188d 0x395c7b48e571b32 0x3664336868d0a7a) (w 0x324e2a889e4988f 0x2b1272bc8f70fe2 0x31f47be4f4b8922 0x4746238e5710c2)) (q (w 0x106c6ff8da4988f 0x2214368859700e2 0xfb41f983f50c22 0x134c6d887330852) (w 0x15ec28c851708d2 0x153c66c888710f6 0x37fe4f2884290f7 0x124c3c04e578a9e))))) (q (q (q (q (w 0x145434d837b12f6 0x25ee411857d0afe 0x3545c08a2f0291 0x2174517c0791e76) (w 0x395c2a7897b0f4e 0x279408e8c471b32 0xcc24bdcc470a9e 0x153c4444e578482)) (q (w 0x25ec6238d990356 0x25ee60287f89113 0x31f43dc849110f5 0x22144ec88631096) (w 0x18243388a7704fa 0x20042a786910d1a 0x20c444586510bb6 0x4746238d991112))) (q (q (w 0x259c1bf87ec90f7 0x15fc6e08517090a 0xee41da82cb0afa 0x31f44e387cb053e) (w 0x22a41a7887b10ba 0x474421882311d2 0x2172444c11d1dea 0x22240e587cb130e)) (q (w 0x222608e887b11ee 0x1cc24c3c3870769 0x37044ecc6e11752 0xee41da82cb0a3a) (w 0x31f43e58c478a9e 0x23a4454834f10ba 0x72c6324d999086 0x4744448d991ecf)))) (q (q (q (w 0x15443ea488990f6 0x2d3444489e51b33 0x2226444834f10f6 0x3da63d98c7d1059) (w 0x1eb27bec1bf0fad 0x72c0df8f7d18fa 0x1fb2444c87b1112 0x19b434685151d02)) (q (w 0x40c4ed4f7d91ee 0x1a344a888751afa 0x3df42a7857d0a2a 0x3d9c43d811d1112) (w 0x279a7b3c11d10f6 0x14f43d98f7d8396 0x211c336868d0a2a 0x190c3c5857c9f0f))) (q (q (w 0x253c34685f90a2a 0x123c6a2478b8cda 0x15f42c0854d0a8e 0x258c5cc8f958a2a) (w 0xcf43f5835310c2 0x1e5c169837b0f16 0x17e47784f9b8272 0x1f3c29e8ef18d22)) (q (w 0xb4c1bd878b1f36 0x27cc156826a9f37 0x2e642fc80d50c86 0xd4c4308f950d22) (w 0x1eac458833d0fd6 0x1e2c5a68c931f36 0x9ae16983b706f6 0x9ac3e78c7d10c1))))))) (q (q (q (q (q (q (w 0xb4c1db837b0f16 0x3bc429e87ac84d7 0x3e1c13581bf0396 0x31ec7b3888910f6) (w 0x72c7b4426b823a 0x8fc71a478b934e 0x2e645ad866f191a 0x27ce2cb87f50d1a)) (q (w 0x1e2c32885db1de1 0x21ec4448f6704d6 0x194607984ca84d7 0x1f923c5c34f0771) (w 0xb4c3c5887b8362 0x4747c1883b11b2 0x31f442a478b84d6 0x9ac3c588898f86))) (q (q (w 0x17e42f48ef88f17 0x2152649c5af1bce 0x1f92778c26b06ce 0x1e2c1a783b3071a) (w 0x2364778888305a6 0x1e2e135883b023a 0x1a9c1bd887b076d 0xb4c33686430c22)) (q (w 0x2364792883b1f06 0x1f0c4a785f9023a 0x2374336868d0a7a 0x39ba43dc26b0f16) (w 0x3be60798ef19e2a 0x9341cd8c4f0289 0x7fc10980d51e6a 0x3c544368db91cde)))) (q (q (q (w 0x215477c879f102a 0x3b146dc4c4f9106 0x313c1618f1510da 0x3c9441d881510aa) (w 0x220c43d878b023a 0x476135888904d6 0x5ec280848d12cd 0x385a0bdc35306a2)) (q (w 0x38ac43d450181e6 0x376208ec26b023a 0x9ae1dc83b5059e 0x2ea44948b4903e1) (w 0x1e2e3708dc10afe 0x133c3578847148a 0x21ee0e5883f1066 0xd3c7a98a630d1d))) (q (q (w 0x24a60e583b91c76 0x3640a580210309 0x6162478f8e8043 0x45e26a81170ea5) (w 0x1e2a3a9cdc70a3d 0x562531c54f038a 0x298c3d34c4f80f6 0x1b6a6e3c8e91746)) (q (w 0x12e66c8f5b0096 0x385e24785190af5 0x2212036c06d1691 0x2e744784b49823e) (w 0x3be63f588e89d8b 0x2f8a78ace0509ad 0x2ea41a982c50dc2 0x2f8e0e5854f188e))))) (q (q (q (q (w 0x23fc01382cb13ed 0x15fc5d48f3b08ce 0x153c26a810903a2 0xd4c16583b888cf) (w 0x1acc52289e4988f 0x20c435e8843099e 0x20b2792c577023a 0x212a7b3c7b31dbe)) (q (w 0x3da62bb811d0d7a 0x13527c1ce1b1745 0x12c038824f064a 0x271a7c3c54f07f6) (w 0x3e1c5c8889317a6 0x165c64281ff042a 0x3da47c188850bc2 0x17f479286e10852))) (q (q (w 0x1af44438801172a 0x47431e8ba31752 0xb9c6b448938aee 0x178464286571ba6) (w 0x124c47f8771110a 0x1ee46228db50c22 0x20045ca85fd1126 0x14545d486bd110e)) (q (w 0x153c2bf84830afa 0x15dc08e863d1746 0x31142ad87da9127 0x15fc449879514c6) (w 0x221c2a78ba90afa 0x18f435e8b951746 0x2e5a449c577023a 0x2e8c445885d1aae)))) (q (q (q (w 0x1c41f04a6393ca 0x280e2488a03082a 0xb1c31082670e95 0x1c7c3a88a0307e6) (w 0x36c42f7870b0e1e 0x153c5d182c78922 0x153409c87970a8e 0x12446e34a6394c6)) (q (w 0x298e5318f5b0afe 0x2e8c163cd63058d 0x355e2a7854d0a8e 0x27945d14a6394c6) (w 0x2d8c3ba8b909ed3 0x77c076819d011e 0x1f2c2bb86930d8e 0x1e9c517811e8eeb))) (q (q (w 0x1e04471836d0eea 0x124424988ff0f96 0xdec34986c70a2a 0x311426a8103167e) (w 0x15f47b48b9d1752 0x3c944498a630afe 0x355c7ad8577023a 0x1dd67928577023a)) (q (w 0x15442678d151b5d 0x15dc08e87751b82 0x3e643bacf250bbe 0x6cc3f648939ece) (w 0x3b7c42e4a2f8d7a 0x28be35e8a2f0f96 0x385c28b83ef058d 0x2182531c4910af6)))))) (q (q (q (q (q (w 0x2d8e53187cf1dbe 0x2ce46d283250d35 0x1354214804b00e2 0x3cc3eb404b88d2) (w 0xf8459c806302b2 0x40c02581210006 0x1ba450183f509aa 0x145c385872f0e3e)) (q (w 0x1e5c0d58e170366 0x15ec3598ec50272 0x942025c4690922 0x1b3c3848071059a) (w 0x1bd47af81d48dd3 0x3364192838f0dd2 0x295a374c19f0f2e 0xf84384cb3912ae))) (q (q (w 0x1c8437281210006 0x6ac0ea86f50de6 0xe0cf81030272 0x16ac2d685970bd1) (w 0x94c1ef85f903fe 0xb5403b8ad70c8e 0x1b964ab815883ab 0x6ac3a984470e11)) (q (w 0x11a426a81030f2e 0x1acc76284910af6 0x1ba400146f38272 0x108459f8db5055a) (w 0x13541fa81d50de6 0x12445b1804b09a6 0x4e43ba8ec5145e 0x47435e86b31126)))) (q (q (q (w 0x133c6d740038aee 0x15dc08e86b30006 0x212c07981588007 0x12e0d5841b00c6) (w 0x3ca4431832507f5 0x12c208824f0432 0x32142d281ff07be 0x221408185e10b2e)) (q (w 0x2e8c26988ff09aa 0x47444585fd1116 0xc44987750aee 0x40c52983d28097) (w 0x1b1c3498a6309aa 0x15dc08e804b0c7a 0xc2cf80031126 0x2fac64b88748007))) (q (q (w 0x1f2c47f88e3023e 0x2e8c6e387a70a9e 0x47435e8003172a 0x325c417404b8aee) (w 0x1ecc41e811f17d6 0x1e3c52281c5027e 0x6cc3c441d5899e 0x3e408f43d3838a)) (q (w 0x1f3c09f85dd11ce 0x14542bb84cf0f56 0x337209fc4910af6 0x198426685c10b3a) (w 0x1a5c5ae80f90c22 0x1e841b68597023e 0x3e445043f58f0e 0xfee3e285e90c7e))))) (q (q (q (q (w 0x47c07c85090f6d 0x1d4c59f837b07f6 0x4541ef8447098a 0x40c1fa8a970bba) (w 0x29dc26984d507da 0x15ec28a813f08d2 0x75424886bd1d8a 0x133c27c811d0d66)) (q (w 0x3bdc2ee413f8aee 0x1e4502853d09a2 0x4fc2a787ab0f9e 0x12c66181d507a6) (w 0xc3ba811d0d66 0x2e42025c577099e 0x262c40783731dc6 0x22142f08597023e))) (q (q (w 0x222c2a785fd11fe 0x14f43ca88011746 0xfcc07c8b48827f 0x14f409f8a050bba) (w 0x12c4188795144a 0x15dc08e84cf0006 0x1af442140038eea 0x1af463d404b9062)) (q (w 0x20c209fc577023a 0xe001813f0bbe 0x7fc42e89651391 0x403888ff0862) (w 0x1cc43998705022e 0x352c43a884311d2 0x4fe2a881390f2e 0xe347b082a70d39)))) (q (q (q (w 0x32120eac84711fe 0x1c4473843103fe 0x40ea8be311fe 0x1ccc3828757022e) (w 0x1b1c76285fd0e62 0x145428b8485027e 0x226c7408c8313ca 0x1e5c1d685770aa2)) (q (w 0x1fb2000cf910272 0x1fc208bc9e51a96 0x45c76287d517c6 0x3e4409c87970006) (w 0x1f5416387ec822f 0x15342a78f911a96 0x45c6d781170a8e 0x1abc3f64117899e))) (q (q (w 0x16042be84911b5e 0x133c00081170a2a 0x60018577023a 0x45e2a385170af9) (w 0xd44389874b19f5 0x2d0424483b706a6 0x37042bf82d3169a 0x27c1208060827f)) (q (w 0x2443af8c1100f6 0x2b6c5238921011a 0x165c08181d901da 0x23fc26a83ed11c6) (w 0x31143c084fd09a6 0x15fc6e08493090a 0x19b409c87970afa 0x1abc3e5853d11d2)))))))) (q (q (q (q (q (q (q (w 0x15dc08e86af1dea 0x254472c41d58002 0x23c77143d3908e 0x3b40ec85e1033a) (w 0x20ac3c288e71a0a 0x299c43c881f0f9e 0xfd62fe81391136 0x27dc16585f70771)) (q (w 0x10441e983f50fe2 0x124c24284d311fe 0x4741d686c70002 0xc2be85150aee) (w 0x7546d781d50afe 0xf4e4f281d5899e 0xfd62248e110fa9 0xfd43a985ef1b61))) (q (q (w 0x4e43cb84910b02 0xf4c2a685470aa2 0x6000800303aa 0x756242806d03e1) (w 0x3d6c42188e90f4e 0xf4e43d878e83e3 0xf4c5f181d50f55 0x45c0f886af1d8a)) (q (w 0x4747ad8dc10afe 0x75600180010aee 0x1b42148e050291 0x23c40f8cf9100f2) (w 0x1abc1e988b10f56 0xf4e2a6854f022e 0x210c47481f10f4d 0x153408b83d31152)))) (q (q (q (w 0x42bb811d03aa 0x1145c941d58006 0x3814788814909b2 0x259c7aa833f0042) (w 0x24a416482cf1ea6 0x20fc3c78b410e62 0x14547ad8185022e 0x7c62bf84890afa)) (q (w 0x3d6c0f88ef9027d 0x1f5209fc63d022e 0x4fc2a68551058e 0x61436386930cda) (w 0x47408b81d50c7a 0x400183ad0aee 0x178412085c6822f 0x75653387d4827f))) (q (q (w 0xb1e35781f1908e 0xc2bb811d1086 0x15fc4e08752867f 0xf4e7628f5b1b82) (w 0x18443c9813f0f31 0x254452a863f0f42 0x1eac3c388ff1b6a 0x370423387f0827f)) (q (w 0x4fc2ad8ec51eb6 0x14542bb84cf09f2 0x15f41e984d307da 0x156c3f6413f8d5e) (w 0x23a43d389c1188a 0x15dc08e833f027e 0x3d6c6e081170002 0x27942bf80030afa))))) (q (q (q (q (w 0x133219fcd99027f 0x52406a84d117f2 0x133c27c80791e76 0x153c3d583d38aee) (w 0x153c35787cf0a7a 0x14f41e987a687eb 0x369a1e9c3f50f96 0xe6412686430442)) (q (w 0xa1c145871b0eae 0x35145a0873104ce 0x25743ee848f067a 0x1b1c1db834f0cda) (w 0x18f416987eb169a 0x151c2a8833f07a6 0x45c09f854f0a9a 0xeb42bb811d0002))) (q (q (w 0x6fc3ea40018006 0x1d4a08bc0030002 0x90400e413f87de 0x1edc1f480b91e52) (w 0x165c79385a50dce 0xfcc3e787c50bc2 0xcfe52884d484cf 0x18c038826701da)) (q (w 0x4fc22384150836 0x72c0df81ab0af6 0xc00081d10f2e 0x1abc76285fd022e) (w 0x1f9a1e9c577023a 0x2f3c12981ff190a 0xfcc20887f1173e 0x1cc42698ec50bfa)))) (q (q (q (w 0x6fc1e984850916 0xc00081d10f2e 0x4743578ec5022e 0x80412943d38aee) (w 0x1a6c4fb8071075e 0x6fc0e887cf04ce 0x23fc26984250396 0x21bc3bf89fc8403)) (q (w 0x8b412681ff190a 0xebc30e87590e0e 0x1a6c34b89510716 0x23fc21285fd0402) (w 0x1fc426984d50092 0xc00081bf07a6 0x15dc08e86af022e 0xc00081bf0fda))) (q (q (w 0xa2470f83988403 0x1ce438d88f304d2 0x23fc31087510eb2 0xecc21282ad09aa) (w 0x14542248d47027e 0x12443e8857b1c22 0x7443cb81cb037e 0x1b1c349866d05a6)) (q (w 0x45c100863d0fd6 0x41d68577023a 0xc00089b50006 0x133c3578dae822f) (w 0xecc3088a0a827f 0x1fb41698d311a8e 0x15143d6853d0faa 0x15e409f86c70cda)))))) (q (q (q (q (q (w 0x40df81cb022e 0x15dc08e8003075a 0x15dc163811c8003 0x31ec00085df0006) (w 0x145c5a040018002 0x2c3a001c57f0afa 0x2d41e783cd057a 0x45e17a808703ca)) (q (w 0x9ac7a983831d3d 0x76419f413f8e62 0x341a100c7cb01da 0x3a8c3eb42678d7a) (w 0x44f28c6f0fda 0xa2601e87d684d3 0x6cc156c0010aee 0x72c0d987db04d2))) (q (q (w 0x334c3eb42bd84d2 0xaf463789571d3a 0x178c4ca42c78002 0x1d8c3da87c5010e) (w 0xcfc72487d6867f 0x74c4ab84d307e6 0xaf41348c6f058e 0x98c42b42698002)) (q (w 0x3a8c26788ff1092 0x9a4000863d1aba 0x23fc51388e2857b 0xcfe4f282c790ea) (w 0x218c42580f30351 0xcfc0e581b3055a 0xab61348001057a 0x124c3c080870401)))) (q (q (q (w 0x2100c57f13ca 0xb1e15e8269058e 0x1f3c53b8a270f89 0xcfe3db87b90786) (w 0x21e21ccce2310c5 0x32409b43af9c6e 0x178c2e381590472 0x4de3b7886f010e)) (q (w 0x23c1e288190735 0x4dc6af877d05ea 0x1f9a09bc1ab037a 0x4dc0dec7d91abe) (w 0x6641d786970c22 0xe64648836d033a 0x3b426983ed07e6 0x12442bd8515067e))) (q (q (w 0x8040d584cf058e 0x413482ad057a 0xfb41f981bc826f 0x80409b81bf09a6) (w 0x413482ad057a 0x7e46e78768826f 0x64007801503ee 0x80676f87b8837b)) (q (w 0x9a675182891095 0x21d442e89650351 0x17b42f785f0855b 0x1f4c0798f1e857b) (w 0x3d4c13542c78fae 0x1eb47c8873104d7 0x1fb41638edf053e 0x4e43cb87d70fd2))))) (q (q (q (q (w 0x160464c83b8867f 0xe6655a8515069e 0x17f43368d4b0d5e 0x105401283e0875f) (w 0xebc43040258832 0x15dc2f38ea304d2 0x9a419f87da84d3 0x153c00085770512)) (q (w 0x4dc2a885470a9a 0x1f6460187da84d3 0xb1c1828e24867f 0xeba163c7d90fae) (w 0x1c8c6f743d38bce 0xfbe20a8447004a 0x15442a282c70001 0x6a2163c269026e))) (q (q (w 0xb1c43c886112c6 0x4dc2a7800104d2 0x1f4c71c87da84d3 0xfd676f87ac858f) (w 0x6ac16387d70396 0xfb42688f76858f 0x1544163800087f7 0x1f3a163c13704d2)) (q (w 0x21844478edf0396 0x42bb82c70512 0x9a409b85510a9e 0x9a61bd89c2826f) (w 0x1eb2144c185027d 0x1e243ed81c51922 0x19042248752858f 0x15fc20884d88843)))) (q (q (q (w 0x221c4bb8858884b 0x3e446f7842488cf 0x123e01180d70da2 0x154452589770fb5) (w 0x119c247800919b2 0x52406a80230086 0x454191809b028a 0x2d7448c84cc88cf)) (q (w 0x134627c80f90a7a 0x391c23381b9058d 0xb1e34981370002 0x1e1c233c37309a1) (w 0xb1c44d878889a3 0xf4c47444d3826e 0x13660a48001091e 0x1fb43d686af18f9))) (q (q (w 0x226c04d84d90fae 0x45465c81490086 0x1366163832309a6 0x123e247849116d1) (w 0x15e626b811f13f9 0x1244210c4210b01 0x15e423387c715e2 0x123c0048b5506f6)) (q (w 0x15142a6854709b2 0x5240218023084a 0x133c26981151972 0x19b404d80010aee) (w 0x10e09b8323058e 0x7440e584d10f21 0x15dc26782c70086 0x1e22021c1370002))))))) (q (q (q (q (q (q (w 0x10c3d5854f18de 0x36bc26a42c7826e 0x10c26782c7022a 0xdc462089c68087) (w 0x109672682c7860a 0x119e734810309a9 0x1e4c00088ff0f42 0x123e09b87910086)) (q (w 0x1e22268c237132d 0x123e09b848f0aa2 0x292c09b811f127d 0x218c719887489a7) (w 0x1364750842489b3 0x402184d307a6 0x123c26a810f0fda 0x1af44b644d993ca))) (q (q (w 0xcda2bcc3671dba 0x3d541bd898d1e0a 0xcfc6d7459f869e 0x41e985c78a8a) (w 0xf4e0218551099e 0x12441f983ef1665 0x171c43883d310ea 0x133c02188ff0aa2)) (q (w 0xdec67143d3891e 0xd3c1638f5507df 0x81c4fc88b28bbb 0x260c4ff8c0501aa) (w 0xf4c2f8c3050bba 0x134c47f85510b8e 0x123c26780010086 0x332426788ff1b5e)))) (q (q (q (w 0x134c75e800087a7 0xf4c021886f0ffa 0x218c53387d88bef 0x10c26c88790bee) (w 0x13642a887d889b3 0x15e447144d98086 0x3a840818a8b1cd2 0x41e9848f09aa)) (q (w 0x23bc198457989a6 0x27fc4428a4d040e 0xc1412582c70156 0x363c44240ab9d42) (w 0x134400084d307a6 0x133c2bc863d0156 0x41e98043026e 0x238a055c4d3060a))) (q (q (w 0x17745e5413788ce 0x1f143c588e688cf 0x3b1426a81031cd2 0x15f428a813708ce) (w 0x239c4ed868c826f 0x13540818e690b3e 0x4dc31e85f10d8e 0x2ac1d6857d0a2a)) (q (w 0x3b7c1e9848f0aee 0x2ae00084d309b2 0x15442e385f11b5d 0x426784d90156) (w 0x10e269848f0086 0x26c44e8a3d1cd1 0x134c1e9804307aa 0xfd426940438002))))) (q (q (q (q (w 0x123c02181c50372 0x15c2055c5d30087 0x176442e41378d66 0x4de09b804307a7) (w 0xf564378c6f0fcd 0x247c69f853917f5 0x2ad44b08e8b0b4a 0x172c76685970bfa)) (q (w 0x3aec6d783d50d7a 0x10c2e584cf05ee 0x2ac09b885d0002 0x4dc2ec8042826f) (w 0xf562ec88f6826f 0x215a09bc1371095 0xe646a544678156 0x215a1ccc66d0bfa))) (q (q (w 0x21d2247c001143a 0x123c1e944d18bb2 0x215a1e9c0430156 0x172c42488611e4e) (w 0x2ac1e981370086 0x18a423889bc826f 0x352c55a89d31d12 0x19b431e820d1aba)) (q (w 0x1e821e9c0010d5e 0x4dc0008ea71d46 0x35f4473448f8156 0x4753811507a6) (w 0xf4c753886e87a7 0x4dc00080ab091e 0xf4e6b680428157 0x1e9c256894d1329)))) (q (q (q (w 0x134e2e585d9091f 0xd7c18389190cd5 0x23dc26cc66d1daa 0x134c4c585d91046) (w 0x39442cb8f4f101e 0x10c2e5800107a6 0x10c09b80ab09a2 0x4de2e9886e8157)) (q (w 0x16922b8c54f12a1 0x2fc4008801707ba 0x247c61284730036 0xbdc35e82670caa) (w 0x357413142678bfa 0x15e62e988e684c7 0x1e822cfc5d310ad 0x8bc12e45c78ba6))) (q (q (w 0x39341af89c71512 0x46ae8467041a 0x18f405580430b96 0x4267863d04c6) (w 0xf4e1e982638156 0x47c4ba898f1cf9 0x101c02e8e69002a 0x357c2cb8477156e)) (q (w 0x2ac13183d31b9a 0x133c00080430b96 0x2ecc6808f448003 0x234c08e883b10da) (w 0x264474d40438002 0x2ae3c880430002 0x1f9a131cf971061 0x3dec49780ab1e36)))))) (q (q (q (q (q (w 0x1e52055c8490086 0x24ec43188851e36 0x1aec65080ab06ce 0x14bc2fe8c530cc2) (w 0x127c4ee40ab8086 0x151473f859107a7 0x6ac36f89510586 0x32841a78387076a)) (q (w 0x17f4629866f0d76 0xf7c50644678a5e 0x3dec23388488bbb 0x39fa233c0ab0086) (w 0x1b7c1da82c30356 0x28322f8c6bb070e 0x21bc3c985f787e6 0xf7c5f885f1105e))) (q (q (w 0x119c54d893b062e 0x19843378c710156 0x1aec6508c53069e 0x10e2fe80430a5e) (w 0x3cea055c00110a9 0x119e06a80f91dd2 0x4745d98e2b1e89 0x2d7c7ae45f18002)) (q (w 0x70c0a583b50772 0x18fe36b8f528c3b 0x37a4338814d1429 0x31546a58de3124a) (w 0xd6a32ac5fd1a92 0x24ac1f18bf10932 0x35242fe86bb06d6 0x315433786610cbe)))) (q (q (q (w 0xd6e2f8884b0a5e 0x354c62b85a31249 0x1aec29780f309e6 0xfcc2ee46e7860a) (w 0x19843ca83170bbb 0x352462a826306ce 0x10c1ad86e70bfa 0x31c42f886bb0a5e)) (q (w 0xd6c1b38bd884c7 0x20644428ee105ca 0x1aec297804304c6 0x77432a42638be2) (w 0x1aec29784f31d36 0xa54495435b875a 0xa542ee87e6852b 0x198453387d50f22))) (q (q (w 0x352462a8f7b0cbe 0x14bc021835b0bfa 0xa561318c710be2 0x1f1403c8d890c39) (w 0x1e242ee889d11be 0xc5c53383df0faa 0x315454d834f0cc2 0x31f437385fd1a92)) (q (w 0x10c6388263052a 0x10e2f886bb0a5e 0x408e8f071959 0xa560db83b684c7) (w 0xee218bc3f30e2d 0x1dfc1a787c30362 0xc5c43687e50a02 0xc5e16980010f3e))))) (q (q (q (q (w 0x7fc26686810b59 0x17dc27c825307be 0xc5c09c807908ce 0x236413182d30156) (w 0x133c469811d1076 0x10c2f48c7b0002 0xc5e3098d9284c7 0x3e1469d435b908e)) (q (w 0x177655d898088cf 0x31ec2338861062e 0x3bfc1bb8b608be3 0x353c4a988ab0c0e) (w 0x3d6453b46558a5e 0x13cc32a888f0d03 0x328c44746e78a5e 0x1b9c3ca8f1b062e))) (q (q (w 0x14bc63d85f11116 0x17c6131804310ae 0x32b444283171115 0x42f886e98d7e) (w 0x17c6131804318f6 0x211c3c78a730fa9 0xdec0f583ca8de7 0x379c34c82c315fe)) (q (w 0x3afa1e5c9470c26 0xf7c0d585a903ee 0xd9c79785f71e76 0x177437983cb01aa) (w 0x17e44a285e91732 0x198449d83671942 0x98c2f8852f1a3a 0x14221e5c04318f6)))) (q (q (q (w 0x51c43781030736 0x2e6430480d51b2a 0x20f440c87a100f2 0x3284330893b0796) (w 0x98c29783671a3a 0x159473043cb8be2 0x14bc33689491c8a 0x223c53987da8bbb)) (q (w 0x1e5478d88630bba 0xf2c442888b0dce 0x1ba42f882630086 0x98c0218c7b0002) (w 0x3bfc1bb8e348797 0x353c4a988ab0c0e 0x181c7b945dd8a5e 0x299c3f645f19a9e))) (q (q (w 0xeb42f888f70dcf 0x2e241a789aa8be3 0x1ba6169866d12a6 0x16545c48c251741) (w 0x3bea379c52f14f6 0x379c6988db504fe 0x218430984691926 0x13cc2f882d30dd2)) (q (w 0x1e5c41687910a5e 0x35943ea45f198f6 0x36fc3eb46f587e6 0xf2c2f886f500f2) (w 0x7c22f8c04304c6 0x7c61d6878f0bba 0x315c33485a31aa5 0x2594279893b124a))))))))) (q (q (q (q (q (q (q (q (w 0x1bca2eec52f0f4e 0x29c4374834f1356 0xb4c29780f309e6 0x1c260d887888de7) (w 0x1eac4a9834f0772 0x31f429786f30f0e 0xa2c4d546f385a6 0x1114241874b0b22)) (q (w 0x379c6988db50a8a 0x1bcc309846914ee 0x1e5c0f885dd05a6 0x381439341f18a5e) (w 0x1b40a483e10bbb 0x11043d6871b8386 0x1e42fb8ba71b7e 0xfcc0f886f51ac6))) (q (q (w 0x10c63d85f118fa 0x210a0f8c3cb04c6 0x19946a6435b86b6 0x10542fc83df0b4a) (w 0xac67c45f19c22 0x29b4129848d0446 0x362c03c85f7174e 0x79c2c646f587e6)) (q (w 0x125447f87850a8a 0x1eac27985f10906 0x14bc47b82d30dea 0x228224acd6307e6) (w 0x1b9c24a45f181e2 0x1b9e63d86b106b6 0x2ec05f818903ad 0xa34090851b0772)))) (q (q (q (w 0x1bb437b87410516 0x88c214872f0e96 0x16e46da8d31088a 0x379c37a8d2b09ae) (w 0x1b9c16984690c26 0x358c24a8a671a02 0x41f9835b1df2 0x17a40f886b118f6)) (q (w 0x2fe1e582630086 0xee43d081b70fcd 0x254c374834f09e6 0x486169852f0d62) (w 0x6620c4c0bf10ad 0x25c17f837310fa 0x79c24d80af016a 0x2cb43be809f00f6))) (q (q (w 0xfa44078bf1158e 0x199425883df07c6 0x624079893b18ae 0x14bc2f487a109e6) (w 0x206441e83cb075a 0x10c13180bf11c6 0x384462f8a968313 0x36245af8f5283af)) (q (w 0x1c6c79d83b9058a 0x215c5e887c50386 0x94c0ff81d7091a 0x484473818900f2) (w 0x227446f88e305a6 0x98c1e580bf107a 0x10e0218c7b0bd2 0x191205fc4790169))))) (q (q (q (q (w 0x4863098a7719fa 0x119c0c4c6550f29 0x7c64b187aa83af 0x1e62131cf810ff1) (w 0x29bc19c428b81f6 0xa360fd81f90ffa 0x9aa1adc029082d 0xf2e0e18f1116be)) (q (w 0x5c2233c63d1bf5 0x6260c481719f0a 0x3bfc1bb8bf118ad 0x14bc4a986b109e6) (w 0x35c223ccd4f0c12 0xddc07080f1002e 0x1ac427984791dfe 0x1824303852f12a6))) (q (q (w 0x1aec23343779a9e 0x1f0c47e87e488cf 0x220c72e8edf069e 0x83401e80f30642) (w 0x4021879f10aa 0x6240f8818288f3 0x60e2338001195a 0x208c42e8e8d1115)) (q (w 0x14bc0c186930d02 0x10c23c84f308ce 0x2c34106880a8307 0x62627981f110c2) (w 0xe1c1918917172d 0x125418b82ac892b 0x60c1d683770312 0x10c23c84670ba6)))) (q (q (q (w 0x62635f8e528307 0x254c1a788fd0f11 0x14bc00087ab0dde 0xc5e3d38317055b) (w 0x39341638f090f55 0x6243ca83170f26 0x60c3c687a70f22 0x174c23c852f08ce)) (q (w 0x3c6c6dc41838086 0xc5e0008855041a 0x20542128f1b10d9 0x237223cc00110aa) (w 0xc5c23c84959c56 0x62443043178002 0x11e6233852f02e2 0x223c2128f1b10c5))) (q (q (w 0x32b423c88011096 0x10c0c183170002 0x624780885c884b 0x222c2af8a7688f3) (w 0xc5c233852f08f2 0xc5e0218183084a 0x28ca212c10f1b45 0x1c0438286cf16be)) (q (w 0xdec1468e7a88f3 0x133c726834f076a 0x40c1fa81c31462 0x3c6c21287d71b46) (w 0x60c18b80430272 0x24ec3348d528307 0x10c3d08857041a 0x40c188d30a5e)))))) (q (q (q (q (q (w 0x14bc0c48856851b 0x10c000818311a6 0xfd674a83ca862f 0x70c437829f022a) (w 0x215c0c08b03138e 0x227447386b112a6 0x238c297881911be 0x10c00088d308ce)) (q (w 0xa340c18317110a 0x10c53387e68087 0x10e0c18317110a 0x43c0c0c1ad0291) (w 0xa3616a843a8307 0x70c30e81130291 0x109611f8d6a862f 0x3541a789bb0f59))) (q (q (w 0x3cea21dc23d060a 0x2bf45ad451b8386 0x28ac36b8dda8abf 0x70c78880d701b2) (w 0x2b3c3ea8ef90f5a 0x7fc1698a868bd3 0x254c19088f7108e 0x3b7c29785e9069e)) (q (w 0x1eac35886f28bd3 0x211c3588f0e8c3b 0x1fb232ac7f5105e 0x70c1dc868185a6) (w 0x1b3e1a78f570f5a 0x1b5a2afc9c70abd 0x1e9a373cb5f1466 0x1eb230ec78f0c3a)))) (q (q (q (w 0x187475b87d50a36 0xc1412081868a37 0x2454084882f0dce 0x1ecc01f81c31e22) (w 0x35441f8c8d1086 0x3e04400418781f2 0x7f441087fc8dd3 0x5fc0bd46ed802a)) (q (w 0x5ee6a886df0c8e 0x23c43e781c307e9 0x5fe191809b022a 0x3c447a981090dcd) (w 0x21c4373871087eb 0xd4c1648e690136 0xedc08181130212 0x70c78889a5076a))) (q (q (w 0x9c463f83208213 0x168c18f46ef86ce 0x32b237ac68f0de7 0x47405588831de2) (w 0x3cd479d46f78002 0x3cc07c879f0f86 0x2ac41d86f701aa 0x1c431f46f78002)) (q (w 0x17cc37b40718436 0x2ba409483da8437 0x19ec4e3866b148e 0x21b42808af5060a) (w 0x2ac10d88150b2e 0x4760008043023a 0x1b7c126807104a5 0x36fc3f240718bbe))))) (q (q (q (q (w 0x1bdc08e879f00f2 0x215208ec0011076 0x205402188831d7a 0x136424a421b8002) (w 0x2adc10d80ab1ca2 0x440a811d0bc6 0x75a055c0430b2e 0x47c4a181391a1a)) (q (w 0x1a3a08ec0430002 0x8fc4e38b870b46 0xf8c1f4875516c2 0x19a425984b11002) (w 0x24ec3778c570cc2 0x14bc2cb84f301e6 0x2d841ef8c7683af 0x120c250849b152e))) (q (q (w 0x1dc426a85450b22 0x4540a481c10356 0x20c43ca85df00f2 0x75c2978b9906ce) (w 0x70602180ab023a 0x1f6a10dcc810641 0x1e54126c0790306 0x75c0e086bf1062)) (q (w 0x70602180ab023a 0x9ec5cc86bf0401 0x2ac08e852f0382 0x20c46ca87948383) (w 0x109621287988403 0x182413e89f31b2a 0x1a44338866f0c0e 0x80435f83671a3a)))) (q (q (q (w 0x70406a80e701f6 0x4740eb852f0b2e 0x36520e0c0430156 0x200435f8b9b01aa) (w 0x7040fb87f50f1a 0x2ac08e81d70a5e 0x93441841c18086 0x14bc5cc836704f6)) (q (w 0x70402181d711ae 0x16aa100c0ab023a 0x36dc3ed427b87d2 0x235c10086bf195a) (w 0x2ac08e81d70002 0x157a100c1c10086 0xc145c68c95073e 0x318224ac831105e))) (q (q (w 0x9f42128f3b0356 0x19c433786070c12 0x165c1b38d1d0d22 0x1e5412687b8884b) (w 0x93606a8495084a 0x1ee479d81ad0fb5 0x93435f88310f2a 0x35407380fb01f2)) (q (w 0x4740eb852f0402 0x75e0e080430156 0x7040eb8ea10ff9 0x250a08ec0ab023a) (w 0x10c000811f06ee 0xf5c11f89c6823f 0xfa45f886f51c62 0x198433484b30962))))))) (q (q (q (q (q (q (w 0x13cc079893b18ae 0x17a20e0c52f0b2e 0xc8c04d8c7b130e 0x17f47728e8483af) (w 0x75a100c5970bc2 0x1e3c3d981c3022a 0x47c02181c11dbe 0x75e055811d075a)) (q (w 0xab43d382d30dbd 0xc5c52786de849b 0x93403c81150bd2 0x26c63d81d71df2) (w 0x10c0e083231dbe 0x2ac08e83ad023e 0xab635d820083af 0x10c1a789c703ae))) (q (q (w 0x2ac08e83ad023e 0xeb408f852f0436 0x19520ebc0ab023a 0x3d843c441d583aa) (w 0x1e9c30e821b85a6 0x70418bc1d50f0e 0x80463d83ad023e 0x47402180ab0a5e)) (q (w 0x14bc10081d50d9e 0x271c1b981d70086 0x2ac08e83ad023e 0x9ee10a827a8403) (w 0x14bc1d68317023d 0x31ec0ea86cf0086 0x14bc1b982010d76 0x4741d6811f0382)))) (q (q (q (w 0x8060eb80430156 0x75629781d50085 0x187418bca670f11 0xeb408f852f1a92) (w 0x36fc340825286ef 0x7fc0ea837700f2 0x8046a4832118f6 0x47c0e0852f03ae)) (q (w 0x10c055811d075a 0x1ecc08a8f1083af 0xab412642018f1e 0xd3c4e382011b2a) (w 0x3e406a80430382 0x4741d6811f03ae 0x61c3c742018156 0x7fc5a2817a849b))) (q (q (w 0xb4c2348071076e 0x1e643c387a7007e 0x4641268d951df2 0x352463d851b070e) (w 0x14bc191809b0402 0x39c06a80430382 0x47c0eb80f901f6 0x1c6055811d075a)) (q (w 0x1e6411e8ae51c0d 0x10ec3db41198f26 0x46479d8eb70386 0x165c18a89c703aa) (w 0x3ec07380d50086 0x4661d6811f01f2 0x1e3c3c3821b0f4d 0x31ec07c80d50a36))))) (q (q (q (q (w 0x75c03881191a92 0x10c1d6811f0382 0x5ee055852f023a 0x35820c3c833030d) (w 0x40c60687b70482 0x1e479d81470386 0x4646a4817b030e 0x75c06a80f900e2)) (q (w 0xeb408f81c10a5e 0x1c602180ab023a 0x10c437d8da90771 0xc7c23c86e7069e) (w 0x35406b8113022a 0x70c79d806d0292 0x1e345e880790f62 0x7dc4038ed10fea))) (q (q (w 0x7042d7807103f6 0x2ac08e83ad023e 0x1acc0b840718086 0x10c0008943023e) (w 0x6055807108ce 0xf6c5f882390a1d 0x2c3462b84b30962 0x38c42f18f4f0b2e)) (q (w 0x97a08cc4f301e6 0x9f455e8913056a 0xc1c3aa811d9402 0x24bc3ed411f8612) (w 0x5c60c481a910c6 0x47c0b884bd0cd5 0x1ba476b84d9111e 0x6247288ab71e9e)))) (q (q (q (w 0x165c1068f490a5e 0x2ac03880010bc6 0xc5c3d5411f8086 0x34a40bf88f682e3) (w 0x5c614f837302e2 0x3d345af8113185d 0x21d443c81c3186e 0x5c43c987b710e2)) (q (w 0xd7c1b989c71402 0x165c2f18ab7069e 0xf5a089c09b041a 0x4761848307023a) (w 0x6a462581130de9 0x47c08c852f099e 0x474055846709b2 0x2adc000820d1ca2))) (q (q (w 0x165c03885e31e9e 0x19fc33541138086 0x834728811d0b4e 0x4762cb85e3156e) (w 0xb0c3b0807d04bd 0x5c61da83b3038e 0x5c41a983510ab1 0x7c43c383871aa2)) (q (w 0x92c3d184d3091e 0x3c443e74171841a 0x16bc0b881151a52 0x5c611c80d50bc6) (w 0x4241c583f5186d 0x21c443a88790386 0x26c0b887930f6e 0xfc11c811d1c9a)))))) (q (q (q (q (q (w 0x39c07c84bd07ae 0x119c26c811301aa 0x17e47288ab71e9e 0x178c2cb820d0b4e) (w 0x2ac03880010232 0x3db2084c11f0086 0x34a4415866d1d4a 0x47c084878d0dda)) (q (w 0x8347a485e3099e 0x1c400081190b2e 0x1c52000c0430156 0xe044b340438daa) (w 0x23a424882bc80e3 0x42655888ba8157 0x1d1c45d8c8910b1 0x2324438812f0262))) (q (q (w 0x19ac1b88ac28227 0x12bc1828afb0426 0x23b445d88590cda 0x21c408988f1103a) (w 0x13b427141139192 0x189458a4119895e 0x6840d18144823b 0x5c612a83c6823f)) (q (w 0x4bc3a38ccf1175 0x21c446481090262 0x2fc4549410991da 0x2fc4262417b9176) (w 0x23b20c3c4af02ff 0x4242b3856302f6 0x155c3f441099192 0x42446a86931d8a)))) (q (q (q (w 0x17c426241098226 0x17c1214113899a 0x2aa20bdc5c30b82 0x1ac460d4189856e) (w 0xd0c0c7816e8347 0x2664432868d0192 0x63e291858f0cde 0x10bc21a8c550951)) (q (w 0x5ba0e0c66f0a46 0x444041d584f2 0xd7c0c541d790fe 0x12c458688530a26) (w 0x62e291866f0002 0x299c1da82691185 0xd3c0c587e1116a 0x7ac0eb866f0d1a))) (q (q (w 0x163c2c581ab0382 0x10620c5c18f0a46 0x19aa0c7c1491812 0x21e20e0c1fb03fa) (w 0x7c644787f111f6 0x7360e681b70ec9 0x32da0eac01903a9 0x2ec413e42018cde)) (q (w 0x1024679821b8736 0x3240b680cf09d6 0x78c0ea82010026 0x19bc4cc8523086a) (w 0x75635f8563096a 0x5b4067821b0811 0x1b32009c4350026 0xe6c009816f0686))))) (q (q (q (q (w 0x62c33784df1b7a 0x158c29186bf1332 0x13ac0978cb68027 0x12d44cc866f0026) (w 0x32fc35f85630a46 0x70429186bf0cde 0x4e0ea84b50cde 0x214a067c00110a1)) (q (w 0x19bc009852312e2 0x1d43bb40138d7e 0x5be000874e82db 0x6400780151022) (w 0x25c4067801283ab 0x4e35f866f0a46 0xd9c109839b0791 0x1afc0678201971a))) (q (q (w 0x936000880c8437 0x50a12acd8f019d 0x1cc0678b8101aa 0x1ddc0878255106e) (w 0x7ac000879b0fc2 0x1ce126821b0356 0x3b3c18086d30661 0x1afc109839b078e)) (q (w 0x2ab45c6830506ce 0x3f458641439ce2 0x86e25784ed199e 0x78c6bf8a7b0879) (w 0x2a4c10d852f06da 0x64408880d09da 0x50c42841e38d7e 0x4646f08d1e849b)))) (q (q (q (w 0x13b46678d210ace 0x4c4298255895e 0x50c0f1824d0d7e 0x214a0a1c0730026) (w 0x363c0f182551b1e 0x50c03980130d7e 0x108c7a38b5683c7 0x10dc0978332849b)) (q (w 0x2a14428830519be 0x50c0f188b5101a 0x26da039c6bf00e6 0x3d0a0a1c5a7052e) (w 0x78e2cb85c903f2 0x40212aca9d1021 0x4b42ba42698036 0x12a40b28b0f15f2))) (q (q (w 0x1afc2c78a7b0b2a 0x2aac0f483c30026 0x2142009c073155a 0x316c1cf83c906ce) (w 0x1afc5558b2f155a 0xa5e406807303d2 0x13cc009800104a9 0x802009c073052e)) (q (w 0x1afc009852f101a 0x22e2100c07303d2 0x2c1c3bb8a5f15d6 0x22d446188bf106e) (w 0x1afc5978aad0402 0x4c297880d1556 0x15dc03981e90786 0x5745528c5884ab)))))))) (q (q (q (q (q (w 0x80412a84f1025a 0x14dc4068b2f155a 0x1cc0f480130a5e 0x5c20440138d7e) (w 0x14bc428407388de 0x10f41eb8a928403 0x36ec21180170036 0x309425442558942)) (q (w 0x158c12a88511d36 0x8046f2858f14f6 0x80627881e90d7e 0x1ec04f840100c1) (w 0x9343a7812b092e 0x159c1a4424d89e2 0x3bc1268300852f 0x3afc62882b10a46))) (q (q (w 0x25ec53a8ecf0792 0x1d9c45e83671b56 0x1afc27881e90402 0x12846ba80968403) (w 0x2c3c08b8f63166a 0x6f44d4816306d6 0xbd404383cf079a 0x29e0f486bf014e)) (q (w 0x53c2048ad30035 0x39d44ce8da10202 0x6243e484f11ef2 0xb741e682bf1352) (w 0x45e0f482010d7e 0x3794297852304d1 0x7a43e481170952 0xb744d484f1014e)))) (q (q (q (w 0x372a053c6bf0402 0xf3415f81890cbe 0x1a240f486bf05ba 0x49c70584b718ba) (w 0x3794612844f0202 0x13c43e480a70a66 0x80435f82dd1352 0x49c42740a783d2)) (q (w 0x29c0ae8c730203 0x7a410087c909e2 0x29c6ba8c6c814f 0x7a435f82dd0312) (w 0x62a053c20109e2 0x7dc58e41178ac6 0x3794587844f0896 0x1afc278853302ca))) (q (q (w 0x45c05389dd03d2 0x8040f487c90d7e 0x1f2442840a789e2 0x7a41008a7b0a5e) (w 0x29e35f84f1014e 0x53e2a986170d39 0x17020b2c4df0815 0xf5a0c4c62f07fe)) (q (w 0x5120c5c131025e 0x7ba0dec1490046 0x380c1d5856912fa 0x964182816102be) (w 0xcdc158895905be 0x4b419a830b153a 0x28e23e80a283df 0x367403084db03dd))))) (q (q (q (q (w 0xb7c051898500fe 0xac419a830b153a 0x340a030c12d066e 0x10241ec81ef010a) (w 0xc3454e84db08ea 0xcd41858337130a 0x372030c061025a 0x19b436340a38ad2)) (q (w 0x346206ec6910d1e 0x131202fc8e100be 0x28e20f7cbf10a5a 0x326a100c2151592) (w 0xa84193424d81f2 0x9a633484e284b3 0xa861ec83db09c5 0xab6389874d0bf5))) (q (q (w 0xaf6168807704a5 0x4d2180c30b05e1 0x445b430b8182 0x360478c839a862b) (w 0x288a18bc509060a 0x7f42e243439506 0x15b44ee434983f2 0x33c429436d8ade)) (q (w 0xdde3098834819f 0xfd60fe81f90b91 0x702205c5fd1909 0x5440b4425895e) (w 0x3a0a218c1fd03f2 0x5bc4134437888e 0x54007843b9022 0x19b421244478032)))) (q (q (w 0x113e0df83b48897 0x2792234c5691a45 0x7dc2d34479837e 0x7ec6a9447d83fa) (w 0x31a4273448f83ee 0x13bc257812d1646 0x30ec1f88414892b 0x1d3c6a987f88953)) (w 0x3c00c81f703f6 0x181c2d544d3802a 0x9b3 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16980287575),(1,1010193228122421062063626649629),(3,1777731),(4,2435096330065307287556),(8,119860593524869),(9,139103321989303),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(16,2213753419977885687813),(18,1459223459242016838),(19,468400752277233669),(22,7674638256168252850309),(26,7674732831760427630725),(30,8265100717857529208985),(33,1373656164356964396),(37,9482765956958927716392),(47,140203907670151),(48,552186244626712286309482021017),(50,3837386660635610390535),(52,468400752277372935),(54,184665178854596613),(56,21103644591356310488466182758950354988),(57,1035947775090065607),(73,544759511306622050728527675525),(74,108313439240333),(77,1491011),(81,1148557008301646014),(83,1139534415212847257),(84,68010194893611054185111712),(85,131948576833633),(95,62871780468320326447669384),(103,16980295860),(104,117661972979867),(105,968373436022988947),(109,57181517045767),(110,76473413590753348012212412),(116,66497856775238581711151237),(117,6678505071188846551193),(128,7932910683750807945348),(132,7181353014),(137,574470677118448066485179187353),(139,9445872500154771898583),(140,1013431976379195590),(141,5838725127),(142,1085495069048955078),(143,427876601297051668),(144,5192853998051395693917930133446704),(145,57180980633668),(155,126456051867702),(159,18777495598732707710884520402922766365),(161,8707908162161353228429),(167,572019281593229374),(178,1035947224662728838),(180,9224371956933029240979),(182,116557896425481),(183,1139490979067232343),(184,77378373754336013704290469),(186,972894631594500229),(189,71939646596776408078729384),(190,418870503634346005),(191,8117549295912521187534),(192,139627533044989960),(193,391830211957825544),(194,508960089374457885),(195,8117549295912655429838),(196,9408884439714182652111),(197,7932987261437885997188),(199,549710364953614057675222622216),(209,77078356133924276428062926),(211,3468267126628559265811),(212,100617462030484),(222,17593863946245),(224,16778936483),(230,79169199546393),(234,16980295843),(235,139102583783488),(241,8781690619463804051628),(247,68010121106633660036661453),(248,9371810780636921692192),(249,626473224678613069076174864416),(250,108308875436111),(256,1044952223686230149),(257,21103644531929143198807510734132527108),(258,160531650748420),(264,99517413433477),(267,810742502202318980),(269,626465669888815059372287918226),(270,2150190453584585897409895756611588),(276,10846928735012546469894),(277,10847144907794660253702),(278,10847144912193109417990),(287,1040455772629491847),(289,819750800968704134),(290,311994441502579288907440308268),(291,1035923583082487942),(292,1035927981732978822),(294,8302025743299115393181),(298,76472860107361394892587153),(299,126457663250599),(300,34088551850031),(305,16980123811),(307,76473450466222698405568681),(308,999917878962077875),(309,1000289707807993883234538881053),(312,959370086871089305),(315,17614198003342906389431285462293594116),(317,1062973771169046661),(318,102266259734690),(324,18777495616067495112125664433872830493),(325,64381978300462753186365464),(326,4169432557562009690129),(330,292768063861022745),(331,77379554463065167384281233),(336,67103352950414751847989380),(337,69825296998447),(338,9445881514501254799550),(339,13503521126143398363185),(342,4021867631414518071340),(350,468410098126192657),(354,571992889958408224),(355,77078355904214853955690658),(367,837766848812695697),(375,869296994543485073),(376,1085473625552068770),(384,8892199938873414262946),(385,972895731106242695),(389,963853893275656326),(391,1148542163887808659),(392,837769598330101906),(394,139103254085719),(395,7121267470700840763542),(409,869295345343234198),(415,9408979010347682152478),(417,869294245563146388),(420,127558852591779),(421,124258908332187),(426,3910984495092619116572),(428,9408852893623184072861),(429,468412845562855429),(432,5192923329040604099422627824926877),(436,508960090515300377),(438,1148540514956050612),(443,69518621680665627093508207),(444,9408969986663605567636),(456,69825297080351),(460,633902378470253129715327442976),(461,869299743725289634),(462,1148524020670759074),(465,9445881507353221144751),(471,77078356138428966975840288),(477,4169432579004164341805),(478,436884902143926289),(480,631419243840446821342454792354),(481,1148557006153900192),(485,18777495539307656041419176781375782918),(488,80273342496835),(489,8892344073304957108404),(490,139654083887209),(491,887298196832829572),(492,896305396087570564),(493,950348591616016516),(494,124804368744580),(496,178125984538628),(501,116562259910788),(503,12282257471),(506,130857387475107),(508,262474421489161483201370275844),(509,70126220951276294372909111),(510,12027736550504854511622),(515,117661570228358),(516,126457663250566),(517,139104396042404),(521,472931293496344585),(527,9445881516150522241214),(528,153825908883399166913718073860706518958108),(529,119860996194508),(530,137453383622819),(531,99516071190662),(532,15053020595190753755202),(534,923326993851793540),(536,127558852722851),(537,932334193106534532),(539,57180846399558),(540,986377388634980484),(541,963859940253941892),(542,119860593524899),(547,1753251),(549,1148557007630540963),(551,436884902144081951),(555,108313439338637),(557,995357646565941273),(561,2251609936497483573855380341899308),(563,1139543211977121961),(564,1148557009174143191),(566,77380661294713593589498018),(572,508960090515578911),(574,15839592611),(583,117110136397977),(586,8486470664936548933766),(587,972869339471618183),(596,57181517504580),(597,131956429430928),(598,99517144965267),(604,7969862734086948462728),(605,981902380739747986),(616,131953610006582),(617,1335449),(620,1139534964297597092),(624,67708074096648892068585638),(635,69826370871355),(644,104465887043734),(646,122608030015634),(654,14905541226988472623148),(685,50033617788953),(686,121503618965536),(688,105785658223679725256687646),(696,572010484829003831),(700,139653412798569),(719,15436513385),(730,495453140528062505),(739,126454038601752),(743,572019281996029983),(750,11990775497364351410180),(757,1139543211976859805),(762,10773366935950163247108),(763,3837386685926525444121),(770,633902378470253115977607078050),(773,1017926228882333860),(775,1135039063399170220),(783,69823657410009289765077124),(784,13503584176538181550126),(795,1080995317645164718),(796,1144046262788145326),(797,1144045712428351662),(808,8117526774614708363417),(827,86321931657350),(828,1144052860663316666),(842,38387564205351728073662512),(869,1751936540138848260),(872,1787965337157812228),(874,1751958533056086060),(875,1823994134176776196),(876,4169459613796068098093),(877,1842008532686258180),(878,959366236768223379),(880,572010485097168925),(881,3350805),(882,720660063086247964),(883,122406174350330066272141318),(885,1153060608666992819),(888,3350811),(889,8744644003431160627348),(894,3350821),(895,3186983),(897,3252519),(899,3350823),(900,684582879703048216),(901,14352044320389790793794),(902,1783483730447679532),(903,14499618272979467206722),(904,1819512527466643500),(905,1842030525603495980),(907,468430990793433129),(908,860289795288826018),(910,1148518522441531542),(913,3252549),(914,3318085),(916,3252551),(917,3318087),(920,14942340130748496445506),(921,14610298737421724516418),(922,3187055),(923,38487470710792),(925,549710667369995814319500083332),(926,127006747730084),(929,2555846082063747991168796903096350),(931,80273342496875),(932,756685010740740136),(935,116558031536260),(937,32039965719552235623956508),(938,864771401797632064),(941,138548264091780),(942,1143994578694602878),(943,1080944183911415920),(947,9335065929424987136153),(948,657604719426961424),(953,8301958157414907936913),(959,1139511323186667673),(971,548888),(972,684627416702812184),(978,1139543211641413813),(983,1071984270166646959),(989,9408852908469007302810),(990,100067639189659),(996,9335065917328211648672),(1000,508967238012510256),(1007,80273342496798),(1017,1044959372592316565),(1019,9408978994411341062297),(1021,106115422920873),(1023,9408924951217087725728),(1025,9445881522748665634978),(1026,963850593599782998),(1028,819735405523927094),(1031,1139538264241643693),(1033,262474118076966323544475885574),(1037,6235720156976914792583),(1042,436899747228540953),(1044,1148557009979580604),(1050,1035908187637710950),(1056,106113073659928),(1063,98965845491844),(1069,1135013219036807222),(1074,999919528296767638),(1075,1008886589873487968),(1081,8560329705973257527431),(1092,9445872499604612448284),(1099,7268841412844082880644),(1101,47833118335007),(1103,76171218831155811610493076),(1105,468396903785209861),(1106,9445818464106941522125),(1107,1148541615004549255),(1111,99517144924307),(1113,9408663734191759048854),(1118,9335065917328211706009),(1125,9445872508952139923632),(1131,684628511516180504),(1136,140203907670214),(1141,77380661434355418943291456),(1149,292766964819165215),(1150,292766964819157021),(1151,6912983127),(1152,846776247090651269),(1153,69825297047583),(1154,7859069664260307075112),(1155,436896997308620825),(1156,869294245831483545),(1157,9408812373322977894598),(1158,463918594938707976),(1159,14647012062339038109705),(1160,69825498374175),(1163,69826572509246),(1165,1153061708313116883),(1166,1153060609606951132),(1167,1153060609002791125),(1168,66498963579883003948712076),(1169,1130524467246309524),(1171,262474118335261271873208705030),(1174,69824827088918),(1175,69824827285535),(1176,1148557009039884481),(1177,16175177908),(1178,15906275440),(1179,15906537584),(1180,1148557007965921468),(1181,8302025742199402438809),(1182,85768417058849),(1184,53199193175658590463164552),(1186,1148557007965921461),(1189,508967237945262128),(1191,1153061709319864508),(1193,1148557008301686972),(1194,75867068865325044331724948),(1195,10268876828),(1196,869296994543542434),(1197,954869236693827710),(1198,5132068656567198261872026636910624),(1199,100065827004470),(1200,1153060609002799292),(1201,139648245604478),(1202,131951664210032),(1203,262470492037476332793191841836),(1204,824258248953741447),(1205,117110606307475),(1206,9445818439365111021737),(1207,631407152995754114171500994708),(1208,9445872513898734166197),(1209,990910129817165977),(1211,9408978994412616229012),(1212,9445872513899069612189),(1215,10537345173),(1217,103366375415956),(1218,105015844151461),(1220,972895731106570390),(1221,572010484828921881),(1222,855784546259771542),(1223,1148522920622260386),(1225,8892375584755768656008),(1228,1139534415481462938),(1229,77380587521269540660576461),(1231,1148557008301629628),(1232,689133764974657566),(1233,65289927250955013417255044),(1234,571992890763640861),(1235,572019281593294880),(1238,972894631594459269),(1239,990910679573217485),(1240,69823350890534),(1241,1017933926738911410),(1242,83569393803297),(1243,8707908162161353261224),(1244,571992890025443359),(1246,1153061709319880926),(1247,684616968858689560),(1249,1153061709319749822),(1250,32039854985043497856811012),(1251,1139514621721690274),(1252,100617461989524),(1253,69825498636358),(1254,1139538264241840292),(1255,62871706505693199774892168),(1256,106115020243117),(1258,13825794191),(1259,1144046262788145329),(1260,1002769819127077421720738725917),(1262,119860593524916),(1263,855784544716111896),(1264,1139534965237235890),(1265,127558515990565),(1266,62128917299232),(1267,62128917282848),(1268,9445818464106941382829),(1269,1148555905367113890),(1270,436896995362463769),(1271,83015275585544),(1272,508960090515300369),(1274,123709889429532),(1276,83015275585556),(1277,8892402629997260054577),(1279,103366375415972),(1282,508960088904769561),(1283,103366375415981),(1284,508963939007643716),(1286,468412848717242393),(1287,9408979020801700765858),(1288,851279847053607069),(1289,756674562896945192),(1291,99517749108884),(1292,864744459064320025),(1293,105559626096665),(1295,959367338091946117),(1296,92368640614409),(1298,864776896871931929),(1300,7895855029175781105673),(1301,247720521641435143),(1302,1153061709319880894),(1304,100061396803607),(1306,972894631594008597),(1307,999917878962200726),(1308,1044959372659425413),(1309,22542136057878),(1311,508967238012370989),(1312,8302007716801951219860),(1313,990910679572709509),(1315,1126024165952250003),(1316,98962556330009),(1324,76169411045732989051043988),(1325,99517748904069),(1326,127558517104804),(1328,8892168410377017901201),(1330,972895731307806868),(1331,69824827367455),(1332,9445818464106941358256),(1333,468400752277372953),(1334,508933148923707417),(1338,1153060604975915181),(1339,69826572509278),(1340,117657945956485),(1342,8302007728900404797638),(1343,972895730301067411),(1344,631417429234200762587020525716),(1345,106115557138606),(1347,468400752277356569),(1350,109413689344135),(1351,1144046262788087982),(1352,72846082459332233862955144),(1353,1139534415213011140),(1354,7969808689242353901701),(1355,468418346275381273),(1356,1144014922813980820),(1359,69520245214845787398537369),(1360,8597155632980245651604),(1361,1071983720075149383),(1363,1139510222534189209),(1367,1148524020133937318),(1368,1013431976379195542),(1369,124257968619629),(1370,1153060609606951100),(1372,1080990368634232943),(1374,1044962122310688903),(1375,77380587377131808972079252),(1376,7969952822025031950489),(1377,124807187701924),(1378,108308875313160),(1380,124806717800596),(1381,968391031027835033),(1382,9445881521095975510191),(1384,1067447680156934276),(1386,132506654916774),(1388,1040432131183132807),(1390,1008927271266549824),(1391,9371810781190369230996),(1392,42540468498609103542788855944636022918),(1393,9298023808193663434908),(1394,131403921899695),(1395,9445881522744773197999),(1396,100617462079638),(1398,9408852906269715611798),(1399,4685981960860727042096),(1401,1017928977191755954),(1402,100617461899397),(1403,77681785940487368946647176),(1405,9408663735841026490518),(1408,1148524020133961878),(1409,77380661434328480908484770),(1410,9408924972108614082722),(1411,1080980468465541161),(1412,6494006103054195196039),(1413,104465887043719),(1414,9335065929974743187604),(1415,1139516821281816738),(1416,1139532216055480500),(1417,77380661434346623454363830),(1419,7969952822021810364549),(1420,77380661380303427791585442),(1421,9445818439364506919072),(1423,963869838073323654),(1424,1080990366486749295),(1425,999917329071923353),(1426,824258248953725061),(1427,120954735648832),(1428,77380144799411771899838671),(1429,7859263343234412232836),(1430,544758907138954726934582444164),(1432,453139858071396603970599354503),(1433,508960090381361177),(1434,7047444454062500708488),(1435,103366241173637),(1436,508963939007627272),(1437,968389381894357087),(1438,14647012062339038109700),(1439,69825498669118),(1440,123314603042287727034376258),(1441,7822234725107067043972),(1443,1130522268155822230),(1445,436899747496984607),(1446,508942496047636512),(1447,120958359683184),(1448,571992890830749727),(1449,212945636025492529259076435972),(1450,34088551653395),(1452,617050326775963684),(1455,14942159953224739758086),(1456,981897982156210240),(1458,1148557008100139198),(1459,572019282063188038),(1461,83416914683679627309809668),(1462,34088551702553),(1463,990910679573217301),(1464,8523227183),(1465,1148557009039663292),(1466,1148557009375576286),(1467,1148557009375445182),(1468,1139542110049312935),(1469,77077913330981370322133154),(1470,1135025315879510148),(1471,106115557138460),(1472,1139516820879220884),(1473,77380661380308928101482672),(1474,980486898419940586668159139869),(1477,9445881522748330090677),(1478,1139516820879220900),(1479,9445881489759759950000),(1481,17614157431096058850378155918396276740),(1490,990910129817288852),(1491,468418346409599001),(1493,2435096331165020241924),(1494,108312969494662),(1495,468427692124020744),(1497,1157564208629153856),(1498,631425591586592153365460287678),(1499,9298118379386046660742),(1500,8117535783463230546077),(1501,8191322758106854899847),(1502,972895727079120967),(1503,69825498570814),(1504,9371815281487770419216),(1505,30239120154649),(1506,623989487689483388551901184148),(1507,1148557009375469775),(1508,77078356138407532808282274),(1509,1148557009375428796),(1510,855784546460942375),(1513,8892375605650314944687),(1514,1148557009375109293),(1515,981902380337037398),(1516,9445602263833748308143),(1517,1148548762098712766),(1518,77078356138423475190014114),(1519,999917329072046230),(1520,752158315127275528),(1522,1139540462862303419),(1523,9408924967160811716770),(1524,8781690634858913194150),(1525,959372835784401053),(1526,508942496182009897),(1527,3837386668332527419400),(1528,119861063303365),(1529,247715573772001288),(1530,1153060609002537147),(1531,633901773896662832675353378978),(1532,108308875231240),(1533,981897982156251301),(1534,138544975437911),(1535,119688342092277903713206338),(1536,121502545199136),(1537,1148557008100139191),(1538,12617949347),(1539,999917328870326343),(1541,8523368657784918950023),(1542,959366236432547868),(1543,869294244891959444),(1545,7859209291242790887558),(1546,292764215570333727),(1547,7969952822025031950483),(1548,77380661420845722727334094),(1549,77380661434356521609445582),(1550,1144052860663341242),(1551,1135000025098764425),(1552,66498484090639526938181777),(1553,9445881522748665798861),(1555,584376011005927966967250436260),(1556,963817602948472855),(1557,468427692124086289),(1558,468427692862636064),(1560,35737819144214),(1561,35737819144217),(1562,999917878962176071),(1564,17614360195764928077432756407158063108),(1566,9408924972660920205478),(1567,436893149621911583),(1569,1148538315999994054),(1570,262471399174585426130516852764),(1571,292758717542432797),(1572,53332622385169),(1574,2545947935142031040518),(1575,5903647236803349586055),(1576,76472859994752709356159124),(1578,1139548160853287132),(1585,8191327264458147291289),(1586,9445872508400705601564),(1587,1148557009173881022),(1589,572019281996005438),(1592,15436415081),(1593,972865490711117959),(1594,1067415241073754160),(1596,1085495068713197741),(1597,16107503721),(1598,1153060607123431581),(1601,436896997979987999),(1602,132506990731428),(1603,117110136520837),(1604,117110270763141),(1605,972895731307823254),(1606,7859128219301800099880),(1607,8486358058452854882472),(1608,1148557007496159389),(1614,508963937061117969),(1615,121510263562405),(1616,9445872506202488479932),(1618,100617462063261),(1619,7969961830873688367239),(1620,77380144799411771630887057),(1621,47833453879321),(1622,1157564200911634496),(1623,137454457340082),(1624,628941248031101359237451366550),(1625,990910679573217413),(1626,887312492832915590),(1629,972894631594926228),(1630,77380144857966262831538351),(1632,990910679572709523),(1634,72846488539946319787458735),(1635,77077913344508114605703313),(1637,1148557009174118590),(1638,9408879927867479834831),(1639,1139534415213011077),(1640,1144053406526578814),(1641,103366241099924),(1642,9445881521099398504670),(1643,436900847075991583),(1645,436900847075713049),(1646,9335178530960543547549),(1648,292768063391268881),(1649,12752183459),(1650,122602056712224),(1651,69822679605273),(1652,572019281995767863),(1653,8302007727800557535380),(1654,999917878962176135),(1655,8191327264457945718919),(1656,436884901674221599),(1658,1139543212446990500),(1659,8560307180278941778052),(1660,2804215883863232135172),(1663,17593863946257),(1664,572013781887410217),(1668,1139534415213011092),(1669,8191322758109539254407),(1671,1153061706366836926),(1672,9445881522748665610415),(1673,1139528917520195737),(1675,88517196365916),(1676,140203907670182),(1677,138553096519884),(1681,1148557009174143198),(1682,69822679605270),(1683,69823350890518),(1684,572004985794387993),(1686,1135039063399170237),(1687,999919528296767623),(1688,4169459613797343305769),(1689,69826370871351),(1690,62871706577752443885592712),(1691,72845344589573134576918664),(1692,56628540153878),(1694,436884902144081949),(1696,9445881521098123239623),(1697,69521425955105635693084806),(1700,1139543211977179324),(1701,140204713058524),(1705,959366238378950809),(1706,1144037465621381325),(1708,9445872508951737106596),(1709,4169459613798215843917),(1712,100617462005910),(1713,548905),(1715,9335137998564367016093),(1716,76473265944715673285705885),(1717,981897982155882520),(1718,16108011625),(1719,77380661420846272550281435),(1721,77380587633858430155210914),(1722,792726454291046533),(1723,53332622434321),(1724,9408852905718818726041),(1725,131957436235919),(1727,1153060606586691772),(1728,869298644213735593),(1729,572010485164277791),(1730,117110136447123),(1731,968374537145360519),(1734,33539064520742),(1736,468430989786751023),(1739,1148557008368713906),(1741,51682885181459),(1743,9371914347487110922366),(1745,6912925718),(1748,160531986292740),(1750,8301994206003069091976),(1751,139652338819167),(1753,999917878961578119),(1757,1013429776952729733),(1759,391848903789715464),(1760,53332622811168),(1761,8560113505701406646407),(1762,252559716987521837668862312452),(1764,262463237744553761983627837444),(1768,138548129570897),(1769,8892402627796626940069),(1770,572017632325853246),(1771,1008926177124515936),(1772,14905446628856175190060),(1774,9408978994412616089624),(1775,9408852910117267636248),(1781,8560329705974398238855),(1782,8560329705974398263431),(1784,77078245444448234050519202),(1785,9297848146915528572982),(1786,8117526774614708363397),(1787,1134988478413979672),(1788,8781690634857772146857),(1790,132506990731460),(1791,8855193813450605527072),(1792,7969952809929397239961),(1796,810739200848429158),(1798,127006747820144),(1799,56629010030633),(1801,468427692728123400),(1802,107764220035174),(1804,8486358058453056209064),(1805,69825901371479),(1806,463901001410486280),(1808,468427692258238472),(1811,5756032705080064180249),(1812,1153061709319626942),(1814,631425892600390787729026465945),(1815,1085495068713132201),(1816,12148039828),(1817,9408979020801700700329),(1818,981897982156013608),(1820,9408978994411810865312),(1821,436884902143983641),(1822,7822243731756700311687),(1823,62870046285209169761992837),(1824,122603130593312),(1825,100616454529047),(1827,83571339952152),(1829,7969754636150751002769),(1830,103366375415977),(1831,103908211408928),(1833,9445872497404247711913),(1834,1135006623242289206),(1835,1040435979809603719),(1837,981897982155915292),(1839,7859123709654858776708),(1841,77380587633858429484122274),(1842,6678405983748827086872),(1843,1040432130579153043),(1844,1040432131384615062),(1845,10847144917140509089798),(1846,810730956054904964),(1847,8265010639265696841782),(1849,619027450555899340452879679642),(1850,1085464278562291848),(1851,9334876759546322518178),(1852,15089896044747857125382),(1856,436899747228819487),(1858,8892375605650314879142),(1859,77380144848943670346776751),(1861,1139543212043870372),(1863,121510263562372),(1864,1044959372592316548),(1865,633902378470167533840254664852),(1867,55012803184930330922893340),(1868,1013431426018943123),(1869,9335137992516583030937),(1874,1148557008704381135),(1876,8265145769249046364316),(1877,1044951674400448681),(1878,8301845569623447248918),(1879,7342628397935618048132),(1880,11207630870),(1881,572019281996030039),(1882,2150098845719631791801134055735300),(1883,391848903789715476),(1884,824256599484997779),(1886,9335092938925975871650),(1888,1148557006153965730),(1889,77380661434362018630475938),(1891,391830211957825556),(1892,633894820470041541673359917224),(1893,1004424226764587188),(1895,77380587593311189900599458),(1897,9408979015304142626978),(1898,631419546256495266526410383522),(1900,7121267469051774681250),(1901,1153061709319610556),(1903,139102516584605),(1904,77380587593326033643094178),(1907,77380144848956864553672879),(1908,8264843959344669401113),(1909,8707908162161353302184),(1910,1139540462795194525),(1911,626473528865958842727098843298),(1913,77380661434356521609183406),(1916,131948576514089),(1918,68009751991577410062631048),(1921,12818243606),(1925,1139543212043968681),(1926,1130507972356915350),(1928,292749920375586836),(1929,702645111263600673),(1930,15089828503949330817028),(1931,8855473044871222468647),(1933,56630687752217),(1934,15089945617330784911409),(1936,591805464999363113123002499206),(1937,1035951070872674400),(1941,8043708269819782529054),(1942,1085495069048594558),(1944,9335047913926496157736),(1945,9445881522746383933623),(1947,9408979015305954599074),(1948,8117540287062857785477),(1949,22542136057876),(1950,139103053307932),(1951,22541666271252),(1952,12282257558),(1955,1139534415615656142),(1957,887271255979073544),(1958,122106193763037305243140128),(1959,1044962121438535813),(1960,139103322218524),(1961,14905446628856040898589),(1962,436884902144081945),(1963,391848904460853273),(1970,9445881522746383933602),(1973,1126024166355148978),(1975,105565935550637),(1976,5132036479801457706109681142038680),(1978,9445872513898264404125),(1982,508960090381361181),(1983,9335061429123894853728),(1984,139101174407331),(1988,6641530511650326749316),(1989,77380587557299986947023036),(1990,122105418783585388170838045),(1992,53331481591837),(1993,734172511369699361)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2611933 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16aa26dc66d1051 0x14060fe81f70bfa 0x16e2269c4d30f19 0x2972287c22707ee) (w 0x2aca28dc1fd03ee 0x1b222acc1fd03ee 0x52a2afc6ab1996 0x35474b8145121e)) (q (w 0x3d4c3fc831f13fe 0x3c0fd87310e66 0x207440381f7002a 0x15622bac34f09a6) (w 0x11ac091864107be 0xddc41541238922 0xfb4225861107ea 0x146421b874f0842))) (q (q (w 0x5bc40281230aea 0x13fc71d82c9104e 0x17641da89e51666 0x201c00a800f0032) (w 0x134c0e88491103a 0xdde1c687d28247 0x1f4a1f7c3ef0245 0x641f78809070a)) (q (w 0x48e0918015001e 0x3540a08ac51749 0x10e02182d88283 0x48c16cc2631001) (w 0xe3c34c4123904e 0xfd629884cc87df 0x1a22210c5691561 0x10f45a386070a66)))) (q (q (q (w 0x4e42b381330812 0x45c00a801909a6 0x15d63398c188ab3 0x14bc22581211055) (w 0xd3c18f80ff09da 0x20540fb81fb0772 0x4e40b788050246 0x173400e84d30386)) (q (w 0x48600a8019001e 0x2fc42ac849b0b15 0x13b42978a93022e 0x6418f89ff01fe) (w 0x15660fb800f03f6 0x112c41583770769 0x3c0b7880506ef 0x16461a780150032))) (q (q (w 0x16442dcc0ff0639 0x48416b87690ab2 0x20540fb81fb0b5e 0x4e40b788050246) (w 0x5400e84d30386 0x16e2090c00f0032 0x134c09c81f703f6 0x70c1bb800f0032)) (q (w 0x5bc402801d09a6 0xdde00a8019001e 0x3e2c5f883ff0b89 0x3fc2768a93022e) (w 0x20641bb834f063e 0x7ec26981390242 0x20540fe81f903ee 0x3c0b788050246))))) (q (q (q (q (w 0x48616c80150032 0x3c0b784251009 0x19ec2dc80150032 0x4842698139180a) (w 0x3c00c81f703f6 0x14c41264121904e 0x48c40a880d03fb 0x64007843b0242)) (q (w 0x3c00a884f002a 0x2a4c3a741218032 0x48e3ad812107ae 0x139c126c4ef0e9d) (w 0x268409083db07b2 0x375c0e881bf1ad6 0x10b421984390246 0x35aa16cc4cf0242))) (q (q (w 0xe343ef4377849a 0x15660df87de884b 0xf642b481190e9d 0x40c59d45918242) (w 0x2e9406a814513ca 0x4841ed83d907ae 0x16446eb82d908b6 0x48421c842d0866)) (q (w 0x16e6565884e88b7 0x1d3c2dc845b0f31 0x1f7a22dc12107ae 0x1d741c38329021a) (w 0x18446fc45b988b6 0xf74635869d106a 0xb4c3a4812107b2 0x13b43a745e9876e)))) (q (q (q (w 0xa843ef85571bae 0x10b421984390a8a 0x17c622d875d0242 0xb642f884250bd1) (w 0x16e4404845b0eba 0x10e4219842d06ee 0x48c2b942d98242 0x48421c843308b6)) (q (w 0xf6416c84e2884b 0xb66212812107b6 0x4b44d083951011 0xf642734425899e) (w 0x934212812107b6 0x10961ca87de849b 0x1d3c0a0853d0eb5 0x51c0a481c51cb6))) (q (q (w 0x48421684330872 0x50612687990922 0x93c166802b0405 0xc94088810714da) (w 0xf443a3838f0282 0x9343cc80791672 0x40c284884e8283 0x6e43ef42039012)) (q (w 0x5041018149059b 0x9343cc807906f6 0x1d3c27684c88283 0x67c3ef420381aa) (w 0x375c10181471e76 0x178c3a480790282 0x10cc1ed83d70b96 0x1e64090842d0872)))))) (q (q (q (q (q (w 0xaec31c4141849a 0x18f40a085c50b82 0x48421983d907ba 0x68434b41418d26) (w 0x14243ef81030292 0xdec03c84251012 0x1d24309824d0f32 0x1d6a0cfc141106a)) (q (w 0x10cc16c8b610d7e 0x686090842d0872 0x3604198817113fd 0x10944044171860a) (w 0x2d840cf81a102e2 0x10b421c843305b2 0x1f7a0b8c37b0242 0x375c0a088350b9e))) (q (q (w 0x10e4216843302e2 0x1f7a0a0c84f0242 0x375c0a0869b0aae 0x10e4219842d0246) (w 0x19dc72d41238242 0x15fc28a81b3099a 0x1f7c2a283d70af6 0x1d742b48dd70922)) (q (w 0x10e421684330246 0x5063a784ef0242 0x1e642a283690fbd 0x1d742b48dd70282) (w 0x10b421984390246 0x157426541418242 0x1d3c09083db07ae 0x13ac081814501aa)))) (q (q (q (w 0x4841ed83d90282 0x10e42198377059a 0xf640a084e3085a 0x1d220b8c12107b6) (w 0x6b403c8e5b06b2 0x4cc1018145028e 0x13c43ef87990206 0x2d8427181711bae)) (q (w 0xf5c219842d05b2 0xf640a084eb0872 0x48c3ae812107b6 0x50657281e28247) (w 0x1d6a0b8c4f307e9 0x10b40918bd702de 0x67e09084390866 0x33b20d0c56719d9))) (q (q (w 0x144400d42038ac6 0x9362cb83ff0cd6 0xaee0a48c4d0295 0xb3636e84b30695) (w 0x96a16cc6731ed5 0x43d44325846a 0xd6607884c88697 0x33b4093817507b9)) (q (w 0xda633284ef09ca 0x20121bbc12912d1 0x20121fac1250252 0x2012212c08100f6) (w 0xee222dc07f010a 0x28ea168c2d10376 0xffc08e45b98372 0x173e01d8f38823b))))) (q (q (q (q (w 0x173a2f4c5ff0b49 0x17c6078803115ee 0x211a107c20f0eb9 0x15e42ef85971bda) (w 0x1d9c43045f38b96 0x83c42345fb91f2 0xce2107c5df0be6 0x291c11b827d068e)) (q (w 0x17ce0978bd3061a 0x211c30bc20d10c1 0x1fc231fc5df0c3b 0x211c3e78f3b035a) (w 0x354461820d01f2 0x1ca32ac7ab10c2 0x163c2c985210a5a 0x19564b1865480e7))) (q (q (w 0x16022fdc5fb1185 0x7943c286658926 0x131c28a815d0356 0x13bc264803b1b3e) (w 0x36444b34677895e 0xd441a9854b076e 0x15e43f887cf070a 0x76443c81f111ce)) (q (w 0x15143c28b230c3e 0x15f423084930916 0x20ac0ad81ab0b02 0x131c28a88b111e2) (w 0x13bc264803b1b3e 0x195433b888f095e 0x56e2fd88dd1186 0x13a423d850317f5)))) (q (q (q (w 0x23dc24183ed0cae 0x2ce420d84170586 0x131c0ff884704a6 0x168c1ef8aa11976) (w 0x13bc264803b1b3e 0x23744618655095e 0x7c60ad80630bf6 0x7c40438baf0f09)) (q (w 0x12bc27784c907be 0x17ec46e88c30caa 0x2fc20adc15b00c6 0x187c273850308ea) (w 0x367c0ad857903e3 0x13bc26484c70076 0x195446184af1056 0x7c625781f082b7))) (q (q (w 0x19ac282811d17e1 0xf5410781f10196 0xec257882b0af2 0x11ec271420f8b36) (w 0x279447b43d58b82 0x15e603c861c88c3 0x1fc40dc81030292 0x23e22fdc15b0f56)) (q (w 0x17ec46e4677961a 0x230c25786550cee 0x1e417c88468bf7 0xfb423b84170cae) (w 0x120c2a288f709d2 0x7142c0857d13ce 0x149c29e8bf10f9e 0xf7c61587850a2a))))))) (q (q (q (q (q (q (w 0x194c5e086c48d03 0x13a2329c63d0cae 0x15ea362c47708f6 0x2c2366c415177a) (w 0xb0439d80971b66 0x14a4281826d05ce 0x194c3628bfb0c76 0x1b34241849111ee)) (q (w 0x15dc61587850d02 0xf7c65d815b0f56 0x2a8410785150b46 0x131c01d85fb03e2) (w 0x230c32a84af0992 0x19dc46e403b9056 0x195446184af0076 0x83e03c8bee8077))) (q (q (w 0xf7c173cc07082d 0x1eac2bc88c3095e 0xc4c430457982b6 0x120c32e867b0cd6) (w 0xee4230857f0586 0xd3c668888f03a2 0x195c6e98a608627 0x11c43f881b908c2)) (q (w 0x19c43378bf108f6 0x12bc41583130d1e 0x13b446e815b0f56 0x230c25f85a30b36) (w 0x15e447c803b0a8a 0x56c3d58c2b0f0a 0x230c1ef84ed11ba 0x23e2189c63f0076)))) (q (q (q (w 0x11c0a445798bfa 0xcd443c459b80ce 0x1e412782190442 0x199c4738617108e) (w 0x7fc2bc85a51bfa 0x56c3d583130c7e 0x17ee0dc87f08af3 0x15e447b84910b02)) (q (w 0x19541898ba50a2a 0x13b446e815b0f56 0x1eaa189c8c30076 0x13b446e815b0bf6) (w 0x33e22bcc8c30076 0x105c0a480290176 0xfb403c8f3b00ca 0x15142f384eb108e))) (q (q (w 0x279c2be848b11ee 0x12bc0ff88b10b02 0x13b446e815b0f56 0x2e9428a85cb0076) (w 0x195446183130b42 0x1e40c746178af2 0x124431fc5450c77 0x178c47b8461108e)) (q (w 0x239a230c5cb0bc2 0xc4c2bc84610c2e 0x23740ad87ab095e 0xc4e461803b09da) (w 0x1fc40dc81031475 0xec27688dd0626 0x18740ad87ab1186 0x56e1ff8a7c8077))))) (q (q (q (q (w 0x103c2068ce5031d 0x30406481948627 0x103e2838176881b 0x3e32230c4b3182d) (w 0x177c543457996be 0x234400088f88c2f 0xee461803b0c3b 0x1b0a329c1b30af9)) (q (w 0xf141e4830705e2 0xf8232ac3651212 0x158c43244418882 0x3b607681708cef) (w 0x5c625980e7098d 0x58c26380331655 0x77429880ed18e6 0x19ee0dd8ce083bb))) (q (q (w 0x19da340c6b51705 0x13b42638cb31f12 0x139a366c4b50a42 0x11344ee46cf824e) (w 0x33aa238c50308e2 0x10d42ba46d387c6 0x10bc29a80928aeb 0xb0616080a48127)) (q (w 0x131a080c12b0201 0x155c3eb46df9802 0x1bb66e28d8c8dd3 0x26e21e9c49907a5) (w 0x35479d46ef836e 0x1bde68785928deb 0x217a180c301078d 0x2c3c767471b819e)))) (q (q (q (w 0x17fc76542e585ca 0x213c2d68ced1312 0x3c40708101042e 0x12bc27784c90226) (w 0x7be0f789dc8227 0x148433b80c1098d 0x37b47a7884f03de 0x177c2cb815b105a)) (q (w 0x172c25784ed0b3e 0x1394285866a842f 0x19aa062c0c1018a 0x132428281f10196) (w 0x165c25780c5098e 0x2fc42ff8dfc818b 0x31408e89dd0197 0x21746f68f4f109e))) (q (q (w 0x177c2ec8597105a 0x7c62e587f90b3e 0x1c862ab83950d39 0x1f5c42488610c22) (w 0x137c09788e10b82 0x176442e85970b96 0x2fcc733884889bf 0x37b47a7884f0fae)) (q (w 0x104c27787910b2e 0x37b47a7884f09be 0x165c2ef882d0b96 0x155c0dc81f10b3e) (w 0x7c427787910fae 0xc3e1878ed483e3 0x38bc18781f110c1 0x21746f68f4f109e)))))) (q (q (q (q (q (w 0x177c2ec8597105a 0x172c25787f90b3e 0x7c410b885483e3 0x131c6598e6c83e3) (w 0x7bc29086770406 0x3120f7c4af02b6 0x9d41884217801a 0x1724653866b0c72)) (q (w 0x33b4202850b06da 0xc4621784af0606 0x1cf40e28f3b1059 0x3c401b87b50f22) (w 0x32cc264852901aa 0x85c188884f07d2 0x21542cb84af0ff2 0x404273431183de))) (q (q (w 0x3f642780fd080a 0x1e44209c1c51e75 0xdc41680fd01c2 0x1ed42d285ab0bc6) (w 0x131406a853b08b2 0xc444ee8bf11976 0x7bc42a8597095e 0x20b42dc8790806f)) (q (w 0x3f40ba810081fb 0x40c1ea85e30fae 0x215401b898907fe 0xde2cb84af03de) (w 0x281459c8a490625 0x7c4257882d00f2 0x13b442a84ef0f22 0x279207ec85d006e)))) (q (q (q (w 0x5d642e85451492 0x19ac52387bd0a25 0x16a425f8bf10ce6 0x178c2cb830f0412) (w 0x8262ab89e483df 0xc460dc885d10c2 0x165c257818903dd 0xc443eb41ef8bc6)) (q (w 0x21543fc817503de 0x213c277879109da 0x165c01b8ded1e9e 0x1f5a01bc0fd0bc6) (w 0x218427688551222 0x17cc42484af061e 0x38bc6f68f4f109e 0x1fe42cb80370bc2))) (q (q (w 0x3145f88e1481fb 0x47431e85af01fa 0x17846f68f4f109e 0x3f63fc8597006e) (w 0x3840628bf10991 0x26da062c4af09de 0x178431e8597126a 0x259a070c0fd006e)) (q (w 0x94c1c881758546 0x6e42ab8c2d1c26 0x1e427688550fae 0x2fc40ff84fd042e) (w 0x18042d28c8507be 0x216442680e104fe 0x4742cb81f10ff2 0x3f441680370bc2))))) (q (q (q (q (w 0x93c4f1841681c3 0x238410c83ed00f2 0x165c2d788611c12 0x38320f7c5e10c7a) (w 0x2dc438642178c7a 0x21241f787290502 0x18441fe8251049e 0x170422f82190482)) (q (w 0x1e420b8a9715aa 0xfa4427803f080a 0x133c42c821707be 0x3842f085970b5e) (w 0xdc07e882d03de 0x302c21c40e183e2 0xfa45f88101018a 0x44a062c4af0ff2))) (q (q (w 0x44e2f08dfd0c02 0x1e4408984ef0189 0x178408e80fd01c2 0xdb42724037806e) (w 0x794680884a818b 0x93c03b876d015a 0x169c775822103fe 0x36cc02c88490286)) (q (w 0x1cec2748b2306d2 0xdc42b81f10ff2 0x3144308933105a 0xf8c27783e90202) (w 0x2d4442540e1895e 0x1a3c48f86bd069e 0x131c4ab81b310be 0x140c42a87d701fb)))) (q (q (q (w 0x24cc07085630a16 0x13bc08080c510c2 0x2fc41f183e9095e 0x131c0dc86f481c3) (w 0x158c28188550fae 0x30d420b4113895e 0x1e41ef81f1095e 0x1e445f8882d0226)) (q (w 0x40c5ef411381c2 0x7be2d886968287 0x151436882179146 0x5240a18f3b0176) (w 0xfb41fb87331492 0x2a5c20b845f0916 0x213408984ed10aa 0xdc42b81f110b2))) (q (q (w 0x1e45f884fd07be 0x38641680e10f22 0x1022089c4bf169d 0x44c0a1cc431a5e) (w 0x2fc4070886106da 0x3861f1863d006e 0x4041f68a0d0f21 0x7c425780c509c6)) (q (w 0x21842b7811307be 0x20b41f183e90c7a 0x62c69c88488227 0x372213fc7f90206) (w 0x94445182810546 0x2ec0f78251849e 0x6e41c88f3b0292 0x9fc5ef85450fae)))))))) (q (q (q (q (q (q (q (w 0x1e420b83ed07ee 0x13bc276879110aa 0x215c0f88859109a 0x20b41f483df006e) (w 0x1b7a089c0e10226 0x1f5c0dc8f3b01aa 0x12bc2a2856710aa 0xfb413f84e883df)) (q (w 0x1e41ef81f1082e 0xdc42b81ef04ff 0x44c070882d07d2 0x1e44080898883df) (w 0x12bc070811303de 0x72c72740e187d2 0x19bc3da88550d1e 0x217c68984671622))) (q (q (w 0x1846e14113870e 0x2c8c4d184950606 0x2182030c4ef095e 0xf8c27780c50226) (w 0x1844248bf1095e 0xdc1f480e10202 0x212c133885e80c3 0x24d407084ef00c2)) (q (w 0x13bc08089890c7a 0x1a5a030c3e9095e 0x127432b86110dd2 0x2184615876d05f2) (w 0x119c42a81d1075e 0x179c030879107be 0x11fc16040c583e2 0x1bc03386d081c3)))) (q (q (q (w 0x138a0f7c18f0227 0xd62160c4af09de 0x40442883e9095e 0x11bc067847109d2) (w 0xc3e0e285808607 0xc3c3c884ef0605 0x14f429787b510aa 0x33c28a848310a2)) (q (w 0xc0c58888508607 0x238402f84068607 0xc4e35b8cd48623 0x217a1acc91b1215) (w 0x11bc1ac43038606 0x10d4253435988e6 0x33a44244369885e 0x30c430821b18c6))) (q (q (w 0x10d42b189990346 0x33c2d7863d0962 0x1a3c2fc86408187 0x266458680c30322) (w 0x2184309836909da 0x18f425883030906 0x30e06785cd0cde 0x30c1b681a3094d)) (q (w 0x21442d7885f019e 0x30e31e842f086a 0x217c4288037019d 0x1a32061c0c310ae) (w 0x1a72067c68f0c96 0xb920c8c557071a 0x1acc761421b8d7a 0xc0e3598f6485cb))))) (q (q (q (q (w 0xda62ab81b90afd 0x35520d1c5690345 0x1af477043af8856 0x18a42b78b7487ab) (w 0x4762f0811c885f 0xff21e9c3d30b15 0x117e20a841b008a 0x212a233c3951091)) (q (w 0x24d42f380c504ce 0x1b445c240c590ba 0xe4459f817484cf 0xe341db8f550506) (w 0x19620bac5570372 0x217c30886bd126a 0x11c642e84830d3a 0x2ec36d80d91889))) (q (q (w 0x11fe214814b0292 0x1e441682351ce9 0xe54424847f00c6 0x217442c884d08e2) (w 0x1af41b0403f807e 0x1ed442f837b03be 0x1fe401f8517167e 0xbec28a85570372)) (q (w 0x216424281751096 0x15f4248885d109a 0x35dc3b681b91b82 0xcd201fc3690aae) (w 0x21421b0c30d025e 0x35d412d8bad174a 0x14541b0884f0106 0x1fe41ea885e872b)))) (q (q (q (w 0x2c3442f43d58a2a 0x129e0788b16892b 0x3c427784af1359 0x194a080c101097f) (w 0x132426289570a2a 0x21544c487d717e2 0x13942b6854515da 0x137e08084af09de)) (q (w 0x279442e893501f9 0x2c442628bf10cde 0x21543eb81b310be 0x137c43085450ac6) (w 0x13145f88d130f6a 0x12bc277885f1622 0x20b42f3806081fb 0x16dc2d982211642))) (q (q (w 0xfb401b885703e2 0x3f459184e91092 0x13bc2578b11098a 0x217c26f88610202) (w 0x40427784af1312 0x3de07b8e5e80c3 0x1f5a07ec55719ad 0x1514030879119b6)) (q (w 0x14b44ee41018a2a 0x140c08088550ace 0x312080c4af098e 0x2c443da830f0922) (w 0x1843c8885f0a7a 0x215c13f882d0a2a 0x1843c8803707d2 0x12bc263810110aa)))))) (q (q (q (q (q (w 0x3162ab8cda806f 0x125425780370991 0x14e442f4037895e 0x40425789ae8203) (w 0x3dc01f87d68203 0x9fe0308791006e 0x7140a28103146d 0x9fc06a87910f6a)) (q (w 0x99a187c061006e 0x15143eb810500de 0x5140a58041061e 0x213413f87b5038a) (w 0x354030879110b2 0x159c4ee427f806e 0x40c558430f8ac6 0x6b426fc145092b))) (q (q (w 0x1f5c03080d50f22 0x9fc42a830f006e 0x33b407b44e38202 0x215418784e30f6a) (w 0x12bc01b810104fe 0x4061c38f54806f 0x1843c883690fad 0x9fe01b84ed10aa)) (q (w 0x8dc12b81df017d 0x2e1427583950f6a 0x1bc17a88490da2 0x434020810500c6) (w 0x52c425882d0206 0x5d40628f3b028a 0x1f5c2ab81b9007e 0x122c24984850eda)))) (q (q (q (w 0x2164426827f0906 0x21540308791095e 0xf52020c03709da 0x2fe17c8395045e) (w 0x212c05f8d251091 0x21740ba876d105a 0x37046248a3b090a 0xfc1b480c513ca)) (q (w 0x216442685570372 0xa0c1db40bf8206 0xc3e0e78cfe84ff 0x1843c880bf0fad) (w 0x2fe01b84ed10aa 0x213c24180991c7d 0x155c01f8369034a 0x2e43da80630fae))) (q (q (w 0x19c4268009017a 0x1db452481bd0292 0xdc2768855061e 0xfe02080610f22) (w 0x212c2ab838d034d 0x2401f81df0fae 0x19c0de884d0f6a 0xc3c3b68a490292)) (q (w 0xdc27688550082 0x2e1201fc0610f22 0x3e44368809997fe 0x524033803f01ae) (w 0x21644268a49037a 0x215402080610f22 0x105a01fc03709da 0x12405ec4190882))))) (q (q (q (q (w 0x21345ff87230da2 0x4f470980bb10b2 0x1843c8803f0276 0x7c427688550082) (w 0x2fe45d241a5806e 0x2e1428a86d10092 0x7c442c884d0afa 0x69401b84ed10aa)) (q (w 0x4f405d80d501b2 0x1843c8803f0276 0x42c3eb41a58082 0x69c15d82e6834f) (w 0xfc09e813b034a 0x12bc4268041017e 0xfe0f880610f22 0x11c2020c39f07a9))) (q (q (w 0x5d442581b913ca 0x2fe4268859090a 0x8643da8f0d1ee9 0x2ec23f82510dc2) (w 0x1e479d8a3b0216 0x1af4770898d105a 0x10428a83910ff2 0x213442c81751096)) (q (w 0x370424289e510ba 0x217c1b480c50372 0x212c17d80bf08ce 0x2794242885d02ea) (w 0x21340dc83691b82 0x1e44624876d10b2 0x7c401f854509ba 0x18401b84ed10aa)))) (q (q (q (w 0x15b47b840378fae 0xdac1ce89c31c52 0x19b449c86b30d12 0x218403087f910be) (w 0x2e9201fc515006e 0x34490404187d2 0xfc648885e817f 0x308a01fc03710c2)) (q (w 0x279442e813b8d5e 0xdb442a81d110be 0x1843c885450ad2 0xfc425803710c2) (w 0x35cc15f89bc82eb 0x1d4a0d2c66d0d52 0x263c23588490512 0x1a3c2fc860d0c82))) (q (q (w 0x21341bd8f55069e 0x10fc28a87f910b2 0x279427f84910cda 0x2e4c08f41a790be) (w 0x1f5a128c4ff0e86 0x3d5412882bb8aaa 0x19042fc80dd069e 0x19c0d386ad0c22)) (q (w 0x12444f2818f00de 0x133c42c884d0aee 0x5d44258515095e 0x4ec42e866d087e) (w 0x217c01f803710c2 0x7440f880610f22 0x217c0d286b110aa 0x218403087910ff2))))))) (q (q (q (q (q (q (w 0xfc4258515006e 0x3042c841a782ea 0x2bb46768cb3098e 0xf4a128c4af09da) (w 0xdc43084ed0d6a 0x2122173c1750a2a 0x40c09887d71862 0xdb60f0858c86d7)) (q (w 0x6921cac485187d 0xdac42543d38d5e 0xf4c42f436b807e 0xdc430851502ea) (w 0x3ab42c643d58ff2 0x1e4406184ed092a 0xf5442e851500c2 0x10660ba803f1096))) (q (q (w 0x3dc21fc0410245 0x5d41ea885d02d2 0x63405a41698a2a 0xdac27580590162) (w 0x1db441682df02d2 0x63c031807500f2 0x6dc20c88550922 0x144c06187d702d6)) (q (w 0x1843c881f1095e 0xfc42583d510ba 0x1663fc851502ea 0x5d4257836b1a15) (w 0x2405c843e8163 0x5e44268103028a 0x12440c7806700de 0x7c425783d510ba)))) (q (q (q (w 0x3dc01f884b03a2 0x1644ee88550162 0x1e4428a8175034e 0x10dc3a940b180c2) (w 0x2c427583ed0187 0x21540e889e509fe 0x7c42578859109a 0x2174030879102f2)) (q (w 0x5d401f884b07aa 0x69c02c89dd08ba 0x2a40818eac8163 0x2c42768aed0232) (w 0x2184257805913ba 0x1843c881a7006e 0x217a02cc51502ea 0xdc43080590cda))) (q (q (w 0x7bc082814480b3 0x133c39987431726 0xaec0c7806700de 0xf4c42e849113ca) (w 0x215428b851910be 0x21842578859109a 0x14540ba81f1006e 0x1643da81c30ff2)) (q (w 0xfc42580610f22 0x18402c86cc807f 0x94442e4059807e 0x5d428a805905ce) (w 0xfe01f803710c2 0xeda02cc2bf0c71 0x84c4e440a9870e 0x1d3a058c71d01be))))) (q (q (q (q (w 0x3de060802f009e 0x5a609481250e9d 0x5d61a082910e31 0x28840a3418d84b6) (w 0x7be1a5879c834f 0x4e41c683851bed 0x211416983b701e6 0x3ad20f8c00111ea)) (q (w 0x52416581050216 0x9460db83b50772 0x416082810b0da1 0xa462cb82131d21) (w 0x1ebc15dc2bf0671 0xd044c142cb847a 0xb7c066850885bf 0x30428440c7818e))) (q (q (w 0x19ac1a283471306 0x31e1828597018e 0xa6c18f80e70521 0x8f413e82130b4e) (w 0x6400683050b2e 0x30419a4291818e 0xc7a16fc291060a 0xa6e10985a70536)) (q (w 0xa6c173cae504f9 0x31c14885c305be 0x31e18285970032 0xa4610a87f314b5) (w 0xc7c13e84bb15e5 0x101c3f98601086a 0xb7e00582150b4e 0x3bbc0678e8f0b49)))) (q (q (q (w 0xb2c31c89c70bfa 0x17142e1805d0806 0x165c40783050482 0x208a067c0c70e9e) (w 0xd2e0fb81210816 0x3c843d7436b904e 0x1fcc18f89c7047a 0x165c067800b042a)) (q (w 0xd7c13e40cf860a 0xf9c14d831f0c1e 0xb7c2d485a70fe6 0x7e412083d9042a) (w 0x165c2e185c10f5e 0x39ca16fc0c7060a 0x18c44c780d1138e 0x203c0678d970cda))) (q (q (w 0x33e16f83050b2e 0x165c10987f30535 0x2a342e240d1860a 0x1d6c18285970482) (w 0x165c14880cf018e 0x5a067c36b060a 0x19ac2588bf10bd2 0x101c02e8339068e)) (q (w 0x31e413e83050b7e 0x33c218859717a6 0x8543ad42918c4a 0x28e41eb42df8482) (w 0x17f416f43478b52 0xa442e28241068e 0x33c2188597018e 0x9041a38bad0b4a)))))) (q (q (q (q (q (w 0x31c2cb82910b8a 0xd1a148c0cf0862 0x170412083d9042a 0x10c406385970b86) (w 0x67c3af42df819e 0x100e1a3821507ab 0x84c14d84bd0b51 0x2a3c350898f0cd6)) (q (w 0x171402e82cb0672 0xc142cb84030482 0xb7c0678431018e 0x93a067c2df0522) (w 0x1e6410c80790bbe 0x1d241ec8acb15aa 0x7fc1068215175a 0x33c06383470806))) (q (q (w 0x1e439b42918b2e 0xa6c12e87488537 0xfb41ef89730f1a 0x170c68c8c1d0c9a) (w 0x11f41a4834b0b52 0x7e413c81211046 0x31c148800f03ee 0xc1406784af0cd6)) (q (w 0x101443941f98b2e 0xd7c312860e84f3 0xf9c18f85a70022 0x165c1eb8039175a) (w 0x16a410a874e8523 0x34413e89b30522 0x17142e08349047a 0x9e40fc80c7060a)))) (q (q (q (w 0x183a148c597019e 0x19ac11e8e850cfe 0x444d984b504fa 0x169c3f983e7063e) (w 0x3441ec82150b52 0x9e40fc80c7060a 0x33c14883ff0b2e 0x7dc28d8cf6818f)) (q (w 0x9e40fc80c7001e 0x208a063c597019e 0x12d44f040cf8242 0x441f384d881a3) (w 0x31c2f088be8243 0x48610a812083f3 0x48a13cc4a11df9 0x2302148caf506c2))) (q (q (w 0x1c7c38584fd0242 0x2e9c220848d090e 0x7c44885970536 0x20dc3cd836107b2) (w 0xffc08481f90522 0x172c19184cf080a 0xfb42f080cf0bc6 0xcd20fcc0c70b7a)) (q (w 0x4d61828a8d026a 0xac2208f150e4d 0xb4c14d8617174e 0xe6c0608a168523) (w 0x21fc09a8331066a 0xfb4182879b0522 0xcd2165c8b51122 0x20dc1658af502d2))))) (q (q (q (q (w 0x33c2f185cb060a 0x7e406385bd0bc2 0x2bd475c8eae83f3 0xa6c3ce42cb860a) (w 0x7e445f42df9072 0x23d20fcc0c70bc2 0x31c2f081f90002 0xcc41cf8a82868f)) (q (w 0x4d6182813512d6 0x31c2f083471199 0xd260008844868f 0xd246b182910f51) (w 0xfb42f185cb0002 0x178406785bd0596 0xa461a381f9018e 0x1402381c316d5))) (q (q (w 0x1884143822d1e9a 0x1b8c32182050556 0x17e437f87350dfa 0x16ac38f87270e4a) (w 0x7fc01584870882 0xf7c5368a87174e 0x232416f82d300f2 0xc8c14888390f3a)) (q (w 0x178c2e585970b5e 0x33c2de82cb07da 0x161a380c70bc2 0x14015c1d71119) (w 0x33c2de82cb026a 0x160fc80c70bc2 0x9ec28284590021 0x14ec0b941358082)))) (q (q (q (w 0x1444102c3e30996 0x4bc36e82cd049a 0x304c335813507b2 0x1420283ff095e) (w 0x33c182859703f2 0x812002c0c70bc2 0x37209ac511095e 0xdd43048b810a7a)) (q (w 0x15bc0f1867902e6 0x13b409a801b08f6 0xb3453f84eb0a22 0x31c2f0812f0dba) (w 0xc14257866b000a 0x48c3af41358b2e 0x7e622c8d2c8247 0x85413d831f0cfa))) (q (q (w 0x1a7c02c42058082 0x13ac2e4833908f6 0x812116c1310482 0x39c09a420581f6) (w 0x19ac11682050246 0x17841828597095e 0xc7a091c005018e 0xaea09ac21306e2)) (q (w 0xc1413e81e3047a 0x1406385e1019e 0xd5c0a08a8283c7 0x141828983142e) (w 0x8b60a0827c840b 0x25ac50b824d868a 0x31c2f080cf060a 0x165c52380e7000a))))))))) (q (q (q (q (q (q (q (q (w 0x285c126831a8523 0x33c18285970cd6 0x93600280c70bc2 0x178406783050459) (w 0x1fba116c005018e 0x3ada15dc7e30002 0x1ecc08d871116be 0xee4169883f1072)) (q (w 0x3d5c421411b836e 0xa0408d82cb919a 0x6dc1da83b90712 0x1e1c0d88b4c8237) (w 0x1c08d878f0f4e 0xd3c1ae8459099a 0xcec0ff831f0b56 0xb4c30b400787c6))) (q (q (w 0x46c1a488388237 0x165c00381ef0596 0x31c2f085e3060a 0xaec015822d0246) (w 0x84c30540078246 0xce409480068057 0x9042e48639131e 0x31c2f080cf060a)) (q (w 0x8b413a842b000a 0x8142cb83e30056 0x46e1698642800f 0x9340038a5b07b5) (w 0x31c2f080cf060a 0x263c19840078522 0x33c18282750c72 0x9042e482e70482)))) (q (q (q (w 0xc1400380fb085a 0x1406385e1019e 0xf8c015842b0522 0x2a0c50340078b2e) (w 0xb6402c41ef8736 0x1a6430e422d802e 0xc141bd822d0c5e 0x172430880070bc2)) (q (w 0x48c00285970482 0x6dc3d64007818e 0xc1400383308247 0x4a456c40078482) (w 0x1c64483d4845b 0x1e14880c70bc2 0xc1472b8ae503dd 0x172406385e1019e))) (q (q (w 0x93600285970482 0x9d62848ae903dd 0xa4606385e1019e 0xd5c54183630281) (w 0xa4406083d5166e 0x17841828205049a 0xf520a0c005018e 0x17841828af5045a)) (q (w 0x22cc56f424d818e 0x2302148c305142e 0x37c12642bb800e 0x38c07a83d48597) (w 0x2c41658ade859b 0x8f473b40b1849a 0x18cc4e383188597 0x85409082cb0b92))))) (q (q (q (q (w 0x165c068813107aa 0x31c2f080cf060a 0x1f82165c2bb000a 0x1e6c45a80791b7e) (w 0xb2c16cc1d7106e 0x1c06385e3049a 0xb62126c2bb0282 0x178c126812f024a)) (q (w 0xaec0a08007018e 0x9340a080b0849b 0xdc46bf802a8163 0x160c2b381e30036) (w 0x19ac27584fb0ce2 0xb6406884b714fe 0x1c0a0824d0162 0xaec06385e3000a))) (q (q (w 0xce2015c597060a 0xf5412085c900b2 0x2c416c80d10242 0x140038141049a) (w 0xaec06385e10bc6 0x1660158597060a 0x1a64447811b11ed 0x1a2c2c2868e8237)) (q (w 0x17e408d883683c7 0xce44e3837b03c6 0xc1430885bb0c66 0x13a42758661019e) (w 0x2c416c80590ace 0x1c0a082bb049a 0x178c2e580050bc2 0x2cdc1ea411b818e)))) (q (q (q (w 0x172411e8241138e 0x178400280cf0236 0x165c18282bb018e 0xb3418f411b8056) (w 0x398c1ea8541042a 0x172411e8241138e 0x1b1c27d8b470d8a 0x33c02c842b0236)) (q (w 0x93405882d901a2 0x178c00280070282 0xc1415d80c70bc2 0xce202cc02b0b2e) (w 0xf5412085c90d46 0xb64068856f0242 0x1c0a0824d0162 0x31c2f085e3000a))) (q (q (w 0xac2cb83050576 0x3fc09a411b80b2 0x1ac44bc898f0242 0x13a427d80a31d4a) (w 0xac02c866d0236 0x93405882d901a2 0x1400381410576 0x31c2f085e3019e)) (q (w 0x38d2002c597060a 0xa2a003c5210a5a 0x7ac14b402b81ce 0x37f464f840a80b3) (w 0xc240cf40b18bfa 0x31e19082150636 0x256c223844b104d 0x2032068c39d0d26)))))) (q (q (q (q (q (w 0x640b788050896 0x331a07fc015001e 0x3fc413411b83c2 0xca4735832a8243) (w 0x5be35881a48283 0x33a0cfcf2d019d 0x1acc79941e18a02 0x8f62978f4683c7)) (q (w 0xe8a120c52f1efd 0x1740b2424d8d72 0xa2e09683f482cb 0xaa14bc39f1319) (w 0xd2c75e402b81e6 0x3a60ec80e88577 0x80a100c0fb0401 0x12dc3674203896a))) (q (q (w 0xb362b783588597 0x38b20f7c39f03dd 0x1abc30242d99f02 0x95624d825485bf) (w 0x24a156c5ed0559 0x175c2fb400d801a 0xb9e27985f08127 0xa42107c5d7041d)) (q (w 0xe4c12c42919c62 0x94603c825084b3 0x29219dc1cb0511 0x29605b80af0566) (w 0x23e2159c5d311c9 0xabc0bd43479a52 0x35ba0bdc6570b86 0x2c621a4c6b50ce6)))) (q (q (q (w 0x4844c7434b931e 0x27ac15785c286b3 0x441ea42af8cbe 0xe6e2ef884486eb) (w 0x6721d1c26d15c5 0xca21f3c53706e6 0x15a467643f5867a 0x106635d8ca0880f)) (q (w 0x5ea072c0e51981 0x165c10a820d07d6 0x5ee2f08dfd190a 0x16321f5c0011171) (w 0xf12218c49b0ace 0x34413e809505c6 0xc1c0ce82130996 0x24240ed83210cd2))) (q (q (w 0x20da04ac0f906ca 0x230221fc8450002 0xb342c9444189e6 0x119e0f38e4a888f) (w 0x11ae47c892f0fdd 0x972238c5d115dd 0x11ee10687fb12b2 0xfea23ec20d10bd)) (q (w 0xfac1fdc5e30b2e 0x11fc1fd88e488ff 0x135426b8da3087e 0x361446043fb822a) (w 0x1804068447f983e 0x12360928df2890b 0x15342a38519027d 0x72c24889e50b02))))) (q (q (q (q (w 0x21dc5928df2896b 0x1fbc44682d7182a 0x57c0b18dad0356 0x119c6c28783183e) (w 0x12de47a88c10882 0xf444684b51ca9 0x22b447684b711b6 0x1f3444f88f51182)) (q (w 0xf423f8dac896b 0x290225ac8c1096a 0x6ac2bf44b78882 0x1fbc2a881e51ba2) (w 0x15fa25dc4b711b6 0x1e0c6e881c917fa 0x153c47f88e489b3 0x236c43b885b040a))) (q (q (w 0x1ffc2354205896e 0x236c413849111ea 0xf7c28a865088d7 0x2ff426ec41b0af6) (w 0x1d6c259820508d6 0x18c26c808100f6 0x236c1cd84bb02b2 0x12d43e688c1096e)) (q (w 0x11ae2a884d4840b 0x40c0f488db0fde 0x331447a44b7840a 0x6cc26e89e50906) (w 0x28405944bb85c6 0x13562908bf10936 0x154425d890d11c9 0x115c2d184d511b6)))) (q (q (q (w 0x11841718aa107be 0x1d6c0448b2d0966 0x209c58f831d152a 0x81442287cd099e) (w 0x2a0c63984b50736 0x18c4608e0106c6 0x2a5222bc4b702c6 0x1fba230c4a70cd2)) (q (w 0x133c58f445788ae 0x8144608c870016 0x123624688768017 0x23d43ff892f11f1) (w 0x15440d9848d13ca 0x110446d800b0fde 0x8143e6882708ae 0x23f43f7400b896e))) (q (q (w 0x574700848d069e 0x1d6a220c7cd1182 0x51222bc08100f6 0x2a0c4ff44a78372) (w 0x4ac093875a8967 0x12c4290893a896f 0x13cc07986d28963 0x79c15e87828977)) (q (w 0x173c422839b0882 0x354c25a888d03fe 0x3cc41381dd0016 0x233c49d866909e6) (w 0xbf20eec8db12e6 0x167432d42b18562 0x3dbc26482b10cb2 0x18a465486ab1236))))))) (q (q (q (q (q (q (w 0x126427986b50ad6 0x23d416983b68563 0x3cc19183850562 0x211425884bb1a36) (w 0xb9c57042b1911a 0x4a452c8d5303e2 0xa4418288cf091a 0x6c415888771646)) (q (w 0x346c2b587cd104e 0xde444684b10976 0x236c0ee853101e6 0x1ae454086f683e3) (w 0x209c2b581f103d2 0x12ec68d84f301e6 0x7c63f788db0962 0x233c00584411119))) (q (q (w 0x5740b18461096e 0x77429884f301e6 0xe3433d42b191b6 0x7a40f3888d0f06) (w 0x21140f888f90562 0x22320f8c7ef11b6 0x350448542b196a2 0xe8c4aa82b111f2)) (q (w 0x6bc41381e90b0e 0x159c3e684670f06 0x6be1a784b5119e 0x32d40d7847f02c5) (w 0x2b2c257856719de 0x1fbc0f884b5119e 0x12ec68d81dd0a62 0x3cc46d84f30962)))) (q (q (q (w 0x7761c2844e835f 0x77444689090015 0x12344678b1f0fde 0x3804230834f096e) (w 0x3cc0ae8c7302c6 0xef43c141f1835e 0x7741a7896b08ae 0x1fbc1c28845035e)) (q (w 0x36ca158c0f302be 0xcc5e280890a06 0x233c4b98acb095e 0x15dc0f281db040a) (w 0x3cc0af81f1035e 0x224158888c8113 0x361460f815e840b 0x22414842b181e6))) (q (q (w 0x3cc158820510ee 0x21dc57a848c8113 0xd3c65a42058112 0x233c1da8acb0256) (w 0x22341c280f31136 0x7c404487ef0356 0xfa425b4205840a 0x12e400588cf1596)) (q (w 0x2240a880f3040a 0x226c3f7408983e2 0x7c604484ef119e 0x23d42488bfd0af5) (w 0x209c04a87ff0a2a 0x13bc467800b03b6 0x6bc0f8888d01e6 0x2a8c47240958112))))) (q (q (q (q (w 0x23fc10c86111396 0x153c1bd83271baa 0x199c04a88f90caa 0x2234005890903b6) (w 0x15dc079882703e2 0x22427788cf035e 0x1fbc0df8b50812b 0x21dc1828271069e)) (q (w 0x23e40d7888d012a 0x7c43498df683e3 0x21dc18281391212 0x11aa102c0f3012a) (w 0x7c445987ef0206 0xc1450b82050016 0x13bc467809510ee 0x209c07981af0112))) (q (q (w 0x3bc06f8eae8017 0x2c4604095860a 0x1d6c02783248017 0x41c0a241af852e) (w 0x1b47c686d716be 0xcea102c1c303e3 0x52c03582db029e 0x1b5436b8b5f0e2a)) (q (w 0x2a459f82591ea6 0xd441a98111020e 0xe1c0e881011a4e 0x26c6938111040a) (w 0x10dc2c0406b8646 0x1d641fe82a71682 0x1c14383870f0e56 0x13dc5df822b0e02)))) (q (q (q (w 0x2cfc4c583551b1a 0x26c69381110506 0xe1c05482590646 0x1ae03581d10202) (w 0x1a22080c53d1771 0x3d942b68b111ee2 0x324403087f905ca 0xdc43086b30cda)) (q (w 0x1c6a102c85110be 0xf94266422b899e 0xa5e1c38d3c84e3 0xa9e31b89eb0d59) (w 0x1c6a158c4a50b19 0x3c34356406180c2 0x214401b871a857b 0x1e440308850806f))) (q (q (w 0x15f401f871a80c3 0xf4c2178b1085b7 0xfc599885d10be 0xdc43087f910a6) (w 0x1840e882db0a8a 0xfe115885110aa 0x15a442f852f02dd 0xdc43088510ff2)) (q (w 0x86415e4037807e 0xfe2d985b70c22 0x1c6a030c1bd07f1 0x366c0304037806e) (w 0x15440dc8907021e 0x8ac102885280c3 0x2b4201bc0371096 0x14c41b6410f853a)))))) (q (q (q (q (q (w 0x1914142804282df 0x114404b40438c82 0x9b41718b35016a 0x81610d88bc812f) (w 0x23141e78daf1a2d 0x86c1e38bc9040a 0x1af44b085151022 0xa2c284420586ce)) (q (w 0xa0c231422b95ea 0x2cfc1c88dc10afe 0xedc5a881910546 0x2d920c8c38d037e) (w 0x5d432c42859d82 0x15ac31484990d56 0x2ad4291853317ae 0x19b44088c550bfa))) (q (q (w 0xbec5148e1c853b 0x2a0c01b42a38586 0xb6e1b38036857b 0xb9e2b2856b17ad) (w 0x287c25980e7035d 0x209c3fd89590352 0xd0c4b58bb6835f 0x32ac43b42fd9506)) (q (w 0x2c3d4847d035e 0x6be00088e507e6 0x209c0d785e308f5 0x8cc17e433b8002) (w 0x6bc000833b0472 0x35476387ee835f 0x2fac3e68a831306 0xbf600587a910ee)))) (q (q (q (w 0x23e4081892d0fdd 0x21dc1828aaf066e 0xd0e0738bb68677 0xc740ff807917c1) (w 0xe7c19d823b0686 0x1ea4422839b05fa 0xbf643b83050016 0x233c1828c8716f9)) (q (w 0x209c43b82fd04ea 0xbf608687ee84eb 0x2c3d48b6d0fdd 0x7e219dc27506f6) (w 0x9ec02083210bc2 0x233c47282150402 0xca419381150442 0x30e20fcc00b0f52))) (q (q (w 0xcac140838f020e 0x8841078e1d11f2 0x192447286a700f2 0xa7c69685e10c9e) (w 0xc846fa8a8308b2 0x8541f4820104f6 0xc243ad801f03f2 0x23b433186670cd2)) (q (w 0xd0c00587a9115a 0x7e60d687ee803f 0x1ea40fc82fd0291 0x7c18d8b7f0016) (w 0xd0c42282750676 0x211400587a900f2 0x80c0d08016803f 0x3540868f3e8343))))) (q (q (q (q (w 0x13b40d08cbb0fde 0x9d400587a9108a 0x1f320fcc4af003e 0x236c06a80f90826) (w 0x262100c00b0f52 0xbf43d4427b9c26 0x1b0c1e342818016 0x172456a83c113ae)) (q (w 0x239410c823f080a 0x84c107832b04fa 0xc84333830703fe 0x2c3d488270636) (w 0x2dfc0e28a3a847f 0x236c1008281047e 0x2c3d4884503f2 0x7e00f833b04ea))) (q (q (w 0x1fba0fcc1151475 0x233c42280790306 0x60e00587a9003e 0xbbc47a828d0f05) (w 0x1ea441383c505e2 0x6ac0fc42018016 0xc8418381ff0402 0x2dfc3e680f90636)) (q (w 0xcec00f88cf0306 0xe6c00587a9108a 0x178463c401f84ea 0x2cf451d41838b2e) (w 0x71413d8f3b01b2 0x6e4104420180f2 0x8fe35d899a8413 0xda13ac34504f9)))) (q (q (q (w 0x14b41384005800a 0x9ee0958c0a84e3 0x54e0a9815108c1 0xa061b3821b079d) (w 0x1f82146c56d0ae9 0x445f42ef925e 0xbf665a8a6485e3 0xc9e098812f07a9)) (q (w 0xda180c3011d91 0x2fac01b433b96f6 0xdb65fb8036868b 0x17842fe821b0cb9) (w 0x6bc00f43798d7a 0x1ea200fc8cf1182 0xfac46341af8016 0xc5618a88c4871f))) (q (q (w 0x6521c8c5b90fdd 0x1494008439b881e 0x28440ce439f8a6a 0x14ac29f84228747) (w 0x1efc07a8b42877b 0xc24073831e87cb 0xdc07c8c0e87d7 0xff609583d487f3)) (q (w 0x187a152c62f0549 0xbf401b43fd87fa 0xff4093861e85fb 0xc6e18d8036824f) (w 0x1bca1fec1151851 0xdd2207c669097a 0x3a642928375802e 0x6c1ba44138a6a)))))))) (q (q (q (q (q (q (w 0x18bc2b789bc86eb 0xe4608683908883 0x11467a981110dcd 0x115e295853f06e9) (w 0x1186293853906e9 0x8f42ca44639e6e 0x9560f5805904aa 0x30f20b6c16d0291)) (q (w 0x14c407244678432 0x11ae0e18e2681cb 0x11ee3ea81b71061 0x11f63b58a211c41) (w 0x38d21b2c365006d 0x1c0bf447f8ada 0x123615a802c82ff 0x15bc48584771379))) (q (q (w 0x13142b68bf08963 0x12bc2588f31034a 0x1fd435980011072 0x211c25ac8450967) (w 0x10fc41c44b7906e 0x1ccc28a8b4a8973 0x35c01b8113128a 0x4341ca81450292)) (q (w 0x7147c888450faa 0x20dc25c84ef0f1e 0x211c41f8833096e 0x12ee6488836896f) (w 0x12f60ef82fb1a69 0x12dc3d984bb1089 0x2e2c01b44b7908e 0xda25dc6b308b2)))) (q (q (q (w 0x12ee25d84c5928a 0x78c601856d1c6a 0xda0f1c82f108a 0x78c25c44c9966e) (w 0x12e20f1c847096e 0x20dc0f1883b09da 0x78e4238837096a 0x25cc01b44b59426)) (q (w 0x12d42bd8515096f 0x8243ea44b58922 0x31c226cc1e309ab 0x3b7c01b44dd823a) (w 0x211435e88ca89c7 0x11be17d847708de 0x1f546738337105d 0x11bc12b840900ba))) (q (q (w 0x1a6a02ec3ed08fa 0x78c02e837b1426 0x1745b3884280bb 0x1760f183ed107a) (w 0x1f541b4848306f1 0x21140f187f51086 0x1760f1805d09aa 0x21120c8c5570321)) (q (w 0xcde27e8e350276 0x37fa061c1790185 0x211c06184ff066e 0x20fc41983950322) (w 0xfb402e883103a2 0xda19bc3ff0faa 0x1043a443699826 0x19c21486db0172))))) (q (q (q (q (w 0xf7c20b8c2d00de 0x20fc4198369174a 0x10dc28a81d10fea 0x101402e883107da) (w 0x20dc19b87b30a2e 0x2dd442240418972 0x1f5406288470c46 0x2ccc2be88430a8a)) (q (w 0x17441881d10082 0x2ccc1e988428083 0xe543fa80c30a7a 0x644423883703a2) (w 0x20c41f68833107e 0x4ec23f40c380ba 0xcde3fa842f07a6 0x15f44218515108a))) (q (q (w 0x241c41c81d113ca 0x644423883707da 0x20cc41f805d1062 0x1c047c8870e86f3) (w 0xaac06182290f66 0x16dc2d988450b36 0xde42a2854b1866 0xfb441f8833072a)) (q (w 0x20c4020883d03a2 0x138c422404180ba 0x10602087d480bb 0xda061cb0d1089) (w 0x3e401b41fd83fa 0x8fe24f823e8453 0xaae2fe8bf11bf9 0xde63158cbd0d4d)))) (q (q (q (w 0x50a237c509006d 0xda0a1c4350ada 0x3e41d143098612 0x18645b8864481f3) (w 0x11f634a83b68747 0x11fe47680011175 0x3aa226ac00105dd 0x270c30383bd047a)) (q (w 0x25143598b731c52 0xd9c26a88c31d82 0xd9e000880d10a2 0xda1b7c36f006d) (w 0x242401b4207840e 0xc6618c8036877b 0xda18ec31d006d 0xd5c01b42118422))) (q (q (w 0xd8e1b1803686af 0xda079c0f3006d 0xc8401b431f863e 0x135648080368643) (w 0xda07ac0f5006d 0x37c01b40e381c6 0x39e073803681bf 0xda077c0ef006d)) (q (w 0x82c01b40fb81f6 0xc1618280368417 0xda183c307006d 0xd7c01b435d86ba) (w 0x836106803686bf 0xda109c213006d 0xdcc01b4215842a 0xdc61b8803686e7)))))) (q (q (q (q (w 0xda272c9ff006d 0x272401b44e79422 0x140658d803689fb 0xda282cb01006d) (w 0x2b2c01b45099582 0x144e53a80368a17 0xda28dca17006d 0x2b7c01b4523938e)) (q (w 0x14b658180368a53 0xda299cafb006d 0x2b0c01b453795d2 0x151e56480368a7f) (w 0xda2a6cb25006d 0x2cb401b457b957e 0x161645780368b07 0xda2c3cb81006d))) (q (q (w 0x2f7401b458b971a 0x164e5ea80368b23 0xda2cac983006d 0x2de401b459f96fe) (w 0x16ce64680368b4b 0xda2dccc0d006d 0x2c2c01b45bb92f2 0x16fe65280368b7b)) (q (w 0xda2e2ccd3006d 0x25c401b45c9996a 0x34e06980368b9b 0xda2e7c767006d) (w 0x354c01b4427884e 0x6a60d480368baf 0xda256c4ad006d 0xf401b45e98bd6)))) (q (q (w 0x17ae63e8036807b 0xda2f6cddd006d 0x2bd401b45f19c32 0x17de45e80368be7) (w 0xda300c77f006d 0x2a6401b46059ac2 0x182e73780368c13 0xda306cd81006d)) (w 0x39a401b46199cca 0x187e72680368c3b 0xda312c7c9006d 0x63398a2))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16980287575),(1,1010193228122421062063626649629),(2,1892535),(3,8302030245798761267240),(4,2435096330065307287556),(5,16912916633),(6,8301958159064376705157),(8,119860593524869),(9,139103321989303),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(15,138552827977909),(16,2213753419977885687813),(18,1459223459242016838),(19,468400752277233669),(21,959366236432547864),(22,7674638256168252850309),(26,7674732831760427630725),(27,180),(29,17047003262),(30,1008923427472744601),(31,631416522429119541329540210758),(32,7342560803254914318361),(33,18777576767993061740090821619862536208),(37,9482765956958927716392),(44,77379554463065167384551569),(46,117109263933480),(47,140203907670151),(48,262474421747429417079835713561),(50,3837386660635610390535),(52,468400752277372935),(53,2576128494387925527115876492705817),(54,184665178854596613),(56,21103644591356310488466182758950354988),(57,633894821650777292974023303328),(68,1135025867648835737),(73,463918594938707993),(74,7342628399584885547157),(75,3914977999496187675971710406951044),(76,980486898419940576772554489885),(77,1491011),(81,1148557008301646014),(82,62871743399174749788635270),(83,1139534415212847257),(84,571992890495336480),(85,131948576833633),(88,1139543212379840724),(94,1459223458570371076),(95,66498963579883003948662917),(97,68010047306144914229854248),(98,572010485164269593),(99,846776245681176689),(101,8892371094902989766861),(103,1966243),(104,140200686117036),(105,118207836004499),(109,57181517045767),(110,76473413590753348012212412),(111,10268876947),(112,16040190086),(113,10537312403),(114,1013428677709635731),(115,14295408787),(116,8117414155484079988869),(117,6678505071188846551193),(118,1013427027301343385),(119,10268876933),(121,14295441557),(122,10537312389),(123,116558367203465),(124,544757999263966870048368468108),(125,14295408773),(126,572010485164548127),(127,17114833059),(128,9335020892328060952733),(130,14647012049144898576388),(132,7181353014),(135,130302598029444),(137,1787965337627672585),(139,9445872500154771898583),(140,1013431976379195590),(141,77077913344508114605678737),(142,132506655056079),(143,427876601297051668),(144,2089123),(145,702597278212522009),(147,594281042514392541241344729220),(154,1139510223473844372),(155,126456051867702),(157,1148557009375371469),(159,18777495598732707710884520402922766365),(160,10847144912742462439430),(161,1148544363515281623),(167,572019281593229374),(169,7859128211055597133957),(173,8523409190731657134287),(178,126458401448087),(180,954863736585379972),(182,954842287987433494),(183,68010268680586249578455185),(184,990910679572979859),(186,105016045478050),(189,72846562344937013403631797),(190,418870503634346005),(191,557138912105542943020330319912),(192,139627533044989960),(193,132506654777517),(194,508960089374457885),(195,8117549295912655429838),(196,9408884439714182652111),(197,7932987261437885997188),(198,57733181517058012800630920),(199,549710364953614057675222622216),(200,4685950429613471047711),(207,127558852305022),(208,8302007728900404772999),(209,77078356133924276428005582),(210,9445881522747390787746),(211,756683903913345044),(212,12282306708),(215,16912916504),(222,17593863946245),(224,16778936483),(230,79169199546393),(234,16980295843),(235,139102583783488),(238,436884902009823263),(240,16980148387),(241,106114147401768),(247,869299743725363362),(248,2150098845719336630385706314964998),(249,626473224678613069076174864416),(250,108308875436111),(252,391843406902722585),(254,123709488275613),(256,2576128494387740920058052450951193),(257,1013430327178879111),(258,76473450385145258581368918),(259,11611218085),(260,572019281592836121),(261,11342749829),(262,1384613),(263,463901000940683289),(264,11611119749),(265,1417381),(266,1351813),(267,314468205850249226767474794501),(269,1139543209829343394),(270,2150190453584585897409895756611588),(276,14295474325),(277,855784546662293590),(278,1040432131183157383),(286,139103322218702),(287,9335137992517187469517),(288,1139532216055480416),(289,819750800968704134),(290,311994441502579288907440308268),(291,1035923583082487942),(292,1035927981732978822),(294,1148541613930717359),(296,262463238002871227761949876228),(298,633901772974222062693402550417),(299,126457663250599),(300,69822679752751),(305,16980123811),(307,21103644608692306372651941468485763076),(308,999917878962077875),(309,1000289707807993883234538881053),(312,8302007727800557142149),(314,1130507421997170850),(315,17614198003342906389431285462293594116),(316,68009641311112967805321352),(317,8523368657784918974599),(318,102266259734690),(319,292768064733552672),(320,77380587593311189430714528),(322,1148557008100139170),(324,18777495616067495112125664433872830493),(325,824242854582845526),(326,9445881515601102069975),(328,864791745917010068),(330,292768063861022745),(331,4685909879624235933725),(333,38487470710809),(334,77380661434357071029649494),(336,67103352950414751847989380),(337,4888590611154068122654939556421657),(338,9445881510652964102334),(339,5172608729671458850694393765396642),(341,9335137995815453892814),(342,490934144717930540),(343,631425288912419899384035377314),(344,72846082666534655126405265),(345,16913317993),(349,1139537712271237289),(350,12953559214),(352,999917329072046233),(354,571992889958408224),(355,77078355904214853955690658),(357,972895730300821651),(358,9445881502405955821775),(360,292766963879632913),(364,77078356030321141080203417),(365,16980123837),(367,77078356138415229255475362),(370,9408979025751449280674),(371,9408852910117939150934),(375,116556756082743),(376,139104327958615),(382,7969961830873016991878),(384,5192893615154119108663922715328674),(385,1148557007093506210),(386,1499315),(387,1532083),(388,1466515),(389,963853893275656326),(391,53327991848977),(392,1148550411634524366),(393,9408965510005369061569),(394,139103255052384),(395,7121267470700840763542),(396,12617924772),(397,12617924756),(398,11946721428),(399,103366039732372),(400,12617810068),(402,6752301057431852613767),(403,1080982120351064196),(409,869295345343234198),(411,631425893485956119151674458152),(413,9408924967160811806882),(415,9408979010347682152478),(417,1135024216233648262),(418,117110941868189),(419,9372080944383667920921),(420,1148550411634614491),(421,77380661380303427321823394),(426,3910984495092619116572),(427,12953559227),(428,140200551833772),(429,468412845562855429),(430,12685107357),(431,16980091067),(432,118209782268051),(433,12953559213),(434,12953559197),(435,139101173637175),(436,959376132909736070),(437,1892515),(438,77380587633869974691758242),(439,12684992669),(440,16980091053),(441,16980091037),(442,131956026753228),(443,824258248953766023),(444,77380661420846272885686447),(455,139103657705574),(456,9297595892552790433817),(458,53331615809567),(460,633902378470253129715327442976),(461,547226323740569426758552666252),(462,1148524020670759074),(463,1013431426018943109),(465,572019282062999599),(471,139653010940109),(477,4169432579004164341805),(478,106114818744473),(480,631419243840446821342454792354),(481,1148557006153900192),(485,18777495539307656041419176781375782918),(488,80273342496835),(489,9408979020803647176866),(490,131951194325124),(491,887298196832829572),(492,896305396087570564),(493,950348591616016516),(494,124804368744580),(496,178125984538628),(498,954862636805177372),(499,76472859940697968619978892),(501,959370086870974611),(503,69826370822199),(506,33539064520726),(508,117110941712541),(509,47832447123481),(510,117651435364375),(513,594281344893407867997734977670),(515,9408852906269715611783),(516,126457663250566),(517,139104396042404),(518,6936696433976968110220),(519,8744716073670656098485),(521,1080987620459790493),(524,9335137998564702724284),(527,9445881516150522241214),(528,1148541614467752086),(529,119860996194508),(530,7895895594564756512854),(531,10268876934),(532,15053020595190753755202),(534,923326993851793540),(535,1148557009375387855),(536,68010194893611054184792209),(537,932334193106534532),(539,57180846399558),(540,986377388634980484),(541,963859940253941892),(542,119860593524899),(543,11275001896),(544,9445881522747994726607),(547,633902377437149884406499500192),(549,1148557007630540963),(551,436884902144081951),(552,144290691023950803611000948196491164573714),(555,1139542661952815261),(557,7895967656007152246870),(559,98531291680774055686422596),(560,1139542661952872654),(561,631425893449112169500175245474),(563,9408924972660920205351),(564,1148557009174143191),(565,702640711069343769),(566,77380661294713593589498018),(567,12752183446),(568,4685981960860659482665),(572,508960090515578911),(573,864783490116493337),(574,314470925970241356379577516064),(575,876631),(578,1148550412037005503),(582,72240992355726661814173829),(583,117110136397977),(586,1013431976379195415),(587,972869339471618183),(595,436866207963070484),(596,57181517504580),(597,131956429430928),(598,11342651539),(600,77380661434343326463181007),(601,77078356025828537374408744),(602,532378599313807898519685308456),(603,120960709206169),(604,14362673192),(605,140204712763585),(606,72845455400660107969831048),(607,118211795427461),(610,140204712886465),(612,12617924741),(616,131953610006582),(617,1335320),(618,103365435695237),(620,7121199879318202023961),(621,140204713058492),(622,1085485721589186665),(623,68010268676082638138843156),(624,67708074096648892068585638),(625,16980287645),(626,12617965732),(627,103915527094429),(635,69826370871355),(638,12282265748),(640,1153054008711422112),(642,140200686051478),(644,972894631594852505),(645,118211795779737),(646,122608030015634),(647,495453140528062471),(649,140754468348077),(653,11946795156),(654,14905541226988472623148),(657,139100905914530),(660,1144019870750523540),(662,9445881522745175892130),(665,1148518521837469846),(667,12282355862),(671,15235252388),(675,15235055764),(678,100616656552069),(684,5387052824447534243873),(685,50033617788953),(686,121503618965536),(687,77077876509567861988524222),(688,105785658223679725256687646),(696,572010484829003831),(698,9445881515601102094555),(700,17613609744132805676119706132193386502),(701,9445872482558760190100),(705,66498890031600238475657348),(706,11342610579),(707,139101174423700),(709,139101174423716),(712,9408979020803646873762),(713,140204713058477),(714,12617965716),(717,21442624430087),(719,12953559068),(722,139104261480615),(729,959359089606967336),(730,495453140528062505),(732,117107988676636),(733,1153060609606819997),(734,12752183431),(735,12282339485),(738,12617851028),(739,126454038601752),(740,108314513014918),(742,1153060609606779073),(743,1139534415213011097),(747,117109935079577),(750,11990775497364351410180),(756,139104395993245),(757,140754468642973),(758,1148557006153646104),(760,1035932380182200488),(761,12282175621),(762,10773366935950163247108),(763,1139534413736312985),(765,1143983581094486041),(768,139100503122073),(770,12282282134),(772,139650258878612),(773,1008912429335969846),(774,106115557154985),(775,1135039063399170220),(779,26391030824985),(780,684629065969401880),(782,127005875314838),(783,12617965737),(784,13503584176538181550126),(786,1139534413736255648),(793,9335065917326936506516),(795,1080995317645164718),(797,549710364953614057675826659353),(799,532377689335593939517699260441),(818,53332488224785),(827,1013430327178879126),(829,292768063391260689),(832,77077913376038260135559344),(866,1076479072627450006),(869,1751936540138848260),(875,1823994134176776196),(876,4169459613796068098093),(877,1842008532686258180),(880,572010485097168925),(882,720660063086247964),(883,122406174350330066272141318),(885,1153060608666992819),(886,16948995736338036867776265537529626628),(887,571992890025435161),(888,3350811),(894,3350821),(897,3252519),(900,684582879703048216),(902,1783483730447679532),(904,1819512527466643500),(905,1842030525603495980),(907,468430990793433129),(912,572017632325591071),(914,3318085),(920,14942340130748496445506),(921,14610298737421724516418),(929,2555846082063747991168796903096350),(931,80273342496875),(932,756685010740740136),(935,116558031536260),(937,32039965719552235623956508),(938,864771401797632064),(941,138548264091780),(942,1143994578694602878),(948,657604719426961424),(953,8301958157414907936913),(971,548888),(972,684627416702812184),(978,1139543211641413813),(989,9408852908469007302810),(1000,508967238012510256),(1007,80273342496798),(1017,1044959372592316565),(1019,9408978994411341062297),(1025,9445881522748665634978),(1026,963850593599782998),(1028,819735405523927094),(1033,262474118076966323544475885574),(1037,6235720156976914792583),(1042,436899747228540953),(1050,1035908187637710950),(1056,106113073659928),(1069,1135013219036807222),(1074,999919528296767638),(1075,1008886589873487968),(1092,9445872499604612448284),(1099,7268841412844082880644),(1101,47833118335007),(1105,468396903785209861),(1106,9445818464106941522125),(1107,1148541615004549255),(1113,9408663734191759048854),(1131,684628511516180504),(1136,140203907670214),(1141,77380661434355418943291456),(1149,292766964819165215),(1153,69825297047583),(1154,7859069664260307075112),(1163,69826572509246),(1166,1153060609606951132),(1167,1153060609002791125),(1168,66498963579883003948712076),(1169,1130524467246309524),(1171,262474118335261271873208705030),(1175,69824827285535),(1176,1148557009039884481),(1179,15906537584),(1182,85768417058849),(1184,53199193175658590463164552),(1189,508967237945262128),(1191,1153061709319864508),(1193,1148557008301686972),(1197,954869236693827710),(1198,5132068656567198261872026636910624),(1199,100065827004470),(1200,1153060609002799292),(1202,131951664210032),(1203,262470492037476332793191841836),(1205,117110606307475),(1206,9445818439365111021737),(1207,631407152995754114171500994708),(1211,9408978994412616229012),(1215,10537345173),(1218,105015844151461),(1220,972895731106570390),(1221,572010484828921881),(1223,1148522920622260386),(1225,8892375584755768656008),(1231,1148557008301629628),(1234,571992890763640861),(1235,572019281593294880),(1240,69823350890534),(1241,1017933926738911410),(1242,83569393803297),(1247,684616968858689560),(1249,1153061709319749822),(1250,32039854985043497856811012),(1254,1139538264241840292),(1255,62871706505693199774892168),(1256,106115020243117),(1258,13825794191),(1260,1002769819127077421720738725917),(1263,855784544716111896),(1266,62128917299232),(1267,62128917282848),(1268,9445818464106941382829),(1269,1148555905367113890),(1270,436896995362463769),(1271,83015275585544),(1272,508960090515300369),(1274,123709889429532),(1276,83015275585556),(1277,8892402629997260054577),(1282,508960088904769561),(1284,508963939007643716),(1287,9408979020801700765858),(1292,864744459064320025),(1293,105559626096665),(1298,864776896871931929),(1301,247720521641435143),(1302,1153061709319880894),(1304,100061396803607),(1306,972894631594008597),(1308,1044959372659425413),(1309,22542136057878),(1311,508967238012370989),(1313,990910679572709509),(1330,972895731307806868),(1331,69824827367455),(1332,9445818464106941358256),(1333,468400752277372953),(1339,69826572509278),(1340,117657945956485),(1352,72846082459332233862955144),(1353,1139534415213011140),(1355,468418346275381273),(1359,69520245214845787398537369),(1363,1139510222534189209),(1368,1013431976379195542),(1370,1153060609606951100),(1372,1080990368634232943),(1374,1044962122310688903),(1382,9445881521095975510191),(1386,132506654916774),(1390,1008927271266549824),(1395,9445881522744773197999),(1410,9408924972108614082722),(1411,1080980468465541161),(1412,6494006103054195196039),(1414,9335065929974743187604),(1417,77380661434346623454363830),(1425,999917329071923353),(1427,120954735648832),(1428,77380144799411771899838671),(1432,453139858071396603970599354503),(1433,508960090381361177),(1436,508963939007627272),(1438,14647012062339038109700),(1439,69825498669118),(1443,1130522268155822230),(1446,508942496047636512),(1448,571992890830749727),(1449,212945636025492529259076435972),(1450,34088551653395),(1452,617050326775963684),(1463,990910679573217301),(1464,8523227183),(1465,1148557009039663292),(1467,1148557009375445182),(1470,1135025315879510148),(1479,9445881489759759950000),(1481,17614157431096058850378155918396276740),(1490,990910129817288852),(1493,2435096331165020241924),(1494,108312969494662),(1497,1157564208629153856),(1498,631425591586592153365460287678),(1501,8191322758106854899847),(1503,69825498570814),(1505,30239120154649),(1507,1148557009375469775),(1509,1148557009375428796),(1510,855784546460942375),(1515,981902380337037398),(1516,9445602263833748308143),(1517,1148548762098712766),(1519,999917329072046230),(1522,1139540462862303419),(1523,9408924967160811716770),(1524,8781690634858913194150),(1526,508942496182009897),(1528,119861063303365),(1530,1153060609002537147),(1535,119688342092277903713206338),(1536,121502545199136),(1537,1148557008100139191),(1546,292764215570333727),(1549,77380661434356521609445582),(1552,66498484090639526938181777),(1555,584376011005927966967250436260),(1561,35737819144217),(1567,436893149621911583),(1571,292758717542432797),(1572,53332622385169),(1575,5903647236803349586055),(1586,9445872508400705601564),(1587,1148557009173881022),(1592,15436415081),(1593,972865490711117959),(1594,1067415241073754160),(1597,16107503721),(1601,436896997979987999),(1602,132506990731428),(1603,117110136520837),(1605,972895731307823254),(1607,8486358058452854882472),(1608,1148557007496159389),(1614,508963937061117969),(1619,7969961830873688367239),(1621,47833453879321),(1622,1157564200911634496),(1623,137454457340082),(1624,628941248031101359237451366550),(1625,990910679573217413),(1629,972894631594926228),(1638,9408879927867479834831),(1639,1139534415213011077),(1642,9445881521099398504670),(1646,9335178530960543547549),(1649,12752183459),(1651,69822679605273),(1652,572019281995767863),(1654,999917878962176135),(1656,436884901674221599),(1658,1139543212446990500),(1664,572013781887410217),(1668,1139534415213011092),(1672,9445881522748665610415),(1673,1139528917520195737),(1676,140203907670182),(1681,1148557009174143198),(1684,572004985794387993),(1686,1135039063399170237),(1688,4169459613797343305769),(1689,69826370871351),(1691,72845344589573134576918664),(1692,56628540153878),(1694,436884902144081949),(1697,69521425955105635693084806),(1700,1139543211977179324),(1701,140204713058524),(1708,9445872508951737106596),(1709,4169459613798215843917),(1713,548905),(1715,9335137998564367016093),(1716,76473265944715673285705885),(1717,981897982155882520),(1718,16108011625),(1723,53332622434321),(1724,9408852905718818726041),(1725,131957436235919),(1727,1153060606586691772),(1729,572010485164277791),(1731,968374537145360519),(1734,33539064520742),(1736,468430989786751023),(1743,9371914347487110922366),(1748,160531986292740),(1750,8301994206003069091976),(1751,139652338819167),(1757,1013429776952729733),(1771,1008926177124515936),(1772,14905446628856175190060),(1775,9408852910117267636248),(1781,8560329705974398238855),(1784,77078245444448234050519202),(1790,132506990731460),(1799,56629010030633),(1801,468427692728123400),(1805,69825901371479),(1812,1153061709319626942),(1817,9408979020801700700329),(1818,981897982156013608),(1820,9408978994411810865312),(1821,436884902143983641),(1822,7822243731756700311687),(1824,122603130593312),(1825,100616454529047),(1827,83571339952152),(1833,9445872497404247711913),(1852,15089896044747857125382),(1856,436899747228819487),(1858,8892375605650314879142),(1859,77380144848943670346776751),(1861,1139543212043870372),(1865,633902378470167533840254664852),(1869,9335137992516583030937),(1874,1148557008704381135),(1876,8265145769249046364316),(1877,1044951674400448681),(1879,7342628397935618048132),(1880,11207630870),(1881,572019281996030039),(1888,1148557006153965730),(1897,9408979015304142626978),(1900,7121267469051774681250),(1901,1153061709319610556),(1907,77380144848956864553672879),(1908,8264843959344669401113),(1910,1139540462795194525),(1913,77380661434356521609183406),(1916,131948576514089),(1921,12818243606),(1925,1139543212043968681),(1928,292749920375586836),(1929,702645111263600673),(1931,8855473044871222468647),(1933,56630687752217),(1934,15089945617330784911409),(1937,1035951070872674400),(1941,8043708269819782529054),(1944,9335047913926496157736),(1947,9408979015305954599074),(1949,22542136057876),(1950,139103053307932),(1952,12282257558),(1957,887271255979073544),(1958,122106193763037305243140128),(1960,139103322218524),(1961,14905446628856040898589),(1962,436884902144081945),(1982,508960090381361181),(1992,53331481591837),(1993,734172511369699361)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2611933 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xda31cc96f006d 0x38cc01b464592ee 0xb6616c80368c93 0xda075c0eb006d) (w 0x2a9c01b464b9d26 0xaee15d80368c9b 0xda327ceab006d 0x394c01b46519e16)) (q (w 0x195661380368ca7 0xda163c2c7006d 0x123c01b4317862e 0x5c60b88036891f) (w 0xda1bbc377006d 0x7bc01b465d92d6 0xa46148803683df 0xda201c403006d))) (q (q (w 0xac01b4135826a 0x31e06380368057 0xda337cc87006d 0xf9c01b417b82f6) (w 0x2e005803687cf 0xda044c089006d 0x25401b41018202 0x8ae1158036812b)) (q (w 0xda0d7c1af006d 0x81401b42818502 0x7e00f8036840b 0xda1f5c3eb006d) (w 0xd0c01b415382a6 0xf961f280368687 0xda338c7a5006d 0x103c01b41838306)))) (q (q (q (w 0x19e64e88036881f 0x256a01bc0f9006d 0x3e645a87e1125e 0x2f233ec2db1a91) (w 0x14342ba46958b62 0x44795417782ee 0x43f0450d802e 0x19d4183866a8aeb)) (q (w 0x32402d83d48cd7 0xc14237833109aa 0x5ca34bc0cf0c72 0x13b40c341738a0e) (w 0x1663608058830f 0x1ab2078c0f11485 0x2302283c6a5077e 0x22fc35b880d1006))) (q (q (w 0x19cc2b686a48d37 0x1f6400987da8d3f 0xe5c1c987ef0fca 0x19dc5f8438b8716) (w 0x12bc2768a931312 0x9a6134831c8727 0x111a1cbc12d0521 0x6cc6c144478ad2)) (q (w 0xe6e1cd819c8d43 0x1a8e17b86b7171d 0x36b2353c4e3119d 0x3cc256803d08b6) (w 0x1b0616d88ce8d53 0xb8e17181e50789 0xf161e386b3119d 0xad4366cc67119d))))) (q (q (q (q (w 0xc1c1ce827d078a 0x1b04190831b0426 0x94a1e2c0f31022 0x1de16a80770bb6) (w 0x1dc4668205119d 0x2204079832103fe 0xb8c353809680ef 0x1de40f28425013a)) (q (w 0xc1c402827d00ee 0xc6c32e82150426 0x20e407988110642 0x220436088810d52) (w 0x122c2a5873080ef 0x182204bc5810afa 0x184c698409d92fe 0xb146238070840b))) (q (q (w 0x22d2038c1cb1a7a 0x3c42c14253878a 0x3cc279852f18e6 0x13cc22788c481e3) (w 0xd3c22d838502c6 0x6a42e284ad10d6 0x8aa16ac07701e6 0x774227886b06f6)) (q (w 0x231407888ce8457 0x3c603b88110456 0xca43bc8103189d 0x201443583850cf6) (w 0xc6c32e8215060a 0x20e4078834f0642 0x3c603b80f305aa 0x1714435834f11f5)))) (q (q (q (w 0x6ac03b80f30352 0x1de20d4c7e301e2 0x8ac46281e705a2 0x20e43f180f100ee) (w 0x8ae1a781e78352 0x23145f8845d012d 0x3d4c4678b0d0a4e 0x145444a88c90f82)) (q (w 0x3cc03b8509098e 0x136c16988cc812f 0x23140c888d1076e 0x1a9c467809709e6) (w 0x9f41c2829f03ce 0x19a4182830710d6 0x8ac190831b0426 0x3c40d581a91072))) (q (q (w 0x232407980770fc6 0x1de45a88951022 0x220204bc96d0601 0x192446740f184a6) (w 0x6e43f141a9919a 0x79e2a284830afe 0x233a0d4c1a91101 0x15142be8515098a)) (q (w 0xf32115c6b70d56 0x1964242822b0356 0x17fc173422b8d6e 0x231435b86590d56) (w 0x1adc32c84850456 0x231424f82e68457 0xca20f3c6ab03ce 0x1adc0f3837b07fa)))))) (q (q (q (q (q (w 0x231a0f3c79d10d6 0x21ac4088b050546 0x79c11542539072 0xcaa0f3c79d04a6) (w 0x188c463822107fa 0x21ac0d4883903ce 0x3c43ce88cd1102 0xe8431185f081e3)) (q (w 0x233a0d4c3a10d9a 0x6a4136862b11d6 0x3c444088cd0d6e 0x6a430686a28353) (w 0x3c6466888101e2 0x21aa0d4c5df0401 0x148a0f3ca3107fa 0x11ba100c6851dce))) (q (q (w 0x156c030422b864e 0xe389800280c3 0x31c426e80cb1c69 0x13b42e780888197) (w 0x131c06082a08113 0x19dc10185631966 0x31ec26e80cb000e 0x30627684af0fea)) (q (w 0x5140d381ab0561 0x9c2101cb6f0197 0x4c4097874901f6 0x1f5471a8903105e) (w 0x15142b48567108e 0x3c44418425389da 0x5bc00387b300b2 0x13b40d380cb094a)))) (q (q (q (w 0x16406a80c280b3 0x12bc044878f0206 0x80a02cc25309da 0x40c02c85210ac6) (w 0x2243c784ed095e 0x158c0bf40599562 0x13b425780590ace 0x32e65385b280b3)) (q (w 0x29dc41e840506d1 0x1fd4481882f0196 0x32e02c884309da 0x11ec2c786bf1089) (w 0x151424a81450356 0x2243c784ed0196 0x11ec4fc40cb81aa 0x32c42381e30842))) (q (q (w 0x2243c780d50faa 0x12bc00384c7000e 0x13b4061400789da 0x6ac26f40c3895e) (w 0xf7c64e876b0862 0x3544228a930a5e 0x210c00385670186 0x2243c780c100b2)) (q (w 0x1ad420f400789da 0x1e00384b880b3 0x3082022c0450db5 0x3a1c13e40898a76) (w 0x3cc42c082130906 0x197c33185150caa 0x86c55a8bf512c2 0x1fd4421804b0bfa))))) (q (q (q (q (w 0xb6c1d680071076 0x136441d40c1908a 0x1ecc0e280c1000e 0x306003883b00ba) (w 0x30e19b842f1e61 0x3545c981f50995 0x40c03780671e22 0x145c2a28bdf031e)) (q (w 0x279402085150a32 0x210c63d84911666 0x12bc419883f0186 0x714422843f1072) (w 0x1c41d805d0f66 0x1f52020c0c11062 0x10442380cb8322 0x20cc41f80c11062))) (q (q (w 0x32a020c0071076 0x20cc003883b107e 0x4fc591882e8183 0x27942aa85450a96) (w 0x211c06188430faa 0x20cc41f8f910182 0x1e3c422843f1072 0x1c41d81cb0082)) (q (w 0x33b2060c05d0f66 0x131c482812b1962 0x12c48f84b3095e 0x20c425a884309de) (w 0x20ec020878f0182 0x211421f8839000e 0x145435087d48083 0x30441881e30082)))) (q (q (q (w 0x1c41d805d0f66 0x3d40ce4007906e 0x121c3204041811a 0x1ec09581588097) (w 0x1ee13f83b480bb 0x1a2060c215063d 0x3cc07c40698bbe 0x17dc31983c90a26)) (q (w 0x1afc05381e904c6 0x172c32740c385b6 0x15ea065c5df000e 0x5240a381ab01aa) (w 0x203435f800700f2 0x7ac0b640f98f36 0x1e6c07c86250356 0x4343f040f98186))) (q (q (w 0x3e6061879b01f2 0x4fe07c852f0cf9 0x3e435f852f0ca5 0x1e40f3818082db) (w 0xc8c3ce87c10fc6 0x435f85eb0186 0x5b607c816d000e 0x35fc0b881a107ad)) (q (w 0x5b45498ccf09da 0x1734330813f019e 0xb6c35f80f90a5e 0xc2416d831a81f3) (w 0x5b61058320827f 0x1f820b7c6110901 0x75c00081719136 0xc9c459417f81f2))))))) (q (q (q (q (q (q (w 0xb1c27284c9040e 0x148c30f419d860a 0xc1431c8330834f 0x6360c6833083c7) (w 0x7ae3d480010f35 0x29920fac78d03dd 0x187c0034203805e 0x1054011804484a7)) (q (w 0x44436540458836 0x1fdc7544107820e 0x18c41d4411185ca 0x9fe0248b5284e3) (w 0x3e440378b3d0131 0x1a04cc14b028a 0x10d42a0429f841a 0x4c43542a38856))) (q (q (w 0x6dc3f142b181f2 0x2d443f142d18f3a 0x2584468834f05ab 0x1aec29781ab1a96) (w 0x220474d82d085c7 0xb5444042d18562 0x1aec14e88d10562 0xb4445a429d869e)) (q (w 0xb8c440429d853a 0xa7614e88b50562 0x17f414e84191169 0xd5c0b980d2853b) (w 0x123c2e483d706ca 0x34e079850b096e 0x57c0b9c0531915 0x57e27780f30256)))) (q (q (q (w 0x142c0af83e901a5 0x99400340d380ee 0xb4616d800a84cb 0x2a16ac2150641) (w 0x29c00542e38c66 0xb962c28006814f 0x22da173c3650641 0x29e03b80d3014e)) (q (w 0x1732069c1ef0455 0x13a45a383af1d52 0x37c184831c8603 0xb9e4bf82e68657) (w 0xc0219bc1ef08dd 0x4b42378155077e 0x98c16d8595012a 0xa0635e828082ab))) (q (q (w 0x31a09fc0df027d 0x2c1c5ac40c792fe 0x31c095805d02b2 0x76c32688bf03fe) (w 0xb6c00384e312fe 0x155c0d989e480bb 0x57c45f87bf0fc2 0x2c02e815f1186)) (q (w 0xf5202ec077014e 0xb6c02e842705aa 0x1dda02ec00b027e 0x31e0f281ab0cca) (w 0x13bc0afc15f05f9 0x145406342d581e6 0x17435e828112c2 0xb5413180a70196))))) (q (q (q (q (w 0x17603b800b05b6 0x131433684bb0221 0xb6c13182d500ba 0x29c2bb80770016) (w 0xdd4754886480bb 0x12ec3fb814d0546 0x191471c82d9098a 0x15dc00580cf007a)) (q (w 0x31c324800a818f 0x31e053805d00ee 0x83402e85e71325 0xf6418040cb80ba) (w 0x2c131813f0d7a 0xf40ed815102ae 0x446042807f0aee 0x44400582630501))) (q (q (w 0x31c02e80a700ee 0x4ac40d40cb8196 0x4fc16d816d07aa 0x1c8415d8ab88223) (w 0xf44af88c30fc2 0x5542e281518aee 0x15dc01e82db03b6 0x4ac18b8150807b)) (q (w 0xf408880ef07aa 0x32c00580cf027e 0x29c03b805d018e 0xf241838984807b) (w 0x76c17383bd079e 0x29e096853680bb 0xc6a063c3070699 0x2b341e340cb8cc6)))) (q (q (q (w 0x1f82088c39d04fa 0x2a09fc8b70aa2 0x7dc06581110d66 0x84c18d83070642) (w 0x6cc4d341118642 0x15d400082f10f7e 0xec01e84cf062a 0x54608883210016)) (q (w 0x54402e81110d85 0xec177886880bb 0x54402e858709c6 0x1760888321007a) (w 0x7a419081f705c5 0x1af455a405d80ba 0xb4402e80cb0016 0x446009800a80bb))) (q (q (w 0x44443480c30015 0x191a061c05d01e6 0x17e449b82c30922 0x1acc5b98ec1078e) (w 0x4e4269800b05b6 0x3cc2e980c3116e 0x35dc3bb411180ba 0x2c14081e50fc2)) (q (w 0x230c759854f12ca 0x22dc09c84d30222 0xf4061805d01e6 0x1fe03f80068187) (w 0x2a088c3050459 0x444434803d06ce 0x3cc21380c31172 0x984003403d80ba)))))) (q (q (q (q (q (w 0x62432f831280bb 0x3ac42e140c38ade 0xfb42334111822a 0x2f6c1bd8cab065a) (w 0x44631181150222 0x23320a8c12d0a65 0x11141564155853a 0x140c22c8bd682af)) (q (w 0x148c117818c82db 0xc142a684c9005e 0x8bc273418d8416 0x76e1828ce30662) (w 0x1f7c04680810159 0xcc409481250572 0x139c4c781db153e 0x25fc18d851b0522))) (q (q (w 0x134c18287ad0eca 0x72c0df81d3136a 0xcd20f4c3ad0356 0xc144ef83a7048e) (w 0x13941478b3083ef 0xc144c7836f011e 0x66c28886ac841b 0x104c31b8017114e)) (q (w 0x2bc179849b0942 0x15c028808f1612 0x12944e780168337 0x126c00b422d80b2) (w 0x8b417f8279016a 0x27ac13e80c702d6 0x15c11d84e70336 0x7dc106833900a2)))) (q (q (q (w 0x1e1c1d684d3060a 0x16f42df898e80af 0x1e240d8878709a6 0x23c206839a816b) (w 0x37c20b5c26f06de 0x12846b586730aca 0x2b405782b50936 0x66c25282fe8337)) (q (w 0x66e26980ad015e 0x126c2b586350901 0x1eec2738d6b02ca 0x1e6c29880e50332) (w 0x2343cc80c9019a 0x396269819b0122 0x394045803109f9 0x35aa072c16b0f3e))) (q (q (w 0x66e33989eb0142 0x29e400685691be2 0x66c6ef8df083ef 0x7dc3cc80c90ee6) (w 0x18640b580e501c2 0x134c0d58057016a 0x1e1c0f4879f075a 0x1e240dd87610362)) (q (w 0x1e6406480c680af 0x5ac26a80cb04fa 0x78c23781db045e 0x2d63c386190c72) (w 0x263c17582070649 0x2d411a807d0662 0x6c40dd876100ae 0x134c0d583050f12))))) (q (q (q (q (w 0x1efc0d887e080af 0x81c2eb80eb016b 0x1f7a063c30504da 0x275454840e58be6) (w 0xf54433843305f2 0x3bc2a640eb810e 0xcc409280eb0337 0xc14063898f0a66)) (q (w 0x15c1bb81e909a6 0x1da40dd87de818f 0x49406f829081d7 0xeb40cd80eb03b7) (w 0x31e02b80c706ee 0x91c24b84f30fc1 0x392075c5370c0a 0x1f940758129024a))) (q (q (w 0x7a40d581b101cb 0x5a2075c0c700ae 0x4a400e889701da 0x134c2f980ed824a) (w 0x66e02b80eb02d3 0x2a7c1988941191d 0x2340b58081131e 0x1f0c3bd886712fe)) (q (w 0xc1409481250336 0x3ac07281bb09a6 0x6ac0f48057018e 0x91c02886e481cb) (w 0x3ac07285370c0a 0x15e0d58057018e 0x31e02b81c30245 0xcd412383a708dd)))) (q (q (q (w 0x261427240e5860a 0x126c04f80b301d7 0xdbc2928535002e 0xdc3f0409f811e) (w 0xe941d3808f013e 0x39423787d3131e 0x15c0db81ab039a 0x38c3ef4037818e)) (q (w 0x14cc31c82350422 0xdc2378f41066a 0x15c0db8305018e 0x15c0db81d10fca) (w 0x16340b28480806f 0x15ac24d80a10c6a 0x6643dd850d09ce 0xc2c06480cd0ee6))) (q (q (w 0x27e53c87d30fbe 0x3ac05640c78b7a 0x263c1d2836f011e 0x27c0638055009e) (w 0x1232047c9f50fa6 0x50c356858901c2 0x139c1ae81770ce6 0x10408d81971242)) (q (w 0x10604680f50ad2 0x2bc5ed80310b55 0x15a40508635006a 0xb2018c7d3131e) (w 0x1ab434b80e105fe 0xc427389eb032a 0xe7c6dd80590c1e 0xf9c4c780410a4a)))))))) (q (q (q (q (q (q (q (w 0x3d4046816b001a 0x15a409781310fbe 0x1f940e687d3011e 0x7440db81c3006e) (w 0xeb40d580570272 0x15c0db81c30f5a 0xc60e18708801b 0xc601881230f0d)) (q (w 0x26d43f281b70f3d 0x3c4c774879e806b 0x740d887de806f 0x32020c0ef01be) (w 0x13cc05a400d800a 0x71c040876480af 0x1d8a046c7ad0fbe 0x6c40dd801d0102))) (q (q (w 0x31cc0b18125011a 0xcd2046c1ab02ba 0x3cc0208e3d092e 0x6ac1828057011a) (w 0xeb44bf85288083 0x5a202bc041001a 0x6ec3f0408d8272 0x3b404081530eee)) (q (w 0x5e409c84d300ae 0x2340ac40578082 0x25fc0d5805702f2 0x156443340418082) (w 0x10409481250be6 0x20602087e480af 0x204304897f1279 0x1f0a040c00d00ae)))) (q (q (q (w 0x2040d881bf013a 0x36006804100ae 0x7ac3ce81fd0f35 0x15e00681b7006a) (w 0x15c3f784e30fc1 0x234a006c00d0062 0x143f34031800a 0x1f8202bc0070baa)) (q (w 0x1392040c327199e 0xd64296894f0532 0x1a046c6b10146 0xedc3f382d30c3a) (w 0x204237837b122e 0x2343f8863d001a 0x245a040c7ef0fa6 0x1fc4193846f06f6))) (q (q (w 0x18f43e9819d031a 0x13241bd822a811b 0x2d34169834f1c76 0x143f3808d000e) (w 0x1f9431e800d060a 0x1f8a040c7ef0102 0x2063f780810aea 0x35a2046c53d0fc1)) (q (w 0x120c16186570c5a 0x2fc42d08a970c2e 0x2343f0810107be 0xdcc776832103fe) (w 0x17f406a80070fa6 0x2d4a046c5750fc6 0x1b406b8a3b01b6 0x4d43f3808d0f5a))))) (q (q (q (q (w 0xc1419180d5000a 0x1c2ba87dd001a 0x340038f3b00ae 0x15e3f780810fda) (w 0x1f7c0978537034d 0x1f8c02b8d87031a 0xc143f787d30aea 0x6341ee865080af)) (q (w 0x20609783051b0e 0x9cc67181210755 0x148c0408536811b 0xeb430f835f011a) (w 0x299c00088c28103 0x23e5a888d0811b 0x341a782c7011a 0x20630f808103aa))) (q (q (w 0x38a428186030845 0x2f2c3578591129e 0x4046859306b2 0x38a40b6409d83aa) (w 0x2f2c3578591129e 0xc5204fc1d506b2 0x1a4428a80fd053a 0xc52050c8d10bfa)) (q (w 0x234405086bb0322 0x164c04f40a1912a 0xc8c04e81090142 0xd643578d10813b) (w 0x234006808e813f 0xd3c1b88523013e 0x942046c1d5013a 0x34047cf3b01b2)))) (q (q (q (w 0xd3c19184cf0212 0x2d441b987cf1162 0x2040468007001a 0x13840e0409d869e) (w 0x27c05185a50a46 0xd643578b77145a 0xdc404e842f0cda 0xec190409d811a)) (q (w 0x2f3204fcf3b01aa 0x7fc0a4824f0206 0x1e479d80d50642 0x1c00683051e46) (w 0x64404f40a1800a 0x3405080071ac6 0x136c19184cf0212 0x15c040809d011a))) (q (q (w 0x21ac00088688103 0x15b42b78374811b 0x158c2b3843c813b 0xf5467a875a813f) (w 0x462050cbad07ba 0xf8c04f829b07da 0x134c2f3800707be 0x27e1ea83d70142)) (q (w 0x2b600980f91011 0xf5c21d809f0e9d 0x2862e580a0813f 0x3e4c3aa8f3d1acd) (w 0x27c43381d1038a 0x4e41ea88270bfa 0x1c2057c3d709a6 0xb6c00e88010dc2)))))) (q (q (q (q (q (w 0xc7c709834f06e6 0xa6c79d83f101aa 0x1c22580790eba 0x3a2c0ea84d3106a) (w 0x1d3c413836b015e 0x7ec04f88670142 0xf541ef8bad07ae 0x27e1e883dd0e8e)) (q (w 0x136a050c75b03c2 0x1d6c1ea80a1141e 0x19c426082a0815f 0x15cc67388090b0e) (w 0x10e421983d50fbe 0x2bc3ae80ad0142 0x2b63ad8001100a 0x10cc056803d1ad5))) (q (q (w 0x2b6050842d0872 0x27c28580011009 0x43ad40af8eb6 0x31e0e88f3a816b) (w 0x31e0638651000d 0x3261ed83d909d5 0x2bc3cc83dd018d 0x1d54549886707aa)) (q (w 0x20143ad809f015a 0x19ac58940c7816a 0x2ffc3ae86af0b22 0x32408181490226) (w 0x1604245857d0a8a 0x7441e883dd0e8e 0x1d54549886707aa 0x2bc3cc80d7015a)))) (q (q (q (w 0x2d44028101003a 0x31c06a84cb0a2a 0x27c05083db0eb6 0x27e01e85ec803b) (w 0xf92050c03d1081 0x128c25e40ad8b72 0x2d61828ed8815f 0x912063c0cf024d)) (q (w 0xf41cb40c98bde 0x36e0db8c14819b 0x952070c0cf0805 0x1a1c10040e3822e) (w 0x146c13a80ca81cb 0xba400340cb8cc6 0x3b6176800681d7 0x1a07ac207000d))) (q (q (w 0xbd400340fd85ba 0x48617b80068237 0x1a091c5e7000d 0x179400341258bc6) (w 0x4a617c8006824f 0x1a0a9c2e1000d 0x2140034087810e 0x20e0418006810b)) (q (w 0x1a03ec07d000d 0x8bc00341598416 0x596118800682bb 0x1a0b4c233000d) (w 0x8dc003416d8472 0x63611a800682ef 0x1a0cac25d000d 0x97c003419784b6))))) (q (q (q (q (w 0x6661258242800f 0x1d3a045c24b0115 0xa7c2d4401d803a 0x25e1d080968337) (w 0x66a0ccc2b70331 0xf642e0419d8246 0xf741ea8623033e 0x67e1ea81270eba)) (q (w 0x69e267817f0629 0x720ddc1d10771 0x54c13e41c1831a 0x185402540ed81da) (w 0x2dc02680b28097 0xbe017808a809b 0x1e4a05bc52106e9 0x305443641c78026))) (q (q (w 0x15bc46c8b2305a6 0x6c446d8241085e 0x220c3e184b70fca 0x56451c41cd807a) (w 0x8aa0eac1250b2e 0x339c3f241e18742 0x3bc0ac832083c7 0xce019820283d3)) (q (w 0x1720b9c04f02e5 0x13f20f5c2650492 0xc0c6eb41f7853e 0x2d20fdc8150976) (w 0x2d61b182bd02ba 0x10bc6eb813b116d 0x34e44364201862a 0x2054100856d0696)))) (q (q (q (w 0x802101c593062a 0x80c46986230d3e 0xd640404201862a 0x164c100810d10da) (w 0xde2040c8db0fca 0x3b6c3448523089a 0x2fd2100c66d0c06 0x15b458989c30682)) (q (w 0x1e7c0a882011bae 0x220c40a85930102 0x20646d8315085e 0x5462b6852b0349) (w 0x992101c0f501a1 0x594028827d01ea 0x18a4166865a80a3 0xf1c1018320840f))) (q (q (w 0x13040b981968407 0x74346836d02ca 0xc6407d8663060e 0x48416d83eb0642) (w 0x82e32f8cf482e7 0x83609381691d09 0x72108c44108c5 0x4600880170036)) (q (w 0x33200bc5671651 0x4c434401b812a 0x69204ac87f01f2 0x140bd40cd847a) (w 0xa7c2d6422b8bfa 0x101c6a1422d8246 0x17fc116422f8ad2 0x1784452423197e2))))))) (q (q (q (q (q (q (w 0x1a044f482ae8467 0x32c28342358c46 0x11dc1b48073049a 0x13b408c822f080e) (w 0x21da039c569095e 0x2da065c8e51e36 0x2de1b484c71976 0x94a028c0510329)) (q (w 0x19bc5be4195816a 0x8e607a84e4846f 0xa4430280ef0381 0x56418e40ef83b6) (w 0x8ee1f684368383 0x9060c681310c09 0x94a11cc3710471 0xd64198815d0a46))) (q (q (w 0x1b2443483050472 0x14b41294243819e 0x3be09680ee848b 0x10a2122c0cf0489) (w 0x91446042479e3a 0xeea121c24310d2 0xa7c0cb42498506 0x259c28c83548497)) (q (w 0x21c12582191b1a 0xb2416b84ff0eee 0x27942c082c3059e 0x6fc67881dd072a) (w 0x35b405583230136 0x90c3f088bf0922 0xab2126c8b710fe 0x18443208a3f0892)))) (q (q (q (w 0xdec1be83830d5a 0x10dc3a142518a8a 0x13a42fc83ed0096 0xca41a781030d1e) (w 0x1a4c26782511eaa 0x145424883230136 0x7444f284ff0a8a 0x22d212ac66d1866)) (q (w 0x2ccc460825507f6 0x2ac3cd88b9117e 0x93427d82431ada 0x42121c8b710fe) (w 0x48c1cc424d9a6e 0x21c12642558d5e 0x42094c1510252 0x343c941518402))) (q (q (w 0x4a43df424d83a2 0x6ac0e981cb0eee 0x90c357842f04aa 0x1dda094c8c1101a) (w 0x6ac0e98161010e 0xfcc26b810304aa 0x4a427a88c1116a 0x952043c8b90486)) (q (w 0x1e6c12188c103a2 0x21e45b887f010e 0x1b1414f814d04d1 0x68c234844708ee) (w 0x15a4278800b0d62 0x2cc016810e8253 0x6ac23582c30d16 0x11cc1da83b30a46))))) (q (q (q (q (w 0x16ec1bd8d7b057e 0x19b40d180a308d2 0x21a016c0cf0d62 0xb446040b38252) (w 0x21c43f80b30f36 0x1b9c164826a805b 0x2d5428781c30c86 0x18447a885f910d2)) (q (w 0x254c345824506f6 0x1ac433680a308d2 0x22fc44888bb1182 0xb41a781290f36) (w 0x22e443f8d6d010e 0x5fc1228868805b 0xb446088b50d62 0x5400e402d810e))) (q (q (w 0x352a007c019001e 0x23045e38015847a 0x16da00cc087005a 0x42016c3f7044e) (w 0x1ea2043c4bb0606 0x2d404b40b3838e 0x21c46040978d6e 0x6401e84fb0286)) (q (w 0x2544604087901a 0x641d68087021f 0x4a64068194810f 0x1e6c0948f1b10d1) (w 0xf404388b9116a 0x122461f40198032 0x4a65738ef2810f 0x1f8409f837f0005)))) (q (q (q (w 0x22dc0e588911176 0x3a0422180608007 0x15b41ba40619906 0x13240ae8522827f) (w 0x22cc1ac83270662 0x35e20a6c3050472 0x16ea00dc00f0036 0x54c13241618cda)) (q (w 0xcbc0ba8196832b 0x1fbc0dc87a882eb 0xa3476d80108347 0x71e06786b30606) (w 0x7140c241d385b6 0x90e0588d4a844f 0x8d40c4849f0021 0x1ad42b48cd50cbe))) (q (q (w 0x115c2a042458692 0xa1479b8edb0ada 0x1acc220880d1da6 0x1a7c061801084ab) (w 0x1e9a061c6230d6e 0x1a0c190425b8bb2 0x165c14f85a70fe6 0x80434f801084bb)) (q (w 0x192a100c42f0d5e 0x6243f989cd027e 0x165c092829f04ba 0x9761838318827f) (w 0x5dc11c83590661 0x29a40614239860a 0x48435b8623024e 0x1ac475280cc8187)))))) (q (q (q (q (q (w 0x1400c40cd8ad2 0x1ad45e3815084bf 0x97c09f801882a3 0x6e4600413f9182) (w 0x226c43f809f098a 0x6411c88690aa2 0x4fc45a88b70fc2 0x2cf41e5409f9182)) (q (w 0x5c443442398e1a 0x43c09f88b504be 0x230400c8243013e 0x1a611180688033) (w 0x40c27483ed0e2d 0x4fe0ec8c20813f 0x27920ecc1e50785 0x2fa422b41e5806a))) (q (q (w 0x97e335827c8487 0x220c656828d03f5 0x6e43ca41fb8d26 0x9c435242618fb6) (w 0x98e3318307176a 0x13ac10c816b0781 0x199c33483071786 0x22e04580a482d7)) (q (w 0x1fca052c34f1699 0xc1c4d942698a7e 0x586358816084db 0x27e2ea809f1a71) (w 0x2d340f9c34f03e5 0x21a42ed800d04df 0x6445f82d3116e 0x302138c8c10cda)))) (q (q (q (w 0xc140988327015a 0x14543038930815b 0x7643cd81b90afa 0x151445f89f10eee) (w 0x300c3f0809d1806 0x9c443f88b71182 0xa543f0409d90d2 0x25405182d306f6)) (q (w 0x27400d879b1182 0x6e00c88bf10d2 0x6c04eccf10fc1 0x22dc00c88bf05a6) (w 0x30601e887e8147 0x21fc16d8255038d 0x1be42fa40a38146 0x41e4518107027a))) (q (q (w 0x22e2051c0a31181 0x11a406686110b6a 0x22fc2ed880d1182 0x6e05180190036) (w 0xa051c2d301b5 0x1f843df83530712 0x343008b4d076e 0xf443f82d3116a)) (q (w 0xe00c88bf0036 0xc43482d30139 0x22dc01e887f1182 0x6ea001c019117e) (w 0x176c460866d03e6 0xb4c001879b03a2 0x27645b88bf0032 0x131428a88250fc1))))) (q (q (q (q (w 0x22d4460809d10fe 0x6c001879b116e 0xdec0028ef28007 0x10418283b715ce) (w 0xc04a82d30d62 0x21a2020c019117e 0x6c45a804102fe 0x38a411e40418006)) (q (w 0xedc1a7837b12a6 0x5843df81c3169a 0xb4c35880410f36 0x22fc00188c1012a) (w 0x175401840038032 0x346402f81988063 0x20435788da8083 0x804315852280bf))) (q (q (w 0x15b45da408189b6 0x5ec2ff80110ce6 0x256311811d0082 0xc460880d0b21) (w 0x352c460409d90d2 0x6fc2be85150006 0x22dc04e85450fc2 0x1f841c28e0e813b)) (q (w 0x33645c809d0032 0x203445a82010129 0xc0668623075a 0x5c400c809d0646) (w 0x15942c84095813a 0xc40688c102a2 0x8cc008409d812a 0x27604e8868819b)))) (q (q (q (w 0x383c1bd80590029 0x5646080030032 0x5445c834902a1 0xc04a880d1182) (w 0xd240664015813a 0x21fa00cc6230d6a 0xc31e80150d36 0x3cc342815e8007)) (q (w 0x3c0a00ac4ef096e 0x5436440958206 0x12c40d740158006 0x142c25b845306ea) (w 0x13bc0a18139095e 0x356a00ac0150006 0x47c3568b930c22 0x151427f866d06f6))) (q (q (w 0x13ac11d8732813b 0x2f7a066c103020a 0x1664070800700b6 0x16742d180b907da) (w 0x2e4c5d28009086e 0x3340a280d502fa 0x38ec1a782c301ba 0x1f641ca809d1eaa)) (q (w 0x145426781090136 0x1bc033806309fe 0x12bc4f28545031e 0x21d424888630006) (w 0x934599806390da 0x21d443688630f26 0x3632066cd6d002a 0x1d4c1aa84370b62))))))))) (q (q (q (q (q (q (q (q (w 0x17e402586410512 0xedc1a782c901ba 0x13fc12883b500f6 0x19b44f285810a2a) (w 0x1e8401a804b8922 0x2cf40a040db8f4e 0x184451f870d0e06 0xdec1be83830d5a)) (q (w 0xb243768710820b 0x3d5471d807b0dae 0x19c037810516aa 0x12bc248804b031e) (w 0x4160e8866d0006 0xfb420889ef17bd 0x50661987ec823f 0x33404d80db020a))) (q (q (w 0x35b400a80ab0d92 0x5060a087a682a3 0x151401a857f0922 0x5436480cd02a2) (w 0x57e61987e482a3 0x540a881618f3e 0x220a8c6c9019a 0x2745c98b551f22)) (q (w 0x12440868395028a 0x1f6c04ec9e709fe 0x15140c7806700de 0xc04d84af13ca) (w 0x124444386c9019a 0x5443ca88831116 0x1e5450c8d6d002a 0x54600a81511106)))) (q (q (q (w 0xc2f58f130095 0x35b405581510136 0x543c987a10f4e 0x1f404183d48097) (w 0x5402587a88107 0x33606688768097 0x1d0c39283f10049 0x190451f84491bb2)) (q (w 0x1a4c1bd86ab0c22 0x147a012c54509fe 0x1d141358561083a 0x44c36b82c90e7e) (w 0x13fc3498b551c76 0x1bc03381d113ca 0x94472406f9866 0x334619810500de))) (q (q (w 0x12444f28545031e 0xc25784cf1666 0x35b405581510136 0x3d4a012c04b03a2) (w 0x50443a404b9b22 0x9600a802500df 0x54012816110d9 0x14540d2888c804b)) (q (w 0x33c4f289e70a8a 0x94441888b02a2 0x9444187951432 0x33c0a64015802a) (w 0x3360f287a6804b 0xc59180250f51 0x3bc0664141802a 0x1e7c00a81410a8a))))) (q (q (q (q (w 0x52066c01501de 0xd0c28d40ef804a 0xc182824108da 0x5406780ef0d92) (w 0x23d40e88e40819f 0x33400a80cf004a 0x5401288da819b 0x3bc4464015819a)) (q (w 0x149c0084015802a 0x4ec21783d3004b 0x64c0198162819b 0x114c2a182fd003a) (w 0x3cc0a18ced05ca 0x12bc277850b096e 0xc06681ae8067 0x332067c01509a6))) (q (q (w 0x1fba077c00301fe 0x3bc07fc8771866 0x13aa067c0cf002a 0x1a077c25700b6) (w 0xd6a0a0c29f0246 0x52c0c78bab023e 0x50e00184af0292 0x52e19383050381)) (q (w 0x46423b8d23035d 0x12bc00a84ed045e 0x1acc60d41518006 0x3f406882a682c3) (w 0x92a068c00f01d6 0x14e204825700a6 0x13ac077804f0495 0x12ac0b740eb80a6)))) (q (q (q (w 0x92c161811b0fa2 0x13ac02d8055009e 0x35b400184af0802 0x1a4c0508150809f) (w 0x3c35c807280ab 0x2d426481e080b7 0x8941e54073860a 0x239447687cd0b6e)) (q (w 0x19c04d888d10ee 0xf7c0fe8103082e 0x35b40a584ed14ca 0x2d4037888a816b) (w 0x11dc69183690296 0x8bc203811907da 0x12bc00a842109da 0x3c02a81390006))) (q (q (w 0x1edc0d9855c802b 0x3244359833f034a 0x3c1d6886d10ee 0x240c28b92816b) (w 0xb427f85550046 0x160425380b9031e 0x13ac086813313ca 0x3ac43b88e511da)) (q (w 0x12bc0b080d100a6 0x5409c8d6d0006 0x1540dc84910136 0x14e0e98876805b) (w 0x2e4c2e48f910b3d 0x19c5938ba5009e 0x13fc28a80d50046 0x27942c08145031e)))))) (q (q (q (q (q (w 0xb422e8053021a 0x35b425786930372 0x5402d83ad00aa 0x1fbc248809b0006) (w 0x540e9805b11b6 0x3c03940238006 0x74c01188f4805b 0x32ca00ac015005a)) (q (w 0x13bc0638ccd08c2 0x1acc1084023895e 0x11c73c404f801e 0x18841fa8d8d0eb2) (w 0x3742fc86410192 0xe541a782490592 0x1e2401a81dd19e2 0x1e9c3cf84910f2a))) (q (q (w 0x1a4c01184610f26 0x11e00180150b5e 0x6ba029c1590bad 0x98c0294047808e) (w 0x8c36484ef018e 0x157c04a84ea80a7 0x1e4c023862f07fe 0xc00a84af00a6)) (q (w 0x11c34980a0808f 0x2ac0828062808f 0x4e401a809b1666 0x57c4364053808e) (w 0x4e4037804700a6 0x19c04e4053808e 0x6e40de814913ca 0x221c44187db021a)))) (q (q (q (w 0x26c02988631116 0x3fc0234053808e 0x5aa029c053111a 0x167c3e6831b03be) (w 0x1e0c21b8f9107da 0x13fc03380d51726 0x63c0a2830f037a 0x43404389e50b02)) (q (w 0x2ac02784af0372 0x3c2488003002a 0xc00a804f0fde 0x11c04d887711b6) (w 0x14c0018015009e 0xc00a804f11ea 0x3ec0a5404780a6 0x9041b08605003a))) (q (q (w 0x56c05b405382ee 0x12bc27684070232 0x5b46f54055801e 0x32bc184819f00b7) (w 0x6242d48bf10ce6 0x172c0ea829f0b2e 0x540298055008e 0x5600184af0d26)) (q (w 0x5406680cf1119 0x65a023c00f0006 0x1a9403e862901de 0x7b407d8663003a) (w 0x197410183f90632 0x2f9c1b180f50a02 0x12bc02381210d6e 0xc00a80cd0066))))) (q (q (q (q (w 0x5a412f4033801e 0x3c68c85970306 0xc00a84af0066 0xc740ac8b7c8067) (w 0x90418283430522 0xa441b484ea808f 0x702029c00f095e 0x14c097801d01f6)) (q (w 0xcc19d83050482 0xce00780150006 0x19d40768123040d 0x12bc11786290d4a) (w 0x14e00786b509da 0x14c00781270489 0x5600180150066 0x124443181d10c75))) (q (q (w 0x12bc43a8793016a 0x124450d863a8067 0x21d404f88e280a7 0x142c1f683df1412) (w 0x177c00184ef0582 0x36c7234055802a 0x1a4c0d780550066 0x177c055809b0006)) (q (w 0x124478b4055802a 0x28ec79d863b020e 0x542ef8003095e 0x2894271888c80c7) (w 0x4e4019806303a2 0x177c04d800300aa 0x2944ae4055802a 0xb4c271803700c7)))) (q (q (q (w 0x8c3d38e470922 0xc34981af0cda 0x50a011c0150bbe 0x74479d8a2b0af2) (w 0x19e00a80790bbe 0x12442718a250c75 0xcc033888b111a 0x2ac02a80230272)) (q (w 0x177c04d8003095e 0x19c43b4023802a 0x3340d788ed111a 0x3c04d80030046) (w 0xb4c00680628047 0x1e9c723866d0922 0xce2ef8693035e 0x40c09a8359007d))) (q (q (w 0x18ec0a480d5023e 0x222c471800d1e76 0x1e4002805311ea 0xc59184af0066) (w 0xce00a85df060a 0x1bf40348da900c9 0xf8438f87270d96 0x47c05d829b0052)) (q (w 0x3cec31d848b0292 0x1e4002800d11ca 0x3340d788ad111a 0xc25785df0066) (w 0x8e011800f002a 0xe4400782850fdd 0x5434980a1050a 0xc9a019c00f0046))))))) (q (q (q (q (q (q (w 0x216c19d83050cde 0x8c142803310ee 0x8e00780030d26 0x7c2019cd130399) (w 0x138c10f87c3006e 0x235444182d314d6 0xfe3cf886d1132 0xfc1d6804f03f5)) (q (w 0x33446c85df0066 0x3c01180150006 0xfe08681808067 0xce011803311b5) (w 0x8742cd892716a5 0x9c05d833d050e 0x5245358617076e 0x341698f3b169a))) (q (q (w 0x300c2c8888311b2 0xc4191889911aa 0x1e7c46d800f00f2 0x5401980031646) (w 0x6ba011c023099e 0x342453283df0536 0x12bc203801506d2 0x8c08c83ed09da)) (q (w 0x21d200ac00f0006 0x218c09d81bf13ca 0xc43688770fb2 0x15b400885690a8a) (w 0x1fb2011c0150ade 0x11e43d3403193ca 0xce3cf87890f2a 0x354027cbf11749)))) (q (q (q (w 0x4429c810d028a 0xc00a856f0ada 0x14c01887e480a7 0x4ec2b48545006a) (w 0x542b7856d0022 0x9844f240318006 0xcc0188add1116 0x12ec29c84b70046)) (q (w 0x15a42a286930276 0x542b7856d0022 0x8c447a40238006 0x236c00581a313ca) (w 0x15a42a280030046 0x542b7856d0022 0xc09d814c8047 0x542b7856d0022))) (q (q (w 0x30c04b4031801e 0x8c0188047005a 0x32ea011c00f0006 0xb625784ef01e6) (w 0x13a018c1d104c1 0x279406a88f50a72 0xb401980311e76 0x442b485450006)) (q (w 0x8c00a856f0ada 0x8a41b280888067 0x23d40d189e4806b 0x35428a804e80a7) (w 0x14a027cf3b0afa 0xc019802d0976 0x15bc2b680110a8a 0x4ec0d74033802a))))) (q (q (q (q (w 0x15bc2b680110066 0x2fa029c003002a 0x14ec026808b005e 0x128c17d80af0122) (w 0x6e401887650f5a 0x4e400881ab038a 0xcc0298c49009e 0x15b42b785450006)) (q (w 0x42017c023002a 0xc2b7856d005a 0x15a4017879f002a 0x874409402d802a) (w 0x9c19e82870552 0x2d345358617076e 0x9e79d85df05a6 0x220c013805f11b1))) (q (q (w 0x434085886d0a0a 0x3cec0a481030176 0x1e43f2889911aa 0x15a40178023005a) (w 0xd43bd4023802a 0x6b40da88830f86 0xb401181ab036e 0x15a4001802f0fca)) (q (w 0x542b7856d0022 0xec463a8690802b 0x34cc0844023869e 0x1244102402d8bde) (w 0xc609285a6805f 0x8fc08b80170021 0x159c0c340178d76 0x3c13e40338ac6)))) (q (q (q (w 0x1360078522806b 0xdb2027c00f0865 0x3c6b44053801e 0x17e0078ec080ab) (w 0x62a031c00f05bd 0x3c0f74065801e 0x1be007821a80cf 0x392039c00f1d5d)) (q (w 0x3c19b4087801e 0x22e00780d28113 0x142048c00f02e9 0x3c11a4051801e) (w 0x25e0078172812b 0x5a007c00f0101 0x5e276852f0066 0x13e027812b1311))) (q (q (w 0x2472018c5970061 0x27a41ac40818416 0x1eb202cc0590c52 0x26204ec7cf19ce) (w 0x266191809b038a 0x63a04fc2830db1 0x2792050cc490a8a 0x2be24885df0c7e)) (q (w 0x11622f80450e59 0x1dba05ac38f11c9 0x13b435f801301c6 0x2dc1ef8c9c816f) (w 0x3e444340b79526 0x42447888ed1a66 0xac444040bf8bde 0x40c1f68c8a8187)))))) (q (q (q (q (q (w 0x3541ef81470536 0x1e42768d091526 0x3361fb80bc8193 0x21e2061c0c3119d) (w 0x2f2067c0f90026 0x21d205ec13d0bba 0x1ea2009c0f90026 0xe4a059c0b301f2)) (q (w 0x3465498ccf00ca 0x2860e784930141 0x21e2069c0f111a1 0x105a06dc86b002a) (w 0x4206ec14904fe 0x5446740118ac6 0xfb456a40e391f2 0xf7c127829b0432))) (q (q (w 0x17f42058dfd03fe 0x1fc2072c0790bbe 0x2202075c7e3002a 0x282076c88f002a) (w 0x5446e407580ea 0x48c6ac40a1918a 0x1b5c08980cc81df 0x174c388870d0e4a)) (q (w 0x2360468876819b 0x72078cf9113b1 0x72c07840f58342 0x4bc186833281fb) (w 0x41608e82aa81ff 0x102012c5390049 0x178424c82a500b2 0x2312020c6b50622)))) (q (q (q (w 0x43c45b40598186 0x5406788dc8187 0x23da067c0e300b2 0x422086c8cd002a) (w 0x11fc464411788fe 0x2fe05f88d48233 0xc5402c8001021d 0x186c1c58698823f)) (q (w 0x33e06780ec8243 0x49e3e780150f81 0x3352095c0031185 0x6424c856b012a) (w 0x72407840198d6a 0x48c2a38cf4812b 0x34043e2412f853e 0x3d4c03841338f6e))) (q (q (w 0xb437080fd00e3 0x72c2c0848b058a 0x133c09c87970266 0x9422e85151a26) (w 0x2622099c00b096e 0x12bc27781331b3e 0x5400584b7004a 0x1ee435087da8273)) (q (w 0x4140978139111e 0x344c25f803d01e6 0x2c25b85270a2a 0xb94027412f802a) (w 0x12fc25784ef01e6 0x237468088d2809f 0x414097888310da 0x13c00a85270b9e))))) (q (q (q (q (w 0xf400584b7004a 0xffc165801c820b 0x3df447b412f84f6 0x344c2678133024e) (w 0x5425b85150016 0x221430985b48267 0x4cc431888b111e 0x4ce01e85df002a)) (q (w 0x237446c8ce911a5 0x414099888310da 0x4bc02785cf007a 0x12fc00584b7004a) (w 0x13e00a84ef095e 0x54027812d0c11 0xdcc66e404f81e6 0x2c000807681e7))) (q (q (w 0x9b401a400b809e 0x474106819d17e2 0x1fba027c5970306 0x38c00587a919ce) (w 0x21dc0c88056820b 0x1ea447688ad020a 0x1aa08ec0e30016 0x2d2035c387122e)) (q (w 0x23400284cf1c36 0x133c00587a91316 0x1784088412d823a 0x2d418888e108ea) (w 0x133c00587a91e36 0x44609688f9023a 0x1405a80610fdd 0x23b40888061811a)))) (q (q (q (w 0x474267800b0f52 0x1ea478d811c8223 0x103c51a412d8016 0x13e46968b33028a) (w 0x494018819b08aa 0xa7c09680b50b2e 0x23d426781d10aee 0x1ea408e81150222)) (q (w 0x1ea40e881f90016 0x133c030811d0016 0x2c47687a9023a 0xca45aa845080c3) (w 0x70c1da80a904b2 0x35c06640a9870e 0x2dc41a8806d1e76 0x2d4403d88e5008e))) (q (q (w 0x1fbc002838d0dde 0x1f340e180a910ee 0x1ea446780e303fa 0xeb400588ed115a) (w 0x34a4023c06111b6 0x2d203dc00b0f52 0x236c09180191e36 0x1ea402384cf00c2)) (q (w 0x6603d88f90016 0x3840b68abd000d 0x183c696829307d6 0x494018819b08aa) (w 0x6478d80b50b2e 0x133c00587a9053e 0x1041a34007808e 0x133c03088db0196)))))))) (q (q (q (q (q (q (w 0xc8c00587a9008e 0x28c3f74019800e 0x1ea4003801911ea 0x63472140078016) (w 0x3541a183b5028a 0x3412981f7069e 0x11c2678007011a 0x2f200cc00b0f52)) (q (w 0x3cec1f981490052 0xacc00c80790126 0x234002800d016a 0x1ea402384cf000e) (w 0x222003c8ad0016 0x41443b8305046e 0x66003888d119e 0x223400c84cf003d))) (q (q (w 0x12c1db4007800e 0xe1c01b80fd052e 0x1e5435e80968033 0x197c07987870032) (w 0x33d43cf85c70f42 0x5c2fe8123009e 0x1eac3d18797053e 0x66000879d002a)) (q (w 0x17ac3c380370511 0x1e7c363814f167e 0xe1c3d387a30f2e 0x1e7400a87ab0f2a) (w 0xcc676401f8002 0x342429784ed0056 0x43ce84af003e 0x1c4404a8042803f)))) (q (q (q (w 0x184c1d183ef147e 0x49402d40298922 0xac3c380290f42 0x1e7c19084e30a7e) (w 0x7c1d680b305b6 0xa7c00c87a704b6 0x543d587a30f2e 0x2c00380010f3a)) (q (w 0x90401581f68033 0x2c3ce80190f26 0xc7a00cc0070002 0x19fc657402b8986) (w 0x1a3a019c30907d6 0xdc1da402b8056 0x339c3ed4041870e 0x3cc00b80410087))) (q (q (w 0x199c01582db069e 0x8b40918cf50cbe 0x3aa020c29f0bfa 0x10407680a103ba) (w 0x199c015834f05b6 0x48c67a822d0cbe 0xa7c00080170bfa 0x17ac03587ca8083)) (q (w 0xb41d685770d8e 0x1b1c44440478002 0x12c0fe87ac8097 0xb40548c33008e) (w 0xc8c04d80150002 0x16c0704047875a 0x35b42cb80310066 0xce257829f0b96))))) (q (q (q (q (w 0x40238c3301d5 0x1c00580410066 0x271402240478032 0x279406c80d70aa6) (w 0x89c04c80290dc2 0x12442f587b9144a 0x26c000888b0d8e 0x272014c5770646)) (q (w 0x138c19080d50132 0xa7c055802905b6 0x10a014c033002a 0x10401481e301f2) (w 0x11c00c80070016 0x40c5dd81968053 0x51408d80830a8a 0x7143c2801d13ca))) (q (q (w 0x49c03a80d501f6 0xb6c1f584e30642 0xa4076810d019e 0x2c0208033008e) (w 0x6414f80070002 0x14da014c015095e 0x1f40a0403380ca 0x372020c15302ca)) (q (w 0x1bc408981670042 0x3e4437084290e66 0xdc0c88f550702 0x10400e80b910c6) (w 0x4dc03a876f0952 0x21bc06d87b710da 0xb6c02680330136 0xfa4079802b069e)))) (q (q (q (w 0x8b432f866707be 0x17f4091804f19ea 0x12bc14f8001002e 0x19bc073801c8043) (w 0xce182824103ee 0xb2407e8f531e99 0x15fc2f5847d0f6e 0x15dc248824d0d8e)) (q (w 0xde1d688750136 0x2a4c07383e301e9 0x21b46848ccf09da 0x36c00a84af006e) (w 0x8243ec40378002 0xdc43180b710da 0xcc43a80db09a2 0x2c01481170042))) (q (q (w 0x8600c80070002 0x75c014cc330fc5 0x197c333802b05b6 0x17f40918cf5045a) (w 0x1c0008021053e 0x4014402b8032 0x234428a84c48053 0x3540e2809913ce)) (q (w 0xb6c27183210f82 0x233401481d7023e 0xa7c00380010056 0xa601081190032) (w 0x5741da8e430289 0xd3c02680d5001a 0x162c12981f703ae 0x640108029011a)))))) (q (q (q (q (w 0x22a00cc007053e 0x26fc3d5402181f6 0xb6c1e34029802a 0x1e4c0fa86bd00de) (w 0x1e540c887888057 0x1eac3d187970056 0x235a015c029002a 0x1e9c01787950042)) (q (w 0x1e4c00287a10056 0x642ef80070052 0xa600580150f56 0x34400b801f0f25) (w 0x2c014879f0166 0x8843e2401f800e 0x28ec0d484e3020e 0x40e8802d1e76))) (q (q (w 0x1ee2014c5df1ac6 0xae44384e30352 0x83c46f81a90f89 0x1bac32f865503fe) (w 0xb6c2f58961156a 0x358c014802b0d7a 0x41c51d40298bfa 0x17ec2ef8d631e76)) (q (w 0xa601488e70442 0x3d52015c057003d 0x3f46238f530a3a 0xb60e882c51ac6) (w 0x15c017c4e30f6d 0x45c6b18191005a 0x5400f80e50052 0x22019c0070032)))) (q (q (q (w 0x99a004c179042e 0xa6c00487b900da 0x2ec0858ba507be 0x3cec51d851501aa) (w 0x358c0dc8557018a 0x39444287db0bbe 0x196424e876e8013 0x84c01a862d17b2)) (q (w 0x197c01280750caa 0x2fd455a86eb0d22 0x12bc35e806f05b6 0xcc00440418bfa) (w 0x3940148041022e 0x642ef801f002a 0x23c0934009800e 0x35418f834f06e6))) (q (q (w 0xc14006802b1e76 0x2401d887901da 0x39401481170082 0x358c00a80070002) (w 0x2600c85df003e 0x4041ef8b390fd9 0x1e467381a90f5a 0xa62ef80ab1ac6)) (q (w 0xb436380af18c9 0x5425783ad03a2 0xae2ef80ab0aee 0x222c2f58a25015d) (w 0x15dc00a84af0d8e 0x67 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16980287575),(1,2089172),(2,1892535),(3,2064597),(4,132505581297761),(5,1745049),(6,12281454625),(7,140204713058519),(8,1013432526134952140),(9,1139542662221144176),(10,2089175),(11,1139543211977138389),(12,1744936),(13,140203840430292),(14,9798992004),(15,14430150680),(16,8855405546411411300501),(17,5192923322689795542333204327800865),(18,139103053717710),(19,18777495539307656004503172285087236102),(20,5132043905930351289062807245758489),(21,5132043905930351289062807916847129),(22,38387305919393003456405529),(23,1139527815927349276),(24,129757875568680),(25,5132043905930351581796783628820505),(26,12483674284),(27,42041703677381439789392091086584291382),(30,1581209),(31,247715023881969672),(37,628950013370509883752045084700),(38,16980091054),(40,8560127016499953066024),(41,9445872513900143394990),(42,9335115471767049961629),(44,117654187327552),(46,1044926384022028328),(47,140204712665279),(49,9408979020802640289975),(51,12953575607),(52,56628070391815),(54,184665178854596613),(55,139104395731121),(56,4504923411159820272064127942435418061771448349),(57,896316943107244164),(59,14362550358),(63,84121834545192),(64,9445872508951737368740),(66,84121834528808),(67,76473450466225446849208509),(68,12953510038),(70,14362787894),(72,57733181580107307199561768),(77,1491011),(79,508967238012215341),(80,123153758814294),(81,4169256924873459228697),(82,851242456342405152),(83,118209782341785),(84,38387305779781415947444249),(85,131948576833633),(86,8855405532666844602396),(88,1139543212379840724),(90,15436791910),(91,5132006767729173024900935059947545),(95,139645158162518),(96,14228332608),(97,14227865664),(99,72544072572557683256926340),(100,9335065929424985989145),(102,2150190453584585906418743339270148),(104,1139534415213011127),(105,963839597006733376),(111,10268876947),(114,1139543212378365977),(116,8117414155484079988869),(117,8456421406),(119,9445872508948784119848),(120,122408425186410817409777693),(121,1139548160517644445),(123,116558367203465),(124,139103321989175),(126,122408425186410817410048029),(127,968380035039068307),(128,1139528917520515229),(132,7181353014),(134,131949851967574),(135,15101231168),(140,1753195),(144,69825901363247),(145,16175145000),(146,15638257704),(147,85770363387932),(148,633902378470248625022430535858),(149,1736830),(154,139100167708820),(159,66498484090637877402304657),(167,572019281593229374),(169,132503030849576),(170,1139534415145074774),(171,490936893496999980),(174,100617059360808),(178,96218475716648),(180,127005338427432),(193,16175128749),(200,4685950429613471047711),(202,8892375574859828232232),(211,139094664077367),(212,314468810091671995611888197657),(215,2064408),(235,139102583783488),(237,105565398442131),(243,117659958190103),(244,103364361756712),(245,70126183859667699789512744),(251,12282134568),(260,572019281592836121),(263,463901000940683289),(265,1417381),(266,1351813),(276,14295474325),(277,1139543212849684692),(278,132506990444584),(284,1260136394408004150872738847694590462386028548),(286,139103322218702),(289,5132043912882339280558122113220765),(291,2292174755704676234238833057022001),(297,12617965608),(302,12617998500),(306,1044931881580167208),(308,1044951674400309397),(311,5132068633899507071161611114061856),(315,17614198003342906389431285462293594116),(325,824242854582845526),(335,1351720),(354,571992889958408224),(365,16980123837),(386,1499315),(399,103366039732372),(400,12617810068),(405,11007107219),(418,117110941868189),(431,16980091067),(441,16980091037),(517,139104396042404),(536,68010194893611054184792209),(567,12752183446),(568,4685981960860659482665),(610,140204712886465),(621,140204713058492),(625,16980287645),(635,69826370871355),(649,140754468348077),(667,12282355862),(671,15235252388),(675,15235055764),(696,572010484829003831),(707,139101174423700),(709,139101174423716),(717,21442624430087),(756,139104395993245),(761,12282175621),(762,10773366935950163247108),(773,1008912429335969846),(779,26391030824985),(806,139099228053657),(810,71334962280997066280157348),(828,12953469101),(829,292768063391260689),(842,97927087034400315384332292),(877,1842008532686258180),(880,572010485097168925),(885,1153060608666992819),(894,3350821),(1000,508967238012510256),(1169,1130524467246309524),(1189,508967237945262128),(1215,10537345173),(1231,1148557008301629628),(1234,571992890763640861),(1240,69823350890534),(1266,62128917299232),(1267,62128917282848),(1270,436896995362463769),(1277,8892402629997260054577),(1282,508960088904769561),(1301,247720521641435143),(1309,22542136057878),(1331,69824827367455),(1339,69826572509278),(1355,468418346275381273),(1370,1153060609606951100),(1372,1080990368634232943),(1436,508963939007627272),(1443,1130522268155822230),(1446,508942496047636512),(1449,212945636025492529259076435972),(1497,1157564208629153856),(1503,69825498570814),(1522,1139540462862303419),(1526,508942496182009897),(1528,119861063303365),(1530,1153060609002537147),(1571,292758717542432797),(1602,132506990731428),(1651,69822679605273),(1652,572019281995767863),(1656,436884901674221599),(1658,1139543212446990500),(1664,572013781887410217),(1689,69826370871351),(1701,140204713058524),(1713,548905),(1751,139652338819167),(1812,1153061709319626942),(1821,436884902143983641),(1910,1139540462795194525),(1916,131948576514089),(1949,22542136057876),(1957,887271255979073544),(1960,139103322218524),(1992,53331481591837)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2611933 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0xd140808f4b10e9 0x1edc05680888077 0x21d41048b528083 0x2ec2fa85870b36) (w 0x3cec51d86fb01aa 0x1040e2806d01e2 0xac01982db0076 0x358c03c80010052)) (q (w 0x9da014c5df0156 0x27944f3804908ca 0x1b47c88f3b1476 0xf7c0808127038a) (w 0xa40868a051672 0x1c00080090156 0x177c00f8d6300f2 0x138c3e140098032))) (q (q (w 0x1952014cd630152 0x2ad437586910cbe 0xa44418bb305b6 0xae2fe820f03fe) (w 0x168454b89fb0c2d 0xf7c5f8862d03fe 0x4047768055063e 0x17f42ef853d06e6)) (q (w 0x26940664033826a 0xcc3e1806d188e 0x3cec0a480d50176 0x23746b18079001a) (w 0x5c07288d3002a 0x19c1e34033860a 0x2ecc01dc06f05b6 0xac43680331106)))) (q (q (q (w 0x39446e88d30242 0x7c00480bf002e 0x1c00080150032 0x2fc0648028802f) (w 0x1f6a014c001002a 0x138c03c87b9007e 0x1f0c01f87e48057 0xa4271802b01f2)) (q (w 0x6400f8079000e 0x34401740298012 0xd445a6402b8096 0x234c46c80bb019a) (w 0x3cec0a482c500da 0x34623800501a2 0x177c6b18079006e 0x218c0688882805f))) (q (q (w 0xae00a802b005e 0x8643680210c15 0xac01080b70025 0x2405f800b0052) (w 0x5400c85df003e 0x4e00b80070002 0x2400980c90141 0x640038001003e)) (q (w 0x6a427187c08013 0x4e00088950f3a 0x35429e892301e5 0x7440168f3b0f82) (w 0x1af401d40158002 0x4c046801503ae 0x464000879d0032 0x2427c80070bfa))))) (q (q (q (q (w 0x79a009c5770016 0x7440128a3b00c6 0x23440698d4b09b6 0x1e7400c863d0026) (w 0x2c00380010012 0x2d46d78a768027 0x2400988cd000a 0x5634980070002)) (q (w 0x1f0429e82290999 0x1e459c81a907be 0x46400a808d09f2 0x23342ed8577112a) (w 0x243ce80190026 0x5600580070002 0xd4c1c1806d0471 0x28ac71d87c1067a))) (q (q (w 0x74416984e3169a 0x43ce889503ae 0x17c7148024802f 0x46400b86b3098a) (w 0x2c00c8013119a 0x1c000801511a2 0xb4c13740178012 0x234433685db03a2)) (q (w 0x1acc094401f8002 0xc1400f81d700ce 0x234400b808d000a 0x6400988cd002a) (w 0x2c00380010f3a 0x46405440138012 0x16427187c1112a 0x4004879d0026)))) (q (q (q (w 0x267a00ac00b000e 0x70c00a88d1014a 0x2c3ce84e30f82 0x4c462815500b2) (w 0x6400480070002 0xc7c0ff8616802b 0x9a00bc22906e6 0x225479d80d700d2)) (q (w 0x2d400b87c105a6 0x2340028305001a 0x1640aa82d3002a 0x1e7408c8013118a) (w 0x400580190012 0x48c0404001800e 0x2fd2003c29f0d76 0x1dc3ce400986be))) (q (q (w 0x7406f879a8017 0xd7c01c815300a2 0x8b429f8547009a 0xa7c00085fd19ea) (w 0x2140f540138246 0x4c0d74015803a 0x13412e80348027 0x99402e851302ca)) (q (w 0x5a4026401780fe 0x5404281e900ba 0x5e1958017003a 0x152428c8351048d) (w 0x53c2c087d1076a 0x12441c381cb0d3a 0x22fc43487bf1572 0x230c000809b1176)))))) (q (q (q (q (q (w 0x5c2e581250002 0x1b1c14f81af0c9a 0x6c2bb83ad0026 0x1e6c00580130002) (w 0x4460400b8002 0x230c68088b88027 0x6e5f280348033 0x3e4437082c500e1)) (q (w 0x6200fc1cb01fa 0x400185fd190a 0x6600180188043 0x8ac313804d0035) (w 0x8410980190162 0x21a400080130bfa 0x8a00cc00b0002 0x165c3df83b70486))) (q (q (w 0x7c1698bed0922 0x22fc10c86111572 0x3be44d88699177e 0x26c1c380010bbe) (w 0x42bb80030d8e 0x2c1d680190026 0xb4c67880ea8037 0x4001801b11ee)) (q (w 0x445a800b0032 0x302005c00110d2 0x43cd80198002 0x1e6c00580188037) (w 0x654026400b8002 0x33d400a853f00fe 0xa7c19581230816 0x15c446140159182)))) (q (q (q (w 0x4001800b10d2 0x339c3f0400b8036 0x21a400080031186 0xc82001c0010016) (w 0x1e6a005c00104d2 0x4ac6808001002a 0x43cd803d10fe 0xd4313822a802b)) (q (w 0x40d786bb0012 0x22dc00a88b90306 0x560018001117e 0x49400b86830015) (w 0x31a005c29f0062 0x13c4074813f0022 0x22da008c43112fe 0x21a00bc0030002))) (q (q (w 0x1c077823d0932 0x4c091829f0d76 0x39445c4007802e 0x4e68080011182) (w 0x4c00cc0010255 0x1f6a003c015000e 0x30a009c7ef01f2 0x7e00180158002)) (q (w 0x1e00088bf000e 0x1bf436d82230be9 0x8e00088688043 0x33a445c4007800e) (w 0x43c0058001000e 0x6bc00b80010f36 0x7c67480068017 0x26c200fc0011172))))) (q (q (q (q (w 0x34cc30885c30432 0x5c0058ce70026 0x2e00f8597024a 0x1ddc3df8f510021) (w 0x6ac0d8879b09e2 0x2fb41db867b069e 0xe1c00b863d0002 0x6bc005800705a6)) (q (w 0x43f04011803e 0x28c3f040118022 0x2c00880070002 0x445a8003002a) (w 0x1c0d388c0800f 0x8c00c80030002 0xcc407b80908007 0xc14000815d0a6e))) (q (q (w 0xc0fb8253053e 0x1c02688c0800f 0x1e00182530002 0x42445b81910fc1) (w 0x230c4488323099e 0x2e0018001001e 0x29c0398b4700a5 0x17cc14581db09e2)) (q (w 0x2400184cf060a 0x1a5427b40098d76 0x7fc0668727049e 0xc7c1628c470042) (w 0x3cec06a80d901ae 0x424006830500f2 0x230c4488323099e 0x22e400385d5001e)))) (q (q (q (w 0x17a43df8003000a 0xeb400580090f36 0xe343f040098002 0x34004834f076a) (w 0x22fc00788c30006 0x55a004c0011182 0x13dc4a58471013e 0xb4c0068b4d058a)) (q (w 0x184c00380030ba2 0x445c80090256 0x22d2002c003000a 0x4ac000800514ce) (w 0x1600087e10002 0x162c46040098036 0x11bc098801d042a 0x22d4033867901fe))) (q (w 0xc182800110fe 0x27b445b4003800a 0x2400380010fc2 0x1408740038006) (w 0x30002 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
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
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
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
  intro h28 h36 h44 h58 h59 h60 h64 h79 h92 h100 h114 h123 h124 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u62 := (R u60 (R u58 (R u57 Z2947 57) 58) 60)
  have u42 := (R u60 (R u58 (R u57 Z2949 57) 58) 60)
  have u26 := (R u60 (R u58 (R u57 Z2950 57) 58) 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2611933 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3988,(R u1 Z3 1),(R u1 Z3 1)⟩,Z895,Z1809,(R u114 Z2792 114)⟩,⟨⟨Z178,Z4069,Z178,Z178⟩,(R u21 Z1077 21),Z2009,Z3198⟩,⟨Z510,Z1231,(R (R (R Z2299 u41 41) u61 61) u173 173),Z3500⟩,⟨Z688,Z1557,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3914⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4009,(R u1 Z36 1),(R u1 Z36 1)⟩,Z945,(R u37 Z1875 37),Z2832⟩,⟨⟨Z336,Z4091,Z336,Z336⟩,(R u21 Z1130 21),Z2052,Z3252⟩,⟨Z533,(R (R Z1340 u92 92) u122 122),Z2356,Z3633⟩,⟨Z734,Z1586,(R u114 Z2583 114),Z3933⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4029,(R u1 Z90 1),(R u1 Z90 1)⟩,Z982,(R u37 Z1906 37),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨(R u65 Z434 65),(R (R Z4122 u42 42) u62 62),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1171 85),Z2156,Z3310⟩,⟨Z576,(R u85 Z1475 85),Z2377,Z3746⟩,⟨Z788,Z1646,(R Z2641 u123 123),Z3951⟩⟩,⟨⟨⟨Z139,(R Z4049 u26 26),Z139,Z139⟩,(R Z1039 u92 92),(R u37 Z1960 37),(R u121 Z2940 121)⟩,⟨⟨Z489,Z4149,Z489,Z489⟩,Z1215,Z2209,Z3417⟩,⟨(R Z616 u92 92),Z1536,Z2408,Z3895⟩,⟨Z818,(R (R Z1737 u42 42) u50 50),(R u114 Z2674 114),(R (R Z3970 u42 42) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3992,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u114 Z922 114),(R Z1814 u100 100),(R u114 Z2797 114)⟩,⟨⟨(R Z190 u100 100),Z4074,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u21 Z1083 21),Z2019,(R Z3205 u122 122)⟩,⟨Z516,(R u121 Z1271 121),(R u101 Z2313 101),Z3517⟩,⟨(R Z696 u142 142),Z1561,Z2478,(R Z3919 u79 79)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4015,(R u1 Z44 1),(R u1 Z44 1)⟩,Z957,(R u37 (R Z1888 u5 5) 37),Z2840⟩,⟨⟨Z363,Z4095,Z363,Z363⟩,(R u21 Z1140 21),(R Z2060 u100 100),(R Z3260 u123 123)⟩,⟨Z546,(R (R (R (R Z1364 u25 25) u28 28) u59 59) u155 155),Z2362,Z3645⟩,⟨(R Z748 u143 143),(R Z1600 u79 79),(R (R u114 Z2591 114) u122 122),(R Z3938 u62 62)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4034 u26 26),(R u1 Z103 1),(R u1 Z103 1)⟩,Z988,(R u37 Z1913 37),Z2886⟩,⟨⟨(R u65 Z443 65),Z4127,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1191,(R Z2167 u122 122),(R Z3316 u124 124)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u85 Z1490 85),Z2385,Z3811⟩,⟨Z792,(R Z1655 u92 92),(R Z2646 u123 123),Z3956⟩⟩,⟨⟨⟨(R u36 Z151 36),(R Z4054 u42 42),(R u36 Z151 36),(R u36 Z151 36)⟩,(R u21 Z1046 21),(R u37 Z1971 37),(R u121 Z2944 121)⟩,⟨⟨Z496,Z4154,Z496,Z496⟩,Z1219,(R Z2221 u123 123),Z3427⟩,⟨Z651,Z1540,Z2414,Z3899⟩,⟨Z822,(R u114 Z1758 114),(R (R Z2698 u100 100) u124 124),(R Z3975 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3998,(R u65 Z23 65),(R u65 Z23 65)⟩,Z926,(R u36 Z1825 36),Z2806⟩,⟨⟨Z288,(R Z4081 u42 42),Z288,Z288⟩,(R u85 Z1104 85),(R u36 Z2028 36),(R Z3210 u122 122)⟩,⟨Z520,Z1282,(R u101 Z2322 101),Z3524⟩,⟨Z703,Z1569,Z2485,(R Z3923 u26 26)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4019,(R u65 Z64 65),(R u65 Z64 65)⟩,Z968,(R u101 Z1892 101),Z2850⟩,⟨⟨Z402,Z4101,Z402,Z402⟩,(R u85 Z1157 85),(R u121 Z2096 121),Z3293⟩,⟨Z558,(R (R Z1389 u92 92) u123 123),Z2368,Z3663⟩,⟨Z780,Z1620,Z2613,Z3942⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4039 u26 26) u42 42),(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1014 u28 28) u148 148),(R u101 Z1935 101),Z2903⟩,⟨⟨(R u65 Z450 65),Z4132,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1199,Z2188,Z3321⟩,⟨Z596,Z1503,Z2389,Z3820⟩,⟨Z796,Z1659,Z2654,(R Z3961 u79 79)⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4059,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u85 Z1064 85),(R u101 Z1986 101),(R u121 Z3138 121)⟩,⟨⟨Z500,Z4160,Z500,Z500⟩,Z1223,Z2256,Z3449⟩,⟨(R (R Z666 u69 69) u79 79),Z1544,(R Z2430 u79 79),Z3903⟩,⟨Z830,(R u36 Z1771 36),(R u101 (R u85 Z2736 85) 101),(R Z3980 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4004,(R u65 Z31 65),(R u65 Z31 65)⟩,Z936,(R (R (R u36 Z1843 36) u44 44) u164 164),Z2815⟩,⟨⟨Z300,Z4085,Z300,Z300⟩,(R u85 Z1109 85),Z2045,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z528,(R (R Z1336 u92 92) u122 122),Z2344,Z3610⟩,⟨Z720,Z1579,(R u114 Z2573 114),Z3927⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4024,(R u65 Z70 65),(R u65 Z70 65)⟩,Z972,(R u101 Z1898 101),Z2856⟩,⟨⟨Z406,(R Z4117 u42 42),Z406,Z406⟩,(R u85 Z1167 85),(R u121 Z2109 121),Z3300⟩,⟨Z565,(R Z1393 u123 123),Z2372,Z3670⟩,⟨Z784,(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R Z2619 u59 59) u179 179),Z3946⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4044 u26 26),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1034,(R u101 Z1939 101),Z2909⟩,⟨⟨Z470,Z4137,Z470,Z470⟩,Z1203,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3326⟩,⟨(R Z612 u92 92),Z1529,Z2394,Z3825⟩,⟨Z814,(R u101 (R u65 Z1698 65) 101),(R u60 (R u36 Z2664 36) 60),(R Z3965 u79 79)⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4064,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u85 Z1069 85),(R u101 Z1997 101),Z3155⟩,⟨⟨Z504,(R Z4167 u62 62),Z504,Z504⟩,Z1227,(R (R Z2274 u100 100) u124 124),Z3488⟩,⟨Z671,Z1550,Z2444,Z3908⟩,⟨(R u85 (R u65 Z868 65) 85),Z1782,Z2753,(R Z3984 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3989,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z906 u50 50),Z1810,Z2793⟩,⟨⟨Z179,Z4070,Z179,Z179⟩,(R u21 Z1078 21),Z2011,Z3199⟩,⟨Z512,Z1232,(R u101 Z2304 101),Z3501⟩,⟨Z690,Z1558,Z2467,(R Z3916 u62 62)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4010,(R u1 Z37 1),(R u1 Z37 1)⟩,Z946,(R u37 Z1878 37),Z2837⟩,⟨⟨(R (R Z350 u69 69) u79 79),Z4092,(R (R Z350 u69 69) u79 79),(R (R Z350 u69 69) u79 79)⟩,(R u21 Z1131 21),Z2053,Z3257⟩,⟨Z538,Z1341,Z2358,Z3635⟩,⟨Z743,Z1588,(R u114 Z2586 114),Z3934⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4030,(R u1 Z91 1),(R u1 Z91 1)⟩,Z983,(R u37 Z1907 37),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R u65 Z437 65),(R Z4123 u42 42),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1182,Z2161,(R Z3311 u124 124)⟩,⟨(R (R Z586 u28 28) u140 140),(R u85 Z1481 85),Z2379,Z3752⟩,⟨Z789,Z1647,(R Z2642 u123 123),Z3952⟩⟩,⟨⟨⟨Z141,Z4050,Z141,Z141⟩,(R Z1040 u92 92),(R u37 Z1961 37),(R u121 Z2941 121)⟩,⟨⟨Z491,Z4150,Z491,Z491⟩,Z1216,(R Z2217 u123 123),Z3420⟩,⟨(R Z617 u92 92),Z1537,Z2409,Z3896⟩,⟨Z819,(R u114 Z1755 114),(R u114 Z2677 114),(R Z3971 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3995 u42 42),(R u65 Z19 65),(R u65 Z19 65)⟩,Z923,(R Z1815 u100 100),(R u114 Z2798 114)⟩,⟨⟨(R Z191 u100 100),Z4075,(R Z191 u100 100),(R Z191 u100 100)⟩,(R u21 Z1085 21),(R u36 Z2022 36),(R Z3206 u122 122)⟩,⟨Z517,(R u121 Z1274 121),(R u101 Z2316 101),Z3519⟩,⟨Z698,Z1562,Z2482,Z3920⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4016,(R u1 Z45 1),(R u1 Z45 1)⟩,Z959,(R u101 Z1889 101),Z2841⟩,⟨⟨(R Z379 u136 136),Z4096,(R Z379 u136 136),(R Z379 u136 136)⟩,(R u21 Z1142 21),(R Z2062 u100 100),(R Z3262 u123 123)⟩,⟨Z547,(R (R (R (R Z1365 u25 25) u28 28) u59 59) u155 155),Z2365,Z3649⟩,⟨Z777,(R Z1603 u79 79),(R (R u114 Z2592 114) u122 122),Z3939⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4035 u26 26),(R u1 Z104 1),(R u1 Z104 1)⟩,Z989,(R u101 Z1932 101),Z2887⟩,⟨⟨(R u65 Z446 65),Z4128,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1193,(R Z2168 u122 122),Z3317⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u85 Z1493 85),Z2386,Z3816⟩,⟨Z793,Z1656,Z2647,Z3957⟩⟩,⟨⟨⟨Z152,Z4055,Z152,Z152⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1972 37),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z497,Z4155,Z497,Z497⟩,Z1220,(R Z2222 u123 123),Z3428⟩,⟨Z654,Z1541,Z2416,Z3900⟩,⟨Z823,(R Z1760 u100 100),Z2700,(R Z3976 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3999,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u114 Z927 114),(R u36 Z1837 36),Z2811⟩,⟨⟨Z291,(R Z4082 u42 42),Z291,Z291⟩,(R u85 Z1106 85),(R u36 Z2029 36),Z3211⟩,⟨Z521,Z1319,Z2325,Z3525⟩,⟨Z713,Z1571,Z2486,Z3924⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4020,(R u65 Z65 65),(R u65 Z65 65)⟩,Z969,(R u101 Z1894 101),Z2851⟩,⟨⟨Z403,Z4102,Z403,Z403⟩,(R u85 Z1158 85),(R u121 Z2100 121),Z3294⟩,⟨(R Z559 u79 79),(R (R Z1390 u92 92) u123 123),Z2369,Z3665⟩,⟨Z781,(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R (R Z2615 u49 49) u59 59) u179 179),Z3943⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4040 u26 26),(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1015 u28 28) u148 148),(R u101 Z1936 101),Z2906⟩,⟨⟨Z455,Z4134,Z455,Z455⟩,Z1200,(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),Z3322⟩,⟨Z600,Z1514,Z2390,Z3821⟩,⟨Z797,(R u37 (R u1 Z1666 1) 37),(R u60 (R u36 Z2655 36) 60),(R Z3962 u79 79)⟩⟩,⟨⟨⟨Z158,Z4060,Z158,Z158⟩,(R u85 Z1065 85),(R u101 Z1987 101),(R u121 Z3143 121)⟩,⟨⟨Z501,Z4161,Z501,Z501⟩,Z1224,Z2262,Z3469⟩,⟨(R (R Z668 u69 69) u79 79),Z1545,(R Z2432 u79 79),Z3904⟩,⟨(R u21 (R u1 Z836 1) 21),(R u36 Z1773 36),(R u101 (R u85 Z2742 85) 101),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4006,(R u65 Z32 65),(R u65 Z32 65)⟩,Z941,(R (R (R u36 Z1844 36) u44 44) u164 164),Z2824⟩,⟨⟨(R Z323 u5 5),Z4086,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1111 85),Z2046,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z530,(R (R Z1337 u92 92) u122 122),(R (R Z2350 u42 42) u62 62),Z3612⟩,⟨Z721,Z1580,(R u114 Z2577 114),(R Z3929 u42 42)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4025,(R u65 Z71 65),(R u65 Z71 65)⟩,Z979,(R u101 Z1901 101),Z2858⟩,⟨⟨(R u1 Z408 1),(R Z4118 u42 42),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1168 85),Z2112,Z3304⟩,⟨Z566,Z1447,Z2373,Z3742⟩,⟨Z785,Z1634,Z2627,Z3947⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4045 u26 26),(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1036 u92 92),(R u101 Z1941 101),Z2910⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R Z4139 u62 62),(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,Z1205,Z2201,Z3327⟩,⟨Z613,Z1530,Z2395,Z3854⟩,⟨Z815,(R u101 (R u65 Z1703 65) 101),(R u60 Z2665 60),(R Z3966 u79 79)⟩⟩,⟨⟨⟨Z172,Z4065,Z172,Z172⟩,(R u85 Z1073 85),(R u101 Z1998 101),Z3188⟩,⟨Z505,Z1228,(R (R Z2275 u100 100) u124 124),Z3495⟩,⟨Z674,Z1553,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3909⟩,⟨(R u85 (R u65 Z873 65) 85),Z1785,(R (R Z2778 u50 50) u62 62),Z3985⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3990,(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R Z908 u26 26) u50 50),Z1811,Z2794⟩,⟨⟨Z181,Z4072,Z181,Z181⟩,(R u21 Z1080 21),(R u36 Z2016 36),Z3200⟩,⟨Z513,(R u121 Z1265 121),(R u101 Z2310 101),Z3505⟩,⟨(R Z692 u142 142),Z1559,Z2473,Z3917⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4013 u62 62),(R u1 Z39 1),(R u1 Z39 1)⟩,Z954,(R u37 Z1879 37),Z2838⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4093,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u21 Z1132 21),Z2057,(R Z3258 u123 123)⟩,⟨Z541,Z1358,Z2359,Z3639⟩,⟨(R Z746 u143 143),Z1592,(R (R u114 Z2588 114) u122 122),Z3935⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4032 u62 62),(R u1 Z92 1),(R u1 Z92 1)⟩,Z984,(R u37 Z1908 37),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R u65 Z440 65),Z4124,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1187,(R Z2164 u122 122),(R Z3313 u124 124)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u85 Z1482 85),Z2382,Z3753⟩,⟨Z790,(R Z1653 u92 92),(R Z2644 u123 123),Z3954⟩⟩,⟨⟨⟨Z149,Z4051,Z149,Z149⟩,(R Z1041 u92 92),(R u37 Z1969 37),(R u121 Z2942 121)⟩,⟨⟨Z492,(R Z4152 u62 62),Z492,Z492⟩,Z1217,(R Z2219 u123 123),Z3422⟩,⟨Z618,Z1538,Z2411,(R Z3897 u79 79)⟩,⟨Z820,Z1756,Z2680,(R Z3972 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3996 u42 42),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u114 Z924 114),(R u36 Z1819 36),Z2799⟩,⟨⟨Z284,(R Z4077 u62 62),Z284,Z284⟩,(R u21 Z1086 21),(R u36 Z2023 36),(R Z3207 u122 122)⟩,⟨Z518,(R u121 Z1277 121),(R u101 Z2317 101),Z3521⟩,⟨Z699,Z1563,Z2483,Z3921⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4017 u26 26),(R u65 Z62 65),(R u65 Z62 65)⟩,Z962,(R u101 Z1890 101),Z2842⟩,⟨⟨Z400,(R Z4099 u62 62),Z400,Z400⟩,(R u21 Z1144 21),(R Z2063 u100 100),(R Z3263 u123 123)⟩,⟨Z548,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2366,Z3651⟩,⟨Z778,Z1606,(R (R u114 Z2593 114) u122 122),(R Z3940 u79 79)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4036 u26 26),(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R Z1011 u28 28) u148 148),(R u101 Z1933 101),Z2889⟩,⟨⟨(R u65 Z447 65),Z4129,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1195,(R Z2169 u122 122),Z3318⟩,⟨Z592,Z1496,Z2387,Z3817⟩,⟨Z794,(R Z1657 u92 92),(R u60 Z2652 60),(R Z3959 u62 62)⟩⟩,⟨⟨⟨Z155,Z4056,Z155,Z155⟩,(R u85 Z1060 85),(R Z1983 u167 167),(R u121 Z3132 121)⟩,⟨⟨Z498,(R Z4158 u62 62),Z498,Z498⟩,Z1221,Z2250,Z3430⟩,⟨Z663,Z1542,Z2420,(R Z3901 u26 26)⟩,⟨(R Z825 u79 79),Z1765,(R u37 (R u21 Z2710 21) 37),(R Z3977 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4000,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u114 Z929 114),(R (R (R u36 Z1839 36) u44 44) u164 164),Z2812⟩,⟨⟨(R Z296 u69 69),Z4083,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1107 85),(R u36 Z2030 36),Z3231⟩,⟨Z522,Z1320,Z2329,Z3545⟩,⟨Z718,Z1572,Z2487,Z3925⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4021,(R u65 Z68 65),(R u65 Z68 65)⟩,Z970,(R u101 Z1895 101),Z2852⟩,⟨⟨Z404,(R Z4114 u42 42),Z404,Z404⟩,(R u85 Z1159 85),(R u121 Z2102 121),Z3298⟩,⟨(R Z560 u79 79),(R (R Z1391 u92 92) u123 123),Z2370,Z3666⟩,⟨Z782,(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R (R Z2616 u49 49) u59 59) u179 179),(R Z3944 u26 26)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4041 u26 26),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1016,(R u101 Z1937 101),Z2907⟩,⟨⟨Z459,Z4135,Z459,Z459⟩,Z1201,(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),Z3323⟩,⟨Z604,(R (R Z1525 u26 26) u62 62),Z2391,Z3823⟩,⟨Z798,(R u37 (R u1 Z1672 1) 37),(R u60 Z2656 60),(R Z3963 u79 79)⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4061,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u85 Z1066 85),(R u101 Z1995 101),(R u121 Z3144 121)⟩,⟨⟨Z502,(R Z4163 u62 62),Z502,Z502⟩,Z1225,(R (R Z2270 u100 100) u124 124),Z3470⟩,⟨(R Z669 u69 69),Z1546,(R Z2434 u79 79),Z3905⟩,⟨(R u21 (R u1 Z842 1) 21),(R u36 Z1774 36),(R u101 (R u85 Z2745 85) 101),Z3982⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4007,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z943,(R u37 Z1873 37),Z2829⟩,⟨⟨Z332,Z4089,Z332,Z332⟩,(R u85 Z1112 85),Z2047,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z531,(R (R Z1338 u92 92) u122 122),(R Z2351 u42 42),Z3613⟩,⟨Z723,Z1583,(R u114 Z2579 114),Z3930⟩⟩,⟨⟨⟨Z87,Z4027,Z87,Z87⟩,Z980,(R u101 (R Z1904 u69 69) 101),Z2859⟩,⟨⟨(R u1 Z411 1),(R Z4119 u42 42),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u85 Z1169 85),Z2152,Z3305⟩,⟨Z567,(R u21 Z1449 21),Z2374,Z3743⟩,⟨Z786,Z1641,Z2630,Z3948⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4046 u26 26),(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1037 u92 92),Z1958,Z2911⟩,⟨⟨Z486,Z4140,Z486,Z486⟩,Z1213,Z2203,Z3328⟩,⟨(R Z614 u92 92),Z1532,Z2399,Z3866⟩,⟨Z816,(R u101 (R u65 Z1704 65) 101),(R u36 Z2666 36),(R Z3967 u79 79)⟩⟩,⟨⟨⟨Z173,Z4066,Z173,Z173⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1999 101),Z3192⟩,⟨Z506,Z1229,Z2276,Z3496⟩,⟨Z684,Z1554,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3911⟩,⟨(R u85 (R u65 Z875 65) 85),Z1791,(R u114 Z2790 114),Z3986⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3991,(R u1 Z11 1),(R u1 Z11 1)⟩,Z920,(R Z1813 u100 100),(R u114 Z2796 114)⟩,⟨⟨Z184,Z4073,Z184,Z184⟩,(R u21 Z1081 21),(R u36 Z2017 36),Z3204⟩,⟨Z515,(R u121 Z1268 121),(R u101 Z2311 101),Z3506⟩,⟨(R Z694 u142 142),Z1560,Z2477,Z3918⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4014 u62 62),(R u1 Z43 1),(R u1 Z43 1)⟩,Z956,(R u37 Z1882 37),Z2839⟩,⟨⟨Z353,Z4094,Z353,Z353⟩,(R u21 Z1133 21),(R Z2058 u100 100),(R Z3259 u123 123)⟩,⟨Z542,(R (R (R (R Z1363 u25 25) u28 28) u59 59) u155 155),Z2361,Z3641⟩,⟨(R Z747 u143 143),Z1597,(R (R u114 Z2589 114) u122 122),Z3936⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4033,(R u1 Z102 1),(R u1 Z102 1)⟩,Z985,(R u37 Z1910 37),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R u65 Z441 65),Z4126,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1189,(R Z2166 u122 122),(R Z3315 u124 124)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u85 Z1488 85),Z2383,Z3756⟩,⟨Z791,(R Z1654 u92 92),(R Z2645 u123 123),Z3955⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4052,(R u36 Z150 36),(R u36 Z150 36)⟩,(R u21 Z1044 21),(R u37 Z1970 37),(R u121 Z2943 121)⟩,⟨⟨Z495,Z4153,Z495,Z495⟩,Z1218,(R Z2220 u123 123),Z3424⟩,⟨(R Z644 u5 5),Z1539,Z2413,Z3898⟩,⟨Z821,(R u114 Z1757 114),(R u114 Z2686 114),(R Z3974 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3997,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u114 Z925 114),(R u36 Z1822 36),Z2803⟩,⟨⟨Z287,Z4078,Z287,Z287⟩,(R u85 Z1103 85),Z2025,(R Z3209 u122 122)⟩,⟨Z519,(R u121 Z1280 121),(R u101 Z2320 101),Z3522⟩,⟨Z700,Z1566,Z2484,Z3922⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4018,(R u65 Z63 65),(R u65 Z63 65)⟩,Z967,(R u101 Z1891 101),Z2849⟩,⟨⟨Z401,(R Z4100 u62 62),Z401,Z401⟩,(R u85 Z1156 85),(R u121 Z2093 121),Z3292⟩,⟨Z554,Z1384,Z2367,Z3661⟩,⟨Z779,Z1614,Z2594,Z3941⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4037 u26 26),(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R Z1013 u28 28) u148 148),(R u101 Z1934 101),Z2896⟩,⟨⟨(R u65 Z449 65),(R Z4131 u62 62),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1197,Z2170,Z3319⟩,⟨Z593,Z1500,Z2388,Z3818⟩,⟨Z795,(R Z1658 u92 92),(R u36 Z2653 36),Z3960⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4058,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u85 Z1062 85),(R u101 Z1985 101),(R u121 Z3137 121)⟩,⟨⟨Z499,(R Z4159 u62 62),Z499,Z499⟩,Z1222,Z2253,Z3447⟩,⟨(R (R Z665 u69 69) u79 79),Z1543,Z2425,Z3902⟩,⟨(R Z827 u79 79),(R u36 Z1770 36),(R u37 (R u21 Z2716 21) 37),(R (R Z3979 u62 62) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4003,(R u65 Z27 65),(R u65 Z27 65)⟩,Z930,(R (R (R u36 Z1842 36) u44 44) u164 164),Z2814⟩,⟨⟨(R Z298 u69 69),Z4084,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1108 85),Z2031,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z525,Z1331,Z2333,Z3602⟩,⟨Z719,Z1573,(R u121 (R u114 Z2516 114) 121),Z3926⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4023 u42 42),(R u65 Z69 65),(R u65 Z69 65)⟩,Z971,(R u101 Z1896 101),Z2855⟩,⟨⟨Z405,(R Z4115 u42 42),Z405,Z405⟩,(R u85 Z1166 85),(R u121 Z2106 121),Z3299⟩,⟨(R Z564 u79 79),(R (R Z1392 u92 92) u123 123),Z2371,Z3668⟩,⟨Z783,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z2618 u49 49) u59 59) u179 179),Z3945⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4043 u26 26),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1022,(R u101 Z1938 101),Z2908⟩,⟨⟨Z460,Z4136,Z460,Z460⟩,Z1202,(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),Z3325⟩,⟨Z609,Z1527,Z2392,Z3824⟩,⟨Z799,(R u101 (R u65 Z1692 65) 101),(R u36 Z2657 36),(R (R Z3964 u26 26) u79 79)⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4063 u62 62),(R u36 Z160 36),(R u36 Z160 36)⟩,(R u85 Z1068 85),(R u101 Z1996 101),(R u121 Z3150 121)⟩,⟨⟨Z503,Z4164,Z503,Z503⟩,Z1226,(R (R Z2273 u100 100) u124 124),Z3475⟩,⟨(R (R Z670 u69 69) u79 79),Z1547,Z2435,(R Z3907 u42 42)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u36 Z1775 36),(R u101 (R u85 Z2746 85) 101),(R Z3983 u26 26)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4008,Z35,Z35⟩,Z944,(R u37 Z1874 37),Z2830⟩,⟨⟨Z333,Z4090,Z333,Z333⟩,Z1129,Z2051,Z3251⟩,⟨Z532,(R Z1339 u122 122),(R (R Z2354 u42 42) u62 62),Z3632⟩,⟨Z730,Z1584,(R u114 Z2580 114),Z3931⟩⟩,⟨⟨⟨Z88,Z4028,Z88,Z88⟩,Z981,Z1905,Z2875⟩,⟨⟨(R u1 Z417 1),(R Z4120 u42 42),(R u1 Z417 1),(R u1 Z417 1)⟩,(R u85 Z1170 85),Z2154,Z3306⟩,⟨Z570,(R u21 Z1461 21),Z2375,Z3745⟩,⟨Z787,Z1642,Z2639,(R Z3950 u42 42)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4048 u26 26) u62 62),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1038,(R u37 Z1959 37),(R u121 Z2939 121)⟩,⟨⟨Z488,Z4148,Z488,Z488⟩,Z1214,Z2205,Z3384⟩,⟨(R Z615 u92 92),Z1533,Z2401,Z3868⟩,⟨Z817,Z1712,(R u60 (R u36 Z2667 36) 60),(R Z3968 u79 79)⟩⟩,⟨⟨⟨Z175,(R Z4068 u42 42),Z175,Z175⟩,Z1076,(R u101 Z2000 101),Z3193⟩,⟨Z507,Z1230,(R u37 Z2278 37),Z3498⟩,⟨Z687,Z1556,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3913⟩,⟨Z883,Z1808,(R u114 Z2791 114),Z3987⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
