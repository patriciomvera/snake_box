import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s1562894 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 86871887822876) (lf 57349) (lf 57349)) (lf 125906229436549) (lf 14027399367) (lf 13651140118577370775602)) (node (node (lf 92919001325703) (lf 138549740404776) (lf 92919001325703) (lf 92919001325703)) (lf 11611185293) (lf 6107603027) (lf 3350935)) (node (lf 99516071190675) (lf 103916265447589) (lf 8389304349) (lf 3506487)) (node (lf 103914654638235) (lf 1564735) (lf 1941739) (lf 3539301))) (node (node (node (lf 4630585349) (lf 10940039198) (lf 4630585349) (lf 4630585349)) (lf 22542605918217) (lf 630853) (lf 16980599003)) (node (node (lf 9961593105863934074886) (lf 14362894422) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 11879702671) (lf 14295802005) (lf 3227925)) (node (lf 1677910035) (lf 1396180759831953430) (lf 15101321375) (lf 3293511)) (node (lf 122608365592731) (lf 581699) (lf 132507057823917) (lf 3391859))) (node (node (node (lf 4764803079) (lf 12080930868) (lf 4764803079) (lf 4764803079)) (lf 101716168319113) (lf 14966989007) (lf 17249034479)) (node (node (lf 1204243) (lf 13422649416) (lf 1204243) (lf 1204243)) (lf 3288670225) (lf 1843415) (lf 3178789)) (node (lf 118208171532435) (lf 16845873339) (lf 1876195) (lf 3244369)) (node (lf 123705863938201) (lf 97926681079912863791333380) (lf 16175194287) (lf 83572547584016))) (node (node (node (lf 40133315338247) (lf 1335403) (lf 40133315338247) (lf 40133315338247)) (lf 1433763) (lf 62127843385361) (lf 2105569)) (node (node (lf 46730922074131) (lf 125359358771296) (lf 46730922074131) (lf 46730922074131)) (lf 434227) (lf 14967070875) (lf 3260715)) (node (lf 1269787) (lf 8389107741) (lf 16040878247) (lf 3211615)) (node (lf 29139809902597) (lf 7896134315035445444742) (lf 132507192107185) (lf 86871619387416)))) (node (node (node (node (lf 1106053) (lf 98966515908636) (lf 1106053) (lf 1106053)) (lf 1368103) (lf 936859236700815496) (lf 1859795)) (node (node (lf 92919001325701) (lf 116560312827956) (lf 92919001325701) (lf 92919001325701)) (lf 15906218125) (lf 14430150867) (lf 3482023)) (node (lf 86321931657349) (lf 846777897163571348) (lf 1826911) (lf 3350935)) (node (lf 846764701413228684) (lf 4228341791) (lf 1941613) (lf 3244399))) (node (node (node (lf 78582687194285503361908741) (lf 13087522846) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 26940786647049) (lf 15906480325) (lf 16846119099)) (node (node (lf 96217938911367) (lf 15302418532) (lf 96217938911367) (lf 96217938911367)) (lf 16040452263) (lf 65427317907527) (lf 3408153)) (node (lf 47830836387863) (lf 12416622745) (lf 14967038111) (lf 3424585)) (node (lf 8191075032088930599054) (lf 1630403) (lf 139104127590605) (lf 3187075))) (node (node (node (lf 4765048839) (lf 1597603) (lf 4765048839) (lf 4765048839)) (lf 828759099802173576) (lf 13893165199) (lf 16846282975)) (node (node (lf 82814444134824463330082835) (lf 123159530176596) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 91882494582086001678942224) (lf 1745097) (lf 3227943)) (node (lf 1253401) (lf 12550824091) (lf 59930162274341) (lf 3473749)) (node (lf 1335331) (lf 7822338331541218279556) (lf 1958095) (lf 98965710602256))) (node (node (node (lf 40133315338245) (lf 16912449571) (lf 40133315338245) (lf 40133315338245)) (lf 1053944579064430754) (lf 132506252353743) (lf 141304224686305)) (node (node (lf 29139004497941) (lf 138553498501216) (lf 29139004497941) (lf 29139004497941)) (lf 417811) (lf 6510305365) (lf 3211569)) (node (lf 87421711769747) (lf 103916399665309) (lf 15973761190) (lf 3440993)) (node (lf 55528894275589) (lf 40136939708425) (lf 1153054011731607728) (lf 98966247473176)))) (node (node (node (node (lf 1204359) (lf 116558702215196) (lf 1204359) (lf 1204359)) (lf 10846892702916925472774) (lf 1794253) (lf 974935)) (node (node (lf 110512261243017) (lf 12080472116) (lf 110512261243017) (lf 110512261243017)) (lf 4228259887) (lf 14430134419) (lf 3178761)) (node (lf 117110136316053) (lf 4228276263) (lf 53332689936415) (lf 3473729)) (node (lf 52231030431771) (lf 4228358193) (lf 68727060930637) (lf 3375473))) (node (node (node (lf 13221601413) (lf 123155906297886) (lf 13221601413) (lf 13221601413)) (lf 10920940888539839889416) (lf 5436465223) (lf 8389500989)) (node (node (lf 10035389090457605750792) (lf 16107044931) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 3288719401) (lf 12618104422856248672278) (lf 3522841)) (node (lf 2080563219) (lf 4228358203) (lf 6510338129) (lf 3162443)) (node (lf 8191210140077751713934) (lf 46734412161093) (lf 8855504637150434525356) (lf 3375485))) (node (node (node (lf 11208351879) (lf 14228414548) (lf 11208351879) (lf 11208351879)) (lf 876589) (lf 53331750412361) (lf 140754267521214)) (node (node (lf 10403111059) (lf 131955623329876) (lf 10403111059) (lf 10403111059)) (lf 97318390276241) (lf 1646745) (lf 3408169)) (node (lf 153933305790472) (lf 4094124061) (lf 13134568224772871192612) (lf 3408215)) (node (lf 811043) (lf 47833655336967) (lf 1974385) (lf 116557896908816))) (node (node (node (lf 22541666230281) (lf 13087604776) (lf 22541666230281) (lf 22541666230281)) (lf 7315267629) (lf 123709085556881) (lf 3195139)) (node (node (lf 46732801155093) (lf 138553766936676) (lf 46732801155093) (lf 46732801155093)) (lf 837768498751226002) (lf 6510256205) (lf 3424565)) (node (lf 120409073885339) (lf 139100905971885) (lf 62129454227529) (lf 3539297)) (node (lf 99517413531813) (lf 12101532530700077023300) (lf 974931) (lf 116558433779736)))) (node (node (node (node (lf 1597587) (lf 10469859356) (lf 1597587) (lf 1597587)) (lf 11745419399) (lf 1794243) (lf 8389615707)) (node (node (lf 95118293082253) (lf 13423370312) (lf 95118293082253) (lf 95118293082253)) (lf 7449468967) (lf 5704818709) (lf 3457297)) (node (lf 117110136283269) (lf 1396149972701069334) (lf 12913148743045081579550) (lf 3178821)) (node (lf 122606352326811) (lf 21475344432) (lf 110016824881924623630434348) (lf 3482023))) (node (node (node (lf 1105927) (lf 138549069316126) (lf 1105927) (lf 1105927)) (lf 101716168335525) (lf 6375989319) (lf 1153060609606910140)) (node (node (lf 7674638247921714299016) (lf 116561655005256) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3288703017) (lf 14430134471) (lf 3359007)) (node (lf 5838725143) (lf 94905178124558541550665754) (lf 17248821409) (lf 3293515)) (node (lf 88521357598865) (lf 55530236715013) (lf 62129856700463) (lf 3473789))) (node (node (node (lf 13356032135) (lf 15033720928) (lf 13356032135) (lf 13356032135)) (lf 1433773) (lf 62127843418185) (lf 2105597)) (node (node (lf 7748434236364146507923) (lf 14362173526) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 797232803100295312) (lf 1007707) (lf 3522857)) (node (lf 12416393367) (lf 4094074909) (lf 129757741858980) (lf 3539287)) (node (lf 1859747) (lf 14430052551) (lf 13577312605488510795824) (lf 9664552976))) (node (node (node (lf 79790579942186610048679940) (lf 123156577386536) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 11879686309) (lf 8855446076609906966728) (lf 3260675)) (node (node (lf 83417800140907063963435012) (lf 16913358972) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1387141674136125476) (lf 6510190621) (lf 3359031)) (node (lf 1286173) (lf 1135011022429913260) (lf 893035) (lf 3391845)) (node (lf 125906229469349) (lf 12101532530700077023240) (lf 1007667) (lf 10201423896))))) (node (node (node (node (node (lf 155655) (lf 10469269532) (lf 155655) (lf 155655)) (lf 6641602578041397330052) (lf 13490512009) (lf 2056419)) (node (node (lf 110512261111943) (lf 12080144436) (lf 110512261111943) (lf 110512261111943)) (lf 15906218149) (lf 5704933395) (lf 3416479)) (node (lf 99516339626131) (lf 103916265447573) (lf 12839366270349736509468) (lf 3522871)) (node (lf 6936696433977169445004) (lf 516155) (lf 1958123) (lf 3178861))) (node (node (node (lf 2483200005) (lf 92369580261406) (lf 2483200005) (lf 2483200005)) (lf 26940786663433) (lf 893005) (lf 16980598971)) (node (node (lf 87420906365063) (lf 15033172035) (lf 87420906365063) (lf 87420906365063)) (lf 16040468655) (lf 117112082825364) (lf 3277077)) (node (lf 47830433718291) (lf 11437512784544167936022) (lf 14967070935) (lf 3342663)) (node (lf 122606218043535) (lf 680003) (lf 139104396091597) (lf 3506547))) (node (node (node (lf 2617368583) (lf 548899) (lf 2617368583) (lf 2617368583)) (lf 828759099802173604) (lf 16040730831) (lf 17249034431)) (node (node (lf 1543675923) (lf 131954818023496) (lf 1543675923) (lf 1543675923)) (lf 7583703081) (lf 1761481) (lf 3227941)) (node (lf 118208171532423) (lf 12819325107) (lf 1876069) (lf 3375445)) (node (lf 123705863938193) (lf 125907840344261) (lf 16175194319) (lf 9663963152))) (node (node (node (lf 22541666164743) (lf 1925283) (lf 22541666164743) (lf 22541666164743)) (lf 1532079) (lf 62128917192721) (lf 17248952545)) (node (node (lf 29139004465171) (lf 15033262176) (lf 29139004465171) (lf 29139004465171)) (lf 3959857203) (lf 14698569883) (lf 3309867)) (node (lf 10404368998033204142098) (lf 68723570810925) (lf 15235342503) (lf 3318163)) (node (lf 55528894308389) (lf 1646665) (lf 141303419347121) (lf 10200834072)))) (node (node (node (node (lf 1204357) (lf 10469531676) (lf 1204357) (lf 1204357)) (lf 3154452519) (lf 12175328519692063703106) (lf 1859763)) (node (node (lf 110512261111941) (lf 117659824472116) (lf 110512261111941) (lf 110512261111941)) (lf 8707709976289488437388) (lf 14698586323) (lf 3514795)) (node (lf 99516339658901) (lf 828761849185206420) (lf 53332690034775) (lf 3375425)) (node (lf 846763051944411276) (lf 12819325087) (lf 68727060930661) (lf 3285391))) (node (node (node (lf 11074084997) (lf 109961766567966) (lf 11074084997) (lf 11074084997)) (lf 57727649128457) (lf 13758931085) (lf 2072701)) (node (node (lf 927837190414786694) (lf 876611) (lf 927837190414786694) (lf 927837190414786694)) (lf 16040583343) (lf 52232641372183) (lf 3424537)) (node (lf 1677910023) (lf 12416524441) (lf 14966972575) (lf 3457353)) (node (lf 8191210140627843104918) (lf 1728707) (lf 139104127590573) (lf 3219847))) (node (node (node (lf 10134560903) (lf 13422362659) (lf 10134560903) (lf 10134560903)) (lf 828759099802157192) (lf 16040845519) (lf 16846282943)) (node (node (lf 10134659219) (lf 125358553464916) (lf 10134659219) (lf 10134659219)) (lf 97318524493969) (lf 1745049) (lf 3309863)) (node (lf 13745439023113) (lf 9224227824150620029082) (lf 13134568226422340206660) (lf 3490133)) (node (lf 303139) (lf 8412634141899923931268) (lf 1958063) (lf 9664225296))) (node (node (node (lf 22541666164741) (lf 16912769148) (lf 22541666164741) (lf 22541666164741)) (lf 1417261) (lf 123709085573265) (lf 17248952545)) (node (node (lf 46731190542357) (lf 15301697636) (lf 46731190542357) (lf 46731190542357)) (lf 12550840499) (lf 8389402715) (lf 3309873)) (node (lf 102815008792731) (lf 139100906021045) (lf 15168225446) (lf 3473761)) (node (lf 88253503491431971867082756) (lf 44535120453641) (lf 1153054011597390000) (lf 10201096216)))) (node (node (node (node (lf 1335431) (lf 117658213859356) (lf 1335431) (lf 1335431)) (lf 96218610196615) (lf 1695939) (lf 2105529)) (node (node (lf 7379454317793297612932) (lf 131953475846196) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 3288719375) (lf 14698569875) (lf 3211529)) (node (lf 99516339626117) (lf 4228177943) (lf 52232909938719) (lf 3506497)) (node (lf 10551960982613777399830) (lf 175926021685296) (lf 68727060930605) (lf 3408241))) (node (node (node (lf 11074183301) (lf 125354929586206) (lf 11074183301) (lf 11074183301)) (lf 10920940892388331929608) (lf 6376005711) (lf 1711436586065690684)) (node (node (lf 114910844690577) (lf 16107724912) (lf 114910844690577) (lf 114910844690577)) (lf 62125695688745) (lf 12618104419007622332438) (lf 3244315)) (node (lf 5838659603) (lf 4094124083) (lf 193520556818512) (lf 3195211)) (node (lf 88521357631641) (lf 55530505183301) (lf 9298240007368015970476) (lf 3391869))) (node (node (node (lf 13355835527) (lf 14362001443) (lf 13355835527) (lf 13355835527)) (lf 876591) (lf 62127843434569) (lf 140754267390142)) (node (node (lf 12013723795) (lf 138552693194836) (lf 12013723795) (lf 12013723795)) (lf 132503030833321) (lf 1008923978503880856) (lf 3424553)) (node (lf 153933305774088) (lf 8389107771) (lf 13134568226422339960868) (lf 3424599)) (node (lf 1351843) (lf 12027628456416746422278) (lf 13577312605488510992464) (lf 117657408552976))) (node (node (node (lf 40133852274697) (lf 109962437656616) (lf 40133852274697) (lf 40133852274697)) (lf 4094009381) (lf 132505178579089) (lf 3219847)) (node (node (lf 29139004465157) (lf 16107044971) (lf 29139004465157) (lf 29139004465157)) (lf 1482805) (lf 8389402709) (lf 3473717)) (node (lf 981886983952629915) (lf 139100905971869) (lf 62129454227497) (lf 3309923)) (node (lf 95119098552453) (lf 12101424440460528091144) (lf 974899) (lf 117657945423896)))) (node (node (node (node (lf 873787397950718084) (lf 131951865233436) (lf 873787397950718084) (lf 873787397950718084)) (lf 783718705347707014) (lf 1053962173398220994) (lf 8389615675)) (node (node (lf 112710479126669) (lf 14227767363) (lf 112710479126669) (lf 112710479126669)) (lf 7449600047) (lf 1531270608053633044) (lf 3358995)) (node (lf 7822230218758660702340) (lf 1396180759832051750) (lf 15101321435) (lf 3227973)) (node (lf 122608365609119) (lf 21475328048) (lf 110016824868412175078228012) (lf 3506545))) (node (node (node (lf 1006706695) (lf 11274616867) (lf 1006706695) (lf 1006706695)) (lf 101716705222823) (lf 7449731143) (lf 140754468946108)) (node (node (lf 7674638256168252850316) (lf 117661166649416) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 62125695672361) (lf 14967038151) (lf 3440927)) (node (lf 5838659591) (lf 12819341499) (lf 1153045214564843680) (lf 3342667)) (node (lf 123705863954585) (lf 55531042086981) (lf 1648378493627121710) (lf 3506557))) (node (node (node (lf 7305658333200028598407) (lf 15301640227) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1417379) (lf 62128917192781) (lf 17249050865)) (node (node (lf 1220629) (lf 15772336214) (lf 1220629) (lf 1220629)) (lf 1080961229026328744) (lf 745499) (lf 3162411)) (node (lf 10268876937) (lf 8389107765) (lf 125909249589412) (lf 3244381)) (node (lf 1351717) (lf 13490512007) (lf 13577312605488242360368) (lf 131951059927056))) (node (node (node (lf 79791760605864921497911300) (lf 125355600674856) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 12685025453) (lf 8265082710607389065360) (lf 3293443)) (node (node (lf 83418980732527781374738436) (lf 138554572243056) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1387141674136125460) (lf 8389402653) (lf 3408183)) (node (lf 1946378261) (lf 1135011022429913244) (lf 909419) (lf 3424613)) (node (lf 125905424130181) (lf 12101532530700077006856) (lf 811091) (lf 15771828248))))) (node (node (node (node (node (lf 548871) (lf 10940022812) (lf 548871) (lf 548871)) (lf 8412490009117514285188) (lf 14027399365) (lf 2056403)) (node (node (lf 84122371432581) (lf 13087703092) (lf 84122371432581) (lf 84122371432581)) (lf 12684992653) (lf 6107619411) (lf 3449251)) (node (lf 117108525670547) (lf 101716973625493) (lf 12839492374438240419868) (lf 3522875)) (node (lf 720662262378037388) (lf 516143) (lf 1925347) (lf 3309933))) (node (node (node (lf 4630683653) (lf 98966650126366) (lf 4630683653) (lf 4630683653)) (lf 57727649128487) (lf 14027432133) (lf 2056411)) (node (node (lf 96217938927759) (lf 15033983072) (lf 96217938927759) (lf 96217938927759)) (lf 12819226791) (lf 1761367) (lf 3326229)) (node (lf 17044108140551) (lf 101716973658265) (lf 14967070879) (lf 3375433)) (node (lf 122608365592719) (lf 811075) (lf 139104396091565) (lf 3252619))) (node (node (node (lf 2617434119) (lf 1597475) (lf 2617434119) (lf 2617434119)) (lf 792726454291169416) (lf 14966972615) (lf 17248936159)) (node (node (lf 1812111379) (lf 138551887888456) (lf 1812111379) (lf 1812111379)) (lf 62125695639569) (lf 1761433) (lf 3309861)) (node (lf 963853893275631750) (lf 12819325083) (lf 59930162520101) (lf 3391829)) (node (lf 123705863905425) (lf 125908377247941) (lf 16175194287) (lf 10939924496))) (node (node (node (lf 40133852209159) (lf 16107044899) (lf 40133852209159) (lf 40133852209159)) (lf 1925295) (lf 101553310987325458780586000) (lf 17249050865)) (node (node (lf 46732801122323) (lf 15772418144) (lf 46732801122323) (lf 46732801122323)) (lf 3557187603) (lf 16846119067) (lf 3326251)) (node (lf 10404369013426501156891) (lf 68723570810909) (lf 16040648871) (lf 3375457)) (node (lf 55528088969221) (lf 44535120453701) (lf 1153054011731837136) (lf 10939990040)))) (node (node (node (node (lf 1335429) (lf 13087506460) (lf 1335429) (lf 1335429)) (lf 2751782919) (lf 1695949) (lf 1728691)) (node (node (lf 92919001391241) (lf 123157382692916) (lf 92919001391241) (lf 92919001391241)) (lf 1433647) (lf 14295916691) (lf 3547567)) (node (lf 117108525703317) (lf 846776247694688404) (lf 53332690001999) (lf 3408193)) (node (lf 846764701413179532) (lf 12819226783) (lf 62129722662989) (lf 3309935))) (node (node (node (lf 13221568645) (lf 116558836432926) (lf 13221568645) (lf 13221568645)) (lf 10920688686960707141640) (lf 15906480269) (lf 68727732019261)) (node (node (lf 927837191354310790) (lf 1925187) (lf 927837191354310790) (lf 927837191354310790)) (lf 16040452239) (lf 12618104422856248672326) (lf 3473689)) (node (lf 47830433718279) (lf 101716906541208) (lf 8265145767599913156766) (lf 3490121)) (node (lf 8191210140627843104910) (lf 1859779) (lf 130307497500845) (lf 3309947))) (node (node (node (lf 11208302727) (lf 13423108168) (lf 11208302727) (lf 11208302727)) (lf 385069) (lf 16040714383) (lf 16040845503)) (node (node (lf 12013707411) (lf 14227955796) (lf 12013707411) (lf 12013707411)) (lf 132503030849705) (lf 1843401) (lf 3326247)) (node (lf 153933305790484) (lf 1548349) (lf 13134568226422340206628) (lf 3539285)) (node (lf 319523) (lf 1630279) (lf 16040714415) (lf 13087408144))) (node (node (node (lf 40133852209157) (lf 98967321215016) (lf 40133852209157) (lf 40133852209157)) (lf 3288703013) (lf 114912724066449) (lf 3162371)) (node (node (lf 29138736029701) (lf 15772450916) (lf 29138736029701) (lf 29138736029701)) (lf 12148170899) (lf 6510305309) (lf 3375413)) (node (lf 120407194837147) (lf 139100906021021) (lf 15973531814) (lf 3490145)) (node (lf 88255274378863047984037892) (lf 57729259986953) (lf 1007735) (lf 13087473688)))) (node (node (node (node (lf 1597575) (lf 123155772080156) (lf 1597575) (lf 1597575)) (lf 11745435815) (lf 1794255) (lf 2097336)) (node (node (lf 9887797121271134814221) (lf 138550545711156) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 7449485359) (lf 8043744303020015894674) (lf 3326221)) (node (lf 117108525670533) (lf 7986470935) (lf 52232641437727) (lf 3522881)) (node (lf 10551960982613777367054) (lf 175926021685296) (lf 68726792429645) (lf 3441009))) (node (node (node (lf 13221666949) (lf 10604077086) (lf 13221666949) (lf 13221666949)) (lf 10920940892388331913224) (lf 7449747535) (lf 141304224653501)) (node (node (lf 6493974569610265067656) (lf 16912449603) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3288719377) (lf 12618104422856248573974) (lf 3277083)) (node (lf 2080563207) (lf 4094124059) (lf 15101321425) (lf 3244363)) (node (lf 88521357631633) (lf 55531042054213) (lf 9298226494919463764140) (lf 3416479))) (node (node (node (lf 11208417415) (lf 14362632278) (lf 11208417415) (lf 11208417415)) (lf 876603) (lf 62128917192783) (lf 140753462083774)) (node (node (lf 12013756563) (lf 123159664394326) (lf 12013756563) (lf 12013756563)) (lf 132503030833297) (lf 1794139) (lf 3457321)) (node (lf 10268893333) (lf 68723570860085) (lf 130307497435301) (lf 3473751)) (node (lf 1368227) (lf 12027664488512300269574) (lf 13577312605488510992432) (lf 123154966773776))) (node (node (node (lf 40134926016521) (lf 116559507521576) (lf 40134926016521) (lf 40134926016521)) (lf 7315234853) (lf 132505178546321) (lf 3227907)) (node (node (lf 46732801187861) (lf 16108052592) (lf 46732801187861) (lf 46732801187861)) (lf 33538661720085) (lf 6510256157) (lf 3506485)) (node (lf 981886983818403986) (lf 139100905906333) (lf 57731139051561) (lf 3342691)) (node (lf 125905692598437) (lf 99135754491495030974873608) (lf 1007715) (lf 123155503644696)))) (node (node (node (node (lf 1089541) (lf 138548935098396) (lf 1089541) (lf 1089541)) (lf 1384489) (lf 1679437) (lf 13946297033705294348346)) (node (node (lf 112711552868493) (lf 14228676692) (lf 112711552868493) (lf 112711552868493)) (lf 11879702695) (lf 14295916741) (lf 3391763)) (node (lf 1237015) (lf 1396180759832051734) (lf 15101321431) (lf 3211591)) (node (lf 105014032031887) (lf 1597507) (lf 139104396091621) (lf 3539313))) (node (node (node (lf 1543577607) (lf 11275624488) (lf 1543577607) (lf 1543577607)) (lf 101716168335497) (lf 7449862223) (lf 139105000063164)) (node (node (lf 7674638256168252850312) (lf 123158724870216) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3288702993) (lf 999917328870719638) (lf 3490079)) (node (lf 87421443301523) (lf 12685107379) (lf 1859683) (lf 3178833)) (node (lf 123705863954577) (lf 55531042021381) (lf 1974511) (lf 3539325))) (node (node (node (lf 1122313) (lf 15302156388) (lf 1122313) (lf 1122313)) (lf 1532077) (lf 62128917192777) (lf 17249050849)) (node (node (lf 15944596496403) (lf 131955757547606) (lf 15944596496403) (lf 15944596496403)) (lf 1080961229026328720) (lf 6376087579) (lf 3195179)) (node (lf 12416458905) (lf 4094009373) (lf 129757741613220) (lf 3277149)) (node (lf 29140078370853) (lf 14430101703) (lf 13577312604388730732592) (lf 138548129792016))) (node (node (node (lf 84122371432583) (lf 11275165736) (lf 84122371432583) (lf 84122371432583)) (lf 15906250925) (lf 1728595) (lf 3318163)) (node (lf 83418980840616371454885892) (lf 1387137825643986964) (lf 8389304397) (lf 3424567)) (node (lf 4093878293) (lf 1135011022429847708) (lf 876643) (lf 3457381)) (node (lf 99517413499013) (lf 114912455614661) (lf 811059) (lf 131951596797976))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 92369446043676) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8412526040113556504708) (lf 13490495625) (lf 2056371)) (node (node (lf 92918464454789) (lf 109963242962996) (lf 92918464454789) (lf 92918464454789)) (lf 15906349229) (lf 5839151123) (lf 3457285)) (node (lf 117110136283283) (lf 846777897163571364) (lf 12839492371139302883356) (lf 3277117)) (node (lf 846764701413228692) (lf 516127) (lf 2056427) (lf 3211631))) (node (node (node (lf 4630814725) (lf 10603749406) (lf 4630814725) (lf 4630814725)) (lf 57727112241161) (lf 15906513101) (lf 2056379)) (node (node (lf 113810124972175) (lf 15301640259) (lf 113810124972175) (lf 113810124972175)) (lf 11745419407) (lf 52232641470535) (lf 3375385)) (node (lf 2080579607) (lf 12416622761) (lf 14967038159) (lf 3408201)) (node (lf 7010483411371519295630) (lf 1614019) (lf 132507057627309) (lf 3449251))) (node (node (node (lf 4764917767) (lf 1335363) (lf 4764917767) (lf 4764917767)) (lf 828755251310133384) (lf 16040714439) (lf 17248936127)) (node (node (lf 1812127763) (lf 117661971955796) (lf 1812127763) (lf 1812127763)) (lf 7583703057) (lf 1843413) (lf 3211559)) (node (lf 963857191877664902) (lf 16845889723) (lf 59930430971941) (lf 3424597)) (node (lf 1008894837821472912) (lf 125908377182341) (lf 132507191861423) (lf 92368640737296))) (node (node (node (lf 40134925950983) (lf 16107462768) (lf 40134925950983) (lf 40134925950983)) (lf 1532067) (lf 101553901350691461298487312) (lf 17249050849)) (node (node (lf 15944596496389) (lf 131956428636256) (lf 15944596496389) (lf 15944596496389)) (lf 483379) (lf 1126021967331868826) (lf 3178801)) (node (lf 10404369013426366930962) (lf 95509714816837451367415836) (lf 15973761222) (lf 3408225)) (node (lf 55528894341157) (lf 57729259987013) (lf 1153054011731837104) (lf 92369177608216)))) (node (node (node (node (lf 1597573) (lf 109961632350236) (lf 1597573) (lf 1597573)) (lf 3154436103) (lf 1679555) (lf 137454121795762)) (node (node (lf 110512261177481) (lf 125356405981236) (lf 110512261177481) (lf 110512261177481)) (lf 3288719399) (lf 14698602707) (lf 3383707)) (node (lf 99516071190661) (lf 846777897163456660) (lf 53332690001951) (lf 3440961)) (node (lf 1302559) (lf 105015844126878) (lf 62129722662957) (lf 3342703))) (node (node (node (lf 11074117765) (lf 117658348077086) (lf 11074117765) (lf 11074117765)) (lf 10920940892388331929636) (lf 1695823) (lf 8389615677)) (node (node (lf 44533509398537) (lf 1597547) (lf 44533509398537) (lf 44533509398537)) (lf 1450033) (lf 12617996332616565440534) (lf 3490073)) (node (lf 5838675991) (lf 1531963) (lf 1843297) (lf 3539273)) (node (lf 8191210140627843072142) (lf 1613893) (lf 139104127393965) (lf 3342715))) (node (node (node (lf 13355786375) (lf 14227767331) (lf 13355786375) (lf 13355786375)) (lf 483373) (lf 1712209) (lf 140754267521246)) (node (node (lf 14161191059) (lf 15772319828) (lf 14161191059) (lf 14161191059)) (lf 132503030849681) (lf 1843353) (lf 3375401)) (node (lf 1261021641035644936) (lf 4094124085) (lf 13134550210374361710628) (lf 3359063)) (node (lf 417827) (lf 47834058006599) (lf 16040714415) (lf 109960827043856))) (node (node (node (lf 40134925950981) (lf 11274838056) (lf 40134925950981) (lf 40134925950981)) (lf 4094042157) (lf 132506252353741) (lf 3187075)) (node (node (lf 46730922074117) (lf 131956697071716) (lf 46730922074117) (lf 46730922074117)) (lf 12550824083) (lf 8389353557) (lf 3391797)) (node (lf 120407060603027) (lf 103915996946589) (lf 130857051930790) (lf 3514795)) (node (lf 88255274414894044026257412) (lf 44535120437257) (lf 974947) (lf 109961363914776)))) (node (node (node (node (lf 1335443) (lf 125354795368476) (lf 1335443) (lf 1335443)) (lf 11342766215) (lf 1925327) (lf 2056315)) (node (node (lf 86321394720901) (lf 13422362691) (lf 86321394720901) (lf 86321394720901)) (lf 4228243495) (lf 1744981) (lf 3211535)) (node (lf 117110136348821) (lf 7986274327) (lf 12913153249393756454942) (lf 3547567)) (node (lf 105014166282395) (lf 21475344444) (lf 68726792429613) (lf 3457393))) (node (node (node (lf 13221798021) (lf 131951999451166) (lf 13221798021) (lf 13221798021)) (lf 97318121824421) (lf 5436465167) (lf 140754468946156)) (node (node (lf 7674566190327676371080) (lf 16913031292) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 7583703087) (lf 103367511432038389123694614) (lf 3293467)) (node (lf 47830836371463) (lf 8254890043) (lf 15101321377) (lf 3260747)) (node (lf 123705863954589) (lf 46734143692805) (lf 1957999) (lf 3441021))) (node (node (node (lf 13355901063) (lf 15033172003) (lf 13355901063) (lf 13355901063)) (lf 10994736881380318609442) (lf 53331750395977) (lf 137454927200446)) (node (node (lf 14161240211) (lf 125358687682646) (lf 14161240211) (lf 14161240211)) (lf 132503030800529) (lf 778331) (lf 3506473)) (node (lf 10268893321) (lf 4094074925) (lf 129757741859012) (lf 3490135)) (node (lf 1466531) (lf 13893181639) (lf 111225344864161882050265136) (lf 125353990062096))) (node (node (node (lf 40134926082057) (lf 117659019165736) (lf 40134926082057) (lf 40134926082057)) (lf 7315365933) (lf 132506252353681) (lf 3252619)) (node (node (lf 46732801122309) (lf 16912449643) (lf 46732801122309) (lf 46732801122309)) (lf 11363464594523139899412) (lf 8389402701) (lf 3522869)) (node (lf 981886983952621714) (lf 851282596235411612) (lf 62129453998121) (lf 3375461)) (node (lf 99517145063557) (lf 12101532526851584983048) (lf 1007699) (lf 125354526933016)))) (node (node (node (node (lf 1409359877) (lf 10603487262) (lf 1409359877) (lf 1409359877)) (lf 26940786663461) (lf 663629) (lf 2072827)) (node (node (lf 112711552966797) (lf 14362001475) (lf 112711552966797) (lf 112711552966797)) (lf 12819243183) (lf 14295916693) (lf 3178773)) (node (lf 17044108140563) (lf 1396180759026647062) (lf 15101321423) (lf 3227975)) (node (lf 122606218076303) (lf 565315) (lf 132507057823949) (lf 3359091))) (node (node (node (lf 2617319431) (lf 12080021539) (lf 2617319431) (lf 2617319431)) (lf 101716705222821) (lf 14027448519) (lf 140754468831420)) (node (node (lf 7674638256168252833928) (lf 125357748158536) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7583703085) (lf 1761493) (lf 3522847)) (node (lf 87421443301511) (lf 12685107355) (lf 13060772240729089523746) (lf 3211601)) (node (lf 88521223381137) (lf 97926090784102505085681668) (lf 16175194319) (lf 3383707))) (node (node (node (lf 13745036271623) (lf 1925155) (lf 13745036271623) (lf 13745036271623)) (lf 1925293) (lf 53331750363153) (lf 2105585)) (node (node (lf 29138736029715) (lf 138552827412566) (lf 29138736029715) (lf 29138736029715)) (lf 1466419) (lf 14967070931) (lf 3244331)) (node (lf 6789122479188201341064) (lf 8389107757) (lf 16040878279) (lf 3342685)) (node (lf 55528357437477) (lf 14430036103) (lf 141303419363565) (lf 85772107743256))) (node (node (node (lf 92918464454791) (lf 131952670539816) (lf 92918464454791) (lf 92918464454791)) (lf 12684992677) (lf 5839167571) (lf 3326211)) (node (lf 86321931657363) (lf 101716973740197) (lf 5704884253) (lf 3473719)) (node (lf 88521223397525) (lf 1135011022027194524) (lf 1007723) (lf 3506533)) (node (lf 125906229502117) (lf 13490512069) (lf 679987) (lf 138548666662936))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe5a30ec57f0c39 0x4ec00348fd870e 0x1e9c3b448ff8266 0xdbc18749018d56) (w 0xc3a0fec11303fa 0x2416089890383ee 0x60a483c47f0961 0x1de2484c27f0502)) (q (w 0x24363c9890b8f6a 0x12be25a85f1095d 0x12d6353868f0e9e 0x143c257490f82a2) (w 0x244e07882fa9223 0x1efc3a7491585c2 0x1be248cc725122f 0x2476353891b8f7e))) (q (q (w 0x247e170814d063a 0x1ed43d9492181e2 0x18c03580069247 0x249e15680aa924b) (w 0x532494c60b0ad1 0x245c353492b825e 0x1cc0a884b1125b 0x17cc2ff84b0925f)) (q (w 0x24ce170831c9263 0x187c31b49358272 0x404087801a926f 0x4f409f801a9273) (w 0x24f609c84b29277 0xbea49fc47f0c22 0x17fc1ac894181d2 0x244609489109287)))) (q (q (q (w 0x22544a2c659126d 0x25260fc8246928f 0x252e44384c91111 0x253626584d11171) (w 0x25343f784c90fe1 0x134426788bc929f 0x1fbc26687f492a3 0x1efc3a1495392a2)) (q (w 0x1ed438649558e9e 0x1a5c3d5873292af 0x187c31d46978816 0x256e3df876492b3) (w 0x18024aac9550935 0x1bc23cfc68f0f3e 0x1eac36e495d8f4e 0x258648d86ec92bf))) (q (q (w 0x1d3a4b1c7b50e89 0x1dbc3b6496592b6 0x25a6299871312cf 0x1d1a4b5c9570ddd) (w 0xcac43647478f4e 0x187c31c496d8652 0x16e10b805a92df 0x25624b8c7bf0e15)) (q (w 0x246c38549738cba 0x25de0f8826892eb 0x25e640481111021 0x6a24bdc4d1110d) (w 0xb8417b497d8366 0x25fe32c88c485ef 0xe624c0c59d0c7d 0x444468498392ea))))) (q (q (q (q (w 0x1d8c39c49859126 0x261e12b840b0dc6 0x6a4c4c2ed0611 0x1a04372498b820e) (w 0x17f42a746e584ae 0x263e1b9863a931b 0x22224c8c3810731 0x25e64bc810b021a)) (q (w 0x1bd24c9c7b50ddd 0x265e3a589958ede 0xb844ccc49b05fa 0x134426288ba9337) (w 0x1df43cc8748933b 0x26862a7849b133f 0x18524d1c76f0e95 0xc9c30a49a58cb2))) (q (q (w 0x7040d98830934f 0x74c0ea82468383 0x26ae2c4863e9353 0x95a4d6c5ff0935) (w 0x9ac33e86e38dc6 0x26be19588788cfb 0x139a4d8c2170491 0x6a4d9c49302de)) (q (w 0x20b2410c8211052 0x20a644e88511276 0x1eda4dac975072d 0x26de17d895d92ba) (w 0x262a4dcc7a70f6d 0x13ec46f498b8232 0x26f62ac88d69377 0x1ec24dfc5591195)))) (q (q (q (w 0xca444449c19236 0x197c3fe49c38fe2 0x1a3c3858396938b 0x42407f801a938f) (w 0x272e4da831a9393 0x16242c585590fed 0x255e4ab87b2939b 0x273e37787b50da1)) (q (w 0xb0c2b982f9045e 0xb1c1cd49d183c6 0xbe24eac7d113a7 0x1e9c387495d92ba) (w 0x1c341cd49d78da6 0x276e21485b293b3 0x1ef2314c6290c1d 0x19643ff49dd8d1a))) (q (q (w 0xc6c1c0865693bf 0xbea4f0c6110df2 0x1a1437889e385c2 0xd6c4e549e58f6e) (w 0x279e1b0839a9397 0x1ca24f4c7a70ea5 0x27b63b489eb8f4e 0x18ca4f7c53307f2)) (q (w 0x27344eec70313ba 0xd6c17087fd0636 0x8ec11c87e90bd2 0x1ffc10d8611064e) (w 0x185c30f8381054a 0x8240ea864f0caa 0x27ce30f864e93e3 0x27c237ec7a70df9)))))) (q (q (q (q (q (w 0x1d43e049f18c26 0x27de3d2867493eb 0x155c2ad82830b65 0x9f4141824a93f3) (w 0xdc413449fb8b66 0x1b4e3d386d293fb 0xdac4fe49ff8f2a 0x27de4fb873493fb)) (q (w 0x23fa500c40b000e 0x1f7a501c7eb0fc6 0x6c40b48a0589f6 0xbb44e587e8940f) (w 0x281c1c086430c1e 0x7400d81390fc2 0x1cd433b86751406 0x1fe408e84f70816))) (q (q (w 0x17fc2f8847d0fd6 0xd6c4e3401d890a 0xbb419187e90df2 0x82432b860f0702) (w 0x14cc4ad86f8938f 0x256e1c3850f0646 0x271c3218a070fc2 0x17fc2f8847d0412)) (q (w 0x18cc4e0831e938f 0xdc3f489cd06b6 0x5fc0c084a30612 0x1f840d781b102ea) (w 0x181c313864312b6 0x1a3c3d8863282ff 0x273418786f9069a 0xbc40fb83231316)))) (q (q (q (w 0xe0415283430436 0x6c0bf86570c1e 0x11f410481d5138e 0x5fe2ff85f70be2) (w 0x18433a8069000d 0x6d41f986770f82 0x102c3ef83af0e6a 0x1c9427b84fb0946)) (q (w 0x1863f587f90fc6 0xc7a034c9770615 0x1840c0c68f0df2 0x3443078643035a) (w 0x51c0a280cb01a6 0x121c00e817f0412 0x11f42f885ff090a 0x8240ea83cd0752))) (q (q (w 0x1fcc2b1856500b2 0x763fe845d0ffe 0xd6c030c2e105f1 0x15640ed81f90fd2) (w 0x15dc02e87e713f6 0x1bb439283f107e6 0x27e41d787fd0ffe 0x189c4f040d18ff6)) (q (w 0x7d43f4826905c2 0x18ca069c7fb03f2 0x278434186170f66 0xfcc1ad82e10e4e) (w 0x27ec187805d0fd2 0x27342ac85b3050e 0x8240ea821501a6 0x1fec4fc83af0ffe))))) (q (q (q (q (w 0x1ff422e80d10d1e 0x76c36b822e81a3 0x16cc39685590d16 0x15dc161825907e2) (w 0x128406887e70436 0x7541e689f9075e 0x158c2b280590412 0x3463fe845d0ff6)) (q (w 0x102a069c7a50e69 0x12cc2858a0313ee 0x18443f587f9095a 0x95c1c18320828f) (w 0x19cc33886dd11fe 0xafc15b85bb0f0e 0x1e4438085dd0ba6 0x1d3c3ab868f0d16))) (q (q (w 0x1f8c1d983b9028e 0x15c422e87eb0ff2 0xe4418d41478c22 0x17742fa85fd0c66) (w 0x1de43d987950a96 0x1a3c34186850df2 0xfc439287270e52 0x15c42c5845d028e)) (q (w 0x17d42a641478c22 0x1fdc104814682ff 0x1ffc3fe801d01a2 0x27c430a86590cbe) (w 0x10bc224843f088a 0x1fcc1f0840d082a 0xea426487ef097e 0x158c2b28059079a)))) (q (q (q (w 0x3461758268803b 0xc6a0a3c5a90ab1 0xdd4134432385c2 0x78c2a7467386da) (w 0x19fe340867e91ff 0x156c13e85e313b5 0xc9c0fc85590496 0xbc4312860e8bc7)) (q (w 0xf2400585b304ba 0x178c20d89f9091e 0xbbc313860e8d03 0x25de2fd854a92b7) (w 0x1644e0c1d50435 0x272e3b78756938f 0x184425649cd8e02 0x2626081898893b7))) (q (q (w 0x8ba4f0c9050036 0x277a4f8c57303c6 0x277e00e87f109e6 0x9a24fbc6210c1d) (w 0x1884311841b0b5e 0x16be339863f0c76 0x153a501c45d0a65 0x1fc2503c1e30aea)) (q (w 0x282e00e8a0989e6 0x1d5c34587010645 0x28361c08611095a 0x11fc50683270fd1) (w 0x142415287f30436 0x185432786510976 0x8240ea83cd0c3e 0x282c3ff4a0d80b2))))))) (q (q (q (q (q (q (w 0x743f889df141a 0xd6c48a401d8aca 0xd6c17d49df8dea 0x11fc4ed4a0b85c2) (w 0x28364b5839693b7 0x169c20d4a0f85f6 0xea42f485e7087e 0x17a413e85e48b4f)) (q (w 0x189c152838e9423 0xf84222864f0caa 0x1641d488c70992 0x285625d86549427) (w 0xd1c50bc4bb0c9d 0x284c50a82a5071e 0x162c4df4a13831e 0x185c3d986330b12))) (q (q (w 0x14a4386864f0d06 0x2224416835b072e 0x86c1938239097e 0x185450a8381054a) (w 0x26f250cc05903aa 0x18cc4dec5890b16 0xe5c38686830f66 0xc9c11c888b06b6)) (q (w 0x185c1c082a50436 0xf84222864f0caa 0x286446386150992 0x1640ea83a91426) (w 0x1be430883229427 0xd6c1cb870b0d1e 0x286e04c80b89433 0x1cc1b087c91012)))) (q (q (q (w 0x1a9c3858151072e 0x4bc19086f90d1e 0x287650c88870c22 0x86c193823b047a) (w 0x189c1c082a504d2 0x10fc222864f0caa 0xea41f084170892 0x129402c820903aa)) (q (w 0x252a50fc6151426 0xa9410d83271432 0x1d5c25785090caa 0x75419087010d16) (w 0x4bc30886150412 0x288e0da80bc9443 0x1c427d87d11022 0x21d4153829d02a2))) (q (q (w 0xb8444483270436 0x1a2c3538701063e 0x12bc3a787570d1e 0x28841c086550a12) (w 0x8240ea8611025e 0x132420184010c2a 0x1641e68a1f07c6 0x287e2b285631426)) (q (w 0x24d2510c9cd095d 0x189429649358c22 0x289632a8651088a 0x183c22284df0a59) (w 0xe3c1a383430c9e 0x287c5128347854a 0x15942978a13094a 0x28442da44df8ac6))))) (q (q (q (q (w 0x28644494a138bca 0x1854193823b0b4e 0x8242c3862504d2 0x286602c81d50436) (w 0x132420085e911a1 0x28962d38268943f 0xf8450f823b0c29 0xe2c50c864f088a)) (q (w 0xe04152821b068e 0x1640ea852f0752 0x8ec10d4347894a 0x185450f8a19853a) (w 0xd1c32a844507c2 0x129402c81d50752 0x13cc26f85630aca 0x8ec5124347803a))) (q (q (w 0x193c10d86250c4e 0x12ec15288cf11a2 0x1640ea8a15097e 0x28963138268943f) (w 0x17a4508864f053a 0x13241f0843f088a 0x287c46388db11ba 0x13cc26f83470c2a)) (q (w 0x159402c81d50752 0x255c3194347803a 0x255e1ad839b09bf 0x1a2c36b82c30465) (w 0x15dc22e83f90e5a 0xc7a513c077143f 0xb842578a29939a 0x164c3194a2b825e)))) (q (q (q (w 0x202a517c35b145b 0x1cb2518c7cb036a 0x28d636b8a338ede 0x2022358c68d0d61) (w 0x19d40034a3781d6 0x109c2da4a398cee 0x23ba51dc5e70bd2 0x54a51ec87b144e)) (q (w 0x15d41fb4a3f80ee 0x290e0b581aa9483 0x2902522c07102a1 0xed44474a4180ee) (w 0x1dc4074a47910e 0x1a3436c4a49900e 0x1c0e34687028db3 0x2414525c2ed0035))) (q (q (w 0x8541344a4d8612 0x29461b78369149f 0x294e22e857707f1 0xb8417e4a5580ee) (w 0x1a3437b4a5781e2 0x296e075815294b3 0x297603b8a1f1125 0x6c134849112b5)) (q (w 0xfc252fc1fb03ea 0x1b7c12b4a6188ba 0x29962fa854a94c7 0x102a533c57511dd) (w 0xda413447358e6a 0x2936526836986de 0xc3c18481f71495 0x181c1a080689497)))))) (q (q (q (q (q (w 0x1dc43f40698b0e 0x1e643cb434188ba 0xed42b883f08f2f 0x29ae32c88f094d3) (w 0x29b632c865f11f5 0x231450bc61f142d 0x29c6303830c94df 0x126a539c373131e)) (q (w 0x1be43a2831b0be2 0x1c94393868f0d06 0x14940b684e694eb 0xe3c2478a778c4a) (w 0x29e651d825d0b4e 0x29e447d845d14d1 0x225407882e114ea 0x86c1da89a70476))) (q (q (w 0xa9447c88f1103a 0x185450a8a170702 0x8240ea83cd14de 0x13d41ec856500b2) (w 0x29d602e815294df 0x6340ce80db016a 0x1f740da80990312 0x9a415782c7069a)) (q (w 0xa941c58399072e 0x1a1438781d50702 0x1cac34486ad0e52 0xb44134419d91f2) (w 0x1f740ed82150496 0x1dc039854f1102 0x126c0a985fb00ba 0x29e647c83b503aa)))) (q (q (q (w 0x287c1848a511101 0x36c078814b112a 0x195c303862714f2 0x7540938839033a) (w 0x1de43a285710412 0x1a2435687270d06 0x1da429985090e56 0x117453487290d0a)) (q (w 0x293444a419d91f2 0x6740a680db01e2 0x20743098881042a 0x1640ea83a911f2) (w 0x1cac34486ad0aca 0x29b4513845d14d2 0x25fc32c83cd0412 0xf6427a8a6f14d6))) (q (q (w 0x1a162d68558833b 0x189c11c841b04d2 0xa94327821b0c4a 0xea430a8a150976) (w 0x1a02344c05903aa 0x156c21483c9005a 0x256c13446818ab2 0x1a040fd81f50036)) (q (w 0x220410a87458972 0x1a24536865f144e 0xf341d488c511f2 0x159402c820903aa) (w 0x1de61ee83d90ac6 0x256e24b819d0cb2 0x25fe37787b50d51 0xdc1e44a4d82a6))))) (q (q (q (q (w 0x1de44ad8a1694a3 0x67624b8565033a 0x27c23bcc90b0e4d 0x3ac407495b8586) (w 0x29ae48586d093e3 0x1c542ee868d0f39 0x24e01580928d1b 0xbf2537c27f0611)) (q (w 0x7f41344a7981e2 0x1cae3cc872a83fb 0x3c451b4a7b8d5a 0x35606a82f0946f) (w 0x1f3a53eca7b02a5 0xe6253fc45d08c6 0x29f45294a818e1e 0x16ac2ac4a7d80ee))) (q (q (w 0x74279819c9507 0x2a164b186a8833b 0x19b40034a878936 0x5b40d8466d8cde) (w 0x278619389e08cdf 0x1d3c34786a702a1 0x2a26308812f0966 0x237c23f801d079a)) (q (w 0x9cc1cd4a8b833a 0x19d433b86df04ae 0xc7c17382e9124a 0x1a3c345870b0e02) (w 0xa34259874f0eae 0xf3410d8611025e 0x23dc02c820903aa 0x8a423f88b510d2)))) (q (q (q (w 0x13d440e4a8d9102 0xb7c1838369151f 0x1d5c3458701063e 0xc9c308812f0966) (w 0x76c5458a8d042a 0x7410481d5079a 0x67446f847f11f2 0x22041618a6c9517)) (q (w 0xd341b482150736 0x36c0758309103a 0x23e40ea8615029a 0x27e42b988f0951b) (w 0xff4236822f11f6 0x95c05e82b908ea 0x19dc40e86df036a 0x23143ee867501d6))) (q (q (w 0xa9c14e814d1072 0xe1c03b8071124a 0xc9c440821b070a 0xb7c17382e9151a) (w 0x1c2c3808321063e 0x1a3c34586a70d9e 0x4bc259874f0eae 0x8240ea83cd0c22)) (q (w 0x23e447b856300b2 0x17423f88b510d2 0x741e68a8b1512 0xff60ce88df08fe) (w 0x1b52236c9170dd9 0x19de35686758f32 0x4bc495892d0965 0xf3436fc47f0c22)))))))) (q (q (q (q (q (q (q (w 0x237c1fe889501e2 0x12ca1fec01d033a 0x4bc17089259452 0x161c5124a898c22) (w 0x72c0e78a78944b 0xff627983fc94f3 0x106a545c12b02a1 0x1e9c3554a8d82da)) (q (w 0x534548c70f0d57 0xc8254ac3991527 0x1b7a54bc611070e 0x17fc18f4a9981d6) (w 0x2a7632c83fc9537 0xa9454fc61f0ca1 0x28660ea8a189543 0xc6619085f30631))) (q (q (w 0x2a8e54f83218702 0x16bc552c4f51025 0x75446d8a9f054a 0x1a2c3808aa28b5f) (w 0x4bc30884b30eae 0xf5c1d485af08fe 0x1594297849709a6 0x740ce83fd153a)) (q (w 0xf820cec3cd0412 0xea446383fd8992 0x2a762b28aa08b5f 0x54a550c97f05f9) (w 0x2a7410d4aa380da 0x1d3a54ec05903aa 0x11144f9497192e2 0x12941d483e1154f)))) (q (q (q (w 0x28ac28489f29553 0x2aa41f1894b0c22 0x8241e68a9d064e 0x67400e856500b2) (w 0x13244634a9d8c2a 0x285c2694aa987b2 0x2a7455485650a5e 0x2a9c2d74aa9833a)) (q (w 0x159402c8aa9097e 0x16be32c819d153a 0x22ea54ec05d02a1 0x2aa646e8877144e) (w 0x6a515c6111455 0x183417684a3005a 0x7c413d830b0496 0x6a555c98b1496))) (q (q (w 0xc2c30781f7091a 0x105c55580d11316 0x1a425f84c907c2 0x158c10a83271496) (w 0xea40ea80591316 0x34651187c680d3 0x54454b80731046 0x1a3c34586a70e02)) (q (w 0x1236097874f0eae 0x1a9c0a8807301a1 0x17fc18f86f90d1e 0x123448884b31046) (w 0xf34185809306fa 0x184443983a91316 0x181c32b40d1825e 0x10fc22480d1091b))))) (q (q (q (q (w 0x21dc1d483e1088a 0x1236246830881a3 0x98c152829d01a2 0xf8422289c704b2) (w 0x742b28209097e 0xea40ea80591316 0x3462d780690992 0x342345ca9b0965)) (q (w 0x1a444083470c26 0x184c32a40d18b5e 0xea41f084450aca 0xf1c2ad475780b2) (w 0x132415287569447 0x2aae2ff84b29537 0x184437c874f0d15 0x1dc16188c28d17))) (q (q (w 0x1a9c38581510736 0x2aa4097868b0d1e 0xf3454d86150cbe 0x344034801d0412) (w 0x34625f84c9069a 0xbb425180370035 0x1d5c184830f0c1a 0xea40ea80591316)) (q (w 0x12fc06884c9054a 0x1d5e548815081a3 0x1dc0a8498b8736 0x1a4068821a9537) (w 0x1a2a068c05903aa 0x197c4684aad825e 0x34427d88d2955f 0x2782558c5af033a)))) (q (q (q (w 0x27860ea821506d2 0x6340c3809b1519 0x2a3641687d1036a 0x16bc469865f068d) (w 0x2a32559c0d1033a 0x1c406d8387069a 0x5440a683990736 0x1a2c34786a70e16)) (q (w 0xf641eb88c7025e 0x234451382c31172 0x20444f088751566 0x8241e683a91562) (w 0x344467801d00b2 0x76c4df40d1833a 0x18cc17c85890b16 0xd6c37687b111a2))) (q (q (w 0x17dc345868f0cbe 0x26fe1708a89025e 0x54a546c35b0c65 0xf344df4ab181da) (w 0x222400e85630412 0x674469834701a2 0xf3451349bf8b5e 0x15d41184ab39172)) (q (w 0x2acc5574ab583c6 0x234c1a3801d0412 0x26fc46383d90b5e 0xea43a24aaf833a) (w 0x197c467805903aa 0x1d9409381808e8b 0x14242948533105a 0xe044da83229567)))))) (q (q (q (q (q (w 0x17b430b8ab30cae 0x257c3b04ab385c2 0x135c21e851904ae 0x14cc2e983870706) (w 0x1c343b38793072e 0xafc15b87b30d06 0xd6c55989570c66 0x234446388cd109e)) (q (w 0x232c2c585710cbe 0x197c468845d0e8a 0x22e45578875042a 0x26fc46383d907ba) (w 0x8244698889068e 0x67400e85630aca 0x26f20cec0d10b5e 0x146617c863303b6))) (q (q (w 0xff23a2c169030d 0x257e25f80590752 0x17b4308851911b9 0x1be437787b30646) (w 0x1c2c386868f0d06 0x14661ad82e1072e 0x1564439858b1479 0xabc2c4824b10fe)) (q (w 0x18cc02e81db0452 0x1ec40a882f90736 0x1a3c35386ed0e16 0xd6c170812f0d16) (w 0x1ce433e8a248d07 0x2364554840b042a 0x184c341889f10a6 0x195c30b84f709d6)))) (q (q (q (w 0x14641c083850706 0x8240ea83cd0cbe 0x10bc00e85630aca 0x257c22283d707ba) (w 0x265417d467d833a 0x672341c14d0d5e 0x15641e546ef897e 0x2f405b8237012e)) (q (w 0x184c0da89fb0946 0x289c03988810fba 0x112421f83d7118a 0x17440e895f081a) (w 0x5340a8894301b6 0x20e434786a70dda 0x4bc287847d0d16 0x1bbc46f8a891456))) (q (q (w 0x19f447c8a6d0ba2 0x158c10483cd0752 0x8de0ce85af003a 0x19f625789650a65) (w 0x2972347ca7b02a1 0x8dc443886d0cbe 0x34400e83cd0412 0xe2c32b46ef87ae)) (q (w 0x26451282690f67 0x209440481b5016e 0x117433e850f09f6 0x1cc32f87c91126) (w 0x1efc353815100ba 0x2254443812f0d16 0x1bbc10a82371116 0x15941e681d50412))))) (q (q (q (q (w 0x105c06885af003a 0xf74224843f088a 0x286c3ee423787ae 0x250c0a8881d00e6) (w 0x86c35386ed047a 0x189c15287bf04d2 0x2a2432786550d16 0x7541048a19025e)) (q (w 0x185444a88c511be 0xf741eb8237068e 0x105c222843f0892 0x742b28059079a) (w 0xff200ec0d10b5e 0x74068c3a9097e 0x202200ec059033a 0x196444a419d89f6))) (q (q (w 0x721a3c329046f 0xd1c00e43fd8996 0x2f60df80bc868f 0x17403a837d0fba) (w 0xa741528a1f091a 0x86c440825904c6 0x16be0ea89390412 0xf342d789e1151d)) (q (w 0x742b280590752 0x196453688c511a6 0x111421f8449046e 0x131426883e1082e) (w 0x7402c83a9068e 0x2a9c44a423787fa 0x1314268832907c2 0x1641d482370c2a)))) (q (q (q (w 0x2da11bc01d0aca 0x12543074085810a 0xff603a8a1e868f 0x16be37c87bf0d9d) (w 0x17a2377c4c50039 0x19644f948f98cca 0x1bbc1f0844512cb 0x13442b280590752)) (q (w 0x131446f4995803a 0x1be41918611137b 0xe1c1cc870b0f7e 0x6cc3ee8839058e) (w 0x184449246f9837e 0x5a43218346924b 0x25f40d7816b01aa 0x249408e81391072))) (q (q (w 0x11fc20a84450892 0x132c26888d307c2 0xea41e681d50412 0x7417082f300b2) (w 0x1bbc46f82370ac6 0x29b410486f9132a 0xd1e00e8237132a 0x207427a84cb11a5)) (q (w 0x1be627a88d28c87 0x744ca83470c85 0x190e09c8838868f 0x11fc2228925035e) (w 0x234c1f082a7054a 0x5740ac821b11be 0xcac26284cb09a2 0x265417083470c2a))))))) (q (q (q (q (q (q (w 0xea41e681d50412 0x8de11b801d00b2 0xbe21a3c3870645 0x13441f04995941a) (w 0x28362798236937f 0xde2042c0970109 0x189c3d94379867e 0x5a4044801a8f67)) (q (w 0xa9c0554a1b82be 0x24ec0b481a88157 0x10fc22480850036 0xe6a042c3a9088a) (w 0x6a63b6876f0e26 0x12ca3b6c2c10735 0x272450d493b939a 0x286e265882c9393))) (q (q (w 0x26fa513ca0d003a 0x28f602c83a90892 0x6cc52ec4fb1021 0x21438589d494f7) (w 0x4f434581750f7e 0x29ec0d781ad023a 0xf8420a85190702 0x82426588d109a2)) (q (w 0x1641d483cd03aa 0x21651e87b306b6 0x21451383870a31 0x742b285630412) (w 0x21611b8a0d0cbe 0x7404284cb118d 0x1e643dc4085941a 0x256c2fc86d50c66)))) (q (q (q (w 0x6b62c5835b13a2 0x21420ac445137d 0x131400e80590752 0x13cc4444085803a) (w 0x25f40d989c88dab 0x132c506888892fb 0x2f2042c085003a 0xff450f87d100ba)) (q (w 0xdf443a865f11a2 0x964131829d042a 0xda452e40bd8412 0x10fc22488b9017a) (w 0x105c1e682370c56 0x1bbc1d484d107c2 0x132c0ea808500b2 0xa9424640bd803a))) (q (q (w 0xff60ea8a4b0436 0x11141fe84f30179 0x24e437784d107c2 0x184c042801d03aa) (w 0x8dc1d480590aca 0xdec12e837e810b 0x8de1958614817b 0x1640ea837b8436)) (q (w 0x15621bfc085003a 0x105432a43fd94a2 0xa9420ac3a9142a 0x16400e808506fe) (w 0xa941bd401d8aca 0x21602c81d5082a 0x162c2a584991255 0x1c43ea437b8ae6))))) (q (q (q (q (w 0x10b40ed80b9045a 0x23841bfc5570ab6 0x1b3c3bb82c306f6 0x24943df85fd0d4e) (w 0x4bc23f88e70d16 0x232447488d50bd2 0xffc20187f510f2 0x3441f084cd0802)) (q (w 0x195431284450836 0xa9454f8a150ca2 0x82410d8265054e 0x28641d483cd03aa) (w 0x1564470426580b2 0x1ec431985890b16 0x4bc1ad868b0f7e 0x10563fa88d5111a))) (q (q (w 0x232c447847f1511 0xc8a377c7f711ae 0x28743f4835b13ba 0x146444549bf8c22) (w 0x26fe2c58519937e 0x1bbc2ac85890a31 0x112432a8381137e 0x13341f08445087e)) (q (w 0xea41e68415098e 0x2a2423f88d08a33 0x239c44988dd098e 0x11fc46946ef8ffa) (w 0x225446f84c71512 0x1bbc28c87ff11d2 0x189430f8a250b4e 0x75410485870c2e)))) (q (q (q (w 0xbea28cc059079a 0x25d418c46ef92c2 0x13341f049bf8732 0x8e428c864f088a) (w 0x9944d38215047a 0x15942b1801d1432 0x22324e4c0590752 0x27243fa88d51456)) (q (w 0x82428c864f0a12 0x269c02c8a19079a 0x99411c823d042a 0x14662b18565003a) (w 0xc644e4c91d0299 0x2234464812701e2 0x2746294851d1062 0xd6c4dbc9b70c65))) (q (q (w 0x23842c582e101e2 0x239c44688c911d2 0x289434485a70982 0x193c2c386170c4a) (w 0x12fc0ea820913a2 0x1a2650a8381142e 0x1a244e8c4c10fe9 0x269c10a851907ba)) (q (w 0x158c02c8a1904ca 0x99630a801d0aca 0x146616185770465 0x2162b2808504c9) (w 0x99631985f70935 0x1a262ad84290ab1 0xed41198a3507ed 0x1efc34549d580ee)))))) (q (q (q (q (q (w 0x2776119812f0d9e 0x10344fc85b307f9 0x131426584d107c2 0x6b447083fd8752) (w 0x239402c8209111a 0x8ba0d6c8e711d2 0x18cc0ed87bd0db2 0xd3430386170616)) (q (w 0x11142c5848d0cae 0xff41f0857711c2 0xca426284d112a2 0x96415281ad1272) (w 0xea40ea82090436 0x23942b2856300b2 0xb0c10e865911d2 0x198400e865f11ce))) (q (q (w 0x15dc4ee41ad810a 0xf5c46a88bd00ee 0xb0c1e6820907ba 0x6b43fa865f11ce) (w 0xff600e80850cc2 0x74078895f1191 0x24e6549839a891b 0x1f54049842d0171)) (q (w 0x113c230855b0aae 0x1cb41fb83f9075e 0x106c47086d70ede 0x15dc31289d50466) (w 0x22f432b88c900ee 0xf341ec84bb097e 0x1fd410e88e50752 0x23841bf89f88127)))) (q (q (q (w 0x11fc49285fd06f6 0x232435386cf0eee 0x100c20083ff0f7e 0xf840978aad0992) (w 0xea41e6809311aa 0xb0c47285650ac6 0xa741fe81ad0fea 0x23a410d82a5054e)) (q (w 0x82432f88e70cb2 0x198402c81d5043a 0xc7a049c01d010a 0xd6c170848d0dde) (w 0x7432c88e90412 0x20520d6c0850cc2 0x1a44f088c91532 0xf3409781ad111a))) (q (q (w 0x184447280590752 0x198400e809310f2 0xf8c1eb8953010a 0x140440a41ad803a) (w 0x4e4418897d0437 0x8241708925023a 0x86a153c47f03aa 0x2324153888d13c2)) (q (w 0x23941e689af0996 0x24c43c865911d2 0x6b41f08449088a 0x74042866111aa) (w 0x1052153c0590752 0x2a2417c85f703b6 0x1bb4446835b05c2 0x1fd4097868b0f7e))))) (q (q (q (q (w 0x1a4269437b91aa 0x23540d682a706f6 0x239c2b183cd0412 0x21e432c88e90cbe) (w 0x7404286610126 0x278410d88c8835b 0x239402c83a900d2 0x24c43c865911d2)) (q (w 0x1a600e80850cc2 0x9962c583b504c9 0x9944708a5f0d01 0x239432f88e71192) (w 0x198445e865911d2 0x1641d481d5097e 0x1e9c3b787b70e96 0x123417d86f10dea))) (q (q (w 0x1a4446835b05c2 0x85432c88e90ac6 0xf641ee809310f2 0x740428661035a) (w 0x1a426287f480d3 0x214330801d035a 0x2162fe854c80d3 0x1e9c37b877b05fa)) (q (w 0x24e3de87b70e2e 0x6b62f484270bcd 0x15dc119867702a5 0x1dc119426580ee) (w 0x18521bdc577054f 0x15042b5437f8cd6 0xff604c818c87af 0x1dea20ac5cb04d1)))) (q (q (q (w 0x11262a986331372 0x123603b80710f9d 0xc1a2b1c5210ca5 0x159612e82eb040a) (w 0xfda340c77907ed 0x1e9c3ca468b9232 0x153448685d48de3 0x1cb63d3877a8def)) (q (w 0x18e23a5c99f0a95 0x291c24d477b8b12 0x18ca3e7c3e308fe 0x162c224490d8b16) (w 0xfbc2a94449876a 0x1df63cc877c92bf 0x1774378c6f10e51 0x1ca603a846107f6))) (q (q (w 0x36c31d86070611 0x1dec2a9497d8936 0xc3c18481db0c0e 0x26be1e6856a8ef7) (w 0x5ac1a549b98412 0x27762ce86388697 0x19424f0c04f0ad5 0x182c1834a0d8c06)) (q (w 0x285e23083fa942b 0x1a50cc60b0615 0x98c1be467f8cfe 0x126c0bd8192943b) (w 0x1efc3d387430d76 0xed4258874f0ea6 0x29bc185417b88fe 0x1d3e37885da8d77))))))))) (q (q (q (q (q (q (q (q (w 0x1d4e16182c10fb5 0x177238ac7170e29 0xdfc3fe47a788c2 0x289e23087c0943f) (w 0x1562515c5410acd 0x1c5c35f4a3584fa 0x194c2e28a248d7f 0x180c2b74a3d8caa)) (q (w 0xe043294a4b8c9e 0x29462fc8617063a 0xf0420580d30e35 0x9a41c5865281a7) (w 0xed4478471b944a 0xa041024a5d918a 0x11344934a5f805e 0x2ae02880aa924f))) (q (q (w 0xbc252fc1d314bd 0xea41f042f183ae 0x12561d5849487c3 0xf2a1e4c3a70791) (w 0x16042d843cb874e 0x16ce2c085b28b63 0x8122dac5810b69 0x74c101420583a6)) (q (w 0x81e0e982068407 0x166a06ac34901a9 0x15e42cc43498af2 0x8460e682108b33) (w 0xf521e0c39f0781 0xe841e943d58742 0x7ae0e581ea87a7 0x16ea1dfc39f077d)))) (q (q (q (w 0x15f429f459b8af6 0x7b60e581ec8a7f 0x26c20f7c1cb03dd 0x4e454b45bb8106) (w 0x97e12f85a694df 0x15922c0c58113f5 0x15d44ea456584ce 0xb1616287288b4f)) (q (w 0x2942224c5710891 0x19ec00347298bda 0x19c633880068cf7 0xa2003c679000d) (w 0x1a6c06440298d0e 0x32634e80c88cf3 0x95a343c6db04ad 0x1b8412b469b8dba))) (q (q (w 0xce6382833884af 0x102a34ec7310815 0x1cdc20546db8e66 0x1b8639c840a8dbb) (w 0x14fa205c73b0815 0x1dcc29f47058eea 0x1cc63d086008a7f 0x1872300c7a30c01)) (q (w 0x1eb430e47338f5e 0x1ae63df86b88c3b 0x32233cc7bf0cf1 0x1ed439840c98f6a) (w 0x1a663cc86988e63 0x1aba014c7990051 0x1dbc35e46af8ede 0xce638b83388d7b))))) (q (q (q (q (w 0x1a72343c7a90d0d 0x1eac338469d8f52 0x1a6e3d5869a8ce3 0x1a8236dc7ab0db5) (w 0x1e9436146a18f4a 0x1b263d286c88d87 0x1a38bc7a50e3d 0x1e2c12b40078f16)) (q (w 0x1b763c586dc84af 0x1c8235bc7630d6d 0x1d8c33d471f8ec6 0x1b863b186e08cf7) (w 0x1a92366c7090d99 0x1c2434a46a58e12 0x104e209801a8d2b 0x6a1d5c3ab0035))) (q (q (w 0x211400d43a7874e 0x1c86457801a8e13 0x6a1cec39d0035 0xeb400d43a98752) (w 0x103e207801a875b 0x6a20cc4190035 0x22a400d473790e2 0x1cee44c801a8e73)) (q (w 0x6a3b1c89d0035 0x22cc00d476f916e 0x1dd6450801a8ee7 0x6a3c5c7ed0035) (w 0x221400d4799914a 0x1e8e3e6801a8f43 0x106a00dc80d0035 0x212420d40198032)))) (q (q (q (w 0x3e007841a8f4b 0x1e9200ac0150835 0x75c06a441b90c6 0x1c260e4870881ab) (w 0xe72390c8610e41 0x7641d6439d908e 0x1c160e88704875b 0x1cda29fc1d10a7d)) (q (w 0x217439c4737907a 0x1cee426873a8e73 0x1dba3b1c8510ec5 0x219c3b9476f90d6) (w 0x1dd642a87748ee7 0x1e623c5c7e50f15 0x21043d0479990b2 0x1e8e3e287a28f43))) (q (q (w 0xb1200dc8050035 0x263417c42c58aee 0xac10247a583c6 0x1e92015c30b0d76) (w 0x15323d2c9931216 0x21417c47a99216 0x1ef43db8a590e5a 0x78c2b9858b0c66)) (q (w 0xe1c09c831c8e5b 0x1eb6381831c8f57 0x156417585a106f9 0x7e450c830f0616) (w 0x146c28f80148f5f 0x1efe143863a8f6b 0xbb418547c58b62 0x162c3d347cd83f2)))))) (q (q (q (q (q (w 0xaac1c747a7858e 0x1fb630f89f30ca6 0x12bc24383d11471 0x1f1431b480d8962) (w 0x21161c3882a8f8b 0xe1c17086ef1269 0x1bcc3be854c9093 0x1cb417c88638bea)) (q (w 0x17e42c581e30ae6 0xd341cd472d8e5a 0xbac019830690e3 0x1c641df45658aca) (w 0x15342a5869d03ca 0x13cc27b845d08aa 0x24342ee85f50c32 0x1c4448589230f2e))) (q (q (w 0x162c2b9839b0e1a 0x297c0c648858586 0x12045004899861e 0x11741fd44818906) (w 0x22861b98aa4913b 0x227c450888511bd 0xbea450c34d11b2 0x22964c98963135a)) (q (w 0xc22454c61f0ca5 0x28e22b2c2eb0aca 0x116c20548af8242 0x31c0b1445588aa) (w 0x58e175834a818f 0xd2e0a883130465 0x175222dc2c30735 0x8ba459c5790af6)))) (q (q (q (w 0x36245bc1cd0396 0x5a417684910282 0x1ac41a541418206 0x1e141a4434b8db2) (w 0x4ac33f43498dc2 0x54c0a880ef01c2 0x484070814c8f0b 0x1ac031867e931b)) (q (w 0xc724d6c98d0f0a 0x27ee09089d585d2 0x532500c5291151 0x176a08fc0e1023e) (w 0x17fc18e4a518b6e 0x2a4e311863a94f7 0xd9e1b382570e0d 0xe72003c0070d45))) (q (q (w 0xfea383c1070232 0x37433d4a978de2 0x8d42a485dc954b 0x1dc22e83fb154f) (w 0x2ab604b80be9553 0xfea557c4f1130d 0xc7a559c077076a 0x26405a4ab7841a)) (q (w 0xa255cc0a30133 0x79403580ef077a 0x18c09281508053 0x2aee21e85d2824b) (w 0x64a457c12b115d 0x162c2a54abd8d7e 0xe7c1d288a7116a 0x15fc31988f6957f))))) (q (q (q (q (w 0x13cc4344ac18af2 0x176c21e85329587 0x22ce45984550816 0x128c21580310795) (w 0x1662562c117031a 0x9c42bc869d0f06 0x1e0e01285528b33 0x290234ec69d0e79)) (q (w 0x153239ec3a1073e 0xa3c18c4ac78afa 0xa4418d4ac98522 0x7340e582309597) (w 0x1e00380fc959b 0x2b3e03580ef02a5 0x20e2568c5290ca5 0x16f42f44ad38a52))) (q (q (w 0x1e0e0f2878295ab 0x1d7407080dd0a0d 0x2b5e39a86dd1472 0x2b6618686070c75) (w 0x152a2ccc4230b31 0xa4c0ca4adb8bfa 0x162431b42938522 0x2b1e2bc8ac695bb)) (q (w 0x2b7e2cb826f0c65 0x1a532ca650c65 0x10dc2994ae18186 0x2b8e01b83a6886f) (w 0x2b7a572c631072d 0xc3256fc59702fe 0x18c5454ae781b6 0x6400a87389517)))) (q (q (q (w 0x1ac11a4ae9801e 0x1145704aeb83ca 0x22dc119815102a6 0x54c33b823495db) (w 0x2bc62de856c95df 0x2bb2571c1d315c5 0x152a576c6b10db2 0x27ca579c5790afa)) (q (w 0x16944b74af58b86 0x196c4ac437186e2 0xac415c86e295ef 0x204c1b98af695f3) (w 0x2bee27984f511be 0x1dd257ec65b06e1 0x236c00c800f002a 0x14cc4f683fa95ff))) (q (q (w 0xe644eb823293db 0x1aac38783969603 0x2c1654881529607 0xfea583c6b102a1) (w 0x9a2584c6ad0e56 0x188c2b585670552 0x18fc31d85a50c06 0x2c2e3588a8a8553)) (q (w 0x28e44d6891d13f5 0x29224d6c7350816 0x292630f84f5131e 0x22e427988c50cca) (w 0x2c3603b821d097e 0x18e2587c5c10ad9 0x18e613489fd0b4a 0x49408f8acf1471))))))) (q (q (q (q (q (q (w 0x4961d783f6823f 0x15a2588c01515c5 0x16f43278b138c06 0x180c2b34b158cbe) (w 0x2c542de801d0c9e 0x137c1cb4b158cbe 0x54448e831889bf 0x1da421b8194962f)) (q (w 0x54435386ab0d72 0x13a43704437824e 0x2acc57c845108ae 0x1ab433a872b0466) (w 0x275c1c94b198aea 0x22d43328a729637 0x8c406d81db09e6 0x1cbc35886d902a6))) (q (q (w 0x13d42ba873d1016 0x2c7e39183d4963b 0x7445668a6b0a9d 0x77c11a4acd8396) (w 0x1c7438f869b15f2 0x2acc1fb845107aa 0x54435686750e56 0xed456683830626)) (q (w 0x2c86106820b0aea 0x20b2591c127162d 0x14a44224b258a52 0x2ca625f8b24964f) (w 0x49c5944b2b870e 0x20aa594cb2b162e 0x14a44194b2b8a52 0x12ec5784b2d870e)))) (q (q (q (w 0x2c345948b2f8412 0x242c5794b29962a 0x290457c87271663 0x19ec39183d50b4e) (w 0x2a2c4c68acf0f0a 0x169e1da8575159a 0x169c3548b311631 0x169e1da8575159a)) (q (w 0x1ab24c6c4e90815 0x1e1433f80950052 0x484095898d0d2a 0x93c12a8383162e) (w 0x15d456684f50b4e 0x14a441a4029876a 0x114422b8028812b 0x2c742ba89ed08be))) (q (q (w 0xa62848b2b076a 0xa4127c3871645 0x114427489ac8053 0x15d41da89ed08ae) (w 0x14a44134255959e 0x54418b82548b4f 0x956590820d039a 0x87c27485990aa5)) (q (w 0x1aac485870f0732 0x169c27982550d52 0x15d459089ed08a2 0x14245958095076a) (w 0x13d45638366812b 0x89410f833509e6 0x64c1cc83970572 0x1aac48586b90e1e))))) (q (q (q (q (w 0x49c0a886a90d4e 0x7341058095070e 0x14242e882f30052 0xae419a8aae8053) (w 0x64c1cc839709d2 0x1aac10586b90e1e 0x10dc0a88b170d4e 0x2cb42948833024e)) (q (w 0xa4475885b114e 0x2c3458a8b290a12 0x25632c896e8053 0x54210fc57714cd) (w 0x95611982258cee 0x22e218bc6591151 0x231219ac077097e 0xd9e1c0831709e6))) (q (q (w 0x292221bc4e91165 0xcd427988c50cb2 0x10da19ac21d00ee 0x1aac3cb89670f0a) (w 0xe6438787110e26 0x12fc45c84f106ce 0x15cc16188971096 0xd9e19a88c3117e)) (q (w 0x2cac1cc81270ead 0x230c1618367164e 0x187c4c74367866a 0x13cc53688fb086f) (w 0x23ea2ccc4f51036 0x1a562798a6d12b2 0x166625f859911a1 0x1e74469858b0bb9)))) (q (q (q (w 0x1e161c0834b062e 0x1b4c4f587971551 0xe62459c70f0e22 0xb0c46588b30f0a) (w 0xd2c1cc478588ba 0x2acc459872f131b 0x23c24d6c45d0586 0x26b41c0831709e6)) (q (w 0x54c24c83fa935b 0x117438786ab13d6 0x29244d683989493 0x87c2cc82c30f0a) (w 0xa41b38335097e 0x166601485988f0b 0x14cc3b887151319 0x166422e898d8586))) (q (q (w 0xd9c10f87850a12 0x195a014c029066a 0x74c1834335888e 0x2404299436783ae) (w 0x46400d459982a2 0x13cc416401b822e 0x6400a87728f0b 0x13cc468490191ea)) (q (w 0x1c2c48d831c935b 0x299e2e589c09493 0x6a37cc4fb0df1 0x299c2b3401b820e) (w 0x1aac5404a678ad6 0x1e163c288389503 0x282014c4c30051 0x114422b84d50d2e)))))) (q (q (q (q (q (w 0x11141fc852d08be 0x14242b68195079a 0x1ae43958b150b7a 0x1ab4104820b041a) (w 0xe1c0a88b170d4e 0x227c297882f024e 0x1942050c07711b2 0xb3c51282690716)) (q (w 0x13ec57642cf85aa 0x27b429983b90ee2 0xb6216ac57500ee 0x237c1b88a9f071a) (w 0xb3c3e9845f05aa 0x149457f81ad055e 0x2c542de85090a56 0x215446d821d05e6))) (q (q (w 0x15d432f80a1113e 0xb562e18a128143 0x24da16cc09b0319 0x28445d45c38b46) (w 0x14bc269849711ae 0x1e72050c0290292 0x237c2c585dd0696 0x294432a46978cb2)) (q (w 0x26341a585090f3a 0x22cc1cc83810d2e 0x28446e845d0586 0x235c45d857500ee) (w 0xe3432840a18052 0xda418446978b8a 0x142458a46b9822e 0xb3e16785e89167)))) (q (q (q (w 0x132446dc4f3118d 0x1834186498d8142 0x263446f49ed94be 0x2bec463498d8052) (w 0x294605080290992 0x132446388a10c75 0x263405086590c3e 0xa452888dd11ae)) (q (w 0x2286093882e8143 0x11441f884390a65 0x29460328150931b 0xc72554c34d15cd) (w 0xf2a557c127070e 0xe1c0ca4acd8852 0xfc444b4195824e 0xe6a567c3a1073e))) (q (q (w 0x144429942bd857a 0x2b9e354814c8a23 0x2bb609383870631 0x159c57dc0690ad1) (w 0x2c660858308961b 0x174a58ec59d0c6d 0x176a590c7550f2e 0x2a5c3d34b238f2e)) (q (w 0x162c5324a9788c2 0x13602689e0964f 0x12c24f0c35b164d 0x118c2ee4b278bee) (w 0x19b438c83c09653 0x16840ff85588783 0x159c00e85689657 0x8242db8568803b))))) (q (q (q (q (w 0x2cc62878532965b 0x1852599c38d0ca5 0x15042ac4b358cca 0x2ce632f8614966f) (w 0x162459dc5410aad 0x29414e80b4967b 0x130c43940a59382 0x2d062a0801c967f)) (q (w 0xc6a3a5c74b0935 0x12ca5a1c1cd039e 0x15043074b45825e 0x1bd4357814c968f) (w 0xd6407486829693 0x2d2e1ad872c8d07 0xd341ad863b1169 0x126c3a68a59122a))) (q (q (w 0x184c3f5889b01e2 0xe7c1d184c5097e 0x13d444d4b4d89ca 0x202c26084bf1146) (w 0x26ce27084e51366 0x263c5a7c4f31169 0x228c44d84f51016 0x220c26084bf0c26)) (q (w 0x7f25a6c4e5169a 0x2d1c5a080d50b82 0x290452988a71162 0x49c0a886ad0e56) (w 0xe840b68171104e 0x13941cf88ad108e 0x13044518b4d09c6 0xe74261889700ee)))) (q (q (q (w 0x5c626287eb1366 0x5c40fec4f51015 0x130425f88a31136 0x1d243958a6882e3) (w 0x3c45a3849b114e 0xe8c1d0888301aa 0x26ce27184e5073e 0x269c529c659169d)) (q (w 0x2c54458845d1366 0x1fac0b8886f09c2 0x228c2618897098a 0x5c625f889b0982) (w 0x26ce1a689151105 0xe741b983271205 0x1dc0b7888310de 0x54440580db01e2))) (q (q (w 0x13cc45a84f51256 0x2d143ac86b1025e 0x18441d083a3112e 0xbb45714903913e) (w 0xf2a5a6c30f0612 0x209a5a8c00b0f9a 0x3a43d5880b02da 0x4bc0a6861105c2)) (q (w 0x2d143ac86b10e06 0x2d4e30883a10746 0x21ba5a6cb4d0945 0x2d56193815100ee) (w 0xb7c4928209048d 0x21bc5a88ae30616 0x1c1c0a8805d00ee 0x2d143ac86b116aa)))))))) (q (q (q (q (q (q (q (w 0x225c30883a10746 0x220c38384a3025e 0x1044481889b16a6 0x14ea383c89f09c6) (w 0xe841f9844f0cc2 0xb7c5574903873e 0x209c1ce81f70616 0x3ac405816d02de)) (q (w 0x226c03b886f029a 0x14e430a416f898e 0x36c36f45399206 0x226c5aa853902de) (w 0x1c0c09784e1098e 0x1d5439587590d62 0x18441d083a3168a 0x131c44d416f9146))) (q (q (w 0x5bc441814d01e2 0x1d6435887071146 0xe8c1d08897168a 0x5be44f812f0c22) (w 0x196431d898f1365 0x13cc27a88b51016 0x1d6452c84c91136 0x5bc26688a3168a)) (q (w 0x184427283a30742 0x1eac413416f913e 0x220c1bb82e102da 0x185419f86110652) (w 0x18dc14387590e06 0x209a29cc4e50c76 0x14e425981391666 0x18ec143833f04d2)))) (q (q (q (w 0x22b442383a10c6e 0x184427084e50746 0x1396265889a89c3 0x1fac27088b509e6) (w 0x13860b8889f02de 0x138229cc6591169 0x226c26788a314a6 0x5c40b787eb0996)) (q (w 0xe8c1d08b4482df 0x265c17d41718c22 0x195415681ae89c3 0x240e5a2889e8e0f) (w 0x24f24d9c4770a75 0xc3a49ec3a30742 0x193a599c32503f2 0x2af43ac4b518b7a))) (q (q (w 0x12de1d183a1096e 0x2af600c800f0739 0x80a5a9c0f505f5 0x15542514b578506) (w 0x1eb63d6875896b3 0xe345adc5cb153d 0xcfc339817716bb 0x196445688470c76)) (q (w 0xcfc31d4b5f8c3e 0x2d7c30f865902ea 0x4e428784b696bf 0xe941cf88fe96c3) (w 0x2d8e32c863a91ff 0x2d9e1a68b658c3e 0x126c3a68a59122a 0x2da61cf83a301e2))))) (q (q (q (q (w 0x1a5a5b5c7150735 0x5bc5af4b6d8c3e 0x187c1c6856296bf 0x199c4c74b6f8cce) (w 0x2dce194861496e3 0x29643c04b758fd6 0x1b7a5bcc2fd16ef 0xca41844b7b81e2)) (q (w 0x2d863088b6096fb 0x57a5bfc4c1113d 0x25125c0c1b9011a 0x26941948377050e) (w 0x24f25c1c33f02d2 0xb843d587011396 0x209c0b983731106 0x5ce19f86111706))) (q (q (w 0x2d940b984c5113d 0xdcc5b4888282e7 0x12fc451889b03fa 0x2a6440541fd8982) (w 0x296448a888306e6 0xd341d081710eb2 0xe5c1c08b5a867f 0x27f4441493d8cb2)) (q (w 0x1ac40a680e9127a 0xd3445688470e2a 0x202c5a28759025e 0x24f630883a30742) (w 0xe1c2638b611145 0x226c49e8169104e 0x5840fe889f067e 0x2d7c5b281730fd6)))) (q (q (q (w 0x13ec405416f82de 0x9120b9c8a3116a 0xe6c10481db055e 0xb841ad8a8905f2) (w 0x54402e8a590e2a 0xe8c5a287590d62 0x7f609786110742 0x91c125829d06d1)) (q (w 0x211c5aa81f7120a 0x7f4441493d915a 0x1dc437893d1533 0x1d64358815100ba) (w 0x225c308812f168a 0x1fac25f84c9113e 0xe8c1d0839d0996 0xe760b78173116a))) (q (q (w 0x4bc2878387096d 0x132c44f87eb0c22 0x5a441388a3097e 0x5bc0b08173073a) (w 0x22d427988a282c3 0x5860b0889b02de 0x6b20b7ca49072d 0x12545a3417385a6)) (q (w 0x12de2678160873b 0xe8c1d084c11205 0x5c407889549207 0x1304263889f1136) (w 0x2de249ec39f0746 0x220a47fc8ff03c6 0x58425b87eb127a 0x1d6403b8b06927b)))))) (q (q (q (q (q (w 0x1334481886f112e 0x4bc3088661134e 0x1fac49e8b7f1207 0x1faa0b0c161096e) (w 0x130426288a30052 0x3c447f4029894a 0xa43f5888305c2 0x2982014c8a7098a)) (q (w 0x1faa25bc39f0742 0x1314441849b01e2 0x23fe1cf83a3134e 0x64c49ec6bd0e01) (w 0x25560938aaf070e 0x269a316c62d0a95 0x15c444b4a498cca 0x29862a088a70986))) (q (q (w 0x2d6e437821715e1 0x15aa5afc4c3112d 0x298645883df14c2 0x85c437857716bd) (w 0x159a530c8b114c2 0x2d862a08b5f8b7a 0x130c44b8575114e 0x29841ef821710de)) (q (w 0x29861ef8a6115e2 0x29264418a491169 0x12fc44d802916b5 0x220a5adc54107be) (w 0x36c07881db1432 0x23fc24d854f0c26 0x21bc39389631216 0x1fac44b8029096e)))) (q (q (q (w 0x12fc26284c31136 0x229c1d2839f0746 0x15044518b5b1162 0xf242ad44b78982) (w 0x13cc0ed88b5028e 0xa403b86d90462 0x2b3c44d87eb0e5e 0x117444b84bf098a)) (q (w 0x13044518b5f1162 0x85c261886f112e 0x298425b856b0412 0x12de0b0800907be) (w 0xa625f80291135 0x80a47fc4f31135 0x24645a24a618b5a 0x1fac2bb807707ee))) (q (q (w 0xe84193832910de 0x2d6e308839f0746 0xe7c1d180f10935 0x202c21b88b496bf) (w 0x226c27a84f316f3 0x1ac40978b5496ff 0xe841d18b450eb2 0x185426688970c22)) (q (w 0x225c5aa86149707 0x2e0c4518b7f0992 0x4bc5a287590d62 0x227c30883a30742) (w 0x14c41f84b5596ea 0x1dfc48b8a3313b6 0xe8450385750eee 0xfc2503c3a5073e))))) (q (q (q (q (w 0x11742bb82c30e9e 0x2d042db85bd1162 0xcac4378a07114e 0x226c44b88a30c2a) (w 0xe8426584d1099e 0x9ac38d474f873e 0x19f4413869b0a12 0x84436387ab0706)) (q (w 0x172c458845d14aa 0x210c45688470b7a 0x1d5439580051156 0x1d64381831d052e) (w 0x18441d083a3168a 0x180c5864005825e 0x228c00286511087 0x226c26484c7112e))) (q (q (w 0x258c18e8b5f0702 0x2a243ac87510e06 0x1d3c3f5812f168a 0xe845aa888305c2) (w 0x22ae44f86110746 0x15c41f88779157d 0x281e1cf83a1114e 0x156c2d681fd0405)) (q (w 0x132c24e87eb0aae 0x2d1c2718495002a 0x15045a085c90c82 0x22c445a845d140e) (w 0x44456865f0cb2 0xbcc455889f0012 0x58425b82f301aa 0x21bc10b894883fb)))) (q (q (q (w 0x15c42bb805d114e 0x1faa24ec3f107e6 0xe8424e49498996 0x252444d449d873e) (w 0x1c9448b84f3168a 0x22c445a845d093a 0x7f4441865f0cb2 0x227c30883a30742)) (q (w 0x58425b88ab0c26 0x1324529889a82c3 0x12dc4558161112e 0x58433088a282c3) (w 0x15620b0c4b71156 0x1cc0a841fd8602 0x12de54c87ea893b 0x2af2455c2e10e61))) (q (q (w 0x16ca4a4c8ad002a 0x15042ad4a078512 0x1386270849a9533 0xbea55ec39f0746) (w 0x26c0c44abf88da 0x28b61af8a2c96ab 0x2dd616384610bb5 0x18525bfc2870b65)) (q (w 0x240c4414b838cc2 0x2d143a8896316be 0x227c30883a10746 0x226c26787eb0982) (w 0x8dc3f54903898e 0x2a225c2c91702e2 0x220c3f582e1000a 0x2d0430a89a70656))))))) (q (q (q (q (w 0x1c945678571114e 0xe8444b845d170a 0x1648188a30746 0x13243f58b7b1135) (w 0x18544d3832b1106 0x220a002c0050742 0x2d7c27a84f316f2 0x240c45184c91136)) (q (w 0x1fac0b8875112c6 0x1d3c4414b7989a2 0x5c43f5861516b6 0x15dc5678725122e) (w 0x21bc5bc889708ba 0x1648188a3000a 0x16dc567c2c30bb5 0xa4519879b1682))) (q (q (w 0x1fac1d0857714aa 0x130c44b845d098a 0x22d2014c9031146 0x3c455e835b16d2) (w 0x21bc4d3888305c2 0x226c26287eb0052 0x16002889f097e 0x23fa014c35b05f1)) (q (w 0x2af648188a30992 0x2d6e0028659116a 0x240c4518a530009 0x13960b887eb09ca) (w 0x150426585e3096d 0x15c402e886f114e 0xfc41f9889b0aee 0x13943aa872b09e6)))) (q (q (q (w 0x22d45ad889708ba 0xe7c45683a10cb2 0x12de00289031146 0x240c45184bf11fd) (w 0xc3a25bc4b7113e 0x51c1e48635006a 0x7e425f855b0ab2 0x12dc29c44e5864e)) (q (w 0x15444534005800a 0x187c04a89dd0b12 0x12de33283a5073e 0x2c340ed860b0619) (w 0x242c44185bd096e 0xcfc3a880db01e2 0x1fac44d81710dbe 0x2af445a84d10992))) (w 0x227c00288b10742 0x33f8986 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,925763),(3,1703885830509216145507382959587332),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,959366236432547868),(14,15973761121),(20,1387177408264028196),(21,68915560935102388437680265),(38,15167725703),(45,7305671843998910709895),(48,169328817643556),(52,1630375),(66,13134568226422339821604),(73,115154169283443240294711316),(74,16980476092),(76,53199119357155448965939336),(80,8412530502476195242009),(82,415998331756530938785947517062),(85,113260906021007),(94,138551150149788),(99,10404368998033204142103),(100,126033542186047456325828627),(104,117111814414470),(105,2150183033198643116711202311913476),(106,12081062043),(143,983009019136208714960434618393),(146,12101951378659562012680),(160,968373436358566035),(163,1139536614974398628),(176,1269827),(177,75564874335441879479607453),(183,531458844917121046),(184,188022327369753),(185,9445818464105129156777),(189,19608161693956502602547372067463077910),(191,13134635782615975370788),(192,1860051520645808150),(202,1288081172555046926),(206,810733703223058484),(212,23689920560),(214,1153054011731583152),(224,725165861937872926),(245,10773132750418941878276),(246,10773348923201055662084),(247,10773348927599370608644),(254,8707894651363075236021),(257,810742502202318980),(258,1026915284316102788),(259,1026919682631049348),(264,1324083581899038726),(269,1008892086827352149),(271,1080989261941514281),(274,163279154626568),(283,17181253785),(295,20892801507336),(298,31433842382079911780335624),(299,14794766160564486242338),(303,77380144857956366622785709),(306,34154847844943360432480276),(329,10551960975468025602070),(339,89464347903039054343880729),(340,77380587593333730560147618),(350,175925887344657),(354,4169450589554852831249),(359,633898146676450617914761142417),(362,633901471333135033585452572876),(364,7564011834922329342097),(376,102266662445202),(379,1387141674136010772),(395,16980361406),(396,170428463366166),(400,170437120409622),(401,1396180759832076326),(410,1126021966526472382),(412,130870721258093759498174490),(415,1646659),(416,72541747719780215866728457),(419,1396180759227973663),(420,2515288693821595319438654726225964),(421,130870057179804107303755784),(435,103366442524835),(436,8633927506343123763357),(440,1153060609002479789),(444,1135011022027194523),(445,89464679944432381115809817),(447,16175079608),(462,75566313316602463133253778),(467,887298196832829572),(468,896305396087570564),(469,950348591616016516),(470,124804368744580),(479,11953868503918762827780),(480,2028429149014349121198275170451460),(484,954875284611965060),(485,1026932878649892996),(489,1468216364308684806),(490,1468220762757849094),(491,15369552038),(496,963883583378350214),(510,6936754982421794029713),(517,15053020595190753755202),(519,923326993851793540),(521,932334193106534532),(522,1076488966285656226),(524,986377388634980484),(525,119860593524899),(539,140754468380829),(548,309521886228262385869476298788),(554,123314603042287727034376258),(557,175929444237353),(566,2810165),(576,2150145892881844370974053398265860),(582,900799093062967305),(586,981902380739747986),(590,1261048029516054545),(599,1540282755446259734),(602,1265563178176659478),(623,563017030878871612),(624,25692699239116721896177684),(626,636377653200402804079133630633),(648,1585320400517718047),(652,10920981438528873611272),(671,222108060508226),(689,1153058958661370015),(690,8412562077158187901096),(704,76171182140342292813521032),(716,3579091732646768853000),(717,201218077605934),(723,122609975451678),(727,2548009),(728,1080994217999302828),(729,1135039063399170220),(730,1135037413527748780),(733,905324691983769735),(737,140754468872397),(753,636377351153428858003856367752),(768,15790962431127678763058),(782,1819522427433730106),(788,1017933926403367090),(790,881451091441421184915596673085),(796,5192923331761462141452026243301538),(801,1134993975838171159),(822,14351864145614343290884),(823,67103463518287554891923598),(824,14499438098204019703812),(825,9335106447525364908189),(826,3481897),(827,2433305),(828,124824616366432827151122451),(829,14942159955973048942596),(830,3579091736498750930966),(831,15089733908562725355524),(832,13171443683126738976776),(833,238718269987692566),(834,1031448573240516772),(835,14352044302795457003554),(836,125909249663140),(837,12654934849062871531528),(838,11843318661460032880688),(839,180871340670984),(842,1080967272178917461),(843,1153058959734988959),(844,3481873),(845,14499618255385133416482),(846,12433582936723997425730),(848,3252501),(850,3350805),(853,3449113),(855,3514649),(856,3547417),(859,3318043),(860,579420320474669516182225436829),(861,828761849185280148),(862,3514655),(863,3547423),(865,3252517),(868,3252519),(870,3350823),(873,3449129),(874,954862085438447668),(876,3547433),(877,14499618272979467206722),(878,14794766178158820032578),(879,391859901523238932),(880,14942340130748496445506),(881,14905446625006743552034),(882,15089914065743839068194),(887,1400652473018236948),(888,3023177),(891,279807698323500494243930439716),(892,138552692973597),(894,3449143),(897,3547447),(898,224307083763778),(899,77379443665485141428658326),(900,80273342496803),(906,3547457),(907,3252551),(909,77379886531457549583270047),(911,3318087),(912,80273342496875),(916,1396256636872384534),(917,3481929),(918,4612194980714644938793),(920,15385134061506068627506),(921,1837536825943212090),(922,14610298737421724516418),(923,756685010740740136),(924,1026900988382969956),(925,900800198816596040),(926,12101519016052501323801),(930,6936696435076882399379),(931,3449173),(933,267426484283635822124312592404),(935,1153005623085391925),(937,131951059410985),(939,176473294159880),(945,954843394345042004),(950,175925887311889),(951,1134987379439861884),(953,1080944183911415920),(954,963850593599782998),(956,2924873),(957,59155838735741777352989303377482260548),(958,3481957),(961,107598382910851807147368453),(962,1135023664933904414),(965,684627416702812184),(971,3481969),(972,1008886589873487968),(975,15237560108916392214578),(976,810728206269186100),(977,657604719426961424),(978,126034354072493372836585513),(979,111225787599528250736975889),(980,15385071003414905503780),(981,1396180761509773343),(982,1544799547535278102),(983,623994626029900987564490457236),(985,130856783405215),(986,1053966022829768839),(991,1153060609606918317),(994,9445872513900076630220),(998,8449437547607555735699),(999,841868142126996347231526092820),(1014,1153060607727452318),(1030,65969876167093161302309371872576454660),(1040,711649014467035166),(1044,7822108621017824526366),(1057,2056430),(1058,109961766567999),(1060,391846156487090196),(1073,11400641839687277518884),(1080,21476384816),(1090,309519165886913842518499491881),(1100,564557484216872355952596328596),(1102,99136086640987943144554504),(1104,963857187447447575),(1106,15384967400829514850324),(1108,140754468716734),(1109,15385134061506068627509),(1111,14647012050794166018052),(1113,16174030943),(1115,1333122667527872547),(1133,963886876879233110),(1148,1139543212849496240),(1150,21475328031),(1152,8855419053362740494448),(1153,1843267),(1154,6936804533563372576901),(1155,12618104422856248696854),(1156,6383316631413488566420),(1157,3416421),(1158,14020088513050473963580),(1159,3468379737509561810952),(1160,12618009843414641926169),(1161,11363577188362316300313),(1162,1387155418501259289),(1163,3383639),(1164,2810185),(1165,3383607),(1166,2547993),(1167,4353710853711087190036),(1168,4353814441452198109206),(1169,3416445),(1170,3210102802481169088534),(1171,131401304367238),(1172,15973376166),(1173,153937466564628),(1174,2810137),(1175,292182262238213492790557589521),(1176,1540282755446104086),(1177,1396180759832076310),(1178,1396163717401845791),(1179,17181941996),(1180,270242367599198228),(1181,11474406286437630132246),(1182,2547999),(1183,1540278907021344799),(1184,11363464594523139842073),(1185,1387154318519672857),(1186,2072812),(1187,129754452688948),(1188,119860593524803),(1189,98961684234292),(1190,10268344392),(1191,5637734424),(1192,10268442696),(1193,6443040792),(1194,4353854967250298290201),(1195,563017030878797872),(1196,17181941948),(1197,10920981453922841731110),(1198,1715904446934171684),(1199,881445952805698026144964837385),(1200,2548021),(1201,3416405),(1202,16980492510),(1203,3514721),(1204,176478126587984),(1205,2629941),(1206,101715093651496),(1207,140754468831420),(1208,2810177),(1209,16980385980),(1210,2629943),(1211,13134568226422340083780),(1212,689132662241525788),(1213,98966314745908),(1214,6896653167013176954001666823831620),(1215,2531609),(1216,1153060609002873020),(1217,20871364656),(1218,8855126288044705611828),(1219,2150158270771006118241827568320546),(1220,846777897163399315),(1221,270242367599198216),(1222,106397573658627413702680644),(1223,1153060609606459549),(1224,21476401200),(1225,3416373),(1226,279256165802983460),(1227,2793781),(1228,25692699239112873404039188),(1229,3136315825087020564500),(1230,10268360776),(1231,2924885),(1232,257522057164249056065618214932),(1233,3514709),(1234,2072760),(1235,17181352105),(1236,101166412488840),(1237,140754468438125),(1238,1080980467190988897),(1239,15167963207),(1240,828759099801927815),(1241,9445818456959444320401),(1242,20871364668),(1243,37783433354932895502188564),(1244,15167184935),(1245,1135024760351801373),(1246,138548733771862),(1247,34088081997846),(1248,95668787273862),(1249,954864831465685016),(1250,141297445634072),(1251,109413085282471),(1252,170975736021012),(1253,3514711),(1254,2810167),(1255,2531625),(1256,118207701319704),(1257,175929444237329),(1258,1396180759831822355),(1259,2629929),(1260,27917778992),(1261,1540282755446382662),(1262,9445872513900143747260),(1263,1927609365695995929),(1264,940942028867029693286547226677),(1265,169328817643540),(1266,209460992057364),(1267,175930249445405),(1268,3449175),(1269,3449161),(1270,68916557090809215412502669),(1271,31435650401713008532832264),(1272,7379400237759766667285),(1273,140754468847838),(1274,5608458756888971116553),(1275,1139534965237235890),(1276,76171182126845240645615812),(1277,1396180759831846931),(1278,9335106447525834768546),(1279,3023145),(1280,1153060607257723039),(1281,1585329197751713865),(1282,702645113142911000),(1283,1135039063399170189),(1284,954846692275658776),(1285,169333179719700),(1286,140753462124734),(1287,279256165802983444),(1288,1153054011731607725),(1289,633901471333153051283839123660),(1290,1022420481855627428),(1291,99136086640974748669059080),(1292,1022418282630906004),(1293,86871686938654),(1294,1135011021691650204),(1295,1013411081429581848),(1296,1400671166997774358),(1297,1031448573777313925),(1298,138000387637410),(1299,5608458778881888428056),(1300,1544799546729873430),(1301,15973785798),(1302,1711436586065731629),(1303,14020088513050473570349),(1304,725166955677581328),(1305,3514697),(1306,1031448571361468580),(1307,810733700538114069),(1308,14647012050793696116740),(1309,633901471333153051283838861484),(1310,9445818455308029493410),(1311,1261048030589820948),(1312,99135643779503741924089881),(1313,67102393593621030745907350),(1314,1261030437330010129),(1315,8412616116498780954676),(1316,1085460427250884660),(1317,1153052361390342310),(1318,169876224376840),(1319,8633913990596103823522),(1320,1261048029516054535),(1322,99136086609449551411879961),(1323,1387155418031357977),(1324,3547445),(1325,1261054626854281224),(1326,9298185943824139460677),(1327,125355601207437),(1328,71637304344289428509073540),(1329,14610298719827390726178),(1330,940942028867007175288410374204),(1331,124258102870150),(1332,99136086627470547662479430),(1333,2924841),(1334,17247993968),(1335,170430141087775),(1336,1130506872711053460),(1337,9445872475961824616596),(1338,153940822007828),(1339,120410617405597),(1340,1387155418031349785),(1341,1396180761241436182),(1342,34155733401264832295149588),(1343,900799097895395409),(1344,18858098736),(1345,1139536614974136484),(1346,2793753),(1347,1265558230038773780),(1348,3210102802481370415129),(1349,153934379556871),(1350,1711436586065690677),(1351,1134992876326625365),(1352,2629913),(1353,140754468438203),(1354,279249566853939220),(1355,309519165813126853029655617544),(1356,15369535652),(1357,1261048030589820950),(1358,153940822007830),(1359,140754468847806),(1360,1265540635704983572),(1361,1261048029516038149),(1362,1002751380351690879196421210116),(1363,61150491679154695724429164440912732168),(1364,815249400095285269),(1365,12618104419006816870422),(1366,62870636594536924620849285),(1367,1396180759026589721),(1368,1261037034399662085),(1369,812120101569144593535388164121),(1370,89464237222577360865640456),(1371,11437512777946494058503),(1372,435807185773826451725500874887),(1373,111225344855152483168288847),(1375,1544767661094092820),(1376,208924121587772),(1377,138544975355939),(1378,564565040962561218607280554141),(1379,1603340298196131876),(1380,170427591024662),(1381,11437512777947031134246),(1382,1067478469435760772),(1383,13577312605488242360361),(1384,1153058957990281375),(1385,1135029716073283614),(1386,140753663295664),(1387,168797668089339633959954334239659242078212),(1388,9445872479811256221844),(1389,13134568226422339960883),(1390,140754468946029),(1391,940942028866989159237143601188),(1392,1703885830509216145508482672541700),(1393,108312969494662),(1394,175930249945150),(1395,228700096479252),(1396,8634103167071704154212),(1397,89464348029139843910148101),(1398,170426852696089),(1399,31433842382078812268691464),(1400,16174858406),(1401,1603340298196131908),(1402,1153060609002815695),(1403,16980517052),(1404,14905446625006944854050),(1405,15973761223),(1406,139104395632813),(1407,981902380337037398),(1408,3837202016899514548232),(1409,18858098748),(1410,176473294143496),(1411,238045945315336),(1412,10367538587771379154952),(1413,238047019081735),(1414,1949922),(1415,132504440135846),(1416,70730204155725630730969234),(1417,16846274726),(1418,16175054945),(1419,279244069295800328),(1420,6936804533563976556697),(1421,163281637965872),(1422,1153060609606951141),(1423,1837515932202229766),(1424,12654975401803033411664),(1425,15680241429891131244592),(1426,1004420928631373854),(1427,12618126954048994861078),(1428,111225344855152483302244369),(1429,1085493419445756077),(1430,15167512615),(1431,132506118184999),(1432,1585320400987488287),(1433,8449455562006065258644),(1434,16980517048),(1435,15839568036),(1436,1974456),(1437,15839568068),(1438,15369535597),(1439,118208774864936),(1440,15973785697),(1441,170432221659171),(1442,12618104419007622332441),(1443,137454323122354),(1444,169876224393236),(1445,563012082606710825),(1446,64383048373767858728108166),(1447,138544975355971),(1448,140754267545822),(1449,11363577188362316300317),(1450,7564011834922329391249),(1451,1067452079008948356),(1452,8744788132365077880980),(1454,140754468331679),(1455,1531270607046877209),(1456,16175112390),(1457,16980590780),(1458,2072764),(1459,2072637),(1461,29058629680),(1462,1153060609002430623),(1463,139103321841823),(1464,1139548159779184797),(1465,17181352089),(1466,13577312605488242302993),(1467,2924853),(1470,846776247694598292),(1471,1135039063399170237),(1472,55616823417926319323906193),(1473,1843384)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1562894,get4 s1562894 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1562894 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x131444f865f0e9d 0xca444180051162 0x14458865f0c2a 0x11cc04d80be896f) (w 0x28f429585251292 0x28c416b82451212 0x174039880b0f96 0x54406d80e9104e)) (q (w 0x8241c0814d155e 0x220c1708a89063a 0xe8c42383a1134e 0x14458865f02c2) (w 0x1d643588703025e 0x12dc3f5861102e2 0x2d020b0c33f112e 0x1cf445384738b7a))) (q (q (w 0x1d54395816110de 0x1fac00288b102e2 0x228c19f8897096e 0x2a140a741619206) (w 0x14e60788b5f02e3 0x18d630f837313b9 0x1445884730141 0x1fac48188a302c2)) (q (w 0x169c58a4473896e 0x220c29c81270b4f 0x22c425f889b08e6 0x227c48188a3000a) (w 0xcfc44b807702c2 0x2922239c4b70fd6 0x227a29cc4f316be 0x54a39ec161097e)))) (q (q (q (w 0x14e43a686b101e2 0x12dc3f5873d1136 0x1445889031146 0x269a3a7c47310de) (w 0x1d3c44188278cbe 0x14458847310de 0x269c3328b4e8e9f 0x82457685a6914f)) (q (w 0x220c52b81db048a 0x1cc3e582d7114e 0x1c0c52c874f00ba 0x1cf444d85390e9a) (w 0x58444f847310de 0xcfc44b84b70fd6 0x240c45180051162 0x58632d8b6c800b))) (q (q (w 0x155a19fc217048d 0x1824239c55b16ae 0x14e61c08394896f 0x187c2ce865b0c6d) (w 0x1cf656e854a8b4f 0x1d3e0fc81010615 0x80a3e5c51f15e9 0x12842ad42818502)) (q (w 0x226e1ad83968fd7 0xb52453c0f11255 0xb56331840d08d2 0x1d8a234c931063d) (w 0x233c00a800f0032 0x58e1c58162915b 0x233e080810f0ec5 0x16e1ef80a300b5))))) (q (q (q (q (w 0x179a47fc09b0309 0x18fc33985c1059a 0x242626b840a9207 0xdc10149498846) (w 0x15642ab827f1463 0x16744c086370c06 0x3dc33f4a498cca 0x19645684a5381ca)) (q (w 0x1e2a544c61f071a 0x1fec00780150032 0x1844498831c8ff7 0x2af648b891b025e) (w 0x18dc143833b04d1 0x3c4804ad18c76 0xb4412248f591ea 0x7b20f9c08703e6))) (q (q (w 0x19ec361813b156e 0x1c6a480c6e314c6 0x194c1c6836907fa 0x200c3e1881f036a) (w 0x3ac03885090a1e 0x5340a8890701b6 0x1cc435789cb0c2e 0x4bc18f86fb0e02)) (q (w 0x213c429847f0c22 0x1324261861310ae 0xc9c3f1883b099a 0x7240e781cd0652) (w 0x134a3e1c1d110be 0x125c25281490cc2 0x72c0e7802895eb 0x1c044e58906969f)))) (q (q (q (w 0x184449a813916af 0x2243e6870896b7 0x13cc42747098102 0x2c0e581814c8f9b) (w 0x54a5afc3b50a9d 0xb0c45b4b6980e2 0x2de62ce8b3696db 0x216a5bdc60d0615)) (q (w 0x15dc2ba88651302 0x1854193883b1096 0x216a5c2c4cd0cce 0x15dc2ba886516f2) (w 0x2e1418084cd1096 0x199c30a83271076 0x200c52d884e970b 0x1abc30f8b71098e))) (q (q (w 0x72c0e682310dae 0x1854193883b170a 0x200e33384cf0fc6 0x200c03b84cd1095) (w 0x1f8c30a83271076 0xc7a401c667099e 0x7fc5414a5b825e 0x14a42e5871b170b)) (q (w 0x212c03b824f103e 0x28426185411682 0x217c0e481cd10a6 0x20ec30a83290fc6) (w 0x93e4018857134e 0x54403b87c31095 0x4bc18f87010d5e 0xca43f1824f0c22)))))) (q (q (q (q (q (w 0x20ec0e781cd0c2a 0x16f454f424f934e 0x16e03f805a8f87 0x12f6307855f0979) (w 0x1f32127c659049d 0x157e1278869097e 0x176a401c61110a6 0x13143f14b8793fe)) (q (w 0xb0c5c388b69713 0x215a45bc57708ba 0x184442988030982 0x2e1e59c88649007) (w 0x215a5c5c4290791 0x213a2afc4c10abe 0x133c3f184c715ea 0x157c4298615099a))) (q (q (w 0x73c23f873095eb 0x16f44324b8d83a2 0x185c116864f0586 0x212c5c6850900ee) (w 0x131c266884f120e 0xc9c41d81cb0cc2 0x272c37f86750df6 0x1f8c097831f0e02)) (q (w 0x2bd42af88530652 0x8b60e781cd1006 0x1b4257aca5b0fc5 0x72c5b6858b0f52) (w 0x1ea6127886903a2 0x13cc42784cb15e9 0x214c40181cf039a 0x1c0c11688570abe)))) (q (q (q (w 0x7442c5854d0f02 0x2bd612788690396 0x296e0e781cd14b5 0x8b442b824f1585) (w 0x185450c85e29587 0x5340a880db00ba 0x217c52d87010d5e 0x7e41938803049e)) (q (w 0x2e362af8853025e 0x2b0c42784cb0fc6 0x212a561caf510b6 0x1f8c22e8af589a2) (w 0x246c3ce8a5b0bb6 0xb0c5b686cf0db2 0x215c561883b1006 0x2db62af8853045a))) (q (q (w 0x16dc5a087a910b5 0x215c561883b16da 0x56c38447a9845a 0x2e342a085e30fc6) (w 0x20ec42d8327134e 0x93c42f85770ae2 0x13243e6415b8f52 0x21a40ad884b0e13)) (q (w 0x56e1168857049e 0x215c127870910d1 0x56c5c3422d845a 0x209c41d424f8652) (w 0x1c04357815100ee 0x93c3f1812f14b6 0x56c432822d1096 0x56e401855f10a6))))) (q (q (q (q (w 0x1602116c215161d 0x93e2ac855b0852 0x15a42afc44707c1 0x20fc4c98b4e8e13) (w 0x1bec52d47a982b6 0x132c42747cd8f52 0x158a3e6c7cd0fc6 0x185c27988570cc2)) (q (w 0x207c1c086ed0f3e 0x7341a38323169e 0x56c41f81d1039e 0x2c320e8c7cd08fe) (w 0x1ea437d43478b7a 0x258452d41d183a2 0x56c41f81cb14ae 0x10b414485b08f53))) (q (q (w 0x21942db88b68f9b 0x2d0c1c087c30ca2 0x212e1a6863a9007 0x1bec4c9885b85f2) (w 0x20fc0e581cf1006 0x133c42b480382b6 0x187c3d487e31006 0x1f8c57a81d110d2)) (q (w 0x1f8c195883b0f52 0x21a432c86150f52 0x187c42d47a983a2 0x73c52d86fb1326) (w 0x21a40ad883f0396 0x213c26587e303a2 0x74443486590f52 0x73e20f85068397)))) (q (q (q (w 0x20fa0e5c6110395 0x214a0adc15b14f2 0x2b420e8c1cb097e 0x207c5008a890c3e) (w 0x217c0e481cd15da 0x21a432c81cb10a6 0x131442b87e309e6 0x213c0e588530982)) (q (w 0x726376891b03a2 0x7240e8815b109d 0x56e0e588531712 0x1c120e4c3a50a7d) (w 0x10b450341cb874a 0x74632d87c2839b 0x18d21d2c111119d 0x50c02d45078cb6))) (q (q (w 0x14fe0e188fe80b7 0x1d3a31ac5791291 0x18443d54705864a 0x1e9e2b887a68e9f) (w 0xb523d4c6111689 0x15d455942d5882e 0xd262bc8348882f 0x2a5a3d5c26d15bd)) (q (w 0x184423447c38ae2 0xbb6176870488d3 0x13a4382c4f10815 0x56c0738aa48fc7) (w 0x2b643028b589007 0x45c1b9863b0c7e 0x20ee00c8b10903f 0x8fc20285e90b8e))))))) (q (q (q (q (q (q (w 0x10a410285b10796 0x128c1848269006e 0x188c31081d30506 0x18fc2c386050c0e) (w 0x45c1b9898f15b2 0x12344fa87ee806f 0x12363e6818c847f 0x7a417e45878c7e)) (q (w 0xf060ad83c08b8f 0x26ca3e6c65d13e5 0x6dc0bb483f8cc6 0x8140c5818d0016) (w 0x18844c7484f94be 0x215e20285e490a7 0x11a648d891708d1 0x56c24d8a530fc5))) (q (q (w 0xbf45bb854e90b7 0x534496890690bf 0x21a6097814e90cb 0x28f245bc8ed15d1) (w 0x27cc2e2828715a2 0x18dc2d188b70a36 0x217447687cb12e6 0xc9458c47cb8c3e)) (q (w 0x23b609184b0919f 0x145e36d87610a2d 0x152a3b0c9190f51 0x23fe2fd83b30b1a) (w 0x6bc0d881b302e9 0x4cc174831e82eb 0x252614c859a925b 0x56c336869f01f1)))) (q (q (q (w 0x276c21983f881f3 0xf2c2514961879e 0x27d62e5856c9367 0x195a503c6410c1d) (w 0x7e44704a3d8b96 0x29e60bf890c94b7 0x230a20ac5830829 0x14ea54bc46308be)) (q (w 0xa642ed4aa588de 0x9c41a4428f851e 0x12c2138c5d30bb6 0xf4a559c1290a26) (w 0x1c541ca4ac38e46 0x244e171891295bf 0x2ba6238846b001d 0x542576c6090945))) (q (q (w 0x107c2994af58252 0x19b60ad866c961f 0x1202338c15b0ce1 0x56c33f448182b6) (w 0x28e60ad8a388cff 0x1b8a33dc15b0cf5 0x56c37246e382b6 0x298e0ad8a628dcb)) (q (w 0x1a6a343c15b0d0d 0x56c12b469b82b6 0x20360ad880c84af 0x2be24c3c15b130d) (w 0x56c08f4af982b6 0x2b5e0ad8ad6823f 0x2b82003c15b000d 0x56c4574ae182b6))))) (q (q (q (q (w 0x294e0ad8a52915f 0x2ce20adc15b1201 0x132c3f94901865a 0xecc2a54b11897e) (w 0x13143f84b19930e 0x19944684b43918e 0x132c4684b4591a6 0x8425acc7fd169f)) (q (w 0x1d725b6c67b0d96 0x1b8a0e7c1cf0dba 0x2c445a14b778cf6 0x2e1e0788a0e9687) (w 0x117e462845f0fb9 0x62a5c4ca530815 0x2c019802f02ee 0x1ec33686908067))) (q (q (w 0x7b433d86c480f7 0x7b622e85da82ef 0x1a46308812f10c9 0x543cc4b8d81d6) (w 0x23964728019001e 0x2be25c7c67f0815 0xe5c1cd8b918706 0x2e561e783f09727)) (q (w 0x6640c64b9788a2 0x78c17e41998316 0x1ff451387ee9733 0xa24143818c944f) (w 0x293e0ea8a4e9737 0x1a042a54b9d8ada 0xbec01181768d03 0x4a4432417785f2)))) (q (q (q (w 0x9641318376973f 0x85c1ef856a86ef 0x3e606180f89743 0x2e8e286850b0e69) (w 0xe1c18e897511f9 0x2d4e1ac8b5292eb 0xc725d2c3b1171d 0x2e9e1708611025e)) (q (w 0x8d2027c04f07c1 0x1c5c1e94ba983c6 0x3c40a74bab8e6a 0x2ebe358814e975b) (w 0xbe25d8c4d7130d 0x78c1708235139e 0x2ece0978468939f 0x1562561c67f1585))) (q (q (w 0x17fc3d44bb583b6 0x28c42ab4bb7863e 0x4240af4a318ab2 0x2eee09984b09773) (w 0x4402b805302e9 0x154028817480af 0xd3418641758022 0x29ee53d87a8977b)) (q (w 0x15325dfc385130d 0xdf213bc27304ee 0xc1e183830b0216 0x1e3a5e0c0770469) (w 0xbd41cd4bc38dca 0x26d64da8ba6978b 0x160e2c285831619 0xfc22c2c0f11149)))))) (q (q (q (q (q (w 0x2f1e2a587798ef2 0x8125e4c3e50ba5 0x16344c340338066 0x2a4457a458d8b1e) (w 0x2c141cd4bcb8732 0x2f360f182f8960b 0x275e1cd89d70469 0xbea5e7c3b50935)) (q (w 0xb8c17c4bd1869a 0x960128ae085c7 0x229607883b51149 0x30e01180c316ed) (w 0x2b860ef82b90469 0x153a34ec69d08cd 0xfea5e9c1e5077a 0xfea5eac4570842))) (q (q (w 0x83451c4bd780ee 0xb0c1ca4bd994c6 0x14cc275845497b7 0x48c096867e97bb) (w 0x186c1aa863297bf 0xd7c15f839497c3 0x2f96278898697c7 0x2eda5f3c3d11471)) (q (w 0x2ede0978041007e 0x154a5f4c0490cfd 0x1a6c3634beb83d6 0x2245dc4bed8422) (w 0x4e4498874e9773 0x28e25f8c50f17df 0x83433d4bf38276 0x81e103824497eb)))) (q (q (q (w 0x2fde031812d029d 0xf4c02080490465 0x10f421985da97f3 0x2ff609d867e97f7) (w 0x29ca5ffc65d1151 0x1d742824a738cd2 0x148441f475d8dba 0x19fc277840a9803)) (q (w 0x30162cb86329807 0x18ca603c0490461 0x174c4794c098c36 0x187630e879e9817) (w 0x10e401083e901a5 0x241c26b84b3029e 0xfa623f849b0842 0xbda606c3cf0815))) (q (q (w 0x3012607c35703ce 0x197421b4c0586be 0x1fd43ef87ff1823 0xd4c6044c138fd2) (w 0xedc1e78b8e982b 0x15fc2be879e982f 0x10c421d85d29833 0xf3c37081c89837)) (q (w 0x3074370861c983b 0xacc531461d879e 0x13bc39a4c1d8576 0xd541714c1f89fa) (w 0x136419b873285c7 0x13661898394866f 0x1cce1d883d1182d 0x102c259813714a5))))) (q (q (q (q (w 0x39423f83b10e66 0x6ee0dd88009843 0x8c2603c041180d 0x301c2598045007a) (w 0x14e61a68538807b 0x12ca017c02f0501 0x135c28242818266 0x301e2de85688a0b)) (q (w 0x19c1fb4c238a82 0x180c2ab4c2587a2 0x30a62e587cc984f 0x224a4eac13313a9) (w 0x80a615c88f1846 0x5f41cb4c2d8b56 0x9a62c1826882fb 0x28ea2f1c5830bc5))) (q (q (w 0x160c3394a3b8b06 0xda62c183688ce7 0x284a4fcc58313f1 0x160c4fe4a138b06) (w 0x1c6e2c1871a93fb 0x52007c583001d 0x160c00c40158b06 0x1ed62c187b48033)) (q (w 0x18e2154c5830551 0x160c35c46398b06 0xb3e2c182ce8d73 0x240a568c58315a1) (w 0x160c57449038b06 0x20ee2c1883a95d3 0x293a5cec5831739 0xb9c3cf45838b06)))) (q (q (q (w 0x217461188668f3f 0xacc2ee4a4f83aa 0x1e7a159c5d30b36 0x3c3d0479f8c36) (w 0x30c616185dc985f 0x145a619c3850dc5 0x1dba1c4c9870712 0x10cc1f84c358032)) (q (w 0x546174c378872 0x16842ac4c398032 0x6439b4c3b83ea 0x1a5c38d4c3d801e) (w 0x31061c68268987f 0x310e3f080f11049 0x72a622c5f905f1 0x2fa42594c478dca))) (q (q (w 0xe1c09c8a6f13aa 0x30d25f4c5170816 0xe5261ac00f002a 0x312617c817704da) (w 0x312e1a783570dc5 0x31363fa80f11119 0x22a4627c5cb15a1 0x187c3f287cd8f9a)) (q (w 0xf442594c518cba 0x34e30e80d298a7 0x187628a851317d1 0x31560eb81d30615) (w 0x224a383c38d0e0d 0x1fa262bc7fd01e2 0x28de51b87df01ea 0x316644780f10fed)))))))) (q (q (q (q (q (q (q (w 0x1c6a51ec38d1479 0x4ec6294c5b8e0e 0x7040dd881498bb 0x9a404f87fa8377) (w 0x6340c3816b02da 0x187c51e85c90ce6 0x162c2a941c18fca 0x31860fc8a9898bf)) (q (w 0x1974631c67312b1 0x17e02f815098cb 0x145c633c1290299 0x31a627e84f309ae) (w 0x3fe07f81090f31 0x31ae16682d304d1 0x18fa09bc13718a5 0x27f431d4c5384fe))) (q (q (w 0x1026213840898db 0x31be292852b11c9 0x31c61ab81e705f1 0xc8a639cc2918c9) (w 0x25262cd8949070a 0xb4e2de82d30bcd 0x84261ec0151879 0x24b44ea8c75852e)) (q (w 0x31e6311826898ef 0x19fa5d2c3b71749 0xfa263dc0e101de 0x57a63ec49b076a) (w 0x31fe06d80f50376 0x3dc640ca39183d 0x2b0a641c49b01ca 0x113c2994c859836)))) (q (q (q (w 0x322613d8242990f 0x153a384c7090ad5 0x1fd2645c8f114ba 0x1f82646c81501d6) (w 0x1d72647c80101d6 0x1cc3e14c918842 0x9fc64447c3876a 0x324e333863a9913)) (q (w 0x2a0a64ac04f0491 0x17042b44c9783ea 0x326e0b8849a9933 0x58e1348a2502c5) (w 0x85451e85cb1625 0x126c542892a9627 0x1e5c3aa4c9d88fe 0x10f459087a8993f))) (q (q (w 0x10ce28b84390866 0x245c55e84fd0c39 0x2c0c38580ef1236 0xe1c097847f11fa) (w 0xb3410982488c3b 0x18dc213853a8427 0x187c32e85210f8a 0x1abc4e583e89643)) (q (w 0x328637d870112c6 0x9a255cc07f1571 0x172c5864ca38b56 0xda4653ca19194b) (w 0x42c62a8ca9861e 0x23416582489957 0xda43d387d5042a 0x2ce4473810b18aa))))) (q (q (q (q (w 0xbac6528268811b 0x1e4c04683090c16 0x2ce44738c5f1216 0x13cc1da810b18aa) (w 0x32b627988bc811b 0x32ac0ed81f1011a 0x20419f408d899e 0x234279821a995f)) (q (w 0x2043b7408d899e 0xbac46740898112 0x1de210dc36904d2 0x14f44fa8c8b079a) (w 0x7c410d8ca5042a 0x23ec22e8ca903b6 0x2314435810b1672 0x2a3c474854314ba))) (q (q (w 0x236267808d11d2 0x156c2ac84290b65 0x1de64708b390437 0x32ac0fc84f311c1) (w 0xdf2467c08d099e 0xc2c2ac82eb050e 0xdf60fc8b331432 0xdf4645c501102d)) (q (w 0x32c65c585589957 0x133c2798caf0f31 0x233c6558101021e 0x7e46454101811a) (w 0x40604688cf0202 0x233e0858369061d 0xdf4087833f0edd 0x92c123829d119e)))) (q (q (q (w 0x23c40fc82ed0112 0x236046810110d6 0x232080ca391745 0x1c543ce408d89a2) (w 0x1dec4cf897c821f 0x2364d2808c853b 0x90a176cadb0639 0x2f1a1bec2150596)) (q (w 0x134a3bdc45d0b16 0x23425284971706 0x267e63d840a92fb 0x1d6256dc0491585) (w 0x1944cf4baf975e 0xfdc27e84ef08a6 0xdcc14e499f87e2 0x322e0758c9c853b))) (q (q (w 0x156c2ac80351715 0x2e2e266897c806b 0x1ffa655c083067d 0x2e2c3fa8caf89e6) (w 0x19644d34cb3811a 0x9a2659ccb3196b 0xc2418782eb03e2 0x1ea265cc369196f)) (q (w 0x15341e68777122e 0x172c0ed853d173a 0x9641318ca9194a 0x11fc06d8c8d1972) (w 0x2ce4473858b10b2 0x2ae61688ab89977 0x2c4c65ec5090d21 0x20c265fc85906d2)))))) (q (q (q (q (q (w 0x18441a68cbf0c3a 0x1bda30ec501102a 0x15b40ed853d0b6e 0xf6c19f82af0ad6) (w 0x1e6404182170b76 0x205430e89051312 0x239c2c58cbb0a02 0x1447488e11672)) (q (w 0x25f45c584f3067f 0x2daa2ddccb3011a 0x9241a68759055e 0xf3420183090f52) (w 0x85465289f50c16 0x31542dd881d1972 0x25f423f80db01d6 0x40c3b745bb9966))) (q (q (w 0x2c4c01c8cb90226 0x207443583e31756 0x13cc41c84f509e2 0x1424287850d0a16) (w 0x142dd86910dbe 0x2344be8b8b067e 0xf343d4408d9966 0xeec211874a867f)) (q (w 0x23665a808c8847 0x31842ddc4070bc5 0x2344be89a70a82 0x134384408d996a) (w 0x2345c1888c8c3b 0x236046889509e6 0xe6237bc4f31119 0x2e5c3f1497d821e)))) (q (q (q (w 0x2364d2808c96d7 0x2faa5c5cc7b08a9 0x2db25f5c35f0c62 0xc9c0464cb3851e) (w 0xf3c3b08c369977 0x2a0654081508ec3 0xe6265fc073058e 0x173c32b4cc1856e)) (q (w 0x31741e8868a8b9f 0x1a2c3d44cc38c22 0x31ec20583cf0d17 0xe5a662c47f1986) (w 0x2af4385877717d6 0x19ec20586c50ec2 0x11fc662806518f6 0x3bc07084ef09fa))) (q (q (w 0x13344434beb8932 0x1fa44468beb198f 0x874002808d12da 0x245c5f44beb9976) (w 0x1a9c21c83bd1236 0x53436f8691193a 0x11fc27e84ef17d6 0x1fa40978611000a)) (q (w 0x223c046821d12da 0x21046394be99976 0x2c240a84beb912a 0x21042848c729613) (w 0x28dc639c88d112a 0x874046896d1976 0x1c0c2c482ec9993 0x2af43ac89470eee))))) (q (q (q (q (w 0xbb60978611120e 0x25b43f484991992 0x2fa4447821d011a 0x17f42114cc99976) (w 0x1d84381875d063a 0x322c176874d09ae 0x184423f83b50f9e 0x3324663888f025e)) (q (w 0x8744b687e9000a 0x32ec4468be9011a 0x174c64f890685db 0x16f4449858b0866) (w 0x20240db853b089e 0x11fc27e850109de 0x1484330812f0c22 0x22542db888d104a))) (q (q (w 0x198429083170caa 0xbb41c08387104a 0x25b43f48005111e 0x32ec446808d043a) (w 0x2b2413782c885db 0x1c0c1cc8397133e 0x2af43ac870b0e4a 0x1bac1e787610f52)) (q (w 0x19463d867b0816 0x3bc24c8cc500e6 0x13f4097847f01c2 0x245c19f442389de) (w 0x11fc24d874307ae 0xfbc6598c2a867f 0x1ac43cb814f00ca 0x1ccc3d487590eaa)))) (q (q (q (w 0x4bc23f833f076e 0x27ec18c82090a86 0x4bc30884231942 0x223466384ef0a86) (w 0x108e1e489f8867f 0x10ce600847115d2 0x145c24c83cf0dbd 0x1f24039892f1612)) (q (w 0x189422788870866 0x6dc29d84cd0c06 0x209433085630a42 0x202419f8381070e) (w 0x18ac27e850109de 0x4bc308847f092e 0xbb4639833f911a 0x32ec3f48a37000a))) (q (q (w 0x10ce10e808d12da 0x19cc47e8b6f1049 0x2af43858973069a 0x22344208a370866) (w 0x1fa4176833f112a 0x874002808d12da 0x313c4b244339976 0x1424375c61f062e)) (q (w 0xcfc44a86671082 0x1d86446896d0fd2 0x16ac2908b6f0e35 0x1d845cf8947104a) (w 0x199c30888410866 0x1fa4176833f112a 0x874002808d12da 0x158a219ccbb111a))))))) (q (q (q (q (q (q (w 0xe041c388250c3e 0xcfc44a86670866 0x8744b687e9000a 0x32ec176888d011a) (w 0x8241e683d685db 0x10ce652871a867f 0xc643d4804916d9 0x3bc385891b122e)) (q (w 0x2c0c1cb828d01c2 0x187c31d834d0ce6 0x13d444a88090c26 0x2104002847f09e6) (w 0x25b43f4812f05da 0x23665d821d011a 0x1d8631d85cb0ce5 0x202432c861f153e))) (q (q (w 0x210427984f5112a 0xbb40468381125f 0xbac134408d9976 0xa76085829c85db) (w 0x25b613485831931 0x28e452981e91335 0x13bc27e8c1f0816 0xf440728c02933f)) (q (w 0x1e5c259849b1836 0x1edc3dc89170e8e 0x112448681e90f62 0x11fc2c584fd076a) (w 0x306c1e88c028893 0x242c48b87930966 0x152c07280f70eee 0x13f422485f50e96)))) (q (q (q (w 0x11262c5847f076a 0x12cc4838c1b18d1 0x1bd448b87970d5e 0x1d1e17d86ed0de6) (w 0x12407280f71909 0x1e5c18f82fb0966 0x1ee43818a59122e 0x11fc48687bd0f62)) (q (w 0xe223dbc2e10b16 0x12cc48383851836 0x245c3c9831d18e2 0x1ddc485870314b2) (w 0x11fc2a584fd0f02 0x18642fa82e10b16 0x2ba61ad84490f6e 0x12cc4838c1b0a2d))) (q (q (w 0x1bb437989170f2e 0xeec24c884905f6 0x11243db861915d2 0xb842c5835b08fe) (w 0xf3c5198a688893 0x152c4cf877f08a6 0x1ede2c5847f076a 0x2ba63de86b10299)) (q (w 0x2ba454685f90e8d 0x234078835b08fe 0x28d41224747825e 0xf445c74a3583ea) (w 0x241c1e7851695d3 0x1bb448b8be98966 0x11fc17d84fd09de 0x1c2c09b8c489807))))) (q (q (q (q (w 0x1c0448d89931396 0x1d3c1c380e50df6 0x306e170847f1092 0x10f43498b7500f1) (w 0x2e9433889db12c2 0x268c24d83b7182e 0x1e648b872b0f2e 0x2fea349c47f17d1)) (q (w 0x1e6c0bb89db057e 0x1c945198a59122e 0x114c1e783f10e5e 0x87452984990816) (w 0x1bd21f8c08d05c2 0xbec37686f300f2 0x11fc27e84ef07e2 0x234170835b043a))) (q (q (w 0x1abc4d183e880f3 0xfa637686f5122e 0x2b6a1f8c12f122a 0x12cc483831f0872) (w 0x1844224496188fe 0x18ca56dc8e111ce 0x248c39882f90a8a 0x1c9c53445459326)) (q (w 0x267c2a28453079e 0x11fc3db83b50bea 0x254c170861106b6 0x2b6c09985458276) (w 0x1404688e111ce 0x198432f84f30292 0x1ef448688e68f6f 0x17b417d8a590cbe)))) (q (q (q (w 0x10e463445f38be6 0x245c35789070f52 0x24544cfc6ed0dea 0x1fd42f98adb825e) (w 0x11fc62688a311c2 0x2341ad866105e6 0x27ba2f9c4f30f6e 0x1f8c22f805d079e)) (q (w 0x36c5298b8102be 0x117e1f188b5011a 0xf44661803f1249 0x2e5c48c89068f6f) (w 0x294c51c87e31746 0x228e27880e501ee 0xc745cb8383177d 0x1d240f387030e56))) (q (q (w 0x228c24d899b0e9a 0xed43db84f109d2 0x22d4451c47f05c2 0x19f248cc11d011a) (w 0x23124f7c3cd08c6 0x23c448c8ba589a2 0x3dc080845e9233 0x117e27888b5011a)) (q (w 0x7a4395867f16d5 0x117c24d899b0e92 0x190c099813b0366 0x13d440e88b51146) (w 0x2e941da847f011a 0x23c433088e91232 0x117e308832b0be6 0xe144c98c0f130d)))))) (q (q (q (q (q (w 0x108421c88a38706 0x1b7c34889210d52 0x22d409788a7193a 0x23407884e911e2) (w 0x17cc474845f0ffe 0x92a22fc6110cc2 0x7ec2ac877904fa 0x4fc09e87990a82)) (q (w 0x22f40ab8c1b1062 0xd6c10e832b09a2 0x17ce04686110a86 0x31343fa83e905f5) (w 0x150c179811d0be6 0x1844002835b08be 0x17ce046866105c2 0x1c9448b8c5d00f1))) (q (q (w 0x1f5402e846107f2 0x1e645c0815f0182 0x20c40a4847f01fe 0x184460d81bb1772) (w 0x140440a821d06b6 0x4cc03c40ff811a 0x20463f8c0308c3 0x306c0a482e10072)) (q (w 0x874046835b0c22 0x3041e880788103 0x2ee4040879901fe 0x239c45e8c1b0376) (w 0x524195865f09a2 0x18441ad8543043a 0x1e60468501102a 0x1fd417d812f07d1)))) (q (q (q (w 0xb842f98079189a 0x150c33082f30c22 0x14046835b08be 0x2b8c20789f880f3) (w 0xe72040c13f027a 0x6ac06a816d02d2 0x82418f40ff8366 0x1e62798078873b)) (q (w 0x143c2f9c38716b5 0x2043bcc8390e4b 0x55c2a0824f03f6 0x206195886b0cbe) (w 0x1914320864701fd 0xbcc25284971682 0x117c04084f5103a 0x198447487251072))) (q (q (w 0x34a040c079011a 0x295c1c184f1004e 0xfa4490850d0d4e 0x229c64e86df09d2) (w 0x1ffc078812f10ca 0x22d430882e10102 0x117c2a1807911d2 0x9e330808d08fe)) (q (w 0x1e627e84ef130d 0x2062e983af1679 0x320a069c79716e9 0x258c4e58c21026e) (w 0x1bec38085150a26 0x21241c3893516b6 0x290a07fc35b08fe 0x8ec2f441378716))))) (q (q (q (q (w 0x1cc1638b0482af 0x61c1428184849f 0x5b42708c3f01b6 0x1fdc3fd83b50c4a) (w 0x148455287e505aa 0x1cac5ca840a850b 0x1edc227875514a6 0x13bc24c853b0d26)) (q (w 0x1844297847f09fa 0xf345b0445f85c2 0x168416946938966 0x2afa169c7070e36) (w 0xb4c08e869308be 0x1f94002818f050a 0x1f7c1ad82e10c22 0x133c23f808d0a02))) (q (q (w 0x14bc4a98521004e 0x13841da83e8831f 0xb840978285922a 0x3c4002847f0c22) (w 0xd6c3088ada85a7 0x234078800508fe 0x3c423f828488bf 0xa1609782e10c22)) (q (w 0x1fba0c7c45f031d 0x1f8430880ff099a 0x63c267808d000a 0x2124266882a8b43) (w 0x1a4e1ad82d301e2 0x16823ccc53d068d 0x63e046818f0d26 0x6dc3f080ff12a5)))) (q (q (q (w 0x1430885010fbe 0x63c267852f011a 0xf3c5d8418f88be 0x1b7c34883850762) (w 0xd5c1a78921193a 0x22d426688c5050a 0x1ffc097861101e2 0xb843a743b1899e)) (q (w 0x2340c783b088bf 0x14bc2a28448831f 0x15621d8c611000a 0x329438d81f51736) (w 0x1f8429081b70a82 0xec43fb895301fe 0x14bc01380db01ca 0x18443f287fd000a))) (q (q (w 0x3fe04685010fbe 0xed46018c5d08c1 0xbec376891712a6 0xb8407f884909c2) (w 0xd6c26787fd0c22 0x14297808d08fe 0x27343a740ff831e 0x133c3ff43b1927e)) (q (w 0x230a07fc0ff0893 0x162c3a34461899a 0xd6c00282d308c2 0x3c41f842d3811a) (w 0xd6c00282d307e3 0x267a169c611011a 0x1186097861108fe 0x63e07f818f05a5))))))))) (q (q (q (q (q (q (q (q (w 0xb4e07883b51939 0x14122a2c3871241 0x3274348875f0842 0x32845d383850dca) (w 0xb4c1ac8357069e 0x4bc26688c5050a 0x3c40c788b50c22 0x3fe046852f01fe)) (q (w 0x13cc0c7c2370fe9 0x118448a4285804e 0x2341ad828501e2 0x1ffa142c00501fe) (w 0xa140138461846e 0x14162878b9e804f 0xeec21c850b1145 0x1b7c34889210d52))) (q (q (w 0x184409788a7193a 0x9c04680f1116a 0x168607f828511d2 0xd5c1a7838517c9) (w 0xfc449084390a16 0x184409786df0d22 0x22d401380f10b42 0x23407f828511d2)) (q (w 0x3fe3648ba2804f 0xa160e981d50485 0x2e5c53483d110b5 0x143c5ab874e8b43) (w 0x1d1e16383988d27 0xe52349c1390d25 0xb2c134468d8d1a 0x1eb4483475f85a2)))) (q (q (q (w 0x118c4b487468f5b 0x1ede22a85328e8f 0x216e37182b70bb9 0x228e1c1838516ed) (w 0x2ca248cca530fc5 0xe0c619493f858e 0x27362d5896e933f 0x1c1c09b867304d2)) (q (w 0x290e14686e48e0f 0x16a41e18c270c6d 0x2a9621c8c9094d3 0x229a55fc0f10d21) (w 0x229e1708b5312fe 0x264c37283571229 0x1aa43f18383070a 0x53456dc50d1242))) (q (q (w 0x2ca632c8026960b 0x8b611686730551 0x1294154c3e309a5 0x242c39e4b3d8a5e) (w 0x2d5e339863a8e7b 0x313451b87e518c9 0x1f8428485f296b7 0x31345ad8b6f1852)) (q (w 0xd344244b5b85e6 0x3144290863b0fc2 0x187c11b8b5b0fea 0x2dae19589a4846f) (w 0x2dde29585c912c9 0x1f845c0cb5d16ad 0xcac3f28b958fbe 0x1a4c27a861f0c2a))))) (q (q (q (q (w 0x18440138b29046e 0x2d5a5cfc08d05c2 0x1f9430f8bb18d2e 0x2efe3f28c629773) (w 0x14942958a690ff5 0x29a65df838d062e 0x3c400286111609 0x1ea2582c12f157e)) (q (w 0x272c24d84d7154a 0x2e9c37d870112c6 0x142458288a90702 0x2e7c0788abf114e) (w 0x18ac046847f000a 0xf22013cb29004e 0x2a640a387090012 0x295c18f81db0412))) (q (q (w 0x28a651484b0954b 0x2ca63f384cf10f1 0x2e7e0f183b51331 0x2efe10683d11249) (w 0x2e7a5f2c075142d 0x22a25cfc9a10bfa 0x112e30f86510896 0x241a2afc55f14cd)) (q (w 0xed45cf4baf975e 0x5c43e74b9f83c6 0x150c443812f00ee 0x27f44e6871a82e3) (w 0x29c24e6c8a9071a 0xed43a54a7194be 0x2fa6301863a8e97 0x2a92601c97f029d)))) (q (q (q (w 0x129424b8ca107d2 0x184417080f10a82 0x4ec1068a2887d3 0x155c616855a954b) (w 0x15602a856a981f 0x15a2048c0911351 0x5439d49a98b96 0x224260bc019001e)) (q (w 0xfc44474c1b9156 0x2e7a1f8c00511d6 0x160c4d44c218aea 0xcb430a49a984d2) (w 0x9a2615c4d1184f 0x742e085bf0836 0x169430186210c46 0x16941344c2d8b46))) (q (q (w 0x30fe0a4832c9867 0x2d742d2838b04d1 0x20ac624c09503a2 0x254c30882e10d26) (w 0x21344438615187e 0x10042f44c3f9856 0x169413d85e68803 0x2544349882a8b4b)) (q (w 0xcb41c6861105c2 0x7442d2833b04d2 0x30fc443884d0b7a 0x30ae3328c2b0c2a) (w 0x80a61fc32d1349 0x9e42ac4c4f8012 0x2ec44194c639462 0x187c27a8725102e)))))) (q (q (q (q (q (w 0x199423f8c2110ba 0x1994616863a9763 0x3102616c66512de 0x29640304c418716) (w 0x78c1da85530f02 0x58441945538aea 0x217440b87250ce6 0x309433f87e298d3)) (q (w 0x1e942bc8727172e 0x142ba83b50aa6 0x31a42a9c0e501ee 0x30b45d880f5069a) (w 0x15d42a98b9e972f 0xf345e3455388fe 0x179c578844f0b12 0x9a414f82a511f2))) (q (q (w 0x74429e85a50676 0x169633283470b7a 0x223c523857515ee 0x30ac1f18b971082) (w 0x2e7e2678c26972f 0x21642d24bb18cca 0x2e5c57b8bb1076a 0x1f2a5d8cc2b0aea)) (q (w 0x2e5c5d888e10cca 0x2e5e267832c8f97 0x29243e54bb186fe 0x20f43328c488f97) (w 0x19ca5e3c7251046 0x201c41e8bc702c2 0x2f1e392882309ea 0x21b45e38bb110f1)))) (q (q (q (w 0x162404a47cb8f96 0x2f1e1a689e29763 0x14b40d0819b0309 0x206a0d0ca9f12ca) (w 0x30ae4738c2789ea 0xb6a616c4f5102d 0xa8605f80b70542 0x82c4ad85af0645)) (q (w 0x1d4401e42db870a 0x1344196403d8da2 0x188c6514c49934a 0x31ce0a48c3e98d3) (w 0xb843498b5d1055 0x18ec40786730c22 0x3124426861f09ea 0x312463989529893))) (q (q (w 0x16a431b4c498cb2 0x31ce1e68a668c6f 0x31fe30f884b0735 0x31244d2897b0659) (w 0x3126031815092f7 0x18dc383852511e9 0x1c9427a88371036 0x26940ae81590b92)) (q (w 0x56630f88671682 0x308424b88ef167a 0x2f1c31d415d88fe 0x1772383c79d14b2) (w 0x15dc30f870715ba 0x157a383c45d0586 0x1c1c0ae47258012 0x25641a6855282bb))))) (q (q (q (q (w 0x56662b815911de 0x154e2c38b5d0ce5 0x16dc04a8539153d 0x17742ed85398b12) (w 0x1dc43b587150f2e 0x11742bb85878a66 0x5660ae81590586 0x1c6c40d837512b1)) (q (w 0x20dc18b838d09ea 0x576287850910ce 0x16dc1c0897d159d 0x15dc2848965062e) (w 0x5640ae845d0586 0x2cc45c0882282b3 0x16820aec61f107a 0x117423f8571076a))) (q (q (w 0x1da44f5876712c6 0x21ec3b08b4086eb 0x20f443e815d06ea 0x13d4403861f10de) (w 0x5660ac887f08ba 0x239a0aec32d1705 0x20ca1bac159173e 0x324c5b7834d1092)) (q (w 0x168642e861f18ca 0x1c1e2b18b6f15a1 0x205c1ac88491066 0x187c470885d0b42) (w 0x12da2d0c47f1842 0x75c0068b470792 0x172c30f863716ae 0x175a25bc541161a)))) (q (q (q (w 0x2cec256858907ca 0x1bcc1d789170f2e 0xb845a984e10dda 0x11fc40a83590c22) (w 0x2c342db84b7172e 0x125c2d085410c2a 0xf96161857707c6 0x2a7c41883811269)) (q (w 0x1e942e58b5d0df6 0xed44ac834d0ce6 0x2d6a270c8e110b2 0x138607884e1099e) (w 0x168651b84cf1029 0x1682270c0f509c2 0xf9407a84e1096e 0x15dc0ac83e3092e))) (q (q (w 0x2174568437586ea 0x2e5c42c8ad087cb 0x25942e583170c3e 0x5641ba85090c2a) (w 0x18ec634863e86eb 0x212441144b78ce6 0x31946498b6f069a 0x1f32270c61f107a)) (q (w 0x229c40345a18a12 0x1f9a270c87909c2 0x21e427085d7899e 0x175a270c37502b2) (w 0xdd443c84e101e2 0xf24607415982b2 0x16ac6298a8286eb 0x129424b84d289c3))))))) (q (q (q (q (q (q (w 0x137626e81648b57 0x30c20acc65902b1 0x1c543cb8acf0a72 0x1964161874d0e92) (w 0x175e2a187ce8a73 0x14cc2848991062d 0x1e743cd871512ce 0xb0c5a085b7159e)) (q (w 0x15dc29c87cf0ec3 0x14542c6476988ba 0xb9c10585130e96 0x1d3c53789070bfa) (w 0x184459088250272 0x2f943f487c9038a 0x1c0c48b872b02e2 0x175c3a687430e92))) (q (q (w 0xf8c23f8543076a 0x224c2bb88831122 0x1ed41f04171911a 0x8242d4831707ae) (w 0x172c132894715a2 0x133c58687e90b92 0x22340b8888f0a82 0xf8c31584a50ed2)) (q (w 0x21b444982c31082 0x25ec0ac86590c3e 0x172c0d041718f96 0x1034208842d0ce6) (w 0x251c31d87c51012 0x18ac252876109ea 0x196430f85771082 0x686449845d0a5e)))) (q (q (q (w 0xe040e2cabd0d4d 0x20942848a9f15ea 0x31945b78c290b96 0x21043f48a3700ee) (w 0x17f439e42658cb2 0xed448387ad0ea2 0x133c132458d8c22 0x5c406d81a1111a)) (q (w 0x25ec3e5815910da 0x5c609b826882b3 0xbe20d0c9690735 0x1b641bd426583ba) (w 0x35c27184948baf 0x138e09d8bbe81af 0x23fa19bc62f066d 0x1844496473d8ae2))) (q (q (w 0x1d860de8c008e97 0x12023b4c61113a9 0x121455944818746 0xe7e1cf83c08f5b) (w 0x2b0a07cc00501f1 0xda40b143c18742 0x1f2e3088c5c82c7 0x32da3e6cc551971)) (q (w 0xe845d5486f86ce 0x1cce1d0873291ff 0x2eda2a2c1270a89 0xc63b492d8c22) (w 0x26463088a2892f7 0x2a924eac65b1771 0x18440ad4a298c22 0x2586002896082b7))))) (q (q (q (q (w 0xf2c20382130b61 0xd9c17582690852 0x2d340048283040a 0x18f430684a30aaa) (w 0x45c18783090c0e 0x207c01b420586e6 0x84e0da8ab8806f 0x1a4a1b3c61112f5)) (q (w 0x196453445558c22 0x183630889608b63 0x2bc221bc659086d 0x27f4152829f0802) (w 0x74426981d916ca 0xca432c85bd068e 0x129424b8c2b0803 0x14245c64693886e))) (q (q (w 0x230c40787ef16a2 0xca421b8693099a 0x1a4e32c861f134a 0x207e1a6812f1271) (w 0x207e40f84f50fbd 0x27f428485cb12c9 0x20543fa8859171a 0xca421b8b65103e)) (q (w 0x258632c86150586 0x168630f85a11719 0x203c2d084cf0fdd 0x25842668b71109a) (w 0x1a4e30f86590d26 0x196430f8a4f18d9 0x25ee4fe897292c3 0x22a4527cb5d15a1)))) (q (q (q (w 0x1a4428285091046 0x187c32c88790fce 0x20f426684d10c22 0x21a2282c69310e6) (w 0x2dc4269469380ee 0x206a434c3e3092e 0x14245a888670b42 0x187c03b812f175e)) (q (w 0x16944b945a18c22 0x1fdc3fe83b50aea 0x21a42d585a10fca 0x196430f83e3094a) (w 0x2d744fe89588b43 0x1c0c48b8bf1106e 0xed424d874d0e86 0x133c477886711ce))) (q (q (w 0x11fc2d08329166a 0xed464545a18cb2 0x207c47088150fea 0xf922d2c2c316ca) (w 0x258c4548c29179e 0x1a4c5d786a90a12 0x187c23f8077025e 0x16321f2c6110cb2)) (q (w 0x14843f083870272 0xf9462887f70a12 0x196430f84370b4a 0x30b21f2c5a10aee) (w 0x11fc22e8539179e 0x14245f745398aee 0x27f45ae87ed1062 0x1c0c48b8b6506d6)))))) (q (q (q (q (q (w 0x21645e7874d0e86 0x133c21b853911c2 0x196423f85a107ca 0x1ea419f837a87cb) (w 0x1a9c35689170cea 0x1f944bd433f8d26 0x134c4b082c3067e 0x269458683290b96)) (q (w 0x125c1f285430a82 0x14141f1847f094a 0x142455e87e6867f 0x7445a883290702) (w 0xf9632c861f1672 0xa7459484f5100d 0x15c449587e70652 0x1d0c35883e510fe))) (q (q (w 0x11fc1da8bcf0e9a 0x25ec269429d8cb2 0x269458683290b96 0x20f414e887b0a82) (w 0x125c28283e3067e 0xc8214ec159094a 0x142435388a91236 0xc860978691029a)) (q (w 0xcfe27a898f0fbd 0x14163fb84cf11c1 0x277229cc4310781 0x1d722c6c59d03fa) (w 0x12447f45a189ae 0x143436f88910642 0x2c12190c6910a16 0x13c419082e11832)))) (q (q (q (w 0x184423f814d0d4e 0x2c4c5684321825e 0x187c28488311152 0x223442c8abf0a8a) (w 0x196414e83210c22 0x19642aa8b948643 0x1fd417084f50c3e 0xc842d2c7e90fca)) (q (w 0x3192190c29d0656 0x203c41585ab96de 0x221c42688a70a8a 0x14bc4a98611099a) (w 0x30ca190c9a50642 0x19cc31d863f0c46 0xa7465a83208ebb 0x125c29784d28643))) (q (q (w 0x238240fc149094a 0x9a169c88d05a6 0x1df43d483ed15e6 0x326c3a18749122e) (w 0x4bc23f83b5179e 0xfc41a6897287db 0xfa2169c61105a6 0x14097888d11c6)) (q (w 0xf8c1f443f1903e 0xfa61f68005025e 0x32945688cbd062d 0x187c1f488410a82) (w 0x207c16983f10cce 0x20621f4c3e307da 0x151445388350b56 0xfc41f488611122))))) (q (q (q (q (w 0x184440f83ed05a6 0x15c401342d387c6 0x134c297823687d3 0x129424b87e90cb2) (w 0xb4c5b583e3046f 0x54a169c29d0642 0x32d4169432180e6 0x604353429d853a)) (q (w 0xfb65e1859a85a7 0x6aa1f8c3850dc9 0xc441cc45ab82da 0x19d4389860d0466) (w 0x1ab4357891b122e 0x18c09781510d4e 0x1d943db431198f6 0x11fc258891709d2))) (q (q (w 0x207c28687e2903f 0x38407785730622 0xc46161812f0c22 0x207c3ac8b0b18f5) (w 0x4bc308847f0962 0x1c1663d8704903f 0x312a434c0711501 0x229e16d895b17ea)) (q (w 0x125c25284011669 0x1f9407588048803 0x187c097833e92b3 0xc4440d49618cb2) (w 0x140758819102e 0x196430f833e8623 0xed422e8b0894d3 0x205c40d80770ae2)))) (q (q (q (w 0x258453480eb0622 0x215a188c401086e 0x18e42ae84d30b8a 0x141c1b5830112b2) (w 0x125c2ce89dd1672 0x323a200c6590c3e 0x1964284850f139a 0x207c40d450792b2)) (q (w 0x141c19f80eb1032 0xc442008005086e 0x56430f829d094a 0x27f45b243118cb2) (w 0x15920b0c82b02c2 0xa0c187433f86d6 0x31544fe826912de 0x5645b983108803))) (q (q (w 0x263c40343118cb2 0x187c14e87e701d6 0x2dcc188865902b2 0x173a188c1590cb2) (w 0xe62283c52b071a 0xe1c09c893112e2 0x32322aec5550a1e 0x4e40bd4565886e)) (q (w 0x20c4284838102f7 0x172c5ae89650ca2 0x10dc4a88401102a 0x18442b28329067e) (w 0x187c14e80db11c2 0xcfe0ac83110cb2 0x10062a085c91619 0x3234429863711ca)))))))) (q (q (q (q (q (q (q (w 0xcfc5b986590c3e 0xc4432c829d02b2 0x188c141884e8623 0xdcc429863f15b2) (w 0x27c43f7433f96e2 0x1f9c07588068acb 0x2b4414f85e88b8b 0x2d440e885bd0a6a)) (q (w 0x31b22e7c61f0cce 0x18e630f866716de 0x1abc1a687130725 0x323c1c38af50c76) (w 0x1dc40d82c30c72 0x2dc44ac866701d6 0xe1c0bd43938c3e 0x31442848521191e))) (q (q (w 0x173c1c985051826 0x2564179852f0c56 0x1594308861f16e2 0x2dc426785c5099a) (w 0x172c4bd43938c3e 0x2dc44ac8541161a 0x56426783930c3e 0x18f20acc311053a)) (q (w 0xdcc246818d14e2 0x1bfa188c33f0cd2 0x21043ae433f8f2e 0x28dc34b89d501e2) (w 0x1c2a1c9c61f053a 0x154a246c399157a 0x542282c48d0fca 0x246c48b86ab125a)))) (q (q (q (w 0x1716385870f0acb 0x4bc1cc88910e0a 0x142c4b281c101e2 0x36c28285090a1a) (w 0x1f020e0cc4d146e 0xf02282c747091a 0x4bc3d483190092 0x173e3b4847f01de)) (q (w 0xc5c2e787e515a1 0x245c28285090a1a 0x6d41cc870b1236 0x187c51b8b5d0382) (w 0xe4c0028c4d18ae 0x6d42a941c1853a 0x154e42087c90a0b 0x3c43f285050f81))) (q (q (w 0x28dc06d82c70aa6 0x3c4497450598ae 0x154c3f28b808aa7 0xe4c28281c10702) (w 0xa746268a370c3e 0x125c25282a90cb2 0x21045ae84b68383 0x196414e80f1146e)) (q (w 0x134c14e8a370b62 0x70624b84a50382 0x28e435984db02cd 0x2bd45378193007e) (w 0x1d6435387030d7e 0x15542588abd05ce 0x5e423f8611070e 0x3bc626850f146e))))) (q (q (q (q (w 0x704621812901c2 0x169414e80f11106 0x2faa0c9c4cd02cf 0xb342e088f90a6a) (w 0x31642b88c570eba 0x2344208a370c56 0x59c33381591122 0xa740788193110e)) (q (w 0x1ed400c8c2e8327 0x1fb42d4851f0a36 0x199c315894716de 0x21040c984b704c6) (w 0x28dc0b3866701e2 0x133411b4193853a 0x2dac0c9816702b2 0x5660ac8cb502b2))) (q (q (w 0x59e635825f1351 0x64e4fe8a9304d1 0x7060ea81d9180d 0x5400c800f0759) (w 0x22e426388bc846f 0xa76263888c84bf 0x48c154cb4905f9 0x12d40a6412385ca)) (q (w 0xe4e26688c885cb 0xe4a092c3cd0249 0x11d42f443938992 0x187c3df8936896b) (w 0x136e1a78af8896f 0x141604b81150319 0x9a22a9c4390781 0x2b440e84555853e)))) (q (q (q (w 0x15040fd8a228b4b 0xd441ae86e28b63 0x121439e873486a3 0x1c1a1aec4b1101a) (w 0x1d122e7c61f0cba 0x2f445b24639820a 0xf4421083f28c7b 0x261c36484570422)) (q (w 0xfce285850d14c6 0xd5c17b826d0735 0x24b41f9880c88af 0x298c36482110002) (w 0xfce09780050c22 0x18f232ec5091405 0x1aa44c9863d85c2 0xe1c4da46bf9256))) (q (q (w 0xb9c13783f28e0f 0x184418e83191606 0x2b24356872b122e 0x4bc0a686a71236) (w 0x22a432e889287e7 0x252c1f9838103a2 0x1c4c3b8865918fe 0x22340a686af0d62)) (q (w 0x1afc4448891098e 0x30fc0ac812f043a 0xe4e1c988bc87e7 0x298c33d86c906cd) (w 0x56426387f08cbb 0xc5c52787e08d7f 0x187c3f285090a1e 0x16943fe47458cb2)))))) (q (q (q (q (q (w 0x1f845ae853308ba 0x1bd448d89670e9e 0x18f430f87e50dda 0x13243f787e905c2) (w 0x1d140ac87f10cb2 0xfce1f986bf0fea 0x208a2d2c04f0ad9 0x641d3463d8ea6)) (q (w 0xf1c1e2841b002a 0x106e1d78aec878f 0xfec1fc83b315d1 0x1941e8890e8d7f) (w 0x1efe02083c08f6b 0x63404b81690ec5 0x4b46244097830e 0x1f2609687b4830f))) (q (q (w 0x7760f181dd02b5 0x10fc1e5800901a1 0x168c2ce88f915da 0x8d2068c2cd1932) (w 0x19d438982cd978a 0xb0c0a886ad0d5e 0x230c2b988be8797 0x854068443f843e)) (q (w 0x17042648903045a 0x34619686650eba 0x772116c57717ad 0x2e020eec00505c2) (w 0x15dc1e5481f8c3e 0x14343df43cb80ee 0xb323dfc4b10966 0x14ca166c7150db2)))) (q (q (q (w 0x1cbc3b88a550956 0x117416183cb059a 0x2cd2166c57700ee 0x216440f40d181a2) (w 0x2db423443cb902a 0x1ed429983850eca 0x1c6c1a68509136a 0x4bc30f84b70c76)) (q (w 0x206c407845d059a 0x37c07680e9100a 0x1c22234cb5d000a 0x201600981d503b2) (w 0x13242528469103e 0x3a426386590796 0x7440e08ad08797 0x196430f8b5d0796))) (q (q (w 0x1dc43818aae8797 0x203c40d845d0a66 0x11a630888010a1e 0x1c0462586bd0525) (w 0xe0449a848d136a 0x1ed433d846903a2 0x2004407850f05c2 0x4bc0028819102a)) (q (w 0x11a638388308527 0x14b620684110a59 0x2d5c2c180130e11 0x2d0430a85cb065a) (w 0xdb425b84c90a82 0x1af630f86590c76 0x1af43e281c101a1 0xdb43f684690a5a))))) (q (q (q (q (w 0xf2c149863b069a 0x131c30f86590992 0x3b407480db094a 0x2e02149c3f301be) (w 0xdb632c861f10a2 0xf2e4b9834d0e0d 0xb840ac874f1059 0x1041f5853888d3)) (q (w 0x259c0a889110a66 0x11a438086af1396 0x4a41e588c90a1e 0xa4c408836d105a) (w 0x37c07680e902b2 0x1a5c568412987e6 0x187c420865b03a2 0xdb62b885d28527))) (q (q (w 0x1dac2d48797111e 0x14942db85331872 0x162438d8a9f0a12 0x18ac4a384b715a2) (w 0x224c22e861f1082 0x221c5bb829316ba 0x23f2149c6590992 0x196430f863b069a)) (q (w 0x117429987710e2a 0x209428784c9110e 0x2224263888d0526 0x5f21e5c12902b2) (w 0x34455e88090e16 0xf2c44981d10702 0x223414988250a1e 0x4a44448841098e)))) (q (q (q (w 0x5f61f980db02b2 0x3ea149c4850961 0xf2e002866d0d3e 0x1fda234c4871775) (w 0xb0c0d04539878e 0x14b43f6465b88ba 0x1af413187c50d2f 0x196430f881f16ae)) (q (w 0x28e409d880c8d3f 0xe0c1c282bf14c6 0x1c5448b83970736 0x38c29987710eca) (w 0x212c34f87df01e6 0x1fe43f28005094a 0x1fa43a286110c3e 0x131c3fa87fd08ba))) (q (q (w 0x196426487ef07e6 0x38e0be81590fe2 0x34431d837715a1 0x187c3f280e303a2) (w 0x1fc41f980db0cb2 0x1f1a068c17d02b2 0x2da071c2c3058e 0x4ec55b40b78146)) (q (w 0x5f61708bcc81e7 0xb8409c8a210e9d 0xfce0978a4486ef 0x1a7e48d891717e1) (w 0x255235ec48b0c1d 0xe3a062c2e9018a 0xbc2383c25904ba 0x1ed630784a3019a))))))) (q (q (q (q (w 0xfe2427c6a902a1 0xb84341468f8d1e 0xf1c3108b1c8d07 0x16745a08b3b0b7e) (w 0x22a61ce856a90af 0x2bb2481c2a50325 0x24dc57b8acd0606 0x2bc422283e10012)) (q (w 0xd1c0e888571206 0x2bf42528b151672 0xc0e26584c90fca 0x24dc25180091599) (w 0x2bc406d844507c2 0x18243538903029a 0x2c541a381d107ca 0x4bc2648afd094a))) (q (q (w 0xe044598abc87cb 0x1dc0a886a703a2 0x26ca1f2c12f07ca 0x36c22283e10012) (w 0x1a9c481814d0ada 0x7442de869f0c12 0xf940b08b15068e 0x132457e85c3094a)) (q (w 0x169c18181c1025e 0xc0e28d8b5082c3 0x15d40f283b90a9d 0x13c004820687cb) (w 0x1bbc5d3420787c2 0x2af43538af48b87 0x240e55086928ddf 0x2604524860303f9)))) (q (q (w 0x7f62ce8b1d166a 0x16763a9823f0469 0x7161c381c518cd 0x246c48b83cd14f5) (w 0x54410486a70ada 0x24be0978611162e 0x6ba498c3710325 0xd445c9493580a6)) (w 0xe141588398926f 0xe8c25642b1926e 0x11a41e543a18742 0x747))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,67),(3,207993875794555023565875363844),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,959366236432547868),(14,15973761121),(18,207994783005536658841307095046),(19,761166618121920597),(20,1387177408264028196),(21,68915560935102388437680265),(23,98967322140813),(25,4624929188316085767854326434480285),(26,8449626715836416032917),(27,1153060607123431581),(30,1030001779834429645858621652999),(38,15167725703),(39,963883583378350217),(42,124258102730887),(43,549711271242537766876087525511),(45,968366839288701063),(47,1261021641035620359),(48,169328817643556),(52,1630375),(60,309517049491862665987245850668),(61,178283314408939000453610389508),(64,111229624522298881059979333),(66,13134568226422339821604),(68,9297920205609078169724),(70,6235476935654773530676),(72,905324691513958553),(73,115154169283443240294711316),(74,16980476092),(75,4300336349791824989207301058510932),(76,53199119357155448965939336),(80,8412530502476195242009),(82,415998331756530938785947517062),(85,113260906021007),(91,62870046294216368882516103),(94,138551150149788),(97,2150098843603384418180325745795078),(98,4353854956804535132179),(99,10404368998033204142103),(100,126033542186047456325828627),(104,139100301754455),(105,15680241429891131187217),(106,12081062043),(107,117661972979867),(113,92368641335345),(121,11437512798288063307783),(124,15717068780757343856017412),(127,89162190343223924555874370),(128,2150175607069896720337864199553028),(135,3023169),(143,119996218156275477900419097),(145,3209972179398599802899),(146,12101960436988187844616),(148,9334863232798682423321),(155,8191196629828961018006),(160,968373436358566035),(163,1139536614974398628),(171,77380144857950868125065383),(172,16979255381),(173,3456759802112935745219127364654724322785640452),(174,123707139096728),(176,633901773564495335809362960471),(177,6678505075586893078685),(179,5192893617573188359108882976809122),(183,531458844917121046),(184,549697972062271710891632468118),(185,9445818464105129156777),(186,549711270910478348705445650567),(187,51177306242105847302383458256748167174),(189,2393574425531799634100021004328989),(190,1387164214594281513),(191,13134635782615975370788),(192,1860051520645808150),(195,1261055727171215367),(199,1153044661251342360),(201,9445872475962495828130),(202,1288081172555046926),(204,8228094621026117386380),(206,810733703223058484),(208,436900846270644272),(212,23689920560),(214,1153054011731583152),(221,725163659088871452),(224,1974435),(226,423386195809214484),(228,27112800355),(229,27381235811),(230,138554573168781),(231,2515281261345065992355733280669724),(232,16980517054),(238,51509734987502575367690101888523583492),(245,10773132750418941878276),(246,111225344864159682557190192),(247,10773348927599370608644),(249,779215655408902277),(254,1153060609002873000),(257,810742502202318980),(258,1139527816062607517),(259,37887338825617033654401516684835102886),(264,1324083581899038726),(265,6383334645262242160775),(269,9298240002969432326308),(271,1080989261941514281),(274,163279154626568),(278,99136086532888357612363801),(283,124809201172684),(287,900803498021822473),(295,4169292956418183430161),(298,31433842382079911780335624),(299,1806001728584532012),(303,109957605916744),(306,11363464594523139973161),(308,102266259734690),(312,500916249433740747871160036878566971506754),(315,13134550210374361653293),(320,12618104419007622332435),(322,101166882300067),(327,13577312602188096593959),(329,12618104422856517148694),(334,117110068740148),(336,594274089346039146732810502280),(339,89464347903039054343880729),(340,1955580071587468197908),(344,1819630178432000029),(345,911234489795985227493329715241),(350,175925887344657),(354,4169450589554852831249),(358,279803768539683857622758531093),(359,77380144857950866581479569),(361,1265576369832902678),(362,1135039612551176399),(364,7564011834922329342097),(365,4353940563682241404969),(369,1387177408666705956),(370,3468379737509561810964),(374,815249950523097250),(376,102266662445202),(379,1387141674136010772),(385,1153058959735398619),(387,623978001639660807331530440857),(392,626466576951970530033482834068),(395,16980361406),(396,170428463366166),(400,1261048029516038161),(401,1396180759832076326),(410,1126021966526472382),(411,27381424189),(412,130870721258093759498174490),(415,3023159),(416,72541747719780215866728457),(419,1974498),(420,307042076661112988414421516332),(421,130870057179804107303755784),(424,1819512527667970077),(430,32522225018673593348898117115159058527139943071748),(435,1396277518532935699),(436,851279847053607069),(438,111225344864161881848938569),(440,1153060609002479789),(442,5132016674573996467982646822371460),(443,423386198426689567),(444,1135011022027194523),(445,89464679944432381115809817),(446,828758550046343313),(447,16175079608),(452,17614218290707897049534109230584676396),(457,123151745450056),(462,1396207701625028630),(463,30225949719762040749342724),(464,1540295950055694403),(465,56826890376897409085155005836541607940),(466,815235655193903188),(467,887298196832829572),(468,896305396087570564),(469,950348591616016516),(470,124804368744580),(472,391859901523443743),(479,11953868503918762827780),(480,2878016373705731522564),(483,1031444175731146949),(484,954875284611965060),(485,25388475337673277540712452),(489,1468216364308684806),(490,1468220762757849094),(491,15369552038),(496,963883583378350214),(498,13134536697924534214661),(500,51081285320315832667643977),(502,4095654608808867905580),(504,1842030525939138604),(505,1261055727171215377),(510,6936754982421794029713),(512,1876175),(516,8744680039376146169992),(517,15053020595190753755202),(519,923326993851793540),(521,932334193106534532),(522,131404123177122),(523,99135643833552435346219033),(524,986377388634980484),(525,124808865153093),(529,623994323798635252136325742724),(537,9445750901312410894495),(539,16980025501),(543,1080989268317118505),(548,138553565610008),(549,140754468593854),(554,123314603042287727034376258),(555,1441321209106374676),(557,175929444237353),(559,170430141210655),(560,1153060054414360600),(564,1540295950055694355),(566,2810165),(569,8449626707038980866180),(576,32039670540121858879045636),(582,423386197889777689),(586,981902380739747986),(590,1261048029516054545),(599,1540282755446259734),(602,9445818464104860745873),(603,17181941933),(606,75566682269498885455364246),(620,1441184869328936983),(621,14905446626656480796713),(622,10404391531424638009371),(623,563017030878871612),(624,1153060608197542061),(625,3210102804130436554759),(626,636377653200402804079133630633),(642,7859159740101682143365),(643,137452846440607),(648,1585320400517718047),(651,262472306053458110236139733022),(652,10920981438528873611272),(662,1008928926440464542),(668,65894316409822525625499672),(671,8301958157414907936913),(674,531471488830922777),(681,3505205672211856277508),(682,860289795288826018),(686,436896998315393055),(687,8818561598410118725766),(689,1153058958661370015),(690,15534018544539980185607),(704,76171182140342292813521032),(705,102266125492391),(706,15384967400829514850329),(707,633901768841637914395879800880),(710,633901773896662856317873365173),(716,3579091732646768853000),(717,201218077605934),(718,732933046185504256289761730596),(720,307041169819196842851000926236),(722,8781614062669124649097),(723,16980517093),(725,67103463518288104782012566),(727,2548009),(728,125908376952965),(729,1135039063399170220),(730,1135037413527748780),(733,636377350968947892725057233065),(737,26296424243128442590273556),(738,1445703310819639303),(739,11363649242107861958661),(743,139103321735327),(747,130870389266233430349496345),(753,77682782100701645718757512),(761,423386199433322527),(768,15790962431127678763058),(774,6937351633570501068157775008382980),(782,1017931176953036937),(788,1017933926403367090),(790,881451091441421184915596673085),(794,1837528577726857282),(795,1153060609606852813),(796,7859159740101816459411),(798,8855193846989065691166),(801,1134993975838171159),(813,4169401061504159547433),(814,551308944146907815804070660812997939740676),(822,1751936540138848260),(823,67103463518287554891923598),(824,1769950938648330244),(825,1139514621251829917),(826,3481897),(827,2433305),(828,124824616366432827151122451),(829,1823994134176776196),(830,3579091736498750930966),(831,1842008532686258180),(832,267426484283635815526437519368),(833,29139004497942),(834,1031448573240516772),(835,1751958533056086060),(836,125909249663140),(837,257517825333530544712202788872),(838,34156139369251541321482288),(839,31435023117833409453539336),(840,423386199433093140),(841,10330568534579856220180),(842,1080967272178917461),(843,77380587516761542248317086),(844,3481873),(845,1769972931565568044),(846,2271892347914856037619194541916176),(847,227055661408287),(848,3252501),(850,3350805),(853,3449113),(855,3514649),(856,3547417),(859,3318043),(860,64382089111547529435299997),(861,828761849185280148),(862,1126024166355148978),(863,29961965646353279914391515904291907012083186728964),(865,3252517),(868,3252519),(870,3350823),(873,3449129),(874,954862085438447668),(876,3547433),(877,14499618272979467206722),(878,14794766178158820032578),(879,391859901523238932),(880,14942340130748496445506),(881,1819512527466643500),(882,1842030525603495980),(885,140754468716706),(887,3468379733111917977608),(888,3023177),(891,1008905280966795316),(892,138552692973597),(894,3449143),(897,3547447),(898,2150175605558665667850482617589766),(899,12819210398),(900,1017931176953036934),(906,3547457),(907,3252551),(909,9445732860525622345887),(911,3318087),(912,80273342496875),(914,8818561598410118725765),(916,1396256636872384534),(917,3481929),(918,4612194980714644938793),(920,15385134061506068627506),(921,262470492369558262365773406226),(922,14610298737421724516418),(923,756685010740740136),(924,1026900988382969956),(925,900800198816596040),(926,13134590742770001485897),(930,9334737101773083435032),(931,508960090515554321),(933,170430141087763),(935,170430141186079),(937,131951059410985),(939,176473294159880),(942,9445872508947844579485),(943,837766848812695697),(944,132506251944081),(945,954843394345042004),(948,170430141284371),(950,175925887311889),(951,1134987379439861884),(953,1080944183911415920),(954,963850593599782998),(956,76168156365348616171855925),(957,2535581006341135292624876180389956),(958,3481957),(961,107598382910851807147368453),(962,1135023664933904414),(965,684627416702812184),(971,3481969),(972,1974371),(975,15237573619715274326075),(976,810728206269186100),(977,657604719426961424),(978,126034354072493372836585513),(979,13577366650332836864017),(980,1540278906820018201),(981,114861087508177387602190381),(982,12618104421206980812825),(983,623994626029900987564490457236),(985,130856783405215),(986,75566202613617822642159796),(987,1010265461698437987236542365762),(991,56826890384325049247278468474989518852),(993,37783101282028116575985681),(994,9445872513900076630220),(996,423386198627786759),(997,1540278906820042759),(998,6789217066326523355284),(999,841868142126996347231526092820),(1009,15053020599039514230850),(1013,1031448573777313941),(1014,1153060607727452318),(1021,981897982155882520),(1025,14942159953224739758086),(1026,14362935459),(1030,8052963399303364416785811996065796),(1039,1153060603700699293),(1040,711649014467035166),(1043,16174719145),(1044,7822108621017824526366),(1053,981897982156251301),(1055,1085491220153893009),(1057,2056430),(1058,109961766567999),(1060,391846156487090196),(1061,140754468945981),(1063,228700096479240),(1065,1153060607526084765),(1067,9445872508951535984737),(1069,8195004637900328269428951198679084),(1071,257522057164172478927826354196),(1073,11400641839687277518884),(1074,35666780058377316552851476),(1076,2287612460463764455441),(1079,6936804533563708219540),(1080,21476384816),(1090,309519165886913842518499491881),(1100,564557484216872355952596328596),(1101,175930249560117),(1102,99136086640987943144554504),(1104,963857187447447575),(1105,32038969473756369778688004),(1106,126034243319974085320417305),(1107,402913930839503727278540315113504108593156),(1108,11437999248075278139414),(1109,15385134061506068627509),(1110,981901280825409620),(1111,1787965337627713540),(1113,16174030943),(1115,1026940575633997924),(1127,55617266207344130883035289),(1133,963886876879233110),(1138,1008926177124515936),(1142,103367511432038389123325971),(1146,1080983771162443888),(1148,1139543212849496240),(1150,21475328031),(1151,32039854985043498058178566),(1152,132503232118936),(1153,215423631687444209151871492116),(1154,6936804533563372576901),(1155,12618104422856248696854),(1156,15053020597939532824642),(1157,3416421),(1158,14020088513050473963580),(1159,3468379737509561810952),(1160,12618009843414641926169),(1161,11363577188362718978073),(1162,1387155418501259289),(1163,3383639),(1164,262472607915924082625100292102),(1165,3383607),(1166,2547993),(1167,4353710853711087190036),(1168,4353814441452198109206),(1169,3416445),(1170,3210102802481169088534),(1171,131401304367238),(1172,15973376166),(1173,153937466564628),(1174,12618969110132251762695),(1175,1071904544230940680),(1176,9445872508948314439842),(1177,1396180759832076310),(1178,67102725648525156399890567),(1180,270242367599198228),(1181,11474406286437630132246),(1182,2547999),(1183,13577312604388730871825),(1184,11363464594523139842073),(1185,1387154318519672857),(1186,2072812),(1188,13504412842718512398389),(1189,98961684234292),(1190,10268344392),(1191,5637734424),(1193,6443040792),(1195,563017030878797872),(1197,10920981453922841731110),(1198,1715904446934171684),(1199,881445952805698026144964837385),(1201,3416405),(1203,3514721),(1204,176478126587984),(1205,2629941),(1206,8892348559309915103394),(1208,2810177),(1210,531457744734248982),(1211,13134568226422340083780),(1212,689132662241525788),(1214,24763678768),(1215,2531609),(1217,20871364656),(1218,8855126288044705611828),(1219,262470492037476332793191841836),(1220,846777897163399315),(1221,270242367599198216),(1222,106397573658627413702680644),(1224,3468379744108309430294),(1225,3416373),(1226,279256165802983460),(1227,2793781),(1228,25692699239112873404039188),(1229,3136315825087020564500),(1230,10268360776),(1231,222108462866476),(1232,257522057164249056065618214932),(1233,3514709),(1234,2072760),(1235,17181352105),(1236,1017915781911224482),(1237,140754468438125),(1238,1080980467190988897),(1239,15167963207),(1240,828759099801927815),(1242,391847256468660249),(1243,37783433354932895502188564),(1244,15167184935),(1245,1135024760351801373),(1246,138548733771862),(1247,34088081997846),(1248,95668787273862),(1249,954864831465685016),(1250,141297445634072),(1251,109413085282471),(1252,170975736021012),(1253,3514711),(1255,31435797822528365793714184),(1256,118207701319704),(1257,175929444237329),(1259,3837193009700259790856),(1260,27917778992),(1261,1540282755446382662),(1263,1927609365695995929),(1264,940942028867029693286547226677),(1265,169328817643540),(1266,209460992057364),(1267,175930249445405),(1268,3449175),(1269,3449161),(1270,68916557090809215412502669),(1271,60148228926889306540392465),(1273,140754468847838),(1274,13288988838),(1275,1139534965237235890),(1276,9298240002969432588484),(1277,1396180759831846931),(1279,3023145),(1280,1153060607257723039),(1282,702645113142911000),(1283,1157556511042060466),(1284,954846692275658776),(1285,169333179719700),(1286,140753462124734),(1287,279256165802983444),(1288,1153054011731607725),(1289,77380550699847784177729740),(1290,1022420481855627428),(1291,99136086640974748669059080),(1292,1022418282630906004),(1293,86871686938654),(1294,1135011021691650204),(1295,1013411081429581848),(1298,138000387637410),(1299,8855337958878606925848),(1300,3468379744108309454855),(1301,15973785798),(1302,1711436586065731629),(1303,14020088513050473570349),(1304,8707894651362471149736),(1305,3514697),(1306,8449626694393858932872),(1307,810733705034899477),(1308,1787965337157812228),(1309,77380550699847784177467564),(1310,137453853073567),(1311,1261048030589820948),(1312,99135643779503741924089881),(1313,1842068461975978028),(1315,8412616116498780954676),(1317,1153052361390342310),(1318,169876224376840),(1320,1261048029516054535),(1321,15089819494550180372486),(1322,99136086609449551411879961),(1323,1387155418031357977),(1324,3547445),(1325,8264956589474239512672),(1326,9298185943824139460677),(1327,125355601207437),(1328,71637304344289428509073540),(1329,1783483730447679532),(1330,940942028867007175288410374204),(1331,124258102870150),(1332,9334867736398981144600),(1333,2924841),(1334,17247993968),(1335,170430141087775),(1337,76473450434678256271859860),(1338,153940822007828),(1339,120410617405597),(1340,7708197100478707265419444872511524),(1342,34155733401264832295149588),(1343,900799097895395409),(1345,1139536614974136484),(1346,2793753),(1347,1265558230038773780),(1348,139102650753183),(1349,153934379556871),(1350,1711436586065690677),(1351,1134992876326625365),(1352,2629913),(1354,279249566853939220),(1355,1080973868241920017),(1356,15369535652),(1357,1261048030589820950),(1358,153940822007830),(1359,140754468847806),(1361,1261048029516038149),(1363,61150491679154695724429164440912732168),(1364,815249400095285269),(1365,12618104419006816870422),(1366,62870636594536924620849285),(1367,1396180759026589721),(1368,1261037034399662085),(1370,89464237222577360865640456),(1373,111225344855152483168288847),(1374,1860038328989499417),(1376,208924121587772),(1378,564565040962561218607280554141),(1379,1603340298196131876),(1380,170427591024662),(1381,11437512777947031134246),(1383,13577312605488242360361),(1384,9445872513896787853474),(1385,1135029716073283614),(1386,140753663295664),(1387,20605184092936967036127233118293770244),(1388,9445872479811256221844),(1389,382496988682248267511855150777709799612438),(1391,238048428654640),(1392,10920940921525658525704),(1393,108312969494662),(1394,175930249945150),(1395,228700096479252),(1397,89464348029139843910148101),(1398,124808865546388),(1399,31433842382078812268691464),(1400,16174858406),(1403,16980517052),(1404,1819512527466668073),(1405,15973761223),(1407,981902380337037398),(1408,3837202016899514548232),(1410,3911146640624740376601),(1411,238045945315336),(1412,31435023117832309941911560),(1414,1949922),(1415,193520556818509),(1416,14294892568),(1417,122057536118943),(1418,16175054945),(1419,279244069295800328),(1420,32519615815150316170870776291770212797987491790892),(1421,163281637965872),(1423,1837515932202229766),(1425,15680241429891131244592),(1426,1004420928631373854),(1427,12618126954048994861078),(1429,1085493419445756077),(1430,15167512615),(1431,132506118184999),(1432,1585320400987488287),(1433,8449455562006065258644),(1434,16980517048),(1435,15839568036),(1436,1974456),(1437,15839568068),(1439,118208774864936),(1440,15973785697),(1441,5772050456),(1442,1157541660789178452),(1443,137454323122354),(1444,169876224393236),(1445,563012082606710825),(1447,131951663906900),(1448,140754267545822),(1450,7564011834922329391249),(1451,9445872513895646904477),(1452,131948912214040),(1454,140754468331679),(1455,107598235323386772274618404),(1456,16175112390),(1457,16980590780),(1458,2072764),(1459,2072637),(1460,1261030437329993745),(1461,16979927193),(1462,19948973304261589440970756),(1465,17181352089),(1466,13577312605488242302993),(1468,139104396026020),(1469,950360688592978068),(1470,846776247694598292),(1471,1135039063399170237),(1473,1843384),(1474,1139536614974202029),(1475,3136225748696426758169),(1476,2150158272886700134584118252052486),(1477,18777495616067495370447636007959568390),(1478,423386199433125913),(1479,262470492037476332790507159556),(1480,1819512527802212393),(1481,1819630178432155689),(1484,11363649242107862130708),(1485,1067448230181314708),(1486,1071965575448985769),(1488,124259243729031),(1489,119687567288493311217205314),(1490,138548733771848),(1491,1396163717401845785),(1492,89464348029142593159110664),(1494,10330559516384411435016),(1496,16980082797),(1497,1860038328989302809),(1498,129757741858853),(1502,815249400095998013),(1504,89464347903039054343864345),(1508,911158025127214137755302420549),(1509,3210012718392718598152),(1510,11363649245956354228265),(1511,12544240880419607224340),(1513,107598235323386772274356229),(1514,12101532540046194319368),(1515,99135754491495030840434713),(1516,2150098843603384418182525842767876),(1517,1441214007326769193),(1518,1010265462141191375150966882370),(1519,15089828501747556081668),(1520,1711436585125765173),(1521,1441220607819104301),(1523,119989097659022580941733892),(1524,140754468757692),(1526,32038674249289998237229062),(1529,14647106643978392584196),(1531,10330568516986596392967),(1532,807226369961993509482862608425),(1533,13577312602189103489072),(1534,15089828501747421822980),(1535,139103322226878),(1537,1391626030229389320),(1538,1711436586065633325),(1540,1711436585125773371),(1541,111230030337156604477898832),(1542,1010191111911895880212456988738),(1544,139103321890973),(1546,208915598770235),(1547,981897982156275784),(1548,1860051524471373874),(1549,126037158072195659808391250),(1550,14610330271413866733609),(1551,14610384314611207356482),(1553,16175112358),(1554,99135754523020228232028167),(1555,1080949679992873045),(1560,13577312604388730732585),(1562,1135026966690889852),(1563,12101532538946816909380),(1564,981897982156111924),(1565,1085493419445690537),(1566,981897982156013608),(1568,105014904504479),(1569,6641539518845151330325),(1570,1387176309222187044),(1571,3911160158018880258092),(1573,1819512527668027438),(1575,810742502202318983),(1581,77379443584413201310408854),(1583,107599010140684363212816420),(1584,125907236200617),(1585,8707894651362471190696),(1589,1085469776657326242),(1590,9445872513896116764834),(1591,1008928925768999008),(1592,1387164214124494893),(1593,124256089325639),(1594,1324092927747874822),(1596,1139548706112372898),(1597,15089819494548301324294),(1598,31243389005767659297077576206133773988578879258644),(1600,309517049491862665984561168388),(1603,193528073035870),(1604,851281496253997222),(1605,391859901389053977),(1610,529900603873446858035872211110),(1611,1139536614974136489),(1612,132506319184038),(1616,51676131922945350140352820331382226964),(1618,1851567),(1619,828761848983879828),(1620,6789217060828495454356),(1621,905324691513966727),(1622,1008916276083073096),(1623,1134990675491332120),(1624,69219342056131922356371588),(1626,16980025513),(1631,4169292957517695074321),(1632,175929444253743)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1562894 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe6c1cb82bf133d 0x2b144f6818c926f 0x1f603e815e928f 0x2ff24a8c06b17bd) (w 0xd224aac3a108d2 0x1e1c159859b049a 0x1174138857b0db6 0xd441c28cc084e3)) (q (w 0xd72159c6e1126e 0x4cc5f9435d879e 0x15e42bd8c0a8f0f 0xd461a8893692b3) (w 0x22a61e684ab1151 0x12ba4b0c4f90565 0x13e45d1853307d6 0x259638f86ca87d7))) (q (q (w 0x11e421384250aad 0x9143c3839c92df 0x14843f0439d94c6 0x122c53b49738caa) (w 0x23b624388ec92f7 0xd460a6880306a1 0x12ba4c0c7871019 0x2a8c33d435d86ba)) (q (w 0x98c498498f9006 0xc04124493184ce 0xa8c12249b3848a 0x273615789388547) (w 0x24ba166c2cd14f9 0x16f40e880770702 0x5641c988790fea 0x199426580d102c2)))) (q (q (q (w 0xb0c553889c82c3 0x1e5c395867508ba 0xe4e5ae8c6c83a3 0x275630f8867106e) (w 0x14cc21c850b04e1 0x275422e8a5503a2 0x1cac3cb877117aa 0x1a9c35686b10d3e)) (q (w 0x87c315812f02a2 0x161a138c00500ee 0x1ff422e82c30e8a 0x87e068821f04e2) (w 0xdac34b8b5d0325 0x187c25b87c50c76 0x129410f883d04e3 0x2134138421f81a2))) (q (q (w 0x3440b084a5043e 0x87c42c8270843f 0x5860b084a501a2 0xd641cd896b1799) (w 0x5862658160843f 0x582138c4cb01a1 0x1e944ec41618cb2 0x586263816086d7)) (q (w 0x7a434d834f05f1 0x31c41088b6d0d8e 0x23cc22e89588423 0x1a5e16185d48b0f) (w 0xed442f85ff1341 0x126a3a2c1e30aea 0x16fc51547a58906 0x25664858ac690bf))))) (q (q (q (q (w 0x2f6242bc66510ad 0x77417c496b8416 0x2756170870314b2 0x87a4ecc57703d9) (w 0x13cc408421f8586 0xe1c5e549dd89f6 0x162c2b985d493db 0x25ac457831e93e3)) (q (w 0x27f617080df01da 0xd8c51781e712b9 0x15a44e385669407 0x268c4e58c7c938f) (w 0x2662510c47f0d5e 0x1762511c1e1076e 0x764307410f821e 0x5644454a4583ae))) (q (q (w 0x5644564a499112 0x7c0a64a4f95fe 0xd7c4eb4a5582a2 0x295433f42b98572) (w 0x1c3c48d86ab13f6 0x24f453749d78e16 0x1c01d803f032a 0x31452a815109e6)) (q (w 0x143c34f81c50d4e 0x14ca01dc12f0c22 0x1a9c3b28151015e 0x102a057c12f157a) (w 0x2bc28680c589ee 0xd7c1a982b50dca 0x2be27583970732 0x54427b803f171d)))) (q (q (q (w 0x27ec18c850d14aa 0x1c3c48d8abd0d56 0x184427580af0e16 0x14745ff40af825e) (w 0x2d8402c8c22832b 0x9961b1826480b3 0xd341b089790611 0x2c6c11a42b585e6)) (q (w 0x160203ac2c100ea 0xb842e1451d805a 0x170e05088768b03 0x24f63a285fb179d) (w 0x29c60ea81d90ad5 0xc1a1ecc85507b2 0x99c0e981d704b6 0x2d2c10d885c84cf))) (q (q (w 0x7640e9825b0c56 0x5641d2430790ce 0x75c194830b04ce 0x131442a81d30026) (w 0xe961ad839484cf 0x4c384832b0121 0x1d8a048c1d903aa 0xc1c43581590996)) (q (w 0x1e840e080910e6e 0x1f94262885504ce 0x246009800d002e 0x99e0ec81d30ab1) (w 0xc1e0ec81d30d11 0x16ca3f2c97d03d9 0x261a183c559060e 0x1294402497d9576)))))) (q (q (q (q (q (w 0x12e45224a7787c6 0x29dc3ba8a710c3e 0x12e6009800d002e 0x13cc3b184bf1009) (w 0x3400b84b910d6 0xc1a25cc3e30026 0x7660ec81d304b6 0x2bba183c0f11279)) (q (w 0x79416188851552 0x211c0e981d700d6 0x18ac0ec873910c2 0x4c00680170ba2) (w 0xa1404782dc8eeb 0x20f41938285848e 0x96c2e8877505bb 0x213413081d503a6))) (q (q (w 0x218c31947758972 0xd6c0f4809305ee 0x1ce43ba87a101da 0x5c2e8862b03b2) (w 0x171a049c013001a 0x7a44c9890b010a 0x5642648762810b 0x21340098017001a)) (q (w 0x21ac0f4c3d90972 0x24e25c884d0126 0x1abc04a871310e1 0xf64161812f14aa) (w 0x12e442680930b12 0x74c12d85d105ba 0x12e4426826103aa 0x2542c5886a812b)))) (q (q (q (w 0x3400b82670e72 0x25604985890026 0x21ac0ec858b0e71 0x4c00680170ba2) (w 0x74c12d828485bb 0xf6212dc26103aa 0x1bd4357814d025e 0x1ce407682e10b8e)) (q (w 0x162404a87a104ce 0x4c00680170126 0x912049c4b9109a 0xabc35888af153a) (w 0xe141c187bd14c6 0x137c3198a0312ae 0x218442381d503a6 0x23c3d1409585c2))) (q (q (w 0x5c15782c7048a 0x7540e98013001a 0x54401f821083ab 0x246c4c986ab063e) (w 0x37c385870d0e1e 0xe140ea89390736 0x122442a812f136a 0x25430b85ed148a)) (q (w 0x1e8417084f30ec6 0x221441e825b064e 0x21ac0498861108e 0x21340ec873905ba) (w 0x4c00685d10972 0x13cc4284093802e 0xd84420830d0036 0x21ac049834d06b6))))) (q (q (q (q (w 0x24e00981d303ae 0x25625c81e91099 0x2132049c0910126 0xf620eac4b90992) (w 0x1e840ea8851160a 0x3400b825b064e 0x213404888610026 0x7620eac5d10972)) (q (w 0x1cdc2b9885d012a 0x4c006801703aa 0x1ea2006c0930ba2 0x265c52b401388da) (w 0x216200bc1e3060e 0x2012049c00d0982 0x24c0068859099a 0x24e01f814e801b))) (q (q (w 0x2ef204ac9ab0a95 0xd7c4cf41d583b6 0x2d8a0ecc93703af 0x7a630f8397069a) (w 0x14246528ad1062d 0x130c39d845d0a66 0x104c26088e5075a 0x187c0068419081e)) (q (w 0x7a438989670cb2 0xb841ad816e83d3 0x12fc27987628423 0x1dbc12dc4c111ca) (w 0x103c20c841303d2 0x104c12d41e9801a 0x96e0068419081e 0x2082130c381062d)))) (q (q (q (w 0xe0432c8a01070e 0x7a612d876f03d2 0x96e07080ef0cf5 0x27e2133c0771759) (w 0xa161d383ad0ba2 0x261a16ec4f30edd 0xc1e27b84eb0a1a 0x28bc1b181e71889)) (q (w 0x293c16e88e487b3 0x7a426484cd0ec6 0x103c2098419182e 0x6c25142dd801a) (w 0xeb4533401b89f6 0x22dc630873688db 0xe9c20c85710aee 0xb74006840f0826))) (q (q (w 0x1dbc00d88e48913 0xeac1d389a51706 0x2bfc0468763064e 0x1064207841303d2) (w 0x12241798721001a 0x6c1d4846c8037 0x2a145e7401b801a 0xe221d5c47f0d26)) (q (w 0x12c418f831d0416 0x184423f8c1f0f0e 0x11b627784fd09e6 0x11b41e78c3713b5) (w 0x152c0f281df0bfa 0x245c395877d18be 0x1d343a187490e06 0x9c39b446d876a))))))) (q (q (q (q (q (q (w 0x5643b787211696 0x103c20981e915fe 0xb742b8800d0832 0x2bfc0ac82848973) (w 0x1064207841303d2 0x12e439c4285801a 0xa1600d87a1050a 0x248c3cb8bc913c1)) (q (w 0x249437d86ff1216 0x132c3c5812f063e 0x159c30882e10b6e 0x2bfc1d487090412) (w 0xf8c20c841303d2 0xb742b8801b0f42 0x18ac4fc87390b16 0xe9c20782850ec6))) (q (q (w 0x12e62e883ad001a 0x2bfc25c82710edd 0x1064207841303d2 0xa143b1801b001a) (w 0xc7c19f85d28973 0x1e2c472812f08ba 0x159c26585b7098e 0x15c42c587090412)) (q (w 0x17443b789f90e72 0x2bfc1d483a7075a 0x1064207841303d2 0x1d8c16e83e3001a) (w 0x12e42f885ff050a 0x6c142876304e2 0x103c20981e915fe 0x159a00dc00d0832)))) (q (q (q (w 0x180c312862702ce 0x59e3318b510b7a 0x7a62f685f70965 0x960a8802502a5) (w 0x1e7a142c6250d79 0x37c33842dd890a 0x1da45d38006867f 0x3c00d43a9800a)) (q (w 0x4c48a440f91ea 0xe0c183401388fe 0xe6c1cb85330522 0xd9c07f8468860f) (w 0x37c0f1812281ff 0x106603f89b08827 0x8d2242c5df1675 0xf3c48744b9844a))) (q (q (w 0x1dc2cc46718a1a 0xf761ee885e8b33 0x240a35ec45b14d9 0x25fc0a8472185c2) (w 0x265239bc12f00c2 0x15dc3f2473986b6 0xb0c1d2473b8586 0x1434228867c8eeb)) (q (w 0x1e8e06f8b6c8f43 0x2086032804502a1 0x2ad202ac05514cd 0x25aa41ec077044a) (w 0x10e447f484786aa 0x16445d1846490bf 0x1d042cd85d50bb6 0x2fe438f87170f1a))))) (q (q (q (q (w 0xa5c25982230872 0xea447684870e96 0x1ac031812f000e 0x12cc5fd8bf88447) (w 0x17c16444658962 0x1a6c33d86e9025a 0xe6c1cb82910dc6 0x6141bc818c80bf)) (q (w 0xd342fd8094825b 0x258c48585850936 0xa462fa862c812b 0x9be137826d05ed) (w 0xbde2a08afb1455 0x12ba1bcc66315a9 0x4bc48b8bb31372 0x2b615680ac8b0b))) (q (q (w 0x222a156c08d1111 0x9c644a84bf04e2 0x176e30a84c50659 0x9a2316c541192d) (w 0x12ec5ce46e98556 0x98c54482ab0fda 0x19641388a4904b2 0x187c4208ad1112a)) (q (w 0x292238fc8950cb2 0x225413886590bb6 0x13d440445db8e3e 0x2d9444488410ce6) (w 0x29242ed8195111a 0x2a7c2e5889504e2 0x65644a86590bb6 0x92138c45d159d)))) (q (q (q (w 0x54c15384991042 0x220c3f4807717ae 0x21b4161845d0aee 0x27ac3ce86d90d62) (w 0x130444544998f2a 0x1bc63788c308bb7 0x17ac2f482870dd1 0xab444542878676)) (q (w 0xab644884c1098e 0x15642ad84290a39 0x1e1c5d1451d83f6 0x17ae506801c8ab7) (w 0xb4a374c2e712d5 0x17fc545812b041a 0x11742e942d38be2 0x15dc15d85dc8e3f))) (q (q (w 0x2b622680ac8e83 0x113603680651471 0x1665b0805907c1 0x1dc0c3802517ad) (w 0xedc011849a804b 0x21c55641ef83de 0x20262a08ba08fdb 0x1442430c2b712f9)) (q (w 0xd142aa451188a2 0x21c625d865690c7 0x22de485892314c9 0x162c2b885d30f26) (w 0xc421583c891db 0x162c4bb8bce8063 0x240e4858963076a 0x175414c8453130d)))))) (q (q (q (q (q (w 0x255e161837b17ae 0x25de440832b0ffd 0x155219fc0ed067d 0x175219dc33b04f6) (w 0x204a2aac233165a 0x25f644587f301d2 0x88443a832b048d 0x265e0ed820900ba)) (q (w 0xcd2010c021077d 0xe7a19ac3e1088a 0x18a21cfc49b0842 0xd8440844938926) (w 0x345bc88668c53 0x26ae43581d383a6 0x219a3b9c01b0ee5 0x123c4fb400d801a))) (q (q (w 0x1d5e3ab845a891f 0x1a5e3f386970ff9 0xa162e482850029 0x219e08181130ee5) (w 0x26c63f881590fe5 0x26e643a815910ed 0x278643c8acf11cd 0x2204462827111d1)) (q (w 0xf1c2ab427191f6 0x155c5308a988aaf 0x2cea4fbc541078e 0x2cea215c42d0856) (w 0x1341ed83c30812 0x259463a44098a82 0x8541b4496587a6 0xd459987af0ad2)))) (q (q (q (w 0x1ebe192854103f2 0x189e30186271351 0x20fa03ec13f00f9 0x24c18c483f8386) (w 0x1a844578a3901fa 0xc7463a831e8127 0x96c2418bce8d43 0x1b436086c50cda)) (q (w 0x3bc51c46c180ca 0xc62500cc1f01c2 0x24ee23f812f1276 0x31ba0e0c1c10019) (w 0x18442344a038a42 0x3ce30880f288d3 0x2592143c33b050d 0x3462d49658092))) (q (q (w 0x255630889549457 0x20323d0c3cf0f41 0xb04434480d8742 0x48e06f812290d3) (w 0x73a04bc1b5012d 0x45c4a341cf883e 0x288e07b8a22928f 0x742254c4a91151)) (q (w 0xe841ae41d18aea 0x256078809486bb 0x306a1d0c57708d9 0x2252236c57f0afa) (w 0x4b2454c7ff01e2 0x310a522c1cd1736 0xc0a51bca37036e 0xaf2181c6630c4a))))) (q (q (q (q (w 0x82c03c4a4986be 0x5b40b4840e94c3 0x31840fc8cb094e3 0x17841254a778a82) (w 0x29dc3d78559005a 0xc942a08c6103f2 0x178612c8a1c864b 0x54c0a8812b18f5)) (q (w 0x22bc56b814c8f5f 0x102c3d7806d00ca 0x13c427484f30e6a 0x2876565822e8f5f) (w 0xc721b2c3651281 0x305a199c3330662 0xe224a0c46b08e2 0xc7c2588439052e))) (q (q (w 0x246c48b87a9174e 0xe26097861105c2 0x12c427e84ef10bd 0x246c48b80f30f52) (w 0x4bc308847f0d4e 0x1c5c60f4a7b85c2 0x1ea4258843907a6 0x184423f8897122e)) (q (w 0x5644628a7b17ee 0x29f6078812f1182 0xe7c1108ca10e95 0x1bb43a18a571732) (w 0x2fdc0a7806b14fa 0x230417080f114f6 0x4bc308847f112e 0x12c21cfc159118a)))) (q (q (q (w 0x4bc30887a910be 0x29ee2e5816290bf 0x9ac29086610caa 0x53c12d8845133e) (w 0xe0444b88c1109a 0x14ec3128940912f 0x211429086610ac6 0x221c44b823f0386)) (q (w 0x203c3ac86b1073e 0x13bc28088bd10be 0x11fc46084f309fa 0x4bc0a48159118a) (w 0x4bc18e80f30702 0x32b446245638c22 0x26bc009489782b2 0x269c301888706b6))) (q (q (w 0x211429086610ca6 0x8241c08159118a 0xc7c2b18873112e 0x158e0978611063a) (w 0x221c44bc3271705 0x1cd22b1c56305c2 0xe6208fc517023e 0x75e57c8b9303ae)) (q (w 0x1c540c3892b04b6 0x3bc0a749418d62 0x14845a849af80d6 0x180c1a34a7d8cc6) (w 0x14fa53eca7d1503 0x305c11f886301b6 0x19444978a110d22 0x142429a851f0bd2)))))))) (q (q (q (q (q (q (q (w 0x2a041818b510b7a 0x21cc4268a7d108a 0x203a29fc1490cc6 0x564462853f0a02) (w 0x198e2268a628a7f 0x5a4044832b02bd 0x9e4124415f8356 0x8740a48977048e)) (q (w 0x2a413480510112 0x5a40af81090ede 0x6ac0b5886b035e 0x2a626388d28113) (w 0x245c2c284a90f51 0x57e23f8bce8213 0xe143008357188d 0x2e9c39489150706))) (q (q (w 0x28842b887010dea 0x20e429084cd118a 0x11fc45480270a8a 0xb8419588b511ee) (w 0x25dc0978327112a 0x2e0c26088df0c22 0x5a605486611102 0x151441c852102cd)) (q (w 0x18440b488fb0152 0xc9c44a84c111be 0x21ac4408b8312ee 0xe1c03b86ee82d3) (w 0x148441c8449035f 0x2ea2123c50902d2 0x322c2d042798aea 0xf8c45a88f714ba)))) (q (q (q (w 0x23ec10485188b43 0xf3c2d08b6107ae 0x11fc48387a9079a 0x245c03b812f0c22) (w 0x2a435686750d4e 0x1ffc097807702a2 0x133c20e81690a5e 0x146637884168153)) (q (w 0xf24345800918e5 0x2d7a300c9f9075e 0x2b840ef86d11216 0xc642fe82e712d6) (w 0x1682377c575063a 0x105c48383cf083e 0x184409780770d16 0xed42ba854308fe))) (q (q (w 0x1c044e586ff0e56 0x16860b4852f0892 0x9ac378c5cb1449 0x267c32ac6530caa) (w 0x1bbc1e8867b0702 0xeac34580ef01c2 0x133c3ff812f00ee 0x23dc2ba83b50b42)) (q (w 0x18440b4886b116a 0x91e23f8661048e 0x23ec05485770c01 0x1dc200854100b2) (w 0xf8c2528169043a 0x91c478847f092e 0x25c448340a98892 0xdec2d7831882d3))))) (q (q (q (q (w 0x2a426088de848f 0x131c46984cd118a 0x1a9c2a081088153 0x3c413388f11942) (w 0x22d447b82e1002e 0x42623f812f0c22 0x11264cc85fd1341 0x1ea42d0c4d10ffd)) (q (w 0x4bc2d045af88fe 0x5340c387048c03 0x1684377c50b0a1a 0x16bc3ac86b10c02) (w 0x22d447b8a67079a 0x220405488e90a82 0x20741c0866e8c03 0x1ffc09784f5137e))) (q (q (w 0x15ac104805109a2 0x10241ed8c3500aa 0x100444082c30c02 0x2d042de88fb0a82) (w 0x2072300c0a911d2 0x1ffc0b6866f971a 0x15ac02884d10362 0x10241ed8c3500aa)) (q (w 0x2e2a02ac5410802 0x1a440c3867d09d2 0x1d6435885a1025e 0x15453383cd0b5e) (w 0x23ec2a088b511ee 0x2a44748b410b7a 0x168202ac8810c02 0x180402a8381091a)))) (q (q (q (w 0x16f447d88810586 0x231405488e91682 0xcb40b1866e80ab 0x13443ff850910d6) (w 0x2cec2d686450c2a 0x1542928c350786 0x23a45a085cb118a 0x157202ac4010152)) (q (w 0x2d042de88fb0586 0x15441c80a911d2 0x16f447d85770813 0x220405488e91682) (w 0xc6411381508b43 0x241c35387590e06 0xe04308812f157a 0x134428485eb0ffe))) (q (q (w 0x29b44628b150b7a 0x23c42b9857511f6 0x220405488e90b42 0x16be00484228b43) (w 0x29640a7822114ad 0x241c4c887590d62 0x184423f812f01e2 0xf8c1e4460185c2)) (q (w 0x190c53380550012 0x125c4ed8907079a 0x174a337c5410c22 0x1e5c24d8a5308aa) (w 0x19bc3a8875512c6 0x16242148c3509aa 0x2a642ac85b7075e 0x23c42008b410a82)))))) (q (q (q (q (q (w 0x22d447b81db03c6 0xb8423f8a290b42 0x115605488e91102 0x229c0e583371155) (w 0xbf452980f701ca 0x1d4436c8a5905f2 0x184445a88f70eb2 0x2204170847f1452)) (q (w 0x23dc453433788aa 0x13644ad44d5916a 0x1844c9870d0586 0xb6c62544d989aa) (w 0x1364368899305f2 0x22d447b80f70cf6 0x134452e42db85c2 0xb842a182db1332))) (q (q (w 0xf3c4aa87e285b7 0xb6c47880551446 0x276c48384690c86 0x18043ff8455066e) (w 0x11fc45a88f71452 0x184444080a911d2 0xc40c142db85c2 0x6cc61a89f902da)) (q (w 0x3d4205881d083a 0xbf41a680db14a6 0x125c45a88f705f2 0x13c42ad84b282db) (w 0x1bb448d89170952 0x299a0c1c61108fe 0xf24004833787c2 0x2a642ac842908ab)))) (q (q (q (w 0x1ffc0c1816d03b6 0xf8c08484e31446 0x23dc200854100aa 0x11fc24b84a5116a) (w 0x142c28682e11102 0x2a4474850f1072 0x246c079891880ab 0x3dc07284d50d9e)) (q (w 0x22d447b8bcd1732 0x23a428682e10c22 0xb6c02a88f10152 0x24f2084c8810ba2) (w 0x23fc140416d9232 0x26641de83bb0cfe 0xb84308847f14a6 0x268c01e816d0fc6))) (q (q (w 0x1bb437a8993122e 0x15447881e30212 0x23dc16d850d0a16 0x2a4474847f116a) (w 0x225430885a11102 0xd5c4cf403d8ba2 0x2e44117405591ee 0x15403086f30cea)) (q (w 0x22d447b80f70cf6 0x4261e68af080ab 0x245c3a584b30412 0x39417e86ed1236) (w 0xb84308847f0266 0x1ccc28688fe8267 0x5b623f84b3120e 0x60e05488b311d1))))) (q (q (q (q (w 0x1ffc4ed87331749 0x13a4278816d025e 0x266417e86ed122e 0x2a4474847f11ee) (w 0x4cc0c182e10c22 0x245c08489da82db 0x312c17c42818306 0xb8447b82810dda)) (q (w 0x5b407b867b0412 0x4cc45a820d0416 0x136c1174281912a 0x1bfc4c9867505f2) (w 0x15433d831b0df6 0xb8445a88f701ee 0x1684099828102da 0xb8423f8a290c22))) (q (q (w 0x225401e88fb0306 0x134422a40559102 0x2cdc54c85bf0852 0x78c4788b410a82) (w 0x18043ff805503b6 0x225401e88fb0306 0x2a44748497094a 0xca459c403d9102)) (q (w 0x29b207bc03d00ab 0x14b450941338ba2 0x16f42a0816d859e 0x134c23a8347162a) (w 0x1ac41f987dd0266 0x1ffc09789070eb2 0x1294435818301ee 0x220405488e9092e)))) (q (q (q (w 0x19fc3db40f78c22 0x3bc070876500c6 0x1d6448b84e90696 0x1844483848d0d22) (w 0x1bba099c12f0586 0x60e09787590d62 0x54454d80e10f7d 0x184423f89af029a)) (q (w 0x19544c3422f825e 0x13c41988381070a 0x1abc389845b0732 0x14342858183045e) (w 0xa0616181330a12 0x23dc1408b730ffd 0xf42d0886b116a 0x23a407b888111f6))) (q (q (w 0x2944fa42818152 0xcd4015c02b14be 0x2c34301860b1432 0x1f45d283e30b96) (w 0x29619488390fba 0x29423189690ed9 0xd341b783691882 0xca408581b31132)) (q (w 0x22d447b81330ffe 0xf42d084a510d6 0x23ec161855d1072 0x13d440e888101ee) (w 0x2c8a052c0a911d2 0x1af414687110b36 0x4ce161834d06d2 0x1ffc0c183ab10bd))))))) (q (q (q (q (q (q (w 0x36c433810b0072 0x23a423f88b511ee 0x1c425c42cf8152 0x6d43ff87dd025e) (w 0xc3c44c81db0366 0x105c5fc42db9102 0x8bc35686750e56 0xca43ff81830f52)) (q (w 0x1e3409982cf05b6 0x14c45d186e10e2e 0x13c440e80a50a1a 0x22d447b84e909ea) (w 0xf42d0847f10d6 0xb0c2ae883911e2 0xa0444080f711f6 0x233a052c0a911d2))) (q (q (w 0x2a3c099c16303fe 0xb0c2ae85cb1072 0x2945a0888110d6 0x2a4474803d0652) (w 0x102201ec0f711f6 0x60e052888107c6 0x1dc1388b070f39 0x1ffc0978183118a)) (q (w 0x2945a085b7007a 0x220405488e901ee 0x16f42f5403d8b42 0x149432940a58cbe) (w 0x23dc01340f78c4a 0x7d40964183807a 0x291459d85590062 0x76c4cd422f8a82)))) (q (q (q (w 0x9c624b80db006a 0x2a447481b30ef1 0x125c138822e8503 0x20e2138c54105e6) (w 0xb841d881550112 0x2cec21585ad025a 0x9c41d783e713f2 0x150432386450502)) (q (w 0x23142b888f11682 0x13d440e82f308fe 0x118405485d111d2 0x13443ff8183007a) (w 0xf2044ca6d0ffe 0x1a42044c08908c2 0x55665086df0952 0x4bc4958adb0d21))) (q (q (w 0x22d447b80f10c22 0x22604480a911d2 0x23c42a0851d14ed 0x60e47d88c50ae2) (w 0x13d441c81631039 0x65443588650a1e 0x9c605488e90112 0x36c07587cd1039)) (q (w 0x7c4308812f04e2 0xc9c124824b042a 0x9c601e8089032a 0x1f745ce850913dd) (w 0x98c16585cb1626 0x20e409788fb04b2 0x13443ff82af0aba 0x125c47b808d0306))))) (q (q (q (q (w 0xf40448195064e 0x32aa140c0a911d2 0x1f340b1886703e2 0x20e41408a8f059f) (w 0x2340c1886b0aba 0x654193849711ee 0x2a4474803d0112 0x13443ff8271055e)) (q (w 0x125c47b808d0306 0x22401e8195064e 0xd344c48a8e84e3 0x1f74163812f1316) (w 0x22c041808f0912 0x1ffc47d827100ba 0x23dc046818309a2 0x2240ca8327092e))) (q (q (w 0x2ce405488e9007a 0xf40448195064e 0x20e05488e8807b 0x26f2044c1b900f9) (w 0x22e26588d3007a 0xf5438e84ef0db5 0x290422c8453008a 0x1e4c2ee82a7029e)) (q (w 0xb0c35486d10e4e 0xed42ba89030b16 0x2f4c240408d80ee 0x29042fd82d30862) (w 0x242c3958bcf082e 0x1aa435684ff12c6 0x1dc1da857502a6 0x2a460888128153)))) (q (q (q (w 0x5c44588d911be 0xf8c24b814909a6 0x10c427e869c8307 0x2da420b8a4109de) (w 0x1e043bf86b11466 0x21a42334271876a 0x1b84457873f133e 0x29042188c1f0db6)) (q (w 0xa0627e83b5082e 0x1db441787610fa5 0xa04397871511fa 0x2f4c5af82750c62) (w 0x2f3c27785fb0a96 0x9c446e83b50aea 0x227c46c852f011a 0x1d34358815284e3))) (q (q (w 0x524269827100ee 0x60e0c1849707c6 0x162c27e8c0912ad 0x1e4c51983b50aea) (w 0x13bc3be87b91216 0x25ac15342718efe 0x13bc063427595f2 0x3ac3588151024e)) (q (w 0x3bc0708a390d66 0x186c173833900ee 0x2b8446c899f04ea 0x3842ba80770db2) (w 0x31e44f825b01de 0x96c063835304e9 0x1b6457088d9113e 0x3bc070857500ee)))))) (q (q (q (q (q (w 0x1dc0a986b11516 0x1ac451f40c78d62 0x6dc450815084eb 0x36c07588130622) (w 0x1ac406388df04ea 0x28446a8077043a 0x31e2a180171116 0x24c442983710065)) (q (w 0x285c46e866914e6 0xc440db81c30fa6 0x2841b9872f11aa 0x3ac4458813018e) (w 0x150c10e80db01e2 0x60c03b83b50aea 0x11c640403391be 0x1cbc20b8a410862))) (q (q (w 0x227c07080ef018e 0x11e01983b511b2 0x299a13acc7b163d 0xe41e6821d0a7a) (w 0x227c20b843104ea 0x60c063872f1482 0xb0412a4281876a 0xa042a5858b08ce)) (q (w 0x12427e86db0e7e 0x2904277843104ea 0x2843978781082e 0xcc0c18047018e) (w 0x227c03b80171116 0xed42ba854311b2 0x5344a881528067 0x143428580c4808f)))) (q (q (q (w 0x10b42da40c597ba 0xd4c03c40c78512 0x15bc29e854b04e2 0x8241e685b70532) (w 0xa9c5708a4113e2 0x15cc36887270f26 0x60e03b82c30b16 0x221c26686f71295)) (q (w 0x30c40bc849884ab 0x67622e821d033a 0x9c627984bf1111 0x1d44084c1090965) (w 0x1d643188ade84eb 0x7ac2fe84b30aa2 0xe1456486a1079e 0x1b14365840b049a))) (q (q (w 0x96c63d84fd16da 0x1f3c27780e101de 0xf8c4418891148e 0x9360ca888f025e) (w 0x1c0c38a8ac90731 0xb9c6028bed0eb2 0x654448831d0bf2 0xa72140c7590e06)) (q (w 0x22241408381014a 0x223c308812f049a 0xde2126c7590e06 0x932140c47705ae) (w 0x258c3ac86b11042 0x82413a89231216 0x8240848611025e 0x622084c611025e))))) (q (q (q (q (w 0x18c43ab424d90c6 0x1854330888d033a 0x52459c88930aee 0xcb40978077032a) (w 0x65412a8149043a 0xd4c173816e833b 0x259c4eb80c484ab 0x26fc389820f04eb)) (q (w 0x184409782b70732 0x4bc13a8712841f 0x13cc04942758c22 0x1c0c358876914aa) (w 0x1b941b080c50ee2 0x9545f1839714c6 0x654107812f0c22 0x9d2049c8911106))) (q (q (w 0x24c385870f0aca 0x4bc0ca88831122 0xa2609785c48127 0xfc020893b01f9) (w 0x18440978151029a 0x2aaa000c0010006 0x245c18c831d0092 0x1a8c00086a71236)) (q (w 0xe5c15b836104ae 0x9541448be30732 0x2fb2000c12f0c22 0x95e1cc80fd856e) (w 0x246c389831917c6 0x95444886a70d5e 0x320214cc1950c22 0x2af43b483a90872)))) (q (q (q (w 0x3f41cc870b1236 0x53430882551106 0x2244000829914aa 0xd7c1b0812f033a) (w 0x2aac18e40fd832a 0xa76308891b122e 0x3f414e870b04ad 0x2244000861104aa)) (q (w 0x6541af812f033a 0x96c263888881fb 0x3f44df82b70dc6 0x184412a888306be) (w 0x22440008299029a 0x6540ce8093111a 0x10e448440fd825e 0x137c55e829d0b22))) (q (q (w 0xe5c2fc870b13ae 0x224400080fd02de 0x184409781951106 0xf5c0928a9881fb) (w 0x8cc5e0820903b6 0x49603b89eb0da6 0x3f626780fd0fd1 0x3dc61c81f50d09)) (q (w 0x148433084010e36 0xe1c2a08825194a 0x221c1568571111e 0x3f41c08841099a) (w 0x133c0ce87e881fb 0x3f607e825790da 0x2094443810914dd 0xd1c29084cd0a82))))))))) (q (q (q (q (q (q (q (q (w 0x224c10e884102ce 0x131c444847f01fa 0x1d6438184cf0fd2 0x131c444847f0f52) (w 0x55a084c4cf0fd2 0x2ce42de8af10a6a 0x19ac42083cd02ce 0x95c08480fd1126)) (q (w 0x9c40ca40fd8bb6 0x1a084c0fd111a 0x13dc27d84f301fe 0x5340a88a5500ca) (w 0x22444f486ab0dfa 0x654308812f1106 0x1b820abc0fd111a 0x95e38781d909ee))) (q (q (w 0x4bc3d084eb02ae 0x220c448819d0126 0x222c07e888d032a 0x3f437b40938212) (w 0x1345334157832a 0x100402c404f809e 0x35c06a860e80b3 0x223426586d481af)) (q (w 0x1e520cac19501fa 0x2d042db8acf024a 0x6762bb82c308ba 0x6543f48093110d) (w 0x1d9464385e88127 0xe042468abd055e 0x2c542de80a50a12 0x1fa4445825b8cbe)))) (q (q (q (w 0x42444980fd111a 0x1a3a049c1950126 0x19fc22687c90a62 0x55c4a540fd97be) (w 0xf52049c09307c6 0xfdc1fd87230862 0x1eba084c14b18f6 0x3fc33f4157931a)) (q (w 0x7ae36081ea832b 0x11340a5833314c5 0x1b6450e427193f6 0x2bfa14cc20b0e06) (w 0x231a156c51b0a3e 0x150459542c18066 0xb6e312865285a7 0xc3a188c8af1535))) (q (q (w 0xf2a198ca150fd6 0x5bc0118131026a 0xe1c1708739141e 0x4d617486e88263) (w 0xcce46f803d11a5 0x261a19ac5bd05ed 0x22c3ff433997c2 0x15641e285b28117)) (q (w 0xd2e10185411532 0x2a6418283010319 0xdbe0e685b30852 0x123a1b8c0771601) (w 0x80451843ab85e2 0x27e42d983c90ab2 0x96410c83e1081a 0x15044e385690ace))))) (q (q (q (q (w 0x31842dd8a768433 0x43c1cd42598a82 0x15dc040889c821f 0x150400e85b708ba) (w 0xeee24980188103 0x28c21dec9f70ff5 0x26b447d43cb8b66 0x22040ce88c487ab)) (q (w 0xfde221847887cf 0x102639587970101 0x235220bc5250b55 0xb6a216c0d10cce) (w 0x3c21144438a36 0x11560ac88d4801f 0x6a230c21513e9 0x3f2231c5050c72))) (q (q (w 0x3f607680df17ce 0x3b404287271139 0x2162b8806d0772 0x1ab43ca89eb0049) (w 0x117427d81d11862 0x1dc2c585730142 0x15cc28c402585e6 0x1df43dd8a6488cf)) (q (w 0x1f0223cc7491346 0x17dc4db4489858a 0x2f3a249c35b0bfe 0x162c2b883b508f2) (w 0x126626089b088f3 0x135640881591025 0x26c446380171175 0x303226cc9b911ae)))) (q (q (q (w 0x13240b044db98f6 0x11a27fc15911a2 0x114439a840b01fa 0x4042998b0f09d6) (w 0x48c0c38bd51562 0x259c26587fd00ee 0x1bcc37a872b0d5e 0x23cc458835b05f2)) (q (w 0x1d5a023c8fb10fe 0xb344b385330956 0x235c389845d00ee 0x2d2c1ad845b117e) (w 0x12ac3b5853281fb 0x1dc16681d10972 0x237c46281e308ba 0x3f607e82c311e2))) (q (q (w 0x52c22687a10e69 0x29345cc410181be 0x1dc16184b88247 0x61e287865a8297) (w 0x7463a285fb0891 0x92166c4fb102d 0x281427d880f1016 0x248c53c42cd859a)) (q (w 0x22f2224c58b1216 0xed41fa44518986 0xfd63fb87ef0aea 0x12ae1a385bd1419) (w 0x14162b6823b0359 0xed42ba81e303a1 0x231406888ba83a3 0x146e06d8a748a33)))))) (q (q (q (q (q (w 0x147e0788a2113bd 0x10e425482e90781 0x16145fb89af0f52 0x1d343a186b1122e) (w 0x18440028ca10936 0x27c21e0c12f08fe 0x13cc01e449b8586 0xf24239453182b2)) (q (w 0x1e7c13286e288e7 0x1e043bb8a590532 0x78c2ba82e116be 0xeae00583aa8533) (w 0x11e20fec66503f9 0x3c42c5835b0926 0x27ac4b3815688f3 0x1e743ca879b0d62))) (q (q (w 0x4843314157800a 0xe640a68153070a 0xd3c1ab87150d62 0x142ec810f0f3a) (w 0x55c2e9449388ba 0x14d622e83b50ae2 0x91a2adc2151931 0xb42f14565933e)) (q (w 0x269c53b8c6109ca 0xb8410f44e58a82 0xa4e2858292843f 0x159e1b080770ead) (w 0x245c39580ff0d7d 0x1a9c35683b31236 0x1e8427581511612 0x3fe0978611000a)))) (q (q (q (w 0x15be08b8ca70f99 0x2a641e28b7f0661 0x217a1e2c5410ab2 0xb2c64a45a18082) (w 0x189c10a84610a0e 0x15bc08b81f10f9a 0x210c32b45078382 0x141e19385068b57)) (q (w 0x1b2c0a6891d0d41 0x184400286e10202 0x19409787a105c2 0xb5c3838a3a8b6b) (w 0x1b94062805e85af 0xbe4560839b04da 0x248c35789670e16 0x1bec380891b1326))) (q (q (w 0x16ee1ad80ed01be 0x7a437286351519 0x143449189171582 0x243c35486a704da) (w 0x1240a887371316 0x16ec18f8b6d007e 0xd6c4da83850706 0xb840978611000a)) (q (w 0x23122ddc0ed01be 0x91404787a90e7a 0x242c48d891702b6 0x143428587dd0dc2) (w 0x1a9c0ed826d055e 0x243c4e989370d52 0xa240a887371316 0x8245b6803f0092))))) (q (q (q (q (w 0x37c170812f000a 0x8742dd88f701da 0x56e4da8383070a 0x194122c4c91189) (w 0x1c2c0a889370cf6 0xc7c380891b0d5e 0x4bc308800502b6 0x23dc07680df05c2)) (q (w 0x4a410e85bb0666 0x23ec252814905e6 0x16ec4da8381014a 0x5241798129043a) (w 0xc7c02180b082b7 0x1ab433d891b0d32 0x32fc24e899f0d4e 0x10e22e800500e6))) (q (q (w 0x19ec0da803908c5 0x141c3899f1072 0x260c5d3407391ee 0x1f7402182448163) (w 0x16aa021c8f700e6 0x23ea039c5c90a56 0x2c41c080a50086 0xccc170812f0c22)) (q (w 0x12940a482f30252 0x1f740da82d88087 0x1cc47d8c35058e 0x62a058c97b014a) (w 0x65e04f818d032e 0x1f740da80a70131 0x14ac58a88fb058e 0x2c46208197186a)))) (q (q (q (w 0x26615781c112f6 0x2cc43d68431039d 0x26441c850f06ee 0x272c4b3815100ba) (w 0xe445d387010d5e 0x56c1a683570086 0x36c0978611000a 0x23dc07680df01e2)) (q (w 0x16ec40e84a50666 0xbcc09480e9043a 0x25ec61a40438292 0x250c370881d083a) (w 0xb943d4850d0a16 0x1cc36386a10092 0xccc41c899f0d36 0x129410e800511ee))) (q (q (w 0x264c0a482f30252 0xc7c34f89170d52 0xe141c082e10c22 0x1a9c48d8ba70706) (w 0x115c505812f029a 0x1aa435789930e26 0x10e0978043029a 0x1b9c0628a970591)) (q (w 0x1434386e5060e 0xe0c1c286b10ee2 0x2663578713072e 0x29e47581f90789) (w 0x2642bf88f3121a 0x248c193821d0992 0x1b9406240998d52 0xe0c04c88d1119a))))))) (q (q (q (q (q (q (w 0x141cb8939070a 0x1ac43b886af0e26 0x2c6097814d0a62 0x18a40628a43059d) (w 0x234426988cd105a 0x56e0a484a50a5e 0x3143728385041d 0x182c65241cf800a)) (q (w 0xc9c08b87cd0612 0x206c40c81ce84db 0xd841a9815b04da 0x70400280b1069a) (w 0x1a7c65a83271672 0x14c435887710d4e 0x206a058c12f029a 0x1f6c27d84c90a0e))) (q (q (w 0x24e415f88d1106e 0x14c4058835f057a 0x1a9c357869f0e26 0x2ce409784a5029a) (w 0x2a4424e40b1864e 0x141c41b415b9492 0x206c0ad803b0fb6 0x1426488c309f6)) (q (w 0xc9c0978b39094a 0x2c4c167415b8126 0x2ce40ad89ac857b 0x6520adc093064e) (w 0x259c164c0c509ee 0xa2400f891b122e 0xe6c4c5870b0e26 0x9441af815b057e)))) (q (q (q (w 0x4bc308821d000a 0x259c1c181ce803f 0x14389828904ea 0x9461c1825482b7) (w 0xe5c3b4827100f5 0x56c002820f015e 0x1ac40a8892d14aa 0x1d9448b87710e06)) (q (w 0x18440978251039e 0xe1432e899e80f7 0x54452a892d00f6 0x1d9438186b1122e) (w 0x94400281cf0ee2 0x19f203dc611025e 0x195c1e6845d0a12 0x172c23088c10c4e))) (q (q (w 0x15bc3e684c903e2 0x3740708819119a 0x36c193812f0382 0xd3404c898a84ab) (w 0x1c136806d14aa 0x2ce409780051032 0x125c00f8cb5064e 0x129404983e309a6)) (q (w 0x1ec27d852f0292 0x2332138c21d003e 0x29a16cc4c909e6 0x1941e8868f0ae2) (w 0x134c460845d04e2 0x14bc1c0825505b2 0x2ce40978149094a 0x32d4193801f00f6))))) (q (q (q (q (w 0x20d2053c21d0126 0x13ec01d88190a0e 0xf8c65f84d30fb2 0x524252852f000a) (w 0x230212ac093025e 0x1ec053825505b2 0x26b2053c01f043a 0x9561938b390992)) (q (w 0x1f3414684f7130d 0x9c62758327000a 0x32942f0860b0611 0x17a16cc327196a) (w 0x874002839b0132 0x23cc308812f04a2 0x28e41f5815080bf 0xa2448b86ab12ce))) (q (q (w 0x17c385870f0e26 0x141b080e701ba 0x206a02fc8f3025e 0x230c3d0805f04e2) (w 0x29c479825509a6 0x2c406d801f04a2 0x52430884a50a5e 0x32d41938b39025e)) (q (w 0x28f441c401f8126 0xf3433e85090a1e 0x1f340f884610c4e 0x4bc0e0856f022e) (w 0xccc26488c508ba 0xc9c59c88fb094a 0x1d94598405f996a 0xd3449b40998d3e)))) (q (q (q (w 0x19416c880310de 0x1ac40a6815101b6 0x29e19380050e2a 0x246c3558a550329) (w 0x102c385870f0512 0x1d6427c84ed0566 0x1e8402f881d014e 0xccc47d84c9118a)) (q (w 0xc9c59c801f11ee 0x140218093196a 0x4bc30884a5043a 0x162c2b8871e803f) (w 0x96202fc8cb129e 0x6b2053c5410a3a 0x14ac1c587fb18d6 0x13ec09840b18a4a))) (q (q (w 0x24c1ad80b10fc2 0x2c5405289a70656 0x2d6432f85bd1672 0x2c630881c109e6) (w 0x1d7c05a823d0b49 0x6943a387c1013a 0x19341c58c410336 0x14943fd85090702)) (q (w 0x41457640e78a56 0xa2c3848773017a 0x8f4120807f010e 0x2ec05a8425084e) (w 0x27430a84c9134e 0x36408287de80ff 0x6c305860909f6 0x21e26481f30e12)))))) (q (q (q (q (q (w 0x1fdc486811d164d 0x2d1c48b87bd034e 0xcf43768a590146 0x4140c482fb0f16) (w 0x5ac06d849f022a 0xd6c3158269025a 0x1ed204ec1b50126 0x21c250849f0ac2)) (q (w 0x84c0d1819f030a 0x27412e82d100fe 0x184425281b50136 0x24c17085d10c56) (w 0x117404c87e1134e 0x1fe28484c90fde 0x2812043c2c70341 0x192404387c100fe))) (q (q (w 0x1fec07385eb0b96 0x70428485250a56 0x269c049835b094a 0x1fbc22e80990fc2) (w 0x1fe30a80b10992 0xafc011898114c5 0xbec17c83850706 0x296448b83970736)) (q (w 0x14cc3b887650e2a 0x11741708611000a 0x4ec1e884ae8137 0x16242ab87f6813b) (w 0x180c30b85d9121a 0x1cc2f586530b6e 0x11741ad83a50702 0x26a051c4c90fde)))) (q (q (q (w 0x269c049835b0ff2 0x1fc405884c90fde 0x283c0118786816b 0x1844002873902de) (w 0x1b844cf835b05c2 0x1415f84f71746 0x3ea05dc50b0a1a 0x2f636686a506ce)) (q (w 0x102c4a485910bb1 0xbe401180bd0f1e 0x1c3448d899305f6 0x5e44bd80a30e16) (w 0xb84308821d000a 0x117404c87e106b6 0x143403f84c90fde 0x1ef405d879d0a16))) (q (q (w 0x269c04987f1016a 0x281400f80b10ff2 0x10743fd40a3803e 0xe04370807305b6) (w 0x28c38a8397126e 0x1fc05a850d0a16 0xd6c22e80990fc2 0x269c26480930fde)) (q (w 0x1fc43fc80b1000a 0x1b8449b407f803e 0x14286850b09ee 0xe72051c35b0e2a) (w 0xe0c15782bf011e 0xe5c1cd87ef070a 0x1fe430880050136 0x8c0ed87030e2a))))) (q (q (q (q (w 0xb8452c82fb05f2 0x1fe405180870f82 0x21e00f835b0162 0x2c4043845d129d) (w 0x3542734087803e 0x19040fc848b168e 0x10042ac85570c8a 0x162c3fb854105ee)) (q (w 0x7c3f880b10b12 0x23b429c408f80fe 0x2d61d785b70b92 0x2d043fb85710a95) (w 0x12b205ac3af016a 0xadc05d8987079e 0x176427585f7057e 0x1e740478be1151a))) (q (q (w 0x11743088005010e 0x1f7c1b4826c817b 0x3562e8800d09f6 0x1f043c582af0831) (w 0x1e9c08a81050bba 0x2c343fb8aed0ae2 0x184c05a85b71682 0x25ec27b85f5017a)) (q (w 0x1f840478a050c66 0x1d643c0879d0f7a 0x1fe41ad80870132 0x1fe22e807f0fe2) (w 0x11841e6841b0ef5 0x15c43ef86b9022e 0x1fdc305853d09f6 0x17440068b41161a)))) (q (q (q (w 0x172c06a4087864e 0x1fbc03f8093010e 0x1fe3f884c90fe2 0x131c3fa84bf0fe6) (w 0x196404540878fe2 0x18544e28615010e 0x17440588b42810f 0x23e0688b108117)) (q (w 0x1fc410e808b12ee 0x12fc3f9408b864e 0x23e04787f0816b 0x23c4bb807f1685) (w 0xc9c10e808b0ffa 0x131c3fa407f8656 0x1fe19587f100fe 0x245c17d809d0745))) (q (q (w 0x1e743c88a590146 0x22e476805f0772 0x19ea047c07f0c29 0x31c44cf813b0046) (w 0xc7c3a582f905f6 0x143818a590646 0x28e2011c61105c2 0x298c1dc8469013a)) (q (w 0x299414a82bf0176 0x1ef402f85dd17c2 0x8c3ac87810f3a 0x14465858b0ae2) (w 0x253c22e88cd06b6 0x6ac0dc80aa8047 0x190441480d70362 0x147420086450c8e)))))))) (q (q (q (q (q (w 0x82401185411682 0x26441684c505e6 0x18ac59c8b5908ba 0x19844648b43129e) (w 0x1fc04384cb011e 0x27606b81b080bf 0x191c320882900a6 0x14741eb87090c8a)) (q (w 0x232459c85411682 0x20b426884c50cc2 0x4fc49a40538996 0x15ac38486450c8e) (w 0x2ae26884c5161a 0x23341ad82e10115 0x232c27d845d0c22 0x28c04d408b929e))) (q (q (w 0x265c2a6409b86b6 0x26c397878107f2 0x22c2db856d079a 0x20440d980ab0a7a) (w 0x8c2c584fb0ae2 0x20b402f80531196 0x2d0c4a7845d0132 0x2ce45ac88cd05e6)) (q (w 0x23c33088c90c56 0x8e03f80870996 0x177402e82af1365 0x1124393879307f2) (w 0xf345be82b503b6 0x854230860b1432 0x25e440887cd194a 0x11742c5857109f6)))) (q (q (q (w 0x2c404984cf1192 0x253c5a1807f1196 0x8c3f884cf1192 0x14c19280a680a7) (w 0x18ac048807f0fe2 0x24c4a783e3134e 0x132c04340238046 0x8e03f802300a7)) (q (w 0x234a029c07f00a5 0x8c02987f116d6 0x14e51783388047 0x17e19384cf143d) (w 0x1f8203fc4cf0fe5 0x59c28485210be6 0x24c04884cf0ffa 0x17e03f802300be))) (q (q (w 0x1fd4473832b1671 0x4e44ba405f80be 0x9c2b88952810f 0x22e4718023004f) (w 0x144c28a83d11711 0x142f983b11092 0x4f400d408f85c2 0x20c40dd81ab027e)) (q (w 0x35c1ad8501011e 0x19143208093083a 0x13444a984230c8e 0x150428e82f7014e) (w 0x8c24b808b11c2 0x63c3fa832b11c6 0x17c2e8862b11aa 0x133c3fc80268037))))) (q (q (q (q (w 0x133c3ef40278046 0x6c013807e8117 0x7d401a402780be 0x6dc290822f0e36) (w 0x24424b88490fc2 0x24c1ad80230c56 0x150465284cd099e 0x21c51b408f8cc2)) (q (w 0x22c04780db045e 0x133c3fb84cd0a02 0xd6c013807f0c22 0x8c24b809305c2) (w 0x17c00d85d10c56 0x1fcc1f487f6804f 0x133c05389530ff2 0x125c0138327134e))) (q (q (w 0x17c2e8862b0046 0x133c46a401b8036 0x6c04181591362 0x13cc00dc023092e) (w 0x2dac19940278046 0x9e0118497004e 0x1ec438189170c19 0x26c4657405f8f7a)) (q (w 0x8c24b801b004e 0x12ec23086728037 0x196430f86eb0c76 0x13d43ff87df004f) (w 0x24400d802309e6 0x1fda011c01b13a2 0x1fe2c4858b166e 0x148c2478343062d)))) (q (q (w 0x22e2d48944810f 0x23e31182ef168d 0x160c13482a30ad1 0x6c26280228137) (w 0x8e22a88c88037 0x289c3a781bd0fc1 0x1e5c3198c310bf2 0x1c34388891b1246)) (q (w 0x15cc2c5845b0e16 0xc140c640a38ffa 0x150459d85590062 0x6dc0b185ad0157) (w 0x58c4cd1706 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,309519165886850772881323008007),(2,67),(3,207993875794555023565875363844),(6,1966243),(7,5111761500558420012526776698372296),(9,3210116313280722411545),(10,119860593524871),(11,3726625148993387438105),(12,119860593524883),(13,1384472),(14,15973761121),(15,92915242819609),(16,11953868503918762827785),(17,1139533865390080096),(18,310367594950881517834515381510236681871385),(19,1139528914567446685),(20,1387177408264028196),(21,20828606356217920564011102977703973503342776295558),(23,98967322140813),(24,116561655931021),(25,64681257979041852273532953),(26,8449626715836416032917),(27,1153060607123431581),(29,309514329482501458472519041049),(30,138546787311701),(33,761161669178466329),(35,2810220601481205726675228388967279704328781860),(38,15167725703),(39,8338892204900095426697),(41,4237311749177297981555786200275051154778791982),(42,16174719129),(43,549711271242537766876087525511),(44,132506520830152),(45,968366839288701063),(47,943336607208307166850744205316),(48,169328817643556),(52,1630375),(57,13893091487),(58,31434764813871285134458897),(60,309517049491862665987245850668),(61,2535581006945450578910865917157397),(62,55616491376532992417734791),(63,6051216672047154176024),(64,911223009280366027766162071560),(65,16912449632),(66,279807093602304729303834894341),(67,1139534965237276859),(68,6789117975588439728263),(69,16980418765),(70,170159960956095201538446178750666138394644),(71,1139536613900509331),(72,1335320),(73,1474612),(74,8458398706491256149789675197210649),(75,524943402037294886083166781524),(76,53332153073695),(77,68311171771734023971553416),(78,41542959242559109102093277577377661070),(80,8412530502476195242009),(81,326708460838362959050542306231766816727064),(82,16174792801),(83,636377351374789779191991017641),(84,262473816841721165510632218644),(85,4787215707080234908200732101705885),(86,131402243891334),(87,309517049934625056153189687313),(88,38053715446452579529764370450226602141),(90,117108189610008),(91,62870046294216368882516103),(97,2150098843603384418180325745795078),(98,1010265462141191375150966825026),(99,138554371768461),(100,126033542186047456325828627),(105,15680241429891131187217),(107,9224389968032534266011),(113,92368641335345),(121,1396163716596441095),(123,140752186753183),(124,15717068780757343856017412),(126,41875306786513269851882659837160792089),(127,1393940871913751133015030739084612193086406660),(128,144295842289559089481199881114190740627465),(132,446467747108714165756422667960787782508550),(135,4169459615996366520368),(143,381133865169741786976287357862539929395225),(145,30527332525343722908581896),(146,127247891591639976254971929),(148,9334863232798682423321),(153,567032155258911508934968975513),(154,32038969419713175794016260),(155,8191196629828961018006),(160,968373436358566035),(163,1139536614974398628),(165,34155991655665920974725142),(170,307634867959649230772222937641626108084244),(171,913631789364190093778268749849),(172,16979255381),(173,794795288322518689197960036377),(174,123707139096728),(175,12544240881519320178708),(176,9335079439123485098071),(177,6678505075586893078685),(180,11843341171760447528982),(182,348491019297558254292281344913932467585169),(183,531458844917121046),(184,549697972062271710891632468118),(185,9445818464105129156777),(186,549711270910478348705445650567),(187,51177306242105847302383458256748167174),(189,2393574425531799634100021004328989),(190,1387164214594281513),(191,13134635782615975370788),(192,1860051520645808150),(193,4638725161255325708640665357180290271344402457),(195,34155733464316877620977695),(201,9445872475962495828130),(203,61964495758257750625460372),(204,8228094621026117386380),(206,8449117745848080736281),(212,23689920560),(214,1153054011731583152),(215,3468379739159903068185),(221,725163659088871452),(224,163),(226,423386195809214484),(228,27112800355),(229,27381235811),(230,138554573168781),(231,7139717699651274885052054347546649),(232,3726625148993387438100),(233,16980418723),(234,815249399021543461),(235,14906410432164667015209),(236,14906410432165137170495),(238,51509734987502575367690101888523583492),(244,1540298698364862486),(245,3791264171950970227739911876054351335330488324),(246,111225344864159682557190192),(247,6896742252450792412416171626037285),(254,139104396026024),(257,810742502202318980),(258,1139527816062607517),(259,37887338825617033654401516684835102886),(263,2535581006945450578922962021638169),(264,563014828768534550),(268,623994324130690157362028282024),(269,9298240002969432326308),(271,508962286787174429),(273,83235006773143131919107075359772131980030263201624211031635304854471040958473),(274,163279154626568),(278,99136086532888357612363801),(279,41875550212570344838023781325416407188),(283,124809201172684),(287,900803498021822473),(290,138552760303688),(291,279796514062316369574277357590),(294,472949921051459262882946195596),(295,4169292956418183430161),(296,68727396065302),(299,8518921552699588473882118044794943),(301,132497661419545),(303,109957605916744),(304,16980361279),(306,11363757328498919055401),(307,84627943648308485461057558),(308,102266259734690),(310,959370086871015581),(311,1387137825576951828),(314,53337808911876694850844181255770284038),(315,13134550210374361653293),(316,89464237222577361335427080),(320,132506252026001),(322,8818561597860631429255),(323,9445818447611515347106),(327,13577312602188096593959),(328,107599010185720359486521405),(329,12618104424505784590358),(332,549917076525257503315545988197995512242217),(334,1860034479557951510),(336,594274089346039146732810502280),(339,89464347903039054343880729),(340,1955580071587468197908),(342,1013432526067826774),(344,1819630178432000029),(345,792315781208162599688567537693),(348,4612154417530397818888),(350,4868328011009155263288088823324829),(352,64685353223780759960363033),(354,4169450589554852831249),(356,32156849870679719500040242652570370458287287091204),(358,37887054809972280648489131209585754153),(359,4868276012389459831964729418703005),(361,132506520559789),(362,1135039612551176399),(363,5192920853161189769075268754063505),(364,815247751164166292),(365,140752388317374),(366,124826203092707527883415611),(369,1387177408666705956),(374,815249950523097250),(376,102266662445202),(379,1949925),(385,16175079643),(392,119996218102232282371923972),(396,170428463366166),(400,1261048029516038161),(401,1396180759832076326),(408,8449568155846047080612),(409,138552828133500),(410,1974501),(411,8338892204900095426694),(413,105016045478050),(415,14499438108649850052614),(416,72541747719780215866728457),(419,1974498),(420,307042076661112988414421516332),(421,623994323798576687746836136068),(424,53174799185892145231764116699022016518),(430,484618917385840316845448570179328858570756),(434,11363757328498918924313),(435,1396277518532935699),(436,851279847053607069),(437,31435797858561011438977065),(438,111225344864161881848938569),(439,5111761502976382183584644889575581),(440,31434764813864688064708633),(442,5132016674573996467982646822371460),(444,132506252345520),(445,89464679944432381115809817),(446,828758550046343313),(447,16175079608),(452,562164084371668669231604741025379803037721),(457,9445872513896116666527),(463,60449501097045838499487769),(464,464165919959773915775942340518130511003689),(467,887298196832829572),(468,6287762404088583221878367870566404),(469,76472897005353140395344005),(470,124804368744580),(477,8338856175002692501651),(478,4645211605476261716661450556080152),(479,11953868503918762827780),(480,37552841063956165616520950115872219156),(483,1031444175731146949),(484,954875284611965060),(485,623994323798635247736668389544),(489,1468216364308684806),(490,1135039061720694881),(491,15369552038),(492,114859316620751259287593005),(494,132506520838351),(496,963883583378350214),(498,13134536697924534214661),(499,623990998182458898467934445593),(502,4095654608808867905580),(504,1842030525939138604),(505,1261055727171215377),(506,54502972711793141401517034299547910152),(507,8855513638850856059080),(510,6936754982421794029713),(512,1876175),(516,128456817451800197893267464),(517,15053020595190753755202),(519,8855419053362740609158),(521,3726634145196720463891),(522,131404123177122),(523,8080529676185585819798),(524,828759099802001543),(529,623994323798635252136325742724),(533,15369609357),(534,9482765982252259278944),(537,9445750901312410894495),(539,16980025501),(543,1080989268317118505),(545,140752589643966),(548,126035128889807458127020068),(549,140754468593854),(550,14647043593583743614985),(552,123159731503176),(557,175929444237353),(559,170430141210655),(560,13288988841),(562,33618351529817106149593891118894080026002034335766),(563,279807093602250689957939453977),(564,188022797295635),(566,1878100008579719250),(569,567044850123850723992247009412),(572,37783101282028116576215065),(576,32039670540121858879045636),(578,1157557611426259140),(580,376377297441712319774476017688),(582,423386197889777689),(585,18777576772945426987371978188172501012),(586,981902380739747986),(588,1139534415011184664),(589,13577366650333441073193),(590,1261048029516054545),(596,11437999191448349106226),(597,17181843646),(599,1540282755446259734),(602,9445818464104860745873),(603,17181941933),(604,31433842382078812268707848),(606,75566682269498885455364246),(618,1139528367697264668),(620,5132014195067140420346216924758069),(621,144294679154210597108698960015216607404038),(622,10404391531424638009371),(623,563017030878871612),(624,1153060608197542061),(625,3210102804130436554759),(626,8449577176240515096745),(639,9335133490563202809943),(642,77380144857949219730170025),(648,1585320400450560031),(651,262472306053458110236139733022),(652,7896107282439410253896),(653,153941628231705),(655,20771581020942127012584539146558840854),(662,1008928926440464542),(664,6510272597),(666,2292184664666189835822025727877145),(671,596755108392360897448134639641),(674,531471488830922777),(681,3505205672211856277508),(682,7464659662955549919968473066577928),(683,8707894651365021622478),(685,132506319184041),(686,436896998315393055),(687,8818561598410118725766),(689,767590833813747878983841153049),(690,67128305961888817216194359846865412118),(691,37783101155903134801010710),(695,7859141737248850215069),(704,3210012724991264759828),(705,102266125492391),(706,1860110897226899481),(707,13577884560991651110985),(710,633901773896662856317873365173),(716,29319919473868719998050326),(717,201218077605934),(718,732933046185504256289761730596),(720,56826646978078644877256099149243424777),(723,16980517093),(727,623994323798635252136325742727),(728,125908376952965),(729,1135039063399170220),(730,17614238560737193540185525214874116105),(737,68916667739741308687400985),(739,11363649242107861958661),(743,139103321735327),(747,130870389266233430349496345),(757,140753461821537),(768,3468379745757778223129),(782,1017931176953036937),(790,139103590260905),(794,1837528577726857282),(795,1153060609606852813),(798,8855193846989065691166),(813,4169401061504159547433),(822,1751936540138848260),(824,29319661214948087363190792),(825,1139514621251829917),(826,3481897),(827,2433305),(828,124824616366432827151122451),(829,1823994134176776196),(831,1842008532686258180),(832,267426484283635815526437519368),(833,29139004497942),(834,1031448573240516772),(836,125909249663140),(837,257517825333530544712202788872),(838,34156139369251541321482288),(839,31435023117833409453539336),(841,10330568534579856220180),(842,1080967272178917461),(843,911196410662007376466395594776),(845,1769972931565568044),(848,93702598237101348761026566),(853,3449113),(855,3514649),(856,3547417),(859,3318043),(861,828761849185280148),(865,3252517),(868,3252519),(873,3449129),(876,3547433),(878,14794766178158820032578),(880,14942340130748496445506),(881,1819512527466643500),(885,140754468716706),(888,138004749713570),(892,138552692973597),(894,3449143),(897,3547447),(899,12819210398),(900,1017931176953036934),(906,3547457),(909,9445732860525622345887),(912,26296830039966268799524884),(914,8818561598410118725765),(916,1396256636872384534),(917,3481929),(918,4612194980714644938793),(920,15385134061506068627506),(922,14610298737421724516418),(924,562984041838952484),(925,4169459609948582821929),(926,13134590742770001485897),(928,111225344855139287552073769),(933,170430141087763),(935,170430141186079),(937,131951059410985),(939,4169234399177667166216),(942,9445872508947844579485),(943,837766848812695697),(945,954843394345042004),(948,170430141284371),(953,131951194325124),(954,11806479219254102499369),(958,3481957),(961,107598382910851807147368453),(962,1135023664933904414),(971,3481969),(972,1974371),(976,436896997912944662),(977,1338770269389297339037920937426948),(978,1531270607113715731),(980,1540278906820018201),(981,114861087508177387602190381),(985,130856783405215),(991,56826890384325049247278468474989518852),(993,37783101282028116575985681),(994,9445872513900076630220),(996,423386198627786759),(997,1540278906820042759),(998,6789217066326523355284),(1009,15053020599039514230850),(1010,34156213156237182746738736),(1014,62870636635070971340005509),(1021,981897982155882520),(1026,14362935459),(1028,125908511170695),(1030,983027758704023976658423955460),(1039,1153060603700699293),(1040,1261048030455603207),(1043,16174719145),(1053,981897982156251301),(1054,30528070408617471045214230),(1055,1085491220153868433),(1058,109961766567999),(1059,20771337532983820851159295846537904132),(1061,140754468945981),(1063,228700096479240),(1067,1139543212245557345),(1069,8195004637900328269428951198679084),(1071,6936846554941240829743176165302278),(1072,33615797797734080989287648863071428972138501382188),(1073,860284847150874779),(1075,1080963426908545158),(1076,279245718563242001),(1079,6936804533563708219540),(1080,1126030763156365502),(1090,309519165886913842518499491881),(1099,15100977321),(1100,564557484216872355952596328596),(1101,175930249560117),(1104,963857187447447575),(1105,32038969473756369778688004),(1106,126034243319974085320417305),(1110,981901280825409620),(1111,1787965337627713540),(1115,126035128867289459990233148),(1127,55617266207344130883035289),(1133,963886876879233110),(1138,1008926177124515936),(1146,1080983771162443888),(1148,1139543212849496240),(1150,21475328031),(1151,32039854985043498058178566),(1152,132503232118936),(1153,1032479775865302696978226421780),(1154,6936804533563372576901),(1155,12618104422856248696854),(1157,3416421),(1158,14020088513050473963580),(1160,12618009843414641926169),(1161,11363577188362718978073),(1162,1387155418501259289),(1163,3383639),(1165,3383607),(1166,2547993),(1167,4353710853711087190036),(1168,4353814441452198109206),(1169,3416445),(1170,3210102802481169088534),(1171,131401304367238),(1172,15973376166),(1173,153937466564628),(1175,1071904544230940680),(1177,1396180759832076310),(1179,1819630178902294588),(1183,13577312604388730871825),(1184,8782592875430738974736639282454553),(1185,1387154318519672857),(1186,2072812),(1187,564565040593572290088397963421),(1190,10268344392),(1191,5637734424),(1193,6443040792),(1196,1878059875465732132),(1198,1715904446934171684),(1199,881445952805698026144964837385),(1200,792315781208194131483163115549),(1201,3416405),(1202,2878016373708751700007),(1203,3514721),(1205,262463237744544753136515039236),(1206,8892348559309915103394),(1207,72543998803600184572494024),(1209,77380034118929732891557912),(1213,120410818732189),(1214,7896017197252722999317),(1215,2531609),(1217,20871364656),(1218,8855126288044705611828),(1219,262470492037476332793191841836),(1220,846777897163399315),(1221,270242367599198216),(1222,106397573658627413702680644),(1223,1002816059322052934992117514246),(1224,3468379744108309430294),(1225,3416373),(1226,279256165802983460),(1228,25692699239112873404039188),(1229,3136315825087020564500),(1230,10268360776),(1231,222108462866476),(1233,3514709),(1234,2072760),(1235,17181352105),(1236,1017915781911224482),(1237,15369265276),(1238,1080980467190988897),(1239,10330559509787341668357),(1240,1139528367697231896),(1241,6973684508163130572936),(1244,1139528367697362984),(1245,1135024760351801373),(1247,34088081997846),(1248,95668787273862),(1249,954864831465685016),(1252,170975736021012),(1253,3514711),(1254,797170121071312916),(1255,31435797822528365793714184),(1257,175929444237329),(1258,71946615422696261560994911438455848964),(1259,1012731972786194011916152782854),(1260,111225344864155832655675433),(1261,1540282755446382662),(1262,116558702551137),(1264,911196412728114770315634802768),(1265,169328817643540),(1266,209460992057364),(1267,175930249445405),(1269,3449161),(1270,391839557940879368),(1273,140754468847838),(1275,567042432309113992829350510724),(1277,1396180759831846931),(1278,540419908648873741938555594438191997984789),(1279,3023145),(1280,309517049491862665985031053318),(1281,122609238007904),(1282,702645113142911000),(1283,1157556511042060466),(1284,954846692275658776),(1287,279256165802983444),(1288,1153054011731607725),(1289,77380550699847784177729740),(1292,1022418282630906004),(1293,86871686938654),(1297,25692699261630871540932613),(1298,138000387637410),(1299,8855337958878606925848),(1301,77380107892385333780930710),(1302,1711436586065731629),(1304,8707894651362471149736),(1306,8449626694393858932872),(1308,1787965337157812228),(1309,77380550699847784177467564),(1310,137453853073567),(1312,99135643779503741924089881),(1314,76171182140329097063276692),(1317,1153052361390342310),(1319,9335034403677772824780),(1320,1261048029516054535),(1321,15089819494550180372486),(1322,153933305790469),(1323,1387155418031357977),(1324,3547445),(1325,8264956589474239512672),(1326,9298185943824139460677),(1328,2535563669437338959767517874429991),(1329,1783483730447679532),(1331,124258102870150),(1332,9334867736398981144600),(1333,2924841),(1334,17247993968),(1335,170430141087775),(1336,72543150154257864512987270),(1341,8818358913334592659613),(1343,900799097895395409),(1345,1139536614974136484),(1347,1265558230038773780),(1349,153934379556871),(1350,1711436586065690677),(1354,279249566853939220),(1356,15369535652),(1357,1261048030589820950),(1359,140754468847806),(1367,1396180759026589721),(1368,1261037034399662085),(1374,1860038328989499417),(1376,208924121587772),(1378,564565040962561218607280554141),(1384,9445872513896787853474),(1385,1135029716073283614),(1388,9445872479811256221844),(1392,10920940921525658525704),(1393,108312969494662),(1394,175930249945150),(1395,228700096479252),(1397,89464348029139843910148101),(1398,124808865546388),(1400,16174858406),(1403,16980517052),(1404,1819512527466668073),(1407,981902380337037398),(1411,238045945315336),(1412,31435023117832309941911560),(1414,1949922),(1416,14294892568),(1417,122057536118943),(1418,16175054945),(1419,279244069295800328),(1420,32519615815150316170870776291770212797987491790892),(1426,1004420928631373854),(1431,132506118184999),(1434,16980517048),(1436,1974456),(1437,15839568068),(1439,118208774864936),(1440,15973785697),(1441,5772050456),(1442,1157541660789178452),(1443,137454323122354),(1444,169876224393236),(1445,563012082606710825),(1447,131951663906900),(1448,140754267545822),(1450,7564011834922329391249),(1451,9445872513895646904477),(1452,131948912214040),(1454,140754468331679),(1455,107598235323386772274618404),(1458,2072764),(1459,2072637),(1462,19948973304261589440970756),(1465,17181352089),(1466,13577312605488242302993),(1469,950360688592978068),(1470,846776247694598292),(1471,1135039063399170237),(1473,1843384),(1474,1139536614974202029),(1475,3136225748696426758169),(1484,11363649242107862130708),(1486,1071965575448985769),(1488,124259243729031),(1491,1396163717401845785),(1496,16980082797),(1498,129757741858853),(1504,89464347903039054343864345),(1510,11363649245956354228265),(1511,12544240880419607224340),(1514,12101532540046194319368),(1517,1441214007326769193),(1520,1711436585125765173),(1521,1441220607819104301),(1524,140754468757692),(1526,32038674249289998237229062),(1533,13577312602189103489072),(1537,1391626030229389320),(1538,1711436586065633325),(1546,208915598770235),(1548,1860051524471373874),(1550,14610330271413866733609),(1551,14610384314611207356482),(1554,99135754523020228232028167),(1555,1080949679992873045),(1560,13577312604388730732585),(1565,1085493419445690537),(1566,981897982156013608),(1568,105014904504479),(1575,810742502202318983),(1583,107599010140684363212816420),(1585,8707894651362471190696),(1590,9445872513896116764834),(1596,1139548706112372898),(1597,15089819494548301324294),(1600,309517049491862665984561168388),(1604,851281496253997222),(1605,391859901389053977),(1616,51676131922945350140352820331382226964),(1618,1851567),(1620,6789217060828495454356),(1626,16980025513)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1562894 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ae05585ad06dd 0xe643e080d30e21 0x1f841c380ab0386 0x15dc00484230162) (w 0x172c26689530abe 0xbdc2608b830b6e 0xd6c1b080930fbe 0x1fd42638091069a)) (q (w 0x1f9c16185d10a82 0x1fa055c7ff0036 0x1d434680bb83b6 0x1f0451387e1070e) (w 0xb0c2e881c3036e 0x6c3f387ef0aee 0x167405d855480eb 0xb0c2e88541047e))) (q (q (w 0x6c3f387ef0aee 0x1c443cb870f0da6 0x8d402e82a08177 0x7fc01883c9084a) (w 0x1fc59d81db0402 0x15dc16185d10b12 0x1b4c00d87e70fde 0xbda03fc0bb0e1e)) (q (w 0x1fc34b80bb8b6e 0x15dc2e887110f2e 0x1fe00d87e70fde 0x172c00783690161) (w 0x1f8420086610886 0xe541c0838705ee 0x1504263809100fe 0x6c3f382c30ba2)))) (q (q (q (w 0x6c0ae87ff00ea 0x1d428087de80eb 0x13343ff84c70fe2 0x1ff203ac7f50156) (w 0x1d62a08075068e 0x179450880c70499 0x193c23781ad0a6e 0xc0c30187fb0ca2)) (q (w 0x19ac1a385bd05aa 0x1f840bd87de80ff 0xa1c284852100fe 0x1944327846f0702) (w 0xb5418186030ff6 0x1fcc30883470b7a 0x24433584c112a6 0x1fdc3fa84c70fe2))) (q (q (w 0x5a45ed407f80ea 0x14843f083870272 0x110a055c6110a12 0x11c434687fb0702) (w 0x2ac29d844f08d6 0xb143f987c10146 0xed42b9858b0982 0xb0c33084cd0fde)) (q (w 0x28e00d87e70ffa 0x1fca055c38507d9 0x12045e783a10982 0xc64037806701f2) (w 0x141f6820b0466 0x1f9c2b9858b0ff2 0x2d2c22c84350036 0x2ac36886fb06c2))))) (q (q (q (q (w 0x162c2b98c31086a 0xd7c1a987930936 0x1fc403a87f70146 0xb0c3ff87f9098e) (w 0x6c3f3807f0ffa 0xfd2058c9530fea 0x1c0c4f5831b0442 0x10ec618879d0f2a)) (q (w 0x1fbc3fb857308a6 0x82c4c1831a817b 0xd7c16180bd07da 0x17f462f80a306a6) (w 0x1fbc1da854b0bde 0x1f9c2b987f9099a 0x1fc3fe858b0036 0x1fc43ff80750fee))) (q (q (w 0x2c448587f5098e 0xe041c38972817b 0x1fd433085b7017a 0x14ec2388488817b) (w 0x10bc29081b70ff6 0xe1c22180790fc2 0x1fe40028381070a 0x11407c8902818f)) (q (w 0x1c0c063831d0636 0x17bc05e849b0f3a 0x317c2a581e50bfa 0x198426687ef076a) (w 0xd4c3ef80b11216 0x15cc051836106be 0x1fc3fe8b4b0b16 0x1f9c3ff80750fee)))) (q (q (q (w 0x1fd426387f10036 0xc7409a831880eb 0x131c24c407f800a 0x20b203ac7f500ea) (w 0xbea051c15902c2 0x1e7452c89d501ca 0x10ac05b87d516ea 0x13c19b85b712de)) (q (w 0x150410c8401001e 0xd6c0dd8b4b11c2 0x238c1708a230a02 0x564041847f1062) (w 0x239c2bb88d51192 0x2dcc049400f90f2 0x254c26584ab001e 0xe0407b84c509a2))) (q (q (w 0xe1c4188383070a 0x13e00d8075099e 0xda4305802b1431 0x1f444c833707c2) (w 0x20540dd87d50216 0xed42c58501058a 0xae418887911c2 0x15e02b817507ad)) (q (w 0x104424a8a0705d6 0x191400880090846 0xac2a08219066e 0x197c47386590106) (w 0xae464883100e6 0x195c09f85410abd 0x1894292841711c2 0x3c39688150376)))))) (q (q (q (q (q (w 0xac049850106b6 0x254c26586131192 0x21e41c084c509a2 0xe1c4188383070a) (w 0x197c47386590106 0x1d404884cf009e 0x10a42d7400f8036 0x100454c8559066e)) (q (w 0x23840ed854100b2 0x56443c8bcd05f2 0x13e17088c911aa 0xcd429e829911c1) (w 0x19ec3ba88e7068e 0x264c48d870d0ed2 0x288c271804f0dda 0x21e4471800505c2))) (q (q (w 0x564041847f0c22 0x22da027c8c911aa 0x298203ec58b076a 0x29bc229859305ce) (w 0xac4f085d50e9e 0x185417b86470b6e 0x246c3cb807d11c2 0x2f6c385870d0e22)) (q (w 0x2ce447382c30aee 0x1402780930652 0x564041887911c6 0x25aa015c8d51192) (w 0x1da418d823500de 0x1c2c387891b0da6 0x15dc1cc8611000a 0xb7c161835f06a6)))) (q (q (q (w 0xc3c5be88e703b6 0x2054194810b1672 0xd341ad83610126 0x23240ac80830056) (w 0x13444a984cb11aa 0x3c03a8091098a 0x3e00d887911c6 0x30a015c2771631)) (q (w 0xbe417d82b7008a 0xe545f18323063a 0x1438a870314b2 0x3a022c35b05c2) (w 0x211a007c075099e 0xbe4027c00506c6 0x2fc2d68c6280df 0x7fc34240758542))) (q (q (w 0x2de07a81d08163 0x2f6142841113ed 0x253a061c25d05e2 0x31e00783e309e6) (w 0x1f843ef897b0779 0xcdc0c3800909f6 0x172406387ef09a6 0x1fcc29782f306b6)) (q (w 0x2d042a0801b0fce 0x25ec3fd40d1801e 0x2a642ac85ad0792 0x17242e5816303fe) (w 0x13ec04c87df0fc2 0x1fbc2af845d0012 0x150400d87f30122 0x344049800f1682))))) (q (q (q (q (w 0x3442648a0881a3 0x2bb400e40d1801e 0xda445b85cb075e 0x45c0078091069a) (w 0x3141af83f081a7 0xb0c00288850732 0x248c4b380d5982a 0x1e743c9879b0e2a)) (q (w 0x31c3f7845d1862 0x3443fb85730b16 0x6c3f387f9001e 0x13cc00740c78fe6) (w 0x1f7c1a6894681a3 0x3662a184fb09be 0xe5c38680d3128d 0xe0406c85430c5e))) (q (q (w 0xcb4502801b001e 0xf8c2ba8b39014a 0x3c06887f1129e 0x34e3fe801b0fce) (w 0x14b404c844f1425 0x2c54052819b0fc2 0x18ac297865f0b7a 0x31c3fe87f3001e)) (q (w 0x34e2a180c701a6 0x17940cd80b3038d 0x16f458a80a50bce 0x1ff4007852f0cbe) (w 0x1fc42648ac48167 0xcec27d87df01a2 0x29419686090bce 0x197c59c83470b7a)))) (q (q (q (w 0x150c06985890166 0x1ff400d8091001e 0xcd43fb40b3818e 0x2ce06387fd0166) (w 0x157a063c27d18c5 0x132c1e440d389a2 0xa1423940d99532 0x6c12e81ff05e2)) (q (w 0x440078b410a82 0xf24242842281cb 0x80c19486150996 0x18ac00d80d901ca) (w 0x3660078b410a82 0x3962e582ed140d 0xca430a84cb092a 0x1504048801b0406))) (q (q (w 0x39e208800f1682 0x2d1c325864900ad 0x7fc1788557092a 0x1504073825d0b5a) (w 0x1034008800f1682 0x157c06c86890822 0x2d042a080b30036 0x15e05984d1001e)) (q (w 0x2d0402b800901a5 0x2cc007801b0a82 0x34e2af8b0c80af 0x2cc27984cb1195) (w 0x2c5202bc00f00ae 0x117c31e40e78a4a 0x3d638a87030736 0x18207cc4d10165))))))) (q (q (q (q (q (q (w 0x1c342ac899303b6 0x29fc2ec839b0b12 0x1d4c2ae40e381c6 0x38c43f88d1106e) (w 0x2772071c0f50f3a 0xd6c0718075037e 0x16dc00d809313ee 0x25bc21584111682)) (q (w 0x1504007852f081a 0x125405880e480eb 0x1d419486150996 0x2402680d90822) (w 0x6c07c855f0022 0x2d042a080b30122 0x1d62a08347001e 0x26422e8b3911dd))) (q (q (w 0x24c19484d1117e 0x20cc1c381390422 0x3c308805700ea 0xd1c46e40578166) (w 0x6c43b83870e76 0x235c5a085b70a82 0x3c02b80b3133a 0x13ec099881280eb)) (q (w 0xca403a882f0b96 0x235c5a080b30122 0x116a03ac00f00ae 0x22ec4ec879d0e2a) (w 0x3c46b8b410b6e 0xb0c03a809306b6 0x6c02b887711ba 0x15041a380b309a2)))) (q (q (q (w 0x1ce202bc05711ae 0x29203ac2e103c6 0x36600780b18702 0x38e00784f31685) (w 0x2c3207ac4f30fa1 0xd3404b40f99432 0x172c46740fb8892 0x1e4c07d81db01f2)) (q (w 0x117427d8c311022 0x3d404480d1129a 0x2cc265800f0122 0x15c5a580930b16) (w 0x259c46680d48113 0x1e6c27987151246 0x22449f879d0f26 0x38c02b800f0b16))) (q (q (w 0x132c4d680b30996 0x15c2a1800f087e 0x21d2044c0b309a2 0x22427980d58996) (w 0x226059800f0036 0x13ec43a810d100d 0x42c4ee40f589e6 0x3d45a580930222)) (q (w 0xb840f1804681eb 0x10fc298898511a2 0x22407a887f1186 0x18ac007801b09a2) (w 0x38c02b85430166 0x2d2c06880d4808f 0xca404980570036 0x2a32023c0b3008e))))) (q (q (q (q (w 0x11c5ac408982fe 0x842023c00f09e6 0x117404c40d1870e 0x157426588b88133) (w 0x134404c88730586 0x6c00780b301c6 0x3542798a1a81ab 0x1744059800f008e)) (q (w 0x3c2798b4e808f 0x2ca023c0470166 0x21d202ac04700aa 0xf34265850913b6) (w 0xc8c1048af1162a 0x78c385891b122e 0xb841ad8739072e 0x11c06c80550126))) (q (q (w 0x15c059800f0036 0x1314023c0e30c22 0x13cc58887f080ab 0x1540078047094a) (w 0xca431b8374808f 0x2430f8659134a 0x134426580d30666 0x156023801b0a82)) (q (w 0x56426881611195 0x131402a88f111ae 0xcb202ac0470036 0x19644d285cb18da) (w 0x1fdc3ff8b410c3e 0x244007801b00aa 0x26342cd4055808e 0x5f414688730fca)))) (q (q (q (w 0x1c344c9834d0ce6 0x1c4c4b3870f13d6 0x30c202bc3870732 0x1b641a6879d1762) (w 0x11741618279139e 0x2ce02a8571001e 0x13fc04c83930145 0x3c04989c3166a)) (q (w 0x196430f85430122 0x132c19981591172 0x15400d8047098a 0x135440f80a281ab) (w 0x244007821f0132 0x6c4dc80550a86 0xccc0ac88b90cb2 0x3542658047098a))) (q (q (w 0x38e1a68af68147 0x28c5ac80d9132a 0x56406a82e103c6 0xccc00d89b900aa) (w 0x28e02384c50996 0x1e0452c80e302f9 0x15d41a3853d16be 0xdaa06ac05503c6)) (q (w 0x23741618b65069a 0xccc4dc857501aa 0xed400d80470996 0x28c45d80551686) (w 0xdcc26a40d5898a 0x35404984f516ca 0x132c19980a31686 0x28e023800f098a)))))) (q (q (q (q (q (w 0x1ffc3f88a69001d 0x35604980470146 0x1e3c29480570fc1 0x294c32c8b650dd6) (w 0x1ff416180b300ce 0x74419687df166a 0xed406a82f3016e 0x3c00287f11362)) (q (w 0x15d402387ff0122 0x6c05187e70fde 0x58405a400f80aa 0x6c05187ff001e) (w 0x3e02a8543008e 0x130c199401b8992 0x11e00d800f008e 0x11c26884c31361))) (q (q (w 0x217a007c00f0036 0x121c38584f7122e 0x3141af867f08b6 0x13ac1288005039e) (w 0x18c035812f0c22 0x88c113874a8037 0x1e5c4f3814d000e 0x1c0c35886d9122e)) (q (w 0x1dc43b2876b0e2a 0x1ac03180710036 0xb0c0978611000a 0xd7c3b881ce8037) (w 0x6c0a887570d62 0x1c8c232401b84a2 0x275c48b86d30f2e 0x89c385870f0e22)))) (q (q (q (w 0x27b44df83990002 0xb0c0978611000a 0x15626b8516808f 0x2282023c387008d) (w 0x23cc57c4057825e 0x21fa033c39b08b6 0x19e033887d126e 0x1c60cb81990ca5)) (q (w 0x21dc43f807b1101 0xf7c2b6409190fa 0x235c03b892e8147 0x21a2059c87b117e) (w 0x6bc41940b5825e 0x235c05a87d6816f 0x5600a840e816b 0x20ca06ac5c311a9))) (q (q (w 0x208c4158837004a 0xb0c4f640259072 0x22f4473883100ee 0x3ac05440d990f2) (w 0x38e29488308153 0xf445008a870d25 0x1dc002868b079e 0x1ca451640eb88fe)) (q (w 0xa9c4b586610a42 0x4bc00287010dae 0x1cba07ac2c3001e 0x3e6612820d0bae) (w 0x3ee007812f160d 0x8b4234841f00a9 0xf3c07d872f0eb2 0x1400384870d16))))) (q (q (q (q (w 0x27b409785670a5e 0x3c16180f900ee 0x1e0c5358aea80ab 0x162c161800f00aa) (w 0x1fc22980aa80ab 0xd7c575822d0936 0x19d43958797182a 0x1ab449188b71236)) (q (w 0x15434986a90d4e 0xb0c007812f0c22 0x2fec05540558b16 0xd74570849b13f6) (w 0x19d43cb8c1501ea 0x242c491891b122e 0x1aa435386ad0d5e 0x3c03b812f0c22))) (q (q (w 0xee40a8858b0586 0x4bc4f6882d00aa 0x232c466800f00ee 0xd3456c40558586) (w 0x36c25c898b03b6 0x98403f40ab825e 0x4bc308835d0a12 0x19d45708aeb001e)) (q (w 0x2baa07ac91b122e 0x47a07cc9af0cee 0x1e74277890717f6 0x1b6427e89170d5e) (w 0x184400286cf0dae 0x305207dc2c3025e 0x1409a896b00be 0x245c277885e80bf)))) (q (q (q (w 0x3840a786a709fa 0x2b84119820d00be 0x17e09780f908fe 0x52082c2c111ad) (w 0x4240a940198032 0x1aa439381511516 0x108a084c077000a 0x42e2a082190e4a)) (q (w 0x8341488a2d0ac9 0x31ec485892300fa 0x114c20586e10306 0xb0c23384ef08b2) (w 0xed42b9858b011a 0x2324471887911ce 0x21ea086c00511c2 0x44621f887f0ae2))) (q (q (w 0x45607784531901 0x1a2208fc12702a1 0x1bc45a3412d8a82 0x125409681ff05fe) (w 0x44402810b0822 0x42e2a083270abe 0x51c2d483010c7d 0x17343108a4e8263)) (q (w 0x2a6418081930c76 0x42c5c281310792 0x20142a0855f0012 0x24c30982f7064e) (w 0x52426983351706 0x267c434410b801e 0xe405c867b0faa 0x9ac13e80ef01c2)))))))) (q (q (q (q (q (q (q (w 0xffc2d983c114ce 0x7341d78405080e 0x142ac8a99025a 0x238c1f185410a86) (w 0x133443c800f025e 0x299c02883d681c3 0x7fc54c80e107fe 0x21e4023883102c6)) (q (w 0x21641f185410126 0x140440a847f11c6 0x172c26688e7001e 0x29c4d340e1807a) (w 0xbda053c093064e 0x133446480a701c2 0x133446a8023068e 0x20c2053c5410216))) (q (q (w 0x1b5c357811f14f6 0x15640ed81ff1782 0x279c2ea88150b12 0xb0c092870f0f2a) (w 0x150404988e70aee 0x21e445e807710b2 0xd1c2db8083001e 0x24c272854105ee)) (q (w 0x1752070c4c10986 0x1e544a285890176 0x239c2bb82c3024a 0x22f443c80e103fa) (w 0x29c26084c309ca 0x2052053c093001e 0x22f443c80a9086e 0x238c464800f0986)))) (q (q (q (w 0x24c26080a711c2 0xdc2054c093196a 0x15b42f38209055e 0x193c2a584bb0b12) (w 0x12ac301853d0702 0x3c32f83470b7a 0x130c26088bd0aea 0x21e42ba81091216)) (q (w 0x130c45e83b5094a 0x209c00784c111c2 0x7dc1be40bb8126 0x16c43387730f9a) (w 0x174340405b8282 0xb2c124853d079a 0x38610a8ca508c2 0x1f3406d890315cd))) (q (q (w 0x16c418812701c2 0x15c41da8093064e 0x239c3e187d50b16 0x130400784c3117a) (w 0x484095811480b7 0x21e4086808d08ce 0x162c280881500b6 0x2a404180bb11ce)) (q (w 0x22f446488e311c2 0x1425284c10986 0x119202dc0a7001e 0x9444a087590f3a) (w 0x18440028c7b0e46 0x18c161847f025e 0xba40b280c8811b 0x217c51c86b50ea2))))) (q (q (q (q (w 0x13f42778c1f0dba 0x305423f812f000a 0x1e5c24d8c31086a 0x217c3a887551246) (w 0x18c04684fd09de 0x11c07d80f900be 0x4bc2c585730586 0x11d40b6404788fe)) (q (w 0xe0432788690faa 0xd1c2de84ab0c06 0x235409788590cbe 0x21e402388e7001e) (w 0x140447083e311c6 0x17e00788d5007a 0xc6402484d711fd 0x1ef43d88703053a))) (q (q (w 0x275c1cc408d825e 0x1e420582b70002 0x2342778c05182a 0x162c0978611000a) (w 0xaf4418407989fa 0x24c28480790a2a 0x20541f188e310b2 0x20c203cc8e70a02)) (q (w 0xf6c0e28461059e 0x2414184877301b6 0xc741a682df1312 0x1d643d88703121a) (w 0x24c03c8907157a 0x140440a861110b2 0x145a03cc8e7025e 0x217c21c8041023e)))) (q (q (q (w 0x1abc4e589070f52 0x186418e870109fa 0x238c00280790bf2 0x11fc097861107c6) (w 0xd344e987d48083 0x1d6418482cb0e2a 0x14244ed88670492 0x24a41e683db0806)) (q (w 0x8542308b130b96 0x1041c38831059e 0x17c1938b3911ce 0x238401e8501102a) (w 0x216426988d50046 0x29c049800f0292 0x1404023402380b6 0x10444b88728083))) (q (q (w 0x133446080931186 0xc9c29f4041801e 0x1334049804106fe 0x218c5aa4041801e) (w 0xde45088a13050e 0x11dc0e185bd0956 0x136a023c66b0c56 0x13bc0af87a90f96)) (q (w 0x1a9c4b184fd122e 0x17e23f80050d52 0x3c1e883cf1401 0x10402f892b000a) (w 0x9cc0f54079801e 0x15c462f807d0d16 0x1cac520890b000a 0x57c07783b50eaa)))))) (q (q (q (q (q (w 0x4bc259875112c6 0x21fa03ec47f0c22 0x1f1a046c093112e 0x20141938807008e) (w 0x290403e808d06fe 0x1e425987550e56 0x1334049805f093a 0x322c23f812f0c22)) (q (w 0x11e0078041076a 0x2b0416f80db03a9 0x248c398815f0aa2 0xed423f89631216) (w 0x17e2be857f0af2 0x14ec479844f06d9 0x14240e18661107e 0x1e4c24e89070fb2))) (q (q (w 0x206402f86a90ea2 0x322c02385790af6 0x18ac0498041076a 0x106007812f0c22) (w 0x22ec019889710ed 0x1334049800f0082 0xcc4d388768083 0x20c33381591176)) (q (w 0x1334049800f0082 0x10644b80928067 0x32843988c7b0395 0x91c03f820d026a) (w 0x11fc0978611000a 0x1b0c0f784b8808f 0x11c1c2838314c6 0x11fc09788eb145a)))) (q (q (q (w 0xf44b1892300ee 0x11e47782c302b2 0xda406d83fd0169 0x28f465083811882) (w 0x11c30b87290ca6 0x20cc0db86610a42 0xb0c07589ed076e 0x24c00288ef0222)) (q (w 0x4bc30888eb10ba 0x205c020887b00ee 0x3c26688bf0a02 0xf646b8159007a) (w 0x193c2848521016d 0x3c1a385bd0c06 0x133445f803d0cd6 0x213c46b804110f6))) (q (q (w 0x4bc020887b00ee 0x133401988bf11ae 0x16c053800f0046 0xce1c084aa8047) (w 0x1dc463812f109d 0x3c46484cd1172 0x16242de85e4807b 0x1c0435781508083)) (q (w 0x1042a681df00fe 0x1844466879907ca 0x11dc03b88cb0aea 0x19ac01988690fa2) (w 0x22e4463800f025e 0xf448588c9099a 0x1a9c07a86ac8083 0x20c33380ab0d26))))) (q (q (q (q (w 0x10446882c300aa 0x15d403b803d1216 0x232c46388cd0126 0x232426688b9001e) (w 0xf444b8874807b 0x29c02d80231192 0x149c4f940238126 0x16f4497403d8b92)) (q (w 0x132445e80770083 0x12fc46a88790066 0x11e01184c7001e 0xc7403f85fd07c9) (w 0x239c32f804680ab 0x24c4138023098e 0x11e01184c711ce 0x51c22580f711c9))) (q (q (w 0x12e41cc81db0702 0xb0c2a081250e1e 0x58406c80770aee 0x24c193861310f2) (w 0x235409784c9117a 0x3c01184c7097e 0xcc202dc0470ba2 0x12e44c581db069a)) (q (w 0x58403b85770586 0x4bc26488bd10f2 0x16c02384bf11aa 0x3c01184c70126) (w 0x18d202dc093196a 0xa7455e84df079e 0x5bc38589d70bf2 0x141b08001072e)))) (q (q (q (w 0x213a000c12f0c22 0x76c02e85710892 0xf5c121824911c2 0x243452d405f801e) (w 0xc7c16f85f90616 0x1aa435389231236 0x1f62b8844880f3 0x7e4386807f91c2)) (q (w 0x194125835103b6 0x82403c815100ba 0x238c049800500be 0x4bc30884c9117a) (w 0x3c02384bf11aa 0x20c01184c706c2 0x9b440a405f80b6 0x243203cc34d06c2))) (q (q (w 0x1d443be81e90f72 0x15c42c584490a9a 0x1184470853d079a 0x1f340ed81f9194a) (w 0x4bc26488bd0ade 0x1e400784bf11aa 0x131c02d8083008e 0xd42046c0930046)) (q (w 0x1438686a914a2 0x76c0fc807e814f 0x9ec034805e80ff 0x2dec58680e51912) (w 0xe14053807f1432 0x205416c800110de 0x22f44718859011a 0x12fc46a812f0992))))))) (q (q (q (q (q (q (w 0x11c4d38079001e 0x8c263805b0106 0x273420c40018126 0x41c12787730faa) (w 0x1e400080db0232 0x4bc26488bd0126 0x8c26384bf11aa 0x20c02385d1001e)) (q (w 0x1d5c023400180b6 0x22f4000887900ee 0x12fc46a812f0992 0x17e01184c7001e) (w 0xd3418781db0971 0x159c40a811700be 0x21e403b85770586 0x132445e80930002))) (q (q (w 0x131c25f88d5025e 0x20c023800f0046 0x4bc25c400180b6 0xb0c2bb800f00ee) (w 0x58c04f807080bf 0x111c4bd85cb11ca 0xdec104856b0ad2 0xc34303860b044a)) (q (w 0x21641a6805f03b6 0x1dc2e880d90c26 0x159c40a81170586 0x22f4000832710f2) (w 0x235409780470992 0x16c041800f097e 0x1d5c0498023098e 0x4193887900ee)))) (q (q (q (w 0x22f446a812f008e 0x8c26384c9097e 0x2f02000c093001e 0x194a011c2bb03be) (w 0x181423e84b10a12 0x11e007812f0c22 0x13ac4c3838500a9 0x21fc477825115c2)) (q (w 0x1e84308800511f6 0x184400282c880ab 0x19a02dc9171236 0x164c2ec405f8dc2) (w 0xd0404885b7057e 0x220405285eb10fe 0x1e440a68a9b02a2 0x4bc25280010d4e))) (q (q (w 0x1ec0a64067801e 0x1dc40b186b104d6 0x220401d805b1046 0x1dc036806510fa) (w 0x4bc0bc8093000a 0xf1c08883fa80d3 0x142425182db075e 0x1ac439587710a66)) (q (w 0x117403481510d5a 0xdc08b812f07c6 0x44402a40698126 0x19d447a83c7083a) (w 0x1aa435680f71216 0x1dc54d84a3106e 0x23cc47d887f0076 0x17ac2e585c900d2))))) (q (q (q (q (w 0x20140978179000a 0x19c48b80471236 0x12942698037022e 0x4297800f0292) (w 0x4052809307c6 0x73c12b8be2808f 0x1abc38986ab000a 0x21f202ac6b10ee2)) (q (w 0x1e5c02a85870aee 0x6a402d40558d5a 0x21f4032835f057e 0x2a6c0a88a550122) (w 0x1e842528055029a 0x4bc308825109d6 0x107437081d680ab 0x25ec35788f50e26))) (q (q (w 0x21fc41b8a9b00e6 0xec128805511e6 0x18440bc800509d6 0x294102812f0f42) (w 0x14bc007814909a6 0xf8c02386130002 0x52a02dc093094a 0x16c44088fb0aee)) (q (w 0x4bc0528ca903b6 0x184c1028805022e 0x12942698093008e 0x4297800f0292) (w 0xd7c02f405b87c6 0x29400a8091083a 0x208c060807312f6 0xec12884eb000e)))) (q (q (q (w 0x295443e888100ca 0x1a9c0a68a9b02a2 0x1e84102805b0e16 0x24c00280470c26) (w 0x125c097861102f2 0x3c0a484a509a6 0x561f180010a5e 0x15dc01189ff0e81)) (q (w 0x81430980368047 0x11e00f800e806f 0x220200ac0150002 0x12fc43a84f3086e) (w 0x16e000809310ee 0x234202fc19d001d 0x237425f80678d2a 0x2d042e5836900be))) (q (q (w 0x4049805b0142 0x2940e0800f002a 0x85c05140698002 0x2038c01d075a) (w 0x2e842694073814a 0x1f3203cc11710ce 0x1e603c807b8b96 0xabc54a83870f09)) (q (w 0x4740a1804b0492 0x134c32c8645097a 0x1ec06d811710ce 0x180c30586090ac2) (w 0xf8c297814900f2 0x1a404989a7064e 0x12e007800100e6 0x44c081807109a5)))))) (q (q (q (q (q (w 0x24c0078149022e 0x1d9a038c0010a5e 0x11742b885330892 0x237446f88d70a12) (w 0xd341b988710cae 0xc2413181db173a 0x1c43e68a190d76 0x12c00e86030c16)) (q (w 0xc9c00a83e30002 0x5603980690126 0x5242a080791681 0xf8c000852f001e) (w 0x1cc0348093064e 0x209c0494015802a 0x20cc03e88368097 0xe34355811f1072))) (q (q (w 0xe5c02e870d0e1e 0xa7c1a683731366 0x1f3418481db042a 0x74038860b1432) (w 0x269c02586471682 0x4049800f064e 0x1a600a838107c6 0x134c25280a100b5)) (q (w 0x429780930292 0x1c6007806907c6 0x9441cb87770055 0x83c02a858b09d6) (w 0x21f443f888104ea 0x24bc3d0807700ca 0xf8c08880050166 0xdc2e1812f0c22)))) (q (q (q (w 0x7429e8071097e 0xe0400080931682 0xae0078069002a 0x31044bd81970031) (w 0xec47d4055801a 0x172402a80250132 0x12fc08b80370b86 0x40028071092e)) (q (w 0x3c034817907c6 0x24c00a82ab06d2 0x10ac0c54025801a 0xe3c1758345050a) (w 0x12fc08b80d300aa 0xaac1b4806907c6 0x942a0800d0126 0x9601580150b92))) (q (q (w 0xe0402d873b00cd 0xaac1b485b700d2 0x24c0158015001a 0x52401284d3094a) (w 0xf8c000852f001e 0xf342848a4a804b 0x1a9c104829d157a 0x1dc0978a9b162e)) (q (w 0x1c044e584688057 0x125c0a683a9000e 0x1f2426986a700da 0x12940978abd125e) (w 0x1e1f18149000a 0x6b409382af137d 0x2bc461e88230412 0x12ec29185270a52))))) (q (q (q (q (w 0x14bc049800701aa 0x1a400a838102f2 0x16f419a865f001e 0x940008b150a12) (w 0x1c01580a0800f 0x24c32f83350b7a 0x3c00a83810002 0x1040074007804a)) (q (w 0x403b80b1002b 0xacc40e4025801e 0x2f540b082cd0a16 0x15dc04085990b0e) (w 0x125c049800508ba 0xf8c297814909a6 0x1e5c39580770ce2 0x2a6c35787130d5a))) (q (q (w 0x94007812f000e 0xa4c370402b8002 0x23cc40d82b109f2 0x245c38980250056) (w 0x2a6c33886a70d5e 0x4003800500ee 0x96007812f0c22 0x21f4002896110fd)) (q (w 0xca015c6af0e26 0x54401580150cbe 0x1448d8367089a 0x201c007812f0002) (w 0x113200ac6c9000e 0x1a9c495815101ba 0x4bc0028735002a 0x1c403887d001e)))) (q (q (q (w 0x201c3d084ed09f2 0x3c003812f004a 0x16446e40158002 0x542e1887700be) (w 0xf8c0008093001e 0x17c19a83d4802b 0x309c46840258002 0x12fc003802503fa)) (q (w 0x5425280a100be 0x960008093001e 0x1c40384f50001 0x5425f802510ea) (w 0x237c27d8812802b 0x9425f86f8804b 0x5465a800f003e 0xae00080070126))) (q (q (w 0xac40884f31039 0x3c00f8025097e 0x1c0498015196a 0x132446840078002) (w 0xabc25a40159186 0x1424057848d0fa2 0x29432f8b150702 0x3c00080050b7a)) (q (w 0x22e426188c7119a 0xabc2464025800e 0x16f458a88f90a12 0x1f4423a8001001e) (w 0x234c5a2803310d2 0x130c463812f004a 0x12c00788751172 0x582012c007002a))))))))) (q (q (q (q (q (q (q (w 0x2b942a6402b90ae 0x8ac114870b0eee 0x14244978abd091a 0x2c5445f853d0702) (w 0x1641a385bd014a 0x21cc45d802b118a 0x401284c9097e 0x1c00a804b001e)) (q (w 0x170c0508b3e802b 0x1c0008093001e 0x230c26188dc804b 0x16342e08c788057) (w 0x15045a089ab05a6 0x2cd43328327004a 0x24c31581590056 0xae00a80070002))) (q (q (w 0xde19984c31189 0x5424b802b09e6 0x200ac001000e 0x233400d402b89e6) (w 0x54003802b10ea 0x3c09786110002 0x230400d88728057 0x1c01584970992)) (q (w 0x4bc3088001002a 0x4007801f001e 0x132425f88ba8037 0xee19784148057) (w 0xac45c84c3118d 0x400d84f30083 0x91401b401b800e 0x1f14252852c806f)))) (q (q (q (w 0x2d742e58b41004a 0x187c4d386eb18da 0x3400d80370cb2 0x14bc00380150ba2) (w 0x1352000c0930002 0x172c5b2867309ea 0x2d9c5c340078382 0xb840038a9f0702)) (q (w 0x1e32c800f0002 0x2d94422834d170d 0x4170800f0a52 0xac00384c30dd6) (w 0x417981290082 0x19640e0800f0292 0x146426688d4800f 0x417981290c56))) (q (q (w 0x114200ac00f0292 0x1e00380150982 0x1d7200ac3ab06e9 0x2542b888dd0ab6) (w 0xd344a18be909aa 0x3c41da88a5179e 0x235426388c709b2 0x215400383e3085a)) (q (w 0x4179812911ae 0x258c4c9800f0292 0x29449b88dc8037 0x1abc386898f15a2) (w 0xbec5ae86f51326 0xd64090812b00ae 0x144be88130d06 0x236442a800705c2))))) (q (q (q (q (w 0x131c46a861f0cb2 0x52400082f30252 0x11141034025801e 0xa9459a8af1065a) (w 0x14b454f87c5053e 0x2d5c37584b70b96 0xf8c2638025103e 0xbcc0948855000e)) (q (w 0x196400781490002 0x15c0a640258c3e 0x14bc00d86a90b9e 0x9446384d301e2) (w 0x4a442a800707c6 0x3c0a4800105e6 0x1bac2d482ac8037 0x4a43338855128a))) (q (q (w 0x524269800105e6 0x6c00383e3001e 0x8e462789c0804b 0xbcc22385cd07ae) (w 0x16c419b402b8002 0xa12025c5410012 0x25145b285a9067a 0x1562a084e104d2)) (q (w 0x16e2458621168d 0x16c2ab85a915fd 0x4402a826305e2 0x12c10182390e12) (w 0x215430a84e10056 0x52400082f30252 0xf8c32c8541001e 0x131c46a8b41000e)))) (q (q (q (w 0xbcc09480250036 0xae00781490002 0x21da02ac4010035 0x4179812900be) (w 0x2d92033c00f0292 0x187404d4069867a 0x16c03380690b06 0x4b4541805515fe)) (q (w 0x235442b88dd0056 0x6c2a08025098e 0x4179812910aa 0x1c1f1800f0292) (w 0x150431689a88037 0x5400c402583a6 0x417980250116 0x6c25f800707c6))) (q (q (w 0x6200ac5a70a82 0xbcc51885a9010e 0x9612e85410002 0x6c00a8541010d) (w 0xe9c248808e8057 0x16a40968b3b03f6 0x94404802b0032 0x169c0e9801b002a)) (q (w 0x66309824a802b 0x171a00ac4010029 0x960368ab112fe 0xc74191812b16d9) (w 0x268c5e785f10906 0x229448a86fb0dea 0xb84002834f0706 0x1baa015c01701e2)))))) (q (q (q (q (q (w 0x2f3c2f8854501c6 0x2d9c48a86f51346 0x54260800711c2 0x3c400d86590382) (w 0x200202ac001001e 0x1bac2948823004e 0x1aa40a6812709ea 0x19640e0801b114a)) (q (w 0x400b805501e2 0x187c4258007001e 0x49c5a440558cb2 0x14a41a68833122a) (w 0x3c430f86eb0c76 0x54007800100aa 0x5600d86590382 0x21d202ac0770245))) (q (q (w 0x2344408865b004e 0x22b409385a30d06 0x14242918b25069a 0x23244a286eb0c76) (w 0x196430f803d002a 0x6c26084bf0382 0x1e0078001000e 0x20f200ac0ed0049)) (q (w 0x2e6200dc12b041a 0xbbc1dd40259806 0x10c46d402792da 0x1c000800f0666) (w 0xa5c01f8bec807b 0x2964499814f1732 0xd543ac87030d62 0x4c259892506c6)))) (q (q (q (w 0x184409780f108fe 0x235447188e11192 0x236c46a403f85c2 0x19e2b9823080b7) (w 0x1bb448d84a90b09 0x4e1708013122a 0x238c4cc842110bd 0x13cc23f80f309ae)) (q (w 0x246c07882e10c02 0x1a652b86ed122e 0x3c03484f311a9 0x1c01b84c3099a) (w 0x1b600081e307c6 0x153c2a685950041 0x19b418f8719044e 0x18c035891b0efa))) (q (q (w 0x2e6401286ed0de6 0x860f182e1000a 0xefc2a88597133d 0x19ec336871909ee) (w 0x246c3be8ba701e6 0xb8400286ed0de6 0x233426688c903c6 0x121c01080ed0992)) (q (w 0x104308812f0bf6 0xf8c003803700da 0xb84014800f0002 0x40f18007006e) (w 0x1efc033402187c6 0x2c5406f80ed11a2 0x264c33a89cb05fa 0x1bec37f87010a12))))) (q (q (q (q (w 0x78c170831f1322 0x133426488c90002 0x1b4020812f0c22 0xa6010800f07c6) (w 0x245c25985530961 0x1844027817d0dda 0x1ac0124063841a 0x104c031406781da)) (q (w 0x4bc010802900ce 0xb840368041119a 0x1c01b84c9001e 0x1602010c00107c6) (w 0xf4c38e833f06b6 0x12cc258843912ca 0xf8c0038037000a 0x3c09786110002))) (q (q (w 0x79c1aa8bec8053 0x1b1c19f82fd13c6 0x29645d386a1052e 0x1401487590e06) (w 0xf8c003803705c2 0x4bc30880210002 0x7c43a4063801e 0x3c01f84f300d7)) (q (w 0xdc26184c9099a 0x150c00083e3000e 0x11b43a8403f8042 0xfc024802900c6) (w 0x8400082f30c22 0x1324266805a8053 0xf8c00380370986 0x53c27e85a080b7)))) (q (q (q (w 0xbcc07884d708da 0x2322031c12f0c22 0x272c031806b80d6 0x264437d87010d5e) (w 0x4bc01f8029063e 0x4170805b0c22 0xdc26484cd001e 0xa601083e3000e)) (q (w 0xa402d847f00d5 0x1324266800f0042 0x232401e88748043 0xa626184c9099a) (w 0x23842a0835b0025 0x1334007802909e6 0x41f18007006e 0xf02009c05b0042))) (q (q (w 0x238454c8541075e 0x1a427981db11c6 0x1334007800101e2 0x841f18007006e) (w 0xc7a014c05b0026 0xffc1eb82091392 0x4bc308800105c2 0xa4465800f00b6)) (q (w 0xaa201ec0210992 0xb8401e8a9903b6 0x3c02d812f0002 0x8426480291196) (w 0x6d42e58170807b 0x2444257882d0a12 0x2144007805b025e 0x13344648b411022))))))) (q (q (q (q (q (q (w 0x8426480291196 0x2964037831e807f 0x272031c2e10e06 0x249c2e58c41144a) (w 0x12bc01f882d0a12 0x51453383cd1222 0x524101800b0012 0x214410e84c305e6)) (q (w 0x150426688c91682 0x18c3ac80211196 0xf406f80ed03b6 0x4bc2648029119a) (w 0xdc009805b0c22 0x400783e3000e 0x189406b818a8017 0x2cec20083c31076))) (q (q (w 0xbc005828304fe 0x4c10e84c305e6 0xa446585411022 0xf406d80210992) (w 0x31c05c400b8002 0x1f4419a83cb039a 0xc7c38086af07e6 0xf5c533820900a2)) (q (w 0x156420283ff080e 0x15040058a99025a 0x184409780291196 0xbcc009821d00b6) (w 0x1324007800105c2 0x24aa005c021000e 0xd9437a86af01d2 0x1c01b82e10016)))) (q (q (q (w 0x16c007800107c6 0x4e00386f88017 0x140446484c1118d 0x4e00380130106) (w 0x4c26384bf11a9 0x8400389ba8043 0x281a009c013097e 0x2d042a0802185de)) (q (w 0x193c3af80188053 0x1f7441c8ad30f66 0x534190805d024e 0x1d340ed86b102a6) (w 0x3c44358bcf1336 0x23c400b888114ba 0x3c000800b118a 0x16e40f64017800e))) (q (q (w 0x298c33f87e3056e 0xd3c09588af02ae 0x9ac5c389210ae2 0x193c134838114da) (w 0x2b4c51e87b30cae 0x17c424185451072 0x1400e8603002e 0xb8400a8a5d10d6)) (q (w 0x2c46288f711e2 0x5e0078001000e 0x1aa422689630f49 0x298c457814d1612) (w 0x163c0f682b70056 0x11742b8853502ae 0x5c2db85bd11f6 0x23dc1708005002a))))) (q (q (q (q (w 0x400780f1118a 0x2c0038a5d11e2 0x5e25f800711a6 0x261c1a482b70925) (w 0x661ab834f000a 0x124438d802904d1 0x2cec2ac8ae303ea 0x762a08ca51012)) (q (w 0x1fb413485ad0845 0xb1c3ee81b5026e 0x742c48493055e 0x474093883915a6) (w 0xf9c65280f110d6 0x3c000840112de 0x234c5a085b711f6 0x2c2a088c511ee))) (q (q (w 0x5c25f8007066a 0x29c441c401d8a5e 0x6401885110316 0x13a401a8a99025a) (w 0x245427881db069a 0x1ac44c9877114ae 0x100400e814d0d52 0xcd447d83e71012)) (q (w 0x150c2a08b410b6e 0x12fc46980f1002e 0x446288f7103a 0x5e0058007001e) (w 0xbbc4d4401989e6 0x177c21185ad140e 0x84134401d8a82 0x124400e855903ea)))) (q (q (q (w 0x2144404800b0ec6 0x7600385410b96 0x1f4404b80ad0171 0x1174087827d058e) (w 0x23441fb85b316fe 0x162445c85b70a5e 0x1564018802d068e 0x7ec01a8a99025a)) (q (w 0x1504000835b000e 0x9a010c00b1682 0x15041ee8c3b0b3e 0x2e40da80ac804f) (w 0xb1c12087d1017e 0x43c0968427055e 0x234421181cd08ba 0x15040038589004e))) (q (q (w 0x22e44288b410b6e 0x9e40487630016 0xe1c25d84331059 0x7d411c899507ae) (w 0x1854013855903b6 0x21444088021003a 0x641708809097e 0x150400b800106b6)) (q (w 0xd1c1ea401d9682 0x12fc020887500be 0x640038541003a 0xae4451401d8026) (w 0x78c03a801b01be 0x1403b857500aa 0x22200dc2e1002a 0x1bcc52c877d0f7a)))))) (q (q (q (q (q (w 0x1a82010c35b05f2 0x1e7438186b114a2 0x17b432b85b70ba6 0x37c22640278c2e) (w 0x1ef4358814d02a2 0x1b244578027121a 0x162c01081e714c6 0x294468845d0ae2)) (q (w 0xe0c1c28387164a 0x541ad80050702 0x233445c801b05c2 0x9e00780010016) (w 0x14cc5f084eb10c1 0x11742c584f70d1a 0x1e5c386892306b6 0x226c38989670e22))) (q (q (w 0x2abc5928b148053 0x4170800f0bda 0x22bc41083188057 0x263420587350cfe) (w 0x137c27b854909d6 0x1401483d50056 0x22e400a88cd000e 0x37c39c81e70016)) (q (w 0x246c170835b141e 0x1c3c35589eb0e16 0x3c44d871312ce 0xac26f40298002) (w 0xa42b8854707aa 0x226c39c870b1236 0x41ad800705c2 0x232c013800b1172)))) (q (q (q (w 0x5c00c801d097e 0x1dc01240178026 0x20f406f804e8033 0x6617081270032) (w 0x1aa400c899302f9 0xb8409380671536 0x17c459783228033 0x2f3c301803316a2)) (q (w 0x1bec4d183470cbe 0x11e445286f511ce 0x22f400780f1122a 0x41ad88e10016) (w 0x232200ec0070106 0x76260801d097e 0xbcc11781fb0069 0x150400580070002))) (q (q (w 0x15dc18982a6804b 0x19d43ba82c304ce 0x1c3437a86af0de6 0x9e1ad89151326) (w 0x3340fa8a070e35 0x943b98035019e 0x9c43c8809045e 0x23f441881b50a52)) (q (w 0x264c127870d0faa 0x12fc46480f1122a 0xd1c58688e70b96 0x742a0800f05e6) (w 0x205442c800b117a 0x1c041800106b6 0x5e00980170982 0x3c1a3802711b9))))) (q (q (w 0x237c00588bb0002 0x28aa00ec007002e 0x32c330852103ea 0x9411780350236) (w 0xbcc0a488fd105e 0x1f4c0e189930e1a 0x245437a86af0642 0x3c400388df06b6)) (w 0x3c00588bb0002 0x7443b80131026 0x16400b88c70a82 0xec0170016))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,52),(2,67),(3,253),(5,201),(6,1966243),(7,24),(9,704541),(10,3726571094802541256709),(11,1761366),(12,309517050082135951199848095769),(13,37782843027604486230450201),(14,125909182611542),(15,92915242819609),(16,37782916828106973113630756),(17,279807093602228168109632856089),(25,17181843519),(29,131403183571003),(33,761161669178466329),(34,1072093857306942841655975690293),(35,11342192727),(37,8449572673191046348933),(38,15167725703),(41,4237311749177297981555786200275051154778791982),(42,30528070408622419048865812),(43,117658347577367),(44,132506520830152),(48,169328817643556),(65,16912449632),(66,279807093602304729303834894341),(82,16174792801),(94,39715331605486878593283987273449267332),(97,325347996512148509436182401226098999353476),(98,1010265462141191375150966825026),(104,563014828164374550),(115,132505849290849),(121,1396163716596441095),(126,41875306786513269851882659837160792089),(127,1393940871913751133015030739084612193086406660),(128,144295842289559089481199881114190740627465),(130,68916667879307815548166169),(135,4169459615996366520368),(150,15369609380),(170,307634867959649230772222937641626108084244),(173,794795288322518689197960036377),(185,9445818464105129156777),(187,51177306242105847302383458256748167174),(190,1387164214594281513),(192,1860051520645808150),(228,27112800355),(236,14906410432165137170495),(238,51509734987502575367690101888523583492),(244,1540298698364862486),(269,9298240002969432326308),(283,124809201172684),(299,8518921552699588473882118044794943),(301,132497661419545),(303,109957605916744),(306,11363757328498919055401),(311,1387137825576951828),(320,132506252026001),(327,13577312602188096593959),(363,5192920853161189769075268754063505),(366,124826203092707527883415611),(369,1387177408666705956),(376,102266662445202),(392,119996218102232282371923972),(400,1261048029516038161),(401,1396180759832076326),(409,138552828133500),(411,8338892204900095426694),(415,14499438108649850052614),(419,1974498),(421,623994323798576687746836136068),(430,484618917385840316845448570179328858570756),(434,11363757328498918924313),(452,562164084371668669231604741025379803037721),(463,60449501097045838499487769),(491,15369552038),(492,114859316620751259287593005),(502,4095654608808867905580),(512,1876175),(516,128456817451800197893267464),(521,3726634145196720463891),(533,15369609357),(550,14647043593583743614985),(557,175929444237353),(572,37783101282028116576215065),(597,17181843646),(599,1540282755446259734),(622,10404391531424638009371),(623,563017030878871612),(642,77380144857949219730170025),(653,153941628231705),(655,20771581020942127012584539146558840854),(662,1008928926440464542),(683,8707894651365021622478),(687,8818561598410118725766),(689,767590833813747878983841153049),(704,3210012724991264759828),(707,13577884560991651110985),(716,29319919473868719998050326),(717,201218077605934),(730,17614238560737193540185525214874116105),(828,124824616366432827151122451),(829,1823994134176776196),(831,1842008532686258180),(839,31435023117833409453539336),(845,1769972931565568044),(848,93702598237101348761026566),(855,3514649),(856,3547417),(859,3318043),(881,1819512527466643500),(894,3449143),(897,3547447),(899,12819210398),(900,1017931176953036934),(906,3547457),(912,26296830039966268799524884),(918,4612194980714644938793),(924,562984041838952484),(926,13134590742770001485897),(958,3481957),(971,3481969),(977,1338770269389297339037920937426948),(981,114861087508177387602190381),(997,1540278906820042759),(1030,983027758704023976658423955460),(1040,1261048030455603207),(1054,30528070408617471045214230),(1069,8195004637900328269428951198679084),(1101,175930249560117),(1111,1787965337627713540),(1115,126035128867289459990233148),(1152,132503232118936),(1157,3416421),(1158,14020088513050473963580),(1161,11363577188362718978073),(1162,1387155418501259289),(1163,3383639),(1165,3383607),(1166,2547993),(1167,4353710853711087190036),(1169,3416445),(1173,153937466564628),(1196,1878059875465732132),(1198,1715904446934171684),(1199,881445952805698026144964837385),(1203,3514721),(1205,262463237744544753136515039236),(1207,72543998803600184572494024),(1213,120410818732189),(1215,2531609),(1225,3416373),(1253,3514711),(1265,169328817643540),(1266,209460992057364),(1278,540419908648873741938555594438191997984789),(1281,122609238007904),(1289,77380550699847784177729740),(1306,8449626694393858932872),(1308,1787965337157812228),(1309,77380550699847784177467564),(1314,76171182140329097063276692),(1324,3547445),(1329,1783483730447679532),(1350,1711436586065690677),(1357,1261048030589820950),(1376,208924121587772),(1400,16174858406),(1407,981902380337037398),(1418,16175054945),(1436,1974456),(1440,15973785697),(1445,563012082606710825),(1448,140754267545822),(1462,19948973304261589440970756),(1491,1396163717401845785),(1498,129757741858853),(1520,1711436585125765173),(1526,32038674249289998237229062),(1548,1860051524471373874),(1550,14610330271413866733609),(1568,105014904504479)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1562894 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x11e443b828111b9 0x1f4c00e88d7020a 0x245437a86af0642 0x22ec00788c701e2) (w 0x237c000835b0016 0x762638007002e 0x137c39c85891769 0x2574546402586b6)) (q (w 0x155c096858903b6 0xe1c417897b15fe 0x4c40982e1004a 0x13cc463835b0a82) (w 0x237c00e88d50802 0x960008007002e 0x6d405f851b1489 0xb1c37a87d30d5e))) (q (q (w 0x76c08782f9055e 0x155c096842b0b12 0xb84179897b15fe 0x231c1ad80131026) (w 0x1504200896f09e6 0x16dc02c88dd08ba 0x400388df1682 0x235400588bb001e)) (q (w 0x20ba009c017003a 0x17b4009805701a2 0x237c0078001004a 0x11ea009c017000e) (w 0x284c43b844105ae 0x4417852d0032 0x3c46c800711be 0x4c46b800b1176)))) (q (q (q (w 0x23540528b150b7a 0x6632f8017003a 0x31041968173046d 0x197c00c80e70a56) (w 0x2ce42de8b15014a 0xbcc0078149068e 0x7446a88550002 0x27943194019802e)) (q (w 0x1a9c0248180804b 0x4ac03281510d1e 0x226c21e8256804f 0x1c2c27585d30a66) (w 0x246c37e879712ce 0x1418f86ff0e02 0x117446c800105c2 0x6446e858b0ae2))) (q (q (w 0x1c46f801d11aa 0x2c45d801311ae 0x2f8442d4029802e 0x264c491879707b2) (w 0xae2c586fb0dfe 0x1dc4016c71503b1 0xa6c2cd843d0a66 0x14457878908ba)) (q (w 0x1e72017c58b010a 0xc8c01785d3005a 0xa4090867b0056 0x162c04288d9000a) (w 0x15c4013800711be 0x237422e801311ae 0x22ec00e88d50032 0x4170800b002e))))) (q (q (q (q (w 0xa5c0224029801e 0x2f843ce802911b2 0x23742c587931246 0x400988d70032) (w 0xb6003801711be 0xb4531831117d9 0x296449183d917c2 0x143ce87930d62)) (q (w 0x237c2c5808511b2 0x235c2b88027000e 0x6446e845d0026 0x5c45d801d11aa) (w 0x3c00082e10016 0x27f460e402d8052 0xb8400280550046 0x2db406f826e805f))) (q (q (w 0x9c002802f17da 0x278a018c2e10ae2 0xc41aa817d0f46 0x15c4013858b000a) (w 0xbc5f6403185c2 0x1df43de8be10f56 0x162c01886f314b2 0xbe1708571004e)) (q (w 0x1eac299843d07d9 0x242c491896717c2 0xa3c01786fb0e02 0xa401685d30bba) (w 0x2142b8845d11b2 0x235c00388df0b16 0x400c88dd0026 0x22ec007801d11aa)))) (q (q (q (w 0x54200ec00b002e 0x37c3588a63089a 0x1ef41c28383062a 0x2a3426f802503ce) (w 0x742f6835b0042 0x6446e85710b16 0x237c46c801311ae 0xb8400280171176)) (q (w 0x2c003800f0002 0x542da80fe8027 0x21f200bc4eb05c2 0x5c009800f003e) (w 0x11742b880130002 0x306200bc00f09ee 0xd54353896b094e 0x2a6c2cc84130d1e))) (q (q (w 0x1dc3968023107a 0x1844002845d002e 0x542b8858b025e 0x3c00082e10026) (w 0x25ac4ac86a8802f 0x104c0a8836306aa 0x1dc0f1872d107a 0x542b8812f000a)) (q (w 0xd6c000401985c2 0xc7c4108b6c803b 0x1ef406f87030d62 0x94c00e8ac1004a) (w 0x1c17080050afe 0x4c000812f0c22 0xfbc45b4021801e 0x1b1c35086fb0056)))))) (q (q (q (q (q (w 0x534032833f0cf6 0x15c42c5800502a2 0xe22011c2e1002a 0x24341d985f70c32) (w 0x264c49188b707b2 0x162c00286a90d4e 0x37c01140298ae2 0x4bc3088029029a)) (q (w 0xa5c5f640238032 0x534353891b063e 0xb8400180df123e 0x1cf422980528007) (w 0xf443e5802703d2 0xd7414b84d716da 0x246c48b8ba7063e 0x1aa4353890b1246))) (q (q (w 0x162c0978611000a 0x6417080150ae2 0xac485895e804f 0x19ec36386a10df6) (w 0x53403282f5067e 0xd54001802702a2 0x64010802306c6 0x142b88015002e)) (q (w 0x4c097861105c2 0xe2c58001001e 0x3c4495891d0ac5 0x3c00084c71172) (w 0x4a00ac0130016 0x3c00588bd003e 0x21ca00bc003002a 0x400180171696)))) (q (q (q (w 0x56c22d40038016 0x111c05e401786b6 0xd2c12e82f107ae 0x417980070012) (w 0x1294005855f0022 0x5a00cc5410026 0x157c004834b04d6 0x22e426388bd1682)) (q (w 0x4179821d073e 0x3c00984a5000e 0x22fc2a088c10ba2 0x22f2004c0030016) (w 0x244398015003e 0x2600780130016 0x40200ac0470025 0x1abc0a8814d09ee))) (q (q (w 0x64104831f0e02 0x21ec43e88751682 0x1427584f3002a 0x4bc308800105c2) (w 0x4c00480030ba2 0x3c40aa4015801e 0x21e42a084c710ea 0xb84002887b10fa)) (q (w 0x4c09786110002 0xd8c34d4017801e 0x1aa44c989e30076 0x28d4363833f029a) (w 0x15a401c804d0d42 0xc7c10482970e12 0x41708005174e 0x4bc30884a50016))))) (q (q (q (q (w 0x8e2a0800f0026 0x18413581db0435 0x19406f801d02ee 0x264c3578151029a) (w 0x1401186fb0e02 0x34097800705c2 0x3c00980090ba2 0x40018015002e)) (q (w 0x3b4012400d8a82 0x15e42bf8021003a 0x278a00bc00f0002 0x232a00ec14d12fe) (w 0x400e80f1098e 0xd6c0078013025e 0x5400b800d11c2 0x3600480030002))) (q (q (w 0x121c33c819109b9 0x1c840f081dd101a 0x298c37189fd0d6e 0x82c5d38917000a) (w 0x4bc308891b063e 0x131c466401585c2 0x161c60c88e308fe 0x4c308800105c2)) (q (w 0x31416e8502802f 0x19ec33f875b0392 0x7842c880df1472 0xb8c4898be1003a) (w 0x3cc00b801506aa 0x1e5c3b8836504ca 0x1ac44c989231236 0x54435486a70d5a)))) (q (q (q (w 0x2400680770aee 0x184417080050006 0x17440078013025e 0x4406140038002) (w 0x100402583370696 0xc7c20486fe8013 0x87403b80190412 0x4bc308800105c2)) (q (w 0x2c462800f0ba2 0x2d0400984a50666 0x3600380030106 0x400680431101) (w 0xc041800f0026 0x11c041400d800e 0x4600980070006 0x15c400880fd1101))) (q (q (w 0x20c462800d11e2 0x2c00380010006 0xe0078013094a 0x3c041825b0025) (w 0x36003800311f6 0x7c43f88f30035 0x34009800f0002 0x245a040118006)) (q (w 0x234400888ef0a82 0x1294005800705e6 0x3400084f30006 0x2404009800f003e) (w 0x41798149003e 0x1c1a004c00f0026 0x8ec2828a3b1406 0x129402c8009000e))))))) (q (q (q (w 0x2bc42de8b390016 0x1c044e584af079a 0x42558381174e 0xd1c3018b510a12) (w 0x3c009812f0cbe 0xbcc0a48b39065a 0x2342003c00f0002 0x23cc47384c70a3e)) (q (w 0x18440028009000e 0xc0078013025e 0x97a002c001001a 0xcb42c0801f01e2) (w 0x2ce432f835b0066 0xc00680051186 0x4179800b0026 0xf0292))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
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
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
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
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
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
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h16 h27 h28 h32 h44 h46 h58 h64 h108 h115 h116 h122 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u110 := (R u46 Z2329 46)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u127 (R u124 (R u121 Z3026 121) 124) 127)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1562894 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3940,(R u1 Z3 1),(R u1 Z3 1)⟩,Z929,(R u108 Z1849 108),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z175,Z4032,Z175,Z175⟩,(R u85 Z1108 85),(R u57 Z2070 57),Z3328⟩,⟨Z488,Z1325,(R u46 Z2348 46),Z3578⟩,⟨Z700,Z1553,(R u101 (R u85 Z2736 85) 101),Z3783⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3962,(R u1 Z39 1),(R u1 Z39 1)⟩,Z992,(R u46 (R u37 Z1910 37) 46),(R u121 Z3137 121)⟩,⟨⟨(R Z323 u5 5),Z4084,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1158 85),(R u108 Z2158 108),Z3415⟩,⟨(R u27 Z515 27),(R (R u27 Z1366 27) u28 28),(R u127 Z2418 127),Z3649⟩,⟨Z766,(R u37 (R u1 Z1672 1) 37),Z2792,Z3835⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3984,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1029,(R u101 Z1986 101),(R u127 Z3239 127)⟩,⟨⟨Z406,Z4108,Z406,Z406⟩,(R u32 Z1199 32),(R u124 (R u108 Z2255 108) 124),Z3488⟩,⟨Z551,(R u85 Z1482 85),(R u121 (R u115 Z2516 115) 121),Z3691⟩,⟨Z816,Z1735,(R u115 Z2839 115),Z3895⟩⟩,⟨⟨⟨Z148,Z4007,Z148,Z148⟩,(R u85 Z1065 85),Z2030,(R u127 (R u124 Z3296 124) 127)⟩,⟨⟨Z463,Z4133,Z463,Z463⟩,(R u57 (R u27 Z1239 27) 57),(R u101 Z2317 101),Z3522⟩,⟨Z618,(R u32 Z1516 32),(R u115 Z2633 115),Z3752⟩,⟨Z897,Z1813,Z2889,Z3919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3944,(R u65 Z19 65),(R u65 Z19 65)⟩,Z936,(R Z1867 u116 116),(R u121 Z2942 121)⟩,⟨⟨Z181,Z4039,Z181,Z181⟩,(R u85 Z1112 85),(R u121 Z2093 121),Z3335⟩,⟨Z496,(R Z1337 u122 122),Z2382,Z3613⟩,⟨(R Z721 u110 110),(R u27 Z1565 27),Z2753,Z3821⟩⟩,⟨⟨⟨Z61,Z3968,Z61,Z61⟩,Z1001,(R u101 Z1937 101),(R u121 Z3150 121)⟩,⟨⟨Z343,Z4088,Z343,Z343⟩,(R u85 Z1168 85),Z2187,Z3433⟩,⟨Z519,(R u124 Z1436 124),(R u127 Z2427 127),Z3654⟩,⟨Z772,(R u101 (R u65 Z1698 65) 101),Z2796,Z3866⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3992,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1040 u116 116),(R u101 Z1997 101),(R u127 Z3251 127)⟩,⟨⟨Z429,Z4115,Z429,Z429⟩,Z1205,(R u124 (R u108 Z2263 108) 124),Z3501⟩,⟨Z565,(R u85 Z1490 85),Z2560,Z3712⟩,⟨Z830,Z1760,(R u127 (R u115 Z2849 115) 127),Z3901⟩⟩,⟨⟨⟨Z154,Z4013,Z154,Z154⟩,(R u85 (R Z1075 u69 69) 85),Z2045,Z3304⟩,⟨⟨Z471,Z4139,Z471,Z471⟩,(R u57 (R u27 Z1251 27) 57),(R u46 Z2330 46),Z3546⟩,⟨Z645,Z1532,(R (R (R u115 Z2642 115) u116 116) u123 123),Z3760⟩,⟨Z903,Z1822,(R Z2910 u116 116),Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3950,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z959 u51 51),(R u101 Z1891 101),(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z187,Z4044,Z187,Z187⟩,(R u21 Z1131 21),(R u121 Z2106 121),Z3351⟩,⟨Z501,(R u27 Z1352 27),Z2391,Z3617⟩,⟨Z740,(R u32 Z1608 32),Z2767,Z3826⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3972,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1013 u28 28),(R u37 Z1959 37),(R u46 Z3178 46)⟩,⟨⟨(R Z378 u16 16),Z4095,(R Z378 u16 16),(R Z378 u16 16)⟩,(R u32 Z1187 32),(R Z2193 u44 44),Z3439⟩,⟨(R u27 Z524 27),(R u21 Z1449 21),(R u46 Z2437 46),Z3661⟩,⟨Z776,Z1723,Z2802,Z3873⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3996,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1048 21),Z2016,(R u127 (R Z3259 u123 123) 127)⟩,⟨⟨(R u65 Z443 65),Z4120,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1220,(R u124 (R u108 Z2269 108) 124),Z3509⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R u32 Z1503 32),(R Z2566 u58 58),Z3718⟩,⟨(R u21 (R u1 Z849 1) 21),Z1774,Z2859,Z3907⟩⟩,⟨⟨⟨Z158,Z4021,Z158,Z158⟩,(R u21 Z1080 21),Z2052,Z3319⟩,⟨⟨Z475,Z4146,Z475,Z475⟩,(R Z1282 u91 91),(R u46 Z2340 46),Z3566⟩,⟨Z654,Z1544,Z2659,Z3764⟩,⟨Z920,(R Z1839 u44 44),(R u57 Z2921 57),Z3929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3955,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u115 Z981 115),(R u101 Z1898 101),(R u57 Z3111 57)⟩,⟨⟨Z287,Z4080,Z287,Z287⟩,(R u21 Z1142 21),(R u46 Z2135 46),Z3395⟩,⟨Z505,(R (R u27 Z1362 27) u28 28),(R Z2408 u63 63),Z3632⟩,⟨Z754,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z2777,Z3830⟩⟩,⟨⟨⟨Z88,Z3979,Z88,Z88⟩,Z1017,(R u37 Z1969 37),(R Z3206 u122 122)⟩,⟨⟨Z402,Z4103,Z402,Z402⟩,(R u32 Z1193 32),(R u108 Z2198 108),Z3460⟩,⟨(R u27 Z531 27),Z1470,(R u108 Z2480 108),Z3668⟩,⟨Z808,Z1728,Z2816,Z3877⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4000,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1060 85),Z2023,(R u127 (R u124 Z3291 124) 127)⟩,⟨⟨Z455,Z4127,Z455,Z455⟩,(R Z1229 u96 96),(R u46 (R u37 Z2284 37) 46),Z3515⟩,⟨(R u108 Z601 108),(R u32 Z1512 32),(R (R Z2589 u116 116) u122 122),Z3724⟩,⟨(R u85 (R u65 Z875 65) 85),(R u115 Z1799 115),(R Z2883 u64 64),Z3912⟩⟩,⟨⟨⟨Z162,Z4025,Z162,Z162⟩,(R u85 Z1103 85),Z2058,Z3323⟩,⟨⟨Z480,Z4159,Z480,Z480⟩,(R (R Z1310 u28 28) u58 58),(R u46 Z2344 46),Z3572⟩,⟨Z671,(R Z1548 u96 96),(R u37 (R u21 Z2710 21) 37),Z3776⟩,⟨Z924,(R Z1843 u44 44),(R u57 Z2925 57),Z3934⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3941,(R u1 Z9 1),(R u1 Z9 1)⟩,Z930,(R u108 Z1853 108),(R u121 Z2939 121)⟩,⟨⟨Z177,Z4036,Z177,Z177⟩,(R u85 Z1109 85),(R u57 Z2074 57),Z3331⟩,⟨Z491,Z1326,(R u46 Z2351 46),Z3579⟩,⟨Z718,(R u32 (R u27 Z1554 27) 32),(R u101 (R u85 Z2742 85) 101),Z3810⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3963,(R u1 Z43 1),(R u1 Z43 1)⟩,Z995,(R u46 (R u37 Z1913 37) 46),(R u121 Z3138 121)⟩,⟨⟨Z331,Z4085,Z331,Z331⟩,(R u85 Z1159 85),(R (R Z2168 u110 110) u122 122),Z3417⟩,⟨Z516,(R u27 Z1367 27),(R u127 Z2420 127),Z3651⟩,⟨Z768,(R u37 (R u1 Z1677 1) 37),Z2793,Z3840⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3989,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1037 u116 116),(R u101 Z1987 101),(R u127 Z3241 127)⟩,⟨⟨(R u1 Z408 1),Z4110,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u32 Z1200 32),(R u124 (R u108 Z2257 108) 124),Z3491⟩,⟨Z556,(R u85 Z1484 85),Z2541,Z3707⟩,⟨Z818,Z1750,(R u127 Z2840 127),Z3898⟩⟩,⟨⟨⟨Z149,Z4008,Z149,Z149⟩,(R u85 Z1066 85),Z2031,(R u127 Z3298 127)⟩,⟨⟨Z465,Z4135,Z465,Z465⟩,(R u57 Z1242 57),(R u101 Z2320 101),Z3524⟩,⟨(R Z640 u5 5),Z1518,(R u115 Z2636 115),Z3756⟩,⟨Z898,Z1818,Z2900,Z3920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3947,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u27 Z941 27),(R u37 (R Z1888 u5 5) 37),(R u121 Z2943 121)⟩,⟨⟨Z183,Z4040,Z183,Z183⟩,Z1128,(R u121 Z2096 121),Z3337⟩,⟨Z497,(R Z1338 u122 122),Z2383,Z3614⟩,⟨(R Z722 u110 110),(R u127 Z1595 127),Z2764,Z3823⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3969,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1008,(R u101 Z1938 101),Z3158⟩,⟨⟨(R Z349 u69 69),Z4091,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1170 85),Z2188,Z3434⟩,⟨(R u27 Z520 27),(R u124 Z1440 124),(R u127 Z2428 127),Z3656⟩,⟨Z773,(R u101 (R u65 Z1703 65) 101),Z2797,Z3868⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3993,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1041 u116 116),(R u101 Z1998 101),(R u127 Z3252 127)⟩,⟨⟨(R u65 Z434 65),Z4116,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1214,(R u124 (R u108 Z2265 108) 124),Z3505⟩,⟨Z567,Z1496,(R Z2562 u58 58),Z3713⟩,⟨(R u21 (R u1 Z836 1) 21),Z1761,(R u127 (R u115 Z2850 115) 127),Z3904⟩⟩,⟨⟨⟨Z155,Z4014,Z155,Z155⟩,Z1076,Z2046,(R u124 Z3307 124)⟩,⟨⟨Z472,Z4142,Z472,Z472⟩,(R u121 Z1268 121),(R u46 Z2332 46),Z3550⟩,⟨Z647,Z1533,(R (R (R u115 Z2644 115) u116 116) u123 123),Z3761⟩,⟨Z904,Z1825,(R Z2911 u116 116),Z3926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3951,(R u65 Z26 65),(R u65 Z26 65)⟩,Z968,(R u101 Z1894 101),(R u124 (R u108 Z3097 108) 124)⟩,⟨⟨Z191,Z4046,Z191,Z191⟩,(R u21 Z1132 21),(R u121 Z2109 121),Z3352⟩,⟨Z502,(R u27 Z1358 27),Z2395,Z3618⟩,⟨(R Z747 u16 16),(R u32 (R (R Z1627 u16 16) u28 28) 32),Z2768,Z3827⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3973,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1014 u28 28),(R u37 Z1960 37),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z399,Z4096,Z399,Z399⟩,Z1189,(R Z2194 u44 44),Z3445⟩,⟨(R u27 Z528 27),(R u21 Z1452 21),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3663⟩,⟨Z804,Z1724,Z2803,Z3874⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3997,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1052 21),Z2017,(R u127 (R Z3260 u123 123) 127)⟩,⟨⟨(R u65 Z446 65),Z4122,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1221,(R u108 Z2271 108),Z3510⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R u32 Z1504 32),(R Z2567 u58 58),Z3719⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1788 u51 51),(R Z2880 u64 64),Z3908⟩⟩,⟨⟨⟨Z159,Z4022,Z159,Z159⟩,(R u21 Z1081 21),Z2053,Z3320⟩,⟨⟨Z476,Z4154,Z476,Z476⟩,Z1288,(R u46 Z2341 46),Z3568⟩,⟨(R Z668 u69 69),Z1545,Z2660,Z3773⟩,⟨Z921,(R Z1840 u44 44),(R u57 Z2922 57),Z3930⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3957,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z983 u91 91),(R u101 (R Z1904 u69 69) 101),(R u57 Z3112 57)⟩,⟨⟨Z288,Z4081,Z288,Z288⟩,(R u21 Z1144 21),(R (R Z2141 u44 44) u58 58),Z3401⟩,⟨Z509,(R (R u27 Z1363 27) u28 28),(R u127 Z2411 127),Z3635⟩,⟨Z760,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),Z2778,Z3831⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3981,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1020,(R u37 Z1970 37),(R (R Z3207 u110 110) u122 122)⟩,⟨⟨Z403,Z4104,Z403,Z403⟩,Z1195,(R u108 Z2201 108),Z3463⟩,⟨(R u27 Z532 27),(R u85 Z1475 85),(R Z2485 u110 110),Z3670⟩,⟨Z810,Z1729,(R (R Z2832 u51 51) u63 63),Z3878⟩⟩,⟨⟨⟨Z139,Z4001,Z139,Z139⟩,(R u85 Z1061 85),Z2025,(R u127 Z3292 127)⟩,⟨⟨Z459,Z4128,Z459,Z459⟩,(R Z1230 u96 96),(R u46 (R u37 Z2285 37) 46),Z3517⟩,⟨(R u108 Z606 108),(R u32 Z1513 32),(R (R Z2591 u116 116) u122 122),Z3745⟩,⟨Z883,(R u115 Z1801 115),(R Z2884 u64 64),Z3914⟩⟩,⟨⟨⟨Z164,Z4026,Z164,Z164⟩,(R u85 Z1104 85),Z2059,Z3325⟩,⟨⟨Z481,Z4163,Z481,Z481⟩,(R (R Z1311 u28 28) u58 58),(R u46 Z2345 46),Z3574⟩,⟨(R u46 Z678 46),(R Z1549 u96 96),(R u37 (R u21 Z2716 21) 37),Z3778⟩,⟨Z925,(R Z1844 u44 44),(R u57 Z2926 57),Z3935⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3942,(R u1 Z11 1),(R u1 Z11 1)⟩,Z932,(R u108 Z1855 108),(R u121 Z2940 121)⟩,⟨⟨Z178,Z4037,Z178,Z178⟩,(R u85 Z1110 85),(R u57 Z2076 57),Z3333⟩,⟨Z492,Z1328,(R u46 Z2353 46),Z3596⟩,⟨(R Z719 u110 110),(R u32 (R u27 Z1558 27) 32),(R u101 (R u85 Z2745 85) 101),Z3816⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3964,(R u1 Z44 1),(R u1 Z44 1)⟩,Z996,(R u101 Z1932 101),(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨Z334,Z4086,Z334,Z334⟩,(R u85 Z1166 85),Z2170,Z3420⟩,⟨Z517,Z1434,(R u127 Z2424 127),Z3652⟩,⟨Z770,(R u37 (R u1 Z1678 1) 37),Z2794,Z3854⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3990,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1038 u116 116),(R u101 Z1995 101),(R u127 Z3245 127)⟩,⟨⟨(R u1 Z411 1),Z4112,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1201,(R u124 (R u108 Z2259 108) 124),Z3495⟩,⟨(R Z562 u91 91),(R u85 Z1487 85),Z2548,Z3708⟩,⟨Z821,Z1755,(R u127 Z2841 127),Z3899⟩⟩,⟨⟨⟨Z150,Z4009,Z150,Z150⟩,(R u85 Z1068 85),Z2033,(R u124 Z3301 124)⟩,⟨⟨Z469,Z4136,Z469,Z469⟩,(R u57 Z1245 57),(R u101 Z2322 101),Z3525⟩,⟨(R Z642 u5 5),Z1519,(R u115 Z2639 115),Z3758⟩,⟨Z899,Z1819,(R Z2906 u116 116),Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3948,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u27 Z944 27),(R u101 Z1889 101),(R u121 Z2944 121)⟩,⟨⟨Z184,Z4041,Z184,Z184⟩,Z1129,(R u121 Z2100 121),Z3339⟩,⟨Z498,(R Z1339 u122 122),Z2387,Z3615⟩,⟨(R Z723 u110 110),(R u127 Z1599 127),Z2765,Z3824⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3970,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1010 u28 28),(R u101 Z1941 101),Z3167⟩,⟨⟨(R Z352 u69 69),Z4092,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1171 85),(R Z2191 u44 44),Z3436⟩,⟨Z521,(R (R Z1441 u91 91) u96 96),Z2430,Z3658⟩,⟨Z774,(R u101 (R u65 Z1704 65) 101),Z2798,Z3871⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3994,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1044 21),(R u101 Z2000 101),(R u127 Z3257 127)⟩,⟨⟨(R u65 Z440 65),Z4118,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1215,(R u124 (R u108 Z2266 108) 124),Z3506⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z1500,(R Z2563 u58 58),Z3715⟩,⟨(R u21 (R u1 Z842 1) 21),Z1765,(R u115 Z2851 115),Z3905⟩⟩,⟨⟨⟨Z156,Z4017,Z156,Z156⟩,(R u21 Z1077 21),Z2050,Z3317⟩,⟨⟨Z473,Z4143,Z473,Z473⟩,(R u121 Z1271 121),(R u46 Z2333 46),Z3563⟩,⟨Z648,Z1536,(R (R (R u115 Z2645 115) u116 116) u123 123),Z3762⟩,⟨Z906,Z1828,(R u57 Z2919 57),Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3952,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u115 Z969 115),(R u101 Z1895 101),(R u124 (R (R (R Z3100 u116 116) u122 122) u123 123) 124)⟩,⟨⟨(R Z271 u5 5),Z4048,(R Z271 u5 5),(R Z271 u5 5)⟩,(R u21 Z1133 21),Z2112,Z3380⟩,⟨Z503,(R u27 Z1360 27),Z2400,Z3619⟩,⟨(R Z749 u16 16),(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2770,Z3828⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3975,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1015 u28 28),(R u37 Z1961 37),Z3199⟩,⟨⟨Z400,Z4099,Z400,Z400⟩,(R u32 Z1190 32),(R Z2195 u44 44),Z3446⟩,⟨(R u27 Z529 27),(R u21 Z1455 21),(R u108 Z2466 108),Z3665⟩,⟨Z805,Z1726,Z2804,Z3875⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3998,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1057 21),Z2019,(R u127 (R Z3262 u123 123) 127)⟩,⟨⟨(R u65 Z449 65),Z4124,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1224,Z2276,Z3512⟩,⟨(R u108 Z595 108),Z1507,Z2586,Z3721⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1791 u51 51),(R Z2881 u64 64),Z3909⟩⟩,⟨⟨⟨Z160,Z4023,Z160,Z160⟩,(R u21 Z1083 21),Z2056,Z3321⟩,⟨⟨Z478,Z4155,Z478,Z478⟩,Z1305,(R u46 Z2342 46),Z3569⟩,⟨(R Z669 u69 69),Z1546,Z2663,Z3774⟩,⟨Z922,Z1841,(R u57 Z2923 57),Z3931⟩⟩⟩,⟨⟨⟨⟨Z35,Z3959,Z35,Z35⟩,Z989,Z1905,(R Z3129 u63 63)⟩,⟨⟨Z289,Z4082,Z289,Z289⟩,(R u85 Z1156 85),(R u108 Z2145 108),Z3403⟩,⟨Z512,(R (R u27 Z1364 27) u28 28),(R u127 Z2414 127),Z3644⟩,⟨Z764,Z1659,Z2790,Z3832⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3982,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1023,(R u37 Z1972 37),(R (R Z3209 u110 110) u122 122)⟩,⟨⟨Z404,Z4105,Z404,Z404⟩,(R u32 Z1196 32),(R Z2222 u123 123),Z3465⟩,⟨Z539,(R u85 Z1478 85),Z2488,Z3689⟩,⟨Z812,Z1732,(R u127 (R u115 Z2837 115) 127),Z3879⟩⟩,⟨⟨⟨Z141,Z4002,Z141,Z141⟩,(R u85 Z1062 85),Z2028,(R u127 Z3293 127)⟩,⟨⟨Z460,Z4129,Z460,Z460⟩,(R Z1232 u96 96),(R u37 Z2291 37),Z3519⟩,⟨(R u108 Z610 108),(R u32 Z1514 32),(R (R Z2593 u116 116) u122 122),Z3746⟩,⟨Z894,(R u115 Z1808 115),(R Z2885 u64 64),Z3916⟩⟩,⟨⟨⟨Z172,Z4028,Z172,Z172⟩,(R u85 Z1106 85),Z2064,Z3326⟩,⟨Z484,(R (R Z1312 u28 28) u58 58),(R u46 Z2346 46),Z3575⟩,⟨(R u46 Z690 46),(R Z1550 u96 96),(R u37 (R u21 Z2719 21) 37),Z3780⟩,⟨Z926,Z1845,(R u57 Z2927 57),Z3936⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3943,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z934,(R u108 Z1859 108),(R u121 Z2941 121)⟩,⟨⟨Z179,Z4038,Z179,Z179⟩,(R u85 Z1111 85),(R u57 Z2080 57),Z3334⟩,⟨Z495,(R Z1336 u122 122),(R u46 Z2354 46),Z3602⟩,⟨(R Z720 u110 110),(R u32 (R u27 Z1559 27) 32),(R u101 (R u85 Z2746 85) 101),Z3820⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3967,(R u1 Z45 1),(R u1 Z45 1)⟩,Z999,(R u101 Z1934 101),(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨Z335,Z4087,Z335,Z335⟩,(R u85 Z1167 85),Z2181,Z3432⟩,⟨(R u27 Z518 27),(R u124 Z1435 124),(R u127 Z2425 127),Z3653⟩,⟨Z771,(R u101 (R u65 Z1692 65) 101),Z2795,Z3861⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3991,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1039 u116 116),(R u101 Z1996 101),(R u127 Z3246 127)⟩,⟨⟨(R u1 Z417 1),Z4114,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u32 Z1202 32),(R u124 (R u108 Z2261 108) 124),Z3500⟩,⟨(R Z563 u91 91),(R u85 Z1488 85),Z2554,Z3710⟩,⟨(R Z828 u96 96),Z1758,Z2842,Z3900⟩⟩,⟨⟨⟨Z151,Z4010,Z151,Z151⟩,(R u85 Z1069 85),Z2035,(R u124 Z3302 124)⟩,⟨⟨Z470,Z4137,Z470,Z470⟩,(R u57 (R u27 Z1248 27) 57),(R Z2325 u110 110),Z3545⟩,⟨(R Z643 u5 5),Z1525,(R (R (R u115 Z2641 115) u116 116) u123 123),Z3759⟩,⟨Z901,Z1821,(R Z2907 u116 116),Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3949,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u27 Z953 27),(R u101 Z1890 101),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z186,Z4042,Z186,Z186⟩,(R u21 Z1130 21),(R u121 Z2102 121),Z3341⟩,⟨Z499,(R Z1340 u122 122),Z2389,Z3616⟩,⟨Z724,(R (R Z1600 u91 91) u96 96),Z2766,Z3825⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3971,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1011 u28 28),Z1958,(R u46 Z3168 46)⟩,⟨⟨Z372,Z4093,Z372,Z372⟩,Z1182,(R Z2192 u44 44),Z3437⟩,⟨(R u27 Z522 27),Z1447,Z2435,Z3660⟩,⟨Z775,Z1712,Z2799,Z3872⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3995,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1046 21),Z2011,(R u127 (R Z3258 u123 123) 127)⟩,⟨⟨(R u65 Z441 65),Z4119,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1218,(R u124 (R u108 Z2268 108) 124),Z3508⟩,⟨(R (R Z589 u28 28) u44 44),(R u32 Z1501 32),(R Z2565 u58 58),Z3716⟩,⟨(R u21 (R u1 Z847 1) 21),Z1770,(R u127 Z2852 127),Z3906⟩⟩,⟨⟨⟨Z157,Z4020,Z157,Z157⟩,(R u21 Z1078 21),Z2051,Z3318⟩,⟨⟨Z474,Z4144,Z474,Z474⟩,(R u121 Z1280 121),(R u46 Z2335 46),Z3564⟩,⟨Z651,Z1543,(R (R u115 Z2646 115) u123 123),Z3763⟩,⟨Z908,Z1831,(R u57 Z2920 57),Z3928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3953,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u115 Z972 115),(R u101 Z1896 101),Z3105⟩,⟨⟨Z284,Z4079,Z284,Z284⟩,(R u21 Z1140 21),Z2117,Z3384⟩,⟨Z504,(R u27 Z1361 27),(R Z2406 u63 63),Z3620⟩,⟨Z753,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),Z2771,Z3829⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3977,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1016,(R u37 Z1962 37),(R (R Z3205 u110 110) u122 122)⟩,⟨⟨Z401,Z4100,Z401,Z401⟩,(R u32 Z1191 32),Z2196,Z3447⟩,⟨Z530,(R u21 Z1456 21),(R u108 Z2468 108),Z3666⟩,⟨Z807,Z1727,Z2806,Z3876⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3999,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 (R Z1059 u5 5) 21),Z2022,(R u127 (R Z3263 u123 123) 127)⟩,⟨⟨(R u65 Z450 65),Z4125,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1227,(R u46 (R u37 Z2278 37) 46),Z3514⟩,⟨(R u108 Z600 108),(R u32 Z1511 32),(R (R Z2588 u116 116) u122 122),Z3722⟩,⟨(R u85 (R u65 Z873 65) 85),(R u115 Z1797 115),Z2882,Z3910⟩⟩,⟨⟨⟨Z161,Z4024,Z161,Z161⟩,(R u21 Z1085 21),Z2057,Z3322⟩,⟨⟨Z479,Z4158,Z479,Z479⟩,(R Z1309 u28 28),(R u46 Z2343 46),Z3570⟩,⟨(R Z670 u69 69),(R Z1547 u96 96),Z2666,Z3775⟩,⟨Z923,(R Z1842 u44 44),(R u57 Z2924 57),Z3932⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3961,(R u1 Z37 1),(R u1 Z37 1)⟩,Z990,(R u46 (R u37 Z1907 37) 46),(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨Z293,Z4083,Z293,Z293⟩,(R u85 Z1157 85),(R u108 Z2147 108),Z3412⟩,⟨Z513,(R (R u27 Z1365 27) u28 28),(R u127 Z2416 127),Z3645⟩,⟨Z765,(R u37 (R u1 Z1666 1) 37),Z2791,Z3833⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3983,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1026,(R u101 Z1985 101),(R (R Z3210 u110 110) u122 122)⟩,⟨⟨Z405,Z4106,Z405,Z405⟩,(R u32 Z1197 32),(R u124 (R u108 Z2252 108) 124),Z3467⟩,⟨Z543,(R u85 Z1481 85),(R Z2511 u51 51),Z3690⟩,⟨Z814,Z1734,(R u115 Z2838 115),Z3881⟩⟩,⟨⟨⟨Z146,Z4006,Z146,Z146⟩,(R u85 Z1064 85),Z2029,(R u127 (R u124 Z3295 124) 127)⟩,⟨⟨Z462,Z4131,Z462,Z462⟩,Z1235,(R u101 Z2313 101),Z3521⟩,⟨Z612,(R u32 Z1515 32),(R u115 Z2632 115),Z3749⟩,⟨Z896,(R u115 Z1811 115),Z2887,Z3918⟩⟩,⟨⟨⟨Z173,Z4030,Z173,Z173⟩,(R u85 Z1107 85),(R u57 Z2067 57),Z3327⟩,⟨Z486,Z1316,(R u46 Z2347 46),Z3577⟩,⟨Z698,(R Z1552 u96 96),(R u37 (R u21 Z2720 21) 37),Z3782⟩,⟨Z927,(R u108 Z1846 108),(R u57 Z2928 57),Z3938⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
