import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s2544196 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 139647641436176) (lf 155653) (lf 155653)) (lf 26940786663433) (lf 1794243) (lf 13577312605488510992432)) (node (node (lf 918828892453732493) (lf 100066832859176) (lf 918828892453732493) (lf 918828892453732493)) (lf 62125695688745) (lf 14765670548) (lf 1153061709118554302)) (node (node (lf 100615985488019) (lf 17046683715) (lf 100615985488019) (lf 100615985488019)) (lf 136351657132200) (lf 53332690001999) (lf 3490077)) (node (lf 8191210140627843104910) (lf 140200686117047) (lf 127008828350631) (lf 3277149))) (node (node (node (lf 2483200005) (lf 138548935098396) (lf 2483200005) (lf 2483200005)) (lf 792726454291169416) (lf 6376005711) (lf 2056419)) (node (node (lf 97316510998665) (lf 13087703092) (lf 97316510998665) (lf 97316510998665)) (lf 97318390276241) (lf 1777879) (lf 141304224686305)) (node (node (lf 18790662152) (lf 139653010145376) (lf 18790662152) (lf 18790662152)) (lf 33539064504349) (lf 123710025097375) (lf 3522857)) (node (lf 1335331) (lf 175926223028284) (lf 2056427) (lf 3342701))) (node (node (node (lf 9597689991) (lf 138549069316126) (lf 9597689991) (lf 9597689991)) (lf 7315365933) (lf 62128917192783) (lf 16980598971)) (node (node (lf 14161207443) (lf 12214689846) (lf 14161207443) (lf 14161207443)) (lf 1387141674136010772) (lf 14967070931) (lf 3252619)) (node (node (lf 981886983952629915) (lf 139654083887216) (lf 981886983952629915) (lf 981886983952629915)) (lf 106115557138605) (lf 1585320401457348688) (lf 3473719)) (node (lf 11342749829) (lf 178125984538690) (lf 1957999) (lf 3473785))) (node (node (node (lf 9740061023700435124228) (lf 15033172003) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 3154436111) (lf 132505178579089) (lf 1153060609606779068)) (node (node (lf 12147990677) (lf 139650862661696) (lf 12147990677) (lf 12147990677)) (lf 12819292327) (lf 139103053766813) (lf 3178765)) (node (lf 103914654638229) (lf 35738356211759) (lf 15906660517) (lf 3227975)) (node (lf 88859811120685952352403462) (lf 14027382921) (lf 140203773452495) (lf 85771570872336)))) (node (node (node (node (lf 1204357) (lf 92369446043676) (lf 1204357) (lf 1204357)) (lf 57727649128457) (lf 7315529805) (lf 141303419363565)) (node (node (lf 113809185431687) (lf 117659019165736) (lf 113809185431687) (lf 113809185431687)) (lf 62125695672361) (lf 188022797295686) (lf 141304359002361)) (node (node (lf 118208171532423) (lf 14362173526) (lf 118208171532423) (lf 118208171532423)) (lf 4094124059) (lf 69825498701855) (lf 3178789)) (node (lf 106113677910173) (lf 105015911309471) (lf 127008761233574) (lf 3408225))) (node (node (node (lf 11074084997) (lf 92369580261406) (lf 11074084997) (lf 11074084997)) (lf 1532077) (lf 7449862223) (lf 1859763)) (node (node (lf 7674638247921714299016) (lf 12080472116) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132504104607913) (lf 16711885015) (lf 141303956250817)) (node (node (lf 50029859676187) (lf 138553901154406) (lf 50029859676187) (lf 50029859676187)) (lf 35738221912093) (lf 140202699612319) (lf 3260715)) (node (lf 1368227) (lf 12953559217) (lf 62129722466349) (lf 3309935))) (node (node (node (lf 11208351879) (lf 12080021539) (lf 11208351879) (lf 11208351879)) (lf 15906250925) (lf 12396644407632502292496) (lf 9372081034554964132026)) (node (node (lf 1220629) (lf 138550679928886) (lf 1220629) (lf 1220629)) (lf 12685058197) (lf 9224371956933029675162) (lf 3350935)) (node (lf 33537050976269) (lf 139101174472877) (lf 193520556802128) (lf 3211583)) (node (lf 6641602578041397330052) (lf 12027736546106338197510) (lf 69826572574799) (lf 3219847))) (node (node (node (lf 92918464454789) (lf 1925155) (lf 92918464454789) (lf 92918464454789)) (lf 11879702695) (lf 132506252353681) (lf 69826438225983)) (node (node (lf 2080563219) (lf 15033983072) (lf 2080563219) (lf 2080563219)) (lf 12953510069) (lf 139103322218701) (lf 3391763)) (node (lf 8117288054694580748428) (lf 69823350956079) (lf 15839543460) (lf 3195211)) (node (lf 127005875314855) (lf 118761216065672) (lf 9372026984762366017742) (lf 92368640737296)))) (node (node (node (node (lf 1335443) (lf 10469531676) (lf 1335443) (lf 1335443)) (lf 10920940892388331929608) (lf 14832771277) (lf 141303419347121)) (node (node (lf 113810124955783) (lf 15771959336) (lf 113810124955783) (lf 113810124955783)) (lf 62126769446953) (lf 1540282755446259734) (lf 141304358969585)) (node (node (lf 963857191810515078) (lf 138552827412566) (lf 963857191810515078) (lf 963857191810515078)) (lf 12819325083) (lf 105784551419033653416149022) (lf 3227943)) (node (lf 123708011454623) (lf 140200551833775) (lf 62129454243881) (lf 3514795))) (node (node (node (lf 1105927) (lf 10603749406) (lf 1105927) (lf 1105927)) (lf 1053944579064430754) (lf 14027448463) (lf 991285)) (node (node (lf 1204243) (lf 138550545711156) (lf 1204243) (lf 1204243)) (lf 12550840499) (lf 16711950553) (lf 9482770506747171569856)) (node (node (lf 87421711769747) (lf 16643981419) (lf 87421711769747) (lf 87421711769747)) (lf 95509714830349899919622172) (lf 140202699514015) (lf 3375413)) (node (lf 29140078370853) (lf 17248559265) (lf 16175177901) (lf 3457393))) (node (node (node (lf 13356032135) (lf 12885426211) (lf 13356032135) (lf 13356032135)) (lf 12684992653) (lf 14027448465) (lf 141304224768221)) (node (node (lf 3557007381) (lf 117660629778496) (lf 3557007381) (lf 3557007381)) (lf 1499191) (lf 68725987057741) (lf 3514795)) (node (lf 10478020865789331144716) (lf 139100905971869) (lf 141302345474257) (lf 3375425)) (node (lf 30239321546759) (lf 15503909063) (lf 110621361578709332567638062) (lf 3506557))) (node (node (node (lf 756683911430455428) (lf 16107462768) (lf 756683911430455428) (lf 756683911430455428)) (lf 11745419407) (lf 1728659) (lf 1720444884026638398)) (node (node (lf 3691241495) (lf 1925187) (lf 3691241495) (lf 3691241495)) (lf 16711688375) (lf 14832738461) (lf 3408153)) (node (lf 8117414157133615890572) (lf 69823216672815) (lf 61029942616103) (lf 3342667)) (node (lf 127005338427527) (lf 14497218696) (lf 1974385) (lf 9664225296)))) (node (node (node (node (lf 872488965) (lf 126454307012636) (lf 872488965) (lf 872488965)) (lf 97318121824393) (lf 15906480269) (lf 1085498367919390896)) (node (node (lf 1187857) (lf 139649252048936) (lf 1187857) (lf 1187857)) (lf 97318524493969) (lf 972895731106496662) (lf 141304358772929)) (node (node (lf 1543675913) (lf 15772418144) (lf 1543675913) (lf 1543675913)) (lf 1548349) (lf 123710025162959) (lf 3408169)) (node (lf 123708011454609) (lf 9371810785588751483038) (lf 909419) (lf 3457383))) (node (node (node (lf 4764803079) (lf 126454441230366) (lf 4764803079) (lf 4764803079)) (lf 7315267629) (lf 16040845519) (lf 17249018073)) (node (node (lf 10403094675) (lf 13087719478) (lf 10403094675) (lf 10403094675)) (lf 12550824083) (lf 14967087323) (lf 3162371)) (node (node (lf 102815008776339) (lf 17046683755) (lf 102815008776339) (lf 102815008776339)) (lf 139101174472891) (lf 9371954918371161129118) (lf 3522869)) (node (lf 95119098552453) (lf 581699) (lf 16980484269) (lf 3375481))) (node (node (node (lf 2751537159) (lf 1335363) (lf 2751537159) (lf 2751537159)) (lf 3288719399) (lf 15101206733) (lf 141304224522429)) (node (node (lf 10537312403) (lf 15772155968) (lf 10537312403) (lf 10537312403)) (lf 170427993604118) (lf 15101305051) (lf 3178761)) (node (lf 88521223397525) (lf 1564735) (lf 9445746397716005191840) (lf 3506497)) (node (lf 56628540203047) (lf 118211393151111) (lf 132507192058031) (lf 3441023))) (node (node (node (lf 95118293082253) (lf 16912769148) (lf 95118293082253) (lf 95118293082253)) (lf 16040452239) (lf 14832836757) (lf 141304358887615)) (node (node (lf 5838921751) (lf 16643981379) (lf 5838921751) (lf 5838921751)) (lf 16711590057) (lf 1826911) (lf 3522841)) (node (lf 88521357615255) (lf 106115691405471) (lf 1612349146718330918) (lf 3424599)) (node (lf 8486322021408760414342) (lf 1695949) (lf 62129856716849) (lf 126453501706256))))) (node (node (node (node (node (lf 548883) (lf 86871887822876) (lf 548883) (lf 548883)) (lf 57727649128487) (lf 1053962173398220994) (lf 13577312605488510795824)) (node (node (lf 918828892453707908) (lf 105564391079976) (lf 918828892453707908) (lf 918828892453707908)) (lf 35737416622097) (lf 14765719700) (lf 1153061709118423230)) (node (node (lf 118208171532435) (lf 17047249022) (lf 118208171532435) (lf 118208171532435)) (lf 136352328237224) (lf 69825498701911) (lf 3522845)) (node (lf 8191210140627843072142) (lf 106115691307167) (lf 131407143297191) (lf 3211615))) (node (node (node (lf 78582687194285503361908741) (lf 139648446742556) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 385069) (lf 7449747535) (lf 2056403)) (node (node (lf 97317584773257) (lf 117659824472116) (lf 97317584773257) (lf 97317584773257)) (lf 132503030833321) (lf 16711885015) (lf 141304224686273)) (node (node (lf 18790645768) (lf 15435915366) (lf 18790645768) (lf 18790645768)) (lf 35738221977645) (lf 140202833862815) (lf 3162411)) (node (lf 303139) (lf 175926223028272) (lf 1941613) (lf 3211631))) (node (node (node (lf 10134560903) (lf 139648580960286) (lf 10134560903) (lf 10134560903)) (lf 7315234829) (lf 62128917192781) (lf 17114816731)) (node (node (lf 12013756563) (lf 15772074038) (lf 12013756563) (lf 12013756563)) (lf 12148170917) (lf 14967070875) (lf 3260675)) (node (node (lf 981886983818403986) (lf 138555109113976) (lf 981886983818403986) (lf 981886983818403986)) (lf 106115557138589) (lf 193520556818524) (lf 3506487)) (node (lf 12148121765) (lf 1630279) (lf 69826572574823) (lf 3506553))) (node (node (node (lf 92918464454791) (lf 15033720928) (lf 92918464454791) (lf 92918464454791)) (lf 7449468967) (lf 16175079633) (lf 1139548160517701820)) (node (node (lf 12147925125) (lf 14362001475) (lf 12147925125) (lf 12147925125)) (lf 12819292311) (lf 15101305037) (lf 3244301)) (node (lf 121506840682645) (lf 35738356211743) (lf 1933538) (lf 3293511)) (node (lf 96218610196615) (lf 14564253833) (lf 140203773452463) (lf 86871082516496)))) (node (node (node (node (lf 1597573) (lf 98966515908636) (lf 1597573) (lf 1597573)) (lf 10920688686960707141640) (lf 5436448781) (lf 132507192107217)) (node (node (lf 96217938927759) (lf 123156577386536) (lf 96217938927759) (lf 96217938927759)) (lf 35737416605713) (lf 188022797295638) (lf 141304359002353)) (node (node (lf 118209782210711) (lf 15772336214) (lf 118209782210711) (lf 118209782210711)) (lf 4228341787) (lf 69825364451415) (lf 3227941)) (node (lf 123705863954589) (lf 140200551866551) (lf 130857387475110) (lf 3440993))) (node (node (node (lf 11074117765) (lf 98966650126366) (lf 11074117765) (lf 11074117765)) (lf 1532079) (lf 14027448519) (lf 1728691)) (node (node (lf 7674638256168252850316) (lf 15772057652) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 132504104607889) (lf 1843417) (lf 141303956119745)) (node (node (lf 10404369013426501156891) (lf 139653412798566) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 68723839311917) (lf 140202699579599) (lf 3309867)) (node (lf 1466531) (lf 12953559201) (lf 13429788191944845393964) (lf 3342703))) (node (node (node (lf 13355835527) (lf 12080930868) (lf 13355835527) (lf 13355835527)) (lf 12684992677) (lf 12396716465226540220432) (lf 2072701)) (node (node (lf 1946329107) (lf 139650191573046) (lf 1946329107) (lf 1946329107)) (lf 12148056213) (lf 1810525) (lf 3416479)) (node (lf 51129237020685) (lf 139101174472861) (lf 141302345490653) (lf 3277119)) (node (lf 1368103) (lf 14430101703) (lf 69826572574767) (lf 3375485))) (node (node (node (lf 9731907717) (lf 1335403) (lf 9731907717) (lf 9731907717)) (lf 12819243183) (lf 8855446076609906966672) (lf 210015244632158)) (node (node (lf 3691175955) (lf 15435874371) (lf 3691175955) (lf 3691175955)) (lf 12282405033) (lf 123709890863261) (lf 3227925)) (node (lf 8117414157133615939732) (lf 69823350956063) (lf 1933476) (lf 3244363)) (node (lf 127004935774343) (lf 13960265864) (lf 8855513644349823500462) (lf 98965710602256)))) (node (node (node (node (lf 1597587) (lf 13087506460) (lf 1597587) (lf 1597587)) (lf 10920940892388331913224) (lf 15906513101) (lf 132507057660081)) (node (node (lf 113811198828687) (lf 131952670539816) (lf 113811198828687) (lf 113811198828687)) (lf 62125695639569) (lf 122609976631447) (lf 141304358969569)) (node (node (lf 963870386419851410) (lf 139652339056726) (lf 963870386419851410) (lf 963870386419851410)) (lf 12550824091) (lf 123710025195735) (lf 3309863)) (node (lf 106113677893777) (lf 140200551833759) (lf 66527500754985) (lf 3539297))) (node (node (node (lf 1006706695) (lf 13087522846) (lf 1006706695) (lf 1006706695)) (lf 1417261) (lf 14966972615) (lf 1024053)) (node (node (lf 1812111379) (lf 139650057355316) (lf 1812111379) (lf 1812111379)) (lf 12148170899) (lf 1794139) (lf 9482770506746634698944)) (node (node (lf 102815008792731) (lf 16644923512) (lf 102815008792731) (lf 102815008792731)) (lf 95509714816837451367415836) (lf 9371954918371161194702) (lf 3391797)) (node (lf 29139809902597) (lf 9445602264933595480224) (lf 139104396091597) (lf 3482023))) (node (node (node (lf 7305658333200028598407) (lf 12886237248) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15906349229) (lf 132506252353743) (lf 139105067180253)) (node (node (lf 3556941829) (lf 123158187999296) (lf 3556941829) (lf 3556941829)) (lf 1396149973036613654) (lf 53332555702301) (lf 3522821)) (node (lf 10478164998020038606868) (lf 139100905906333) (lf 141302345474209) (lf 3408193)) (node (lf 56628540153895) (lf 14430036103) (lf 110621361574202983892762670) (lf 3539325))) (node (node (node (lf 1155085) (lf 16643981347) (lf 1155085) (lf 1155085)) (lf 16040452263) (lf 14698602707) (lf 1720444884026638398)) (node (node (lf 5838725143) (lf 1597547) (lf 5838725143) (lf 5838725143)) (lf 16711606441) (lf 16980353181) (lf 3424537)) (node (lf 1302559) (lf 69823216672799) (lf 57731273252903) (lf 3178833)) (node (lf 127005875298439) (lf 647245) (lf 62129856946257) (lf 13087408144)))) (node (node (node (node (lf 1409359877) (lf 10469859356) (lf 1409359877) (lf 1409359877)) (lf 97318121808009) (lf 1062970472298815628) (lf 9445818464107209818288)) (node (node (lf 44533509398537) (lf 100067638165556) (lf 44533509398537) (lf 44533509398537)) (lf 132503030849705) (lf 999917878962077846) (lf 141304224751857)) (node (node (lf 153933104447496) (lf 131956428636256) (lf 153933104447496) (lf 153933104447496)) (lf 35738222026805) (lf 140202833862871) (lf 3424553)) (node (lf 864779649745649808) (lf 1581121) (lf 1941739) (lf 3539303))) (node (node (node (lf 2617434119) (lf 10604077086) (lf 2617434119) (lf 2617434119)) (lf 4094009381) (lf 16040714383) (lf 17181909208)) (node (node (lf 12013707411) (lf 117659958689846) (lf 12013707411) (lf 12013707411)) (lf 6863008549520194945170) (lf 14832853203) (lf 3187075)) (node (node (lf 120409073901723) (lf 17047576702) (lf 120409073901723) (lf 120409073901723)) (lf 103916399665309) (lf 9371954918370892693662) (lf 3359031)) (node (lf 11611218085) (lf 1630403) (lf 15906480301) (lf 3408249))) (node (node (node (lf 1140924421) (lf 1597603) (lf 1140924421) (lf 1140924421)) (lf 4228259887) (lf 16174948557) (lf 139104127525053)) (node (node (lf 12147925139) (lf 131954281152576) (lf 12147925139) (lf 12147925139)) (lf 1396149973036613654) (lf 139103322218715) (lf 3211529)) (node (lf 103914386186389) (lf 35738356244535) (lf 9445746397715736690848) (lf 3522881)) (node (lf 56628540137479) (lf 127007486173319) (lf 140203907735759) (lf 3473791))) (node (node (node (lf 112710479126669) (lf 17046683683) (lf 112710479126669) (lf 112710479126669)) (lf 8781505959783715618958) (lf 14765719762) (lf 141304358756543)) (node (node (lf 47832446984211) (lf 16644595832) (lf 47832446984211) (lf 47832446984211)) (lf 16711688361) (lf 53332690034775) (lf 3293467)) (node (lf 7010483411371519295630) (lf 140200686117051) (lf 1612345848116068390) (lf 3473751)) (node (lf 8486322024707295297670) (lf 1679555) (lf 62129722499121) (lf 131951059927056))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 10469269532) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 57727112241161) (lf 1679437) (lf 13577312605488242360368)) (node (node (lf 1171471) (lf 11274838056) (lf 1171471) (lf 1171471)) (lf 62126769446959) (lf 1761367) (lf 1153061708313116862)) (node (node (lf 118209782145171) (lf 123159664394326) (lf 118209782145171) (lf 118209782145171)) (lf 136352328220840) (lf 53332690001951) (lf 3490079)) (node (lf 8191210140077751713934) (lf 140200686117039) (lf 130857387704518) (lf 3318163))) (node (node (node (lf 9463472261) (lf 10603487262) (lf 9463472261) (lf 9463472261)) (lf 10994736881380318609442) (lf 6375989319) (lf 2056371)) (node (node (lf 6493974569610265067656) (lf 123157382692916) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 106114751766673) (lf 15101272279) (lf 141304224555201)) (node (node (lf 1269787) (lf 131956831289446) (lf 1269787) (lf 1269787)) (lf 35738221977629) (lf 140202699612375) (lf 3195179)) (node (lf 319523) (lf 175926223011888) (lf 68727060930637) (lf 3244399))) (node (node (node (lf 11208302727) (lf 11274616867) (lf 11208302727) (lf 11208302727)) (lf 11879686309) (lf 53331750395921) (lf 17114816699)) (node (node (lf 14161240211) (lf 131953610063926) (lf 14161240211) (lf 14161240211)) (lf 99517816152213) (lf 14698569883) (lf 3293443)) (node (node (lf 981886983952621714) (lf 139654620758136) (lf 981886983952621714) (lf 981886983952621714)) (lf 139101174472885) (lf 1585320401457348688) (lf 3522871)) (node (lf 11611185285) (lf 56630687948871) (lf 62129856897103) (lf 3539321))) (node (node (node (lf 9731907719) (lf 15435874339) (lf 9731907719) (lf 9731907719)) (lf 7449600047) (lf 15101206673) (lf 1153060608667254972)) (node (node (lf 810733704834072708) (lf 14362894422) (lf 810733704834072708) (lf 810733704834072708)) (lf 12282290327) (lf 16980386013) (lf 3457297)) (node (lf 121508719763613) (lf 69823350956087) (lf 15839543460) (lf 3342663)) (node (lf 127005338443943) (lf 14564335753) (lf 131407143362735) (lf 9663963152)))) (node (node (node (node (lf 1204359) (lf 100066027552796) (lf 1204359) (lf 1204359)) (lf 10920940892388331929636) (lf 7315628109) (lf 141303419363537)) (node (node (lf 113810124972175) (lf 126455112319016) (lf 113810124972175) (lf 113810124972175)) (lf 62126769446957) (lf 188022327394326) (lf 141304359002337)) (node (node (lf 118209782145159) (lf 131955757547606) (lf 118209782145159) (lf 118209782145159)) (lf 12819341499) (lf 52232909938719) (lf 3309861)) (node (lf 106113677910161) (lf 140200551866527) (lf 1071983720075411622) (lf 3473761))) (node (node (node (lf 11074183301) (lf 100066161770526) (lf 11074183301) (lf 11074183301)) (lf 1925295) (lf 14966989007) (lf 137454121795762)) (node (node (lf 7674638256168252850312) (lf 131953475846196) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 8855301943827497320616) (lf 16711950553) (lf 141303419248833)) (node (node (lf 10404369013426366930962) (lf 16107044971) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 68723839311901) (lf 122609976598687) (lf 3326251)) (node (lf 1859747) (lf 17248559293) (lf 16980517101) (lf 3375473))) (node (node (node (lf 11208417415) (lf 12214255651) (lf 11208417415) (lf 11208417415)) (lf 11611185293) (lf 15101206735) (lf 1711436585126035516)) (node (node (lf 3556941843) (lf 12885450816) (lf 3556941843) (lf 3556941843)) (lf 103915996881045) (lf 68725987057755) (lf 3449251)) (node (lf 51131384569877) (lf 103915996946589) (lf 141302345490641) (lf 3326271)) (node (lf 30239724216359) (lf 15503843527) (lf 69826438291503) (lf 3391869))) (node (node (node (lf 11342520453) (lf 1925283) (lf 11342520453) (lf 11342520453)) (lf 16040468655) (lf 1761491) (lf 210015244632126)) (node (node (lf 5838659603) (lf 15436636262) (lf 5838659603) (lf 5838659603)) (lf 16711606453) (lf 139103322218653) (lf 3277077)) (node (lf 8117414157133615939724) (lf 69823216705591) (lf 1892455) (lf 3260747)) (node (lf 100617059360903) (lf 14497136776) (lf 9372026984762365821102) (lf 100065222246416)))) (node (node (node (node (lf 873787397950718084) (lf 117658213859356) (lf 873787397950718084) (lf 873787397950718084)) (lf 11342766245) (lf 15906611405) (lf 1153054011731837136)) (node (node (lf 783713206245908614) (lf 136350717116456) (lf 783713206245908614) (lf 783713206245908614)) (lf 62126769446929) (lf 999917878962176198) (lf 141304358969537)) (node (node (lf 963870385950048390) (lf 126458870415456) (lf 963870385950048390) (lf 963870385950048390)) (lf 16845856923) (lf 140202833862875) (lf 3326247)) (node (lf 123705863938193) (lf 140200551768223) (lf 66528037642281) (lf 3359079))) (node (node (node (lf 1543577607) (lf 117658348077086) (lf 1543577607) (lf 1543577607)) (lf 3288703013) (lf 16040714439) (lf 2039929)) (node (node (lf 1234000593027235859) (lf 105565330604086) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 12550856883) (lf 6376104027) (lf 9482770504547611443392)) (node (node (lf 120407194837147) (lf 16912449643) (lf 120407194837147) (lf 120407194837147)) (lf 106115557187765) (lf 8265145767599913156766) (lf 3473717)) (node (lf 10773096719422698307588) (lf 1597507) (lf 139104396091565) (lf 3539313))) (node (node (node (lf 1122313) (lf 548899) (lf 1122313) (lf 1122313)) (lf 15906218125) (lf 123709085573265) (lf 141304224653533)) (node (node (lf 10182836931262867980292) (lf 126456722931776) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 170428463505446) (lf 68725987057693) (lf 3547567)) (node (lf 10478164998020038606860) (lf 7084401006900703232156) (lf 9445746397716005191888) (lf 3440961)) (node (lf 56627600613383) (lf 15503777927) (lf 140203907735783) (lf 3359103))) (node (node (node (lf 9887797121270329483268) (lf 16644333688) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12819226767) (lf 14430134419) (lf 141304358985967)) (node (node (lf 3691175943) (lf 16107044931) (lf 3691175943) (lf 3691175943)) (lf 12953493673) (lf 139103053652125) (lf 3473689)) (node (lf 10551960982613777399830) (lf 96114251522628260181950494) (lf 61029808136231) (lf 3211601)) (node (lf 6715398561535624495238) (lf 745539) (lf 62129856913489) (lf 117657408552976)))) (node (node (node (node (lf 2483101701) (lf 131951865233436) (lf 2483101701) (lf 2483101701)) (lf 11342749833) (lf 1695823) (lf 1153054011731607728)) (node (node (lf 10035389090457605750792) (lf 105565196386356) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 106114751783057) (lf 999917328870719638) (lf 141304224751841)) (node (node (lf 18790662164) (lf 136354475212896) (lf 18790662164) (lf 18790662164)) (lf 35738222026781) (lf 123710025162911) (lf 3457321)) (node (lf 1008911880453079184) (lf 35738356260913) (lf 1958123) (lf 3178861))) (node (node (node (lf 4764917767) (lf 131951999451166) (lf 4764917767) (lf 4764917767)) (lf 7315234853) (lf 8781650092566125265038) (lf 17114833147)) (node (node (lf 14161191059) (lf 123157516910646) (lf 14161191059) (lf 14161191059)) (lf 1482805) (lf 16846135515) (lf 3195139)) (node (node (lf 837756402579759250) (lf 136355548954736) (lf 837756402579759250) (lf 837756402579759250)) (lf 139100906021045) (lf 1843297) (lf 3408183)) (node (lf 99517145063557) (lf 1728707) (lf 139104127393965) (lf 3424633))) (node (node (node (lf 2751537157) (lf 14362001443) (lf 2751537157) (lf 2751537157)) (lf 7449485359) (lf 14027432081) (lf 1153060609606910172)) (node (node (lf 99516339626117) (lf 136352327729216) (lf 99516339626117) (lf 99516339626117)) (lf 12282388647) (lf 16980353243) (lf 3227913)) (node (lf 121506572230805) (lf 35738356244511) (lf 9445746396616225063072) (lf 3547567)) (node (lf 88858040197222780681601030) (lf 127008023044231) (lf 140203907735727) (lf 3506559))) (node (node (node (lf 112710479093893) (lf 17046986878) (lf 112710479093893) (lf 112710479093893)) (lf 1450033) (lf 120960776290452) (lf 140204578824383)) (node (node (lf 47832447049751) (lf 16912449603) (lf 47832447049751) (lf 47832447049751)) (lf 105565331554472) (lf 69825498701915) (lf 3326235)) (node (lf 8191075032088930599054) (lf 106115691372719) (lf 13208364209916567142438) (lf 3490135)) (node (lf 1384489) (lf 1695939) (lf 62129454063665) (lf 136349106503696))))) (node (node (node (node (node (lf 1106053) (lf 10940022812) (lf 1106053) (lf 1106053)) (lf 57727112224777) (lf 6241787981) (lf 13577312604388730732592)) (node (node (lf 87420906365063) (lf 13087604776) (lf 87420906365063) (lf 87420906365063)) (lf 35737416605737) (lf 52232641372183) (lf 1148555359906676926)) (node (node (lf 100615985488007) (lf 126458199326806) (lf 100615985488007) (lf 100615985488007)) (lf 4228358203) (lf 69825498701903) (lf 3522847)) (node (lf 88521357631633) (lf 140200686117023) (lf 130857387704486) (lf 3375457))) (node (node (node (lf 10000343173) (lf 10940039198) (lf 10000343173) (lf 10000343173)) (lf 1433773) (lf 7449731143) (lf 1859795)) (node (node (lf 7674566190327676371080) (lf 126455917625396) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 132504104607917) (lf 136904298930391) (lf 141303956250849)) (node (node (lf 32437673631771) (lf 136354877866086) (lf 32437673631771) (lf 32437673631771)) (lf 68723839311925) (lf 122610245099679) (lf 3244331)) (node (lf 1351843) (lf 12953575613) (lf 68727060930605) (lf 3285391))) (node (node (node (lf 13355786375) (lf 11275624488) (lf 13355786375) (lf 13355786375)) (lf 12685025453) (lf 62128917192721) (lf 16846119099)) (node (node (lf 7748434236364146507923) (lf 136351656640566) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12685058213) (lf 16846119067) (lf 3326211)) (node (node (lf 1286173) (lf 139654889193596) (lf 1286173) (lf 1286173)) (lf 106115557073053) (lf 193520556818512) (lf 3277117)) (node (lf 12148056197) (lf 56630687883271) (lf 62129856897071) (lf 3187075))) (node (node (node (lf 11342520455) (lf 15436374118) (lf 11342520455) (lf 11342520455)) (lf 7449468943) (lf 16174948497) (lf 2089087)) (node (node (lf 1237015) (lf 15033172035) (lf 1237015) (lf 1237015)) (lf 855784546461073558) (lf 15101304989) (lf 3522833)) (node (lf 6936696433977169445004) (lf 35738356146207) (lf 1851556) (lf 3162443)) (node (lf 100616656707719) (lf 14497218758) (lf 140203773255855) (lf 10939924496)))) (node (node (node (node (lf 1597575) (lf 105563585773596) (lf 1597575) (lf 1597575)) (lf 10920940888539839889416) (lf 7315496973) (lf 141303419347153)) (node (node (lf 96217938911367) (lf 11275165736) (lf 96217938911367) (lf 96217938911367)) (lf 35737416572945) (lf 1540282755446259734) (lf 141304359002305)) (node (node (lf 819742003734659206) (lf 136353804124246) (lf 819742003734659206) (lf 819742003734659206)) (lf 12685107355) (lf 69825364418591) (lf 3211559)) (node (lf 123705863954577) (lf 105015642808479) (lf 66528037642343) (lf 3490145))) (node (node (node (lf 738671712145571973) (lf 105563719991326) (lf 738671712145571973) (lf 738671712145571973)) (lf 1925307) (lf 16040730831) (lf 1024121)) (node (node (lf 7674638256168252833928) (lf 136351522422836) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12282405043) (lf 2040025) (lf 9482770506747171700960)) (node (node (lf 10404369013426501148690) (lf 16108052592) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 33538661785629) (lf 140202699579551) (lf 3178801)) (node (lf 1351717) (lf 17248559281) (lf 16175177933) (lf 3441009))) (node (node (node (lf 13355901063) (lf 12215148598) (lf 13355901063) (lf 13355901063)) (lf 15906218149) (lf 16174948559) (lf 141304224768237)) (node (node (lf 1946329093) (lf 13087801408) (lf 1946329093) (lf 1946329093)) (lf 846776247694688404) (lf 53332555816989) (lf 3482023)) (node (lf 51131384569869) (lf 139100905971885) (lf 123709890961569) (lf 3350935)) (node (lf 56628003282983) (lf 13893165191) (lf 110620845065368920025317422) (lf 3416479))) (node (node (node (lf 11342585993) (lf 16107044899) (lf 11342585993) (lf 11342585993)) (lf 12819226791) (lf 1794259) (lf 210015244501054)) (node (node (lf 2080563207) (lf 876611) (lf 2080563207) (lf 2080563207)) (lf 12953510057) (lf 16980353229) (lf 3375385)) (node (lf 8117414155484147122316) (lf 69823216705567) (lf 61029942616135) (lf 3293515)) (node (lf 127005875364007) (lf 118761216065672) (lf 9372022478413690945710) (lf 105562780467216)))) (node (node (node (node (lf 1089541) (lf 123155772080156) (lf 1089541) (lf 1089541)) (lf 92919941079177) (lf 14832738445) (lf 1153054011731837104)) (node (node (lf 927837190414786694) (lf 138549740404776) (lf 927837190414786694) (lf 927837190414786694)) (lf 91882494582086001678942224) (lf 999917878962176150) (lf 141304358904001)) (node (node (lf 963870386419851398) (lf 15033262176) (lf 963870386419851398) (lf 963870386419851398)) (lf 9224227824150620029082) (lf 123710025195679) (lf 3375401)) (node (lf 123708011454621) (lf 9371810785588751548590) (lf 893035) (lf 3424615))) (node (node (node (lf 2617319431) (lf 123155906297886) (lf 2617319431) (lf 2617319431)) (lf 4094042157) (lf 13893165199) (lf 25233924200)) (node (node (lf 10134659219) (lf 12214362166) (lf 10134659219) (lf 10134659219)) (lf 12282388627) (lf 6241869851) (lf 9482761497348356702400)) (node (node (lf 102814874558611) (lf 16913358972) (lf 102814874558611) (lf 102814874558611)) (lf 106115557187741) (lf 9371954918371161194654) (lf 3506485)) (node (lf 10773132750418740527108) (lf 565315) (lf 16980484301) (lf 3252619))) (node (node (node (lf 1140924423) (lf 1597475) (lf 1140924423) (lf 1140924423)) (lf 1433647) (lf 132505178595473) (lf 141304224653501)) (node (node (lf 99516339626131) (lf 12885778496) (lf 99516339626131) (lf 99516339626131)) (lf 170428463505430) (lf 12839492372788972978204) (lf 3383707)) (node (lf 10478164998020038557708) (lf 9298023808194401632412) (lf 8302034753247350751392) (lf 3473729)) (node (lf 30239724199943) (lf 127008023109831) (lf 132507192058063) (lf 3383707))) (node (node (node (lf 86321394720901) (lf 16912449571) (lf 86321394720901) (lf 86321394720901)) (lf 16040583343) (lf 14832836819) (lf 141304358887647)) (node (node (lf 5838659591) (lf 16107724912) (lf 5838659591) (lf 5838659591)) (lf 16711688373) (lf 9298167940976811278492) (lf 3490073)) (node (lf 10551960982613777367054) (lf 106115691405495) (lf 1612349146718330950) (lf 3359063)) (node (lf 8486285992611741450374) (lf 12175328519692063703106) (lf 62129856913457) (lf 123154966773776)))) (node (node (node (node (lf 2483134469) (lf 136349911810076) (lf 2483134469) (lf 2483134469)) (lf 11879653513) (lf 5436465223) (lf 1153054011597390000)) (node (node (lf 10035389090457605734408) (lf 12080144436) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 132504104607919) (lf 15101272279) (lf 141304224751809)) (node (node (lf 153933104447496) (lf 138553498501216) (lf 153933104447496) (lf 153933104447496)) (lf 68723839311931) (lf 140202833862863) (lf 3506473)) (node (lf 1008911880453062800) (lf 1441187619047702576) (lf 1925347) (lf 3309933))) (node (node (node (lf 4765048839) (lf 136350046027806) (lf 4765048839) (lf 4765048839)) (lf 4094009357) (lf 1712209) (lf 16980599003)) (node (node (lf 10403111059) (lf 126456051843126) (lf 10403111059) (lf 10403111059)) (lf 33538661720085) (lf 14832853147) (lf 3227907)) (node (node (lf 981871590655615122) (lf 138554572243056) (lf 981871590655615122) (lf 981871590655615122)) (lf 139100906021021) (lf 53332690051153) (lf 3424567)) (node (lf 12148088997) (lf 1859779) (lf 9298240007368015970476) (lf 3449251))) (node (node (node (lf 2751602697) (lf 14362632278) (lf 2751602697) (lf 2751602697)) (lf 4228243495) (lf 123709085556881) (lf 1153060609606910140)) (node (node (lf 10537312389) (lf 138551351017536) (lf 10537312389) (lf 10537312389)) (lf 12282388631) (lf 14832853149) (lf 3326217)) (node (lf 121508719730843) (lf 69823350956091) (lf 1892579) (lf 3195205)) (node (lf 88859811084653856798556166) (lf 8486466157489704943750) (lf 132507191861423) (lf 3539327))) (node (node (node (lf 918828891648401540) (lf 98967321215016) (lf 918828891648401540) (lf 918828891648401540)) (lf 35737416622121) (lf 14497235092) (lf 1153061709118554334)) (node (node (lf 47832446984199) (lf 16913031292) (lf 47832446984199) (lf 47832446984199)) (lf 136352328237236) (lf 53332690034719) (lf 3391773)) (node (lf 8191210140627843104918) (lf 106115691372703) (lf 1612349146650951718) (lf 3539287)) (node (lf 22542605918217) (lf 1794255) (lf 13577312605488510992464) (lf 138548129792016))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x12224a4c3630741 0x23124a5c3c50a02 0x207a4a6c8bf0b1e 0xc64192866309e6) (w 0xb9c2498534929f 0x1e2a249c62b0982 0x254637984c18f7e 0x8c24a9c3730cdd)) (q (w 0x123a4aac37b070a 0x48437786d70eee 0x123a4acc50512af 0x14ac24a495b8a0a) (w 0x257e3eb877692bb 0x1dec36787990af5 0x25863eb873a8d9f 0x259616b89638dde))) (q (q (w 0x14244a94967823a 0x25a63e787cc92a7 0x7361b881cd05a9 0x1c2439381b5044a) (w 0x1ae435f86bb0d82 0x9e404b4709800a 0x25b607c811c92d7 0xb3a4b7c5c30cd9)) (q (w 0x16b432e4971837e 0x5c4187814492e7 0x257c377416982d2 0x25de090848b12eb) (w 0x1de436687d90cdd 0x148428b84028d9b 0x25ee07e82d692f3 0x1f524bec63d0cb9)))) (q (q (q (w 0x874167497f8fae 0x260e07e848c9303 0x143c4c2c6cd0915 0xf2c24d498781fa) (w 0x38c23f49898a32 0x256e079895a9317 0x22c24c6c68912f9 0x234a4c7c8ad0b5a)) (q (w 0x237a4c8c69f0d3a 0x26464c8891f0d56 0xe0e1bc83830461 0x23724c9c4af115d) (w 0x6fc2b54995895e 0x1bfe3e786fe932f 0x1a3c33049998f12 0x1f3c3a9499b8c7a))) (q (q (w 0x1a5434488de933b 0x251c34f88e0933f 0x16b44be49a1933e 0x1f243b449a391b6) (w 0x269e31e8660934b 0x1e1a4d4c3451335 0x26b63ea89ab8fae 0x1a2431d49af8a8e)) (q (w 0x19b42b886369363 0x26d61c386829367 0x250c4a2868f11b9 0x1ecc3bd49b79342) (w 0x16b42b149b98f32 0x26ae4d587769377 0x7a42c449bd8912 0x27061e88588937f))))) (q (q (q (q (w 0x1d644e1c7910f1d 0x15124e3c547138b 0x12622a2c7dd1386 0x147424b49c987a2) (w 0x273636887dc9397 0x126a4e7c63d0cbd 0xd9433749d187a6 0x27563eb875093a7)) (q (w 0x1d424ebc68d134d 0xe8c16a89d992c2 0x132c2d1866293b7 0x277e3eb87ac93bb) (w 0x16b433249e18f2a 0x1c06368870093c7 0x1dba4f2c7870a8d 0x8941fb872b0f0a))) (q (q (w 0x27a62ee823093cf 0x36c00a49eb8b3a 0x27be1e9801493db 0x1cb24f8c3450cc1) (w 0x1982396c2250d92 0x190411849f386a2 0x27de1ac83a293eb 0x100a4fcc4f308f9)) (q (w 0x1cca4fdc4df09e2 0x23ec00a49fd8f9e 0x16cc33248fb90ea 0xf4c24c49ff89ea) (w 0x13cc31e89f29403 0xe2e1c5823093e7 0xe8c4eac9d50fa9 0x281631584809407)))) (q (q (q (w 0x27ba503c1bf059e 0x18ac24c49ef8776 0x1ef63df87bc9413 0x1f5c3ca4a0b8eaa) (w 0x283e2d68614941b 0x542508c63f0991 0x284e16087370e02 0x1f52395c72b0449)) (q (w 0x6fc11047d593be 0x16d4151861e93bf 0x285e1c98182942b 0x122a50cc9d512dd) (w 0x1e1c50dc6d70eee 0x5250fc547143b 0x287a419c8271066 0x27641d04a1f8a06))) (q (q (w 0x27ee4fd847a9443 0x100a4f6c0e313d9 0x11fc241846f082a 0x85412781c9005a) (w 0x242c0d485630ace 0xfc401482ce9447 0x120c277841106ae 0x11bc2388403002a)) (q (w 0x27b64f6847f0c56 0xbb40fa82270456 0x51c51182f705f2 0x120a511c90b0352) (w 0x542788a2581be 0x27ec23784710806 0x288e5118815144f 0x100c514c4f10905)))))) (q (q (q (q (q (w 0x1a444894a2b88de 0xe841488365121a 0xa444ed4a2d874a 0x1541f84a2f86ca) (w 0x27641694a31887e 0x28ce209856285a7 0xb524edc36513b5 0x288416a4a3586ca)) (q (w 0x26743e64a3786ca 0x1ccc3e787188f9b 0x10cc26185328e33 0x1dfa4cec18302f6) (w 0x28e63a284910daa 0x159a51dc46f0805 0x28aa51ec483005a 0x8ac4f689fb01c2))) (q (q (w 0xbe417681f5044e 0x27b625781a905ee 0x1b2c0d787330581 0x1de63df87788d97) (w 0xdac1d149fb8fb2 0x1b5c3bb84889457 0x290631e867e947f 0x1cfe3ec87bf0e7d)) (q (w 0x1afa521c66f05aa 0x291600287270f6e 0x158c2b3824f0b7d 0x29261a78230948f) (w 0x1ebc525c7bf0e35 0x293626584808f5f 0x151a524c33d1491 0x1cec16c4a4f9386)))) (q (q (q (w 0x140c2444a518dae 0x4d427084c894a7 0x29562db856289c3 0xae615c86410c59) (w 0xcfe19f83530461 0xe5a52bc9ad0cdd 0xe5e0c1817d0622 0x31a363c6c90d8d)) (q (w 0xad431646c98566 0x296e3c8877c94b3 0x290a52ec63f0c59 0xe8252fc50906e6) (w 0x150a530c543138a 0x26ac2a149bd937a 0x2996251863a94c7 0x1232533c4af0c75))) (q (q (w 0xb6c3a186d10efa 0x1b443a182d894d3 0x29ae24786d18efa 0x8c2536c2910745) (w 0x3e45354a6f8c8a 0x2566079895894d7 0x29c63f881871021 0x151a37cc6d50df1)) (q (w 0x10fc2a44a73888e 0x1b0435f800494eb 0x1b0620a85628d7f 0x29b253bc13302fd) (w 0x17c0904a6d86ca 0x29ee39687aa94f3 0x1c6a53ec0e70239 0x1b5439044c18982))))) (q (q (q (q (w 0x1c8636a87448e37 0x794118474585aa 0x1b5636a873883cb 0x89239cca450449) (w 0xd6434347278e4e 0x1dae3b583f6948b 0x8c219ac3350461 0x1ec21a6c34d0676)) (q (w 0x29fe3c687b18f66 0x24fa540c5490c0e 0x2502541c6890d22 0x2a1654189470d36) (w 0x14a4543c1350991 0x11d415c4a898c86 0x1ccc3e786f08573 0x1b5c39d8a348e67))) (q (q (w 0x2a363aa83a29517 0x1592547c9510a91 0x3c416d4a918b72 0xb6c4b181209527) (w 0x1aec35c8004952b 0x1aee17888de8d73 0x3e454bc6d10919 0x1c763d9871c9533)) (q (w 0x25d42464a9b8dea 0x2a7e07c8a9d92da 0x1df63be89cd0cd5 0x1a1a4e6c5a114dd) (w 0x3d40904a6f8a52 0x2a8e07c82d89543 0x4d42014aa58396 0x1bce3df86f2954f)))) (q (q (q (w 0x2aae08e8aa98eaa 0xb6a556c0c90239 0x298c5294aaf86c6 0x18f43404ab18a06) (w 0x234417888ba9567 0x2ade079882c956b 0x9942e7835f14f5 0xe9253dc66b0cde)) (q (w 0x1ddc5294ab98ea2 0x8bc20146d78dae 0x13bc26e862d0576 0x11fc05b847b0ca2) (w 0xf5c251846d092e 0x8be2c081a90776 0x242c1e684af1445 0x1440d483bb045e))) (q (q (w 0x2aee28184f90b02 0xeec48583cd1445 0x288e2c080510352 0x288c55ec46d092d) (w 0x140c55d84af05ca 0x18e45334abb89f2 0x18b4328847a957f 0x48c51885469583)) (q (w 0x1bbc27784830192 0x28ec5604ac38f0e 0x2b162cd85629477 0x288c36b8ac31476) (w 0x2afc16e83d1079a 0x2aec2c083c30776 0x17e42a34a2394ce 0x8542c085669577))))))) (q (q (q (q (q (q (w 0x299c34f8a2305fa 0x29ac1e889129447 0x244a535c1cb0786 0x29ac27c822f1532) (w 0x1a240e583c31196 0x52117ca671446 0x28ec23884ef147a 0xf3425782dd1582)) (q (w 0xeec511893b045e 0x1a242c080510352 0xf344f6422f94ce 0x8bc4f6c0510776) (w 0x28ee17681f49447 0x6a40fe8a23045a 0x27b2511c22f00a2 0x8bc51182f91122))) (q (q (w 0x22463c38542845f 0x27b23bbc7770919 0x2aa4090422d845a 0x28ea511c3a513db) (w 0x1440d482f9045a 0x28ee1c98686845b 0x2322535c0d30245 0x4c40b54abf8c66)) (q (w 0xeec2578a269583 0x2aa513c0510352 0x8bc55f4ac380f2 0xf4454c8910958f) (w 0x8bc0e583c30c66 0x18cc46f4a99958e 0x123c4d58546958f 0x8bc31986ba9593)))) (q (q (q (w 0x1b5c3774acb9532 0x1ffc23383f0959b 0x2b34091805500be 0x344257893f150a) (w 0x1d4c3658566959b 0x3445668291074a 0xf345138821064a 0x2b2c2c083c31222)) (q (w 0x2a640f48897126e 0x60a365c3d1045e 0x120249bc12101ce 0x140c44c4acb8192) (w 0xadc3164acd9112 0x4c40634acf88e2 0x11c415b8ad181b2 0x2b561c6868695a7))) (q (q (w 0x152256bc43f07e1 0x1bbc3c381211462 0x1ddc40587d709aa 0x22c445580f9144e) (w 0xf0c54c889b1146 0xf441e6822d045e 0x1b0423d4777895e 0x1a1c31186430806)) (q (w 0x12bc27c85031166 0x168c32646c19156 0x1fac45684670c32 0xe9413e828f0522) (w 0x1e3c3c887590fa2 0x135419686c10a86 0x21fc44e8a271016 0x16041dd88a31156))))) (q (q (q (q (w 0xf441e6822d0b06 0x1ddc17082f105e6 0x1b2c45842e18c66 0x8bc1168a6705c2) (w 0x8be4e28548845b 0x1cec170c7d70e2d 0x1b0623889f88b03 0x5f2365c373130d)) (q (w 0xc4c316473b8172 0x26943c14777862a 0x191456a478387ee 0x9c613880968faf) (w 0x1e3c3c887590749 0xa3c1d2478f8a92 0xcd61a083349157 0xd0633587d50c01))) (q (q (w 0x1fda4c3c5cb0502 0xb4c1d149a580be 0x27e6258863a85a7 0x2a9a2ddc5bb0ac5) (w 0x25e40c1817f086e 0x18cc4a349798776 0x28c6490869d144f 0xfc254cc5a30c01)) (q (w 0x2aac1d24aa78052 0x2b56319891e9557 0x11fa56cc6930d12 0xcb41d24adb88da) (w 0x143c1b5866e95bb 0x2b8604580ac95bf 0x1812571c5c30cd5 0x1f62572c66b0faa)))) (q (q (q (w 0x8a41cc4ae78f7e 0x157c2c44399844e 0x24003811095d3 0x2bae2f182308223) (w 0x1262576c5190929 0x2bc60828aef88ea 0xcde19b83470461 0x1d7a1a3c5230d05)) (q (w 0x10d42f6475f8f92 0x2bd6126817095e7 0x278630089e10aed 0x19ca57bc55f0b0d) (w 0x19ce3cb87bf0fb2 0x2be627484590ab9 0x15a2573cae70f2d 0x1ecc3cc4afb859a))) (q (q (w 0x114c28c855a8f33 0xb86170879488a7 0xc5a3cac3c30b19 0x27ec2454afd8266) (w 0x2af624f8abc95ff 0x197a580c5c10b09 0x11c2c44b038b5a 0x2c1e0478182960b)) (q (w 0x12584c4190105 0x146c24d46c78d8e 0x250414988009617 0x2c3e0458182961b) (w 0xe2a588c0870159 0x2754338438b8722 0x2c4e2e186008723 0x1a1a57dcafb0cc5)))))) (q (q (q (q (q (w 0xa3c3fd4b158b82 0x1d743ad4b178522 0x2c6601581708eb7 0x2bfe2878aff15bd) (w 0x44a58dc08d0879 0x1e5a089c117001a 0x139423e41178f7e 0x1efe2d785628f2f)) (q (w 0x2c761a483390461 0x1c1a58fc55f0b09 0x282c1d147078eba 0x1a0c2ee89cc9643) (w 0x1d6c1d14b238d0a 0x2b7c1b58a02964b 0x2c9e31085689407 0xe343414b298cba))) (q (q (w 0x25aa595c9cd0462 0x124138496b8876 0x7e60d481f88093 0x1922138c1ab0575) (w 0x16742f742bb8b42 0x17a62ce85e88b43 0x17aa1efc3bb07bd 0x12944c445eb8b3a)) (q (w 0x7d60d481f48bdf 0x7da0fdc1a903f5 0x16742f641f78352 0x166e2cd85be8bdb) (w 0x2bca0e4c1a70391 0x165c2d545bf8b3a 0x7760d281dc8b57 0x77a0f0c1a503c1)))) (q (q (q (w 0xedc1e041df834a 0xf061dc83c8876f 0x174a1e4c5990ba1 0x16642e745d18b32) (w 0x6d60d181b48b9f 0x2aba0dbc1a3036d 0x62c4bc45d381fa 0x1c260d187088c93)) (q (w 0x12362c6c50009 0x1b0c00246bd8d7a 0x8e3698022800b 0x89205ac6e90169) (w 0x1c9411246c38e46 0x89639482248da7 0xfda374c76707ed 0x1db41fb47238ed2))) (q (q (w 0x1ca63b783f68e4b 0x2d21fbc77107ed 0x1ecc37240b58f9e 0x1bde3c886f68dcb) (w 0x1c0a382c7910e09 0x1d7437347038eba 0x8e3ae80228dcf 0x1ba2361c7c70d85)) (q (w 0x1f2435e46e98f8e 0x1b4e3e486d28d7b 0x1b72391c7c90e45 0x1edc37546dd8f6e) (w 0x1c2e3db870a8dd7 0x1d82388c7b70e21 0x1e9c002475d8f6e 0x8963d38224800b))))) (q (q (q (q (w 0x1bea392c7a70e49 0x1e143b146fb8f0a 0x1b163c286c48ec3 0x1d32394c7850e51) (w 0x1d3c37e474d8e9e 0x1c563a787148dfb 0x5236fc74f0dbd 0xef400a43fd87fa)) (q (w 0x1d3e42b8014877b 0x523b1c8f30029 0xeec00a43b5876a 0xefe1df80148777) (w 0x521fdc3fb0029 0x221c00a44018802 0x1da646780148ecf 0x523b6c8ff0029))) (q (q (w 0x23dc00a476f9206 0x1e1647280148ee3 0x523c8c8b90029 0x23a400a47a791da) (w 0x1ede45080148f67 0x523e3c7f30029 0x4c20140159026 0x1f2642d84028027)) (q (w 0x100a005c00b0805 0x21b43e4400f801e 0x6860d0874e8807 0xed23a7c86b0ec5) (w 0x6b41df43b590b2 0x1d8e4238766877f 0x1db23b3c8530ed1 0x21f43b7476990f2)))) (q (q (q (w 0x1dbe43887708edb 0x1e423b8c85f0f09 0x219c3d34785909e 0x1e9e43187b28f23) (w 0x1f1a3d9c84b0f6d 0x201c00a47b78fce 0x1f1e2728482802b 0x1f2619283271041)) (q (w 0x23ea3e7c46307e1 0x24cc005800f0026 0x1fce1b1897a8fcf 0x1f7c409c72105ad) (w 0x1904151835490af 0x16b4332865d0c3e 0x21b6129866090b7 0xe82443c37312f5))) (q (q (w 0x170c45348a19416 0xd8c46548b9915a 0xcb440548cf86d6 0x7a42c348e5864e) (w 0x181a476c5d511d3 0x111c10987af8f5e 0x19b2479c29300be 0x23de310858d0b82)) (q (w 0x27d247fc4a108fd 0x240e33286610492 0x1ce60e781d50e71 0x8c2499c63d0d05) (w 0x1afa152c2a5053a 0x13f4337497981d6 0x110422183f69313 0x2bce067812293eb)))))))) (q (q (q (q (q (q (q (w 0x27762a489dd0c0d 0xe92596c2b115f9 0x16643004b2f8522 0x68c1064b318b2e) (w 0x11cc2704b33834a 0x31a270c63f0a4e 0xacc23a80c78206 0x23ea06bc0d70262)) (q (w 0xa9259ac06b00ca 0x230e3f688c3109e 0x1e7e394879f0b55 0xb5a59bc9ad0a85) (w 0x13f42a14b3981d6 0x2cf60f0820c9677 0x2cfe46583871059 0x2cfc1bf83811085))) (q (q (w 0x2d0629287e6967f 0x6bc5a1c0550425 0x2d1e3208660968b 0xcce19982250e8d) (w 0x1bb25a4c3871265 0x133c59d4005800a 0x1fbc0c3880e8ddb 0x2d2e0e9857a9677)) (q (w 0x2d361b985090ce1 0x2d3e06d80e30769 0x11f25a8c3cf07d1 0x2d562798b5381c2) (w 0x25725abc4150cc1 0x13bc23d4b598796 0x14b429387e696b7 0x2d7e06586c496bb)))) (q (q (q (w 0x2c00780130ecd 0x2d8e073849696c3 0x24ec005800f0ed9 0x1dc03580ae96cb) (w 0x2da6347893296cf 0x15da588c0651621 0x11440574b6b8b86 0x2db603b806b0016)) (q (w 0x25e21b7c36f0cdd 0x324526497981ea 0xb642508b62949b 0x1f8a5b1c46d034a) (w 0xb5a5b7c1930312 0x4244e84b7181e2 0x2dce100812093a3 0x19ba5bac70702e9))) (q (q (w 0x32423e4b7792fe 0x17ee2fd854896f3 0x23ea5bdc1091401 0x19c25becb671622) (w 0x48a5bfc25b04ba 0xabc1814b818192 0x1ba43b94b83859e 0x24b447a8b858896)) (q (w 0x2e261e88494970f 0x2e2e23684a1092d 0x29225c6c3931265 0x2e3e0d4859d04e6) (w 0x15ea002c00501a9 0x10a42bb4b91807a 0xec5c84425884a 0x2e4e37c87c49723))))) (q (q (q (q (w 0x14bc4204b958242 0x1a8c4624b97928e 0x135a5ccc8c9116a 0x1c9435f87810196) (w 0x1a8c4664b9b8ed6 0x19aa5cec8fd11ea 0xd7c3374b9f8b32 0x235c4d489389743)) (q (w 0x1a3c46d4ba3926a 0x1a8c4a04ba58d16 0x251a5d2cba511c2 0x2e9449f88df0d2e) (w 0x2e4e5c98636974b 0x17545d3c3d10b09 0x2eae1c988409753 0x19aa5d6c46d0901))) (q (q (w 0x2ebe28385470846 0xe825d8c35f0741 0x2a825d9c31f06ba 0x175435b4aa180b2) (w 0x1a1a5dac6830d0e 0x12844e44bb78baa 0x38c3b44bb988da 0x48c54d82129777)) (q (w 0x11b40708480977b 0xe945058636977f 0x39c27c849a9417 0x236646c8b609783) (w 0xb625b0c5070cdd 0x16d44e74bc381e2 0x1a2c4d3434f869e 0x2f1e0e582e6978b)))) (q (q (q (w 0x4825e4c0130775 0xc7c5d84bcb92a2 0x9fc143872a9763 0x3841a88b82979b) (w 0x17640f78586979f 0xd3e345834e97a3 0x4c005800f0ee1 0x61c5be490b9216)) (q (w 0x1d2e3a5837496fb 0x11fa5e9c6210d0d 0x43424c4bd581b6 0x1d6c1d04bd787a6) (w 0x2f6e5d089e697b3 0x2f7637987550741 0x19c2554caa90245 0xe441d14bdf92fe))) (q (q (w 0x2f864b082d68723 0x2f8e34b89551645 0xeca5f2c3870d09 0x11b45c44be7831a) (w 0xf0c24d4b898942 0xf441f74be981ce 0x113c22d87e697d7 0x254e39f895297db)) (q (w 0x19ba5f7c6410cbd 0x2aa41d14b37966e 0x29242da865e9553 0x18842c34bf18462) (w 0x2fce34885d50cfe 0x8b433f86210b09 0x2fce3488bf30baa 0x13f628384fd0ed5)))))) (q (q (q (q (q (w 0x24ee49d801316c9 0x11f25b2cbdf0f0d 0x19c25efc46d0946 0x27142a14bf58fbe) (w 0x2404297883097ef 0x1d0c37b811a97f3 0x2fee34489ce8237 0x84454dca9b0241)) (q (w 0x2ffe222854897fb 0x8c2600c4d50a85 0x151a153c2a7053e 0x30160918c0392a2) (w 0x301e07080e30029 0x2f261e583d31791 0x24bc009800f0edd 0x302e5f087509813))) (q (q (w 0x262a606c0db0775 0x11741f84c0f88da 0xf2c29684949823 0x30563c985489827) (w 0x100a603c0db180d 0xefc1dd81ab14ba 0x29761b28be08357 0x16242c2827303e9)) (q (w 0x2a363798a8c982f 0xfba608c06b1821 0x1d441d14c1988ce 0x17aa60dc36514ba) (w 0x2d5c5fd4c1d84ee 0x308602183e8983f 0x308e035845d07d1 0xaea612ca190745)))) (q (q (q (w 0x43424d42bb897a 0x11d41de4c2787a6 0x26b64d6866a9853 0x30b62e18c2b8a86) (w 0x30be2d984ef12f9 0x30c62ee83950d01 0x30ce284836b0721 0x20d261ac6910c75)) (q (w 0x16041074c3781e2 0x30ee21785ec9873 0xb5a61ec32b0749 0x151a61fc0f106c6) (w 0xd8c0bb4425884a 0x76416a417781e2 0x76c16c4c4186c2 0x1c9c36289791887))) (q (q (w 0x107c2bb4c458e56 0x10962128c478846 0x312605680250155 0x1252145c28b0749) (w 0x3c45574c4b8a4a 0x31364e187c2955f 0x2ac05680250105 0x1484226855a804b)) (q (w 0x5f413a8096989f 0x170c1a0409782fe 0x314621983de8683 0x314e2d686a10cb9) (w 0x2022582c0451609 0x28742a14c5589e6 0x9cc2c181f6943b 0x1a3c559458380a2))))) (q (q (q (q (w 0x3166023876298af 0x2a0262dc4470c0d 0x19c262ec295088e 0xdac2848c5f8b86) (w 0x318e2658a1c98c3 0x1202632c43f07d5 0x18c443f4c6788de 0x31ae27c868298d3)) (q (w 0x31b62d881c30ac9 0x8b62c2822d0b0d 0x158a637c5050a8d 0x11b424c4c718abe) (w 0x31d6257848298e7 0x31de07180db0ec5 0x20a263ccae70af1 0x13cc4cd4c7b8a5e))) (q (q (w 0x157c1164c7d8696 0x123c4dc857698ff 0x3206385876a9373 0x11ea641c46d08f5) (w 0x12ac2414c858956 0x32264af848c990f 0x1992645c26903ed 0x2b9c3364c8d89ca)) (q (w 0x324627c848a991f 0x324e26684fb1439 0x3c2268c210bdd 0x30861e984d909c6) (w 0x123264ac1a505a9 0x1bec0964c9781f2 0x25843dc412d8e56 0x326e2af862c9933)))) (q (q (q (w 0x125a64ec3651201 0xbe44424c9f8952 0x328e068811c9943 0x11ea652cc9d1199) (w 0x12fc2628ca7895e 0x140c1b286cc9953 0x1a2446689011957 0x32b61dc8c970d3e)) (q (w 0x31fa657c633113d 0xee464b4cb18b82 0x204e409877e9967 0x23f265ac5dd0d09) (w 0x325c4714cb78c5e 0x32ee318889e9973 0x257c65ec4a11971 0x32ea65fc3b90f72))) (q (q (w 0x12fc2628481169e 0x1a2c64e83a09983 0x3276331865d0632 0x2bda65ec3b91979) (w 0x26cc52488eb0bb2 0x18c416a889f0396 0x25844bf87bd06ca 0x1a2c3a887551202)) (q (w 0x2164331865d193a 0x131464249b391e2 0x330447c4c9d897e 0xee44c14ca99952) (w 0x227c0e382ce9307 0x32d45f84cc18c62 0x18f447888590d16 0x33161e685849987))))))) (q (q (q (q (q (q (w 0x33262af8cc78bc2 0x31400984ef0901 0x24c0c14ccb91e2 0x333e2ea867e999b) (w 0x164c47a88eb0d16 0x50a668c63d0b2a 0x19ba669c30f06a2 0x140c3664cd58fba)) (q (w 0x33661dc8cd794a6 0x141407e8b750efd 0x147c34249839306 0x4c00583b496eb) (w 0x18bc27288fc99b7 0xf442af8c1699bb 0x337e442859311d6 0x2d2a670c24f0391))) (q (q (w 0xd2c3304b4b8772 0x18da672c68f19c7 0xb640908ce7840a 0x3e439086f90f72) (w 0x32f4471877f12be 0x273a674c47f0942 0x3146744ceb8b5a 0xbd444281c7076a)) (q (w 0x13cc2404ce9969e 0xac4159814319db 0x2d3c67482cf0c56 0x33a631788fd068a) (w 0x33a2666c5211999 0xfb2674c8b71952 0x14c43424cef87a2 0x13cc3314cf18bb6)))) (q (q (q (w 0x1ee44af8c9699e7 0x18f41a4865e99eb 0x13bc3304cf78b72 0x1c2c0da4cf9861e) (w 0x2e406f83b499f7 0x33a66748cba99fb 0x33fe16781bf0605 0x30c05c863506a2)) (q (w 0x340e66e8c849a03 0x323e2e18c8f0aed 0x18d40a0830f19fd 0x33fa682c0c30172) (w 0x233431a83a10632 0x257c24b8cb899ff 0x341e1dc87b9197e 0x6fc684c55f0acd))) (q (q (w 0x163c44288eb1a17 0x23d4683863719a2 0x240466585311986 0x31405c835906ca) (w 0x15aa661c139017e 0xb3c2408ccb8cb6 0x18dc4718cdf037e 0x1d544af87bd192e)) (q (w 0x34146618cff0ea2 0x22dc65483b91a02 0x2e465b8ce9119a 0x30e65d80c3018a) (w 0x18c46608cd3113d 0xb3c0de83029983 0xc4c1878cbb169e 0x18d465481470286))))) (q (q (q (q (w 0xc4e67480c3076a 0x13cc240862b1981 0xed4189881119fa 0x30e6548cb70186) (w 0x23ac2a385fd0aed 0x178c27c83a50627 0x1e643c388f50b82 0x30c455986830eb6)) (q (w 0xe543bf877b12be 0xc3c19f8c97028a 0x2f7c33088e30632 0x21641dc8cfd09e6) (w 0x330631e868911e2 0x2cac60f85310015 0x4fc114822b061e 0x1a2447888590286))) (q (q (w 0x33044734cc38c7a 0xcfc0a28395068e 0x330c2798661061e 0x23c442c86890c7a) (w 0x3244b34cc1876a 0x14b424b80e708fe 0x13cc277813f0016 0x238c251846d08f6)) (q (w 0xd941da88f119b2 0x1f1a660ccc11202 0x1984187814319fa 0x12b4272847b0c46) (w 0x33044734cc38d3a 0x16dc3314cc19986 0x334e3ad83a49987 0x32ca674c63d1861)))) (q (q (q (w 0x22da409c0f91026 0x30c47c8ca91982 0x33f42404cc1919a 0xd2c34f86610c46) (w 0x30c47c8cc109e6 0x340634f863a99ff 0x238a4bac9750239 0x34042518d05953e)) (q (w 0xbdc44f83b901a2 0x22dc6608cff1022 0x1262660c0c311f2 0x123267fc4970866) (w 0x3441dc8d0792ea 0x13cc4084d0d81f2 0x128c67f4d0f9a1a 0xbdc44f8d0f11c6))) (q (q (w 0x198432f84150026 0x2fc06288f10d3e 0x24041b18b369a1f 0x14b429588e71062) (w 0x344664f84f90a32 0x233468884cb17bd 0x4c05f80c50172 0x13bc6614d1191e2)) (q (w 0x2ac44804d119a22 0x13a420a88e717f6 0x2fee66183b90996 0x20c434485310d05) (w 0xd641b283631202 0x23c45fd80131026 0x343c4668d1111c6 0x1e5e256879697f7)))))) (q (q (q (q (q (w 0x5d2661c0b9018a 0x19bc3ef870701e2 0x239c48088310a12 0x1a6c230861e9a1f) (w 0xa443f888f50b6e 0x227c17c8885051e 0xe841d1832504fa 0x19bc00987df0eb6)) (q (w 0x238c47884f90a5a 0x335c1b288e3193e 0x239c68781311022 0x4941dc83651986) (w 0x118648080bf018a 0x344661c9750921 0xee417b889f01f2 0x1e5c4734cd78a06))) (q (q (w 0x335e31e890119ae 0x2f7a4e5c4a71395 0x14b4687c01309de 0x128c47884971a23) (w 0x20440a08cd711c6 0x118446680bf018a 0x118605c86410c7a 0x25ea66bc4f317bd)) (q (w 0x143c248877f0e42 0xdcc66b88e301fa 0x240423081311062 0x2e41dc8bfb0c7a) (w 0x25ee344893288c3 0x125c24c84331a1d 0x2fc06280b911e2 0x178c1894bfb8946)))) (q (q (q (w 0x2acc47a84f90b82 0xd944808ce912f6 0x32b41d083a506b2 0x1e1c3bd87990772) (w 0x292444f431392be 0x1be408e80d10626 0xc6447888590eb6 0x1dfc1dc8c9701f2)) (q (w 0x5043cb88e7192e 0xc4e18783b91022 0xd8c256898311cd 0x4c40af883108fa) (w 0x4945fd88e30626 0x2a72189c0c50172 0x327a3bdc0f90772 0x227c68688e31a22))) (q (q (w 0xd2c1a288110282 0x11841878313119a 0x330405c80c5017e 0x23e465488b711e2) (w 0x128c23f41418186 0xba230c46d0627 0x11fc06283bd038e 0x48402a8859095e)) (q (w 0x55403980f90df2 0xee464b877f0e06 0x227c5a7846111c6 0x23f426a81250c66) (w 0x2332039c81111ce 0x227c039832d05ee 0x1ce40888fd0c66 0x5040398cfd08fd))))) (q (q (q (q (w 0x31645b80c311f2 0x1e5e0d7827d0441 0x120c2658ad70a91 0x1be43c3812100aa) (w 0x3e464b877f12be 0xee4062846d11c6 0x23e40a0807319fa 0x1ce47388b70186)) (q (w 0x2334062c2f7195d 0x23e425780729307 0x302c1d040738186 0xe8a56bc327153b) (w 0xc443414bfb851e 0x1a4c31d4315862a 0x2b9e57385769817 0x2b8a647c3b9191d))) (q (q (w 0x2b9e1dc85c315ce 0x2214654c2f9195d 0x330635389f8995b 0x23f266bc6a70c75) (w 0xd945924ce9818a 0x3e41e888e2964b 0xe8c3a8896105b6 0x19b42e085870396)) (q (w 0x157c60b8b250fbe 0x23ac17c88850522 0xd943198c8f113e 0x330447a8ce9119a) (w 0x23e40a088fd00e6 0x1242674c8b70186 0x129c65c449181f2 0x33f665988e29973)))) (q (q (q (w 0x27e2592c2911649 0xee465c4d0d8d56 0x343e1dc84909973 0x23d25b8c37316e1) (w 0x335c4668885164a 0x227c25682f705f2 0x120a592c77f0c66 0xf4467e4d1189c6)) (q (w 0x1644475855f182e 0xbe466b888511ea 0x23f46748b251972 0x23e445b80730282) (w 0x50447e8caf0186 0x2c9631988fc8283 0x240465cc69313f1 0x30c47c80730282))) (q (q (w 0x1254027849680e7 0x4241ec849a8187 0x13b4274813f001e 0x128c0614141801a) (w 0x16446474ce988da 0x33f63828742991f 0x2abc689c36302ea 0x2dec4184d1581e2)) (q (w 0x74c23684a31a2a 0x344c61f4d1589f2 0x34546564d1381e2 0x2b9a656cce9024a) (w 0x1a5447a89010b22 0xbec442863b0d52 0x13e465688cd0946 0x19cc2bb4ae799d2))))))))) (q (q (q (q (q (q (q (q (w 0x233448085c306ca 0x1a6c34f868911ea 0xf4c03383ec8ce7 0x18ec34f82fd195b) (w 0x16444424d158946 0x18ec34d82f911ea 0xee43394d178952 0x345468b8a650ce7)) (q (w 0x2b9c47e84f9116e 0x2b9e03988b719d2 0x345602284a907d9 0x159266bc4a719ad) (w 0x34542c44d178b5a 0x2b9c47583dd0abe 0xf541f64ae780e6 0x346e2af8d19960a))) (q (q (w 0x17042c54d1d80e6 0x34762578d1c9a3f 0x2a8a690c4b111cd 0x74c5a5879b0e42) (w 0x19fc60e86829697 0x323e6478ca0983b 0x23343198365113e 0x1aac48088fd11ea)) (q (w 0x18ec349869d0d4e 0x23ac45b88e71a42 0xd944c14ca19a3a 0xd9466c498399b2) (w 0x348e07c81209a43 0x274a692cca911f9 0x24044668d278a06 0x294c4fd86910d52)))) (q (q (q (w 0x34a61dc86911202 0x3492695c50315c5 0x27ec6954d258d12 0x23d4692890114a6) (w 0x2d2a4fdc3b91a52 0x34a447a8b4b8b22 0x328453389fb110a 0x2b9c4718d1d11d6)) (q (w 0x1f0c31b49fb916e 0x328617a888495cf 0x18c45ce889f0b2a 0x257c3dc86370c5e) (w 0x347646683b914a6 0x3496480868f196d 0x221268ec8cd1a3a 0x2b2c08e4d29837e))) (q (q (w 0x15ac37c86270caa 0x325c0df877f0ace 0x22dc1dc830301f2 0x227c31788fd0736) (w 0x23e468e88f90c62 0x11b447f4acb93f6 0x347608e80c911ff 0x34b616b87430dee)) (q (w 0x2fe4697c1091715 0x34b41b183651062 0x22dc56588e300e6 0x34c6296800e97f3) (w 0x11ec24d8b5b097e 0x20c408483d30942 0x1a3c236890106e6 0x2334478862f11fa))))) (q (q (q (q (w 0x11b42508b5a9a67 0x34de69988f89a6b 0x14240ba870519a9 0x19bc27c8d2e8e0b) (w 0x1c14418885719ab 0x18bc47e868f1202 0x4945fc88cd1a6e 0x22dc56588e300e6)) (q (w 0x23aa382c9fb11f2 0x163c23684a11392 0x2fe631b862f173a 0x8c266acd3319a9) (w 0x23c442c8383160e 0x3c466a8830960f 0x39c5fc87b912fe 0x50a5fcc8cd1a4a))) (q (q (w 0x2e2a66ac641098e 0x238c3828d2581ce 0x2efc44f4d2f9596 0x13bc4d98cd50c62) (w 0x1ac435a85b3001a 0x130c296852f001e 0x20c45fc839b1a5e 0x1cc478870501e2)) (q (w 0x14f445b89fb11f2 0x4fa382cacb11c6 0x34d424d84c31a62 0xfc24d9c00d07a6) (w 0x188c3304acb889e 0x2fe667c800e977f 0x3426185310286 0x1ee431b4cf98c7a)))) (q (q (q (w 0x238c1e983ec9a5f 0x1e1c4af8cb3197a 0x1ee46738a969a63 0x3e4659895712be) (w 0x128423d49578772 0x34ce4718ce788da 0x34de2a184cb12ae 0x1be402a8b8108fd)) (q (w 0x1e4c698846d0942 0x22144ab8d3711c6 0x14b44e8495785ea 0x255e4ab8cba9a73) (w 0x24cc18a83870279 0x128424d431598fa 0x13bc0078d3b87b2 0x23c466a89f1097e))) (q (q (w 0x2c1a69ec109001a 0x62409986650b72 0x20c40848d3d09e6 0xd1418a89010a12) (w 0x227c65b84f9001a 0x334465043158c62 0x1ee447e889f0c6e 0x257c31786311202)) (q (w 0xc544718cb30a06 0x23e218ac95709f2 0x12724abc9fb196e 0x514084862307a6) (w 0x2c1e263800d0c82 0xc642fe89ff11e9 0xe841d186370a8e 0x1f743ad87bd1386)))))) (q (q (q (q (q (w 0x274c00787df0fb2 0xd9458384f90a5a 0x131c66a81451202 0x3447886410c7a) (w 0x51647c8315119a 0x13cc330815b1759 0x50c2968bf882b7 0x23c4261815b027e)) (q (w 0x42469d44c7801a 0x12fc20a813f001e 0x3447886610cbe 0x42425089b293ff) (w 0x23c44ff830f027a 0x255c0a284c7001a 0x1cc4fd88b70e0a 0x1c14039814502b6))) (q (q (w 0x4f64ab88b713f6 0x20c41ac8cf91265 0x227c3f982d713e6 0x1dfc31889010e42) (w 0x238c07c8cb31a42 0xc544668957027a 0x23e403988f10e0a 0x50a09ec8b713f6)) (q (w 0x3354330830f193a 0xd94409414589ca 0x340a2868d1202 0x4f447388b700e6) (w 0x1a944f88cba828b 0x23e42728145119a 0x335409e88e713f6 0x204a0a2c073001a)))) (q (q (q (w 0x56e352868d194a 0xd9444f89f31201 0xc560ad88130c62 0x23341a58bbf1a05) (w 0x514276815b062a 0x239c45b89fb11f2 0x147409f4145827a 0x2440c1415b8986)) (q (w 0x50c00781090622 0x5042a784e9027e 0x506006815b097e 0x198c1ec85b7001d) (w 0x424187849f0936 0x56c66a813f0286 0x4fe4788141001a 0x340ad849f0185))) (q (q (w 0x238a09fc13f098a 0x4f44738145093e 0x11b45aa8cba8283 0x238c09f814111c6) (w 0x23e409e88e7028a 0x321a039c07313f6 0x1cc65b413d89ce 0x155a039c9fb11f2)) (q (w 0xaa430f413f88b2 0x516238847c8283 0x2fba0adc00f19b5 0x23c40ad43118b5a) (w 0xc5612a859a82b7 0x11ea261c47108fd 0x2d3c682846d1842 0x131647883b90192))))) (q (q (q (q (w 0x22dc2628cdd0905 0x14842ab44c58956 0x13b635289f0898f 0x153e289851902b5) (w 0x1c16216842f0d09 0xf9a262c4c51975 0x28e44434813879a 0x188c32e488781fa)) (q (w 0x26ce209847b12af 0x26cc0ad846f1421 0x27ce34e8b249367 0xcb419582610259) (w 0x2ecc557817702ea 0x147441880f11292 0x1c1c3bc8d0f11c6 0x1f7c3ec875b0e42))) (q (q (w 0x23f4466836513a6 0x1a4c34e86ab1202 0x23bc42a84f90c76 0x5b2001c3f50006) (w 0x1fc4275819500f6 0xc6419682951022 0x23f403989490746 0xd9435388f50d3a)) (q (w 0x233445b86931202 0x4b626288f90d56 0x1d440b6c961187d 0x23e435588cd025a) (w 0x155a096c8b7098a 0x28da130c4eb0316 0x17042af85870396 0x25fc4b7866d11d6)))) (q (q (q (w 0x204419683a10ea2 0xd94096883104c2 0x240447e88f5119a 0x1a4c34e86a70d56) (w 0x22dc26288f90006 0x4b42718554825b 0x131447c88b70006 0x4b61b282d68007)) (q (w 0x18ec47c43f581f2 0x221c4184855898a 0x221e28a85171202 0x23d2477c2530b35) (w 0x157c52349fb991e 0xd944fd88eb11e2 0x1aac46689f3113e 0xc35386931202))) (q (q (w 0x23e442a869d116e 0x118c5234003898a 0x1aae325800311e2 0x18ea42ac44d02b5) (w 0x188431384c90aa2 0xc42a80730d56 0x2152355c4c511f2 0xffc4d949f389b6)) (q (w 0xc03989f310aa 0x23e435588fd0d3a 0x221c0ad46ab898a 0x13e42a7842d11c6) (w 0xc45b83b90d56 0x23e4258800308b2 0xa443024003898a 0x19ac65888ea898b))))))) (q (q (q (q (q (q (w 0x122452d87dd1a56 0xc47385030772 0x2f458283b48a9f 0x31d423d83f1005a) (w 0x31c452384150826 0x157c2f888f10ace 0x299c2a789010d12 0x215620a84828d57)) (q (w 0x22dc6548b4b1109 0x2404533868911fa 0x1aac475454f8a9e 0x153e53386390a9e) (w 0x30c20a852502b5 0x11ec1658b4f0ad6 0x12a42368b5908fe 0x238c06286b3195e))) (q (q (w 0x17c4001864b0a9e 0x1bc1f840c594ce 0x2ba468a8c168d57 0xf4417c855f110f) (w 0x1c845fa49b391c6 0x306c16b85470bf2 0x272427c80e714ae 0xc473846d1712)) (q (w 0x2334344890106ca 0x12a445b8a670d3e 0x31447e854f11c6 0x221e1e8888693e7) (w 0x17f42a349fb8abe 0x13e41c8867314ae 0x239c2e18365092a 0x23ac254846d0006)))) (q (q (q (w 0x240434f88cd13e6 0x31447e8a670d12 0x19ce2a788e3116e 0x56c4f9c4dd08f5) (w 0x34d423686730796 0x23f42a788e30952 0xd9433640c5818a 0x19ce4d786708a9f)) (q (w 0x11b423f8b7b169d 0x23ac0e98a5f1062 0xbe44d98901110a 0xc47388b7186a) (w 0x12a424280c511ea 0x299434d8b24935f 0x31447a89af113e 0x26ce34d863a935f))) (q (q (w 0x23f425780c511ea 0x28462578c3493ff 0x22da062c0c511ea 0x238c00188e71306) (w 0x27fc0628901135e 0x260e227861c818b 0x56c30f842f0c2d 0xc4431f84ef054e)) (q (w 0x21642d68b0313c6 0xd1465d49af91e2 0x23e447e8b9d135e 0x26be46685f1018a) (w 0x27fe45b8cbd181d 0x31447c862f135d 0x31431788f8935f 0x27fe4af89fe9473))))) (q (q (q (q (w 0x6f452bc5ad0ad5 0x18dc3178cdf11fa 0x31447c89ff0f72 0xc644b88cde837b) (w 0x1d443dc89490c6e 0x5b406288f9116e 0xed415980c71062 0x22dc0398b4f037a)) (q (w 0x2722039c46d135e 0x32b2063c8eb197a 0x23aa0b6c8b7197a 0x13e469b41bd8af6) (w 0x23e445b8cbd13a2 0x25c600188e7018a 0x20c44b8816d1109 0x22dc3e189c3187e))) (q (q (w 0x257c4b08073135e 0x22142c980c682db 0x20c42d68109132e 0x18dc3178c3f11fa) (w 0x22dc4b0895f02da 0x11b406288f9135e 0x31c4475407380e6 0x16b44cb88850b26)) (q (w 0x1ee431b862f11fa 0x1ce06288f900e6 0x2924442829b13bd 0x18dc5818055040a) (w 0x1a2c31e81cb0242 0x2a5c47e86f90f72 0x18bc3bf895f1202 0x238c65980f91956)))) (q (q (q (w 0x23c442c83b900e6 0x26bc06288f9116e 0x23e465d800311ce 0x29d41f44073818a) (w 0xf3c23c84cb1a62 0x56c318889f169e 0x28e447e84ef09ba 0x23e400188e7116e)) (q (w 0x165457340c7818a 0x19c09188850dee 0x3245a780c700aa 0x18c444f807311ea) (w 0x23aa063c0c511f2 0x10fc2c783eb079a 0x4842a4863700aa 0x257c37c87870f72))) (q (q (w 0x238c65980f90efe 0x13bc0ad80c711fe 0x28e447e84cb09ba 0x239c45b807311ea) (w 0xe06288f90006 0x18dc2ca8d290acd 0x12042418627197e 0x1cc47a8631113e)) (q (w 0xc06288f9116e 0x3243bd8d3280e7 0xe45b800300e6 0x1ce1e5844f07cd) (w 0x282a062c5df0c2d 0x10d433f40c7864a 0x10b41f4415b8866 0x1dee282854282db)))))) (q (q (q (q (q (w 0xb9a45bc7050c35 0x11cc24b497186b2 0x27263138562935f 0x189c2b38ce10ac5) (w 0x27fe19283a093bf 0x197251cc29119a5 0x2abe31e85ad0d16 0x25f2573c4e508f5)) (q (w 0x256a583c4e50d1a 0xee45b54b258772 0x2d3e2d689969697 0x163c2c988f5110a) (w 0x2dae1c982e696ab 0x23d423186a1141d 0x24042818b4b11ce 0x17040e5883116d6))) (q (q (w 0x15dc2bd80e701e6 0x257c506848d0912 0x23f45aa86370f72 0xabc47183b90c5e) (w 0x283e0018631113e 0xd6466c84ab11cd 0x227c15788e305ce 0x2d5607380030c62)) (q (w 0x23f45c4c55f1375 0x18dc2ca862f11ea 0x239c529895f0f72 0x2d540f488850956) (w 0x23ac47180030772 0x4e418b4b55941e 0xb1c11889cd076a 0x157c2b381c3038e)))) (q (q (q (w 0xe4c15788f110b2 0x2dac0f781f30006 0xabc0738b551202 0x23ac0018631113e) (w 0x26ec47a43b5941e 0xbac44248f18b2a 0x18bc47e855f11e2 0x12344af87b90c6e)) (q (w 0x238c1dc83b511e3 0x283c4758631113e 0x3cc47843b58006 0x283c47583b51062) (w 0xee44718631113e 0xfa21dac4a10006 0xe3459648f180d6 0x125c1ee8c28941f))) (q (q (w 0xa6c30b4b2d8936 0x2d56332833f0bb2 0xfc421a804707bd 0x12d41fb4bad87ce) (w 0x18842b144b5881a 0x16b45dfc65d1767 0x203a5fac69b17df 0x98c0ee4bf986a2)) (q (w 0x26fa610c5770af6 0x114458d4c298abe 0x11c406d86c89637 0x1cee05b873a991f) (w 0xd1e311868d068d 0x32762268459001d 0x2bee313862315f5 0xb5a650c38b1565))))) (q (q (q (q (w 0x32a64b08ca581f2 0x1974129830d0461 0x2c6044cad8cc2 0x11cc625492f925e) (w 0x6e4150822088e7 0x138c23d406980d2 0x9e421d85ea8373 0x302620f83c08543)) (q (w 0x2122625c5030915 0x18cc43b4caf8c66 0x1d444bf8ade9967 0x2f765ee811c996f) (w 0x2aa2170c2e10af1 0x19ba554c05f051e 0x170c2bc4cbb8a12 0x21ca65fc865197b))) (q (q (w 0x12846074cd18c5e 0x334e3178876981f 0x2bda57fc0f315fd 0x2e4c08e4af783de) (w 0x336606d81a099ab 0x334a66dc75d0f49 0x119c30c8cdd8b5a 0xa3c2e0886f0fca)) (q (w 0x2ccc2bc827d0522 0x1f143dc871b141a 0x21da66fc873034a 0x21942af862f1376) (w 0x16544378ce18b26 0xbb443982eb108a 0x334e3508cd299f3 0x25fc43085030cd5)))) (q (q (q (w 0x175443d85c10f72 0x17c3f284670c32 0x9f40d181a5041e 0x1c6c599829110de) (w 0x214466f88650f8a 0x21144398cf90c6e 0x187c66982ed05d6 0x2144148886f08ce)) (q (w 0x17c3f28b3304fa 0x18dc3e2871b041e 0x211467c81a3034a 0xba4176887305d6) (w 0xa4466e886e99a7 0x334c66fc2e910a2 0x18dc3e2871b1666 0x211467c82ed10e6))) (q (q (w 0x337c5994cd385d6 0x21cc31b87c50e36 0xbac4228cf905da 0x12944dd86b099bf) (w 0x2ea62af8beb1752 0x17045d4857910c9 0x21bc233861f0c32 0x9f40d288510522)) (q (w 0xbac42282ed05d2 0x334c42e8cdf19f2 0x83c02a805f0fca 0x1ee438d8a0d1666) (w 0x68c0d286370f8a 0xbac42282ed10e6 0x17c0914ba999f2 0x16062c08a3497d7)))))))) (q (q (q (q (q (q (q (w 0x1654669c2911665 0xd6428d893299bf 0x69451a8c9510f6 0x1d043cc857899f3) (w 0x21ec2c08cde9a07 0x694350868d10de 0x3c00981a08b03 0x25846974cdf8016)) (q (w 0x694687ca351a0b 0x348668588649a2b 0x16044228d150b1e 0x21cc437885110f6) (w 0x1a7435086a50d1a 0x21722c0cba9109a 0x69467c82d901f2 0x12ac2728c8299f3))) (q (q (w 0x139464885549a2b 0x163c69088449a53 0x118c4378d218b2a 0x345442e80f91a52) (w 0x33e43a18a5b0956 0x18dc5d4884d0b02 0x160467c89610f72 0x321267ccba9109a)) (q (w 0x13944f88d158c46 0x27c667c88510b02 0x33e62ca82f51089 0x27e2694c5ad10de) (w 0x16064f888730b02 0x2172368c6d10915 0x70c54849f194ca 0x341668282d89a63)))) (q (q (q (w 0x17c13e8be70fc9 0x1f1438d820f1666 0x2f9e0d181a50c6e 0x164c6948c7110c9) (w 0xd1417a884517ce 0x21341ac836510a2 0x2f9e53388731752 0x303c23f89d119b1)) (q (w 0x19bc27c846d0942 0x2f9c64a87210fbe 0x2f9e42e8ba9109a 0x6945f38a5f1049) (w 0x16044308ba9109a 0x2d6400783be97cf 0x34d460784dd01b6 0x159c330846d0942))) (q (q (w 0x18f447f82cb0592 0x21a442e8be710f6 0x3366313856697cf 0x132c3308481058e) (w 0x1541f5843f0a92 0xf0c08e81210192 0x1bdc2c08861192e 0xb643a189c314b6)) (q (w 0x2ea44268be701f2 0x21ea694c63d034a 0x1d0c52d8d291896 0x6945f380f905b2) (w 0x2ea4426858110c2 0x3386670863697cf 0x18dc670859510dd 0x34a62ea8ab299c3))))) (q (q (q (q (w 0x338466e89971089 0x168c18c8662932f 0x15243038a0b0996 0x211266ec295088e) (w 0xbe4428886f19a6 0x18dc439869f0d36 0x1d044b0871d0f72 0x157c5d34ce197ce)) (q (w 0x25bc2e18c78974f 0x325269bc1a51a67 0x32fa69dc3a313b2 0x21743dc8a0d1772) (w 0xbdc43980f90c6e 0x21340d2836510a2 0x2d8a65fc0e71752 0x209407c885d0a5e))) (q (q (w 0x21ec347885106c6 0x338464a82d9197e 0x2f9c5d4884d034a 0x2144687887a96c7) (w 0x1a6c351868b10e6 0x21340d28b6310de 0x1ad25b1cbe71752 0x2f9c2c08873132e)) (q (w 0x21141488d3a8b03 0x160434d886f05f2 0x69451a89610f72 0x21341b2839b17ce) (w 0x21ca2c0c87b1752 0x1a8c34f886f19f2 0x3484439499797ce 0x1604345868910de)))) (q (q (q (w 0x2f9c5b1899710a2 0xbe45d489fa8b03 0xd942c88d36932f 0x1a4c353887b10de) (w 0xbe44228ba9109a 0x219431d82f710a2 0x2fa24cbc4a7132e 0x209416c857b0a5e)) (q (w 0x1c5c1b18961141a 0xa443598b331a76 0x2ea442681a50be2 0x30625b1c58110a2) (w 0x83c2bd80550786 0xa3c38e87990fca 0x21ec51a89db0e82 0x18ec5b1886f0d22))) (q (q (w 0x21444cb81a3034a 0x213417c884505ee 0x13e434241a39752 0x12a40d14b638b82) (w 0x35c5b381a08347 0x20144e8818708ce 0xa3c19684f90fca 0x28dc4128a4304fa)) (q (w 0x21ec52f836513b6 0x164443784a9186a 0x2ea442681a50346 0x160443b82f9108a) (w 0xbdc428899710c2 0x6844fd88648343 0x337a0d0cba905f2 0x68e43485270a5a)))))) (q (q (q (q (q (w 0x21ba3f2c4f915c5 0x1a4c353887b145e 0xbdc42882f9108a 0x27e40d28ba9109a) (w 0x28be0d28aa2932f 0x19ac5718cb110c9 0x1c5c4b08a2e94bf 0x213417b885119a6)) (q (w 0x217417c88451752 0xb2c42a4aa38342 0x31c42af8567148e 0xbe4422859110ca) (w 0x17c42c08869095e 0x284443d48559546 0x28bc3a18a5b1896 0x21745d4884d01f2))) (q (q (w 0x21bc4cb88610342 0x160443b8cd110aa 0x16062388bd48343 0x260a42ac1a1195d) (w 0xf542c448698bb6 0x12bc34a863a9307 0x284620983f0932f 0x28be03086df13e9)) (q (w 0x21dc551c69d13f1 0x1a7c5334ba990aa 0x2f9e42a887717ab 0x21ba5f4c6230901) (w 0x21ec281869b14be 0x215443b8a670d12 0x1e1c4bf8ba910c2 0x297e4bf8a5e9833)))) (q (q (q (w 0xfc4179802713bd 0x276c426848308f6 0x150c21f85fd0996 0x6840d28c190a8e) (w 0x21ec281869b10de 0x215443b8a670d12 0x2ea44308be710a2 0x32ac62549db895e)) (q (w 0x1c5a64ac0f91833 0x21141488b3314be 0x276c64a884d05e6 0x1a6c4378be710a2) (w 0x299c344887b0a06 0x2ea4430885510ee 0x276e2ee8b1c90c3 0xe8252fc29915c1))) (q (q (w 0x101c26b4ae186d6 0x32be28185429753 0x151a65fc2b515f9 0x334e27c8cd1887e) (w 0x2184439c63110e5 0x32ca430c1a11092 0x29940d088490d36 0x21da659c86110ba)) (q (w 0x32423f4cdf90aa 0x27c643089f099c3 0x209408581a31715 0x21ec69a83a306d6) (w 0x1c743ab89f10d12 0xbf4430885d1666 0x21bc14881fd0342 0x214442a88771966))))) (q (q (q (q (w 0x195463841a397ce 0x164453288651906 0x21bc42a88770346 0x218442e84a31966) (w 0x2014279847a8347 0x215443b8a37064a 0x11b40d08849034a 0x214425182f3109a)) (q (w 0x2114430885d05f6 0x1a2466f41a38346 0x217453281a310f6 0x10bc2d041a390c2) (w 0x185a0d2c6170c3e 0x20161d285c104fa 0x68442481a310e5 0x68e20c83148343))) (q (q (w 0x33da18ac46d193d 0x1a2c69448258d1e 0x1f3e25587ce908b 0x12d2039c4a100e5) (w 0x12ac3e344b58b2e 0x213631e8c1e9093 0x1e7a428c69d0c75 0xffc29d479f8b2e)) (q (w 0x1a2442645378a6e 0x225403787fc8a77 0x225403388fa909b 0x217605b8aee90ab) (w 0x21860d080cf16bd 0x13cc432cbe90cc1 0x21ce070835110df 0x7560ea8059041d)))) (q (q (q (w 0xb6243bc68d1481 0x25d4245487b83a6 0x16b45938b0292eb 0x1576232855c93e3) (w 0xb5251bc0ed0919 0x18f43164aef860e 0x118c2558554964f 0x2d7e076848a9667)) (q (w 0x30325f3cc9905ad 0x307e2408c0d81c6 0x1742641c0fb05b1 0x105c0404c9984c6) (w 0x14144894081805e 0x140c4214c9f8a12 0x1ffa64fcc9f106a 0x1a1a659c7e109aa))) (q (q (w 0x26ac2474cdf8bc6 0x33de287848a9357 0x18bc4884cf981fa 0x16342ce8aea9a1f) (w 0x181411c879e8b3b 0x11c24d4aeb8bfe 0x142c3354d218086 0x33de0798cf68a17)) (q (w 0x1436079850d0915 0x2e32694c7650781 0x189c2404d378d1a 0x34f607981209a77) (w 0x34fe2a384070a85 0x1ce253dc1a114f5 0x68435c47398342 0x1af60d086bc8d73))))))) (q (q (q (q (q (q (w 0x1afa363c1a10d8d 0x68436246bf8342 0x1cae0d0872a8d8b 0x1c9a396c1a10e59) (w 0x68436147278342 0x1b4e0d086d28d87 0x2f6a112c1a10449 0x6844f34bdb8342)) (q (w 0x2f360d08bcc93cf 0x2e6a199c1a10665 0x6840024b9b8342 0x25e60d08978800b) (w 0x187a0d0c1a11889 0x1d8a622c27d087e 0xdac65d4d4181b2 0x1b1438981de9977))) (q (q (w 0x1c9639287809a87 0x342448347819752 0x23a62af88e89753 0x32ec5eccbd90fbd) (w 0x91430c4cbb86d6 0x1ae436c4d45849e 0x3c3d34d4780c2 0x246648c80130016)) (q (w 0x2f326a4c6c707ed 0x352e1d083a506b6 0x74c3dc8a0d0af1 0x41424b4d4d8c6e) (w 0x276c62b4d4f88ea 0x354620883e893b7 0x354e23f847b004e 0x5c26aac6250cb9)))) (q (q (q (w 0x7926abc25504a6 0x3cc4ba41e58352 0x7ac1ee85889ab3 0x140427d876a9ab7) (w 0x97612e85ce9abb 0x25226afc38b0d0d 0x27661b182d713b2 0x120c6b0c02707d1)) (q (w 0x359607184809ac7 0x359e3108629062d 0x16323cac1cb0f29 0x327c3374d6983d2) (w 0x161c02885849ad7 0x1dac3ae83c09adb 0x1d163a287c48ebb 0x2a4a6b7c1d305a9))) (q (q (w 0x167c5624a9383a6 0x169e2d389e68b3f 0x842562c6950d01 0xf0c6324d7183a6) (w 0x35d607c8a509ae7 0x34a225ac6c70969 0x8b448c4d298d8e 0x35e607d848a9aef)) (q (w 0x306a6bdc3c30911 0x32ac2474c1b81f2 0x2ddc3a84cab8a06 0x18da6bec3a316ef) (w 0x74c51a4b219642 0x35fe3e28721146b 0x36061e380ff0919 0x7da6c1c7390419))))) (q (q (q (q (w 0x279a10cc0450432 0xafc1d24d858b8e 0x28865108ca4857f 0x3e41b288570ce1) (w 0x15d45214d878a06 0xd946c385031956 0x6bc1604cab81f2 0x2fde5fb83a49b13)) (q (w 0x27564b789d5073d 0x7226c5c9790e4d 0x140c2484d8d805a 0x363e3628bcc8923) (w 0x11c415b810115a1 0x36461af866c95a3 0x11226c9c41f0911 0x174362444980be))) (q (q (w 0x11942ab4d958246 0x366639689f49b2f 0x339a2f9c5f30cd5 0x3e443d4d9b8996) (w 0x151c26689f49b3b 0x3dc36344cd8a86 0xa341cf4d9f81da 0x25fc571439f8656)) (q (w 0x18dc6d1c7b91b43 0x3e401b82d89b4b 0x1b7636e80609b4f 0x36a61b4835f0e55) (w 0x279a6d5c97f13a5 0x13445ff44238846 0x36b607f86be97ff 0x36be12f82650af1)))) (q (q (q (w 0xfa2450c8a10c6d 0x3dc08f4db1887e 0x2f1c1064db380b2 0x10a42108604978f) (w 0x36d61948da88853 0x123269bc5231a6d 0x36de6cf86c7078e 0x36e624484270cd5)) (q (w 0x84a5fcc34517f1 0xfc1074dbb80be 0x36fe1c38b689b7b 0x251c6e0c2af16d5) (w 0x5ea6e1c8c91082 0x15d416d4dc58266 0x34dc4594dc78cda 0x226c41588b1114a))) (q (q (w 0x372e19282c09b93 0xcc619882250e8d 0x33923a3c2911661 0xba44644ce58c7a) (w 0x373e0f985889b9b 0x8600d80210425 0x37460d883230581 0x1c226e9c36d0cdd)) (q (w 0x21c02947098362 0x375e183866e9bab 0x214a6ecc5d5163d 0x167c5598ca10702) (w 0xe04429838a9bb7 0xa043934ddd8b3e 0xd9c3934ddf8512 0x196c2b4435d86ba)))))) (q (q (q (q (q (w 0x22944d4891e9bc3 0x2e8c4544de39242 0x379e18581549bcb 0x22b24d1c9a311bd) (w 0x37a645988b1155e 0x37ae346868b1235 0x37b618c8d891651 0x278a6c4c3191b11)) (q (w 0x27a26f6c5ad1bda 0x92c5918a41061a 0x18f45818a57034e 0xe46de49e98b3e) (w 0x37be5c6883c9b7b 0x123401d8035041d 0x1a8c46940359b7a 0xe045b4403b8d42))) (q (q (w 0x37c635289209b7b 0x37ce347868d11a5 0x37c66f98df111c1 0x1a3c45a8a3b105d) (w 0x2e344174df38c7a 0xcbc1604df5916a 0x17542c34df78362 0x74c2be4df98abe)) (q (w 0x234c17488a49bf7 0x178c43b4dfd917a 0x37fe07d82d690ef 0x181a700c5b90391) (w 0x263c6384e038522 0x167c4aa4e05914e 0x8c62cf823092ab 0x291a1c1c59f0705)))) (q (q (q (w 0x167c19f4a478b3e 0xd362cf834c867f 0xcda19ac59f0669 0x167c32443378b3e) (w 0xe2e2cf838a8c93 0x292258ec59f1639 0x167c5954a498b3e 0x2e2cf800a9657)) (q (w 0xa92481c59f1205 0x167c00742a58b3e 0x4e2cf8012801f 0x2db25f8c59f17e1) (w 0x167c5f14b6d8b3e 0xa9e2cf82a697c7 0x32b25e4c59f1791 0x167c6504cad8b3e))) (q (q (w 0x2d562cf8b549943 0x357a64ec59f1939 0x167c0f24d5f8b3e 0x167e2cf89da83cb) (w 0x20ac44e8dbf1165 0x2cf611d8b3c93b7 0x1caa6dfc00b0f65 0x378c4694e0786c2)) (q (w 0x2c00987849bc7 0x382e00987689c13 0x11642268c9d0016 0x1164226893a9c1b) (w 0x4c00787909c1f 0x6243f04e118016 0x12323f0cb3b031a 0x3c6df4b3b8786))))) (q (q (q (q (w 0x16c42b54dbf8026 0x4c3b14e138376 0x30c45954e158016 0x38661ca8cb49c2f) (w 0xe541184e1b9492 0x387e6ee86829c3b 0x3082710c5b9139d 0x3c7054b919722)) (q (w 0xc8c3954c218016 0xcb44044e0b8636 0x38961ca86849c47 0x337a4f4c68b13d1) (w 0x386c5e24cdf872a 0xa8c1184bc58d16 0x389e1108e1b8536 0x8c2714c0f31945))) (q (q (w 0x5c40b580790266 0xe24118416b867e 0x1546d84389871e 0x22c26d8c1230a8e) (w 0x56c1ef4e2b9b9a 0x2acc21c853482b7 0x14c446c4e2d9266 0x177430d4e2f8a52)) (q (w 0x104419e8a491c36 0x18f42d9865d0cbe 0x78c04780528b67 0x4c007801483c7) (w 0x14a429880158016 0x201c34585b3178a 0x5c414c833e8b67 0xa6622e807b015e)))) (q (q (q (w 0xfaa403c5b711b1 0x37ac4b94e1b8826 0x185a6f5c63d1236 0x3852151c5d50546) (w 0x3c7044e15801e 0xdde1bb82309c13 0x1e425aac5ad16a9 0xdf41bb4e31937e)) (q (w 0x40408387a686ef 0x38c61df8e3086fb 0x23a2719c3290b55 0x36fa71acc290b7e) (w 0x8c228bc5170a42 0x180253bc38914ee 0x40447d4e378b96 0x29fc3024e39820e))) (q (q (w 0x38ee282883e94ff 0x269a71ec2a10301 0x1f7457149a78d12 0x32c44534e3f94b6) (w 0x2a42658cae30cd6 0x17642c341bb8376 0x8c44e68a0e9523 0x3906282848a941f)) (q (w 0x2872367c6cf192d 0x3f607e8e438a0a 0x196c14d85df0c35 0x14a43f34e459492) (w 0x392605687fc9c8f 0xf9a725c5b90461 0x1ed2726c79314ea 0x369c0904e4f8eb6)))))))))) (q (q (q (q (q (w 0x11041e28ac89ca3 0xf0c64b4ac98a02 0x171c0ec85789ca7 0x169e2d285a683b3) (w 0x395652d87dd1961 0x395e405834b1139 0xe8a546ca8d0241 0x179c3434e59850a)) (q (w 0x2a243f385311cb7 0x257c7294e5d8c56 0x397e2d7856a9ca7 0x36fa723c5311c8d) (w 0x38da274c4db09d2 0x10ac1ef4e37850a 0x1a1a730c3ed07e2 0x15aa731c1830542))) (q (q (w 0x11643f34e658382 0x39a63138a469ccf 0x1da2735c1cb05b1 0x3562736c101020e) (w 0x111c2a44e6f8a0a 0xd7635f835c9ce3 0x38d4739c38f05cd 0xf0c1f54e3583d2)) (q (w 0x1c446ae4e7580aa 0xf146a44b919722 0x18a42c64d49878e 0x347e1e18d1e9cef) (w 0x271c73cc2950745 0x140c48e4e7b888e 0x192c46e89b70d4a 0x249c47488c69cfb)))) (q (q (q (w 0x142c57189d30b82 0x39fe141839093a7 0x3a060ed83c7152d 0xa62741c29518b5) (w 0xd6c703429989ea 0x178c1ca8ab29c0f 0x3a1e2878d589d0b 0x18a415a8a910461)) (q (w 0x2efa744c38905ce 0x2e344a24bbf8b6e 0x141441f84f90a06 0xa5453f8a729d17) (w 0x1c840964e8d888e 0x3a46079811c9d1f 0x1c22749c33f0cc1 0x3fc74047098366))) (q (q (w 0x3a5613e82129d03 0x16140e583c3152d 0x10ec1cb4a978b0e 0x255274bc5e50872) (w 0x10e44994e99904a 0x122a74dc63d0d02 0x25445f54e559caa 0xc641604e9d94e6)) (q (w 0xbdc178889a9d3f 0x39ae7358ae89d43 0x2caa751c45107d5 0x24cc1ca8a491c42) (w 0x388627c89749657 0x162a752c4411735 0x1bc52f4ea78bae 0x3aae12581c89d53))))) (q (q (q (q (w 0x266c20a84b90fcd 0x3a6c2f18b1d139e 0x20944aa893318ae 0x38042b3482590ea) (w 0x71c2b34e018ac6 0x17d62fa866a9d5b 0x296c3c387dd0a82 0x1342c4454192be)) (q (w 0x3abe2e08616809b 0x345a758c311054d 0x2c0a68bc1a7035a 0x3ad62d68eb39766) (w 0x3ade44c85951281 0x3a6458e85e318ad 0x24cc25c8e2c98af 0x161a75cce991336))) (q (q (w 0x165443f4ebb8bc6 0x16544924ebd915a 0x7046844ebf911a 0x3b0e3ef8ae29d83) (w 0x3b1607c85031309 0x246a681cd0305b1 0x345c4384ec79d6a 0x2202764c5951a2f)) (q (w 0x1ccc1604ecb85d2 0x3b365c488d48e67 0x3b3e2ca859311b6 0xa8a753c3cd1d4d) (w 0x79475d42a38b6a 0x113c30a4ebb8462 0x1862769c5d91da3 0x16d4118429b8536)))) (w 0x3b5e1c682309dab 0x76cc5d71989 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1491011),(2,19949194611137382822494212),(5,119860593524869),(7,119860593524871),(9,119860593524883),(10,981897982155915292),(16,10920940892388331790341),(17,130868728892618215167950853),(18,515044718053547161499015979150),(26,103374078517964623246032903),(29,1157564208629153856),(36,113260906021007),(38,1040455772025315463),(52,779215655408902277),(57,16174997711),(64,547221487225616209652053246085),(75,549707643026093256057979797638),(90,1878015339741216787),(97,999917878962176135),(98,9445818463005751771311),(99,4464580475936643088413),(107,968373436358566035),(126,436899747228737567),(136,117658348609669),(137,117659959279767),(139,3449191),(141,170975534678024),(150,1396185707835744278),(158,15100780692),(159,8302034753247350726816),(160,9445818463005819019433),(162,120960775782547),(173,77380661420840224095264902),(180,544759509646406076895413289100),(181,5131994375935408803559223275454609),(182,1004421478052577416),(187,10551960984264655495182),(208,51509735027119074660969475826635653124),(209,138554573168781),(210,77380624486822979638263982),(213,626461136084909589234153734276),(218,1315075283132653572),(219,1315079681447600132),(220,123709555359949),(221,139103388934313),(222,13208904641869636984870),(228,810742502202318980),(230,1396185707164590121),(234,10920940922624901677063),(236,13208377720715449131055),(238,10846928735012546469894),(239,10847144907794660253702),(240,10847144912193109417990),(241,59848285192545700758487175),(242,1040433780048076967),(250,819750800968704134),(251,1035923583082487942),(252,1035927981128999046),(253,1035927981531652230),(268,1035925232752582793),(274,1806001728584532012),(278,1121527164602957921),(279,176478126571600),(280,102266259734690),(302,13503521126143398363185),(304,68010268680583500598075549),(312,837769598330101906),(325,1441187618913361937),(332,5131957236223072967631589717713032),(333,8892402629995650212009),(336,131957436235919),(337,77380661434357071431966889),(338,869296994543485073),(339,1085473625552068770),(348,1139534964968611987),(349,1144052860663341242),(351,11806208970290171781141),(361,2398355982998929981462),(368,1337629569448730662),(392,1153060609002537147),(393,136903627784340),(394,136904097587350),(408,307041168638452088749129302044),(409,307041168527758110209454997532),(410,869298644079460514),(411,869298643609600157),(415,1139514621251829917),(416,38387564223371075929227312),(419,9408979012006815711391),(422,851279847053607069),(423,1148557009375109293),(430,2150098845719631791801134055735300),(439,1720444882952609823),(443,869299743725289634),(446,8264965591174996852832),(449,869299742987010207),(452,860288145685758111),(453,1148522920622260386),(456,4685968442362645954608),(459,5152281742740121736583994464714894),(460,1144019871287582878),(463,11806479219254303899693),(474,14563614787),(475,21743894597),(477,896305396087570564),(478,950348591616016516),(479,124804368744580),(480,1468229558850871302),(484,13503584177088541343790),(495,1035945575865442438),(506,1396185709312221239),(507,15053020595190753755202),(509,923326993851793540),(510,932334193106534532),(512,986377388634980484),(513,119860593524899),(529,2251609936497483573855380341899308),(530,13209454081026391023695),(532,13577312602189103489072),(548,101553310987325458780332041),(553,77380144799408473029337248),(560,16711868564),(569,1148538315999994054),(584,12618144956902162350135),(585,554664542999747723825853546654),(602,269899643983874462136911577092),(608,2892073),(609,14496727187),(610,111225344864159681416273961),(611,68010194893607205894095007),(614,1010265462141191375150966882370),(624,1139531116677685405),(628,9335065932723052249140),(630,9335178524913699397813),(638,119688342092277903713206338),(645,1720444884026613847),(646,188022595969055),(651,8302039248048468779060),(667,1144037465621446814),(669,1148557009912176828),(672,103670075013913662720819292),(674,1724931989905834064),(679,1720444884026400823),(686,9445746396616224669841),(704,14496997523),(705,131404995559591),(717,1135039063399170220),(718,631419243840446821342454792354),(719,77078356138407532741238946),(720,1144045712428351662),(723,2535581007852476998544656895000622),(725,1639378441399271468),(729,5172640919436952374943939971743772),(733,15168282797),(735,1144046262788087982),(743,13503521126143398363182),(744,13503584176538181550126),(745,11437373174605322436639),(756,1144046262788341966),(757,1080995317645164718),(758,1144046262788145326),(759,123709488226454),(761,14093884491596496093265),(762,14093884491596227657809),(765,12987016794579311231025),(804,68009604521225754697244822),(825,4685968444013859700798),(853,118761215828113),(860,1751936540138848260),(861,1135044007576961088),(862,1769950938648330244),(863,1787965337157812228),(864,1139529463517839507),(865,1751958533056086060),(866,1823994134176776196),(867,1842008532686258180),(868,7748447747163028619411),(869,69824827285535),(870,188574767759422),(871,3837386685926659776550),(872,423386197419933718),(873,1769972931565568044),(874,3547445),(875,1860056471602651206),(878,14646894947307175854084),(879,3350793),(882,3481873),(883,3547409),(884,14352044320389790793794),(885,3252501),(886,1585336894333083677),(889,3449113),(891,3514649),(892,3547417),(893,3318043),(894,3350811),(895,3416349),(896,3514653),(897,3547421),(898,1153061706366836926),(899,3547423),(900,421971238626495623837783361260723659489286),(901,3252517),(904,3252519),(906,3350823),(908,2531625),(909,3547433),(910,3481897),(912,3547447),(913,14499618272979467206722),(914,12876304794493026664514),(915,1783483730447679532),(916,14942340130748496445506),(917,1819512527466643500),(918,1842030525603495980),(921,1265544484197007380),(924,2150190453584585897409895756611588),(925,8191075032088595030158),(927,3137847),(930,207262103035942),(931,13577312603838974795817),(933,120897230824728158263427102),(934,3350847),(935,80273342496875),(941,3547457),(942,262474119257666047147430658054),(943,3219781),(944,3318087),(945,756685010740740136),(947,864771401797632064),(948,1134987379439861884),(949,14610298737421724516418),(950,1143994578694602878),(951,1080944183911415920),(952,963850593599782998),(955,124258908332187),(956,3449175),(957,1585320401323089951),(958,188574767890526),(960,2515281262251981717995589676318748),(961,12950091770787864870978),(962,819735405523927094),(967,3579082725450198777904),(968,1035908187637710950),(970,1071983720074371111),(971,761199605617926181),(972,3481959),(975,37480722203628425615786028),(979,1008886589873487968),(983,10957874945921974403120),(984,3481969),(985,810728206269186100),(987,657604719426961424),(990,3449209),(991,16175087821),(995,139103322177684),(996,1134992872366907445),(998,3121473),(999,16175079560),(1002,3137905),(1003,1148548761762881695),(1008,725166955476254736),(1010,1720497661725778023),(1011,1117012568181407864),(1017,1396163717603188767),(1026,96723511387633333284905020),(1027,9335119974269313351744),(1033,127008090226895),(1042,77380661434360919722827896),(1049,711649014467035166),(1058,1148557009375518910),(1060,16980385940),(1062,1116968032187777040),(1064,139104932864216),(1066,9150242661430939549736),(1067,210560637919254),(1069,5192923329040604166977722955145372),(1070,972895730300788883),(1072,1823994134915096582),(1074,1153060607593250964),(1076,1153061708514320560),(1078,9445872513899875238061),(1079,1153060605445513364),(1081,140754468380829),(1083,9408979015306290380975),(1085,1396172513025007638),(1091,9187519004480523124904),(1096,226505905651804),(1104,544992733879058492),(1109,1441187618913329169),(1115,633902378027517763353822347440),(1116,8855473082259450224692),(1121,7121280982050014674960),(1127,1144014365272825887),(1132,981897982156210240),(1138,810733703222796349),(1140,130857387352233),(1142,9408924972110828724393),(1143,1135039063399170237),(1144,972891882010058885),(1145,34156139369260885760835601),(1147,115461677079162465094197310),(1149,1116972980930379896),(1151,1761428),(1153,77380587498732848208527522),(1157,981902380337037398),(1164,1008926177124515936),(1175,1080983771162443888),(1177,1153061709319749822),(1179,84632998583164670072438792),(1181,1144034165945630846),(1188,1441187618913443871),(1189,1540287703919812687),(1190,8855473083358559150134),(1191,626473226892776309469433274421),(1192,2892057),(1193,1400689309610598431),(1194,1148524020670759074),(1195,1153060608667254995),(1196,436896997308620808),(1197,1540284404713701407),(1198,9408812373322977894598),(1199,3383639),(1200,3383607),(1201,2547993),(1202,154485544902678),(1203,34088551628820),(1204,3416445),(1205,131401304367238),(1206,153937466810388),(1207,1720444884228038718),(1208,824256599484973119),(1209,1153060609606951132),(1210,51682885156884),(1211,51682885156872),(1212,1787965339640979460),(1213,1148557009912316094),(1214,1153061709319864540),(1215,3383679),(1216,6936791021115222950025),(1217,127008760971399),(1218,572008835561537558),(1219,38387564223371075324862505),(1220,1720444883154198590),(1221,118761350144133),(1222,1148557009912430812),(1223,1067452076055724084),(1224,1157562001754161216),(1225,119309092192308),(1226,119309897498688),(1227,17114800321),(1228,2892061),(1229,1148557007965921468),(1230,5152286701149998147341654684778638),(1231,1157565308677881920),(1232,1157562001888608320),(1233,77380661285711338512711744),(1234,1008885487810977801),(1235,1148557009912299708),(1236,1148557007965921461),(1237,1589822351347335190),(1238,194072326029406),(1239,999919528296767638),(1240,140204713124056),(1241,139104932995288),(1242,9445881521098123124895),(1243,1157494381789249600),(1244,33249297426092078395867158),(1245,16980517090),(1246,436900847076171846),(1247,1040455772025577641),(1248,127008761372838),(1249,3514721),(1250,2892097),(1251,176478126587984),(1252,1933523),(1253,9187491976835109216406),(1254,1148555905367113890),(1255,1153061709319864508),(1256,999917878961758343),(1257,63475667254773559646380759570245673025),(1258,38387564200831634563891248),(1259,1148557008301686972),(1260,292766964819157014),(1261,76472749255711228795715614),(1262,61151627840759840220177423281523654704),(1263,116010557702276),(1264,34156213174255431560249392),(1265,1153060609002799292),(1266,226505905651792),(1267,262470492037476332793191841836),(1268,140204713058526),(1269,9408924976506190790818),(1270,21542125576),(1271,968383332164452484),(1272,1153060609002537124),(1273,139102919524562),(1274,123314603042287727034376258),(1275,175934678769712),(1276,17181909217),(1277,1121523315238158504),(1278,3416373),(1279,1441187619047645213),(1280,972895731106103431),(1281,572004985794330655),(1282,14765416596),(1283,990895284262609044),(1284,972895730301034646),(1285,544992733879042096),(1286,3383655),(1287,631406246227570903356657623197),(1288,130306625085576),(1289,18135842811236782081998860),(1290,9445872508950126370985),(1291,77077212179048040338997390),(1292,1445725306958438462),(1293,227055460081686),(1294,436900847076171798),(1295,572010484829126678),(1296,391848905870377015),(1297,292766964349321224),(1298,120960775856261),(1299,139654889193525),(1300,118761014403220),(1301,1441221704109391903),(1302,6491007449612255085943938483675177),(1303,153825244086824920865227695141825403731972),(1304,9482770505089715798069),(1305,15168315597),(1306,11437553339481809412137),(1307,188022327394323),(1308,1950120765420961833),(1309,9408965508355497320607),(1310,124259579658373),(1311,227055460081734),(1312,1153061709319880926),(1313,572008833883758630),(1314,1148555359906676799),(1315,138554573078732),(1316,1139514621721690274),(1317,3449129),(1318,14093623317),(1319,235851754487888),(1320,227052842434582),(1321,1540300898059345990),(1322,16980394189),(1323,16980517028),(1324,1126024165750956215),(1325,3514711),(1326,1860056469454905366),(1327,62870599741582824055120008),(1328,3579091739246523301948),(1329,188572754493532),(1330,17181909207),(1331,2097401),(1332,3210048754887929675798),(1333,153935184723973),(1334,11806488226453558583337),(1335,9408965508355296051359),(1336,725166955677581328),(1337,1585329197751713809),(1338,193528073035868),(1339,4503148070659668846165739286274198),(1340,153934379532305),(1341,7748194939218750706909761958846508),(1342,18791718932),(1343,13023910283276955811888),(1344,34156139369260889183748144),(1345,1157565308677881968),(1346,1157562001888608368),(1347,75566055071195379098968221),(1348,9408830389920510238877),(1349,1860056469454905382),(1350,292768063860949000),(1351,154487894016080),(1352,1085494518957334694),(1353,11437445230550092947487),(1354,279253416017051656),(1355,8781690634850322014230),(1356,13577871053491706593328),(1357,19931512840),(1358,292768064666525718),(1359,47833453879316),(1360,153935319212039),(1361,16980582625),(1362,170435510198327),(1363,118761215795333),(1364,292768063391170577),(1365,292766964349321236),(1366,18791702550),(1367,140204713058524),(1368,572010485164728390),(1369,1153061709319880894),(1370,1121513960731312182),(1371,819741999438938135),(1372,226503757889584),(1373,12987016795678822875185),(1374,123709958054038),(1375,138550679355445),(1376,66497856775239681491239059),(1377,62870636653085369849487502),(1378,9408965514403885097150),(1379,138551350526005),(1380,4169428084752130891798),(1381,132505648357512),(1382,9371909852130196578344),(1383,137454121574547),(1384,100615985537171),(1385,824246153520529555),(1386,138553498271797),(1387,4611978786491718869014),(1388,1157565308677652533),(1389,14497276052),(1390,1441220604597764125),(1391,1720444882482896927),(1392,1441221704109490207),(1393,1720444884228038750),(1394,38387564232378274579873840),(1395,139103322177746),(1396,15503769766),(1397,61147003104704681136571173945312116802),(1398,8302007728900404797638),(1399,1396149423549374502),(1400,972895730301067411),(1401,153933574111237),(1402,66497856833789775383339156),(1403,130857387352239),(1404,9445872500154570481824),(1405,9335115471769533063317),(1406,75564874335441879278280861),(1407,69824827367455),(1408,127008761233519),(1409,1153060609606951100),(1410,127008760733831),(1411,140204713017569),(1412,1067447680156934276),(1413,9408852906269715513494),(1414,9372026932528314458153),(1415,67102393539577835217404049),(1416,7674638256169192398983),(1417,111225861386506744800010288),(1418,1148555358832672879),(1419,1080943079768596521),(1420,66497856797758229383905413),(1421,8781650092015765151889),(1422,1139516821281816738),(1423,15973802182),(1424,544992733879058480),(1425,77380661380303427791585442),(1426,1540284404713676831),(1427,1148557008368713906),(1428,1153060608667254948),(1429,77380661434346622715969695),(1430,69823657410009289765077124),(1431,1441214007528095785),(1432,1657386792460812336),(1433,1153054010859307228),(1434,1116972981668618360),(1435,572010485298987070),(1436,170428463505427),(1437,188029843726358),(1438,402943173672859393384863905456401867415558),(1439,869299739899117598),(1440,77078171589914098054824056),(1441,10921089541962830520356),(1442,10921215660898096906281),(1443,1153060607593251003),(1444,9445881522747390566559),(1445,13208440776058102145091),(1446,14093884489946423025695),(1447,139104395632809),(1448,972891882613964935),(1449,990910679371653277),(1450,633901773564576422043200012445),(1451,9445872513899875115196),(1452,1148536666665402575),(1453,139102718148813),(1454,9150589481488032718968),(1455,188022797295635),(1456,1720444883154100286),(1457,1153061705090981983),(1458,1589840494832894014),(1459,7674638256169058181253),(1460,1148557008100139198),(1461,9408663734191356371094),(1462,65893984233300869403254917),(1463,869283249304879120),(1464,170432825581599),(1465,1261034836450402326),(1466,9445881514501254799550),(1467,176480139853886),(1468,120960776290325),(1469,972895731106177159),(1470,614081130122138649675026276472),(1471,1720444882952527919),(1472,18791702536),(1473,74960485212607560323203220),(1474,277330608654923736974124138512),(1475,72539681652918763341316112),(1476,16980517095),(1477,14899929238),(1478,9445881522747390484639),(1479,1139542110049312935),(1480,32702281216349055335019047576339806516242026922007),(1481,18858582120),(1482,25300221960),(1483,9298163434072474353694),(1484,9482446177196128600118),(1485,20605184100368234123130393486312914948),(1486,1157493281471881280),(1487,210015244607582),(1488,1720444882952659003),(1489,8117382613242311696448),(1490,1157494381789184064),(1491,15973802199),(1492,117658750861398),(1493,9408974489713611079710),(1494,1076486769276010704),(1495,1720568580225638479),(1496,1441221708136063035),(1497,2056428),(1498,5172638446277990141194655717916862),(1499,9408965510005369061566),(1500,15503909014),(1501,9297974246605583335548),(1502,3837138962656104972296),(1503,140754468700365),(1504,972895730300346391),(1505,170427993604127),(1506,631425893485965129097560735903),(1507,6004063715210746853849495322828836),(1508,8043748802220791185540),(1509,23689609224),(1510,14905446628855839596585),(1511,76473708540476500770848925),(1512,1085494518957400239),(1513,1148548762098712766),(1514,16980582593),(1515,972895731106373767),(1516,210560839303228),(1517,519972560299795235629690440237428496515116),(1518,292768064666255380),(1519,136903963369620),(1520,227053312335894),(1521,9408924967160811716770),(1522,9445881514501053358239),(1523,207262103035926),(1524,16846127252),(1525,153934379515921),(1526,1117025213370474616),(1527,140754468872412),(1528,633901773896662832675353378978),(1529,9408961006405741690977),(1530,139104932995292),(1531,3579091739246523285552),(1532,1139514621720789020),(1533,1441187619047546897),(1534,3837138962656239206408),(1535,1585335794821341201),(1536,1585335794821480477),(1537,154487894032464),(1538,436900846270316552),(1539,99515802632220),(1540,1468229559052197894),(1541,140204444491992),(1542,896315842521899142),(1543,14429888645),(1544,118761014304901),(1545,972895731106570399),(1546,237501021913168),(1547,8523413684433464918150),(1548,4685909891719199383574),(1549,572004985794388016),(1550,77380661420845722727334094),(1551,8117513257767505510534),(1552,1135026966690889852),(1553,972890232742617221),(1554,4685981958109330391088),(1555,999917878961954951),(1556,127006882062505),(1557,572017632325910620),(1558,4685981958111478136924),(1559,1153061709319905485),(1560,9445881521099398045855),(1561,4685968444011913281567),(1562,140204444623064),(1563,963857187447693335),(1564,11474343210751126437896),(1565,1144046262788169902),(1566,1441220604597764141),(1567,170428664832031),(1568,1396172513696210991),(1569,1396172513024851975),(1570,1153054011596349489),(1571,1612345848116158543),(1572,7674638256168252850309),(1573,1540300898059345942),(1574,3088737),(1575,9445746394416597434527),(1576,1035950524204638342),(1577,1139548160853287132),(1578,1139532213034221596),(1579,9408979015304142626978),(1580,7342560826347343609896),(1581,111225344855152483302244369),(1582,34156139369260889183625233),(1583,14093884491596093440062),(1584,115457101755155197662339103),(1585,995348850271772694),(1586,13288669265),(1587,14765744276),(1588,98967321780264),(1589,1153061709118160991),(1590,132506319233197),(1591,1585320400987488287),(1592,1933543),(1593,118761685827734),(1594,16711909524),(1595,815243901531111464),(1596,1724939137402593318),(1597,9408843898517549547550),(1598,140204712665245),(1599,136905171460193),(1600,10810269458237556883522),(1601,1396163716931960851),(1602,15101296850),(1603,15101296788),(1604,227054990180374),(1605,1035925232349929606),(1606,1153060608667295932),(1607,99516138307731),(1608,188031454339094),(1609,563003285842878486),(1610,572010484829003831),(1611,188022327394359),(1612,13503584176538181550119),(1613,137454457340082),(1614,123709689569415),(1615,1144031963700273247),(1616,77380661434355418943291554),(1617,153935184896022),(1618,170430141284407),(1619,16711909586),(1620,227054990114871),(1621,4685936918815998222391),(1622,77380587633858430155210914),(1623,1585336894333091927),(1624,945861452287701426506088300596),(1625,9297861653862831333392),(1626,9445881516150320775343),(1627,1445725305213296671),(1628,17114800353),(1629,572010483352567839),(1630,13208440776058102145062),(1631,75564874335441879613825181),(1632,16712081633),(1633,423386198426435604),(1634,130857387704527),(1635,140203236540623),(1636,17114652879),(1637,139103053521060),(1638,68009715161149554038136982),(1639,9445881521099398504670),(1640,193528073035870),(1641,193529013477473),(1642,66527432982548),(1643,136905372737751),(1644,1728676),(1645,3006791),(1646,61151627840759837748313717404443615249),(1647,9408965504507206557855),(1648,14497234965),(1649,9445872513898734166173),(1650,1148557007965921437),(1651,1802455),(1652,136904097587335),(1653,1153061709319905468),(1654,139102315061396),(1655,127008090284168),(1656,9445881516149314142367),(1657,1139548160517439645),(1658,207263780880439),(1659,188025011888159),(1660,1540300897387995167),(1661,1787953244006555652),(1662,2547999),(1663,972895731106570390),(1664,139104932790465),(1665,4058752127205888016406),(1666,544992733207773206),(1667,47833453608980),(1668,1892516),(1669,15503630505),(1670,16711950529),(1671,138552827387990),(1672,123709555318932),(1673,423374102791970842),(1674,16846168284),(1675,16979878000),(1676,127008761380999),(1677,15503917191),(1678,18792243222),(1679,127004733988935),(1680,999917878961578119),(1681,153937466810376),(1682,14899929111),(1683,14093884482798926438455),(1684,30830486412040401280090116),(1685,14093884491596093464663),(1686,118201661186070),(1687,27649843304),(1688,139103388999853),(1689,4685981958661636341798),(1690,16980304077),(1691,1148557008301383839),(1692,972895730904850567),(1693,15235514516),(1694,153937466613768),(1695,193520556818509),(1696,6198813155830516449320),(1697,252559716987521837668862312452),(1698,1085498366040055973),(1699,19948751844240868136501252),(1700,2150190460839210870385628521054212),(1701,122113314174702019414515753),(1702,4464607518978239553577),(1703,999917878961954963),(1704,995414278663618696),(1705,972892981991882885),(1706,1153060608667254963),(1707,8744747577974843482260),(1708,51682885230612),(1709,1040455773166313607),(1710,119687567288493311217205314),(1711,77078245444448234050519202),(1712,972891882010091653),(1713,990910679237574789),(1714,120960373399685),(1715,1022421581635739802),(1716,8781690634857772146857),(1717,115461787683043720836161598),(1718,130857387704455),(1719,1396172513494884393),(1720,89464348038150891925479432),(1721,9127469127),(1722,227054990057510),(1723,616566079173800146065191190732),(1724,1540282755446136851),(1725,188029843783767),(1726,572008834085142576),(1727,13909417045358889328681),(1728,1540287703248461831),(1729,3300654586388159899674493626128887334977028100),(1730,18777597050402363529304283675741339692),(1731,4685968444013389815863),(1732,1387212600152334356),(1733,262463237744594295481530769412),(1734,810742502202318997),(1735,2150098845719447346883892655210500),(1736,1720444884026400827),(1737,1540282755446349903),(1738,122414069709922598025052166),(1739,8302034753247350358161),(1740,2292174757820739162940200808988716),(1741,1761373),(1742,1396172515172605993),(1743,1842020080779714564),(1744,1860056472676524126),(1745,1697926886091186270),(1746,4686017992406525075550),(1747,1396163716931723271),(1748,14905541226988472623148),(1749,1860056471401144375),(1750,119989097627488584571437060),(1751,1612345848116011055),(1752,106395803275655022396555284),(1753,1261055727171174407),(1754,122106193731489567728967709),(1755,123625283092460845251313668),(1756,14094852773211955454031),(1757,10920940892388331913233),(1758,1148557008100139191),(1759,981897982156111924),(1760,9408663735840623812758),(1761,623976489818163862212545265694),(1762,57430876234641815261855886),(1763,945879886450987568304639893526),(1764,54406311020664021645164574),(1765,11363487112520337170452),(1766,1135013221117165622),(1767,1040455772025577607),(1768,11363487112520941248532),(1769,1720444882952609847),(1770,59847953106111429574983815),(1771,1720444882952626235),(1772,140203907670214),(1773,77380661434355418943291456),(1774,1148522920622260288),(1775,14610330271413866733609),(1776,1139534965371281572),(1777,67707963033333395198836788),(1778,8117134914162153488436),(1779,85837127677307999794470924),(1780,8117378109642684366900),(1781,9408979011457663238240),(1782,93096733982835397383069716),(1783,633902378470248620623913680926),(1784,1157564200911634496),(1785,636378258548810373966470758430),(1786,633902378470167539329960165406),(1787,11363433064927097757716),(1788,140203907670182),(1789,108202919607636518030991401),(1790,1008859097384534068),(1791,1396163717401862163),(1792,1139534962619646084),(1793,111225344855152482161532969),(1794,810716110164639796),(1795,14905446628856175190060),(1796,981897982156128310),(1797,14905446628856040955950),(1798,1135030815786934396),(1799,1144038015041675390),(1800,1035947774888738918),(1801,16174653609),(1802,981897982156013608),(1803,633902378359572659780545953951),(1804,9445881516150320652447),(1805,130305886830728),(1806,9408699767386824523935),(1807,77380661420835823968157760),(1808,122601385148436),(1809,6198808639032118452264),(1810,9445881514501053210783),(1811,72844643581776435227148424),(1812,1261055727976570909),(1813,1135013217291386932),(1814,633902378470176560832933511326),(1815,9408843892471847182400),(1816,59848580340443732211957862),(1817,110016824868395680054878237),(1818,628946084029370076052736696470),(1819,111225861386506744799698991),(1820,9150409306713055330424),(1821,9150296695278270144599),(1822,594283460661206683532781674650),(1823,1544804498760589406),(1824,1540284404713381910),(1825,436899747228540950),(1826,42540427911500931567403969048862859426),(1827,9408956492908697215096),(1828,614081130122143145027645145104),(1829,1139541010336301218),(1830,1945673799568203868),(1831,3023169),(1832,11438242381428032716807),(1833,227062506512439),(1834,5050765688110972846287810650865686),(1835,9334903780586948034588),(1836,1441214007528112175),(1837,9408965499558397722799),(1838,347129557664807848338797545345560048017528),(1839,16174915748),(1840,1035946675913425030),(1841,5172633491494854327299237135769750),(1842,15839076485),(1843,9150598490336890830968),(1844,138554572955852),(1845,1396242891365867542),(1846,9297983259302731743356),(1847,53332152672276),(1848,1585329197751697425),(1849,6752310067929776644246),(1850,13959225353),(1851,1071983718196207782),(1852,1441214007528112145),(1853,4169401061503622692881),(1854,77682819079699906169593920),(1855,38387453479834795660140561),(1856,56630687752199),(1857,111225344855152483302383633),(1858,9445881522747994398879),(1859,69824827088916),(1860,596756921153919078720158818454),(1861,633901773822614611312606175319),(1862,34156213156237184156049425),(1863,1950128462002315286),(1864,153937466613780),(1865,77380587633858429014261917),(1866,10921269685947455537160),(1867,5152323844489406599036548953661590),(1868,1148557006153965730),(1869,1153061709319626942),(1870,4169401061502011736081),(1871,1387212592636002324),(1872,136902150111284),(1873,113812742217864),(1874,1382800027552985467126440632970234090280239108),(1875,132506654990502),(1876,7674633757517434577041),(1877,851279296895164548),(1878,15168086149),(1879,1153054011597127791),(1880,77380587593311189900599458),(1881,1153060609002930364),(1882,140754468872380),(1883,9372026945722454581353),(1884,5192928284427686368317447809024158),(1885,77077544414110445611589794),(1886,8855247895680609230900),(1887,8855473075661977755750),(1888,15503532165),(1889,1945624865596563550),(1890,572010484828979255),(1891,9445872499602934857824),(1892,1139500324043431977),(1893,869294245159551016),(1894,1139543209761620032),(1895,9334917258952988688425),(1896,1153054011731837135),(1897,9445818463007362637999),(1898,9335137999111840972962),(1899,9408699760789754757279),(1900,132506655146191)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2544196,get4 s2544196 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2544196 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x185265fccbf0461 0x391c5c64edb8bbe 0x3b7e00381c89dbb 0x1e4c615875b1009) (w 0x347a402c5030a86 0xe3470e4d1f8396 0x19045e882309c3b 0x11440534ee18c42)) (q (w 0x3b962f18ca09dc7 0x1552773c5eb1565 0x37ba774c44d0a42 0x24ba6f7c4f90a0a) (w 0x3bae5c685290a62 0x472725c6411c95 0xe2465f4eed9b3e 0x197265fc6630b72))) (q (q (w 0x3852777c5b709ea 0x1ca46d44ef18a52 0x1cfe39f8c5e9de7 0x10243cf4d6f9ade) (w 0x170c63f88be9deb 0x1640904ef78b82 0x156457c85169df3 0x1992274cc4f09d2)) (q (w 0x145e19f86611c96 0xd52627ce9b1dcd 0x3bd4262430d861a 0x39ce0f78e729c97) (w 0x1f565cf87d51661 0x1bba773c2851c15 0x178c57b4ef59952 0x36162e28d849df7)))) (q (q (q (w 0x13d422e807b0835 0x271c1d244f58b6e 0x8661348218938f 0x2c4a3a3c5950e8d) (w 0x164c6b84efd8b1e 0x38163258e049ae3 0x283a694c3b91a51 0xee43ae4a0f869a)) (q (w 0x3a5e2f08e968ebb 0x35222d3c5970b4d 0x16646c24d498772 0x20623c80809b0b) (w 0x364a14cc06f0531 0x189472e44218842 0x29ee5cf8a7a9cbb 0x3972721c0f31c85))) (q (q (w 0xcfc65f4e5d872a 0x24cc43b8cac997f 0xf0c4b08e6a90ef 0x3e44b68a9f0dde) (w 0x39ae1ac82d6953f 0x2fc277fc9f91115 0x148c5954bf1871a 0x3c0e17688809e03)) (q (w 0x198433286411da9 0x6ec1184ed5867e 0x3c1665f86210c82 0x2292783c2f31135) (w 0x15bc5584f099546 0xf3c1f5456f9856 0x3c365d686149e17 0xb9a787cec11c71))))) (q (q (q (q (w 0x18843314f118c4a 0xb642b9848c9e27 0x162c21885ec9e2b 0x7ac02981e307de) (w 0x2ecc33141eb87aa 0x2ece12086008863 0x29de1c48b0f14ed 0x74c2e185911a05)) (q (w 0x336e66d85ce961f 0x18f476e8b57139d 0x2a3602f8a8c96af 0x3b76090805507d5) (w 0x21d45078e471c49 0x111c1178e789c4b 0x14c41ca8e5a845f 0x30246ae89bc9cb7))) (q (q (w 0x3c5e35f86c70eca 0x35ba771c08d1dc5 0x172c1c84f1986ca 0x3c6e65487508b97) (w 0x1bcc7284f1d8746 0x119c7544e5192c2 0x222c2c989149d53 0x163c2c988929e3f)) (q (w 0x222c2ca891a9e43 0x22642c9892a9e47 0x20f42ca88289e4b 0x3b2676488469e4f) (w 0x294c3a28d1f0ce1 0x1ee44bf895f0a06 0x131e22684c68e8b 0x1a2c42282a30715)))) (q (q (q (w 0x347e09d84c88547 0xa8e15181ad11d9 0x170417383590ce1 0x39c2c4858b0c52) (w 0x25fc529848b0786 0x8c2476c50312be 0xefa5a3ca49168e 0x3ca600780130016)) (q (w 0x3aea795c6210cc1 0x163c4534f2d856a 0x3cc63188f2f915a 0x151c376841f1709) (w 0x27d45274f339a7e 0x36a42e5872a949f 0x3cd607689748b97 0x3cde18d83230b95))) (q (q (w 0x30263b08c090911 0x122a79bcee71e6d 0x3cee6048f3981ee 0x3cf608381010f65) (w 0x380432a802d18e9 0x3cfe2b38a670ac6 0x11bc3f34f418abe 0x8c41e6864114b2)) (q (w 0x295443a8af70b0a 0x157c2b18567049e 0x380401687c694b3 0x3d0e2af85670956) (w 0x3d161cd8f410609 0x3d1e26e84ef1c29 0x1b0253fca7f0a8d 0x1946ea46c181b2)))))) (q (q (q (q (q (w 0xe061c08e9a9e93 0x13e4281850513b5 0x3d364a8811c9e97 0x3d3e28280f30a8e) (w 0x266a7a8c5031809 0x2e2449e4f5398ae 0x29c13c85be9eab 0x26b42a3843f07d6)) (q (w 0x38042e080290056 0x25142af8a590ace 0xeac26588649eaf 0xb44d6883f0ef6) (w 0x3d5c70085c1031a 0x3a743fe8a590ace 0x22542af8825128a 0x20967aa85f11d16))) (q (q (w 0x1ff434783b11ead 0x24f444a8e7d1d3a 0x237446388250d46 0x2c62412cf411e8a) (w 0x13cc2b38e01005a 0xb424149ad8abe 0xecc14e890294b3 0x20947a1891c9207)) (q (w 0x37bc4a048259e82 0x2e4e5c981229bdf 0x25f274ec6311135 0xc12436c63d10da) (w 0x3d1641286350736 0x38127aac6311139 0x3d5e2b68e058c62 0x36f449c89011e2d)))) (q (q (q (w 0x3b427c85030886 0x4742a1854900ba 0x1be44e18db30246 0x165431b87c50f86) (w 0x3c5e2b68f551eae 0x18c44258f531165 0x3d6636389f49ea7 0x151c2208d2914a5)) (q (w 0x3b47a98f5b8a06 0x36cc091811d00ba 0x1f0c37c895f1386 0x165431b87c50f72) (w 0x132c7aa856d1eae 0x31a44128f451e2e 0x3c5e4128e9d104a 0x1a1a7a2c6350609))) (q (q (w 0x16547024f538bc2 0x27fc4594f5d8c6e 0x27fe1ac839311c2 0x22ca7a2cf451049) (w 0xee45294f5f8c62 0x7cc1ea8f489ec3 0x1a8434589209e93 0xe8477383a29ec7)) (q (w 0x3d746344ee79b52 0x1576255855c9ebb 0x3d9603b80df02e1 0x15a27b3c08d0305) (w 0x18c44524f698b6e 0x3c5e4128f171ed7 0x3cc41584ab09d1 0x15743f544e98d4a))))) (q (q (q (q (w 0x18c4274811f00be 0x1be463486a509ca 0x13a62b68f5d0f8a 0x3cc414805f0fc5) (w 0x6440cc8123023a 0x1f1437c8f1709d2 0x3d142b688251eba 0x20961798e8a89d3)) (q (w 0x27fe4a289ff1ea5 0x27d2745cc4b1289 0x8943a54f17896e 0x12243be8944844b) (w 0x20fc1e185c116ae 0xbcc6ac8c2911d2 0x13bc3f3474b904a 0x3cb435a477d89ba))) (q (q (w 0x20fc1c48e8905ce 0x21d40f480e701e6 0x30a40dd83c31a0e 0x13a43a582f30abe) (w 0xb040d78d0891d3 0x297a474c8e90632 0x94c1188355030e 0x1ff417382b51aaa)) (q (w 0xe941d0809b06b2 0x132c21f874b0632 0x151c41f805501ce 0x3a44091811d0a86) (w 0x2094179887511ba 0x140c4ff474b83d2 0x1df42a1881f09f2 0x209626584f30ca2)))) (q (q (q (w 0x27fe0f488ed1289 0x3d2475d806911f5 0xad415b84470ffa 0xa8c5b5893d0c52) (w 0x21d40f4854713fe 0x93c124822080d3 0x92c11049ff83d2 0x8c44ff8663048e)) (q (w 0x18f45b58cdf056a 0x1a427c8503128a 0x20fc02a80e7104a 0x21d47488123023a) (w 0x270c3a9874b05e6 0x1cc439b89fd0dee 0x1a627481e911d2 0x13a403482f31239))) (q (q (w 0x1a417988ae80d3 0x132c42d406989d2 0x13cc5aa474b887e 0x216e10a8d08904b) (w 0x29cc21f86ab0fd9 0x1e12355c8c50a8e 0x203436286c1002e 0x230400183251e6e)) (q (w 0xe943cb82c091d3 0x48c02a81eb11d2 0x1e4c3ad86f90daa 0x20b4257885b0d56) (w 0x231407380f301ee 0x25d446585031e6a 0x1a2434d88cb0a06 0x226c45e88b514ce))))))) (q (q (q (q (q (q (w 0x1a62748069118e 0x7a474484631429 0x18fc5ad87e683d7 0x19241aa46ab8c46) (w 0x18ac15a89bf16b6 0x94c1c482e70c52 0x3ba435586610cba 0xbcc43a81e90956)) (q (w 0x39cc2df46ab89ca 0x3cac3128587137e 0x1aaa3cbc1e90cc2 0xbcc079883f01ce) (w 0xbcc78786aa90b7 0x275c56f89448d57 0x388434148e989ca 0x2f744a283590c7a))) (q (q (w 0x1d64474831915c2 0x3a4437786f712fe 0x23a4355883e91d3 0x1aae17988dd10b6) (w 0x11ea42dccb715c1 0x23a62558e350c56 0xf3473349ff89ca 0x11ec1f683f108de)) (q (w 0x12ac4ff8e3900da 0x1a8434682f309ca 0x27fc743883e93ff 0xbcc355868d128a) (w 0x1aac55188c68d57 0x231a034c4e900d2 0x1a417786ab85f6 0x13bc00a406989d2)))) (q (q (q (w 0x32bc41149ff89ba 0x2d5626584f3102e 0x25ca5abc8ed0f0d 0x132c21f8a151dc2) (w 0x140c5ab8caf0a8e 0x18c442588a51166 0x330a151c2a303d2 0x1e5c4df80e70786)) (q (w 0x2d5c65784cb1e56 0x20ac0f488b30a06 0x14a46df47979cde 0x2e3433084150a62) (w 0x20ac3cb863d139e 0x23b455c47979cde 0x140c2a386370bfa 0xa346d44a1596ae))) (q (q (w 0xe941d08f3b1573 0x1f143dc875b12be 0x140c5ab8547142a 0x16dc4be4a158ada) (w 0x14c42948dbf09de 0xc6450a88b3171a 0x22b4737882b0f2e 0x7a431888a9114a)) (q (w 0x3812151cf550546 0x3aea3cbc56d0be2 0x32de31482b50376 0x1eca683c1c10acd) (w 0x355608381011d82 0x20ac6aa8cb716d5 0x18c442588a51cde 0x7a431a87970d6a))))) (q (q (q (q (w 0xa8e27480690546 0x29f4350884b03d5 0x7ac6aa88e883d7 0x23a20f5cd3709ca) (w 0x257c24680e71d12 0x6ec1e181eb0dde 0x7a469b855f1852 0x7ae31884e51096)) (q (w 0x1bbc4af8b3b1851 0x7ac41580f31d22 0xa8c27480690c62 0xc74194872a83d7) (w 0xe8455c83a48547 0xc84197872a91d3 0x13a417781ea94fb 0x1a34291887683d7))) (q (q (w 0x88c70544e98c7a 0x302443bcee711d2 0x7ac74e4ab98a06 0x18c6ea406980d2) (w 0x7ae0f488ec80c7 0x392034ca9f00d1 0x120c311847119c6 0x1a9425584e5190a)) (q (w 0x30a606c87b2953f 0x286a560c0d91581 0x8d41d24cb781f2 0x32da11ac3230582) (w 0x35563778d378a06 0x312a702c3631441 0x38d63778e2192be 0x2f42733c4f31d25)))) (q (q (q (w 0x39ce2798ed51a76 0x321a68ac4e51a29 0x3a1e27280690192 0x2472749c631103d) (w 0x3aee7438e9d8c62 0x274a749c0d11d25 0x1ca479d8a5b0fba 0x34fc2a388770882)) (q (w 0x24f40f587510f0e 0x231c49888f911ba 0x274e281856d0c62 0x209642788251019) (w 0x18c443a8e73103d 0x34406489d3104a 0x20fa412cebb00d2 0x209418249d395be))) (q (q (w 0x3b561dc8488904b 0x1ad2770c0c91091 0x2094773c6671d0e 0x3c3c3508e9c9e1f) (w 0x18243314f0f904a 0x189c5488587067e 0x207c27984810c46 0x2a460f4863110ea)) (q (w 0x3245488631118d 0x199c29e86b501a2 0x1a44128f0f060a 0x2a4668a8660904b) (w 0x18c440f834b10dd 0x209403480d10192 0x27c373879290df 0x20fc0c489ac9e1f)))))) (q (q (q (q (q (w 0x3cb61a582ef01e6 0x1ff44d6c1931359 0x3cb450d86ef14f2 0x39f41a582ef112a) (w 0x21bc31888c7103e 0x1a406888250736 0x21be0a68cae904b 0x39f60f48b57142a)) (q (w 0x1f0c50589c310dd 0x21fc7ae8ebd0522 0x22a42b688ad1cfa 0x151c3a58cae90df) (w 0xc1428181eb0f0e 0x226c034880b10de 0x227474388a5115e 0xc64432474b904a))) (q (q (w 0x1a406481e9142a 0x22b4279889b1152 0x22741828825115e 0x1d2c4128e87114a) (w 0x1a4064874b1ce6 0x1d2e412889b1096 0x1d2a437c0f71df1 0x3d5c457474b9dce)) (q (w 0x1d2e412874b0be2 0x3d2c24580f71eb5 0x257c4e18f43114a 0xbbc7ae87b90f86) (w 0x1a42b680cb019e 0x1d2c1cd88af1136 0x2192739c825115a 0x39f6279834b0d4a)))) (q (q (q (w 0x3d2c53989ad0fd5 0x1f0c4e18e7d114a 0x202c1a582ef1eba 0x3242b688ad1ce6) (w 0x2094457889b00d2 0x1d2e5c4874b0736 0x13cc31f846f150d 0x13cc643891c904b)) (q (w 0x1d0c52d8c4b103e 0x3e431888dd025a 0x312a096c0d10192 0x17dc31b49ad81f2) (w 0xd943a28d871836 0x17dc42488a48bef 0x314a2fbc8ad0192 0x22943a2c4e51a2a))) (q (q (w 0xb5c3a18a5b135a 0x22742fb836501f2 0x1d2c034812d115e 0xd2c3528a90825b) (w 0x1b3474545f789e6 0x1b3628180f90cce 0x1b446a180370241 0x34dc37786cd06e2)) (q (w 0x140c168800301f2 0x15b40fe85f7123a 0xb44318881f0602 0x34c068874b025a) (w 0x1eca2fbc069019a 0x3b040e584711306 0x1b36368855f0902 0x122a424cd370f71))))) (q (q (q (q (w 0x18dc36684cb0a82 0x3b844528f4b1092 0xe6c07c80c9115a 0x17dc45783010f2e) (w 0x1a43a582d1025a 0x20340f58816825b 0xc0677b88c483d7 0x1a42a0c0c918e9)) (q (w 0x140c44845f7825a 0x132c279881703d6 0x1a40688aa30bee 0xafc10941eb825a) (w 0x7ac7a0812c857f 0x17de25789b283d7 0x1502366c2f11179 0x2a8c068881709e6))) (q (q (w 0x306a2a0c069025a 0x1d2e2818d871576 0x203c3cbc4f318e9 0x224637781209093) (w 0x150460c8bd51091 0x1a4068812d0192 0x120a0f5c1eb01f2 0x202c27986351326)) (q (w 0xc742e545418192 0x212647482910652 0x172c24580f710c1 0x1e1c194831d12be) (w 0x120c265854317ee 0x1a7c43f889d0522 0x15044c98a6705e6 0x140c44f88a90c6a)))) (q (q (q (w 0x15060648aa3114a 0x227469b87870e95 0x150444d8a670d3e 0x2f322a0caa3114a) (w 0xe941d0874b86be 0x22b44c989b29307 0x1a409686350a82 0x18c44a2412d83d6)) (q (w 0x1506318893c83d7 0x2a1e31e8e851ccd 0x399a54cc2651531 0x18f4279886d1dca) (w 0x7ae09681ea9837 0x351a629c0f31c81 0x345600188811b4e 0x44255bc0f9156d))) (q (q (w 0xcfc0b8816f02f2 0x19e42f1807d05ce 0x161c1ea83bb0fce 0x11c423789bf198e) (w 0x7a4676862b0c4e 0xc1443a8c1b09e6 0x31f431880c9090a 0x1f60f580691d26)) (q (w 0x33cc57e85bd0461 0x19e42f187e7067e 0x189c2378a97198e 0x2a1c31e8ced0c56) (w 0x44607c80c910ea 0x4846a3803912b5 0x1d0c377829114b6 0x30fc73d8ca91e3a)))))))) (q (q (q (q (q (q (q (w 0x44441f850506c6 0x237403e88c701f2 0x31f431888f9127a 0x33406981eb1d26) (w 0x10f203ecebb00d2 0x44604683cd08a2 0x151c69f80391d49 0x256c286877b0242)) (q (w 0x25220b7c0f30a0a 0x20fc65483190ea2 0xd6433088dd118e 0x13cc63e8c1b150e) (w 0x207c31e868b108a 0x4b43188875128a 0x1f603e806901a2 0x5e63ad871b057d))) (q (q (w 0x1f406887971045 0x7a609680690192 0x299a0f5cc030241 0x1f40f482bf8d12) (w 0x7a627284e880fb 0x13a66648c671b7d 0x16dc2decd3b0ac5 0x22cc03480c909d2)) (q (w 0x1faa034c07d025a 0x276c1ac822f0222 0x36fc2f085310d0e 0x1a426584dd09de) (w 0x22940b9863d115a 0x212c09688b303d2 0x13bc6df411180fa 0x32b4294853103d3)))) (q (q (q (w 0x1a2c4228ccf1862 0x22cc088863d1096 0x390a088c07d025a 0x3a1c45280690996) (w 0x1a603e81111056 0x5aa088c4dd03d1 0xa44063416b830e 0x8be26989e683d3)) (q (w 0x1fa2274c46f1935 0x29a2f0c291052a 0x3a744524087810e 0x84c38c82c0814f) (w 0x16b44e4847e8e33 0x2116237847a8f2f 0x3446ac49bf89ba 0x196c45b85349393))) (q (q (w 0x1774557868509ba 0x276e06889748a6b 0xa9c29a4a8781f2 0xce44258b1d12aa) (w 0x121429e83450692 0x3ad2153c63d1606 0x185229ac8b3068a 0x23642d685dd0e0a)) (q (w 0x185a60dcc2f09ba 0x268c2d68c1b04d6 0x227452485dd0c96 0x18f458188db10a6) (w 0x14a470c49a391b6 0xce44258dbf0462 0xe1c67883450692 0x24ba60dcc2f19d6))))) (q (q (q (q (w 0x26a426e84ef1d36 0x306e1c38c1b115a 0x1fca618c0f914f1 0x25542cf4ccf92c2) (w 0x91c30d459f8692 0x344a123c42d0b6a 0x39424040b38166 0x4c005800f077a)) (q (w 0x32b22dac5b70806 0x48a675c63d072a 0x13cc67147338e66 0x33b6311847a99c7) (w 0x1202287c50f1391 0x29024e4c5691b1a 0x91e2ed8ca1048e 0x32862f883451d8d))) (q (q (w 0x1fda689c5311c31 0x9f4147861b08ae 0x356622783ee88af 0x361e26e84ef1231) (w 0x31615480c51639 0x378a154c38516e9 0x3a6c3258d870c62 0x234c49088631d32)) (q (w 0x2dd631888ac870b 0x32126f1c1d30d9d 0x31f458385b508de 0x2dd2720c4e51352) (w 0x39ce272863f09da 0xd1431086231391 0x16dc646865d0692 0x27262728e73125e)))) (q (q (q (w 0x323627284ed1ebd 0x212a154c5e70551 0x26a41548b1d0c62 0x50a154c4e513ae) (w 0x24c0c18181017e 0x20f40c885210706 0x2c7440e88ad0a1e 0xd241a583450672)) (q (w 0x16320a1c87107fe 0x7c62f281f107b6 0x2a424ebc2e91189 0x50e27289410286) (w 0x1552548c3451ebd 0x39f62558e73889a 0x201a743c0b701c9 0x2b9a403cb070a3e))) (q (q (w 0x255e27285b512ae 0x3c201c4030779 0x1b0451286231dde 0x255e272895715ce) (w 0x2c1e1b18ef51d21 0x72c3778e530b15 0x394e07c8a950242 0xa9a745c0910879)) (q (w 0x344c76b42a79836 0x14a45e24e9399e2 0x352e1518d4a9d3b 0xe8a752c4d30a91) (w 0x352c1b08ebb84fe 0x3b1e0678d9e9a97 0x268a153c5f1054d 0x268e15e82a70be2)))))) (q (q (q (q (q (w 0x1242763cec717d5 0x257c4e18a791e66 0x1f143dc87c30df2 0x2242248c0f90a06) (w 0x8163688d37040a 0x18f46788d1317e1 0x38547a38e9c97e3 0x21fc4148c2f17e2)) (q (w 0xa8a689c8471132 0xa3c5fd8a0b1b5e 0x1f143ad8729170a 0xf026d7c7b9141a) (w 0x15d4131842719b6 0x3fc33882d514a6 0x3fe2818c4b06ca 0x2e144f383290515))) (q (q (w 0x257c4bf80fe84c7 0x80c52140ff92c2 0x35f407f87b90c6e 0x98a07fc50306ca) (w 0x151c69f86ed175e 0x1f143e1875b1386 0x80e281897f1742 0x109e4308f351b29)) (q (w 0xa9a521c3691d75 0x336e44188990c62 0x278c6cac34518d1 0x30ac7588eae9d3b) (w 0x16b4318887f068a 0x140c74e84cb108e 0x22ca66dc88319b6 0xa9e318889d054e)))) (q (q (q (w 0xaf44d1853511c1 0x10fc30a42a7854e 0x19ac2e085470a6b 0x25fc15385030b5a) (w 0x18dc3e189c30f72 0x2ac1288024854f 0xd1463888a684a3 0x3b3c3188eb50b5a)) (q (w 0xa9e66d82a70b26 0x268e59482cd0901 0x188c55785ad1166 0x186a66dc9e312e6) (w 0x1f0c13e89c319a2 0x21fa74ec6371416 0x25cc31185ad1346 0x3a72757c63113c6))) (q (q (w 0x1ee44bf866b0b82 0x2e2445385930c6e 0x140c4f183190b5a 0x268c757863119b6) (w 0x16b44b989e30c46 0x2204667878699b7 0x344c7a382470ef6 0x344e26588471132)) (q (w 0x228413e8359116d 0x176c45385931416 0x16b44598dbf1712 0xefc2b148b78632) (w 0x16b4007800b0026 0x176c43e8a489d3b 0x29d430d4eaf8bbe 0x282c3e1827d1386))))) (q (q (q (q (w 0x162c792461b8c6e 0x9ac134842b0e0a 0x3b2430b86151492 0x22dc74e8eaf0c36) (w 0x13bc26e84cb0b5a 0x336c3188d130632 0x270c29a854884d3 0x3c92135c6370f86)) (q (w 0x8c42ef826b1da6 0x24ec45985690386 0xc444e7862110fa 0x132c2d682691606) (w 0x18c466d84ef09ba 0x132c18c880484d3 0xa9c66d82691d66 0x328405342698b5a))) (q (q (w 0x20da053c2690c6a 0x22f418c8bf11c0a 0x361c7b58863048e 0x16b42f88deb139e) (w 0x9ae13480a711a6 0x188c31889a31149 0xa9e13485ad12e6 0x3dac52485df1da1)) (q (w 0x218c2d682a71b0e 0x175c76842a784d2 0xdf417345359e3e 0xe8c1ac8365117a) (w 0x2b7c10688370396 0x1d6c38d897f08ae 0x8c43e287b90bbe 0x6bc0e381c30c6e)))) (q (q (q (w 0x14d431888a50ad2 0x278c31086251b0e 0x24841538b030622 0x222c05388d304d6) (w 0x29e2d6826910c6 0x2a8408e80cf1735 0xe54417426981f2 0x9ae27c85050d0a)) (q (w 0x2c744aa85e70d09 0x9ac2a142a78692 0x25b441643118bce 0x2fac07c87ec88af) (w 0x25b44614535823a 0x14d404c818d0766 0x19843208e6f08ae 0xd6c440445785d2))) (q (q (w 0xa342218b8d13ce 0x223c44988991052 0x1ca229ac25b110a 0xe9447485f90a16) (w 0x185e13286008bbf 0x1ca230dc79f13ce 0x1c1669f88490dda 0x302419987131679)) (q (w 0x220a402c03d1572 0xd145ba48499b2a 0x39ba45bc0a711b6 0x120441588c38192) (w 0x36fc128846f031a 0xa9455985e70542 0xce474c8c57163a 0x18c444e884b0fd6))))))) (q (q (q (q (q (q (w 0x151c223843f028e 0x165431b87c31386 0x23624b9c97d0b6e 0x3a6a00ac01518fa) (w 0x18c472b49a39bba 0x124c240497392e6 0x268c71782c9171e 0x22d470f8ddd1bb6)) (q (w 0x2fe45d184cf04d2 0x25f42db8973068a 0x1be4325863d10da 0x110469f85430f8a) (w 0x3b543e189c30a8e 0x165431b87b912be 0x25ce54888e08927 0x63412844938926))) (q (q (w 0x121c68149a3854a 0x18c47a549e39bf6 0x17040e989e29523 0x8c4742826b11aa) (w 0xcf44298df5105e 0x28344368a91068a 0x13e42ca86370f72 0x395a135c9730a0a)) (q (w 0x9ac249433d97f2 0x9ae0538849116e 0xd1442582a71b7d 0x23641888a48854f) (w 0x18c41538853113a 0x1f0c4e1854309f2 0x268a153c5950c6e 0x24ec4008339011a)))) (q (q (q (w 0xa9c470887d193e 0x150c2a4843f088e 0x121431b87c31386 0x13cc26e84ef0b2a) (w 0x212445b826b0996 0x4c1df8de084d7 0x13bc26e800f0016 0x266c74d8f46854f)) (q (w 0x211c44188991d32 0x236c60d8eb88623 0x9ac053848510e2 0x209c75c43398c62) (w 0x13e42828b49090a 0x18dc3e189c30a86 0x165431e86610996 0x124e13583110672))) (q (q (w 0x13e42828b2b105d 0x18dc3e189c30a86 0x132c2498853113a 0x1654318863d0cc2) (w 0xce613583110672 0x198431188c30901 0x124e28285430996 0x25045868c5b1001)) (q (w 0x209c0c68902904f 0x19942d185b90706 0x32c35f48b790fa 0x232c4b68aa1019e) (w 0x13ec221876b05d2 0x132c2a185490a02 0x1ec42498843116e 0x1f0c3e086f91386))))) (q (q (q (q (w 0x240449c86370f8a 0x22cc43988231282 0x238475b83110c62 0x9ae053826b0672) (w 0x31242db81c91651 0x20ac045818d04a2 0x10fc3f5829d19ee 0x150c2a38a730996)) (q (w 0x1ee43e1895f1386 0x212c75e8b1d0c6e 0xd2c2818631115a 0x29c13583450692) (w 0x39bc067816e8623 0x23540f788ec82df 0x9a452488b515c6 0x18c419e889d0dda))) (q (q (w 0x150c2a38d3f0882 0x1f0c37c897f1386 0x192c31b87c50f72 0x235c42988cd0a06) (w 0x212418888db0b2a 0x3452134c26b014e 0x25b46bc8a730036 0x1be44af89c30242)) (q (w 0x1f143dc87c30e42 0xc4607c82d10a06 0x296c3ee85f5143d 0x3e418886370916) (w 0x3b2c188c5031126 0xd26318887f0673 0x24b447a849113ad 0x81607c82048923)))) (q (q (q (w 0x7cc3b745f58a06 0x18dc2fa89d69093 0x22b4439881d0922 0x29c13583490c62) (w 0x32473788388923 0x219c4818481031a 0x17d633086230ff2 0x1a424080c908ad)) (q (w 0x2b8c33783590bea 0x29cc26586610c46 0x1be44bf89c30a86 0x18dc3e287b90f86) (w 0x29c1a484910b2a 0xd26134826b0a06 0x3a5222bcced0cc1 0x1704662449180aa))) (q (q (w 0x2b8c33588d911aa 0x198479585b70c7e 0x270c2a184cb0cca 0x18dc3dc87c312fe) (w 0x220c46d85950a06 0x29c13582690692 0x24bc1ac8e9a84d3 0x132c26e84ef14c2)) (q (w 0x29445b983a484d7 0x1f143dc875b0df2 0x178c54b434981f2 0x18dc7908ebf0abe) (w 0x319a1a4c0f90692 0xe2c7758e2d0592 0x2dd45248349118a 0x1214436897d0b6e)))))) (q (q (q (q (q (w 0xc644a0889310e2 0x250413580a704d2 0x9ae05382690632 0x3c841a4c1d31a05) (w 0x3a1434289250b82 0x3e45ba8a49072a 0x14146f7883d118a 0x21c44a0826b09f2)) (q (w 0x1ca2135c0a71126 0x270c69f86ed175e 0x36a43dc87c312fe 0x282c4508637050e) (w 0xb1c2b345f58a06 0x17d47908ebf0abe 0x18c44568873103a 0x224c49688f50632))) (q (q (w 0x9ae13480a704d6 0x178c340826f0b0d 0x21b67908ebf0abe 0x132c69d8f691c29) (w 0xb2416388290a52 0x150c0b78e9b1266 0x1f0c37c895f1386 0x18dc1ac87c50f72)) (q (w 0x2924404886d1142 0xc643258c6910e6 0x18f44478847110a 0x279c4e18ea482df) (w 0xa3429a835b0f86 0x21b450588a10c6e 0x21cc524880904ae 0x20a45c6888118d2)))) (q (q (q (w 0x13e428084fb0a0a 0x223c44c863d02de 0x9a40538885108e 0x282a0b7c26b0632) (w 0x31a429ac2910b2a 0x1bb41468d9890db 0x270c1d28ba10a8e 0x1ee43e1875b12fe)) (q (w 0x7bc50a48b78f8a 0x22dc31b8f211d7e 0x202412b83111102 0x140c43688731492) (w 0x2214423888f02de 0xc6413480a70a6a 0x2cac5ba416f84d6 0x1dec2a1883d09f2))) (q (q (w 0x21c431b87c31386 0x250431e86610996 0x3c846648ebe84d7 0x16dc26e892f04d6) (w 0x250431e89cf0cc2 0x2074439830484d7 0xe6c31a8a430406 0x9ac449892d11ea)) (q (w 0x1f143ad80a702de 0x21b613486370f72 0x18fc57b85e5125d 0x22de4388661168e) (w 0x32bc567884916ad 0x3ab445b84cb0ca6 0x295407f88c500d2 0x157c2b18d09049e))))) (q (q (q (q (w 0x9ac4368f211d7e 0x5bc13480a71126 0x33c0658d1481ff 0x220407c896d0242) (w 0x20244148531171a 0x132c2798f470ef6 0x226431e866119ba 0x270c3e286f90e42)) (q (w 0x18dc3e087b10f86 0x18045b1854284d7 0x273c33085a30996 0x110c30d46538c7a) (w 0x150c2a4850109f6 0x99411248498996 0x168c064860112da 0xca4424866510ca))) (q (q (w 0xc1c3a386f90c96 0x194c29a84931202 0x1f143ad83a306b2 0x270c3e087b10522) (w 0x3d7a249c6370f86 0x194c249882310e6 0x1f143ad83a306b2 0x1ec414887c31386)) (q (w 0x9a413586370f82 0x3d1a135c0ff02de 0x3afc330855f198e 0x165475b8f210c7a) (w 0x3fc0b780a704d6 0x202479d82a284d7 0x177c71b887315c6 0x18c422085f310fe)))) (q (q (q (w 0x223c4428d3f0a8e 0x25fc4af87c50eb6 0x270c3e087b10f72 0x124e28186370f86) (w 0x18fc63b81f11c29 0x211c3308865168e 0x2c0461541f18abe 0x7c42658f47079a)) (q (w 0x2954281863110fe 0x157c2b18d09049e 0x7c62498f211d7e 0x3bf424588050911) (w 0xd9422085f30e0a 0x14d45218d7d0a8e 0x1c6c3ad82910c96 0x1ec43e189c30f8a))) (q (q (w 0x2e844af8f610f82 0x18dc3dc897f173e 0x9ac0f885030b2a 0x29c134816f01fe) (w 0x205c4398f6a81ff 0x3fc1a28f6a82df 0xc647918a0a83e3 0x246c0f888d30522)) (q (w 0x7c607f888b014e 0x834385801d036d 0x171c0e98d710e4e 0x17044fb868084d3) (w 0x1f043ad87b10c02 0x9ae148863d0f8a 0x18da249c3cf07d9 0x3c8c445838504d6))))))))) (q (q (q (q (q (q (q (q (w 0x273c2d180a71236 0x9ae07f81f11242 0xe160c689a50241 0x123a1a4c5c30691) (w 0x157c07c82d90f2a 0x177c3348ca88bbf 0x1c842d186010b82 0x1ec43dc895f0f8a)) (q (w 0xd2448a86370f82 0xa743fb45df81f2 0xe0c118805f0766 0x15a40d781c30426) (w 0x157c2ef865f0c82 0x20dc1c28349122a 0x1be443180f919f2 0x1ee44af87c50e36))) (q (q (w 0x234c4528dfd0c6e 0xe1473583b28bbf 0x1c8407c8cf9106e 0x1ee44af87c50df2) (w 0x177c13e8dfd0c6e 0x246c791888b0c62 0x234c13581f1014e 0x3ce4213438581fe)) (q (w 0xe9430082a30cd2 0x257c3d883a31486 0x1ee43e0875b0df2 0x239c2d186370f8a) (w 0x2c821d9c291122e 0x1c6c5e345df86ca 0x20dc3e2838906fa 0x177c45e8aff0c6e)))) (q (q (q (w 0x15a40d781c3038e 0xecc32f86210c4a 0x3c8c4318631114a 0xe14148826b03e2) (w 0x3fc44580a71236 0x381a053c0ff02de 0x3fe1d283a1051a 0x5be5058db50745)) (q (w 0x80c1b48b7f0745 0x17c43458899159a 0x1d6c4478885090a 0x7c63dc897f0f8a) (w 0xc641518a990cc5 0x542135ca0b0746 0x1be406781230032 0x110c4ee437d8e06))) (q (q (w 0x282c13583190e52 0x5541be8074870b 0x110c75241558616 0x2d9c58887628767) (w 0x7b46ea45df830e 0x9243b182ad00ca 0x282c18c8cf31eca 0x220456985df04fa)) (q (w 0xf0c07380f9030e 0x1434244848b1052 0x151c21f84410f02 0x22143258d3f0a86) (w 0x224c40484f3111e 0x18d41cd86b50c7a 0x135a156c53d014e 0x3b1c5c244d78e4a))))) (q (q (q (q (w 0x151c5d783f71896 0x177e28186ed1a7e 0x1746cf45f3974a 0x17ce49685f28c4b) (w 0x29aa320c05d15e5 0x25fc5d7465380ba 0x1f0c4e187b90cd3 0x1c965cf89388e0b)) (q (w 0x2f6a3cac7471259 0x25fc4e18a430dda 0x1f0c38283290eb6 0x18dc2fa87c50f72) (w 0x1bcc2ef45f58a06 0x1d443aa895f12fe 0x35f41af836904c6 0x1bb42a38b85051e))) (q (q (w 0x367c3d542638a06 0x1904335848b0b9e 0x1be44af897f1486 0x98c3c987870eb6) (w 0x98e2fa85930a06 0x107c3ec877914a5 0xda62818547175e 0x1e1c4af897f1b71)) (q (w 0xe921b4c50306d2 0x29ec2e7c329050e 0x25fc3de86370b26 0x1e4c3c3878b0eb6) (w 0xfce1f985031a7e 0x1d6c26584cf0709 0x1ec43e189c30f8a 0x1a21c2c6370f82)))) (q (q (q (w 0x22046d0888d05d2 0x226431b87b90622 0x224c242868f159a 0x14f405388830d46) (w 0x3afc19c80688623 0x1a3c44c83111e42 0x14f405388830d46 0xfac0d784908623)) (q (w 0x17041e18a570c32 0x177c3c0850b0912 0x1c142a18547087e 0x2e745d288d70a06) (w 0x192c2f886a30b5a 0x1be4188853d014e 0x25fc4af87c50e36 0x18dc3e189c30f72))) (q (q (w 0x122c01e875c8673 0x177e6d284918912 0x1d7646b868f1271 0x3b43208d490921) (w 0x18c4244848b1bca 0x257c3e286f90c96 0x150c26784cb0f72 0x124631b87c31386)) (q (w 0x11042488b9f0bbd 0x150c2a385f3099e 0x1f1437c864b1daa 0x270c3dc897f12be) (w 0x34a2248c6370f86 0x48406580591b6e 0x257c6cf848d023a 0x1f1437c86410f72)))))) (q (q (q (q (q (w 0x23322f9c3f70bbf 0x17cc00189011b7a 0x140c28084fb0eba 0x124631b849109f2) (w 0x2b40bd81330549 0x24ec3b6809100ca 0x210c59f8f651582 0x3e41a58b6f09ea)) (q (w 0x208c43e880101e6 0x285a099c0e70d1e 0x22d4298808d0fc2 0x3cc07c88d9105e) (w 0x1ad43f7880f09ea 0x12cc24580e70266 0x1d7422084470f02 0x14f431a864b174a))) (q (q (w 0x1de621f84cb1daa 0x3e45cc82e916e9 0x2d0c1f548058c96 0x842424cd09035e) (w 0x3e46cf81e100ba 0x30241e087130eca 0xf44028ae30bf2 0x142c244848b04ca)) (q (w 0x1c1435a87811312 0x151c3bc8667173e 0x18d43258ed50a86 0x25fc4af87c50e36) (w 0x18dc3e189c30f72 0x29c18883390922 0xa740b547058a7a 0x23403280c9015a)))) (q (q (q (w 0x4cc49d876d023a 0x200421f84f51eca 0x2b0426b8e710a92 0x13cc1a588250312) (w 0x208c64f887d1202 0x1be4242864b0d1e 0x13e43e189c30f8a 0x4ce27d85010a06)) (q (w 0x5ac056826d1635 0x123406480550786 0x1f1437c811d0242 0x1d9604687b912be) (w 0x3e40c186791be5 0x2364046876501ce 0x1fbc3f0843f09ea 0x13cc4128e710a92))) (q (q (w 0x1ad4407882f09ae 0x1d7409988cd10a6 0x140427d8505174a 0x124438284f90a06) (w 0x29c31a864b0672 0x1f0c4e183110a7a 0xf3c58d41338c6e 0x2db4560893b0eda)) (q (w 0x209c1a5882516de 0x12143478823193e 0xce6282850309f2 0x54248c4510ec9) (w 0x37cc41287e101f2 0x1ad4407882f0fde 0xa4c2e0833910a6 0x103430385ff04fa))))) (q (q (q (q (w 0x110c1d985490996 0x140c2828ba50be2 0x4cc2028d3f09f2 0x1f0c3e089c30f62) (w 0x29c31a864b0c6e 0x3b3200ac3110a7a 0x81446241338d46 0x236c75f806905d2)) (q (w 0x164c5d285030266 0x192c18880150b2a 0x24ea00ac53d014e 0x229a099c45d08a2) (w 0x189c2b442058c62 0xce62818da08623 0x150a1e4c1cf0791 0x185a33cc4fb099e))) (q (q (w 0xc7439686178f3e 0x27d422083a30652 0x1f143ad82910a6a 0x34fc2a387c10f62) (w 0x1c1631b87c31386 0x185e19486170545 0xfdc5c38d9f14f1 0x19046c9875d925a)) (q (w 0x19e43e286f91126 0x257c76a8d3f0a8e 0x18dc3e189c30f72 0x24ac2128dae8ecb) (w 0x1c942b185f50abe 0x1d9434585ad03e2 0x29c2a38d3f1daa 0x25fc506895f0a7a)))) (q (q (q (w 0x1f0c4e186790f72 0x17ca212c0150c6e 0x121c76e45f58a02 0xf242bd47658786) (w 0x177c3d587650aee 0x17d42698549087e 0x24e42b1855f1256 0x1a2c2d681f11202)) (q (w 0x1ee450687c50df2 0x140c3e189c30cf2 0x17ca0f8c6370a02 0xf2631b892d11ea) (w 0x15f445681cb1b81 0x39c51d85c10c62 0x1d9464b848d118a 0x13e43dc8a0d12be))) (q (q (w 0x1ad431e8505107a 0x1f1437c86350736 0xf242698549087e 0x14f405381f11126) (w 0x5433c84250a02 0x17ce31b87c31386 0x347a2fac2af164d 0x24bc118865508de)) (q (w 0x337c66381c30ac6 0x24942af8d0900d2 0x18f41e484050be6 0x1ad44498871107a) (w 0x13e4280850503e2 0x14f40538635084a 0x1f0c4e186790736 0x2e6a0f8c0150c6e))))))) (q (q (q (q (q (q (w 0x474090848f0072 0x2284185837d1b3e 0xa1414682a313ce 0x223c4fa872904d6) (w 0x1f1437c875b0c96 0xecc33c87c10f62 0x132c3dc895f1daa 0x270c2a384410a86)) (q (w 0x1c12135c6370f86 0x192c76a826b0f2a 0x1f043d887b912be 0x18dc3e189c30cf2) (w 0x3fc440426b8be2 0x17041428a3b0546 0x192c2a48aeb070a 0x1f043d887c50eb6))) (q (q (w 0x221444787290c7a 0x18dc3e189c30766 0x279c0aa88a086fb 0x1c0c142828d0546) (w 0x1ba437087290f8a 0x18dc3e189c30766 0x282c30b83a282ab 0x1ca41be853f02aa)) (q (w 0x192c442888f1052 0x33741d987c50eb6 0x1ec43e189c30c7a 0xdf627c86370f82) (w 0x15dc2c1884911d5 0xabc07385c116d6 0x227c418848d1476 0x10fc30d83b90006)))) (q (q (q (w 0xc64194831d13ba 0xa4429a81e90746 0x1404282837d0f2a 0x1ad431e826b09f2) (w 0x19e40f885f10766 0x14f405386350c96 0x1c6c3ad80150736 0x1ee4506895f0f8a)) (q (w 0x1f043d887c31386 0x86417341e98c6e 0x18641f586290abe 0x170407383c30ac6) (w 0x142c245848906b2 0x26b43c088811312 0x1a2c2d6889906d2 0x29c325888f1126))) (q (q (w 0x257c76a897f0a7a 0x1545c041f1887e 0xf0c2b183eb1a76 0x1f1437c85ad0912) (w 0x150c26587b912be 0x1f0c4e18547087e 0x2c5c1d242198c6e 0x106c679807b0632)) (q (w 0x32fc72d892f0b6e 0x122c41e80f9118a 0x364c3c084b30a1a 0x2074438892d0c7a) (w 0x192c0f882190d6a 0xe6c29e80a70c6a 0x34fc0f487c50eb6 0x132c3dc895f1daa))))) (q (q (q (q (w 0x151c21f80150a86 0x7c631b87c31386 0x257c00a82ad0fd1 0x111c2f881e90f72) (w 0x1f0c4e1854703e2 0x8401142198c6e 0xedc11f823b00ba 0x1d243af86d30d7a)) (q (w 0x143407680f906ea 0x168c01e860104ca 0xc1c331848b0912 0x14d41d187810632) (w 0x18f410c82910e8e 0x17c422086b50cce 0x34fc76a84cb03e2 0x18d432585430a8e))) (q (q (w 0x541cd853d014e 0x257c3e2871b0eb6 0x1ec43e189c30f72 0x8e0f486370f82) (w 0x3e40c183931101 0x3854046849101ce 0x13cc423863709ea 0x1fa40c384f9104a)) (q (w 0x18f4345889319ba 0x121456688091052 0x270c00a853d014e 0x18dc3e087b10f86) (w 0xf6011850503d2 0x38418c82c11bd1 0x188469d8cf30192 0x13cc52b8563035e)))) (q (q (q (w 0x192c34585ad1046 0x140c31b87c50daa 0xa3c0108bea83e3 0x1dcc2a4844b0eba) (w 0x24b447a86e909ae 0x1fec0c384908433 0x21c43e286f914f2 0x231472d8cbe847f)) (q (w 0x1014497823f01f2 0x18f427988250432 0x1ad440e8871107a 0x14f431a864b03e2) (w 0x1f1438d86f90736 0x13e431b87c31386 0x7c628284fb0a02 0x83430081d31931))) (q (q (w 0x9043a687a906ea 0x27d439482230476 0x86622183070c36 0x33cc07385b914ed) (w 0x20c43f88a71091a 0xee400188591022 0x18f44ee8cdd0432 0x14d435a83a30632)) (q (w 0x7c42f882910e8e 0x140427d8505007a 0x7a401184f90a06 0x14f405386350c96) (w 0x1c6c3ad80150736 0x270c3dc895f0f8a 0x18dc3e087b10f86 0x1204265856e8047)))))) (q (q (q (q (q (w 0x189c2af888d0596 0x18c443f8a570ac6 0x29c34580231132 0x98a01ec5ad0a7a) (w 0x206449183f306d2 0x158c2af8f2511d6 0x8c00a803d0b26 0x14f4053868b0be2)) (q (w 0xd4c0e4403d8b5a 0x34ec67980df01c2 0x13cc52b85630c42 0x120201ec5ad007a) (w 0xef20f4c62d058a 0x11c40f8c46f001e 0x331c756865503d2 0x34240348a550ac6))) (q (q (w 0x1ad475f863d0abe 0x29c31a803d1e42 0x3b2400a839b0a7a 0x31c4792403d8046) (w 0x7c210cc68b0b5a 0xe3415883170272 0x70c32a823103d2 0x29542b18cc7038e)) (q (w 0x337c2af80691492 0x3c9c75f8d090c7a 0x141410c8f210d6a 0x3b2401e84f90a06) (w 0x18d400a839b0046 0x27d200ac53d014e 0x8e2a38543099e 0x396201ec5c30a15)))) (q (q (q (w 0x1ca407f82a306c2 0x50635181408273 0x7c646282eb1159 0x1afa07dc0fb1b59) (w 0xa8c07f4219806e 0x15246228a0a8447 0x1a2c58184cb0632 0x8ee2d6863d155e)) (q (w 0x18da11fc68f17c9 0x8ee11d8263989a 0x328a135c3b30271 0x103426b42ad81f2) (w 0x33436342c58bfe 0xbd4454431781a6 0x133c5cd435391ae 0x150c69f848f083e))) (q (q (w 0x111475243758a8e 0x1b6c03083751aba 0x6c06586bf0d7a 0xbd463e880a86eb) (w 0x22742798a0686fb 0xdd419e837d101e 0x4840648da706a6 0xc0fe864b023a)) (q (w 0x257c4e180f905a2 0x1ee43e187210df2 0x5431886370f8a 0xd4e1a88a06867b) (w 0x26c505437d81c2 0x150c0028d47029a 0xb440018d790a8e 0x1f0c4e187b912be))))) (q (q (q (q (w 0x24b21c6c01b0c6e 0x7f432583750476 0x270c3dc895f002a 0x1f1437c81210f86) (w 0x1a2c43943b78c6e 0xf26415883d1006 0xfce4258e671015 0xfcc43989ff0b65)) (q (w 0x18f43458e1919e2 0x1036279835287e7 0xf241f988ad103a 0xedc0028b3906b2) (w 0x6c0648ccf0006 0x1c846d3838d09f2 0x1be408e81210f72 0x18c407c86370f8a))) (q (q (w 0x540fe833d05a2 0x6c0658d46876f 0x27d414689dc8793 0x18436d86df0da6) (w 0x20ac41d880306a2 0xa646df43f383fa 0x13cc41281870922 0xa66425880b0fd6)) (q (w 0x1f0c4e182c50a91 0x28bc162c7c10f62 0xa64206881b162a 0x97c1ac835b07e6) (w 0xf240028c831672 0x140427d83b719ba 0x369c00d838d09f2 0x3e408e81210192)))) (q (q (q (w 0xc00a81fd0c96 0x1f1437c87210c7a 0x1f0c4e187b9199e 0xcf431b87c10f62) (w 0x1c4a12fc63105a2 0xa660ef83c10ec2 0xcf631b8cb70f71 0x208c31883531165)) (q (w 0x24e46d3837516aa 0x4744d681210192 0x1be44af89c301f2 0x1f143dc87c30e42) (w 0xb44001825f0c6e 0x540fe853d0c96 0x226c177889c84bf 0xd4e12f80150c62))) (q (q (w 0xdd6033806d0edd 0x1bc1c6cd7b07d5 0xf0603783ea876f 0x22b466e83b70fd5) (w 0x5431e8631155e 0x1ee44af87c10f62 0x150c2658547087e 0xd4c31b87c31386)) (q (w 0xf2653586c4876f 0x80c3948b7f02dd 0x25fc3e2875b0cf2 0x34fc3dc895f1daa) (w 0xda431b87c31386 0x263c14d8f0482df 0x1704456884b0c96 0x5bc40587810a16)))))))) (q (q (q (q (q (w 0x150c2658547087e 0x192c4bf83691136 0x270c69f8aff1056 0x1ee44af8ed50f86) (w 0x18c44598da30c6e 0x97c00a83b70e4a 0xd4c31b87b912fe 0x61c52f8cbe8407)) (q (w 0x1a410182048537 0x15dc31e8b148407 0xc48088310726 0xecc57543698772) (w 0x270c27d8501058a 0x18dc3e087b10f86 0x282c7198600858b 0x18dc3e087b102aa))) (q (q (w 0xa6a1dbc6e90f3a 0x1bc1db880b09e6 0xb1421f853f0886 0x17044568cdd0fd6) (w 0x2e3431e86870d16 0x22a4425882b0726 0xda4318889b1166 0x1f0450689c30f62)) (q (w 0xd4c31b87b90f86 0x13e412f80150c96 0x141427d85010a06 0x80e03482050406) (w 0xbac14dc2f51169 0x5412f82030476 0xd4c17588c486a7 0xd4e00a825f0406)))) (q (q (q (w 0x521dbc2eb1169 0x15f21f9c20305ea 0xa141f581dd0786 0x8c1c287150bf2) (w 0x150c3dc8a0d03fa 0x1bc2a38441087e 0x1f043d88cdd0fda 0x77631b87c31386)) (q (w 0x7741bec37d1019 0x150c26583530c7a 0x1ee44af848b01ee 0xedc31b87c31386) (w 0x54101825f07e6 0x77600a820305d6 0x540ee82eb1181 0x520eec20304be))) (q (q (w 0xa6e101825f0536 0xa6c00a82eb0405 0x232c0b7837c8537 0x270c2a184cb04be) (w 0x1ee44bf87250f86 0x80c0ee829b0c6e 0xbac4658ae3002a 0x77431b87b912fe)) (q (w 0x5be101825f002a 0xedc3478b3f1265 0xa6e17588ca83bb 0x8ec0eec4f903ba) (w 0x141400a82030a06 0x2c54162423b84be 0x20341ca81550a7e 0xc641a88a491416))))) (q (q (q (q (w 0x13ec28084f90c96 0x3374416884f1182 0x1f0c4e187c10f62 0x140c28281dd0c6e) (w 0x18f40b7823b118a 0x55600a820304be 0x203424383b31721 0xb3c06480e1023a)) (q (w 0x6fc0aa85670c52 0x7f4460823b118a 0x1ee450687c50df2 0x5bc31b87c31386) (w 0xbac00a825f0406 0x140c14d80150406 0x80c12f801502de 0x3d8427c836882ab))) (q (q (w 0x257c5068ed5164a 0x5560aa86370f72 0x97c00a8d0b117d 0x80c17581550406) (w 0x13746df4155802a 0x504062845b17de 0x192c425898f1d6a 0x5431886a30b1e)) (q (w 0x1a40aa8f3102aa 0x3167aa8069040a 0x384c6df830d1d35 0x37a458184f309ba) (w 0x18f43458c2f0c62 0xe6c00a864b0cce 0x22ca0a0c5f1018a 0x504318889b1956)))) (q (q (w 0x8142c78b75018a 0x52062c15500d2 0x10b45204141969e 0x2c0c1538e450bb6) (w 0x17c40df8d17155e 0x3120b7c68b0c7a 0xbd446a41418282 0x80e60c892a83bb)) (w 0x7742c782f511b5 0x3140aa80151a16 0x1dd8282 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1491011),(2,19949194611137382822494212),(5,119860593524869),(7,119860593524871),(9,119860593524883),(10,1139503072822435927),(16,10920940892388331790341),(17,1010265461698437987236542169117),(18,515044718053547161499015979150),(26,103374078517964623246032903),(29,1157564208629153856),(30,14093884491596093415511),(36,113260906021007),(38,1040455772025315463),(49,59848063818106017361830023),(52,139103724535895),(57,16174997711),(62,1139537711398051893),(64,547235087936270812604686991493),(67,62870046294216368882516103),(75,549707643026093256057979797638),(83,9445872499601592754263),(89,3468280650071825096723),(90,1878015339741216787),(97,999917878962176135),(98,9334872255393382015063),(99,4464580475936643088413),(107,968373436358566035),(125,14647106643980540108804),(126,436899747228737567),(127,122113314206249757130063927),(136,1139532215585505332),(137,117659959279767),(139,3449191),(141,170975534678024),(150,1139537711398379607),(153,1144034166146474110),(156,53171412006152339592386521244270780445),(158,15100780692),(159,8302034753247350726816),(160,9335137968870908502103),(161,5192925808548198142914549534031959),(162,120960775782547),(170,1139477233158332503),(173,77380661420840224095264902),(180,544759509646406076895413289100),(181,626464157218677831915835392145),(182,1004421478052577416),(183,1148557009375109289),(187,10551960984264655495182),(188,1072087508490764745174706987016),(208,51509735027119074660969475826635653124),(209,138554573168781),(210,77380624486822979638263982),(213,626461136084909589234153734276),(218,1315075283132653572),(219,1315079681447600132),(220,123709555359949),(221,139103388934313),(222,13208904641869636984870),(228,810742502202318980),(230,1396185707164590121),(234,10920940922624901677063),(236,13208377720715449131055),(238,9334872222956178300992),(239,10847144907794660253702),(240,10847144912193109417990),(241,59848285192545700758487175),(242,1040433780048076967),(244,9224389971330934939813),(245,436900846270332936),(248,1080956826818101300),(250,819750800968704134),(251,1035923583082487942),(252,1035927981128999046),(253,1035927981531652230),(257,628943056955173708860022513686),(268,14647012053542475210756),(273,1000352269977598010409148071965),(274,311992928758686608703401328670),(278,1121527164602957921),(279,17614238568165740544017971682778382365),(280,102266259734690),(282,11807303351597028188180),(287,9408979019154379514015),(291,633902378470253115977607078050),(296,515044718533180521813973803150),(302,13503521126143398363185),(304,68010268680583500598075549),(305,23690420328),(308,27039129639532290126366874156616943123035725332521),(309,479170744036687511012086748975743252226077),(312,837769598330101906),(325,1441187618913361937),(332,30830486412029407640477702),(336,131957436235919),(337,14905446628856040898589),(338,869296994543485073),(340,77380661434348273728495737),(342,1261055728110968861),(348,1139534964968611987),(349,1144052860663341242),(351,17114833145),(361,2398355982998929981462),(368,1337629569448730662),(384,75264487527891005329907766),(392,15839420580),(393,136903627784340),(394,136904097587350),(395,1842008535035191302),(408,307041168638452088749129302044),(409,307041168527758110209454997532),(410,869298644079460514),(411,869298643609600157),(412,15237582624166085664855),(414,544992735825420343),(415,1139514621251829917),(416,38387564223371075929227312),(419,9408979012006815711391),(420,38387564205356124442271766),(422,851279847053607069),(423,1148557009375109293),(430,2150098845719631791801134055735300),(439,1720444882952609823),(442,1080956829100482672),(443,869299743725289634),(448,9445881522746383933623),(449,869299742987010207),(452,860288145685758111),(453,1148522920622260386),(454,1540345430897573975),(456,4685968442362645954608),(459,5152281742740121736583994464714894),(460,1144019871287582878),(463,11806479219254303899693),(473,1585329197751574557),(474,14563614787),(477,896305396087570564),(478,950348591616016516),(479,124804368744580),(480,114362498228369),(484,122414069709929194960519174),(495,1035945575865442438),(506,1396185709312221239),(507,15053020595190753755202),(509,923326993851793540),(510,932334193106534532),(512,986377388634980484),(513,65894242622850078675615876),(528,188022327484495),(529,2251609936497483573855380341899308),(531,1002816060096910782022132408326),(532,13577312602189103489072),(536,139104060407996),(548,101553310987325458780332041),(553,77380144799408473029337248),(555,1153060607593480380),(560,16711868564),(569,1148538315999994054),(585,118761148448903),(602,269899643983874462136911577092),(608,2892073),(609,14496727187),(610,111225344864159681416273961),(611,8302025743848468381855),(614,1010265462141191375150966882370),(619,307041169708493860410606764060),(624,1139531116677685405),(628,137454457413810),(630,9335178524913699397813),(634,139101979517073),(638,119688342092277903713206338),(645,1720444884026613847),(646,188022595969055),(647,572004984988885021),(651,9445872497402972487837),(666,544997681681367081),(667,1144037465621446814),(669,1148557009912176828),(672,136355548889141),(674,1724931989905834064),(679,1720444884026400823),(686,1153045214430232721),(704,14496997523),(717,1135039063399170220),(718,631419243840446821342454792354),(719,9408979020801700765858),(720,1144045712428351662),(723,309519165997544756919495245870),(725,1639378441399271468),(730,76473302838228012242469020),(733,15168282797),(734,15839494292),(735,1144046262788087982),(741,8194407950801318875095517500932140),(743,1441187617906696221),(744,13503584176538181550126),(745,11437373174605322436639),(751,123626574292483463079862301),(752,756683909819277361),(756,1144046262788341966),(757,1080995317645164718),(758,1144046262788145326),(759,123709488226454),(762,9408979012556504359093),(763,16980582641),(765,12987016794579311231025),(786,15089828501748629823497),(800,153934379589637),(804,68009604521225754697244822),(809,153935184994309),(820,1860180168674123855),(825,4685968444013859700798),(853,869294794983014454),(860,1751936540138848260),(861,1135044007576961088),(863,1787965337157812228),(864,139102717714579),(865,1751958533056086060),(866,1823994134176776196),(867,1842008532686258180),(868,7748447747163028619411),(869,69824827285535),(870,1121519465470361654),(871,3837386685926659776550),(872,423386197419933718),(873,1769972931565568044),(874,3547445),(875,1860056471602651206),(878,14646894947307175854084),(882,3481873),(883,3547409),(885,3252501),(886,1585336894333083677),(889,3449113),(891,3514649),(892,3547417),(893,3318043),(894,3350811),(895,3416349),(896,3514653),(897,3547421),(899,3547423),(900,421971238626495623837783361260723659489286),(901,3252517),(904,3252519),(906,3350823),(908,257509664014224383754369138696),(909,3547433),(910,3481897),(912,3547447),(913,14499618272979467206722),(915,1783483730447679532),(916,14942340130748496445506),(917,1819512527466643500),(918,1842030525603495980),(921,270245117116448776),(924,2150190453584585897409895756611588),(925,8191075032088595030158),(927,11474446833129337110590),(930,16980517089),(933,122106193731489567728869417),(935,80273342496875),(941,3547457),(945,756685010740740136),(946,1261122251249082439),(947,864771401797632064),(948,1134987379439861884),(949,14610298737421724516418),(950,1143994578694602878),(951,1080944183911415920),(952,963850593599782998),(955,124258908332187),(957,1585320401323089951),(958,1139547059999326328),(960,2515281262251981717995589676318748),(961,12950091770787864870978),(962,819735405523927094),(967,3579082725450198777904),(968,1035908187637710950),(970,13577884568688433569833),(971,139104395919508),(972,3481959),(975,37480722203628425615786028),(979,1008886589873487968),(983,10957874945921974403120),(984,3481969),(985,810728206269186100),(987,657604719426961424),(990,3449209),(991,16175087821),(995,139103322177684),(996,1134992872366907445),(998,3121473),(999,16175079560),(1002,4685981960310971154480),(1003,1148548761762881695),(1010,1720497661725778023),(1011,1117012568181407864),(1017,1396163717603188767),(1027,77078356066366433256800320),(1033,127008090226895),(1042,1139532766213562525),(1049,711649014467035166),(1058,14765744344),(1062,1116968032187777040),(1064,139104932864216),(1066,9150242661430939549736),(1067,210560637919254),(1069,572004985794428959),(1070,972895730300788883),(1072,1823994134915096582),(1076,1153061708514320560),(1079,153937466695687),(1081,140754468380829),(1083,122113314269304002955452469),(1085,1396172513025007638),(1091,9187519004480523124904),(1096,27649032200),(1104,544992733879058492),(1109,1441187618913329169),(1116,8855473082259450224692),(1127,1144014365272825887),(1132,981897982156210240),(1138,810733703222796349),(1140,122113314269304002955452476),(1142,124830114095222515898785879),(1143,1135039063399170237),(1144,972891882010058885),(1145,34156139369260885760835601),(1147,115461677079162465094197310),(1149,1116972980930379896),(1151,1761428),(1153,5192923322692747408753945948192913),(1157,981902380337037398),(1164,1008926177124515936),(1175,1080983771162443888),(1179,84632998583164670072438792),(1181,1144034165945630846),(1188,1441187618913443871),(1189,1540287703919812687),(1190,8855473083358559150134),(1191,626473226892776309469433274421),(1192,2892057),(1193,1400689309610598431),(1194,1148524020670759074),(1195,77380587521267341637304500),(1196,436896997308620808),(1197,1540284404713701407),(1198,9408812373322977894598),(1199,3383639),(1200,3383607),(1201,2547993),(1202,154485544902678),(1203,34088551628820),(1204,3416445),(1205,131401304367238),(1206,153937466810388),(1207,1720444884228038718),(1208,824256599484973119),(1210,51682885156884),(1211,51682885156872),(1212,1787965339640979460),(1213,1148557009912316094),(1214,1153061709319864540),(1215,3383679),(1216,6936791021115222950025),(1217,122113314269300151913250857),(1218,572008835561537558),(1219,38387564223371075324862505),(1220,1720444883154198590),(1221,118761350144133),(1222,1148557009912430812),(1224,1157562001754161216),(1225,119309092192308),(1226,119309897498688),(1227,17114800321),(1228,2892061),(1229,1148557007965921468),(1230,5152286701149998147341654684778638),(1231,1157565308677881920),(1232,1157562001888608320),(1235,1148557009912299708),(1236,1148557007965921461),(1237,1589822351347335190),(1238,1540300898059345975),(1239,999919528296767638),(1240,140204713124056),(1241,139104932995288),(1242,9445881521098123124895),(1243,1157494381789249600),(1244,33249297426092078395867158),(1245,16980517090),(1246,436900847076171846),(1247,16980336856),(1248,127008761372838),(1249,3514721),(1250,2892097),(1251,3579091732649453518896),(1252,5192923328738557170508152452358256),(1253,9187491976835109216406),(1254,1148555905367113890),(1255,1153061709319864508),(1256,999917878961758343),(1257,115461566069896214288719937),(1258,38387564200831634563891248),(1260,292766964819157014),(1261,423386197285642262),(1262,61151627840759840220177423281523654704),(1263,116010557702276),(1264,34156213174255431560249392),(1266,226505905651792),(1267,262470492037476332793191841836),(1268,140204713058526),(1269,9408924976506190790818),(1270,21542125576),(1271,968383332164452484),(1272,1153060609002537124),(1273,139102919524562),(1274,123314603042287727034376258),(1276,17181909217),(1277,1121523315238158504),(1278,3416373),(1280,972895731106103431),(1281,572004985794330655),(1282,14765416596),(1284,972895730301034646),(1286,3383655),(1287,77075699505508196780597405),(1288,130306625085576),(1289,18135842811236782081998860),(1292,1445725306958438462),(1293,227055460081686),(1294,436900847076171798),(1296,391848905870377015),(1297,292766964349321224),(1298,120960775856261),(1299,139654889193525),(1300,118761014403220),(1301,1441221704109391903),(1302,6491007449612255085943938483675177),(1304,9482770505089715798069),(1305,15168315597),(1306,11437553339481809412137),(1307,188022327394323),(1308,1950120765420961833),(1309,9408965508355497320607),(1310,124259579658373),(1311,227055460081734),(1312,1153061709319880926),(1313,1441221704109383721),(1314,1148555359906676799),(1315,138554573078732),(1316,1139514621721690274),(1317,3449129),(1318,14093623317),(1319,1062275868309898563590751469634),(1320,227052842434582),(1322,16980394189),(1323,16980517028),(1324,120960775921797),(1325,3514711),(1326,1860056469454905366),(1328,3579091739246523301948),(1329,188572754493532),(1330,17181909207),(1331,2097401),(1332,3210048754887929675798),(1333,153935184723973),(1334,11806488226453558583337),(1335,9408965508355296051359),(1337,1585329197751713809),(1338,193528073035868),(1339,4503148070054836992469201363058833),(1340,153934379532305),(1342,14905446626656480772125),(1343,34156213156237184156172336),(1344,34156139369260889183748144),(1345,1157565308677881968),(1346,1157562001888608368),(1347,423386197420056605),(1348,9408830389920510238877),(1349,1860056469454905382),(1350,2398355979150169391121),(1351,154487894016080),(1353,11437445230550092947487),(1354,279253416017051656),(1357,19931512840),(1358,292768064666525718),(1359,1139534413736345732),(1360,153935319212039),(1361,16980582625),(1362,170435510198327),(1363,118761215795333),(1364,292768063391170577),(1365,292766964349321236),(1366,18791702550),(1367,140204713058524),(1368,572010485164728390),(1369,1153061709319880894),(1370,1121513960731312182),(1371,100066162040855),(1373,12987016795678822875185),(1374,123709958054038),(1375,138550679355445),(1377,62870636653085369849487502),(1378,9408965514403885097150),(1379,138551350526005),(1380,4169428084752130891798),(1381,132505648357512),(1382,9371909852130196578344),(1383,137454121574547),(1384,100615985537171),(1386,138553498271797),(1387,4611978786491718869014),(1388,1157565308677652533),(1389,14497276052),(1390,1441220604597764125),(1391,1720444882482896927),(1392,1441221704109490207),(1393,1720444884228038750),(1394,38387564232378274579873840),(1395,139103322177746),(1396,15503769766),(1398,8302007728900404797638),(1399,1396149423549374502),(1400,972895730301067411),(1402,66497856833789775383339156),(1403,130857387352239),(1404,9445872500154570481824),(1405,9335115471769533063317),(1406,75564874335441879278280861),(1407,69824827367455),(1409,1153060609606951100),(1410,127008760733831),(1411,391848905400377364),(1412,1067447680156934276),(1413,9408852906269715513494),(1414,9372026932528314458153),(1415,4685981958108659130390),(1417,111225861386506744800010288),(1420,66497856797758229383905413),(1423,15973802182),(1425,77380661380303427791585442),(1429,77380661434346622715969695),(1430,69823657410009289765077124),(1431,1441214007528095785),(1432,1657386792460812336),(1433,1153054010859307228),(1434,1116972981668618360),(1435,572010485298987070),(1436,170428463505427),(1437,188029843726358),(1440,77078171589914098054824056),(1442,10921215660898096906281),(1445,13208440776058102145091),(1446,14093884489946423025695),(1448,972891882613964935),(1449,990910679371653277),(1450,106394844211610677685182492),(1452,1148536666665402575),(1453,139102718148813),(1454,9150589481488032718968),(1455,188022797295635),(1456,1720444883154100286),(1458,1589840494832894014),(1459,7674638256169058181253),(1460,1148557008100139198),(1461,9408663734191356371094),(1464,170432825581599),(1467,176480139853886),(1468,120960776290325),(1469,972895731106177159),(1470,614081130122138649675026276472),(1471,1720444882952527919),(1473,74960485212607560323203220),(1476,16980517095),(1477,14899929238),(1478,9445881522747390484639),(1481,66527432966152),(1482,25300221960),(1483,9298163434072474353694),(1490,1157494381789184064),(1491,15973802199),(1492,117658750861398),(1493,9408974489713611079710),(1494,1076486769276010704),(1496,1441221708136063035),(1497,111225344864159680141066285),(1498,5172638446277990141194655717916862),(1499,9408965510005369061566),(1500,15503909014),(1501,9297974246605583335548),(1502,3837138962656104972296),(1503,140754468700365),(1504,972895730300346391),(1505,170427993604127),(1506,631425893485965129097560735903),(1508,8043748802220791185540),(1509,23689609224),(1510,14905446628855839596585),(1511,76473708540476500770848925),(1512,1085494518957400239),(1513,1148548762098712766),(1514,16980582593),(1515,972895731106373767),(1516,210560839303228),(1517,519972560299795235629690440237428496515116),(1518,292768064666255380),(1519,136903963369620),(1520,227053312335894),(1521,9408924967160811716770),(1523,207262103035926),(1524,16846127252),(1525,153934379515921),(1526,1117025213370474616),(1527,140754468872412),(1529,9408961006405741690977),(1530,139104932995292),(1531,3579091739246523285552),(1533,1441187619047546897),(1534,3837138962656239206408),(1535,1585335794821341201),(1536,1585335794821480477),(1537,154487894032464),(1538,436900846270316552),(1539,99515802632220),(1541,140204444491992),(1542,896315842521899142),(1543,14429888645),(1544,118761014304901),(1545,972895731106570399),(1546,237501021913168),(1547,8523413684433464918150),(1550,77380661420845722727334094),(1551,8117513257767505510534),(1552,1135026966690889852),(1553,972890232742617221),(1554,4685981958109330391088),(1555,999917878961954951),(1556,6641535013599545688116),(1557,572017632325910620),(1558,4685981958111478136924),(1559,1153061709319905485),(1560,1261055728110870545),(1561,4685968444011913281567),(1562,140204444623064),(1563,963857187447693335),(1564,11474343210751126437896),(1565,1144046262788169902),(1566,1441220604597764141),(1567,170428664832031),(1568,1396172513696210991),(1569,1396172513024851975),(1571,1612345848116158543),(1572,7674638256168252850309),(1573,1540300898059345942),(1574,3088737),(1575,77380661434356521609183406),(1576,1035950524204638342),(1577,188022998622239),(1578,1139532213034221596),(1580,7342560826347343609896),(1582,34156139369260889183625233),(1583,14093884491596093440062),(1584,115457101755155197662339103),(1585,995348850271772694),(1586,13288669265),(1587,14765744276),(1589,1153061709118160991),(1590,132506319233197),(1591,1585320400987488287),(1592,1933543),(1593,118761685827734),(1594,16711909524),(1595,815243901531111464),(1596,1724939137402593318),(1597,9408843898517549547550),(1598,140204712665245),(1599,136905171460193),(1600,10810269458237556883522),(1601,1396163716931960851),(1602,15101296850),(1603,15101296788),(1604,227054990180374),(1605,1035925232349929606),(1606,76776124724053864480751737),(1607,99516138307731),(1608,188031454339094),(1609,563003285842878486),(1610,572010484829003831),(1611,188022327394359),(1613,137454457340082),(1614,123709689569415),(1615,1144031963700273247),(1618,170430141284407),(1619,16711909586),(1620,227054990114871),(1621,4685936918815998222391),(1622,77380587633858430155210914),(1623,1585336894333091927),(1624,945861452287701426506088300596),(1625,9297861653862831333392),(1626,9445881516150320775343),(1627,227055460081719),(1628,17114800353),(1629,572010483352567839),(1630,13208440776058102145062),(1631,626473225859519980254772060317),(1632,16712081633),(1633,423386198426435604),(1635,140203236540623),(1637,139103053521060),(1638,68009715161149554038136982),(1639,1860034479222349855),(1640,193528073035870),(1641,193529013477473),(1642,66527432982548),(1643,136905372737751),(1644,1728676),(1648,14497234965),(1649,1153060609606557853),(1650,1148557007965921437),(1651,1802455),(1652,136904097587335),(1653,77380661434345523875430559),(1655,127008090284168),(1656,9445881516149314142367),(1657,1139548160517439645),(1658,207263780880439),(1659,188025011888159),(1661,1787953244006555652),(1662,2547999),(1663,972895731106570390),(1664,139104932790465),(1665,4058752127205888016406),(1666,544992733207773206),(1667,15167987845),(1668,1892516),(1669,15503630505),(1670,16711950529),(1671,138552827387990),(1672,123709555318932),(1675,16979878000),(1676,127008761380999),(1677,15503917191),(1678,18792243222),(1680,999917878961578119),(1681,153937466810376),(1682,14899929111),(1683,14093884482798926438455),(1685,14093884491596093464663),(1686,118201661186070),(1687,27649843304),(1688,139103388999853),(1689,4685981958661636341798),(1690,16980304077),(1691,1860056471602651191),(1692,972895730904850567),(1693,15235514516),(1694,153937466613768),(1695,193520556818509),(1696,6198813155830516449320),(1697,252559716987521837668862312452),(1698,1085498366040055973),(1699,19948751844240868136501252),(1700,262474421489161483201370275844),(1701,122113314174702019078856733),(1702,4464607518978239553577),(1703,999917878961954963),(1704,995414278663618696),(1705,972892981991882885),(1706,1265581320789745719),(1707,8744747577974843482260),(1708,1085486271345246344),(1709,1040455773166313607),(1710,119687567288493311217205314),(1711,77078245444448234050519202),(1712,972891882010091653),(1713,990910679237574789),(1714,120960373399685),(1715,1022421581635739802),(1716,8781690634857772146857),(1717,115461787683043720836161598),(1718,130857387704455),(1719,38387564200847577482453033),(1721,9127469127),(1722,227054990057510),(1723,616566079173800146065191190732),(1724,1540282755446136851),(1726,572008834085142576),(1727,13909417045358889328681),(1728,1540287703248461831),(1729,3300654586388159899674493626128887334977028100),(1730,279808000370424893023302664236),(1731,1139533865859792992),(1732,1387212600152334356),(1733,262463237744594295481530769412),(1734,810742502202318997),(1735,2150098845719447346883892655210500),(1736,1720444884026400827),(1739,8302034753247350358161),(1741,1761373),(1742,1396172515172605993),(1743,1842020080779714564),(1744,1860056472676524126),(1745,1697926886091186270),(1747,1396163716931723271),(1748,14905541226988472623148),(1749,1860056471401144375),(1752,106395803275655022396555284),(1753,1261055727171174407),(1755,123625283092460845251313668),(1757,10920940892388331913233),(1758,1148557008100139191),(1759,981897982156111924),(1761,623976489818163862212545265694),(1762,57430876234641815261855886),(1763,945879886450987568304639893526),(1764,54406311020664021645164574),(1765,11363487112520337170452),(1766,1135013221117165622),(1767,1040455772025577607),(1768,11363487112520941248532),(1769,1720444882952609847),(1771,1720444882952626235),(1772,140203907670214),(1775,14610330271413866733609),(1777,3837386685926659776553),(1779,85837127677307999794470924),(1782,93096733982835397383069716),(1784,1157564200911634496),(1787,11363433064927097757716),(1788,140203907670182),(1791,1396163717401862163),(1792,1139534962619646084),(1793,111225344855152482161532969),(1795,14905446628856175190060),(1796,981897982156128310),(1797,14905446628856040955950),(1798,1135030815786934396),(1799,1144038015041675390),(1800,1035947774888738918),(1801,16174653609),(1802,981897982156013608),(1803,633902378359572659780545953951),(1805,130305886830728),(1806,1148522919883980959),(1808,1860056471602651158),(1809,6198808639032118452264),(1810,42540468493656437207782447438632296568),(1811,72844643581776435227148424),(1812,1261055727976570909),(1813,1135013217291386932),(1816,59848580340443732211957862),(1818,1265581320789745686),(1820,9150409306713055330424),(1821,9150296695278270144599),(1822,594283460661206683532781674650),(1823,1544804498760589406),(1824,1148557008301572289),(1825,53332488675359),(1827,9408956492908697215096),(1828,614081130122143145027645145104),(1829,4103505915361204218941152340773624211686391849),(1830,1945673799568203868),(1831,3023169),(1832,15534018544541993451527),(1833,8781690558432586162184),(1834,5050765688110972846287810650865686),(1836,1441214007528112175),(1837,1148555357825917087),(1838,5172628533689108663350128387793016),(1839,16174915748),(1840,1035946675913425030),(1841,5172633491494854327299237135769750),(1842,15839076485),(1844,138554572955852),(1846,9297983259302731743356),(1848,1585329197751697425),(1849,9445746397716005191887),(1850,13959225353),(1851,1071983718196207782),(1852,1441214007528112145),(1853,4169401061503622692881),(1854,1153045214564942031),(1855,38387453479834795660140561),(1856,56630687752199),(1857,111225344855152483302383633),(1859,810733704968315012),(1860,596756921153919078720158818454),(1861,71939277558301698171330695),(1862,34156213156237184156049425),(1863,1950128462002315286),(1864,153937466613780),(1865,77380661380295180246335647),(1867,591805161882311353947127013526),(1868,1148557006153965730),(1869,1153061709319626942),(1870,1139543211507302604),(1871,1387212592636002324),(1872,136902150111284),(1873,113812742217864),(1875,132506654990502),(1876,8892118866382264983697),(1877,851279296895164548),(1878,15168086149),(1882,140754468872380),(1883,9372026945722454581353),(1886,8855247895680609230900),(1887,8855473075661977755750),(1888,15503532165),(1889,1945624865596563550),(1890,572010484828979255),(1900,132506655146191),(1901,9445818463005819134127),(1902,153945588154390),(1903,810742502202318983),(1905,7637672709877039988872),(1908,9445746396616225054879),(1910,15090697708023262117892),(1911,1153060609606656157),(1912,77077249176143169047486504),(1913,2576128490155799620174094575067180),(1917,140203236188335),(1918,111225861422538290866479152),(1919,1153058405079580712),(1920,77380661434348271983411359),(1921,1121495824292298792),(1923,1121495274603593780),(1924,1139547607002775604),(1925,114363101937799),(1926,77380144848955765578973392),(1927,13023761630398553096200),(1928,1130507972356915350),(1929,1139540463332327612),(1930,103374595031311085921034262),(1931,1010193228122421061514877747227),(1932,38387564200847577683779625),(1933,176477455237175),(1935,8486511172590022500448),(1936,1080956277666685031),(1937,8855446054064213532768),(1940,124809201172684),(1943,8855473082259047522356),(1944,1080990366486700137),(1946,51682885140499),(1947,1000293939306801620495058313269),(1950,6752319066331931508788),(1951,1139547610090471592),(1955,1139532215585407016),(1958,23689609236),(1959,436896997979709460),(1960,4685909891720205729800),(1962,105565196853312),(1964,2292174757820739162940198124306436),(1967,139650057355385),(1968,1540300898059345987),(1969,1157564208629399648),(1970,8117414157133615865989),(1971,67103020796430335752716433),(1973,123157382897760)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2544196 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12341b0803f0531 0x257c4b082d705b2 0x29442b9848e807f 0x29342a1420592be) (w 0x8ee3778787023a 0x3c5212fc0f9040a 0xa66377896112be 0x3245958657059d)) (q (w 0x140c08e89410537 0x13e4282883d0532 0x18a42b5858f04be 0x159c0d680f90c4e) (w 0x97e0aa8015037e 0x8ee07c8cb70475 0x24aa01fc03f0ddd 0xfc281811d0536))) (q (q (w 0x13e428085051072 0x189c07c825f0476 0x159c2b58629035a 0x342400a81bf03fa) (w 0x253201fc015037e 0x5040ee803f1a16 0xfe0aa8015018a 0x5417582ef1ea9)) (q (w 0x2c1de40c5807e 0x4c00783be8283 0x273c61784dd048e 0x7762d6868b155e) (w 0x8ee314821505cd 0x2bfc41583891e7a 0x3a7a123cf5f0c62 0x188469d86630192)))) (q (q (q (w 0x158c0ee824684bf 0xfc7328e1314ae 0x17c468b85ad018a 0xfc00a82eb002a) (w 0x69c0d68566818b 0x541758f3083bb 0x316062803f02aa 0x55668481bf00d1)) (q (w 0xfc06282eb00d1 0xd944504015802a 0x31600a8f6a807f 0x22841d288610e95) (w 0x1f1437c875b0246 0x16b42de42478c6e 0x91c14cc81701c2 0x3d8c445891711ce))) (q (q (w 0x91e00a80a70076 0x218436280ed0239 0xe941af8bcd0537 0x1f1437c875b1142) (w 0x17414c82a78c6e 0x222c48b88e7048e 0x540538f630076 0xc642d68430848f)) (q (w 0x6bc52b4247848e 0x18dc3e2871b03aa 0xb1636282a28533 0x544458299048d) (w 0xa9c14d82a2848f 0x91c5aa86411486 0x1d6c37c89c30532 0x31431b87c50f86))))) (q (q (q (q (w 0x3c7c345803b1ec6 0x245c48a80a71116 0x3c3201dc01511ce 0x1a8425584630b5a) (w 0x390201dc4850076 0x50c4e440c58552 0x3ba44144143818a 0x22641a28cf712ae)) (q (w 0x1a9406289bf08ae 0x222c25584e51106 0x18dc3dc895f002a 0x33ac1a342479e42) (w 0x362443f42998d1a 0x188c57d85690cc6 0x131a14dc0c90c4e 0x3bf470a85e1031e))) (q (q (w 0x226414d85a30b6e 0x32474888290532 0x91c6428c87137e 0x1f0437c86d50f62) (w 0x139425586370f8a 0x5444588471126 0x84a123c03b1e42 0x1c8c11e87750892)) (q (w 0x181420484210f3e 0x257c3e2871b1dfa 0x170c28587c10f62 0x8f631b87b912fe) (w 0xba445e80f90691 0x234c6f88631114a 0x11bc5444299802a 0x13e40ea84268537)))) (q (q (q (w 0x1c2c6af81b703ab 0x9a41518727117a 0x16e430085c10b8e 0xc7419486630b46) (w 0x239c32083a50632 0x1be43ad8863122e 0x1f043d887c50e36 0x9a631e82910c6e)) (q (w 0x246402a843f1e15 0x11bc1de82131c06 0x71c2d185b708e2 0x2f3c3318481035e) (w 0x9a440b835101c2 0x1ad431e8631114a 0x18d414c839b0522 0x5448d80a710c6))) (q (q (w 0x1f043d887c50e36 0x15aa134cf210c6e 0x114401280ab049a 0xa4c3fb818d011a) (w 0x33dc11e883704fa 0x239c32588d31be2 0x1ee44af891b122e 0x177c3d040258c6e)) (q (w 0x131430084090b56 0xe9419487c10f62 0x9363e2875b0522 0x1c2c0db81d50d0d) (w 0x17042e382a30e4e 0xc741948359049a 0x31c32083a50746 0x941cd82910d6a)))))) (q (q (q (q (q (w 0x19543288817083a 0x9a427984ef1b0e 0x1f143ad86f90e36 0x245c053891b0c6e) (w 0x5431a864b11ce 0x96123803b1e42 0x31e1f8804707cd 0x17fc21f87e50aa9)) (q (w 0x1ee43e0897f0f62 0x236a0eac5c30c6e 0x39f446c41438286 0x12ac4df80c5100e) (w 0x3214311865d0b6e 0x3234470424d89ca 0x168c0a1824d03aa 0x188c2558f210cba))) (q (q (w 0x36820a1c4e5190a 0x63c2ab81d589f2 0x20bc14987ef08ca 0x235c46d8cf7047a) (w 0x50c3528df1119a 0x192c31b87b912be 0x13942558f21002a 0x24bc774883c8287)) (q (w 0x1d6c37c8e91165e 0xc642db86370f8a 0x26fc79084570cba 0x32464286230956) (w 0x940a184e5190e 0xb9a126c03b048e 0xe3c0f68269820e 0x21c45128cbf0ede)))) (q (q (q (w 0x3b416282a68533 0x207408e86411486 0x20f46bf88c50532 0x36cc3ad88f51282) (w 0x1e543e286f91d22 0xa6631b87c10f62 0x3a2a11ecb4b0479 0xa9e2e083cf0a42)) (q (w 0x16dc3b68601001e 0x22cc57d80e30b46 0x8f470788430c62 0x3a443ca82990522) (w 0x1f0437c8a0d0f62 0x1a3431b87c50f72 0x11c40648143049a 0x321c4df86230c56))) (q (q (w 0x9427284ab190a 0x543258f21048e 0x143c41c40258076 0x20642db8e111dd2) (w 0x338c32e892b114e 0x26fc35280c509da 0x139464286230956 0x31600a8025122a)) (q (w 0x18d40a1c2bd0609 0x3274153423d818a 0x16dc1de86011c22 0x229c57d80e30b46) (w 0x1ec47488839047a 0x18dc3e287c10df2 0x32406288d50522 0x321464389bf08e2))))) (q (q (q (q (w 0x219c49284e50956 0x9448a8ebf111a 0x310a012c0150076 0x381c39386c501f6) (w 0x371c67a403b86b6 0x1f1439080f906ca 0x2a062c7b912fe 0x123a07dc44f08b6)) (q (w 0x88a11ec0f7078e 0x365a111c11d10c2 0x35246444247832a 0xa6666c8c84849b) (w 0x234c31882f51149 0x38469d42a7802a 0x764111881709e6 0x22f407c8d810ace))) (q (q (w 0x239c0b7891b05d6 0x1f1437c875b122e 0x18dc3dc8a0d12be 0x18c445281bf054e) (w 0xbac45e416f802a 0x22940b78921018a 0x5415386370c62 0x295c0df8f6a82df)) (q (w 0x540b7858f1236 0x2a7c0e0829882df 0xa9e0df829883b3 0xbd40ec42a9913a) (w 0x5bc27286310552 0x8741f841d9804a 0xb16064896c8553 0x18dc3e286f9190e)))) (q (q (q (w 0x3722186c16f09ca 0x321c0648e91054e 0x139400a864b061a 0x18dc3e286f902de) (w 0x15dc2438da0854f 0x7c42e18c87155a 0x283431882a7018a 0x18dc3e287b90df2)) (q (w 0x940b7874509ca 0x32741f840c583b2 0x7041ba876f03b3 0x321414c89bf08e2) (w 0x1d14062858f0956 0x316012816f09ca 0x7043c8806703b1 0x321414c89bf08e2))) (q (q (w 0x31448a84e50956 0x36ea012c015004a 0xd9465440c58526 0x7660f9826882df) (w 0xe820f8c0690049 0x5be1b2816f0ea2 0x2c1448c83d51d45 0x7a4238846f077a)) (q (w 0x1f1438d80c50fee 0x246c32a864f0c6e 0x54053888b1e46 0x29540aa81af034e) (w 0x71c2af85630b5a 0x560128d0903e2 0xef464e83d507cd 0x321c64289bf01b6))))))) (q (q (q (q (q (q (w 0x71c00a84e50956 0x9468481a703e2 0x1a6c35188dc802b 0x29e0f688fa804b) (w 0x55644c83651101 0x22a20d3c6331269 0x175c58f41e98c62 0x414086874e83e3)) (q (w 0x9a45e4849884d3 0x303c69a84a109ba 0x24d4236886b19ce 0x242417689310c5e) (w 0x7a646081e904d3 0xa9e148859113c1 0x18ec496869b034d 0xbc444788d7054e))) (q (q (w 0x12a42cc859705e6 0xa9e1e889230786 0x2c23f842d1ac1 0x12543a78d35137e) (w 0x18cc49a846d17ae 0x24c425482a715e2 0x242413488a903d2 0x353c1ef41e99182)) (q (w 0x9c1ff84b90802 0xf9c1f884f7008e 0x189c307847f08f6 0x159c72f856b035a) (w 0x16bc27b42699a12 0x120c313846f0ac6 0x16846a242a788fe 0xc3611383f908b6)))) (q (q (q (w 0x3514233819f012d 0x13dc1ff84b90b42 0x7dc1738399061a 0x11ec11385b118e2) (w 0x3415b80b70172 0xb407289df0392 0xa9c34882fd04d2 0xc5464d83de812f)) (q (w 0x13dc1ff84b9097a 0x11c405b80bb08f6 0xfc403680470776 0xa9c30785af07ce) (w 0x125a05dc1dd0d4e 0x116c00983df0972 0x2dc1f683f10856 0x11ec072821d001a))) (q (q (w 0x158c2b58627037e 0xa9c05d8e6518e2 0xb2c04b40bb8d4e 0x1a9c15386a90ad6) (w 0x1a9c49f40978176 0x18cc44b40bb923e 0x1d6207807484d3 0x7d2153c7cf123d)) (q (w 0xd1e2c3858500a2 0xd4e23784db1909 0x23421b4ce4f0c05 0x25244654375802a) (w 0xb9a1bec8e11086 0x10cc6b1438580a2 0xede1e584948733 0xeda1f9c5191ce5))))) (q (q (q (q (w 0x16321dbc519094a 0x18c43d9440d8c4e 0x106e3558880881f 0x107e28385c90ce1) (w 0x47214dc4df0535 0x1b3a00dc1210036 0x1b1a210c1db078e 0x25843798b390036)) (q (w 0x174a212c7510eaa 0xcc01b817719fa 0x2cc00d8121000a 0x14146678b070dde) (w 0x26c2a3403381f2 0x32a437787870242 0x864090409b81f2 0x1be459c82db0036))) (q (q (w 0xfdc5ff87930e42 0x1c9c396809b0a02 0xe8c195831f0506 0x3c6c07c8c930742) (w 0x5de31989428137 0x1994331863d0d69 0x37640288df88433 0x57c18783568507)) (q (w 0x96612c82d482bf 0xc3e1dd83bd0929 0x16aa1abc62f0ed1 0x32ea213c72d0f42) (w 0x6b42c44431864a 0x14946df41a98352 0x5445141ad8a56 0x112631987b2888b)))) (q (q (q (w 0x1442225c689189d 0x13ac09f44878f06 0x124631788fa827f 0x30ca263c36d0cd9) (w 0xa445de44db8b86 0x13b61b98d6e89d7 0x2ba42c38c0b0b7d 0x143e3218c1c8a0f)) (q (w 0x144628984d90ab1 0x47a2acc2950749 0x129c24a456f806e 0x72c2c687908ae7) (w 0x125466983e88afb 0x163603783ec8b07 0x1d8c0ee83bb0942 0x39e41d187b70522))) (q (q (w 0xeec25084988b43 0xfb22d9c1dd077a 0x12842b389c1042e 0x16542c787630f22) (w 0x7741dd83bf0c6e 0x16f6297810e842f 0x128c24a849905be 0x1ef431682170fce)) (q (w 0x10041df85a10eaa 0xef41fd83fd0776 0xd5c2d0c63d03ba 0x12542de849886af) (w 0xef41dd84a905da 0x10041fe83570fce 0x2f722dec1dd07f6 0x128c24c80e719c2)))))) (q (q (q (q (q (w 0xeec2de87b3064e 0x1f9c2d08769077a 0xfec20083fd06ae 0x128c187435783ba) (w 0x16f6250830e8b43 0x7741b188330a5e 0x17d4523435786ae 0xef41df83570f0a)) (q (w 0xd5e2f881dd07f6 0x7742de44498892 0x43c16f862c8b7b 0xef41df85bd0a5e) (w 0x11243b4863d03ba 0xd5e1ab840e85bf 0x1f9a224c2f30ec5 0xb7c24c83570952))) (q (q (w 0xfec1fe83bd0776 0x2c7a16fc1dd0802 0x16821abc7910b82 0xff4200853d0a72) (w 0xe4229cc2df03ba 0xeec1488c2506ae 0x15cc27c844903ba 0x20cc1b585391232)) (q (w 0xfec1fe83bb0802 0xb7c3b681dd077a 0x1126254849886af 0xef41dd83570216) (w 0x17042be435783ba 0xefc1c88a8b18be 0x1d444bf81dd0776 0x16821c8c3650746)))) (q (q (q (w 0xa441c8853989f2 0x1e1416f876d03ba 0x77429c457d86ae 0x1edc254858c8a73) (w 0x1d8c29c8391052a 0xeec1ab87850afa 0xd5e16f876d03ba 0xe461ab821711f5)) (q (w 0x14743388abb1231 0x3c4419849d09f2 0x270c1d182d701ce 0x1f0c3ad872112fe) (w 0xd941c887c50f72 0xfec1fe83bb0802 0xb7c3b681dd077a 0x1e442e08d688723))) (q (q (w 0xeec1df8c5f0ce2 0x163c718453983ba 0x14e43ec87bd0c6e 0xeec6be82910ec6) (w 0x127c48c453983ba 0xc3c08588330a12 0xeec20084f9093a 0x7741de83fb07fa)) (q (w 0xe443c282df0eda 0x20cc08585b28afb 0x1db42be853906d6 0x1e141ab88fb05be) (w 0x127c23f42df8722 0x161413985ec86af 0xefc2f883918b12 0x199c0ee83fd0776))))) (q (q (q (q (w 0x15f617487848a73 0xff416f82f511b1 0x16360ee840107f6 0xff416f82f711b1) (w 0x16f60ee840107f6 0x39c3dc81d50939 0x16f447d83490c6e 0x16440ee83bd0776)) (q (w 0x14e43c8858d0ec6 0xff416f88d90afa 0x103c0ee83fb0802 0xb7c17d88d883ab) (w 0x10041fe81d50fce 0x3b0a207c1dd07f6 0x39c224457d8e42 0x13e42be444985b2))) (q (q (w 0x1d8c0e984490b42 0xef41dd8785081e 0x7543f385390f22 0x7741fd840107fa) (w 0x23640ea87e705e2 0xfec20083fd05be 0x215c33741d583ba 0x2b1460b85ea881f)) (q (w 0xbc4138822b06f6 0x17c431682f705f6 0x23641de83bb077e 0xfec20083fd05be) (w 0xdee0ea876d03ba 0xfec1df85f1148d 0x1db41bd863d03ba 0x1542c1437b83aa)))) (q (q (q (w 0x39c37c89c30242 0x16cc25087c50f86 0x23ec1de83bb042e 0x1db428d891906f6) (w 0xfec1fe840103aa 0x128424a41d583ba 0x7741de83bb03aa 0x85e273847a83ab)) (q (w 0xefc2f8864b148d 0x1da21bdc1dd07f6 0xaf41df837b1c02 0x5447d444983fa) (w 0x11ec29cca47095e 0x3b46a34583877e 0xef42f885828b1b 0xff420081d51216))) (q (q (w 0x11aa2c1c1dd07f6 0x17c41f383ed00de 0x7741fd83fd0776 0x392224c4490ec6) (w 0xef423f844909ce 0x14e40ee8583057a 0x75448583bf0be2 0x7741fd83fd0802)) (q (w 0x135460384808893 0xabc31645398996 0x25b437c8e4c8b07 0x132c48c82ed0f0a) (w 0x11fc6538ae70192 0x1da400a87e7095e 0x242c1de83bb06f6 0xfec1fe840103aa)))))))) (q (q (q (q (q (q (q (w 0x75622487b303ba 0x355c2b4824b15e9 0xdee1ac8c6a8497 0xf9c224ca33148d) (w 0x72401483ea8b43 0x291c2b1824f0826 0x21e03280868b67 0x168c1f88b450ad5)) (q (w 0x1d544b48a4b0c9a 0xa442c88b2f0ea6 0x226425886a71282 0x25a432645bd94ce) (w 0x16f449545c98ea6 0x383c49d832d079a 0x139c26c84e31046 0x1f3459745bd8996))) (q (q (w 0x175e19685d38c9a 0x1afc07c8d5d0915 0x17ce0df88b28bbf 0x15222faca9b0425) (w 0x1b146a544d189a2 0x2cc550801b000a 0x32a458387510dde 0x3c448089390a0a)) (q (w 0x2cc47f89128167 0x23841658899119e 0x22cc17688cb05ee 0x185e56d89128167) (w 0x3c04883cf0879 0x13e430786090b5e 0x11bc50e85630eda 0x132c23f862708e2)))) (q (q (q (w 0x185c0e38c7501f2 0x232c17b853d0d66 0x186e31d82cb05da 0x89c122824f0349) (w 0x31d432a8562834b 0x4e2122ca670abe 0x150c1d984fb0a02 0x1bdc37c87590f26)) (q (w 0x8346ba87168c9f 0x19460e985910522 0x24ac3288a8514cd 0x185c30d864b048a) (w 0x238446580b31086 0x6bc17b82ed0596 0x17cc45984af1132 0x16f41f340b3928a))) (q (q (w 0x27e44a38c870aa2 0xbdc47082cb1546 0x17cc0598921095e 0x3212059c9451166) (w 0x321c016824593be 0x18cc4d08a668aa3 0x17ce5978a848b7b 0x1d4c44c8a670c66)) (q (w 0xc940d782c113fa 0x289a30bc82301a2 0x16f62de861709e6 0xb6230bc633136d) (w 0x1aa431d461b9872 0x16f62de89448ca3 0x195e52c89df08f5 0x251425782bd0b7a))))) (q (q (q (q (w 0x19763198a848b7b 0x238233cc9df08fd 0x185c53346a185f6 0x28c45334617928a) (w 0x40c084876c8d57 0x11b401683128d7b 0x110c2d486028627 0xb6464b85df0aea)) (q (w 0x1d5c4b0895f0f62 0x381c07f828d0ea2 0x1a44958e810d8a 0x3340698947150a) (w 0x240449c82c10c66 0x19722efca21057a 0x3346d386c501fe 0x1d4c08e81210036))) (q (q (w 0x1cdc4fe89610dee 0x244c2efc5df0e62 0x240449c80e70d7a 0x24e407c85de8cbb) (w 0x10441f845df9202 0x14b4293893b08f6 0x128c2368315043a 0x6bc32e85df1226)) (q (w 0x232c30b86ab14ce 0x2cc2de81c105e6 0xf3c02945df928a 0x8742db893b0122) (w 0x188c2378cf3042a 0x13cc360876d08f6 0x13c1f640538382 0x1b04029876d0086)))) (q (q (q (w 0xc944a38823095e 0x7042ef8319064e 0x2cc2de89450c2e 0x1bbc6a38d3c80a7) (w 0x39ec01880cd01a6 0x233c3b68b07199e 0xbcc52c86c11196 0x7f44808505095e)) (q (w 0x24843258a8509e6 0x339c48945df8d3a 0x1a8453384f30bbe 0x289c42185bd128a) (w 0x1d4c179837c8bbf 0x238419282c113fa 0x208c06881af05f6 0x2cc2de80530bbe))) (q (q (w 0x5b424d4053928a 0x13641db893a8167 0xdf6250846d0372 0x6fc49d80731d6d) (w 0x251c45989bf09de 0x1284673862f0c62 0x4721dbc0530c6e 0xf4c2decdb11782)) (q (w 0x18c445980db0eda 0x1be44e1837d1242 0x14c1db87c50f86 0xb40648ce70942) (w 0x10e424a437d91fe 0x18bc4a343b78b0a 0x1360268c168bbf 0x185e27884df0015)))))) (q (q (q (q (q (w 0xfaa32ec3d715d9 0x119c350c3d500ca 0x1af625585568d57 0xdf448980150bbd) (w 0x144c4d7405380a6 0x1b3e30783f086fb 0x11fa36dc4df08f9 0x1af236fc4af19b2)) (q (w 0x12a44d946bd89ce 0x1ba624f847a8dc3 0x13da382c62f115d 0x228a385c3f907fe) (w 0x30aa38bc3d100d2 0xf2c00547258a06 0xae40f247459792 0x356c0dd89c10f66))) (q (q (w 0x3af4797855f1d82 0x10b42088dbe83cb 0x2dc47f42b98972 0x1d261488a7e8e8f) (w 0x143a3a5c36513a9 0xafc458450f87fe 0x1d3e3448a648e9b 0x1d7665487870ef5)) (q (w 0x226a3afc1fd05f9 0x1d442c58a5d05ca 0xdac61983a30b82 0x12a4680458b81ce) (w 0x25fc4b747619162 0xf0c50482e68ee7 0x1dd62bc85770396 0xf0c21f88f10fd5)))) (q (q (q (w 0x140c4dc87491d1a 0x41c08088a303aa 0x1d262c880e70216 0x2e2c29387450931) (w 0x398224cc46d1a6a 0x2ef40728055001a 0x12642b581af005a 0x1d24064865509e6)) (q (w 0x189c452847f194e 0x164479f863b1546 0x212c45688b90522 0x264c3a688b31162) (w 0xbf444e887f0c6a 0x42c24c4749914e 0x212c3a4812d1146 0x17dc31a89931166))) (q (q (w 0x4b63a688b105fa 0x228c452858b1771 0x22c40348aa30e2e 0x3c2224cc74d1166) (w 0x25fc24c88a718c2 0x20ac1b583a30ea2 0x17dc4568291025a 0x21fc3a688b31162)) (q (w 0x15f416c412d913a 0x2f54458449983a6 0x44423d412d825a 0xfb22bec46d1826) (w 0x1fac03789bf0e8a 0x3c452e87511cf2 0x22741b2857d1056 0x1b8469a8761115a))))) (q (q (q (q (w 0x1d3445988b11096 0x264c09682f31136 0x2a8c458457d8c6a 0xbec655889c8b17) (w 0xbcc44d874d1166 0x15f44518069114e 0x162c452812d1162 0x424081830e825b)) (q (w 0x1c072457d965a 0x1b861b2889a8b17 0x309238bc10b05f9 0x7142b2474986d6) (w 0x189c1ec8389061e 0x125c24d86491b7e 0x42c130837d038b 0x2b744058a2b1056))) (q (q (w 0x1f7c21f8d4f0eb6 0x2b8c572889b0b46 0x4b44258f190682 0x16442f888b9094e) (w 0xc3e43f8291114e 0x42c13084b30389 0x169421f84871a9e 0x1814214889b0b46)) (q (w 0x1f6c3d88a350c02 0x14f4454889f1096 0x22e42538485025a 0xa4445385910be2) (w 0x716415830f10fe 0x42c24d813f0c91 0x62c1ac83651136 0x1f7c39081c4827f)))) (q (q (q (w 0x229c253813f12de 0x42c3ba413f9056 0x1d4444d8359141a 0x239456e874b13aa) (w 0x4b4415813f1016 0x16442f888b9094e 0x1d2443f8291114e 0x4fe43f88a70522)) (q (w 0x300a0e2c62f1161 0x22ba130ca79088e 0x12a461a430f932e 0xdf631d88ae8683) (w 0xdf43548e551159 0x3e418788b30a06 0x15e2214c8af1d42 0x22e40e984878b22))) (q (q (w 0x1f6408b89fb114e 0xbc432888ad1962 0x22cc75082fb10fe 0x22bc21488a3061e) (w 0x15f41898d08822f 0x212c284882b09f2 0x22cc21488a3022e 0x19b22bec8af061e)) (q (w 0x39c18a464998f2 0x22b445c85911a06 0x15f445381d30ca2 0x10a4451811709f2) (w 0x22cc17d8ea110fe 0x45e4c988af061e 0x22bc08b8d0d1149 0xc3e0dc8dbe822f))))))) (q (q (q (q (q (q (w 0x1522214c5af18e1 0x144c187457d9e9a 0xc3c26c847a8cdb 0xc3e24f846d0cba) (w 0x15223a4c27d0c31 0x794265826384c6 0x10fc226844f114a 0x1a1a088c111088a)) (q (w 0x4440e241e59c7a 0x1d2e2268dbe8223 0x10443a584d91149 0x140c631474b914a) (w 0x128c23684948e9b 0x264c088837c8ec3 0x16c4638437d8222 0x44431c88ae8eeb))) (q (q (w 0xcac39c477986fa 0x17c5af82110042 0x2ec41478beb1156 0x119c45987eb0a06) (w 0x1d6c454889f186a 0x257c3c9871b0df2 0x10fc26585490f0e 0x2274457812d0e96)) (q (w 0x169a39cc111022e 0x171c2e282250a1a 0x199c1d1832b063e 0xa4459784c51c06) (w 0x227c39c88ad0d66 0x1ec429e864b1152 0x1de4179887f0f1a 0x1e4c3ad878712be)))) (q (q (q (w 0x4b421f84cb0a92 0x45c44e874b1136 0x17161be8111115e 0xd6404e80850309) (w 0x17c25f882b01ce 0x2b7c3a68bfb051e 0x113c45987eb1b7e 0x16444568c3508ce)) (q (w 0x1b9c3ad82b90b8a 0x21fc3c3897f0f26 0x104444d877905e6 0x1d2c21f84cb0a92) (w 0x44408b889d115e 0x20ac02481848b8b 0x2b7c47680e706b2 0x22cc53c8bfb097e))) (q (q (w 0x113c5f987eb1b7e 0x1d6c20882b908ce 0x1e1c4bf87930df2 0x1d2c21f84cb0a92) (w 0x44408b889d115e 0x10442af8a468093 0x444457812d0c96 0x21fc2e288a70092)) (q (w 0x444457889b05e6 0x140c2a28d268093 0x36fa2a2c4cb097f 0x11fa2e2c41109be) (w 0x22bc6df84af0976 0x25b225dc4110222 0x202c25d80c90c9e 0x22cc34888ad0b8a))))) (q (q (q (q (w 0x10fc454889f0a8a 0x2274457874b0996 0x1241be8111022e 0x39c44e285588977) (w 0x1716734847e8a8b 0x15c416c464f895e 0x180c62e87a30ba2 0x169c36987210f62)) (q (w 0x324c1b087930f1a 0xc7c07c809b1ce2 0x1fac14a85450656 0x10fc454889f08a2) (w 0x1074024889d0996 0x17c435986670976 0x192c3a5853d022e 0x444457837d025a))) (q (q (w 0x1a4425f88b28137 0x22bc3a584cb087e 0xdf40888117113a 0x26c45640498092) (w 0x10ac3b040498092 0x47406484608137 0x10fc2a487930df2 0x12a44d780e70996)) (q (w 0x124451809b1b7e 0xae408888af0e96 0xdac33840498822 0x40c3d941118a12) (w 0x1d146ac8dbe8573 0x124673437d9096 0x4b44578445083b 0x339c22244bb8c96)))) (q (q (q (w 0x12fe325812d115e 0xa740c6808b04a1 0x12fe26e84be84a3 0x128469a874507cd) (w 0x111442584bf0a8b 0x12ec325812d115e 0x157c1398588888b 0x12ee2f485ed07a2)) (q (w 0x12fe23880d90901 0x28022d3c0671e15 0x11ea2e8c46d0942 0x174402183e90092) (w 0x174623684a107a6 0x19b20e2c4450389 0xc3c35945e98a32 0x192c5328635022e))) (q (q (w 0x153a187c667025a 0xbcc44d836510ae 0x227418a813f01ce 0x18d408b86b3115a) (w 0x199c096864b14ca 0x1acc2f4830f1172 0x18d408b866708da 0x4fe532812d0c96)) (q (w 0x26ba187c0df1851 0x9c27b8e870972 0x12404b83f1082a 0x23fc67385d1061e) (w 0x25e353812d0c96 0x33a418a80b70775 0x142459b45e98ec2 0x299404b813e8cdb)))))) (q (q (q (q (q (w 0x4fe2718dbe812f 0x150a15cc1090571 0x342c546718a12 0x7160e288ae8b17) (w 0x3a3c3e246d3812e 0x128436947398c6e 0x1744187847c8da7 0x18da3a5c46d0942)) (q (w 0x1354458474d97ce 0x132c3a584451016 0x1a2c617474b914a 0x32b413b8a408ef3) (w 0x1ba23c1c63d0d06 0x128c23d46e988da 0x27ac6af479588da 0x1d2c26586e88f3b))) (q (q (w 0x4fe26c813e8dd3 0x23fc743802707e1 0x1e8e1b28d328e97 0xe8a3d4c2770bd9) (w 0x157c0dd47b786ca 0x1ef610e8d088377 0x12545858475021d 0x117404347cd8a36)) (q (w 0xa941bc8dc4810f 0x34440a4379830e 0x3a4077835c8fb3 0x3be1ea8dce81d3) (w 0x166c25e8ed91841 0x158c0e18481082a 0x342423880db159e 0x157c0778ead0ed2)))) (q (q (q (w 0xb9617286c886bb 0x7bc57b827705cd 0x16fc3df80128d93 0x191c2c48587086a) (w 0xabc238862d139a 0x8a411580110abe 0xb9416585668453 0x157c23887770452)) (q (w 0xb9606d82ce8453 0x8c40e1856504a6 0x44157855f03de 0x16c43d441ef8452) (w 0x8c4165867d0aca 0x2f436482e70c5a 0x8a400882af016e 0x7bc2c38589086a))) (q (q (w 0x94c16740bd8abe 0x4a129c1c30aca 0x307a2b2ca550c7e 0x30431685650576) (w 0x94c1188efb0d92 0x16242c38435017a 0x34008822903de 0x3ba008c2af0abe)) (q (w 0x3ab41dd40bd8abe 0x157c2c3858503e6 0x1dba060c1dd0022 0x159c0e381ef83aa) (w 0xe2c0e185668453 0x13c36482e70b7e 0x157c11481f30b12 0x3040ee8011055e))))) (q (q (q (q (w 0xd7417684908183 0x3bc75685630b5a 0x46008855f0182 0x24fa060c3dd1b9d) (w 0x18bc46f40ef8c5e 0xaee317889684a7 0x21021aec6450b39 0x2bfc4a244918c5e)) (q (w 0xc645974565907e 0x18b64f68a2a8b3b 0x24fa322c6331221 0x137c2c5467d8c66) (w 0x1b26237847f08f6 0xc1617382af0609 0x1afa3b7c28f15b9 0xb6a3bbc64110de))) (q (q (w 0x25e435f80d50ade 0x138c3f340d58dd6 0x3e453442db89b2 0x1bae7908ebe8adf) (w 0x1d21c0c68f0701 0x38418740758486 0xc3e25581b88487 0x85a1f9c4a507e5)) (q (w 0x12bc1f34217895a 0xd5e23683568f53 0x109a3f0c6a31d69 0x12bc32b44278b2e) (w 0xede1eb83b68b2f 0xd7204dc42d0135 0x61c53b435d8c42 0x141e2af850687af)))) (q (q (q (w 0x1e0232bc28f1519 0xdc412c4781880e 0x225c2ca893e84b3 0x24fc2c789288fcb) (w 0x1fee1c58b228fe3 0xf9a401c00b03dd 0x8b41e685e51876 0x201e07c8a1c900b)) (q (w 0x7c2413c6a313e1 0xef40078a4707b6 0x11fc2c0841508de 0x21a0f8c55f0906) (w 0x146c061408780f6 0xd945ec854e87b7 0x51606c8144905b 0x20c61b58b7715c1))) (q (q (w 0x225a19fc33f19e5 0x10a46104833802a 0x147442048378c86 0x20ee1fa8b711222) (w 0x3e43a18a5b1921 0x11b40dc483b9076 0x144c28c8c21094e 0x210e3a88a2a894f)) (q (w 0x2a72424c9cb1081 0x1e5407384e70f92 0xbe445884a7062a 0x237c65c894706ca) (w 0x225c17988c905f6 0x214e14a87b6894f 0x30842378b790239 0x12b42ab845f08aa))))))))) (q (q (q (q (q (q (q (q (w 0x2a743e484e7032a 0xbe445882fb11be 0x2324253891101f2 0x214c3ff889705e6) (w 0x1d0c37b89610ea2 0x129c488883b07ea 0x237c17988c906ca 0x251a0cac89705f6)) (q (w 0x6560ca84559972 0x117e29e80bb13f1 0x10546384195832a 0x16440e987a2894f) (w 0x20ee1658d088f47 0x212607380f11091 0x147452e88431081 0xf4431385731092))) (q (q (w 0xb440ca81fd110e 0x60c05f81808ae7 0xf5404582770ed2 0x12c42c485070b0e) (w 0x3a5a13bc55f031e 0xf0c1c88585009a 0x3ab413b81cb0ade 0xb440ca81fd0abe)) (q (w 0x1ffc27c818f0736 0x1b2c32b89851082 0x15cc17e891101f2 0x199c1b287a31252) (w 0x17c41cd82d103fa 0x2ff20c7c1950522 0x63c22a427780be 0x63c05d863a831f)))) (q (q (q (w 0x27e205dc53d0962 0x2ee29e80bb1322 0x2c4a0c7c2ed0259 0x24a42d183918b22) (w 0xb040d78d090ad6 0x1d4c3ab89fd0f62 0x115614887c9165e 0x139c10b8a2513bd)) (q (w 0x117c0ca81fd08aa 0x2ec46486bb057a 0x63c2588c0b128e 0x1ffa0c7c0bb1192) (w 0x4f4410419580be 0x232417688b101a2 0x2ee0c780c90176 0x1da44c581c719b1))) (q (q (w 0x1364642413d8b02 0x12ac1f8418f88de 0x11560c78e0d042f 0x4f422fc6311161) (w 0x250c2558455008e 0x38341f3413d8176 0x4f6255813d031e 0x1a1c30482f50d6d)) (q (w 0x13e428189470d06 0x257c16b848b06b2 0x18dc3e287b90e42 0x6fc2b585670c42) (w 0x22c468281d3112e 0x115631a891f0c62 0x18040df8e27127d 0x21e40e98575112e))))) (q (q (q (q (w 0x257c24687c10f62 0x320c0e580f90f72 0x141e31b87c50e42 0x141c494835d1769) (w 0x12340e584f90786 0x283c6418d790456 0x9044588821000a 0x23f411983230652)) (q (w 0x237c07c863510f2 0x1ee44af87c50e42 0x334199435d8c6e 0xd7439586c510c2) (w 0xd6447e8935073a 0xd8c420835b06c2 0x11540ef435d91be 0x1b143888c830402))) (q (q (w 0xd6c1b0872b0e4e 0x1c846d3835d074a 0x1be400d812100aa 0x1d3466a8739128e) (w 0x14f449a88fd01f2 0x237c31b87c50eb6 0x283c0c38ea88403 0x32c06688211162)) (q (w 0x1ffc49f8d4710f2 0xa1c145828d112e 0xd741d282010466 0x48400d80551b4e) (w 0x1d6c39086f91082 0x33544a387c506c6 0x237c39c86370e9a 0x80607c853d11fa)))) (q (q (q (w 0x1bbc37c87930cd1 0xa2e3108c6c850f 0x10fc23381951809 0xee620803a832b) (w 0xd7607c85030931 0x4d6321813503c9 0x1a0a0f2c2f11191 0x2aa1cec6430a52)) (q (w 0x1b2c4a34417882e 0xa9409b81668933 0x34dc44841378142 0x247c6ec80f9128e) (w 0x12ac1f188c91222 0x36c261801111fe 0x15403587690392 0x1f9435587751a12))) (q (q (w 0xa9644b85931252 0x1da425e82b31935 0x21e47568c0d18ce 0x2eda283c46f0abe) (w 0x140c42089471c3a 0x326a2b9c8790a0a 0x23244208e8905ba 0x330c07380f901e6)) (q (w 0x12e441080d10ae6 0xb424084df097a 0x11bc28388b10392 0xf0c1e689111842) (w 0xfc415383eb0942 0x1dd421486ab054a 0x164c49488791a12 0xa9644b87e508ce)))))) (q (q (q (q (q (w 0x20842b980d10329 0x22c426f84bd0972 0x342401681c70902 0x11bc231891f0eea) (w 0x656214844f1842 0x34dc4a388370d01 0x30c472986ef06b2 0x6540e480111192)) (q (w 0x113c305860f123e 0x31c43ba8d0908c6 0x24a415287ff00be 0x6563f288970b26) (w 0x14a43eb8a3b04e1 0x72464d88410012 0xf0c283846f12b2 0x37642ea88371842))) (q (q (w 0x34242af8cc70506 0x1ffc02f84290eea 0x225c2c98929054a 0x355461842718fca) (w 0xad432384e88507 0x2f4476c82311842 0x10a43ba855f10f2 0x9c41418946854f)) (q (w 0xa9c46482a50ffe 0x1f9444b85931252 0x12ac4098c2084e3 0x654138891f031e) (w 0x164c49487e50852 0xa9c0264195912e 0x9c61e8855f1772 0x164c49481951222)))) (q (q (q (w 0x186a0cac7e5112e 0x113c0e583eb00aa 0x34dc69742839d4e 0xa0c610818f123e) (w 0x342421481af01f2 0xa9c46482711222 0x65444b8dd9128e 0x3084283845e84e3)) (q (w 0x9c41e683d50852 0x120460f8d8c84e3 0x11c4114845e8507 0x291c12784150506) (w 0x21e41ea8d090ac6 0x158a141c2710abe 0x19460b42a59c36 0x12ac48f88f30ffe))) (q (q (w 0x291c2d085a3054a 0x4468481af0ac6 0x9c449f828308be 0xa0e0ca88970abe) (w 0x1b1c15acd5d0045 0x18da16ec0050d7e 0x3ac66a4429832a 0x1d6c6a586c510c2)) (q (w 0x18dc3e286f90c82 0xa5c20f826a88bf 0x21843978b9300b6 0x96415186c30d8a) (w 0x25fc4e187b71312 0x3d4075875b0e42 0x1ee43e1831d0652 0x18dc01f87390f8a))))) (q (q (q (q (w 0xa4412e429786ca 0xc4bc8d430f4a 0x127220fc0f505a2 0x5c3b483dd081a) (w 0x72c27c85c1083e 0x2bbc6e98d9116c2 0x2ce4410833301ae 0x24a449a823706ca)) (q (w 0x22c4078884101ce 0xa5e22f829687bb 0x1ce407a863107ba 0xb4400189351222) (w 0x1edc3908259007e 0x25fc4d687c50eb6 0xf7631b87b912be 0xc39c80f5052d))) (q (q (w 0x3c0d5429785a2 0x18fc47b83cd0026 0x98c26586610c46 0x9742f889f50d6a) (w 0x1c5439187ab080a 0x350c0ef80170e1e 0x2bbc6c88b610396 0x18d429e83dd0666)) (q (w 0x262418c86670736 0x18c411b87b912fe 0xb44001873901ea 0x2ce43ad87b704b2) (w 0x18dc3e283650e42 0x18bc2b68297007e 0xf6403187f88357 0x101412e8e11052a)))) (q (q (q (w 0x1c543c887230f56 0x350c0ef80170e1e 0x2bbc6c88b610396 0x18bc1ee833309c2) (w 0x229c40c888d01ae 0x257c4d689071072 0x8dc3dc897f1312 0x3d431880f101ce)) (q (w 0x96416880030e72 0x1c8459c875b0f6e 0xfc31b87c506ca 0x9c201fc1ab052e) (w 0xa445fb40638c5e 0xd0412188ad11ca 0x128c27c847f0ba2 0x1ba44598705062a))) (q (q (w 0x35e073846d0da6 0x6ae08e86250245 0x13ec1fb89f509a1 0x5ba0efc4cd0a02) (w 0x154414c416f865a 0x22c40b7889b05e6 0x28941224259888a 0xbcc40584ab09ce)) (q (w 0x1cec0724245915e 0x1ea43278437005a 0x154c2eb85a30ad6 0x12409f84e30a96) (w 0x9140a382590996 0xa444518a031056 0x1a9c45988ad012e 0x111445889f91816))))))) (q (q (q (q (q (q (w 0xbcc43f8117113a 0x15e204bc4ab115e 0x192209fc5c7039e 0x45c3af41cf83a6) (w 0xc7c54e42458c6a 0x270c21281de84b3 0xb4c3ac81d704bb 0x75e07c82850746)) (q (w 0x97607c825d0eb1 0x1be46ff801b01a9 0xcb40ef87930e42 0xe7c1d087270e5a) (w 0x226c0eb80f904b2 0x4b431a8117113a 0x97206ac8a9113e 0x3543a887551ca2))) (q (q (w 0x3e4096889f1152 0xe42b740d59136 0x259407c8121006e 0x1b74393403781f2) (w 0x1d441d18295050a 0x6c090825917c2 0x914454803712ca 0x2274195889b01f2)) (q (w 0x2a740968635022e 0x3e431a8117113a 0x9f450140379136 0x75e0f682308073) (w 0xde01b8635012d 0x25c60586e11165 0x12c431a8117113a 0x33044564037806e)))) (q (q (q (w 0x1b4c4594037806e 0x228c4fc8693012f 0x1243a54037806e 0x97603683f0848b) (w 0x26bc3ca84df0489 0x1acc0d6884b0e8a 0x4b432585f10c76 0x1d8431a8117006e)) (q (w 0x17c431d86b3035a 0x45c01b812d0c96 0x189c2d041ad8c6a 0x2dc56d4245892a) (w 0x45c44e83d305be 0x104c2b542718c6a 0xa661f683e7043a 0xb441388009021d))) (q (q (w 0x43e0d6829907a6 0x976732841304b9 0x6b412e82b9021d 0x9c673d87ea821f) (w 0x18d408b889d08ba 0x9c215cc037114a 0xd8c15c83f100de 0x125c27c852f1056)) (q (w 0x97416f8475021e 0x1acc0d6829907a6 0x2274096864b0c76 0xdc4528635022e) (w 0x30d404b410f8be2 0x19b204bc10f115a 0x25c783410f86d6 0x11b4556847e812f))))) (q (q (q (q (w 0x1be404b887f01ae 0xdc45285430f26 0x45c44e86e909f2 0x15aa06bc12d0c6a) (w 0x17ac113859b0626 0x18844d782e30d0e 0x1acc4258a470e8a 0x1ecc1e580370c76)) (q (w 0x45c17e8d4f07a6 0x25c12283d10c6a 0x6b6096864b01ae 0x317212ec4c10189) (w 0xfc4014856b0b46 0x6b460887eb083a 0x353c3d988a70b22 0x91417e83d307a2))) (q (q (w 0x2294096864b115a 0x35c43f86e9006e 0x25c31a8117113a 0x116c5538e5e835b) (w 0x43c38b882a848b 0x22942b38627092e 0x18d408b889d006e 0x43e06b80970dd2)) (q (w 0xa3c02f862d1055 0x26bc3f580e70e2e 0xa41f8837d08ce 0x309c3d98245021e) (w 0x30d417e88b31a9e 0x22740d680d710fe 0x25e04b8635022e 0x10ac22e88451b7d)))) (q (q (q (w 0xfc41f687eb0092 0x336206bc05500be 0x159a087cca70b2e 0x6b631389df0052) (w 0x202c37b875915b9 0x11fc06482430246 0x1ea41f88047035a 0x7f4148810f0092)) (q (w 0x4b431a8117113a 0x1241f8424381ae 0x48406480550906 0x25c45180f9023a) (w 0x1cb41468c3c848b 0x1bcc122889a84e3 0x90e12188ac848b 0x90c43f82f30489))) (q (q (w 0xd6c1b08270848b 0x77c179889b01aa 0x21fc12287550f16 0x227c45488ad0486) (w 0x229404b88a3025a 0x18d408b889d006e 0x226c64a88b281ab 0x45c44e82f3186a)) (q (w 0x228c01b88a50c6a 0x19a208bc0d5012e 0x4b63a887591386 0x30d445986d71145) (w 0xdc452809701aa 0x1ea4024810e8487 0x12608b82430786 0x150c06484cb0905)))))) (q (q (q (q (q (w 0x12437787870246 0x35461a88b30a06 0x25c4518037114a 0xde08b887f01ae) (w 0x12619684d50f1d 0x25e28289ab0ef5 0x26f206ac3650741 0x18d44c940d789f6)) (q (w 0x3c443434037806e 0x42c2978b8a822f 0xde01b81c48487 0x15ec2e081cb022d) (w 0x6c6a441178aee 0x712122c48f038b 0x14144ad80f316be 0x9c62388480838b))) (q (q (w 0x2c2214cc4670781 0x62c35e425584aa 0x35d43dc42b98a46 0x151c11b842285a7) (w 0x2dfc4c4836f1a7e 0x25fc4e18ae10222 0x1f143dc87c30eb6 0x242a088c36b1afa)) (q (w 0xb8e20982df8856 0x20d218fce9916d1 0xcce1ac83871526 0xda19ac335006d) (w 0xd1401b436385ea 0xdf6319803686df 0xe7e28a851f1215 0x2eea1e0c05107d9)))) (q (q (q (w 0x170c53f43d981b6 0x1be44e185bc87bb 0x1f143e183d30942 0x103648f80c90c6e) (w 0x244220ec0f908a9 0x1be409080f911fe 0x1220fc6370f8a 0x24a44b681d31906)) (q (w 0x17447f82831222 0x1c8447e8aa1083e 0x65431b87c50df2 0x74c6ba4005912e) (w 0x38415e8004883f 0x1ffa002cdcd1042 0x138c4bb805f0aba 0x145428f89111842))) (q (q (w 0x1442211c4f90a36 0x2c3c4944425893e 0x3084229865d127e 0x11b424f84250372) (w 0x14140118ba48857 0x1b1c47f89110d96 0x33c37c89c31542 0x1f143e180c90196)) (q (w 0x23f449a863719aa 0x3c41a4444581e2 0x30c1ec847e8693 0xc3c610445388da) (w 0x24a432e84530a26 0x2444236849f0692 0x1ab44a38499127e 0xe6c222891f0d32))))) (q (q (q (q (w 0x4f420e430f9082 0x10d4342413d9222 0x6e421187cd1842 0x127c212894707b6) (w 0x210407882d10856 0x10341ec41b988da 0x4f40dc834991fe 0x1418782831252)) (q (w 0x1644b8dcd032a 0x6e642080f11a59 0x4f609e82831251 0x65400283590372) (w 0x65409e40059b9a 0x147455e41b99b9a 0x4241ec83568507 0x140dc83490506))) (q (q (w 0x2e542144005832a 0xd220dcc89700be 0x140dc87ff0332 0x6441a44199832a) (w 0x140cc80f11082 0x65409e8dcd032a 0xbdc4a140059b9a 0x14c40c04005800a)) (q (w 0xed447c413d9c3a 0x6662958b408323 0x19f20dcc011006d 0xbdc01b42838d3e) (w 0x37c06c81ee861f 0xc3c1418a668693 0xb644b18c308507 0xa0c3548a6686af)))) (q (q (q (w 0xd5e07c83568507 0x13f21dac633061d 0x18cc05d43db92f2 0x7ee13781fa881b) (w 0x2e4a137c95316e1 0x1494497441d80be 0x109614185408847 0x11b45c58b590845)) (q (w 0x14944d744239a6a 0x243400a80ee8853 0x10ae1e783e681df 0x3be14180ef1279) (w 0x18bc4978d35127d 0x7bc4e884b90a5a 0xdc607858119ce 0xa0c49e842501de))) (q (q (w 0x132222c0ef0942 0x250421183d10abe 0xdcc49f86eb0942 0xb444b2862f0c6e) (w 0x108e37b87c301e2 0x20f407780f11a39 0x20f40778423088a 0xbd4141893d088a)) (q (w 0xda077c425006e 0x3bc46282f585d2 0x3be141893d0c62 0xba4211c631006d) (w 0x14402283e885d3 0x43408281ee884b 0x11163178c20820b 0x1f82229c62f123d)))))))) (q (q (q (q (q (q (w 0x9c1fe4345868a 0x117e69f84d688ab 0x241223ac015120d 0x2afc01b4497802a) (w 0xb2c0f88c708933 0x7c62af8d091d5a 0x382224cc499109e 0x157c52a8805137e)) (q (w 0x1a7445e89b10d36 0xe9224cc63b0932 0x12bc24c436986d2 0x290c70589828933) (w 0x127e008837c893b 0x129c52342a7854e 0x2b3c0f7855f147a 0x19d405e84a78abe))) (q (q (w 0x18ec359855f045a 0x2f61cd853d054e 0x2f2153c59b0ac5 0x12a467740bd895e) (w 0x441798f3e8983 0x2f624c80bd0abe 0x2b1a266c37d11bd 0x2f400880371712)) (q (w 0x1332268c49905e2 0x2362266c01100d2 0x13864e686430b76 0x13a62f185e50975) (w 0x17b427089b1094d 0x128c23683b709d2 0x126426688d10182 0x77405e855f045a)))) (q (q (q (w 0xbc424c40bd89a2 0xa426040bd817a 0x31c4684824f0392 0x2ea060c4990022) (w 0x18ec008869d06fa 0x241403486b2894f 0x44178863b094e 0x26c43498ad4894f)) (q (w 0x18ec0088037094e 0x1a434e8904894f 0x134605d891e899b 0x127e24c80bd093e) (w 0x127c03484ad1209 0x2f400880c1094e 0x18cc26840698932 0xdc0348b890183))) (q (q (w 0xbcc05e84990022 0x298c24740118932 0x2f614a836880d3 0x123e14987af0189) (w 0x1266512814503a9 0x77a24fcb5f0eed 0x183461d44a78356 0x305c139804507de)) (q (w 0x157c00882d115d2 0x138617c803687df 0x3422172c2b305c9 0x381c72c44e980a6) (w 0x13ec24545079c16 0x3e418c8a228a23 0x193411c83a48a27 0x1bc437b89690eb2))))) (q (q (q (q (w 0xd6c12c42398656 0xcae14a89c684b3 0xfba28ac97f0a9d 0x4416883470b7e) (w 0xbf21a3c63b0abe 0x12bc0f8451d857a 0x147e23786da83e3 0x2052291c6890f05)) (q (w 0xe540c0452d89e6 0x21c3b343958116 0x1e450745419822 0x2c7a03cc39502ce) (w 0x3e461b43ef87de 0x77455181f08aa3 0x32740a04553806e 0x8a20a0c459089a))) (q (q (w 0x35da2aec4710c4e 0x100a2b6c45b0c1a 0x327c61544038016 0x1ac0cf896b072e) (w 0x170400884e905a2 0x1d9c64a8770833f 0x45411685d9033e 0x67e274801105a2)) (q (w 0x2414469816f102d 0x100c278819f09a2 0x13a4299856d07e2 0x15741e689b30d22) (w 0x11b42388d19182e 0x44168862708de 0x132c17b863b05f2 0x11fc0ee8c0c82df)))) (q (q (q (w 0x225a0b7c16f07aa 0x24b45e6419f9c46 0x224a116c3a5165e 0x8b6116888f01fe) (w 0xfb4208806508d5 0x1a240f842f787ce 0x18ec17c83ef0c76 0xdc2a9816f0352)) (q (w 0x5bc41d848282df 0x67c441416f806e 0x23441968814833f 0x4c00788028353) (w 0x5be257816e83e3 0x287217cc00f0805 0x150a1cbc4fb099e 0x12e40f843ef96ca))) (q (q (w 0x18f4344853b0cc2 0x85476f81f48807 0xb4421a85e515d2 0x7d60b782bd0022) (w 0x11ae26e84ef03e1 0x13a63ef872116e1 0x157c1db846b0f29 0xaf453384cd08da)) (q (w 0xede25789b302de 0x7d44df84c11215 0x1f46848a550f7a 0x12bc2af816f057a) (w 0x2f5463f82fd0376 0xaf400882d1076e 0x13f46e941bb82de 0x157c0dd8a4683eb)))))) (q (q (q (q (w 0xedc5088c70876f 0xb4434a82fd0f7a 0x18ec0b782bd0022 0x104c55381c8876f) (w 0x89c15385631a12 0xedc35982fb068e 0x157c0dd816f057a 0x1b3c63842a78c76)) (q (w 0x194417e87bd0c76 0x5bc15e801105a2 0x5bc0dd840d054e 0x5be22c81f08023) (w 0x39c2008c4af0021 0xfd20ddcbeb12a2 0x1032153c3650e7e 0x2b821a3c63b0d3a))) (q (q (w 0x2b5a1dbc36b1432 0x11c40a0440d86ca 0x11660c78c8507e2 0xaa622d82a91cbd) (w 0x222c260cc0b1131 0x13f62798a24899b 0x1cb43398f1707dd 0x1c1c57081750612)) (q (w 0x1f7c142828d0eb6 0xdac2848c611866 0xd0c01b43098b86 0x14ce21987a88687) (w 0x225a274c4e91699 0x29021dac3b517aa 0x154e295895d086a 0x11b42a98f4708f5)))) (q (w 0x225434780151112 0x225444c82bb076a 0x18bc44a4553876a 0x18bc419455d876a) (w 0x2254250856d9112 0x2a9c553076a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1491011),(2,1135013221117526140),(5,119860593524869),(7,119860593524871),(8,2040039),(9,119860593524883),(10,16979533911),(13,18790662149),(16,10920940892388331790341),(17,1010265461698437987236542169117),(18,1157564208629350464),(25,240186664193203373460479533084),(26,103374078517964623246032903),(27,1474612),(28,797206958871945247),(29,421967749342211455522532582621320298250244),(30,14093884491596093415511),(31,2576165633193640807843323886100520),(36,4612122911576070422557),(38,8523413684433464918167),(41,17047003262),(49,1135039612752035961),(52,3579091739247999762454),(57,16174997711),(58,1207024624592855044),(60,347124904149781452896249896242654462771345),(62,1139537711398051893),(64,547235087936270812604686991493),(67,7563885733583007129735),(75,3579082729298824781846),(77,136903627776207),(83,74960153112659740337406072),(89,7969961827575153213576),(90,1878015339741216787),(93,138555177050236),(94,34156213174242234870497297),(96,138555175993397),(97,999917878962176135),(98,10920981455571303825425),(99,14497218695),(106,1441221704109490231),(107,436899747497435206),(116,262463238002884740210099412996),(119,16107708528),(125,132505782591621),(126,436899747228737567),(127,122113314206249757130063927),(130,1080982120351064196),(135,136903963082920),(136,933445176927096136221992689695),(137,117659959279767),(139,7261734054629727131314445500604486),(141,170975534678024),(150,176480139878479),(153,1144034166146474110),(154,5172608729671458909241187981582493),(155,32071438929596323254228307310650990729),(156,53171412006152339592386521244270780445),(158,631411988293118629725665968270),(159,13208377720715449065513),(160,8302016733900568805522),(161,136352328122421),(162,120960775856275),(170,9371765736939972976680),(173,77380661420840224095264902),(175,9298154414233064145051),(180,544759509646406076895413289100),(181,626464157218677831915835392145),(182,1004421478052577416),(183,1080987620258488526),(187,138555109081141),(188,1072087508490764745174706987016),(199,1843419),(200,16644776003),(202,1134999473396588649),(204,9408956492909435781240),(207,9298023796647515365416),(208,51509735027119074660969475826635653124),(209,138554573168781),(210,9445877012551230136485),(211,16912310325),(212,7896071240446439505981),(213,15090697708023262289940),(214,116010557702281),(218,1315075283132653572),(219,1315079681447600132),(220,15503646772),(221,4169401060402500108305),(222,13208904641869636984870),(226,6937277362911205783909408464011295),(228,810742502202318980),(230,1396185707164590121),(231,38387453524891682654838825),(234,80273342496881),(235,6863013048720970498183),(236,8523251546600273862791),(238,163),(239,1010265462141191375150966825026),(240,10847144912193109417990),(241,59848285192545700758487175),(242,1135044008248049718),(244,7181353014),(245,436900846270332936),(247,131951194325124),(248,131956026753228),(250,8032780027623381437812186888495159),(251,1035923583082487942),(252,1035927981128999046),(253,1035932929870848134),(256,623979812814510683765540053047),(257,628943056955173708860022513686),(258,124825465155388385798840342),(267,15101198472),(268,626472622134718654160500687036),(273,435607954930828453739312737378324975894534),(274,311992928758686608703401328670),(276,1080988167530758278),(278,1000352274663350228308606795831),(279,17614238568165740544017971682778382365),(280,102266259734690),(282,11807303351597028188180),(284,1265580220942393389),(285,8375677594009993519254),(286,1540287703718486023),(287,9408979019154379514015),(289,140202162446495),(290,56830176156968597671105409694923145234),(291,8302034753247350333585),(293,8338919208353233346708),(294,8376897640729629046573412863066116),(296,515044718680813029445344657553),(297,138551350992960),(298,130302598029444),(300,562985691509088278),(302,13023910279974192709649),(303,93096623225802064879067172),(304,4169401061502011752465),(305,544992736026787920),(308,138549739823144),(309,479170744036687511012086748975743252226077),(311,69825498374175),(312,14765162643),(315,3837138962656239206417),(321,16711688304),(323,154489907322959),(325,138004884005037),(331,314473343895708103675260362781),(332,132504440086673),(333,140202430685341),(336,131957436235919),(337,14905446628856040898589),(338,124258572877960),(339,38387564200847579160256567),(340,132505648341161),(342,1261055728110968861),(346,67798660490777699302040510613112242205),(348,1148541613997547677),(349,138549740380200),(351,17114833145),(354,153941627822135),(361,207263780757542),(365,1117016417478754424),(366,3925084980185476490402000250748499459504652292),(367,8043744301370278731862),(368,1337629569448730662),(369,8744738593318865789014),(370,103366241058963),(372,12953510009),(378,12953509940),(379,72543814313637051092222087),(380,981900731069595794),(384,75264487527891005329907766),(386,74960485221615859089588374),(388,2576145826152975325735737513730070),(390,9372031483412244439205),(391,16711688244),(392,15839420580),(393,136903627415685),(394,136904097587350),(395,1842008535035191302),(399,1148557008100139170),(405,34155733495845923638968337),(408,307041168638452088749129302044),(409,6288178391236706028203118634131497),(410,869298643609600052),(411,869298643609600157),(412,15237582624166085664855),(414,544992735825420343),(415,9335178530957926088861),(416,140204444623063),(417,106115556941876),(418,139104395731125),(419,136904298922037),(420,131951932645510),(422,851279847053607069),(423,1148557009375109293),(425,16980386011),(427,391843406902771729),(430,38387564200849228427616297),(433,12953395252),(436,34156213174242234870497328),(439,139101174472756),(442,1139528366354800704),(443,869299743725289634),(444,477898356109135971996419629198),(445,1153061709117382719),(446,1474685),(448,1148557007093506231),(449,869299742987010207),(450,7342659925882862485639),(452,860288145685758111),(453,1148522920622260386),(454,1540345430897573975),(456,111225861386506744732450857),(458,77077212143019243320066193),(459,436899197472710678),(460,8228238767553697669253),(462,1153061707037786271),(463,9408852910117939150934),(473,1585329197751574557),(474,136902151045160),(475,4685981958109330374687),(477,896305396087570564),(478,950348591616016516),(479,124804368744580),(480,118758464094343),(484,122414069709929194960519174),(491,549700692145365843257385468049),(492,1135006621899997308),(493,2576128492272046993798201084141572),(494,314470925970277394524391735344),(495,1035945575865442438),(503,4685968444013859799102),(505,1153045214430683343),(506,1396185709312221239),(507,15053020595190753755202),(509,923326993851793540),(510,932334193106534532),(512,986377388634980484),(513,77078356174462170498187452),(518,4686035980413466746902),(519,572008833883758614),(523,66800826302577616448790670),(525,869294791694139432),(526,544992732268101649),(527,1860043276791767081),(528,468430991934283783),(529,1474681),(530,118761215811719),(531,4575283464424686731308),(532,1148538315999994006),(533,118761216139399),(536,4685909879623765975069),(546,1135026966690889849),(548,138554573078737),(549,77078356174462170967818414),(553,138553498476640),(554,7637681711578803675270),(555,1153060607593480380),(556,1013430876934258824),(559,58488547095799759462933123253595029532),(560,16711868564),(565,139104328851662),(569,1148538315999994054),(570,1139537163924217958),(579,13208377724013983899686),(583,34156139369251539911999505),(584,138549069291550),(585,118761148448903),(587,1139533865389334624),(588,990910675814498417),(590,122113314269300151913193513),(591,983027764680769056539849072669),(595,58491711198744486762382038505126961172),(602,269899643983874462136911577092),(605,1144046262788219086),(607,14765236371),(608,9187491977382046187560),(609,14496727187),(610,111225344864159681416273961),(611,1720444884026351671),(614,9187451418594301968424),(616,138555176222816),(619,307041169708493860410606764060),(621,38387564200849226951163935),(624,16711491636),(628,572017632325591071),(629,34155991619637123955720200),(630,38387564200847577012576287),(634,139101979517073),(638,139102717714565),(643,8194885795656482901275040144597036),(645,1720444884026613847),(646,188022595969055),(647,9445881515601102094555),(648,1540284404982276118),(649,6973261108767611027464),(650,1860056472474886199),(651,9445872497402972487837),(654,105565331456053),(655,120411020042388),(657,9408979025201693687970),(662,1139532216121606172),(665,136904164638927),(666,544997681681367081),(667,1144037465621446814),(668,7748447736166234202205),(669,1148557009912176828),(672,4381508087839210833249764574896192),(674,1139530566922272930),(679,1720444884026400823),(680,117658347823127),(681,106114147401768),(684,1441214007528095761),(686,106114147393576),(690,9372062969021512474689),(694,117659019452456),(702,436899746758705172),(704,14496997523),(705,1126024165750923445),(709,98966516703367),(710,215421515587522926698720968708),(717,1135039063399170220),(718,1441255792191217705),(719,9408979020801700765858),(723,114363102208135),(725,1639378441399271468),(729,76171182090799398109118629),(730,76473302838228012242469020),(738,1135039061989884052),(740,1445724207111176252),(741,8194407950801318875095517500932140),(743,1441187617906696221),(745,37783101313557161721692201),(747,37783101313557161721536541),(751,139654889193593),(752,756683909819277361),(756,9187478466033005797508),(757,1080995317645164718),(759,123709488226454),(761,792359307813599686294403252265),(762,3837138962656104988680),(763,16980582641),(765,12987016794579311231025),(779,121509860581509),(800,153934379589637),(802,138552827101237),(807,1135044011402821780),(809,153935184994309),(824,1585336894333091871),(825,4685968444013859700798),(828,972876486834028676),(848,127007552839815),(860,1751936540138848260),(862,1013431975908999325),(863,1787965337157812228),(864,139102717714579),(866,1823994134176776196),(867,1842008532686258180),(868,120411020230791),(870,1121519465470361654),(872,423386197419933718),(874,3547445),(879,16711450772),(882,3481873),(883,3547409),(885,1080990365681393769),(886,1585336894333083677),(889,3449113),(891,3514649),(892,3547417),(893,3318043),(894,3350811),(895,3416349),(896,3514653),(897,3547421),(899,3547423),(900,421971238626495623837783361260723659489286),(901,1135030266232430748),(908,257509664014224383754369138696),(909,3547433),(910,3481897),(912,3547447),(914,572017632325894231),(915,1783483730447679532),(916,14942340130748496445506),(918,1842030525603495980),(921,270245117116448776),(930,981902929958592674),(931,14429642899),(932,1085498367919390769),(935,140204713124055),(941,3547457),(942,3579082729298288107551),(944,136904097587398),(945,756685010740740136),(946,1261122251249082439),(947,864771401797632064),(948,1134987379439861884),(949,14610298737421724516418),(950,1143994578694602878),(951,11806479192864413949969),(952,963850593599782998),(953,1860056472676524094),(955,119996218165282677155143698),(956,140204713058509),(957,1585320401323089951),(958,1139547059999326328),(960,307041169708493862060008423452),(962,819735405523927094),(970,16711909591),(971,139104395919508),(972,3481959),(974,631424986791600399434116333730),(975,37480722203628425615786028),(979,1008886589873487968),(980,16711811270),(984,3481969),(991,16175087821),(995,139103322177684),(996,1134992872366907445),(999,16175079560),(1002,4685981960310971154480),(1003,1148548761762881695),(1004,963856087936049173),(1011,1117012568181407864),(1016,9298240003512342618217),(1017,1396163717603188767),(1021,77380661380303427321823394),(1027,436900847076171831),(1042,1139532766213562525),(1043,1139543209829433508),(1046,572017630178148407),(1048,572008834085126175),(1049,756672915240050728),(1058,14765744344),(1062,1116968032187777040),(1064,139104932864216),(1066,9150242661430939549736),(1069,572004985794428959),(1070,972895730300788883),(1072,1823994134915096582),(1076,1153061708514320560),(1079,153937466695687),(1081,140754468380829),(1083,122113314269304002955452469),(1085,1396172513025007638),(1109,1441187618913329169),(1140,122113314269304002955452476),(1143,1135039063399170237),(1144,972891882010058885),(1145,34156139369260885760835601),(1149,1116972980930379896),(1151,1761428),(1153,5192923322692747408753945948192913),(1157,981902380337037398),(1179,84632998583164670072438792),(1188,1441187618913443871),(1189,1540287703919812687),(1191,626473226892776309469433274421),(1192,2892057),(1194,1148524020670759074),(1195,77380587521267341637304500),(1199,3383639),(1200,3383607),(1202,154485544902678),(1203,34088551628820),(1204,3416445),(1206,153937466810388),(1207,1720444884228038718),(1208,824256599484973119),(1210,51682885156884),(1212,1787965339640979460),(1213,1148557009912316094),(1214,1153061709319864540),(1215,3383679),(1216,6936791021115222950025),(1219,38387564223371075324862505),(1221,118761350144133),(1222,1148557009912430812),(1224,1157562001754161216),(1226,119309897498688),(1227,17114800321),(1228,2892061),(1229,1148557007965921468),(1230,5152286701149998147341654684778638),(1231,1157565308677881920),(1232,1157562001888608320),(1235,1148557009912299708),(1236,1148557007965921461),(1240,140204713124056),(1241,139104932995288),(1242,9445881521098123124895),(1245,16980517090),(1247,16980336856),(1249,3514721),(1257,115461566069896214288719937),(1258,38387564200831634563891248),(1260,292766964819157014),(1261,423386197285642262),(1262,61151627840759840220177423281523654704),(1263,116010557702276),(1264,34156213174255431560249392),(1266,226505905651792),(1267,262470492037476332793191841836),(1268,140204713058526),(1271,968383332164452484),(1273,139102919524562),(1274,123314603042287727034376258),(1278,3416373),(1281,572004985794330655),(1282,14765416596),(1286,3383655),(1287,77075699505508196780597405),(1289,18135842811236782081998860),(1293,227055460081686),(1294,436900847076171798),(1296,391848905870377015),(1298,120960775856261),(1300,118761014403220),(1302,6491007449612255085943938483675177),(1307,188022327394323),(1308,1950120765420961833),(1309,9408965508355497320607),(1310,124259579658373),(1311,227055460081734),(1313,1441221704109383721),(1314,1148555359906676799),(1315,138554573078732),(1316,1139514621721690274),(1317,3449129),(1319,1062275868309898563590751469634),(1320,227052842434582),(1322,16980394189),(1323,16980517028),(1325,3514711),(1328,3579091739246523301948),(1330,17181909207),(1331,2097401),(1333,153935184723973),(1334,11806488226453558583337),(1335,9408965508355296051359),(1337,1585329197751713809),(1338,193528073035868),(1340,153934379532305),(1342,14905446626656480772125),(1343,34156213156237184156172336),(1344,34156139369260889183748144),(1345,1157565308677881968),(1347,423386197420056605),(1351,154487894016080),(1354,279253416017051656),(1358,292768064666525718),(1360,153935319212039),(1361,16980582625),(1362,170435510198327),(1364,292768063391170577),(1365,292766964349321236),(1367,140204713058524),(1368,572010485164728390),(1369,1153061709319880894),(1370,1121513960731312182),(1371,100066162040855),(1377,62870636653085369849487502),(1379,138551350526005),(1380,4169428084752130891798),(1381,132505648357512),(1382,9371909852130196578344),(1384,100615985537171),(1388,1157565308677652533),(1389,14497276052),(1390,1441220604597764125),(1392,1441221704109490207),(1393,1720444884228038750),(1395,139103322177746),(1404,9445872500154570481824),(1405,9335115471769533063317),(1406,75564874335441879278280861),(1407,69824827367455),(1409,1153060609606951100),(1410,127008760733831),(1414,9372026932528314458153),(1415,4685981958108659130390),(1420,66497856797758229383905413),(1425,77380661380303427791585442),(1431,1441214007528095785),(1432,1657386792460812336),(1433,1153054010859307228),(1434,1116972981668618360),(1437,188029843726358),(1448,972891882613964935),(1449,990910679371653277),(1452,1148536666665402575),(1453,139102718148813),(1454,9150589481488032718968),(1455,188022797295635),(1459,7674638256169058181253),(1461,9408663734191356371094),(1464,170432825581599),(1469,972895731106177159),(1470,614081130122138649675026276472),(1473,74960485212607560323203220),(1477,14899929238),(1478,9445881522747390484639),(1481,66527432966152),(1483,9298163434072474353694),(1491,15973802199),(1492,117658750861398),(1493,9408974489713611079710),(1494,1076486769276010704),(1497,111225344864159680141066285),(1500,15503909014),(1502,3837138962656104972296),(1503,140754468700365),(1505,170427993604127),(1506,631425893485965129097560735903),(1509,23689609224),(1513,1148548762098712766),(1514,16980582593),(1515,972895731106373767),(1517,519972560299795235629690440237428496515116),(1518,292768064666255380),(1519,136903963369620),(1521,9408924967160811716770),(1524,16846127252),(1525,153934379515921),(1526,1117025213370474616),(1527,140754468872412),(1530,139104932995292),(1531,3579091739246523285552),(1533,1441187619047546897),(1536,1585335794821480477),(1538,436900846270316552),(1542,896315842521899142),(1543,14429888645),(1545,972895731106570399),(1546,237501021913168),(1547,8523413684433464918150),(1550,77380661420845722727334094),(1552,1135026966690889852),(1553,972890232742617221),(1557,572017632325910620),(1558,4685981958111478136924),(1560,1261055728110870545),(1561,4685968444011913281567),(1562,140204444623064),(1567,170428664832031),(1568,1396172513696210991),(1571,1612345848116158543),(1572,7674638256168252850309),(1573,1540300898059345942),(1574,3088737),(1576,1035950524204638342),(1577,188022998622239),(1578,1139532213034221596),(1580,7342560826347343609896),(1586,13288669265),(1587,14765744276),(1591,1585320400987488287),(1592,1933543),(1593,118761685827734),(1594,16711909524),(1595,815243901531111464),(1597,9408843898517549547550),(1598,140204712665245),(1600,10810269458237556883522),(1602,15101296850),(1603,15101296788),(1605,1035925232349929606),(1607,99516138307731),(1609,563003285842878486),(1610,572010484829003831),(1611,188022327394359),(1614,123709689569415),(1615,1144031963700273247),(1618,170430141284407),(1619,16711909586),(1621,4685936918815998222391),(1623,1585336894333091927),(1625,9297861653862831333392),(1626,9445881516150320775343),(1629,572010483352567839),(1630,13208440776058102145062),(1631,626473225859519980254772060317),(1632,16712081633),(1633,423386198426435604),(1635,140203236540623),(1637,139103053521060),(1638,68009715161149554038136982),(1639,1860034479222349855),(1640,193528073035870),(1642,66527432982548),(1643,136905372737751),(1649,1153060609606557853),(1650,1148557007965921437),(1651,1802455),(1652,136904097587335),(1656,9445881516149314142367),(1657,1139548160517439645),(1661,1787953244006555652),(1663,972895731106570390),(1667,15167987845),(1668,1892516),(1669,15503630505),(1671,138552827387990),(1672,123709555318932),(1677,15503917191),(1680,999917878961578119),(1681,153937466810376),(1682,14899929111),(1685,14093884491596093464663),(1688,139103388999853),(1690,16980304077),(1692,972895730904850567),(1693,15235514516),(1695,193520556818509),(1696,6198813155830516449320),(1698,1085498366040055973),(1700,262474421489161483201370275844),(1701,122113314174702019078856733),(1702,4464607518978239553577),(1704,995414278663618696),(1705,972892981991882885),(1710,119687567288493311217205314),(1711,77078245444448234050519202),(1714,120960373399685),(1715,1022421581635739802),(1717,115461787683043720836161598),(1718,130857387704455),(1721,9127469127),(1728,1540287703248461831),(1729,3300654586388159899674493626128887334977028100),(1730,279808000370424893023302664236),(1733,262463237744594295481530769412),(1735,2150098845719447346883892655210500),(1736,1720444884026400827),(1741,1761373),(1742,1396172515172605993),(1743,1842020080779714564),(1744,1860056472676524126),(1745,1697926886091186270),(1748,14905541226988472623148),(1749,1860056471401144375),(1755,123625283092460845251313668),(1758,1148557008100139191),(1761,623976489818163862212545265694),(1765,11363487112520337170452),(1768,11363487112520941248532),(1771,1720444882952626235),(1775,14610330271413866733609),(1777,3837386685926659776553),(1779,85837127677307999794470924),(1782,93096733982835397383069716),(1787,11363433064927097757716),(1792,1139534962619646084),(1793,111225344855152482161532969),(1795,14905446628856175190060),(1797,14905446628856040955950),(1801,16174653609),(1802,981897982156013608),(1803,633902378359572659780545953951),(1806,1148522919883980959),(1808,1860056471602651158),(1810,42540468493656437207782447438632296568),(1812,1261055727976570909),(1813,1135013217291386932),(1818,1265581320789745686),(1820,9150409306713055330424),(1821,9150296695278270144599),(1823,1544804498760589406),(1825,53332488675359),(1827,9408956492908697215096),(1828,614081130122143145027645145104),(1829,4103505915361204218941152340773624211686391849),(1837,1148555357825917087),(1838,5172628533689108663350128387793016),(1839,16174915748),(1840,1035946675913425030),(1841,5172633491494854327299237135769750),(1844,138554572955852),(1846,9297983259302731743356),(1848,1585329197751697425),(1850,13959225353),(1851,1071983718196207782),(1852,1441214007528112145),(1854,1153045214564942031),(1855,38387453479834795660140561),(1857,111225344855152483302383633),(1859,810733704968315012),(1864,153937466613780),(1865,77380661380295180246335647),(1868,1148557006153965730),(1869,1153061709319626942),(1870,1139543211507302604),(1871,1387212592636002324),(1877,851279296895164548),(1878,15168086149),(1882,140754468872380),(1890,572010484828979255),(1901,9445818463005819134127),(1902,153945588154390),(1905,7637672709877039988872),(1910,15090697708023262117892),(1911,1153060609606656157),(1912,77077249176143169047486504),(1913,2576128490155799620174094575067180),(1919,1153058405079580712),(1920,77380661434348271983411359),(1921,1121495824292298792),(1927,13023761630398553096200),(1928,1130507972356915350),(1929,1139540463332327612),(1935,8486511172590022500448),(1940,124809201172684),(1946,51682885140499),(1947,1000293939306801620495058313269),(1955,1139532215585407016),(1959,436896997979709460),(1960,4685909891720205729800),(1964,2292174757820739162940198124306436),(1968,1540300898059345987),(1970,8117414157133615865989),(1971,67103020796430335752716433)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2544196 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3bc229cc539006d 0x14c47b3456f8a62 0x126c08187628ae7 0x15741a288968207) (w 0xd161da88950846 0x39da15dcf470575 0x7661ea81d903e6 0x1a941f983531c29)) (q (w 0x20cc4448d3509ca 0x157444b83b5112a 0x9bc69c882883e7 0x20cc673888887e7) (w 0x108e1da88950aba 0x23c441484f90205 0x270c3f486710a86 0x98c3e1843f088e))) (q (q (w 0x154c1a288930c6e 0x132c0f9888b0942 0x20cc4448f470796 0x225c21183b5112a) (w 0xfcc44041038aba 0x108c7a3810317ae 0x128423688970aa6 0x22542ae88331112)) (q (w 0x40e0f9888b076a 0x157c01681050099 0x23fc5dc83d11a12 0x20cc44481030dd6) (w 0xd141da88950aba 0x40e2848110809b 0xf7a082c0df1a81 0x31dc3d4864f07f2)))) (q (q (q (w 0x18cc44a80370022 0x1214018864b0c5e 0x3162088c43f0be2 0x189c1f383f1147a) (w 0x1d8a0f9c47b08e2 0x11b423f8d5310ba 0x11ec0218d50868b 0x2d6470a8c73068a)) (q (w 0x222a1f9c46d0942 0x22041f4826f193a 0x2dec5eb80431052 0x9c0b68e148847) (w 0x21742118763068a 0x31cc236849515b6 0x11b424a84b90942 0x5b644c8ce70942))) (q (q (w 0x5b41a2c47307e5 0x12841a2416d8942 0xfce28a87b8868b 0x339c15d83cb02d9) (w 0x67c5ee416d8ada 0x3c4206803701c2 0xe6c1b980c90c96 0xaec2ae88828577)) (q (w 0x3840cf89488577 0x47437b875905fa 0x32432582d101e2 0xaee15d85531106) (w 0xc9c17ec0e1006d 0xdce441864b033e 0x108e2148cff1c29 0x303c5bd85810ec5))))) (q (q (q (q (w 0x1e52214c03708da 0x1d6c570819f09e2 0xdac284866f0fbe 0x220c1a088991052) (w 0x128c2144341876a 0x31ea1a0c2690682 0xbb444081551292 0x5561da88830742)) (q (w 0x2b8c44c83d30689 0x13e40aa875112fe 0xdc0718c770bd2 0x11b423f83730c66) (w 0x211c1a088930946 0xed4008888d112e 0x1bcc4b68f0282ab 0x30021a0c8890eaa))) (q (q (w 0x8e44f387930a02 0xd6c16283970df2 0x96c176888101f2 0x13541a083a1074a) (w 0x3241b980e11012 0xed4441888f110a 0x28a212dc0371112 0x300440482c5895e)) (q (w 0x3c0a1a0c40504b6 0x2d7c122434581f2 0x1e4c3c386f912be 0xd14649888f0682) (w 0x444468037080a 0x96c16242459112 0xd060aa8897080a 0x381c34882331645)))) (q (q (q (w 0x67c1d0822d06b2 0xbb444082590682 0x13e456685010e52 0x22141a28c93048a) (w 0xed44418847111e 0x10140aa80371112 0x3524246422d912e 0x101444788090196)) (q (w 0x225c008888d1926 0x6c16281551112 0x257c3798345023a 0x96c11687510eaa) (w 0x22242028897006e 0x55644b863302aa 0x385429388311051 0x220c18a8cff09f2))) (q (q (w 0xda116c46d076a 0x42c63b8881081a 0x39c65d88290212 0xed41b98883045a) (w 0x42e63b837c8213 0x42a116c52f19d2 0x20a415d8881021a 0x5540848899045a)) (q (w 0x42444c8423112e 0x4260aa889708da 0x60a085c2ed006d 0x96a086c18502b2) (w 0x18cc0ab85490816 0xed4064837309aa 0x1be43c986f10dfe 0x18cc01b80e11012)))))) (q (q (q (q (q (w 0x2204319810a81c3 0x38408e80f9045b 0x422070c0c91112 0x38644b80e10946) (w 0xacc01b410991fe 0x385421685328467 0x20a2122c1550972 0x32ac01988990a62)) (q (w 0x385426a82ed1102 0x221423e846f143a 0x4444683b51106 0x12bc01b834509f2) (w 0x55444b82450c66 0x916084888901c2 0x390c26a80331e05 0xed44418885006e))) (q (q (w 0x31d212dc8290c66 0x147a159c4cb01c2 0x33c215dce15095e 0x17c432742c58d22) (w 0x387218ac0e102aa 0x1a44162867f0516 0x211c50e8acd0bb6 0xc54449828b9112)) (q (w 0xaec1348037068a 0x2224122825b02aa 0xacc44b80e10212 0x22041ac8a9c81c3) (w 0x190c34882ed0d06 0x287215dc3b51106 0xa2c70a82bb159a 0xdc444825b068a)))) (q (q (q (w 0x193212dc6331126 0x1be44b487930bf6 0xa2e555811d0de2 0x15241d9811105b9) (w 0x32c067888f110a 0x19342d2824c8223 0x4443c4878712d2 0x324c14580cf0196)) (q (w 0x96c1348037068a 0xacc0708809033e 0x5540848889048a 0x444468897111e) (w 0x24d2070c3b51106 0xb4c31b4111802a 0xb2c110415583a6 0x9361678036848b))) (q (q (w 0xda072c2bd01c9 0x36c01b40dd81ba 0x96e164803681b7 0xda071c0e3006d) (w 0x260401b42698596 0xace17580368517 0xd52157c2af006d 0xb0c01b42bb857a)) (q (w 0xac615880368587 0xda162c33b006d 0x70c01b41bf837e 0x71e0e380368387) (w 0x722164c2bd05fd 0xb1c01b41c9857a 0xb2e1668036858f 0xda166c351006d))))) (q (q (q (q (w 0x292401b42cf869a 0xbae1a7803685a7 0xda176cb83006d 0x26a401b42ff9316) (w 0xcee63b8036862b 0xda1a0cafb006d 0xaf44ef4345991e 0xd3e6078036869b)) (q (w 0xda1a8c873006d 0x370c01b4355981a 0xdf65e2803686d7 0xda205cd0b006d) (w 0x3c0401b440d941e 0x10a615e8e008847 0xda239cd31006d 0x3ab401b447d9c4a))) (q (q (w 0x1f615e807c892b 0x255a24dc2bd0b69 0xaf47434515857a 0x14be15e85b28a4f) (w 0x3aaa299c583006d 0x160401b4553857a 0x8a611480368abb 0x162a2b6c2bd0d91)) (q (w 0xaf40874575857a 0x6b615e81ac821f 0xda172c2e5006d 0xf6401b45819aca) (w 0xaf615e867887b3 0xda002c005006d 0x2d4c01b407980f2 0xde12280368b07)))) (q (q (q (w 0x77414e8337026d 0x41c0808770826f 0x3a6c235898c848b 0x137c27881f0866f) (w 0x161e69d85688b0b 0xc6416081af1995 0x362a2c5c30f0fb2 0x32f20e6c2d9039a)) (q (w 0x168648685978b22 0x241c0e985970505 0x22241cd8ab50022 0x165e3a0879905f6) (w 0x3a6c58184030d05 0x217c489863d1d32 0xb8410745a58d3e 0x722170c5910b86))) (q (q (w 0xb844868827034a 0x74c00b81b300ba 0x199c34f8011120e 0xc3c1cd8ab50b4a) (w 0x7320d2c2fb1112 0x238c48483210b2e 0x37dc008890703a6 0xc3c1cd8ab50b4a)) (q (w 0x16ce0d282fb1112 0x1c843ed84c70399 0x170c2bc879b0f32 0x69475a890d0b22) (w 0x1f646fb858b0b4a 0xc3c4718909102a 0x22241cd8ab503a6 0x1a7c008890705f6))))))) (q (q (q (q (q (q (w 0x266c2cb8912834b 0x23cc48244c78696 0x1c244818ccd0fea 0x39c07580f50312) (w 0xb641ac836d106a 0x217c48482d51786 0x168c4cd891311c6 0x1644263834b0cca)) (q (w 0x145c2db890d1216 0x1994330863f1d6a 0x74c187885f09e6 0xbec444839b156a) (w 0xd2c34f8011120e 0xa2402e81cc898f 0xb820e6c20d041e 0x16dc19b42e180ba))) (q (q (w 0xe74485853b0b3e 0x2f0c19988351d36 0xe6c55a81d310be 0x4448382fb1112) (w 0x121a199c9130d3e 0x167c559890d0b82 0x1d043cc85a51d32 0x74c42f89130666)) (q (w 0xbec444839b156a 0xcce34f8011120e 0x168219bc3190b65 0x131c3ec81a51bda) (w 0x1cf43a089fd0f32 0xe6c55a81d3061e 0x4448382fb1112 0xb020d2c3330d3e)))) (q (q (q (w 0x131c40a87d9066e 0xccc16a836d0e12 0x3d4471890901d6 0x74c18781a505b2) (w 0x4448382fb1112 0x73219bc39b156a 0x1cd438e82830b22 0x3ac07a8709066e)) (q (w 0x69416a82d906da 0xc3c47189090666 0x22241cd8ab503a6 0x1914008890705f6) (w 0x74c46340eb861e 0x6962e0836881eb 0xf5a0b7c44d02dd 0xb1412641cd9c72))) (q (q (w 0x189c23f42b18562 0xfc402383550452 0xc42162c55d07ce 0x38c017847f0346) (w 0xbe2ae88fb038e 0x39220d1c2510669 0x1ff2128c43f088e 0x21d4223825106f2)) (q (w 0xe1c4a242518312 0x1e41ca82ce85ab 0xb3e47f890e80f3 0xfa4188c04318e5) (w 0xd3c47d83d30667 0x10444a1863301b6 0xcde48784a11a6a 0x3c402a811b16e1))))) (q (q (q (q (w 0x251441f842d07d2 0x6645ae87e70e8a 0x128443a80c9066e 0x46e16784b9121e) (w 0x66625c84110fcd 0xb3e23684a116b1 0x2fac55482871de5 0x134c2678329029a)) (q (w 0x257c379849e866f 0x36a21aac7510eaa 0x1dac1aa83a10b9e 0x134c26785030e52) (w 0x1afc4308f3486d3 0xd7c6d4872710de 0xe842e78a430c82 0x140c1b4812d050e))) (q (q (w 0x1bb469f8bda825b 0x1be4143897f0f26 0xa1e52185cf0dde 0x24f21b4c0cb1e69) (w 0x6e44934379955e 0x168c13286010b22 0xc7446386630e5a 0x4e41d18319064a)) (q (w 0xa4459780230882 0x34fc26584cf06f2 0x18f42e785430a8e 0x1e4c4a28c011286) (w 0x1bd437c82870f62 0x23e449883550eee 0x379c393426586d2 0x190413f86e300ea)))) (q (q (q (w 0x298413285cf0ede 0x24c4159889517ee 0x1e4c38186f90eb6 0xcb43c489690c9a) (w 0x18cc40388c71802 0xbac749877c80eb 0x1be446382ad06fa 0x150c7238793171a)) (q (w 0x1d44a187790d16 0x9fe43a8e43107e 0xa1e4bf8e3913a5 0x136400987470bdd) (w 0x1152175cce709c6 0x11b423f83e91a42 0x3be07788da86ab 0x5bc3a2851906a9))) (q (q (w 0x136425281dd03e2 0xbae1758ce709c6 0x111416d435580e6 0x138c1758cd706aa) (w 0xbae67384e509b2 0x2e9a002c6310009 0xac03f43558976 0xde61928a9c8057)) (q (w 0xc9c192852d1221 0x119c5d68d4486fb 0x2cbc455890d0fea 0x72416089fd0ea6) (w 0x19121cac889035e 0x11362b584458caa 0x324226802d0729 0xdf4257863b0022)))))) (q (q (q (q (q (w 0xa4730437d821e 0xdf415e86df000e 0x1ea21bec4af0022 0x3c327844f079e) (w 0x158c3b88655082a 0x189c23781c70c76 0x157423f86df0906 0x17245164395895e)) (q (w 0x132c32a89110352 0x189c31d85a308f6 0x9a445d85670ad6 0x12bc1ca82fd0216) (w 0x111423d41a98736 0x12bc31d85670c4e 0x104416f43958ad6 0x39841f883ed0ada))) (q (q (w 0x23441be8011043a 0x158a16fc39501d6 0x189c1f883ed05c6 0x43c4228ca7043a) (w 0x222216fc39505be 0x234416f84e10352 0x6fc2b540eb81d6 0xb7e07d83f08353)) (q (w 0x5da171c29314fd 0x104427b437d8c62 0x8be267822e872b 0x13da222c45116a1) (w 0x299c0bb444d9d3a 0x8742b544558c1e 0x3ac487445588aa 0x1c43188454890f)))) (q (q (q (w 0x11bc26e847f004e 0x118c233844f089a 0x11561f683e70822 0x1cc69a89bf0899) (w 0x127e272849680e7 0x12962ad80a30c39 0x1b401381ad08fd 0x86e10d81c8835b)) (q (w 0x15ac3078a6502ed 0x23fc013802d07e2 0x131c2f48176898f 0x722263c8ff03ba) (w 0x397c61a830d0552 0x397c1f8802902ee 0x131c25c84f7072a 0x115417583d100e6))) (q (q (w 0x86c30c40738c62 0xb421a8e611a8a 0x16b43be807d17da 0x11541be89bf0f2e) (w 0x86e0398631121e 0x86c154ca5702ed 0x1a6c30a421b8c62 0x10d4660870b0b5a)) (q (w 0x4473083df07c2 0x1ce22a80730436 0x19c3df87cf09ed 0x11fc3cb82bd0c4e) (w 0x1cc00385750ada 0x11c451e80e480e7 0x1cc23d84830c4e 0x19c565800e80e7))))) (q (q (q (q (w 0x11bc1a683bd0f7e 0x11ec51281450c4e 0x169a10dc07303ba 0xbe41a683bd089e) (w 0x10aa15ec1dd08e2 0x1c2186c00f089e 0xf9c2b38467043a 0x3641dd83bf07da)) (q (w 0xc340ee82bd08fe 0x1cc10d84f109be 0x8740d682de843b 0x1ce039821b09be) (w 0xbe4186849507f9 0x28a423f851f0c4e 0x1cc2ae81dd05fa 0x11ec231844c835b))) (q (q (w 0xfec1fe83bd07ce 0x1cc2ae81dd0776 0x116c06341ad835a 0x189c17f421b861a) (w 0x86c0d6421d892a 0x6520d6c073043a 0xaf6131821b8c5e 0x11fc16fc2690ad5)) (q (w 0xc360d6846f00e6 0x10721bec62f1191 0xaf43fb888b1e3e 0x2ac44a243bb887e) (w 0x19fc1dd8487123a 0x26fc0c7830d0c16 0x12f4265847f0192 0x30c2af80c708ce)))) (q (q (q (w 0x15740ee821d0802 0x11bc039847b0972 0x25b2186c3c3035a 0x2474463854912a2) (w 0x183c16f43bb890e 0x31c23f830d05bf 0x15740ee821d0802 0xc360d6846f00e6)) (q (w 0xda16fc2df0c75 0x14418681a90c26 0x100406382df008e 0x11fc2ae81dd043a) (w 0x14603981ad08de 0x3c7a186c21b1725 0x48c5c986f9182a 0x2a3c5f543e1887e))) (q (q (w 0x215448e87fd07f7 0xfb402a806707c2 0x63c2af82df00a2 0x11ec265847f0192) (w 0x31c233843f08de 0x77410e81ad0802 0xfb2028c0730aba 0x225210ec3d31a42)) (q (w 0xb7e48e87fd07f6 0x11fc02882690acd 0x14603981ad08de 0x4c61083bd0a71) (w 0x113c22d80fb001e 0x202402f830c80e7 0x65420e889681f7 0xbf465980fb09aa)))))))) (q (q (q (q (q (q (q (w 0x18c40398c670192 0x10fc0ee82bd0996 0x3245c9407388ce 0x189c02f84dd0902) (w 0x222448587f50b26 0x16b400a84750ac6 0x119c02884a100e6 0x18a039c44f08b6)) (q (w 0x18e0398c710b5a 0x1ce27984dd0899 0x16b407dc6310351 0x32d430781a8835b) (w 0x132409d82310c62 0x251c42086431c3a 0x244461085030a0a 0x151c26584f9035a))) (q (q (w 0x116c21f81dd0a92 0x18bc0318e13089e 0x88209dc0510942 0x184c4648911154a) (w 0x6fc0d482b314ae 0x4ec3c987210c62 0x144250806307ca 0x81437740638c5e)) (q (w 0x5860b084808277 0x6b6238846f05f1 0x816250849708a5 0x116c22781ad00c6) (w 0x812031c0510956 0xff2102c0510956 0x182453742bd8b4e 0x10c173430d873a)))) (q (q (q (w 0x8c21f0c3eb008a 0x14c421e87d70126 0x13c1c243fb8bb6 0x16c40e1856a809f) (w 0x18bc0ca833c870b 0xcf610285030b5a 0x14425085ad1a1d 0x128419e8d0e8803)) (q (w 0x237a19ec5ad00a2 0x102c4948cab06c6 0xcf4200862f0c62 0x3ec19ec2050b5a) (w 0x83c73a857a81f7 0x1f143dc871b141a 0x241c2c981d30c6e 0x164c0aa420f9112))) (q (q (w 0x554317892882ab 0x2234655888282ab 0x83c00a8155009a 0x31c42b581af01f6) (w 0x18c02884a1067a 0x182434340fb840a 0x20a42b78e1d1c2e 0x1410041559132)) (q (w 0x54102862f032a 0x185421c8072800b 0x1de44f4868b155e 0x1ce02884ab0b5a) (w 0x3ec48980631a1e 0x14100c0510942 0xd140af8d3a800b 0xff431880db05ca))))) (q (q (q (q (w 0x1a5c08983eb00da 0x2f4c340853118a2 0xb4402884a103ba 0x188410080151c26) (w 0x18c00285a70abe 0x87c1f5420f8bb6 0x128433d8c5110d2 0x1403185a700a2)) (q (w 0x10f413a8094843f 0xf8c10f85a70532 0x38742ed806300a2 0x2560028e1303ba) (w 0xfac110861102b5 0x169c10781fb012a 0xb4403180510942 0x15ac2af8621000a))) (q (q (w 0x3242658d3a812b 0x12440fdc11d0eba 0xd6470e855112ca 0x4ec66a420f802a) (w 0x132c07e413b823a 0x24a409d80c91a76 0x15442af80150c5e 0x14709820f061a)) (q (w 0x3ca42b5862103ba 0x1442508e5f012a 0x124410282010a0a 0x15ac04a8f29061a) (w 0x83c31080151cbe 0x8140028e130402 0x2560ee80510942 0x25409dc631037d)))) (q (q (q (w 0x5407d85df000a 0x4ec2b340958402 0x1ac2002c095000a 0x25630c8615075e) (w 0x128445d801506f9 0x32ba07dc051000a 0x24440ca8637189a 0x4ee2ef84cb0c5e)) (q (w 0x15e410685c10e91 0x9141c483050396 0x40c38d8a0d106a 0x164c31b87c50f72) (w 0x71c02989091112 0x541ba8475035e 0x64409d85ad14ae 0x3ec0dc82e90566))) (q (q (w 0x18c25784a103ba 0x18c41c28051040a 0xfec02787688207 0x18bc4208c2115a2) (w 0x14cc24a84bd09ee 0xabc02884770956 0x18c40ee83850716 0x16bc031810300e6)) (q (w 0x13e40b280788277 0x1ffc186854309ee 0x57c32688ab1082 0x15840aa82ed0632) (w 0x12ac3bd813b0c42 0x25a43e2875b0cce 0x343c3e189c30f76 0xe141c584af05d2)))))) (q (q (q (q (q (w 0x1cc23c82b303ba 0x132c318810300c6 0x168c02884a1040a 0x1cc17482530b5e) (w 0x3ca203cc10300c6 0x103427884df1cb6 0x1d9408b413b8c42 0x21042a18e6d09f2)) (q (w 0x18bc0ca89290ef6 0x343c03c856b038e 0x1f0c37c8a0d1386 0xe2c26587c50f72) (w 0x12840dc81dd070a 0x1cc10286310566 0x1e602880630206 0xacc03c821b0c6d))) (q (q (w 0x18c08180730c62 0x18c039837c80f3 0x16081800500f2 0x1e662885db17a5) (w 0xf7a027c04f07c1 0xcdc096407980f2 0x225c46f87ff1042 0x18bc1f78911126a)) (q (w 0x67421e81690b82 0x14dc032804100fe 0xe241f58053193e 0xf3c0c883590716) (w 0x6b42d683bd009e 0x158c3df849508e2 0x120463382b30ace 0x12ac25781dd1a76)))) (q (q (q (w 0xe14002820500c6 0x3ec31882af05d2 0x13a081c0510942 0x18c0ee81178712) (w 0x18c407d82af070a 0x251c1c5804e82ab 0x237c0aa884115fe 0x12840ee891107b2)) (q (w 0xba41c2806300a2 0x40c07d8631055e 0x158c1658f1280c7 0x18c400285ad14ae) (w 0x35ac02940058206 0x3ee1ac838b0712 0x16002862f00c5 0x25144ca8aff107d))) (q (q (w 0x13c1c583770712 0x14487838503ba 0x18a402884af0942 0x1bbc0fd40638ace) (w 0x251470e883f199e 0x40e1ac80f9192a 0xe0c4a28c9f081d 0xd6408188dd12aa)) (q (w 0xe14255891d03ba 0x12bc48788c701f2 0x55602880050942 0x2a4056819304a9) (w 0xaac03283eb0096 0x22540e983570ffa 0x15ac250890f06c6 0x231c0038d09124e))))) (q (q (q (q (w 0x12e0028051095e 0x25c019c4d50065 0xfac18683c3107e 0xc0c15e8067001e) (w 0x12c4ca8c95128a 0x18c46380f902aa 0x23e40ee800d000e 0x1448784ab123a)) (q (w 0x397c02884a1095e 0x12e2b386210ad6 0x1e418683fb0fcd 0x40c7218945107e) (w 0x14e4310890f192a 0x1dec41f40638c4e 0x1f441a289c31c72 0xc6469d864d02be))) (q (q (w 0x192c47d82e501b6 0x13da04bc6270a72 0x20fc5be8945061a 0xd6413e87fd0a06) (w 0xe9445585430ef6 0x1f443ad89c30742 0x93418c864d0fa6 0x25c00480e30b02)) (q (w 0x18c46382b3112a 0x128448781dd132a 0x397c684864b070a 0x15ac2d186290c42) (w 0x1448e804b0a72 0x189c02884ab095e 0x170439240638ace 0x12e4591861d128a)))) (q (q (q (w 0xa7c27b83a7075a 0x36c19a83431a76 0x1ff2081c91d05ca 0x18741ab82791892) (w 0xeb41d583a903a6 0xd8c1268895066a 0x231c08188fb01c6 0x12c29c806305ea)) (q (w 0xe14255891d03ba 0x34244938e5f0c96 0x12bc2508005121e 0x159c313862900a2) (w 0x160430b80808097 0x1be4618889480c7 0x151c46e879306c6 0x1a044a28503192a))) (q (q (w 0x128448788c702aa 0x183c305843f0c42 0x1448e87fd0ad6 0x12c23384ab095e) (w 0x207a040c0510ace 0x8c43b780c90562 0xbd40f6899517d6 0xd6409080e705ce)) (q (w 0x1d6c37c897f0cde 0x140c2a387930f0e 0xe2c340410380be 0xacc081889482ab) (w 0x40c17a80968207 0x18c0408155128a 0xf94305860f0ffa 0x12c21f8467089e))))))) (q (q (q (q (q (q (w 0x188431486270b46 0x24740ee85670ad6 0x12bc002890f0956 0x12e1c280510942) (w 0xa3c10985710415 0x25fc33582f5132a 0x151c3c987870e36 0x6e449381af0a06)) (q (w 0x247421f84a1121e 0x119c3fe805f0956 0x12bc02581bf112a 0x1fea031c051000a) (w 0x34ea040cd5f0c1a 0x2514040819904d2 0xe140ee862100c6 0x12bc002844f0096))) (q (q (w 0x135416f406380a2 0x247406482fd103e 0x25e17a88dc8103 0x1e244b4864d065a) (w 0x132c26f881f0a92 0x158c2d180810902 0x113c5f681ad00c6 0x247421f846708b6)) (q (w 0x14425780050956 0x14ca031c04b037e 0x390c41f4081897a 0x3ec02788fb15a2) (w 0xabc487878712fe 0x103405382e681f7 0x25141c48e3915a2 0x150c3bd8503107e)))) (q (q (q (w 0x11dc04084f701f6 0x243c255891d0996 0xabc32584a1095e 0x9a413888fa8103) (w 0x1dec41f8389009e 0xe14250890f03ba 0x1448e82af038e 0x29e02884ab095e)) (q (w 0x193419680fb103d 0x204053878912d2 0x18c3df85630b46 0xe1402581c70942) (w 0x12bc002891d03ba 0x1592053c0510956 0x23ec027838b0712 0x207c17e848108e2))) (q (q (w 0x12ac48e80a709aa 0x18c3df8081055e 0x71c25784a1121e 0x14400283850096) (w 0x12bc002809703ba 0x2840b3408180a2 0x1c405180bf103e 0x13e41f5830504fe)) (q (w 0x18646af80791916 0x12ac48e81dd012a 0x265431084a1121e 0x1402884af11f6) (w 0xc1405f8d6680f3 0x9b46458231012b 0x1e740fb8094812f 0x187c35886770bba))))) (q (q (q (q (w 0x36c1638079012e 0x2474027853911f6 0x14425584af000a 0x6e40e3864b070a) (w 0xbd43138621055e 0x6fc03180810ac2 0x187a03cc1dd0096 0x2514358883f0072)) (q (w 0x265403c838b0712 0x18c040856105ea 0x128448784ab03ba 0x12bc025864b070a) (w 0x3f201cc00500a2 0x265441f80338066 0x3b144a289551c3a 0x1a1a031c8f906b2))) (q (q (w 0x17743df86231c8e 0xbf42068d3b0902 0x18c26584d5103e 0x32544a281dd070a) (w 0xe44638033107e 0x12ac48e84a1121e 0x1402884af11f2 0x10f41e781f880f3)) (q (w 0x331c049861104f6 0x1efc72387e708fa 0x177414d80630ac6 0xcc41f81dd081a) (w 0xe1447c804b037e 0xe44638c95128a 0x12ac48e84a1121e 0x2060028051095e)))) (q (q (q (w 0xbf4040813b1a75 0x32544a2838503ba 0xe44638033107e 0x12ac48e84a1121e) (w 0x1402884af11f2 0x193420485488067 0xd844b4879313ce 0x2a5437886f90472)) (q (w 0x1d6c56e40818242 0x378c2bf82090f36 0x20402a83eb0786 0x2f4c49385c103a6) (w 0x96449888f90abe 0x32544a280f91926 0x28dc3624081865a 0x352c550801b0eca))) (q (q (w 0x1f2c3ad86f912be 0x158c2d1864d0fa6 0xcb427c85010102 0x1e4019881f00ea) (w 0x18c07c893111f2 0x231c02581bf112a 0x128448783850072 0x12bc00284ab123a)) (q (w 0x2512019c1dd00a2 0xe1427c850317c6 0x12ac48e84a1121e 0x77402884af000a) (w 0x1d637c8edc80c7 0x150c03487930786 0x243c07c84d500f3 0x1dfc1e780748103)))))) (q (q (q (q (q (w 0x1efc24588fb05f2 0x120469d8c6708e2 0xbf407c80790996 0x18c0e38081103e) (w 0xe4463803311ba 0x2474250890f0096 0x14425780050956 0x1be43c98a748067)) (q (w 0xcc23387fd14f2 0x3e402581bf112a 0x12844878039118e 0x1425584af123a) (w 0xbf440f403980a2 0xe426584d50902 0xcc22d844f035a 0x12ac2578005123a))) (q (q (w 0xb2c331403380a2 0x3b6c16940398902 0x375c1d0404b8cb2 0x994521872706be) (w 0x12c58180250b9e 0x1e4c3c3875b12fe 0x1cc4a285030a86 0x1df4279844f103e)) (q (w 0x189c44a80390996 0x295c2b181a90c42 0x77401989430b5a 0x243c255891d1262) (w 0x14425084af000a 0x2c0c6e580248067 0x1e4c36a8e9f01a2 0x3444a285030a86)))) (q (q (q (w 0x113c40f862100e6 0x1df42798563035e 0x12ac48e85ad14ae 0x12842578005121e) (w 0x96265803300a2 0x5da01cc0f300f1 0x1442578005004a 0x18cc01940258066)) (q (w 0xe841ac823a8097 0x1d4c4638553050e 0x32ac331894f005a 0x188469d873113fa) (w 0x158c12f8927128a 0x250c2d6807d155e 0x12ac48e89950096 0x12842578005121e))) (q (q (w 0x6bc012803300a2 0x5dc3518bee805b 0x1442578005005a 0xcc15480250066) (w 0x160028051095e 0x1112012c0d90985 0xbd4463402d80ca 0xd7409e89448067)) (q (w 0x4c404688c71586 0x141401c404b95a2 0x249c025883f0073 0x243c48e8a470abe) (w 0x161427884f307ca 0x4dc47f84cb09ce 0x7bc06c84bf004a 0x2640358065109a))))) (q (q (q (q (w 0x12e002893d03ba 0x36447f8039121d 0xe6273891d0996 0x243c0798bcb0ef5) (w 0x139c48e84cb11fe 0x37c0dd885480a3 0x247401c80510192 0x1449e84cb09ce)) (q (w 0x3d3a01cc7fd00aa 0x12ac0634063888e 0x37c47d8063123a 0x1ff4002893d0192) (w 0xe4673890f097e 0xac2b340738096 0x1cc69d81690496 0xfe40258039097e))) (q (q (w 0x120a015c83f07fe 0x18c487403980a2 0x37c47d821d00a3 0x247401280390192) (w 0xac0b783e5085a 0x154002893d107e 0x961ff804b0ffa 0x5f41a6815d08f5)) (q (w 0x37c17e83e5085a 0x37c21588fa8057 0x391c086403981b2 0x111c7a88945070e) (w 0x1284255890f123a 0x244021802b0072 0x37c42a88fb03fa 0x1449e80c901b2)))) (q (q (q (w 0xfe402587fd00aa 0x140c339402b804a 0xd641c38447128a 0x10f40c1891d0b82) (w 0xf7201cc93d0d7a 0x764039c9270b22 0x1be461888c706fe 0x251422385470f26)) (q (w 0x14847238439123a 0x2154149803909f2 0x1c04883cf0086 0x1e1fc893d001a) (w 0x2254684829300e5 0x24f4223806d0052 0x348c463400d800a 0x1be400688fb15a2))) (q (q (w 0x3622385470f26 0x1484723891d128a 0x154002893d09f2 0x23fc48783f90ffa) (w 0x2514281800c8073 0x1ff402a8005127a 0x2f4a006c8ff121e 0x4c40c08a470876)) (q (w 0x1ce1fc800511f6 0x1b9c04e8085126d 0x168c2c340758df2 0x1ed473886070996) (w 0x249c2c880750f26 0xa444a8d090526 0xe1c63e807300da 0x1af448e8447001a))))))))) (q (q (q (q (q (q (q (q (w 0x1449e80070072 0x9402587fd00aa 0x1e01588ff121e 0x11fc006c4f31cd1) (w 0xac00383e50906 0xd0a003c00507f2 0x23ec0b880670aa6 0x159c2b180290832)) (q (w 0x12fc2408d3b035a 0x9600280070b0a 0x1452a852f0acd 0x37c47d8067008e) (w 0x140038585097e 0x291a015c02505fa 0x19c17e802b0852 0x12fc01280df11f6))) (q (q (w 0xae00280070b0a 0x25141088b6b01e9 0x1bd47a8883f0e3a 0x16445f5844700c6) (w 0x157c6428927123a 0xa4c01586290c4e 0x23ec42a8043008a 0x243c01280c901be)) (q (w 0x1c2c28ce7097e 0x1449e804b0ffa 0x19c0a1400780aa 0xae2798176804b) (w 0x34ec06f802511f5 0x291a012c02b097e 0x215425f84f109e6 0xa412781c903fa)))) (q (q (q (w 0x1401285670ac6 0x6a4477828a804b 0x23bc176402b800a 0x4c441f40398ac2) (w 0x17d407380f3068a 0x164401c856b035e 0x249c01588950522 0x13c42798a470abe)) (q (w 0x1449e84bf0466 0x23fc48788dd00aa 0x20fa023c02505fa 0x3e407988c7022e) (w 0x70c01485f511f6 0xa442c8856b035e 0xac49388950072 0x13cc52386290abe))) (q (q (w 0x1449e81dd09e2 0x23fc48788dd00aa 0x11c1f2802505fa 0x249c2c888f28057) (w 0x168c42a85890ffa 0x12540328045035e 0x34ec11485670ac6 0xf8c48e80470056)) (q (w 0x9417e893d0956 0x28a4006402b800a 0xbf4015848308fe 0x7aa006c005004a) (w 0x23fc48780f30a0a 0x24f4223883f00aa 0x24740c987fd000a 0x340038189032e))))) (q (q (q (q (w 0x58c6738050804b 0x20fc3fe80250192 0x65c0c48193123a 0x1449e800d000e) (w 0x140c16a817e800f 0xa0453e400d89f2 0x1ca40d98bbd0582 0x8f422084cf0d8e)) (q (w 0x3460285430046 0x7f42c88071031a 0x257c4fe893111f2 0x1be43c983b30dde) (w 0x18cc4a1807d124e 0x34402a81230de2 0x3a641508184801b 0x3d4427c8945047e))) (q (q (w 0x34426844714e6 0x2c405c8c53107e 0x9c2ba80e50a4e 0x1e4c377895f03ba) (w 0x18cc4a1807d0df2 0x207c06880550246 0x36002893d000e 0x39c40f784cb04e1)) (q (w 0x134426806700da 0x2512012c005127a 0x150c27c8503063e 0x77423884810996) (w 0x14043cf86068057 0x39c45398293099e 0x2cd43fe4039888e 0x37dc2c8802b0072)))) (q (q (q (w 0x27f447c800d004a 0x1e4c1d986f50f62 0x250c03e89270df2 0x15409186f10c66) (w 0x24f4003881f01a2 0x1564426400d800a 0x3446e8325165e 0x34409186f70eb2)) (q (w 0x24f4003881f00aa 0x144c463400d800a 0xacc14a885505ca 0x2254426806d037e) (w 0x9602a8005127a 0xae04f814b1ce1 0x1bcc37289c317d6 0xa443aa87570eb2))) (q (q (w 0x3c3c7384039888e 0x116223814d0292 0x1bd40a786e5013d 0x156402281230376) (w 0xe614884470072 0x270c022c3b305b9 0x17d4067871f01ee 0x249c2c884eb0426)) (q (w 0xb9418181af0372 0xa440fe893111f2 0x112023c0b111ba 0x270c320812310de) (w 0x2cbc3aa87590de6 0x23ec05880470632 0xe43fe806b00ca 0x24c447c88dd004a)))))) (q (q (q (q (q (w 0x24f4003881f00aa 0x105a012c00d000a 0xcd40d1829d0116 0x17f41054039831a) (w 0x6bc46381d1006a 0x20fc01c82e505ea 0xf9426585490ef6 0x11c42ae80710902)) (q (w 0x1c02a81dd0012 0x940068005127a 0x1bbc4af803103fa 0x2643786f50e3a) (w 0x1ff422382930055 0x1b9400481ef00d6 0xb74018886f0dea 0x15449888f90766))) (q (q (w 0x3240068005127a 0x1c40f80cf0196 0xae69589448013 0x1be409080f90065) (w 0x3402a80090f26 0xf8c2ae4009804a 0x125458288fb182e 0x231c6ce89270abe)) (q (w 0x1bbc4b081fd001a 0xbd402a80090246 0x132004c025001a 0x94004803586c6) (w 0x1df40bb4009801a 0x339c2ae80b719fe 0x243c47f84a108da 0x46c463400d8012)))) (q (q (q (w 0x340f78bd71a42 0x339c23684a1004e 0x14004890f11fe 0x9c07282c48013) (w 0x5bc255800703ba 0x2448e8005031e 0x34443e385c4800f 0x247400284ab000e)) (q (w 0x2b9c0bb40078012 0x12ac003855d08e2 0xb72003c009123a 0x19041d980098196) (w 0x2944377878712da 0xd3c06d81ee801b 0xba012c00511fe 0xfa427282db079e))) (q (q (w 0x1c002818f02de 0x1e4c13540278956 0xecc15a402f8eb2 0x11e41e088fa8073) (w 0x934172803701c6 0x10542cd88ef0492 0x11e424988fa806f 0x1df412682e501c6)) (q (w 0x18a401b80458cb6 0x140df81a90ace 0xbd41dd4037800e 0x175c1e9843f11ba) (w 0x23ec40f83ed058a 0x32417e80e308f2 0x250c477824d05ca 0x1449e81dd008a))))) (q (q (q (q (w 0x225401384cb000e 0x11620a85a3006e 0x180c133871303c1 0x16444308c310416) (w 0x1c6c37387b1013a 0xa4c24781bb0df2 0x1ff43c9878d00be 0xfac21f84510a92)) (q (w 0x12e47c8031079e 0x1be40238c310065 0x15243fe879300be 0x2254265843f08a2) (w 0x24f4013891d006e 0x1747ac4033800a 0x9f40238a8100b2 0x1ff446380a905ea))) (q (q (w 0x249c2c888f31bc6 0xf0c1e6843701ae 0x8a4058803307d6 0x243c40f82550096) (w 0x166c47f877d09e6 0x70c13482c70ac2 0x24f402281af038e 0x1c49888f9000a)) (q (w 0x2254013891d0996 0xce20a85a3006e 0x11631482c30acd 0x231c17a8d5f0d69) (w 0xf0c21984351bc6 0x1ff2023c93d0b22 0x10fc228854904ba 0x1df432f804707d6)))) (q (q (q (w 0x24f448e85910996 0x1a1c15080a4808f 0x1adc4aa83b1075e 0x3074015404b8d5e) (w 0x16140cc80830096 0x25fc06287fd08a2 0x15243c987870e36 0x1644265843f0822)) (q (w 0x12e49e891d124e 0xe2c3a887731289 0x207c0278add06b2 0x249c49e858507be) (w 0x251426d883e809b 0xf3c0f7815b15a2 0x1adc148804d0e16 0x378c46382f511ba))) (q (q (w 0x250c02583eb0786 0x23fc2c8890f008e 0x70c13482c7124e 0x18842af81af038e) (w 0x11401985630ad6 0x1c002893d03ba 0xdc44a8027123a 0xce6ce88c6804f)) (q (w 0x74c21080f90019 0x225449888f9118e 0xd8c44a8591001b 0x1d643c9826b11ba) (w 0x2b241cb86f70df2 0x23e446380f912da 0x143411240379262 0x18041c885c71b0a))))))) (q (q (q (q (q (q (w 0x250c18e82190b46 0xe8c2e78b2f0766 0x1ec43ac879315ba 0x1bd437b86f912be) (w 0x14f449888f90dde 0x24f446e82910b22 0x6dc18e8d82808b 0x1d6438f85cf165e)) (q (w 0xe2023c2910b22 0x1b1438680471386 0x4740d580ed0eee 0x225446e80450c82) (w 0xdc16882b305ea 0x23ec6848031124e 0x36c134825b103e 0x23e406482fd01c6))) (q (q (w 0x9c673890f1262 0xad201bc005127a 0x19040768d9f0eee 0x2408e40398766) (w 0x190443783b30072 0xe621f804e8013 0x168c0e38e0311f6 0xd6418c8219049a)) (q (w 0x2b741d18b2f1286 0x1e4c3c6875b0f62 0x1204238862b0a7a 0x23741488027006e) (w 0x11e002893d05ea 0x1bdc02287590b39 0xbd446e80470012 0x24c447c800d05a2)))) (q (q (q (w 0x16440138ce7121e 0x2254002893d124e 0x3671d848a8013 0x72c18280e71c72) (w 0x9340d781c7041a 0xe8c59783590632 0x164446e83030522 0x1bbc4af8895124e)) (q (w 0x1bdc3ac86f50e3a 0x11417a8032808b 0x225449386ef12c2 0x20fc2f3840c8067) (w 0x13e428281ad0d0e 0x64c0b886d100f6 0x70c4a287fd12aa 0x3e41ae81d31862))) (q (q (w 0xbd41a188c7049a 0x11640f862b0c46 0x13e428281cd107d 0x151c1ac8038808f) (w 0x257c3ad87870746 0x1ff4023848b0efe 0x2374148830314f2 0x2440f8033008a)) (q (w 0x774673890f124e 0x70c002893d112a 0x18ac12681c711f6 0x9c01b848108e2) (w 0xb9c57e81d68073 0x39c079883f0712 0x71c0e188fb0072 0xc0c2388623049a))))) (q (q (q (q (w 0x18ac40f8033008a 0x120444a89270012 0x9c673890f006e 0xe60ee8005127a) (w 0x14fc0108b5f05b9 0x380c2e98405094e 0x257c52587b11386 0x1d5c3ac85a311de)) (q (w 0x15a44a187510eaa 0xc6416382cd165e 0x11446e82910072 0x2440f803310de) (w 0x23e40ee89270b22 0x24f4673890f1262 0x12043158d3b000a 0x2644a8027006e))) (q (q (w 0xfac152842f0359 0x1411483d51ada 0x6fc2b3402188e2 0x120469d80210012) (w 0x260138007006e 0x2448e84ab08b1 0x2600381dd004e 0x24740c7816f042d)) (q (w 0xc5a010c007000a 0x712013c1ab10de 0x5dc00440338a1a 0xe601381de806f) (w 0x11628083c5147d 0x3c440d681610cc1 0x23c1c783cf133a 0x1ad45df851703c6)))) (q (q (q (w 0x14f4003800503ba 0x79c01b84f30042 0x18a452a8e5c808f 0x11c31e8b6b197e) (w 0x231c41f81e705de 0x77407380f901e6 0x11e01b84f3090a 0xf0c3c98cd107d5)) (q (w 0x11c00d8cc30df2 0x8400480d3000e 0xdc27984bf11f6 0x375c4a2401b802e) (w 0x23744bf833119ca 0x13ac37782810512 0x6cc3998a6b177a 0x6c44a859100ba))) (q (q (w 0x192c498814709e6 0x249c002893d01a6 0x6e01b800900fa 0xa043c9872d0045) (w 0x2ef437c832f0642 0x1740d986410e66 0x24c447c88950b22 0x10fc1c6404781a6)) (q (w 0x1be44af87930a8e 0x12e01080070dde 0xc94026c2ef11b9 0xc2c1d0804c80a3) (w 0x8c25b86fd025e 0x270c3a9815102ae 0xb0439b89fd0e02 0x231c00e801900a2)))))) (q (q (q (q (q (w 0x12c71482ad0246 0x34c000893111f2 0x249c00d881f008e 0x24010803700fa) (w 0x54a000c005127a 0x11e2a1801b9332 0x18f441f868f1369 0x1be4017404b928a)) (q (w 0xb02017c96d0dee 0x1bfc4fe8151003e 0x7400c8a12803f 0x49400f86f10246) (w 0x28ec1c982a1030a 0xc9401788c71c72 0x5c49888f911ba 0x14025893d01a6))) (q (q (w 0x140427c800900fa 0x18f4282883f09f6 0x840008503128a 0x31f41644019806e) (w 0x140c4a28019103e 0x2401080370002 0x7e5028b6a803b 0x32fc15081ed021a)) (q (w 0x77471c8a3b0726 0x12fc47d863d000a 0x74026c03709e6 0x20fc4a28019103e) (w 0x427c85050a06 0x5c01b802100fa 0x149c05940018012 0x12843be84f30796)))) (q (q (q (w 0x448788ff19ce 0xdc0048007002e 0x1df41e583ec8003 0xdc0038ce70942) (w 0x237401788c6802f 0x251431e823f1476 0x1a42828503107e 0x24c447c83c3086a)) (q (w 0x1c1f5401981a2 0x13cc40f83970032 0x249c56484cb0efa 0xdc00b890f00fa) (w 0x1449e80090042 0x6421f857c8033 0x132c279881f01a2 0x6601b80090042))) (q (q (w 0x36f408981730095 0x764a28017006e 0x381c05a86fb0255 0xbc3f9835b0076) (w 0x14444b08ac912ce 0x1d6411a86ef12be 0x47437889fd0dee 0x34ec6838142805f)) (q (w 0x640048e3901be 0x1e043bd403b81ce 0x207c01d883f1e9e 0x1be43c98ac90c96) (w 0x474377895f0a22 0x7446e802f118e 0xdc03e892701ce 0x840008017121e))))) (q (q (q (q (w 0x24f447c89310012 0x2cbc67d4051800a 0xecc192876b0582 0x7446e823500a2) (w 0x2b24000893111f2 0x27f44938005127a 0x1e4c37b87590de2 0x1bbc4af85110df2)) (q (w 0x1f40738021023a 0x5c48780370012 0x474377895f1896 0x39c00b890f0042) (w 0x1f7428584d6803b 0x28743c38a5b1a7e 0x140c2e18a1b0916 0x341c15e40519592))) (q (q (w 0xc8c2d5405983ba 0x2cbc14887a10c02 0x16444a8591004e 0x1ff421f84f503e2) (w 0x23e469f8a730a8e 0x1449e80210c96 0x5c487807d124e 0x1bbc3a880370012)) (q (w 0x141a013c7ad0f0e 0xc436280ff0646 0x20fc01d88c7022a 0x43a880270a0a) (w 0x11bc2388d3b019a 0x1444a28c7d11ba 0x39c00c80c90902 0x5c487807d124e)))) (q (q (q (w 0x23e449880210c96 0x34440f8005127a 0x16601b8009003a 0x168c3fe8e0b0179) (w 0x231c19f816b1882 0x20fc0f8803b1cb6 0x14144fa86c5080a 0x122c6db83c71a92)) (q (w 0x25844af8511091a 0x33400081dd00b2 0x31f446e846f0c46 0x3242408051128a) (w 0x1f449380e70032 0x843258017121e 0x1449e88f91262 0x2400e80d1103e))) (q (q (w 0xec41f4059806e 0x329424588c70a0a 0x207c63e896112be 0x1642e0868706b2) (w 0x249c0688051128a 0x5c487800900fa 0x24c401080370c96 0x188c002893d11f2)) (q (w 0x6400e80c90902 0x387441f403b81ce 0x253c2fc85b918de 0x1d443c383a10746) (w 0x170434383590076 0x251463e88dd00b2 0x120440f862300a2 0x6400e80c901a2)))))))) (q (q (w 0x24c447c81dd01ce 0x1449e80210c96 0xdc004807d124e 0x7c200ec017121e) (w 0x1ff42db8b7d08a2 0xe8c73c894f04fa 0x2374002893d0742 0xdc27984bf0012)) (w 0x77 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16643981317),(1,1491011),(2,241),(3,16644120696),(4,16643981364),(5,119860593524869),(6,103372307873746072707457046),(7,119860593524871),(8,2040039),(9,119860593524883),(10,16979533911),(11,16644759672),(12,1117014768210608150),(13,13023815680191956729876),(14,136354341249144),(15,77077138392075044035674260),(16,16643981408),(17,1010265461698437987236542169117),(18,14429503540),(19,68460272380119663075907314735658025025),(21,945862965953701613620066787415),(22,118761148522631),(23,1260136400556332740289139138910088193405779972),(25,846835615589746799793427546143),(26,12952436776),(27,16913465464),(28,58491711198744486762382038505127059497),(29,6490990118149621687102266336542782),(30,14093884491596093415511),(31,2576165633193640807843323886100520),(34,1860043277463117903),(35,29319919527904767895617556),(36,4612122911576070422557),(37,76473708675591083842797598),(38,5172628536712087313178957150453880),(39,936853188380082311),(40,21104009731682881502662412522649518102),(41,17047003262),(62,139103723774005),(67,7563885733583007129735),(77,136903627776207),(93,138555177050236),(96,138555175993397),(97,999917878962176135),(98,10920981455571303825425),(99,14497218695),(106,1441221704109490231),(110,86321663090740),(112,1135044006570106920),(113,10000310324),(114,702643465285042229),(116,262463238002884740210099412996),(117,136903694925910),(119,16107044928),(130,756691059061342248),(132,9298280527665604337704),(133,16711606324),(135,136903962984501),(136,68177841971287),(150,21103644608692004916113431088352010269),(153,1144034166146474110),(154,5172608729671458909241187981582493),(156,53171412006152339592386521244270780445),(159,13208377720715449065513),(160,8302016733900568805522),(161,136352328122421),(162,120960775856275),(182,11275280424),(183,131956496613585),(188,1072087508490764745174706987016),(199,1843419),(207,9298023796647515365416),(208,51509735027119074660969475826635653124),(210,72237487172567496131051568),(211,16912310325),(213,15090697708023262289940),(214,14161658060),(218,1315075283132653572),(220,15503646772),(221,4169401060402500108305),(222,13208904641869636984870),(223,11342749748),(227,11074052148),(228,774711505958502453),(231,38387453524891682654838825),(234,80273342496881),(238,163),(242,1135044008248049718),(244,7181353014),(247,131951194325124),(248,131956026753228),(249,990910679237328936),(250,8032780027623381437812186888495159),(251,1035923583082487942),(257,628943056955173708860022513686),(258,16174227552),(273,435607954930828453739312737378324975894534),(274,311992928758686608703401328670),(278,1121488674581037096),(279,2150175606465101724096830399414301),(286,1540287703718486023),(289,140202162446495),(291,8302034753247350333585),(294,846774597487591476),(296,337592178836261152344010345152629776851025),(304,4169401061502011752465),(305,544992736026787920),(308,11074183220),(309,479170744036687511012086748975743252226077),(311,69825498374175),(315,3837138962656239206417),(321,16711688304),(331,314473343895708103675260362781),(333,140202430685341),(336,131957436235919),(337,14905446628856040898589),(339,38387564200847579160256567),(342,1261055728110968861),(343,12282388532),(345,12282306612),(346,67798660490777699302040510613112242205),(348,1148541613997547677),(349,7084401006900166230069),(351,17114833145),(354,1080982671784689716),(358,139100905775156),(359,17114521807),(368,38387564200818438813548549),(369,279807698175895012607363719185),(373,1843415),(378,12953509940),(379,72543814313637051092222087),(382,10537312308),(383,118761349750836),(384,75264487527891005329907766),(388,2576145826152975325735737513730070),(391,16711688244),(392,972895730300690567),(393,136903627415685),(394,1148557007965921332),(395,1842008535035191302),(405,34155733495845923638968337),(409,972895730972278919),(412,15237582624166085664855),(413,756686660007526440),(416,9335115471769532801076),(419,136904298922037),(420,131951932645510),(422,116009752100917),(423,14429495348),(424,140754468184116),(425,16980386011),(426,1144046262251348174),(430,38387564200849228427616297),(436,51682885214227),(437,623971955755936409499168309278),(439,139101174472756),(441,7084306410963871440936),(442,1139528366354800704),(444,2398355982999265452054),(445,1153061709117382719),(448,1148557007093506231),(456,111225861386506744732450857),(458,9298167940976811319452),(460,8228238767553697669253),(462,1153061707037786271),(463,9408852910117939150934),(473,1585329197751574557),(474,136902151045160),(475,4685981958109330374687),(479,124804368744580),(484,122414069709929194960519174),(491,549700692145365843257385468049),(492,1134989028707237940),(493,2576128492272046993798201084141572),(495,1035945575865442438),(505,1697926885889548343),(506,1396185709312221239),(507,15053020595190753755202),(513,77078356174462170498187452),(525,869294791694139432),(526,544992732268101649),(527,1860043276791767081),(529,77380661434348270708318260),(530,118761215811719),(531,4575283464424686731308),(536,4685909879623765975069),(548,138554573078737),(549,77078356174462170967818414),(555,1153060607593480380),(559,58488547095799759462933123253595029532),(560,16711868564),(565,139104328851662),(569,139103388934196),(570,1139537163924217958),(588,990910675814498417),(589,76473302838228012242272309),(590,122113314269300151913193513),(591,1139532216121892960),(594,5192893617573151483644481392222345),(602,269899643983874462136911577092),(605,1144046262788219086),(607,14765236371),(608,9187491977382046187560),(610,111225344864159681416273961),(614,9187451418594301968424),(616,138555176222816),(619,307041169708493860410606764060),(624,16711491636),(628,572017632325591071),(629,34155991619637123955720200),(630,38387564200847577012576287),(634,139101979517073),(638,139102717714565),(645,1720444884026613847),(646,188022595969055),(647,9445881515601102094555),(648,1540284404982276118),(650,77380587521267341637304373),(651,9445872497402972487837),(654,105565331456053),(655,120411020042388),(657,9408979025201693687970),(666,544997681681367081),(672,4381508087839210833249764574896192),(674,1139530566922272930),(679,1720444884026400823),(684,1441214007528095761),(686,14496718900),(697,77076658808251026444042385),(702,436899746758705172),(705,990910679371456564),(706,131956228079773),(710,215421515587522926698720968708),(717,1135039063399170220),(741,8194407950801318875095517500932140),(743,1441187617906696221),(747,37783101313557161721536541),(752,756683909819277361),(756,9187478466033005797508),(757,1080995317645164718),(761,792359307813599686294403252265),(763,16980582641),(800,153934379589637),(807,1135044011402821780),(809,153935184994309),(848,127007552839815),(860,1751936540138848260),(863,1787965337157812228),(864,139102717714579),(866,1823994134176776196),(867,1842008532686258180),(870,1121519465470361654),(889,3449113),(891,3514649),(892,3547417),(895,3416349),(899,3547423),(901,1135030266232430748),(908,257509664014224383754369138696),(909,3547433),(912,3547447),(915,1783483730447679532),(916,14942340130748496445506),(921,270245117116448776),(930,981902929958592674),(935,140204713124055),(941,3547457),(944,136904097587398),(947,864771401797632064),(948,1134987379439861884),(950,1143994578694602878),(952,963850593599782998),(957,1585320401323089951),(958,1139547059999326328),(960,307041169708493862060008423452),(962,819735405523927094),(979,1008886589873487968),(984,3481969),(996,1134992872366907445),(1002,4685981960310971154480),(1016,9298240003512342618217),(1042,1139532766213562525),(1046,572017630178148407),(1064,139104932864216),(1069,572004985794428959),(1083,122113314269304002955452469),(1085,1396172513025007638),(1140,122113314269304002955452476),(1149,1116972980930379896),(1151,1761428),(1157,981902380337037398),(1189,1540287703919812687),(1191,626473226892776309469433274421),(1199,3383639),(1200,3383607),(1203,34088551628820),(1207,1720444884228038718),(1208,824256599484973119),(1210,51682885156884),(1212,1787965339640979460),(1213,1148557009912316094),(1214,1153061709319864540),(1215,3383679),(1219,38387564223371075324862505),(1224,1157562001754161216),(1226,119309897498688),(1227,17114800321),(1231,1157565308677881920),(1232,1157562001888608320),(1235,1148557009912299708),(1240,140204713124056),(1241,139104932995288),(1245,16980517090),(1247,16980336856),(1249,3514721),(1258,38387564200831634563891248),(1260,292766964819157014),(1261,423386197285642262),(1262,61151627840759840220177423281523654704),(1264,34156213174255431560249392),(1266,226505905651792),(1267,262470492037476332793191841836),(1271,968383332164452484),(1273,139102919524562),(1274,123314603042287727034376258),(1278,3416373),(1281,572004985794330655),(1286,3383655),(1296,391848905870377015),(1298,120960775856261),(1308,1950120765420961833),(1309,9408965508355497320607),(1313,1441221704109383721),(1314,1148555359906676799),(1315,138554573078732),(1319,1062275868309898563590751469634),(1322,16980394189),(1325,3514711),(1328,3579091739246523301948),(1330,17181909207),(1331,2097401),(1334,11806488226453558583337),(1335,9408965508355296051359),(1337,1585329197751713809),(1343,34156213156237184156172336),(1345,1157565308677881968),(1347,423386197420056605),(1361,16980582625),(1365,292766964349321236),(1371,100066162040855),(1379,138551350526005),(1380,4169428084752130891798),(1382,9371909852130196578344),(1388,1157565308677652533),(1393,1720444884228038750),(1395,139103322177746),(1404,9445872500154570481824),(1414,9372026932528314458153),(1415,4685981958108659130390),(1420,66497856797758229383905413),(1431,1441214007528095785),(1432,1657386792460812336),(1433,1153054010859307228),(1437,188029843726358),(1453,139102718148813),(1455,188022797295635),(1459,7674638256169058181253),(1461,9408663734191356371094),(1469,972895731106177159),(1477,14899929238),(1481,66527432966152),(1483,9298163434072474353694),(1491,15973802199),(1492,117658750861398),(1493,9408974489713611079710),(1494,1076486769276010704),(1497,111225344864159680141066285),(1514,16980582593),(1515,972895731106373767),(1519,136903963369620),(1524,16846127252),(1525,153934379515921),(1530,139104932995292),(1531,3579091739246523285552),(1533,1441187619047546897),(1538,436900846270316552),(1545,972895731106570399),(1553,972890232742617221),(1557,572017632325910620),(1558,4685981958111478136924),(1561,4685968444011913281567),(1562,140204444623064),(1567,170428664832031),(1568,1396172513696210991),(1571,1612345848116158543),(1576,1035950524204638342),(1578,1139532213034221596),(1586,13288669265),(1587,14765744276),(1591,1585320400987488287),(1598,140204712665245),(1600,10810269458237556883522),(1602,15101296850),(1603,15101296788),(1610,572010484829003831),(1611,188022327394359),(1618,170430141284407),(1619,16711909586),(1621,4685936918815998222391),(1631,626473225859519980254772060317),(1632,16712081633),(1642,66527432982548),(1649,1153060609606557853),(1651,1802455),(1657,1139548160517439645),(1668,1892516),(1677,15503917191),(1682,14899929111),(1690,16980304077),(1692,972895730904850567),(1693,15235514516),(1695,193520556818509),(1702,4464607518978239553577),(1710,119687567288493311217205314),(1721,9127469127),(1728,1540287703248461831),(1730,279808000370424893023302664236),(1735,2150098845719447346883892655210500),(1736,1720444884026400827),(1741,1761373),(1743,1842020080779714564),(1744,1860056472676524126),(1745,1697926886091186270),(1748,14905541226988472623148),(1749,1860056471401144375),(1758,1148557008100139191),(1768,11363487112520941248532),(1775,14610330271413866733609),(1777,3837386685926659776553),(1787,11363433064927097757716),(1797,14905446628856040955950),(1806,1148522919883980959),(1808,1860056471602651158),(1812,1261055727976570909),(1813,1135013217291386932),(1818,1265581320789745686),(1823,1544804498760589406),(1827,9408956492908697215096),(1829,4103505915361204218941152340773624211686391849),(1841,5172633491494854327299237135769750),(1846,9297983259302731743356),(1848,1585329197751697425),(1854,1153045214564942031),(1855,38387453479834795660140561),(1857,111225344855152483302383633),(1864,153937466613780),(1868,1148557006153965730),(1869,1153061709319626942),(1905,7637672709877039988872),(1910,15090697708023262117892),(1911,1153060609606656157),(1919,1153058405079580712),(1946,51682885140499),(1947,1000293939306801620495058313269),(1955,1139532215585407016),(1968,1540300898059345987),(1970,8117414157133615865989)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2544196 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x15c73884b50c05 0x9c3fe8447052a 0x1a1c73185c1030e 0x48406480cd1a76) (w 0x447c8ac9023a 0x249c002893d0042 0x7400b890f00fa 0x23743d687870dde)) (q (w 0xd6427984bf0012 0xdc412863d0076 0x15643fe40598ea2 0x398c12b81871c16) (w 0x3e436288c7197e 0xd6402c80f701da 0x23e40ee863d0076 0x1449e80011262))) (q (q (w 0x7400b890f00fa 0x13cc00488dd0ea2 0x1ff201dc037104a 0x29cc463822707ae) (w 0x1ad42818cab0a2e 0x14f40ee803b128a 0x249c002893d0042 0x2400b890f00fa)) (q (w 0x13cc46e8787003a 0x29140ba403b806e 0x1dfc01387070b82 0x34ec25984b70c7a) (w 0x3243c089450066 0x31bc1848ac91a7e 0x3cc2828e910ef6 0x13cc25f803b107e)))) (q (q (q (w 0x192c49888f9028e 0x249c002893d0042 0x5c487803700fa 0x2446e87870dde) (w 0x156407b858c804f 0xc9408e8123165e 0x2374013881f01a2 0x243c000800911f2)) (q (w 0x1d44002893d002e 0x3bb401140278dde 0x36f44a285030077 0x23e406882ad118e) (w 0x401b80091262 0x24f40108017121e 0x9c3c386ef000a 0x224128883e80b3))) (q (q (w 0x3d9402881ef01e6 0x13d40c984b303e2 0x151c3fe84410f02 0x2514281854314e6) (w 0x13cc25f8c7d0696 0x1e1c0138059103e 0x192c003893111f2 0x249c002893d0042)) (q (w 0x243c01b800900fa 0xaa013c01d002e 0x1664bf893d18fa 0x3e44638dbd0055) (w 0x2a1c282804a8057 0x38844a28dbd118e 0x8402c881f0056 0x1f44938005127a))))) (q (q (q (q (w 0x5c48780370012 0x6d2015c02712fe 0x1e4c16083b31902 0x1be4148828d13fa) (w 0xc9408e8aab0de2 0x9cc00f404b81a2 0x28ec0268cbf01be 0x18f400c801d03ba)) (q (w 0x12c40f8e21128a 0x2b24013895f0a22 0x237401b807d124e 0x400b890f0056) (w 0x23e449880090042 0x1a1a00cc005127a 0xa3419185a9034a 0x1b1c0d083f713ea))) (q (q (w 0xd6c066835903b6 0xbc16b82d91882 0x64006401f9592 0x251431e801f118e) (w 0x24c447c85111c42 0x1449e80210002 0x243c01b807d124e 0x9c4af8961002e)) (q (w 0x36004802b11ba 0x66269801b0765 0x11c267804507ed 0x207c19280191aba) (w 0x24c447c80c902b2 0x159a00cc12511ba 0x18ac5b58143042a 0xfaa00dc4811a76)))) (q (q (q (w 0x6c3be842f086a 0xa8473181850032 0x24f431e8a3b0726 0x249c0108007000a) (w 0x7401b800900fa 0x1afc6cf802b004e 0x3cc41f80f9118e 0x3dc47c800101da)) (q (w 0x6600b890f001a 0x21dc2858a4f0eb1 0x2514281801d8b86 0x3b46cf86c50032) (w 0xac46e800d01ee 0x24c447c802712fe 0x1449e80210002 0x5c487807d124e))) (q (q (w 0xfda006c0370012 0x20fc72384051296 0x45af86c701e6 0x2403e8927047a) (w 0x243c49888f9006e 0x3427c8021002e 0x243c00684f90916 0x28e40304019802e)) (q (w 0x151c1958c050f26 0x6c4a780c918ca 0x231c72384ef0b6e 0x39c07c883f0786) (w 0x64288850d0912 0x237400e89450c7a 0x1449e80071262 0x1b6436286c712fe)))))) (q (q (q (q (q (w 0x23e40008b5f0d72 0x1f4493895f047a 0x3427c80370012 0x660108017121e) (w 0x14a4235849b12f9 0x6e63e868f0702 0x13e449e8ae31289 0x38a441f401d92fe)) (q (w 0x1be415688c70036 0x31f440f80230f26 0x2d7c3638019003a 0x24c447c895f047a) (w 0x1449e80210002 0xdc004807d124e 0x3427c8017121e 0x207c068803a8033))) (q (q (w 0x135c25981f08037 0x192c002814709ea 0x23e41f584330036 0x2400080071262) (w 0x34fc2a186ef006e 0x110421f8a730ffa 0x243c00c87870a8e 0x24f400684f9002e)) (q (w 0x7c2000c021000a 0x17dc5ad8c1313e6 0x5b444a84a308da 0xcec2188808800f) (w 0x22541da8883020a 0x1d3c44a400d82da 0x3423f401782da 0xbac44580171132)))) (q (q (q (w 0x5b444a84a308da 0x3d1a006c0071052 0x30cc2f08ce7005a 0x224c44588990b86) (w 0x22342fb82eb002e 0x20a41da88830022 0x2254251800d000e 0xbac445400782da)) (q (w 0x5b444a80070212 0x220c416822c800f 0x4444685c3076a 0x2cca006c16d112a) (w 0x5b444a80178d4e 0x5b466088948033 0x155a006c00d1126 0x5140c585830282))) (q (q (w 0x67c193851f09ce 0x220c423800d06e6 0x5b444a84ad076a 0x143c0b7400d8c96) (w 0x12b4260401b8aaa 0x14f400684cc803b 0x360b68895095a 0x6400fc16f0aa9)) (q (w 0x2ec34e84e506a6 0x5b444a84ad001a 0x1a741a9801e801b 0x660b68895095a) (w 0x15541db86931131 0x22341238465033e 0x7e1da88830022 0x280c44c86930035))))) (q (q (q (q (w 0x224c00c801f0bc2 0x22241da88830022 0x5b444a84ad000e 0x225400b800d1052) (w 0x216c00e401782da 0x139c0038889033e 0x5b444a83b51106 0x34414801709ca)) (q (w 0x22544d880e0801b 0x12bc006888b02da 0x225200bc16d112a 0x172a00cc16d095e) (w 0xca418e82a3050a 0x151c220872911d2 0x133c6d087510f0e 0x26cc4498c2d09a6))) (q (q (w 0x444468885111e 0x22541da888301c2 0x64566801b82da 0x2264006888b000e) (w 0x32ac4404017802e 0xed44418011111a 0x148c44c80071112 0x38400b880909e6)) (q (w 0x5b444a800d1116 0xd346534019908e 0x6425784fd0216 0x38400b880909e6) (w 0x5b444a800d1116 0x43c00d8c54801b 0x13e4428810b1116 0x12bc4d88899001a)))) (q (q (q (w 0x220200bc16d112a 0x26c444c8017054e 0xed44418011111a 0x3427c80071112) (w 0x1e0b68895095e 0x3d1c21684390c29 0x1a6c00685ad17ea 0x5b444a80071126)) (q (w 0x1c0708efe800f 0x7ca00bc16d112a 0x5c2a5854d095a 0x225400380e11116) (w 0x115a003c00d02da 0x12ac27286a506de 0x12ac0c78514801b 0x338c1cc80e4802f))) (q (q (w 0x188c23881411cfa 0x32140c78c87002e 0x1394255800d03ba 0x36ac3a8400d8d4a) (w 0x194c362849c802f 0x6e15980068033 0x76069805d0e65 0xaea00fc1bf000d)) (q (w 0x8ac20181f11dde 0x3a6c4bd839d044e 0x1a2431e80110896 0x299c31c80ea8043) (w 0x1a1c298890a804f 0x14f4102402b94de 0x1a017c027121e 0xbec003403789c2))))))) (q (q (q (q (q (q (w 0xbe017890c8077 0x1a1c4f385c11765 0x1ec42a184f909fe 0x1f0422084431386) (w 0x11e31b82630f86 0x26ea025c0151175 0x1363b481ef077e 0xe7a02cc46302dd)) (q (w 0x61c043405f8a36 0x18e002864e80c3 0x108a034c591027d 0x7742a240738d1a) (w 0x1e62f989a080eb 0xcaa03ec5290269 0x11a42524081888e 0x21e0c38540810b))) (q (q (w 0x1a046c2f3000d 0x19c003406f80de 0x23e0e0800680cf 0x7da003c06d000d) (w 0x7f40e4406d83fa 0x24e0fe83028123 0x1472038c1fd00e1 0x18bc026409583fa)) (q (w 0x26600f8566812f 0x264026c6330099 0x9a4230409d877e 0x159c127809d0122) (w 0xefc04b88fb0ac6 0x159c1278090813b 0x2743b840918ac6 0x1c46288084813b)))) (q (q (q (w 0xdc1f88bad07ce 0x4402684630962 0x1db2038c1ef0d4e 0x12bc3b38c35192a) (w 0x2160f781d50506 0x121404280710f4d 0x1c4085878480e3 0x25c04e804d11f6)) (q (w 0x2bc02080aa80e3 0x12ec21783e68083 0xc42042c3d1174e 0x26c448f409787a6) (w 0x264431d409d8c66 0x2463138090813f 0x28602e81b30e31 0x28e1488da913a9))) (q (q (w 0x27f437b87530031 0x1b140518dd10e6e 0x6614885910142 0x17aa050c091194d) (w 0x4c03840a3844e 0x7c2005c00b001e 0x104056807b0112 0x1dec2038032801f)) (q (w 0x257c3e286f918de 0x4e3e189c30f72 0x3604111836105ad 0x22c036403381f2) (w 0x1b62af8a548083 0xd641838367008d 0x18dc3e2875b0746 0x37458c824c808f))))) (q (q (q (q (w 0x16402f855a80f7 0x17e346835315f2 0x3a4023814d19a9 0x18dc3e2875b0746) (w 0x2dac020817a808f 0x308c02682b70262 0x15cc0f8806107be 0xf7c611404180fa)) (q (w 0x1ac03b8ee303e2 0x104083810103de 0x2eac464404180fa 0x1ae26e800a809b) (w 0x128406186310049 0x18d4049407788da 0x27bc199807080fb 0x11ec2ae82fd072a))) (q (q (w 0x12841a78d3508fe 0x2c28d846d0c62 0x77403b852b0a4a 0x16642a781e880ef) (w 0x22e07889d88113 0x5e192801701a9 0x159a052c08d1191 0xec470408f811e)) (q (w 0x15ac2d189e0814f 0xf9c1f883c30052 0x2a628484ec8053 0x1ca055c1dd0e89) (w 0x77474c407383ba 0x2be0ee85e8815b 0xb12058c1dd1c39 0xec35940b383ba)))) (q (q (q (w 0x10b43b040b594ca 0x26fc23580750156 0x12a42368b5b19ce 0x405a800100eb) (w 0x2ae00084a9068e 0x2ac4d8803b158d 0x166a05ac0010952 0xd6420986870146)) (q (w 0xde42b583f10c42 0x39c1898007011e 0x22c5cb8b8b015e 0x23fc33380111042) (w 0xb3c67385850f92 0x2d431984a91362 0x292003c0010156 0x1c31984a91362))) (q (q (w 0x252003c0010156 0xb44254863b0d3e 0x25e40d982e0811f 0xc6fb8727161e) (w 0xdc41b681d305a2 0x28e2c885c3039e 0x368443d84f91a49 0xd2441040a592c2)) (q (w 0x2dec49a88ff0146 0x12a4054884108da 0x4449480a50e62 0x2f7c2c288208147) (w 0x304c05180c901a2 0x2a442084a908da 0x23c4a380111252 0x27c003800101de)))))) (q (q (q (q (q (w 0x31a047c0010952 0x26e2c283490136 0x237a047c633011d 0x28e03a809f83ca) (w 0x339c47f84a90135 0x23c31980a28137 0x1d4359408f8002 0xe6c29e84a90c76)) (q (w 0x302047c08f0002 0x1d6047800100ea 0x181c30084431b09 0x6bc0d8856b0b46) (w 0x18cc4cf408f8b22 0x23a051c4a90c76 0x54c16081270252 0x1d5c37f89fd0f62))) (q (q (w 0x210403c82910ea6 0x24a449f88fd1042 0x32431987c90022 0x199c47f809b0486) (w 0x254254863b0d12 0x18ea03cc0a30736 0x1d403c84a915b2 0x140008d9b000e)) (q (w 0x11422089e4800f 0x1d602c82b8808b 0x39fa03cc35f1b1d 0x1b143938da90b9a) (w 0x15e02b805b0d7e 0x16e2db85b900fd 0x208203fc2f11019 0x1c013408f8c66)))) (q (q (q (w 0x4e405340958002 0x1d643c9887b0766 0x1bbc37b86f912c2 0x24ac00180f9055a) (w 0x250446589390022 0x26e27d85010a06 0x1e1a00ec1b30039 0x367c01180a38672)) (q (w 0x2960688975003a 0x261a053ce350239 0x132c11786650b46 0x2a405185428153) (w 0x29418c8321065e 0x1a7c20d8591008a 0x22fc4608003116a 0x6b2022c0010022))) (q (q (w 0xfc4653845d08a2 0x1fb40378c2b0996 0x1141928081014a 0x22fc46484af0b86) (w 0xc54388c11196 0x404d80010022 0x5c4624045812a 0x26c02280ef1282)) (q (w 0x299a00bc001012a 0x9aa022c001133e 0x1d643c9897b034e 0x288437b86f906b2) (w 0x13ec27c8325055a 0xafc464409b8a02 0x28c04d8a868147 0x1160018001008a))))) (q (q (q (q (w 0x11404dca8314cd 0x267c31d40458002 0x25402280168147 0x1e1c0d58022802f) (w 0x235c28183390dde 0x34447088cd11aa 0x44077808d05e2 0x23400040238002)) (q (w 0x367c35f82b4808b 0x2961d980f701da 0x2cc40528f611201 0x270c1608123040e) (w 0x257c4fe86f30f62 0x1d4c3aa87570eb2 0xa445978aab0ea2 0x2a6192801d01a2))) (q (q (w 0x29845fb80f700f1 0x140c09689db06d2 0x2a447a892d1282 0x8c1928045003a) (w 0x28c17889948047 0x6f2022c0230002 0x81c59880a50772 0x270c160812303fe)) (q (w 0x28344fe86f30f62 0x1d4c3aa87570eb2 0xa445978aab0ea2 0x26c192801d01a2) (w 0x8c0468011008a 0x18cc04a80170002 0xd744cb8822802f 0x1fc01d80111032)))) (q (q (q (w 0x26c4047401d901e 0x20346558823095e 0x8e00e80111032 0x1b1402e81b309d5) (w 0x3cd407b80191e6e 0x1162818591014e 0x32423f80290121 0x170c53f843f008a)) (q (w 0x12bc40d88110a06 0x2342c8801d0522 0xa600888190046 0x12bc01489b11045) (w 0xe2014c81d1042 0x1d543ac86f31386 0xa4193808d165e 0x204440e801d0046))) (q (q (w 0x1c40a80011036 0x21ec01d4017802e 0x4448a86ef12c2 0xfb200ec0f911a6) (w 0x16446f180238786 0x4448a803b095e 0x7408f805511a6 0x234c36680d101f2)) (q (w 0x13e44bd8920803b 0x25d4268835906ca 0xa607c863312ce 0x248407680f70031) (w 0x12bc148809d1556 0x245448b88e7011a 0xc9401488bd0022 0x1c48280d1003a)))))))) (q (q (q (q (q (q (q (w 0x5c48d88170002 0xf47258390802f 0x134200cc2910b86 0x76000853d1546) (w 0x235200bc633002e 0xa6008892917aa 0xb64df802d0015 0x1e1c53987ef010e)) (q (w 0x3e42748e21105e 0x140c2e188df0d82 0x13cc4d8849911c2 0xec46988df116a) (w 0x5c04684af0052 0xe60038001004e 0x282014c0290001 0x5c279803b89fa))) (q (q (w 0x27a03cc001095e 0x28c268894706ba 0xe401484af00f2 0xa60038001004e) (w 0x3ba01cc4af0075 0x3e410140298052 0x23425788bf1362 0x4448a89290022)) (q (w 0x861ac80208077 0xf22028c14700a1 0xc6c79b86f900ae 0x29cc04087930646) (w 0x1fb4030802c80af 0x230402880ed00ae 0xc40018cab0a06 0x159c3138ca68063)))) (q (q (q (w 0x2adc028405380a6 0x14c65580311182 0x12644d8808d0006 0x2a018c4af09e6) (w 0x8c64b405188a2 0x22f41fa874314b6 0x126403380311242 0x1c01384f31362)) (q (w 0x8e00084af011a 0xfc465386270891 0x12bc24c8067095e 0x15f421f80c68063) (w 0x12bc03180c90692 0xc4029c4cb09e2 0x8c26888c901f2 0x9c014803b011a))) (q (q (w 0x8e0008017000e 0xf2018c4f30071 0xc5c0bc89f50fbe 0x29fc07b80450232) (w 0xa442c885030b86 0xe471f8f608073 0x164414885030faa 0xee03c80228073)) (q (w 0x12bc01eca250141 0x1340c38040808b 0x400880071082 0x112020c8c9002e) (w 0x116000801700a6 0x13c40dd80c900c5 0x1043ff803d0996 0x3e40798039128e))))) (q (q (q (q (w 0xec49484af008a 0x401380170022 0xe60148023000e 0xe4000803109a1) (w 0x150a011c023002e 0x8441e403988be 0x269c18c808b1442 0x24941cd8cab1282)) (q (w 0x2312010c93f0022 0x24fc2798021011a 0x9c014891b002e 0x1e0008023000e) (w 0x400b8031127d 0x18cc00e80070046 0x2eca000c631000a 0x11d44944007846e))) (q (q (w 0x208400a8814802f 0x244400688d0803b 0x251c03b89108043 0xa602588c88047) (w 0x2412018c4ef00d5 0xa6c03a40218042 0xf622e80508077 0x1fc2020c1111211)) (q (w 0x1940074045800a 0x3e01e8b6700e2 0x33ca025c5c31a99 0xa5a026c001059a) (w 0x208404288c90fe2 0x9425082fd17ae 0x8c49a800511fe 0x4488807708da)))) (q (q (q (w 0xd944b7803e80a3 0x18dc6d1893e807f 0x6e400b8045000a 0x12142818c950052) (w 0xdea029c00100a2 0x159c65280390c42 0x257c4e180330a22 0x1f0c3ad87210df2)) (q (w 0x2b2431b87c50f72 0x251c49a88fd0b1e 0x1435b893f00a6 0x3e429e839b0c6a) (w 0xe6000801f00a2 0xe402bcd09002d 0x40288485003e 0xe6c31a82d10126))) (q (q (w 0x39b40e5836a8073 0x21040d781c7041a 0x17405240618002 0xbf466a8b93003a) (w 0xc64030824d0192 0x270c00d85350522 0x1f143e180130e36 0xabc00b80450c6e)) (q (w 0x24fc01c80290372 0x1442428053000a 0x4e000893511fa 0x4c48f82eb1221) (w 0x170c1f986368073 0x1449f80570b1e 0x400f8039090a 0x210401d801c80a3)))))) (q (q (q (q (q (w 0x1be44af8c3f0066 0x1f143dc875b0e42 0x24d447e858f0c6e 0x764a38485123e) (w 0x7400b855f0131 0x4c0288005127e 0x24c0008039090a 0x761cd863505a2)) (q (w 0x7400dc01b0051 0xce0008039090a 0x9043028c470031 0x6614883910b86) (w 0x18421283d90499 0xabc07380f306d6 0x2cec1f4403b8002 0x6401d812100aa))) (q (q (w 0x1641488b2f0632 0x140c784ab127e 0x28344bf87b10066 0x1d6c37c871b12be) (w 0x18dc3e287b90f82 0xa40dc8017008a 0x247c01c8485003a 0x4e00088fd0026)) (q (w 0x4009803511bd 0x24fc2ca804a8033 0xd5417e870a803b 0x417588ff19ce) (w 0x8c002801d1252 0x38ac00c891100ee 0x66000801311be 0x1ee417a841f1191)))) (q (q (q (w 0x237c01a85950c6e 0x11c4038401d8002 0x10543ff84810d42 0x158c2248a47018a) (w 0x34240d78269038e 0x1c6c00e80170abe 0x24fc2ca86370f8a 0x237c2428035000a)) (q (w 0x4e00080190026 0x12841e9806707d9 0x207200cc001004a 0x14f435a8351007e) (w 0x25fc044839b0c6a 0x400a86370f72 0x2b9a00ec667052e 0x35cc2ff40238956))) (q (q (w 0x1bc01585c10aee 0x3a0c41a87f50162 0x10400e8913187e 0x1ee450687c50e42) (w 0x163c31b87c10f62 0xdd200ec015121a 0x8c482801d006a 0x16e42db86210c4e)) (q (w 0x15ac5d485670b46 0x5400c801f000a 0x6400d80010026 0x2fac3f140198002) (w 0x324018802d1a72 0x34d467380250942 0x346a00dc00111fe 0x164c49280250942))))) (q (q (q (q (w 0x47200ec0010b2a 0x23fc00d80c901e2 0x2c3c1ed8da08037 0x6a001c2d10006) (w 0x7431b87c50df2 0x10743fb401b800a 0x9425080c9005a 0x417588ff1a6a)) (q (w 0x6400d8012803f 0x23140dd87ec8037 0x132c5eb802d003e 0x94250801d0192) (w 0x1447f8d3519ce 0x109a00ec00108da 0x14d41c88443000e 0xa446c884c51486))) (q (q (w 0x1ee44bf87c50eb6 0x170c31b87c10f62 0x4c00d801c800f 0xb4403e401b8032) (w 0x7e17a8374803b 0x544868a6d06e9 0x18ac03d805a8047 0x12040b8804d001e)) (q (w 0x6246338be9075e 0x13cc17e8351097e 0x377a007c00106de 0x484109897903ea) (w 0x2c1348c668057 0xac02a8ee30062 0x31404187f5031a 0x1b423981af038e)))) (q (q (q (w 0xc00b855f1a12 0x3c40a83b30c82 0x10413788350046 0x1c6c37c875b11c6) (w 0x270c3dc897f0f8a 0x24342ca86370f86 0x5400d8019000a 0x7a001c0010026)) (q (w 0x16540dc8017000e 0x6c00c8005121a 0x1e0008013002a 0x6c00380030051) (w 0x2b474d80308007 0x6400e868f062a 0x4c00a80031226 0x1c2003c0010036))) (q (q (w 0x12fc12681c7009e 0x415784f305fa 0x11c03482248017 0x2c40a85cf0c82) (w 0xc1c1ac89dd087e 0xa4429a83a30632 0x1f1437c875b11c6 0x1f0c4e187b9141a)) (q (w 0x165431b87c10f62 0x7c00a89130c7a 0x1c01481b9002e 0x64002890d0006) (w 0x6c0208013002a 0x3400e40038002 0x4c00a8003120a 0x321a003c0190036))))))) (q (q (q (q (q (w 0x25c2005c00105fa 0x1d6c1f48bfb0086 0xb43da83cf0fea 0x16dc21283911216) (w 0x38c1a080710b46 0x321c64280590aba 0xbc148818f0956 0x66a007c001055e)) (q (w 0x16dc039805f005a 0x38c1a0891300e2 0x321c642800f0aba 0x6e400b800b0956) (w 0x127c00680070052 0x6c00189050042 0x400980150032 0x1e00080368007))) (q (q (w 0x941e9809707d9 0x22005c0010946 0x2c001c0010006 0x401b8002801b) (w 0xf6438582f6801f 0x11fc65383c305fa 0x112446486271bc6 0x2ec25780b30216)) (q (w 0x24fc2c8800d004e 0x3c00180111252 0x3ba009c0050002 0x1fb200accab06ba) (w 0x26fc21f803d05c6 0x231425780b30b22 0x140c08580010602 0x1fe200ac001002a)))) (q (q (q (w 0x22fc01e80f904c2 0x12bc059810b137e 0x442818015124a 0xa4c13b40158002) (w 0xf407c81d30fee 0x2cc08589bf117a 0x246c48a8591095e 0x45518011002a)) (q (w 0x34013800f000a 0x9da007c0130006 0x250458688010b22 0x2cc4df89b10266) (w 0x3e40e98001095e 0x232a00ac007000a 0x4257810b1362 0x5415f892a802f))) (q (q (w 0x4c0078011002e 0xe0068003004e 0x2600080090c5e 0x1c004400b8016) (w 0x15ac2d185d6800f 0xbf413484cb102a 0x1124313847f194e 0x24001864b0166)) (q (w 0x1c0028001121a 0x3600484af0016 0x22d2007c30f11a1 0x2c0074013861e) (w 0x2e0008009001a 0x4059818f00b1 0x15f2007c915001b 0x11fc65380c90996))))) (q (q (q (w 0x2cc21f84490c4e 0x400480030c96 0x2c00280f9002b 0x1c2c1e182f6802f) (w 0x329c6f182fd00e2 0x189c2c8847f05fe 0x342ae84491236 0x24001864b0166)) (q (w 0x2c00280170002 0x6600484af000e 0x4400c8017001d 0x2425780050012) (w 0x203417e847e801f 0x10fc22480490c4e 0xa44001864b0166 0x1c0078005118a))) (q (q (w 0xe00484af0002 0xc45e84ad0019 0xe004800f000a 0x3e400484af0029) (w 0x234a003c0050016 0x2431a8995001a 0x1c0028009061e 0xc00980010006)) (w 0x2408580010012 0x2 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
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
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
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
  intro h12 h16 h28 h44 h58 h59 h64 h92 h100 h106 h114 h116 h123
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u98 := (R u114 (R u106 (R u100 Z1752 100) 106) 114)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2544196 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3917,(R u1 Z5 1),(R u1 Z5 1)⟩,Z995,(R u101 Z1898 101),(R Z2881 u64 64)⟩,⟨⟨(R Z297 u69 69),Z4018,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1189,(R (R u106 (R Z2168 u98 98) 106) u122 122),(R Z3259 u123 123)⟩,⟨⟨Z550,Z4101,Z550,Z550⟩,(R u92 (R Z1444 u76 76) 92),Z2387,Z3456⟩,⟨Z774,Z1586,Z2636,Z3746⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3959,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1038 u116 116),(R u37 Z1960 37),(R u121 Z2939 121)⟩,⟨⟨Z391,Z4037,Z391,Z391⟩,Z1220,(R u106 (R u100 Z2251 100) 106),Z3304⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z4140,(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,Z1506,Z2417,Z3515⟩,⟨Z830,(R (R (R Z1629 u16 16) u28 28) u64 64),(R u101 (R u85 Z2746 85) 101),Z3817⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3979,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1085 21),Z2019,(R u121 Z3138 121)⟩,⟨⟨(R u65 Z447 65),Z4059,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1309 u25 25) u28 28),(R u101 Z2313 101),Z3322⟩,⟨⟨(R Z668 u69 69),Z4164,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1537,(R (R Z2456 u44 44) u64 64),Z3577⟩,⟨(R u114 Z925 114),(R (R (R Z1733 u36 36) u42 42) u50 50),Z2806,Z3862⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3999,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u21 Z1141 21),Z2053,(R Z3207 u122 122)⟩,⟨⟨(R u106 Z504 106),Z4078,(R u106 Z504 106),(R u106 Z504 106)⟩,(R u92 Z1372 92),Z2365,Z3372⟩,⟨Z709,Z1558,(R u114 Z2574 114),Z3645⟩,⟨Z962,(R u100 Z1851 100),Z2849,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3943,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1008,(R u37 Z1908 37),Z2887⟩,⟨⟨Z333,Z4024,Z333,Z333⟩,Z1195,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3291⟩,⟨⟨Z556,Z4127,Z556,Z556⟩,(R u21 Z1455 21),Z2392,Z3488⟩,⟨Z806,Z1591,(R (R Z2644 u116 116) u123 123),Z3759⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3963,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1062 85),(R u37 Z1972 37),(R u121 Z2943 121)⟩,⟨⟨Z402,Z4044,Z402,Z402⟩,Z1226,(R u100 Z2257 100),Z3308⟩,⟨⟨Z622,Z4152,Z622,Z622⟩,Z1514,Z2424,Z3522⟩,⟨(R u85 (R u65 Z868 65) 85),(R u92 Z1643 92),Z2769,Z3824⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3983,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1106 85),(R Z2033 u36 36),Z3155⟩,⟨⟨Z459,Z4063,Z459,Z459⟩,(R u92 Z1326 92),Z2325,Z3328⟩,⟨Z688,Z1541,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3608⟩,⟨Z930,(R Z1788 u36 36),Z2814,Z3868⟩⟩,⟨⟨⟨Z179,Z4006,Z179,Z179⟩,(R u85 Z1156 85),Z2057,Z3231⟩,⟨⟨(R u12 Z513 12),Z4086,(R u12 Z513 12),(R u12 Z513 12)⟩,(R u92 Z1421 92),Z2369,Z3403⟩,⟨Z719,Z1562,(R (R u114 (R Z2592 u98 98) 114) u122 122),Z3663⟩,⟨Z971,(R u100 (R Z1866 u98 98) 100),Z2853,Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3947,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1014 u28 28),(R u101 Z1933 101),Z2900⟩,⟨⟨Z344,Z4029,Z344,Z344⟩,Z1200,(R (R Z2196 u41 41) u59 59),Z3295⟩,⟨⟨(R Z560 u76 76),Z4131,(R Z560 u76 76),(R Z560 u76 76)⟩,(R u85 Z1487 85),Z2404,Z3501⟩,⟨Z813,Z1597,Z2654,Z3763⟩⟩,⟨⟨⟨Z88,Z3967,Z88,Z88⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1988 101),(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨Z406,Z4048,Z406,Z406⟩,(R u121 Z1268 121),(R u100 Z2266 100),Z3313⟩,⟨⟨Z645,Z4156,Z645,Z645⟩,Z1524,Z2428,Z3563⟩,⟨Z894,(R u92 Z1651 92),(R u114 Z2792 114),Z3829⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3987,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1110 85),(R u100 Z2044 100),Z3187⟩,⟨⟨(R u12 Z471 12),Z4069,(R u12 Z471 12),(R u12 Z471 12)⟩,Z1341,Z2343,Z3337⟩,⟨(R Z692 u16 16),Z1545,Z2475,Z3614⟩,⟨Z944,(R u100 Z1799 100),Z2830,Z3878⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4010,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u85 Z1167 85),(R u121 (R u106 Z2100 106) 121),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u12 Z518 12),Z4092,(R u12 Z518 12),(R u12 Z518 12)⟩,(R u92 Z1427 92),(R u106 Z2373 106),Z3433⟩,⟨Z723,Z1571,Z2601,Z3670⟩,⟨Z981,(R (R u100 (R Z1870 u98 98) 100) u116 116),Z2859,Z3904⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3954,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1021,(R u101 Z1941 101),(R Z2908 u116 116)⟩,⟨⟨Z353,Z4033,Z353,Z353⟩,Z1214,(R Z2220 u123 123),Z3300⟩,⟨⟨(R u12 Z567 12),Z4136,(R u12 Z567 12),(R u12 Z567 12)⟩,Z1500,Z2413,Z3509⟩,⟨Z823,Z1603,(R u37 (R u21 Z2716 21) 37),Z3789⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3974,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1080 21),(R u101 Z1998 101),(R u92 Z3097 92)⟩,⟨⟨(R u65 Z437 65),Z4052,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u121 Z1280 121),(R u101 Z2304 101),Z3317⟩,⟨⟨Z656,Z4160,Z656,Z656⟩,Z1530,Z2432,Z3570⟩,⟨Z921,(R u37 (R u1 Z1672 1) 37),(R u114 Z2797 114),Z3858⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3991,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u21 Z1130 21),(R u100 Z2048 100),Z3200⟩,⟨⟨(R u106 Z492 106),Z4074,(R u106 Z492 106),(R u106 Z492 106)⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),(R u106 Z2356 106),Z3351⟩,⟨Z698,Z1553,Z2484,Z3618⟩,⟨Z954,Z1809,Z2839,Z3883⟩⟩,⟨⟨⟨Z287,Z4014,Z287,Z287⟩,(R u85 Z1171 85),(R u106 Z2156 106),Z3246⟩,⟨⟨(R u12 Z522 12),Z4097,(R u12 Z522 12),(R u12 Z522 12)⟩,(R u92 Z1435 92),Z2382,Z3439⟩,⟨Z751,Z1582,(R (R Z2616 u49 49) u59 59),Z3719⟩,⟨Z986,(R u101 Z1889 101),Z2869,Z3911⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3940,(R u1 Z16 1),(R u1 Z16 1)⟩,Z996,(R u101 (R Z1904 u69 69) 101),(R Z2883 u64 64)⟩,⟨⟨(R Z298 u69 69),Z4019,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1190,(R (R u106 (R Z2169 u98 98) 106) u122 122),(R Z3260 u123 123)⟩,⟨⟨Z551,Z4102,Z551,Z551⟩,(R u92 (R Z1445 u76 76) 92),Z2388,Z3458⟩,⟨Z775,Z1587,Z2639,Z3752⟩⟩,⟨⟨⟨Z61,Z3960,Z61,Z61⟩,(R u21 Z1044 21),(R u37 Z1961 37),(R u121 Z2940 121)⟩,⟨⟨Z396,Z4040,Z396,Z396⟩,Z1221,(R u106 Z2252 106),Z3305⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),Z4148,(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,Z1511,Z2418,Z3517⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R (R Z1631 u16 16) u28 28) u64 64),Z2753,Z3820⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3980,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1086 21),Z2025,(R u121 Z3143 121)⟩,⟨⟨(R u65 Z449 65),Z4060,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u92 Z1316 92),(R u101 Z2317 101),Z3323⟩,⟨⟨(R Z669 u69 69),Z4165,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1538,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3578⟩,⟨(R u114 Z927 114),Z1765,Z2811,Z3863⟩⟩,⟨⟨⟨Z173,Z4000,Z173,Z173⟩,(R u21 Z1142 21),(R u100 Z2054 100),(R Z3209 u122 122)⟩,⟨⟨(R u106 Z505 106),Z4083,(R u106 Z505 106),(R u106 Z505 106)⟩,(R u92 Z1373 92),(R u106 Z2366 106),Z3375⟩,⟨Z710,Z1559,(R (R (R u114 (R Z2588 u98 98) 114) u116 116) u122 122),Z3649⟩,⟨Z968,(R u100 Z1853 100),Z2850,Z3897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3944,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1010 u28 28),(R u37 Z1909 37),Z2888⟩,⟨⟨Z334,Z4025,Z334,Z334⟩,Z1196,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3292⟩,⟨⟨Z557,Z4128,Z557,Z557⟩,(R u21 Z1461 21),Z2394,Z3491⟩,⟨Z807,Z1592,(R (R Z2645 u116 116) u123 123),Z3760⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3964,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1066 85),(R u101 Z1985 101),(R u121 Z2944 121)⟩,⟨⟨Z403,Z4045,Z403,Z403⟩,Z1228,(R u106 (R u100 Z2260 100) 106),Z3309⟩,⟨⟨(R Z642 u5 5),Z4153,(R Z642 u5 5),(R Z642 u5 5)⟩,Z1515,Z2425,Z3524⟩,⟨(R u85 (R u65 Z873 65) 85),(R u92 Z1644 92),(R Z2778 u50 50),Z3825⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3984,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1107 85),(R Z2034 u36 36),Z3158⟩,⟨⟨(R u12 Z460 12),Z4064,(R u12 Z460 12),(R u12 Z460 12)⟩,(R u92 Z1328 92),Z2329,Z3331⟩,⟨Z689,Z1542,Z2464,Z3610⟩,⟨Z936,(R u100 Z1796 100),Z2815,Z3873⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4007,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u85 Z1157 85),Z2061,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u12 Z515 12),Z4089,(R u12 Z515 12),(R u12 Z515 12)⟩,(R u92 Z1422 92),Z2370,Z3415⟩,⟨Z720,Z1563,(R (R (R u114 (R Z2593 u98 98) 114) u116 116) u122 122),Z3665⟩,⟨Z972,(R (R u100 (R Z1867 u98 98) 100) u116 116),Z2855,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3948,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1015 u28 28),(R u101 Z1934 101),Z2901⟩,⟨⟨Z346,Z4030,Z346,Z346⟩,Z1201,Z2209,Z3296⟩,⟨⟨(R Z561 u76 76),Z4132,(R Z561 u76 76),(R Z561 u76 76)⟩,(R u85 Z1490 85),Z2409,Z3505⟩,⟨Z817,Z1598,Z2656,Z3764⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3968,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1076,(R u101 Z1995 101),(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨(R u1 Z411 1),Z4049,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u121 Z1271 121),Z2276,Z3314⟩,⟨⟨Z647,Z4157,Z647,Z647⟩,Z1525,Z2429,Z3564⟩,⟨Z897,Z1656,Z2793,Z3830⟩⟩,⟨⟨⟨Z139,Z3988,Z139,Z139⟩,(R u85 Z1111 85),Z2045,Z3192⟩,⟨⟨(R u12 Z473 12),Z4070,(R u12 Z473 12),(R u12 Z473 12)⟩,(R (R Z1362 u25 25) u28 28),Z2344,Z3338⟩,⟨(R Z694 u16 16),Z1546,Z2477,Z3615⟩,⟨Z945,(R u100 Z1800 100),Z2832,Z3879⟩⟩,⟨⟨⟨Z247,Z4011,Z247,Z247⟩,(R u85 Z1168 85),(R u121 Z2102 121),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u12 Z519 12),Z4093,(R u12 Z519 12),(R u12 Z519 12)⟩,(R u92 Z1429 92),(R u106 Z2374 106),Z3434⟩,⟨Z724,Z1572,Z2604,Z3689⟩,⟨Z982,(R u37 Z1873 37),Z2862,Z3905⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3955,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1027,(R Z1957 u98 98),Z2909⟩,⟨⟨Z372,Z4034,Z372,Z372⟩,Z1215,(R Z2221 u123 123),Z3301⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4137,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,Z1501,Z2414,Z3510⟩,⟨(R Z824 u76 76),Z1606,(R u101 (R u85 Z2736 85) 101),Z3792⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3975,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1081 21),(R u101 Z2000 101),(R (R (R Z3099 u116 116) u122 122) u123 123)⟩,⟨⟨(R u65 Z440 65),Z4055,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1282,(R u101 Z2307 101),Z3318⟩,⟨⟨Z660,Z4161,Z660,Z660⟩,Z1532,Z2433,Z3572⟩,⟨(R u114 Z922 114),(R u101 (R u65 Z1698 65) 101),(R u114 Z2798 114),Z3859⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3992,(R u12 Z152 12),(R u12 Z152 12)⟩,(R u21 Z1131 21),(R u100 Z2049 100),Z3204⟩,⟨⟨(R u106 Z495 106),Z4075,(R u106 Z495 106),(R u106 Z495 106)⟩,(R (R Z1366 u28 28) u59 59),Z2358,Z3352⟩,⟨Z703,Z1554,Z2486,Z3619⟩,⟨Z956,Z1810,Z2840,Z3884⟩⟩,⟨⟨⟨Z288,Z4015,Z288,Z288⟩,Z1180,(R (R u106 (R Z2164 u98 98) 106) u122 122),Z3247⟩,⟨⟨Z528,Z4098,Z528,Z528⟩,(R u92 Z1438 92),Z2383,Z3447⟩,⟨Z771,Z1583,(R (R Z2618 u49 49) u59 59),Z3721⟩,⟨Z988,(R u101 Z1890 101),Z2875,Z3914⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3941,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z999,Z1905,(R Z2884 u64 64)⟩,⟨⟨Z300,Z4020,Z300,Z300⟩,Z1191,Z2170,(R Z3262 u123 123)⟩,⟨⟨Z554,Z4124,Z554,Z554⟩,(R u92 (R Z1446 u76 76) 92),Z2389,Z3465⟩,⟨Z776,Z1588,(R (R Z2641 u116 116) u123 123),Z3756⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3961,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1969 37),(R u121 Z2941 121)⟩,⟨⟨Z400,Z4041,Z400,Z400⟩,Z1222,(R u100 Z2254 100),Z3306⟩,⟨⟨Z618,Z4150,Z618,Z618⟩,Z1512,Z2420,Z3519⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R (R Z1632 u16 16) u28 28) u64 64),Z2767,Z3821⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3981,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1103 85),Z2026,(R u121 Z3144 121)⟩,⟨⟨(R u65 Z450 65),Z4061,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1322,(R u101 Z2320 101),Z3325⟩,⟨⟨(R Z670 u69 69),Z4166,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1539,(R (R Z2459 u16 16) u64 64),Z3579⟩,⟨(R u114 Z928 114),Z1782,Z2812,Z3864⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4003,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u21 Z1144 21),(R u100 Z2055 100),(R Z3210 u122 122)⟩,⟨⟨(R Z506 u76 76),Z4084,(R Z506 u76 76),(R Z506 u76 76)⟩,(R u92 Z1375 92),(R u106 Z2367 106),Z3395⟩,⟨Z713,Z1560,(R (R (R u114 Z2589 114) u116 116) u122 122),Z3651⟩,⟨Z969,(R u100 Z1862 100),Z2851,Z3898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3945,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1011 u28 28),(R u37 Z1913 37),Z2893⟩,⟨⟨Z335,Z4027,Z335,Z335⟩,Z1197,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3293⟩,⟨⟨Z558,Z4129,Z558,Z558⟩,(R u85 Z1475 85),Z2395,Z3495⟩,⟨Z811,Z1595,(R Z2646 u123 123),Z3761⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3965,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1068 85),(R u101 Z1986 101),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z404,Z4046,Z404,Z404⟩,Z1230,(R u106 Z2261 106),Z3310⟩,⟨⟨(R Z643 u5 5),Z4154,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1516,Z2426,Z3525⟩,⟨(R u85 (R u65 Z875 65) 85),(R u92 Z1645 92),(R u114 Z2790 114),Z3826⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3985,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1108 85),(R u100 Z2042 100),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u12 Z462 12),Z4065,(R u12 Z462 12),(R u12 Z462 12)⟩,Z1331,Z2332,Z3333⟩,⟨Z690,Z1543,Z2469,Z3612⟩,⟨Z941,(R u100 Z1797 100),Z2824,Z3874⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4008,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u85 Z1159 85),(R u121 (R u106 Z2093 106) 121),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u12 Z516 12),Z4090,(R u12 Z516 12),(R u12 Z516 12)⟩,(R u92 Z1424 92),Z2371,Z3417⟩,⟨Z721,Z1566,Z2594,Z3666⟩,⟨Z979,(R (R u100 (R Z1868 u98 98) 100) u116 116),Z2856,Z3902⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3951,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u92 Z1017 92),(R u101 Z1939 101),(R Z2906 u116 116)⟩,⟨⟨(R Z347 u69 69),Z4031,(R Z347 u69 69),(R Z347 u69 69)⟩,Z1202,(R Z2217 u123 123),Z3297⟩,⟨⟨(R Z562 u76 76),Z4134,(R Z562 u76 76),(R Z562 u76 76)⟩,(R u85 Z1493 85),Z2411,Z3506⟩,⟨Z818,Z1599,Z2665,Z3784⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3971,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1077 21),(R u101 Z1996 101),Z3052⟩,⟨⟨(R (R Z429 u25 25) u41 41),Z4050,(R (R Z429 u25 25) u41 41),(R (R Z429 u25 25) u41 41)⟩,(R u121 Z1274 121),(R u37 Z2278 37),Z3315⟩,⟨⟨Z648,Z4158,Z648,Z648⟩,Z1527,Z2430,Z3568⟩,⟨(R Z906 u50 50),Z1659,Z2794,Z3832⟩⟩,⟨⟨⟨Z141,Z3989,Z141,Z141⟩,(R u85 Z1112 85),Z2046,Z3198⟩,⟨⟨(R Z484 u42 42),Z4072,(R Z484 u42 42),(R Z484 u42 42)⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2345,Z3339⟩,⟨(R Z695 u16 16),Z1547,Z2482,Z3616⟩,⟨Z946,(R u100 Z1801 100),Z2837,Z3880⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4012,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1169 85),(R u121 Z2106 121),Z3239⟩,⟨⟨(R u12 Z520 12),Z4095,(R u12 Z520 12),(R u12 Z520 12)⟩,(R u92 Z1431 92),Z2375,Z3436⟩,⟨(R Z747 u16 16),Z1579,Z2613,Z3690⟩,⟨Z983,(R u37 Z1882 37),Z2865,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3957,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u92 Z1029 92),Z1958,(R Z2910 u116 116)⟩,⟨⟨(R Z378 u16 16),Z4035,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1216,(R Z2222 u123 123),Z3302⟩,⟨⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),Z4138,(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,Z1503,Z2415,Z3512⟩,⟨(R Z828 u76 76),Z1608,(R u101 (R u85 Z2742 85) 101),Z3810⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3977,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1083 21),Z2009,(R u121 Z3132 121)⟩,⟨⟨(R u65 Z441 65),Z4056,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1288,(R u101 Z2310 101),Z3319⟩,⟨⟨(R Z665 u69 69),Z4162,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1533,Z2435,Z3574⟩,⟨Z923,(R u101 (R u65 Z1703 65) 101),Z2799,Z3860⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3997,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u21 Z1133 21),(R u100 Z2050 100),(R Z3205 u122 122)⟩,⟨⟨Z502,Z4076,Z502,Z502⟩,(R u92 Z1369 92),(R u106 Z2361 106),Z3353⟩,⟨Z704,Z1556,Z2487,Z3620⟩,⟨Z957,Z1811,Z2841,Z3885⟩⟩,⟨⟨⟨Z291,Z4016,Z291,Z291⟩,Z1182,(R (R u106 Z2166 106) u122 122),Z3252⟩,⟨⟨Z531,Z4099,Z531,Z531⟩,(R u92 (R Z1441 u76 76) 92),Z2385,Z3449⟩,⟨Z772,Z1584,(R Z2619 u59 59),Z3722⟩,⟨Z989,(R u101 Z1894 101),Z2878,Z3915⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3942,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1005,(R u37 Z1907 37),(R Z2885 u64 64)⟩,⟨⟨Z331,Z4021,Z331,Z331⟩,Z1193,Z2188,(R Z3263 u123 123)⟩,⟨⟨Z555,Z4126,Z555,Z555⟩,(R u21 Z1449 21),Z2390,Z3467⟩,⟨Z805,Z1589,(R (R Z2642 u116 116) u123 123),Z3758⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3962,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1060 85),(R u37 Z1970 37),(R u121 Z2942 121)⟩,⟨⟨Z401,Z4043,Z401,Z401⟩,Z1223,Z2255,Z3307⟩,⟨⟨Z621,Z4151,Z621,Z621⟩,Z1513,Z2421,Z3521⟩,⟨(R u85 (R u65 Z862 65) 85),(R u92 Z1633 92),Z2768,Z3823⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3982,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1104 85),Z2031,(R u121 Z3150 121)⟩,⟨⟨Z455,Z4062,Z455,Z455⟩,(R u92 Z1325 92),(R u101 Z2322 101),Z3327⟩,⟨⟨Z671,Z4167,Z671,Z671⟩,Z1540,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3602⟩,⟨(R u114 Z929 114),Z1785,Z2813,Z3866⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4004,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u21 Z1145 21),(R u100 Z2056 100),Z3211⟩,⟨⟨Z512,Z4085,Z512,Z512⟩,(R Z1393 u123 123),(R u106 Z2368 106),Z3399⟩,⟨Z718,Z1561,(R (R (R u114 (R Z2591 u98 98) 114) u116 116) u122 122),Z3661⟩,⟨Z970,(R (R u100 (R Z1865 u98 98) 100) u116 116),Z2852,Z3899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3946,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1013 u28 28),(R u37 Z1915 37),Z2899⟩,⟨⟨Z343,Z4028,Z343,Z343⟩,Z1199,(R (R Z2195 u44 44) u59 59),Z3294⟩,⟨⟨(R Z559 u76 76),Z4130,(R Z559 u76 76),(R Z559 u76 76)⟩,(R u85 Z1481 85),Z2401,Z3500⟩,⟨Z812,Z1596,Z2652,Z3762⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3966,(R Z87 u98 98),(R Z87 u98 98)⟩,(R u85 Z1073 85),(R u101 Z1987 101),(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨Z405,Z4047,Z405,Z405⟩,(R u121 Z1265 121),(R u106 (R u100 Z2263 100) 106),Z3311⟩,⟨⟨(R Z644 u5 5),Z4155,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1517,Z2427,Z3545⟩,⟨Z883,(R u92 Z1650 92),(R u114 Z2791 114),Z3828⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3986,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1109 85),(R u100 Z2043 100),Z3186⟩,⟨⟨(R u12 Z470 12),Z4066,(R u12 Z470 12),(R u12 Z470 12)⟩,(R Z1339 u122 122),Z2333,Z3335⟩,⟨Z691,Z1544,Z2474,Z3613⟩,⟨Z943,(R u100 Z1798 100),Z2829,Z3875⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4009,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u85 Z1166 85),(R u121 (R u106 Z2096 106) 121),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u12 Z517 12),Z4091,(R u12 Z517 12),(R u12 Z517 12)⟩,(R u92 Z1425 92),(R u106 Z2372 106),Z3432⟩,⟨Z722,Z1569,Z2600,Z3668⟩,⟨Z980,(R (R u100 Z1869 100) u116 116),Z2858,Z3903⟩⟩⟩,⟨⟨⟨⟨Z35,Z3952,Z35,Z35⟩,Z1018,(R u101 Z1940 101),(R Z2907 u116 116)⟩,⟨⟨(R Z349 u69 69),Z4032,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1205,(R Z2219 u123 123),Z3299⟩,⟨⟨(R Z563 u76 76),Z4135,(R Z563 u76 76),(R Z563 u76 76)⟩,Z1496,Z2412,Z3508⟩,⟨Z819,Z1601,(R u37 (R u21 Z2710 21) 37),Z3787⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3972,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1078 21),(R u101 Z1997 101),(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64)⟩,⟨⟨(R u65 Z434 65),Z4051,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u121 Z1277 121),(R u37 Z2285 37),Z3316⟩,⟨⟨Z650,Z4159,Z650,Z650⟩,Z1529,Z2431,Z3569⟩,⟨(R Z908 u50 50),(R u37 (R u1 Z1666 1) 37),(R u114 Z2796 114),Z3854⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3990,(R u12 Z146 12),(R u12 Z146 12)⟩,Z1129,Z2047,Z3199⟩,⟨⟨Z491,Z4073,Z491,Z491⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),(R Z2354 u42 42),Z3341⟩,⟨(R Z697 u16 16),Z1550,Z2483,Z3617⟩,⟨Z953,Z1808,Z2838,Z3881⟩⟩,⟨⟨⟨Z284,Z4013,Z284,Z284⟩,(R u85 Z1170 85),(R u106 Z2144 106),Z3245⟩,⟨⟨(R u12 Z521 12),Z4096,(R u12 Z521 12),(R u12 Z521 12)⟩,(R u92 Z1433 92),Z2379,Z3437⟩,⟨(R Z749 u16 16),Z1580,(R (R Z2615 u49 49) u59 59),Z3716⟩,⟨Z985,(R u37 (R Z1888 u5 5) 37),Z2866,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3958,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u92 Z1032 92),(R u37 Z1959 37),(R Z2911 u116 116)⟩,⟨⟨(R Z379 u16 16),Z4036,(R Z379 u16 16),(R Z379 u16 16)⟩,Z1217,(R u106 Z2250 106),Z3303⟩,⟨⟨(R (R (R u12 Z589 12) u28 28) u44 44),Z4139,(R (R (R u12 Z589 12) u28 28) u44 44),(R (R (R u12 Z589 12) u28 28) u44 44)⟩,Z1504,Z2416,Z3514⟩,⟨(R Z829 u76 76),(R (R Z1628 u28 28) u64 64),(R u101 (R u85 Z2745 85) 101),Z3816⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3978,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1084 21),Z2011,(R u121 Z3137 121)⟩,⟨⟨(R u65 Z443 65),Z4058,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1305,(R u101 Z2311 101),Z3321⟩,⟨⟨(R Z666 u69 69),Z4163,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1536,Z2437,Z3575⟩,⟨(R u114 Z924 114),(R u101 (R u65 Z1704 65) 101),Z2803,Z3861⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3998,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u21 Z1140 21),Z2052,(R Z3206 u122 122)⟩,⟨⟨(R u106 Z503 106),Z4077,(R u106 Z503 106),(R u106 Z503 106)⟩,(R u92 Z1370 92),(R u106 Z2362 106),Z3359⟩,⟨Z707,Z1557,(R u121 (R u114 Z2516 114) 121),Z3633⟩,⟨Z959,Z1817,Z2842,Z3886⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4017,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1187,(R (R u106 (R Z2167 u98 98) 106) u122 122),(R Z3258 u123 123)⟩,⟨⟨Z532,Z4100,Z532,Z532⟩,(R u92 (R Z1443 u76 76) 92),Z2386,Z3452⟩,⟨Z773,Z1585,(R (R Z2620 u49 49) u59 59),Z3724⟩,⟨Z992,(R u101 Z1895 101),(R Z2880 u64 64),Z3916⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
