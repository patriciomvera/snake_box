import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s1652298 : Store4 := (node (node (node (node (node (lf 141841429446660) (lf 29140480991253) (lf 62129454243881) (lf 3285391)) (node (lf 14161240211) (lf 140200686117039) (lf 141303419363537) (lf 15302115428)) (node (lf 1368227) (lf 936859236700815496) (lf 9445881521099734106334) (lf 1925312)) (node (lf 3288703013) (lf 16711885001) (lf 3506487) (lf 3288703013))) (node (node (lf 11074084997) (lf 136902151184565) (lf 893035) (lf 3473785)) (node (lf 12416360585) (lf 9445602264933595545776) (lf 2056419) (lf 13423108168)) (node (lf 125905424130181) (lf 5436448837) (lf 1157564759124410560) (lf 2064451)) (node (lf 15906218125) (lf 138553297944780) (lf 3375433) (lf 15906218125))) (node (node (lf 40134926016521) (lf 12819325083) (lf 139104127590605) (lf 92368640737296)) (node (lf 120409073901723) (lf 6778626117) (lf 136905775325369) (lf 17046986878)) (node (lf 783718705347707014) (lf 12322920481182758518798) (lf 3211529) (lf 136354743648356)) (node (lf 8781505959783715618958) (lf 59930162520101) (lf 3359063) (lf 8781505959783715618958))) (node (node (lf 918828892453707908) (lf 106115557073053) (lf 132507191861423) (lf 109961632350236)) (node (lf 2214830097) (lf 1646665) (lf 9372081034554964132026) (lf 13087703092)) (node (lf 828755251310133384) (lf 7583965257) (lf 3457321) (lf 17047576702)) (node (lf 106114751766673) (lf 13208337187768711561254) (lf 3342691) (lf 106114751766673)))) (node (node (node (lf 1204359) (lf 1387141674136010772) (lf 66528037642341) (lf 3408241)) (node (lf 3557007381) (lf 1144019871287689390) (lf 1153054011731837136) (lf 16107421808)) (node (lf 29140078370853) (lf 647245) (lf 9445881518900173848766) (lf 17047224446)) (node (lf 3020201997) (lf 1558312547454246938) (lf 3195197) (lf 3020201997))) (node (node (lf 11074183301) (lf 12953526441) (lf 1941739) (lf 3219847)) (node (lf 101165808386184) (lf 9445602263833815416992) (lf 1126035161941164210) (lf 15436374118)) (node (lf 6641602578041397330052) (lf 7315628109) (lf 3187075) (lf 125357748158536)) (node (lf 7449468967) (lf 139652943790286) (lf 3490121) (lf 7449468967))) (node (node (lf 11342520455) (lf 1548349) (lf 1957999) (lf 13087408144)) (node (lf 51129505521685) (lf 125907571875973) (lf 1153058410315055288) (lf 13087604776)) (node (lf 22542605918217) (lf 14966972615) (lf 3162395) (lf 15772467302)) (node (lf 62125695688721) (lf 13134568226422340206628) (lf 3490135) (lf 62125695688721))) (node (node (lf 113810124955783) (lf 139100905971885) (lf 8855513644349823500462) (lf 15771861020)) (node (lf 10805829777) (lf 57729796874311) (lf 1153060609606910140) (lf 12080472116)) (node (lf 483373) (lf 101553901283135817486237712) (lf 3244331) (lf 16913465464)) (node (lf 132503030800529) (lf 1108016365720846534) (lf 3506533) (lf 132503030800529)))) (node (node (node (lf 1597587) (lf 828761849185206420) (lf 66527500738601) (lf 3359091)) (node (lf 12147925139) (lf 141300197744817) (lf 1153054011597390000) (lf 11274616867)) (node (lf 55528088969221) (lf 1679555) (lf 141304358969585) (lf 15435874371)) (node (lf 11879686309) (lf 14698569883) (lf 3162431) (lf 11879686309))) (node (node (lf 13355786375) (lf 1116998273120764072) (lf 1941613) (lf 3383707)) (node (lf 118759605141640) (lf 1614019) (lf 2039929) (lf 1925283)) (node (lf 3154452519) (lf 15906480325) (lf 3293443) (lf 131954818023496)) (node (lf 11879702671) (lf 23623073824) (lf 3342667) (lf 11879702671))) (node (node (lf 13490004101) (lf 106115557187741) (lf 69826438291535) (lf 16912613392)) (node (lf 8117414157133615939724) (lf 5302198343) (lf 8523833435) (lf 11275165736)) (node (lf 10920940888539839889416) (lf 14966972559) (lf 3277089) (lf 139653412798566)) (node (lf 62125695639569) (lf 129757741858980) (lf 3375457) (lf 62125695639569))) (node (node (lf 26940249612297) (lf 9298023808194401632412) (lf 62129856913489) (lf 139648446742556)) (node (lf 12953329821) (lf 12101532530700077023240) (lf 2089087) (lf 16912908340)) (node (lf 1433773) (lf 941365585509941392) (lf 3391797) (lf 1433773)) (node (lf 434227) (lf 1108016365720617126) (lf 3457383) (lf 434227)))) (node (node (node (lf 4630585349) (lf 516135) (lf 62129453998121) (lf 3252619)) (node (lf 12147925125) (lf 141300197695665) (lf 203417839222834) (lf 1572899)) (node (lf 99517413531813) (lf 1794255) (lf 141304224751809) (lf 16107044931)) (node (lf 11611185293) (lf 761933) (lf 3342661) (lf 11611185293))) (node (node (lf 891803995215036551) (lf 8254906427) (lf 139104396091621) (lf 3506559)) (node (lf 87421711769747) (lf 1613893) (lf 25233924200) (lf 16644333688)) (node (lf 96218610196615) (lf 1695823) (lf 3514795) (lf 126459138850916)) (node (lf 16040452263) (lf 6913040483) (lf 3391829) (lf 16040452263))) (node (node (lf 9887797121271134789636) (lf 139100906021021) (lf 140203907735783) (lf 92369446043676)) (node (lf 999903581619609754) (lf 127007486189767) (lf 17114833147) (lf 16912810024)) (node (lf 97318121824393) (lf 62127843434569) (lf 3309861) (lf 16644923512)) (node (lf 106114751783057) (lf 1892455) (lf 3490145) (lf 106114751783057))) (node (node (lf 7674638256168252850312) (lf 1432213954964701230) (lf 13577312605488242360368) (lf 12080889908)) (node (lf 319523) (lf 119311039013061) (lf 210015244632126) (lf 13423345736)) (node (lf 1532067) (lf 22817767492) (lf 3359031) (lf 1532067)) (node (lf 12148170899) (lf 57731273498697) (lf 3178861) (lf 12148170899))))) (node (node (node (node (lf 1106053) (lf 1387141674136125476) (lf 66527500755017) (lf 3309935)) (node (lf 945853788618653843) (lf 140200686117023) (lf 141303419363505) (lf 15436333158)) (node (lf 1466531) (lf 972888033719779464) (lf 9445881521099734106302) (lf 16107700336)) (node (lf 4094042157) (lf 16644776136) (lf 3522871) (lf 4094042157))) (node (node (lf 13221568645) (lf 12416622761) (lf 909419) (lf 3506553)) (node (lf 14563844233) (lf 9445602264933595545760) (lf 2056371) (lf 15301640227)) (node (lf 99517413499013) (lf 7315529805) (lf 1157564759124345024) (lf 2064579)) (node (lf 3288719399) (lf 121510666272924) (lf 3408201) (lf 3288719399))) (node (node (lf 1188989885118226436) (lf 12550824091) (lf 139104127590573) (lf 98965710602256)) (node (lf 981886983818403986) (lf 6778560517) (lf 141303956054201) (lf 98967321215016)) (node (lf 1035923583015338118) (lf 14027448519) (lf 3244301) (lf 16913301604)) (node (lf 1450033) (lf 55531981545509) (lf 3408215) (lf 1450033))) (node (node (lf 87420906365063) (lf 139101174472877) (lf 140203773452495) (lf 125354795368476)) (node (lf 158331889221648) (lf 44535120453701) (lf 141304224653533) (lf 109963242962996)) (node (lf 828759099802173576) (lf 5436416017) (lf 3522857) (lf 136355548954736)) (node (lf 132504104607917) (lf 13208364209916567142438) (lf 3375461) (lf 132504104607917)))) (node (node (node (lf 1335431) (lf 103915996881045) (lf 62129454227529) (lf 3457393)) (node (lf 3556941829) (lf 106115691421881) (lf 1153054011731837104) (lf 16644292728)) (node (lf 55528357437477) (lf 876623) (lf 141304359002361) (lf 13422362691)) (node (lf 7315234853) (lf 14967087323) (lf 3244349) (lf 7315234853))) (node (node (lf 13221666949) (lf 136902151184553) (lf 1958123) (lf 3342715)) (node (lf 118757994430600) (lf 565315) (lf 17114800375) (lf 876579)) (node (lf 8412490009117514285188) (lf 14027432133) (lf 3195139) (lf 126457259802696)) (node (lf 7449600047) (lf 122610177917086) (lf 3162443) (lf 7449600047))) (node (node (lf 13490004103) (lf 1423171021246398492) (lf 69826572574823) (lf 125353990062096)) (node (lf 6936696433977169445004) (lf 918844288368394372) (lf 136905708208312) (lf 109962437656616)) (node (lf 26940786663433) (lf 16040714439) (lf 3195163) (lf 131956831289446)) (node (lf 26941055115281) (lf 13134550210374361710628) (lf 3539287) (lf 26941055115281))) (node (node (lf 113811198828687) (lf 139100905971869) (lf 9372026984762365821102) (lf 131951865233436)) (node (lf 12953329823) (lf 44535120437257) (lf 1153060609606779068) (lf 15772057652)) (node (lf 385059) (lf 132505178595529) (lf 3309867) (lf 139654620758136)) (node (lf 132504104607889) (lf 1108016365720846502) (lf 3539301) (lf 132504104607889)))) (node (node (node (lf 873787397950718084) (lf 846776247694688404) (lf 57731139051561) (lf 3391859)) (node (lf 99516339626131) (lf 141300197728441) (lf 1007715) (lf 11275624488)) (node (lf 55528894275589) (lf 1794253) (lf 141304358969537) (lf 876611)) (node (lf 12685025453) (lf 1810525) (lf 3350935) (lf 12685025453))) (node (node (lf 11208351879) (lf 4228358203) (lf 62129722662957) (lf 3408255)) (node (lf 972878685320413320) (lf 1630403) (lf 25233924200) (lf 16107044899)) (node (lf 56628003282983) (lf 13758931085) (lf 3326211) (lf 136352864600136)) (node (lf 16040468655) (lf 23622975520) (lf 3359055) (lf 16040468655))) (node (node (lf 11342585993) (lf 139101174472891) (lf 69826438291503) (lf 10604478492)) (node (lf 8117414157133615890572) (lf 6912811079) (lf 8523833403) (lf 15771959336)) (node (lf 10920940892388331929608) (lf 16040714383) (lf 3293473) (lf 16107044971)) (node (lf 106114751783081) (lf 125909249589412) (lf 3408225) (lf 106114751783081))) (node (node (lf 82209907429028706310520840) (lf 1564735) (lf 62129722499121) (lf 1294371)) (node (lf 12953329809) (lf 12101532530700077006856) (lf 69827243663423) (lf 139650057355316)) (node (lf 1532077) (lf 14698569875) (lf 3473717) (lf 1532077)) (node (lf 3959857203) (lf 9076870067985174806694) (lf 3506535) (lf 3959857203)))) (node (node (node (lf 2483200005) (lf 170428463464486) (lf 66527500509225) (lf 3375481)) (node (lf 99516339626117) (lf 141300197695649) (lf 2056439) (lf 1573027)) (node (lf 125905692598437) (lf 1925327) (lf 141304224686273) (lf 16107724912)) (node (lf 15906218149) (lf 761885) (lf 3162439) (lf 15906218149))) (node (node (lf 1122313) (lf 94905178124558541550665754) (lf 132507057823949) (lf 3539327)) (node (lf 102815008792731) (lf 5167980613) (lf 25233924200) (lf 2064419)) (node (lf 127005338443943) (lf 5436465223) (lf 3547567) (lf 15301697636)) (node (lf 12819226767) (lf 106993846205060452603936802) (lf 3473749) (lf 12819226767))) (node (node (lf 112710479093893) (lf 106115557138605) (lf 132507192058063) (lf 98966515908636)) (node (lf 999903581619609742) (lf 127007083520135) (lf 16980599003) (lf 139649252048936)) (node (lf 97318121808009) (lf 7583965263) (lf 3211559) (lf 2064491)) (node (lf 132504104607919) (lf 61029942616135) (lf 3514795) (lf 132504104607919))) (node (node (lf 7674638256168252833928) (lf 106115691405471) (lf 13577312604388730732592) (lf 1573022)) (node (lf 417827) (lf 114912455598217) (lf 1720444884832075838) (lf 15302393956)) (node (lf 1925307) (lf 22817767444) (lf 3408183) (lf 1925307)) (node (lf 12550824083) (lf 57731273498665) (lf 3260781) (lf 12550824083))))) (node (node (node (node (lf 1335429) (lf 1387141674136125460) (lf 66527500754985) (lf 3342703)) (node (lf 1220629) (lf 140200551866527) (lf 132507191877809) (lf 1294443)) (node (lf 1859747) (lf 972891882211819656) (lf 9445881521099733975230) (lf 16644571256)) (node (lf 7315267629) (lf 1794139) (lf 3359035) (lf 7315267629))) (node (node (lf 11074117765) (lf 136901614280873) (lf 876643) (lf 3539321)) (node (lf 14564139157) (lf 9445602264933595480224) (lf 1859795) (lf 15302156388)) (node (lf 125906229502117) (lf 6241755205) (lf 1157564758855909568) (lf 17046683715)) (node (lf 4228259887) (lf 140202699612319) (lf 3424585) (lf 4228259887))) (node (node (lf 1188989886728839172) (lf 16845856923) (lf 8855504637150434525356) (lf 12886081552)) (node (lf 1286173) (lf 97926681079912863791333380) (lf 140754200477912) (lf 12886278184)) (node (lf 1384489) (lf 14966989007) (lf 3522833) (lf 139653278580836)) (node (lf 26941189333009) (lf 57731139018789) (lf 3424599) (lf 26941189333009))) (node (node (lf 96217938927759) (lf 139101174472861) (lf 140203773452463) (lf 126454307012636)) (node (lf 10805829789) (lf 57729259987013) (lf 141304224653501) (lf 125356405981236)) (node (lf 828759099802157192) (lf 62127843385361) (lf 3162411) (lf 16913399920)) (node (lf 106114751733905) (lf 127008828350631) (lf 3391845) (lf 106114751733905)))) (node (node (node (lf 1597575) (lf 846777897163571364) (lf 62129454227497) (lf 3482023)) (node (lf 1243022086335799300) (lf 106115691421873) (lf 1085498367919390896) (lf 2064542)) (node (lf 29139809902597) (lf 12175328519692063703106) (lf 141304359002353) (lf 15301640259)) (node (lf 4094009357) (lf 14832853203) (lf 3309885) (lf 4094009357))) (node (node (lf 13221798021) (lf 16711688377) (lf 1925347) (lf 3416479)) (node (lf 118759605141652) (lf 581699) (lf 16712130791) (lf 1925155)) (node (lf 8412526040113556504708) (lf 14832771277) (lf 3227907) (lf 13422649416)) (node (lf 11879702695) (lf 23623073872) (lf 3244363) (lf 11879702695))) (node (node (lf 110512261111943) (lf 1423171020843745308) (lf 69826572574799) (lf 15771762704)) (node (lf 8117288054694580748428) (lf 1026932878448541828) (lf 140754200232120) (lf 125355600674856)) (node (lf 10920688686960707141640) (lf 13893165199) (lf 3211553) (lf 136354877866086)) (node (lf 62125695672361) (lf 13134568226422339960868) (lf 3391835) (lf 62125695672361))) (node (node (lf 927837190414786694) (lf 139100905906333) (lf 1974385) (lf 136349911810076)) (node (lf 106113677910161) (lf 12101532530700077023300) (lf 1139548160517701820) (lf 131953475846196)) (node (lf 483363) (lf 132505178579145) (lf 3326251) (lf 17047715966)) (node (lf 8855234388183685070992) (lf 1071983720075411622) (lf 3359079) (lf 8855234388183685070992)))) (node (node (node (lf 1409359877) (lf 846777897163456660) (lf 66528037642313) (lf 3506547)) (node (lf 10537312389) (lf 106115557105825) (lf 1007667) (lf 12080021539)) (node (lf 88255274378863047984037892) (lf 1925325) (lf 141304358904001) (lf 1925187)) (node (lf 15906250925) (lf 761947) (lf 3547567) (lf 15906250925))) (node (node (lf 13355835527) (lf 4094124083) (lf 13429734148749316948012) (lf 3441023)) (node (lf 1269787) (lf 1728707) (lf 25233924200) (lf 16107462768)) (node (lf 6912548903) (lf 15906611405) (lf 3350935) (lf 16913072200)) (node (lf 12819226791) (lf 193520221159456) (lf 3342673) (lf 12819226791))) (node (node (lf 13490069641) (lf 103916399665309) (lf 110620845065368920025317422) (lf 10469269532)) (node (lf 855771900802187406) (lf 6912860231) (lf 8255135803) (lf 131952670539816)) (node (lf 10920940892388331913224) (lf 1712209) (lf 3326241) (lf 16108052592)) (node (lf 97318524493969) (lf 1062975421309026468) (lf 3440993) (lf 97318524493969))) (node (node (lf 7674566190327676371080) (lf 8523341883) (lf 13577312605488510992464) (lf 1335454)) (node (lf 1335331) (lf 114912455614661) (lf 210015244730478) (lf 1572931)) (node (lf 1925293) (lf 119860928987282) (lf 3506485) (lf 1925293)) (node (lf 483379) (lf 62129454243941) (lf 3539303) (lf 483379)))) (node (node (node (lf 4630683653) (lf 106115288703145) (lf 108807456308923179341512744) (lf 3408249)) (node (lf 10805747849) (lf 141300197630113) (lf 2023651) (lf 548899)) (node (lf 99517145063557) (lf 1925339) (lf 141303956250817) (lf 16643981379)) (node (lf 12684992653) (lf 139103053766813) (lf 3227975) (lf 12684992653))) (node (node (lf 40133315338245) (lf 12819341499) (lf 139104396091597) (lf 9663963152)) (node (lf 120407194837147) (lf 6778593349) (lf 141303956299993) (lf 2064547)) (node (lf 127004935774343) (lf 7449731143) (lf 3383707) (lf 15772450916)) (node (lf 16040583343) (lf 15504023779) (lf 3490133) (lf 16040583343))) (node (node (lf 112711552966797) (lf 106115557138589) (lf 132507192058031) (lf 12886179868)) (node (lf 999903581552459918) (lf 927851487757353094) (lf 16980598971) (lf 12886376500)) (node (lf 828759099802173604) (lf 5436448841) (lf 3375401) (lf 2064619)) (node (lf 106114751766697) (lf 13208364209916567371846) (lf 3228003) (lf 106114751766697))) (node (node (lf 10403094675) (lf 140200686117051) (lf 141303419363565) (lf 1597598)) (node (lf 811043) (lf 119310502109321) (lf 141304358887647) (lf 15436611686)) (node (lf 1053944579064430754) (lf 22817570836) (lf 3424567) (lf 1053944579064430754)) (node (lf 837768498751226002) (lf 66528037642343) (lf 3309933) (lf 837768498751226002))))) (node (node (node (node (lf 1597573) (lf 1387137825643986964) (lf 57731273269289) (lf 3375473)) (node (lf 1946329093) (lf 140200551768223) (lf 141303419347121) (lf 1925278)) (node (lf 1351717) (lf 972891882211803272) (lf 9445881521099197104318) (lf 2064576)) (node (lf 4094009381) (lf 8255152219) (lf 3178813) (lf 4094009381))) (node (node (lf 13221601413) (lf 16711622837) (lf 1007723) (lf 3187075)) (node (lf 14564139169) (lf 9445602264933327044768) (lf 1859763) (lf 15435874339)) (node (lf 125906229436549) (lf 7315497029) (lf 3162371) (lf 17047249022)) (node (lf 7449485359) (lf 140202699514015) (lf 3457353) (lf 7449485359))) (node (node (lf 9731907719) (lf 9224227824150620029082) (lf 9298240007368015970476) (lf 9664225296)) (node (lf 33537319477269) (lf 125907840344261) (lf 140754200477880) (lf 11274838056)) (node (lf 26940786663461) (lf 16040730831) (lf 3178773) (lf 15435915366)) (node (lf 62125695688745) (lf 13134568226422340206660) (lf 3473751) (lf 62125695688745))) (node (node (lf 96217938911367) (lf 103915996946589) (lf 131407143362735) (lf 10469859356)) (node (lf 106113677910173) (lf 40136939708425) (lf 1153060609606910172) (lf 126455917625396)) (node (lf 368675) (lf 7583965201) (lf 3195179) (lf 139654083887216)) (node (lf 132504104607913) (lf 131407143297191) (lf 3457381) (lf 132504104607913)))) (node (node (node (lf 1335443) (lf 846777897163571348) (lf 66527500738633) (lf 3539313)) (node (lf 10537312403) (lf 141300197744825) (lf 1153054011731607728) (lf 17046945918)) (node (lf 55528894308389) (lf 1695949) (lf 141304359002305) (lf 15302418532)) (node (lf 7315365933) (lf 14967070875) (lf 3326269) (lf 7315365933))) (node (node (lf 11208302727) (lf 16711622825) (lf 2056427) (lf 3359103)) (node (lf 118759605043336) (lf 811075) (lf 17114783975) (lf 1335403)) (node (lf 1368103) (lf 14832738501) (lf 3252619) (lf 15772221512)) (node (lf 12819243183) (lf 193520221159456) (lf 3293515) (lf 12819243183))) (node (node (lf 11342520453) (lf 106115557187765) (lf 69826572574767) (lf 136349106503696)) (node (lf 8117414157133615939732) (lf 1630279) (lf 2056315) (lf 126455112319016)) (node (lf 10920940892388331929636) (lf 16040845519) (lf 3244321) (lf 16913317990)) (node (lf 62125695672337) (lf 129757741859012) (lf 3318163) (lf 62125695672337))) (node (node (lf 1187857) (lf 7084401006900703232156) (lf 62129856946225) (lf 16912711708)) (node (lf 10805813393) (lf 12101532526851584983048) (lf 1153060608667254972) (lf 136351522422836)) (node (lf 10994736881380318609442) (lf 132505178546321) (lf 3375413) (lf 10994736881380318609442)) (node (lf 1466419) (lf 1108012517094375590) (lf 3408231) (lf 1466419)))) (node (node (node (lf 2483101701) (lf 417831) (lf 66528037642281) (lf 3539315)) (node (lf 12147990677) (lf 141300197728433) (lf 811059) (lf 12080930868)) (node (lf 88255274414894044026257412) (lf 1695939) (lf 141304224751857) (lf 1925315)) (node (lf 12684992677) (lf 6241869853) (lf 3178821) (lf 12684992677))) (node (node (lf 13356032135) (lf 8254890043) (lf 13429720636300764741676) (lf 3473791)) (node (lf 155037179543579) (lf 1859779) (lf 3080313) (lf 16643981347)) (node (lf 10847144907794660253730) (lf 15906480269) (lf 3416479) (lf 139651399532616)) (node (lf 11745419407) (lf 1859683) (lf 3375445) (lf 11745419407))) (node (node (lf 13490266249) (lf 139100906021045) (lf 110621361578709332567638062) (lf 10940022812)) (node (lf 999887088878043278) (lf 12027736546106405347394) (lf 13946306040904549089338) (lf 136350717116456)) (node (lf 97318121824421) (lf 5436465225) (lf 3178789) (lf 16643981419)) (node (lf 132503030849705) (lf 129757741613220) (lf 3473761) (lf 132503030849705))) (node (node (lf 7674638247921714299016) (lf 8523341871) (lf 111225344864161882050265136) (lf 11275583528)) (node (lf 303139) (lf 119310502125765) (lf 210015244730430) (lf 1597632)) (node (lf 1925295) (lf 6241689621) (lf 3522869) (lf 1925295)) (node (lf 12550840499) (lf 66527500755045) (lf 3178857) (lf 12550840499)))) (node (node (node (lf 4630814725) (lf 12953526453) (lf 1925227) (lf 3449251)) (node (lf 14563942549) (lf 7121298999747529801888) (lf 2023603) (lf 13422362659)) (node (lf 125906229469349) (lf 1053962173398220994) (lf 1157564759124410608) (lf 16644595832)) (node (lf 15906349229) (lf 139103053652125) (lf 3342663) (lf 15906349229))) (node (node (lf 40134925950981) (lf 12819325107) (lf 139104396091565) (lf 10939924496)) (node (lf 102814874558611) (lf 4899512325) (lf 141303956299961) (lf 17046683683)) (node (lf 127005338427527) (lf 5302181903) (lf 3178761) (lf 131956697071716)) (node (lf 16040452239) (lf 1876069) (lf 3539285) (lf 16040452239))) (node (node (lf 918828891648401540) (lf 139101174472885) (lf 140203907735727) (lf 13087506460)) (node (lf 1318945) (lf 1035941177349128326) (lf 17114816699) (lf 12080144436)) (node (lf 792726454291169416) (lf 7583965261) (lf 3408169) (lf 17046683755)) (node (lf 132503030833321) (lf 13208364209916567371814) (lf 3309923) (lf 132503030833321))) (node (node (lf 12013756563) (lf 106115691307167) (lf 132507192107185) (lf 13423067208)) (node (lf 1351843) (lf 972891882211819716) (lf 141304358887615) (lf 1572971)) (node (lf 1417261) (lf 2801734) (lf 3473719) (lf 1417261)) (node (lf 1482805) (lf 62129454243913) (lf 3342701) (lf 1482805))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdfa26bc42709ad 0xb541bf476f85a6 0x48c13382148ee3 0x664065409b8136) (w 0xa040be4123832e 0x18b42f2427d84fa 0x97410f820e8bcb 0x1dd631885c08ee7)) (q (w 0x18c42bc47778b42 0x9dc098821a8ef3 0x155c2b4811502de 0x149c29685290a5e) (w 0x129c1f541158002 0x13642734557893e 0x24404c80128ef7 0x1dfe318862e8efb))) (q (q (w 0x1e06382822f0d89 0x1bb437884390dc9 0x1e1624d84e68f07 0x1e1e111821f0d89) (w 0x1e2613d827f02f9 0x13ea3c5c0eb0161 0x143c275478d899e 0x18c42db478f89b2)) (q (w 0x1e4e1bf85c10f23 0x1c1a3cac22d0f01 0x1c223cbc5130a16 0x1e663cb876d0a32) (w 0x1e043ca82290dad 0x17ee30085fa8f03 0x13aa300c28301a9 0x97c3c7479b89b2)))) (q (q (q (w 0x1e7e31885d08f3b 0x184424c47a18c5e 0x89c36b46118a7a 0xff423c47a38446) (w 0x1dac28787048f4b 0x171a3d3c7990ed2 0x16e23d4c5f10c1a 0x1eb62e987ab8c5a)) (q (w 0xdfc3cfc79f0b81 0x17662ed85d88f5f 0xeba300c0eb0c01 0x8bc37747b18f5a) (w 0x13a23d1c7a30d86 0x1cf40be47b389b2 0x1ed607f8119023e 0x19722a5c6290a95))) (q (q (w 0x1ede058878b01ca 0x3523dcc0f10ca5 0x127c10747bb81ca 0x1efe0ee817c8f7b) (w 0x1f0637183810ddd 0x19623e1c4ab098d 0x19da3e2c65d0452 0xaa23e3c67b0452)) (q (w 0x39406b47c983ce 0x1f362bc821a8f97 0x13b23e7c1f1040d 0x181a3e8c3930862) (w 0x10e427747d38c62 0x1b7411486c28fab 0x173c2d747d78f0e 0x1f660b7830d0ad6))))) (q (q (q (q (w 0xdfa3edc1f9041d 0x79c15047dd867e 0x1f8622f848a8fbf 0xa9a3f1c25f09d5) (w 0x15b23f2c0eb0506 0x18722b6c16f0a6a 0x12dc3f3c5710c5a 0xa823f5c7cf0fd3)) (q (w 0x1fb612f811904fa 0x5f23f7c4970795 0xcac18247f189ba 0x6440be47f38606) (w 0x1fde31685708feb 0x1c7e35c871f0025 0x1fe61cf843d09dd 0x1fee2de85db0ae9))) (q (q (w 0x1ffe1be87fd840e 0x20062f3860d0b75 0x16f2401c3cb06fa 0x142c26345bd8bb6) (w 0x89426348058956 0x3fc0808160900f 0x202e3d5861c9013 0x5f2406c4b706fa)) (q (w 0x9ee13f827b032a 0x13da13fc6310bd9 0x10e4245480f89a2 0x15ae2b5816e9023) (w 0x58a3e9c7d30c5d 0x4640b24813827a 0x74c0b1481583ba 0x3c404b80b2902f)))) (q (q (q (w 0x19d433e80129033 0x19f60f381628ceb 0x206e07882650551 0xa7a40ec0550155) (w 0x4a40fc1b5035a 0x157a410c095011e 0x2ca2b8c5710c5a 0xcc42234823812a)) (q (w 0xd241c783a8904b 0x17121c7c0db01aa 0xdfc31a85c58c3e 0x175430f85a4904f) (w 0x175626c85008b4b 0x86c31a861f0af9 0x1864296457d89ee 0x111a30fc0010ad2))) (q (q (w 0x20a61e783d30336 0x111c0ca819b02c9 0x20b6134817c9057 0x20be29e85c106fd) (w 0x80a416c2571059 0x18b42d1483183e2 0x11041e748338b72 0x20de22083d0906b)) (q (w 0x5f241cc1f10435 0xf2a41dc25904da 0x904144483d821e 0x14ca120c0db01ae) (w 0x121c41242898a6a 0xf440b283d3032a 0xde2243c225023e 0xf3a299c5370b72)))))) (q (q (q (q (q (w 0x172229ac3790572 0x20fe2c088258bb6 0x13da049c0930fb5 0x53a3edc273099e) (w 0x210e2068841821e 0x21161cd808906f5 0x211e08784130795 0x172429c85811071)) (q (w 0x1ebc1d8453986fe 0x1bec15e86f88b03 0x212e3d683b09093 0x5f2426c0790c89) (w 0x176c2d444df89be 0xa9c13087888b53 0xeca427c0e70552 0xaf41bc485186ce))) (q (q (w 0x14bc296800090a7 0x14be29e87cc8a5b 0xdea29ec79306f5 0x2ec06c47cd8b72) (w 0x1b8c15e86e490ab 0x158e29d856290af 0x4a2c1c53b0b05 0x4ec0be485983f2)) (q (w 0xd8420c82f090b7 0x14ee29d857690bb 0xb2a2bbc61f02dd 0xf441e980230662) (w 0x5ba30fc11f090e 0x16b418645698ad2 0x2186127817c90bf 0x956133825502f9)))) (q (q (q (w 0x854107811d10b1 0x182e306860a84cf 0x218e23d88598bae 0x102c1764865876a) (w 0x14443b24867857a 0x145c3b348698a16 0x168a434c8690eda 0x65c107486b8bca)) (q (w 0x21be30685a690db 0xdf203fc07f03f9 0x110c1e841fd9066 0x125624a84f69067) (w 0x149e29485270001 0x14f2294c5370f99 0xe6c1bd45378736 0x1582438c66f0f9b))) (q (q (w 0xe6c1d845618c1a 0x137e21784de90e7 0xdea43ac2b906f1 0x1364281484b9096) (w 0x894416826690ef 0x502133c1010276 0x189c2a448798202 0x20e05c80828a93)) (q (w 0x21ee113822d0db9 0x1bc443ec5190db9 0x10406f884c90ff 0x174442e83b30076) (w 0xd842e086310b42 0x1b1437c870306fe 0x14641338879035a 0xd0c18d82cf0a2e))))) (q (q (q (q (w 0x132c1c082dd069a 0xdc080877d095a 0x97440f42678566 0x37c30f866f0282) (w 0xeb41d987430736 0x18c42d085d110ce 0x404383837f0b82 0xacc167873506c2)) (q (w 0x1c1a30fc3e5006e 0x207e3b2877d8a3a 0xc6c43f82670c3e 0x21ec265838105ba) (w 0x99e01b82b3095a 0x12b4133887b098d 0xdfc3bb885c84cf 0x213604485368c3f))) (q (q (w 0x1c0a43dc39b0b01 0x145c36286f90c3e 0xe6c337461f8a32 0x22062e1837e90ff) (w 0x169c30685c706fd 0x12a2441c2ed0b4f 0x394337488586ea 0x22261c084ca910f)) (q (w 0x15e4445c6310ab9 0x223628b848e8af3 0x1dc1e980250251 0x220c32282b91092) (w 0x40430f803b0082 0x146437c814503fe 0x1be438183610832 0xd341a182cf0a32)))) (q (q (q (w 0x6b40b882b305ba 0xdc08081450282 0x29c06d867a80ef 0x1dc26384c5045a) (w 0x5040d681b5111a 0xd0c1a48101028a 0xdc15982dd069a 0x90c05f888480ef)) (q (w 0x133c276844302fa 0x18642ee83bb0932 0x2084067830d0b5a 0xe541cc80df1076) (w 0xecc37d865d0726 0x18544338845075a 0x176c2d085b70ba2 0xdfc2e085c90c62))) (q (q (w 0x1c0c09d836103e2 0x1be434c86f50dfe 0x131c28b85190d8a 0xf6408080770f2a) (w 0xf9416784ad0962 0xc6418d826707ce 0xdc15982dd0672 0x2fe05e80ce80ef)) (q (w 0x197433d80e5071d 0x170431885b7108a 0x5040db81b506fe 0x1314117822d0a16) (w 0x40403b83810996 0x99c01b82cf095a 0x34c0cf844680ef 0xb2c016802707a2))))))) (q (q (q (q (q (q (w 0x19bc06f88291042 0x219c42283b30e86 0x18c42d085b70ba2 0xdfc1b083a10b82) (w 0xb7439a830f0632 0x147426587650702 0x1d7415982cf045a 0x5c601b81010e0e)) (q (w 0x211218cc0e50d19 0x5c21a6c39b0f62 0x12b41f2826700ee 0xd2406d868c82e3) (w 0x50416e81b7036a 0x13141178381014e 0x40403b8171098e 0x1de01b82b3095a))) (q (q (w 0x5061c0822f0999 0xbc20b8c0e90161 0x2141bd42678076 0x91412184a88693) (w 0xe863cf83ac848b 0x2ca1f2c1b700d9 0xf9e1c0822f00ae 0x21822d6c2270995)) (q (w 0x12b426245c184b6 0x176e2b1814e8b93 0xf221f3c0e507cd 0x13ea2eec207092e) (w 0x170230ac3dd0926 0x187e15382a303b2 0x13a4151844304f9 0x8323cac4d904be)))) (q (q (q (w 0x65427484a30322 0x208603280788f3f 0x11e2430c44b09e9 0xef41f747d38fa6) (w 0x11940be4867895a 0x97c3ae85c09107 0x944130817c910b 0x2236424837c84c3)) (q (w 0x5cc0fb812b0419 0x223e31685ee82e7 0xbba448c34b08d5 0x10c427448938eee) (w 0x18be3c8862e912b 0xa8c15481e30f11 0x17c630685f08f23 0xdf22dcc88f0b71))) (q (q (w 0x17b2447c2e110ae 0x18342f345ed9116 0x183625684ca8bcf 0xa9a445c0970429) (w 0x96c2e08789035a 0xaa40f08788912f 0x1940e048998546 0x170444b878903b2)) (q (w 0x83a0e0c89904b6 0x214275825b8946 0x225e1bc837d0726 0x41c25188950799) (w 0xfba44ac215041e 0x91a44dc12f059e 0x11241f4489d8176 0x12cc405837a913f))))) (q (q (q (q (w 0x106c202872a9017 0x228e21c84e89143 0x1fd2452c4e90eb9 0x83c10a81f7035e) (w 0x129c10647f58552 0x22a625783ee914f 0x842455c8a707a1 0xa2400048ad894e)) (q (w 0x22be02082f28513 0x22c620b84110e7d 0xf7a459c06300f1 0x21b410848b58772) (w 0xb4c1dc83e090db 0x10c426784ec916f 0x22ee26f85029173 0x22f632881d10ec9))) (q (q (w 0x22fe131825302f9 0x227e27a82cf113d 0x1c0a3bbc77705e1 0x105c39848c183a2) (w 0xa1428248c38836 0x13a226fc4df02fa 0x83c3fa84a30852 0x14223fac25f0546)) (q (w 0x1d0a283c5070936 0x4aa284c735057a 0xf92462c0250332 0x3fc46243e58066) (w 0x138621784e0918b 0x11a216fc2b305bd 0xacc16e44698856 0xad615a837485bb)))) (q (q (q (w 0xb2a166c2b10599 0x4040a142cb8562 0xdd6215846a8287 0x111a222c4290889) (w 0x3fc09544478852 0x4a607f81288257 0x1fa096c0ff0259 0x10ac448407f8486)) (q (w 0x11ae04b87728487 0x10d221bc421086d 0x3e409b44358842 0xb1615582c4826f) (w 0x115a16bc2ad05ad 0x108c22a44578846 0xeee21283ba88ab 0x206208bc0f7022d))) (q (q (w 0x1344094773843e 0x205610e88149027 0x1e7a40cc3f9116d 0x10a4415479f84d2) (w 0x5ce0bc81729057 0x7020bcc0ed1131 0x3fc3f641c181da 0x45607b81148fdb)) (q (w 0x2298c5310001 0x15940b740018a56 0x5be2b3816e8a57 0xc3211dc5850475) (w 0x16bc18645658b56 0xc362d8830c8acf 0xe221a0c5b30681 0x17841dd43898b9a)))))) (q (q (q (q (q (w 0xeee2ef83ba8b0b 0x12622d5c6130931 0x18ac26b44998c2e 0x8ee318823a89af) (w 0xe221a0c6310681 0x18b42d543898c5a 0x15162ca85448b57 0x166a2c8c6270b21)) (q (w 0x189c29545958c4e 0x159631385648a57 0x22c4c6290b11 0x18a40b740018c52) (w 0x166e30c859c82df 0x14c22a9c5cf0aa5 0x173c2b345318b9e 0x163e2c9858e8acf))) (q (q (w 0x4a2aac5930aa9 0xc5c00945938e2e 0xac61588012862f 0x4a159c2b30025) (w 0xc4400942b7856e 0x167636480128623 0x4a2d7c70f0025 0x1c8c00945b18dee)) (q (w 0x173639380128b67 0x4a2e7c71b0025 0x192400945df8dc2 0x4e32f80128bc3) (w 0xc7a008c011063d 0x3418f4007800e 0xc7e3588592801b 0xada03fc10300fd)))) (q (q (q (w 0x3f42c242b7820a 0xeee07e83ba8b0b 0x16ba2c9c6930b39 0x1a6c2d8459d8d4a) (w 0x16c635e85b28b5f 0x173a2d9c6c10b99 0x1a5c2ef45cd8d6a 0x177e31f85e08b9f)) (q (w 0x1fb2009c6570025 0x143c3ca45e1843a 0x177608785dc8c27 0x80a30bc10f0799) (w 0x1ca230cc10f0fde 0x4aa313c41b0822 0x18a6108886d0042 0x18663fb85e50c31))) (q (q (w 0x1c00680110e3d 0x77c137462b8eb2 0x13bc273849109ba 0x644096426f8872) (w 0x18b609e881302c2 0x7c425a87e70409 0x1b8c16986e68c63 0x1bb422586e68c7f)) (q (w 0x1bb420486e48c93 0x1d1420487668cbf 0x1a04207867e8d63 0x102420a87288d93) (w 0x1d0c20487648dc3 0xfdc204874a8def 0x1c5e14082a68e1f 0x7dc38dc0290419))))) (q (q (q (q (w 0x6bc0be817382e6 0x1fd415482a30f3e 0x85446280d28e47 0x1e561b082f28e4f) (w 0x83419a819b0889 0x126c24f84e909d6 0x13ac0ca87f08fdb 0x4cc2bb47ef89de)) (q (w 0x1fc626c85048267 0x4aa391c25f0e45 0x83410780290336 0xa627784eb0946) (w 0x5ce0fb8173041d 0x7660f081d902f9 0xee4225813507bd 0xd6c1af830c90db))) (q (q (w 0x226609a88b49123 0xed61da87d108f5 0x1f4607c80f7029d 0x193a45bc3950619) (w 0x231635c875903b2 0x17f62b385fd086d 0xe5440787a10761 0x231e042837c8f43)) (q (w 0x232620b840d0e81 0xec2465c39506f1 0x1821cbc891072e 0x4d41f048cd8666) (w 0x234619a84ea919f 0x1c00680110b5d 0x22e645c84f491a7 0x1d84003800d0b65)))) (q (q (q (w 0x235e218847491ab 0xf7246cc2830549 0x23761dc88db8896 0xde246fc1f50b55) (w 0x69c27c48e18556 0x143c3d948e3834a 0x15942fc843491cb 0x145446c45658842)) (q (w 0xf3600e83cc91b3 0x10d2473c2750435 0x7d447348e9830a 0x23ae21283c891cf) (w 0x40421581b91059 0x23be24b83e091db 0x2362478c0ed11b1 0x68c45a40e781ce))) (q (q (w 0x179c31048f3834e 0x23d61dc84b90792 0x23de12f825d0cdd 0xf32191c32311d1) (w 0x15b42ff43cd8222 0x13d247cc42111d2 0x13da47dc4270846 0x143c38148fd89a6)) (q (w 0x146c3b348ff8a1a 0x1db247fc8ff0e12 0x23fc3b287070a2a 0x240619483c691ff) (w 0x23aa481c43109cd 0xb415848eb8842 0x4ae21f812a920b 0x1672483c01b02a1)))))))) (q (q (q (q (q (q (q (w 0x24260038011001a 0x242e12f86bd1109 0x234a482c0ff1209 0x10941e348d38e02) (w 0x10fc3d9490d8842 0x14343cd426984d2 0x243e2cd885e8f37 0xecc2d2c5a505e5)) (q (w 0x244e26e84ec9223 0x22ea2f6c5ed02a5 0x14540f181db04fa 0x226419e83e09177) (w 0x245609a83b907f6 0x13d248bc1850791 0x6e40be49198892 0x128426e83ef07d2))) (q (q (w 0x246e27784eb087e 0x24761b5836d0c55 0xfc248fc4dd09d1 0x34482492188ba) (w 0x248e2c185f4920b 0x2352297c52f0ab9 0x13e246ac7610022 0x17b41f049258892)) (q (w 0xf861fd83b9026a 0x17022f6c50b0f65 0x5e40e0861f037a 0x76c0be41c181da) (w 0x3fc10645c183c6 0x9a413e461f8206 0x249e2e983ae84d3 0x17322d2c5a50759)))) (q (q (q (w 0x24a63aa8011001a 0x1fce3f982cd0605 0xfbc1f481b910f1 0xc1401182fe9257) (w 0x24b616682fe860b 0x17b238dc71b041d 0xa1c28145ed91a2 0x144426248d188be)) (q (w 0x4ac106492f8956 0x126c24f84e90e36 0x24c61a383748257 0x17a62f485bd06f1) (w 0xab415582ed0e15 0x24d609781629267 0x24de3d5861d096d 0x24e61f4807707d5))) (q (q (w 0x1764311493b8956 0x24fe12f820e927b 0x2ca4a0c097041d 0x139a4a1c0510132) (w 0x25c32c49458872 0x12bc22c88ba928f 0x12cc49e83b29177 0x1b3420486d4927b)) (q (w 0xa8423f88e49293 0x11fe43b845f117e 0x24f24a5c50f10ed 0x132249ec41506c2) (w 0x1dd43b744c98a32 0xa8c13d84e8929b 0x164a13dc84f04ca 0x11c0b8494f83f2))))) (q (q (q (q (w 0x5c622584f8808f 0x254636584030d9d 0xb12095c12b0fd9 0x1f622cbc5270b2e) (w 0x13dc19e844f09a6 0x1dd43bf837f09f2 0x1f6625684c6889f 0xf423f6c2830545)) (q (w 0x14442634953877a 0x255e1de83ce92ab 0x11fa4acc517098d 0x764427447f84d2) (w 0xef449c41d984a2 0x62c2b24251895a 0xb443ee83408317 0xf721a0c775089a))) (q (q (w 0x1e144ac47a98f52 0x7640bc47858872 0x256e15e880283b3 0x86a4aec5a105e1) (w 0x1f224afc0f901f6 0x13c41147c9843a 0x258622482509047 0x8124b1c2ad06fd)) (q (w 0x259e42289658ff6 0x25a628381bf01b5 0xfa24b5c61b096d 0x25b6257846305b2) (w 0x12dc4b7c82f0c35 0x8524b9c2ad12e3 0x14024bac223023e 0x4a2280c4af08b2)))) (q (q (q (w 0x994275419b8336 0x258a4bbc50f09b2 0x79c40d49798eea 0xabc15688ce92f7) (w 0x47c10e8214919f 0xc16182892c92fb 0x1364496c26309d1 0x8bc265497f8886)) (q (w 0xab43c983789303 0x176c2f549838556 0xabc2678610930b 0x22062d58880930f) (w 0x20724c1c3931305 0x15bc102481d81d2 0x88410749898c22 0x3a402980a89317))) (q (q (w 0x233e20388ce931b 0x8b44c7c0f10159 0x264e21c83d09323 0x20de41b82cb07a5) (w 0x178a4cac5190e41 0xab44238997905e 0x1c82423c2af0556 0x8b437a49998a2e)) (q (w 0x7a4247499b899a 0xd8422486470e32 0xbb41ee835506c6 0x7a615782ab055a) (w 0x58a323c3811301 0x1c724c0c0490452 0xa6c057497392e6 0x1e2414f499d8156)))))) (q (q (q (q (q (w 0xef409e88a8933f 0x7c42d548a985b6 0x268e0f882049343 0x80a4d2c11f0421) (w 0x139c08389870ade 0x1f5421c824907a2 0x13644a2498783e2 0x26a620884b8934f)) (q (w 0xf4a48fc439123d 0x25941be49ab877a 0x1c441ff88da92cb 0xab425584ad0e4a) (w 0x8bc26348db855e 0x236e13f88db135b 0xffc38884ad1359 0xd8446d85a11266))) (q (q (w 0x266a46dc1410e16 0x169c49949af8702 0x26bc38583610832 0x265415688db0d8e) (w 0x15c31445a78dea 0x1c6428b899a8c53 0x130410748db8b4e 0xe0446d4933893e)) (q (w 0x266438c48db8e42 0x261a4cac99b0b4e 0x23841c984e70942 0x1c8421c89790b6e) (w 0x89c36f88470e1a 0x266446d870b098e 0x1b1a36fc5a70e32 0x1c644cc86df135a)))) (q (q (q (w 0x260c3c246df8b4e 0x1b1c0f483f90e1a 0x21bc2f888cf0e42 0x1304388837f0b8e) (w 0x26544cc86df095a 0x1c2c2d38719055a 0x88426341e991b6 0x136413588a28983)) (q (w 0x12441a3848a8b4f 0x1186230848a8d8f 0x25ca36fc13d02c1 0x66c1e741e983d2) (w 0xf4a0cdc4a507a6 0x139a385c3bd0242 0x1c3626c84390a1a 0x1c461e383931205))) (q (q (w 0xfbc1f5834b05b9 0x47c04882108697 0x211e02b80b08e33 0x4a2314c629015d) (w 0x6cc1ba48cf8332 0x47c0fb820c91b7 0x1efe0e987be91c3 0x20ec22e81d70915)) (q (w 0x75c0b1490389de 0x12b444449738276 0x260e01582cc92f3 0xfb24c3c4af07d1) (w 0x524177499585ba 0xfc2177c81905a6 0x4a24ccc459095e 0xf3c0cb899b805a))))) (q (q (q (q (w 0x1f5427384a107a2 0x19724d6c5170872 0x20ec48949af84d6 0x22c144491382fa) (w 0x100c20a874a9363 0x26d611e817c9367 0x24a63aa80071251 0x2a405680550705)) (q (w 0x128413284e8936f 0x6fc1a984689373 0x26ee19d82d688d3 0x1f424dec0e50ce5) (w 0x10e44a949bf83a2 0x4ec0ae49c1823e 0x47c470817d0f7e 0xff434886a7043a))) (q (q (w 0x10e422186b3082e 0x270e12f86ad01ea 0xa8a4e2c1251065 0x1e7c3c449c781d6) (w 0x3d407582a90546 0x21da4e4c25f0d5a 0x1a624e5c459095e 0x272433949cd843e)) (q (w 0x22aa4e4c9cd0d32 0x143c34c48ab823e 0x146434c49cf9392 0x16aa4e9c9c913a3) (w 0x3f407d895f09e6 0x12cc31285830c3a 0x273c35f89d30d6e 0x11e41b3863c89e7)))) (q (q (q (w 0x18f235fc1c303ca 0x18f606f80ed10a2 0x70c35f87d10d21 0x160c139895e8d7f) (w 0x274c35b84b30c4a 0x273c31e829e939f 0x1acc27986730d7e 0x182c34c825f0a36)) (q (w 0x188c31085630bb2 0x274c35b84b30c4a 0x22aa279c9c9139a 0x1a44351821d1386) (w 0x1acc35b84170812 0x272412f851b0a32 0x11e2279c4f30d32 0xcc4165460f8c1e))) (q (q (w 0x1afe09d89208c7b 0x2382455c0eb133d 0xeb2490c21d049e 0x13cc35d499f85c6) (w 0x1f460e187d089e7 0x21d24e1c4591275 0xef427383cf0726 0x1a8c35986a70872)) (q (w 0x1a8e2088417080a 0x1f9e25b87e7040d 0x272619b81a10889 0x2b405480570705) (w 0x70c14f8698939b 0x9cc054803b029a 0x92407b80f912be 0x18942b1853b0406))))))) (q (q (q (q (q (q (w 0x3ec4e68691096e 0x1adc279869501ee 0xb3421c84ec81f3 0xe4c06980270666) (w 0xa920a6c2b906f2 0xeca199c6a30fa2 0x22444df86a381c6 0xccc28d86b3082e)) (q (w 0x16442a9827909a2 0x92c2c3858d0b1e 0x1a44118895f04e6 0x1a740b6816b02ce) (w 0x184426786bb0d56 0x188c2ec856301fa 0x189429d82030492 0x211407c80f7096e))) (q (q (w 0x1de435b84f30d2a 0x8a434c40fd81f6 0x3e63bc80f901fa 0x1a5407b80fb0fcd) (w 0x26f407c808509e6 0x13cc34a88450caa 0x24dc35b896b0d6e 0x16f442240f78d6e)) (q (w 0x200442940f98aea 0x1954075827a81f7 0x1a7c169884d0ce6 0x126c25686a70702) (w 0x1ab407a84c7099a 0x1aec07b84f30d2a 0x274434c80f7045a 0x271a07ac6bb01ee)))) (q (q (q (w 0x75441040f78452 0x59e26885aa81fb 0xdea0b5c33b06fd 0xb4165416d8ff6) (w 0x9e623383e883ab 0x1fe213dc2651145 0x1384254433384ca 0x1fe122807f017a)) (q (w 0x1612122c2af0775 0xcbc4c142af855e 0xc8e23983228777 0x272a270c50f12fd) (w 0x146c19944f38a1a 0x154e0f588f08667 0x1e122c2c4ad1271 0x14342d3458d8a2e))) (q (q (w 0x164611187188a1b 0x23722d3c40110d9 0xfdc47a465587ea 0x17b626c85ec8ce7) (w 0x18b22f0c50f0bc1 0x10842fe462d8006 0x9a628a82688843 0xfc223fc51508fd)) (q (w 0x25521f6c3ed093a 0x7e42c843f18956 0x17f61fd88988b23 0x18b22f6c50b0bd9) (w 0xd641a0462d809a 0xc0c01587f28683 0x1014208873886b3 0x1a5608787ea8d23))))) (q (q (q (q (w 0xd5c4d888b706f1 0x1a6607a82ed06ba 0x1a761ca83990619 0x241234fc3b91079) (w 0x22844a846a78022 0x13bc4e480d28d57 0x69411985768d5b 0x14ec41c814f0406)) (q (w 0x4d40f885830ac6 0x60c10146b381ea 0x158c29d86b3029e 0x53a359c13503e2) (w 0xfec47981ab0a5e 0x14c2297c5fd026a 0x179410383cb003a 0x7a40f8855f0fee))) (q (q (w 0x3d41fd810f0772 0x1acc00a82068d6f 0x1ace0f481f10a76 0xf24193846f11d1) (w 0x53c35985eb0796 0x14ac2fc86b702a2 0xee409a83fb0ad6 0x108c08781f10a5e)) (q (w 0x1262297c0f50bfa 0xc9c2b2449989aa 0x11bc0c2852f0932 0x1acc2f583cb0792) (w 0x17f4211891503d2 0x4d41fd8151029e 0x44c10343278772 0x126615e85a48227)))) (q (q (q (w 0x161226ac0f50b2d 0x24ca2b2c8d308b6 0x145c26384cd012e 0x20622cbc22704d6) (w 0xbbc1e545b98b72 0x9fc43785e705df 0xee442985b70b76 0x1ade19884ee8d67)) (q (w 0xf3c1e8832f03a9 0x1bec35dc4390b1a 0xdfc2e187ab10a6 0x1bf437c82d30736) (w 0x133424e84ad0702 0x165c32e8227098e 0x26c434e45978a2e 0x1c6607a885306fa))) (q (q (w 0x8d611982350435 0x24221eec2d307b9 0x88c4a047858e7a 0x1f9e20886da8fa3) (w 0x36c06e80e50185 0x149c2a3808c81bb 0x88c4e6408d81ea 0x1fee168837e8a8f)) (q (w 0x1cc208bc181022d 0x1b86370873f081e 0x220a40cc46507d9 0x208625783f30856) (w 0x3400380110bbd 0x6a423c45df8c9a 0x61421041a98346 0x26d2210c47508f2)))))) (q (q (q (q (q (w 0x33406781bb033a 0x13e2066c0d90f96 0x134427a419d8fa6 0x19362cf82d68377) (w 0x149a099c0f50265 0x3d4000452781ea 0xa2607a82888003 0x14c2296c0f50a59)) (q (w 0x3d42b5453181ea 0x15b607a856c8ad7 0x14aa2b4c0f50ad1 0x3d40b7452b81ea) (w 0x1f2e07a88f882df 0x26c2227c0f5089d 0x3d42bb47d381ea 0x15de1c583aa81eb))) (q (q (w 0x59241ec08f0e3d 0xd8c328486d80ae 0x149c29f48838e6a 0x22861b084789133) (w 0x1d4245bc3b912b5 0x122246ec4ab095a 0xc3221ec43d06da 0xb4417648f18512)) (q (w 0xcbc35b48f586ae 0x23e608782068d6f 0x860b1802102b9 0x6860d0819f01a5) (w 0xfb442dc10110b5 0x67c0ca82a4920b 0xb4c3e982ae9213 0x69e0d38454922b)))) (q (q (q (w 0x2ca499c2bb11e1 0x24e616580230056 0x22924a0c4a7048d 0xa341488429085e) (w 0x1d540f386d2851b 0x256e204841112a3 0x257e1c984ef0eb9 0x25ae214842f09d1)) (q (w 0x7561e781d507a1 0x25fe2168429062a 0x260e20d841512a1 0xb724afc42912bd) (w 0xbdc1f649b18062 0x10ac1e883cf02ae 0x1cf217bc42d0852 0x2143e749b587ae))) (q (q (w 0xec41c81490152 0x217c2cd82d6937b 0x26a42ed86248b37 0x26fe09a88388bb7) (w 0x25461fe840512a1 0x10bc1d184e70eb9 0x1dcc18e83150852 0x266c4bf82f905f6)) (q (w 0x5d41e783d10912 0xbe621684290856 0xbe43b9c51b0eb9 0x53c08383d085f3) (w 0x1d54200842d0852 0x4d4369497f8da6 0x2726287875c938f 0x25fa4e5c5190eb9))))) (q (q (q (q (w 0x1cf417c81c3138e 0x12ec4e5875892ff 0x10044bf85610c42 0x1b4c39e82f90eaa) (w 0x9941d184e685f3 0xc54217875d12d6 0xbe617c8429063a 0x139c18e83150745)) (q (w 0x25fe132842f0852 0x271e28984ab0a05 0x1bac10f890b0419 0x70c2ed8107021e) (w 0x127c09a89cf82ee 0x1d6436983fb0a06 0x10bc215828d138e 0x54a4e4c9c905f2))) (q (q (w 0x63c29749d1826a 0x7c44df820304ea 0x157413f87790fee 0x43c2af85e50792) (w 0x25aa4e9c3fb0772 0x26141e449d58a32 0x1d74485896a930b 0x27664e589d782ee)) (q (w 0x14b42b484d311bd 0x42c13f88b508a6 0x176c30e861b0222 0x1c5420f81351352) (w 0xbe40e183fb0772 0x1d644e487610da6 0x9941d1445393b2 0x4d44e9814e8747)))) (q (q (q (w 0x114c37588df821e 0x1b4c17c83fb0386 0x18c217cc9c90ec2 0x114e13286690112) (w 0x10a428784e90492 0xa344e3875912a2 0x26a63ae842f0856 0x1d74485850f12d5)) (q (w 0x25ae4d486eb02ee 0x188430583670f49 0x7942ef81c3096a 0x112c18a831d0636) (w 0xbe40f3875512a2 0x275217cc96b0ec2 0xbe43ac851912fe 0x15c410142f98eba))) (q (q (w 0x12d608781f102aa 0xfb22b8c2cf12e1 0xa2432647a5859e 0x10b421483ce8c9b) (w 0xa7414a895e92a3 0xdf41bc80850166 0x15c17b89510572 0x2ce17c87490452)) (q (w 0xa56214842f09cd 0xa5217bc3930eba 0x1d7428c89d50746 0xc7418a84b70eb2) (w 0x257e1e8873c852b 0x5544b5c107021e 0xf3a4b8c42d0852 0x5d44bfc3d11336))))))))) (q (q (q (q (q (q (q (q (w 0x26f24d4c42d0852 0x160c14c89bd8432 0x79c36986250a76 0x5241018249114a) (w 0x1b4c29d8429085e 0x273c0f8862503ce 0x1a1c07589a90f0a 0x1d644b881ff0aae)) (q (w 0xc6c18e842d0b0a 0x79c369842b062a 0x1d2414a86250ac6 0x53a4e3c1c305f2) (w 0x70c4e3812f12d6 0x10b40f386d30852 0x25ae14a86250ac6 0x25ac4ad89a90e79))) (q (q (w 0x16143ac81ff03ce 0x10ac21682f90e92 0x1cf405986d292d7 0x260c4ad84170e5e) (w 0x1d6414a861d0f56 0x10b417c87490b0a 0x1eac059495b8856 0xf42059c2950c3a)) (q (w 0xbb416783ed02ae 0xae4059872f06ca 0x10b4214842b12a2 0x188c2d482f90e92) (w 0xc6c0f285df052a 0x44a059c315063a 0x3ac29880a9010a 0x1d8413a86870ad6)))) (q (q (q (w 0x14ec38a841f095e 0x55e0f885830436 0x6ac0ab82dd07d1 0x56409e81f10436) (w 0x1d243128583025e 0x8a4215842d05f2 0xd9423d843308f2 0x70c0f285df0e5e)) (q (w 0x1e1414a86210c16 0x25ac3aa895b0166 0x55e18d8315063a 0xc4001812d02c1) (w 0x5d40ab83ed132a 0x1d24216831b0856 0x256c059822905f2 0xc64b5875503fe))) (q (q (w 0x1f40618095063d 0x1a1c07580d50152 0xc402b862d00da 0x5dc0f282290166) (w 0xbe43a4828d02f6 0x1d544ad831b063a 0x257a018c1ff12d6 0x4bc0a78843020e)) (q (w 0x2ce21686d30852 0x9244de82991149 0x7c44e7810f0406 0x2cc2ab89a90f0a) (w 0x1b4c0f680f312e2 0x25ac3aa895b0062 0x5d40e185850eb2 0xc540bb842b085e))))) (q (q (q (q (w 0x10b4214831d0636 0x158c2c182f90e92 0x7fc14a86250a76 0x2ce04a80a88063) (w 0x372061c4af1295 0xa52004c009006a 0x1d7201ac2cf12de 0x2141bd839309da)) (q (w 0x10bc24f890b041e 0xfa410f842902ee 0xa54375861d0f56 0x1d24216842b0062) (w 0xf42018c03505f2 0x5ec0bb873d0f6a 0x86a01ac42d0852 0x186c2c1877f092a))) (q (q (w 0x18403a40d58c4a 0xc6018870080c3 0x167a03ac3fb11bd 0xaf434f41578512) (w 0x10e44c804282b3 0x86a0bac08f063d 0x127c106417791de 0x6ae04b854682f7)) (q (w 0x1c02146c4070d65 0xe841bf4295845a 0xbdc1b0874905a6 0x10b41c0872f0b0a) (w 0x10ac018848b0eaa 0x272c14a84cd0852 0x41c10442958e02 0xbde1b083ac8533)))) (q (q (q (w 0x218217cc86b05d9 0x17e218fc2d3104e 0xb0c1e543658a56 0xf9406d43a18222) (w 0x10b6141868687cb 0xd6c1bf890f1375 0xeb40b8880f06be 0x13b414f839304e6)) (q (w 0x10a420f842f04be 0x188c2ec80310e2a 0x1dd434380eb043e 0xbda24ac61b0efe) (w 0x97c27684950726 0x10a421787010eba 0x1d8425d86230bb2 0x275a24ac2950eb2))) (q (q (w 0x1d54380875d0a36 0x124c1ef4495892a 0x3d22abc44b10c2 0x18c4101801b0212) (w 0x189429d8715083e 0x7c414a87590976 0x1fac08680f48bbf 0x14ac2c3824b018e)) (q (w 0xa543ac8715083e 0x53a063c27704ea 0x1a7e08481cd0432 0x161c1d983970495) (w 0x1a7c2b6852b018e 0x18942b18715083e 0x1d6425d86230bb2 0x9d424a86eb052a)))))) (q (q (q (q (q (w 0x177a063c76104ee 0x1d521cbc27704ea 0x92406382a50ee6 0x1d840188273072e) (w 0x1c0407584950dd6 0x18c40648668818f 0xe4c276824904ca 0x10a421782f7127a)) (q (w 0x1d22064c2950eb2 0x26fc097837f0f4a 0x160c21580c71072 0x12ec30d87750c4a) (w 0xa543ac84950dd6 0x147a063c6870da6 0xa7c153824908a6 0x8a414a87590062))) (q (q (w 0x9cc49a8838872f 0x8a4018846d072e 0x9cc1f2439780ae 0x4bc246883906de) (w 0x15c1cb87550cfa 0xc4214831b0856 0x1d721b7c0eb0452 0x1cbc31185d90192)) (q (w 0x1bac38080c706de 0x12ec3128583092a 0x1d6418e831b0752 0x146c24540c7852a) (w 0x31c064c7550eba 0x1c0401884290856 0x13c05940c78d0e 0xdbe1c980ce8167)))) (q (q (q (w 0x143c15283a30ef5 0xc4214831d062a 0x1c0421680eb0eba 0x80a063c0c70d0e) (w 0xeb218ec839028e 0xbae34c837705d6 0x3220bac09502e9 0xc4214842b082e)) (q (w 0xe5e14a8759018e 0x1faa1d1c2950355 0x107e0b283e5820e 0xc404281750092) (w 0x273411482950eb2 0xa5407883a30dd6 0x1c041cb86d30452 0xd420480c882eb))) (q (q (w 0x1d6401884290856 0xe5c36980c7052a 0x41c3e740358e02 0x21142df853b0112) (w 0xe8e33486eb0193 0x1cbc49c840f1369 0x59404e80a300ae 0xc421483150746)) (q (w 0x8a406382950eb2 0x21ca1d1c3970da6 0x1b4c11480a901be 0x21143d585d3072e) (w 0xd41d186690dd6 0x1d5201ac70102ea 0x1cbc1b88415091a 0x1b4c01a805300ae))))) (q (q (q (q (w 0xc6c18a842b072e 0xa543ac80310852 0x232018c701018e 0x4440aa403583d2) (w 0x55c4dd40c7802a 0xb0448083788223 0x5d61c3861082af 0x26ba14ac9bb06fd)) (q (w 0x235c381431584be 0x1c2426c879b09da 0x54409783ee8637 0xe8e26784f4872f) (w 0x45c0a8442989da 0x19342ac813513a2 0x45c0a9442b8a62 0xb9c26a411782a2))) (q (q (w 0x12c2d8442d8032 0x1c9a229c091085f 0x125610f809704ba 0xe1c3088217022d) (w 0x54225dc2af0ab2 0xb4c09a84d5003e 0xb44478452b885a 0x14c425d45df857e)) (q (w 0x10b415f85df0512 0x54225dc3250a56 0x9d410c856b0216 0x1a7419e84f904ee) (w 0x18942b182890a62 0x186c3ba837f0efe 0x42c2ed46698972 0x9dc13a82190ad2)))) (q (q (q (w 0xcf41d984f900e2 0xa24296869d0676 0x1dfc0f486690086 0x1dd41bf86230bb2) (w 0xaf416184b90c36 0x1c1c18a831a80e3 0x19a611b86108637 0x1a7419d833d0635)) (q (w 0x188430581e90512 0x186c3ba837f0726 0x1c4161839b0972 0x86427c40718dba) (w 0x166c00f833d02a2 0xc6e295842d09aa 0x12ec1ca83250efe 0x18942b1877506fe))) (q (q (w 0x19f60f484b90c36 0x1c0c19d833d11ad 0x1364286859b09da 0xc5432e87090a56) (w 0x143636e86fb0e0e 0x1432343c9990e9d 0x7a403884bb0cfa 0x188430586250ac6)) (q (w 0x1dd41bf83250726 0xe6c1ca84b90c36 0x143619e859a80e3 0x15a408581cb0bb5) (w 0x38c13a82770432 0xcec19e83b309f2 0xa24296869d0a9e 0x188c2ec877f03d2))))))) (q (q (q (q (q (q (w 0x12e430d877506fe 0x3c424a467d8736 0x19c234cc66f092b 0x1a7e24a866f0f3a) (w 0x1bc437989770cb5 0xb0c33e869f0da7 0x1c41cd8393077e 0x1dfc0f4831a8cfb)) (q (w 0x154218dc77506fe 0x11d407184370bf6 0x23fc0e881cd0aa3 0x70c1d980df0552) (w 0x7c19d833d02aa 0x14ac21684d50b36 0x158c0f488f7043e 0x182c31185d90c4a))) (q (q (w 0x1dd41bf83250c42 0xe6c1ca84b90c36 0x19f425d831b0da6 0x18942b181e900e2) (w 0x12e430d877506fe 0xe6c1ca83250726 0x23ac216815080e3 0x7bc1098217020e)) (q (w 0x199c308809704d6 0x109c21286e90eb6 0xdfc192839b00e2 0x17943ba837b06fa) (w 0x187430d85630f56 0x1c60f484b90c4a 0xa8a109c2890d39 0x241a18dc4eb0fb6)))) (q (q (q (w 0x6c0aa442d802a 0x109430844bb802a 0xef441045fb884e 0x33c0d086fb0176) (w 0x1bf421880e5079a 0xc5409a84ed0cf6 0x1c24383865d09b2 0xdfc16780850d36)) (q (w 0xcf423a467d825e 0x7142b4469f8676 0x177c10c880e838b 0x158c15e82bb022e) (w 0x14c42ac877f0c4a 0x12e430d877506fe 0xcf4268830c822f 0x203a2acc4f909ee))) (q (q (w 0x135408a85df04ea 0x7c43e7810f0212 0x1dfc312853b0b06 0xc9430d877506fe) (w 0x18743d5837b06fa 0x134430846d38972 0xaf415d85df122a 0xc8e19181548dd7)) (q (w 0x1dd41bf82e7022d 0x10d208bc4b90c36 0x43c2ee8209031e 0x1f3c08686d28e03) (w 0x1c5613a88fc8da7 0x43c0f881090229 0x189429d86d28e5f 0x169c1b446d38972))))) (q (q (q (q (w 0xcec19084d51376 0xde41d680e1022e 0xe6c439859f0b6a 0x1eac0f4808d0512) (w 0x188c2ec827f0c3a 0x1dd41bf877f11f6 0x69a08bc4b30c36 0x15b42b381cd0c06)) (q (w 0x13dc2ac833d09a6 0x86409a839909f2 0x5441bc88cb11c6 0x5400e801b0976) (w 0x158c0f48071022e 0xdfc30e87ab0c4a 0x186c3bf88fb0eea 0x8cc27b41178966))) (q (q (w 0x60c0a741a789a6 0x1932119c2190496 0xcf422a839905ee 0x20e427c85590262) (w 0x1cbc1018233137e 0x14b4302858b0e2a 0x7c4369808b0fa6 0x160c0f48117108a)) (q (w 0x1eac312853b0ac6 0x23ec31185d90c3a 0x186c3ba837f0efe 0xef44c341178966) (w 0x71c2b4436988b2 0xca421b41c7839a 0x7160e581c48653 0x5420e5c43907ad)))) (q (q (q (w 0x15a40e281a30086 0x53c22ac1e90a5a 0x5d2099c1e90266 0x43c19285df048a) (w 0x17ec3e7837b06fa 0x13520bac2d303e2 0x12ee1bd837d064a 0xe1e1c3823709ad)) (q (w 0x1f3a2b3c1c7029d 0x12ea2b6c08b021a 0x15b4298869502ea 0x60c11a845482eb) (w 0x193422b85fc8adb 0x184222bc2890c0a 0xf0c10dc21b0472 0x115a0a3c1f5028e))) (q (q (w 0x135222bc64d11e6 0x51c339458b8612 0x734211846f0ad2 0x193422b85fd11e6) (w 0x1c0a0a3c52d04fe 0x115e38386fb134e 0x199c37f89770eb5 0x267c1bc446f8ebe)) (q (w 0x17ee0f885fa8b6b 0x1a743e985df06f9 0x17f616883950732 0x17640f485fb0b6a) (w 0xdfc30e87ab0c46 0x16d625c861b0eea 0x189429d81e902e9 0x1dd41bf861d0f56)))))) (q (q (q (q (q (w 0x5d61bb84b90c36 0x1640a480730d45 0x8e40b482031072 0x7c430884d7070e) (w 0x1dc419d833f048a 0x14c42a2853b0b06 0xdfc296854f0a86 0xc7202cc1e90eea)) (q (w 0x184426b83870472 0x1dc402c824503e2 0x1f4c298846f0d3a 0xe640ba837d0116) (w 0x160c0f48393072a 0x188c2ec86250a76 0x1dd430e87ab108a 0xeb202cc4b90c36))) (q (q (w 0xde404584d50642 0x17640f4805906f6 0x12e430e87ab0c46 0x1bb202cc1170b6a) (w 0x1bcc37286f10e1a 0x1db434387648293 0x225c078866e82d3 0x19f447b821f0552)) (q (w 0x17943d588ff0292 0x54430d87750c3a 0x158c00d81550386 0xd400a84b90c4a) (w 0xcf42a883b28293 0x7443ca859b0676 0xdfc09a8149039a 0x1764305815502a2)))) (q (q (q (w 0x6c2b187750b52 0x186c3118621002a 0x7a425c80350c4a 0x1c41bb8399072a) (w 0xe6c1c9846f00b2 0x3840214149822e 0xc24190842b075e 0xd44cf81e909aa)) (q (w 0x17641bc837f003a 0x188c2b187ab0eea 0x12e4312861d0c36 0x1660a4805900e2) (w 0x21044dd81a90e01 0x15ac22a859f0bfe 0x7cc14485310266 0xe6416182bd031e))) (q (q (w 0xdf42ee82070412 0x43c47581e906f6 0x11e40e880e28267 0x63c21a81498766) (w 0x185c30c833b067a 0x17641cc83770d3a 0x1f4c2ff88450c46 0x22c0f4852d0a9e)) (q (w 0x186c3ba837f0266 0x14ec3d586210c16 0x179447586250ac6 0x5d608784b90c3a) (w 0x266402588d110f1 0x1bf426c80a9095e 0x1c0c42482310cf6 0x6a647f87090e0e))))) (q (q (q (q (w 0x32c036800300bd 0x1aa40be80bb0f76 0x39c19981e303b6 0x266434186650506) (w 0xe7c49440cb8062 0x39e33586ad073a 0x78e2ed82350389 0xccc46a839d017d)) (q (w 0x39c06586710d1e 0x6a40f1812f02d2 0xebc06f80e300de 0x19344dd82490672) (w 0x23fc0f883270406 0x7fc1df81170962 0x188c2ec827f0b06 0x167c04282cf108a))) (q (q (w 0x7a4296854f0fa6 0x1dd41bf81330116 0x14ec310860b0c36 0x179447586250ac6) (w 0x5d41bc8853021e 0x16425c861d0f56 0x10c19186728197 0x32c1d683671376)) (q (w 0x1764087817510a6 0x17fc2cf808b0c46 0x188430581330fa6 0x14ec30e87ab0bca) (w 0x7a402c86250ac6 0x12e430d877506fe 0x2dc126823a8197 0x15242c78219016f)))) (q (q (q (w 0x23a43e585f90bfe 0x5ba073c1850346 0x15342a58589016e 0x11cc1d9821901c6) (w 0x125c24980e703a2 0xf340a881a3030a 0x5400d80c70742 0xe6c1bb8035121a)) (q (w 0x1c402c83950732 0x179431285630196 0x186c31185d90c3a 0x51c4e840b78972) (w 0x38419d89bb0086 0xa242cf83b1075a 0x214c1bc82c3006a 0x16408b81e9016e))) (q (q (w 0x158c2c180cb00e2 0x176430e87ab0c4a 0x186c3ba837f0c46 0xaec2ef40358972) (w 0x1c601288ce80b3 0x2de087856d1081 0x12bc1de845907d5 0x32e25083ce818f)) (q (w 0x39e00e80590c99 0x9f208bc4430251 0xc40be41338062 0x5a60188788828f) (w 0x213a0b7c0310bc1 0xc424341758062 0x68e018883a82fb 0x20a20d4c03104a9)))))))) (q (q (q (q (q (q (q (w 0xc413041e38062 0x826018861283e7 0x5e2118c0310f21 0xc445f41798062) (w 0x8ee018882c8473 0x1a122c03109bd 0xc439140078062 0x95601887ee849b)) (q (w 0x42006c0310019 0xc448d40118062 0x9f6018847e84c3 0x17020e0c0310381) (w 0xc413443098062 0xc7601888ba84d3 0x1efa0ecc03103b1 0xc448143238062))) (q (q (w 0xdde0188912867f 0x22aa066c0310199 0xc435343cd8062 0x10d601889048857) (w 0x712018c03110b5 0x14b4021814b11ce 0x7d410d404383d2 0x7d60fa8668838b)) (q (w 0x1b0435a80c70d51 0x932063c1010d4a 0x2442d7421b8c3e 0xcdc0d0844488ab) (w 0x34c3cd81a189da 0x16c219bc4d904d6 0x684069446f8022 0x25c07283368343)))) (q (q (q (w 0xd60a28034866f 0xa8c15481dd0265 0x40c07f821088e7 0x15a40e480e28207) (w 0xc8c14f447f8a9e 0x7dc191448782d2 0x187c10a820f02de 0x9a43ef416f84be)) (q (w 0x1c008859284d3 0x137e19182a689af 0x11cc13182530266 0x143c13445438a1e) (w 0x1112134c25f0c3e 0xcd404e8269102a 0x5bc30f88e508e6 0x8a4287825f0f3a))) (q (q (w 0x15263c387f482df 0x1ee22a5c0851015 0xa0c07b455181d6 0x2c009867504ca) (w 0x15442a1800f000a 0xa82002c2290a1e 0x187c27083230266 0x143c12f816f1242)) (q (w 0x152c2a3400b8452 0x3ac01a86db0962 0xf3408d8164801f 0x34237416f8452) (w 0x11a406d446f800e 0x51c25782850a0e 0xa1c4b44245848a 0x99e1aa826688d3))))) (q (q (q (q (w 0xcda122c4690489 0x1b1433d865d12ea 0x197404b879d062a 0x47c4d543378f3a) (w 0x75c0ef814688d3 0x14b2283c15f03bf 0x1f4c103837d003e 0x1eac312853b03e2)) (q (w 0x39433d454b8c3a 0x604039456d8aa2 0xd9c1d641818312 0x1be402b83008313) (w 0xd5415c82cf05c6 0x163e06f89cc8b13 0x188c04285d90762 0x16a625884b31016))) (q (q (w 0x1fc443b834f0755 0x16d61ce88d28757 0x1b22e0c3670c89 0x3643f283510362) (w 0x1b5405c85150c02 0x164c07083670cb2 0x26dc02580510c82 0x6c607582830152)) (q (w 0x3641a8800d00d9 0x76c18480bb0c02 0x1b541328333054a 0x1bc1b386d911fe) (w 0x1f5c42287c501c6 0x217c36583850362 0xeb419d832105c6 0x1dd41bf86930762)))) (q (q (q (w 0x1b1433b80eb0506 0x74296854f010a 0x12c40f4837b06f2 0x1b644bb865880db) (w 0x176403683930736 0x187430d86230f56 0x1b601a86c50972 0x18420d8c2290b51)) (q (w 0x76e14483c3070e 0xdf4171c01f0976 0x2a404287cf0c62 0x186c0f482e100ae) (w 0x18743d586250a76 0x1cd21c3c1f10966 0x6ac37883870bfa 0x142a8837f0cde))) (q (q (w 0x187430d87ab0eea 0x8a40f484b10966 0x1603681b10736 0xdfc0d8c5890759) (w 0x1eac3ba85d906f2 0x12cc30e861b0c46 0x19742b681aa870f 0xe941d388d28787)) (q (w 0xe7405e80cc8a2b 0xdac1b688d30a2a 0x33634d80570602 0xdb6002838700d9) (w 0x80a19bc035066d 0x4dc11a81c50782 0x73c0e4847f0652 0x156c23c847501c6)))))) (q (q (q (q (q (w 0x1dc419e83b30a9e 0x1a74448852d0002 0xd43e9808b0bfe 0x7c41cd839503d2) (w 0x1764312853b0b06 0xdfc310860b0c46 0x4de25c861b0eea 0x18c41be82e30fd5)) (q (w 0x18743d5861b03e2 0x1afc0d141c98972 0x33437e814d095e 0x4dc34e87030ee2) (w 0x1b40e480850fa6 0x15b433d84d90d36 0xdfc2fe86f9059e 0x186c30e87ab0eea))) (q (q (w 0x197419b86dd0972 0xdb41c9839b0e0e 0x76a002c00503d2 0xdf410382050226) (w 0x33607281aa80db 0x14b4373877110bd 0x4de1df82c30c5a 0x4e401cc0670071)) (q (w 0x73e04289cc8393 0x81c036801f0975 0x135a036c37d06f6 0xe6c33841db801a) (w 0x1a3c075800f0356 0x1c2401a86db0962 0x1a3a007c0050de6 0xdfa11ac70901d6)))) (q (q (q (w 0x1dd41bd806d0bfa 0x187430d853b0f56 0x2140f884b90c4a 0x1c942588235139a) (w 0x1c2401a86db0452 0x1b62002c00f000a 0x12c2c981f9127e 0x19dc07580a900a2)) (q (w 0x3e04280350d86 0x11ac028804b129d 0x196404b80f10152 0x18743d5837b0736) (w 0x1b0c00780350972 0x21cc32c400f806a 0xe0c05680df01e2 0x12e431185d90962))) (q (q (w 0x8d6042806d806a 0xd4036839b128d 0x1eac007823506f6 0x1b0c25c87d70c3a) (w 0x121a007c0350d8a 0x5a406c406d8176 0x96c3f1423580da 0xc8c0b2425b84be)) (q (w 0x5a2171c11f1242 0xca607b82a903ba 0x3c2d4839b0aa1 0x1a7a19bc0350fae) (w 0x14b442f833d1172 0x19ac17186630586 0xdf4009851b0092 0x21404880990636))))) (q (q (q (q (w 0x27341bf866f0cae 0x1dd43bf860b0356 0x186c31088f70f56 0xe641ca839b0c3a) (w 0x12c42d484b30726 0x1f5c19b81e9000a 0xf0a0d5c00f006a 0xc6e25885a90736)) (q (w 0x3a19bc39b0b51 0x6ac01a87d70636 0x3c419b865a8357 0xc6e36e80350fae) (w 0xd43eb84b11399 0xdb600781ab0636 0x77423d843106ed 0xc040b783550386))) (q (q (w 0x724372851b0dda 0xe0c33c81370652 0x12415c82cf0162 0x182c2e7837d06fe) (w 0x99404787ab0eea 0x187430d8621012a 0xe4c1cc83950cb6 0x12c42d483370966)) (q (w 0x1a5c0f480350fae 0x1bc4007831b0dba 0x3e0d5836d010a 0x59a09bc2bf1265) (w 0xee40ab41ab855e 0xdfa0abc5e50f56 0xc6e16981c99126 0xcde4a284390195)))) (q (q (q (w 0x1cc4330851b12f5 0x6aa1b6c6f90e6a 0xafc15e81370512 0x15a413b85588357) (w 0x7c0c382890a5a 0x152c42f4387834e 0x1fec34e8399072a 0x12e430d877503d2)) (q (w 0xc941c343c1801e 0x7c41be8207040a 0x60c039438783d2 0x6041014073831a) (w 0xecc2b480e300e6 0xcec3ee827704ea 0x7c41cc869d0ab2 0x1142a7837f03d2))) (q (q (w 0x14b4293853f008b 0xe1c044808b0fa6 0x7a401a837f0782 0x18743d585450a76) (w 0x176430d877f0eea 0x1425c86250c46 0xee40b34073801e 0xc844dd82c5061a)) (q (w 0xdfc37583ad0676 0x22c3e985990b3e 0x7c4039837906f6 0x1dd430e87ab03d2) (w 0x12e431185d90c36 0x1cea002c00f000a 0x1d1c15e800f88d2 0x1b44212842307ba))))))) (q (q (q (q (q (q (w 0x1ce15c8035000a 0xdf439d80851349 0xb0c0074167921a 0xae403987470c9a) (w 0x85c1bf816707be 0x16ac3ba827f03de 0x187430d87ab0bca 0x108c18584270966)) (q (w 0x1ba41118713084a 0x3e01a80050da2 0x109c25989a10c39 0x160078005084a) (w 0x11e2007c1d303e5 0x14241e5403590b2 0x16e444740738e86 0xe0442341678dca))) (q (q (w 0x13d44b086e68303 0x46c419418390c2 0x7be0eb8164831b 0x221209cc13902c5) (w 0x79414f807900ca 0x1ae41aa83670c9e 0x1e61b187b080cb 0x22ca10bc3a50c55)) (q (w 0xd54032864f0522 0x174c1d883ad01c2 0x1c7c3b187ab0092 0x26428d839b06f6) (w 0xca433680850122 0x1a2c07580cd0a8e 0x1ae43b4870504be 0xb444ae4065800a)))) (q (q (q (w 0x9ac44540cd8682 0x9ae41981468447 0xd62162c32f0595 0x229c135430b85b6) (w 0x5940d6823b11c2 0x47c02b826b82c2 0xe960b480f68677 0x23c21e0c4651275)) (q (w 0x1242d843c38ee2 0x148c403447b809e 0x127c0fc847b03de 0x854108825d0352) (w 0x7be27880970d7a 0x23223fc77d0fb1 0x5645b831b002a 0xc4191847b02c5))) (q (q (w 0x148c23581f703f2 0x543a7847f0fb2 0x13c40f781070232 0x142439a86bd03d2) (w 0x23200ac0c5077e 0x17941be83cb0036 0xb4c17685a30f56 0xf040d4401b8772)) (q (w 0x1f42046c215115a 0x7be0d4814703ee 0x206403982cf05f1 0x7bc1e0813b076e) (w 0x1d3c04681070232 0x25543b283610036 0x25c00a876d0956 0x1cd435e81e9018a))))) (q (q (q (q (w 0x1f6200ac3bf0a12 0x1d94383874f0a3a 0x174c1cd82f70ede 0x214c2db87ab0eea) (w 0x1cd400a866f0736 0x1474223401580ca 0x67c19884c704e2 0xf4c1e8849f03ee)) (q (w 0x47c4ba88ad0422 0x1ce31e83d08037 0x23604b81a90429 0x1b7c3a782d30a6d) (w 0x6c04280990b62 0x5840d6808d0cde 0x47c2c8847b02ca 0x5435e87350e86))) (q (q (w 0xb34183401580ca 0xd6401b81428037 0x21b40b08211035a 0x12b424f838100ae) (w 0xd0c00d408d8c8e 0x1c1a00dc7f3061e 0xdc0b180b1053a 0x4743f9801b05be)) (q (w 0x12b4266817d011a 0x191c02b8381093a 0x62a00ac065002a 0xf2c1e388f50caa) (w 0x55c43785f11196 0x170c2e387ab0bca 0x1bf41dc82d30ede 0x3160f486f9057a)))) (q (q (q (w 0x139c2188997078d 0xe4c1cd86710a16 0x50c3c988528287 0xaf437e83b905a6) (w 0x584024834a8287 0x50c39b413b8276 0x131c285813b018a 0x8ec12f849f0946)) (q (w 0x40c10a88ad0422 0xc8c15441038446 0x187c106809f03ee 0x4ee12f84c90a32) (w 0xc5c15b88db07d1 0x5940b0813d0566 0x3142d680a31012 0x26404889590276))) (q (q (w 0x97c062417d89e2 0x3160be84ad02f6 0x16dc3ba876f0df9 0x21437c82bd06fa) (w 0x58409e85b282fb 0x16b426380a30a16 0x264048813b02fa 0x1cdc12f81428147)) (q (w 0x126c25584ad02f6 0x88c08180c50146 0x31612f86fa8147 0x4ec37d4103842a) (w 0x4ec062817a8277 0x58a051c0a30206 0x40e1a581b30092 0x4ee44a8801112d)))))) (q (q (q (w 0xee416989970795 0x146409d4143857a 0xaf40a186fd04be 0x4ee083801500ca) (w 0x19fa0bdc5e90795 0x1be428c854901d6 0x28c07f81450276 0x214a09dc065002a)) (q (w 0xe6c18a417d8f5a 0x6a63d682f68317 0x1c0c0c581ef90a6 0x51c01881028317) (w 0x83c25381f70b0a 0x256408c80ff0316 0x146437c84c70a32 0x54051813b098e))) (w 0x10380ca 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,26374324228),(2,991336),(3,119860593524869),(4,67103426665348848495616135),(5,1148557006153883817),(6,119860593524871),(7,7121294490099581730973),(8,119860593524883),(9,702641815212294172),(10,9297987774998194749492),(13,8412688188944011034756),(16,828759099802173573),(20,633901773084911518939671339176),(24,1040433780048076967),(26,13023910283276955811888),(28,7305698874393908805767),(33,767561211662742564654135975940),(34,20490887823117350666706954541080685341114562581969888704954372),(35,972878685253279879),(44,3911115107729827995714),(48,4219246329085289787507094672441476),(50,1116993874805727336),(54,32071438946930506450836585654959448219),(56,98967322140813),(57,8449626709239144939652),(58,4685936921012739637289),(59,136904701436071),(60,1535778055367426065),(63,5152356035464600899817050412916891),(65,7748434239113395339411),(70,75264044891632970000310436),(73,846777897163399315),(77,828761848849604741),(81,5132066192779587981060749699350632),(89,828755250907422853),(91,421999318568000676625163929276928525385732),(95,66499000599473590939918484),(97,9408979019154983493822),(98,1139536062735360100),(99,734156016010969188),(100,11073396765),(101,138004548853956),(102,38387564205343481669427208),(106,207266465169446),(110,67103426624814251013980302),(115,262474119257666044398517370901),(122,3911007013090755969028),(123,9445602264933595422879),(124,20737073181),(125,196269604307017),(126,62870599741582824055120008),(129,40878385755007428652985654369323884596),(136,3763500622193749409796),(137,11363649242107861958661),(138,51510160965158667746388802893550755844),(139,76473302878739515617616004),(145,6383316631413488566420),(148,810742502202318980),(149,633901773785923822537653264552),(150,1026919682631049348),(153,1148524020670759074),(155,3911115110478741282882),(156,6789194548878142144647),(160,140754200109225),(161,468430992873955364),(163,102266259734690),(164,7464798330978300095593215378661404),(166,6896645738468202290431507240820884),(171,1878058226131181645),(172,107598235332395619991330857),(179,68915413009811295680380948),(180,869299742987010207),(181,22951895119),(182,20737392660),(183,567034875600269069930292568200),(184,1720444884228038718),(185,8412562077158187901096),(186,77378373727307818400473245),(187,108210298305266001851695142),(188,77378373745326614956466321),(189,3837377684776195489828),(190,194070581051465),(192,1121506820483260576),(193,945861454095721044208134266932),(196,193521630543889),(198,1139536614974136489),(205,8449559153044570308740),(206,38387564232378273640202288),(208,5132068672287477190466749028606100),(209,1139514621251829917),(211,210015244230715),(212,187474316591177),(213,8458079273533022760275445782429746),(216,12987372611934886617157),(221,210015244632155),(224,77378373727310567179542673),(226,1860157076983472166),(227,14610330271413866733609),(228,468414498119122952),(229,1139543212245418148),(231,1116993874000347157),(234,1062975421309092040),(236,77378373727300121617735825),(237,981897982156013608),(239,1085469776657326242),(241,9298240002969432588484),(244,67),(247,62129185718345),(249,869298643609600157),(250,227055728304187),(254,22079373332),(260,631425893043112647148128452768),(265,477432693026996228),(267,77078171589909150117912696),(269,5192923325110599038973807294742688),(280,633898145016036472503902929055),(281,6409974326691580673575183492349980),(282,36889991853605991950918882810676895901),(284,1139516821281816738),(285,1139514621721690274),(288,76774980764684476340232334),(289,1144046262788087982),(290,633902377990552182424973082783),(294,5192923325110599020957758645354656),(296,136905171460325),(298,77380587498732848208527522),(301,77380587498735597457416340),(304,5192923330552536308345291025121442),(307,12102005439999112716358),(308,77078356138407532338520233),(309,626466877670792420196617568392),(311,42540427911503349861769561325069213852),(316,9076838540037729075375),(317,77380587633869977577595037),(318,631425893670518123384370798754),(319,3383655),(324,27448066052),(326,3800484193328966434857),(330,1540410299801804872),(332,1387199398966370324),(343,224307217989731),(344,887298196832829572),(346,14631461010),(347,124804368744580),(354,121509458256004),(357,112163609419908),(358,125358017388676),(363,1468229558850879559),(366,113263121064070),(367,126457663250566),(369,69218124444911820720062600),(373,479174071467395040201871108640350086012937),(375,59490174161313986950119928488872411177),(379,193521630543945),(386,8412688189493968707782),(388,1085473625552068770),(389,69823878770930476825772167),(390,15053020595190753755202),(392,923326993851793540),(394,139100905971740),(396,16912752797),(397,468430990994866184),(398,9408924972108614082722),(399,572024230469492809),(401,869296994543542434),(403,886454532439467931273647169572),(404,633883637721715633571864248479),(409,1139543210634780829),(411,9445872508951536042180),(413,76473007604735746594119842),(415,5192923329041194566386265514852509),(416,1860056472676327497),(420,22818234460),(422,43984022143005),(428,8412688185645274931336),(434,1643872141999194156),(436,1148550411634647238),(438,7379526384731506147356),(439,6936696433977169444957),(442,1144046262788145326),(443,76473265944715673285705885),(451,7748722360913626221288642631344148),(452,1878068120997552154),(455,9371842310234642309262),(459,6004202379004027755419691882151944),(464,13134550210374361489413),(465,210023566270574),(466,77378373745320018356486303),(469,77380661434359819338760350),(474,61151627840759840220177423280382541856),(477,125359158239381),(481,103367068750714665605545988),(486,58337607600936672474448031),(494,13208364209916567371849),(496,3800484181232660586504),(498,90717829898260),(499,9187383865151862317204),(502,130857387475110),(504,140204444623032),(527,55617081717369999735562260),(528,61146779990769587196180854342714753090),(532,115461750888668854173556846),(533,981897982156251301),(534,10920940888539839766533),(535,1135017616814973060),(538,8781690619463803961513),(539,1639370194458083372),(542,9445872508952139899081),(546,1080994217999302828),(551,8376949637234183890902692103962668),(553,9298064336190518141060),(554,864790644257767556),(555,9445881504603434778724),(560,9445818463005751771311),(564,1040457421158785193),(565,106115020243101),(567,138553096519884),(569,633902376256405123706484179104),(573,138549807693961),(575,1135044011470151864),(586,8412706195644597207197),(588,3837377681476855341064),(602,31435797822528365793714184),(605,12544236369672080097284),(608,1153058410314866869),(618,3689691127900640133124),(623,633883637795511625312764182688),(624,1148557008569901229),(633,1148557009375518910),(640,9445881521099398504670),(643,72844643581776435227148424),(644,138553767559237),(646,274854729019115365490221441090),(650,1148540514217754783),(659,26105888772),(660,27985149972),(661,6003850765342595350789617531502633),(662,26642759684),(663,108202661339683947062591529),(664,27179630596),(665,27985150020),(666,1531353631047827548),(668,38487068155942),(669,3547445),(670,6174588948),(673,77078355922229801415622816),(674,3547409),(680,12953329692),(681,9408924951217557463185),(682,3350817),(683,115465624213973144286584870),(684,1010274529158593919472804315198),(688,3481897),(689,3547433),(690,75264524642109967497265344),(691,8032567097705384015269002236706852),(692,1783483730447679532),(693,1819512527466643500),(694,10805813276),(696,1630329),(699,122610379243678),(700,2548009),(702,572024227046506534),(704,6174588960),(705,3547447),(706,136905171460322),(709,3689704638699522244612),(710,9335174030110769250488),(711,1116993874000248865),(712,125906229469331),(713,756685010740740136),(714,3187015),(715,1139547611097202869),(717,262474119257666047147497807938),(718,1026900988382969956),(722,3837337142482669436936),(723,13208440776058035019817),(725,229256362475570),(726,136905708208309),(727,105562915258500),(728,138548264091780),(730,9335047910078071439517),(734,3514709),(736,105562780868689),(738,3449175),(740,140754200355032),(742,1080944183911415920),(746,9445881522749001547998),(748,3514721),(751,32039854976034649468870722),(754,3416421),(755,3481957),(758,1148557009912176828),(760,3481959),(773,3481969),(774,136904701575352),(775,15938495846923064967216),(776,227057339220018),(778,945894393560854487196821405758),(779,107598382910851808959569961),(780,126034354072493372836585513),(783,103366442524835),(787,1026930674324283433),(788,68916741616798397803937940),(789,1117012568181407864),(790,69823878703367138647023751),(791,3137877),(798,130305551278212),(799,1035937877538168884),(803,136905708085417),(804,8855473082259450224692),(806,3763487111394867298308),(810,13208440776058035019846),(815,8855464075059792781364),(840,1035953266741813289),(844,76170739341917282603696156),(846,1837526928325197890),(847,13577312604388730724423),(853,1035937876733272169),(854,5192923328738667914020240177209492),(856,9372026978707803414633),(857,31435871794173687508795433),(859,1153060606586691772),(861,76473745654667422102782136),(867,1153054011597381808),(868,1026930676807442537),(880,1080989268317249641),(885,68623971410881299545259909177424625685),(891,1135039062794510441),(901,1040457421158686853),(903,1080990362527146085),(904,7221171720673890716718013046562884),(906,25636626491),(907,77380661164109754017374368),(908,841831266974871998401536868405),(909,846777897163571333),(911,1116972980930379896),(915,4624934140076169162931527503552660),(919,6287861445940965769256793264136196),(951,22952075337),(952,22952075343),(954,3383639),(955,12654934852911363571720),(956,3383607),(959,3383679),(960,12416122920),(961,1067452075250319412),(963,12416622632),(965,972883634733441160),(966,1720513054888542270),(967,1148557007965921468),(970,12101573076290862874632),(971,17249067257),(972,17249017982),(974,1148557007965921461),(975,9445872477612233072813),(976,69825095778336),(977,101712879058984),(979,17248010360),(980,12654961887705280823366),(981,3416405),(982,2892117),(983,2891846),(985,1153061709319864508),(987,972878685253206044),(989,855771350912155790),(990,1112492474403037332),(992,977380083239551028),(993,140754603155640),(994,101715294879772),(995,12416434216),(996,77380144655277889508679840),(998,22817251348),(1001,224854557499413),(1002,9445872508951536042172),(1003,12415565864),(1004,140754200355000),(1008,9445881516151260184751),(1009,9445872513898734166197),(1010,9445881489759491457183),(1011,9371702663459204046949),(1012,2531449),(1013,66524010545172),(1014,77380661164111953577377951),(1016,9445881522749001416894),(1017,8412688185645274824836),(1018,633901771793477300343650123924),(1019,3416373),(1020,9445872508949925167261),(1021,22951878729),(1022,1535756613347213332),(1023,306273915075067924),(1025,3837377684774584614932),(1026,140204713124024),(1027,1153058410314768553),(1028,101166412488840),(1030,8120729620),(1031,210015244476478),(1032,9445872508952140095664),(1033,8523301086745796616327),(1034,869294245496037512),(1035,7121271971001933283464),(1037,9445872482560236716189),(1038,972888031102140561),(1039,141304157642864),(1041,7969822195093433720965),(1042,3514711),(1045,76171182140342292813521032),(1047,3383366),(1048,169328817643556),(1049,1139536614974136484),(1050,1139536614974398660),(1051,9335083949869938016388),(1052,170428463489062),(1054,9150292207624044707960),(1055,2810167),(1056,89464348029142593159110694),(1058,22817447965),(1060,125357748912197),(1061,6174277652),(1062,4698054685),(1064,193521630052369),(1065,186923755470921),(1066,8191210155471317229725),(1067,1026930678283411508),(1070,12101573059248231096328),(1073,13023910282177444184112),(1074,34156139369258139599110176),(1075,1121523316177813670),(1076,141303955308656),(1079,3481929),(1080,186933889433620),(1081,23622582301),(1082,22818627676),(1083,9445881522749001547966),(1085,4697882653),(1086,1157564209166712884),(1087,16912711773),(1088,67076786536498),(1089,138551888052305),(1091,138549270929436),(1092,136905708085432),(1094,1531349231054880788),(1096,15053052129185043718210),(1099,102768140539723291307712580),(1101,1108012517093335079),(1102,75564874335441879278280861),(1103,115461492611737118544183367),(1104,13577312605488242303024),(1105,9445872513900143747260),(1108,9408879935013365555335),(1110,1022418282630906004),(1111,99135754491495030840434705),(1112,1080989263015518249),(1114,13208364209916567396390),(1115,3837386693623442341908),(1118,1135039057156775977),(1120,1080969466973855761),(1121,1080973869852729385),(1122,9150454357554480742416),(1123,22818234436),(1124,1117018059497611305),(1125,22817759300),(1126,887303695062114436),(1129,119860593524928),(1131,13577871053491706593360),(1132,77077913200374231879385247),(1133,1144046262788145329),(1134,136905774579814),(1137,210015244132399),(1140,1639371844329504817),(1142,1139542110049312935),(1144,3911115110478942584836),(1146,1477237857684365380),(1148,11363649242107862130708),(1149,25636626539),(1150,210015244238907),(1151,17248010352),(1156,9445800424966601416864),(1160,3837283095438514454536),(1163,107598235323386769858469924),(1164,210022760964218),(1166,9150670547930928717944),(1167,9445872508951535780027),(1168,1031430430090764457),(1169,2941239),(1170,210022760964158),(1171,228704593248288),(1172,1080983771162443888),(1173,9076838540037124849798),(1174,9445872513899807908013),(1175,140204444623064),(1176,1144046262788169902),(1179,2793593),(1181,1148554810150936802),(1184,9224394458436411547802),(1185,7969898764534845538437),(1188,8855464068462723014696),(1190,27716804681),(1193,129757876101284),(1195,129757876101316),(1196,1139547611433148600),(1201,2801731),(1202,306277763567206420),(1203,270245118056046612),(1206,1148544913740783817),(1209,8892371076208741654664),(1212,136904701452472),(1214,8449478083853298245780),(1215,8707894651362471149736),(1216,869291496448508039),(1218,267426484283635801780595769380),(1220,4501446939737518915604),(1221,9187347846801680384148),(1222,828755250840240273),(1223,972883634733424788),(1224,1121515067424350356),(1225,1139543212245663908),(1228,1148550411634393254),(1229,887308094182588581),(1230,1157543864443240584),(1232,229256362475573),(1233,169328817643540),(1237,127008962543780),(1238,76473745654667421699965096),(1240,113263121064073),(1241,1080990362527146057),(1243,1116993873396269201),(1244,9445872506202622533789),(1245,1468229559052206151),(1247,1396172513494868009),(1248,9335137995816191828137),(1249,1148554810352263394),(1250,1139536614974202029),(1254,1116993874000347284),(1257,10957937993567776972841)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1652298,get4 s1652298 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1652298 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12b408381430df9 0x543de825f00ca 0x40c3de825f0df2 0x40e03280150146) (w 0x19943a5839b05ed 0x1e9c48c85848277 0x1dfc2e9813b098e 0x124c1db85b70f56)) (q (w 0xaf445b880306fa 0xe9209dc959000a 0x62e37c867f0a32 0x9cc07b413b8276) (w 0x1bf427b86830a32 0x237424985b70efe 0xaf445b880306fa 0x82c09d818b095a))) (q (q (w 0x3fc0818085012e 0x540518119020e 0x1ebc17b40f780ca 0x131c28c86fa8207) (w 0x31606287bc8277 0x1bec32585170381 0x40c07086810e7e 0x25c331839b0b02)) (q (w 0x12b439c82d3018a 0x3fc07b87290276 0x28e00a80650146 0x31608f880904d5) (w 0x13c02482b7106d 0x28c08f8591018a 0x1954332404f802a 0x171c1cd85f10cd6)))) (q (q (q (w 0xed2051c37f0b02 0xc1c30585d306aa 0xdec15c85bb0f56 0x19c41dc839b1006) (w 0x145c051875110d2 0x28c43d86628147 0x21404b820b01be 0x58c31480b10386)) (q (w 0x6c16782df006e 0x234083811d0fe6 0x127c25580c5099a 0x15c1c089790936) (w 0x19400a804f0c8e 0x6e28b84cc802b 0xf4c1e8802b0c79 0x127424f82110057))) (q (q (w 0x23b40d9815c806f 0x22b410a85850476 0x1961668300809f 0x6cc46d8931061e) (w 0x4f440982db07da 0x4640a3404d809a 0x236107821503ee 0x204c16d848307d9)) (q (w 0x5437840a3827a 0x214c47a869c818b 0x171c14487ab10de 0x1dbc18d80170b86) (w 0x168447a40178286 0x21f43ec40f78682 0x7a400b86e70233 0x1b9400286ef018a))))) (q (q (q (q (w 0x5e00a88570dc6 0x4761c0887d0999 0x31400286ef002e 0x4841624017802a) (w 0x256424e8993079e 0xefc37687830b1a 0x94422484208277 0xbdc31f8399072a)) (q (w 0x21bc30585d105da 0x1437785c70eea 0x1b8c07b8361077e 0xdfc08c863e8287) (w 0xf7208cc0050dde 0x235a0c5c6e70c92 0x62c12889570892 0x18e415c81830926))) (q (q (w 0x20940a185f10c16 0x7a437981190b8e 0x1bbc09d836108da 0x201408e86e3000a) (w 0x31400286ef002e 0x1c441bc4015802a 0x31600c837c802f 0x5208cc2cb03c5)) (q (w 0x560a280050f46 0x20942f886390c29 0xb54228837f0b8e 0x47c01b8806823b) (w 0x4ee0f38762806f 0x50e21d82c707ad 0x225a0c1c3a7042d 0x89401b418b857a)))) (q (q (q (w 0x6ce1c084cc806f 0x270a0f1c267091d 0x110c0b4420b877a 0xf2a106c4e90546) (w 0x17942d5837d0402 0x143b442018f56 0x85e22483ec8423 0x2ca111c49d07a5)) (q (w 0x1a741bc426781ca 0x9c64a6856e84d7 0x8d60ee82970469 0x77414b806d01a1) (w 0x3a42e0834c81a3 0x15c05887b701be 0xace37c829d8702 0x1c62162c44d0c99))) (q (q (w 0x1eac284874301ee 0x1ea2166c2e10b86 0xc7c169876f0926 0x134c1b242df8896) (w 0x13d40c288e3086e 0x11241cc88a108ea 0x18e41df825105ee 0x2094166860b0ba2)) (q (w 0x1d3c1b085c70eea 0xf4071418585be 0x21bc2e987950766 0xa241be85bb0f56) (w 0x1a742ef85550fa6 0x7a41cd8399072a 0xde201ec2d106c2 0xeb42e987ab0356)))))) (q (q (q (q (q (w 0x6141bf82d1007a 0x7c40f4836105be 0x15c3c5868c830b 0x1d940c287350702) (w 0x8ac00a80050f4e 0xb3610887070a3a 0xeb2142c28510a9 0x1e44224295852a)) (q (w 0x3c4079866d0c9e 0x3841a6407981be 0xbe61c9852885db 0x11ca007c00f02e9) (w 0x7cc154430783e6 0x3c4183431781e2 0xa040e982a6860f 0x4040ae41d3860e))) (q (q (w 0x1f643a7410181fe 0x6f40f181628503 0x3c418b82a7036a 0x21342e3866f10de) (w 0x1f643a782d30ede 0x1cd40c2876503ce 0x8ac16680150282 0x61635e82110e0e)) (q (w 0x1db20dac0f103a5 0x8ac0c281d38f86 0x61610882cd0e0e 0x85a0f1c2d511e1) (w 0x7f43ca4211859e 0x273401d808503fb 0x1a2c10bc0eb0f16 0x14382851b0ec6)))) (q (q (q (w 0x1ccc0c28383057a 0x56c1e642cd800a 0xf3c1e984e50886 0x1ae410b878b0572) (w 0x1a2c002851b0ec6 0x1d8c16f874d077a 0x1ccc1c187050a36 0x140c282cd0e82)) (q (w 0xf0a0adc0050f4e 0x16ac2e2811309a2 0x18cc31a853b02ae 0xee40f881710c76) (w 0x181c1b3847882e3 0x70c0f2827f0c9e 0x9cc10c829f116a 0x18b43a6844b02e2))) (q (q (w 0x994059808f0e3e 0x1c740c2801503fe 0x5c604283bf000a 0x8e41e6819902c9) (w 0x193c0f2807b01fa 0xec41d680e106aa 0x21141cd87ab0ba6 0x3ac4e681710cda)) (q (w 0x15c35c8185002a 0x146c3b1868b000a 0x5c60c280050e0a 0x81c25d801f06f9) (w 0x20f210bc7f70f56 0xb3607889cd0166 0xc4c1ce805f01a1 0x1b43dd83510752))))) (q (q (q (q (w 0x7740f28291046a 0x3c4059826502de 0x13c435c868b00bf 0x3f411c816e80db) (w 0x3841aa864f03ca 0x174c07583b1075a 0x21141cd87ab0d16 0x1d04382806d0cda)) (q (w 0x1ae40c2801502e2 0x143d38057000a 0xe5402c40d182b6 0x5143c080d081fb) (w 0xb741f940d1800a 0x5c63e9869c82b7 0x12bc232828710ed 0x99c316883c83bb))) (q (q (w 0xc2c38f4235939a 0x296052808f012a 0x98c129816909bd 0x1a2c133c0eb0652) (w 0xc1e382878105ab 0x9640d181df08c1 0x247c0ef86c68627 0x113a18dc4390626)) (q (w 0xc7e40783ad06be 0x1ae40c28145060d 0x139a068c0d1000a 0x32e22082c70196) (w 0xde20c0c22f0301 0x85c319417182e2 0x169437585d0860f 0x33434e82f70206)))) (q (q (q (w 0x2a437c80cd8076 0x19142b683e706ce 0x2243e9898d0cba 0x540f881e9010a) (w 0x1c0c00281450f02 0x61428c867b0a2e 0xf417b410381a2 0x1eac3ba85d306fe)) (q (w 0x181c23a403d8b6e 0x4dc22484310682 0xae41ca825112ae 0xf41be837b111a) (w 0xb841b082df0dfa 0xd9c1a6403d83d2 0x40c01e82b28697 0x143c087030cf6))) (q (q (w 0x145c28c8015028a 0x3443cc818501a2 0x41c15c89aa807b 0x61614482ae8207) (w 0x25944c482bf057a 0x80426780168567 0xee415e87ab0bca 0x1bec1338680802f)) (q (w 0x9ec34442018d4a 0xe7c2da427b8cf6 0x1c0c2c6831b06a3 0x264c35a431b84ce) (w 0xc6c13d436581fe 0x127416f83650936 0x170c00b8201098e 0x1e04169801506fe))))))) (q (q (q (q (q (q (w 0x9ee01e84b1028a 0x9ec32e82670ca5 0x131c24e82df06ca 0xdfc2e180170402) (w 0x5143c0803d109a 0x9ee16980150962 0x1b0418dc2670d1d 0x9ec26384ab0e12)) (q (w 0x12c40a28781007a 0xe96133868284f7 0x1f6413d86fd0d52 0xf425881450f02) (w 0x1a84133867e84f7 0x8e21dac1b30df2 0xaa4153848f037a 0x212c1d680df06aa))) (q (q (w 0x1e0413d83b48783 0x9ee01e84b1028a 0xc9a1e1c1b30d95 0x274c103856f04fe) (w 0xdea1e3c1f1021e 0x15d429585bd0732 0xf2e0f8820512ca 0x53c1ebc10d0e5d)) (q (w 0xf2c12482a10386 0x26fc1bf827304ea 0x85c2bd855f0b86 0xf2e1e3813503e2) (w 0x54419389230085 0x7c4087807513a6 0x154405643dd826a 0xf9e04286610702)))) (q (q (q (w 0x9cc0a98579137d 0x2a40e182a30076 0xf9c132881b01e2 0x4d41e580850112) (w 0xf0e13d81e90786 0x2564132849b1145 0xf2e36a86590d9a 0xf5c10382eb02a1)) (q (w 0xf2c09a89bf04ea 0x1eac00b886f0ba2 0x1dd42c185630a76 0xdfc2e585c30b8e) (w 0xb4c0f882df109a 0xa8c0d78254802f 0x9ec00b83c285d7 0xaf43ff401783d2))) (q (q (w 0x1f6436743c3821e 0x1dd402c837e8797 0x2594159856f09a2 0x3f41be42b3840a) (w 0x1dd42de837f06f6 0xf5a07ec56f0aea 0x16fc2db858303ea 0x134c02c888083eb)) (q (w 0xdec1be824b072a 0xabc2c381f5108a 0x61c08682890a4e 0xf0c15980fd040e) (w 0x1bac135418783e2 0x1dd42de837f0ff6 0x1f4c0f8856f0aea 0xc341ae82f284d7))))) (q (q (q (q (w 0xdfc3fd84d10dd6 0x16ec3ba861110de 0xace3e981f10b6e 0x203a179c7d90cc9) (w 0xde40d581370c66 0x1ddc1bf41378d3a 0x9cc09b82d106ae 0x2a401d82b30546)) (q (w 0x22404281f10aa2 0xabc17982650fa6 0x4de0f487d30112 0x1eac3ba87fb0e31) (w 0x70c0aa855f0aba 0x9ac10182490552 0x7c42a880a90076 0xaf40878089010a))) (q (q (w 0xf2c0c381e9026e 0x4de00b81e904f6 0x9ae36789790d95 0x99410280f905e5) (w 0x6140fa42b38492 0x14ec1028207021a 0x5520c2c1f10b7e 0x6400f82a90386)) (q (w 0x211425d837d0aa2 0x85c2af82b3030a 0x25e4332401f83e2 0x9cc3c641f58cc2) (w 0x7d413282a309d6 0xe541cc859b067a 0x21141bd85510726 0x1dd43bf85bd06fe)))) (q (q (q (w 0x43c103856f0aea 0x1caa00fc1f1003e 0x7d44c883810fb2 0x9ac00f80850112) (w 0x7a413d8017026e 0x7e16c83ee802f 0x9d41eb82330405 0x160c2b1853b137e)) (q (w 0x16f4062413783e2 0x53c0a885750086 0x26fc13a83d7040e 0x7a410b857b0abe) (w 0x10e1e3813503e2 0x131200bc22d002d 0x7d625680c58702 0x185c0c781a70495))) (q (q (w 0x14ec3bf85e70406 0x214c2df85b70b76 0xaf408781f10726 0x136c3fc8564831f) (w 0x69e27586ad0942 0x15d447a85bd0e31 0x92430c82030b46 0x149c2c3818f034e)) (q (w 0xefc08782bd0ada 0x1be413d86c503e2 0x22c04286fd03ea 0x9020c7c0890cba) (w 0x69e233834f06a6 0x6f40df838f10cd 0x26b4119c3750372 0x29c33d81a706a2)))))) (q (q (q (q (q (w 0x63c37d8251098a 0x12b413d84f103fe 0x29e044865d0dfa 0x1bf40fa81870df1) (w 0x63c05387d8831f 0x29e13d86c50dfa 0x16bc0cd849f0105 0x2ac0258051098a)) (q (w 0xde41c086fb0572 0x1dbc34e86f907ba 0x15b42df85cb0ee2 0x2140ff81370cf6) (w 0x161c044865d0fa6 0x1b140f4808b0a4e 0x9ec00b81e9014e 0x9241c987d4831f))) (q (q (w 0xb7c102853d0e06 0x7a402180fd05a6 0x63c1e386fb03e2 0x9ec00b86c5014e) (w 0x43c45b401783d2 0x3f60be83ac814f 0x1eac34e85d305ed 0xaf407b87190fa6)) (q (w 0x63e1b188ae82fb 0x4ca0d4c1a906f5 0x8b4263424189c2 0x12ac0d987368497) (w 0x14e2135c22d0496 0x185a159c2d3026a 0x1e3c218839301f6 0x1a3a07dc2bd0f66)))) (q (q (q (w 0x13a40ca82a302d2 0x19c4132881b01e2 0x92c24d84ab0d82 0xf0a179c22d0112) (w 0x15ba1abc803092e 0x8341248205105e 0x7c43a2868f01d6 0x1b6c36082d3014e)) (q (w 0x92c24d84ab11ba 0x9ec11682f304d6 0x1de40e240a7802e 0x31625580c484d7) (w 0xbce2ea83a70cf5 0x1bf428282730565 0x13641798463069e 0x1b1406286f90956))) (q (q (w 0x22432e835104f6 0x140c1a787f08567 0xacc27542f389b2 0x77433d42b389b2) (w 0xf8c0a5847683bb 0x21bc2f8860b10ba 0x139c1b085c70862 0x117c1a887030ede)) (q (w 0x136428182f30892 0xa1c33d414b85a6 0x68c0ee86fd0296 0x197406286f90566) (w 0x1a6c13d86c50112 0x8fc254414b8956 0x51c1c5838d0a0a 0x17b4275844311a6))))) (q (q (q (q (w 0x12ac26c869b0f66 0x81407c865c847f 0x118c11f82490346 0xf0c37d83bd1276) (w 0x3e634d81f103ba 0x136427583930a79 0x7c4138820483bb 0xb4c0ee8249047f)) (q (w 0x31437c80f90dfa 0x29c36287090296 0x133200bc27b002e 0x12c44c580a78f82) (w 0x6ec0f140c5845a 0x97c05340f986fe 0x12c409580a68297 0x27c106867e814f))) (q (q (w 0x29c0d986a1099a 0x127c062849b045a 0x12c4116814b0496 0xbba053c01704f6) (w 0x171c2f2886f0be2 0x215c1bf83b90b86 0xb4c17086c30dca 0x1b9c16f86ec818b)) (q (w 0x1b9442b86b28297 0xb7c3c141dd85c2 0x1b9c1c981dd077e 0x13a427586c30de6) (w 0x12b424d822d0f7a 0x1e0c4bf41dd8496 0x3140f1c3bf05be 0x98c12f86f30dce)))) (q (q (q (w 0x92c24e84ad03ba 0x52e0a586f2818b 0x215c36186b30dcd 0x776170812b0dca) (w 0x1a220a5c8a30295 0x834347868305be 0x52c30f84cd013e 0x13ac1c981dd1146)) (q (w 0x92c256849b045a 0x4d40f181668297 0x97c36186f30dce 0x1274256814b04c6) (w 0x29c06280850496 0x2012053c01704f6 0x3e2053c0a7045a 0x209431b83a10896))) (q (q (w 0x17cc2f885e502ae 0x89c26340c58bde 0x1c2416f86fc81f3 0x1be407c84ab095a) (w 0x165c11387030366 0x5e00b80a70dba 0xdfc045889b016d 0x14ec2e282070406)) (q (w 0x18ec31a85830ac6 0x133c2c2844909ea 0x29e08781f10942 0x211205bc3510341) (w 0x20a07cc0890ffa 0xfa415b84a7094a 0x2ac0d3804b00a2 0x16ba05bc0b705b2)))))))) (q (q (q (q (q (q (q (w 0x254047835905b6 0x23040aa414b8142 0x2ac40e803b0c8a 0x92410185730ac2) (w 0x19742b6814b016e 0x1bec08780a701f2 0x9ec36287970a2e 0x1e6433d81f10986)) (q (w 0x29e00b85190df2 0x394322834b0cb9 0x8ca05bc0df01d2 0x55e128814b834e) (w 0x19ec05b8797014e 0x5c28c85170e06 0xd9c09b860e814f 0x149c32285871182))) (q (q (w 0x214044808b103a 0x29c37e844b0086 0x145c38181e90df2 0x19ec261827b0d8a) (w 0x29e00b85190f32 0x61c0be81570df5 0x2dc05382df0dfa 0x1c0c3cb81e90cf6)) (q (w 0x9ec28c86c50a2e 0x29e44480170f32 0x7f407b803f0425 0x1bec424817d03de) (w 0x52a01fc6f903d2 0x1c0c0abc67b016e 0xe6c0d4416784a2 0x59c01f41a18112)))) (q (q (q (w 0x1be416f86fd0d8a 0x1b7405387030f32 0x5c28b85190f2e 0x182c450403f84f6) (w 0x29e32285d71182 0x3bc48880410c89 0x197404b872701be 0x7bc1c9839b062a)) (q (w 0xd8436286fb1092 0x52c33d40ef8df2 0x9443cb85190a2e 0xecc07480a682cf) (w 0x11240b380df0cf6 0x1be41b080ef04a2 0x1b1428b870312f2 0x169a053c2270a32))) (q (q (w 0x1be2062c3b9018a 0x29c37e82df1112 0x145c381803f044e 0x5c3cc827b0a32) (w 0x2b40428042807f 0x29e33d82df016e 0x2c4056804b08a9 0xd442840b79286)) (q (w 0x3a432288c106ce 0x29c36e80b701be 0xb7c22586f90cf6 0x12b425e84bf0dfa) (w 0x1e6438186c5007e 0x9ec00b85170a32 0xd61d184ea802f 0xfe08782bd06ad))))) (q (q (q (q (w 0x1bfc053c5190495 0x86427d40b7802e 0x3be2f7863307be 0xe4c11083490f79) (w 0x2684374825f0fc6 0x108c21380ef0f56 0x1d7c24d8519084a 0x2dc25687470956)) (q (w 0x4ca00bc0170dfe 0xd4432e40b7887e 0x9444d6808908b6 0x1bec38186fd030e) (w 0x1be42098419080e 0x131411787810702 0x1bd400b84b1098e 0x942077c1ff014e))) (q (q (w 0x1b1420686fb02ae 0x145c38184f1002e 0x19ec2b6814a82af 0x1bec128865d09e2) (w 0x191c37c81a10816 0x145c381801702ae 0x1b1432386f88297 0x52c37e840107fe)) (q (w 0x5c07785170e06 0xac02740ef814e 0x1bec37e811f077a 0x106420583ff0d8a) (w 0x89c38183810df2 0x13e34d85970b5a 0x1c0c37e820b0df5 0x1be420c84070826)))) (q (q (q (w 0x131c26287810702 0x1b7407787990e12 0x29c00b84b1009e 0x29e1d286ce809f) (w 0x13341c0872b0826 0x146425686a9045a 0x52e1c086ca81df 0x12c43c084cd076a)) (q (w 0x5c07783f907f6 0x29a077c04f0a32 0x1cac35d874b0832 0x1aa439c822d0366) (w 0x55e28c84ad093a 0xe0439886bb0e51 0x133424e8401080e 0x1aec36a41678a32))) (q (q (w 0x52c366838107fe 0x69e13386888297 0x1aec1da83ff06ca 0x59c0a583810402) (w 0x5c0ab822d099a 0x3bc28c804f093a 0x52e1c0801a81df 0xfd437c87810e06)) (q (w 0x55e25883f907f6 0xf4416481970251 0x1be421c88a3079e 0x89c20084070e06) (w 0x12c425f8781045e 0x55c37d849d0936 0x1be2094c4ad0dfa 0x100420387030296)))))) (q (q (q (q (q (w 0x1aec1ff87028297 0xa7433d41678df2 0xcec00d86dd0e06 0x52c36281670702) (w 0x5c0ab86fb0252 0x12b437e869b093a 0x1d4a00dc04f01de 0xfe41ff873b0d76)) (q (w 0x12743a383810e5a 0x8b426387d9099a 0x5c00d86ff0a32 0x13cc05b87b2802f) (w 0xc2422d848e8037 0x136c26e862b123a 0x2ec4a0404f8d72 0xb6422d830907d2))) (q (q (w 0xe740b4862b054a 0x13c27484eb087e 0x99407883330d16 0x7c435c80f90cda) (w 0x1b5c10f86ef021e 0x14399800501a2 0xedc22d83e881df 0x1a741ce817b0c56)) (q (w 0x72416782d104c2 0xe0c05587d30076 0x21415e82e1021e 0x19b4132833301e2) (w 0x34436b803f0112 0x1435c821f0dde 0xc22077c1e901de 0x23a430b4129913a)))) (q (q (q (w 0xd742b185e702aa 0x1c6424c85bf0b76 0x17fc0e482d10d3a 0xe0c05587d30076) (w 0xfc04282bd021e 0x1406886d70e66 0x3be00b80ee8297 0xd1c001804b00c9)) (q (w 0x18ac16c83e91256 0x292032c39d073e 0x4c407a40a18142 0x184441c8203046e) (w 0x178c13985830a76 0xf240bf89090bd6 0x5ec21884450586 0xe7c03283b71372))) (q (q (w 0x7c405086ad0726 0x87c377810f077e 0x99400280d10dae 0x3ec3b540a181e2) (w 0x284399803f02fa 0x7c407c866d04ca 0x1b5c10f86ef021e 0x7a4002876301a2)) (q (w 0x38c2e881888143 0xdfc2c0854d0eea 0x2960f4864d0002 0x44e045816d0225) (w 0x143a680ef0141 0xce405240a1802e 0xe741cf81130c56 0x7c407c866d0726))))) (q (q (q (q (w 0x292077c017021e 0x22c3e981e90d3a 0xb0c32640a583d2 0x1dd42de837f06fa) (w 0x294103856f0aea 0x43c0f880f903d2 0x37403381468227 0xea402e805b0622)) (q (w 0x2ec05c80bd0c56 0x16e35c80cf01a6 0x9dc0e682c301e9 0x13e423c837d04ea) (w 0x15d43bf860b0b7a 0x176103856f0ae6 0x11341ad805b010a 0x7a407781130672))) (q (q (w 0x7c407c866d0d16 0x1406886d7021e 0x5f401f40dd802e 0xa4c3b1803f81ba) (w 0x1e9c287828f0536 0x1b5c0f480a10a36 0x1410f86ef01a2 0x13c49640a1802e)) (q (w 0xf3c1e882c71336 0xdea07ac3bd0872 0x18ac19c80a5030a 0x7a41c9839d073e) (w 0x1433680d10dae 0x6b400f4157802e 0x5a40a3862b054a 0x13ac22184db09ba)))) (q (q (q (w 0x9940ab80cb09de 0xef437786b90cda 0x3d43b1868b01d6 0x87c05087410e66) (w 0x5c00280d10e9a 0x2240c28844803f 0x1b5c0f4801f02cf 0x1410f86ef01a2)) (q (w 0x18aa00fc0a1002e 0x1ecc3c783350716 0x30c17984650472 0x1ae427081330fe2) (w 0x10e419981d48267 0x1f4c066416d877a 0x1d8c1b080ab019b 0x22433680f102da))) (q (q (w 0xb840c38383010a 0x7a4099876b003e 0x7c406886d70e9a 0x2843a0821f0dde) (w 0x34a00fc017000a 0xf4c1e7802509c6 0x29419c805a804b 0x19b4345805b810a)) (q (w 0xb3c1cb40ab800a 0xdf41bf810d0032 0x6142af85c30976 0x7a40ab80ab042e) (w 0xef40f880d10dae 0x1d343a087a70ec6 0x26720b6c017000a 0xd841c18085019a))))))) (q (q (q (q (q (q (w 0x5b4066c2e1030e 0xa6c149876302ce 0x146c3d3850f051e 0x34436b81e9003e) (w 0x1410f86ef03e2 0x1ada00fc0a1002e 0xb44cd82cb04c6 0xef421c83cf07a2)) (q (w 0x5a4094848e805b 0x1d8c21f891d08b6 0x1d3435c873301de 0xe7431582650d16) (w 0x7c407c866d073e 0x52a050c017021e 0xe4c05082e103de 0x19b413284e909d6))) (q (q (w 0x127c24d81e901f2 0x7c400f868b01d6 0x1b5c10f86ef021e 0x4a600b800501a2) (w 0x34436b816702ad 0x52e0f48017000a 0x52c1b0886305ed 0xe4c0b482a50386)) (q (w 0x13ac3b184310886 0x19b413288a309d2 0x1b5c35c81e902ce 0x1a2c075849b01a2) (w 0x1d3400f84af0ed6 0x4a43a0821f0dde 0xfa094c017000a 0x1dac06886d703d2)))) (q (q (q (w 0x166a01fc005002e 0xdfc1cc83950d3e 0x6142e1860906f6 0x13b421880ab042e) (w 0x7a43b581670296 0x1406886d703e2 0x1d8c01f80cd002e 0x4a428d828f0526)) (q (w 0x12bc3b5868b01d6 0x1bbc0f8801f0936 0x1b5c3a681e9043e 0x7e00b800501a2) (w 0x1d8c0ca80ef09dd 0x1ae4345823102d2 0x99407882a31036 0x43c0f880f90cda))) (q (q (w 0x1b5c002803f802e 0x7c00b800501a2 0x3be075868a819b 0x34406686ef049a) (w 0x7c00b80050d72 0x263c33640cd877e 0x7c41e180f9010a 0x43c1708383000a)) (q (w 0x3c41cd866c8253 0x4a436b407980f2 0x63a094c00501a2 0x3cc2dd864f10de) (w 0x1bbc12f824d0316 0x1ae406682bd0252 0x5c00280d10dae 0x4ca066c3bf003e))))) (q (q (q (q (w 0xbac40d4129895e 0x19b42b6813384ca 0x1ae40f4814b02ce 0x4a43b5801f0dae) (w 0x1d040ff80f50ec6 0x3443a68733019a 0x1fd20abc017000a 0x1a2a0b6c0f1012e)) (q (w 0xaa43cf817b82d2 0x3bc12f86b90546 0x55c0c4c6ef02fb 0x55e0028017003e) (w 0x6a40c5c0850159 0x6bc12a8393031f 0x19b4132881b0546 0x1e401687630342))) (q (q (w 0xb841c186b903fe 0x3440ab8189032b 0x1d340668741003e 0x26da066c017000a) (w 0x14ec3278207010a 0x13e40ce863b03a2 0xd6c13280dd04e6 0x3e4089866d089a)) (q (w 0x1d8c287801f021e 0x1a2c07581f10a36 0x3343d380d10dae 0x55206ec017000a) (w 0x12ec2af810d0032 0x2ac0c2821706fa 0x3ac0f8829f0386 0x34436b81670d16)))) (q (q (q (w 0xc1a055c00503d2 0x133c06984f7010a 0x110c41984ed0332 0x994055827302d2) (w 0x52c0b383bd0cda 0x1a2c07580dd0e82 0x1d3435c81e903e2 0x143c00f80d10dae)) (q (w 0x3343d3851b0ec6 0x212a055c005002e 0x25401240dd81c2 0x174c18f40258592) (w 0xde42db87ab0efe 0xdfc16284788227 0x14cc3ba860b0586 0xeb42e985d10bae))) (q (q (w 0xe6c24a866c8297 0xd9c0a541578726 0x140e188c50297 0x67602580a88313) (w 0x25c049809b0e3e 0x52e0e8814a8137 0x14f41bd862f0ab1 0xb0c4db8289010a)) (q (w 0xf340bf81130582 0x9cc1df81570d72 0x34412f868b053e 0x52c32780f3000a) (w 0xefc0b981570312 0x97c00280d10dae 0x12c09f80388227 0x7dc38f814705b6)))))) (q (q (q (q (q (w 0x11ac049809b004a 0xe61de825f0d72 0x7b404dc1ad07d9 0xf4423c81250892) (w 0x175c16784310c16 0x3841d6858110ca 0x70c1de806f06ce 0xd14187806080df)) (q (w 0x1c7c03180db0752 0x30438d820f00fa 0x78426e81f7048e 0x1bc32788c500aa) (w 0x1d8c28780390cda 0x1a2c148825f0a36 0x18635c817a8073 0x3bc12f8039053d))) (q (q (w 0xef44e2800500c2 0xb6c09f83ee8073 0x7dc38f8061828e 0x3c40498025093e) (w 0xe41cd866d08d6 0x44c3a083bd138a 0x1ccc05586ef04be 0x1d3435c80d103d2)) (q (w 0x146c3b187a7003e 0xe60028017019a 0x7a403c818b030d 0x1e9c00f80d10dae) (w 0xe41708383000a 0x2b2031c017019a 0x63c1cd866d012e 0x18c37780ef000a)))) (q (q (q (w 0x1d8c01c82e10706 0x1400f80cd0a36 0x129c032401f802e 0x13a427580a1093e) (w 0x19b4199804f04ca 0x3d43a0810f01f2 0x7c43c081ff0452 0xe600b874d0e66)) (q (w 0xde4045858b0149 0x59c0f887ab042e 0x6ec2cd404f83d2 0xeb41af816b08e2) (w 0x174c319837f00c7 0x10340f4804f0b86 0x51c16c8278809f 0x126c26d84dd0c56))) (q (q (w 0x32c27784eb0886 0x19b4132804f0726 0x232420683bd02ce 0x7c0f480390ec6) (w 0x1e04399874d0d72 0x13c402d4039802e 0xf4a02dc66d0d16 0xae4032c3cf022e)) (q (w 0x9402d818506fa 0xef40b383930cda 0x1d8c464840d009e 0xe428d828f0526) (w 0x8a43c0868b01d6 0x7fc3a6801f03d2 0x1b5a01cc0170e66 0x1ae401f805b85aa))))) (q (q (q (q (w 0x1be01c803f802e 0x1bc3a082d501e9 0x1ccc0ff874d0d72 0x4ca037c039002e) (w 0x59c027866d0726 0x1d8c077803f03d2 0x1ae401c801f00de 0x5c35c805b002e)) (q (w 0x174c031403f8072 0x16dc3d587750efe 0x16e422884d009f 0xefc07782350d15) (w 0x19b420686d703fe 0x18e399874d00b6 0x18c1cd82cd0cd9 0x1ccc20686d70c5a))) (q (q (w 0x1d8c3a681ff077e 0xbf405440638a36 0x6141be406f815a 0x19415c806f010a) (w 0x59c3368265004a 0x3bc39981ff0dae 0xfc0318741077a 0x1d340f4801f0072)) (q (w 0x15c036407d802e 0x16e1cd805a8143 0x1d0439980a100f9 0x16c336803900c6) (w 0x7c01f851b0ec6 0x6a01cc01703d2 0x23243b184f30516 0x5c09486b90f02)))) (q (q (q (w 0x13cc05b848a8037 0x249a01fc31d08b2 0xe6c32787ab06ce 0x19b406f80f3108a) (w 0x1b5c00d81b50a86 0x1ae401f87631192 0x1e9c3b580170252 0x5c3a6801f0072)) (q (w 0x1d0401687628037 0x8a43c084130832 0x104c3a0403985c2 0x1ae416a86d7032a) (w 0xe60ff80170072 0x19b405880490599 0x10640d086d70f02 0x146c3b1838301de))) (q (q (w 0x6c17080170072 0x6e00b874d003e 0x1c7a01cc21f02f9 0x2a409381f90096) (w 0xdea031c215041e 0x18c042853d009e 0x49c1e9404f8e66 0x13c464407d8592)) (q (w 0x146c3b1821f04be 0x19b404b8062809f 0x87c12f804f0736 0x1ccc28d87631192) (w 0x244026871e809f 0x1b5c19d89cd0132 0x1e9c28780ef009e 0x7a439980390a36))))))))) (q (q (q (q (q (q (q (q (w 0x87c3a686b9003e 0x13e00b801b0dde 0x49c050c6b70595 0x25f408f802a814b) (w 0x102c36b8741077a 0xe2015c2e10832 0x13c01587630a36 0x1d3400d86ef04be)) (q (w 0x167a00dc01f002e 0xae1bd82950fa6 0xe542cd833d0069 0xdfc01583930732) (w 0x1eac3ba877f0bb2 0x12dc30e861b0c46 0x10ac1b58490806b 0xf3c26d8309058e))) (q (q (w 0xb4313404f87a2 0x7a401a40ab8d96 0x2042058c01b006b 0x104411c866308ba) (w 0x2de13286590cae 0x1a92060c9371089 0x41434984111326 0x30405b40cb81fe)) (q (w 0x32c05882530612 0x252205bc01b003e 0x230c36540cd9162 0x196420b866a81eb) (w 0x14ec14c83d2820b 0x12dc40686250572 0x92413281050112 0x2dc06683bd0162)))) (q (q (q (w 0x4b205bc01b003e 0x574010848b0872 0x94c11c803108ba 0x79c080803504c6) (w 0x212a01ac22903fe 0xc8c0b14113839e 0x16c33041179012 0x45c02b8731024b)) (q (w 0x98c12982650062 0x2dc11480350162 0xd600d801f03d2 0x228c48f84a1009d) (w 0x304332404f8872 0x105c3a5804f04ca 0x2c635486cf0d22 0x2c405bc2290749))) (q (q (w 0x7c01a86a90e56 0x1f9c3a240358036 0x2ac065804f007e 0x1b6c20b87668157) (w 0x1a4c20b80c68163 0x1c1588064818f 0xbcc1c5800d0022 0xcd406382410fe2)) (q (w 0x2c4257878f0f66 0x2ac06683bf077a 0x122c21c8744800f 0x8e436d845d0822) (w 0x94c0658309007e 0x8e423280c28023 0x2c41df80c70482 0x1e0038011019a))))) (q (q (q (q (w 0x404008c03f0635 0x1a02055c22903ce 0x30e13386890812 0xe2c1d540c78452) (w 0x12bc120878f0fe2 0x8a4133868f024f 0x8a413381268253 0x2ac09480c6824f)) (q (w 0x1a8402b88088157 0x4a623283ea818f 0x15c1de8737095e 0x840ae8163025a) (w 0x94c11c83230062 0x8a406380ab04c6 0x1f82010c1ff000e 0x228c12982390612))) (q (q (w 0x1a4420b874b0872 0x1b3a055c4d90d52 0x1d4435480ab016e 0x6c00f80350042) (w 0x1f5c20886e48043 0x10443614035843e 0xcf4073412d8dca 0x1dfc27c87a1112e)) (q (w 0x212c2e985d10f56 0x9cc073c3b10b02 0x37c18483930542 0x4b410d81730052) (w 0x1b8a014c0cb006a 0x13c1e883cf014a 0x32c01483bd0872 0x8400d801f03d2)))) (q (q (q (w 0x1bb420b86c28053 0x740b5864c806b 0x225c1bd837f075a 0x188c3d587750bb2) (w 0xe6c25b861d0c36 0x187c10f816d020a 0x7a40148035043e 0x76010801b003e)) (q (w 0xa6184845d0915 0x4b401a82390872 0x74129825f0d2e 0x76010801b003e) (w 0x32e11482670cf1 0x27c04e830b0025 0x96c1b680990122 0x37c07383930736))) (q (q (w 0x1f24150827302da 0x840f480cb0f0e 0x740f3846d028a 0x27611481008027) (w 0x27406589c10025 0x4e00e802103ce 0x634191803102b9 0x27e1de8921023e)) (q (w 0x51406587870186 0x32e11480c68187 0x8400d80130185 0x4e00f801d0196) (w 0x1b8c1148057022d 0x98c129825f0062 0x4e010801d0026 0x1a4420b804f0e95)))))) (q (q (q (q (q (w 0x87c12f80a70d52 0x4c354872b0dce 0x4e010801b003e 0x1b6c02784110e89) (w 0x15da00ec03f0e6e 0x8243f882f301d6 0x2c412084af0f3a 0x87c30f801d019a)) (q (w 0x2ac367401d800e 0x97c00e403f8ea2 0x42003c03f000e 0x49c32f40118452) (w 0x2c358401d8de6 0x8a4008801d013e 0x9a438787388017 0x1d4439586e70676))) (q (q (w 0x15c0b140118452 0x97c19180310dc6 0x44005826304a6 0x4c00380cb0452) (w 0x1e00d801f0042 0xf441e7825f0149 0x1b341de8439005a 0xf3a005c6ab0daa)) (q (w 0x264c21c81210142 0x99c3644011877a 0x79c04e80110452 0x1ad411481a68027) (w 0xd1c1b840138026 0x124424580f3065a 0x8a421c87d50552 0x4c4d9873903ce)))) (q (q (q (w 0x106c20a840f0016 0x260416e401385c2 0x117424784350686 0xc40f3809d0472) (w 0x57200ec25304c6 0x1bb411483230192 0xc400e86b50cd6 0x97c132825304c6)) (q (w 0x7435480b6803b 0x1054207800b0026 0x7c00382e10836 0x2fc49440078036) (w 0x19419c8085058e 0xe54012859b042e 0xac33583930732 0x7c4060837f0d12))) (q (q (w 0x18743d581ff077e 0x188c2ec861b0eea 0x2f40ed400b896e 0x2141638339019e) (w 0xe5410b80650b36 0xac01283930732 0xdfc0f886590f8e 0xa6c00584170182)) (q (w 0x146c06683bf01ea 0x1dd430e87ab03fe 0x12dc31185d90c36 0xae4463806e8017) (w 0x4e078802500ca 0x7fc28d80c10cd6 0x8625b861d0f56 0x105c06080130cb1))))) (q (q (q (q (w 0x18743d5800b0042 0x33407a81ff096e 0x1842e6400b8a36 0x11ac049849f03ee) (w 0x21c0884013843e 0x17641bd837f075a 0x186c31187ab0eea 0x12dc010c39b0c3a)) (q (w 0x27140098105004b 0x3341de80f500fa 0x6742c940138a36 0x196407880970126) (w 0x8610f84b70042 0x8430f84170025 0x2c01a821f00fa 0x146c06680f5077a))) (q (q (w 0x1b3c20b874a8017 0x97c272897e8027 0x4c1de800b04c6 0x6c00f81e9019a) (w 0x1c2a005c0070a36 0x73c1c340138592 0x1dfc2ec837f0056 0x188c29d87ab0eea)) (q (w 0x12dc312861d0c36 0x1542016c0f10043 0x8611480210182 0xd60f88089042d) (w 0x8201fc08f1399 0x17c33c4021802e 0x18602b82290a1e 0x79432180e10225)))) (q (q (q (w 0xe6c11480eb02de 0x15c030865b0cf2 0x5c01086e30cbe 0x143c02f40218a36) (w 0x15c287868f0452 0x184060867080c3 0x8439b86f30d62 0x1672010c50f0a36)) (q (w 0x13404885cd0812 0x136370871b041e 0x7dc030c031022d 0x1b8402b8815009a) (w 0x7a41148021013e 0x1c287851b0036 0x8600f800b0196 0x1b9c02d802d0cc9))) (q (q (w 0x8a402b873905c6 0x1cac3a5870f0ea2 0x1b8a016c0cb03d2 0x15c3988737024a) (w 0x97c149803102c6 0x98c14b825304ca 0x5c005802d0042 0x146c00d801f03d2)) (q (w 0x1a22005c0070a1e 0xfc2e6804900be 0x143c00b80f11046 0x8628d86b50452) (w 0x1eac17485d30759 0xb6422884d0736 0x1bb401680210cd5 0x1b5435a8229013e))))))) (q (q (q (q (q (q (w 0x10544d986e10706 0x146c00582e10836 0x5c00f801b000e 0x1cec0278752800f) (w 0x2e3578411082e 0x1b4411482670d09 0x1d5c00286af0016 0x2e003872d002e)) (q (w 0x27c2d581f10dd1 0x1b4439d86330452 0x1d7c20b840911f6 0x2c28d850f0ea6) (w 0x1d1c21284270d5e 0x1c00b8757000a 0x8a402b80608017 0x10e428d80288037))) (q (q (w 0x104420b873b0ea6 0x94c11c801b0da2 0x1abc396800b04c6 0x1c3ab80050e8e) (w 0x74008400b802e 0x1b443a9873b0a36 0xb8420d8415081e 0x1d5c3a380050016)) (q (w 0xf72003c017000e 0x274c09a83c7085a 0x34436b821f0dde 0x70c03a400b8eae) (w 0x2241e3401b9036 0x34436b801b0cda 0x86a00dc00b0eae 0x2c00d86ef01de)))) (q (q (q (w 0x13c3a0875701a2 0xc22005c7330d72 0x1a2c46c8183050a 0x17c4193401b8d72) (w 0x7c4087857f0ac2 0x19b4199801a803b 0x7c434580eb01f2 0x1b5c10f86ef021e)) (q (w 0x13c3a0875701a2 0x2c3b587330d72 0x7e07782a28037 0x8600e89bf04e6) (w 0x84377812b04f9 0x1d04005876b0036 0x1b5c39986b9009e 0x155a005c75701a2))) (q (q (w 0x161c09b85f50c76 0x10c044808b0a4e 0x34436b813503d2 0x6e10f86ef0eae) (w 0x10cc13f81c50a5d 0x70c42089850aba 0x9cc34580eb054a 0xee4087801d137e)) (q (w 0x7609a821f0dde 0x1ae407581830489 0x13843d984410d16 0x6c3b5801d0e82) (w 0x1d8c3ab80d10dae 0x133c2be400b8016 0x3ac151820d04e6 0xa60f886b90d16))))) (q (q (q (q (w 0xa43b58241003d 0x1ae409a80210e82 0x2c3ab80d10dae 0x1bbc005817c803f) (w 0x13c3a0400b803e 0x1ae420083fb0ec6 0x1e0435c82d4803f 0x1c005801f0dae)) (q (w 0x20a005c0170e66 0x1940cd871f094e 0x1bc33680510096 0x10c04280890152) (w 0x7a4062868b0e82 0x1d5c06886d70e66 0x1d8c00d80ef03fe 0x1dfc2ab401f8a36))) (q (q (w 0x16dc1bd402184fe 0x25c336839b0042 0x1d040758063010a 0x1b5c09a80c50d16) (w 0x7c377875701a2 0x1d8c39981e90036 0xbb4336401b8a36 0x794327836700da)) (q (w 0x1d8c35c868b02de 0x15c19d86ef0a36 0xfd436b87810e82 0x1e9c3b1801b0802) (w 0x1ae4399800b0a36 0x1b32005c007002e 0x1b2c34986d5009e 0x19fc02786808037)))) (q (q (q (w 0x99c344822904ce 0x6e00d80cb0452 0x304344805f0cd5 0x8a428d86b50a1e) (w 0x15c114833b0dda 0x1cc436a86b50e7e 0xff41fb801b0a36 0x1c0058005080a)) (q (w 0x2240f889668017 0x1bbc132866d0492 0x6e00b800b04be 0x1f1404487e90409) (w 0x122a00fc24903e2 0x10e4014c1170372 0x198c19180570472 0x1964335865706da))) (q (q (w 0xf0201fc26504a6 0x2241cd88450f5a 0x69c36a40438612 0x1a4a021c2530086) (w 0x7c01f8043018e 0xff4202800b04ca 0x1c00d800507ee 0x8e41918028803f)) (q (w 0x1f5c376878300ae 0x7c37186970d86 0x1014005825f04a6 0x6c00283f707fa) (w 0x304376401f800e 0xff400f851b0cd6 0x99412f801b000a 0x14d2005c0070016)))))) (q (q (q (q (q (w 0x1f5445183930942 0x101c16f401b8872 0x48c05a8388803f 0x19b41ea830d0af6) (w 0xae415d811d1072 0x5a404280890fa6 0xa941bd837904e6 0xc241c984a1099e)) (q (w 0x10e448f87d51146 0x5643a0801f0ec6 0x20bc07585b70bc6 0x1d5c169868b026a) (w 0xf8200fc4070d72 0x154c3a0864f0082 0x60a014c4d91146 0x1ecc3c78245066a))) (q (q (w 0x1d8c00e874109c2 0xa0c15281c30052 0x1ae4169868b01d6 0x101c07d401d880e) (w 0xa8c12087408053 0x7c3b5801d0052 0x4ea00ec0790d72 0x1e0406882a907fe)) (q (w 0x7a403c801d0dae 0x5c3ab800b000e 0x7401c86ee803b 0x22411f401d802e) (w 0x99412f866d0dde 0x2c003801d0492 0xffc16f401d802e 0x146c3d38763003f)))) (q (q (q (w 0x2c0038017003a 0x742018004803b 0x2032003c0070016 0x2e00287eb078a) (w 0xae430e82f9066d 0x234a00ec80d096e 0x228c24584db08b6 0xf3c0cb81910d6e)) (q (w 0x10e41de83d112fe 0x101437d87030dfa 0xa60a28411082e 0x14b401585410089) (w 0x1dd43bf85d90002 0x1f4c29d85450f56 0x189430e861b0c46 0x224000c08b096e))) (q (q (w 0xa437f86f50057 0x1c38286dd000a 0xfe0058039802e 0x1eac00d86fb07ee) (w 0x1b7400284b70c3a 0x6e00380170e0a 0x440681030fd5 0x12dc37e861d006a)) (q (w 0x1c0c20483fd0df6 0x1b7437f86f50036 0x5c38280050052 0x4437e401b800e) (w 0x103c20187030df6 0x1b1400d82e1082a 0x5c38280050052 0xfc36e4011800e))))) (q (q (q (q (w 0x5c382800507ee 0x21d419b401b800e 0x1eac3ba87710d3a 0xe43e9831306a2) (w 0x7432e861d0c36 0x1bfc37a80c1096e 0xa436286dd0d36 0x4400b8705000a)) (q (w 0x1c00d86fb0872 0xd40008204803b 0x12dc312861d0a76 0x1c1437f86f503e2) (w 0x1b7400e870307fa 0x5c38280050052 0x1c00d80110492 0xcbc19f826e8003))) (q (q (w 0xf3c09082cb0656 0x1bf421c83bd1326 0x103c20187030df6 0x1b1434d82e1082a) (w 0x145433d40118052 0x13642808459087a 0x4437c80010e12 0x1c00b8705000a)) (q (w 0x1a6c18983508037 0x16fc29d89a2803b 0x7432e808906f6 0x10e445183930492) (w 0x1bf41fb86fb08ae 0xa436286dd0036 0x44000870909b2 0x1c00b8705000a)))) (q (q (q (w 0xc4094401b88da 0x20d200ec4af028e 0x12a41b988d3058e 0x25b400e803583f6) (w 0xef400985af031a 0x1bec37e88a9095e 0x6c381840907fa 0x1be4000870909b2)) (q (w 0x1a6c01486c50022 0x5c0038705000a 0x9541dd83008003 0x4f440983ed090a) (w 0x26404885af05b6 0x1e1c02b8973011a 0x1bf41df86c50d36 0x1be4000841107ee))) (q (q (w 0x5c3828005081e 0x9418a4011800e 0x437a80110037 0x1c1400283f7081e) (w 0x1222008c007002e 0x51c469845d06d6 0x1a6c451891f09b6 0xbd404d40298872)) (q (w 0x8ec22e84890916 0x27141e782c70052 0x101437c86fd077a 0xa621c869b0836) (w 0x124447682fb0a0d 0x100c0eb86f90916 0x228c37e823b04ae 0x72c1e884a1077a)))))))) (q (q (q (w 0x10e401486c5023e 0x1434d80110df6 0x400b80070e0a 0xc423383ea8023) (w 0x136c26e88d3028e 0xcea014c69b0936 0xc6362869b0f0e 0x102420a86fb0df2)) (q (w 0x4438184170073 0x1c38280050002 0xac0054001802e 0x141fb840f0822) (w 0x1bfc37a840911fe 0x400b8705000a 0x10a2005c0070dba 0xdfc1c983990a1a))) (q (q (w 0xae413683791196 0x25fc3d587750efe 0x187430d865d079e 0x1bf425b8025077a) (w 0x1bd40a2841b080a 0x5c38280050dfe 0x1c00586fb0872 0x46000846d11fe)) (w 0x1eac3ba85d30529 0x15c3790b6e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2097405),(2,991336),(3,2072769),(4,67103426665348848495616135),(5,16980017253),(6,119860593524871),(7,633883637758609121719283343517),(8,139104395624489),(9,1040457421494231173),(10,92915846938676),(11,2072825),(13,76471531775103217363910722),(14,77077544414110445611589794),(15,69826572509257),(16,15237582624166152822822),(18,544991634837225501),(20,626473528496996924812340592809),(21,1468229559790403652),(22,57729259839517),(24,9335083936125505937448),(26,42041906578234596068625091218569126035),(27,9445854487954010316969),(28,76471642455567660359688232),(30,141298586435688),(35,972878685253279879),(44,3911115107729827995714),(46,11601929388159614719227006035629675949098484924436),(56,98967322140813),(57,8449626709239144939652),(59,136904701436071),(62,1031448572972146821),(63,5152356035464600899817050412916891),(70,56826302738953897734586516),(81,77682376281325479669342343),(89,828755250907422853),(106,207266465169446),(110,50579481198609),(123,4685981958660025819204),(126,55531511873609),(138,51510160965158667746388802893550755844),(140,76171182104325591764893828),(156,6789194548878142144647),(160,140754200109225),(161,1085493418036633764),(163,102266259734690),(164,7464798330978300095593215378661404),(166,6896645738468202290431507240820884),(173,609138438938087854518983508102),(180,869299742987010207),(183,567034875600269069930292568200),(184,102762605728305265034829845),(186,77378373727307818400473245),(187,108210298305266001851695142),(188,77378373745326614956466321),(192,136902687924384),(198,1139536614974136489),(209,1139514621251829917),(213,8458079273533022760275445782429746),(216,12987372611934886617157),(217,140754200109240),(224,77378373727310567179542673),(227,14610330271413866733609),(229,1139543212245418148),(233,1153060059783561342),(236,77378373727300121617735825),(239,1085469776657326242),(247,62129185718345),(249,869298643609600157),(250,140754200355017),(264,127004733988935),(267,126034206367935293985013780),(273,135805055565988),(280,633898145016036472503902929055),(289,1144046262788087982),(296,136905171460325),(309,227055728287782),(319,3383655),(320,1153060059783561318),(324,27448066052),(326,3800484193328966434857),(330,12988048238191326232648),(343,224307217989731),(346,14631461010),(357,112163609419908),(363,1468229558850879559),(366,113263121064070),(369,69218124444911820720062600),(379,193521630543945),(386,8412688189493968707782),(388,1085473625552068770),(394,139100905971740),(395,77378373727307819205804189),(396,16912752797),(403,886454532439467931273647169572),(404,633883637721715633571864248479),(416,1860056472676327497),(421,508935897098723345),(422,43984022143005),(436,1148550411634647238),(439,6936696433977169444957),(442,1144046262788145326),(443,76473265944715673285705885),(455,9371842310234642309262),(464,13134550210374361489413),(491,767561211662715548004979646501),(494,2576128494387962438622270577778692),(498,90717829898260),(502,130857387475110),(504,140204444623032),(527,55617081717369999735562260),(532,115461750888668854173556846),(535,1135017616814973060),(538,8781690619463803961513),(553,9298064336190518141060),(564,1040457421158785193),(565,106115020243101),(567,138553096519884),(573,138549807693961),(575,1135044011470151864),(602,31435797822528365793714184),(608,1153058410314866869),(618,3689691127900640133124),(644,138553767559237),(662,26642759684),(664,27179630596),(669,3547445),(688,3481897),(691,8032567097705384015269002236706852),(692,1783483730447679532),(693,1819512527466643500),(694,10805813276),(696,1630329),(705,3547447),(711,1116993874000248865),(714,3187015),(726,136905708208309),(727,105562915258500),(728,138548264091780),(734,3514709),(740,140754200355032),(748,3514721),(754,3416421),(760,3481959),(773,3481969),(774,136904701575352),(788,68916741616798397803937940),(803,136905708085417),(806,3763487111394867298308),(844,76170739341917282603696156),(846,1837526928325197890),(891,1135039062794510441),(906,25636626491),(907,77380661164109754017374368),(951,22952075337),(952,22952075343),(954,3383639),(956,3383607),(959,3383679),(963,12416622632),(965,972883634733441160),(971,17249067257),(979,17248010360),(981,3416405),(998,22817251348),(1001,224854557499413),(1004,140754200355000),(1010,9445881489759491457183),(1013,66524010545172),(1014,77380661164111953577377951),(1023,306273915075067924),(1030,8120729620),(1035,7121271971001933283464),(1039,141304157642864),(1045,76171182140342292813521032),(1048,169328817643556),(1052,170428463489062),(1055,2810167),(1058,22817447965),(1061,6174277652),(1062,4698054685),(1070,12101573059248231096328),(1075,1121523316177813670),(1080,186933889433620),(1081,23622582301),(1082,22818627676),(1087,16912711773),(1089,138551888052305),(1091,138549270929436),(1092,136905708085432),(1096,15053052129185043718210),(1103,115461492611737118544183367),(1108,9408879935013365555335),(1118,1135039057156775977),(1126,887303695062114436),(1148,11363649242107862130708),(1149,25636626539),(1150,210015244238907),(1151,17248010352),(1163,107598235323386769858469924),(1170,210022760964158),(1173,9076838540037124849798),(1175,140204444623064),(1179,2793593),(1181,1148554810150936802),(1190,27716804681),(1193,129757876101284),(1201,2801731),(1203,270245118056046612),(1206,1148544913740783817),(1209,8892371076208741654664),(1212,136904701452472),(1218,267426484283635801780595769380),(1224,1121515067424350356),(1225,1139543212245663908),(1228,1148550411634393254),(1233,169328817643540),(1237,127008962543780),(1240,113263121064073),(1245,1468229559052206151),(1247,1396172513494868009),(1248,9335137995816191828137),(1254,1116993874000347284)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1652298 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x75c24682f50869 0x19740d1825908ba 0xac1c9839b09da 0xae416385950052) (w 0x10740c683cf0bee 0x1434d83d9077a 0x1bec21c80170e0a 0x1c37c86c508da)) (q (w 0xe4c0d883788053 0x17641bf83db0852 0x188c3d587750efe 0x1c14002861d0c36) (w 0x11b447f8017000e 0x5c38284b70002 0x1bf436286fb0872 0x1c00580110052))) (q (q (w 0x72c34e88748057 0x268c3b881070fa6 0x14ec3d587750406 0x12dc312861d0c36) (w 0x1bec37f86f503e2 0xac12480290dfa 0x1c1436e800b0022 0x1232014c007002e)) (q (w 0xcac1bb845d03ae 0xf3c09082cb065e 0x19741de818d1326 0xb84201802d0dfa) (w 0x10e400886c50052 0x5c38280050d36 0x1c00586fb0dba 0xa627885248023)))) (q (q (q (w 0x25b400e80350b5d 0x1c2426c84af1152 0xef4009818d0052 0xff436286f90dfa) (w 0x443818417082a 0x1434d800b0df6 0x400b80070e0a 0x126c267889e8017)) (q (w 0x1dfc2b6814d06fe 0xc5404287ab0eea 0x203430e861b0cba 0x106c37a84b7004a) (w 0xf3c15c800111fe 0xef420b87030872 0x104437d84050dfa 0x5c0038705000a))) (q (q (w 0x28c2d740118016 0x25cc04680990122 0x1b1434d878700ae 0x1437d83f70dfa) (w 0x1bec1fb801b0e0a 0x5c38280050dea 0x1be400080110016 0x2c37c8031000e)) (q (w 0x1bf2000c0070022 0x103c20186fb1382 0x5c38280050002 0x1c00886c50016) (w 0x401c87028003 0x1c14002800b0022 0x24ba000c017000e 0x4bc10840078702))))) (q (q (q (q (w 0x461eb82028017 0xad2009c83f0edd 0x56a00bc0810722 0x6e0358067037e) (w 0x135200ec0271199 0xab432640258556 0xa610e82e2804f 0xca2015c2ad00b1)) (q (w 0x6dc00d402d81d6 0xc608783268037 0xa3201ac2ab0355 0x8a40164039857a) (w 0xfe11387d8805b 0xc2021c2270365 0x15bc2b9827f0ac2 0x2f406c4045840e))) (q (q (w 0xef4231893a8097 0x160c2f88176809b 0x13e2027c5cb0b8e 0x1dd41bf80d50016) (w 0x92005c61b0efe 0x6bc0a340598642 0x17e11587d880b7 0x18613b81311071)) (q (w 0x12dc312858307ad 0x9d400840638fd6 0x23f41eb401183e2 0x23ec0f880110406) (w 0x1964b182888023 0x1ae071852d0a9d 0x1b608682bf0ffd 0x20aa037c44d09f1)))) (q (q (q (w 0x14740d940238046 0x6e41ba4075845a 0x13d203cc3ef07d2 0x1a742b5844d09a6) (w 0xfba040c2890a62 0xc12041c3bd0446 0x65c0b4408d85b2 0x3b40bc81e5054e)) (q (w 0x760cc801c8127 0xa8c0fb83090a3d 0x87c12e846b053e 0xc3c1a3808c8137) (w 0x205a046c3e900f2 0x148c1ba80771362 0x12b426184fd00f2 0x4378409d869e))) (q (q (w 0x67c0de8146813f 0x28611e8491091e 0xf441e983310045 0x1c5c18b40238242) (w 0x5c03f40a381e2 0x79c09c81f2802f 0x1ea024c0490452 0x273203dc0f303d6)) (q (w 0x1b6203fc22901d6 0x64c02d40a5845e 0xc94012405b847a 0x1722012c37d06f6) (w 0x3fc04940a78a22 0x16e02d80a08127 0x1b2018c1f10061 0x12b4046406d8116)))))) (q (q (q (q (q (w 0x1cd4201874e811b 0x1d3c1fb87428143 0x1b6420b87648157 0x1d941fe874e8163) (w 0x1d0c20886d8816b 0x1cd420a8764816f 0x11a408f8072817f 0x106c36c4073877a)) (q (w 0x147426040c18e6a 0x19bc1a586508187 0x12e072804a818b 0x2a4063c2290e0d) (w 0x32606c80b908f6 0x2fc08d82c70105 0x57a041c6f7016a 0x1af404181df07ca))) (q (q (w 0x24042847b000a 0x12c034800d0066 0x1af406d8067028e 0x2e404a85b10176) (w 0x32404b86f101b2 0x5840c881628013 0x5140048769014a 0x19c0a3803308f6)) (q (w 0x2e406480950b62 0x36405d86bd01b6 0x3611687068013 0x101c169804f0edd) (w 0x22f40aa4033826a 0x268c04280a88097 0x3ac016853b0492 0x1bc425b868d0c4a)))) (q (q (q (w 0x1bdc35e82290052 0x1405880bf00ae 0x1a32027c7070ed2 0x224033c66f02ea) (w 0xa408386f10fd6 0x79c02b822902ca 0x28405584050db2 0x1da400286bd0e9e)) (q (w 0x79c11482a680d3 0x4412786f08107 0xa8c15382490612 0xdba04ac6bd0e42) (w 0x167c18482950176 0x92404287d3054a 0x211400880630cde 0x106c04a821f0de2))) (q (q (w 0x9d407580830db2 0x1dd43bf85d904e6 0x1a342c1853b0f56 0x187430d86230016) (w 0x1c843ad84b70c4a 0xf643b480050d7a 0x1db4027870700d2 0x2f40a1846e809f)) (q (w 0xe4c06980cf00e2 0x9c2cf8339052a 0x21404587d30492 0x1d6c37880630022) (w 0x30405b851f0e42 0x189429d85830836 0x9d431185d90efe 0x14202874f0016))))) (q (q (q (q (w 0x13c290868d01d6 0x12dc30d877506fe 0x26c3b4876d0db2 0x12dc00582730d7a) (w 0x3ac00284050e9e 0x1da43b686d90d1a 0x162005c04f0a42 0x1f341bc83ad010e)) (q (w 0x1764005866f0736 0x12dc30e86230f56 0x1436c841b0822 0x74180400b8ed2) (w 0xba403d81650e6a 0x19441d6805306aa 0x212c3d580e10ba6 0x1a3403f80850f9a))) (q (q (w 0x1da4002837f059e 0x2c114851f03ce 0x19bc1cd804f0a42 0x21cc042858e8023) (w 0x1dd43d585d10f9a 0x8a433780110b86 0x4602785210016 0x124346816f0155)) (q (w 0x11ec2d88163027a 0x3c405989cd011e 0x2c0f382290022 0x1af402785210a3e) (w 0x1bc2005c769000a 0x23c04b847b083e 0x24dc3e64011810a 0x1da4008801d8cde)))) (q (q (q (w 0x85c30e4011810a 0x1d942048415096e 0x7c43b480050e42 0x9c0f38706804f) (w 0x1bc404b801c804f 0x2143b48011004e 0x1fc3464011818e 0xda2008c0110e0e)) (q (w 0x2dc202874f0ae2 0x2c00886d90162 0x132a002c769000a 0x142558381001a) (w 0x1d9420c800b8e6a 0x1436c825108b2 0x1cd41c080a68023 0x1d0c20684130eca))) (q (q (w 0x4636c80050022 0x101c3b280070e69 0x14008874f0802 0x101c3a740078db2) (w 0x1d411687350fb2 0x1c1c36c80050a3a 0x148c0fa40118eca 0x8b44bc401d800a)) (q (w 0x1cd43a7801d803a 0x4423684190802 0x1e36c8005000e 0xe3a008c01d0009) (w 0x6e121801b037a 0x24ac18780030231 0x221a00ec3bd00f2 0x74167801b109a))))))) (q (q (q (q (q (q (w 0x12b412883bd0022 0x4634684f1000a 0x1f4c07e80f70d39 0x1cd428483610ffe) (w 0x9e3a187210eb6 0x1262e886070291 0x86424984331309 0x1bc27a8081038e)) (q (w 0x1de43bf80610e2a 0x22c296854f0092 0xe54448839b021e 0x71a024c69d089a) (w 0x172027c4790a5a 0x224434e844d0092 0x1261ca810f03e2 0x15bc161877500c9))) (q (q (w 0x7c43e988f90ffe 0xe840274059821e 0x11342f2860b076e 0x26ec2e985d7011a) (w 0xa5438a82cf05ae 0x11b43ba877f06fe 0x1aa027c2e109e2 0xeb41d8808b06ce)) (q (w 0x16dc2e888f9108a 0x167c024804f0ade 0x43c013838100b2 0x1c843ad80110e86) (w 0x1d3c2368007000a 0x4637881f10db2 0x2c00182e10595 0x12b41bf82cf1256)))) (q (q (q (w 0x11d2013c3bd000a 0x182c1be87d31122 0x9c2e185c70f56 0x10c4198846f070a) (w 0x26ac1e884490572 0x1d0c0268251077a 0x1c843ad8107021e 0x9e36c8007000a)) (q (w 0x3c415182830d19 0x19bc38387a7045a 0x1eac10188450492 0x12c42e585c30a76) (w 0x1db401381f1000a 0x8b43f640498e9e 0x12c412487070f4e 0xec25a404d8eda))) (q (q (w 0x8b405180a90386 0x1af402687070a26 0x22433780e50eda 0x154025404d810a) (w 0xe0418185610076 0x81c15c85090ae6 0x7c41df804d0ffe 0x15842b3404b88da)) (q (w 0x13e2b7857304d6 0x394006c00d0151 0x81c04280890cde 0x19429682af009e) (w 0x24ac097806d005e 0x1d0c1de88670016 0xdfc167868d0096 0x1c843ad80270092))))) (q (q (q (q (w 0x12b40f880070db2 0x2e3b680050e9e 0xb2c00182dd1255 0x1bc4008800a8007) (w 0x22c1ee804c8017 0x1434680450eb6 0x460f886d9000e 0x16f40a880190049)) (q (w 0x81c2b985750ac2 0x660f881350ffe 0x141c089910e0d 0x6404280890cde) (w 0x1b6400387350022 0x1572008c6f10016 0x8b43f24027929a 0xbe0e187070f4e))) (q (q (w 0x1db43468027029e 0x142588011003e 0x2c36c8135000e 0x1db4258802e8023) (w 0x19bc1248966805f 0x2a40ec82a3010a 0x1af4289822d0506 0x104328870701d2)) (q (w 0x9c01781530076 0x1400f876d0d1a 0x7c436c8135000e 0x842db8024804f) (w 0x6cc05687a7010a 0x1a34383822d01d6 0x43c09a80070962 0x9c39a80050702)))) (q (q (q (w 0x2c00886d9021a 0x1d4383400b8de2 0x452008c0050e6a 0x8b41f8876d04ea) (w 0x7c43ad89bf0e0e 0x1c84086810f0212 0x1d9400280110026 0x4637886d90016)) (q (w 0x1c1c28e822d0461 0x8635e80138492 0x15840a8803b0019 0x39401088310ae6) (w 0x3604280890cde 0x15844a680310031 0x81c2b7857304fe 0x1c002868d001a))) (q (q (w 0x1b6409a800b0eca 0x4600886f103e2 0xe0417f848103e9 0xb3c01583ed0e6a) (w 0x16f41bd839506fe 0xae42b785750eea 0x7c43ad87ff040e 0x1db200cc74f000a)) (q (w 0xb3c4cc83ed124a 0x863ba877f06fe 0x842b780130405 0x1af4346821901ca) (w 0x19bc09781f1000a 0x1d3c09780190112 0xe0418140138de2 0x54401d82e70e6a)))))) (q (q (q (q (q (w 0x1dc3ba856106fe 0x6415c856f0ae6 0x1a3400687ff040e 0x7c400280070026) (w 0x2c3b280110e9e 0xa006c6d90de2 0x116c198847d03ea 0x9441de89531356)) (q (w 0x34083810f0e86 0x1d94008874f095a 0x1b6400286f10016 0xc113847e8007) (w 0xa005c74f000a 0x36002874f007e 0x461c9839b0d31 0x12b40f788890e69))) (q (q (w 0x1d0c00587650e9e 0x1400187070442 0x4e00187070022 0x7434680eb0035) (w 0x89c4bc87070f2e 0x3400584ad0006 0x140098251077a 0x42c48b400b8e9e)) (q (w 0x3ac3d382a6801b 0x342b4870704ea 0x9cc3ad81c3034a 0xe41c08734801b) (w 0xec38380110f16 0x1c258800d02a6 0x1411386d9026a 0x2c3a183b90006)))) (q (q (q (w 0x21c2006c5e30aba 0x10ba008c085012e 0x18a405781f900a2 0xcc39a83810027) (w 0x1c84346852d001a 0x178c1d08005044e 0x2c1dc80070db2 0xc3a185b70022)) (q (w 0x11c06e8650801b 0x264048866f0b62 0xe041138085012e 0xe04009809710fe) (w 0x344a6868d0e6a 0x2c0018005044e 0x1e2c22980ac801b 0x127403e870701d6))) (q (q (w 0x1411383810b5a 0x36346800d0006 0x1d94441851d0381 0x2a401d885d05e2) (w 0x16dc008870701d6 0x1cd4169894d0b42 0x1c35e868d001a 0x1411386d90016)) (q (w 0x3cc06240038006 0x1c1a003c0df01e2 0x143ad803d00be 0x7c0e9400b8006) (w 0x50439a8145014a 0xc002875b007a 0x34005874e801b 0x1cd41ff82808017))))) (q (q (q (q (w 0x360a280a50282 0xd04172817106f9 0x1dd41bf81810e6a 0xecc2e985d10f56) (w 0x1c843ad80070f4e 0x1e00180050962 0x13f418c80090d19 0x1d3c3a1825109fe)) (q (w 0x19bc39a83ff0816 0x1c2368523069a 0x2c0028003001a 0x1c29184ab0c8e) (w 0xc005800d08da 0x3a43464007800a 0xd8432887350302 0x14001800706ce))) (q (q (w 0x26002881f000f 0x79c35e839b00cd 0x1c1c0028145014a 0xb4401a400b8006) (w 0x1dd41bc837f0ede 0xebc2e985d10f56 0xaa402d83550016 0x1d6c38381e70106)) (q (w 0x2940d987350d7a 0x7c40028003028a 0x2600387650012 0x29400483f10ed9) (w 0x1d940028003028a 0x3ac3464007800e 0x602003c0070e0e 0xbdc3b2400981be)))) (q (q (q (w 0x7940b280930a3a 0x1a3432885d300a6 0x211407087070f56 0x1c00487350736) (w 0x140018145014a 0x36007802c8017 0x1e400b835301ad 0xef4306809d0036)) (q (w 0x1d3c3a184ad04a2 0xf43cb83ff0816 0x1435e875b001a 0x1a343b287350006) (w 0x14001800901be 0xc0a280a50e0e 0x343464009800a 0x1af400487070a3a))) (q (q (w 0xc0a280a503fe 0x2c3378007000a 0xdc1fc8742800f 0x12b43a780430e6a) (w 0x1404f80c30a3a 0x1d6c0018007002a 0xef401180728013 0xffc205874f0e86)) (q (w 0x1d0a005c7650e6a 0x25e4014874f07ea 0x2c11286bd00ae 0x27c11280090eca) (w 0xc0038015000a 0x87070eb6 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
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
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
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
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h11 h27 h28 h32 h42 h43 h47 h48 h58 h59 h62 h64 h76 h112 h116 h122
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u75 := (R u11 Z512 11)
  have u12 := (R u43 (R u27 (R u11 Z522 11) 27) 43)
  have u9 := (R u43 (R u27 (R u11 Z528 11) 27) 43)
  have u15 := (R u43 (R u27 (R u11 Z531 11) 27) 43)
  have u3 := (R u43 (R u27 (R u11 Z532 11) 27) 43)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u107 := (R u43 Z2170 43)
  have u44 := (R u48 (R u43 (R u42 Z2224 42) 43) 48)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u41 := (R u57 (R u43 (R u42 Z2067 42) 43) 57)
  have good : Claims4 f s1652298 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),Z1296,Z2654,Z3823⟩,⟨(R u65 Z450 65),Z1588,Z2893,(R Z3973 u15 15)⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1867 u116 116),Z3258,(R Z4074 u32 32)⟩,⟨(R u21 Z1077 21),(R u76 Z2269 76),Z3578,(R u21 Z1077 21)⟩⟩,⟨⟨(R u65 Z64 65),Z1433,(R u37 (R u21 Z2710 21) 37),Z3862⟩,⟨(R u76 Z605 76),Z1654,(R u121 Z2939 121),Z3994⟩,⟨Z925,(R u37 Z1906 37),(R Z3313 u112 112),(R Z4099 u62 62)⟩,⟨(R u85 Z1112 85),(R (R Z2376 u106 106) u112 112),Z3652,(R u85 Z1112 85)⟩⟩,⟨⟨Z160,(R u85 Z1487 85),Z2796,Z3900⟩,⟨Z660,(R u42 Z1729 42),Z3088,Z4016⟩,⟨(R Z983 u91 91),(R Z1983 u47 47),Z3352,Z4145⟩,⟨Z1180,Z2548,Z3716,Z1180⟩⟩,⟨⟨(R Z298 u69 69),Z1540,Z2842,Z3949⟩,⟨(R u48 Z792 48),Z1818,Z3155,Z4037⟩,⟨(R Z1039 u116 116),(R u48 Z2028 48),Z3512,Z4161⟩,⟨Z1222,(R Z2618 u59 59),Z3774,Z1222⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1314 u28 28) u58 58),Z2658,Z3827⟩,⟨(R u42 Z478 42),(R Z1601 u91 91),(R Z2906 u116 116),(R Z3977 u15 15)⟩,⟨Z894,(R u37 Z1873 37),Z3262,(R Z4078 u32 32)⟩,⟨(R u21 Z1082 21),(R (R Z2299 u41 41) u47 47),Z3599,(R u21 Z1082 21)⟩⟩,⟨⟨(R u65 Z69 65),(R u76 Z1437 76),(R u101 (R u85 Z2736 85) 101),Z3868⟩,⟨(R u76 (R Z612 u75 75) 76),Z1658,(R (R u121 Z2945 121) u122 122),Z4004⟩,⟨Z930,(R u37 Z1913 37),Z3318,Z4106⟩,⟨(R u21 Z1142 21),(R (R Z2429 u107 107) u112 112),Z3658,(R u21 Z1142 21)⟩⟩,⟨⟨(R u76 Z175 76),Z1500,Z2806,Z3905⟩,⟨Z684,Z1754,(R Z3101 u122 122),Z4021⟩,⟨Z992,(R u101 Z1995 101),Z3441,Z4149⟩,⟨Z1192,(R Z2563 u58 58),Z3722,Z1192⟩⟩,⟨⟨Z344,Z1544,Z2855,Z3956⟩,⟨(R u76 Z808 76),Z1824,(R Z3206 u122 122),Z4044⟩,⟨(R u21 Z1046 21),Z2034,Z3521,(R Z4165 u62 62)⟩,⟨Z1227,(R Z2641 u116 116),Z3782,Z1227⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1338 u122 122),Z2662,Z3833⟩,⟨(R u76 Z488 76),Z1641,(R Z2911 u116 116),Z3981⟩,⟨Z899,(R u101 Z1890 101),Z3295,Z4089⟩,⟨(R u85 Z1103 85),(R u101 Z2320 101),Z3606,(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z118 65),(R Z1442 u91 91),Z2753,Z3881⟩,⟨(R u76 (R Z616 u75 75) 76),(R u101 (R u65 Z1692 65) 101),Z3052,Z4008⟩,⟨(R u27 Z941 27),(R u101 Z1937 101),Z3325,Z4110⟩,⟨(R u85 Z1158 85),(R (R u48 (R (R Z2458 u44 44) u47 47) 48) u64 64),Z3670,(R u85 Z1158 85)⟩⟩,⟨⟨(R u76 Z182 76),Z1529,Z2823,(R Z3916 u62 62)⟩,⟨Z721,(R u43 Z1770 43),(R u57 Z3117 57),Z4028⟩,⟨(R Z1013 u28 28),(R u101 Z1999 101),Z3472,Z4153⟩,⟨Z1201,(R (R Z2589 u116 116) u122 122),Z3758,Z1201⟩⟩,⟨⟨Z370,Z1550,Z2865,Z3960⟩,⟨(R u76 Z815 76),(R Z1843 u44 44),Z3211,(R Z4048 u62 62)⟩,⟨(R u85 Z1060 85),(R Z2059 u112 112),Z3564,(R u85 Z1060 85)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z2645 u116 116),Z3789,(R u57 (R u27 Z1239 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u27 (R u11 Z1358 11) 27),Z2666,Z3854⟩,⟨(R u76 Z499 76),Z1650,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),(R Z3987 u32 32)⟩,⟨Z920,(R u101 Z1895 101),Z3303,Z4095⟩,⟨(R u85 Z1108 85),(R u48 (R u42 Z2340 42) 48),Z3641,(R u85 Z1108 85)⟩⟩,⟨⟨(R Z139 u75 75),(R u21 Z1462 21),Z2790,Z3885⟩,⟨Z645,Z1712,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),Z4012⟩,⟨Z968,Z1958,Z3337,Z4141⟩,⟨(R u85 Z1168 85),(R u57 Z2490 57),Z3708,(R u85 Z1168 85)⟩⟩,⟨⟨(R Z272 u5 5),Z1536,Z2837,Z3943⟩,⟨(R Z773 u75 75),Z1797,(R u121 Z3132 121),(R Z4032 u62 62)⟩,⟨Z1021,Z2017,Z3495,Z4157⟩,⟨Z1216,Z2594,Z3762,Z1216⟩⟩,⟨⟨Z404,(R (R Z1577 u15 15) u32 32),(R Z2884 u64 64),(R Z3964 u15 15)⟩,⟨(R u21 (R u1 Z842 1) 21),Z1855,(R (R (R Z3236 u47 47) u59 59) u64 64),(R Z4067 u32 32)⟩,⟨(R u85 Z1069 85),(R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58),Z3572,(R u85 Z1069 85)⟩,⟨(R u121 Z1271 121),Z2650,Z3810,(R u121 Z1271 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z1310 u28 28) u58 58),Z2655,Z3824⟩,⟨(R Z455 u75 75),Z1589,Z2894,(R Z3974 u15 15)⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z1868 u116 116),Z3259,(R Z4075 u32 32)⟩,⟨(R u21 Z1078 21),(R (R (R Z2270 u106 106) u107 107) u112 112),Z3579,(R u21 Z1078 21)⟩⟩,⟨⟨(R u65 Z65 65),(R u76 Z1434 76),(R u37 (R u21 Z2716 21) 37),Z3863⟩,⟨(R u76 Z606 76),Z1655,(R u121 Z2941 121),Z4001⟩,⟨Z926,(R u37 Z1908 37),(R Z3314 u112 112),(R Z4100 u62 62)⟩,⟨(R u21 Z1130 21),(R (R Z2377 u106 106) u112 112),Z3653,(R u21 Z1130 21)⟩⟩,⟨⟨(R (R Z163 u3 3) u12 12),(R u85 Z1490 85),Z2797,Z3901⟩,⟨(R Z669 u69 69),(R u42 Z1732 42),Z3097,Z4017⟩,⟨(R Z988 u91 91),(R u101 Z1985 101),Z3375,(R Z4146 u62 62)⟩,⟨Z1182,Z2551,Z3718,Z1182⟩⟩,⟨⟨Z331,Z1541,Z2849,Z3953⟩,⟨(R (R (R Z798 u12 12) u15 15) u32 32),Z1819,Z3198,Z4038⟩,⟨(R Z1040 u116 116),(R u48 Z2029 48),Z3515,Z4162⟩,⟨Z1223,(R Z2619 u59 59),Z3775,Z1223⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1331,Z2659,Z3829⟩,⟨(R u42 Z479 42),Z1633,(R Z2907 u116 116),(R Z3978 u15 15)⟩,⟨Z896,(R u37 Z1880 37),Z3291,Z4079⟩,⟨(R u21 Z1083 21),(R u101 Z2304 101),Z3601,(R u21 Z1083 21)⟩⟩,⟨⟨(R u65 Z70 65),Z1438,(R u101 (R u85 Z2742 85) 101),Z3872⟩,⟨(R u76 (R Z613 u75 75) 76),(R u37 (R u1 Z1666 1) 37),(R u121 Z3026 121),Z4005⟩,⟨Z932,(R u101 Z1932 101),Z3319,Z4107⟩,⟨(R u21 Z1144 21),(R (R Z2430 u107 107) u112 112),Z3661,(R u21 Z1144 21)⟩⟩,⟨⟨(R u76 Z176 76),(R (R Z1524 u32 32) u62 62),Z2811,Z3910⟩,⟨Z718,(R Z1760 u106 106),(R (R Z3102 u116 116) u122 122),Z4022⟩,⟨Z995,(R u101 Z1996 101),Z3443,Z4150⟩,⟨Z1194,(R Z2565 u58 58),Z3724,Z1194⟩⟩,⟨⟨Z346,Z1545,Z2856,Z3957⟩,⟨(R u76 Z809 76),Z1831,(R Z3207 u122 122),Z4045⟩,⟨(R u21 Z1049 21),Z2043,Z3524,Z4166⟩,⟨Z1228,(R Z2642 u116 116),Z3783,Z1228⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1339 u122 122),Z2663,Z3835⟩,⟨Z491,Z1645,(R u57 Z2923 57),Z3982⟩,⟨Z903,(R u101 Z1891 101),Z3297,Z4091⟩,⟨(R u85 Z1104 85),Z2329,Z3613,(R u85 Z1104 85)⟩⟩,⟨⟨(R u65 Z126 65),(R u21 Z1449 21),Z2766,Z3882⟩,⟨(R u76 Z617 76),(R u101 (R u65 Z1698 65) 101),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z4009⟩,⟨Z943,(R u101 Z1938 101),Z3327,Z4111⟩,⟨(R u85 Z1159 85),(R (R u48 (R (R Z2460 u44 44) u47 47) 48) u64 64),Z3680,(R u85 Z1159 85)⟩⟩,⟨⟨(R u76 Z184 76),Z1530,Z2824,(R Z3940 u15 15)⟩,⟨Z723,(R u43 Z1773 43),(R u57 Z3118 57),Z4029⟩,⟨(R Z1014 u28 28),(R u101 Z2000 101),Z3473,Z4154⟩,⟨Z1213,(R (R Z2591 u116 116) u122 122),Z3759,Z1213⟩⟩,⟨⟨Z376,Z1553,Z2875,(R Z3961 u15 15)⟩,⟨(R u76 Z820 76),(R Z1844 u44 44),Z3226,Z4049⟩,⟨(R u85 Z1062 85),(R u121 Z2109 121),Z3568,(R u85 Z1062 85)⟩,⟨(R u57 Z1242 57),Z2646,Z3791,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R u27 Z1363 27) u28 28) u59 59),Z2667,Z3858⟩,⟨Z502,Z1651,(R u121 Z2935 121),(R Z3988 u32 32)⟩,⟨Z922,(R u101 Z1896 101),Z3305,Z4096⟩,⟨(R u85 Z1109 85),(R u48 (R u42 Z2342 42) 48),Z3642,(R u85 Z1109 85)⟩⟩,⟨⟨Z141,Z1470,Z2791,Z3886⟩,⟨Z647,(R u42 Z1723 42),(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64),(R Z4013 u62 62)⟩,⟨Z969,(R u37 Z1959 37),Z3339,Z4142⟩,⟨(R u85 Z1169 85),Z2511,Z3712,(R u85 Z1169 85)⟩⟩,⟨⟨Z291,Z1537,Z2838,Z3944⟩,⟨(R Z775 u75 75),Z1801,(R u121 Z3137 121),Z4033⟩,⟨Z1027,(R u48 Z2019 48),Z3500,(R Z4158 u62 62)⟩,⟨Z1217,Z2600,Z3763,Z1217⟩⟩,⟨⟨Z405,Z1582,(R Z2885 u64 64),(R (R Z3966 u15 15) u32 32)⟩,⟨(R u21 (R u1 Z847 1) 21),Z1857,(R (R Z3237 u47 47) u59 59),(R Z4071 u32 32)⟩,⟨(R u85 Z1073 85),(R (R (R u42 (R Z2140 u41 41) 42) u44 44) u58 58),Z3574,(R u85 Z1073 85)⟩,⟨(R u121 Z1280 121),Z2651,Z3814,(R u121 Z1280 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z1311 u28 28) u58 58),Z2656,Z3825⟩,⟨Z459,Z1595,Z2895,(R Z3975 u15 15)⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z1869 u116 116),Z3260,(R Z4076 u32 32)⟩,⟨(R u21 Z1080 21),Z2276,Z3589,(R u21 Z1080 21)⟩⟩,⟨⟨(R u65 Z67 65),Z1435,(R u37 (R u21 Z2719 21) 37),Z3864⟩,⟨(R u76 Z607 76),Z1656,(R u121 Z2942 121),Z4002⟩,⟨Z927,(R u37 Z1910 37),(R Z3315 u112 112),Z4101⟩,⟨(R u21 Z1131 21),Z2424,Z3654,(R u21 Z1131 21)⟩⟩,⟨⟨(R (R Z165 u3 3) u12 12),(R u85 Z1493 85),Z2802,(R Z3903 u32 32)⟩,⟨Z671,Z1735,(R (R Z3099 u116 116) u122 122),(R Z4019 u32 32)⟩,⟨Z989,(R u101 Z1986 101),Z3399,Z4147⟩,⟨Z1188,Z2557,Z3719,Z1188⟩⟩,⟨⟨Z334,Z1542,Z2850,Z3954⟩,⟨(R u76 Z804 76),Z1821,Z3199,Z4042⟩,⟨(R Z1041 u116 116),Z2030,Z3517,(R Z4163 u62 62)⟩,⟨Z1225,Z2636,Z3776,Z1225⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z1336 u122 122),Z2660,Z3830⟩,⟨(R (R Z480 u9 9) u12 12),Z1634,(R Z2908 u116 116),(R (R Z3979 u15 15) u62 62)⟩,⟨Z897,(R u37 (R Z1888 u5 5) 37),Z3292,Z4087⟩,⟨(R u21 Z1084 21),(R u101 Z2307 101),Z3603,(R u21 Z1084 21)⟩⟩,⟨⟨(R u65 Z71 65),(R u76 Z1439 76),(R u101 (R u85 Z2745 85) 101),Z3875⟩,⟨(R u76 (R Z614 u75 75) 76),(R u37 (R u1 Z1672 1) 37),(R u121 Z3027 121),Z4006⟩,⟨Z934,(R u101 Z1933 101),Z3321,Z4108⟩,⟨(R u85 Z1156 85),(R (R u48 (R (R Z2456 u44 44) u47 47) 48) u64 64),Z3665,(R u85 Z1156 85)⟩⟩,⟨⟨Z177,(R (R Z1526 u32 32) u62 62),Z2814,Z3913⟩,⟨Z719,(R Z1763 u106 106),(R (R Z3104 u116 116) u122 122),Z4026⟩,⟨(R Z1010 u28 28),(R u101 Z1997 101),Z3470,Z4151⟩,⟨Z1195,(R Z2567 u58 58),Z3735,Z1195⟩⟩,⟨⟨(R Z349 u69 69),Z1546,Z2859,Z3958⟩,⟨Z811,(R Z1839 u44 44),(R Z3209 u122 122),Z4046⟩,⟨(R u21 Z1053 21),Z2049,Z3525,(R Z4167 u62 62)⟩,⟨Z1231,(R Z2643 u116 116),Z3784,Z1231⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z1340 u122 122),Z2664,Z3840⟩,⟨(R u76 Z496 76),Z1646,(R u57 Z2925 57),Z3983⟩,⟨Z906,(R u101 Z1892 101),Z3299,Z4092⟩,⟨(R u85 Z1106 85),(R u48 (R u42 Z2330 42) 48),Z3620,(R u85 Z1106 85)⟩⟩,⟨⟨(R u65 Z127 65),(R u21 Z1452 21),(R Z2777 u62 62),Z3883⟩,⟨Z618,(R u101 (R u65 Z1703 65) 101),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64),Z4010⟩,⟨(R u27 Z945 27),(R u101 Z1939 101),Z3328,(R Z4112 u62 62)⟩,⟨(R u85 Z1166 85),(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3696,(R u85 Z1166 85)⟩⟩,⟨⟨(R u76 Z185 76),Z1532,Z2829,Z3941⟩,⟨(R Z771 u75 75),(R u43 Z1782 43),(R u57 Z3124 57),Z4030⟩,⟨(R Z1015 u28 28),Z2011,Z3475,Z4155⟩,⟨Z1214,(R Z2592 u122 122),Z3760,Z1214⟩⟩,⟨⟨Z401,(R u27 Z1566 27),(R Z2880 u64 64),(R Z3962 u15 15)⟩,⟨Z830,Z1845,(R (R (R Z3232 u47 47) u59 59) u64 64),(R Z4065 u32 32)⟩,⟨(R u85 Z1064 85),(R (R Z2112 u106 106) u107 107),Z3569,(R u85 Z1064 85)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z2648,Z3792,(R u57 (R u27 Z1248 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1431,Z2670,Z3859⟩,⟨(R u76 Z602 76),Z1652,(R u121 Z2936 121),Z3989⟩,⟨Z923,(R u101 Z1901 101),Z3308,Z4097⟩,⟨(R u85 Z1110 85),Z2365,Z3645,(R u85 Z1110 85)⟩⟩,⟨⟨Z154,(R u85 Z1475 85),Z2793,Z3898⟩,⟨Z648,(R u42 Z1726 42),Z3084,(R Z4014 u62 62)⟩,⟨Z972,(R u37 Z1970 37),Z3341,Z4143⟩,⟨(R u85 Z1170 85),(R u121 Z2516 121),Z3713,(R u85 Z1170 85)⟩⟩,⟨⟨Z293,Z1538,Z2839,(R Z3946 u32 32)⟩,⟨(R Z776 u75 75),(R Z1813 u107 107),(R u121 Z3138 121),(R Z4035 u32 32)⟩,⟨(R Z1037 u116 116),(R u48 Z2022 48),Z3508,(R Z4159 u62 62)⟩,⟨Z1219,(R Z2615 u59 59),Z3769,Z1219⟩⟩,⟨⟨(R u65 Z437 65),Z1583,Z2887,(R Z3968 u15 15)⟩,⟨(R u21 (R u1 Z849 1) 21),Z1859,Z3245,(R Z4072 u32 32)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58),Z3575,(R u85 (R Z1075 u69 69) 85)⟩,⟨(R Z1282 u91 91),Z2652,Z3816,(R Z1282 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z1312 u28 28) u58 58),Z2657,Z3826⟩,⟨(R u42 Z477 42),Z1599,Z2900,(R Z3976 u15 15)⟩,⟨Z883,(R Z1870 u116 116),Z3261,(R (R Z4077 u32 32) u62 62)⟩,⟨(R u21 Z1081 21),(R u37 Z2284 37),Z3598,(R u21 Z1081 21)⟩⟩,⟨⟨(R u65 Z68 65),(R u76 Z1436 76),(R u37 (R u21 Z2720 21) 37),Z3866⟩,⟨(R u76 Z610 76),Z1657,(R u121 Z2943 121),Z4003⟩,⟨Z929,(R u37 Z1911 37),Z3317,Z4102⟩,⟨(R u21 Z1133 21),Z2428,Z3656,(R u21 Z1133 21)⟩⟩,⟨⟨(R u76 Z172 76),Z1496,Z2803,Z3904⟩,⟨Z683,Z1750,(R (R Z3100 u116 116) u122 122),Z4020⟩,⟨Z990,(R u101 Z1987 101),Z3412,Z4148⟩,⟨Z1189,(R Z2562 u58 58),Z3721,Z1189⟩⟩,⟨⟨Z343,Z1543,Z2851,Z3955⟩,⟨Z806,Z1822,(R Z3205 u122 122),Z4043⟩,⟨(R u21 Z1045 21),(R u48 Z2031 48),Z3519,Z4164⟩,⟨Z1226,Z2639,Z3780,Z1226⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1337 u122 122),Z2661,Z3832⟩,⟨(R u76 Z486 76),Z1639,(R Z2910 u116 116),(R Z3980 u15 15)⟩,⟨Z898,(R u101 Z1889 101),Z3294,Z4088⟩,⟨(R u21 Z1085 21),(R u101 Z2317 101),Z3604,(R u21 Z1085 21)⟩⟩,⟨⟨(R u65 Z117 65),(R u76 Z1440 76),(R u101 (R u85 Z2746 85) 101),Z3880⟩,⟨(R u76 (R Z615 u75 75) 76),(R u37 (R u1 Z1678 1) 37),(R u121 Z3036 121),Z4007⟩,⟨Z936,(R u101 Z1936 101),Z3322,Z4109⟩,⟨(R u85 Z1157 85),(R u48 (R (R Z2457 u44 44) u47 47) 48),Z3668,(R u85 Z1157 85)⟩⟩,⟨⟨(R u76 Z181 76),Z1527,Z2815,Z3915⟩,⟨Z720,Z1765,Z3105,Z4027⟩,⟨(R Z1011 u28 28),(R u101 Z1998 101),Z3471,(R Z4152 u62 62)⟩,⟨Z1198,(R (R Z2588 u116 116) u122 122),Z3756,Z1198⟩⟩,⟨⟨Z353,Z1547,Z2863,(R Z3959 u62 62)⟩,⟨(R u76 Z814 76),(R Z1842 u44 44),(R Z3210 u122 122),Z4047⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2056,Z3563,(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1235,(R Z2644 u116 116),Z3786,Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u27 (R u11 Z1355 11) 27),Z2665,Z3841⟩,⟨(R u76 Z497 76),Z1647,(R u57 Z2927 57),Z3984⟩,⟨Z908,(R u101 Z1894 101),Z3301,Z4094⟩,⟨(R u85 Z1107 85),(R u48 Z2333 48),Z3632,(R u85 Z1107 85)⟩⟩,⟨⟨(R u65 Z130 65),(R u21 Z1456 21),(R Z2778 u62 62),Z3884⟩,⟨(R (R (R Z640 u5 5) u9 9) u15 15),(R u101 (R u65 Z1704 65) 101),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4011⟩,⟨(R Z959 u3 3),(R u101 Z1941 101),Z3331,Z4113⟩,⟨(R u85 Z1167 85),Z2488,Z3707,(R u85 Z1167 85)⟩⟩,⟨⟨(R u76 Z187 76),Z1533,Z2830,Z3942⟩,⟨(R Z772 u75 75),(R Z1788 u3 3),(R Z3129 u62 62),Z4031⟩,⟨Z1016,(R u48 Z2016 48),Z3488,Z4156⟩,⟨Z1215,(R (R Z2593 u116 116) u122 122),Z3761,Z1215⟩⟩,⟨⟨Z402,(R u27 Z1571 27),Z2882,(R Z3963 u15 15)⟩,⟨(R u21 (R u1 Z836 1) 21),Z1846,(R (R (R Z3234 u47 47) u59 59) u64 64),(R Z4066 u32 32)⟩,⟨(R u85 Z1068 85),(R u42 Z2135 42),Z3570,(R u85 Z1068 85)⟩,⟨(R u121 Z1268 121),Z2649,Z3793,(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u76 Z1432 76),Z2700,Z3861⟩,⟨(R u76 Z604 76),Z1653,(R u121 Z2938 121),Z3993⟩,⟨Z924,(R u101 (R Z1904 u69 69) 101),(R Z3311 u112 112),Z4098⟩,⟨(R u85 Z1111 85),Z2375,Z3651,(R u85 Z1111 85)⟩⟩,⟨⟨Z157,(R u85 Z1484 85),Z2794,Z3899⟩,⟨Z650,(R u42 Z1727 42),Z3085,Z4015⟩,⟨Z981,(R u37 Z1971 37),Z3351,Z4144⟩,⟨(R u85 Z1171 85),Z2541,Z3715,(R u85 Z1171 85)⟩⟩,⟨⟨(R Z296 u69 69),Z1539,Z2841,Z3948⟩,⟨Z777,(R Z1817 u107 107),(R u121 Z3144 121),Z4036⟩,⟨(R Z1038 u116 116),(R u48 Z2025 48),Z3509,Z4160⟩,⟨Z1221,(R Z2616 u59 59),Z3773,Z1221⟩⟩,⟨⟨(R u65 Z449 65),Z1587,Z2889,(R Z3969 u15 15)⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1865 u116 116),Z3246,(R Z4073 u32 32)⟩,⟨Z1076,(R (R (R (R u43 (R Z2191 u41 41) 43) u44 44) u47 47) u59 59),Z3577,Z1076⟩,⟨Z1288,Z2653,Z3817,Z1288⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
