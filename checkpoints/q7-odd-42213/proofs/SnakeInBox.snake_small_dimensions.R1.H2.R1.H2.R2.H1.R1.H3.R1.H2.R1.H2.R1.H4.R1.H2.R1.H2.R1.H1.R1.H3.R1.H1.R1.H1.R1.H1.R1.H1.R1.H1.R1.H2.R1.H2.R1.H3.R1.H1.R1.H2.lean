import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s2724523 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3490077) (lf 286725) (lf 286725)) (node (lf 88521357631633) (lf 17046683715) (lf 88521357631633) (lf 88521357631633)) (lf 139101174472877) (lf 139103322218653)) (node (node (lf 1384585) (lf 3227993) (lf 1384585) (lf 1384585)) (lf 100617059360903) (lf 141300197728441) (lf 8634112179769926238370)) (node (node (lf 1286293) (lf 13087408144) (lf 1286293) (lf 1286293)) (lf 7449600047) (lf 1053962173398220994) (lf 16040714415)) (node (node (lf 981886983952629915) (lf 17046683683) (lf 981886983952629915) (lf 981886983952629915)) (lf 11437260579116744491030) (lf 14430134419) (lf 1153060609606910140))) (node (node (node (lf 2483200005) (lf 3162411) (lf 2483200005) (lf 2483200005)) (node (lf 123708011454609) (lf 139653010145376) (lf 123708011454609) (lf 123708011454609)) (lf 35738356211759) (lf 69825364418591)) (node (node (lf 17043571204103) (lf 3457381) (lf 17043571204103) (lf 17043571204103)) (lf 97318121824421) (lf 1630403) (lf 13208337187768711561254)) (node (node (lf 10671546515) (lf 117658213859356) (lf 10671546515) (lf 10671546515)) (lf 35737416572945) (lf 14832738445) (lf 140753461969072)) (node (node (lf 121508719763613) (lf 100067638165556) (lf 121508719763613) (lf 121508719763613)) (lf 12416639145) (lf 12617996333166656798742) (lf 1153061708313116862))) (node (node (node (lf 4764852231) (lf 3506487) (lf 4764852231) (lf 4764852231)) (node (lf 55528088969221) (lf 17047576702) (lf 55528088969221) (lf 55528088969221)) (lf 106115691372703) (lf 140202699579551)) (node (node (lf 927837191354310790) (lf 3342703) (lf 927837191354310790) (lf 927837191354310790)) (lf 385069) (lf 12027664488512300269574) (lf 893035)) (node (node (lf 7896026205551422750854) (lf 123155906297886) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 7084346957107568115856) (lf 14966972559) (lf 8121024600)) (node (node (lf 88521357582479) (lf 123157516910646) (lf 88521357582479) (lf 88521357582479)) (lf 94905178124558541550665754) (lf 104576584825608357357961242) (lf 141304224555201))) (node (node (node (lf 22541129293829) (lf 3162439) (lf 22541129293829) (lf 22541129293829)) (lf 8412526040113556504708) (lf 11806208975238779502624) (lf 12986944728738332016672)) (node (node (lf 10403111059) (lf 3539325) (lf 10403111059) (lf 10403111059)) (lf 11879686309) (lf 114362498449544) (lf 16980484301)) (node (node (lf 101165808386184) (lf 1335363) (lf 101165808386184) (lf 101165808386184)) (lf 1387137825643986964) (lf 15101206733) (lf 17114833147)) (node (node (lf 8191210140627843104918) (lf 136352327729216) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 35738221912093) (lf 53332555702301) (lf 3449251)))) (node (node (node (node (lf 1106053) (lf 3490079) (lf 1106053) (lf 1106053)) (node (lf 12953329823) (lf 126458199326806) (lf 12953329823) (lf 12953329823)) (lf 139100905971869) (lf 139103053652125)) (node (node (lf 86321394720901) (lf 3490139) (lf 86321394720901) (lf 86321394720901)) (lf 6715398561535624495238) (lf 141300197695665) (lf 13134568226422340206628)) (node (node (lf 10537312389) (lf 136349106503696) (lf 10537312389) (lf 10537312389)) (lf 16040468655) (lf 7315529805) (lf 9372022478413690945710)) (node (node (lf 18143888236565) (lf 105564391079976) (lf 18143888236565) (lf 18143888236565)) (lf 855785096552530086) (lf 14765670548) (lf 2089087))) (node (node (node (lf 11074084997) (lf 3326251) (lf 11074084997) (lf 11074084997)) (node (lf 319523) (lf 138553766936676) (lf 319523) (lf 319523)) (lf 69823350956079) (lf 123710025195679)) (node (node (lf 9961593105863934074886) (lf 3424615) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 97318121824393) (lf 1459208065340948484) (lf 130857387704486)) (node (node (lf 12282224791) (lf 136349911810076) (lf 12282224791) (lf 12282224791)) (lf 106114751783057) (lf 7449747535) (lf 1007667)) (node (node (lf 8117414157133615939724) (lf 117659824472116) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 12953526453) (lf 122060220809366) (lf 141304359002337))) (node (node (node (lf 10134560903) (lf 3350935) (lf 10134560903) (lf 10134560903)) (lf 99517413531813) (lf 140200686117023) (lf 9371954918371161194654)) (node (node (lf 114910844690577) (lf 3506547) (lf 114910844690577) (lf 114910844690577)) (lf 1532077) (lf 15503909063) (lf 1941739)) (node (node (lf 10805764233) (lf 136350046027806) (lf 10805764233) (lf 10805764233)) (lf 3557187603) (lf 53331750412305) (lf 8121024600)) (node (node (lf 122608365609119) (lf 15772074038) (lf 122608365609119) (lf 122608365609119)) (lf 16845873339) (lf 14832853147) (lf 9482770506747171569856))) (node (node (node (lf 11342520455) (lf 3293515) (lf 11342520455) (lf 11342520455)) (lf 56628540153895) (lf 1441187619047604256) (lf 123710025113761)) (node (node (lf 7748434236364146507923) (lf 3441023) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12684992677) (lf 745549) (lf 139104127590573)) (node (node (lf 50029859676187) (lf 15033172003) (lf 50029859676187) (lf 50029859676187)) (lf 103915996881045) (lf 15101206673) (lf 17114816699)) (node (node (lf 1318945) (lf 14362894422) (lf 1318945) (lf 1318945)) (lf 68723570810925) (lf 12839492372788972978204) (lf 3178761)))) (node (node (node (node (lf 1204359) (lf 3227941) (lf 1204359) (lf 1204359)) (node (lf 10805813393) (lf 138552827412566) (lf 10805813393) (lf 10805813393)) (lf 9298023808194401697948) (lf 69825498701915)) (node (node (lf 112710479126669) (lf 3375457) (lf 112710479126669) (lf 112710479126669)) (lf 8486322024707295297670) (lf 9445602264933327044768) (lf 129757741859012)) (node (node (lf 30238650327059) (lf 10469269532) (lf 30238650327059) (lf 30238650327059)) (lf 12819226767) (lf 14027432133) (lf 17248936145)) (node (node (lf 51131384569883) (lf 123156577386536) (lf 51131384569883) (lf 51131384569883)) (lf 855784546461073558) (lf 1761367) (lf 1720444884026638398))) (node (node (node (lf 11074183301) (lf 3424565) (lf 11074183301) (lf 11074183301)) (node (lf 1368227) (lf 136354877866086) (lf 1368227) (lf 1368227)) (lf 69823216705567) (lf 140202833862863)) (node (node (lf 113810124972175) (lf 3178857) (lf 113810124972175) (lf 113810124972175)) (lf 101716168319113) (lf 1876165) (lf 66527500755045)) (node (node (lf 14429905047) (lf 10940039198) (lf 14429905047) (lf 14429905047)) (lf 97318390276241) (lf 7449731087) (lf 2056419)) (node (node (lf 34636696870935) (lf 15772057652) (lf 34636696870935) (lf 34636696870935)) (lf 16711622837) (lf 66526963769431) (lf 17249067233))) (node (node (node (lf 11208351879) (lf 3506497) (lf 11208351879) (lf 11208351879)) (lf 125906229469349) (lf 105015642808479) (lf 1843297)) (node (node (lf 7674638256168252850316) (lf 3187075) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1925295) (lf 118211393151111) (lf 1941613)) (node (node (lf 12416458901) (lf 11275624488) (lf 12416458901) (lf 12416458901)) (lf 12550840499) (lf 1712335) (lf 17181909176)) (node (node (lf 105014032031887) (lf 12885450816) (lf 105014032031887) (lf 105014032031887)) (lf 1548349) (lf 14698569883) (lf 3227907))) (node (node (node (lf 92918464454789) (lf 3227987) (lf 92918464454789) (lf 92918464454789)) (lf 88858040197222780681601030) (lf 106115691421857) (lf 1153045214564942032)) (node (node (lf 1243008891726479364) (lf 85771570872336) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 15906349229) (lf 1679555) (lf 69826438291503)) (node (node (lf 102815008792731) (lf 15435874339) (lf 102815008792731) (lf 102815008792731)) (lf 846776247694688404) (lf 6107619411) (lf 1711436586065690716)) (node (node (lf 35736342749201) (lf 15302418532) (lf 35736342749201) (lf 35736342749201)) (lf 139101174472891) (lf 16980353243) (lf 3195157)))) (node (node (node (node (lf 1597587) (lf 3408169) (lf 1597587) (lf 1597587)) (node (lf 123708011454621) (lf 15033262176) (lf 123708011454621) (lf 123708011454621)) (lf 1564735) (lf 69825498701903)) (node (node (lf 918828891648401540) (lf 3539297) (lf 918828891648401540) (lf 918828891648401540)) (lf 10920688686960707141640) (lf 581699) (lf 1892455)) (node (node (lf 47832447049751) (lf 100066027552796) (lf 47832447049751) (lf 47832447049751)) (lf 1450033) (lf 14832738501) (lf 140753462198480)) (node (node (lf 85837127663781805736280076) (lf 15771959336) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 136901614297269) (lf 47834326425623) (lf 140203773386943))) (node (node (node (lf 1105927) (lf 3359031) (lf 1105927) (lf 1105927)) (node (lf 29140078370853) (lf 16644923512) (lf 29140078370853) (lf 29140078370853)) (lf 106115691405495) (lf 122610245099679)) (node (node (lf 783713206245908614) (lf 3162479) (lf 783713206245908614) (lf 783713206245908614)) (lf 792726454291169416) (lf 13758931077) (lf 1621361843598311524)) (node (node (lf 100615985488007) (lf 105563719991326) (lf 100615985488007) (lf 100615985488007)) (lf 11879686289) (lf 14966972615) (lf 1859763)) (node (node (lf 86441664369572614550765582) (lf 105565330604086) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 16711622825) (lf 1794139) (lf 141304224751841))) (node (node (node (lf 13356032135) (lf 3227973) (lf 13356032135) (lf 13356032135)) (lf 6641602578041397330052) (lf 9371810785588751548590) (lf 53332555800609)) (node (node (lf 1543675923) (lf 3416479) (lf 1543675923) (lf 1543675923)) (lf 4094042157) (lf 14027382981) (lf 13429788191944845393964)) (node (node (lf 87970997764232) (lf 12215148598) (lf 87970997764232) (lf 87970997764232)) (lf 12550824083) (lf 14027448465) (lf 8389615675)) (node (node (lf 122608365592727) (lf 125357211287616) (lf 122608365592727) (lf 122608365592727)) (lf 68723570860061) (lf 68725987057755) (lf 3318163))) (node (node (node (lf 11342520453) (lf 3490135) (lf 11342520453) (lf 11342520453)) (lf 127005338443943) (lf 106115691323553) (lf 1153045214430625952)) (node (node (lf 10537312403) (lf 92368640737296) (lf 10537312403) (lf 10537312403)) (lf 4228259887) (lf 1794255) (lf 16040911055)) (node (node (lf 120407194820755) (lf 16643981347) (lf 120407194820755) (lf 120407194820755)) (lf 1396149973036711974) (lf 1761491) (lf 141304224653533)) (node (node (lf 53328528777233) (lf 16643981379) (lf 53328528777233) (lf 53328528777233)) (lf 106115557138605) (lf 16980386013) (lf 3293463))))) (node (node (node (node (node (lf 286727) (lf 3522845) (lf 286727) (lf 286727)) (node (lf 106113677910173) (lf 17047249022) (lf 106113677910173) (lf 106113677910173)) (lf 139101174472861) (lf 16980353229)) (node (node (lf 1155085) (lf 3277145) (lf 1155085) (lf 1155085)) (lf 127005875364007) (lf 106115557105825) (lf 1876069)) (node (node (lf 12147925125) (lf 117657408552976) (lf 12147925125) (lf 12147925125)) (lf 7449468943) (lf 1679437) (lf 140203773452495)) (node (node (lf 981886983818403986) (lf 17046986878) (lf 981886983818403986) (lf 981886983818403986)) (lf 105015777091751) (lf 14698569875) (lf 1153060609606779068))) (node (node (node (lf 4630683653) (lf 3195179) (lf 4630683653) (lf 4630683653)) (node (lf 8265006124671624773776) (lf 126459138850916) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 35738356211743) (lf 69825364353055)) (node (node (lf 25840603766799) (lf 3539301) (lf 25840603766799) (lf 25840603766799)) (lf 101716168335525) (lf 1728707) (lf 13208364209366475784230)) (node (node (lf 12282159251) (lf 123155772080156) (lf 12282159251) (lf 12282159251)) (lf 11215908654132681342992) (lf 15906480269) (lf 140753327751344)) (node (node (lf 6936696433977169445004) (lf 105565196386356) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 136901614297257) (lf 12617996332616565440534) (lf 1148555359906676926))) (node (node (node (lf 2617434119) (lf 3522871) (lf 2617434119) (lf 2617434119)) (node (lf 55528894341157) (lf 138555109113976) (lf 55528894341157) (lf 55528894341157)) (lf 140200686117047) (lf 140202699514015)) (node (node (lf 44531361882121) (lf 3482023) (lf 44531361882121) (lf 44531361882121)) (lf 10994736881380318609442) (lf 14430101703) (lf 909419)) (node (node (lf 10805764245) (lf 125354929586206) (lf 10805764245) (lf 10805764245)) (lf 1466419) (lf 16040714383) (lf 991336)) (node (node (lf 105014166282391) (lf 125356540198966) (lf 105014166282391) (lf 105014166282391)) (lf 12819341499) (lf 14967087323) (lf 17249018081))) (node (node (node (lf 1188959098322862084) (lf 3162443) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 1368103) (lf 1441187619047702576) (lf 12986944727638820388896)) (node (node (lf 12013723795) (lf 3359103) (lf 12013723795) (lf 12013723795)) (lf 12685025453) (lf 13289160840) (lf 16980484269)) (node (node (lf 1269787) (lf 1597603) (lf 1269787) (lf 1269787)) (lf 11363464594523139899412) (lf 123709085556881) (lf 16980599003)) (node (node (lf 8191210140627843104910) (lf 138551351017536) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 68723839311917) (lf 68725987057693) (lf 3514795)))) (node (node (node (node (lf 1204357) (lf 3522847) (lf 1204357) (lf 1204357)) (node (lf 15100813471) (lf 14362173526) (lf 15100813471) (lf 15100813471)) (lf 139100905906333) (lf 9298167940976811278492)) (node (node (lf 95117487743109) (lf 3178845) (lf 95117487743109) (lf 95117487743109)) (lf 8486322024707362447522) (lf 9445602264933595545776) (lf 107598382910851810972958756)) (node (node (lf 12147990677) (lf 138548129792016) (lf 12147990677) (lf 12147990677)) (lf 12819226791) (lf 5436448781) (lf 17248936173)) (node (node (lf 51129505521691) (lf 11274838056) (lf 51129505521691) (lf 51129505521691)) (lf 855785096552530070) (lf 14094467220) (lf 1720444884832075870))) (node (node (node (lf 13221568645) (lf 3178801) (lf 13221568645) (lf 13221568645)) (node (lf 417827) (lf 139653278580836) (lf 417827) (lf 417827)) (lf 69823350956063) (lf 123710025162959)) (node (node (lf 87420906365063) (lf 3457383) (lf 87420906365063) (lf 87420906365063)) (lf 101716168335497) (lf 1679557) (lf 127008761233574)) (node (node (lf 14429708439) (lf 138548935098396) (lf 14429708439) (lf 14429708439)) (lf 12953460911) (lf 6375989319) (lf 811059)) (node (node (lf 8117414155484147122316) (lf 123157382692916) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 136902151184565) (lf 118211594469526) (lf 141304359002305))) (node (node (node (lf 11208302727) (lf 3375425) (lf 11208302727) (lf 11208302727)) (lf 95119098552453) (lf 105015911309471) (lf 9371954918371161129118)) (node (node (lf 6493974569610265067656) (lf 3539315) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1925293) (lf 14430036103) (lf 1958123)) (node (node (lf 12416458903) (lf 138549069316126) (lf 12416458903) (lf 12416458903)) (lf 3959873587) (lf 53331750395921) (lf 2097401)) (node (node (lf 87421577519247) (lf 136351656640566) (lf 87421577519247) (lf 87421577519247)) (lf 12819325083) (lf 14967070931) (lf 3162371))) (node (node (node (lf 1122439) (lf 3342667) (lf 1122439) (lf 1122439)) (lf 56627600613383) (lf 1441187618913386528) (lf 141302345474257)) (node (node (lf 1220629) (lf 3473791) (lf 1220629) (lf 1220629)) (lf 11611185293) (lf 745551) (lf 9298226494919463764140)) (node (node (lf 10404369013426366930962) (lf 15033720928) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 846777897163571364) (lf 1712273) (lf 16846119099)) (node (node (lf 18144022470673) (lf 15033172035) (lf 18144022470673) (lf 18144022470673)) (lf 68723570810909) (lf 15101305051) (lf 3326221)))) (node (node (node (node (lf 1335431) (lf 3211559) (lf 1335431) (lf 1335431)) (node (lf 12953329821) (lf 139652339056726) (lf 12953329821) (lf 12953329821)) (lf 9298023808194401632412) (lf 53332690001999)) (node (node (lf 112711552868493) (lf 3408225) (lf 112711552868493) (lf 112711552868493)) (lf 1384489) (lf 9445602263833815416992) (lf 129757741858980)) (node (node (lf 47832446984211) (lf 10940022812) (lf 47832446984211) (lf 47832446984211)) (lf 16040583343) (lf 14832771277) (lf 17248936113)) (node (node (lf 51129505521685) (lf 125355600674856) (lf 51129505521685) (lf 51129505521685)) (lf 106115288719541) (lf 48934106587159) (lf 14093884496544365527102))) (node (node (node (lf 13221666949) (lf 3473717) (lf 13221666949) (lf 13221666949)) (node (lf 1466531) (lf 138553901154406) (lf 1466531) (lf 1466531)) (lf 69823216672815) (lf 123710025097375)) (node (node (lf 113811198713999) (lf 3260777) (lf 113811198713999) (lf 113811198713999)) (lf 101716705222793) (lf 1613957) (lf 57731273498665)) (node (node (lf 100615985488019) (lf 92369580261406) (lf 100615985488019) (lf 100615985488019)) (lf 11879686313) (lf 14027448519) (lf 2056403)) (node (node (lf 86441664234464075638292494) (lf 136351522422836) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 12953526441) (lf 189122443157590) (lf 17249067201))) (node (node (node (lf 13355835527) (lf 3522881) (lf 13355835527) (lf 13355835527)) (lf 125905424130181) (lf 140200551833775) (lf 53332690051161)) (node (node (lf 7674638256168252850312) (lf 3219847) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1532067) (lf 127007486173319) (lf 68726792429645)) (node (node (lf 12416360585) (lf 12080021539) (lf 12416360585) (lf 12416360585)) (lf 12148170899) (lf 14027448465) (lf 2056315)) (node (node (lf 122606218076303) (lf 13087801408) (lf 122606218076303) (lf 122606218076303)) (lf 35738222026805) (lf 16846119067) (lf 3252619))) (node (node (node (lf 9731907717) (lf 3359063) (lf 9731907717) (lf 9731907717)) (lf 88859811084653856798556166) (lf 106115691389105) (lf 1013431976714698912)) (node (node (lf 10537312403) (lf 86871082516496) (lf 10537312403) (lf 10537312403)) (lf 15906218125) (lf 1794253) (lf 13503516619794991923246)) (node (node (lf 120407194837147) (lf 15436374118) (lf 120407194837147) (lf 120407194837147)) (lf 846777897163456660) (lf 5839151123) (lf 1711436586065690684)) (node (node (lf 53328528793617) (lf 15435874371) (lf 53328528793617) (lf 53328528793617)) (lf 103916399665309) (lf 14832853149) (lf 3277077)))) (node (node (node (node (lf 873787397950718084) (lf 3424553) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12953329809) (lf 15772418144) (lf 12953329809) (lf 12953329809)) (lf 35738356244535) (lf 69825498701855)) (node (node (lf 918828892453732493) (lf 3375461) (lf 918828892453732493) (lf 918828892453732493)) (lf 10920940892388331929636) (lf 680003) (lf 61029942616103)) (node (node (lf 47832446984199) (lf 105563585773596) (lf 47832446984199) (lf 47832446984199)) (lf 35737416622121) (lf 15906480325) (lf 140753462198448)) (node (node (lf 121506840682651) (lf 136350717116456) (lf 121506840682651) (lf 121506840682651)) (lf 106115288719529) (lf 12617996333166656897094) (lf 1153061709118554334))) (node (node (node (lf 1543577607) (lf 3408183) (lf 1543577607) (lf 1543577607)) (node (lf 55528357437477) (lf 16912449643) (lf 55528357437477) (lf 55528357437477)) (lf 106115691405471) (lf 140202699612319)) (node (node (lf 927828394321764486) (lf 3211631) (lf 927828394321764486) (lf 927828394321764486)) (lf 828755251310133384) (lf 15369543813) (lf 1621361843598311464)) (node (node (lf 118208171532423) (lf 10603749406) (lf 118208171532423) (lf 118208171532423)) (lf 12953460905) (lf 16040714439) (lf 1728691)) (node (node (lf 88521357615255) (lf 12214362166) (lf 88521357615255) (lf 88521357615255)) (lf 9150449853405433594024) (lf 6376104027) (lf 141304224751809))) (node (node (node (lf 7305658333200028598407) (lf 3260741) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8412526040113757855906) (lf 9371810785588751483038) (lf 12986944728738600517712)) (node (node (lf 1812111379) (lf 3441021) (lf 1812111379) (lf 1812111379)) (lf 7315267629) (lf 13356277897) (lf 16980484325)) (node (node (lf 101165808402580) (lf 12885426211) (lf 101165808402580) (lf 101165808402580)) (lf 1482805) (lf 15101206733) (lf 8523833435)) (node (node (lf 122608365592719) (lf 126456722931776) (lf 122608365592719) (lf 122608365592719)) (lf 35738221977645) (lf 53332555816989) (lf 3326211))) (node (node (node (lf 11342585993) (lf 3539287) (lf 11342585993) (lf 11342585993)) (lf 100616656707719) (lf 141300197744801) (lf 1859683)) (node (node (lf 12147925139) (lf 98965710602256) (lf 12147925139) (lf 12147925139)) (lf 7449485359) (lf 1925327) (lf 16040911023)) (node (node (lf 120409073901723) (lf 16644333688) (lf 120409073901723) (lf 120409073901723)) (lf 1396149973036711958) (lf 1794259) (lf 141304224522429)) (node (node (lf 53330676293661) (lf 16644595832) (lf 53330676293661) (lf 53330676293661)) (lf 106115557138589) (lf 15101304989) (lf 3162395))))) (node (node (node (node (node (lf 286739) (lf 3359007) (lf 286739) (lf 286739)) (node (lf 123705863954589) (lf 123159664394326) (lf 123705863954589) (lf 123705863954589)) (lf 103915996946589) (lf 14832738461)) (node (node (lf 42333143965709) (lf 3293529) (lf 42333143965709) (lf 42333143965709)) (lf 127005338427527) (lf 141300197728417) (lf 59930430971941)) (node (node (lf 1220741) (lf 123154966773776) (lf 1220741) (lf 1220741)) (lf 11879702695) (lf 5436448837) (lf 140203773452463)) (node (node (lf 981886983952621714) (lf 98967321215016) (lf 981886983952621714) (lf 981886983952621714)) (lf 105015777091735) (lf 14832672917) (lf 1139548160517701820))) (node (node (node (lf 9463472261) (lf 3244331) (lf 9463472261) (lf 9463472261)) (node (lf 1335331) (lf 15772450916) (lf 1335331) (lf 1335331)) (lf 69823350956087) (lf 123710025195735)) (node (node (lf 43432789811215) (lf 3359079) (lf 43432789811215) (lf 43432789811215)) (lf 92919941079177) (lf 1859779) (lf 131407143297191)) (node (node (lf 14429642899) (lf 125354795368476) (lf 14429642899) (lf 14429642899)) (lf 106114751783081) (lf 1695823) (lf 1007715)) (node (node (lf 8117288054694580748428) (lf 12080144436) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 16711622839) (lf 122609976533143) (lf 141304359002361))) (node (node (node (lf 4764917767) (lf 3359035) (lf 4764917767) (lf 4764917767)) (node (lf 55528894275589) (lf 139654620758136) (lf 55528894275589) (lf 55528894275589)) (lf 106115691307167) (lf 9371954918371161194702)) (node (node (lf 26940249612297) (lf 3359091) (lf 26940249612297) (lf 26940249612297)) (lf 1433773) (lf 15503843527) (lf 876643)) (node (node (lf 10134659209) (lf 126454441230366) (lf 10134659209) (lf 10134659209)) (lf 3691421747) (lf 8781650092566125265038) (lf 991320)) (node (node (lf 122606352326807) (lf 126456051843126) (lf 122606352326807) (lf 122606352326807)) (lf 12685107379) (lf 14832853203) (lf 17249018049))) (node (node (node (lf 9731907719) (lf 3195211) (lf 9731907719) (lf 9731907719)) (lf 30239724216359) (lf 1441187619047702560) (lf 141302345490653)) (node (node (lf 12013756563) (lf 3383707) (lf 12013756563) (lf 12013756563)) (lf 11879686285) (lf 13960265864) (lf 15906480301)) (node (node (lf 17044376608787) (lf 14362001443) (lf 17044376608787) (lf 17044376608787)) (lf 1387141674136010772) (lf 14027432081) (lf 16980598971)) (node (node (lf 8191210140627843072142) (lf 139650862661696) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 68723839311901) (lf 68725718491165) (lf 3547567)))) (node (node (node (node (lf 1335429) (lf 3178789) (lf 1335429) (lf 1335429)) (node (lf 123705863954577) (lf 15772336214) (lf 123705863954577) (lf 123705863954577)) (lf 7084401006900703232156) (lf 1826911)) (node (node (lf 112709673787525) (lf 3244381) (lf 112709673787525) (lf 112709673787525)) (lf 8486285992611741450374) (lf 9445602264933595545760) (lf 13134550210374361710628)) (node (node (lf 12147925125) (lf 139647641436176) (lf 12147925125) (lf 12147925125)) (lf 11745419407) (lf 7315497029) (lf 16040960209)) (node (node (lf 33537051025429) (lf 13087604776) (lf 33537051025429) (lf 33537051025429)) (lf 828762948696850582) (lf 120960373522580) (lf 1720444884832075838))) (node (node (node (lf 11074117765) (lf 3375413) (lf 11074117765) (lf 11074117765)) (node (lf 811043) (lf 15435915366) (lf 811043) (lf 811043)) (lf 34638576148511) (lf 140202833862871)) (node (node (lf 113809185431687) (lf 3506535) (lf 113809185431687) (lf 113809185431687)) (lf 101716705222821) (lf 15369609413) (lf 130857387475110)) (node (node (lf 12282159239) (lf 139648446742556) (lf 12282159239) (lf 12282159239)) (lf 11879702673) (lf 7449731143) (lf 679987)) (node (node (lf 8117414157133615890572) (lf 125356405981236) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 12416622761) (lf 122060220711062) (lf 17249067257))) (node (node (node (lf 13355786375) (lf 3408193) (lf 13355786375) (lf 13355786375)) (lf 125905692598437) (lf 140200551866551) (lf 9371954918370892693662)) (node (node (lf 7674566190327676371080) (lf 3252619) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1433763) (lf 15503777927) (lf 1925347)) (node (node (lf 12416376969) (lf 139648580960286) (lf 12416376969) (lf 12416376969)) (lf 3691405331) (lf 1513254010252525584) (lf 17181909176)) (node (node (lf 105014032031895) (lf 138550679928886) (lf 105014032031895) (lf 105014032031895)) (lf 12550824091) (lf 16846151899) (lf 3187075))) (node (node (node (lf 11342520455) (lf 3178833) (lf 11342520455) (lf 11342520455)) (lf 56628540203047) (lf 106115691421881) (lf 123709890896033)) (node (node (lf 29139004465171) (lf 3506559) (lf 29139004465171) (lf 29139004465171)) (lf 15906218149) (lf 12175328519692063703106) (lf 1957999)) (node (node (lf 10404369013426501148690) (lf 15301640227) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 846777897163571348) (lf 15101206673) (lf 9372081034554964132026)) (node (node (lf 35736342749213) (lf 15033983072) (lf 35736342749213) (lf 35736342749213)) (lf 106115557187765) (lf 139103322218715) (lf 3244303)))) (node (node (node (node (lf 1597575) (lf 3309863) (lf 1597575) (lf 1597575)) (node (lf 15100813469) (lf 125359358771296) (lf 15100813469) (lf 15100813469)) (lf 9298010295745849426076) (lf 69825498701911)) (node (node (lf 112711552966797) (lf 3490145) (lf 112711552966797) (lf 112711552966797)) (lf 26940786663461) (lf 1597507) (lf 125909249589412)) (node (node (lf 30238650327047) (lf 92369446043676) (lf 30238650327047) (lf 30238650327047)) (lf 16040452239) (lf 15906513101) (lf 17248919761)) (node (node (lf 51131384569877) (lf 126455112319016) (lf 51131384569877) (lf 51131384569877)) (lf 101717107974313) (lf 52232775720983) (lf 141304358887615))) (node (node (node (lf 13221798021) (lf 3506485) (lf 13221798021) (lf 13221798021)) (node (lf 1859747) (lf 139653412798566) (lf 1859747) (lf 1859747)) (lf 69823216672799) (lf 140202833862815)) (node (node (lf 113810124955783) (lf 3178861) (lf 113810124955783) (lf 113810124955783)) (lf 6789194545579406164104) (lf 15369543813) (lf 66527500754985)) (node (node (lf 118208171532435) (lf 98966650126366) (lf 118208171532435) (lf 118208171532435)) (lf 106114751766673) (lf 14966989007) (lf 2056371)) (node (node (lf 86441664369572614550798358) (lf 138550545711156) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 136902151184553) (lf 189124053770326) (lf 141304358772929))) (node (node (node (lf 11208417415) (lf 3547567) (lf 11208417415) (lf 11208417415)) (lf 125906229502117) (lf 140200551833759) (lf 53332690051105)) (node (node (lf 7674638256168252833928) (lf 3375485) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1053944579064430754) (lf 127008023044231) (lf 68726792429613)) (node (node (lf 12416458889) (lf 12080930868) (lf 12416458889) (lf 12416458889)) (lf 12550856883) (lf 15101206735) (lf 8523849851)) (node (node (lf 105014031999119) (lf 117660629778496) (lf 105014031999119) (lf 105014031999119)) (lf 68723839311931) (lf 9224371956933029675162) (lf 3260675))) (node (node (node (lf 11342520453) (lf 3408215) (lf 11342520453) (lf 11342520453)) (lf 100617059377319) (lf 106115691389089) (lf 1153045214564941984)) (node (node (lf 12147925139) (lf 9663963152) (lf 12147925139) (lf 12147925139)) (lf 8707709976289488437388) (lf 1925325) (lf 13503584176538449985582)) (node (node (lf 120407060603027) (lf 1925155) (lf 120407060603027) (lf 120407060603027)) (lf 1499191) (lf 6107586579) (lf 1711436586065559612)) (node (node (lf 53330676293663) (lf 15436636262) (lf 53330676293663) (lf 53330676293663)) (lf 139100906021045) (lf 139103053766813) (lf 3211543)))) (node (node (node (node (lf 1409359877) (lf 3457321) (lf 1409359877) (lf 1409359877)) (node (lf 15100813457) (lf 136354475212896) (lf 15100813457) (lf 15100813457)) (lf 35738356244511) (lf 69825364451415)) (node (node (lf 918828892453707908) (lf 3391845) (lf 918828892453707908) (lf 918828892453707908)) (lf 10920940888539839889416) (lf 811075) (lf 13208364209916567371846)) (node (node (lf 10256632915856606773254) (lf 10469531676) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 35737416605737) (lf 13758931085) (lf 130857723101360)) (node (node (lf 121506572230805) (lf 138549740404776) (lf 121506572230805) (lf 121506572230805)) (lf 12953526455) (lf 12617996333166656897046) (lf 1153061709118554302))) (node (node (node (lf 4764803079) (lf 3424567) (lf 4764803079) (lf 4764803079)) (node (lf 29139809902597) (lf 16913358972) (lf 29139809902597) (lf 29139809902597)) (lf 140200686117051) (lf 140202699579599)) (node (node (lf 927837190414786694) (lf 3244399) (lf 927837190414786694) (lf 927837190414786694)) (lf 828759099802173576) (lf 1630279) (lf 1621361843598295080)) (node (node (lf 118209782210711) (lf 13087522846) (lf 118209782210711) (lf 118209782210711)) (lf 11879653521) (lf 13893165199) (lf 137454121795762)) (node (node (lf 105014166282395) (lf 13087719478) (lf 105014166282395) (lf 105014166282395)) (lf 4228358203) (lf 6241869907) (lf 17249050849))) (node (node (node (lf 1122313) (lf 3293509) (lf 1122313) (lf 1122313)) (lf 8412490009117514285188) (lf 9371806279240076607646) (lf 12986944728738600517664)) (node (node (lf 10134659219) (lf 3473789) (lf 10134659219) (lf 10134659219)) (lf 7315234853) (lf 14027366537) (lf 15906676941)) (node (node (lf 101165137297544) (lf 12886237248) (lf 101165137297544) (lf 101165137297544)) (lf 1387141674136125476) (lf 1712333) (lf 8523833403)) (node (node (lf 7010483411371519295630) (lf 12885778496) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 35738221977629) (lf 68725718605853) (lf 3350935))) (node (node (node (lf 1187977) (lf 3178841) (lf 1187977) (lf 1187977)) (lf 127005875314855) (lf 106115557171377) (lf 6913040483)) (node (node (lf 10537312389) (lf 100065222246416) (lf 10537312389) (lf 10537312389)) (lf 4228243495) (lf 1794243) (lf 17114718415)) (node (node (lf 837756402579759250) (lf 16912449571) (lf 837756402579759250) (lf 837756402579759250)) (lf 1396146124410372118) (lf 1728659) (lf 139104127525053)) (node (node (lf 53330676293649) (lf 16912449603) (lf 53330676293649) (lf 53330676293649)) (lf 139101174472885) (lf 139103322218701) (lf 3293467))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3408159) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 10805829777) (lf 125358687682646) (lf 10805829777) (lf 10805829777)) (lf 139100905971885) (lf 16980353181)) (node (node (lf 9887797121270329483268) (lf 3342681) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 127005875298439) (lf 106115288670369) (lf 13134568226422340206660)) (node (node (lf 1482901) (lf 125353990062096) (lf 1482901) (lf 1482901)) (lf 12819243183) (lf 6241787981) (lf 140203773255855)) (node (node (lf 1286173) (lf 100066832859176) (lf 1286173) (lf 1286173)) (lf 101717107859607) (lf 14765670596) (lf 1153060608667254972))) (node (node (node (lf 10000343173) (lf 3309867) (lf 10000343173) (lf 10000343173)) (node (lf 303139) (lf 136354743648356) (lf 303139) (lf 303139)) (lf 35738356146207) (lf 140202833862875)) (node (node (lf 43432789794823) (lf 3408231) (lf 43432789794823) (lf 43432789794823)) (lf 101716705222823) (lf 1613893) (lf 130857387704518)) (node (node (lf 10671546503) (lf 126454307012636) (lf 10671546503) (lf 10671546503)) (lf 11879702697) (lf 5436465223) (lf 1007699)) (node (node (lf 8117414157133615939732) (lf 13087703092) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115288703145) (lf 122060220809414) (lf 17249067261))) (node (node (node (lf 9597689991) (lf 3522875) (lf 9597689991) (lf 9597689991)) (node (lf 88255274378863047984037892) (lf 139654889193596) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 140200686117039) (lf 8265145767599913156766)) (node (node (lf 44533509398537) (lf 3391859) (lf 44533509398537) (lf 44533509398537)) (lf 1417379) (lf 13893165191) (lf 1007723)) (node (node (lf 12416376981) (lf 15771877406) (lf 12416376981) (lf 12416376981)) (lf 3959857203) (lf 1712209) (lf 8121024600)) (node (node (lf 105014166282383) (lf 12214689846) (lf 105014166282383) (lf 105014166282383)) (lf 12685107355) (lf 16846135515) (lf 17248821441))) (node (node (node (lf 9731907719) (lf 3244363) (lf 9731907719) (lf 9731907719)) (lf 30239321546759) (lf 11806208975238779502624) (lf 123710025212065)) (node (node (lf 14161240211) (lf 3408255) (lf 14161240211) (lf 14161240211)) (lf 15906250925) (lf 13960249480) (lf 139104127590605)) (node (node (lf 32437673631771) (lf 14362632278) (lf 32437673631771) (lf 32437673631771)) (lf 103916265447589) (lf 1843409) (lf 17114816731)) (node (node (lf 8191210140077751713934) (lf 14362001475) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 33538661785629) (lf 12839366271999406604316) (lf 3383707)))) (node (node (node (node (lf 1597573) (lf 3195173) (lf 1597573) (lf 1597573)) (node (lf 123708011454623) (lf 136353804124246) (lf 123708011454623) (lf 123708011454623)) (lf 9298023808194401697964) (lf 53332690034775)) (node (node (lf 95118293082253) (lf 3318163) (lf 95118293082253) (lf 95118293082253)) (lf 8486322021408760414342) (lf 9445602264933595480224) (lf 13134568224772871192612)) (node (node (lf 1237015) (lf 86871887822876) (lf 1237015) (lf 1237015)) (lf 16040452263) (lf 7315628109) (lf 16040960177)) (node (node (lf 51129237069845) (lf 117659019165736) (lf 51129237069845) (lf 51129237069845)) (lf 855785096552431766) (lf 14765555860) (lf 1720444884831944766))) (node (node (node (lf 13221601413) (lf 3391797) (lf 13221601413) (lf 13221601413)) (node (lf 1351843) (lf 15772467302) (lf 1351843) (lf 1351843)) (lf 69823216705591) (lf 123710025162911)) (node (node (lf 96217938927759) (lf 3539303) (lf 96217938927759) (lf 96217938927759)) (lf 97318121808009) (lf 13758931077) (lf 1071983720075411622)) (node (node (lf 14429642887) (lf 10603487262) (lf 14429642887) (lf 14429642887)) (lf 106114751766697) (lf 7449862223) (lf 1666398938913718322)) (node (node (lf 1302559) (lf 126455917625396) (lf 1302559) (lf 1302559)) (lf 136901614280873) (lf 999917328870719638) (lf 141304358969537))) (node (node (node (lf 10134610055) (lf 3440961) (lf 10134610055) (lf 10134610055)) (lf 99517145063557) (lf 140200551866527) (lf 9371950412022486253726)) (node (node (lf 7674638247921714299016) (lf 3449251) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1532079) (lf 127008023109831) (lf 2056427)) (node (node (lf 10805747849) (lf 11274616867) (lf 10805747849) (lf 10805747849)) (lf 12282405043) (lf 15101206735) (lf 2039992)) (node (node (lf 122606218076311) (lf 139650191573046) (lf 122606218076311) (lf 122606218076311)) (lf 9224227824150620029082) (lf 14967070875) (lf 3195139))) (node (node (node (lf 9731907717) (lf 3342673) (lf 9731907717) (lf 9731907717)) (lf 56628540137479) (lf 106115691421873) (lf 141302345474209)) (node (node (lf 29139004465157) (lf 3539327) (lf 29139004465157) (lf 29139004465157)) (lf 12684992653) (lf 1695949) (lf 69826438291535)) (node (node (lf 87421711769747) (lf 15302156388) (lf 87421711769747) (lf 87421711769747)) (lf 828761849185206420) (lf 1728595) (lf 2072701)) (node (node (lf 53328528793629) (lf 15301640259) (lf 53328528793629) (lf 53328528793629)) (lf 106115557187741) (lf 123709890977949) (lf 3178773)))) (node (node (node (node (lf 1335443) (lf 3375401) (lf 1335443) (lf 1335443)) (node (lf 123705863938193) (lf 126458870415456) (lf 123705863938193) (lf 123705863938193)) (lf 9298023808193998979228) (lf 53332690001951)) (node (node (lf 918820095555379332) (lf 3514795) (lf 918820095555379332) (lf 918820095555379332)) (lf 57727112241189) (lf 565315) (lf 129757741613220)) (node (node (lf 47830836371463) (lf 98966515908636) (lf 47830836371463) (lf 47830836371463)) (lf 8781505959783715618958) (lf 14027432077) (lf 17248690353)) (node (node (lf 85837127663781805736280084) (lf 11275165736) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 12416639157) (lf 48934106488855) (lf 141304358756543))) (node (node (node (lf 7231862348606289805445) (lf 3522869) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1351717) (lf 16643981419) (lf 1351717) (lf 1351717)) (lf 69823216607263) (lf 140202699612375)) (node (node (lf 113811198828687) (lf 3309933) (lf 113811198828687) (lf 113811198828687)) (lf 828759099802173604) (lf 15369609413) (lf 66527500738601)) (node (node (lf 118209782145171) (lf 100066161770526) (lf 118209782145171) (lf 118209782145171)) (lf 12953460909) (lf 16040730831) (lf 1859795)) (node (node (lf 86441664369572614550798350) (lf 139650057355316) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 16711688377) (lf 189124053827673) (lf 17249050873))) (node (node (node (lf 13355901063) (lf 3178821) (lf 13355901063) (lf 13355901063)) (lf 125906229436549) (lf 140200551768223) (lf 53332690018337)) (node (node (lf 1204243) (lf 3391869) (lf 1204243) (lf 1204243)) (lf 1417261) (lf 8486466157489704943750) (lf 13429720636300764741676)) (node (node (lf 828750302433935496) (lf 12214255651) (lf 828750302433935496) (lf 828750302433935496)) (lf 12282388627) (lf 123709085573265) (lf 8389615707)) (node (node (lf 122606218043535) (lf 123158187999296) (lf 122606218043535) (lf 122606218043535)) (lf 68723570860085) (lf 1810525) (lf 3293443))) (node (node (node (lf 1122437) (lf 3424599) (lf 1122437) (lf 1122437)) (lf 96218610196615) (lf 141300197744825) (lf 1153045214564843680)) (node (node (lf 1220755) (lf 10939924496) (lf 1220755) (lf 1220755)) (lf 3288719399) (lf 1695939) (lf 17114718439)) (node (node (lf 102815008776339) (lf 1925283) (lf 102815008776339) (lf 102815008776339)) (lf 11437260579116744491030) (lf 12470404365078690807826) (lf 1711436585126035516)) (node (node (lf 35736342732817) (lf 1925187) (lf 35736342732817) (lf 35736342732817)) (lf 139100906021021) (lf 15101305037) (lf 3277079)))) (node (node (node (node (lf 4630585349) (lf 3522857) (lf 4630585349) (lf 4630585349)) (node (lf 15101075617) (lf 138553498501216) (lf 15101075617) (lf 15101075617)) (lf 69823350956091) (lf 69825364418639)) (node (node (lf 1171471) (lf 3424613) (lf 1171471) (lf 1171471)) (lf 10920940892388331929608) (lf 1614019) (lf 13208364209916567371814)) (node (node (lf 10256777031044682629126) (lf 13087506460) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 35737416605713) (lf 15906611405) (lf 1153052362329948336)) (node (node (lf 121508719730843) (lf 139649252048936) (lf 121508719730843) (lf 121508719730843)) (lf 136902151184567) (lf 12617969311018801217558) (lf 1153061709118423230))) (node (node (node (lf 1543626759) (lf 3473719) (lf 1543626759) (lf 1543626759)) (node (lf 55528894308389) (lf 17046683755) (lf 55528894308389) (lf 55528894308389)) (lf 106115691372719) (lf 122609976598687)) (node (node (lf 927837191354318991) (lf 3285391) (lf 927837191354318991) (lf 927837191354318991)) (lf 828759099802157192) (lf 56630687883271) (lf 1925227)) (node (node (lf 118209782145159) (lf 117658348077086) (lf 118209782145159) (lf 118209782145159)) (lf 12953460881) (lf 16040845519) (lf 2039929)) (node (node (lf 122606352326811) (lf 117659958689846) (lf 122606352326811) (lf 122606352326811)) (lf 8254906427) (lf 6376087579) (lf 17249050817))) (node (node (node (lf 22541129293831) (lf 3342661) (lf 22541129293831) (lf 22541129293831)) (lf 8412526037914533249156) (lf 1581121) (lf 12986944728738600452128)) (node (node (lf 10403094675) (lf 3506557) (lf 10403094675) (lf 10403094675)) (lf 7315365933) (lf 13960265924) (lf 15906676909)) (node (node (lf 101165808402568) (lf 1597475) (lf 101165808402568) (lf 101165808402568)) (lf 1387141674136125460) (lf 14027432081) (lf 8255135803)) (node (node (lf 8191075032088930599054) (lf 15772155968) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 68723839311925) (lf 68725987057741) (lf 3416479))) (node (node (node (lf 11342585993) (lf 3211609) (lf 11342585993) (lf 11342585993)) (lf 127004935774343) (lf 106115557171361) (lf 15504023779)) (node (node (lf 12147990677) (lf 9664225296) (lf 12147990677) (lf 12147990677)) (lf 7449468967) (lf 1925339) (lf 17114718383)) (node (node (lf 981871590655615122) (lf 16912769148) (lf 981871590655615122) (lf 981871590655615122)) (lf 1396149973036613654) (lf 14698602707) (lf 1153060609606910172)) (node (node (lf 10805829789) (lf 16913031292) (lf 10805829789) (lf 10805829789)) (lf 106115557073053) (lf 123709890863261) (lf 3391773))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x7b4524c42308c9 0x27542d889d69497 0x26fc2d889c0949b 0x29461a7838a949f) (w 0x10d4529c7550f1d 0x10f422382d494ab 0x295e393878e887b 0x296603580770035)) (q (w 0x227252dc7b50cf1 0x147404c489d91b2 0x14761d4836c8133 0x18f42d34a5d87f6) (w 0x2986472887294bf 0x2952531c8e51071 0x236446b4a658c36 0xde2534c89314cf))) (q (q (w 0x91c161843304ca 0x1f343e9880d104a 0x29ae00387cb0fa2 0x1aa2536c3150179) (w 0x2b40674a6f8e72 0x1e6a056c501013a 0x1ca41bd4a718e66 0x23a44208a738f1e)) (q (w 0x21dc43c87e10fc6 0x18cc31485008fc3 0x29de396859c94eb 0x1dfc53cc7330b11) (w 0x29f61a2837a94f7 0x1d843bf4a7f8232 0x2a0e09585a89503 0x2354542c8e511c5)))) (q (q (q (w 0x18843ba878f150f 0x49c00d4a898eaa 0x130c2d64a8b8242 0x12cc2c54a8d8c56) (w 0x2622548c10d151f 0x57a549c9e10772 0xea44c44a958416 0x111416a4a97875a)) (q (w 0x8240af44458876 0x2a6e33e869c9533 0x224c3ffc8d90ffd 0x1d843d58782953b) (w 0x2a860838588953f 0x2a4a551c8d91099 0x234c4324aa5876e 0x2a941d9899a954f))) (q (q (w 0x8244a04a939526 0xecc0af8aa5843e 0x2aae2b386709553 0x1e0a556c44903b9) (w 0x23944484aaf8ec2 0x1cba559c8e31563 0x19d2462c7e7118a 0xec44cd4ab58f6a)) (q (w 0x1e943a54ab7875a 0x20c646788309573 0x2aa64c88aa913ad 0x2aa410f820b1271) (w 0x132c02d4aa982be 0x2af6531882c9577 0x11541c54abf86f2 0x2b0e36d86909583))))) (q (q (q (q (w 0xe844dc4ac58962 0xecc4c34ac79312 0x21ca563cac7073a 0x1f9c41648739562) (w 0x225644b88949563 0x2a8c4174ac990a2 0x2b3644a865e9597 0x16aa567c8930cbd)) (q (w 0x1c9c3c54ad18992 0x2ab61048aac95a7 0x26ca56ac4ab0b0d 0x2ade55b89850772) (w 0x16b256bc7610f01 0x2b6e3208ad98996 0x212a56ec4250f1d 0x1ea45574adf91ca))) (q (q (w 0x2b863588a148f53 0x243a571c56709c9 0x1fd408e4ae58426 0x2b9e531884a8feb) (w 0x1184427883106c9 0x2bae12482d495d3 0xb52576c107122d 0x12ac2c74aef865e)) (q (w 0x2bce0ff81de95e3 0x19e257ac83906f1 0xd141b04af78ace 0x2bee3bc869095f3) (w 0x26ca57ec1071309 0x1f643fc4aff820e 0x1fe6083815c8fb3 0x26123f1c7e31001)))) (q (q (q (w 0x200654b89a30766 0x21a254bc107136d 0xb0c2768827111e 0x3ec1a9836c9603) (w 0x2c16265801a9607 0x2c1e10484490921 0x20a616187dd1051 0x162255fcabf15f1)) (q (w 0xd1455f4b098af2 0x2c2e02c82ba957f 0x1a32586c27b071d 0x10243c14b0f8e56) (w 0x2a0e3208a829623 0x2c4e32f8ab314a9 0x2c564c783ad1351 0x2bb258bc1ff02b1))) (q (q (w 0x181c2c44aed8202 0x2c6e0ff89329633 0x2c764c283a11341 0x2c741d68397130d) (w 0x138c28884e4963b 0x2c8617082d4963f 0x6a591c8d9105d 0x272a4fdc97b13f6)) (q (w 0x1e1a592c3a10772 0x16aa593c6090dc2 0x3e42c74b298996 0xdb2595c4ab0c0a) (w 0x9d41c74b2d8812 0x2cc622682d4965f 0x11a456fcadf11c5 0x26ac10f89a29667)))))) (q (q (q (q (q (w 0x2c162508b04966b 0x2cde502821f13a9 0x275a59cc33b057d 0x250259dc2150426) (w 0xaea59ec21503fe 0x1e1a59fc22f0462 0x189456c4b418da2 0x82c2fc86749687)) (q (w 0x2d1e10a8158968b 0x226c5a4c8e51149 0x2d363ad878e9697 0x1a825a7c73b0719) (w 0x1d8c2ea4b4b9696 0x2d4e06f81dc96a3 0xb0a5aac3dd15d1 0x18d433b4827904e))) (q (q (w 0xee450e4b578416 0x9fc15e4b599322 0x2d7629d870896b7 0x14025afc51b0e31) (w 0x19e429c85c30a32 0x5d42ea4b618cee 0xcec2484b638b06 0x1b8c199872296cb)) (q (w 0x2da652b859c96cf 0x2dae10980ff02c1 0x24c6498893d0035 0x24f6095812f024a) (w 0x259c4f48a8b127d 0xe344ac493d927a 0x2cb2545c2310466 0x48c00d4b2d869e)))) (q (q (q (w 0xcec15e4b6d825a 0x280c5b689ce96df 0x2dc6573846496db 0x20b43f3883906f9) (w 0x2dce41888da9073 0x1dd25bac8cf11b5 0x2de61b28b7796e6 0x1cf25bdc5e30ee9)) (q (w 0x181457845c78b8e 0x139c289858e96fb 0x15f42808a590956 0x1bac38e4a598af6) (w 0x12c426c85010be2 0x29642c585890956 0x3dc00d44d98942 0x136625084d9020a))) (q (q (w 0x57a52cc07d02b1 0x175c3ba4b7f80fa 0x2e0e25d858a9703 0xdda5c2ca870ee5) (w 0xdde2118a4b15ce 0x1dd41bc8a6311a9 0x26825c3c755084a 0xde25c4c3a50762)) (q (w 0x212c2324b8b884a 0x10945b88378971b 0x2a8e55188d6971f 0x3f40b04b9188ca) (w 0x168c3f2887a9727 0x131426c4b959086 0xc1435280590462 0xee414482c505a2))))) (q (q (q (q (w 0x1d3c02c8231074a 0x2e5e258869489b3 0x2e663ba87e511c1 0x12ac5cdc55d09cd) (w 0x2e7e302858e973b 0x178c5bbcb7706b9 0x2a9c45d4ba187d6 0x21da553c6f309da)) (q (w 0x1d843cd4877919e 0x23a4467883c9747 0x2e963c78379107b 0x1c41288cd0fa1) (w 0x2ea620382d4974f 0x2ea240dc8cf1035 0x235c3ba4ba987ea 0x29a43ba4bab8fbe))) (q (q (w 0x2bae575836e975b 0x1a225d7c34506b9 0xd3c1b74bb18e4a 0x2ed630a859a9767) (w 0xde2373c6e70d21 0x102c16a4bb7868a 0x8fc34643f787ee 0x2ace559878e8817)) (q (w 0x7940ef83cb08b1 0x1f6e3ee87da88b3 0xb523eec35301d1 0xdbc1b6844b05d2) (w 0x1cf25dcc34f14a2 0x225c43c4bbb86aa 0x2ef611f829a90f3 0x2eda5dfc35505a9)))) (q (q (q (w 0x10945d24bc1884a 0x2f163aa87749787 0x1d5430d84351749 0x2f265348662978f) (w 0x1dd25e5c4390919 0x2e443ba4bcd91aa 0x2f465658464979f 0x2f561ef8bd386be)) (q (w 0x1c6c29986e50a01 0x19725ebc4a10e42 0xb9c38c4bad975a 0x1c643758bd98e42) (w 0xc14153828897b7 0x2f7e3b482d497bb 0x11125f0caa30ee5 0x80c249849107fe))) (q (q (w 0x1f4c3e8800697c7 0x1f4e3f38af48fa3 0x1f9e18583050915 0x1c6c39085150dd5) (w 0x2f9641488c095eb 0x8c41418bbf0715 0x2f9e1a7836a977f 0x210a40fc7e5103d)) (q (w 0x2fa61bc88438fca 0x20da5f5c27905a9 0x2e9c16147e58fca 0x2e9e3688770906f) (w 0xde2412c8250585 0x219c2764bed8e56 0x2fbe1f682d490cf 0x101620283f305a9))))))) (q (q (q (q (q (q (w 0x2baa5f8c7ad1481 0xf2636787350792 0x2bae3d687b7148d 0xb5414487651775) (w 0x1c845ec8305054e 0x5cc2ea4bf38462 0xdb25fac7670c76 0x1ca456e4bf785d2)) (q (w 0x2fee394878e97f3 0x1f2e3e687cb000d 0x11aa3e6c16f03c1 0x230c40e4bfd909a) (w 0x2f7e3678bde903b 0x2ffe3b3863b0f45 0x1e72600c42306fd 0x8c45ee4c038ec2))) (q (q (w 0x1bcc20f8be497bb 0x2f963c5878f0602 0x2baa602c34506f9 0x1edc3a54c078ede) (w 0x302e1d7874e9813 0x2a22606c4bb0d29 0xe643a74c0f886a 0x2e665cc88528733)) (q (w 0x30463aa8425179d 0x2eda609c4550f45 0x5bc0d34c1596e2 0x30663948774982f) (w 0x20bc46b8c1b86be 0x10645e947df8fbe 0x23443fd482f8686 0x235e3d689ce8ff7)))) (q (q (q (w 0x267a60ac3df1829 0x3a260ec98f0c2a 0x308607c8c1f82de 0x26da611c57d06ae) (w 0x20d460d4c258f5a 0x1bc0664c1b91be 0x30a61d2874e984f 0x34a615c8e5102d)) (q (w 0x5cc0d34c2d80f6 0x30c61dc899c985f 0x2eda619c3b90ea1 0x2f441ae4c358846) (w 0xfac0f78bac986f 0x30ee1dc874e9873 0x2f1a61ec5790b51 0x2246134c3f868a))) (q (q (w 0x31061e3840e984f 0x2f2621c1a505c6 0x2040b04c45861a 0x11aa624c3b9188f) (w 0xfac48d4c4b8642 0x313e1d8874e989b 0x104a5f7c3f917dd 0xcf46164c5185d2)) (q (w 0x10441648416985b 0x105e55e835e8823 0x11a4629cae706fd 0x315e3e18a2098ab) (w 0x162a62cc4a70b1d 0x239444d4c5b8af2 0x1884215878e98bb 0xe94094838a98bf))))) (q (q (q (q (w 0x318e1db874e98c3 0x319639085150e35 0x34a633c30d0181 0x5a45804c69815e) (w 0x3174471416982ce 0x31ae46788e898bb 0x31b616282c908b5 0x227a637c67f0d55)) (q (w 0x31c63b98b7596ea 0x169a639c62b0b4d 0x16aa63ac57f0c4a 0x31e609b8c778b02) (w 0xdca63dc13713f5 0x1e7a63ec49305c2 0xb5263fc4430c5a 0x1e7a1f7c3ef07fe))) (q (q (w 0x9741b54c818c6a 0xe32641c2c906a2 0x6b2642c05700b2 0x1bc45804c8785d6) (w 0xd412e4c898dde 0x323633f86a89917 0x57a647c30b0519 0x32146474c918096)) (q (w 0x4c42d5838d0716 0x584014836e991f 0x188452a4c938206 0x325e39685a2992b) (w 0xfba64cc32b0921 0x326e2488493087e 0xcac16a83ef1795 0x19e25e5cc9b066e)))) (q (q (q (w 0x32762fe8c9b8ab6 0x238a44fc8cf113d 0x31ac45448e39562 0x26c453a89349563) (w 0xcdc2224a75934e 0x22aa635c48d0926 0x155433b48ab9186 0x32863178676993f)) (q (w 0x2a2e64781311515 0x323e2aa862b0ced 0x328e31285ef0ce9 0xa32452cc2b1149) (w 0xe2c1188305025a 0x1dc5c94c2b8712 0x329605181689727 0x59405080a3106d))) (q (q (w 0x7ac0da81b902ce 0x59646188a08143 0x59e0af802702b5 0x1d42450c5d70b1d) (w 0xf0c62848c38f86 0xb52628c36f06da 0x124c21c843f066e 0xa0c1c44ca7891a)) (q (w 0x32ae21c82d49953 0x31fa656c171079d 0x5c40d34c7f8f6a 0x32c636d8780995f) (w 0x1aaa590c3071641 0x41c2c54cb3809a 0x32de0158694996b 0xdaa65cc7310f39)))))) (q (q (q (q (q (w 0x1ce41b74cbb8e72 0x32fe2bc8cb4997b 0x1c82184c3090f39 0x1f6c0034cc18ace) (w 0x330e31285ac8fb7 0xe32662c32b17dd 0x10fc5f74cc7850e 0x352664c4930922)) (q (w 0xf0c22d4ccb805a 0x333e2158a88999b 0xe22598c4531661 0xc2c1c64cd1861e) (w 0x1a7a669c34f14a2 0x334c6664cd58cfa 0x13342724ccd94a2 0x2fde5fb836e99af))) (q (q (w 0x336600580090281 0x336e47688790b45 0x214a337c66f02c1 0x23bc233885390aa) (w 0x33765988a5088cf 0x333266fc67d0d41 0xd3c1b68cd31772 0x33365ef879c9773)) (q (w 0xdbc2c584b104b9 0x83c222849099a7 0x22a646788a899c3 0x8cc467c10706dd) (w 0x17e42c44ce3845e 0x1b74256869099cb 0x10041f882d499cf 0xb14167841499d3)))) (q (q (q (w 0x33b633f86a699d7 0x202a677c02b0b15 0x2e14529480b90aa 0x33c6094815a970b) (w 0x2b8a679c7550f19 0x1d5462f4cf5899a 0x27341f2891899ef 0x1e7c37f8bde99f3)) (q (w 0x10643cf4cfb8f42 0x1b6c645836e99fb 0x163c53d873b0dc6 0x322e08385f91542) (w 0x2cce67b842b1665 0x33fe1a781291581 0x33166648cc5194d 0x33261fc83370925))) (q (q (w 0x2f7c16a844f0f3d 0xd3c1a981409a03 0x34163108a529a07 0x341e01682eb04b9) (w 0x262536c54314d9 0x1446334099805e 0x1460288c4498cf 0xa3a622c22f1a0d)) (q (w 0x8c4145428f8462 0x1db6367876c8517 0x135a384c6cb0e11 0x129434044d78942) (w 0xa2611882888d03 0xa32148c2310521 0x1b24375428d8462 0x976117825c8dd7))))) (q (q (q (q (w 0x97a12cc22f04b1 0x8bc130425f845e 0x96e117825a84c3 0x33fa5aec6cb16b9) (w 0x8bc5904cff872e 0x297607f8a5c9643 0x1b5a36cc6c10db1 0x8a413846d78d82)) (q (w 0x9ce114827284e3 0x13022bbc49b0aed 0x1b0c37a44c18932 0x12a624b84a88deb) (w 0x91a379c6c30de5 0x4ec56d4247844e 0x2dae1d48b6a95b7 0x2db25adc06d16b5))) (q (q (w 0x8446134b6d9306 0xe8e1d1874e984f 0x2d82600c1191801 0xb2c5eb4b61893e) (w 0x320e1698c8297af 0x322261cc5e31871 0xdd45454c898d86 0x2b600a80ac9517)) (q (w 0x1a535c22714d5 0x1f3c00347d78fae 0x1e3ea80068f9f 0xb0a3eac8210585) (w 0x21141e042c39046 0xf0642383c09043 0x13b2411c86309d9 0x21a4276484590ca)))) (q (q (q (w 0x13b643584ec908f 0x17022bbc8710aed 0x231c39745c19112 0x2196465872e90c7) (w 0x2012397c8c90e5d 0x2394410480591ca 0x218e46c88629043 0x1702404c8971011)) (q (w 0x215440145c1912e 0xf0642a83c09007 0x22e242ac8d110c1 0x23443ea486191a2) (w 0x208e46888228fab 0x203a3f8c8d30fe1 0x234c3e7480f91a6 0xb0e46982c28f9f))) (q (q (w 0x2042422c8d31089 0x233442c4811919a 0x21a6466888090b3 0x22ca2bbc8cd0aed) (w 0x22fc42d486b917e 0x1e45f800690b7 0x21723fec88f0ff9 0x223c442485d911e)) (q (w 0x1f5e44787d690e3 0x1faa423c88f108d 0x13dc00d47eb9092 0x128e251801a89ef) (w 0x6a24fc49f0035 0x125400d484992be 0x1286250801a892b 0x6a252c4a50035)))))))) (q (q (q (q (q (q (q (w 0x13f400d44f189e2 0x22064c6801a89fb 0x6a442c9f10035 0x27fc00d488993a6) (w 0x225e501801a911f 0x6a459c9e90035 0x27d400d48b9937a 0x231e4f6801a917f)) (q (w 0x6a464c9a70035 0x247c00d48cb9202 0x6600c85008037 0x1402466c9630a01) (w 0x54280400f801e 0x14064bb88cc802b 0x2122340c2350d01 0x258424a4849844a))) (q (q (w 0x129611a84a4892b 0x2212440c9511101 0x2574444488592de 0x223e4bf888e9113) (w 0x22ca44bc983112d 0x256445c48b392ce 0x22fe4b988be9173 0x2322463c96b118d)) (q (w 0x23dc46548c992aa 0x6e489801a9197 0x2b2466cbbf071d 0x3c25140ad8012) (w 0x29c437e88d1802a 0x2b9c23048d38afa 0xd72230c42314fe 0x234246cc23f161e)))) (q (q (q (w 0x1b2437088d30c62 0x162453d857d0af6 0x1ac67a48d18bf2 0x15f425984a291a7) (w 0x17e42c4858f11cb 0xf741ef892a91ef 0xd241a388369203 0xd941af823d1227)) (q (w 0x257625884e6923f 0xa412e495f8ace 0x23624b1c36f17ee 0x27ea46ccb23113a) (w 0x28e400780150032 0x159c25a84e6931b 0x4b4091849e934f 0x4b409189fa937b))) (q (q (w 0x108c08c837a93a7 0x27b6040895e93d3 0xdea4f8c27d0d55 0x27fe47789f59086) (w 0x4641a28435192a 0xd4436f84129407 0x32f41b9836f0d26 0x158438c4b0f84a2)) (q (w 0x18c400a4bbf8dba 0xbc43c14d078c4e 0xaec17082609a13 0x29fa5adc27f16b6) (w 0x104c1b64d0b886a 0x104e39a876917ee 0x3436128835306dd 0x2202687cb310715))))) (q (q (q (q (w 0x1c6a688c0f7020a 0x108c4e74d138dee 0xd144f44d158856 0x26f425084e29a2f) (w 0xdba68cc123025a 0xf9448b4d1b849e 0x9ec2514d1d87be 0x15543384d1f969e)) (q (w 0x15f424f4d218c62 0x34962c78aa11a47 0x6e2693c6f714dd 0x6e405281b5194a) (w 0x11861ee8460814b 0x105e1a2841714fd 0x48c4404ca58846 0x48c4644d29825a))) (q (q (w 0x9e45ef4d2b825a 0x344c3ce86a90dbe 0x1242696c67f0dee 0xcd46554d2f888e) (w 0xca6249848d0652 0x1e3219ac43f0921 0xc41b54cab8dda 0x320e64183511a63)) (q (w 0x34ce1b98c450359 0xdb269ac7610f3d 0x2d32641c3511906 0x9a466a4b4d8c22) (w 0x32b61a88cac9a6f 0x34e611482270535 0x34ee2c0813501d1 0x34d269ec34d06f5)))) (q (q (q (w 0x18dc4c64d3f8c82 0x350e3b287829a83 0x181c6a2c10b0b11 0x352613486a09a8f) (w 0x352e07d810d0929 0x1e0a6a6c4c709c1 0x130c52f4d4f8a3e 0x354e3018ad49aa3)) (q (w 0x26326aac10d0b11 0x16a46abc63f0c72 0x35662bc8d53027a 0x3c00a80191111) (w 0x3576133837c9ab7 0x29040078015112d 0x22403980d49abf 0x358e224848e9ac3))) (q (q (w 0x2b626b2c3930715 0x202c0da4ad98276 0x210c5428a729acf 0x28ea6b4c8991122) (w 0x35ae36086c70ee6 0x1dc26b6c0eb0b11 0x18fc2d64d6f8d8e 0x35ce3ac87749ae3)) (q (w 0x12cc27343d987b2 0x4d409d89fa9aeb 0x31ee09f8c7a8277 0x35de17c82fb0f19) (w 0x1b626bcc7ab15ad 0x1b663608823116a 0x20aa6b1c7b31ac5 0x169a191c3230faa)))))) (q (q (q (q (q (w 0x1f6c42f482b8992 0x125c011885f8952 0xd3c1c9836c9af7 0x35fe3d38ba29afb) (w 0x35ba362c6c50d11 0x89c14e4d6f8d82 0xb643bb4d818452 0x35ce1ea8d729b07)) (q (w 0x3352022c0450d41 0x35f26c2c2fb05ee 0x10c0224d7d87fa 0x361e28284a8808b) (w 0x1a1a6c4c6f70e41 0x13a42a64d8b8cfa 0x1b0c3c544e989d6 0x1d743c744eb8d8e))) (q (q (w 0x1bdc3d04d8d883e 0x36462b5871c9b1f 0x1bdc6c9c4c90d4d 0x19ee33d86889b2b) (w 0x3512362c6c10d89 0xd3c6b24d458af2 0x365e02c85ac9acb 0x9726ccc035093d)) (q (w 0x8414e4d9b8dc6 0x6400a88849b3b 0xb6c6c14d9f801e 0x368637b87a29b07) (w 0x1ab26a2cd451231 0x10643c74da38dee 0x36661178d989b4b 0x21ba6adc9df1ab5)))) (q (q (q (w 0x142c043854d0fd6 0x142e3ae878c810f 0x15362c585190c15 0x101c3f5c6e315ad) (w 0x2c42ac80d090df 0x2abe3d38aae9b4f 0x1b5a6d4c0190941 0x1bca6d5c847116e)) (q (w 0x15ac4834dad9182 0x36c621e879c9b5f 0x1aa23a4c6b70e91 0x21ba6d9c6fb0506) (w 0x544594db58f4e 0x36de5068019001e 0x1e8a6dcc73b0b11 0x31ec2d44dbb8e62))) (q (q (w 0x3ec5fb8cd298f7 0x169a669ca9106a6 0x4fc2d54dbd8996 0x2c7c4c64dbf8996) (w 0x169c2d586370092 0x370626585791aa2 0x11926e1cd8d1601 0x1d943c24dc5909e)) (q (w 0x372640481b89b8f 0x4ee09d8d570b59 0x372e2b5806709c9 0x298c5428bf906f5) (w 0x1ecc21e8cfa97f3 0xcac21e8ccc9b9b 0x1e3a666c7b3066e 0x2dd43434dcf950a))))) (q (q (q (q (w 0x2dd636985050ee2 0x1a826e8c5510a89 0x19f43598d370a5a 0x1bdc6324dd384d2) (w 0x37563d986f7199a 0x20aa6ebc4ab0b15 0x130c2d34dd98af2 0x377645386a09bb7)) (q (w 0x70606a81c1019d 0x26326efc4c909c9 0x3326f0c5510aba 0x2c42ac860b0402) (w 0x2e445e24de389f2 0x37963b287809723 0x36626f3c7551759 0x1cc43544de9802a))) (q (q (w 0x37ae3d686f70f36 0x13643cd87310d4d 0x37ae3d68deb0dee 0xde46f6c843115d) (w 0x178c1f28bce9bdf 0x2f865f08464979f 0x184630c8611108d 0x37c63ae834b1749)) (q (w 0x1be46f9c4c50d59 0x37de3e988169beb 0x357e52080191abd 0x294a6fcc7ad0e95) (w 0x18fc6ad4dfb950a 0x1e9456b4dfd8c72 0xcdc19582d49bff 0x8cc117836a9c03)))) (q (q (q (w 0x21be437843c9c07 0x36a2702ce010915 0xdea6d4c4c30996 0x1ca4703c84b14c6) (w 0x38261f28bcf08ca 0x2fe2705c0fb0941 0x2a42706c4230c36 0x12bc2734e0f8af2)) (q (w 0x130c31f85a69c23 0x2fe62128bf89c27 0x1aac353830f0511 0x170c2a8864a9c2b) (w 0x1a0636686809c2f 0x3866272802b09bd 0xdb270dc26918a9 0x353c6ff4d319a62))) (q (q (w 0x132c09f85ac9bff 0x387e2c084a29c3b 0x1d32710c7550f15 0xb840654e238f8a) (w 0x389e37e8bda9c4b 0x2a02714c6ff0f39 0x1e72715c6e10c06 0xdb2716c6ff08ae)) (q (w 0x3812717c10b080a 0x9b41bc4e059906 0x9bc1be4e318842 0x14a4293869c9c67) (w 0x34c01280d09c6b 0x38e631b85a69c6f 0x1aa271dc6f70d4d 0x1dca26cc6a709b2))))))) (q (q (q (q (q (q (w 0x12c412e4e3d87be 0x34c012809c9c7f 0x18cc64f402581a2 0x77c18880bc9c83) (w 0x218c4734e4383c2 0x391e3dc874c9c8b 0x31e2724c53909ad 0x40c0b04e4b8992)) (q (w 0xfe463e4e4d80ee 0x220263ec7b5087a 0x1dfa727c121024e 0x17e42c74e518f7a) (w 0x395636d877e9ca7 0xfc46748e010669 0x4c40ad4335994e 0x396637b8ccc9caf))) (q (q (w 0x2e0272dc3c70305 0x12c6594b8187a2 0x397636e87229967 0xd8a72fc0291819) (w 0x1ebc3a64e618fca 0x29a6534865e9cc7 0x39961c6804b02b9 0x21ce32e88730b39)) (q (w 0x35e2733c1310b51 0x1bfc674848b0e1e 0x1d5461c470f9806 0xa041c74c398c36) (w 0x1d545d588e69cd3 0x178c1f58a531757 0xc3c352828c9cd7 0x1eac60146a580b2)))) (q (q (q (w 0x39be3df83349cdb 0x34a2738c06f02c1 0x1edc3a64e7380de 0x4c45a785aa9ceb) (w 0x39e63d687509cef 0x220273dc06b0945 0x39f6090812700de 0x81c73fc12702bd)) (q (w 0x10f42464e8180ca 0x1240b04e839992 0x1c9c4394e8582b6 0x12cc71f4873975a) (w 0x2c1e3d98b069c7f 0x9725e4cbc90eed 0x23c06a4e8797ee 0x3a2e33f86909d13))) (q (q (w 0x16aa668c31319a1 0x38fc2c74e8d8af2 0x3a4602a828c9d1f 0x2a7e2018607153d) (w 0x1362559cab30cb9 0x132426f4e938cfe 0x3a5e2bc85869d2b 0xdba74cc4b10b0d)) (q (w 0x17e43c34e9b9d1e 0x3a7e2b387229d3b 0x11aa750c13f1d19 0x19da6c1c3e31b06) (w 0x8ac1bc4ea38ace 0x12cc2c34ea58452 0xdb41a98d989d4f 0x1f842d14ea986e6))))) (q (q (q (q (w 0x3ab606f84949d57 0x1744757cea70b12 0x10943f04eb18b92 0x188466d4eb38c2a) (w 0x126c24c811919ee 0x3ad637f87a099b7 0x19d2756c1051d59 0x1d0a75bc5c90b9e)) (q (w 0x12cc2c74eb98d62 0x27ba75ec1091d77 0x1ef45554ebf8962 0x2e32760c5c90b9e) (w 0x28043aa8425118a 0x19cc33881e90f62 0xf7c1a2849d0936 0x1252761c567171b))) (q (q (w 0x16c43a24ec58966 0x1a9a764c9e71d8f 0x3b363818ecb898a 0x27bc767c6b70d19) (w 0xeb411b82571316 0x60c1e6836d06e2 0x3b4624e8497092a 0x562769c6f70f35)) (q (w 0x359c43d4ed580de 0x3b5e2bc8a829acf 0x3a76ac0fd1da9 0x12540bf84b3173e) (w 0x375c00c4b9f93ee 0x27dc76b8d51173e 0x2f325cfcead0af2 0x126c1a283df118a)))) (q (q (q (w 0x14d45ed4bcd893a 0x38400c85ad0a7e 0x146425884951b52 0x2f344d28cb51522) (w 0x25843b787550f92 0x28042bc873f13ee 0x14662eb89d1173e 0x12546d480e10b55)) (q (w 0x27f4301858b0966 0x15e44fb89610a32 0x15e475685891d5a 0x26ec4f58ec713ce) (w 0x15e475745199d62 0x854105817e973f 0x3b662a786729d5f 0x126c24c8d670b45))) (q (q (w 0x269476189fc9acf 0x359c3068aa111ee 0x37c07384230232 0x7a41058eaf1276) (w 0x2e7c4f3816312c2 0x56c04083ba973f 0x34940708ec382b2 0x163c4b084b3092a)) (q (w 0x14645cf873f1d5a 0x2e7e4dd8eb113a2 0x3b6e37e86310f41 0x5fc0c080190796) (w 0x6400784949dbb 0x144c770c5551dbf 0x17ec76e4ee393ee 0x27dc3d88b570bee)))))) (q (q (q (q (q (w 0x344162809c9dbb 0x38400c80b108b2 0x396c76844598016 0x294c18c860d08b2) (w 0x214c542889f08c6 0x235446d893b11fe 0x7b40fb89a511c2 0x2e445e6877503d2)) (q (w 0x27f448e875507ca 0x27dc2fc85f70bf6 0x3b7450084250bae 0x3ac428c8b9f1dc6) (w 0x116675689bb13a2 0x14661e383fb0305 0x3aa447fc73b1969 0x3ab428c8b9f86da))) (q (q (w 0x8240ad45198752 0x29741e381811cb7 0x146407080e506da 0x58228ccead0752) (w 0x8240bf4a5d80ee 0x125452e8ed18426 0x125c11f8ece9dbb 0x19fc70a4ee3893a)) (q (w 0x1adc4f989ef0992 0x162a772c98b0d6a 0xbb412c4ee78962 0x2e5c34880771dd3) (w 0x27bc33f84b112be 0x262c35a86b713e6 0x5840708ed09dd7 0x2040ae4eed82ba)))) (q (q (q (w 0xecc0408eec9ddf 0x3bc60b7891c9ddb 0x3b92779c4030f05 0x3ab422c8eb11dda) (w 0x3bb47754ee58e86 0x14643a285b113d6 0x3b8228cc7431d5a 0x14644f34ee18ac2)) (q (w 0x116622c8eb11dca 0x262c28cc6b70e85 0x13242b38e189dcb 0x3bd635887469ddb) (w 0x1e8277bc4c909c5 0x1e1277cc6fd0c86 0x42424a47858c0e 0x1ec46404efb81be))) (q (q (w 0x3bf633f8b969903 0x3a778cef11275 0xf1c6808dff0c86 0x60c0bf82c9059e) (w 0x1d843d289f712c2 0x60c77d88f69bff 0x3a9c3998783078e 0x12544b087b90bf2)) (q (w 0x46430b8d668f73 0x4143038eba9acf 0x96c04d80369dff 0x5641d883b9040e) (w 0x43c755425b82ba 0x1d2a755c49b0932 0x1dc755825b15f6 0x15e430189e70c2a))))) (q (q (q (q (w 0x3b142c5858f0e6e 0x37fc1648a01084a 0x41477f818302fe 0x26ec24a87b913d6) (w 0x274422c89f91d62 0x6b4017858c84b7 0x1d940c282031df6 0x1eec24a87830e66)) (q (w 0x96c75886070806 0x228a201c45913f2 0x3b4424647b98fca 0x60c1e383cb076e) (w 0x3ac412d87bb0806 0x1d4212dc45913f2 0x130c2d54403876e 0x100e3dd840295f7))) (q (q (w 0x16226ffc5f913d5 0x81c52c4eab8c06 0xee404082ba9d8b 0x98c11b823f1316) (w 0x298c5918bb706ba 0xf74232884b109a 0xec41b64ed1868a 0x1e94321879e9e03)) (q (w 0x10942118a011276 0x3b444d247a58832 0x12c40fd89ef1e02 0x3c0e303858b123a) (w 0x3bc60fa81fb1de1 0x39407380df1e05 0x39c2c48dff0f4a 0x2744755801901be)))) (q (q (q (w 0x39c06f89f70806 0x37c0738ce48f4b 0x3aae78089a49bff 0x37fc4f58f030b11) (w 0x39407380df084a 0x100c4e84dff9402 0x29fa201c7611bfe 0x21ee2d1887b1086)) (q (w 0x1d2a201c4030f49 0x39c06f85890ef6 0x3ac44dd825b0806 0x162212dc45913f2) (w 0x6ec0b044038a9a 0x153603b81bb82ba 0x1e7c0e781bf02b1 0x1d5450080770f5a))) (q (q (w 0x15341db89d1179a 0xf1c1e58f01134a 0x39c251818302fe 0x3ab420187330e76) (w 0x27f44b0891d0bc6 0x7343cf41bf93d6 0x359a0e6c141039e 0x7a40ff893b0846)) (q (w 0x28043d681cc839f 0xec44d28bcd0eaa 0x1dc0e7816102b2 0x3bec12d89fd02c6) (w 0x1ccc22c89f9092a 0x7364dd857913ce 0x153677d83b71db9 0x27440e685d71d75))))))))) (q (q (q (q (q (q (q (q (w 0x125477d8eb10a9a 0x3bec547845913f2 0x37e450041cd892a 0x1e9619e80d48a9b) (w 0x6fa6ffc3190571 0x11644fc825b039a 0x7364f589bb1d62 0x28044f3863d0b51)) (q (w 0x108c1ef8b911ace 0x56c1db89d11de2 0x16242eb80e102c6 0x66c00c8eab01ce) (w 0x24ec2c48dd7033e 0x73407380e502de 0x26ec4fb81bf1df6 0x27f422c89f91d62))) (q (q (w 0x1192072c9eb04b6 0xc8423440e79c0e 0x6fe2648b1e8337 0x2b720e6c9f71dc1) (w 0x46443d425b8eaa 0x18b449d89e70846 0x183424d84990c6a 0x1d54722825a90f7)) (q (w 0x183443d8a0115bb 0x359e1a2849d0936 0x304267ec75319f9 0x1f0c3a54e0787ca) (w 0x126c1a2872e9d57 0x392397c755093a 0x39622c89f91d56 0x36f222cc4d10b59)))) (q (q (q (w 0x202442044d18af2 0x15e40978b289d5b 0x3b7663189d09d63 0x392770cc0913f9) (w 0x14d400a4ef19d62 0x14d42bf80149df7 0x139458f85ab0b5a 0x1a4a780c04b00aa)) (q (w 0x3c043554f038db6 0x3c1602a85aa9e03 0xeac4fe872f1349 0x1edc4fe472f8f76) (w 0x23b439789d104b6 0x1cbe30a874f10f2 0x7a40e78ed11239 0x24740fd8ed0839f))) (q (q (w 0x27bc0e781590202 0x269427184250962 0x313c266806b13a2 0x1cbc2d1810f076e) (w 0x126c24c86150e9e 0x73c3e189ea839f 0x26ec6fc874b1402 0x3bc44f380e502c6)) (q (w 0x27f412d89d0839f 0x52397c7b70f8a 0x49c0f247bb8ac2 0x2e2a768c0111d5e) (w 0x27aa783c8af1086 0x9a45d24f099d56 0x26944c58425068a 0xedc1d883b913a2))))) (q (q (q (q (w 0x1a42785c6150eaa 0x185412d4f0d8962 0x3c461a2835e9e1f 0x2edc0dd81071349) (w 0x3c2c21288431276 0x27f44e888ef19b6 0x9a43db87c50e5e 0x1eb450041bb8c2a)) (q (w 0x30ec4c5806b0376 0x1cbe075835e8377 0x27cc78481bb0e95 0x26ec77889e7039e) (w 0xecc15e41bb81ca 0x1dec1b641cf80d2 0x41c65a858f0e76 0x3c2e76389f89e13))) (q (q (w 0x60a789c5791aa5 0x2c622e9c7650ba6 0x3c5e2bc8f158202 0x1e0a78cc4cb163d) (w 0x17242c44f1b8e66 0x3bc47644f1d8ba2 0x60a778c1bb13f2 0x174c3c183c71d82)) (q (w 0x133427145d38bf2 0x443de85d29d83 0x174e77889eb01ca 0x19e433a851b1df5) (w 0x394c39987bd0efe 0x8540808f1d0b12 0x174c30080e513ee 0x5fa2e9cef113d6)))) (q (q (q (w 0xdea77dc5cf0c5e 0x19d2756c1b51d5a 0x2d0a78fc7c1043e 0x159c3394f21825e) (w 0x336c49d820b1e47 0x3c962e485cf13fa 0x17242e787b10ce9 0x292c57389e89e4f)) (q (w 0x82c10a893b123a 0xd141ef8f271e53 0x3c945008aa1134a 0x279c2e485d113fa) (w 0x3fc4d245d19e42 0x5642d68d671df6 0x1ac008812f0996 0x280458f8d069df7))) (q (q (w 0x15c093893b19b6 0x56266dc06b13ee 0x359c4d28cdb020e 0x2c7c00a4cdb80d6) (w 0xf2c7688053016a 0x27dc080817f0306 0x3bec4f38cdb00d6 0x37fa0c1c0111d5e)) (q (w 0x212c1ae8463046e 0xeec41d8a631646 0xd6c1a283df14fe 0xdc266dc42308be) (w 0x26941d685fb1d1e 0xb241e683c719b6 0x49c49d817f030a 0x60c0b0815900aa)))))) (q (q (q (q (q (w 0x3abc0358efb13ce 0x174c2e8801113fa 0x3940dd8ef113d6 0xf1c24641839376) (w 0x49c1bd817d0832 0xf36008815f021e 0x262c771895f13dd 0x28043da83cd0766)) (q (w 0x298c46281650eaa 0xfac1af882d1066 0x4044d2891d068a 0x127424d80eb020e) (w 0x341a1e6c06b043e 0x17ec52d86750ab6 0x28043da8eb702fe 0x279c49d89a51406))) (q (q (w 0x58409781270752 0x444fb83cd02b2 0x13820bfc06b043e 0x27421e6c55b095a) (w 0x174c4fe818302fe 0x6ec4fc8ef113d6 0x128a072c9bb01ca 0xa426f857d009a)) (q (w 0x257c2588e99172e 0x3a620bfc9610ace 0x540e641838af2 0x736258858e8377) (w 0x1cdc74c45d1820e 0x32e4354417f82fe 0x234c4728aa08ba7 0x160407448e592c2)))) (q (q (q (w 0x296e09280f506a6 0x262c04088e509cd 0x1d0c35886b713e6 0x5fe0bf89ef0ace) (w 0x23965468b430029 0x2b425a1c57d0b11 0x1d947004cdb8af2 0x37fe00a8ede9acf)) (q (w 0x6ea6f2c6db1bc9 0x6ee289855513ee 0x1c7a6ffc9f71bfd 0x3b944f74307860e) (w 0x41c1d681609d5f 0x2045714eb78102 0x1ac44f984c51da3 0x17ac2fb8dff0e86))) (q (q (w 0x5fe0bf8eaf13de 0x128a22cc12f08b1 0x352c773857d00ee 0x257c25884df009a) (w 0x269a6a5c56712c2 0x352c0bf4eaf80ee 0x132c1e688e482ff 0x3b9a1e6c06b025e)) (q (w 0x18cc33948e58afa 0x3b7e21284629a97 0x3b8e31387670ba9 0x3bc629a85370f41) (w 0x1ad44f789ed1315 0x27b626289f30d62 0x27bc35b80811315 0x27b426f84e50962))))) (q (q (q (q (w 0x1d0c2fb85eb1bfe 0x2f363aa8bcc93db 0x6ee4f685eb0375 0x3bac261808109c9) (w 0xf74794874313ce 0x85410f891d13a2 0x155433989a5068a 0x2e5468549ed8376)) (q (w 0x28044f38b958232 0x18cc318862b1276 0x126c24c89ed0c1a 0x12645ca49ed934a) (w 0x1ac2734b958936 0x41407b84951a17 0x37fc578855b0956 0x5fc4f681bb0c52))) (q (q (w 0x87c64d4efb9376 0x189c4e88dff0f6a 0x24ec5ca8a0110f6 0x27b44d281bb1df6) (w 0x21ee30689bb02fe 0x126c3aa8e4514a9 0x3c4c4fe4a55893a 0x24ec5008dff14aa)) (q (w 0x279c317862d0c4a 0x26941a2860d10f6 0x21ee4dd817f13da 0x14542c387330efd) (w 0x15ec5a8493b8a22 0x40448e4a559bfe 0x3ac416835f07d6 0x17543a98589118a)))) (q (q (q (w 0x2e5624e849b0af6 0x2e3433887c713a1 0x21ec5ca8dff0ac2 0x26941a281bb13da) (w 0x2e3607289bb02fe 0x24744e883dd1e51 0x156c0808f1f0ce6 0x2e560dd834515e2)) (q (w 0x29545ca8f1313cd 0x27b443d8b8d13fa 0x5fc4d281bb01ca 0x132435640e59376) (w 0x6ee212837a82ff 0x2f34500487b868a 0x3943a589f893db 0x39607289f90f86))) (q (q (w 0x125252ac57f1b79 0x3a9c2c48b8d81ee 0xd725cac5eb0af6 0x16045684bcd87be) (w 0x13247808e149c8b 0x2e360828b8c9df7 0x3bea780c10f06f5 0x27b44e84f258cfe)) (q (w 0x2c224f6c7c50f5a 0x21942eb87e50e5e 0x27f43aa83df13da 0x1f143db8a0113a2) (w 0x26941a2874b1bf2 0x26ec24e849b189e 0x126c30a8adc8e5f 0xd1407289eb093a))))))) (q (q (q (q (q (q (w 0x1cbc4f3854d1376 0x1cbe04089628a9b 0x3b842a68c4f1349 0x404584454d9dba) (w 0x159404880d49377 0x27f62a8872093db 0x2b7639185370e35 0x154476ec4b109bd)) (q (w 0x13142724ee18986 0x3ca60fd84649e4f 0x13da795c74313f1 0x49424a4f2d80d6) (w 0x3ae44f94f2f825e 0x27bc2598f2f15a2 0x279c2bc8ee70b16 0x27e407289eb0b62))) (q (q (w 0x132c2714f318a9a 0x161424a8f3380d6 0x16c44f3810501ee 0x15344fc80e513d6) (w 0x15344fc87451e62 0x2e0e0828b829e63 0x354279ac06b02b1 0x13343534f378af2)) (q (w 0x15e479885889e73 0x3cbc59484949e63 0x15e4798810501ee 0x27e407289eb1d92) (w 0x41c58440e58a9a 0x31e479684e28a9b 0x27dc4b08da91bfe 0x54c5454b2981ca)))) (q (q (q (w 0x3cb60988ad10102 0x12541ab80f701d1 0x15fc2d48dbf0b9e 0x2e6c07281311652) (w 0x16047968ee69653 0x2ca4035849506ae 0x15fc2d44b2981ca 0x3cbe35a87429e5b)) (q (w 0x13244f983a11316 0x3cc6072807709c6 0x3cc479dc10502b9 0x27e40988b2900ee) (w 0xe32594c0e51852 0x3ba43484f3186ae 0x3cf639b8ee98d2a 0x1d0a79fc56709cd))) (q (q (w 0x16c44f58eeb9dd6 0xe944fc83a10e8a 0x2ca44f380e5072e 0x3d0e2a784e69e83) (w 0x3b227a2c5b113d6 0x1cdc72f4ec99652 0x124091858b092a 0x27aa0a2c0e5028a)) (q (w 0xf742324e5f9d92 0x41468f8f3c9d93 0x163c2e8857d0286 0x3d0407289611d32) (w 0x1ac47284f68ba3 0x139c6ff8077029e 0x174433685eb0bee 0x3dc27b45d192c2))))) (q (q (q (q (w 0x51403b806b02b6 0x17447a089611e8a 0x397c59489e70e8a 0x19b607b88e4828b) (w 0x2396096806b02bd 0x414594c5f715e1 0x2e5424a8dff1e8b 0x17440a2866d11ca)) (q (w 0x5167a080e51cbe 0x51424ac74f13f1 0x4b473241459e82 0x1b6c3d3877e8ba3) (w 0x3b1c24a4b958ec2 0x37fc1d28f0a9bff 0x3b944fc4dff81ca 0x397e07283a50742))) (q (q (w 0x3946df8b8d0b15 0x37fe6ff89e70af2 0x262a732c443071d 0x1ac435b89f304fa) (w 0x230c4f54ee581ca 0x3c2e07283a51bfe 0x159c7a0c08109cd 0x27bc35b898b1e8f)) (q (w 0x27e46ff89eb028a 0x3c2c79541459e16 0x17e42c34145828a 0x3c2e13e838c9bff) (w 0x56c66e821f1771 0x233c5fb8035137a 0x5144fb8961020e 0x5724fbc0e5069e)))) (q (q (q (w 0x39da66ec02b0066 0xe3a795c04b009a 0x3772417c38d105e 0x3b944c589f311b2) (w 0x1264131827b050e 0x20bc072849d092e 0x3ac4e8891d07ba 0x5740f4821f042a)) (q (w 0x12c44f7806b11ca 0x258407284b3137a 0x2047754497828a 0x26f424b8b8d02ba) (w 0x25844fb89a50966 0x3baa24bc14501ca 0x39424b83a1072e 0x2e3472f815c892f))) (q (q (w 0x16ac6df89ef09b6 0x279c09885790962 0x39424b89eb0b62 0x13cc3254497828a) (w 0x125c61489f8905f 0x185c2cd449781ca 0x125224cc49b0932 0x3afc72f84970e8a)) (q (w 0xe9473a4145828a 0x125e040815e892b 0x9622cdc72f02b9 0x5d4074472f85d6) (w 0x5dc1e741758b06 0xe541288bb2879f 0x269603c82ba923b 0x389a4e8c3df08c9)))))) (q (q (q (q (q (w 0x27be3d884ef0aaa 0x32b24f9ca7706f9 0x2f7c20289f7889e 0x2e3619c832d05aa) (w 0x16b42d484d51c3d 0x2e1c32a8ba4995b 0x37762128755171e 0xdae128835106d5)) (q (w 0xaf2577c32515dd 0x135a70fc279064e 0x137c273853b009a 0x397e01a82589c4f) (w 0xda415f83050575 0xbfc13843699752 0x23ca138c69d0d42 0x371a34ec1fd03ea))) (q (q (w 0x1f726e3c2d507ee 0x1eea75fc57d01f6 0x2cc460147bb8a9e 0x3bae1e182d49dcb) (w 0x3d263c1877f05e2 0xe3c02781290175 0xd7a028c051073a 0x15fc71c40bb9226)) (q (w 0x38e60938b169227 0x2dee3aa83eb16f5 0x2b527a5c3e90ee9 0x35741234f4d8bee) (w 0x20943eb88110236 0xb743bb4811904e 0x299c59183e906ba 0xb14167840e85bb)))) (q (q (q (w 0x89c1158bcc881f 0x254c1ef8bd1179b 0x3576128896c97a3 0x2eb27a7c7bd12d1) (w 0x21227a8c5e307ca 0x4f44974f5381f6 0x3d5e09885aa9eab 0x21227acc10d1a35)) (q (w 0x48c4244f5b9b7e 0xd3c2cd4f5d825a 0x2476083891d072a 0xd3c48e8f591eb9) (w 0x40c424491d872a 0x1d0c4bc4f5f81ea 0x3d8e0f684649ec3 0x1c727b2c56b09cd))) (q (q (w 0xa0c6464f678ace 0x323428c896c991b 0xe644bc834f19a2 0x25c2646c91d129e) (w 0xe644bc8c8d1e5e 0x32361cb891d129e 0x26027b4c5791dcd 0x175c5d34f6b8eaa)) (q (w 0x3db63a28978974f 0x19b44244f6f8732 0x15b410e80d29ee3 0x2b4e569859c9ee7) (w 0x1fe27bac56909cd 0xa323fcc3970262 0x1ac1c688491c96 0xd3c1cb813100ee))))) (q (q (q (q (w 0x1fe63fc8c8d123a 0x212403b8f43001d 0x17dc65a857d0ba2 0x2fdc74d8e3f0bd6) (w 0x25a41cb8107119e 0x25d43fc89650b62 0x24741cc8979069e 0x3c42443999ede)) (q (w 0x1fe668380190ba3 0xdda48ecf2b02bd 0x3aa4497891107a2 0x139c087812b042a) (w 0x2042b3815d02c2 0xe644ab822b0452 0x17e42a64c8d9ebe 0x3a6e39d836e9c97))) (q (q (w 0x43c08c8a95125d 0x322e1128c8a9e87 0x1a41058f5f02b5 0x43c08c8f43125e) (w 0x35727a1c39912ae 0x129c36888cf0d16 0x33947298a7b0e76 0x20ec44e81070bf2)) (q (w 0x89c115822906fa 0x3d0c1cc8957045a 0x1a2e72589651916 0x139c5d48f5f1d51) (w 0x159c0408e1f11a6 0x25d411286b112e2 0x29ee3458e4712f2 0x32f465d808106d1)))) (q (q (q (w 0x25d411286db0d26 0x29ec1b4c96d04a2 0x1bec5d48ea894f7 0x1b6c38c8f5f0d22) (w 0x25b42b3867f11a6 0x253c35a86b712e2 0x25d4112868b14f6 0x1a2e3de8e4712f2)) (q (w 0x24bc53dc6351689 0x298c5c58c011302 0x2d161158229102e 0x322e00a80191091) (w 0x14842e18cbb801e 0x35433b86790a82 0x23d410e856d1ee6 0x34e402e83190642))) (q (q (w 0x1ef44ba8b451b02 0x1bec6f282d4968b 0x1a4c38c836704aa 0x25b42b3867f0db6) (w 0x2d1435a86b712e2 0x25e44a7895b0f7a 0x1a2c1d883ad0752 0x25d41128e4b12ca)) (q (w 0x2e5a1b3c39912ae 0x3b3c4b6468b8e6e 0x259465f84a70962 0x20ec44e87450b62) (w 0xd9c4b4822d044e 0x34e637b8c02968b 0x24bc69f8ec712c9 0x2e2c20c84231302)))))))) (q (q (q (q (q (q (q (w 0x253c4ad8b451d4a 0x8ac11483ad0752 0x1d2c4bc836712d2 0xda25a2c39912ae) (w 0xcec70243698d62 0x8941fe848b1962 0x322a69fcb4512ea 0x3c4c70785f11aa2)) (q (w 0x16c44b2854d0af2 0x1d141b3896912ea 0x322e3a589791302 0x383c09781251091) (w 0x16c44b28d5d99b6 0x25e4702c7451b03 0x391e1b389690e96 0x392e11582291715))) (q (q (w 0x89469f8d670915 0x2d161fe8b4512ea 0x129c4b686b10d19 0x41c2bc8cbf1dce) (w 0x22743a285b112ca 0x10647528d3f9076 0x255c1168227168a 0x25e41b389690732)) (q (w 0x2d1672389710e96 0x2d144ad8d3f1c95 0x89c6458e4712e2 0x25a41cc8957045a) (w 0x2d163a5897906ce 0x322e5a287b71ed9 0x25c269fc7b712f1 0xeb44bc8d8106d2)))) (q (q (q (w 0x2d143db836712d2 0x360435a897086d3 0x25a41b4894f1a7e 0xd9e6458b4506ce) (w 0xd9c5a287b71ec1 0xda641e878c86cf 0x32ea2e8c0150ba1 0x2d164ba86390c7e)) (q (w 0x1e2a645c21f0921 0x25e269fc7550c2a 0x36066278d679d8e 0x24bc48883e506ed) (w 0x3d0c623820b042a 0x25f41158229075a 0x41c1cc895706ce 0x3dc21bbcd8112d2))) (q (q (w 0x25c44b688d31d5e 0x1d0c35a86b71c8f 0x36044b48c4f12f2 0x2f0a1bbc377129e) (w 0x183431689810eaa 0xd9c4be822b0452 0xddc4b2839912ae 0x2f0e6278f6086cf)) (q (w 0x25944ba83cd1919 0x253c4b683ad06ee 0x25e45e186b50d62 0x2d1411143cd989e) (w 0x10140af85ad163e 0xa441b5812f0996 0xccc19e832705aa 0x94404082bb057e))))) (q (q (q (q (w 0x1ac44a7896d075a 0xe644ba82250d6a 0x259422f8c4f12f2 0x1d0c4b883cd06ee) (w 0x25a21e6cc4f12f2 0xf3462789791c0a 0x21241d68d1a9787 0x1cec39b8f5f1c2a)) (q (w 0x16b42d3812f024a 0xd9c1bb8965079a 0xf3426483991786 0x521b3c37712ca) (w 0x41c62343778a7e 0x25e42d88969043e 0xd9c4ad83a7189e 0x259462789790e8a))) (q (q (w 0x313c7b643999aba 0x2f0e2be8cd2879b 0xea410f8e4d1092 0xf342d8896911a6) (w 0x313c4bc82250732 0x35744b2836712b6 0x1ecc37b8af48733 0xe9c1f6836a879b)) (q (w 0x32f465b884886d7 0xadc15f804b1a1a 0x25d4112836b15de 0x9441b3895b074e) (w 0x32340138f52991b 0x2bbc15f82b70096 0x8941d3825106d6 0xade1b3895b12ea)))) (q (q (q (w 0xadc1b3cf2f129d 0x313c4bc839912e2 0xadc75c896c856f 0x313c4bc839912e2) (w 0x2fbc21e8c98856f 0x24421b5ce831992 0x4041b1839987d6 0x254c113822b01d6)) (q (w 0x1b4c2544363856e 0x89c000868d0d12 0x318c4bc4c8d845a 0xecc6234cb78d6e) (w 0x323465b894f19a7 0xd8407887f310b6 0xfac4ad89110426 0x14000822b07be))) (q (q (w 0x227415b8953044e 0x25b41ae8b2306c6 0x254c113822b1dce 0x65918363056e) (w 0x21b1c44316c9 0x8ac11688630ade 0xadc5e689528fe7 0x218e00a884890b7)) (q (w 0x25d430285f31975 0x1b442a8868f18b2 0x25c437b8d130e42 0x89c773896d0d62) (w 0x260419d87b3045a 0xd741f589110eaa 0xadc4a982270456 0x27f2347c85b12b6)))))) (q (q (q (q (q (w 0x94c43149fd8dfa 0x1ac44b68b970dba 0x1c8439186f712e2 0x15f42bd873712ea) (w 0x15742e8486393fa 0xcec3d989fd10c6 0x17462be857b12ea 0x218e13f84cd0d55)) (q (w 0x174434780eb06c1 0x89c115885b12b6 0x1d544c082b712a6 0xed442d895a8ba3) (w 0x17462e889790e9e 0x36c2347c7af0e95 0x19fc34886df0f66 0x25c44b686f70962))) (q (q (w 0x1a3c4bc86b50d6e 0x17444a7885b12b6 0x26043a98975044a 0x2c8c42d45d18eaa) (w 0x1ebc347895a8f5f 0x1d0a347c7551302 0x1a3c4bc889d0ba2 0xafa2e8cb230fe6)) (q (w 0xb54347c0750496 0x9ec13a8aef1092 0xe2c1c7835706aa 0x1ebe2218975044a) (w 0x414424805315c5 0x7840f2815901be 0x25a410586350102 0x25e41dd87450b62)))) (q (q (q (w 0x256c5e089811bf2 0x3a9420c82b712a6 0xdf408c892f021e 0x8a42e8883b12ae) (w 0xa40ac46358456 0x1a4436f8259020a 0x25b433f84b1172e 0x1d0c35a86b712e2)) (q (w 0xedc104894f12f2 0x43c49786350766 0x8a44ab837d0232 0x174441d82b70456) (w 0x1adc72389688c6b 0x1d143a185b10d6a 0xe841d2894f12f2 0x16c42cf46358c6a))) (q (q (w 0x25a42b784bd021e 0x3abc77384e302ba 0x1b7c12c81050052 0x19fc2588b970d22) (w 0x1ad435b897112da 0x255a2cfc2b7129e 0x43c7ae87f386fa 0x2d6c42480f702ba)) (q (w 0x25b425986b112e2 0x2042b3895f09ce 0xadc11582290b3e 0x25a431a88751076) (w 0x167e3a185d11d8e 0x167c4bc86350e9d 0x18d637b84d88b3f 0x31625a0c3d11681))))) (q (q (q (q (w 0x30244be4b5b81d6 0x29ec4b44b658b3e 0x25f45e089811d8e 0x254c5b289790b3e) (w 0xdf408c892f056e 0x32ea53dc22b0452 0x19d449d86330c52 0x24ee4ba85f90cf2)) (q (w 0x25a262cc6ff19d1 0x82449d8cb79d8e 0x4644978a7b12b6 0x25f4115822906fa) (w 0x29ee5b289790b3e 0x34362cf87bf12f9 0x26026aec08102b1 0x34344ad8bc10f4e))) (q (q (w 0x167c4be822914f6 0x3d3a53dc2b712a6 0x167c4be87450b62 0x3392686cb6512f2) (w 0x32dc6c0c5f91e36 0xd7407583d11a1a 0x29ec41d8b2315f2 0x167c4be82270456)) (q (w 0xadc4a98b6512f2 0x2be65b28d6694f7 0x3c7c686c5350cf1 0x146c4ad8015043e) (w 0x21244888dff07ba 0x40407b87330ec6 0x360474e8783020a 0xadc4a9897507a2)))) (q (q (q (w 0xe7419a451b8bf2 0x359e4ba8225043e 0x1fe26c0c42b08c9 0x14fc370862712ea) (w 0xbc45988ee51a6a 0x25d411287a91502 0x82c49d47f98bf2 0x19e42b488f49277)) (q (w 0x24bc6c081e903e2 0x256c3fc89811276 0xd74591884d1ace 0x2be44b485f90a36) (w 0x167c4be82270456 0x29ec4ab82b712a6 0x41407b88488a37 0x167c3de897c8ff3))) (q (q (w 0x141c2f4451b8a36 0x25e428d8cb68b3f 0x83c57b451b96ca 0x25b435889708bd3) (w 0x52479888489277 0x9f415e81cf00ea 0xadc5e84a7b8676 0x3a9c07c8f5a95f3)) (q (w 0x24445e285d71612 0x1f945d0895711c2 0xf7c5e687551bba 0x1eb44be89691302) (w 0x8ac11487b70f86 0x146c4b28579044e 0x2d963a582b712a6 0x2d965b28c6312b5))))))) (q (q (q (q (q (q (w 0x2f361d9807502c1 0x138a5e8c9751975 0x391265bc4b500ee 0x15fc1bb4cbb824a) (w 0x32cc56885ad163e 0x32dc65d8849025e 0x25d433f84c90d4e 0x1fca1bbc51b12ca)) (q (w 0x8ac114810f0262 0x1c223f9c51b12ca 0x1c6c3918cb78a6e 0x10e416a86e31acf) (w 0x36c64ba8225087e 0x122c1c7827519d1 0x89419d87af1b62 0x25c41b3839d12ea))) (q (q (w 0x25b23d7cb6512f2 0x2d944bc86b706ee 0x29ec4a7874306ef 0x8941ce83350f5e) (w 0xcd65b2897912ea 0x26041048435125d 0xddc5b28f608f5f 0x34e43d7849094f7)) (q (w 0x14e400c47af8832 0x17c44248cad0b56 0x1d42bc85891bae 0x2afc075815d00d2) (w 0x253c1d9833b0f5e 0x25d4112822914f6 0x259415b8953044e 0x1ebe19a89570a36)))) (q (q (q (w 0x29ee1d980eb1ddd 0x24bc21a870f1301 0x2afc20c84910412 0x8a41d9833b14f6) (w 0x254c1138975044a 0xd9c19a8957056e 0x2d944bc87af12e2 0xd9e78b8910866b)) (q (w 0x89c115835d07ba 0xadc4a9851b12ca 0x24441ee8f288e1f 0xadc4a985791e2a) (w 0x32823d7c51b12ca 0x7b447a892f0ada 0xf7423281e903ee 0x146c4b282b712a6))) (q (q (w 0x1ebc4b4836711eb 0x25943878b23109a 0x1c3e19a895b0a36 0x2f4437086030efd) (w 0x25943b0863d0c6e 0x7ec5fe47af8a36 0x1c8c4888b230632 0xf44289860906ba)) (q (w 0x89c11587810efe 0x182637082b712a6 0xc143c382e30681 0x2fcc63285130aca) (w 0xe441d080590d4a 0x1ccc39a85ab0716 0x25a437086090e62 0x24bc4ab862f168a))))) (q (q (q (q (w 0x1ebc4c0842b084a 0x106428d896512ea 0x30f419a895b0e1e 0x2a3a19ac51b12ca) (w 0x146c4b286098af2 0x8ac591836101d6 0x20ec11382b712a6 0x4bc09287f31092)) (q (w 0xcd628d8965066a 0x158637085610e45 0x1a9610e856d0ced 0x1c6a19ac33512f9) (w 0x1e2c23586ed0632 0x1dcc32986590da2 0xf7c3aa8bc50e8a 0x20b454282b712a6))) (q (q (w 0x1f944708b23109a 0xcd45b2897910b6 0x336c773893a8ca7 0x1d0c3f985790202) (w 0x2d944bc851b12ca 0x25943f98cda8e1f 0xc6463247af8a36 0x7d4351846b0dda)) (q (w 0x25c431b8bd1097a 0x30f46a885ab125e 0x1fcc76b85790f5e 0x8b411486531302) (w 0x254c1ef851b12ca 0x20b45a48a63056e 0xcd442d8b23109a 0x2be467e87748ca7)))) (q (q (q (w 0x3a8c33881e90bae 0xf7c28d89650c5a 0x1f9447082b712a6 0x25a42b3833510b6) (w 0x175c0c148498ca6 0x25b44248981178a 0x146c4b287430d62 0x238415b895307be)) (q (w 0x2d944bc885b0fca 0x3d5466d492f866a 0x22342f388f50856 0x255c28785bd0aee) (w 0x392c5e28773118a 0x8b4002822b0eaa 0x254c1ef851b12ca 0x21344168a63056e))) (q (q (w 0x216c3f288e11646 0x25c43298969066a 0x21244c04005925e 0x17ec57b4005800a) (w 0x1c3c48845778432 0x8ac0008ba11076 0x15e415b8953044e 0xe62000c51b12ca)) (q (w 0x22bc3f2835d0e1e 0x1fcc2d584bd0d46 0x8b4113822b0452 0xadc4a9851b12ca) (w 0x1bb46668c64845b 0x16a431b822d17a2 0x256c4ba82251aa2 0x146c4b28579000a)))))) (q (q (q (q (q (w 0x20ec3d789710fe6 0x47b583350ba2 0x17ac5e8422d866a 0x323c57b83998bee) (w 0x8b44b4851b12ca 0x1bb436887188b7b 0x26043aa878b0ee6 0x146c4b2860d0c5a)) (q (w 0x23844168a850ace 0x24441f5835d0fca 0x8b44b485bd0432 0x89c19a800512b6) (w 0x1611582b712a6 0x143388ddb0731 0x8b44b485670af2 0x1efc002c51b12ca))) (q (q (w 0x1f1c0008968845b 0x14116897d0eaa 0x130442a88568003 0x335466f8c8d0a5a) (w 0x146c00182290d62 0x25b44b88b6512f2 0x25942bc8ee719b6 0xd9c4be40038a36)) (q (w 0x8b61ae885b07ba 0x8ac3f9883b1646 0x254c28d8965044e 0x20b41164335856e) (w 0x146c4b282270456 0x44ad82b712a6 0x255c1d08eee845b 0xcd41168a631716)))) (q (q (q (w 0x44ad822b0452 0x25921b3c0eb045b 0x8b43fc851b1b7e 0x20b45318b8b12ae) (w 0x8ac113836706c2 0x254c000895b0452 0x3b244884399856e 0x59c07e841903d2)) (q (w 0x1cec2c08d1f0716 0xcd411683a10732 0x298c4268b8b12ae 0xd9c1b0882d1646) (w 0x8ac114800112b6 0x146c4b28227044a 0x2592000c2b712a6 0x256a113c51b0af2))) (q (q (w 0x3cea116c85b0f66 0xd5c13d84f100ea 0x18f41c5838f17a2 0xe842d487970c6e) (w 0x259411282270262 0x44c080050a36 0x26043d38004844b 0x132c3fc42278002)) (q (w 0xdf408785ab0006 0x20cc5318b4902ca 0x255c1158229105a 0x146c4b28579044a) (w 0x25f4116822712fa 0x44c08005044e 0x1ad41bb89708003 0x44a78b6512f2))))) (q (q (q (q (w 0x65b289790e86 0x3482001c7a71a71 0x1ac466f40058f62 0x89e0f68460844b) (w 0x2f0a114c7610825 0x13ec4f7422b802e 0xade1c98cc4845b 0x349219ac7b111a1)) (q (w 0x7ec5e74367820e 0xe662838b7486ef 0x21ba1b5c7b306d5 0x13bc6f144138f66) (w 0x192427c864c88c3 0x13ee3598d368983 0x288a27ac4f51ba9 0x31da28dc6b50d6e))) (q (q (w 0x19f420545bd81ba 0x174600c8de88817 0x181c0858a791621 0x36402288368bcf) (w 0xd841ae82f9077a 0x1f945db837d0536 0x9a41a28843103e 0xb641ae43bd8002)) (q (w 0x207c3f283bd0536 0xa6a16cc269068a 0x1acc6c283011bee 0x1f5a1dec4fb04d2) (w 0xdf4011804501b2 0x227453183610d1a 0xd1440c88171646 0x8fc33e837501ca)))) (q (q (q (w 0x192600082690d66 0x1f9416c801d06c1 0xb661ba80e5068a 0x7c326c50d0951) (w 0xb64451868d0d12 0x209c42e8649053a 0xef433e82690d66 0x13ec361823f068a)) (q (w 0x15d443246538002 0x216425445758ebe 0x217a254c50d10ce 0xb6c32984a90aea) (w 0x228c34686890a1a 0x374c1ba80e505b2 0xf414d84fb0d86 0x9a435986a1053a))) (q (q (w 0xd8201ec0010cfa 0x1a0439e42d9848a 0x298c53089f28953 0x1a8e2b486788aeb) (w 0x1c3e1b087b90d19 0x367a3afcbed0d3d 0x101c3c347af944a 0x1f1c2bb47b98dc6)) (q (w 0x1a413d82ba8aef 0x4bc09288968fe7 0x20de35b899e8ff3 0x1624424c10d1c15) (w 0x44c1a6837c90ab 0x21660818e70869b 0x216e09280f502b5 0x217e0838e87119d)))))))))) (q (q (q (w 0x2a42432c21f02c1 0x21be1d48f590e76 0x13f424f860b0b19 0x185c509488d89e2) (w 0x18544a648d18c36 0xad2468c8d1127e 0x484463427784ee 0xabc0b042b5824e)) (q (w 0x20415e42af8906 0x41c1d482af11eb 0xb541878af4855f 0x2bbc13b82d49223) (w 0x100c44684ff00d2 0xfec119873b06a6 0xdbc1fc83fd07da 0x21bc1d4810706e6))) (w 0x4ef 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,35),(1,140204712976574),(2,140202833838287),(3,14794586003383372529668),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(18,515044718053547161499015979150),(30,59488956659663841706005026728650768388),(34,13208337187768711176199),(40,7600927857562304512143),(67,2988723844902211919876),(76,108313439240333),(80,3189150858733221330172583010611119795462086660),(82,26125523834744210752942738446213621525698821931025),(86,38884340957047103400135936313234882695),(93,419245489656327939787882393938688118669316),(114,1491011),(115,19647332235249081641074710),(157,74961333834901890245099640),(162,67),(178,3481957),(179,101165808402565),(180,17613853160286055090968586459025743899),(186,8080475631340185878675),(191,130857387614374),(193,15369732311),(205,11806208975237504303121),(221,11437553318590417354774),(223,127008023093384),(224,62870636590030026458628232),(230,15369732244),(231,869291496448508039),(274,13208413748962578186278),(275,26296534901074886576562205),(276,77078282130749907755303060),(277,101167217836179),(278,1148556458747240655),(291,10773348923201055662084),(300,810742502202318980),(301,14093884498192558989367),(302,1026915284316102788),(303,1026919682362613892),(304,1026919682631049348),(312,7261830578286269596025549368918022),(313,10847144907794660253702),(315,1008912431551160484),(324,819750800968704134),(325,1035927981531660455),(326,1035923583082487942),(327,1035927981128999046),(328,1035927981531652230),(343,7121294492298605019301),(346,1008893737839919200),(347,77379886400858108795830432),(353,14499618255385133416482),(364,11363649242107861958661),(366,15385147558008279416877),(387,9445804952206936891567),(388,9445881521095975510191),(401,262462633281657466569179283472),(404,5192876272810820787439669213397137),(410,1148557008301211796),(422,1396163716931960851),(433,77380661164109754487087264),(435,990891434696556676),(436,1400689311288770622),(437,77077654945955001257967776),(443,4612235510912603635741),(460,37783433336941040001228877),(465,16711606441),(478,886396201694677381888801579044),(480,130870721258093759498174490),(484,621503028255454755554388623508),(486,631425590996296345203831603372),(487,75564874335441879278280851),(492,1711436584052023325),(503,8633945525139679756445),(507,9335106447525364908189),(513,9298167939327006572692),(514,8633927506343123763357),(517,107598235332395619655786537),(519,1135012671898681519),(520,1135012671898681500),(521,77078356106882335416688802),(523,26296424243129542303277076),(542,9408893426020367302818),(546,8633945526239057166495),(556,122060220784775),(560,623989487800123290906336002184),(563,14130498728526183006240),(586,16980582583),(587,101166412464278),(588,12618009843965538885663),(591,887298196832829572),(592,896305396087570564),(593,950348591616016516),(594,124804368744580),(596,1126026365982359730),(608,1144037465621446814),(616,14899929223),(619,1035945575865442438),(620,136905171460322),(628,184724061036560),(629,210015244607582),(630,15053020595190753755202),(632,923326993851793540),(634,1148544912331382946),(635,932334193106534532),(637,13208364209366676987945),(638,986377388634980484),(640,119860593524899),(645,1720444884026376251),(652,8120999977),(653,1035953266741813289),(654,869298094323679380),(678,14765711541),(688,1153060607928934576),(698,124825059259460919339827222),(699,15101075613),(717,8412544059460740628628),(719,12839492372788973019164),(734,118210788761747),(736,129661795582611912733114394),(739,1017935026519163058),(744,8634058124478226407589),(745,9445881514501657313446),(755,140754468380829),(756,1153045214430503071),(772,14429618309),(776,122408425186410819356295234),(794,140204444541154),(804,1002839641639843438053548269609),(806,178128199131140),(809,886396201694690895436865437737),(822,1876115),(823,9482639885311252005000),(829,13135104156977221902372),(832,15436906723),(837,15369658532),(839,828759100070633605),(846,711647912471830561),(849,1153045214430232721),(850,140752589668497),(866,1603340298196131876),(875,1639370194458083372),(876,37480722203628425615786028),(883,1139536614974398660),(885,1135037413527748780),(889,1648378493358686254),(890,1648386740299874350),(900,1144045712428351662),(903,257522057164172478927826354196),(919,810740302977540228),(932,66527232196649),(943,886458763938104537795170590758),(950,1144052860663316666),(962,1139548160517439645),(978,7674606730970861240456),(980,1148557008301686972),(983,1026940575633997924),(988,1153060607593193645),(989,1053966022494265479),(997,14351864145614343290884),(998,67102393472023290916814995),(999,14499438098204019703812),(1000,14647012050793696116740),(1001,1860020734655873062),(1002,14352044302795457003554),(1003,14942159955973048942596),(1004,3318039),(1005,15089733908562725355524),(1006,7748447747163028619411),(1007,15385147558008749203476),(1008,12655038443398636167190),(1009,3514653),(1010,3547445),(1011,9445602263833815408807),(1013,1153061709319471277),(1016,3219733),(1017,828762948092854407),(1018,14462490564662384541702),(1020,1144032512986611838),(1021,3186971),(1022,3318043),(1023,3416349),(1024,101709120962600),(1025,3547421),(1026,3383583),(1028,3514655),(1029,3547423),(1031,3219749),(1032,231979223440663917566649080893901694027242964015792132),(1037,3449129),(1038,3481897),(1039,3547433),(1040,124826092160020613624643610),(1041,14352044320389790793794),(1042,14610298719827390726178),(1043,14905446625006743552034),(1044,15089914065743839068194),(1045,127008492937426),(1047,9371954918370355814558),(1048,3449141),(1051,9371702663459204046949),(1052,1391642524783001622),(1054,3137847),(1057,3547447),(1058,14499618272979467206722),(1059,14942340130748496445506),(1060,896315842521899142),(1065,3547457),(1066,8117513257767505510534),(1068,828761847977091205),(1069,968375087102427283),(1070,3318085),(1071,8412544059460740776068),(1072,3187055),(1073,127008760995975),(1074,1013416031379685512),(1075,14610298737421724516418),(1076,3252569),(1077,3285353),(1079,106115020169349),(1080,3318105),(1081,2535541389237231524984684995149846),(1083,3449175),(1084,3514711),(1085,11437553318590417379350),(1088,756685010740740136),(1090,1026900988382969956),(1092,864771401797632064),(1094,5111721880732403774688691227771012),(1095,1134987379439861884),(1098,3514721),(1099,1143994578694602878),(1102,3416421),(1103,3449189),(1104,13154549853),(1106,2941225),(1108,3449191),(1109,3481959),(1113,963850593599782998),(1116,819735405523927094),(1119,1035908187637710950),(1121,16711950520),(1122,1860053722890649650),(1123,1008886589873487968),(1124,810728206269186100),(1125,657604719426961424),(1126,70730683699002957085638806),(1127,101167217918116),(1128,1144031963700273247),(1129,15503990919),(1131,1157562005646721078),(1132,126034354072493372836585513),(1137,3137845),(1138,101167351988359),(1146,101166882300070),(1147,1139534411655708806),(1151,13154820275),(1152,1134992872366907445),(1160,5192920851045200460708763021926562),(1161,140202431144134),(1166,7932928714642595954823),(1167,419245489656327939787882393942537349005318),(1176,711649014467035166),(1182,83021986971678),(1198,15369633928),(1199,15369773192),(1201,68915560935102388437680265),(1222,1117012568181407864),(1234,828755251310133381),(1235,125909181988997),(1245,14765711517),(1246,887309742778802308),(1256,11806479192865823432736),(1257,1116993323036344440),(1268,11437373174605322534943),(1270,7563957791726800871560),(1272,1040455772025577641),(1274,1950092727203282966),(1275,77078245219249011094184093),(1277,1116972980930379896),(1278,140754602811568),(1279,1724912745834758166),(1281,4686035992508094652447),(1316,11806208974138932199455),(1317,11806208974138932191261),(1318,8265105220903373578304),(1319,8265105215405815439414),(1320,855785096552554646),(1321,1720444885033271358),(1322,122060489285767),(1323,1720444882952806462),(1324,87970997764241),(1325,118209647952019),(1326,101165808386181),(1327,1148536116574019782),(1328,3383639),(1329,3383607),(1330,14093884498192760234015),(1331,3416445),(1332,14056855885013754445856),(1333,28318010464902690997973752619012672195767316824068),(1334,131401304367238),(1335,130857387319462),(1336,1153061708313116883),(1337,115463853326531619990200342),(1338,8302039248048467902494),(1339,12617996333166656643094),(1340,16846127252),(1342,1396149973036736534),(1343,11437373172956055117855),(1344,1153061709319864540),(1345,140202162667679),(1346,3383679),(1347,3137917),(1348,38388006873161902319960095),(1349,69521167673649961752740008),(1350,123709488226454),(1351,14094073989),(1352,14094344325),(1353,101712879157288),(1354,1013411081899655304),(1355,139647976980532),(1356,869295893823799432),(1357,13208364209916567396422),(1358,2892061),(1359,140204712665245),(1360,14765670581),(1361,3121473),(1362,106113677393950),(1363,274854729019115366590001463342),(1364,55616122338037385077784606),(1365,140752589668572),(1366,9408708759741464232078),(1367,140204712886460),(1368,3137895),(1369,314473645795076575262272897056),(1370,9408852909568585900192),(1371,101712879058984),(1372,17114833145),(1373,7932847631706153353351),(1374,2548021),(1376,9408668240540568117398),(1377,139103590695108),(1378,16980418786),(1379,101709120978984),(1380,2892097),(1381,2629941),(1382,15827743316089871400992),(1383,15348127970173423058976),(1384,127008023134358),(1385,945889557857576023181557948438),(1386,14765670605),(1387,1153061709319864508),(1388,122060220391559),(1389,140202162249863),(1390,140753327743152),(1391,3137857),(1392,8412724170455587283040),(1393,15101116552),(1394,869283249371987996),(1395,2629943),(1396,160950945671151468505186172948),(1397,141303955308668),(1398,9999646748),(1400,14765629588),(1401,8191070527389791600782),(1402,77380550686334786272100524),(1403,140752589652128),(1405,118211594543254),(1406,92368976379944),(1407,136349442048052),(1408,2150158270771006118241827568320546),(1409,103366442524819),(1410,968383332164452484),(1411,1148524020201029791),(1412,14765711508),(1413,7342632896587577229447),(1414,7010591510957722353799),(1415,623990997887383082222459519124),(1417,2576175533993503016825790451154975),(1418,963872030854643752),(1419,716158662482231432),(1420,139102315061396),(1421,756693258620698654),(1422,101708449873960),(1423,13758939272),(1424,1053947328648847525),(1425,3416373),(1426,101716167950390),(1427,1153060606586618013),(1428,15101173908),(1429,13758603411),(1430,9334881264245931221140),(1431,7010591510958125162646),(1432,9408893424920318804130),(1433,38388006850631808615448607),(1434,810736450055700532),(1435,963858837386477632),(1436,869295894495002760),(1437,88521222914112),(1438,88521222914078),(1439,101166412488840),(1440,1153060607592603709),(1441,14765162643),(1443,1013396237888684168),(1444,3383655),(1445,13171443699621292458022),(1446,1720444883154198590),(1447,950360688727212182),(1448,9335052421375286984858),(1449,57429880105953286979477646),(1450,160950945412874526877777371156),(1451,1153061707440586911),(1452,1008908029410410536),(1453,14764515349),(1454,1144045712428294318),(1455,1153052360450875589),(1456,77379886544987041975279776),(1457,9224371956933029240979),(1459,1153060606787821737),(1460,945889557857503962288917823510),(1461,106115020071048),(1462,1143997327339405366),(1463,869295894495019144),(1464,1400655222401368096),(1465,3121461),(1467,37783433282875301464260644),(1468,37783433282875301464145940),(1469,14020097521897922011165),(1470,13758603412),(1471,101165808402577),(1472,1711489367120257146),(1473,15369650309),(1474,38388007008281438160666684),(1475,314474552304843223513463930918),(1476,136901613240372),(1477,11437553318590417354790),(1478,631420148874509976893289373841),(1479,38385793119740276106379296),(1480,38388006873149807692054560),(1481,101165808459909),(1482,140204712960220),(1483,15369781412),(1484,1445724208050700348),(1485,13758922888),(1486,1679496),(1487,846777897163325574),(1488,37783433305389451108974621),(1489,1153061709319880926),(1490,38387896201690914952200230),(1491,1711498165360763002),(1492,9335106447525834768546),(1493,1724948484660625468),(1494,309521885637935054162676383776),(1495,1387141674270367780),(1496,13134635782615975370788),(1497,828762948898160788),(1498,103367843486943064869191750),(1499,1396149973036736550),(1500,5152311453301138413230828601655444),(1501,1126024165750956215),(1502,89464348029142593159110694),(1503,1153052361860325581),(1504,11437553318590417379366),(1506,1711437685778513980),(1507,38388006895662307465281567),(1508,309517654397557393561750044704),(1509,633896029395834131954581897373),(1510,869287647553683589),(1513,19647332235247982129446932),(1514,37781330218939061262090260),(1515,9445804942310728138925),(1516,140753461969069),(1517,77380550686334786272362700),(1518,833265998501306502),(1519,1148555905367113890),(1520,37783433354935644885319712),(1521,633896029395834128106291191965),(1522,63473212966838806576712375464853078050),(1523,846777897297813668),(1524,1950092727203282982),(1525,70730683680981960566825122),(1527,8633945525140149616802),(1528,141303956201598),(1530,9408830389920510238877),(1531,828761849185280148),(1532,15237582613718174720022),(1533,1720444882952634419),(1535,1148548761561579679),(1536,11437373174605322436639),(1537,1153061709319880894),(1538,1396146124611698710),(1539,141304224751742),(1540,2072825),(1541,16711590057),(1542,125909249327237),(1543,38388006873161902185701407),(1544,38388006873149807557795872),(1545,9408965508355497320607),(1546,37781330218940160975093792),(1547,66497856775239681491239059),(1548,1711436584052031539),(1549,15790975927630359339028),(1550,9371909852130196578344),(1551,63475173286816934754680979),(1552,7748434239113395355795),(1553,824246153520529555),(1554,1157562005512503348),(1555,936835043887792261),(1556,2039991),(1557,69520245219352135872159912),(1558,936841641964216462),(1559,66499000599473590939918484),(1560,1135044007711178792),(1561,17181909161),(1562,11437274089915827929119),(1563,19647332235247982129479712),(1564,38388006895680449608409117),(1565,2039977),(1566,14899929238),(1567,38388006895662307666608159),(1568,9298023808193998979227),(1569,41875144472763756836151099224833032332),(1570,125355601207437),(1571,101166412464276),(1572,136900540366996),(1573,11806208974137992675345),(1574,7084252354570109820981),(1575,2039989),(1576,623979815286658158755778363540),(1577,1445689568937689110),(1578,19647332212727234408218646),(1579,1157564758922084448),(1580,77078356129422873676193954),(1581,14430011540),(1582,3137893),(1583,14093884496542821785631),(1584,1121500773102272671),(1585,2040001),(1586,140753461944496),(1587,113260906135695),(1588,62870636662092569238446216),(1589,633896029395852146902847193247),(1590,1144019871287582878),(1591,127008962560166),(1592,1607853794636169276),(1593,1013428127752904902),(1594,123709756727494),(1596,118210789040275),(1597,74961592138865116760277112),(1598,42373889006622803336390581270682534036),(1599,9408965501208202059959),(1600,1148555359033999519),(1601,8412562077158187901096),(1602,896317493198864519),(1603,66497856833789775383339156),(1604,2576140873485644109582156943425570),(1605,9445746381771073061040),(1607,1153045214095073440),(1608,828754151395737735),(1609,828761849185173637),(1610,14093884498192089145375),(1611,12617996332615759978518),(1612,9445602264933327036576),(1613,1153045214430601376),(1614,1153060607928934560),(1615,1153045214564835488),(1616,9445746393866908729503),(1617,9445746396066401747101),(1618,26296534923593984560586772),(1619,633896029395852146904256495776),(1620,8523251547150365376687),(1621,1720506457818873918),(1622,8523395679379461947524),(1623,66497856896837421320347796),(1624,1153060609606852796),(1625,127008760733831),(1626,14094467253),(1627,1144045712428376238),(1628,1153061708313157822),(1629,15503909011),(1630,1022418282630906004),(1631,14430011573),(1632,140753462108336),(1633,1013430327111630998),(1635,8523224525002509566087),(1636,9445602261634590810272),(1637,62870636617056572025143429),(1639,38388006873161902521286687),(1640,1076461478293684399),(1641,106114214789268),(1642,13208364209916567396390),(1643,127007552766087),(1644,963870386419851397),(1645,15503909014),(1646,108314244595845),(1648,5192876282482411811793592086970527),(1649,12349513891),(1650,139103322128532),(1651,15369781453),(1652,9335106449725394895010),(1653,1135011022027219100),(1654,130857387729094),(1655,115458654150789),(1656,828762947488833684),(1657,1720444885033402430),(1658,127008693616775),(1659,14093884498192089227295),(1660,9297978754048064987190),(1661,9445881505702812680354),(1663,140200014946463),(1664,633902377769191254640641196191),(1665,7896021713497137275014),(1666,14093884498192089202719),(1667,9408893443614701092999),(1668,9445872513899875238061),(1669,13960249479),(1670,9445746398265760932000),(1671,631420148985217471730276384918),(1672,92368977051688),(1673,1153061708178972848),(1674,1144014365272825887),(1675,11437373174605322559519),(1676,824247802385203332),(1677,6789217068525546537093),(1678,810733703222796349),(1681,950367834143244420),(1683,140203236155558),(1684,824251100920053800),(1685,824257697989820468),(1686,633902377658542324192136994978),(1687,77380661164109754017374368),(1688,846777897163571333),(1689,4624934140076169162931527503552660),(1690,1153061709319749822),(1693,7932901679850289528979),(1694,1396149973036482579),(1695,14093884498193632993367),(1696,77078171589914098054824056),(1697,1153060607593251003),(1698,8117535766419792642076),(1699,139102315258013),(1700,108202698242201285109932073),(1701,8302025739450421870751),(1702,936862535100989575),(1703,9445872513899875115196),(1704,140202162667727),(1705,16980263117),(1706,120960373399685),(1707,9150589481488032718968),(1708,9335169512214403211384),(1709,981897982156210240),(1710,92919471194260),(1711,1144034165945630846),(1712,7674638256169058181253),(1713,9408708775685859311775),(1714,869299193969549462),(1715,9445877009802451091630),(1716,13023973324872827199510),(1717,208924121587772),(1718,14765670421),(1719,208915598762076),(1720,968387732626989206),(1721,1711436584052072507),(1722,13959757957),(1723,1720444884831576111),(1724,1148557009039663292),(1725,2804215866271247515654),(1726,1139516820879220884),(1727,140204713033950),(1728,11806488200064943783967),(1729,114859759342597481028755488),(1731,178126320082948),(1732,1153061707843240112),(1733,13134568226422474448964),(1734,1720444882952659003),(1735,1153061707843354814),(1736,130857722839185),(1737,130857387704535),(1738,140203236540631),(1739,999917325984645255),(1740,108312969494662),(1741,9335119979764321132676),(1742,89464347758918367367462917),(1744,1148555359436914878),(1745,140203236311206),(1746,1720480069539807326),(1747,7637744768021773295756),(1748,70730204196258027511496836),(1749,269902968788186869195566759980),(1750,1837529677708247086),(1751,125358352138256),(1753,127008761110703),(1754,140204712566957),(1755,981902380337037398),(1756,14765416596),(1757,1148548762098712766),(1758,122060220809351),(1759,118211594346631),(1760,1148554258850832504),(1761,4259615213975922570278424086425014243451830306),(1762,1891547581784752160),(1763,626468995135826796303411855517),(1764,129660762420795607546511374),(1765,13288743047),(1766,9408893441963420123298),(1767,1860056473280430142),(1768,1071978770998018190),(1771,14094540948),(1772,15503966423),(1773,122060220809423),(1774,314474552489310664250559447078),(1775,127008023117960),(1776,136354073288824),(1778,1153060608197230779),(1779,314474552489441286234153910304),(1781,140204444541150),(1782,2941239),(1783,1616826354777866278),(1784,4685896367176019271718),(1785,130857387548838),(1786,15503843494),(1788,2089209),(1789,1860056473481756734),(1790,8228216242957416915008),(1791,139103322128580),(1792,1053948428160475298),(1793,103366442524835),(1795,38388006873149807222063133),(1796,309514328670826706480123846678),(1798,124826276785090086188605462),(1799,14429888645),(1800,114362967720069),(1801,118211594543263),(1802,8523413684433464918150),(1803,9371954918371362480286),(1804,13960265861),(1805,255035295425001063863829135382),(1806,122060220588167),(1807,1040432680737775752),(1808,1720444885033402462),(1809,16711688376),(1810,52292129844532700460974216),(1811,1076486769141743812),(1812,1153061709118161071),(1813,140754603188429),(1814,1153061709118038175),(1815,70728949664524332602507421),(1816,11437445232199360462895),(1817,11437445226701466550279),(1818,13208337187768711651407),(1819,7674638256168252850309),(1820,716158662347915399),(1821,140203236540614),(1822,14020088513050138124341),(1823,108313439436965),(1824,1153045213557817503),(1825,549707643026093256057979797638),(1828,1035950524204638342),(1830,101167217770629),(1831,756692158707171368),(1832,1139548160517742812),(1834,1153060609606852828),(1835,968375087236645012),(1836,9408893446911222489250),(1837,869295893823799444),(1838,1153047412648550576),(1839,887308094182588581),(1840,15975150612950527803412),(1841,140204444229816),(1842,9408708773487305867414),(1843,122060220809399),(1844,7010591510958125006983),(1845,38388006895683748747452445),(1846,1148557009173881022),(1847,76473192036147686804832416),(1849,6752265018737953939496),(1850,16980582584),(1851,968382783885336742),(1852,17114800312),(1853,950348591616041092),(1854,6198822164130021056552),(1855,828750303037816967),(1856,101165741252743),(1858,101165808386183),(1860,62870636653085369849487496),(1861,129757876101316),(1862,14430027926),(1863,990886487297138836),(1864,1035923583082487959),(1865,136905171460325),(1866,127008023118020),(1867,14765711556),(1868,15369732306),(1869,950360688592978068),(1871,140753327890608),(1872,118210789040263),(1873,140752589668512),(1875,14765670533),(1876,7268863942938726662278),(1877,2040033),(1878,232751467765222564116929134614),(1879,15369773189),(1880,1761415),(1881,103670074941846170930438166),(1882,1153061707239112879),(1883,12148088992),(1884,8121016421),(1885,14765162629),(1886,14765236357),(1887,99516138307731),(1888,127006747459719),(1889,74960485185585412266180756),(1890,87421241950353),(1891,8120967255),(1893,130857387704527),(1894,140203236540623),(1896,15101116585),(1897,1153061709118496990),(1898,720662262109577349),(1899,17114521759),(1900,1013431976714690720),(1901,1153061707440578750),(1902,15369633990),(1903,11806488200064943972400),(1904,15369691343),(1905,9408852908469007302810),(1906,633902378470239620021729198242),(1907,15369650324),(1908,8449626707038980866180),(1909,8633936517940425097378),(1910,127008694263941),(1911,101166412382356),(1912,1153061706366836926),(1913,9445872513898734166173),(1914,66527366520920),(1915,127008023019656),(1916,1153061706232479903),(1917,8634116682269236576424),(1918,15504023716),(1919,16979828869),(1920,1396198901773951026),(1921,139103590695076),(1922,968389381894496391),(1923,13245334237813953413158),(1924,1157564205609975989),(1925,8523224525002509721750),(1926,15839568098),(1927,115457101809195093984813111),(1928,1387141674270367764),(1929,16980304077),(1930,16980263069),(1931,16980304029),(1932,118211258417287),(1933,1153060607593439420),(1934,14698111124),(1936,123709756727431),(1937,123709958095008),(1938,8634116683918504018088),(1939,127007553347720),(1940,11806353092076257116189),(1941,968375087236456583),(1942,122060489285782),(1943,8121016361),(1945,14430011527),(1946,87970997764231),(1947,17114521807),(1948,130857387704455),(1949,101165137199237),(1950,8449559153044570308740),(1951,15101100168),(1952,13960249513),(1954,15101173893),(1955,15101100201),(1956,633901773896631326170330546338),(1957,14020088513049064284205),(1958,15101214925),(1960,309521885637935051962109394973),(1963,118211594469559),(1964,828761849185247365),(1969,11806208975238779363357),(1970,13154525320),(1971,130857723240624),(1972,15369691284),(1977,1013406682913554568),(1978,123708212650120)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2724523,get4 s2724523 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2724523 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2442446c4a31119 0x22342be840309fe 0x21bc1fe83ed090a 0xa841248251045e) (w 0x57402a816116d6 0xea40838277054a 0x3aa465f8d028543 0x82402a82a106da)) (q (w 0x41c152816102ba 0x2dba150c2770752 0xd4c2c5849f00d2 0xea4083836d0e76) (w 0xa8413b822f10de 0x9de13b82a1055e 0xa8647981f9121d 0xa840f781f311e1))) (q (q (w 0xd141ef8ddc8543 0x13fe6868674855f 0x69c18882ef1dd5 0xc460f08af3034a) (w 0xdec1bc8043023d 0x21be02a8d96823f 0x2236024804d0b59 0xdfa488c4c918e9)) (q (w 0x1e2a497c4350232 0x1f823adc75b0c3a 0x187c580493b9a2a 0x163230ec0010c3a) (w 0x141c32e458d8e6e 0x45f245078cc2 0x28600080a0929f 0x32220b4c00102d1)))) (q (q (q (w 0x448f49538002 0x1f2e00087ca923f 0x1f3a003c001000d 0x43ed47cf8002) (w 0x1f4600087d08fb7 0x209a3ebc0010fad 0x405248278002 0x20a60008828814b)) (q (w 0x1f52412c0011049 0x416147d58002 0x255e0008dc28587 0xc8a4adc0011601) (w 0x46bd43238002 0x2ee00080ba92cb 0x191a000c0011021 0xd413046478b86))) (q (q (w 0xafc27386db0dc6 0x9ec15e48118e3a 0x3c5c493496980d2 0x3cc07e89fa92db) (w 0x5740af822312e3 0x25e6507813112eb 0x12f44bec4b309c5 0x25d40878d190b46)) (q (w 0x2f4a4bac9790ca2 0x10ac30d8bfb03ea 0x2cfc19e897492f3 0x19440d787f3057e) (w 0x8dc52b845f0c36 0x7d4232884b14c2 0xaea4bac42b0c36 0x25d44e58bc104c6))))) (q (q (q (q (w 0x11944258a63046e 0x371a4bac1f50856 0x56432f82230bae 0x2424349854b046a) (w 0x13b419e83270db6 0x9cc51386ef0572 0x209440a82d70486 0xbfc3e887d70fb6)) (q (w 0x43c06c811504c6 0x25d45928bf91782 0x117c51c8a430102 0x1e443618651035e) (w 0x1e3c3ae8b4d14a6 0x8dc14980eb0c36 0x22544258a630042 0x10ac4bc846510a2))) (q (q (w 0x9ca4bac14503ea 0x1a6c4c0c7d7102a 0x2f0406c811505fe 0x27be531861b17f2) (w 0xe844f9cb09149d 0x270c35889c494f7 0x15e47738ddf157f 0x197c2a383a1149e)) (q (w 0x2bbe3288a7b0bae 0x1c8257cc3a11399 0x197c2a3871d0ef2 0x29ec57785d70566) (w 0xace376865115f2 0x2cfc27384b31a31 0x88a53dc08102ba 0x311c0408811067a)))) (q (q (q (w 0x151c53d8a4f1e2e 0x3462408c6ed0ca2 0x2040ae8b3f1d76 0x204432f85d713e6) (w 0x4c40ae48118ca2 0x20444e68a110102 0x1d0c76389ef0566 0x117c0a289750e8a)) (q (w 0x294c3c881af06b6 0x8414980eb0c36 0x119442888951096 0xace0fa842b12f2) (w 0x6d40db803f0fb5 0x167c077818f01da 0x14a427688231116 0x1b0c32e86610a0e))) (q (q (w 0x214444a884b100a 0xacc418835c89db 0x3714215861b17f6 0x192a159c42b03ea) (w 0x16ac29c85078b86 0x167e2bc8c3d0b12 0x27bc4c789870262 0x1e244cd87431d8e)) (q (w 0x5140758651035e 0x281c77e8a088cc3 0x1f6c098859f0fb7 0x3da44e1459f8ca2) (w 0x2edc328859f149e 0x1d0c76386b5052e 0x3b9a14bc23f046e 0x8fc14b8a270d16)))))) (q (q (q (q (q (w 0x1e240a284ed0cc2 0x294c3c881f5035e 0x3ac215861b169a 0x8411b884b14c6) (w 0x11944268b2306ba 0x186c5fd81f50566 0x1d3a14bc9790856 0x27345e082691862)) (q (w 0x1bb47498a331852 0xace30d842b0f22 0xbfc2cfc7d7104d 0x2fe45e080d9022a) (w 0x198653186c30c36 0x267433083a31399 0xacc5148243047e 0x8430d842b0f22))) (q (q (w 0x21ac44142b394c6 0x219a1d1c5b50d7a 0x30a44c3466190d2 0x1a2c3db8c328d17) (w 0x36406d81b48fb7 0x5ac3fd87ee81b7 0x8e43ed416b81e2 0x1e3c3ae86c30faa)) (q (w 0x1e440fa81b90606 0x16d23edc61b0856 0x152c05447fb8e7e 0x1043e887ed10ce) (w 0x1f6c43e87fb0b46 0x14c40b5818f0cbe 0x38340da81b90606 0x298401086c314ae)))) (q (q (q (w 0x201415981f501b6 0x1e3c3ae8791169a 0x106215861b14a6 0x90c11c86bd04e1) (w 0x22f436188250de6 0x91c35c829e8153 0x91e458880d036b 0x9c611f86bb0d0d)) (q (w 0x1bc417d82ff048e 0x152c03180a90582 0x14a46c388670a12 0x22c442b87e90d86) (w 0x219c29881b680c7 0x18c32f85e1031e 0x45c3e887d7102a 0x1b0c5fd89e90b2e))) (q (q (w 0x1d743928b4d0f22 0x36c3f780f10f1e 0x84215861b03ea 0x18e39f887d0b6a) (w 0x1bc417d82710369 0xe8c02240a98582 0x209437982430472 0x21a4407886b0152)) (q (w 0x14142da887f1106 0x197c29488230a12 0xfc0db816b031e 0x1f2c08b80430076) (w 0x1b0c020806310c2 0x2d24010873f0e4a 0x201453181f501b6 0x1e3c3ae8791169a))))) (q (q (q (q (w 0x22540a2842b0c36 0x213c428889d1036 0x7d4232884b109a 0x30dc14b89790856) (w 0x10ac30d81f517f6 0x279c2eb8b088077 0x298444a84990cba 0x1194425885109da)) (q (w 0x2d344bc80eb0076 0x10ac3c881f514a6 0x29bc1c6403b8c36 0x10604082be807f) (w 0x116477885308c9 0xee0fa842b0076 0x18e17682e10e39 0x640078015118d))) (q (q (w 0x1cac34f40a99436 0x2eda06dcb4906fa 0x9b4378843306d2 0x160409b85a882d7) (w 0x6de11f8360836b 0x1382123cc591cd9 0x3a9c01382718a26 0x6b214bc4ab1bae)) (q (w 0x2faa159c2f305e2 0xe741c543038462 0x30f21b0c73b0262 0xea472643698262) (w 0x12663e787f48747 0x13b6309860f10cd 0x108c1bd8ae71495 0x12cc082858e8a0b)))) (q (q (q (w 0x163c01384e08a63 0xcec4cc46878966 0x159c38c46b98d6e 0x1e0235dc6c90d96) (w 0x3c3235ec6c90d9e 0x28e2367c6cd0d92 0x1b3c512472b8e86 0x41c7428b9e8f9f)) (q (w 0x1b343658f388fb7 0x1fb6098838c8fd3 0x5823fac0f702b5 0x29723fdc15f01ba) (w 0x9a45db4805820a 0x203e3598742901b 0x209a408c9990f9e 0x19241de82df07ae))) (q (q (w 0x22745a4835d0d12 0xa6c40c88171646 0x9a41a28a3d047e 0xeac4e486bd1362) (w 0xc64244839f08fa 0x1f3c359867d0d7e 0xb7c329439f9332 0xd14406835d085e)) (q (w 0x205c5a48a631646 0x8fc40c889d0d12 0xe2a16fc6b30cfa 0x388a1d5c3891d22) (w 0xe7e4088a39073e 0xd3c6b28e910711 0x12260828864877b 0xb7c14d464980ee))))))) (q (q (q (q (q (q (w 0x1afe08281608d7b 0x1dc21cfc33b073d 0x1ae43a048118eaa 0x136451c46b98f9e) (w 0x28bc36686cb0d72 0x397c34846b9873e 0x1b2416587418d26 0x44c2ce48158d9a)) (q (w 0x20c63e386ba9047 0x286c2d88c631471 0x1ae635c8a0d1062 0x1ae2418c0f70941) (w 0x1ae61cf8a2f0992 0x1a9a42bc0550511 0xe7c51786cd0d96 0x154648439f8d72))) (q (q (w 0x21861ce8e568d73 0x7a41058b33128d 0x128451e8a410ff6 0x1aec25987bd0f62) (w 0x25dc2d88a1b1e7e 0x1aee1cf89df0632 0x21ae09280f702b9 0xa9c35d84c91419)) (q (w 0x1a9c3f486a90552 0x562153c6cd0d96 0x8741c384b31062 0x15ac50d86bb09ce) (w 0x132450685b100fa 0x1a9c15383410512 0x1b2c16586a90fd2 0xe7c36682d112ee)))) (q (q (q (w 0x1b2c26c42a79472 0xa9e15382a98d9a 0x57a1c3c5fb0ce5 0xa9c3a246bb8262) (w 0x1282153c2a91472 0x1282154c03301be 0x8440ac80fd01e6 0xd3c1cb885e8fd3)) (q (w 0x2a145fd83789107 0x22c62bc8dfe9117 0xe3a45ec1291529 0x28924a3c3a10252) (w 0xa9c51786cf1d72 0x1f3e35887ce8d9f 0x25d61e983db1051 0x286a4bbcacb08c5))) (q (q (w 0x30ec51c49798f86 0x313c40a49e78d9e 0x9a411f86bc902b 0xec44d846bd8d66) (w 0x266440a8a250d7a 0x1d3c18c82a7145e 0x205603e84e4854f 0x1d3c15383a51391)) (q (w 0x15ac38c42a793ce 0xa9c3678a3893df 0x28e43d689ee854f 0xd041538a410d9e) (w 0xb4436582cb13ce 0xe3a153c39f0d92 0x16475042cb8262 0x3c12168c28d0516))))) (q (q (q (q (w 0x229466a434180b2 0x1b2c38d439f977a 0x1f14367c2a70d92 0x279e3db86ce914b) (w 0x26c413482af17e1 0xee41d889c91332 0x1364517874f074a 0x277c36786cd0d96)) (q (w 0x25e44f38a3d114a 0x17644a946cf8d9e 0x162c080860a914b 0x4040ad49798b0e) (w 0x26c653b89fe9333 0x8fc1ae49c98fc2 0xef61c983bc93bf 0x186630c86ef0f15))) (q (q (w 0x30824f3c7d51169 0x4ce2be83570266 0x1f42285c41f0a15 0x204a4f7c82504ce) (w 0x209a4f9c2730586 0x1caa4ffc429083e 0xac2c7472b8d9e 0x28f60328e38944b)) (q (w 0x3d9a520c56d0e3d 0x286c15386c90d96 0x1b26392869e854f 0x1f4250dc07d01a5) (w 0xc0434f4a5d8236 0xa541ae42fd85fa 0x210c3f28463176e 0x1c3fb469f90a6)))) (q (q (q (w 0x4047624007823e 0x1fde1098998823f 0x77a4ccc1fd0335 0x3b1c1534a7b80a6) (w 0x364c50686cf1472 0x28e439587cf145e 0xa9e36586cd0d9e 0xd92365c6d50ee5)) (q (w 0xd92366c23f07ba 0x1b2a367c3db0486 0x159c26f46cb87c6 0x1f3e1a588268e57) (w 0x34ca506c06b111d 0x28be1d480ff07f6 0x28e607f83971659 0x28ba54ac39d1cc9))) (q (q (w 0x110c1c54a2f8426 0xa1c3554aef873a 0x1d4c6d2838a95f3 0x10fc11882d49603) (w 0xa9c1c5838d0872 0x2c9600e8d9c9623 0x29aa596c4410919 0x29ae11f83450472)) (q (w 0x2bda5a2c6f719d9 0xe740ad4b65842a 0x1074213882496d7 0xde41df88c496eb) (w 0x2e7e1d48372877f 0x243a300c60116c9 0xb43974bbd8416 0x8cc11883888e5f)))))) (q (q (q (q (q (w 0x23161a388c49787 0x1aa25e7c6f70f39 0x110c3cf4bd18dee 0x2fae096888e97cb) (w 0xa725f6c1131a79 0x31f42464bf1803e 0x2fce15383a9043e 0x1192374c6e904b1)) (q (w 0x10f20cac1950326 0xa9c16a443d854e 0x2b615380ac85ab 0x11125b0c2a716c1) (w 0xa9c4664445854e 0x2f8e1538be2919b 0xfda57ac2a715e9 0xa9c20243f7854e))) (q (q (w 0x2fbe1538bee880b 0x2f6a1f7c2a707dd 0xa9c6354bdb854e 0xade15382b697fb) (w 0x2cc2590c2a71641 0xa9c6534b31854e 0x30c61538ce09843 0x2ea262cc2a719d1)) (q (w 0xa9c6804ba9854e 0x2ee61538bb898d7 0x3a63bc2a71a1d 0xa9c194400f854e) (w 0x5615380148653 0x341a00cc2a70031 0xa9c6e64c7d854e 0x32361538e2e9913)))) (q (q (q (w 0xdaa648c2a71c01 0xa9c209436b854e 0x329e1538e588827 0x2f2a662c2a71cdd) (w 0xa9c6d44bcb854e 0x337e1538f48999b 0x3b92670c2a71df5 0xa9c7924ce9854e)) (q (w 0x2e361538b8c99db 0xc423ddc2a70f75 0xa9c2e84311854e 0xf3615383cc8ba3) (w 0x91a181c2a70605 0xd2c1df4247854e 0x51406c8498854f 0x1266090888e877f))) (q (q (w 0x232215bc7c7056d 0x10844134cfd801e 0x3c00c88b89a03 0x343600c888e9a0f) (w 0x343e00c801519f9 0x347e12686df0d25 0x115456087350f3d 0x644404ac18252)) (q (w 0x8245724d21801e 0x31ae7168c6a95cb 0x31aa692c4571d69 0x1a22635c7611b6a) (w 0x115c16a4d338cfa 0x34e61ef87769a6f 0x2f6a69ec72906b9 0x546864d7b8dee))))) (q (q (q (q (w 0xf9448a4d0d801e 0x361e10a8c469b0b 0x31aa69ecd3d0ee9 0x8bc1b74c6b8f4e) (w 0x19f43464d938466 0x8742b687a48d1b 0x2cf45de89228f4b 0x7fc10388f0977b)) (q (w 0x243c10888f29b2f 0x2c6c48a4d979b2e 0x367603b88809637 0xb52586c12d1619) (w 0xb526cfc3270666 0xc42225c4510896 0x2fac4e6431182de 0xf6c121835c97d7))) (q (q (w 0x36a61ab8f0a9b4b 0x245447c821514b1 0x348600a8d2094b3 0xb52683c0151a0d) (w 0x3744644db18872 0xad615a89409b87 0x36c2188c1210621 0x5c1884db1887e)) (q (w 0x251e22589468623 0x358406a82eb04c1 0x1fe03f85690572 0x118a6e2c7c71795) (w 0x8546ae4d779aee 0x3736648848e9b8f 0x56a07fc0ff1b0d 0x337a6c3c1290416)))) (q (q (q (w 0x12bc270445388a6 0x2c445dc44af8ab6 0xaf26e9c34f17ee 0x2ea462847178e2e) (w 0x49c4fd4dd586da 0x1bec3544de38242 0x37de2f7898c9bd3 0x27de16a8bdf13ed)) (q (w 0x18c431385ff1319 0x3806319898c97bf 0x2632702c7010e3d 0x2c2c7684e0b8c76) (w 0x29842d14b0b8102 0x388e25e85a29c1b 0x225a716c1211171 0x4844a14e2f80d2))) (q (q (w 0x92416a4e45910a 0x391e1b6837306a2 0x1e3253dc05714f5 0x1ab45184e4b85fe) (w 0x37de2ff8df69ca7 0x395e36e84ad0d2d 0x396631386311319 0x37a2705c6431c15)) (q (w 0x343a6f4c2d50606 0x35da2fec5ed0bfa 0x49c24c4d778852 0x139c29984d68933) (w 0x1bb43564e5f89c6 0x38b60938e2c9ccb 0x39b60938121112d 0x2b263318ac908d5)))))))) (q (q (q (q (q (q (q (w 0xa42642cc850941 0x39be15f82bb060a 0x1b5a29ec53d09c1 0x27f426b49e793ce) (w 0x3b445b08f469ce3 0x15544c64e838ace 0x2f145438f0e9d0f 0x114622883909d23)) (q (w 0x69274ec55d0e45 0xfbc2494ea182e6 0x12f47324ea58426 0x252408c89ca9ccb) (w 0x340620d8d009d6b 0xf275dc22f1e05 0x8f45354ec99692 0x226c40f8ec894d7))) (q (q (w 0x19f411f86891146 0x298c1534ec9868a 0x1e7429f8d34854f 0x1f9c1d54d358ec2) (w 0x1b8c21e4ecf8712 0x3bae10789329dcb 0x2cb277dc6f90e41 0x1ac0ab4b2d8412)) (q (w 0x1a4437486949e0b 0xc772871a8dd3 0x27ea772cca70dee 0x2b742e84f0d80d6) (w 0x1a443b18c91095a 0x1adc50a4f1f8d26 0x3c0c4b74f259322 0x8bc11a89510d6e)))) (q (q (q (w 0x23d613e88f49e07 0x32c46f287311e3d 0x20dc5154f1f8db6 0x2cfe0408b3e906f) (w 0x2612382c7050d51 0x2cfa798c9ad0d6e 0x37946484f398766 0xf141e183889bcb)) (q (w 0xc0c3824f439b3e 0x12b4373430385aa 0x1c162a88efa8dcf 0x1e1c77dc6e305a9) (w 0x1e0c39887651b66 0x3d3e22782d49e93 0x2632634c32d18d1 0x69c0d68173012a))) (q (q (w 0x3c3603b8f0c812b 0x34ca765c6f91d95 0x1c0438c4d338d66 0x3d5656f8bfa9ea7) (w 0x10945c78f5b88ca 0x113e2278d369ebb 0x1d3269bc2630d59 0x298c53f4f5f874a)) (q (w 0x13ac62e86c49ec3 0x33c61d28cf098bb 0xd727b3cec51219 0xa0c2284a6b94d6) (w 0x3dae11c835c88a3 0x1a520d4c2f30351 0x1dc25a81590062 0x3d567aa8bd29edb))))) (q (q (q (q (w 0xd14212897706bd 0x2c361d08b0c9edf 0x1fca716c1291c59 0x1acc20547f38742) (w 0x15863de85608817 0x18024b4c3a112d1 0xeb407f46018f7a 0x1e9603d87a481ff)) (q (w 0x27da75dc2351d75 0x8646e24405880a 0xd8e3d9836293ef 0x391a6e2c7b31dc9) (w 0x1ed45f94e039c06 0x2ee66c98bb897e7 0x2c021cfc6b3073d 0x364c6ea4b018e6a))) (q (q (w 0x391e3598ec89bab 0x24ea01ec23f0079 0x85c03f493b86ea 0x13ae275894e80ff) (w 0xdb2052c1eb0149 0x102408586071b72 0xd8e1cd8362929f 0x24ea188c0f30621)) (q (w 0x8440b0493b8f12 0x3b2629986a69b73 0x3bea630c34f18c1 0x3b963c187870eca) (w 0x2af44064efb87ee 0x2d2440e803c957b 0x1a862cb86a09ee3 0x3dde41d88a706fe)))) (q (q (q (w 0x38027bcc83d14fd 0x349477d4e018c52 0x3dee03584e49df7 0x3df62ad854f001d) (w 0x331256bcd4f15ad 0x16142704cc5873a 0x18c464f4d4f82c2 0x3d567aa84649eff)) (q (w 0xdfa445ca631115 0x6467e4f81907a 0x33f6318862718fa 0x250a7c1c84310f5) (w 0x26527c2c9330d6e 0x3e1e28d89930d62 0x3e264c886b5142d 0x3e2e4cf86b51469))) (q (q (w 0xe2a6a5c54f1a95 0x13342504f8d8e72 0x28ac3588a349f1f 0x26b435889ae9f23) (w 0x2b865708a169f27 0xb527cac20b1d05 0x25ca6a1cba91a86 0x260a7cbc96f0d62)) (q (w 0x2f46118823517a2 0xc0a7ccc7310f05 0x2cc41c4873906aa 0x2bac3a5430384fa) (w 0x3e76604897a9f37 0x2ea60fc57d183d 0x2ee3678365048a 0x3a3a367c7630efd)))))) (q (q (q (q (q (w 0x1ba417687790062 0x12c45cb874b0d22 0x2b1633f8ac48ef3 0x34827cfc5570ce5) (w 0x2c627d0c5f10c06 0x34d27d1c0f90afa 0xc42c74fa58886 0x3ea611086a29f4f)) (q (w 0x2a063b08d091501 0x342611982310719 0x3eae04481090359 0x18cc7d6c0b103c9) (w 0x17c4301898c9f5f 0x3ece77e8a269f63 0x1ccc3b18d531319 0x3ede76389aa9f6b))) (q (q (w 0x303633f82531819 0x27c27dcc5f915ed 0x3ee24f8c4a50942 0x1ccc7284fb98f7a) (w 0x3dd27ddc6e11aa6 0x3e460b4f758962 0x3ef607c89fa982f 0x16227dfc3f11921)) (q (w 0x1ccc74c4fc18e6e 0x5400c849e9f87 0x12ee25d84b70a02 0x611f82390001) (w 0x15f42bd85010941 0x131426684b30956 0x3f1627284e70b12 0x1aac65982310945)))) (q (q (q (w 0xac26d87370afa 0x3f167e285890b1e 0x21ec759883d16d1 0x2759c615084a) (w 0x61ba80e5068a 0x3c27e3c5710b39 0x1fbe0a287cb0fde 0x1672411c5731045)) (q (w 0xefe3f783bf0ae6 0x15ce2198265176d 0x36a22cec5e112b5 0x16a6d4c3a10246) (w 0x134e26986af0a86 0x3f2607b8105118d 0x527e5c0ab0199 0x23d27e6c5110a6e))) (q (q (w 0x9f41d08f491e86 0xd9247ac7bd0bf2 0x36b25adc8d916b6 0x36c44664dad9052) (w 0x247e01c891e919b 0x277a4bbc97713bd 0x2c8c0db4f43868a 0x636756883b031a)) (q (w 0x1622142c2850d59 0x3dc2c44f498af6 0x31642388e689f9f 0x3f461db89e49cd3) (w 0x3f4e1db83b11345 0x259216cc0ef05b1 0x161a4b2c3650692 0x3f5e2f88fd58af6))))) (q (q (q (q (w 0xf22bac2690ae9 0x207445581b701de 0xd1441d883f1646 0xecc0408b6e9fb3) (w 0xcec1d9848a9fb7 0x3f7e1048cc49fbb 0x357a2bac1190ae9 0xb2422e4fe19bea)) (q (w 0x10f41234fe3858a 0xb8c38f42478802 0x20327f2c5350dc6 0x2c940db4fe79fb2) (w 0x34cc451881f0fca 0xd14359823f1c8e 0x181c779481f84d2 0x8d431a8972964b))) (q (q (w 0x3bce10f8fb89c8f 0xfc462c8c911c09 0x33a47f28ba29c0b 0x189c7694ce98dfa) (w 0x127c2518dfe9fcb 0x14726ffc00f0032 0x190c692451d820e 0x3b9662c8ee49a4b)) (q (w 0x13927f4c4491df1 0x13140408feb8aa2 0x180c0544fed95c2 0x3e5c3a34fef8be2) (w 0xcd463e88308e8f 0x15ec1e38ee29063 0x1ea45408d0f081a 0x26dc7dc82151c56)))) (q (q (q (w 0x35b465247a98bf2 0x24b44a6857b07ba 0x12ac41889e51abe 0x82c7688f470a62) (w 0x2aac2fc8fb9042a 0x135a3d4c7a90bf2 0x20c44e788f50fe6 0x14c45b384ab04c2)) (q (w 0x159c5558ed11e8e 0x1ea62fc85910f52 0x1bfc6af857b1541 0x350c1938cc10ac2) (w 0x12822b0c5f90f72 0x162407b81511616 0x14c432782610af6 0x3b423dcc20b1da2))) (q (q (w 0x20c62fc8aab0a72 0x89a2adc55b0ce1 0x140425148f58642 0x350e10f8e829617) (w 0x349677c8d251e9d 0x11a26b6c21b1989 0x15f473d44698636 0x3b8e298858902b2)) (q (w 0x127a7a7c0b10049 0x3b8c2c781270242 0x26c45b44ff18a62 0x1f8621a81190fc2) (w 0x26c608086071fe1 0x286a234c42908d1 0x1d0a50dc0b10ab2 0xcb416a4b699f12))))))) (q (q (q (q (q (q (w 0x3fce07583649f13 0x1382411c8230fdd 0x1f42734ff580fa 0x86c1ce84909fef) (w 0x23fe47f851c9ff3 0x374a7fdc6d10d21 0x3ff608383970252 0x23627ffc3a90fb5)) (q (w 0x236611f89df12ca 0x25961f0831d08d5 0x40062988f3d0b0d 0x400e3c583010de5) (w 0x16a802c1010b1d 0x26f40ae5007850e 0x12c47a050098b1e 0x29760898a5c9e83))) (q (q (w 0x1b9a805c5531e4d 0x41444b46e78e6e 0x26c60ff89b0a01b 0x225a77dc7a71df5) (w 0x3e3c271500f8156 0x3034040866d0962 0x3f3e2be8fce9f1f 0x144628a85110d21)) (q (w 0x40464ed86b113b1 0x135c00a86e71aa5 0x3d047eb84e30a66 0x1622373c4b10102) (w 0x88a809c57d01f6 0x8d45cb4947928e 0x3e1c3a15015845e 0x3dec263864ea02f)))) (q (q (q (w 0x82c47b83350af6 0x2bdc2b381071542 0x40663de85f91556 0x394280dcec716d1) (w 0x1b6c80d85f91f86 0x3bac4c44e51a02e 0x3eee2fc8fba9dd7 0xe425fac57b17e9)) (q (w 0x18843f041398272 0x3d8e1ee8f628fc3 0x3b1c7e1cae10e85 0x1f5c52e8e32a037) (w 0x38ce20d8d01104a 0x1ea63de88310f51 0x1ea43de88310ac1 0x188408c8bf88ac3))) (q (q (w 0x2aac7248ed08f53 0x4c80c87b89063 0x3b444188b67098e 0x1ef42fc85671556) (w 0x3dc71750199f72 0x406463e88309c5f 0x17e43de8fbb1556 0x20c672885912036)) (q (w 0x40662a8855d001d 0x20c472885910dcd 0x3f245a188c68dcf 0x1c4438686ce9063) (w 0x2c7c27286ad0152 0x14c441884cd04fe 0x3c947f680811fde 0x1b3e3738ec70e86))))) (q (q (q (q (w 0x1b9c3c48bd10ac1 0xb4c20645618d9e 0x2d9c3b187b90f06 0x159c76885390c9e) (w 0x3ee45558f950c02 0x218a206c5f90f7a 0x158420647b98e6e 0x4e61438138881b)) (q (w 0x1ee447b83ad1b25 0x2b8a2b0c10719ca 0x23dc07b814f0942 0x3c0c3de8af711a6) (w 0x10323dcc5f90a62 0x1d0c3dc85911de6 0x1ee2206c6e70d9e 0x1b3c3a1840d0ac2))) (q (q (w 0x3643f7440d8dce 0x103456286e68ac3 0x1edc3df89e0881b 0x28d440f8a2a8d9f) (w 0xf740fd8c368dcf 0x11ac56589de8f73 0x212a418c1fb07ba 0x10944c348638f52)) (q (w 0x10bc3c748f7933e 0xf4c1ae4ac58eba 0x260440982450586 0xdec08d8da504e6) (w 0x210c3f28bb717da 0x4c45684273868a 0x1a9c5eb82d49027 0x1cc43b387691b66)))) (q (q (q (w 0x1ecc37b8ca70f3a 0x132435547698886 0x2d9e3168dd89597 0x1b140b288dd1c79) (w 0x1b1636386c1047e 0x169a363c0771e75 0x2b7c3c648dd8af2 0x2fb670c849e97af)) (q (w 0x16aa56ac57915a9 0xfac5d64db3999a 0x1b743054bad8bc6 0x163c39b857b0d22) (w 0x18a728c4b11dce 0xb14277855d0e12 0xc436f82589e07 0x240401d4f958d22))) (q (q (w 0x3fb64f18aeb1296 0x30927f7c4b11d15 0xf940fd85e31822 0xec41db89a31712) (w 0x406c3e189aaa037 0x40761d88917136a 0x2edc4f7c26513dd 0x17743f7501f8eb2)) (q (w 0x219e0a287d110ce 0xdfa810c7c31245 0x22d44f787cb022a 0x143c0c786d71042) (w 0x3bc80f8e3d0eea 0x3d8c4258a6301da 0x7b461b8239047e 0xd145e98d6b068a)))))) (q (q (q (q (q (w 0x3d8c4268a6703da 0x22d63e18a1e8f97 0x2e3c410823913dd 0x6540c9884b186e) (w 0x3bc0768345031e 0x1f941e08a6a831f 0x23840c482671086 0x63c5e28c11170e)) (q (w 0x6263aa834501da 0x143c0c5882112b5 0x2f1471e85bb0a5e 0x2a14470825b0f1a) (w 0x20b43f2831b063a 0x6245e9835f1ede 0x28643d68a210eaa 0x51481088b50f86))) (q (q (w 0x62680e83451202 0xee40c487c31321 0x18a42f586728313 0x63e3198f9e8317) (w 0x62421287ad18ad 0x6243e189c08313 0xec46b4189874a 0x1f2a0cac901126e)) (q (w 0x30444a6899f0846 0x24b211cc1fb0bc6 0x3fb411c890f0076 0xedc0a281950f5a) (w 0x407448083a50772 0x19545e241958312 0x1f9454288e104b6 0x257c51443c1905a)))) (q (q (q (w 0xce416a4655943e 0x2c40ef8f730796 0x8742aa8c691f5e 0x1a9c02c82888797) (w 0xfb464847cb8d52 0x235e6648bfd1862 0x2cba4f7c5ed1555 0x29244e74a6b8736)) (q (w 0xe42524c9e5129a 0x18944f74b2f80b2 0x1b8c200878693df 0x2f963138be48f0f) (w 0x2bda618c40d12cd 0x17b610f87c10bda 0x1d0262bc53b0e3d 0x376a664c69305d6))) (q (q (w 0x38642514ddb8c56 0x130c6ed8e1d036a 0x1caa70ec62b0a9e 0x64007849f199a) (w 0x1adc5034f6f802a 0x37fa7cfc98f141e 0x32742fc84ff0a02 0x87c2f687c111ca)) (q (w 0x172c32545ed873a 0x2fd2325c5ad0b56 0x133c35347c18be6 0x4dc24f4bf58e06) (w 0x35cc412413f827e 0x15ac19c80d4993b 0x162c2e2860a9bff 0x1f447d45c58b1e))))) (q (q (q (q (w 0x407620084449fdb 0xf3e3b283f1079d 0x3daa1f8c39d13ed 0x208c1df476587d2) (w 0xd5c09b80e8877f 0x1cec2d348238b02 0x1bdc3c688969ed7 0x2bb41b6501f8dda)) (q (w 0x40861ad83d107ca 0xea6e7cdcf1095 0xf7c01d502387ba 0x409e1aa8c90a04b) (w 0x27c2814c3ab0922 0x9f415d87f300ea 0x251a4f8cda90742 0x93423c80c90202))) (q (q (w 0x1fcc4b488e502ba 0x397c02c8057161a 0x12c47c78f4109c6 0x1aaa064c0810742) (w 0x259c2648231046a 0x18f431b8d0e849b 0x137c1a08bec8fe7 0x26a24a3c4c91976)) (q (w 0xf0461b4969881a 0xd1411f83df13be 0x844c043c1884a 0xa5417b804301b2) (w 0x118c43d8baf06be 0x23bc42988430fca 0x10941a282af203e 0x2584009800d002e)))) (q (q (q (w 0x25ac4b983df0eaa 0x109455e8bae81b3 0x3424716845a852b 0x5c45c83a51786) (w 0xb4c1668013001a 0x22041e0897e859b 0x230c59f87b712d6 0x4c00680170ea2)) (q (w 0xf4c455865285a7 0x1af414a883f063a 0xee4440823f101a 0x4c006801705a6) (w 0xec44674295884a 0xb32169c22f0466 0x23244448983052a 0x5c006801305a6))) (q (q (w 0x3aac06c42959bf2 0x391c4c18f9d12fe 0x8c411a897b0d52 0xa5472382cd12e6) (w 0x25ec16988c91112 0x36600b800d0026 0x8c4354870b0e95 0xa5611a822f0d26)) (q (w 0xd141348ddd12d5 0x22e444087c31306 0x30a461d874b1bf2 0xf7c009800d002e) (w 0x8bc34986db12fe 0x25bc14a88bf046a 0xb4c464888901b2 0x5c006801312f6))))))))) (q (q (q (q (q (q (q (q (w 0x2554576837081b3 0x8cc1e883df07ca 0x2f5c76f4233845e 0xe8418c88b9084a) (w 0x1d540408b3f0572 0x221435b8bd112a2 0x3400b82331dfa 0x1d0c118822f0026)) (q (w 0x4c00680171112 0x1034126423392e6 0x25cc376823312fe 0x8d411889730d52) (w 0x2e5c7cb87428467 0xa5634c8235045e 0x256a06cc0d90466 0x210c1be42338a56))) (q (q (w 0xb4e79c8950859b 0x17ac2fb854f0a01 0x326a1e0c6750cee 0x189c280845b8bee) (w 0xf063da83c10c62 0x14ae2fb87c715ed 0xa544bd8c6301b1 0x25541d48ce2852b)) (q (w 0xf0610f83c09187 0xd144168f711065 0x25be16f829c92c3 0x32824c0c5fb0b1d) (w 0x17ac33a4abd841e 0x17dc2f58500967f 0xd141ef80e69787 0x1234590849297af)))) (q (q (q (w 0x3286309895a97db 0x36f2643c2e9190d 0x87c55a4ce38c56 0x34260f88b32956b) (w 0x162a6d4c7c71f51 0x2e0c2524ddd820a 0x1cdc2d48dbd024a 0x3d408188b29707)) (q (w 0x48c09688b281eb 0x391e083836c9c5b 0x1dda76fc0671f95 0x277a7b8c84d14ce) (w 0x30665918a671832 0x34f2625c1fd1895 0x357a69ecb2314ce 0x26da2b1c5570ac6))) (q (q (w 0xbb46b34f8f989e 0x29126b3c2c505c2 0x3aac5104f8f9f1e 0x3e7663189e49f2f) (w 0x3e9a602c2691809 0x12c479e4fa7806a 0x3dc8074f3d9dce 0x3ea610381590196)) (q (w 0x43c4a6890d00fa 0x21341be8c351896 0x2ebc4168b2314c6 0x267c1348aeb07be) (w 0x3cb2575c34513ca 0xf7c61b4fcb8c72 0x2bac7f78a34986f 0xb8417682eb0e96))))) (q (q (q (q (w 0xd6c11b825f04b2 0x1d3c1d289cf18c6 0x3fbe80c84e695d7 0x414807c58b0af6) (w 0x3e5c5758029006a 0x38bc0ad4aeb948a 0x582717ce6d02be 0x82c71781050052)) (q (w 0x34541a28c369c5f 0xc7c680501f939e 0x2bac61d8a44a057 0x40b64708d3895d7) (w 0x3e3a817c6391abd 0x144c2734aeb95d6 0x2d4263805a9f1f 0x40ce02b84e2a063))) (q (q (w 0x2c46588835505a9 0xa481ac0351e7d 0x19b47998896a06f 0x40e67b480310962) (w 0x3a81dc5f31259 0x1d0a81ec6050be6 0x133c639503f906e 0x41062f5800e98e7)) (q (w 0x410e5759039207d 0x3bba822c5eb0b11 0x3e443a15047875a 0xd43fc857915a2) (w 0x412e33e870ea093 0x412681c904915d5 0x2b2c2e180dd0b19 0x1241528d5f112e)))) (q (q (q (w 0x138c2a8855d0052 0x336c2648dd909be 0x410c82487431f22 0x6122c6caeb2072) (w 0x3b1c51041858b92 0x3a3e2fd8e8e9597 0x3bba81cc74515d5 0xd46cc89bd01ee)) (q (w 0x119420c8b0d1e8e 0x2c364e783a11306 0x8dc0758365152d 0x57481a8b6c9e8f) (w 0x2c344268b231e8e 0x2c3604089cf0742 0x3e442eb88d306cd 0x1ca4128824f0eea))) (q (q (w 0x213428289b714ce 0x292408c901f0e86 0x117c11b8983129a 0xdd42068a4707ca) (w 0x257c4698f9084a3 0x35743a180f7112e 0x94410590371cda 0x16c45108081161a)) (q (w 0x103452383e52072 0x946575858d1426 0x257c524c06b112d 0x40fc586c66d1d5e) (w 0x284c1288acb16db 0x2922128caeb0b1a 0x2043a188370cda 0x7fc1884f478052)))))) (q (q (q (q (q (w 0x3bbc1d0901e8623 0x6ac0b780e1129a 0x26dc13082e905d6 0x15f408082371542) (w 0x17ec56540e18cda 0x103452380e12073 0x40e450940e19426 0x26f480f89b6a087)) (q (w 0x3b1c5108dc701fe 0x260c8028e39129a 0x410c080840d148e 0x284c11b80e1112e) (w 0x40dc56540e19e8e 0x2bac2c68a1301c2 0x321a070c251125a 0x28842fd8e8f042a))) (q (q (w 0x3fe3a281010b62 0x284c128892d01c2 0x284a070caeb0b1a 0x3fe575858d01fe) (w 0x334170802d0139 0x357c2b180b101a6 0x3892128c5f70bd6 0x225c39782590156)) (q (w 0x39b40ac80f7020e 0x288403e82511f4e 0x7b40fd890d129a 0x7a407f892d03ee) (w 0x145c7a040ff81c2 0x3ea4175809d04c2 0x3e9c15683ad1cda 0x288403d82511c5e)))) (q (q (q (w 0x7b40fd890d129a 0x9460f4892d03ee 0x1fc4a681f11219 0xab41d68e6d039a) (w 0x5840ac8a210546 0x4040f487450b62 0x31040d6407f84a2 0x93c12581cd834a)) (q (w 0x117c206807f005a 0x40e4128810103d2 0x38bc4a6402d84a2 0x24340fe81f11442) (w 0x3fc01682b100f6 0x16345098aeb01c2 0x1fe0188bcc805b 0x73a070c21f19a5))) (q (q (w 0x3dc44b86b90676 0xecc10f807f01c2 0x284c565802d13ca 0x2baa03fcaeb0b1a) (w 0x28842c68a131d8e 0x225c336825c81c3 0x219474282e90052 0x26dc54b83a91ffe)) (q (w 0x2794070821f00fe 0x2c3412f402d805a 0x384016903706b6 0x7dc235402d80fe) (w 0x3e2c3a1407f87ca 0x3fe1ce891c81c3 0x3cb20e7c23f2095 0x132439542518c4a))))) (q (q (q (q (w 0xac62598ddc855b 0x204c5458357112e 0x403228bc5791b7e 0x145c0408eef10d6) (w 0x145e2bc8dbf0262 0x2c7c1118551205d 0x132c43781011ef6 0x1fe444b84971dde)) (q (w 0x39ba24bc08110d6 0x125c00484b31dee 0xaec15f833b067a 0x40fa24bc5170102) (w 0x38228bc1051dce 0x125c28b87f915a2 0x29142d88a130af2 0x386328802d0e9e))) (q (q (w 0x3b846af85c31705 0x2e5c39b85871cae 0x139a24bc4b1005a 0x29143a581530e2a) (w 0x1a5c24b8a130b62 0x2e5c25887370b16 0x24b224bc02d01c2 0xc842c588310202)) (q (w 0x15746af890d0af6 0x28ac27385510ad6 0x3f441dc899f092e 0x26dc61489cf068a) (w 0x3842d88a450762 0x158e2f985888a2f 0x20c4496858d8202 0x357c486857b0642)))) (q (q (q (w 0x125c51585510ad6 0xd147e883b9133e 0xec44db8c29139e 0x1ae607085b1148a) (w 0x8e41908e6d1ecd 0x24b44808a471062 0x267c50085f30be2 0x9a45a54239868a)) (q (w 0x1cbe359867d0816 0x225c07b82391e91 0x28d426284cd1abe 0x1ae427284bd0e5e) (w 0x145c25384b30956 0xee44cf84971456 0x3841d889b71fa2 0x16c45228c29139e))) (q (q (w 0x34f44268c4a8a2f 0x24b478a8a4707be 0xc842be85d71062 0x55448688971dc6) (w 0x54c03e806b029a 0x8fc1a2851700ee 0x30a44cf89b7139e 0x29141dc8fd10762)) (q (w 0x28ac07089830b62 0x1fe46d94517892e 0x2c246eb84b30472 0x125c51589830b16) (w 0x8e628b8a130af2 0x2b443fc814d12f9 0x291235cc5790992 0x8e47e8872fa07e))))))) (q (q (q (q (q (q (w 0x8e624b80e10526 0x20cc4b0881d17e1 0x1acc07581b7039e 0x1ae451a82690472) (w 0x8fc28b8a1301c2 0x73e1a284971456 0x8e64968f15148d 0x73c4e783a50e5d)) (q (w 0x73e24b80e10526 0x8e61ef83dd0471 0xee451a8eb91489 0x145c50980e10d72) (w 0x73c4cf84971456 0x28d44078a44839f 0xeb44cf86b90762 0x145c50981cf136e))) (q (q (w 0x38607084971456 0x56a0e7c1011301 0x1dc2734497874a 0x96c297878c8a2f) (w 0x3b40218a8510ce 0x39c2f2884b0042 0x30442328c3717a6 0x10943aa8345171e)) (q (w 0xac69146b987ca 0x73c74281610b12 0x66a015c2150bf6 0x1b9474e419b83e2) (w 0x1fe609285aa8e5f 0x203e27784f90c15 0x3a433c6151bcd 0x343a437cccd0986)))) (q (q (q (w 0x24062e185350a26 0x175c2f18aed0b11 0x15542f58d0e923b 0x34745d5825a9303) (w 0x2a2e7e98b891403 0x26d2565c83d125d 0x3f40ac4aeb9812 0x30618a80c0961b)) (q (w 0x1a8a5a5cf7100fd 0xc8468446a3843a 0x4bc09288c89757 0x2fc66b4865e979b) (w 0x1dc2a9853d184d 0x154e26b82708a7b 0x1d7a620cbf91095 0x343a3afc8431152))) (q (q (w 0x27bc64785fd1936 0x1c6419587088bfb 0x27be09e89a09153 0x122a643ccb909b1) (w 0x34bc7524c9ba04e 0x37e44d94cb98426 0x334e3a589b2999b 0x1c8a684c9b30f8a)) (q (w 0x1d7c47448a99152 0x2bd23afc78d11de 0xffe1f783ff0df6 0xfba4e4c9c914a5) (w 0x2f8c1018bfd0656 0x348e2ae8e5c97c7 0x34be1958c591bc9 0x1cf2233c46714a5))))) (q (q (q (q (w 0x38c39e45cd8b9a 0x1b7636e8e8a9ad3 0x240426f4db38976 0x16b26e3cdd90992) (w 0x240403c806d1b86 0x13f2036c4df09c6 0x1574687866d020a 0x1b42658ee112aa)) (q (w 0x3d042588f690306 0x371c4d786b5130a 0x377a036c4b10306 0x14c45e64dc38102) (w 0x2b446e189011b8f 0x1b47c98f311bb2 0x1fcc2d4406d8af2 0x3062a180c08fe7))) (q (q (w 0x3edc2a1c5131301 0x138a4c0c06d1352 0x1ecc7694dc380b2 0x2c4e30d8b129bbb) (w 0x26aa4c0c9810e85 0x260466945438a86 0x3796212878c99a7 0x10ac32f8dfb1121)) (q (w 0x4ac7964de78c36 0x7ec2f989169bf7 0x38be36f8e8a9c4b 0x26044d98c291341) (w 0x2254712865e9c73 0x175c30a8f0f11da 0x144c2a38d0f184a 0x268c4d98aeb0a86)))) (q (q (q (w 0x38e466989811a12 0x14cc46e48ed8aa2 0x30444f789349c4b 0x245c68e81fb1bce) (w 0x2bac2eb85f3187a 0x343c6698547184a 0x23b44d485131c4a 0x26cc68489a30a86)) (q (w 0x1d0a2a1c9011302 0x371c2d548ed80da 0x25a2480c5790a86 0x1dbc57589b300da) (w 0x26063df8d2e80db 0x16b24f7c12b1d89 0x1ac2704c2590de 0x34be6cc84e299a7))) (q (q (w 0x23226e3c0771cf5 0x13bc4174de781ee 0x26cc0368742905f 0x35fa036c76f15d6) (w 0x1e3a6bfc6fd0c7a 0x150c33a4e39a006 0x13542d545438cee 0xd5c09b838c9cbb)) (q (w 0x39ee3df8ee49cdf 0x290619f87c71481 0x240626589011ef5 0x2892677c10519dd) (w 0x1dc5e64a25820a 0x3dc26d8c5a9d1f 0x33bc2d5804d1192 0x1822747ce8f0af2)))))) (q (q (q (q (q (w 0x2f365e68609820a 0x3a7610d833f01a9 0x12825a3c101168d 0x2bb458b49019202) (w 0x3dc4804b17922e 0x26dc3f98dd7020a 0x15e45e685ab12aa 0x2c5c28385888fe7)) (q (w 0x2a2c3a7490195da 0x1fcc3c48901030e 0x2bec30689ab123a 0x26cc5758c3d1d56) (w 0x15e47478bcd11da 0x23b62fb8d0e8fe7 0x1752480c2ff104d 0x3a82154c5870552))) (q (q (w 0x1ecc6c74a8b8be6 0x363e3d38e2a979b 0x1e7c66f83131745 0x38ae3d38cdf8ec2) (w 0x2662476c5eb11d9 0x1d545d64999884a 0x34c108809c975b 0x4fc66d4e8f819e)) (q (w 0x4bc79a4ea18966 0x1ac26690069d4b 0x27fc28788469dcb 0x1e343b987750c3e) (w 0x2a14470875b1c42 0x187e3aa882d0fca 0x1d6e65d84c91a5d 0x3d422afc55f1dbd)))) (q (q (q (w 0x10743ea4d2f83f6 0x133457c441d884e 0x160e2c185c6884f 0x2ee22e3c12d198d) (w 0x1f561a78bf718ee 0x2be648281f11281 0x231225dc4bb0d21 0x2114161849b093a)) (q (w 0x143c16d86f31176 0x35ac29785bb05f6 0x1e342318bc51c7a 0x2a1442688e10f1e) (w 0x1dbc4168b230fca 0x3a217dc3df0eaa 0x34842be80f702f2 0x126e25984ab093e))) (q (q (w 0x1d545e28a8709d5 0x1a9c3988c1316da 0xe0c4cd81e514da 0x361c4ce84970bae) (w 0x339410586331a96 0x131429282870d32 0x12cc441898507ba 0x127613e8ec50962)) (q (w 0x13142c7872b101d 0x41427b46f3830e 0x1dc27b484581ee 0x2c6c48a81591846) (w 0x211437988451266 0x266c66d898f081a 0x17dc69046f39852 0x3b1c4c848838bd6))))) (q (q (q (q (w 0x2a1e2c78883118b 0x24540ac8c231b39 0x2db668889331636 0x12cc24f83570935) (w 0x126e6888933150e 0x336c4c788d31189 0x37d424d8c291336 0x336c614898f1336)) (q (w 0x2c82543c45f01b2 0xe3c15e8b2186aa 0x27c41d080811e16 0x304e5c4874e9773) (w 0x3ff2672c32100fd 0x71c1c74d9d99fe 0x71e1438ee511ca 0x34f460c82371f65))) (q (q (w 0xc842f1846b109a 0x82c4948909143a 0xf7c0f481ff040e 0x59c07b89fa9def) (w 0x26cc0e38ef702b6 0x3c2e61489491b3a 0xe2a79acec7118d 0x3dc1ab80e9037a)) (q (w 0x1cac79a4f478afa 0x3c2c79ac4a1093e 0x3e143a14f498d8e 0x19b407b815b1e8e) (w 0x10640758bd49e8f 0x7a41a1834f126a 0x331c0e3838f02ba 0x3d24143806b11ca)))) (q (q (q (w 0x71e1498f0b1e8e 0x31bc2b38ec71e49 0x133414987431ef6 0x76c2ea4bd5850e) (w 0x3f342c2813903a2 0x138c39887390e6e 0x13342138f7b0d5a 0x24d20e8c06b050e)) (q (w 0x76e1f283df162e 0x26cc77b81d102b1 0x1ac7728bd51292 0x4144fd41d19852) (w 0x1154640442781ee 0x2f143ba88370ea6 0x352c25580188ea7 0x3c943a985d70b1e))) (q (q (w 0x12c47174837910a 0x221407b8836962f 0x82c3a985d70a62 0x1d4e79883df1e4a) (w 0x12c458b851704b1 0x82c0c548379dfa 0x1adc7928753162f 0x213453387431d8e)) (q (w 0x3dc57847538526 0x14c46a588850f5e 0x33947d7890697ab 0x17ec2fb89250f5e) (w 0x232a5eac18b17aa 0x308c0ac8ec500ee 0x1dc4644c818202 0xf7c68e81db1846)))))))) (q (q (q (q (q (q (q (w 0x231c24f872a83b7 0x5640fe80770942 0x7a40808c231902 0x6c0fb88ca9903) (w 0x7dc28c89249197 0x331c28c8906998f 0x1dc03e88cb0cda 0x7ec57180a89197)) (q (w 0x6c25084f109fa 0x56407b8105108a 0x232e0f48c811196 0x3206250849f09c5) (w 0x331e08284b3201d 0x100a717cef71365 0x3a40ac81790416 0x32042be80f706ae))) (q (q (w 0x364094876f198e 0x3e7c3a14ee588be 0x11aa785c2931def 0x36740ed88cb0ea6) (w 0x6bc094845f01b2 0x147c17a83191e16 0x12ac2c785210a26 0x97c0358c2919b6)) (q (w 0x56403b82930cda 0x1dbc6ce8c230822 0x15f4074817705aa 0x364094835708a2) (w 0x14645ea41db88be 0x15441c187530806 0x5540ed80191bea 0x5e478581c71dca)))) (q (q (q (w 0x3dc1ab80e91846 0x1dbc008857d0cda 0x30a46ce8cdb035e 0x55622f80d90252) (w 0x55479a8077198d 0x4a40d78d9d03a2 0x336c785845f01b2 0x39420aac1291852)) (q (w 0x1dc4d38f6d03fe 0x1a441768259020a 0x71e33f8efd0962 0x213460c85d71fe1) (w 0x308c49481f708d6 0x242403b832113f6 0xf7c2138ec502b2 0x26cc5138e2f03a2))) (q (q (w 0xa4c0e38155141e 0x4a466d81af0ede 0x117c06c8d9d1852 0x74613e8bb882ab) (w 0x12740cc80850c39 0x10a420f82d71006 0x2f145c882d511c2 0x175c4cf816302ee)) (q (w 0x100c3d881f701d2 0x2f6c47c88810b12 0x61c25987390e6e 0x3b2c37c85511d8a) (w 0x2db427784f90de6 0xa1c1ef849b1a22 0x26144c7899b0506 0x7444cb8a87038e))))) (q (q (q (q (w 0x336c6148d9d02aa 0x51409481af0ede 0x256a0aac45f01b2 0x11943bb82f90a12) (w 0x5de6c18d7308d6 0x71e27784f30c89 0x8d414a8d9512e5 0x40545e8874683b7)) (q (w 0x25aa11ac43d0f12 0x76c4b385b10782 0x1dca0edc43d046a 0x8d61f1846305b6) (w 0xa0e52983011c41 0xc062f585f71319 0x2f121c1c1ed1665 0x10941f284631546))) (q (q (w 0x109e18682888783 0x3e92214c17103c5 0x1ecc7f444518f56 0x12760988e2c8937) (w 0x29aa30ec6391bf5 0xe7459646f3887e 0x156e2fb855a8e8f 0x1faa3a9c7c71a85)) (q (w 0x1d9c5f247eb8f4e 0xf3e21d83ce9197 0x3c7a21dc5810ff1 0x1e9c67447f98f7e) (w 0x3fe09680fe94d7 0x36b2543c5351c49 0xd1401e4aa38d86 0x2cb66c98dd2807b)))) (q (q (q (w 0x39a2599c7bf1c09 0x1f1c46b4b6d8026 0x2ee62808f6e91af 0x1f524a3c231128d) (w 0x18cc1e547d59b26 0x2d2e1f28b4a8797 0x5da46ccb2311b1 0x40d468c41779ade)) (q (w 0x27c604081d113e2 0x2f564a286b11285 0x2f9651986b11451 0x3a8a04cc0990399) (w 0x308e3e381cd843e 0x19ca36ec4ad0db9 0x3f92663c651177a 0x5d2674c7b10ece))) (q (q (w 0x170c57b417586ae 0x26726a1c21f1846 0x2f6a6b7ca290d6e 0x15542a24b5f96be) (w 0x2a262f18a889ae7 0x290a5abc7b116ad 0x3d5c45c4d838e86 0x1dd26c9c4a10946)) (q (w 0x36026cac7570b76 0x36c41c44c419882 0x4bc4634dad8726 0x2442af4dd3824a) (w 0x7c00e870e8abf 0xb7c5d7829d12c2 0x8fc33e834504d2 0x2a14655871c803b)))))) (q (q (q (q (q (w 0x11945f0884b0da2 0x3e45a1470f8eaa 0x10ac6e78d8081f3 0xd5468f82d49687) (w 0x10344ce4cab8e72 0x2cfe3148b3e9b03 0x1d2a6fdc34517a5 0x381632888b5916a)) (q (w 0x3cfa586c0771619 0x17ec75e4b6196c2 0xd3c1ca8d1a9c4b 0x5cc2f785d49a37) (w 0xe7e134839e82e7 0xafa2f7c08f1bfd 0x33ac3f3425384a6 0x34b436f81da9bff))) (q (q (w 0x34b619d87b31a26 0x2832716ce311c65 0x1bdc6434a0d80ee 0x18ec3cf4c878f5a) (w 0x48c5f54e2f8ece 0x1e725f5c9cd1a36 0x3b1c37b8a1f0f62 0x212c62887a9148e)) (q (w 0xf242828a4b0686 0x20470f8e0307a2 0x43c4bf874317ca 0x24ac5878beb13c6) (w 0x252c6058a43075a 0x9dc04088648793 0x367c15f4beb875a 0x1d41278f5906a2)))) (q (q (q (w 0x25fc5f583c90932 0x324a1e4d047075a 0x223a24cccef0e76 0x2fae1158e4d1d0a) (w 0x3b9a68dc7b31b11 0x3434447857b0062 0x139c2718551099a 0x12c477e866d141a)) (q (w 0x267435a8a330dba 0x49444740319ade 0xc43a14d6f825e 0x1d3c701ca431b13) (w 0x380e1d88e029c3f 0x362652183ad1b11 0x17ac5504e338762 0x41c5784e518af6))) (q (q (w 0xf2471f4af18bee 0x25fc01588cf17ee 0x2a8439d81070b1e 0x36224bfc54d1422) (w 0x287c4bf8d899c0a 0xc47028d8292ff 0x287a018ce051486 0x41c5f54d839b12)) (q (w 0xc60188a1e97d7 0x87c5878be50e85 0x28446398e051486 0x28442bc8c470792) (w 0x17ec6c180310792 0x39445788d0d12fe 0x2faa018c107143e 0x106479443c99d6e))))) (q (q (q (q (w 0x5e40b7840292ff 0x13823eec57d0fba 0x380c1e44b0fa032 0x8ac50643c99d6e) (w 0x38cc083815d1dde 0x32fc2598d6e941b 0x28340a58e1e97d7 0x3b1c50843c98792)) (q (w 0xc60188a0d17d6 0xf240188c0b1485 0x33bc0148e9a8063 0x10d453943c9820e) (w 0x29ce468865c941b 0xf8c36a8f7108d5 0x3b1c4d44beb863a 0x2d5a677c7f31817))) (q (q (w 0x3cc43a14d838ace 0x3334040866d1b13 0x380e03b806b1192 0x1baa702c10102c1) (w 0xa0a179c2f30a46 0x33f42a145238c2a 0x139a2a1c7b108b6 0x18c46878e030956)) (q (w 0x19a64d586690c4e 0x2aaa4afce0312bd 0x86c5bf4cfd8f62 0xf541a580e696ff) (w 0x12e625c858e8697 0xdea668ccd10755 0xce47c44c97992e 0x387e29d8bda8673)))) (q (q (q (w 0x3a2719c0791c21 0x186c5594e6982c6 0x1fa2772c42b03ea 0x26623f4c4cb00fa) (w 0x325a777c8ef10a6 0x13940ac84bd021e 0x266447d856b0422 0x210c43b891715da)) (q (w 0x23bc474837710a6 0x1d5430a8f0f084a 0x30a466689a1136e 0x34244d18eab1356) (w 0x2bac3f989a90e7e 0x245c5768db8992f 0xf942f18ac8999b 0x3bbc7874ac983f6))) (q (q (w 0x36e470189b69b73 0x268c75589ab1fda 0x1fcc4d48b891a12 0x325c575873f156e) (w 0x333264bc73f156e 0x26846dc88fb1fda 0x34244d18aeb1852 0x26dc75589ab0e7e)) (q (w 0x1fcc4d48c971cf2 0x325c61d8984992f 0x33367a08984992f 0x1d2a684c4251e51) (w 0x26ac64b874f2036 0x2692575caeb1d56 0x1f1c2f449a58496 0x1b40aa89b48bd3))))))) (q (q (q (q (q (q (w 0x23ec7f68f74992f 0x325c49a4e039756 0x1b44da89b71c06 0x3dc47288c880db) (w 0x19241ce8d2b16d6 0x1b44d18b35073a 0x36244d587f31352 0x33bc57589b30526)) (q (w 0x3eda036caeb1366 0x26cc09889a913e2 0x1b44c2895515d6 0x2554036898503a2) (w 0x1b4693838c80db 0x269469541d184fa 0x1b44aa81d10606 0xa4c1ba8b1d04fa))) (q (q (w 0x26cc28c898483a3 0x343a0e8c1d115d6 0x1bdc67487b1177e 0x26a40368ecd1f6e) (w 0x26b433f8aeb1366 0x3e4a036c7f303a2 0x159c3a186b5199a 0x2bac4d9806d135e)) (q (w 0x2bac60589b280db 0x1b44d541d18fe6 0x7444d5406d83a2 0x33f411688ec83a3) (w 0x25a42a1866912be 0xc0e57589b30fe6 0x177c32d85090ee1 0x19261b08e668a87)))) (q (q (q (w 0xe2a32dc7bf1b99 0x94a334c6f31956 0xcec68d407980f2 0x744328830284a7) (w 0x26d468e8c408607 0x26a44b481190c42 0x82c10a89350fe6 0x1b40e889a103d2)) (q (w 0xc0c4db8aeb1366 0x183479146f39346 0x175c4258a8514a6 0x10940e88c1108ca) (w 0xc0c4db806d1342 0x379c0ac47719a3a 0x19cc68781d7011a 0x2ac0e888ed0316))) (q (q (w 0x1e9403d8c2d0162 0x7dc49a88fb0ada 0x245c0e8877103da 0x25a43de85fc8317) (w 0x17f60e88aeb1366 0x168c421872d13d1 0x43c12d893b11de 0x357425e860d14ea)) (q (w 0x159c768838716fa 0xc0c4db806d1342 0x7443f989a915da 0x17f44da818b030e) (w 0x2322036c9a30de6 0x26bc3368eaf11a6 0x7443a186b51e62 0x62e57589b3130a))))) (q (q (q (q (w 0x389c5df406d80da 0x1dac68f8de88607 0x3a0c0c545fd8cfe 0x1b422f8b350f8e) (w 0x3242036c1d10ca2 0xcec1fe89811906 0x74624c83668317 0x1e02379c7551741)) (q (w 0xea41b5476b9666 0xfac788436b80da 0x1bdc33f87ca8ee3 0x12448138c2a8f4b) (w 0x189c55a47f3873a 0x23965f7806c9193 0x36da1fec3fd00d9 0x1c62476c6270c62))) (q (q (w 0x155427f853f174e 0x3c84671801489ff 0x23ee1cb87d48e33 0x8408881150fdd) (w 0x1ec1dd47ef81ce 0x391248bc15902b6 0x1eba49ac1af024e 0x30ba49dc6290c66)) (q (w 0x24d476249558be6 0x35224afc1010112 0x18f46a049699562 0x26166d98d5a9303) (w 0x397225cc5f70971 0x8a403649a1825e 0x12660a484988453 0x233e1a78397119d)))) (q (q (q (w 0x2a3a4d1c06b1cfd 0x1d545c241098212 0x3b9c7ca8b96934b 0xc4c65b49a98962) (w 0x26ae239871b0e46 0x3d2a1ffc47d07fd 0x5ca4d6c76516e6 0x841df41738c52)) (q (w 0x18a631b8f2c877f 0x7724d7cea918b5 0x1baa4d9c1e10a82 0x3a7c03c8e330d1e) (w 0x1f1c2f6839b0676 0x37fc588468f8ace 0x26d66d88d65071e 0x33ac20a83c50755))) (q (q (w 0x26de64d8ece8757 0x3c25780270971 0x26d431586250b4a 0x17b43e3800d13ee) (w 0x12e628f86ea895f 0x16963e384831d3d 0x1c824dac4c91c31 0x27c62b38e1d0e12)) (q (w 0x2d7453ac62b11b9 0x18ac2a24a8f8e12 0x17ac3384ab18986 0x1b94558800f0c4a) (w 0x10fc05c8a8f0e3e 0x88423c8db10886 0x2af40048c21136e 0x159c4da800d0f8e)))))) (q (q (q (q (q (w 0x2a3c38f40b98d1e 0x36c421f846f05e2 0x40a2237c5670f8e 0x1242547c32b0906) (w 0x2aaa2d2c7c70b4a 0x1f1c17884b9095e 0x2a3c2d244af8bda 0x334225cc7c708de)) (q (w 0x18b463f87a10e6a 0x9c5d945a58886 0x12bc1d58257134e 0x17b44db84b905e2) (w 0x26d42d2800d13ee 0xeae3e3868f0ace 0x16941d5846f0171 0x26d4347800d0f8e))) (q (q (w 0x147c38f40b98ace 0x94433c8709001e 0x10fc2398475151a 0x159c4da87c7070a) (w 0x343e389f0870b 0x3a1d5c567136a 0x328c64786790bfe 0x410210cc7c70432)) (q (w 0x11be3e386670ab6 0x159c4da8d23202d 0x11bc5558625001e 0x864675848f0d1e) (w 0xe4c2f683ab0ace 0x86605c83850f8e 0x3a1c2c4c314e9 0x19dc33c86250bee)))) (q (q (q (w 0xe1405c8219090e 0x3a05cc7c70ace 0x2e431688cb0ab6 0x1cba05cc7c7070a) (w 0x13d426b4219866e 0x17dc2f486870c9e 0x1f1c27784f30ab6 0x2e4004800d0ace)) (q (w 0x163c0138f3e8727 0x9e259800f0bd6 0x308a1d5c4c50e55 0x9c1d580091c92) (w 0x9e2b38e190966 0x11be33b85c30cf1 0x9e05c8393004d 0x2e624f84a109bd))) (q (q (w 0x159c28080150032 0x12c024838e8727 0x2f6c37c8f86890f 0x19dc29c87431dba) (w 0x159c3e385ed043e 0x350a1c9c3930ea6 0xb1437544af8f8e 0x9c25783928973)) (q (w 0x31e4128886e804f 0x15e47a64393826e 0x9c10f845a895f 0x3dc5b540278f8e) (w 0xfbc657455b8246 0x80e101832b1922 0x16248098fa70945 0x16960a1840287df))))) (q (q (w 0x28122f4c40d1411 0x103450345ed881a 0x1a3e2ef88a48bff 0x26fa395c67f1a3d) (w 0x20b426a8a851a7e 0xd0c1ac835d1172 0x17f42bd8c6f0e7a 0x12ec60682370546)) (q (w 0x1bb438586f90d26 0x27344e083df09b2 0x1edc3e18de9139e 0x1b44dc872b0f5a) (w 0x256433f83af076a 0x151c74f0e96 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,421967749017621098016838501415330152333316),(1,140204712976574),(2,140202833838287),(3,51509329287318229683920250671667920900),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(14,314468205850280745918492221481),(18,515044718053547161499015979150),(19,123708011634809),(21,1013411082101039252),(22,17047003262),(24,16912916604),(29,4685909879624235917343),(30,886454532439467932373360123908),(31,8781690611767021191318),(32,101166882300068),(34,1724914395572043808),(40,7600927857562304512143),(49,130855843766437),(54,1474612),(60,1031425481550143621),(63,11806479192864883712017),(67,2988723844902211919876),(74,41210530509533317509903960959219826808),(76,41875144485144063923347094947568451728),(80,389300641935207681905832873525591345864708),(82,389300641935232441916208542080267184160785),(84,1008926177124515936),(86,4422080338314117699579800034803847),(92,936837792733905028),(93,51177428023221085793878941840464576518),(96,131402243891334),(100,8449617709735532109986),(108,1573027),(109,1022632168259496368033604354070),(112,139646433239129),(114,1491011),(115,19647332235249081641074710),(122,963869836059918422),(124,14765236371),(127,968380035038969991),(132,14094147717),(143,87421711728785),(153,100615985537171),(156,8523251546600273862791),(157,74961333834901890245099640),(159,7932987261437885997188),(162,67),(170,1040432129907859521),(178,3481957),(179,101165808402565),(180,2150128559605231334346751075393563),(181,4686022490505305563183),(185,9224385467181551575197),(186,8080498149338322731155),(187,517282369375186869726752533728843304239136),(191,130857387614374),(193,15369732311),(194,995397782834733202),(196,77682782190751096599478337),(197,9334921797192333533346),(198,28409064391208423985656142097124633493288001970198),(199,8302025738897511932049),(202,77682782190751096734187585),(205,11806208975237504294929),(212,71636972226331059244212378),(218,122060220588179),(219,11363649242107862130708),(221,11437553318590417354774),(223,127008023093384),(224,62870636590030026458628232),(227,1144037465621446861),(230,140752589668545),(231,15101100189),(232,66497709295864333458284678),(237,1148524020670759033),(257,66498041319243261653786772),(268,140751247253677),(274,13208413748962578186278),(275,26296534901074886576562205),(276,77078282130749906077515828),(277,101167217836179),(278,1148556458747240655),(281,2150170653798176453410861072367660),(282,114859759342613973703311405),(284,9371891814639795150901),(291,1148557006153949346),(294,15503482966),(296,123709756727446),(297,1148544912532709545),(300,810742502202318980),(301,14093884498192558989367),(302,1026915284316102788),(303,1026919682362613892),(304,1026919682631049348),(312,995408230879887496),(313,4828255632155160073100154185134072239816556584),(315,123158255804585),(321,1720444885033271343),(322,1071983718196174983),(324,819750800968704134),(325,1035927981531660455),(326,1035923583082487942),(327,1035927981128999046),(328,1035927981531652230),(330,1335399),(331,115462479855749),(336,711654512695975969),(337,9187519006127575867446),(339,15237452002731508555814),(340,5071152112789361013403091452731526),(342,127008694264004),(343,38388006895667805359087654),(344,1720453),(345,8744747577974843482260),(346,1008889338518044702),(347,8301904128514842706080),(353,1769972931565568044),(357,968378385838825638),(358,1950088878576943126),(360,1035946123473518759),(361,12953346088),(362,102266259734690),(364,11363649242107862032389),(366,15385147558008279416877),(367,89767428043307229095829545),(377,138554371768461),(381,93394205601230858849075253),(382,13208337187768711503919),(384,1117016417478754424),(385,633894821798364755262734704836),(387,9445804952206936891567),(388,9445881521095975510191),(392,999920074226901139),(401,32038895664264827462058000),(404,633883637721715641268445642897),(410,1148557008301211796),(412,102266460979345),(416,118211594215559),(421,37781330218942360132517910),(422,1396163716931960851),(432,968389931314954423),(433,1148524020133863584),(435,990891434696556676),(436,14899929271),(437,1148524018724503604),(443,4612235510912603635741),(449,38388006850631808615440413),(450,15101255887),(451,1013431975908999325),(457,8302003219251651166355),(460,37783433336941040001228877),(463,33249260523575288963399721),(465,106115020095621),(469,127008694198468),(478,69520355926838176094994600),(479,6936816843775834868121989047033862),(480,38388006873149807222194205),(484,101167217582213),(485,68009715035039967707537544),(486,77078319199902630703136940),(487,9334921798841399500947),(492,1711436584052023325),(503,8117382634685338910854),(504,1013416031312691357),(507,1139514621251829917),(510,139101174472756),(511,5192920850138506127530136230445213),(513,9298167939327006572692),(514,77075699505508196780597405),(517,13134545706772720951337),(518,16979533911),(519,1135012671898681519),(520,1135012671898681500),(521,9408978994413287415970),(523,26296424243129542303277076),(526,14352044306644888551455),(531,819747502366515334),(532,67102393593621030745907342),(541,14430027923),(542,1148524020670759074),(546,869299742987010207),(549,860288145685758111),(551,1148522919883980959),(552,1148557007093506231),(553,633902378470293655521213210786),(556,122060220784775),(557,140752589529248),(560,623989487800123290906336002184),(563,314474552378630200908149293088),(564,11806488200064071442464),(567,1153045214363517088),(579,855785096552194183),(580,1013416031379587205),(586,16980582583),(587,1121496923267842196),(588,828761847373045893),(589,140201625657503),(590,100615448461398),(591,887298196832829572),(592,896305396087570564),(593,950348591616016516),(594,124804368744580),(596,1126026365982359730),(599,15101255885),(604,1135037413527748783),(605,1062975421309206734),(608,1144037465621446814),(616,14899929223),(617,69823804943402543954854023),(619,1035945575865442438),(620,136905171460322),(628,184724061036560),(629,945824577910268267328631742508),(630,119687567288493311217205314),(632,923326993851793540),(634,1148544912331382946),(635,932334193106534532),(637,13208364209366676987945),(638,986377388634980484),(639,940911809411383594886909370490),(640,119860593524899),(642,19647258425752038611853334),(643,9371954918371362455710),(645,1720444884026400827),(648,125909249695949),(651,13960249477),(652,8120999977),(653,1035953266741813289),(654,106115490029746),(657,14093884498192760496175),(661,123708817023136),(664,1802373),(670,932352885542494341),(673,940940819941250607205258559565),(678,14765711541),(681,569519219118942952499522371718),(685,106115154313363),(687,7563885733583007129735),(688,126113435359428612),(689,120410617389204),(697,11437553313092724973609),(698,1022569605757963434224976732191),(699,15101075613),(705,1017935026518900883),(710,14698561693),(717,8412544059460740628628),(718,17614238568165740544017971682778382365),(719,262463237744553761983627837444),(722,76170591758966838179102871),(734,118210788761747),(736,129661795582611912733114394),(738,9298167931629485654164),(739,1040432681274720391),(742,1017936126030790834),(744,981897982156251301),(745,9445881514501657313446),(755,140754468380829),(756,1139537163924217958),(758,1139533865389334624),(759,779210707002597512),(767,1139536064412590180),(768,16980385949),(772,1761413),(776,122408425186410819356295234),(780,14093884496543895789647),(782,14698602655),(783,51344007512730298545539453113579569196),(788,140202431144086),(794,140204444541154),(803,8265145769249180598430),(804,999917327729803447),(805,76775054655261157344133270),(806,178128199131140),(809,886396201694690895436865437737),(810,1134981881210372192),(813,76471679389625042964070560),(816,12728730841903350251586),(820,567034875674092082719200919702),(822,1876115),(823,9482639885311252005000),(829,13135104156977221902372),(832,15436906723),(835,120960239321221),(837,136900472389672),(838,13134550211474074664996),(839,2576175538225075449395465035399212),(846,711647912471830561),(847,1072075721353374567144484126761),(848,886396504000112938068071464983),(849,140752589652113),(850,140752589668497),(860,314474552821352054828417941533),(861,968375087236645000),(862,38387195256937462955900969),(863,101165808287877),(866,37782879934618826499858473),(867,12349259909),(868,13208422760010325221414),(869,14020088513049668362285),(870,93091014645392451370721300),(871,141304223694912),(875,1639370194458083372),(876,37480722203628425615786028),(878,15504023757),(883,628943061603883831368224251945),(884,76473007717332334281031812),(885,1135037413527748780),(889,38388006895661207953637405),(890,1648386740299874350),(898,140752992198832),(900,1144045712428351662),(903,515036253764817218455659315232),(907,9482567807375242477704),(908,1013428127752880263),(928,8707894651362471149736),(931,1153027620096893087),(932,66527232196649),(941,1040449722496647302),(943,314473646274736963220564008998),(946,11363757328498919055401),(948,1148544911525994658),(949,633901773896640326773589418146),(950,1144052860663316666),(952,11363757329598631878676),(956,9335174023513497829544),(962,1139548160517439645),(963,1153060607593291949),(978,9408879935012090527912),(980,15237582609869884022815),(983,1026940575633997924),(988,29318849481636657039179805),(989,123709689569415),(992,140202430685341),(997,8781690634856698331304),(998,67102393472023290916814995),(999,14905446623357811671084),(1000,1787965337157812228),(1001,1860020734655873062),(1002,7084378487253365866644),(1003,1823994134176776196),(1004,3318039),(1005,103366442524832),(1006,76170591592305613681623187),(1007,15385147558008749203476),(1008,572005537026596895),(1009,3514653),(1010,3547445),(1011,9445602263833815408807),(1012,7932996257091933094033),(1013,140204712624301),(1014,968375087236792486),(1015,10801235123717297160016109384839168021),(1016,3219733),(1017,633894820470041538923574083744),(1018,101165808402579),(1019,106115221397654),(1020,1139536612759666850),(1021,101165808377992),(1022,3318043),(1023,3416349),(1024,101709120962600),(1025,3547421),(1026,12349341829),(1028,3514655),(1029,3547423),(1030,11437445230550093045801),(1031,1135030266232430748),(1032,1711437685778645084),(1033,127008023134391),(1034,13960265873),(1037,3449129),(1038,3481897),(1039,3984960646211910934569),(1040,124826092160020613624643610),(1041,968374535534575763),(1042,1783483730447679532),(1043,1819512527466643500),(1044,1842030525603495980),(1045,127008492937426),(1047,1144037465621373086),(1048,250093206785087918140614320157),(1051,1040457421964083368),(1052,1391642524783001622),(1054,3137847),(1057,3547447),(1058,113810326331526),(1059,14942340130748496445506),(1060,896315842521899142),(1065,3547457),(1066,8117513257767505510534),(1067,819750800968704151),(1068,828761847977091205),(1069,968375087102427283),(1070,3318085),(1071,8412544059460740776068),(1072,968380035038970004),(1073,11843381700307326525471),(1074,1013416031379685512),(1075,314474552489432276835808804896),(1076,3252569),(1077,118209849221256),(1079,981902929958592674),(1080,3318105),(1081,2535541389237231524984684995149846),(1083,3449175),(1084,3514711),(1085,11437553318590417379350),(1088,756685010740740136),(1089,1013431426019033128),(1090,1026900988382969956),(1092,864771401797632064),(1093,15237582613717973393446),(1094,122060220211335),(1095,1134987379439861884),(1098,3514721),(1099,1143994578694602878),(1102,3416421),(1103,3449189),(1104,13154549853),(1108,77380624464301681490378945),(1109,3481959),(1112,139103322169540),(1113,963850593599782998),(1114,138555176222816),(1116,819735405523927094),(1118,1013411083510341768),(1119,1035908187637710950),(1121,12953346100),(1122,1008898683628609576),(1123,1008886589873487968),(1124,1148541614803345601),(1126,69822587354720235020370070),(1127,12282405028),(1128,1144031963700273247),(1129,15503990919),(1131,68009198625297191075578015),(1132,1032473428561901739074327486470),(1134,14899929286),(1137,3137845),(1138,869298643609600052),(1142,9408852910117939150934),(1146,215421213909605466986906886161),(1147,9371765736939972976680),(1149,864791745917010068),(1151,107765093073077),(1152,14905469169393964777511),(1160,127008694296791),(1161,140202431144134),(1163,614076294640315697284552753297),(1166,945824647734861876),(1167,51178016225478991900676069276831260692),(1175,11437553330685045162015),(1176,711649014467035166),(1178,1026908136349401188),(1181,8412728730136951906404),(1182,83021986971678),(1187,1040449725517136039),(1191,139100570427549),(1193,314470321470415540720478142508),(1194,8080520668986331078804),(1195,519972560299795235629690440237428496515116),(1197,262470492037476332793191841836),(1198,15369633928),(1199,8412431456273702166628),(1200,93393320049403090404974596),(1201,68915560935102388437680265),(1202,11806208965891655467037),(1204,115758484614792717451845673),(1206,1139537163991171100),(1207,21103604058730494755186195042805252104),(1208,1116979029250982008),(1210,15089914069593136472110),(1211,250083535267882063511752671273),(1212,9298167939327006965956),(1214,13288669317),(1215,11806776448033617313821),(1216,9408956492909435781240),(1218,8523427206229074116672),(1222,1117012568181407864),(1228,96718751479049957876768785),(1232,127008023134343),(1233,101165808476295),(1234,4686036004055584063548),(1236,1031448573576118440),(1237,77380624464301680483623097),(1238,37783433282871452972195881),(1239,7932946729592270520454),(1240,139099093852317),(1241,7637807818416556556438),(1242,127008023117957),(1243,5192866369290580309388714533257378),(1245,14765711517),(1246,887309742778802308),(1252,314474552378733797443608436758),(1256,11806479192865823432736),(1257,1116993323036344440),(1263,11363649245956354228265),(1267,32947139744644019507281964),(1268,11437373174605322534943),(1270,7563957791726800871560),(1271,118208171507857),(1273,262474118076930293647676858374),(1274,1950092727203282966),(1277,1116972980930379896),(1278,140754602811568),(1279,14905541226988472623148),(1280,445705566935737865860366737463),(1281,4686035992508094652447),(1286,115463853326531619520241686),(1293,932341890627657873),(1298,14765072517),(1303,8412706195644597207197),(1308,139100503318685),(1310,716158662347989127),(1312,1071986468787331217),(1316,1143994578895929470),(1317,11806208974138932191261),(1318,8265105220903373578304),(1319,8265105215405815439414),(1320,855785096552554646),(1321,1720444885033271358),(1322,122060489285767),(1323,1720444882952806462),(1324,68008276134952968137179152),(1325,118209647952019),(1326,14647106643980540108804),(1327,1148536116574019782),(1328,3383639),(1329,3383607),(1330,14093884498192760234015),(1331,3416445),(1332,14056855885013754445856),(1333,9408979002109734609058),(1334,131401304367238),(1335,130857387319462),(1336,1153061708313116883),(1337,871586562342371328102878609440),(1339,12617996333166656643094),(1340,16846127252),(1341,8191250673024489439367),(1342,1396149973036736534),(1343,11437373172956055117855),(1344,1153061709319733421),(1345,140202162667679),(1346,3383679),(1347,14430118095),(1348,314474552489409744542208614429),(1349,8080394567646874599564),(1350,123709488226454),(1352,14094344325),(1353,101712879157288),(1354,1148524020133838998),(1355,139647976980532),(1356,869295893823799432),(1357,13208364209916567396422),(1358,2892061),(1359,140204712665245),(1360,14765670581),(1361,4095636594410358423596),(1362,106113677393950),(1363,274854729019115366590001463342),(1364,55616122338037385077784606),(1365,140752589668572),(1366,9408708759741464232078),(1367,140204712886460),(1369,314473645795076575262272897056),(1371,101712879058984),(1372,17114833145),(1373,7932847631706153353351),(1375,8486529194685113376822),(1376,9445881505702410117279),(1377,139103590695108),(1378,1720444882952609847),(1379,101709120978984),(1380,37782510927668213398765597),(1381,14130777965446639697951),(1382,15827743316089871400992),(1383,15348127970173423058976),(1384,127008023134358),(1385,945889557857576023181557948438),(1386,14765711565),(1387,9445881522749269713084),(1388,122060220391559),(1389,140202162249863),(1390,140753327743152),(1391,3137857),(1392,8486529217774857560160),(1393,15101116552),(1394,106113676853276),(1395,2629943),(1396,160950945671151468505186172948),(1398,9999646748),(1399,1148524020133937302),(1400,15101173941),(1401,8191070527389791600782),(1402,9445868003702573760684),(1403,140752589652128),(1404,8264852992934283845665),(1405,118211594543254),(1406,92368976379944),(1407,136349442048052),(1408,115461676867485035196833886),(1409,103366442524819),(1410,968383332164452484),(1411,1148524020201029791),(1412,14765711508),(1413,65894242622850078675615876),(1414,87971467542661),(1415,981893583572369541),(1417,314474552489432272435614580767),(1418,963872030854643752),(1419,123709756670111),(1420,139102315061396),(1421,756693250768879644),(1422,101708449873960),(1423,13758939272),(1424,860288146155643045),(1425,3416373),(1426,1153060609606557853),(1427,1153060606586618013),(1428,15101173908),(1429,13758603411),(1430,9371774752393350267028),(1431,7342659925882862485639),(1432,1148522920622260386),(1435,963858837386477632),(1436,869295894495002760),(1437,88521222914112),(1438,88521222914078),(1439,1153045214363123871),(1440,1153060607592603709),(1441,38387896201692564555038751),(1442,140203236565190),(1443,123705595445384),(1444,3383655),(1445,37782916774043986040168465),(1446,1720444883154198590),(1447,950360688727212182),(1448,9335052421375286984858),(1449,57429880105953286979477646),(1450,160950945412874526877777371156),(1451,140202833739935),(1452,1008908029410410536),(1453,8458527442281703817503829112725540),(1455,9445868003702574022853),(1456,9445746390018014052488),(1457,9224371956933029240979),(1458,140752589652125),(1459,140203236532439),(1460,1035951070872805472),(1461,869295344135094420),(1462,626455997522896847766402809991),(1463,869295894495019144),(1464,1400655222401368096),(1466,14610298723676822274079),(1467,37783433282875301464260644),(1468,37783433282875301464145940),(1469,14020097521897922011165),(1470,13758603412),(1471,106115221340305),(1472,1711489367120257146),(1473,125909316911319),(1475,314474552304843223513463930918),(1476,136901613240372),(1477,11437553318590417354790),(1478,77075699519013497903227025),(1479,38385793119740276106379296),(1480,38388006873149807692054560),(1481,101165808459909),(1482,140204712960220),(1484,1445724208050700348),(1485,13758922888),(1486,1679496),(1487,869298094323564692),(1488,37783433305389451108974621),(1489,1153061709319880926),(1490,38387896201690914952200230),(1492,1139514621721690274),(1493,38388006850631808145678353),(1494,314474552489441284032781615133),(1495,1387141674270367780),(1496,13134635782615975370788),(1498,103367843486943064869191750),(1499,1396149973036736550),(1500,1013429777355882700),(1501,1126024165750956215),(1502,88517128732700),(1503,1153052361860325581),(1504,11437553318590417379366),(1505,123709890871459),(1506,1711437685778513980),(1507,38388006895662307465281567),(1508,309517654397557393561750044704),(1509,77378373727311666691178653),(1510,1148544913472233662),(1511,1153061709118496958),(1512,15503483006),(1513,19647332235247982129446932),(1514,8486529181490973843486),(1515,37781330218940160975044630),(1516,140753461969069),(1517,9445868003702574022860),(1518,833265998501306502),(1519,77078171598925696362324088),(1520,37783433354935644885319712),(1521,9445602261633315627165),(1522,9298194966416557285481),(1523,846777897297813668),(1524,1950092727203282982),(1525,37782658519626953905217568),(1526,77378373745327715944538272),(1528,2576106208444534829790038247866390),(1529,77077322904563873509294228),(1530,1148544913740849359),(1531,828761849185280148),(1532,15237582613718174720022),(1533,1720444882952634419),(1534,77378373745326614956474527),(1535,1148548761561579679),(1536,11437373174605322436639),(1537,1153061709319880894),(1538,11437445226701668032534),(1539,141304224751742),(1540,2072825),(1543,38388006873161902185701407),(1544,38388006873149807557795872),(1545,16710549556),(1546,37781330218940160975093792),(1547,8117414157133750182035),(1548,126035128835757662777286697),(1549,15790975927630359339028),(1550,9371909852130196578344),(1551,6567757048903082606739),(1553,15101313217),(1554,8191336271656999207062),(1555,936835043887792261),(1556,2039991),(1560,139102583545977),(1561,17181909161),(1562,11437274089915827929119),(1563,37781330218939061262123040),(1564,38388006895680449608409117),(1565,2039977),(1566,14899929238),(1567,38388006895662307666608159),(1568,314465182133594509408584589334),(1569,41875144472763756836151099224833032332),(1570,125355601207437),(1571,101166412464276),(1572,136900540366996),(1573,11806353092076122742801),(1574,7084252354570109820981),(1575,2039989),(1576,623979815286658158755778363540),(1577,1445689568937689110),(1578,19647332212727234408218646),(1579,9445795929614452318384),(1580,1139516821281816738),(1581,14430011540),(1582,4685954937063738163236),(1583,14093884496542821785631),(1584,1121500773102297247),(1585,2040001),(1586,140753461944496),(1587,113260906135695),(1588,7674633752569565028488),(1589,9408979010355534774431),(1590,1144019871287582878),(1591,127008962560166),(1592,1607853794636169276),(1593,1040455223410835663),(1594,123709756727494),(1595,77075810226508334890238102),(1597,74961592138865116760277112),(1598,1148541615004549255),(1600,729663413110751364),(1602,60150848751903525773131908),(1603,140204444541118),(1604,1148539963723579554),(1605,9445746381771073061040),(1606,6789217068525882196125),(1607,1153045214095073440),(1608,106115355779234),(1609,828761849185173637),(1610,14093884498192089145375),(1612,9445602264933327036576),(1614,980563363679048018061489979436),(1615,1153045214564835488),(1616,17614238573117501033245926504272347180),(1618,26296534923593984560586772),(1619,1148544911525945506),(1620,8523251547150365376687),(1622,8523395679379461947524),(1624,1153060609606852796),(1625,127008760733831),(1626,14094467253),(1628,77380661164109754017267869),(1629,15503909011),(1630,1022418282630906004),(1631,14430011573),(1632,140753462108336),(1633,1013430327111630998),(1634,1139516820879065248),(1635,8302034753246812422172),(1636,8707894651362471116941),(1637,62870636617056572025143429),(1639,38388006873161902521286687),(1641,114362498449543),(1642,13208364209916567396390),(1643,127007552766087),(1644,963870386419851397),(1645,15503909014),(1646,108314244595845),(1647,9445881522747390787746),(1648,1040455773166420136),(1650,11806479192864413949969),(1651,15369781453),(1652,140203236532443),(1653,1135011022027219100),(1654,1040457422433861800),(1656,1121496923267915924),(1657,1720444885033402430),(1658,127008693616775),(1659,14093884498192089227295),(1660,9297978754048064987190),(1661,9445881505702812680354),(1662,140202833854684),(1663,140200014946463),(1664,14905446628856175190060),(1665,7896021713497137275014),(1666,14093884498192089202719),(1667,981897982156128310),(1668,96718751479049958212427805),(1669,13960249479),(1670,1135026966690889852),(1672,92368977051688),(1673,1153061708178972848),(1674,1144014365272825887),(1675,11437373174605322559519),(1676,824247802385203332),(1677,1148544912532709552),(1680,981897982156013608),(1682,9445881497455267430559),(1684,824251100920053800),(1686,77077544427625092583014521),(1687,37783433305411993647718429),(1688,846777897163571333),(1689,13134568225872583925796),(1690,1153061709319626942),(1691,130857387474983),(1692,14020088505352482988085),(1693,7932901679850289528979),(1694,15385147558008749203492),(1695,14093884498193632993367),(1697,140752589643969),(1698,8117535766419792642076),(1699,139102315258013),(1700,108202698242201285109932073),(1701,1013430876330262687),(1702,936862535100989575),(1703,8154397738166115369096),(1704,140202162667727),(1705,16980263117),(1706,120960373399685),(1707,9150589481488032718968),(1708,9335169512214403211384),(1709,981897982156210240),(1711,1144034165945630846),(1712,7674638256169058181253),(1713,9408708775685859311775),(1715,1153061158020030629),(1716,1126024165750661267),(1717,208924121587772),(1718,1139516820879065233),(1719,1135025313731870844),(1720,968387732626989206),(1721,8781663611061588770958),(1722,13959757957),(1723,115464222261428487545389103),(1724,1148557009039663292),(1725,77380661429847974045417676),(1726,1139516820879220884),(1727,140204712845519),(1728,756672915240050728),(1729,17114603679),(1730,6198808639032118452264),(1731,1013411083510341780),(1733,13134568226422474448964),(1734,1720444882952659003),(1735,17114833101),(1736,130857722839185),(1737,7932829615108083712054),(1738,1711436584253612092),(1739,88512699531280),(1740,108312969494662),(1741,9335119979764321132676),(1742,100617461973151),(1743,102266461036706),(1744,1148555359436914878),(1745,140203236311206),(1746,11363649248705133297709),(1747,7637744768021773295756),(1748,123709823656081),(1749,269902968788186869195566759980),(1750,58337423119986236008480930),(1751,125358352138256),(1752,869299743725289634),(1754,140204712566957),(1755,981902380337037398),(1756,314474552489409746191140593681),(1757,1148548762098712766),(1758,122060220809351),(1759,118211594346631),(1760,1148554258850832504),(1761,107763347816583),(1762,1148557008704118946),(1763,116009349562505),(1764,129660762420795607546511374),(1765,13288743047),(1767,1445725307562344510),(1768,1071978770998018190),(1769,1008924524165496928),(1770,475426708082689692630238068884),(1771,14094540948),(1772,15503966423),(1773,123709488251087),(1774,1148555359436914881),(1775,127008023117960),(1776,136354073288824),(1777,1116980128896811128),(1778,14093884496544365289527),(1781,140204444541150),(1782,2941239),(1783,1616826354777866278),(1784,4685896367176019271718),(1785,130857387548838),(1786,15503843494),(1787,9150598491985956544632),(1788,2089209),(1789,19647332235249081842401300),(1790,8228216242957416915008),(1792,9150598493085333971064),(1794,101165808459912),(1795,38388006873149807222063133),(1796,309514328670826706480123846678),(1797,9408956492908697215096),(1798,15237433991083321770006),(1799,14429888645),(1800,114362967720069),(1801,118211594543263),(1802,8523413684433464918150),(1803,9371954918371362480286),(1804,13960265861),(1805,255035295425001063863829135382),(1807,77380550641284494938177735),(1808,1720444885033402462),(1809,12618469214426065682454),(1810,15100780677),(1812,1153061709118161071),(1813,1148557008100360354),(1814,3456759802611396243640586916833859183545827332),(1815,1153061707037786271),(1816,11437445232199360462895),(1818,13208337187768711651407),(1819,7674638256168252850309),(1820,115465919361883271307444302),(1821,140203236540614),(1822,14020088513050138124341),(1823,108313439436965),(1824,1153045213557817503),(1825,549707643026093256057979797638),(1827,103366442524850),(1828,1035950524204638342),(1829,14093884496541143916583),(1830,101167217770629),(1831,756692158707171368),(1832,15101288629),(1833,9150657026134043983974),(1834,1153060609606852828),(1835,15369609380),(1836,9408956494009484279928),(1837,869295893823799444),(1838,1040449725516660871),(1839,1035945575193837702),(1840,15975150612950527803412),(1841,140204444229816),(1842,127004733988935),(1843,122060220809399),(1844,7748434234164989026331),(1845,38388006895683748747452445),(1846,1144001726661034110),(1847,968375087236694163),(1848,77380661330759434448011398),(1849,6752265018737953939496),(1850,16980582584),(1851,968382783885336742),(1852,17114800312),(1853,1139531664957227170),(1854,6198822164130021056552),(1856,101165741252743),(1858,101165808386183),(1859,9150598490336890814584),(1860,62870636653085369849487496),(1861,129757876101316),(1862,14430027926),(1863,515044718053547153251739172996),(1864,314474552489432276284576596023),(1865,136905171460325),(1866,127008023118020),(1867,14765711556),(1868,15369732306),(1869,950360688592978068),(1870,936854835097075848),(1871,140753327890608),(1872,1040449724644516002),(1873,140752589668512),(1874,118208238616711),(1875,14765670533),(1876,7268863942938726662278),(1877,2040033),(1878,232751467765222564116929134614),(1880,1761415),(1881,314466089676631050460145819670),(1882,9150404802561591402519),(1883,12148088992),(1884,8121016421),(1885,16980418723),(1886,14765236357),(1887,99516138307731),(1888,127006747459719),(1889,74960485185585412266180756),(1890,87421241950353),(1891,8120967255),(1892,1071983720075501775),(1893,15503999183),(1894,140203236540623),(1897,1153061709118496990),(1898,720662262109577349),(1899,17114521759),(1900,1013431976714690720),(1901,1153061707440578750),(1903,7674566198024459092103),(1904,15369691343),(1905,990880989202006164),(1906,38387896215218208723443743),(1907,15369650324),(1908,8449626707038980866180),(1909,8301791526421677801502),(1910,127008694263941),(1912,1153061706366836926),(1913,16980385985),(1914,66527366520920),(1915,9150611998933997527126),(1916,1153061706232479903),(1917,77078356052853981348880541),(1918,15504023716),(1919,16979828869),(1920,1396198901773951026),(1921,1144040762948034725),(1922,828750302433935495),(1923,13245334237813953413158),(1924,1157564205609975989),(1926,136349240860792),(1927,115457101809195093984813111),(1928,1387141674270367764),(1929,16980304077),(1930,16980263069),(1931,16980304029),(1932,118211258417287),(1933,1153060607593439420),(1934,14698111124),(1938,8412724196295184293984),(1939,127007553347720),(1940,11806353092076257116189),(1941,968375087236456583),(1942,122060489285782),(1943,8121016361),(1945,14430011527),(1947,17114521807),(1948,12953395363),(1949,101165137199237),(1950,1031423281989845124),(1951,15101100168),(1952,15369633961),(1953,11363649245956488470569),(1954,15101173893),(1958,15101214925),(1959,4219253766397522424581977686638737),(1961,1153051260939264175),(1962,314465182133603519358027694100),(1965,38386863053418398359117856),(1966,38386863053417298511839264),(1967,17181909175),(1968,15237402452140222750751),(1969,11806208975238309601309),(1970,13154525320),(1972,15369691284),(1973,122060220711091),(1977,1013406682913554568),(1979,8437739917780722073242583626604582),(1980,14130597807717649653791),(1981,13960265863),(1982,123709689569413),(1983,1153061707440578720),(1984,1724912745834659862),(1985,15975452360722967076886),(1987,1035953269896061033),(1990,1022421581367271574),(1991,121509793792136),(1992,9371981942711529709673),(1995,139654687866976),(1996,1153060608063275196),(1997,16711139452),(1998,139654687866944),(1999,9150611998933997396054),(2000,1139532215585407016),(2001,16979828883),(2003,14765301893),(2005,8117414157133615865989),(2006,67103020796430335752716433),(2008,1139547059999326328),(2010,1139548711078707320),(2012,16980385952),(2013,16980385997),(2014,9150292207624044707960),(2015,1139516821281841314),(2016,15235514516),(2017,1035953273654157408),(2018,127008358662292),(2019,12617996334815991488534),(2020,123155302629472),(2021,120410952949910),(2023,1802387),(2025,136901613322292),(2026,14765744324),(2027,16980336836),(2028,93997782959210404992327709),(2029,12953395366),(2030,1153027620231151785),(2031,1139516820879065247),(2032,9371986440818833801342),(2033,1144019320927789214),(2035,31133566376633007601950749),(2037,13893157000),(2039,119859921879173),(2040,990880989202079892),(2041,1387190602873348132),(2042,114362498449553),(2043,13960249489),(2044,9445602264933259935889),(2045,125909249589357),(2047,106115490029728),(2048,1031445274101711016),(2052,66497709304871531907711108),(2053,127007485730952),(2056,8486529200182671515712),(2058,1876131),(2059,126459139391609),(2060,14631444613),(2062,9334921801041160978591),(2064,6789217068522593067069),(2065,4685909879623765975069),(2066,4686035998006323879967),(2069,122105418783589787157012497),(2070,15938549889018276356149),(2072,7637699731475139723399),(2073,107762274074759),(2077,1144035816084848668),(2078,121509860581509),(2082,123709756686484)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2724523 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24646cb8a8b0975 0x214c07585e31896 0x239c30f83651a7a 0xb5c11b893711de) (w 0x1d0434990251a7e 0x1c2c37c89cf1992 0xedc4dc83df0f5a 0x19fc4e084d90dda)) (q (w 0x1d3c3a589c701ca 0x1b44df82a3130e 0xebe3a587c3139a 0x1d3c1d7835b1711) (w 0x1d2c3db82a319da 0x197469e88928547 0xed62bd89a8875f 0x582151cc290545))) (q (q (w 0xede1d284971ce6 0x2d6a24bc4ab1a41 0x306226ac23f1646 0x32a226ac4d50bae) (w 0x7e45d645fd887e 0x1cae61489c08c3f 0x1caa397c56716c1 0x1574683472b9d56)) (q (w 0x5346ef473d8aa2 0x26fc66d874f0e7a 0xddc6a2806c8e83 0x18e449b8d15204a) (w 0x1cac6ec87410b86 0x273c3aa8c631372 0x341a3a0c9bf1bf2 0x139c27284c50956)))) (q (q (q (w 0xaac02584268ea7 0x341c37c8df50a8a 0x1d4c26f874f0956 0x15f46e344278e7a) (w 0x1d3c0a989590b16 0x1cf43a9842709b6 0x136e0808588884f 0x197a2a2c57b0b19)) (q (w 0x259469f84eb0a52 0x214c5428895130e 0x238446a88df0772 0x33e40fd85e30eea) (w 0x109c3a785451232 0x37ac4e787550c2a 0x318c4dc876f0d32 0x261a213c7410e56))) (q (q (w 0xee460987e50d9a 0x3ac2f1877511c2 0x15142c4891919f2 0x270c3b785c30b96) (w 0x1cac63189b90546 0x273c3aa874f084e 0x1c72275c74b0f5a 0x2f7414484b98972)) (q (w 0x1d4c02582ab0a8b 0x191439e86f91bea 0x1d2c3d681c709d6 0x1cac32882a30e9e) (w 0x109c3a085910ede 0xaae60489cc8547 0x133c35642a38546 0x3b2c81e44278df2))))) (q (q (q (q (w 0x13ae0848ebd0e6e 0x294a151cc290545 0x1c44272458d95be 0xdd46378e150096) (w 0x2882322c67f0546 0x3b14105890d1896 0x345c4a68e6d02b2 0x20b45918a63109a)) (q (w 0x32ec07b835d1426 0x1b41a2823f0472 0x27942be800b133e 0x1cf617886ea8e57) (w 0x30ec6318c4f0e55 0xa8c0168efd1456 0x17cc3028fe08e57 0x313c20784110512))) (q (q (w 0x441ba84810ef6 0x1d2c3a78c3b1f9e 0x3ec1b8440f8546 0x312c7cb474186a6) (w 0x277c4868b23109a 0x28ac4f2823900fa 0x15f461d899f1dfa 0x1d0403683450e56)) (q (w 0x318c151802d081e 0x1cc03388968473 0x1ce2668dca80cf 0x1cc64084b31ec9) (w 0x2b22039c2391306 0x103e2a38a2101c2 0x357c7eb8a470cd6 0x14c481e8513125a)))) (q (q (q (w 0x138c26684c51902 0x2434190898309ce 0x40ea395c9e5133e 0x291c2a88d5f081e) (w 0x19ae603866b13ca 0x27944cf890d0642 0x320426684e50956 0x318c039872b0966)) (q (w 0x260c11c874b1876 0x15ec26d892c8ea7 0x291c2a88d5f081e 0x267c48683211812) (w 0x133427284ab13ca 0x1cc39584b31902 0x8e43a58c3b18c6 0x1ce75587531306))) (q (q (w 0x14c439b8cb30945 0x144c335440f8b0e 0x1d2c4c184dd081e 0x1cc033890d0642) (w 0x279461d899f0472 0x1dc44b406798c6 0x8e403984df099a 0x12cc524406780ce)) (q (w 0x19e11c807300ce 0x1dd2039c60f1f8d 0x37e403342398e4a 0x136e1ef8f10881f) (w 0x29721a5c41b0695 0x30dc0738bd30042 0xf7c1a2837501ca 0x118c17b827289bb)))))) (q (q (q (q (q (w 0x196408d83be84e7 0x21ec1ae835f178a 0x1f94533887708ca 0x239c47488531086) (w 0x3c3c01d8e6b11de 0x1aa43768de485ef 0x2e1c46a8263150a 0x1f5a1dfc755178a)) (q (w 0x3694680811b0042 0xdf41a6835d06be 0x39442187e5176e 0x34e232cc34506ea) (w 0x108c073466b94ce 0x175c1df47258232 0x109475589d6877f 0x318c6fc82a300ce))) (q (q (w 0x1a7e1a2869e8e57 0xb0418d89770dad 0x14bc4238aa7116e 0x96c3c685bb0a1e) (w 0x23bc5e282c18ee6 0x1b41a2869f11c2 0xdd40728699189e 0x30ec4c88a190e56)) (q (w 0x318c4eb87550546 0x1b22ddcdf900ce 0x16ec1ef86d7989e 0x22d22ddcc6313ae) (w 0xb022ddc5bb1812 0x23844778bc51ad6 0xdd407287550d3e 0x2082160c3df068a)))) (q (q (q (w 0x14bc5518aa70b7e 0x16ee75585ba8b7f 0x2df2395c9af00d9 0x1bcc48d87538202) (w 0x278c0338345047e 0x30246fc8fd313b2 0x13bc151874f130a 0x30ec4c485bb09e6)) (q (w 0x246c2f98fc49043 0x299c0db8b7b01d6 0x23bc47389d90fca 0x1c446ad8d3f106e) (w 0x16ec26c8ecb0dda 0x278c4ea88211312 0xd146fc80671812 0xa8c61d8c4f00da))) (q (q (w 0x3dec2a244d98e96 0x1be42a884c51bea 0x16242f98d5b0a8b 0x8fc379891b0202) (w 0x136439b867f13b2 0x20844c483750e9e 0x19c2dd8c0913c6 0x313c03683451bf2)) (q (w 0x34da26cc2a31876 0x24e46ef8bc70e22 0x1d2c2d58dfd029a 0x13243a787370b4e) (w 0x20842dd837519c2 0x37e40338c0913c6 0x1364627806d068a 0x35c20a6c2a31876))))) (q (q (q (q (w 0x7bc55944d98256 0x532410c61b086a 0x15ec2b1414d98c6 0x20de5ec844e8ac7) (w 0x35243bc2071dbd 0x3a4c3a5807d0e26 0x127c07b81588e27 0x3fdc03e84b3126a)) (q (w 0x109416048a5840e 0x117c06c88a4916f 0x21dc38988a5829a 0x1c2c6644713840e) (w 0x3a4c33f874b189e 0x58c0cc48cb9876 0x113c42681dd0ffe 0x34c18c82e508d6))) (q (q (w 0x81c09380ab00ca 0x304403388a50106 0x24940fd83e50bc6 0xa8c38988cb12be) (w 0x5342dd845f01b2 0x22966dc840e8e27 0x53461d89930546 0x32cc66b48cb8b76)) (q (w 0x19fc385869291d3 0x79a349c74b1d26 0x19c0bc863b0f2a 0x2a142568f0f0ba2) (w 0xd74176882d1d16 0x128411b82590242 0x38545368693098a 0x1b41a283df11d2)))) (q (q (q (w 0xa8c1ba874b189e 0x53422f80d91876 0x5e62dd8e930cfe 0x5e60bc84b50a2d) (w 0x5e44c988a5120d 0xa8c0a68c3b0e26 0x18ec6f541798b76 0x5e44658dae8a2f)) (q (w 0x3a4c388874a8ba3 0x24ca0bcc1790ba2 0x313c03690250582 0x19fc31a8067084a) (w 0x16ec61d82a30d32 0x1b5a2e8c76f029a 0x108c0fa811917ae 0xa8c0bc85d11286))) (q (q (w 0x19a0bcc14d0b76 0xa8c34c8635116e 0x19fc627806d0ede 0x30ec0bc898f140e) (w 0x1d547724179829a 0xd1411f8c368ba3 0x108c0fa8c4f00da 0x30ec4c781790b76)) (q (w 0x36da31ac2a3029a 0x1bdc63287210a6a 0xc643d68deb0a2e 0x1a64160897700ce) (w 0x30ec4c781790ede 0xa8c1a28635127e 0x19a28bc14d07be 0xa8c20c8425190e))))))) (q (q (q (q (q (q (w 0x145c36b4635829a 0x40448a45178c6a 0x1f942f1902c8d27 0x3ac080835f122a) (w 0x2ec471e471387be 0x108c0fa8bd68f2b 0x265c4298272914b 0x3c3c15782c111de)) (q (w 0xf7c3b7837501ca 0x30ec1518699081e 0x145c0bc814d0b76 0x22da0bcc6d70c6a) (w 0x1ce41df42738ede 0x74c0798d3b034a 0x32b443b80d109e2 0x348476a85650122))) (q (q (w 0x2454213861d0256 0xb04131893311f2 0x117c06c8699055e 0x3ca41a281790ede) (w 0x11940fe81f503d2 0xf7c2dd84630632 0x53431a8c4f00da 0x16fa048c2a31876)) (q (w 0x1e346d2850305fe 0x2a145918d2114a6 0x212c42684270c3a 0x24413189971266) (w 0x1d5401d82af0582 0xd141ef8df900ce 0x39434c8c4f00da 0x1dbc1518c3b06ea)))) (q (q (q (w 0x18d40bc814d0b76 0x187438584ba80cf 0x109c33f8e930e96 0xb0413189931266) (w 0x313c0369025055e 0x1dbc1518c3b0d32 0x18d40bc814d0b76 0x3432033c40f00ce)) (q (w 0x191429d86dd0ef2 0x30ec33f8e930e96 0x3024514409180ce 0x313c048817980ce) (w 0x30ec62783b48123 0x2460bc867f0122 0x34320bcc6071241 0x4042b18b7d0a8a))) (q (q (w 0xdd431a87b91256 0x1d3c341814d0b76 0x1b411f82a3068a 0x30244ce80910062) (w 0x78a033c0671876 0x3862048c0af08ae 0x3c585414d9efa 0x1d040318e3e83a7)) (q (w 0x78e6c2899c80c7 0x35540868fa71d35 0x78e0f18988821b 0xa8e4ea83e51241) (w 0x34c06682e50139 0xb0641e8de4819b 0x127a0e9c01503a5 0x161c75385d501be))))) (q (q (q (q (w 0x1d54160887a81bf 0x59447087948583 0xf7c1ae88330fca 0xed62118bd685cb) (w 0x1ae45e2819306bd 0x3f520c9c3e5068a 0x17ec07c43bf8bd6 0x160409a85a8881f)) (q (w 0x115e2128bd6826b 0x12ee1a2842517a5 0x12c47b48f331a21 0x145e7c38ec7131e) (w 0x313c72f80091e79 0x12c4033858b1b8e 0x25fc0f345458cda 0x21342e185c91322))) (q (q (w 0x24cc59180151106 0x144c299805700a6 0x139c2718ca506be 0xf7c1a29001122a) (w 0x2bf4083810100d6 0x261c2a280eb1a22 0x16444a88c290962 0x197c3ab8ca08b03)) (q (w 0xf643ba86d30daa 0x262c38981fb0bc6 0x22540808915132e 0xd7c3f288e1106a) (w 0x1eea2ddc0eb07be 0x151c2dd8991077e 0x38c4688806b09ce 0xf7c1af882d14c6)))) (q (q (q (w 0xd14033899501d6 0x397a1dfcc29130e 0xaa42c445bb8966 0x1e0a154c7630be2) (w 0xfec03645bf9f42 0x14ac7208d2087f7 0x117c4998eeb167e 0x191653d84d68c6b)) (q (w 0x2e8a33fc7db00d9 0x14ee31e8a5f0a76 0x15e429d82470b7d 0x1eac3b0840d131e) (w 0x14ee631899b12a2 0x344428984cb19a5 0x12ac2bc84030b0e 0x61c32886371a42))) (q (q (w 0x3da480b45bf933e 0x37642bc8dbd1a22 0x16fc36ecc631336 0x15e46a8899f0a76) (w 0x3b1c4c7453b933e 0x318c4cd853b0b7f 0x1c2e0958e5a8a77 0x1c4e3a181831f0d)) (q (w 0x18f431b87531a41 0x14c236ec9150dba 0x15e46a88779a07a 0x267c29d86dc8f2b) (w 0x318c763899a8a77 0x1b229dc53b131e 0x1ccc2c546dd9a62 0x19e431888828b17)))))) (q (q (q (q (q (w 0x189c33a47ab8cee 0x1eac2aa88831a42 0x267c3da821f08b6 0x193a29dc53b1322) (w 0x87c6118d4309fe 0x6bc64a88e714ce 0x263c6c087550c6a 0x261c3e3853b0f12)) (q (w 0x13fe631899b004e 0x3e1c31284970559 0x15e44418e991556 0x318c4cd84ff0f8e) (w 0xab6631899b0e86 0x125e63187431335 0x13fc156821f191d 0x37647c342ad8f8e))) (q (q (w 0x16fc631899b1dc2 0x318c4cd82ad1322 0x32ec7708f8689ff 0x3864272806b1102) (w 0x14e42a88c631336 0xab44c885bf09fe 0x29f227fcc631336 0x13fc24b4635886a)) (q (w 0x136626184d8892f 0x4bc09285311101 0x175c27fc71319b6 0x220233acc631336) (w 0x1eae66d8cbb025e 0x13fe63184ff1335 0x12c45c18ffb1021 0x1d0c4738f8714ce)))) (q (q (q (w 0x399c6ec898714ca 0x13fc7d0899d0a0e 0x318c4cd85790cea 0x26440d784970f12) (w 0x266c2df853b055a 0x13fe156899118c6 0x12362488fbf0919 0xe8c4d1885b1101)) (q (w 0x82422f806d1002 0x318c3a2899a8747 0x4047278ee28b7f 0x37a33ac9510a62) (w 0x34843b1863915b2 0x263c2bc8f131612 0x25444ce8d811f42 0x4ac66d871281bf))) (q (q (w 0x24cc2df85b1131e 0x2644631899b09fe 0x3fc4c34713855a 0x3da40758d110ee2) (w 0x23843f287431f0e 0xe8c104853b16f6 0x16c44c7812b19b6 0x13fc49980df0b7e)) (q (w 0x2644631899b092e 0x17cc69042ad855a 0x1c4c15689150ea6 0x305c44042ad892e) (w 0x13347c343a39f56 0x41c0359001163e 0x125e255858f1a22 0x5840ac8d290775))))) (q (q (q (q (w 0x16f62de888089ff 0xa5e2bc8dd7052e 0xa5c2c3804904e1 0x35446908e8d0956) (w 0x1d0a138c9130af2 0x3b8444189910a2e 0x1b214bd0170306 0x78c1ef810b8216)) (q (w 0x1e7228bc9890ede 0x2092183c6ff060e 0x12dc4c945bf9c62 0x175c3478e970d96) (w 0x23844778bc50f16 0x1d5403389951316 0x30f43068f55083e 0x24cc25d8987027a))) (q (q (w 0x375c07583df204a 0x12de63189890af2 0xb3c72b876d0951 0x8dc1a1839105a2) (w 0x12dc3f2836506be 0x30f43068f550832 0x19c25d8987027a 0x409449983df09e6)) (q (w 0x26244ce8df9133e 0x15e46eb80eb18c6 0xb440fd869285a3 0x318c4c485791bae) (w 0x371c7c742d18dae 0x25446eb858f0afa 0x264c25583bf0956 0x263c63189890b02)))) (q (q (q (w 0xb46168899d0dae 0x2f141b2cdf9133d 0xbe405d87e511c2 0x1f7c426846508d6) (w 0x24544c985e303f6 0x344408085810072 0x265c4c58afd0a2e 0x3ac6318989133a)) (q (w 0x267c81289328177 0x2bec69086370c72 0x15e46888dbd025e 0x136469042f995fa) (w 0xbe44c743bf8c3a 0x318c4c4899d0176 0xefc49940bb85a2 0xbe6631898903ea))) (q (q (w 0xefe77c8e2f1a41 0x1d9c3148d691101 0x9c43408d210996 0x15e47b48d510966) (w 0x2ec62d82d100ce 0x12de31f8d208953 0x38c2c144f38b86 0x134446e888110de)) (q (w 0x18a071c951187a 0x2e44036888107a2 0x139421590250092 0x24cc57d8a870a7e) (w 0x170c2798d2110de 0x3da4259868101c6 0x2c242eb84a9133e 0x254417c857918b6)))))))) (q (q (q (q (q (q (q (w 0x318c4c48067133a 0x1302024c0bb05a2 0x18e6fc86511c9e 0x4242598dc709c1) (w 0x14e44a880630016 0x14e47bd400b8a6a 0xd4c03640638a6a 0x1b41ef8e9081c7)) (q (w 0x130409987dd130e 0x18c4408df9133e 0x26244ce800b1c32 0x1244c780bb18c6) (w 0x14e4328860b0bae 0xb442e18d210a6a 0x3a140e881608017 0x1cfc4a881e9156e))) (q (q (w 0x2adc3a7406380da 0x371c27241098e7e 0x15f429a853912a2 0x16242bd8d210b12) (w 0x2e05d82d10016 0x318c4c4902506c9 0x3dea084c9330212 0x220469084c70aa2)) (q (w 0xb4475e856301f2 0x178c48a85d70176 0x310c06540f9933a 0xd6c4408a25005e) (w 0x18c188858f0746 0x2c0848a3d03d2 0x23e40fd8915133a 0x2ec631898903fa)))) (q (q (q (w 0x2bcc73e80ca80c7 0x67e047819f05c6 0x5bc440806f08c1 0x1944047819f0346) (w 0x18c0fd8915147a 0x267400581090162 0x7f447c81e90176 0xc5a031cc631312)) (q (w 0x10a416a8707065a 0x3a444cf8063089e 0x2c407c895107be 0x42451e828f130e) (w 0x2674024898f0016 0x2ec1db81fb122a 0x26240fe88f903d2 0x393a005c06718c6))) (q (q (w 0x1b455b815b10b2 0x2ec084873f0016 0x7f447c81e9133a 0x3482005cc631312) (w 0x245400580638ac6 0xb44631898903f6 0x152c5e4400b8176 0x20dc77c408f8da6)) (q (w 0x267c37e87ad0aa2 0x56c1e48e4e833f 0x7460368ab702c2 0x7441ef8c11033d) (w 0x254458d8cf1130e 0x6bc63189890e7e 0x4241688063030e 0x2c07c899d0176))))) (q (q (q (q (w 0x106463088f680c7 0x3ca205dcc631312 0x267c60e80bb0b1a 0x2adc73c8c631312) (w 0x2ee084873f00da 0x1d6426e8a630b7d 0x261c16b884b0e52 0x11542278f2906ee)) (q (w 0x265c3d683bf0832 0x2624033899512a2 0x2804345419f98c6 0xd6c0cf899f183a) (w 0x42463189890176 0x18c0f18915131e 0xb4402480f90016 0x2f4a005cc63133a))) (q (q (w 0xf741bb81fb0e52 0x18e3df87868093 0x1b205dc3a900d9 0x4bc66d40f99ffe) (w 0x67e124806c8213 0x1b20e8c3b100d9 0x2944036424986de 0xb461b6806c851f)) (q (w 0x1b2171c3ed00d9 0x41c03642f987f2 0xc461b8806c820f 0x1b21a9c37300d9) (w 0x40c03640fb81f6 0xd961d3806c8207 0x1b21b6c3ad00d9 0xe54036424f849e)))) (q (q (q (w 0xdc61cb806c86df 0x10521a7c34f00d9 0xd44036437386b6 0xe561f9806c86a3) (w 0x1b21cbc3f500d9 0x95c036425584aa 0xe8e1ad83ba84af 0x97a12cc35b04b1)) (q (w 0xd6c130425f86b6 0xe9e1ad841084c3 0x1b21d4c40900d9 0x2a8403643ad880e) (w 0xede5f3806c8763 0x1b21ddccff00d9 0x32fc03643bf996a 0xfce5fb806c87db))) (q (q (w 0x1b21facc5100d9 0x324c03643f99752 0x102665e806c880f 0x1b2208c35b19d5) (w 0xd9c03644159a8e 0x10a6681806c86cf 0x1b2230c96300d9 0x36d403644a99afa)) (q (w 0x8ae115806c8983 0x1b2268ca9100d9 0x393403644dd991a 0x104e209806c89e7) (w 0x1b228bcf0900d9 0x296c03645819d52 0x166e2cd806c8b1b 0x1b22dfcebf00d9)))))) (q (q (q (q (q (w 0x1534036468b9c1e 0x1a4e5c6806c8a9b 0x1b2365c85500d9 0x2164036427784ee) (w 0x179e2f3806c8e0f 0x1b2389c85f00d9 0x3adc036476d9092 0xef61de806c8ee3)) (q (w 0x1b23c3ca3900d9 0x28bc036478b97e6 0x1f6e596806c8f77 0x1b23eecc6b00d9) (w 0x37540364405880a 0xade15b806c9003 0x1ba2408c94f00d9 0x147403646e986b6))) (q (q (w 0x20d647f806c8a3b 0x1b241bd02100d9 0xd6c774484991ae 0x21665cf806c90ab) (w 0x1b242dc35b1d85 0x2c0c036485f9c8e 0x1f563ea806c90ef 0x26243dcd9d00d9)) (q (w 0x3944036409986b6 0x232e6d6806c916f 0x1b2018c03100d9 0xf2403648d79d36) (w 0x233e467806c8793 0x1b207ac0f500d9 0xd6c48b48f791f6 0x1d063a0806c91f7)))) (q (q (q (w 0x1b224cc49900d9 0x62c03643ef87de 0x23fe578806c8317 0x13fa036c10d00d9) (w 0x159406a410d86b6 0xed608c83b486b7 0x56c0af806b01e9 0x1f1c6a78af681eb)) (q (w 0x282227fc21f0ace 0x37bc27d490d8f4a 0x213403f491784d2 0xd441ca8310926b) (w 0x6062e48180872b 0x253e2f18a6916f5 0x30da4accebd1f79 0x10941a28be10d0a))) (q (q (w 0x33f24afc3df0eaa 0x2b541c9462d8c5a 0x15e47534393802e 0x3aac75c89fa92c7) (w 0x60c4b18885117e 0x60e1c985791b7e 0x2b540c189111771 0x276a0c1c5791bb6)) (q (w 0x28d43e381e908ae 0x159c3168aab0ce6 0x60c48889c50c4a 0x1b2c154810f1466) (w 0x15e438c8c751e5a 0x60e488862512e6 0x37445f888d09c9 0x31cc26186870b12))))) (q (q (q (q (w 0x15e4546854f0c56 0x3740c18bb881bb 0xa5425040dd895e 0x520c1c53101ee) (w 0x4bc2658a8d1986 0x3dc14a8587093e 0x12bc06e85790a62 0x1d0a06ec5790b12)) (q (w 0xe1400c4393957e 0x115e06e85f70bd6 0x12be3e3833b1d3d 0x545e1800f0171) (w 0x17dc22b8567070a 0x1e8a05cc0dd0bd6 0x1e6a06ec79b08f6 0x26fa1c2c7670c6e))) (q (q (w 0x4541be44578172 0xf74073426784ce 0x31242a240e7868a 0x7a40fd89210202) (w 0x20438b454592ce 0x263c6198f410772 0x28245c7826304d2 0x284a2a2c54500ce)) (q (w 0xd142a2854f9bf2 0xf740bc8a108a8b 0x30a44df417987be 0x189613482ae8b0f) (w 0x284c5088a050b0e 0x28246fc87b70f86 0x318c4ea874b00ce 0x3cbc5074587931e)))) (q (q (q (w 0x26fa316c98f0b0e 0x24fc4c7827302aa 0x18b63168a09204a 0x1a1e3d9832b0915) (w 0x1efc246901d17f9 0x1c6663189d4891b 0x7e14e801f0815 0x283a446ceab141d)) (q (w 0x3c1c364496398c6 0x1b26212875f0e52 0x25965258ae71869 0x1d7e13484250ebd) (w 0x212a4bfcc3b141d 0x258c4ea89991116 0x263c134888d140a 0x283c0338a0912fe))) (q (q (w 0x258e0e88e749117 0x8444ea89212046 0x10d444589030436 0x2234502861b141e) (w 0x222c24a89be9117 0x2ae45094495941e 0x283c50884951117 0x260e6fc8a0e892b)) (q (w 0x25fc507862d0e31 0x28144c18a13092a 0x125650786d7111a 0x28241348f5d0a9d) (w 0x263c0f48a0f00ce 0x8244ea82a312fe 0x153e24a893f03fe 0x153c4df83a51cf1))))))) (q (q (q (q (q (q (w 0x10641474985941e 0x2614509862d08ce 0x153c4df83a50252 0x7a44468a05141e) (w 0x263c10389030642 0x82415189d512fe 0xa3e24a893f03fe 0x25fc4b3862d10f5)) (q (w 0x2234502820913aa 0x2b02233c495127e 0xe942338a130f5a 0x183424a893f141e) (w 0x39e4509428f851e 0x178c15181e91822 0x248414789bf141e 0x24fc10489d503fe))) (q (q (w 0x119e4468a05092a 0x7447a18545140d 0x1fc4268b2308ce 0x283c151828f137e) (w 0x7fc490888d140a 0x263c10389030642 0x24fc10489d512fe 0x2e3c445407f892a)) (q (w 0x282413483dd068a 0xe940e889bf00ce 0x7fc49081e9141e 0x8244ea897f131e) (w 0x1fc5088495127e 0x283c03f8a111cea 0x102c011803c80ff 0x283a01ec345036e)))) (q (q (q (w 0x194a0dbc97f0b0e 0x298c5a48bb70836 0x207c7a186d5105a 0x258c508428f84d2) (w 0x3e02151ca0f036e 0x26fc2158a6504d2 0x284c087849d127a 0xa8c4c180f509e6)) (q (w 0x223450280671412 0x74403f897f131e 0x283c38c8a0f036e 0x1ad44868f9e80ff) (w 0x307a07ac98f0e7e 0x235c77341b781c6 0x40cc0ae42a3820e 0x119c12b88b288cf))) (q (q (w 0x12c43368ee71b8e 0x95e08389670546 0x1da2151cf2f1411 0x1d0c03f446792ce) (w 0xe747ee89b6892b 0x19a403c849c8a8b 0x1ad4358898f140e 0xe7403f8483092a)) (q (w 0x110c23385451412 0x1e64b389d50f66 0x119c03c83630fe5 0x27543d989670886) (w 0x31943b38db680f3 0xcac37f84c50f3a 0x3d45048b45088e 0x263c24a86b51f3e))))) (q (q (q (q (w 0x1fc39f89d50f66 0x1bac176804081eb 0x34b46898c651b8a 0xecc3d989670dee) (w 0x281a020c07f0676 0x370c72f43639d72 0x1042588fdb0102 0x3d40208a0906c6)) (q (w 0x1064ea807f00f2 0x3b9a03cc20f1091 0x5e44ea40f58202 0x40546e3895c82f3) (w 0x178c3ef420f8cda 0x176c2ce446787d6 0x145429981d28907 0x1cdc258869109c6))) (q (q (w 0x19b480a8dc70af6 0x119c508420f841e 0x2b3a24aca051242 0x252423381ef0c2e) (w 0x119e50e89291486 0x139c26f806b0941 0x138c04088548a9f 0x19b480a84a1094a)) (q (w 0x83c15884b1077e 0x30cc1dc87168b0f 0x275c1348c3e8b3b 0x26e449c89e313b6) (w 0x191401681951312 0x1d3c38a81510d2e 0x37e4614859d0e96 0x3b9c07a83bf18c6)))) (q (q (q (w 0x17242e18ec10ace 0x154428980150be2 0x405433682b10a9e 0x164265820f1d32) (w 0x656258806b09c6 0x3ac0a8864508cd 0x20e4788459d80fe 0x272c1a282690232)) (q (w 0x185c4a78a45152a 0x24240fc89490446 0x176e49483eb143a 0x79c4f084190091) (w 0x16740af85db1532 0x28c450e80eb1336 0x1676521807f1252 0x124233841903cd))) (q (q (w 0x290c2ce8fdb13c2 0x1fc0ca8a1d1252 0x132c02b805900a6 0x138c2e185c90be2) (w 0x161c03580151d82 0x3b9c07580f5077e 0x3a6428985470bae 0x153c2a8856b0ace)) (q (w 0x12c4336820f0562 0x2d544ea4195a02a 0x2d5455444679242 0x8dc2338ec71246) (w 0x54415e82bb0632 0x79c322841903d2 0x79e14980eb035e 0x25044e081f70769)))))) (q (q (q (q (q (w 0x1954491890513ae 0x21345254467940a 0x248424a8179127e 0x1d142d88a4d149e) (w 0x3247ed81e708ce 0x3ac07a83bf0d06 0x170c2b585671dce 0x144c00a85f10b92)) (q (w 0x19b4158854f0aa2 0x15c1078e99202a 0x138c265805300b2 0x654258806b1d82) (w 0x16c4151898e8193 0x132c0648b690e8a 0x159c0358ec109c6 0x405433682b10a9e))) (q (q (w 0x326258820f032a 0x138c30580810dd1 0x32425084fd094a 0xac42a785130ace) (w 0x83c1df80f51d32 0x32625890150cda 0x3d62be857b03a5 0x36ea0bcc057165d)) (q (w 0x1ecc71441958c86 0xef414088ca83a7 0x9a472941e7869e 0x3d4c1fc420f84c6) (w 0x11dc4d542a38ef6 0x298430a8ad2877b 0x1e5c2294467950a 0x3247c344538ec2)))) (q (q (q (w 0x836106867288ef 0x3b6224ac7b11db5 0x317c4998633040a 0x19fa2a7c9890eaa) (w 0x24bc1e883df163a 0x10ac0f8826308ca 0x24cc35688531086 0x14fc29c847711de)) (q (w 0x267c76c854f0c66 0x263c6c08215000a 0x26242fd87430172 0x261c6948a588a9f) (w 0x4046138263125e 0x11dc47786ad1086 0x150429c899f19ee 0x19cc00289330a7e))) (q (q (w 0x23e42ab8217031e 0x263c6c089890a9e 0x17ec0c387430172 0xc64387418f855a) (w 0x24ca10bc3830856 0x36040f482170416 0x24cc0f682168707 0x78c1c186730c66)) (q (w 0x144cf82ad1312 0x263c2068d810aaa 0x160c789150172 0x24cc05b81550511) (w 0x267c3328ccf1ae6 0x78c1168b5f0096 0xeac5718df51312 0x103415680c9098a))))) (q (q (q (q (w 0x63c05c898f1b02 0x1be42aa80050bae 0x262002c74308ee 0x69c08682ef00fa) (w 0x193c2e788b7034a 0x73c10a86730cea 0x1cfc2b38e250202 0x220c05c898f081a)) (q (w 0x12e3c482ad000a 0x36040f68567042d 0x26648a80b9131e 0x78c04c8b171265) (w 0x12c05c898f081a 0x1d0a025c2ad1312 0x12c04ccd21092e 0x12e2b380051106))) (q (q (w 0x267c67e86270131 0x1600288830096 0x12e34980891b4d 0x264a044c0051189) (w 0x34f43a186850192 0x144c885e307be 0x4c466d84768133 0x21345258743130e)) (q (w 0x34e476b89330132 0x263c00289910bc6 0x26241ef899f0112 0x1eac14b40998a76) (w 0x2de044898f0f2a 0x26604c8915133e 0x1d9c5b18a5509f9 0x12da086c5f30c6e)))) (q (q (q (w 0xda442d418f8c72 0x24cc58d812b031e 0x1d4c1568989204a 0x2645bd89150202) (w 0x263c00289910e7e 0x134444040998112 0x263c2bc812f024a 0x158c6908afb0112)) (q (w 0x263c2bc81071bae 0x14120d2c0990112 0x16a44c38933021e 0x1ca44cf83691dae) (w 0x100c3ba8bc50b86 0x26240d2891503c6 0x2474083854d0ede 0x15e400289910132))) (q (q (w 0x2661568089131e 0x2244c78dd9202d 0x26d43d541a58192 0x183432f8547202e) (w 0x3244c481fb034a 0x144c885e3055a 0x237c44a8089131e 0x10ac49941e38132)) (q (w 0xab4529818f1312 0x6944cf860d0ea6 0x2a14044898f016e 0x78c48a809911aa) (w 0x267426c8fa08133 0x2de044898f0132 0x408c34587ab202d 0x267c06480b71266))))))))) (q (q (q (q (q (q (q (q (w 0x181c7d089151e6e 0x2244c780051322 0xab44c48099133a 0x2644811854c816f) (w 0x2dc1568989000a 0xaa2002c089131e 0x9c4265886f0c6e 0x2644ce8d5312a2)) (q (w 0x696044898f0af2 0x26740028f171229 0x267c044898f0132 0x130c2de4005834a) (w 0x24cc0c780df15b2 0x2dc5848ea7000a 0x15e404c899d1aa6 0x266a002c089131e))) (q (q (w 0x39a044c0051d56 0x11204cc4230232 0x2a022ccf70856 0x2644002899b1812) (w 0x14bc28540058112 0x29f2005cdab13ce 0xfda044cbb70086 0x15743708b27060e)) (q (w 0x37e1d98004816f 0x1e020c7c5371d91 0x3ee20d2ccb11b36 0x26f447b41e38416) (w 0x233c0838fa70b1e 0x2660f68098842f 0x166a138c9551319 0xa5e083834f06e2)))) (q (q (q (w 0x298c5428e4b176d 0xecc59c42a98866 0xe0e0fc8bc8855b 0x17e46c788ed19f9) (w 0x367c6d283968757 0x1bb417f8cc113e6 0x36345fd87910086 0x3e7c5428bf91646)) (q (w 0x212c42686b70d62 0xf4423287431eba 0x1ef439f89671416 0x281c77989d5084a) (w 0x3ae476585e885ff 0x3e643c187631b6e 0x2aac0f4860d05fe 0x17e45038af71f76))) (q (q (w 0x26fc1d58a130f7a 0x3ae42f442ff8192 0xece1038fac8757 0x3bda020c0411425) (w 0x2ec12b873f04ee 0x11de328807f13aa 0x56c0b084991279 0x117c23b4497820e)) (q (w 0x10a43b8871288ef 0x56c74283c9035e 0x2cdc0838865092e 0x117c12b8477140a) (w 0x6042c642578176 0x160424f83fb05c6 0x1c2c1f6854d1186 0x1223bc1070176))))) (q (q (q (q (w 0xff416842bf857e 0x12de39c82d0892f 0x134c3578315017d 0xf2423b405b80b6) (w 0x1cec16840bf8176 0x134e14a8972862b 0x2fe12b806b017d 0x4bc23b868b04ad)) (q (w 0x934640425784ae 0x2ec083815c88ef 0x352205fc0bf04ae 0x32451342579bda) (w 0x14be6f683808a17 0x16aa29bc0ab13f5 0x4bc0ae804d062a 0x14e62ac898c862b))) (q (q (w 0x31a43498e890809 0x268c27989fa880b 0x82432882770456 0x49c782453b8176) (w 0x3e610480f88a9f 0x122a2abc73505a1 0xc2621e82d50612 0x1eea2c3c0bb1cc5)) (q (w 0x13ea0c2c1a3030a 0x1bdc51882690a5e 0x191c1d8452f8dda 0x14bc06e871f0a6a) (w 0x67c20c8a27000a 0xc24245825505da 0xdac3d98c910232 0x164407c89491396)))) (q (q (q (w 0x1e2c05d8557017e 0x1cec1a18859045e 0x161c28e834f06a2 0x270448b8a1681bb) (w 0x14be7638a1486d7 0x14bc2c3c5b10e91 0xc2412a819f000a 0x2ec2ab83510f66)) (q (w 0x8bc3c580dd0a3a 0x1bdc1b580bf10b2 0x122c20c83430dda 0x67c002852f1922) (w 0xd443d9830904aa 0x14741a780bb0aae 0x2164117878b01ba 0xc24176871b017e))) (q (q (w 0x2ec2ab87b31922 0x14741a88859045e 0x2164622818481bb 0x1f844e041858426) (w 0x178c41042559282 0x1d544e589491252 0x2fc12a8a208613 0xc243a4852e84ab)) (q (w 0x14740648351030a 0x2ec13b800510ee 0x37463180f904aa 0x37442c802d017e) (w 0x9561a7885e830b 0x9520c2c0bb030a 0x152c05242558176 0xb5c58989291212)))))) (q (q (q (q (q (w 0x84c10d880b123a 0x23bc39d8e3f03d2 0x9dc28e88350cfe 0x272c64a84350232) (w 0x23440708a371292 0x164405d81450b62 0x2966318255017e 0x1474477834313e9)) (q (w 0x188421a81190f1e 0x28844a089c10eaa 0x21640c28255014a 0x29606e80f9017e) (w 0x1f9c7ed84d10349 0x122c39d835108ba 0x1efc0c584a9092e 0x155c07c80a50062))) (q (q (w 0x37442c822f0176 0x2fb41a882d0814b 0x2164052821f0f8e 0x8ac0a040a58176) (w 0x37605f85910176 0x2ec06e88c300f1 0x87c6238e8502b6 0x32457a40798176)) (q (w 0xbe447286ff01bb 0x25ca07cc0a507fa 0x3e20c2c29517a2 0x29417181851922) (w 0x38fc46b40f98f12 0x24120c2c58f0b12 0xa844a0892303d6 0x2ec03e81608317)))) (q (q (q (w 0x14ec50e41a58436 0x23942228c9884ab 0xbe405d82091186 0x175c0c24295814a) (w 0x2504184cc0f04ee 0x3721b5ca211382 0x239464884910626 0xb8c17c80bb1186)) (q (w 0x246206ec0a507fa 0x219c2f18ae50fc2 0xff401883fb07a2 0x21ca171c0bf0b62) (w 0x24b44a685e30232 0x23442d882e3139e 0xfec1e880bf0b22 0x3741b583fd0062))) (q (q (w 0xc417c83d10176 0xa540c580f907fa 0x2941fd8079034a 0x10d454440dd817e) (w 0x272c4948a450317 0x2fc06e8949143a 0xff401883fb07a2 0xa5407c8079014a)) (q (w 0x2ec18440dd98c6 0xc417c83d1017e 0x25044e080a507fa 0x1ecc51040f980f2) (w 0x3e606e807901f2 0x24a20d2c7b301b9 0x29144a489cb0316 0xfec1e880bf0f8a))))) (q (q (q (q (w 0x37405283fd0062 0x3e476381a501f2 0x3b1c05f40f9817e 0x9543e280dc8317) (w 0x62e03c80f90316 0x153c11584f3118d 0x37424280bb04ee 0x1e40c580a501f2)) (q (w 0x79c407855280f3 0x61471f85c508c2 0xff405f85910192 0x36c4467827707f6) (w 0x230c47285fd05f2 0x1e41a780bb014a 0x87c46182b6814b 0x1e60838079014a))) (q (q (w 0x12052c2091345 0x186c4a7406980d2 0x2fe06489c28177 0x1dda015c1010055) (w 0x3a3206ec3eb0bc6 0x1b7c38f40f9960a 0x3e609780f8830b 0x520c5c2bb0009)) (q (w 0x120d2c6030be2 0x4c07c41e796de 0x134c64040f990d6 0x164443580f908ee) (w 0x164465d84768457 0x2fd43988ddc84ab 0x94c28a80a90c7a 0xe144b58ca71a26)))) (q (q (q (w 0x1aba129c6f70f66 0x110c39885af10ae 0x2f346ee8a71088e 0x1ecc37b863d099e) (w 0xa56098838a84ef 0xe1413b84f50151 0x25ac3d986f704a6 0x9de04082ac84a7)) (q (w 0x8fc33d42ad800a 0x9dc0028f250f96 0x1e453e883b113a 0x1a0c38d86d105da) (w 0x25ac65387b30dee 0x19c50e81db0832 0x11244a08119088e 0x110c4e08253140a))) (q (q (w 0x285469687a484a7 0x25ac223844304a6 0x2a2129c067143a 0x329c6328d1b1de2) (w 0x94c3ce876712d6 0x2852129c7b30dee 0x32457042778192 0xaee1ce82ca856f)) (q (w 0x371c7658b1f0151 0xb2e4b587370b96 0xb8e31f86390151 0x11ac20f831d1051) (w 0xbe6234897508ca 0x29fc08c8dc91081 0xcdc17a43098c2e 0x3ec47da87828627))))))) (q (q (q (q (q (q (w 0xdae0108560863b 0x4b400d89bd039d 0x111624c83fb8246 0x11760fd81f5121d) (w 0x24c40fb806f11e5 0x1bc4784461921e 0x11840f681f10036 0x56c74281610246)) (q (w 0x7c61b8810703d2 0xdc40f881071b0d 0x11860f4815a83e3 0x11140f8810106e2) (w 0x61c22f80d906e2 0x4040f4816103e2 0x24c20f8c37103e2 0x2be2222c8c703ea))) (q (q (w 0x111438384778d3a 0x7a4094812d0246 0x23da222c1f106e2 0x1f40ab44858202) (w 0x248c0fb890506e2 0x117c0f48445090a 0x2bb20abc10703e2 0x11140ab846103f6)) (q (w 0x1034490415786e2 0x11163a18a1c83e3 0x2b5a230c0b91441 0x10344df44858ec2) (w 0x232459f8fe2892f 0x320224cc5eb043e 0x146444244a98102 0x15ac7fa44d1800a)))) (q (q (q (w 0x1428c89fa89e7 0x221437584af18c6 0x127c1638ef30962 0xb1e24f80d90956) (w 0x134a257cf3901b1 0x27ea126c49f049a 0x12bc63180050b0e 0xb1c463849f01b2)) (q (w 0x936258824d110a 0x30c42138fd70a01 0x9342698c6313f6 0x3a5c61842318462) (w 0x318c11889fb0c06 0x8c606c888f049a 0x27ec11884a909a1 0x9342528ac318c6))) (q (q (w 0x51c2d542c7911e 0x24c20a3c7b70e9a 0x342452580e11dae 0x21340a389fb0e8a) (w 0x3ac1ee835f1646 0x364c62d801b068a 0x9344588f17118e 0x223c11884a30942)) (q (w 0x263200dc2c71112 0x6c459840d1812 0x8c427884fd09ee 0x128c12683bf111e) (w 0xd641e7401b8462 0x8c631782e2828f 0x3b52163cebb0ff1 0x8042af42e38422))))) (q (q (q (q (w 0xd6622386868403 0x2db20e9c44703a5 0x8bc1f743bf88fe 0xf3e36089e6845f) (w 0x2a9a1f7c3df106d 0x1e410b44278d86 0xa5e0648296842f 0x35da00ec6b30039)) (q (w 0x1efc3b5447f8eaa 0x12e006804a893f 0x2151c77d0545 0x12041ff4001847a) (w 0xee61dc8004847b 0xcbc00243ff8ea2 0xcc61988004865f 0x12199c3330009))) (q (q (w 0x67c002424b8496 0xc961928004833f 0x1219dc33b0009 0xd94002439b8736) (w 0xcf619e800486cb 0x12193c3270009 0x204002407b80f6 0x1d603a80048103)) (q (w 0x12038c0710009 0xe84002424f849e 0xdbe1b780048743 0x1213ac2750009) (w 0x9fc002427984f2 0x9f613e800484ff 0x12152c2a50009 0xdb4002427b84f6)))) (q (q (q (w 0xaf615e800486db 0xa2a002c2b90009 0xa4c144428b8526 0xa36149828c8513) (w 0x96212ec29304b9 0xa4c12f42598526 0xa4e14983a284bf 0x1a4434a82ed04b1)) (q (w 0xe8e04084e28573 0x2222240c0c913b1 0x2212254c9b904f6 0x110c2a244af8192) (w 0x134606f8cb88963 0xe0e1f585e30705 0xe8a06cc2d301b1 0xb4e12680d90942))) (q (q (w 0xb4c3a186b7095d 0xd3c1b8885e895f 0xf7c147888489ef 0xe940e888b90572) (w 0x22fc252824d0036 0x27ec631888900ce 0x3a42147c2d3095e 0x1f0c4bc42b987ca)) (q (w 0x1dbc126828f0ea2 0x13f427884a30036 0x12bc4fd806709a6 0x2f4425086a68037) (w 0x93644b84a50dee 0x79a147c33b057d 0xcf411141e78736 0x58481e812905a7)))))) (q (q (q (q (q (w 0x14c436382bd1e7e 0x12860f384b30742 0x62a252c0810579 0x377a257c3a10102) (w 0x92c6d844d38ace 0xe6e1cd818b0712 0x352278c3a10fd9 0x1c6045833100e2)) (q (w 0xd6a198c27b0035 0x30244f1435b867a 0x122a280cc6309fb 0x318c4ed436586ca) (w 0xc9c16a451580ce 0x25ec612451d8666 0x39da297c4f909de 0x5744b884cb04f6))) (q (q (w 0x14ee1d080810262 0x13922a2c0090b75 0x11c068454f8102 0x1d4244404781aa) (w 0x57c096801a81ab 0x121c00d44898ff6 0x1a400d44878912 0x3cc00d45538912)) (q (w 0x84c430816701fe 0x3e207fc131073a 0x18d44e0455780d2 0x6aa2afc10f0262) (w 0x275c7b1892307ee 0x1bb40bf82791cf6 0x287c3a187910d6e 0x212c477878f0eaa)))) (q (q (q (w 0x183428385cf086a 0x28544e08a631086 0xbc098855f0b4e 0x192c2bf8033096a) (w 0x1dc2a8901909c6 0x25ac0d78789136a 0xb2c656417f8992 0x32ec0bf8dd315a2)) (q (w 0x28520bfc96b0992 0x173443741ab8a32 0x231c746868106ae 0x12ac09f8ea10b52) (w 0x15e46df896b0966 0x2df42b180a8827f 0x3cdc3bc810c8597 0x43479b80a8821b))) (q (q (w 0x40416543f792d6 0x2cec06f81608597 0x48c00d455f93ae 0xed44e08561825a) (w 0x5840ae81e9167a 0x7a41da8b3c8b3b 0x1d0c8058ae08b5f 0x16ee0d783b508ee)) (q (w 0x16f609381210035 0x16bc0ac85bb0569 0x157c2ce83a11382 0x131472f42b58102) (w 0xad400484b3161e 0x281406481010102 0xad627c85ed143e 0xad227cc39d1795))))) (q (q (q (q (w 0xfdc0648a150a32 0xad6165810116fa 0xd9a0d5c0c90355 0x131c25985810342) (w 0xdb42a784e702c2 0x6ac2a881010102 0xad615a82cb12d6 0x16b2165c4231bf5)) (q (w 0x25ac43780a90c7a 0x37e450e43678c52 0x352215ac2b507ef 0x298c5a4837d0b2e) (w 0x6244eb455f84d2 0x318c55c874b0e9e 0x3d0c2af882c8313 0x157e359867d068a))) (q (q (w 0x1cd43b385a515dd 0x6ac1fb459d8e66 0xfde14683888357 0x2d2447082391a91) (w 0xffa11cc82d0fca 0x62422243ff8f5a 0x1a6415b45a5856a 0x16bc1ff8a1c8b5f)) (q (w 0xac21ffc1ab0b4a 0x70c1268da10e66 0x58409081c5024e 0x49e040878902ba) (w 0x70e266827f0d59 0x3c74126812101d1 0x29bc39b84030562 0x1bdc0e187890d52)))) (q (q (q (w 0x139c2ae80f4838b 0x3fc425982b1101e 0x204090814b049a 0x9342598fee8297) (w 0x10645ff84030afa 0x52c0ac81e9182a 0x2043c4812706da 0x71413186f70386)) (q (w 0x5544e081c31f92 0x1bdc76b85ed143e 0x6ac4a082b512d6 0xffc50b8067143a) (w 0x1cf419e8d90824f 0x17140b085810446 0x2045ce80c906da 0x12840918c848297))) (q (q (w 0x368c6fa8a6f007e 0x2644e0827d0742 0x1bdc0e18fc90296 0x6bc22f892312d6) (w 0x52e2f68a050102 0x233a1ffc0c91f85 0x52c1ff45a5849e 0x374c25983a28297)) (q (w 0x52c1ff8cdb0992 0x52c0c48a1c8297 0x56c03d82228297 0x1d479d418982ba) (w 0x15962b280ce87ff 0xad409381ab0295 0x33546f68bb6824f 0x106422186ed1382)))))))) (q (q (q (q (q (q (w 0xba4176848b0e36 0xaf415f826104c6 0xcec50b8ae10a8a 0x20450a82530f66) (w 0x6ac06f80790192 0x49c4eb8c63143a 0x86409783668297 0x110c0ed84470522)) (q (w 0x1ecc1298c63143a 0x2c7c265829083b7 0x18dc1e280a9052a 0xba42088c8906e6) (w 0xafc0ed848b048e 0x25ac04089fd057a 0x1ecc19d825300f2 0xd0414841db81be))) (q (q (w 0x6ac15a81da8433 0x49e0a5812713ae 0x52e2c48b8105a1 0x6ae06f80811551) (w 0x1574372847b0e3d 0x21bc0af8709066e 0x6d46e3843f1b62 0x4c473386491e5a)) (q (w 0x6d626184c9073a 0x32409f81830b1d 0x141c2648a170996 0x275c0da84c30412) (w 0x218209fc96b024e 0x275c265813f1f92 0x3e209fc1311d1a 0x3e61ce80091e56)))) (q (q (q (w 0x60e00480df0aad 0x28740648cdb1f85 0x6d609789d718c6 0x38640958fcb2031) (w 0x32ec26489410036 0x1e40938a2102fe 0x6d44eb8c63143a 0x76e03b897c836b)) (q (w 0x3cbc06f80810455 0x285c4eb8c63143a 0x20320edc1db036a 0x37b4112425384ae) (w 0xcec15e826306f2 0x1ac433e825301be 0x270413b8079068a 0x275c6318a1d027e))) (q (q (w 0x76c25e81b5142e 0x76c797808083b7 0x285c4eb8c63143a 0x3cbc50e41db836a) (w 0x250409581ab18c6 0x49c51081db086a 0x27040da8a1713ae 0x3c0c12c413f827e)) (q (w 0x285428c80808357 0x318c50e81b58192 0x318c22241db93ae 0x3f240b0422593ae) (w 0x89435b80df014a 0x28845018941154a 0x17b450f8079024e 0x4fc50280c9142a))))) (q (q (q (q (w 0x76c4eb8c63143a 0x2b8413e81e6827f 0xe6a112ca150d6e 0xc9413082d506aa) (w 0x9f415e818b065e 0x2704112874284a7 0x287406481db027e 0x11da09fc9d718c6)) (q (w 0x250415e8045067a 0x1d0c570815504fa 0x287c1ef85190742 0x28540938a21081a) (w 0x9f45a741db827e 0x2b841d082259026 0x95e0988a150d6e 0x8961d081310449))) (q (q (w 0x13c415e83550a39 0x66c48242598742 0x248c5de82110856 0xa5609f81271442) (w 0x76c50282570e85 0x4b42d2801a83b7 0xdc4083815d0246 0x32450a81db0a32)) (q (w 0x76e2568b9a825b 0x25ac054886f1fd5 0xf441b683528153 0x250423b8c4102fe) (w 0x4ac306875b0066 0x20ac4d0810f1ba6 0x138c054857f15a2 0x377c264856b0aba)))) (q (q (q (w 0x49c51086b715c2 0x285409689c1027e 0xec2019c7430192 0x37d460880f50bae) (w 0xdfc1a1826307de 0x2ef2054c4250376 0x23bc2328c9507ca 0x2a453188431096)) (q (w 0x5740b0810f03d2 0x2a6212810706da 0x38f40878f8311c1 0x7a4075868502b2) (w 0x257c1ef84db175e 0x1ac45ce80a905f6 0x1d543a186b715c2 0xcc50285ed143e))) (q (q (w 0x270421280c9142a 0x4fc0938a21025a 0x2d643a78a1c8067 0x285c35980a98066) (w 0x9dc0198a1d00ce 0x5fe35f8488825b 0xcc50e8c09143d 0xcc6148a1c84af)) (q (w 0x43c6298294856b 0x248c080815d02c2 0x4fc0938a21084a 0x285c15a89c104d2) (w 0x28740e880a900ce 0x2dc41bf42958066 0x5740b0810f03d2 0x74414a83e5020e)))))) (q (q (q (q (w 0x49c510842504ae 0xad44e08269027e 0xcc50e8067142e 0x143c00542958152) (w 0x36544258e3d046a 0x2e1c53188e111de 0x203400e869f174a 0x1bc414a83df068a)) (q (w 0x270421282690ebe 0x95c3aa80a9056a 0x4fc50c89eb025a 0xcc50e8067142e) (w 0xd4a005c1271442 0x982019c103049e 0x16400280cf05d6 0x15ac6e5833d00a6))) (q (q (w 0x6d400540a98012 0xdc43ed400b943a 0xe2c185828c824f 0x4b61ab81371cde) (w 0xe3c1c68b210579 0xe3c13a82d4826f 0x4fe63b8b3106aa 0x1d3a0dac333057d)) (q (w 0xf413b42578772 0x2c8c44e881d1156 0x275c5c5883b107e 0x9a40e8834518c6) (w 0x95c3a783a51382 0x28820e8c067142e 0x74600581d11bf2 0x6a13bc27d0579)))) (q (q (q (w 0xd5c57742958562 0x4dc0c542b58246 0x62e13d8069026f 0x2a6c71082fd0465) (w 0x1d5433e89530f1a 0x1b5412186888467 0xbae1f486d518e2 0x1c3437d8c590f01)) (q (w 0xc2e2998c5685fb 0x1dfc1fc8513060d 0xc1e3b086e1090a 0xc9631b85f519bd) (w 0x1d4644824b0009 0xcbe28d90110676 0xcde034827b03cd 0x28a20e1c6f70385))) (q (q (w 0x11245e643418192 0x1e7437b828c86a7 0x4c4577873503a6 0x2f920e9c4430576) (w 0x10441ac42bb8192 0x122c1048fe286b3 0x8aa1b3c4010926 0x15e406f80810562)) (q (w 0xde60648a2a8457 0xe6e06f821f0925 0x6a1d2c0df1915 0x3e0078019002a) (w 0xf0c1b984991efe 0x32e41cd83a508b6 0x1e406f821f01b2 0x158676))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,51509734987502575441508606129801043986),(1,140204712976574),(2,792724804889280552),(3,51509329287318229683920250671667920900),(5,16644833376),(7,14631420108),(10,77380661429844673161510952),(13,9798992004),(14,38387195256940211869229097),(15,59156649663194098976360092661241380869),(18,515044718053547161499015979150),(19,123708011634809),(21,123707407483037),(22,17047003262),(24,16912449588),(25,846777893941313576),(29,4685909879624235917343),(30,7261984144513478249273217291558953),(31,8781690611767021191318),(32,117656200593472),(34,38388006850631809420754975),(35,7674638256168252833927),(36,37782510824075525559132180),(37,631411987850383259507547480116),(40,7600927857562304512143),(45,4685796227189245961423899331723399),(49,139102986444973),(51,2040039),(52,9195020328),(54,120958628175924),(56,7674624745369370665000),(57,12618009845614873600022),(58,9195003944),(60,1581108),(61,9731907624),(63,14362280022),(64,1122344),(67,2988723844902211919876),(68,1396149973036736519),(71,2535551293664240172732358511034385),(72,77077212143019243320066193),(74,41210530509533317509903960959219826808),(76,3210026233041367851037),(80,389300641935207681905832873525591345864708),(82,106115221414023),(84,8412368394333375078440),(86,4422080338314117699579800034803847),(91,77380661434362017489371293),(92,1843415),(93,314474552489378214395135647773),(95,12214632502),(96,131402243891334),(100,229),(102,515044717463179285298995593348),(106,1013416031379562536),(109,1022632168259496368033604354070),(110,14020088505352818434077),(111,12953526312),(112,139646433239129),(113,12013690932),(114,1491011),(115,19647332212729982784610326),(122,14161658060),(124,118210453495943),(125,10000425012),(127,118210453495965),(129,10000310324),(131,1220660),(132,15503908999),(133,10537312308),(134,1148538315932450973),(143,87421711728785),(147,1144014920733589556),(150,69521167556555819269013545),(153,100615985537171),(154,122060220391571),(155,6789226069126456344616),(156,8523251546600273862791),(157,74961333834901890245099640),(159,77075810226505035684167720),(162,67),(163,1139516821147476115),(165,940897905251622318186043490356),(166,123709689479301),(170,1040432129907859521),(171,100609676443681),(178,3481957),(179,101165808402565),(180,2150128559605231334346751075393563),(181,4686022490505305563183),(185,9224385467181551575197),(186,8080498149338322731155),(187,517282369375186869726752533728843304239136),(188,896320791733747847),(191,101167351988360),(192,995397782834741403),(193,118210453102632),(194,9445804948358646071469),(196,554655172828305338993407590440),(197,828762946817548328),(198,28409064391208423985656142097124633493288001970198),(199,127008761323727),(201,7708078258839841491549495354630173),(202,9408911459111648346271),(205,11806208975237504294929),(207,95118829191208),(210,139103053660295),(212,71636972226331059244212378),(213,76775275971131501166633001),(218,828757450198941736),(219,5866771763054439981108),(221,11437553318590417354774),(223,127008023093384),(224,62870636590030026458628232),(225,140203235794984),(226,5172638440534706761539914743054376),(227,1144037465621446861),(230,140752589668545),(231,15101100189),(232,1835104),(233,77380661263193894091276329),(237,15369609352),(241,16980385951),(243,869295344537632808),(248,1139528363938881564),(256,923325345322639495),(257,66498041319243261653786772),(262,8302034753246813479057),(263,74962182358064795186700327),(267,120958561304628),(268,8486470663287214555303),(274,127008022913064),(275,26296534901074886576562205),(276,77078282130749906077515828),(277,14429986856),(278,1148556458747240655),(279,990882637664010292),(280,1004420928095117408),(281,34897343597550057887119129673395410492580658888748),(282,114859759342613973703311405),(284,6267574083974059259697620790468649),(286,623991603678498999639901225117),(291,1148557006153949346),(292,828760198978109492),(293,95118829854760),(294,1040411787265081470),(295,90718635196456),(296,123709756727446),(297,4685801177438910023809953220173864),(298,1040449720550473860),(299,2039848),(300,7932924201697253851176),(301,14093884498192558989367),(302,1026915284114505769),(303,1026911433608568873),(304,1026915284114505781),(307,11437229051169969790983),(312,5030547674663953338593341550526584),(313,38388006918185803495940137),(314,100617059360808),(315,8523224525002375233576),(316,127005338427432),(317,100616522227752),(318,127005875298344),(319,127004801294376),(321,1720444885033271343),(322,1071983718196174983),(324,819750800901324841),(325,1035927981531652137),(326,1035923583015108649),(327,869295894159228968),(328,1035927981531652230),(329,9150449853405432553513),(330,14094057606),(331,12282150964),(336,711654512695975969),(337,76472712488368409553420340),(338,91820295004200),(339,15237452002731508555814),(340,15237582629110666403887),(341,136901412487222),(342,12953354280),(343,38388006895667805359087654),(344,1720453),(345,8744747577974843482260),(346,140200686051475),(347,1035951067718557792),(348,314474552489432276284576555037),(349,1135033558257049705),(350,828759099600601128),(351,828759099466383400),(352,38388006954214600514904086),(353,1769972931565568044),(355,139103590424764),(357,19647258425753687946420244),(358,1950088878576943126),(360,846777896961998900),(361,67706930245369193586458664),(362,102266259734690),(364,11363649242107862032389),(366,15385147558008279416877),(367,89767428043307229095829545),(369,86321730297989),(370,309517654655852330344134361124),(373,37783433336941040000999469),(377,138554371768461),(379,172884213550897369328041037779152270696498),(380,1012731670886960647221872500768),(381,93394205601230858849075253),(382,633901773896653850216989466786),(383,9335065928873150455894),(384,1117016417478754424),(385,633894821798364755262734704836),(387,9445881522746249461812),(388,240186664045584383773675610126),(389,1153051260872089776),(392,846774597487591476),(393,8707732500884695056524),(394,7932946729590055821364),(398,9445872512798282973304),(401,32038895664264827462058000),(402,77380661434344975730229405),(403,11879702568),(404,633883637721715641268445642897),(407,42373807884420792755177063924278042688),(408,824250550828695592),(409,11879686184),(410,1148557008301211796),(411,106115154108456),(412,102266460979345),(413,12953460776),(414,11879456808),(416,16912449636),(421,4611978784842451255318),(422,1396163716931960851),(423,12282388532),(424,12550823988),(425,1148544913472233631),(428,77078319028741654399123509),(429,7563885725885284810792),(432,968389931314954423),(433,1026938370905661526),(434,77378373754336014173110312),(435,633902076238582026893346078893),(436,14899929271),(437,166648580919173126),(438,12415565864),(439,101717106917416),(440,12416639028),(443,4612235510912603635741),(444,17046683748),(449,309517654397539374763381858321),(450,1153061708313092311),(451,1013431975908999325),(457,1035953270835585078),(458,842263300809064500),(459,139100906020916),(460,37783433336941040001228877),(463,33249260523575288963399721),(464,12416639016),(465,13289160744),(467,1135012671898484789),(468,139100905775156),(469,1139537163924217957),(470,139100905906228),(471,2535541389237231524969841118445600),(472,14765670452),(473,8191286718314182787217),(474,37782141889190203077427231),(475,846777897297674292),(476,16711622696),(477,140200014766132),(478,9372008965413302427833),(479,76471679385118692879810695),(480,38388006873149807222194205),(484,101164264759348),(485,68009715035039967707537544),(486,77078319199902630703136940),(487,4021840609816753848364),(492,1711436584052023325),(502,14430011444),(503,828760196360183869),(504,1013416031312691357),(505,828760199582089268),(506,623979815286658157105034461236),(507,569509848836932697064532394025),(508,1139514621251829812),(509,8301859080971683397660),(510,139101174472756),(511,101165137174568),(513,9298167939327006572692),(514,5172529480954918044955637892317236),(515,828760198709551156),(516,1022418281489924148),(517,13134545706772720951337),(518,16979533911),(519,15100780691),(521,9408978994413287260212),(522,139102315061300),(523,26296424243129542303277076),(526,14352044306644888551455),(531,33551455035463848864268334),(532,7896012694752540540980),(541,14430027923),(542,1148524020670759074),(549,860288145685758111),(551,1148522919883980959),(552,1148557007093506231),(553,77078356057357582922604706),(555,123707272642614),(556,122060220784775),(557,140752589529248),(558,711654509541597217),(560,139652406165600),(563,124826276843654475745517590),(564,11806488200064071442464),(567,1153045214363517088),(575,115464222261430136812830767),(576,12885721152),(577,2150175606465101724096830399414301),(579,7010591510957118341252),(580,828762947488645252),(582,9334921797191058325663),(586,140202833731774),(587,1139528365683712054),(589,140201625657503),(590,100615448461398),(591,76473782525626025237815458),(592,62266431966163291325112360),(593,950348591616016516),(594,101166882275368),(596,58034601211620937035071528),(599,100616455356456),(600,77380661330747888837779618),(603,1022420481855356980),(604,76171108312835801694470319),(605,38385793119740276307656724),(608,140204712501300),(616,77380661164105355031191592),(617,127008694263944),(618,126035128849273409461723177),(619,1035945575865442438),(620,14430101663),(621,11363757335096324431892),(622,6789203555527171481652),(628,184724061036560),(629,15503433861),(630,119687567288493311217205314),(633,13289160849),(634,1148544912331382946),(635,12617965620),(636,9445602261083559821469),(637,13208364209366676987945),(638,136902083575872),(639,1013418780763029640),(640,16711123008),(642,19647258425752038611853334),(643,9371954918371362455710),(645,16643981412),(648,125909249695949),(650,16710942784),(651,1157564205609975860),(652,8120999977),(653,1035953266741813289),(654,102266460979240),(657,14093884498192760496175),(661,123708817023136),(663,9150584977888606601336),(664,1802373),(667,74959267538327718255951992),(668,9150566960191360868472),(669,9150553435095673274408),(670,932352885542494341),(673,940940819941250607205258559565),(674,126458199605381),(678,14765711412),(679,13960265768),(681,6789226065827652993064),(685,106115154313363),(687,255046176753645897292802596905),(688,12282159236),(689,14698127508),(690,7563957783479456989320),(697,11437553313092724973609),(698,1022569605757963434224976732191),(699,15101075613),(704,7268863942936511954996),(705,1017935026518900883),(707,544991086759305257),(709,16845930644),(710,118207835955252),(717,8412544057809594122292),(718,631425591623454099270440067228),(719,262463237744553761983627837444),(722,100614239846440),(734,10671546500),(735,84672462872628),(736,129661795582611912733114394),(739,1040432681274720391),(744,38388006895682650980753439),(745,9445881514501657313446),(755,140754468184116),(756,1139537163924217958),(759,779210707002597512),(767,1139536064412590180),(768,16980385949),(772,1761413),(776,122408425186410819356295234),(780,14093884496543895789647),(782,14698602655),(783,314474552489441284032781590545),(786,314474552710815711071929016361),(788,140202431144086),(803,8265145769249180598430),(805,76775054655261157344133270),(806,178128199131140),(809,886396201694690895436865437737),(812,8782545832198088765692615363829798),(813,76471679389625042964070560),(816,12728730841903350251586),(821,15385147566806989807669),(823,9482639885311252005000),(832,15436906723),(837,14429495348),(838,13134550211474074664996),(839,2576175538225075449395465035399212),(841,77075551877505264414498868),(847,130868618329269356340879401),(848,886396504000112938068071464983),(849,140752589652113),(850,140752589668497),(860,314474552821352054828417941533),(861,968375087236645000),(862,38387195256937462955900969),(866,37782879934618826499858473),(867,12349259909),(868,38387453524891682856165414),(869,8117513257766230212660),(870,93091014645392451370721300),(871,141304223694912),(875,2039860),(876,37480722203628425615786028),(878,846777896961876020),(883,628943061603883831368224251945),(889,38388006895661207953637405),(890,1648386740299874350),(898,140752992198832),(900,1144045712428351662),(914,26296534923593984359268383),(917,7932946729590055813172),(919,1153045213020946568),(928,103365100068916),(931,1153027620096893087),(932,66527232196649),(937,1679517),(946,11363757328498919055401),(948,1148544911525994658),(950,896305396288897076),(956,13825712261),(962,1139548160517439645),(963,139100503121972),(980,15237582609869884022815),(983,1026940575633997924),(988,29318849481636657039179805),(992,140202430685341),(998,67102393472023290916814995),(999,14905446623357811671084),(1000,1787965337157812228),(1001,1860020734655873062),(1002,7084378487251285475380),(1003,1823994134176776196),(1004,3318039),(1006,9408979010354259681332),(1007,15385147558008749203476),(1008,572005537026596895),(1009,3514653),(1010,3547445),(1012,7932996257091933094033),(1013,140204712624301),(1015,10801235123717297160016109384839168021),(1016,3219733),(1018,101165808402579),(1019,106115221397654),(1021,101165808377992),(1022,3318043),(1023,3416349),(1024,475426708082676179631124676660),(1025,3547421),(1026,12349341829),(1028,3514655),(1030,11437445230550093045801),(1031,1135030266232430748),(1032,139100570230836),(1033,127008023134391),(1034,13960265873),(1037,3449129),(1038,3481897),(1039,3984960646211910934569),(1041,968374535534575763),(1042,1783483730447679532),(1043,1819512527466643500),(1044,1842030525603495980),(1047,1144037465621373086),(1048,250093206785087918140614320157),(1054,3137847),(1057,3547447),(1058,113810326331526),(1059,14942340130748496445506),(1065,3547457),(1069,74960485185574416478797877),(1070,3318085),(1071,103366442500148),(1073,11843381700307326525471),(1075,314474552489432276835808804896),(1076,3252569),(1077,118209849221256),(1079,981902929958592674),(1080,3318105),(1081,2535541389237231524984684995149846),(1083,103366442246196),(1084,3514711),(1098,3514721),(1102,3416421),(1103,3449189),(1104,13154549853),(1106,37782510824071677268451350),(1108,77380624464301681490378945),(1109,3481959),(1114,138555176222816),(1115,15101288500),(1118,1013411083510341768),(1126,69822587354720235020370070),(1127,12282265652),(1128,1144031963700273247),(1129,15503990919),(1131,950360687451996212),(1132,1032473428561901739074327486470),(1134,14899929286),(1137,3137845),(1140,127008761315463),(1146,215421213909605466986906886161),(1149,614076294640225619794312962101),(1151,15101173812),(1152,14905469169393964777511),(1160,127008694296791),(1161,140202431144134),(1167,51178016225478991900676069276831260692),(1175,11437553330685045162015),(1178,15348254055017117622289),(1181,8412728730136951906404),(1182,83021986971678),(1187,1040449725517136039),(1194,8080520668986331078804),(1195,519972560299795235629690440237428496515116),(1196,9150575938799622209656),(1197,262470492037476332793191841836),(1199,314474552784620701765276704800),(1200,93393320049403090404974596),(1202,19647258425753688349073437),(1204,115758484614792717451845673),(1206,1139537163991171100),(1207,21103604058730494755186195042805252104),(1208,1116979029250982008),(1211,250083535267882063511752671273),(1216,9408956492909435781240),(1222,1117012568181407864),(1228,96718751479049957876768785),(1232,127008023134343),(1233,101165808476295),(1234,4686036004055584063548),(1238,37783433282871452972195881),(1240,139099093852317),(1241,7637807818416556556438),(1245,14765711517),(1252,314474552378733797443608436758),(1256,11806479192865823432736),(1257,1116993323036344440),(1263,11363649245956354228265),(1268,11437373174605322534943),(1270,7563957791726800871560),(1271,118208171507857),(1277,1116972980930379896),(1278,140754602811568),(1279,14905541226988472623148),(1281,4686035992508094652447),(1286,115463853326531619520241686),(1293,932341890627657873),(1312,1071986468787331217),(1317,11806208974138932191261),(1318,8265105220903373578304),(1321,1720444885033271358),(1323,1720444882952806462),(1326,14647106643980540108804),(1328,3383639),(1329,3383607),(1330,14093884498192760234015),(1331,3416445),(1333,9408979002109734609058),(1335,130857387319462),(1337,871586562342371328102878609440),(1339,12617996333166656643094),(1340,16846127252),(1343,11437373172956055117855),(1344,1153061709319733421),(1345,140202162667679),(1346,3383679),(1349,8080394567646874599564),(1350,123709488226454),(1353,101712879157288),(1354,1148524020133838998),(1355,139647976980532),(1356,869295893823799432),(1358,2892061),(1359,140204712665245),(1361,4095636594410358423596),(1362,106113677393950),(1366,9408708759741464232078),(1367,140204712886460),(1369,314473645795076575262272897056),(1372,17114833145),(1373,7932847631706153353351),(1375,8486529194685113376822),(1376,9445881505702410117279),(1378,1720444882952609847),(1379,101709120978984),(1381,14130777965446639697951),(1382,15827743316089871400992),(1384,127008023134358),(1389,140202162249863),(1390,140753327743152),(1393,15101116552),(1396,160950945671151468505186172948),(1399,1148524020133937302),(1405,118211594543254),(1407,136349442048052),(1408,115461676867485035196833886),(1410,968383332164452484),(1411,1148524020201029791),(1412,14765711508),(1414,87971467542661),(1415,981893583572369541),(1418,963872030854643752),(1420,139102315061396),(1423,13758939272),(1425,3416373),(1426,1153060609606557853),(1428,15101173908),(1429,13758603411),(1432,1148522920622260386),(1439,1153045214363123871),(1440,1153060607592603709),(1441,38387896201692564555038751),(1443,123705595445384),(1444,3383655),(1445,37782916774043986040168465),(1446,1720444883154198590),(1447,950360688727212182),(1448,9335052421375286984858),(1449,57429880105953286979477646),(1451,140202833739935),(1455,9445868003702574022853),(1458,140752589652125),(1459,140203236532439),(1461,869295344135094420),(1466,14610298723676822274079),(1467,37783433282875301464260644),(1468,37783433282875301464145940),(1469,14020097521897922011165),(1470,13758603412),(1471,106115221340305),(1477,11437553318590417354790),(1479,38385793119740276106379296),(1481,101165808459909),(1482,140204712960220),(1484,1445724208050700348),(1486,1679496),(1488,37783433305389451108974621),(1493,38388006850631808145678353),(1494,314474552489441284032781615133),(1495,1387141674270367780),(1498,103367843486943064869191750),(1501,1126024165750956215),(1503,1153052361860325581),(1504,11437553318590417379366),(1506,1711437685778513980),(1507,38388006895662307465281567),(1508,309517654397557393561750044704),(1509,77378373727311666691178653),(1510,1148544913472233662),(1511,1153061709118496958),(1513,19647332235247982129446932),(1514,8486529181490973843486),(1515,37781330218940160975044630),(1516,140753461969069),(1517,9445868003702574022860),(1518,833265998501306502),(1519,77078171598925696362324088),(1520,37783433354935644885319712),(1521,9445602261633315627165),(1524,1950092727203282982),(1525,37782658519626953905217568),(1528,2576106208444534829790038247866390),(1533,1720444882952634419),(1534,77378373745326614956474527),(1535,1148548761561579679),(1536,11437373174605322436639),(1537,1153061709319880894),(1538,11437445226701668032534),(1540,2072825),(1543,38388006873161902185701407),(1544,38388006873149807557795872),(1546,37781330218940160975093792),(1548,126035128835757662777286697),(1549,15790975927630359339028),(1553,15101313217),(1556,2039991),(1563,37781330218939061262123040),(1564,38388006895680449608409117),(1566,14899929238),(1568,314465182133594509408584589334),(1573,11806353092076122742801),(1574,7084252354570109820981),(1578,19647332212727234408218646),(1582,4685954937063738163236),(1585,2040001),(1586,140753461944496),(1587,113260906135695),(1590,1144019871287582878),(1597,74961592138865116760277112),(1598,1148541615004549255),(1604,1148539963723579554),(1607,1153045214095073440),(1608,106115355779234),(1614,980563363679048018061489979436),(1615,1153045214564835488),(1619,1148544911525945506),(1628,77380661164109754017267869),(1629,15503909011),(1634,1139516820879065248),(1635,8302034753246812422172),(1637,62870636617056572025143429),(1639,38388006873161902521286687),(1642,13208364209916567396390),(1644,963870386419851397),(1646,108314244595845),(1650,11806479192864413949969),(1651,15369781453),(1652,140203236532443),(1657,1720444885033402430),(1658,127008693616775),(1659,14093884498192089227295),(1661,9445881505702812680354),(1662,140202833854684),(1664,14905446628856175190060),(1666,14093884498192089202719),(1668,96718751479049958212427805),(1669,13960249479),(1674,1144014365272825887),(1675,11437373174605322559519),(1676,824247802385203332),(1677,1148544912532709552),(1682,9445881497455267430559),(1687,37783433305411993647718429),(1689,13134568225872583925796),(1690,1153061709319626942),(1693,7932901679850289528979),(1694,15385147558008749203492),(1695,14093884498193632993367),(1700,108202698242201285109932073),(1701,1013430876330262687),(1702,936862535100989575),(1704,140202162667727),(1705,16980263117),(1707,9150589481488032718968),(1708,9335169512214403211384),(1712,7674638256169058181253),(1713,9408708775685859311775),(1715,1153061158020030629),(1718,1139516820879065233),(1719,1135025313731870844),(1721,8781663611061588770958),(1722,13959757957),(1724,1148557009039663292),(1725,77380661429847974045417676),(1727,140204712845519),(1729,17114603679),(1731,1013411083510341780),(1733,13134568226422474448964),(1735,17114833101),(1740,108312969494662),(1744,1148555359436914878),(1745,140203236311206),(1748,123709823656081),(1752,869299743725289634),(1755,981902380337037398),(1756,314474552489409746191140593681),(1758,122060220809351),(1759,118211594346631),(1760,1148554258850832504),(1762,1148557008704118946),(1763,116009349562505),(1767,1445725307562344510),(1768,1071978770998018190),(1771,14094540948),(1772,15503966423),(1775,127008023117960),(1776,136354073288824),(1777,1116980128896811128),(1782,2941239),(1784,4685896367176019271718),(1785,130857387548838),(1786,15503843494),(1787,9150598491985956544632),(1788,2089209),(1792,9150598493085333971064),(1794,101165808459912),(1795,38388006873149807222063133),(1796,309514328670826706480123846678),(1797,9408956492908697215096),(1798,15237433991083321770006),(1800,114362967720069),(1801,118211594543263),(1803,9371954918371362480286),(1804,13960265861),(1805,255035295425001063863829135382),(1807,77380550641284494938177735),(1808,1720444885033402462),(1809,12618469214426065682454),(1810,15100780677),(1813,1148557008100360354),(1814,3456759802611396243640586916833859183545827332),(1816,11437445232199360462895),(1818,13208337187768711651407),(1819,7674638256168252850309),(1820,115465919361883271307444302),(1821,140203236540614),(1825,549707643026093256057979797638),(1828,1035950524204638342),(1834,1153060609606852828),(1835,15369609380),(1836,9408956494009484279928),(1838,1040449725516660871),(1840,15975150612950527803412),(1842,127004733988935),(1843,122060220809399),(1844,7748434234164989026331),(1845,38388006895683748747452445),(1848,77380661330759434448011398),(1852,17114800312),(1853,1139531664957227170),(1856,101165741252743),(1859,9150598490336890814584),(1863,515044718053547153251739172996),(1864,314474552489432276284576596023),(1866,127008023118020),(1870,936854835097075848),(1873,140752589668512),(1874,118208238616711),(1875,14765670533),(1877,2040033),(1878,232751467765222564116929134614),(1880,1761415),(1881,314466089676631050460145819670),(1882,9150404802561591402519),(1884,8121016421),(1890,87421241950353),(1891,8120967255),(1893,15503999183),(1894,140203236540623),(1897,1153061709118496990),(1899,17114521759),(1910,127008694263941),(1913,16980385985),(1914,66527366520920),(1917,77078356052853981348880541),(1919,16979828869),(1920,1396198901773951026),(1926,136349240860792),(1930,16980263069),(1931,16980304029),(1932,118211258417287),(1933,1153060607593439420),(1934,14698111124),(1939,127007553347720),(1940,11806353092076257116189),(1943,8121016361),(1947,17114521807),(1951,15101100168),(1953,11363649245956488470569),(1954,15101173893),(1958,15101214925),(1959,4219253766397522424581977686638737),(1962,314465182133603519358027694100),(1965,38386863053418398359117856),(1966,38386863053417298511839264),(1967,17181909175),(1968,15237402452140222750751),(1969,11806208975238309601309),(1973,122060220711091),(1977,1013406682913554568),(1979,8437739917780722073242583626604582),(1980,14130597807717649653791),(1981,13960265863),(1990,1022421581367271574),(1992,9371981942711529709673),(1997,16711139452),(1998,139654687866944),(2001,16979828883),(2008,1139547059999326328),(2012,16980385952),(2016,15235514516),(2021,120410952949910),(2023,1802387),(2027,16980336836),(2028,93997782959210404992327709),(2031,1139516820879065247),(2035,31133566376633007601950749),(2040,990880989202079892),(2041,1387190602873348132),(2043,13960249489),(2044,9445602264933259935889),(2052,66497709304871531907711108),(2056,8486529200182671515712),(2065,4685909879623765975069),(2066,4686035998006323879967),(2069,122105418783589787157012497),(2072,7637699731475139723399),(2082,123709756686484)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2724523 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x346c6328555001d 0x6637b8ce90676 0x3244004835507ed 0xe7424884870676) (w 0x3542a940d98ab6 0xdce10f855b073a 0xe6e59f8633001d 0x3a8c3188627001d)) (q (w 0x147c00743a588b6 0xf0e647846f0cf2 0x2f6c1cd853f0c9d 0xf16295867708de) (w 0xfde03480750035 0xb9e17382ed057d 0xeda176c35707ed 0xdbe1b783ad033e))) (q (q (w 0x1aea1d6c9ed001d 0x2dc00743b78742 0x1d843d38d7f064a 0x4ac314800e816f) (w 0x2e4c244432589b2 0x100610a80810742 0x38120cfc19f0369 0x6d6040836d042a)) (q (w 0x37c10f872f09fd 0x147413b44118102 0xe24091844d07ee 0x9f453783a1007e) (w 0x4841fb403f8dee 0xe14007412182c2 0xc1e6bf87a7060e 0x1a603480750499)))) (q (q (q (w 0x1d619382790579 0x1e8c1c8830f0519 0x399c2d6873b02f2 0x59c24341798262) (w 0x93631d800e82cf 0x26e213cc4431ff1 0xd143b2430f80f2 0x10fe03c89d8870b)) (q (w 0xeb2222c3df16ed 0x1a7a025c04b00de 0x2efc007406f87be 0xeb637b87b119d2) (w 0x110c0e983611b7d 0xc5439541d38f66 0xc562a681070ef6 0x1b1c2d5886b1609))) (q (q (w 0x15e41d081310102 0x111e2f8800e86c3 0x11366c78d7f1c56 0x5c00680130035) (w 0x2c14595886e801b 0x3479b8779021a 0x38c2c184028027 0x2c143b680130d96)) (q (w 0x1a2c6de85a70d02 0x3422685790192 0x2afc08788a48027 0x32461e901117aa) (w 0x1d0c15b844d0576 0x49400d4017801a 0x30f46de8219065e 0x117c64482c50192))))) (q (q (q (q (w 0x343a18579002e 0xda46ec8ed70026 0x41400d40138172 0x86610889ec802f) (w 0xcbe2bc81071bad 0x19aa226c0811739 0x3a237c84d0d0a 0x4c31e8637089a)) (q (w 0x11ee1ef8c4c88ef 0x1d0c28d855d1d29 0x18dc00784ab0192 0x4e23b80130c7a) (w 0x117448d81ef1271 0x37c104848c88bb 0x15640074477801a 0x1d944ef83ce890b))) (q (q (w 0x1c04288800e879f 0x121e391871b0e62 0x347158d8f1301 0x124e1ee84ba8913) (w 0xb2c21187ef186d 0x25645be898c8933 0x15e46e08d51021a 0xd541c544f1801a)) (q (w 0x13fe006844b05aa 0x2da287c101124d 0xc1414540b7801a 0x144e60483408a23) (w 0x121a28ecdcf08c9 0x72243ce550db6 0x121a28fc81f1682 0x39ec19d8e550ec6)))) (q (q (q (w 0x79a243c00d0d9e 0x982026c27b009a 0x26320f3c2bd05c2 0xb8657d85a90b9e) (w 0x3a9c07b8eb10035 0x175c299c5791612 0x1b6c56e8fb08a7f 0x117c367833b090e)) (q (w 0x18142f9800e890f 0xf5c1f488248a9b 0x434302800e8aa7 0x43600684f11e6e) (w 0x13bc417877918f5 0x3ec424444ef8af2 0x18345d644899afe 0x4f46ac8c3d1486))) (q (q (w 0x197a09ed0231292 0x1de400d44f18a92 0x15e40998dbf1c26 0x2564411801a8aaf) (w 0x2bec17085070ef2 0x15e46df84ef187a 0x13be7e5800e85c3 0x9465468251001d)) (q (w 0xb5221ec00d0879 0x345fe42d5801a 0x169e0068b308aff 0x33ea1fcc00d07f1) (w 0x3468c45a9801a 0xcd600683348b57 0x128a194c00d0651 0x3427a44a3801a)))))) (q (q (q (q (q (w 0x137600684dc89eb 0x104a2d7c00d1921 0x346534413801a 0x17160068bca8b77) (w 0x1b2a2e4c00d0d25 0x343ee45cb801a 0x176e0068db08b9b 0x3312225c00d0895)) (q (w 0x346e245ed801a 0x91e00682468be7 0x3f7a2fac00d1cf5 0x3453545fd801a) (w 0x182e0068d6c8c0b 0x3fc2316c00d1361 0x34466462f801a 0x18de00690088c6b))) (q (q (w 0x1da21f8c00d07e1 0x341e54639801a 0x18ee0068cb88797 0x371a227c00d089d) (w 0x34715463f801a 0x192600688448c8b 0xce2327c00d0cb5 0x343f44339801a)) (q (w 0x196e0068be28cab 0x127a101c00d0405 0x3411e449f801a 0x1236006848c847b) (w 0x114a015c00d0055 0x341514453801a 0x19a60068b048547 0x3bea1fdc00d07f5)))) (q (q (q (w 0x34202466b801a 0x19b60068d24880b 0x12c210bc00d042d 0x3401f44b1801a) (w 0x36600680d8807f 0x134217ec00d05f9 0x3427c44d1801a 0x966006825889f3)) (q (w 0x4fa129c00d04a5 0x34183413f801a 0x360068360860f 0x11c06880c11481) (w 0x11042ed82ef05e2 0x15b411083290922 0x3dc1fb40478f8e 0x2ee0f780ba8183))) (q (q (w 0x15e40c1886b0529 0x18f429740d18102 0x2a0c39981788307 0x20920bcc64108aa) (w 0x3ec4031422190d2 0xbbe0fd8492852b 0xd1407680ef000d 0x9bc53182ef000f)) (q (w 0x10946848b8f1096 0x16442448a452046 0x7ec1a283dd13f2 0xb742cf42ef9252) (w 0x9b442680ef0eb2 0xb2c1bb81150222 0x108c28289651496 0x1ae45228ed71292))))) (q (q (q (q (w 0xf744fc8a370a7e 0x290a194c1fb068a 0xbbe494832905de 0x88c19980930ac9) (w 0x4c41d083b7027e 0x278454980d08127 0x10d426c894881a3 0x3f6428f880d1f62)) (q (w 0x272c49480c9144e 0x28c452289e10f7e 0x74285432981a2 0x272c1948a4307d6) (w 0x29140688a311252 0x1b1c09689fa8653 0xca41ce813101f2 0x194a07cc0d113c2))) (q (q (w 0x99c46c842d114e 0xfac36986d5101a 0x290c40f8fd90d66 0x3b5c2448a271292) (w 0x272c1a289290192 0x278406880f903a6 0xccc38e40f99462 0x9d427f87090dca)) (q (w 0x4ac04083a104b2 0x213417c412d89b2 0x16d45218c19110e 0x32409e8d59144e) (w 0x7ec51b853f0b22 0x24a41ee803b1292 0x395c03b81aa827b 0x4f409641ab83b6)))) (q (q (q (w 0x272c7e58de1131a 0x252409584d905de 0xf745188a450076 0x38444fd412d9252) (w 0x2b6c19281350aba 0x263209ac0810c82 0x60c3148c670126 0xbbc4e5813104b2)) (q (w 0x117c5188081026a 0x24e50e80f9025a 0x16d47b1841d10f9 0x34f45f583af109a) (w 0x289c3068a43047e 0x164406483690912 0x7ec1ee8a370a7e 0x272c0bc89491252))) (q (q (w 0x3e4096809305de 0x377a049ca1d1462 0x3f2c5688de10c7e 0x27ea07cccbb0256) (w 0x32ec08485790562 0x1cdc76540938126 0x4c4409864b025b 0x37844a341358992)) (q (w 0x38ec6d189130e6e 0x24e05c8092827b 0x290a0bcc7b309a1 0x74e04981839e2e) (w 0x25ba0edc1010125 0x339c513823f0d66 0x34ec72187391aae 0x5644fd805d02de))))))) (q (q (q (q (q (q (w 0x2c340ed8ec51d4a 0x2f1c4a4812b09b2 0x84c50e8a4503a6 0x3fc4e58269068a) (w 0x28c4068809313c2 0x4ea02ec093021a 0x2c340798669163e 0x24c0ff812b10b6)) (q (w 0x1544261854e81a3 0x45408887d081e7 0x2524812818281ff 0x204049853b01a2) (w 0x44650e8a4508be 0x3fc53382dd1939 0x2f4c010826d109a 0x30dc60a8bd713a2))) (q (q (w 0x108c05b8a4307be 0x3444a481f50222 0x20429d89cb068a 0x24c51b89f90a7e) (w 0x19a2010c45f143a 0x8443fd84e51726 0x2664484807d0ad6 0xa4c5c58a631096)) (q (w 0x24c1ba834504d2 0x155c04940b788be 0x8452280b71396 0xb845188a1d00ba) (w 0x291405b89cb0262 0x28c40108a1d0126 0x108c60a402180ba 0x434010405d84d2)))) (q (q (q (w 0x2fc2010c0b90126 0x3c0432540b78c36 0x98c4778df51086 0x10d42648bc714ca) (w 0x4d44e583450306 0x3e44a48093148a 0x4f2049ca1d0042 0x5344fd40d18992)) (q (w 0x344049891111a6 0x860108cbb0992 0x2da049c5f7001d 0x23845e240b7886a) (w 0x1be21283df00de 0x17207cc3dd1a11 0x1d64329405d83ea 0x2e44eb40ff914e))) (q (q (w 0x9a45e384fc821b 0x44603389db068a 0x249a08ac2731465 0x2b3209ac9452046) (w 0x31406388ad0c22 0xc8c14e8653104e 0x7435e82df07ae 0x6ac4ec823f0d66)) (q (w 0x136430e800f0a06 0x9a40b589ad1272 0x95c0a283450222 0x1d544ee806713b6) (w 0x26e42808c6313ca 0x35ba062cc2918c6 0x20542738655096a 0x242c495807d0ad6))))) (q (q (q (q (w 0xf44cc80f91452 0x227440e88ab1096 0x20ec41f8a631646 0x28cc52382691782) (w 0x306407f8444818f 0x1b9c51586d5047e 0x136430e800f0356 0x1bc51a805d129a)) (q (w 0x19c1a280c707be 0x17612b80c51812 0x270c4f7823f1fe5 0x3c62581ab11fa) (w 0x136430e88530fca 0xf7c3ba893711c2 0x273c4e68755204a 0x95c61480c500ba))) (q (q (w 0x43202ecc0900ce 0x1bc23040c598c6 0x1740628c09116a 0x2e44e040c584ae) (w 0x37e402e8c29018a 0x832010c53f0042 0x316100805d9c02 0x159c06483a50789)) (q (w 0x25416a40c78f8e 0xbcc38e86f90df6 0x69c0d68de102e2 0xc0204ac0c912aa) (w 0x382c33540ff8a82 0xc04064822c821b 0x4462b387b10ce2 0x2a640b081051bc5)))) (q (q (q (w 0x39942d1413b8412 0xe0452b879104c6 0x4f65318a61150a 0x1334143873900b5) (w 0x274c07b89fb0b8e 0xffa02dc5310c6e 0x5361b3826119b2 0x9dc2a28d6704c1)) (q (w 0x1e2404082bf029a 0x11dc19d8a930d9e 0x5ae01089e1090e 0xafc2a2829504c1) (w 0x29142f9808113fa 0x2a4c19d848702d6 0x5ae367802113c2 0xc5c10780530035))) (q (q (w 0x18bc23e86fb01ee 0xc7424685f50a62 0x25246fa82091f62 0xdf4506841904c6) (w 0x28c45318a8506f6 0xd147a1801d105a 0x2c3a029c0c9144e 0x12cc2b7857b1c46)) (q (w 0x15446a641718562 0xefc3c1831d0b0a 0x57458080f70036 0x2984542817113a6) (w 0x127a0c1c5ed073a 0x2408284d70b16 0xefc263831c834f 0x274c0ae80f70036)))))) (q (q (q (q (q (w 0x3f5c6f084e1034e 0x102c69984a70da2 0x8fc50781831136 0xe7401080c9144e) (w 0xe3a0c1ca310bda 0x6041678439051a 0xd5c2be80e90b12 0x1ac0a7814913f6)) (q (w 0x17f41ce818300ee 0x3c9a0c1c5ed0426 0x16e02d8fb10aa2 0x3a4164818100c5) (w 0x27ec31a83570afa 0x1dc035814f0292 0x182c109818300b6 0x272c1ce85fd0bda))) (q (q (w 0x84507861500a6 0x53e12384b080a7 0x272c6028fd90a15 0x17cc4948a31029e) (w 0x5ac0298a45153e 0x14e4f08a430d9e 0x18da0bcc33b02f1 0x135c259880f0c92)) (q (w 0x139c4e58253009a 0x151c21a80c90a9e 0x194449480bb1cd6 0x291430b80810ede) (w 0x3812026c021141e 0x252402681a78426 0x1c6a026c0810276 0xcec37b83cd05ce)))) (q (q (q (w 0x16142ea41ad8f66 0x1640be815d0746 0x1e64148801100aa 0xba438d848b0886) (w 0x151413082c905ce 0x263407a8767035a 0xaf401080c9089a 0xcec4fe8081057e)) (q (w 0x1340bc83590f66 0x278454980810276 0x13602980118ede 0x187c02cc7f71251) (w 0x845078a450c2a 0x18541a98a4482fb 0x150c1e741ad8c1a 0x235441688910ee6))) (q (q (w 0x2a8c2ef89ac83a7 0x1cc2d0852d084e 0x10bc0e98a6108ce 0xd143aa89c90866) (w 0x178c0fc887280e7 0x196c19f89291212 0x9e20e9c7b3160e 0x3d0c28541db867e)) (q (w 0x301441d8b2303f3 0x806518839d1396 0x272c18c839f0a15 0x28c41008ac1160e) (w 0x11243d086ed035a 0x1ecc30686171292 0x845078615148a 0x13d47058bcc835b))))) (q (q (q (q (w 0x1cc522820d8892 0xe7410089cb0d32 0x6b40108a0f13f2 0x24246f1817c80e7) (w 0x74c09d807d00ee 0x6b40108a0f00e6 0x173c0d4892880e7 0x10f423684750c8e)) (q (w 0x24245e78ed30706 0x151c2b586d10ece 0x346c4fe871b131a 0x1ecc37b85bb09ea) (w 0x8044e587e1148a 0x19440108a0f073a 0x1fda0bec0731292 0x24a41098b9313a6))) (q (q (w 0x1f8461c89cb0353 0x74e0108a0f148a 0x283c2ba882d03f1 0xe0c48441f98042) (w 0x151c2b586d11252 0x16ec68d871b0c76 0x1712100c7b30dee 0x178c494820f8426)) (q (w 0x76c48481f310e6 0x80451881f91396 0x25240be81d30f66 0x6b40108a0f00e6) (w 0x3ac73088ae80e7 0xd0c131863719aa 0x27ec5778a9500d6 0x1bf4323853113a6)))) (q (q (q (w 0x1acc3ce879f0dda 0x364513859d047e 0x110c0108a310192 0x9c206cc359056a) (w 0x24a411e87530202 0x8241068a450de6 0x272c1a280c90ede 0x1bdc2e9417d873a)) (q (w 0x25245328a450f66 0x98c20c8df502fa 0x298c542837d06f6 0x3d0c2af882d1462) (w 0x8fc1ce89cb068a 0x283c03980c9144e 0x1fd44fd417d8042 0x4ec05280771bc6))) (q (q (w 0x15c42e040a58412 0x2a1471a823302d2 0x237c21b84311692 0x2dec735839911aa) (w 0xbac30b85e30176 0x272c0d487550cfa 0x28dc4fc86b30abe 0x2944a480c9144e)) (q (w 0x6b60108a0f148a 0x3d0c21a813d1059 0x1dc6ba413d868a 0xb5c31a89d303a7) (w 0x2a1471085291546 0x151c46a84370862 0x185c05d8b7b1cd6 0x8450780a51292)))))))) (q (q (q (q (q (q (q (w 0x4f44e581a91462 0x289c52281ad1462 0x2944a486170192 0x84507807302fa) (w 0x272c10780d88177 0x845078a310abe 0x1ecc05280c9144e 0x20b420c8f60827b)) (q (w 0x272c1788f430916 0x16ec31c83cd0e36 0x2ec3d9813d0dee 0x289c0be80a51292) (w 0x1dbc02680730192 0x19440108a0f00a6 0xcdc4e5404d93c2 0x252407b811913f6))) (q (q (w 0x283c09d86c702ba 0x2a4c040810f0042 0xa12029c04d13c2 0x16143b185f505fa) (w 0x13347bd84e31bc2 0x56407b81050036 0x3ec42d7870480e7 0x54c4fd862f028e)) (q (w 0x824039807700d6 0x1acc00f896080e7 0x1b3c0398a3104d2 0x3d0c419881d02ca) (w 0x290c0648a27047e 0x4644a48053021e 0x1344f0839d1396 0x252039c021141e)))) (q (q (q (w 0x289c00e8a31047a 0x24a406481010406 0xe744e585d70bc6 0x204ac76f0412) (w 0x2a141548baf158a 0x238446a88430fca 0x18543aa80950eea 0x272c0108a0f146e)) (q (w 0x1f044c64001873a 0x2562f189290ea6 0x2ee7a186b30471 0x1b542cc82a70ca5) (w 0x19f405d882d114e 0x9a47a18c19103e 0x2541068a310a16 0x44c0008a450936))) (q (q (w 0xe744e581191292 0x27840398021141e 0x27ea000c053009a 0x178c02c40739f9e) (w 0xe3c140807280b3 0x18e03185f50bb6 0x34cc58086d1093d 0x224444e8a8500e7)) (q (w 0x23ac03940959126 0x1ce45388ab113a 0x176c23886e30625 0x1cc3508a728177) (w 0x43c33e86b3012a 0x3b2c51840738c2a 0xe3c1318073012b 0x154404b80bb1f1a))))) (q (q (q (q (w 0x18c2eb8fb10c06 0x8fc08c89cb0bda 0x289c12f82a11292 0x1b1c5bf87f7014a) (w 0x29140878a430192 0x109a031c021141e 0x6b42a4854b0b82 0x219c32f81b10b26)) (q (w 0x29448482a11292 0x22544fc8b7f0fee 0xa0c7108a5311be 0x1643ba88d5150a) (w 0x291430a8755021e 0x27840318021141e 0x1660008053009a 0x17cc0a780a51d69))) (q (q (w 0x1ce3d98a0f1486 0xf1c55689a30179 0x15fc19f85af0656 0x1ecc1048b070936) (w 0x16bc31d80d8812f 0x110c39a8355179e 0x252408c89cb15de 0x1ecc039876f012e)) (q (w 0x43c029800100b2 0x19440108a0f009a 0x20f42b9400193c2 0x41429b404d8a46) (w 0x14e76281e501ee 0x10d405b81911d59 0x290a02cc3450232 0x28c0b4407382d6)))) (q (q (q (w 0x16475683090a96 0x242408c843507ce 0x84c10d89491252 0x28dc4fc81e90412) (w 0x1b3c18e852513c2 0x1854521800107a2 0xd140108a0f148a 0x1af47938a3080b3)) (q (w 0x123c0a383191e1a 0x15441638a270c9e 0x3f9c5184097863a 0x25c20c84730e0a) (w 0xb1c513831d0afe 0x7bc0c6837a812f 0x25c4a48119086a 0x290c1638a270d9e))) (q (q (w 0x18544f0800107a2 0xd140108a0f148a 0x2c9202cc05900e6 0x25e303810114f2) (w 0x3b2c23c81491f19 0x18c0c1870500b6 0xe742f6860b0e8e 0x291430a80591396)) (q (w 0x1cc00083d1063a 0x1b3c50780971252 0x1664f08a430042 0x1b44518881f1395) (w 0x1646bc85f308a2 0xb1c18e8a2700e6 0xf444f08a430d9e 0x4600880598002)))))) (q (q (q (q (q (w 0x16e3298ded1809 0x37d447782630599 0xd1402d8a311c72 0x3b2c1de40638a4a) (w 0x68c4d9873905e6 0x3c340b7857d01d2 0x2634031810f02b2 0x1d4c0528a2712aa)) (q (w 0x291410980c90202 0x24a43b783d113c2 0x23043aa861507d6 0x2914008804d1052) (w 0x28dc1f48021141e 0x46000805907ae 0x252421a8f7914c9 0x1640108a0f0022))) (q (q (w 0x3c340bf4011948a 0x272c031c39d0ab6 0xfac49482130022 0x464f0800100b2) (w 0x358c24d854d0405 0x27f42a682b280e7 0x1bdc2dd83cd0e36 0x252408c805b1462)) (q (w 0x3240808a2700e6 0x13e44e58179141e 0x4401082130f66 0xfac1eb83e91252) (w 0x41e880590ede 0x24043c8400193c2 0x10c3ae8a850fae 0x212c122824301da)))) (q (q (q (w 0x124c7ae80e70a3a 0x7ec1ee80f90f72 0x3dea008c425068a 0x16622680f5098e) (w 0xf6c1e9805b0129 0x46402c875301ea 0x27ec39b8de10076 0x3c547d185631292)) (q (w 0x24a431681011dfe 0x290c0648a270022 0x18540008a3713f2 0x1ce0108a0f148a) (w 0x109403983df05ed 0x291430a8001068a 0x4da039c021141e 0xe8413e838d05da))) (q (q (w 0x5e07b8016812b 0x14e406640978156 0x7940ee81c70b9e 0x3dc08289fb0156) (w 0x3c340ac40a3840e 0x4a40998101014b 0x2d444c640ab83fe 0x39ac52181a51aa6)) (q (w 0x2d3c20c81c9037a 0x27ec13d9031071e 0xffc0ae815f01ee 0x283c30a83a10102) (w 0x408c4a481290042 0x1cc4e58a450002 0xac40968fb0816f 0x2ee09c801b0a62))))) (q (q (q (q (w 0xa6c286826b11b1 0x8fc359840b1a66 0x30c32f40bd913a 0x58c14c85d70332) (w 0x15f407482630b12 0x2f451880bb0722 0x2dec20c80eb1486 0x206c44a851d0d9a)) (q (w 0x1ca43ff8b2314ce 0x213442788510686 0x18541908c4b1062 0x252409483dd03f6) (w 0x1cc4e58a452046 0x289c05b823f0002 0x2de0108a0f0192 0x3ac7aa84190145))) (q (q (w 0x2dc484807d1d8a 0xf7481189490252 0x4328818703f6 0x1cc4e58a450c2a) (w 0x3dea051c021141e 0x3d44fd84c71bc2 0x3c547d18eff0ac6 0x4044a490251486)) (q (w 0x28c49480ab0ea6 0x452280731396 0x236046835a80e7 0x151c17a86d11791) (w 0x1c6038808b0496 0x2634057817b05a9 0x81c1d981e503c2 0x28e2ac8f4e8117)))) (q (q (q (w 0x20c3318a9d0331 0x72c71b80cb0a8e 0x332c002408382c6 0xa442d487a30e22) (w 0x1d9c6d080830122 0x113c04580a3131a 0x61c004808d00e2 0x290c2f1807b040e)) (q (w 0x1bf47d84009867a 0x1e9c3b086450f36 0x1a045dd82d480e3 0x3d437f8b951502) (w 0xc69a8c031f62 0x20e6c787a70ec2 0xf4408687251291 0x283c3038d8f155e))) (q (q (w 0x2744815846a8117 0x2f64336408d87be 0x19147d886fd0aa2 0x1d641bb40918f4e) (w 0x28e423895b1a02 0xb646808a5d01cd 0x2344268b2305ba 0xd1404784ed108e)) (q (w 0x184c30785e307ba 0x378c00b88fa811b 0x242400482070152 0x117c51b89f9011a) (w 0x289c01089cb141e 0x20400083dd0192 0x113470580911486 0x3b40b6400980e6))))))) (q (q (q (q (q (q (w 0x1f94401835f0332 0x2143fe80dd11c2 0xd140518d010da6 0x21621085e307ba) (w 0x23616e831f1269 0x2162f18345010a 0x7047fb802f1bc5 0x81c19e856b00a6)) (q (w 0x106404280539212 0x242ca80e70696 0x28dc4fc860f0c26 0x44e58021141e) (w 0x2040d780c9144e 0x113470580911486 0x38c4518400980e6 0x1f5c53181c5104e))) (q (q (w 0x90c12280eb0eb2 0x44c08d884b04c6 0x305461b804906ee 0x28dc4fc80e71e52) (w 0xd140108a0f0ca2 0xf740648a271396 0x24452180011252 0x126039844d1c16)) (q (w 0x235425e8a5d1c19 0x2e843ba854f048a 0x16e43ab85711bc2 0xd140108a0f13f2) (w 0xf740648a271396 0x38b2047c5e30002 0x1f7c51882d901da 0x224c6d088430fca)))) (q (q (q (w 0x263432f87671132 0x23c04285250a92 0x1cc51b89f9104a 0x289c1a28021141e) (w 0x178c22683dd0192 0x106c21084191486 0xd1404680011396 0x290c2f180011396)) (q (w 0x24024841900a6 0x11347058091074e 0x1cc000845f0102 0x582004c929035e) (w 0x81c024ce81002e 0x20c4190890900fa 0x117c49480090526 0x289c4e583450002))) (q (q (w 0x74c6f140098192 0x7fc3e0885b1bc2 0x422f80090202 0x22c521400980e6) (w 0x252404c83b51252 0x8450780730012 0x2600089cb068a 0x26346f184b30a79)) (q (w 0x4043a987c110b6 0x7d448489291292 0x240f481fd03f6 0x26039800108be) (w 0x274c0ae818b002d 0x20401f83a10a8a 0xfe03980090042 0x114c3f586051f61))))) (q (q (q (q (w 0x14e03880830b4e 0x81c0ac809701a5 0x149c2d140718252 0x23840cb81770362) (w 0x2de43f287e30e4e 0x21d442686cd1836 0x20e1ee823f1a7a 0x2162b584b31fed)) (q (w 0x21c47088030331 0x21e0d980a702ee 0xd5c04389d31cd1 0x45c042801b0afa) (w 0x3b407787d10072 0x21b4274808301d6 0x185c5ba841d0cbe 0x1f42b580711292))) (q (q (w 0x3ca423589090632 0x2134403889319ca 0xf742f18beb1a7a 0x28dc4fc892903f6) (w 0x8fc0008021141e 0x290c0648a27007e 0xe6039800900a6 0x13344c681750035)) (q (w 0x3f0471d4071898a 0x14c451889d300e2 0x306426a85d70d66 0xf7c01f80c9144e) (w 0x1cc00480531486 0xe43a981010002 0x35844e9815880e3 0xc64108807d0ad6)))) (q (q (q (w 0x2134625846b1212 0x2ac4a481f500e2 0x290c01c83df0202 0x4039803f00a6) (w 0x1ed41d240018012 0xe63e384108013 0xfe4f08001143a 0x23ea038c7031be5)) (q (w 0xcf403d8f73012e 0x2cfc74340738416 0x82c3d88b5708b6 0x2c418086728107) (w 0x1ec7b9807303ae 0x7dc484856d067a 0x290c0418a450d72 0x272c51b820b03c6))) (q (q (w 0x450e803f08be 0x2a2c743867280e7 0x8547a2802f1c02 0xbe08081cf0bf6) (w 0x378c5a3840f07ed 0x24a40008a1d005e 0x33dc522402f80e6 0x18041c38a431cb2)) (q (w 0x113404c8929042a 0x23bc0008a1d0ace 0xbc4a48d171086 0x8450789cb007e) (w 0x361c060817e805f 0xfda01fc3a10416 0x31b413040738246 0x5c13d84af071e)))))) (q (q (q (q (q (w 0x57401c88bd0192 0x3cfc01783a119ba 0x1ee0008a1d0102 0x4fc0c583331ce1) (w 0x8404a807b0f62 0x159c2a7802f0742 0x274a03dc001143a 0x20479f807b0966)) (q (w 0xbe0008a1d005e 0x1ee0ce80b503bd 0x36a40c280ff0049 0x2424376833f0ada) (w 0xe140508793144e 0x2c8c40488ef1e86 0x20ec420884301de 0x46421a8a7f082e))) (q (q (w 0xfac3068e011292 0x14ac52181cd0eaa 0x27e410f8ef30f8e 0xbc0108a0f146e) (w 0x964948001143a 0x8744a488f51211 0x28740108a0f0416 0x64a041c02f0002)) (q (w 0x20ec5218b2314ce 0x278404181bb1f72 0x287451b8929004a 0x25c2041c3450002) (w 0xcfc023407b80f6 0x7b40224047873a 0x116c72c86a4810f 0x59a045c21d0f62)))) (q (q (q (w 0x11045b5805116a6 0x1b32028c129073a 0x1ea046ca2701d6 0x1ae203dc0fd1bc6) (w 0x944f0408f83ee 0x24a44848a37011e 0x28741058fb91486 0x3392047ca450002)) (q (w 0x19cc4f085d71732 0x2ca2048c5671846 0x213459180c9011a 0x278419081f708d6) (w 0x244700863300a2 0xfac3aa808f1396 0xbc1058fb91486 0x24245228001143a))) (q (q (w 0x3d6c4bb40519252 0x289c1ee83210856 0xbc77980c913c2 0x29143108001143a) (w 0x25240f58021141e 0x236484892900a2 0x87c03180251395 0x2345218bab13c2)) (q (w 0x287401780511292 0x845078a450002 0x10643e640259212 0x214c0ac84631e1a) (w 0x1ec4e588e10252 0xc841ef806f178a 0x331c4f085d71bee 0x61c2b3802f1846))))) (q (q (q (q (w 0x28743008a43042a 0x3802028c1af0002 0x242452280510ea6 0x1460008a1d004a) (w 0x25245d5857713c1 0x943008a4300a2 0x450e802f1212 0x960108a0f148a)) (q (w 0x36a474e85211c01 0x14603e85691846 0xbc02882930091 0x2874012821d00fa) (w 0x46404140498002 0x29144e580491292 0xc02024c021141e 0x21c4a481290796))) (q (q (w 0x290c1f5804713c2 0x283c4948a451f72 0x87403e80490042 0x18e0008a1d004a) (w 0x25240318b9d00b9 0x12402389e1010e 0x15a4507892907d6 0x8747dc8a4300fa)) (q (w 0x840008a1d004a 0x25c40b04047948a 0x3144b840499d02 0x4a41e581591bee) (w 0xbc02880490526 0x9410e807d0ad2 0x1260238001143a 0x8747dc8a031485)))) (q (q (q (w 0x25240008a1d004a 0x845078a450092 0x3ac48f897080a3 0xc6c6b089d302b2) (w 0x299c23182350632 0x23bc47388530fca 0x27841ef8cf70856 0x252402889cb07e2)) (q (w 0x290c3aa80470092 0x15a403e821d1f72 0x28dc4fc8a45004a 0x28740178021141e) (w 0x87c00440258002 0x283c4e5822713c2 0x940008a1d0042 0x2402981108013))) (q (q (w 0xbc10f89e10642 0x944948d831292 0x3d32023c001143a 0x2ba420c838b0e76) (w 0x8fc59480eb02a2 0x3d144e983dd03d6 0xc8400480471cb2 0x2524017821f13c2)) (q (w 0x450e80251b06 0xeb418140099252 0x18c40048a27095a 0x159c01080471cb2) (w 0x450e80250f62 0x287401287b1074a 0x22c48440098002 0x450e80250012))))))))) (q (q (q (q (q (q (q (q (w 0x2d945ef8ea28013 0x943d88009042a 0x288a000c001143a 0x28d428a80c90022) (w 0x403380e5145a 0x9663189dc8013 0x24e2017c0c91445 0x324503404798c6)) (q (w 0x14628080008093 0x2cfc1cd8c9f001d 0x3024000405388b6 0x3247558a1480bb) (w 0x1bf45ec85a680c7 0x1f844e6406f892a 0x30a44e7407b9296 0x176454289568107))) (q (q (w 0x277c22286d3105a 0x1fc30a814505ca 0x8fc3aa83df0042 0x1a3c60c88748117) (w 0x22c3968347176a 0x1fc0a2867d05d6 0x1bc43aa83df0042 0x181c78d408d8dde)) (q (w 0x28cc1e88b190f6e 0x4d4812803b0202 0xee0008067128a 0x23e0008a930e9d) (w 0x3e6a04ac2570001 0x4010807f0c2a 0xec3168926812f 0x19c51a8a330012)))) (q (q (q (w 0x242a004c3750002 0xc84087892b023e 0xd0435e8eb30022 0x1745238a3b00f6) (w 0x5141ba80510012 0x25404b802100fe 0x17461489cc8023 0x2972008c0010022)) (q (w 0x154c191805b00c2 0x207c16d829d07ae 0x13400e823f0d66 0x120413486bd05be) (w 0x51401285151f3a 0x4631802100fe 0x19c08a8a34803b 0x206400f40258002))) (q (q (w 0x196426a89611146 0xde411f86b31e86 0x941348625147e 0x8403f801d07be) (w 0x30a44dc401f8ede 0x30a44e2402598c6 0x30a405f403b80ce 0xd2408e8a76809b)) (q (w 0x27fc04584bf0fb2 0x38845298619011a 0x40943aa82eb08fe 0x8403f83df0c2a) (w 0x20c35986c50cfa 0x1354426887511ce 0xf7c01d804d0d66 0x4008801f004a))))) (q (q (q (q (w 0x460008df9012a 0x26e2029c20b00a5 0x1f0c029405b9ebe 0x17675581d080a7) (w 0x142008c0110002 0x23c0008025003a 0x22ac01e8480803b 0x20fc591889d103a)) (q (w 0x9a4023892f1076 0x145403f805b00a6 0x43e18f9d18c6 0x23c010801d03a2) (w 0x193200ec0011bf2 0x227c2058d330046 0x21745e28b7911b6 0x294c20f89ff0d1e))) (q (q (w 0x135417588e71a7e 0x22ac01e85128047 0x20fc591889d103a 0x4004880d1076) (w 0x8403f8615012a 0x44070801d084a 0x2461482aa8013 0x317401140098002)) (q (w 0x13411f867d0d66 0x1d5400f83df0076 0x407086150012 0x44010807f028a) (w 0x402e801d012a 0x137c68584d68013 0x46fc80088023 0x262f48a328003)))) (q (q (q (w 0x200ec1f11255 0x4c4e7401f8e8a 0x4c5044021937e 0x4c4a64023946a) (w 0x4c5104025927e 0x125c4e6403b940a 0x11e3018446807b 0x1365158013140d)) (q (w 0x14676687030329 0x14e0648519140d 0x248202dc7430001 0x3a02ec92d0026) (w 0x3a030c0510f82 0x352c53c80f502e6 0x19e10285fb1652 0x203dc5eb0125))) (q (q (w 0x1ea024c0491d72 0x1ee0648cfd045a 0x3cfc67a84b30035 0x2a94063408387ee) (w 0x50c6fa84a08117 0x2040bf8137093a 0x2822046c27d0742 0x234047ca170172)) (q (w 0x1fc428280f08127 0x21fc122810f127a 0x16cc1ae835f02b2 0x257c3a282fb03d2) (w 0x3c6748a13084a 0x12cc26280d707be 0x20c1a2801713aa 0x234c01c8f3f15c6)))))) (q (q (q (q (q (w 0x40e88a07137e 0x25622680810126 0x95411885070a61 0x4246ec84d301e6) (w 0x25e04080010026 0x74417f80951421 0x24c000844d012e 0x23e02d80c9011e)) (q (w 0x13142be9045001d 0x2b8c2268083002e 0x744041c08111a6 0x563da80148127) (w 0x2560ad80c102bd 0x15e13f80570d55 0x25e26d80eb10b5 0x13940378c7d09ad))) (q (q (w 0x159c22687b100f6 0x249c0438a350102 0x17a401f8401128a 0x24c00483df03a2) (w 0x1be000808f0b22 0xbec10585bd012d 0x1cfc5018425128a 0x117c2c880010012)) (q (w 0x31f47244097938a 0x151404b8a3500f6 0x17a42b3844d09ca 0x7442c880010126) (w 0x1be0378081011e 0x251450180151469 0xdcc04a89c50b7a 0x276c10f80df01aa)))) (q (q (q (w 0x24c2f4800900de 0x4047859103a2 0x5604689be8013 0x4241d184b304a9) (w 0x54037c0810992 0x434c80091d8e 0x47638008802b 0xd741b5835e811b)) (q (w 0x1a1432b89a4811f 0xc509409392be 0x298c04480068007 0x10647948bd31096) (w 0xd140a281af0006 0x216a001c3dd03f6 0x3ac11b800505a6 0xb2c3dc8263021e))) (q (q (w 0x9421189650a0a 0x61c0fd83dd0006 0x1a6400486510e7e 0x541a2837508be) (w 0xe03780810002 0x3c5439b8ecd01e9 0x4001805d0ea6 0x3a001c06f1426)) (q (w 0x305420c805117fe 0x5432881c504c6 0x70c00b86f7089a 0x1a6400481fb030e) (w 0x1d0c23787b8800b 0x1401284231ec6 0xd1434c80090bc6 0x281c0018a111426))))) (q (q (q (q (w 0x400a806f0192 0x7642628dd0800b 0x1f0442d8db703aa 0x439f806103fe) (w 0x7d424c40518dee 0x1402e8051004a 0xf7c0e1844d002e 0x2450980031422)) (q (w 0xd141ba845f0d32 0x3b1c0378001002a 0xe00086990012 0x212c0218a63000d) (w 0x3e40738b8f0976 0x5140fd83dd2046 0x23a2002c425068a 0x1cdc07a84a3031e))) (q (q (w 0x1d4c78a8fa31dfe 0x1e0008a11003a 0xbec1ae80930e85 0x281c002800707be) (w 0xd1434c8009003e 0x109403780c90002 0x476380150006 0x102001c6990012)) (q (w 0x2003c00300de 0x23400340159d8e 0x1a6404640078d32 0xc03789d4803b) (w 0x8dc147401f803a 0x2040d389211742 0x1d5400f80df00de 0x7400386990012)))) (q (q (q (w 0x53415f4025868a 0x37c19d87bf08ee 0x32403780811422 0x1e241ba8025003e) (w 0x26e2003c01d000e 0x26fa00fc9d5044a 0x324037808104a6 0x740038ac7003e)) (q (w 0x136427740038006 0x40443a140078256 0x8b431387ae803b 0x3e44358807b089a) (w 0xc00a81d100b6 0x4206808d0192 0x9615d8742803f 0x13201cc03903a1))) (q (q (w 0x7c01180c91d72 0x25200fc0010006 0x572021c17f00e6 0x161442d4051802e) (w 0x24ec10585bd0ce6 0x151479f844d0ace 0x280c02d8bd50d62 0x74400480810e7e)) (q (w 0xc00f80c9002a 0x400183930002 0x5401c40098192 0x103400180250012) (w 0x79c25740098002 0x16ac0ae80f70952 0x3241d083750a8a 0xe600480030102))))))) (q (q (q (q (q (q (w 0xe40228bd500b5 0x744200803f08f6 0x32402181e9002a 0xe8400f80010006) (w 0x16ac028401f8012 0x7c04083370a8a 0x2600483a10006 0x103400480030049)) (q (w 0x12450440098002 0x2492004c0030012 0x15e415d80c91e2a 0x1ac400480030002) (w 0x25b4519401f8002 0x140048003003e 0x7e02d80090b22 0x2e40008003056d))) (q (q (w 0x16c00f80258012 0xe60648abe803f 0x7c001800100b6 0x276c3588480803f) (w 0x7c0008003007f 0x238c047401f80b6 0x9bc34d82c119e6 0x10e212834507be)) (q (w 0x7fc000873f10b5 0x2514493850f0256 0xabc81280050086 0x16c00180090b22) (w 0xe402d8025003e 0xfc02d80010006 0x1602d80030002 0x16c00280c91f21)))) (q (q (q (w 0x400480130006 0xc11580088007 0x1382001c009001a 0x376425985311c2e) (w 0x14d432540058992 0x132c004c5ad09ca 0x1ac09780010026 0x15e472e802e801b)) (q (w 0xc00086b50d6e 0x182400d401f825e 0xa4c00f815d024a 0x16c00180010e7e) (w 0x6c65d802e804b 0x435a86b700ee 0x7c01280398006 0x32ec00d402580b6))) (q (q (w 0x5c012403f80ee 0x95200fc05b003e 0xba012c03f1dda 0x4017c6b50d6e) (w 0x132400440438006 0x4c00680390086 0x1ac78c40098002 0xe60d5851a801b)) (q (w 0x4c128800d004a 0x10e09880030002 0xe600180390001 0x3401c803f037d) (w 0x4c0218009000e 0x7c02d81310002 0xfc002801a8013 0x16a002ccbb0212))))) (q (q (q (q (w 0x140008003005e 0x92002c0010026 0x18ac1e188a911a6 0x87c61187c70ace) (w 0x240008013000a 0xc0d58006800b 0x146c00280010026 0x2c7a004c0010006)) (q (w 0x132456880070c7e 0x1409580091976 0x3242ff400580b6 0x3606489428013) (w 0x1400080530005 0x96032801a803f 0x389403e83fb168d 0x1adc0028008805f))) (q (q (w 0x26001800100b6 0x35ea00ac015003d 0x22c24040398f62 0xe41bc82731406) (w 0x234c2b380171652 0xd0435a80c90a36 0x402d86b70012 0x540e8801f0006)) (q (w 0xbc4924005800a 0xde45d58087120e 0x5c0068b290072 0x146c469856702aa) (w 0x9c24083df0192 0x540e88005017e 0x1adc0048341003e 0x6001800100b6)))) (q (q (q (w 0x2684267843b0035 0x1609881268007 0x2600083a90f09 0xea420a873b0621) (w 0x22006c0010216 0x4085860714f2 0x5600081b68013 0x19420282190909)) (q (w 0x12c2de80150036 0x1f040ff81070b92 0x9943e7401f8002 0x922013c37f06f6) (w 0xbe00080e301f6 0x1600081070009 0x36a01cc61b1685 0x1ca43e9403f94c6))) (q (q (w 0xf941bb84651096 0x1e44ea404383f6 0x199439040498002 0xa2418683051ae6) (w 0x155446984c51bea 0x4124404b8df2 0x16e00082d080a3 0x42a030c0010621)) (q (w 0x408140658002 0x1ce00080e280df 0xd4203bc001069d 0x41cb40898002) (w 0x23600083fc8117 0x2bfa047c0010761 0x458a40938002 0x25e00083ba812b)))))) (q (q (q (q (q (w 0xfca04cc00107d9 0x41fa40a18002 0x29e00083f88147 0x1022054c001080d) (w 0x421440ab8002 0x2c60008228815f 0x137205ac0010981 0x436e40b78002)) (q (w 0x2f600084128177 0x160205fc0010a2d 0x42c640c18002 0x316000859a8187) (w 0x172a063c0010b7d 0x436b40cb8002 0x34e00085e6819b 0x1e1a03cc00100f1))) (q (q (w 0x42e640d58002 0x366000880081af 0x217a06dc001152d 0x443b40dd8002) (w 0x38e00087d481bf 0x235a072c001020d 0x41e440e78002 0x3ae00088ce81d3)) (q (w 0xc2076c0010e55 0x43a040318002 0x3c6000822e81df 0x204207bc00111fd) (w 0x445b40f98002 0x3f6000837081f7 0xe52036c00100d9 0x415140ff8002)))) (q (q (q (w 0x416000836c8207 0x93a083c001096d 0x40ab41098002 0x43600082168217) (w 0x13da088c001052d 0x401941138002 0x45600083648067 0xdba08bc0010369)) (q (w 0x40cf411b8002 0x47e000814a823b 0x10fa091c0010b49 0x418341258002) (w 0x4ae000830e824f 0xcba096c0010629 0xb8c01240018002 0x3412012c10102b2))) (q (q (w 0x1fd400d41019596 0x4c64d188050b7a 0x4c2099c08905a9 0xd8c50441358416) (w 0x15e438a88e900fe 0x2c6400480f10e6e 0x181c03280d3001a 0xb1405640f18192)) (q (w 0x2aec111828b0a22 0x3ba035cea500d6 0x60416483c704ba 0x3be06485330186) (w 0x4bc22c854100d5 0x18242a880ef0036 0x11c035c00101ca 0x11a077c5330be2))))) (q (q (q (q (w 0x3be077853301e6 0x3cbc51b82210b69 0xf54477885308d2 0x186c01c8a5307c6) (w 0x1d543c481f51a2a 0x4de7978948825f 0x744f0412f825e 0x4bc2e8401d8192)) (q (w 0x28c200ec01d026e 0x32400e8a230a32 0x237429a8b5e803b 0x1f2400e86f9099e) (w 0x1e24303854d0062 0x14cc2eb81050132 0x182400140998192 0x17c4082857900d6))) (q (q (w 0x3762035c533008e 0xc4201801d0b86 0x4142eb809900d6 0x1ae2bc80e50a66) (w 0x153204cc1a102c1 0xfba079c53301e6 0xe430486691ed6 0x381c487412f8eaa)) (q (w 0x14cc2eb812f126e 0x100c78e85c30186 0x14cc072857908ba 0x3b40748098825f) (w 0x3cc00e89a10006 0x175c07285790a9a 0x19a47b5401d8a66 0x239c533811f0c12)))) (q (q (q (w 0x4ac49c80c314ca 0x100c0978f1d0b86 0x15e40188755003a 0x88a00ec53301ca) (w 0x58429a871f0672 0x3a446e808b0efa 0x1be4267812d01da 0x11c07789a10006)) (q (w 0x394299801d1e2a 0x3a001c06b0af2 0x158c083801d9d96 0xf4404a844d1412) (w 0xe435b86b11242 0x3943aa874306ee 0xe606481f5140e 0x3fdc02780df1b31))) (q (q (w 0x15ac06783d1057e 0x88c04e8c41067a 0x58408e810f19b2 0x254040844d02ba) (w 0xe401880f100a6 0x234421280e503ea 0x26fc4ea807f127e 0xe00587890006)) (q (w 0x252000c001000d 0x32403f8a070a32 0x4242598036800f 0x7fc10385bd0136) (w 0x1134098815d023a 0x1464005c0e50102 0x403f8a07000e 0x6a001c0030192)))))))) (q (q (q (q (q (w 0x142003c0df0176 0xa01bc06f0212 0x24fa002c789000a 0x127407140398016) (w 0x146407e80e50246 0x1a027c0c9140e 0xe3c13a827b014e 0xe8403b811b0896)) (q (w 0x140278a0e800f 0x4140c440038006 0xcec3df8114800b 0xcc00d404f811a) (w 0x1e4001403381be 0x9a43644003819a 0x5046f0805880a7 0x140478fcf0af6))) (q (q (w 0x6a02cc0e50b22 0x23c7e780f5098e 0x1ae22685310a9e 0x88c019833d0159) (w 0x4740b085510206 0x20422680470be2 0x3e4072837500b2 0x2c001840d020a)) (q (w 0x3a005c031020a 0x378427280339c3e 0x158c0648081089a 0x178c15c406f81ca) (w 0x372037c06f1252 0x47405382d50112 0x4cc05b408980ea 0x20403ac075023a)))) (q (q (q (w 0x3b1c03789e08117 0x1e243b787c90006 0x1034018400b8016 0x1584003800480df) (w 0x24c4e580d50246 0x2c001803100de 0x9d419384a4800f 0x270c037c077016e)) (q (w 0x3bd2046c0c9020a 0x23449240958b62 0x16c430a8d2f012a 0x2712046c0c90eaa) (w 0x1292045c1050116 0x25613a8327020a 0x1be082806f0115 0x1dc13e80a30711))) (q (q (w 0x1bc045c919124e 0x1854697876f01ca 0x23408287550b62 0x2042d5811080df) (w 0x1be03789b90246 0xf1c1c780c70661 0x25416a80b701b2 0x48c08980a10ac2)) (q (w 0x23603b810501ca 0xc003806f1396 0x2fea003c2570016 0xdfc5c5859712d2) (w 0x197a005c269084a 0x24a42f0850903f6 0x8dc11d800d0db2 0x13cc253868d1b16))))) (q (q (q (q (w 0x26645a684bd1212 0x225442588ef1a92 0x210453188431156 0x1bbc44e800b107e) (w 0x19f435980531eee 0x1034513861504d2 0x972005c0c9084a 0x40c1448061058a)) (q (w 0x1b8c12e40619ef6 0x32477f8009001a 0x15ec255801c8013 0x36047858f0e6e) (w 0x154439c8e1900c1 0x11c6fa84c51d96 0x28c400ec0c9001a 0x1034049800b00c3))) (q (q (w 0x2262005c3750006 0x2acc32e872917d2 0x1bc437783e10906 0x1acc0298df11eba) (w 0x1840fd842504d2 0x289c51b80091252 0x185400580c906ea 0x26001840d0126)) (q (w 0x1df4111832d0615 0x2fc5878129008e 0x4442c780a91fae 0x29c06a80fd00ee) (w 0x3ac01480350226 0x3f407580a104ba 0x24c00489cb00ee 0x514018840d13c2)))) (q (q (q (w 0x260648003000e 0x2e4f0840d13c5 0x98c1348df51461 0x210c0ac810f06fe) (w 0x2424477821100fa 0x18546dc825b084a 0x2e4c0d0806c8053 0x3ac050825d008f)) (q (w 0x272c03b80fd0226 0x158c3a9800f0052 0x442014c0c90126 0x3a444a489cb0252) (w 0x24a42f183e5199e 0xa600185b10052 0x43c4a480150049 0x24244e487e10422))) (w 0x24a40498db9084a 0x963aa86151a5e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1761439),(1,15033426006),(2,67706930159798051350413352),(3,1008911878170877992),(4,9150593972438108700769),(5,1116998269026361408),(6,15503949972),(7,14631420108),(8,1035945575999717572),(9,17114521721),(10,716158662482231443),(11,1220742),(12,9445881510652963987496),(13,9798992004),(14,1139537711532769321),(15,140198404137105),(16,819724409534857270),(17,1035897191648772182),(18,41208644044873336997160082669606199337),(19,1000349247404596392922376904726),(20,614085964017483033591683751977),(21,15101001885),(22,17047003262),(23,12349374611),(24,2064508),(25,77380550641289992563425479),(27,101167016222760),(28,963871481098731550),(29,1008875593884500054),(30,963870384137904182),(31,124825649627337668176429078),(32,117656200593472),(33,37782510824075525693423645),(34,38388006850631809420754975),(35,103916198142085),(36,14362001472),(37,8523409193479899103273),(38,1026889992394014806),(39,139101174480936),(40,101167016476820),(43,1040455768871067688),(44,41210611673835262474428303550341373992),(45,103366442500244),(46,702630819223224348),(49,16710926432),(50,1286293),(51,123705729720468),(52,1040411787466358824),(53,14765654056),(56,140203236384934),(57,1466515),(58,1040432679529545768),(59,1499315),(60,193),(61,140204645818590),(63,14362280022),(64,1122344),(65,15503990824),(66,1187973),(67,38388006850631809420746781),(68,1139537711666888744),(69,5111642644711650285873031572422684),(70,12886401064),(71,1802450),(72,337597497026043517121268594926232180858897),(73,16644219000),(75,17114259615),(80,101167016550548),(81,76169411045734638318485652),(82,9150305718973622272120),(84,101167016444037),(85,124806919127188),(87,963868737152409734),(88,9408969986663806894228),(90,17114833069),(92,1843415),(94,140204712665279),(96,887312493034242182),(98,1026921882056835220),(100,229),(101,120960373547142),(102,249),(104,1148554259925229688),(105,17181941917),(107,140204712902815),(109,17046872190),(112,139646433239129),(114,149),(115,116010826104980),(117,1499300),(122,14161658060),(123,1843405),(124,16980050077),(125,1843419),(126,1515703),(127,102815344337044),(128,38388006850630159817818143),(130,1515560),(132,11074052136),(133,12281454625),(134,1802423),(137,1540279),(139,15100780584),(144,6789122482486803333160),(146,15301640256),(147,140204713033943),(154,15101001887),(162,67),(184,12618185509090487885846),(205,11806208975237504294929),(225,140203235794984),(232,1835104),(241,16980385951),(278,1148556458747240655),(282,114859759342613973703311405),(294,1148540514352070815),(299,2039848),(302,1026915284114505769),(324,819750800901324841),(338,91820295004200),(342,12953354280),(344,1720453),(350,828759099600601128),(353,1769972931565568044),(362,12483674284),(383,9335065928873150455894),(410,140204712927380),(412,12483698833),(414,11879456808),(421,4611978784842451255318),(422,1396163716931960851),(464,12416639016),(466,140754602959008),(469,1139537163924217957),(476,16711622696),(480,38388006873149807222194205),(492,1711436584052023325),(503,828760196360183869),(507,9799016488),(513,9298167939327006572692),(518,16979533911),(555,123707272642614),(580,1148557009845149816),(590,100615448461398),(604,76171108312835801694470319),(619,1035945575865442438),(629,15503433861),(632,106389051217826614836723729),(637,13208364209366676987945),(652,8120999977),(654,38387896201692564689485856),(678,14832746653),(679,13960265768),(689,14698127508),(705,1017935026518900883),(707,544991086759305257),(734,10671546500),(759,779210707002597512),(767,1139536064412590180),(772,1761413),(791,120957017776276),(803,8265145769249180598430),(816,12728730841903350251586),(823,9482639885311252005000),(832,15436906723),(849,140752589652113),(890,1648386740299874350),(932,66527232196649),(937,1679517),(980,15237582609869884022815),(983,1026940575633997924),(1003,1823994134176776196),(1008,572005537026596895),(1028,3514655),(1031,1135030266232430748),(1057,3547447),(1073,11843381700307326525471),(1075,314474552489432276835808804896),(1080,3318105),(1084,3514711),(1098,3514721),(1104,13154549853),(1161,140202431144134),(1182,83021986971678),(1197,262470492037476332793191841836),(1245,14765711517),(1268,11437373174605322534943),(1278,140754602811568),(1293,932341890627657873),(1318,8265105220903373578304),(1331,3416445),(1372,17114833145),(1445,37782916774043986040168465),(1459,140203236532439),(1486,1679496),(1514,8486529181490973843486),(1518,833265998501306502),(1520,37783433354935644885319712),(1525,37782658519626953905217568),(1536,11437373174605322436639),(1540,2072825),(1543,38388006873161902185701407),(1544,38388006873149807557795872),(1578,19647332212727234408218646),(1585,2040001),(1644,963870386419851397),(1650,11806479192864413949969),(1659,14093884498192089227295),(1664,14905446628856175190060),(1731,1013411083510341780),(1735,17114833101),(1744,1148555359436914878),(1745,140203236311206),(1760,1148554258850832504),(1776,136354073288824),(1777,1116980128896811128),(1786,15503843494),(1788,2089209),(1792,9150598493085333971064),(1794,101165808459912),(1796,309514328670826706480123846678),(1797,9408956492908697215096),(1805,255035295425001063863829135382),(1836,9408956494009484279928),(1852,17114800312),(1863,515044718053547153251739172996),(1877,2040033),(1884,8121016421),(1890,87421241950353),(1891,8120967255),(1893,15503999183),(1943,8121016361),(1947,17114521807),(1981,13960265863),(2008,1139547059999326328),(2023,1802387),(2056,8486529200182671515712)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2724523 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x97443380351141 0x3f407580a107de 0x944e580770216 0xc01487450126) (w 0x29343a440258192 0x164401289d913c2 0x3240048003000e 0x1e050825c8007)) (q (w 0x272a001c0cd0005 0x1e40014009807a 0x289c2ff8a288007 0xc0e840258192) (w 0x281c014c0b90007 0x18c01240358192 0xc32880350b22 0x14e090815a807b))) (q (q (w 0xf9404389430416 0x494082802b124a 0x18606480e50006 0x98c6fa80f7001d) (w 0x1b600180fb0202 0x3dc317804b0f5d 0x32410580fb01ca 0x3cbc511806d1286)) (q (w 0x1840928375084a 0x32401e80350006 0x361c02289428097 0x1dc08580fd07de) (w 0x49401e804b1386 0x32401a800301ca 0xf60328066806b 0x289c001865100c5)))) (q (q (q (w 0xbfa01ac0c9006a 0x2e449040458172 0x188c33085b28097 0x14742f285dd0d82) (w 0x7b43a28c1117c2 0x514328804b07ca 0xc08b8755084a 0x41405c80388097)) (q (w 0x114018804b0006 0xd428c800306ea 0x127407280c48073 0x115c03b83a1006e) (w 0xe428c80c90006 0xa403f4037806a 0xa40244037806e 0x13140074029806e))) (q (q (w 0x82c0728052806f 0x153c07b80368073 0x32407d8bd50ace 0x175c0068926806f) (w 0xd0c1f78c0f010e 0x33dc477884313d2 0x10340728031006e 0x21a022c003022e)) (q (w 0xc4045804987ca 0x117c20680e5006e 0x4d40228003022e 0x20c80840378006) (w 0x1d0c3588079006e 0xa401a8003020a 0x159c03540378192 0x12401840458bf2))))) (q (q (q (q (w 0xe44948949008a 0x278408280030056 0xde014803700f2 0xf9402d80651251) (w 0x146401b403987a2 0x3f409a4035806a 0x66c43189ca8093 0x2524484810d0856)) (q (w 0x1ef42fc81e30d46 0x12e03c89e10006 0x8d401388710b6d 0x23bc42588d51086) (w 0x33dc3d487e10232 0x1d5401480030ca2 0x286c4844027884a 0xf941e080910632))) (q (q (w 0x380400789290bae 0x278407b803d0c5e 0x3ec072875500f2 0x9c4a480030416) (w 0xdc0258031146e 0xd403c89e10052 0x24a2013c0351396 0xac01c8949010e)) (q (w 0x1e44f080030092 0xc401380fd00ee 0xd401b80290096 0x3240038050804f) (w 0xc7558026800f 0x9e019854e8007 0x394040866f00d5 0x3ec07b80270ace)))) (q (q (q (w 0x2782013c0c90ace 0x12ac008402980f2 0x3b1c0138a148023 0x324082804d081a) (w 0xae0648a270006 0xce08280811c09 0xc03f84891489 0xde0158eb9006b)) (q (w 0x15ac4fe8fb100d5 0x2040b08223067a 0x291402280f90f4e 0xdc20681050126) (w 0xde001803108be 0x23c2c784ab01e9 0x3a3a01cc0931f62 0x190c126403d8166))) (q (q (w 0x284c024c0d71b1e 0xac2000c0030002 0x24f4025c10901ce 0x146072808102ba) (w 0x291406b8d8f1c15 0x12c6f140538006 0x24c082808102ba 0x420680528097)) (q (w 0xaa000c031006e 0x15344dd402b9d72 0x100c0398582806f 0x14e00b801b0b12) (w 0x15e479b80371b82 0x283c3b780b90c12 0x1a643408003148a 0x16e064802b0002)))))) (q (q (q (q (q (w 0x139c0d084c70181 0x3c2a8806b0a9e 0x1d4c01980810ac6 0x742019c065020a) (w 0x15426b4061804e 0x15ac40782bd0a9e 0x5742c88059067a 0x20407281610446)) (q (w 0x117c328804b020a 0xcc02d876f0d32 0x1dbc030802b0002 0x232000c001020a) (w 0x6000802b88be 0xac40ae80570035 0x39c05581050102 0x28d401680db005e))) (q (q (w 0x6e00181050002 0x8c08280810111 0xea011c0030002 0xcc02e8e09004e) (w 0x5740b0810f03d2 0x39402880810846 0x41401180031422 0x6e00d8013137e)) (q (w 0x368c6fa854d0195 0xce76381d08047 0x15f401782a50045 0xc03a81c300d2) (w 0x41420680268047 0xda00dc01b0066 0x2914507802f9e6e 0x100a019c0030036)))) (q (q (q (w 0x13246e08913002e 0x15e452286f7024e 0x283c5b380330006 0x400d8a31148a) (w 0x28c6d040178006 0x2244078647015e 0x70c00680050162 0x291402580230102)) (q (w 0x164400180e5020a 0x117c00d80011462 0x9a000c0170ca2 0x450e8105008a) (w 0x612b802b0036 0x44f2802d0559 0x3b1c02040058006 0xc00080050026))) (q (q (w 0x13a006c0010052 0xfdc5ce4017817a 0x189c333800f1f9e 0x1ec403d83a50c62) (w 0x3403c800113ae 0x140098041081a 0x4200dc0030002 0x1ec2b38e590c62)) (q (w 0x44f080170172 0x28743d98019000a 0x14000801b13c2 0x39e44f24005801a) (w 0xc00080050772 0x463180048003 0x3343a28a448003 0x160018a2101c2))))) (q (q (q (q (w 0x302451380130049 0x34a006c0c90062 0x4c01a40118f4e 0xeac50740138b22) (w 0x5c474740178d32 0x1f420680390aa2 0x21e448481b9013e 0x210418c83211012)) (q (w 0x300408c86171c36 0x363c0fd89490846 0x2c49480b50092 0x1e41348017081a) (w 0x4018801303a2 0x5e072801c8017 0x28c200cc0011412 0x2c00c840d002e))) (q (q (w 0x3401880110026 0xc2005c001000a 0x2c004400d9572 0xc4002800d0026) (w 0x289c763804c8013 0x283a005c0030192 0x36000802f0a32 0xd34120805f0fad)) (q (w 0x205c421829b053e 0x1bd427d803f115e 0x2fac68082c31176 0x25240ff862f0bae) (w 0x31541a584210846 0x28dc13486b300ca 0x4600180010642 0x25240ff80150149)))) (q (q (q (w 0x4e032810f0232 0xf2008c1fd0021 0x97407f82d50672 0x7c2f7815919b2) (w 0x44484821100fa 0x378400785250026 0x3b1c01485630ea6 0x340178065028a)) (q (w 0x4606480010016 0x12e2009c5870001 0x3dec003828917ba 0x3b2c03884c50e72) (w 0x1bdc6f0800f09d6 0x4c51885630ea6 0x2c3b7800d0022 0x3600080c900ca))) (q (q (w 0x14a008c5190001 0x15e46e086090d02 0x1dbc0088a0f01a2 0x32400281d10016) (w 0x3b1404285bc8023 0x108413280428027 0x184c27840158002 0xf643ba875712b6)) (q (w 0x2d2c53388950da6 0x3394190884d10a2 0x178c0fd8beb07ca 0x46470440178002) (w 0x252200cc1fb0846 0x5c48480190026 0x28dc0148929002a 0x2c0a280e51d8e))))))) (q (q (w 0x24006801103a2 0x82004c1d1000a 0x74400489cb1d8e 0x260028df90006) (w 0x2a402380850445 0x1e40038113012e 0x3f403b800501ca 0x2912002c0010012)) (q (w 0xc51580cd0a32 0x8b2000c0c90002 0x3ec07b800f066a 0x324000800501ca) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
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
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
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
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  intro h28 h36 h42 h56 h58 h59 h64 h76 h100 h106 h108 h116 h120 h122 h123 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2724523 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3456,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z805,Z4101,Z805,Z805⟩,Z1541,Z2371⟩,⟨⟨(R u100 (R u76 Z187 76) 100),Z3727,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,Z979,Z1645,Z2537⟩,⟨⟨(R u106 (R u76 Z498 76) 106),Z3905,(R u106 (R u76 Z498 76) 106),(R u106 (R u76 Z498 76) 106)⟩,(R u21 Z1144 21),(R u101 (R Z1904 u69 69) 101),(R u120 Z2842 120)⟩,⟨⟨(R Z668 u69 69),Z4015,(R Z668 u69 69),(R Z668 u69 69)⟩,(R Z1367 u59 59),(R u121 Z2106 121),(R Z3206 u122 122)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3517,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z823,Z4140,Z823,Z823⟩,Z1558,Z2401⟩,⟨⟨Z305,Z3780,Z305,Z305⟩,Z1016,(R u101 (R u65 Z1698 65) 101),(R Z2618 u59 59)⟩,⟨⟨(R u76 Z539 76),Z3951,(R u76 Z539 76),(R u76 Z539 76)⟩,Z1199,(R u101 Z1940 101),(R u120 (R Z2910 u116 116) 120)⟩,⟨⟨Z713,Z4034,Z713,Z713⟩,(R u76 Z1428 76),(R Z2195 u59 59),(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3578,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z899,Z4161,Z899,Z899⟩,Z1585,Z2427⟩,⟨⟨(R Z352 u69 69),Z3825,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u21 Z1044 21),(R Z1787 u36 36),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z564,Z3972,Z564,Z564⟩,Z1229,(R u101 Z1999 101),(R (R (R (R Z3073 u58 58) u59 59) u64 64) u188 188)⟩,⟨⟨Z755,Z4056,Z755,Z755⟩,Z1470,Z2299,Z3306⟩⟩,⟨⟨⟨Z153,Z3642,Z153,Z153⟩,Z934,(R Z1627 u28 28),(R Z2460 u64 64)⟩,⟨⟨(R u65 Z443 65),Z3879,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1103 85),(R (R u100 Z1866 100) u108 108),(R u120 Z2793 120)⟩,⟨⟨(R (R u76 Z617 76) u108 108),Z3991,(R (R u76 Z617 76) u108 108),(R (R u76 Z617 76) u108 108)⟩,(R (R Z1312 u28 28) u58 58),(R u120 Z2051 120),(R u121 Z3132 121)⟩,⟨⟨Z773,Z4076,Z773,Z773⟩,Z1514,Z2344,Z3333⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3465,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u76 Z809 76),Z4126,(R u76 Z809 76),(R u76 Z809 76)⟩,Z1545,Z2375⟩,⟨⟨Z284,Z3739,Z284,Z284⟩,Z983,Z1650,(R Z2563 u58 58)⟩,⟨⟨(R u106 Z503 106),Z3915,(R u106 Z503 106),(R u106 Z503 106)⟩,(R u85 Z1159 85),(R u37 Z1908 37),Z2858⟩,⟨⟨Z672,Z4019,Z672,Z672⟩,(R Z1389 u123 123),(R (R (R u106 Z2166 106) u108 108) u122 122),Z3211⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3525,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u21 (R u1 Z842 1) 21),Z4146,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1562,Z2412⟩,⟨⟨(R Z323 u5 5),Z3787,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1021,(R (R Z1734 u36 36) u42 42),(R (R Z2642 u116 116) u123 123)⟩,⟨⟨(R u76 Z544 76),Z3958,(R u76 Z544 76),(R u76 Z544 76)⟩,Z1216,(R u37 Z1961 37),(R u57 Z2925 57)⟩,⟨⟨Z721,Z4040,Z721,Z721⟩,(R u76 Z1432 76),(R (R Z2219 u108 108) u123 123),Z3293⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3613,(R u65 Z116 65),(R u65 Z116 65)⟩,Z920,Z1589,Z2431⟩,⟨⟨Z399,Z3840,Z399,Z399⟩,(R u85 Z1062 85),(R u100 Z1799 100),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u76 Z596 76),Z3978,(R u76 Z596 76),(R u76 Z596 76)⟩,(R u57 Z1245 57),Z2020,(R (R (R (R Z3077 u28 28) u59 59) u64 64) u188 188)⟩,⟨⟨Z760,Z4060,Z760,Z760⟩,(R u85 Z1482 85),(R u101 Z2311 101),Z3313⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3668,(R u76 Z175 76),(R u76 Z175 76)⟩,Z945,(R (R Z1631 u28 28) u64 64),Z2470⟩,⟨⟨Z455,Z3883,Z455,Z455⟩,(R u85 Z1107 85),(R u37 Z1875 37),Z2797⟩,⟨⟨Z622,Z3999,Z622,Z622⟩,Z1331,(R u100 Z2055 100),(R u121 Z3144 121)⟩,⟨⟨Z777,Z4084,Z777,Z777⟩,Z1518,(R Z2354 u42 42),Z3351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3491,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u76 Z814 76),Z4131,(R u76 Z814 76),(R u76 Z814 76)⟩,Z1549,Z2385⟩,⟨⟨Z288,Z3758,Z288,Z288⟩,Z988,Z1657,(R (R Z2588 u116 116) u122 122)⟩,⟨⟨Z524,Z3941,Z524,Z524⟩,(R u85 Z1169 85),(R u101 Z1932 101),(R u120 Z2893 120)⟩,⟨⟨Z681,Z4025,Z681,Z681⟩,(R Z1393 u123 123),Z2170,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3566,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u85 (R u65 Z868 65) 85),Z4151,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1569,Z2416⟩,⟨⟨Z335,Z3793,Z335,Z335⟩,Z1029,(R u106 (R u100 Z1752 100) 106),Z2649⟩,⟨⟨(R u76 Z548 76),Z3962,(R u76 Z548 76),(R u76 Z548 76)⟩,Z1220,(R u37 Z1974 37),(R u121 Z2939 121)⟩,⟨⟨Z736,Z4045,Z736,Z736⟩,(R u76 Z1436 76),Z2229,(R u120 Z3298 120)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3618,(R u65 Z126 65),(R u65 Z126 65)⟩,Z924,Z1596,Z2435⟩,⟨⟨Z403,Z3866,Z403,Z403⟩,(R u85 Z1068 85),Z1809,Z2753⟩,⟨⟨(R u76 Z603 76),Z3982,(R u76 Z603 76),(R u76 Z603 76)⟩,(R u121 Z1268 121),(R u120 (R u100 Z2043 100) 120),(R (R (R Z3104 u108 108) u116 116) u122 122)⟩,⟨⟨Z764,Z4065,Z764,Z764⟩,Z1500,(R u101 Z2320 101),Z3321⟩⟩,⟨⟨⟨Z179,Z3701,Z179,Z179⟩,Z957,Z1635,(R Z2482 u108 108)⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z3896,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,(R u85 Z1111 85),(R u101 Z1890 101),Z2824⟩,⟨⟨Z647,Z4003,Z647,Z647⟩,(R Z1339 u122 122),(R u57 Z2076 57),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z785,Z4088,Z785,Z785⟩,Z1530,(R u106 Z2361 106),Z3413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3509,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z819,Z4135,Z819,Z819⟩,Z1553,Z2390⟩,⟨⟨(R Z296 u69 69),Z3764,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1010 u28 28),(R u37 (R u1 Z1672 1) 37),Z2594⟩,⟨⟨Z531,Z3945,Z531,Z531⟩,Z1182,(R u101 Z1936 101),(R u120 (R Z2906 u116 116) 120)⟩,⟨⟨Z695,Z4029,Z695,Z695⟩,Z1424,Z2185,Z3257⟩⟩,⟨⟨⟨Z88,Z3572,Z88,Z88⟩,⟨Z894,Z4157,Z894,Z894⟩,Z1580,Z2421⟩,⟨⟨(R Z347 u69 69),Z3818,(R Z347 u69 69),(R Z347 u69 69)⟩,(R Z1038 u116 116),(R u106 Z1756 106),(R (R Z2668 u36 36) u56 56)⟩,⟨⟨Z555,Z3966,Z555,Z555⟩,(R u120 Z1224 120),(R u101 Z1995 101),(R u121 Z2943 121)⟩,⟨⟨Z749,Z4050,Z749,Z749⟩,(R u76 Z1440 76),Z2276,Z3302⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3635,(R u65 Z130 65),(R u65 Z130 65)⟩,Z930,Z1601,Z2448⟩,⟨⟨(R u1 Z408 1),Z3875,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1078 21),(R u100 Z1845 100),(R Z2777 u56 56)⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z3986,(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,(R u121 Z1280 121),(R u120 Z2047 120),(R u57 Z3112 57)⟩,⟨⟨Z769,Z4071,Z769,Z769⟩,Z1510,Z2332,Z3326⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3722,(R u100 Z183 100),(R u100 Z183 100)⟩,Z969,Z1640,(R Z2487 u108 108)⟩,⟨⟨(R u106 Z492 106),Z3900,(R u106 Z492 106),(R u106 Z492 106)⟩,(R u21 Z1131 21),(R u101 Z1895 101),(R u120 Z2838 120)⟩,⟨⟨Z657,Z4011,Z657,Z657⟩,(R (R Z1363 u28 28) u59 59),(R u121 (R u106 Z2093 106) 121),Z3198⟩,⟨⟨Z792,Z4097,Z792,Z792⟩,Z1537,(R u106 Z2367 106),Z3428⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3458,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z806,Z4102,Z806,Z806⟩,Z1542,(R u106 Z2372 106)⟩,⟨⟨Z247,Z3729,Z247,Z247⟩,Z980,Z1646,Z2541⟩,⟨⟨(R u76 Z499 76),Z3908,(R u76 Z499 76),(R u76 Z499 76)⟩,(R u21 Z1145 21),Z1905,Z2849⟩,⟨⟨(R Z669 u69 69),Z4016,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1372,(R u121 Z2109 121),(R Z3207 u122 122)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3519,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z827,Z4141,Z827,Z827⟩,Z1559,Z2402⟩,⟨⟨Z308,Z3783,Z308,Z308⟩,Z1017,(R u101 (R u65 Z1703 65) 101),(R Z2620 u59 59)⟩,⟨⟨(R u76 Z541 76),Z3952,(R u76 Z541 76),(R u76 Z541 76)⟩,(R Z1206 u56 56),(R u101 Z1941 101),(R u120 (R Z2911 u116 116) 120)⟩,⟨⟨Z718,Z4035,Z718,Z718⟩,Z1429,(R Z2196 u59 59),(R Z3263 u123 123)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3579,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z901,Z4165,Z901,Z901⟩,Z1586,Z2428⟩,⟨⟨Z366,Z3830,Z366,Z366⟩,(R u21 (R Z1059 u5 5) 21),(R u100 Z1796 100),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u76 Z592 76),Z3973,(R u76 Z592 76),(R u76 Z592 76)⟩,Z1235,(R u101 Z2000 101),(R (R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64) u188 188)⟩,⟨⟨Z756,Z4057,Z756,Z756⟩,(R u85 Z1475 85),(R u101 Z2304 101),(R u120 Z3307 120)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3661,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,Z936,(R (R Z1628 u28 28) u64 64),(R Z2461 u64 64)⟩,⟨⟨(R u65 Z446 65),Z3880,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u85 Z1104 85),(R (R (R u100 Z1868 100) u108 108) u116 116),(R u120 Z2794 120)⟩,⟨⟨Z618,Z3992,Z618,Z618⟩,(R Z1313 u58 58),Z2052,(R u121 Z3137 121)⟩,⟨⟨Z774,Z4077,Z774,Z774⟩,Z1515,Z2345,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3467,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u76 Z810 76),Z4127,(R u76 Z810 76),(R u76 Z810 76)⟩,Z1546,Z2379⟩,⟨⟨Z285,Z3742,Z285,Z285⟩,Z984,Z1654,Z2564⟩,⟨⟨(R u106 Z504 106),Z3916,(R u106 Z504 106),(R u106 Z504 106)⟩,(R u85 Z1166 85),(R u37 Z1909 37),(R u120 Z2887 120)⟩,⟨⟨Z675,Z4020,Z675,Z675⟩,(R Z1390 u123 123),(R (R (R u106 Z2167 106) u108 108) u122 122),(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3545,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u21 (R u1 Z847 1) 21),Z4147,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1563,Z2413⟩,⟨⟨Z331,Z3789,Z331,Z331⟩,Z1023,(R u106 (R u100 Z1749 100) 106),(R (R Z2644 u116 116) u123 123)⟩,⟨⟨(R u76 Z545 76),Z3959,(R u76 Z545 76),(R u76 Z545 76)⟩,(R u120 Z1217 120),(R u37 Z1969 37),(R u57 Z2927 57)⟩,⟨⟨Z722,Z4041,Z722,Z722⟩,Z1433,(R (R Z2220 u108 108) u123 123),Z3294⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3614,(R u65 Z117 65),(R u65 Z117 65)⟩,Z921,Z1591,Z2432⟩,⟨⟨Z400,Z3841,Z400,Z400⟩,(R u85 Z1064 85),(R u100 Z1800 100),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u76 Z597 76),Z3979,(R u76 Z597 76),(R u76 Z597 76)⟩,(R u57 Z1248 57),Z2026,(R (R (R (R Z3099 u108 108) u116 116) u122 122) u123 123)⟩,⟨⟨Z761,Z4062,Z761,Z761⟩,(R u85 Z1487 85),(R u101 Z2313 101),Z3317⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z3670,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,Z946,(R (R Z1632 u28 28) u64 64),Z2475⟩,⟨⟨Z459,Z3884,Z459,Z459⟩,(R u85 Z1108 85),(R u37 Z1879 37),Z2804⟩,⟨⟨(R Z643 u5 5),Z4000,(R Z643 u5 5),(R Z643 u5 5)⟩,(R Z1336 u122 122),(R u120 (R u100 Z2056 100) 120),(R u121 Z3150 121)⟩,⟨⟨Z779,Z4085,Z779,Z779⟩,Z1519,(R u106 Z2356 106),Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3500,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u76 Z815 76),Z4132,(R u76 Z815 76),(R u76 Z815 76)⟩,Z1550,Z2387⟩,⟨⟨Z289,Z3759,Z289,Z289⟩,Z989,Z1658,(R (R Z2589 u116 116) u122 122)⟩,⟨⟨Z528,Z3942,Z528,Z528⟩,(R u85 Z1170 85),(R u101 Z1933 101),(R u120 Z2894 120)⟩,⟨⟨Z684,Z4026,Z684,Z684⟩,Z1421,Z2174,(R Z3237 u59 59)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3568,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u85 (R u65 Z873 65) 85),Z4152,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1571,Z2417⟩,⟨⟨Z336,Z3797,Z336,Z336⟩,Z1032,(R u106 (R u100 Z1753 100) 106),Z2651⟩,⟨⟨Z550,Z3963,Z550,Z550⟩,(R u120 Z1221 120),(R u101 Z1985 101),(R u121 Z2940 121)⟩,⟨⟨Z746,Z4047,Z746,Z746⟩,(R u76 Z1437 76),(R (R (R Z2245 u12 12) u36 36) u42 42),(R u120 Z3299 120)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3619,(R u65 Z127 65),(R u65 Z127 65)⟩,Z925,Z1597,Z2436⟩,⟨⟨Z404,Z3868,Z404,Z404⟩,(R u85 Z1069 85),Z1810,Z2770⟩,⟨⟨(R u76 Z605 76),Z3983,(R u76 Z605 76),(R u76 Z605 76)⟩,(R u121 Z1271 121),(R u100 Z2044 100),Z3105⟩,⟨⟨Z765,Z4066,Z765,Z765⟩,Z1501,(R u101 Z2322 101),Z3322⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3716,(R u100 Z180 100),(R u100 Z180 100)⟩,Z959,Z1637,(R Z2483 u108 108)⟩,⟨⟨(R u76 Z486 76),Z3897,(R u76 Z486 76),(R u76 Z486 76)⟩,(R u85 Z1112 85),(R u101 Z1891 101),(R Z2829 u56 56)⟩,⟨⟨Z648,Z4004,Z648,Z648⟩,(R Z1340 u122 122),(R u57 Z2080 57),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z786,Z4089,Z786,Z786⟩,Z1532,(R u106 Z2362 106),Z3417⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3510,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u76 Z820 76),Z4136,(R u76 Z820 76),(R u76 Z820 76)⟩,Z1554,Z2392⟩,⟨⟨(R Z297 u69 69),Z3775,(R Z297 u69 69),(R Z297 u69 69)⟩,(R Z1011 u28 28),(R u37 (R u1 Z1677 1) 37),Z2601⟩,⟨⟨Z532,Z3946,Z532,Z532⟩,Z1187,(R u101 Z1937 101),(R u120 (R Z2907 u116 116) 120)⟩,⟨⟨Z701,Z4031,Z701,Z701⟩,Z1425,(R Z2191 u59 59),(R Z3258 u123 123)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3574,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z896,Z4158,Z896,Z896⟩,Z1582,Z2424⟩,⟨⟨(R Z348 u69 69),Z3820,(R Z348 u69 69),(R Z348 u69 69)⟩,(R Z1039 u116 116),(R u106 Z1758 106),(R (R Z2672 u36 36) u56 56)⟩,⟨⟨Z556,Z3967,Z556,Z556⟩,(R u120 Z1226 120),(R u101 Z1996 101),(R u121 Z2944 121)⟩,⟨⟨Z751,Z4051,Z751,Z751⟩,Z1442,(R u37 Z2278 37),Z3303⟩⟩,⟨⟨⟨Z139,Z3637,Z139,Z139⟩,Z931,Z1603,(R Z2456 u64 64)⟩,⟨⟨(R u1 Z411 1),Z3876,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u21 Z1080 21),(R u100 Z1848 100),(R u120 Z2790 120)⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z3987,(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,Z1288,(R u100 Z2048 100),(R u57 Z3117 57)⟩,⟨⟨Z770,Z4072,Z770,Z770⟩,Z1511,Z2333,Z3327⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3724,(R u76 Z184 76),(R u76 Z184 76)⟩,Z970,Z1642,Z2488⟩,⟨⟨(R u106 Z495 106),Z3901,(R u106 Z495 106),(R u106 Z495 106)⟩,(R u21 Z1133 21),(R u101 Z1896 101),(R u120 Z2839 120)⟩,⟨⟨Z660,Z4012,Z660,Z660⟩,(R (R Z1364 u28 28) u59 59),(R u121 (R u106 Z2096 106) 121),Z3200⟩,⟨⟨Z793,Z4098,Z793,Z793⟩,Z1538,(R u106 Z2368 106),Z3441⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3460,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z807,Z4124,Z807,Z807⟩,Z1543,(R u106 Z2373 106)⟩,⟨⟨Z262,Z3730,Z262,Z262⟩,Z981,Z1648,Z2554⟩,⟨⟨(R u106 (R u76 Z500 76) 106),Z3909,(R u106 (R u76 Z500 76) 106),(R u106 (R u76 Z500 76) 106)⟩,(R u85 Z1156 85),(R u37 Z1906 37),Z2850⟩,⟨⟨(R Z670 u69 69),Z4017,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1373,(R u106 Z2161 106),(R Z3209 u122 122)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3521,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z830,Z4143,Z830,Z830⟩,Z1560,Z2409⟩,⟨⟨Z309,Z3784,Z309,Z309⟩,Z1018,(R u101 (R u65 Z1704 65) 101),Z2639⟩,⟨⟨(R u76 Z542 76),Z3953,(R u76 Z542 76),(R u76 Z542 76)⟩,Z1213,Z1958,(R u57 Z2923 57)⟩,⟨⟨Z719,Z4036,Z719,Z719⟩,(R u76 Z1430 76),Z2214,Z3291⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3589,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z903,Z4166,Z903,Z903⟩,Z1587,Z2429⟩,⟨⟨Z370,Z3833,Z370,Z370⟩,(R u85 Z1060 85),(R u100 Z1797 100),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u76 Z593 76),Z3974,(R u76 Z593 76),(R u76 Z593 76)⟩,(R u57 Z1239 57),Z2009,(R (R (R (R (R Z3075 u28 28) u58 58) u59 59) u64 64) u188 188)⟩,⟨⟨Z757,Z4058,Z757,Z757⟩,(R u85 Z1478 85),(R u101 Z2307 101),(R u120 Z3308 120)⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3663,(R u76 Z172 76),(R u76 Z172 76)⟩,Z941,(R (R Z1629 u28 28) u64 64),Z2464⟩,⟨⟨(R u65 Z449 65),Z3881,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u85 Z1105 85),(R (R (R u100 Z1869 100) u108 108) u116 116),(R u120 Z2795 120)⟩,⟨⟨Z619,Z3997,Z619,Z619⟩,(R (R Z1314 u28 28) u58 58),(R u120 Z2053 120),(R u121 Z3138 121)⟩,⟨⟨Z775,Z4078,Z775,Z775⟩,Z1516,Z2349,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3488,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z812,Z4128,Z812,Z812⟩,Z1547,Z2382⟩,⟨⟨Z286,Z3745,Z286,Z286⟩,Z985,Z1655,(R Z2565 u58 58)⟩,⟨⟨(R u106 Z505 106),Z3917,(R u106 Z505 106),(R u106 Z505 106)⟩,(R u85 Z1167 85),(R u37 Z1911 37),(R u120 Z2888 120)⟩,⟨⟨Z677,Z4021,Z677,Z677⟩,(R Z1391 u123 123),(R (R u106 Z2168 106) u122 122),(R (R Z3233 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3563,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u21 (R u1 Z849 1) 21),Z4148,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1565,Z2414⟩,⟨⟨Z333,Z3791,Z333,Z333⟩,Z1026,(R u100 Z1750 100),(R (R Z2645 u116 116) u123 123)⟩,⟨⟨(R u76 Z546 76),Z3960,(R u76 Z546 76),(R u76 Z546 76)⟩,(R u120 Z1218 120),(R u37 Z1970 37),(R u57 Z2928 57)⟩,⟨⟨Z723,Z4042,Z723,Z723⟩,(R u76 Z1434 76),(R (R Z2221 u108 108) u123 123),(R u120 Z3295 120)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3615,(R u65 Z118 65),(R u65 Z118 65)⟩,Z922,Z1592,Z2433⟩,⟨⟨Z401,Z3854,Z401,Z401⟩,(R u85 Z1065 85),(R u100 Z1801 100),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u76 Z599 76),Z3980,(R u76 Z599 76),(R u76 Z599 76)⟩,(R u57 Z1251 57),(R (R Z2034 u36 36) u56 56),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨Z762,Z4063,Z762,Z762⟩,(R u85 Z1490 85),(R u101 Z2316 101),Z3318⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3689,(R u100 Z177 100),(R u100 Z177 100)⟩,Z954,Z1633,Z2476⟩,⟨⟨Z465,Z3885,Z465,Z465⟩,(R u85 Z1109 85),(R u37 (R Z1888 u5 5) 37),Z2806⟩,⟨⟨(R Z644 u5 5),Z4001,(R Z644 u5 5),(R Z644 u5 5)⟩,(R Z1337 u122 122),(R u120 Z2057 120),Z3155⟩,⟨⟨Z780,Z4086,Z780,Z780⟩,Z1527,Z2358,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3505,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u76 Z816 76),Z4133,(R u76 Z816 76),(R u76 Z816 76)⟩,Z1551,Z2388⟩,⟨⟨Z293,Z3762,Z293,Z293⟩,Z990,Z1659,(R (R Z2591 u116 116) u122 122)⟩,⟨⟨Z529,Z3943,Z529,Z529⟩,(R u85 Z1171 85),(R u101 Z1934 101),(R u120 Z2899 120)⟩,⟨⟨Z690,Z4027,Z690,Z690⟩,Z1422,Z2177,Z3246⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3569,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4153,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1572,Z2418⟩,⟨⟨Z344,Z3810,Z344,Z344⟩,Z1036,(R u100 Z1754 100),Z2656⟩,⟨⟨Z551,Z3964,Z551,Z551⟩,Z1222,(R u101 Z1986 101),(R u121 Z2941 121)⟩,⟨⟨Z747,Z4048,Z747,Z747⟩,Z1438,(R (R (R Z2247 u12 12) u36 36) u42 42),Z3300⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3620,(R u65 Z128 65),(R u65 Z128 65)⟩,Z927,Z1598,Z2439⟩,⟨⟨Z405,Z3873,Z405,Z405⟩,(R u85 (R Z1075 u69 69) 85),Z1811,Z2771⟩,⟨⟨(R u76 Z608 76),Z3984,(R u76 Z608 76),(R u76 Z608 76)⟩,(R u121 Z1274 121),(R u120 Z2045 120),(R u57 Z3106 57)⟩,⟨⟨Z767,Z4069,Z767,Z767⟩,Z1504,Z2325,Z3323⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3718,(R u76 Z181 76),(R u76 Z181 76)⟩,Z967,Z1638,(R Z2484 u108 108)⟩,⟨⟨(R u76 Z488 76),Z3898,(R u76 Z488 76),(R u76 Z488 76)⟩,Z1128,(R u101 Z1892 101),(R Z2830 u56 56)⟩,⟨⟨Z651,Z4006,Z651,Z651⟩,Z1341,(R u57 Z2083 57),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z787,Z4090,Z787,Z787⟩,Z1533,Z2365,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3512,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u76 Z821 76),Z4138,(R u76 Z821 76),(R u76 Z821 76)⟩,Z1556,Z2394⟩,⟨⟨(R Z298 u69 69),Z3776,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1013 u28 28),(R u37 (R u1 Z1678 1) 37),(R Z2615 u59 59)⟩,⟨⟨(R Z533 u12 12),Z3947,(R Z533 u12 12),(R Z533 u12 12)⟩,Z1193,(R u101 Z1938 101),(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨Z704,Z4032,Z704,Z704⟩,(R u76 Z1426 76),(R Z2193 u59 59),(R Z3259 u123 123)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3575,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z897,Z4159,Z897,Z897⟩,Z1583,Z2425⟩,⟨⟨(R Z349 u69 69),Z3821,(R Z349 u69 69),(R Z349 u69 69)⟩,(R Z1040 u116 116),Z1765,(R (R Z2673 u36 36) u56 56)⟩,⟨⟨Z557,Z3968,Z557,Z557⟩,(R u120 Z1227 120),(R u101 Z1997 101),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z753,Z4052,Z753,Z753⟩,(R u21 Z1449 21),(R u37 Z2281 37),(R u120 Z3304 120)⟩⟩,⟨⟨⟨Z141,Z3639,Z141,Z141⟩,Z932,Z1605,(R Z2458 u64 64)⟩,⟨⟨(R u65 Z434 65),Z3877,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1083 21),(R u100 Z1857 100),(R u120 Z2791 120)⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z3988,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,(R (R Z1310 u28 28) u58 58),(R u120 (R u100 Z2049 100) 120),(R u57 Z3118 57)⟩,⟨⟨Z771,Z4073,Z771,Z771⟩,Z1512,Z2339,Z3328⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z3725,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,Z971,Z1643,(R u57 Z2490 57)⟩,⟨⟨(R u76 Z496 76),Z3902,(R u76 Z496 76),(R u76 Z496 76)⟩,(R u21 Z1140 21),(R u101 Z1898 101),(R u120 Z2840 120)⟩,⟨⟨(R Z665 u69 69),Z4013,(R Z665 u69 69),(R Z665 u69 69)⟩,(R (R Z1365 u28 28) u59 59),(R u121 (R u106 Z2100 106) 121),Z3204⟩,⟨⟨Z797,Z4099,Z797,Z797⟩,Z1539,Z2369,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3462,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u76 Z808 76),Z4125,(R u76 Z808 76),(R u76 Z808 76)⟩,Z1544,(R u106 Z2374 106)⟩,⟨⟨(R Z270 u5 5),Z3732,(R Z270 u5 5),(R Z270 u5 5)⟩,Z982,Z1649,(R Z2562 u58 58)⟩,⟨⟨(R u106 (R u76 Z501 76) 106),Z3910,(R u106 (R u76 Z501 76) 106),(R u106 (R u76 Z501 76) 106)⟩,(R u85 Z1157 85),(R u37 Z1907 37),Z2852⟩,⟨⟨Z671,Z4018,Z671,Z671⟩,Z1375,(R (R (R u106 Z2164 106) u108 108) u122 122),(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3524,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u21 (R u1 Z836 1) 21),Z4145,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1561,Z2411⟩,⟨⟨Z318,Z3786,Z318,Z318⟩,Z1020,Z1712,(R (R Z2641 u116 116) u123 123)⟩,⟨⟨(R u76 Z543 76),Z3954,(R u76 Z543 76),(R u76 Z543 76)⟩,(R u120 Z1215 120),(R u37 Z1959 37),(R u57 Z2924 57)⟩,⟨⟨Z720,Z4037,Z720,Z720⟩,Z1431,(R (R Z2217 u108 108) u123 123),(R u120 Z3292 120)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3596,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z906,Z4167,Z906,Z906⟩,Z1588,Z2430⟩,⟨⟨Z372,Z3835,Z372,Z372⟩,(R u85 Z1061 85),(R u100 Z1798 100),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u76 Z594 76),Z3976,(R u76 Z594 76),(R u76 Z594 76)⟩,(R u57 Z1242 57),Z2011,(R (R (R (R Z3076 u28 28) u58 58) u59 59) u188 188)⟩,⟨⟨Z758,Z4059,Z758,Z758⟩,(R u85 Z1481 85),(R u101 Z2310 101),(R u120 Z3310 120)⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3665,(R u100 Z174 100),(R u100 Z174 100)⟩,Z944,(R Z1630 u64 64),Z2465⟩,⟨⟨(R u65 Z450 65),Z3882,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1106 85),(R (R (R u100 Z1870 100) u108 108) u116 116),Z2796⟩,⟨⟨Z621,Z3998,Z621,Z621⟩,Z1325,(R u120 (R u100 Z2054 100) 120),(R u121 Z3143 121)⟩,⟨⟨Z776,Z4083,Z776,Z776⟩,Z1517,(R Z2351 u42 42),Z3341⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3489,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z813,Z4130,Z813,Z813⟩,Z1548,Z2383⟩,⟨⟨Z287,Z3756,Z287,Z287⟩,Z986,Z1656,(R Z2566 u58 58)⟩,⟨⟨Z512,Z3940,Z512,Z512⟩,(R u85 Z1168 85),(R u37 Z1913 37),(R u120 Z2889 120)⟩,⟨⟨Z678,Z4024,Z678,Z678⟩,(R Z1392 u123 123),(R (R (R u106 Z2169 106) u108 108) u122 122),(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3564,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u85 (R u65 Z862 65) 85),Z4149,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1566,Z2415⟩,⟨⟨Z334,Z3792,Z334,Z334⟩,Z1027,(R u100 Z1751 100),(R Z2646 u123 123)⟩,⟨⟨(R u76 Z547 76),Z3961,(R u76 Z547 76),(R u76 Z547 76)⟩,Z1219,(R u37 Z1972 37),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z724,Z4043,Z724,Z724⟩,Z1435,(R Z2222 u123 123),Z3297⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3616,(R u65 Z125 65),(R u65 Z125 65)⟩,Z923,Z1595,Z2434⟩,⟨⟨Z402,Z3861,Z402,Z402⟩,(R u85 Z1066 85),Z1808,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u76 Z602 76),Z3981,(R u76 Z602 76),(R u76 Z602 76)⟩,(R u121 Z1265 121),(R u100 Z2042 100),(R (R (R (R Z3102 u108 108) u116 116) u122 122) u123 123)⟩,⟨⟨Z763,Z4064,Z763,Z763⟩,Z1496,(R u101 Z2317 101),Z3319⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3696,(R u76 Z178 76),(R u76 Z178 76)⟩,Z956,Z1634,Z2477⟩,⟨⟨Z476,Z3886,Z476,Z476⟩,(R u85 Z1110 85),(R u101 Z1889 101),Z2823⟩,⟨⟨Z645,Z4002,Z645,Z645⟩,(R Z1338 u122 122),Z2064,Z3158⟩,⟨⟨Z781,Z4087,Z781,Z781⟩,Z1529,Z2359,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3508,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z818,Z4134,Z818,Z818⟩,Z1552,Z2389⟩,⟨⟨(R Z295 u69 69),Z3763,(R Z295 u69 69),(R Z295 u69 69)⟩,Z993,(R u37 (R u1 Z1666 1) 37),(R (R Z2593 u116 116) u122 122)⟩,⟨⟨Z530,Z3944,Z530,Z530⟩,Z1180,(R u101 Z1935 101),(R u120 Z2905 120)⟩,⟨⟨Z694,Z4028,Z694,Z694⟩,(R u76 Z1423 76),Z2179,Z3247⟩⟩,⟨⟨⟨Z87,Z3570,Z87,Z87⟩,⟨Z883,Z4156,Z883,Z883⟩,Z1573,Z2420⟩,⟨⟨Z346,Z3816,Z346,Z346⟩,(R Z1037 u116 116),(R u106 Z1755 106),Z2662⟩,⟨⟨Z554,Z3965,Z554,Z554⟩,(R u120 Z1223 120),(R u101 Z1987 101),(R u121 Z2942 121)⟩,⟨⟨Z748,Z4049,Z748,Z748⟩,(R u76 Z1439 76),(R (R (R Z2249 u12 12) u36 36) u42 42),(R u120 Z3301 120)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3632,(R u65 Z129 65),(R u65 Z129 65)⟩,Z929,Z1599,Z2442⟩,⟨⟨Z406,Z3874,Z406,Z406⟩,Z1076,Z1817,(R Z2776 u56 56)⟩,⟨⟨(R u76 Z612 76),Z3985,(R u76 Z612 76),(R u76 Z612 76)⟩,(R u121 Z1277 121),Z2046,(R u57 Z3111 57)⟩,⟨⟨Z768,Z4070,Z768,Z768⟩,Z1507,Z2329,Z3325⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z3719,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,Z968,Z1639,(R Z2486 u108 108)⟩,⟨⟨(R u106 (R u76 Z489 76) 106),Z3899,(R u106 (R u76 Z489 76) 106),(R u106 (R u76 Z489 76) 106)⟩,(R u21 Z1130 21),(R u101 Z1894 101),(R u120 Z2837 120)⟩,⟨⟨Z656,Z4008,Z656,Z656⟩,(R Z1362 u28 28),(R Z2086 u42 42),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z791,Z4092,Z791,Z791⟩,Z1536,(R u106 Z2366 106),Z3427⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3515,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u76 Z822 76),Z4139,(R u76 Z822 76),(R u76 Z822 76)⟩,Z1557,Z2399⟩,⟨⟨Z300,Z3778,Z300,Z300⟩,(R Z1014 u28 28),(R u101 (R u65 Z1692 65) 101),(R Z2616 u59 59)⟩,⟨⟨(R Z534 u12 12),Z3948,(R Z534 u12 12),(R Z534 u12 12)⟩,Z1196,(R u101 Z1939 101),(R u120 Z2909 120)⟩,⟨⟨Z707,Z4033,Z707,Z707⟩,Z1427,(R Z2194 u59 59),(R Z3260 u123 123)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3577,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z898,Z4160,Z898,Z898⟩,Z1584,Z2426⟩,⟨⟨(R Z350 u69 69),Z3823,(R Z350 u69 69),(R Z350 u69 69)⟩,(R Z1041 u116 116),Z1785,Z2700⟩,⟨⟨Z558,Z3971,Z558,Z558⟩,(R u120 Z1228 120),(R u101 Z1998 101),Z3052⟩,⟨⟨Z754,Z4055,Z754,Z754⟩,(R u21 Z1462 21),(R u37 Z2291 37),(R u120 Z3305 120)⟩⟩,⟨⟨⟨Z147,Z3641,Z147,Z147⟩,Z933,Z1606,(R Z2459 u64 64)⟩,⟨⟨(R u65 Z437 65),Z3878,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u21 Z1085 21),(R (R (R u100 Z1865 100) u108 108) u116 116),(R u120 Z2792 120)⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z3990,(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,(R (R Z1311 u28 28) u58 58),(R u100 Z2050 100),(R u57 Z3124 57)⟩,⟨⟨Z772,Z4074,Z772,Z772⟩,Z1513,Z2343,Z3331⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3726,(R u100 Z186 100),(R u100 Z186 100)⟩,Z972,Z1644,(R u121 Z2516 121)⟩,⟨⟨(R u76 Z497 76),Z3904,(R u76 Z497 76),(R u76 Z497 76)⟩,(R u21 Z1142 21),(R u101 Z1901 101),(R u120 Z2841 120)⟩,⟨⟨(R Z666 u69 69),Z4014,(R Z666 u69 69),(R Z666 u69 69)⟩,(R (R Z1366 u28 28) u59 59),(R u121 Z2102 121),(R Z3205 u122 122)⟩,⟨⟨(R u76 Z804 76),Z4100,(R u76 Z804 76),(R u76 Z804 76)⟩,Z1540,Z2370,Z3452⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
