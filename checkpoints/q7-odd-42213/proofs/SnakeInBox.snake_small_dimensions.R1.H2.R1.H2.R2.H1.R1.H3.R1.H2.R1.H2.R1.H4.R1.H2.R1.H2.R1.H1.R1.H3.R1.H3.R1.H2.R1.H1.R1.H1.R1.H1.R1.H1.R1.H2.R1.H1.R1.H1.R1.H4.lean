import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2614025 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 4228243495) (lf 5839167571) (lf 3178789)) (node (lf 113811198713999) (lf 34638307581975) (lf 68725987057755) (lf 3359063)) (node (lf 100615582834835) (lf 35738356211759) (lf 9445746397716005126304) (lf 117661971955796)) (node (lf 10805780625) (lf 5436399625) (lf 139105067180221) (lf 10805780625))) (node (node (lf 10000375941) (lf 4362477615) (lf 12544200348022960848916) (lf 3359023)) (node (lf 1543675923) (lf 106115288703129) (lf 139103322218715) (lf 3514795)) (node (lf 10330320810210796666888) (lf 17114341567) (lf 1639378441399271468) (lf 10330320810210796666888)) (node (lf 99517413499013) (lf 5167947789) (lf 141304358985951) (lf 99517413499013))) (node (node (lf 13355835527) (lf 1466419) (lf 1540278906820018198) (lf 3309887)) (node (lf 5704425491) (lf 16845889723) (lf 12913288357932669026382) (lf 3482023)) (node (lf 7969822186296669536392) (lf 106115691389105) (lf 7449747505) (lf 7969822186296669536392)) (node (lf 3288637449) (lf 6375989319) (lf 3162371) (lf 3288637449))) (node (node (lf 84122371432581) (lf 1387137825643986964) (lf 123159866687640) (lf 3424585)) (node (lf 117108257235077) (lf 4094074925) (lf 17114587343) (lf 3506557)) (node (lf 10403111055) (lf 5704818693) (lf 8389615707) (lf 10403111055)) (node (lf 7315234853) (lf 1712209) (lf 3326223) (lf 7315234853)))) (node (node (node (lf 9798992004) (lf 11879702695) (lf 5839151123) (lf 3326247)) (node (lf 927837190414786694) (lf 1396149973036613654) (lf 8389369947) (lf 3490135)) (node (lf 14429659287) (lf 69823216672815) (lf 1941669) (lf 2064508)) (node (lf 15100813457) (lf 180325276221448) (lf 1153060609606779068) (lf 15100813457))) (node (node (lf 13221666949) (lf 4362477613) (lf 1531274456545656852) (lf 3473717)) (node (lf 12013707411) (lf 105565532881048) (lf 139103322218701) (lf 3309923)) (node (lf 1261025489527668744) (lf 12819292335) (lf 138554371571884) (lf 1261025489527668744)) (node (lf 98967590576260) (lf 15906513101) (lf 1153061709118554302) (lf 98967590576260))) (node (node (lf 1122313) (lf 3959873587) (lf 122609976533143) (lf 3440961)) (node (lf 5704458261) (lf 1548349) (lf 123710025162959) (lf 3391859)) (node (lf 14698111123) (lf 141300197728433) (lf 202317522141232) (lf 14698111123)) (node (lf 385069) (lf 7449731087) (lf 3252619) (lf 385069))) (node (node (lf 9887797121270329483268) (lf 103916265447573) (lf 6376087635) (lf 3162443)) (node (lf 954846693886673028) (lf 106115557187765) (lf 1585320401457348640) (lf 3408255)) (node (lf 999903581619568782) (lf 13758931077) (lf 17114833147) (lf 999903581619568782)) (node (lf 11879686285) (lf 6510223437) (lf 3490067) (lf 11879686285)))) (node (node (node (lf 4630618117) (lf 12819226791) (lf 14698602707) (lf 3457321)) (node (lf 97316511015049) (lf 855785096552530086) (lf 68725987057741) (lf 3490139)) (node (lf 12282159251) (lf 106115691405495) (lf 1958055) (lf 12282159251)) (node (lf 123708011454617) (lf 1794255) (lf 69827243663455) (lf 123708011454617))) (node (node (lf 4764803079) (lf 532529) (lf 990909030104334484) (lf 3408183)) (node (lf 14161207443) (lf 8254890043) (lf 53332690034775) (lf 3342701)) (node (lf 119307280507017) (lf 1581121) (lf 7449731119) (lf 119307280507017)) (node (lf 3691307015) (lf 15906611405) (lf 141304359002337) (lf 3691307015))) (node (node (lf 1677795333) (lf 12148170899) (lf 999917878962077846) (lf 3547567)) (node (lf 3556941829) (lf 68723570860085) (lf 15101321423) (lf 3449251)) (node (lf 4093911067) (lf 9445602264933595545776) (lf 679987) (lf 4093911067)) (node (lf 1532077) (lf 16040730831) (lf 3350935) (lf 1532077))) (node (node (lf 94567664820356) (lf 846777897163571348) (lf 16846135515) (lf 3342667)) (node (lf 47830433718291) (lf 139101174472885) (lf 123710025212121) (lf 83572547584016)) (node (lf 4362346521) (lf 5839118407) (lf 17114816699) (lf 4362346521)) (node (lf 12684992653) (lf 6510223377) (lf 3375385) (lf 12684992653)))) (node (node (node (lf 9463472261) (lf 16040583343) (lf 51132995624981) (lf 3244331)) (node (lf 7674638247921714299016) (lf 855784546461073558) (lf 6241820749) (lf 3408225)) (node (lf 14429642887) (lf 12953575607) (lf 1941613) (lf 14429642887)) (node (lf 3020201989) (lf 6241787981) (lf 1720444884832075838) (lf 3020201989))) (node (node (lf 10134560903) (lf 106114751766673) (lf 52232641470487) (lf 3522871)) (node (lf 1220629) (lf 12685107379) (lf 69825498701903) (lf 3342703)) (node (lf 119309428007049) (lf 1441187618913386528) (lf 16040714415) (lf 119309428007049)) (node (lf 12282290311) (lf 1695823) (lf 141304291885280) (lf 12282290311))) (node (node (lf 1677860873) (lf 1482805) (lf 123709622509721) (lf 3293511)) (node (lf 99516071190675) (lf 68723839311925) (lf 17114587355) (lf 3391869)) (node (lf 6241624097) (lf 9445602263833815416992) (lf 1728691) (lf 6241624097)) (node (lf 3288703013) (lf 16040845519) (lf 3547567) (lf 3288703013))) (node (node (lf 9731956871) (lf 1499191) (lf 14698569883) (lf 3424597)) (node (lf 47832446984211) (lf 1135012671898730668) (lf 141302345441489) (lf 1474612)) (node (lf 6510092321) (lf 14430036103) (lf 1711436586065690684) (lf 6510092321)) (node (lf 1433647) (lf 123709085556881) (lf 3490073) (lf 1433647))))) (node (node (node (node (lf 1106053) (lf 7449468967) (lf 6107603027) (lf 3227941)) (node (lf 11745222791) (lf 1396149973036711974) (lf 6510321755) (lf 3408215)) (node (lf 118207768879251) (lf 69823350956087) (lf 9445746397715736690848) (lf 1736788)) (node (lf 12953329817) (lf 180325276237892) (lf 139104127525053) (lf 12953329817))) (node (node (lf 11074117765) (lf 3288719377) (lf 1531274456545771540) (lf 3375413)) (node (lf 82814444134824463330082835) (lf 105565532897460) (lf 139103053766869) (lf 3539297)) (node (lf 1261025489527685140) (lf 12819325111) (lf 16980484301) (lf 1261025489527685140)) (node (lf 12148121765) (lf 7315628109) (lf 141304358985919) (lf 12148121765))) (node (node (lf 11208417415) (lf 3691421747) (lf 1540282755446259734) (lf 3350935)) (node (lf 46732801122323) (lf 12550824091) (lf 123710025195735) (lf 3506545)) (node (lf 7969822190145161576584) (lf 141300197744825) (lf 202317522370640) (lf 7969822190145161576584)) (node (lf 162730271342600) (lf 7449731143) (lf 3187075) (lf 162730271342600))) (node (node (lf 79174032212100) (lf 1387141674136010772) (lf 1794139) (lf 3457353)) (node (lf 117110136316053) (lf 68723570810925) (lf 9371954918371161194702) (lf 3539325)) (node (lf 855771900466610318) (lf 1459212463857246212) (lf 8389615675) (lf 855771900466610318)) (node (lf 7315365933) (lf 6510223439) (lf 3457297) (lf 7315365933)))) (node (node (node (lf 1089541) (lf 12819243183) (lf 14430150867) (lf 3375401)) (node (lf 82209907429036952849072136) (lf 105015777091763) (lf 53332555767885) (lf 3539287)) (node (lf 100615582834823) (lf 11732417495893935570990) (lf 1613989) (lf 2080894)) (node (lf 15101075617) (lf 181425459019852) (lf 1139548160517701820) (lf 15101075617))) (node (node (lf 13221798021) (lf 401453) (lf 990910679573217476) (lf 3506485)) (node (lf 14161191059) (lf 1531963) (lf 139103053717709) (lf 3342691)) (node (lf 101715094462613) (lf 140200551833775) (lf 1957999) (lf 101715094462613)) (node (lf 1368103) (lf 14027432077) (lf 1153061709118423230) (lf 1368103))) (node (node (lf 1677795335) (lf 3691405331) (lf 999917878962176198) (lf 3473729)) (node (lf 29138736029701) (lf 35738222026805) (lf 140202833862871) (lf 3424627)) (node (lf 14698373275) (lf 141300197728417) (lf 202317387923504) (lf 14698373275)) (node (lf 483373) (lf 100949364644900102929432590) (lf 3293443) (lf 483373))) (node (node (lf 95117487743109) (lf 101716973625493) (lf 104576584825608357357961242) (lf 3195211)) (node (lf 954862087049461892) (lf 139101174472891) (lf 12986944728738600452128) (lf 3441023)) (node (lf 999903581619536014) (lf 14295801989) (lf 16980599003) (lf 999903581619536014)) (node (lf 15906250925) (lf 663629) (lf 3522835) (lf 15906250925)))) (node (node (node (lf 2483200005) (lf 11745419407) (lf 14430134419) (lf 3522857)) (node (lf 114908697059465) (lf 855785096552530070) (lf 6510321741) (lf 3211615)) (node (lf 14429642899) (lf 12953575611) (lf 1630375) (lf 14429642899)) (node (lf 123708011454609) (lf 14631420108) (lf 69827243532351) (lf 123708011454609))) (node (node (lf 2617434119) (lf 401425) (lf 990910679573102740) (lf 3424567)) (node (lf 12013756563) (lf 4228341787) (lf 69825498701915) (lf 3211631)) (node (lf 119309428007063) (lf 1441187619047702576) (lf 1648386740299874350) (lf 119309428007063)) (node (lf 1324087980348203014) (lf 14832738445) (lf 141304359002305) (lf 1324087980348203014))) (node (node (lf 1677795333) (lf 12550856883) (lf 999917328870719638) (lf 3178821)) (node (lf 5704425477) (lf 8389107771) (lf 17114603743) (lf 3187075)) (node (lf 4093861909) (lf 9445602264933595545760) (lf 1666398938913718322) (lf 4093861909)) (node (lf 1532079) (lf 14027448463) (lf 3416479) (lf 1532079))) (node (node (lf 112161729912964) (lf 828761849185206420) (lf 14832853147) (lf 3359055)) (node (lf 30238247673863) (lf 139101174472877) (lf 141302345490649) (lf 1179664)) (node (lf 6509830169) (lf 5839052807) (lf 1144052860663316666) (lf 6509830169)) (node (lf 15906349229) (lf 663569) (lf 3408153) (lf 15906349229)))) (node (node (node (lf 10000343173) (lf 16040452239) (lf 46734814781461) (lf 3260715)) (node (lf 7674638256168252850316) (lf 106115288719541) (lf 8389369941) (lf 3440993)) (node (lf 14429905047) (lf 140200686117047) (lf 8389501005) (lf 14429905047)) (node (lf 3557072901) (lf 7315529805) (lf 1720444884831944766) (lf 3557072901))) (node (node (lf 11208302727) (lf 97318457409680) (lf 52232641372183) (lf 3391803)) (node (lf 1677893651) (lf 12685107355) (lf 69825364451415) (lf 3375473)) (node (lf 6789122479188201341064) (lf 106115691421881) (lf 139654017433774) (lf 6789122479188201341064)) (node (lf 100067236438150) (lf 5436465223) (lf 141304291885248) (lf 100067236438150))) (node (node (lf 139273) (lf 33538661720085) (lf 123709622493337) (lf 3342663)) (node (lf 117108257235091) (lf 4362575917) (lf 140202699579599) (lf 3416479)) (node (lf 10478164998020239933460) (lf 1613893) (lf 16778936498) (lf 10478164998020239933460)) (node (lf 4094042157) (lf 14966972559) (lf 3383707) (lf 4094042157))) (node (node (lf 96216999387271) (lf 34638307680295) (lf 16846119067) (lf 3473749)) (node (lf 47832446984199) (lf 1564735) (lf 9445746397716005191888) (lf 1490998)) (node (lf 35736342700049) (lf 117661570228358) (lf 1711436586065559612) (lf 35736342700049)) (node (lf 3288719399) (lf 123159329751244) (lf 3522841) (lf 3288719399))))) (node (node (node (node (lf 1204357) (lf 7449600047) (lf 5704933395) (lf 3227943)) (node (lf 13892706439) (lf 1396149973036711958) (lf 68725718605909) (lf 3424599)) (node (lf 10268893319) (lf 69823350956079) (lf 9445746396616225063072) (lf 1753174)) (node (lf 15100813465) (lf 180324605132808) (lf 1153060609606910172) (lf 15100813465))) (node (node (lf 13221601413) (lf 401455) (lf 1531270608053633044) (lf 3391797)) (node (lf 10134659219) (lf 101717040857240) (lf 123709890928845) (lf 3162467)) (node (lf 1261021641035644936) (lf 140200551866551) (lf 16980484269) (lf 1261021641035644936)) (node (lf 11611185285) (lf 14027432133) (lf 140204578824415) (lf 11611185285))) (node (node (lf 13355901063) (lf 3959857203) (lf 122610110882003) (lf 3375425)) (node (lf 1677893637) (lf 16845856923) (lf 140202833862875) (lf 3539313)) (node (lf 7969822190145161560200) (lf 141300197744817) (lf 202317522370608) (lf 7969822190145161560200)) (node (lf 162730942447624) (lf 5302181903) (lf 3195139) (lf 162730942447624))) (node (node (lf 83572078723204) (lf 103915996995749) (lf 6376104027) (lf 3490121)) (node (lf 117110136283269) (lf 8389107765) (lf 1843297) (lf 3359103)) (node (lf 999887088542466190) (lf 14295867589) (lf 8523833435) (lf 999887088542466190)) (node (lf 11879686309) (lf 663631) (lf 3522833) (lf 11879686309)))) (node (node (node (lf 872488965) (lf 11879702671) (lf 14698586323) (lf 3408169)) (node (lf 82209907429036952849055752) (lf 101717107957911) (lf 68725987057749) (lf 3359067)) (node (lf 118207768879239) (lf 11732696719620923932718) (lf 15839297700) (lf 118207768879239)) (node (lf 106113677861009) (lf 1695949) (lf 1153060608667254972) (lf 106113677861009))) (node (node (lf 7231862348606289805445) (lf 4362477613) (lf 990910679573217428) (lf 3522869)) (node (lf 10403111059) (lf 4228358203) (lf 1135030266232520908) (lf 3178861)) (node (lf 119307280507029) (lf 17114325175) (lf 8523735119) (lf 119307280507029)) (node (lf 3691372583) (lf 14832738501) (lf 1153061708313116862) (lf 3691372583))) (node (node (lf 1677795335) (lf 12282405043) (lf 999917878962176150) (lf 3506497)) (node (lf 46730922074117) (lf 4362575931) (lf 15101321431) (lf 3506547)) (node (lf 119859250946194) (lf 141300197695665) (lf 1007699) (lf 119859250946194)) (node (lf 163831125229612) (lf 14027448519) (lf 3318163) (lf 163831125229612))) (node (node (lf 112709673787525) (lf 103915996881045) (lf 14967087323) (lf 3244363)) (node (lf 1237015) (lf 139100906021045) (lf 1585320401457250336) (lf 3506559)) (node (lf 1318945) (lf 116561924366468) (lf 16980598971) (lf 1318945)) (node (lf 12684992677) (lf 6510223437) (lf 3211543) (lf 12684992677)))) (node (node (node (lf 4630683653) (lf 16040452263) (lf 981902380739747986) (lf 3162411)) (node (lf 6493974569610265067656) (lf 828762948696850582) (lf 8389402717) (lf 3318163)) (node (lf 118209782145171) (lf 140200686117051) (lf 16040648871) (lf 118209782145171)) (node (lf 1351717) (lf 1679437) (lf 69826438225983) (lf 1351717))) (node (node (lf 4764917767) (lf 4362477585) (lf 1761367) (lf 3473719)) (node (lf 14161240211) (lf 94905178124558541550665754) (lf 53332690001999) (lf 3285391)) (node (lf 119307817394325) (lf 1441187619047702560) (lf 17114718415) (lf 119307817394325)) (node (lf 12282355879) (lf 15906480269) (lf 141304358772929) (lf 12282355879))) (node (node (lf 73733) (lf 12282388627) (lf 123709622509781) (lf 3227973)) (node (lf 5704687637) (lf 35738221977645) (lf 140202699612375) (lf 3219847)) (node (lf 4093911061) (lf 9445602264933595480224) (lf 2056403) (lf 4093911061)) (node (lf 12483674284) (lf 14966972615) (lf 3449251) (lf 12483674284))) (node (node (lf 1171471) (lf 846776247694688404) (lf 16846151899) (lf 3375445)) (node (lf 47830433718279) (lf 139100905971885) (lf 123709890961617) (lf 117657945423896)) (node (lf 4362346513) (lf 1468220762757849094) (lf 2072701) (lf 4362346513)) (node (lf 15906218125) (lf 6510223377) (lf 3424537) (lf 15906218125)))) (node (node (node (lf 11074084997) (lf 8781505959783715618958) (lf 51132995510293) (lf 3309867)) (node (lf 7674638256168252850312) (lf 101717107974297) (lf 8389369933) (lf 3473761)) (node (lf 118209782145159) (lf 12953575599) (lf 8389500973) (lf 118209782145159)) (node (lf 29140078338053) (lf 6241755205) (lf 1720444884026638398) (lf 29140078338053))) (node (node (lf 13355786375) (lf 105564995960976) (lf 1540282755446358086) (lf 3211583)) (node (lf 46730922074131) (lf 16845873339) (lf 69825364418639) (lf 3408241)) (node (lf 7969714099905612644488) (lf 106115691421873) (lf 7449976913) (lf 7969714099905612644488)) (node (lf 3288653861) (lf 6376005711) (lf 141304291655872) (lf 3288653861))) (node (node (lf 204809) (lf 1387141674136125476) (lf 123159866687700) (lf 3375433)) (node (lf 117110136283283) (lf 68723839311917) (lf 14967038159) (lf 3441021)) (node (lf 10478164998020239884300) (lf 5704884293) (lf 2056315) (lf 10478164998020239884300)) (node (lf 7315267629) (lf 16040714383) (lf 3293453) (lf 7315267629))) (node (node (lf 11745239183) (lf 34638307680279) (lf 9224371956933029675162) (lf 3490133)) (node (lf 10256632912558071889926) (lf 35738356244535) (lf 8302034753247350751392) (lf 117660629778496)) (node (lf 53328528744465) (lf 5436399685) (lf 1711436585126035516) (lf 53328528744465)) (node (lf 4228259887) (lf 114912791199888) (lf 3490077) (lf 4228259887))))) (node (node (node (node (lf 1204359) (lf 91277957943850287122137102) (lf 6107619411) (lf 3309863)) (node (lf 13892968591) (lf 1396146124410372118) (lf 6241869909) (lf 3473751)) (node (lf 12282175639) (lf 69823216705591) (lf 2900067) (lf 1835104)) (node (lf 12953329809) (lf 180325276237832) (lf 1153060609606910140) (lf 12953329809))) (node (node (lf 11074183301) (lf 4362477615) (lf 12544200348022960848916) (lf 3424565)) (node (lf 10403094675) (lf 105565532897432) (lf 139103322218709) (lf 3228003)) (node (lf 1261025489527685128) (lf 17114325179) (lf 15906480301) (lf 1261025489527685128)) (node (lf 12148056197) (lf 14832771277) (lf 1153061709118554334) (lf 12148056197))) (node (node (lf 13356032135) (lf 3557187603) (lf 122610110881943) (lf 3408193)) (node (lf 3556974613) (lf 9224227824150620029082) (lf 15101321435) (lf 3359091)) (node (lf 1269787) (lf 106115557171377) (lf 1657385143260282928) (lf 1269787)) (node (lf 162730942431240) (lf 7449862223) (lf 3227907) (lf 162730942431240))) (node (node (lf 3020038157) (lf 103916265447589) (lf 8255152219) (lf 3539273)) (node (lf 810731505810817156) (lf 8389107757) (lf 1585320401457348688) (lf 3383707)) (node (lf 999903581619568790) (lf 117111747289221) (lf 8523833403) (lf 999903581619568790)) (node (lf 12685025453) (lf 6510223439) (lf 3358995) (lf 12685025453)))) (node (node (node (lf 4630585349) (lf 16040468655) (lf 14295916691) (lf 3424553)) (node (lf 79724190736521) (lf 105015777091735) (lf 6510321749) (lf 3440987)) (node (lf 118209782161559) (lf 11732696719070832541742) (lf 1958087) (lf 118209782161559)) (node (lf 123705863905425) (lf 1794253) (lf 2089087) (lf 123705863905425))) (node (node (lf 1105927) (lf 4362477585) (lf 972894631594852500) (lf 3359031)) (node (lf 12013723795) (lf 4094124059) (lf 1826911) (lf 3309933)) (node (lf 101715094462601) (lf 17114325167) (lf 8523735087) (lf 101715094462601)) (node (lf 3154436103) (lf 13758931085) (lf 1148555359906676926) (lf 3154436103))) (node (node (lf 73735) (lf 12550840499) (lf 972895731106496662) (lf 3522881)) (node (lf 46732801155093) (lf 4094124085) (lf 140202833862863) (lf 3252619)) (node (lf 2214813717) (lf 7121298999747529801888) (lf 1007667) (lf 2214813717)) (node (lf 1433773) (lf 14966989007) (lf 3326211) (lf 1433773))) (node (node (lf 112711552868493) (lf 846777897163571364) (lf 14832853203) (lf 3293515)) (node (lf 30238247673875) (lf 106115557138605) (lf 1585320401323032608) (lf 3539327)) (node (lf 2214797329) (lf 1630279) (lf 17114816731) (lf 2214797329)) (node (lf 11611185293) (lf 794705) (lf 3293463) (lf 11611185293)))) (node (node (node (lf 4630814725) (lf 12819226767) (lf 1744981) (lf 3195179)) (node (lf 7674566190327676371080) (lf 855785096552431766) (lf 68725718556749) (lf 3375457)) (node (lf 12282159239) (lf 106115691372719) (lf 15973531814) (lf 12282159239)) (node (lf 3557138469) (lf 5436448837) (lf 1720444884832075870) (lf 3557138469))) (node (node (lf 9597689991) (lf 106114751783057) (lf 52232641470535) (lf 3506487)) (node (lf 7748434236364146507923) (lf 12819341499) (lf 69825498701911) (lf 3309935)) (node (lf 101715094446217) (lf 1441187619047604256) (lf 17114718383) (lf 101715094446217)) (node (lf 11745419399) (lf 8707854109071898083468) (lf 141304224555201) (lf 11745419399))) (node (node (lf 1677860873) (lf 837769598330101906) (lf 119311441764505) (lf 3211591)) (node (lf 46732801122309) (lf 4362575925) (lf 14967070935) (lf 3375485)) (node (lf 6241394709) (lf 9445602264933327044768) (lf 2056371) (lf 6241394709)) (node (lf 1417261) (lf 13893165199) (lf 3514795) (lf 1417261))) (node (node (lf 1216014783430647814) (lf 846777897163456660) (lf 14967070875) (lf 3391829)) (node (lf 47832447000599) (lf 864795044787683500) (lf 141302345474265) (lf 1245208)) (node (lf 6509830161) (lf 14430101703) (lf 1711436586065690716) (lf 6509830161)) (node (lf 8707709976289488437388) (lf 123709085573265) (lf 3473689) (lf 8707709976289488437388)))) (node (node (node (lf 13221568645) (lf 1450033) (lf 1531274456545771588) (lf 3326251)) (node (lf 7674638256168252833928) (lf 106115288719513) (lf 123709890978005) (lf 3490145)) (node (lf 1253401) (lf 140200686117039) (lf 7315497005) (lf 1253401)) (node (lf 1315079681447600132) (lf 7315497029) (lf 141304358985967) (lf 1315079681447600132))) (node (node (lf 11208351879) (lf 105564995944592) (lf 1540282755446358038) (lf 3277119)) (node (lf 3556941843) (lf 12819325083) (lf 12913153249393756520526) (lf 3457393)) (node (lf 7969822190145161576596) (lf 141300197744829) (lf 7449976881) (lf 7969822190145161576596)) (node (lf 2617548809) (lf 7449747535) (lf 141304157438144) (lf 2617548809))) (node (node (lf 84122371432583) (lf 1387141674136125460) (lf 119311374647448) (lf 3408201)) (node (lf 99516071190661) (lf 8389140541) (lf 17114587351) (lf 3473789)) (node (lf 10805764239) (lf 5167947781) (lf 8523849851) (lf 10805764239)) (node (lf 4094009381) (lf 8781650092566125265038) (lf 3293455) (lf 4094009381))) (node (node (lf 13892722831) (lf 30239992635415) (lf 1810525) (lf 3539285)) (node (lf 10268893331) (lf 69823350956091) (lf 9445746397716005191840) (lf 1572928)) (node (lf 53330676293657) (lf 4765294601) (lf 139105067180253) (lf 53330676293657)) (node (lf 7449485359) (lf 1728595) (lf 3522845) (lf 7449485359))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c362fa86d10d35 0x166a387c24d0525 0x100421f47118abe 0x15dc2a6841e8e27) (w 0xc5418f81d48e2b 0x1c5e2a6859a862b 0x17c42ed86810885 0x33c12f4719824e)) (q (w 0x136c225471b8486 0x1c7e37386808e3b 0x1b62390c6e70c5d 0x1c9634c87238db6) (w 0x73418481ad0505 0x42e385c90c32 0x1ca610d80888e4f 0x17c2395c5550b4d))) (q (q (w 0x1cbe21f872d8e3e 0x1cc62cd854f0509 0x17542eb86eb0c6e 0x10fa399c6850d12) (w 0x15a42c247358aa2 0x1ce620084228e6f 0x1b9239dc1090899 0x41400446e58dce)) (q (w 0x1af239fc0ff0e7b 0x31c12f47418e46 0x954129814c8e87 0x1d1e0c281428e8b) (w 0xc4e189831d03a9 0x16223a4c1830285 0x10b23a5c5690b66 0x1b9c33a474d81c6)))) (q (q (q (w 0x62c37f474f8d02 0x191a3a9c7070ea3 0x1b5433547558db6 0x1d6619081628eaf) (w 0x1d2a3adc5690b11 0x1b9c34b475d85e2 0x176c36385528ebf 0x1d862da84fe8d8f)) (q (w 0x1bfa3b1c6d10c4d 0x1d96384870b0b66 0xa4a3b3c7210c45 0x1b6c33b4769865a) (w 0x1a023b6c6990ed7 0x1a8434f475f8ebe 0x13b43b8c64d0edf 0x1dd63aa86248ee7))) (q (q (w 0x11323bbc6d10cf1 0x15342cb4779899a 0x1d623bec43d0ef7 0x100421047598306) (w 0x1dfe2b485868843 0x1d6a3c0c3030b35 0x17b407e475b8b62 0x1e0e39086448bdb)) (q (w 0x9823c2c62f0505 0x38c38147878486 0x17342f747898df2 0x17be2eb85fc8b9b) (w 0xe2c30e86950cdd 0x94413845fd839a 0xf243be478b81ba 0xbc42c443c5878a))))) (q (q (q (q (w 0x60c19083568793 0x7342e8861e8efb 0x1e36205842c8c3f 0x7523c7c32102d5) (w 0xbec19b47918ada 0x1cee26f873a8f27 0x1e562768771066d 0x18923cbc1e503a9)) (q (w 0x1a8431547998db6 0x9843cec67d0f37 0x1db4277479f884a 0xc9619281d48f43) (w 0x19f23d0c7a10851 0x156414a47a38d42 0x1e9e2b5847c8f4b 0x7323d4c5510849))) (q (q (w 0x129c3ad461d8c3a 0x61426985028f57 0x1ebe23984fe8f5b 0x1e3e0c584d30f1d) (w 0xcd23d8c717087d 0x1d8c36e47838f06 0x15ea3d9c57b0ec7 0x1dd412f47b5892a)) (q (w 0x1ee60bb84ea8f6f 0x1e0e18187830505 0xcd43ddc7550db1 0x189436d860c8f7b) (w 0x183c36886488f7f 0x138e23b84e28f83 0x1f0e0b5816307aa 0x1a123e2c55104bd)))) (q (q (q (w 0x1b4433046858da2 0xe1c3e3c69b0cc3 0x169a3e5c4ed0f93 0x1b4431945a78ad2) (w 0x1bc2319c2830dd6 0x1b3c2e346f180b6 0x1f3e00086190f9b 0x19a42e1865306c5)) (q (w 0xbd40ea46698716 0x183e368860e8fa3 0x1f423e9c47f0861 0x1f3433647d185da) (w 0x15ea3e6c38b0002 0x15ea3eac5d30db2 0x1f6627787d78e4a 0x10f23edc24304b9))) (q (q (w 0x1b6c32f47dd896e 0x176c3c247df8cee 0x1e1612182828bb7 0x2da2e7c5d10b9d) (w 0x15bc2ad45d184a2 0xc8c0f681d48fc3 0x934387827304e2 0x1f96129855a8fc7)) (q (w 0x1a223f3c3190525 0x1fa631b86898d42 0x156a3f5c25303a9 0x35421147ed8ad6) (w 0x157c2bd47ef891e 0x1fce39284ee8fe3 0x1dc627487710669 0x15da3fac76d09d1)))))) (q (q (q (q (q (w 0x108c33c85d50dba 0x1fe6200843c8fef 0xcd23dec7bd0af5 0x1ff612f87fb8eea) (w 0x1ce23ffc3ef09dd 0x1f5c2744801819e 0x20163af84e89007 0xa1a403c57103a9)) (q (w 0x14742bc47e98fd2 0x199635086649013 0x4a42fdc5d90bf5 0x203607681269017) (w 0x1b72407c3f509d9 0x153421148118eee 0x1b7433e88138af6 0x189c31585d50bae))) (q (q (w 0x17242e380008baf 0x175433c84228b8f 0x15ec12f86dd0aa2 0x1d3c3ee45c98bae) (w 0xd422eac4010846 0xd52313c2110412 0x172233cc2110412 0x15da33ec0cf05b2)) (q (w 0x1fac1494815873e 0x93413747eb836a 0x184e2ec8612902f 0x176431c4819838a) (w 0x206e1f783868c73 0x33c3c3481d80ba 0x17662ec862c8f0f 0x97a316c7cf0399)))) (q (q (q (w 0x1f3e2a785d78bae 0x19f633e82d9019e 0x15da30cc6190399 0x19b41c5481f8a9a) (w 0x208617481d48cdb 0x15ea411c7bb0af9 0x19dc36c841f0a9a 0x1b0435f48258ba6)) (q (w 0x152c413c69d0d7f 0x17ca415c4ef1053 0x9c2416c6250db6 0x1b04331482f83da) (w 0x95a418c5f70cc7 0x20c409440b38166 0x20ce3ef842484af 0xcda41ac5250b15))) (q (q (w 0x95c40d48378c92 0x1c34277425780ba 0x153c2cd48398252 0x20f63b585f29077) (w 0x241fc48b083d 0x18422e0c5c30b82 0x18462fb85c38d82 0x1102420c48f09d1)) (q (w 0x20f409148438fd2 0x20f421148458846 0x15bc26c85ae908f 0x212e07981269093) (w 0x17d2426c63d0615 0x213e32485f58da2 0x20143ee48518246 0x15a42d44805896e))))) (q (q (q (q (w 0xce43aa867690a7 0x1d5602981288cef 0x49a42ac40b0899 0x216619c8857909e) (w 0x216e0f982bd05f1 0x21762af83030f79 0x15ea42fc32d0b5d 0x1b64430c25f0a9e)) (q (w 0x97a2e9c5d30c4a 0x13b2312c5f90f36 0x49a36cc4430ebe 0xdac219479b9062) (w 0x97c05c84309063 0x103c12a855a90c7 0x219e19385ae90cb 0x2182405c80b0d45))) (q (q (w 0x1752434c6e10c56 0x25a2eac0d5091e 0x1b9c305486b80c2 0x2e409f462f8c5e) (w 0xb9406a85d690db 0x1fee3fd825c8baf 0x21be16282c30ab5 0xb8e28e82e30af1)) (q (w 0x1d5e1c587570d25 0x222433c57110cd 0x193419c48718426 0x1a7e277869f0d42) (w 0x1fe2117c22f0671 0x2082340c6e70d02 0x69c139482185de 0x1d9e3b3825e90e7)))) (q (q (q (w 0x10ba428c8510671 0x5c419c48758816 0x126c2eb487785be 0x2046408857a8baf) (w 0xb9406a849b0e72 0x714308812890f3 0x1740e2487b80ba 0xd4c11b882090fb)) (q (w 0x126c39c487f86ae 0xc52441c0c91103 0x22161a983590472 0x161c2ab81e504dd) (w 0x2044211488783d6 0x22262af849b1023 0x108a445c07d0139 0x14dc0ea488d8936))) (q (q (w 0x22463ef8388911f 0x22449c4c90895 0x79413b4895822a 0x157c385489786b2) (w 0x108a44cc5b50af6 0x16aa3a7c7130e9e 0x324444489b89a6 0x11402382949113)) (q (w 0x2940138008808f 0x22761268271102e 0x140a44fc6bb0a91 0x133428148a1895e) (w 0x22961b785169147 0x6c09f48a78a56 0x8241ab48a98286 0x22ae17788210626))))))) (q (q (q (q (q (q (w 0xd4c1ac82390625 0x22be03e821c915b 0x20844558313046e 0x752455c8ad05de) (w 0x115442a48b18622 0x22d628c850c9167 0x22323cbc20b0f2d 0x38c21748b78172)) (q (w 0x15dc3a0854a9173 0x222e1a4888a9177 0x22e245ec3f30711 0xea428248b98816) (w 0x173e2e78000917f 0x1432460c55f1175 0x16c1c448c383d6 0xb2417d8352918b))) (q (q (w 0x23260dc8294918f 0xc92465c07d02d5 0x85414843258656 0x1c3c1088294842b) (w 0x20bc1394211849a 0x20be265844c8657 0x193a419c8330709 0x82414b464f8ca2)) (q (w 0x233e192870e919b 0xd5a108c2110fc5 0x10b23f1c18b0626 0xbac0ea48d1894e) (w 0x35444648d385e6 0x234c1078852911b 0xc5c466835691ab 0x1d3e200874e919b)))) (q (q (q (w 0x166246bc01f085d 0x193c19b48d98abe 0x934083876891b7 0x75419385aa8ed3) (w 0xf7439448dd900e 0xfe01f88708e53 0x216a059c2c30165 0xa743b442c38b02)) (q (w 0x1da622b88b88b03 0x22b242dc2f5110d 0x12f41e24871830e 0xd261a488d4878b) (w 0x2443c1871155 0x171400045cb8b96 0x17162f380a28003 0x28a2f3c5e90145))) (q (q (w 0x18540e640a38bd6 0x17ae30b81cc8bd3 0x81a0e6c61b0399 0x18ec15a42078c42) (w 0x1856335838a856b 0xe2a30bc66f0715 0x19cc1e5438b8ce2 0x186e346846a8797)) (q (w 0x11aa310c69108d5 0x1a9c283446b8d1e 0x19ae35585068c77 0x141a337c6a90a0d) (w 0x1b242a945078d4a 0x19ce36585528ce3 0x17122a9c6cd0aa5 0x1b9c10345c58dce))))) (q (q (q (q (w 0xf2e37383ca840f 0xad230dc6e70c35 0x1b6c33842b58db6 0x178e36085e28ce3) (w 0x17e2339c6d10ce5 0x1a842f345f98d42 0x188635086208bcf 0x17922ffc6510bfd)) (q (w 0x194405145e58ca2 0x17a636985e88147 0x2283c6d30a0d 0x1b542f540018daa) (w 0x185636a86148bd7 0x1812301c6cf0c05 0x1b3c32a46058d9e 0x18ee367863a8ca3))) (q (q (w 0x17720e6c6b50399 0x1a542ef45dd8d2a 0x195634a86588bbf 0x185a2e5c6950b95) (w 0x190c2f046178d2a 0x182632186088bc3 0xd22321c7eb052d 0x22d42be433d867a)) (q (w 0x18b21a4c43308fe 0x97c0cd8247048a 0x174c323462d84c6 0xb5c24d83390cb3) (w 0x404004468d81aa 0x18e4142468f8216 0x9c234ac6ef0d23 0x155c2b8832b05f2)))) (q (q (q (w 0x1a961b985c68d43 0x1a9e21f84430812 0x1aa63a6840f0011 0xd5a355c7330e25) (w 0xc7e469833d063e 0xd4c11b82391161 0xc5c1ab433d86b2 0xcf619e88d3046e)) (q (w 0x166218fc31f06a5 0x1ad62ae85170a56 0x1da360c17f0ffd 0x9c13745e18bc2) (w 0x101420187cc804f 0x1b2e1f783888d93 0x1b36094883d0851 0x1e643b587a904bd))) (q (q (w 0x16240f587908d9f 0x1f3c2e446d18b1a 0x1b4e2b485aa8b93 0x1b5611c823703a9) (w 0xe2a36dc2fb069d 0x4a2373c3e707da 0xa040e24791818a 0x8c419c47a9824e)) (q (w 0x1fae36a86f28f9f 0x1ea630985fb0f51 0x1abe30b86af0a41 0x3bc455c24b0509) (w 0x22c608d87e6915b 0x22e637d824d0536 0x205a46ac4b309d1 0x13541c948df8536)))))) (q (q (q (q (q (w 0x214c36983d911c3 0x23962b6858891c7 0x239e004807902d5 0x137c474c3210da5) (w 0x120c46a48eb8b66 0x238c1d8858891ab 0xe4a471c5690efe 0x1dfc2c483b10946)) (q (w 0x135c1c948ed8ad2 0x2ec2e548ef89ba 0x23ce0d8828691e3 0x13ba47ac29b0525) (w 0x2e43e943ed87da 0x23a62d988e88fa7 0x1a5c31c86e50e61 0x137422847318d46))) (q (q (w 0xb4c2b1857a91ef 0x44c08c800885a7 0x225608e88948227 0x7fe0fe81ff0b31) (w 0xa9a47cc5b30efd 0x23ee13b8275049a 0x23f6126829b04e1 0x1b4a457c329115d)) (q (w 0x7ec14448ff865a 0x334094490183fa 0xf8c336490380a2 0xa6c1788816920b) (w 0x241e2ab8588902f 0xbfc484c5670b35 0x243620584309217 0x165a487c05d070d)))) (q (q (q (w 0x244625c84ed077e 0xe1a47ac24d11e9 0xac004491387c6 0x245602e81288057) (w 0x212a48bc1b50531 0x16fc2d5484b8096 0x246e30881c69233 0x159c2cc491d8252)) (q (w 0x10bc1d684ac923f 0x248e38681269243 0x249611082290c39 0xc3a3e3c7c70711) (w 0x1f040e2430f8c7e 0x1132493c3370c7f 0x102c2294895912a 0x1f263e484ee9253))) (q (q (w 0x107a485c90b0bf9 0x192419a492b8806 0x213c094492d8bea 0x17dc3318388925f) (w 0x24ce372859a9263 0x187249ac56b0725 0x57c04c49378612 0xe442564099813e)) (q (w 0x6be0d781c482bf 0x1ef249cc55f1005 0x185a3dec49505be 0x49a49dc4b90966) (w 0x24f60e286118c22 0x6ac2fa880d0529 0x203619b89270c92 0x1a8c32787a9066d))))) (q (q (q (q (w 0x20823d4c23109da 0x21c4443887f0432 0x12542744887830e 0x24fe2ab8272924f) (w 0x13b24a0c65706e9 0x250e094870d8e1a 0xa123e3c7c709cd 0x224a2c6450e42)) (q (w 0x208c19c494781ba 0x20da411c2dd0a3a 0x1db421448378bea 0x16862d0855a9293) (w 0x13a44a5c76d0845 0x9e0138270929b 0x165a4a7c4130011 0x1f404d49518abe))) (q (q (w 0x25561d2839292a7 0xdea4abc2d90af1 0x112602283d50892 0x139a058c0b10829) (w 0x64039495987de 0x210200cc09b013a 0x85c044484182f2 0x1ca10bc16702ca)) (q (w 0x2740f480210766 0xbbc44b4021812e 0x10ca44bc5b5062a 0x1c031495b894e) (w 0x8ea075c14301d6 0xc6c18f495d83d6 0xd644ae858c92bf 0x1164084877892bb)))) (q (q (q (w 0x25862a6843e8ef3 0x1d7e274875f087d 0x1f562af87d50dd1 0x257a4b1c5250b19) (w 0x16cc429495f8b66 0x2596030814490a7 0x50a4b3c3f50a95 0x25a602f8181020a)) (q (w 0x15244b5c82709dd 0x4fc01c814492db 0x1fce3f9857c92df 0xf0c29785670bf9) (w 0x1b9421e859d0b36 0x103421849718e3e 0x25d611c834e92e7 0x10fa4bbc1a304ed))) (q (q (w 0x86410a49798e3e 0x25ee0728872842b 0xa5a4bec40b089d 0x14b42cb497f8356) (w 0x3c407a85ce9303 0x19b41c586a71307 0xdc41e283ca930b 0xf16372871f0a5a)) (q (w 0xf2e0c386d5069d 0x16324c3c65d070d 0x64c19e4989894e 0x1ffc392857c867b) (w 0x108a4c5c4910a36 0x1102234c46508d2 0x90c12f498d81ee 0x10ac014842c931f)))))))) (q (q (q (q (q (q (q (w 0x9c4128802a9323 0x5fc091402b84ee 0x210625b88409327 0x5aa4cac79d04bd) (w 0x1d324cbc5ad0436 0x21c0b5474d88b6 0x102c22b873a9333 0x267626785ac9337)) (q (w 0x140c4cfc3d302d5 0x268e06a825e9343 0x26624d2c183027d 0x134c2d6499989a2) (w 0x15a41798586934f 0x1a4434549a98a4a 0x26ae1fb85028d23 0x26b622683d5089d))) (q (q (w 0x1b1c4d7c62304bd 0x26ce291858c9363 0xcd2490c9210859 0x157c3c049b5928a) (w 0x26e61218670936f 0x11324ddc4a50865 0x114a225c44b008a 0x12dc4db49bd8232)) (q (w 0x15b423d814c937f 0x270e189834e9383 0x10b24e2c2e504bd 0x16324e3c47908e6) (w 0x64427f48bf917e 0x90c4e249c98b6e 0x11de23b87ae938b 0x2da3d7c4d30a01)))) (q (q (q (w 0x40c06c82510826 0x27360fa85289397 0x10924e7c4c30f4d 0x15bc23e49d1932a) (w 0xf442d6447d898a 0x24c10b49d3879e 0x59409e803707a6 0x275e2aa858493ab)) (q (w 0xe961d283a90856 0xa12404c2dd1011 0x15224ecc2430606 0x14a24edc23507e6) (w 0x198432449dd83e6 0x2786118854893bf 0x1e3607184570f19 0x278e20884d70899))) (q (q (w 0xa624f2c4110899 0x1e4c14c49e7865a 0x14ac2b4885e8f27 0x27a618d829690bf) (w 0x10aa4f5c5590525 0x16c439b49ed894e 0x9ca4f8c4a713df 0x61409f49f381c6)) (q (w 0x236e17d88da93eb 0xa1a4fbc6050365 0xde44a749f98e6a 0x14ea4a7c451089a) (w 0x11941c549fb841e 0xc242fe43a38746 0x3742e84465860e 0x10444e745d1881e))))) (q (q (q (q (w 0xafc0a649cf8942 0x7cc15b81d4857f 0xe8a4fec5890b0a 0x97c2bc80130b9e) (w 0xa5a1d1c25d0af6 0x27fe01f829f020e 0x1ed2500c2bf02c9 0x114a3dac55f05ca)) (q (w 0x280e044837707b6 0x1142502c45d027d 0x1432503c10f08b2 0x3ec4794a098a4e) (w 0x282e30e85cb11e7 0x1f22496c92d0245 0x12bc21f4a0d87de 0x284608d8452941f))) (q (q (w 0x1dec21f4a13895e 0x285602b81288ef7 0x10fa50bc55904e5 0x5dc40747e98fd2) (w 0x157c25b8596901f 0x286e24a84ee9433 0x4a24e1c1831385 0x122c1f64a1d82de)) (q (w 0x122e2aa843087db 0x19c250fc3cf0a09 0x15343ee4a218aca 0x108a1ddc9110776) (w 0x12a445f479d8f3a 0x102c22a88d0917f 0x27361da89cc9223 0xe924d4c5b31351)))) (q (q (q (w 0x15a435043a5874e 0x1ef60bc87bc8d43 0x57a19ec5b70679 0x8b4411415f871a) (w 0xf1625e83c49047 0x8f611e81cf047d 0x1ea211fc3e50789 0x31447843c582fe)) (q (w 0x1bc602e86f08f53 0xab4478c63b0c31 0x1c442cb81e3040a 0x1c8c33886ed0aee) (w 0x3e438986830d12 0x24da511c4010496 0x15dc38881e3055a 0x1a0c34487230dda))) (q (q (w 0x15dc0f18618926f 0xab418486c70dae 0x54c3104a2584fa 0x28942cd86ed0716) (w 0x24dc21e83710cd6 0x3ec2e385cb0b9e 0x185c0a9846a8c43 0x24dc37685970a5a)) (q (w 0x188438986890d0a 0xd741b084011446 0x188633586c682a7 0xdcc07c827d0b9e) (w 0x1b9421e843f0e22 0x54c21149378e3e 0x24dc36b86750af6 0x154a0a9c40106c2)))))) (q (q (q (q (q (w 0xab418481e311e2 0x1c442bb857b04fa 0x1c7c37286e1087e 0x54c20f86750f46) (w 0x224420f41538802 0x22462d885a68aa7 0x23c6390871f13f1 0x1cb6091872d0e25)) (q (w 0x20462a785511021 0x10fa49bc0f70249 0x1a4c26049f981e2 0x3944a344c18c2a) (w 0x251e10185328d27 0x67a0ecc1d9033d 0x37c4b24a238c02 0x40c06c813e92cb))) (q (q (w 0x116c0c88144944b 0x167e2cf855a944f 0x145a514c5370b5d 0x287c27f488f911e) (w 0x7ec1018548943f 0x26062a689809457 0x226a516c45513d9 0x774357489b8642)) (q (w 0xcca0eec5430a92 0xf42284945928a 0x6240b24a2f8072 0x12ec25e85fc9463) (w 0xfe41fb83929467 0x28de2d888fe946b 0x28e6276839909d1 0x28ee37b84570e09)))) (q (q (q (w 0x249a51ec3ef0a91 0x155c2c2492782f2 0x21e42a785d6947f 0x2d423c814c9483) (w 0x43c14f82929487 0x43c42a4a458ab2 0x17b600085ec90ab 0x291e0e781d305ed)) (q (w 0x19b20e6c1cd061d 0x2182187c4b50962 0x1c8c3cc849b01aa 0x37c14e887290c3) (w 0x292e16b89a29493 0x10c2526c35d0f99 0x6ac4524a4f81ca 0x90c07b8284914b))) (q (q (w 0x294e01e837a94a3 0x26f252ac63b0cd9 0x33c09249bd86f2 0x29662fd812494af) (w 0x71a52dc51d0bf9 0x10243384a5d8f7e 0x298607c843e94bf 0x28b23bcc40b0ef1)) (q (w 0x102c4c84a2d8816 0x42409d4a63894e 0x1dd63ba833294cb 0xcda533c5cf0cb5) (w 0x180c30c4a6982fe 0x1584242857694d7 0x29be087829694db 0x71a538c10908a1))))) (q (q (q (q (w 0x187c35c4a7380ba 0x96e12d83388d73 0x29d61f784b709cd 0xce24bcc0ed12f1) (w 0x1cd434a492f925e 0x22a44a746958e66 0x1ffa399c1850212 0x33c2e44a779016)) (q (w 0x29ee0ca850c94f3 0x24aa53ec36f121d 0x2f4092492b890a 0x2a0617385fc94ff) (w 0x171a541c05d0711 0xcca542c6190362 0xb442bc4a878462 0xe6c2904a898ac6))) (q (q (w 0x2a3629786189517 0xef61de83c10705 0x1872547c11b1165 0x13ba548c30505fe) (w 0x8142a44a9382f2 0x2a5e07d85c6952b 0x171a54cc1e30a95 0x3d40924a9b81ae)) (q (w 0x134c51b4a9d8096 0x2a7e0aa8332946f 0x12f421e83c312a1 0x23d618c88f49543) (w 0x70c0e381fb0365 0x2a8e02b81c683f7 0xd52552c1c90365 0x7640e24aa7843e)))) (q (q (q (w 0xdfc09241d98386 0x10042128aa98882 0x2ab61b8838a9557 0xd5436886790531) (w 0x92430e4aaf8b6e 0xd841b887cc9563 0x27a614f89e89567 0x2ad617885b706b1)) (q (w 0x1b1a4fbc9f70c31 0xc6c14942b18562 0xc5c0ea4ab7853e 0x12643e643118622) (w 0xe2a18bc0d3090e 0x64455a4ab986ba 0xb541314abb8542 0x15941c54abd832e))) (q (q (w 0x2afe2ce859b0786 0x2aba2f6c0350bd9 0xc641a94907920e 0x24261838908955f) (w 0x1c9e12181970e4d 0x19aa560c5250a19 0xab42cd4ac38b9e 0x80c2a342ad8ace)) (q (w 0x1b1a562c225038a 0xa7c09f4ac78cde 0x8ac11286189593 0x125c242866c9597) (w 0xe2c30481b2959b 0x160c28641b386e2 0x182655c841e8b07 0x2aca55cc2a104ed))))))) (q (q (q (q (q (q (w 0x16ba567c35d06e6 0x152a568c16b07ba 0xe7e373838b073e 0x2b4e0cb82e104c5) (w 0x18822f3c0f90bcd 0x16aa310c2850b26 0x13c1c24ad58636 0x16445634ad786e6)) (q (w 0xc5e06083168b23 0x22aa448c5371121 0x225c1a948ab81f2 0x152a44bc2a10322) (w 0x180c5654ac78462 0x2b6e0bb84ee95b3 0x67a158c2490561 0x87c1a741e183c2))) (q (q (w 0x2b7e180861c95bb 0xc52570c4650981 0xcbc0ea4ae385de 0x214500816a95cb) (w 0x14943bf4085820a 0x2b9e2a7825c9403 0xb2e16582d50c39 0x110216acae70af5)) (q (w 0xcbc4cb4ae786e6 0x2ba61978a28932f 0x2b9a4cbc99711b9 0xc8c0ea4ae781f6) (w 0x3b43a743238652 0x251c180878495d7 0x173c3044aed8a66 0xdf40ee4317862e)))) (q (q (q (w 0x34c06083168c13 0x29361b08a4c862f 0x2882577c52f0b31 0x14bc2a2466b8cd6) (w 0x17ae2f5884c9443 0x19aa426c8d312b9 0x19ae1b08a4d0b9e 0x224aec1070421)) (q (w 0x2bce08b8af18222 0x152257ac0c90ded 0x543654827904e 0x233e34788ce802b) (w 0x1004420848f1295 0x2bde26883929297 0x53257cc4d90725 0x1a2455544d989b2))) (q (q (w 0x18c431b876b0bf2 0x2bee25d83168d13 0x261e11f8371130d 0x1b1257ec5c7061d) (w 0x1db453a4aff8c9e 0x7fe0ff8a209603 0x296a510ca590d15 0x2bfc19b4a598a36)) (q (w 0x80e101859894b7 0xefe2a583bf0a89 0xe4a498c931024d 0x2be257fc4c5099e) (w 0x14941894af989c2 0x2942581c58706a6 0x19f2582c0f70d12 0x97a583c6f70936))))) (q (q (q (q (w 0x1e8c5554b098e6a 0x188c315871f0bf2 0x2c2e12185d69557 0x252a586c0470011) (w 0x12142fe494b81aa 0x5cc3fa4b0f892e 0xa623fac7ef091e 0x1db42734b118652)) (q (w 0x15bc44d476d8846 0xe9c4e98b138726 0x134c0c584ff0a06 0x13141c94b158642) (w 0x1c6e416871a962f 0x292a58cc0f71089 0x40414a4b1b8f32 0x2c6e58d8630963b))) (q (q (w 0x162c58fc5230725 0x1a4634887129643 0x1d942db84b70e0d 0x2bf2591c5750dfe) (w 0x12a41c943ed87da 0x12841c94afd8942 0x2c9e1bd8516964b 0x169a56fc2fd15bd)) (q (w 0x1e745254b298a6a 0x1c2a3cec47f01aa 0x23fe25784b711fe 0x27444d883611585) (w 0x2cb618983529657 0x1fd625b84010fe9 0x139a393c19b0e4d 0x82c3684b2f883a)))) (q (q (q (w 0x18e415887269663 0x66c561867f0cea 0x19fc2ec825f04c2 0xdcc42142b18486) (w 0xc2430f48438362 0x188412f8ad3055e 0x18e42ec80a3050a 0x108c3a7867f0cea)) (q (w 0xdea051c2430802 0xd6c2a942af8082 0x22f2599c50d1587 0x2c0421148bd80b6) (w 0x26a418a4b018802 0x2cde02d881a966b 0x15a42d483d90da5 0x2ce642d83128b53))) (q (q (w 0xd4a59dc35306b2 0x2c0255acab51672 0x285259cc0d5091e 0x33c582417d82fa) (w 0x17ec0df8124942b 0x2aac3f4868b0f0e 0x100407b82430e26 0x288438947e9819e)) (q (w 0x2c1629585469443 0x187c09286210be1 0xa1c3c38197037e 0x1a2455583070612) (w 0x100407b8243142a 0x492310c7e9019e 0x2b4c31646899236 0x1f4450088dc8f0f)))))) (q (q (q (q (q (w 0x2cb23f4c6d3065e 0x1c9c130491b8316 0x285641681249403 0x1d3c01a80f90561) (w 0x3543f7848f0baa 0x2aae20084b70bab 0xa8437c829f0df6 0x11b41c94b2d8dee)) (q (w 0x234c3bf874b0762 0x1b4c42985a90a6e 0x1c2a59ec9a9062a 0x1752596cb3d165a) (w 0x2cb43b28b230802 0x1bec15086f90aea 0x26e22eac6f7053e 0x2b4c2ae86190c76))) (q (q (w 0xc2423f85d90b12 0x1d3c3458683060e 0x90c200843f0d22 0x28c158469181aa) (w 0x90c42180d50e72 0x8341aa40a38802 0x4cc18981d502d6 0x16244e485250ada)) (q (w 0x12bc051847f0b1a 0x28e0c885b70d22 0xee4348c5231269 0x121c526858d0b12) (w 0xac4211842508fe 0x100405180fb01f2 0xa7c37d80d50b6e 0x1822051c2a10df2)))) (q (q (q (w 0x1c4c2208595097a 0xac61ae8401050a 0x2b3c52684bd0ff1 0x108c24382b101f2) (w 0x1c7c35f87a315ce 0x188c314862b0e42 0x28c16489d104be 0x16dc59e870b01aa)) (q (w 0x15d420085d50e0e 0x1bec15086f90486 0x29d2051c6f7053e 0x60c55745d59052) (w 0x3542478aea8c13 0x20a617983110c86 0x1c2a49ac1b90011 0x18224dccb3d1556))) (q (q (w 0x1bdc4dc86fb1052 0x2cf438584b70146 0x60c1788b3a9053 0x28c37b88290df2) (w 0x1a5c4bc813e9053 0x11fc56149798172 0x1b44286805b07e6 0x82c29281e50de6)) (q (w 0xd4c1ac891b10e2 0xac407c8ace90e3 0x1e8c1c38739090e 0x1c8438f86630d7e) (w 0x274431186290c56 0x16c1f980d504be 0xbcc17587e30fd6 0x100412188710592))))) (q (q (q (q (w 0x11fc59942b18aea 0xc44368852503ca 0x82e1a983590416 0x234c438c1071199) (w 0x1bcc02d83f30416 0x100415886fb067a 0x82e0c88b3d0e16 0xbc455d885b1235)) (q (w 0x20a4383820b0df2 0x2c02105c0a30dee 0x123c2008a7512f2 0x2c8c383845d0306) (w 0x28c10585b70eca 0x15d421a84170dee 0x82e59c87068147 0x214a158c8d306a9))) (q (q (w 0x20a659a88d30a6e 0x5f2429c18310e1 0x1fbc379867f0bf6 0x33c2008753030e) (w 0x58c263874482fb 0x2bcc387485b82d6 0x1fd437c48718632 0x1dfe291877e8feb)) (q (w 0x268248dc82d04c5 0x2c94483497989a2 0x119c5594907917e 0x2cac21e873906ba) (w 0x90438f87a313a2 0x1e1c14c86230c56 0xb2446981f9036a 0x25e448344678802)))) (q (q (q (w 0x3c423387f50e0e 0x117c51080ed01ea 0xc640be8435082e 0x33c02e86210df6) (w 0x119e051811f0df2 0x17ec38f80ed1551 0x154c33f867512f2 0x12a41f087390726)) (q (w 0x13fc281847f0942 0x100425784b70e0e 0x47c21a841708be 0x188437d831908ce) (w 0x1be4067805d02fa 0x82c37c417d8146 0x28820bec17d0b6e 0x3dc02e811f15ea))) (q (q (w 0x49423f88468417 0x1c1c3a98af509fe 0x100410584af096e 0x47c21a841708be) (w 0x82e05180f700ba 0xd4c10f816d1239 0xbc40d1831106a2 0x205c0ca829b00ba)) (q (w 0x47c10586fb15ea 0x2a0a105c17d0146 0x1c7c3318697165e 0x3dc3898a210d0e) (w 0x9c438446780ba 0x119c37d829b049a 0x2c8c38383ef05e2 0x5f4051820b0b6e))))))))) (q (q (q (q (q (q (q (q (w 0x1d9459e870a8147 0x28e37f80a30aea 0x50a0bec32715c9 0x191c199420b820e) (w 0x1a6448183ec864f 0x1dac07a80f10bf6 0x100421188450cfe 0x119e182862c87db)) (q (w 0x27842a2839b0d5d 0x12e02581268737 0x2b1a12bc17f04ad 0x2af41cd46218a32) (w 0x19fc33d85d90d7e 0x6d4588439b8462 0x1740b8892e8e27 0x193c2ca83328f0f))) (q (q (w 0xe6e118867f0736 0x227a0f6c1ed0a19 0x1fd61f2823f0a5a 0xb2a423c3eb0705) (w 0x5e433b4871844e 0x1be411887ef05ae 0xce233bc4010146 0x252c05147738ee6)) (q (w 0x240e3ba8262913f 0x241e37c82d70145 0x27f42d585a9162d 0x1d6c2c28a470a46) (w 0x1caa3adc5b10ad2 0xe4c2ad84cf0a6a 0x1e7425084a90482 0x19dc38385b10eb6)))) (q (q (q (w 0x100405186f90662 0x1052267c70b0ad2 0x97a05ac0b508f2 0x191c37287991076) (w 0x59a23cc3330c8a 0xe4c2ad84d1016a 0x1e7425084a90482 0x28c2008435082e)) (q (w 0x1f9405a82c68cef 0xdf4563475b84a6 0x18a438f86bf087a 0x90452589d10c46) (w 0x14943ad81d50e26 0x10d420b858b0a32 0x1b3a3adc0a30802 0x7141db860d06b6))) (q (q (w 0x13cc09e8049011e 0x148c1fc80ab0b0a 0x131c0448393082a 0x6e40b3816309a2) (w 0x156c14c80b50356 0x23e0c28107082e 0xbdc1ad852503d9 0x23c120825313a2)) (q (w 0x10d433b875b148e 0x41c17d84010662 0x1e1c37b8479030a 0x241c44f87070462) (w 0x23e37c80a3099e 0x184c055c04f0389 0x1ce43a7867f01fa 0x121c24c861681fb))))) (q (q (q (q (w 0x18ec4d8824701fa 0x75c54886190b9a 0x1c4c14c81d50356 0x23c2ab855d0ada) (w 0xbec17f8305020e 0x9e43fa840108f2 0x241c11887870dee 0x23e05186f9099e)) (q (w 0xc8c481852514f5 0x164c19340fd85f6 0x7b652589b10f32 0x28cc305852f040d) (w 0x13c0eb81c51522 0xa6452681d50356 0x90412382450e26 0x1d405a81ed10de))) (q (q (w 0x19bc07e816b02ce 0x10941ad835d0c2e 0x12ec1cd8107030a 0x1e1c37b808f095e) (w 0x1fd42ba8435082e 0x227c38384010462 0x1be405184cf120e 0xc0c3ba825e809f)) (q (w 0x13c37d408f8486 0x1be42678907011e 0x354027c0a30462 0x3ec42140fd8df2) (w 0x20c10d8b2683db 0x115c42a4207810e 0xbde1268a4884a7 0x226a193c45514c5)))) (q (q (q (w 0x92c2f3439b8b6a 0x161624d8810899f 0x225a2c9c4cd0e65 0x1c04245cd8b6a) (w 0x179e2da8b14810b 0x54a103c213040d 0xf944c341538abe 0x6ce1b981b28cef)) (q (w 0x257a267c409099d 0xb9443046cf853e 0x164e22c85928e67 0x2532042c3910109) (w 0x22444fe43ed87da 0x17449b46d38da6 0xfb620083ec8e9f 0xc8a3adc4d30fd1))) (q (q (w 0x1543e647758346 0x155c14c479d87d6 0x1f962638af68f9b 0x24d23f4c1710ded) (w 0x6ac3c9481181b2 0x21ec076864d0f27 0x2454118872d0bf2 0xfac519472d849a)) (q (w 0xc142ca81df13c2 0x193419b833905fe 0x17dc2fc891d0d7e 0x1cb448a823100ba) (w 0x13c37d870b0146 0x28c37b81710dee 0x844408829483bf 0xa7412682f70d1e)))))) (q (q (q (q (q (w 0x13c37d81df0423 0x1fe41bf81c483bf 0x184c335868504fe 0x1e0437786e90dd6) (w 0x3e42008a4d0aca 0x9fe18186ab01f6 0xfac2e380550aa5 0xb6c4b8861905ff)) (q (w 0xab42b2852f02b2 0xcdc19987810b3a 0x19fc33a864f0dca 0x3e407d827f084a) (w 0x1fd418184010d56 0x28c38581df0462 0x198c423838a84ff 0x109402a867b0b9e))) (q (q (w 0x3ec21d8a4d1066 0xcca156c40101f2 0x1914211833702b2 0xdfe31887210ed6) (w 0xb6c30c82ff1465 0x193c19b833302b2 0x6b452684250cfe 0xa1414482490362)) (q (w 0x12ec156837f1156 0x77c181840104fe 0x1c2c05182310fea 0xe0c3ce838483bf) (w 0x28dc247870684ff 0x160437b817f07da 0x1bec51b8707009e 0x48a156c0a303be)))) (q (q (q (w 0x1ae429942ff82e2 0xbf4180837106ff 0x1fe451e8ac703c6 0x1c7c35f8339066e) (w 0x1a8c34b869d0c9e 0xfb61f7823109da 0x187a299c0a302f2 0xe7c0f182fd0602)) (q (w 0x1afc19c83370842 0x1a6434e864f0ed6 0x5e4277882b0d46 0x14cc25a84b1091e) (w 0x8c40ef858f07de 0x1d6a0f1c2ad0146 0x78c38382ad8b62 0x982027c04f03be))) (q (q (w 0x2a7c19b41df8336 0xe7e57a804e83c7 0x123c40285ed0ebd 0x9e406980c102f2) (w 0x28c25b804f0802 0x24940f14421823e 0x1a8c3b8864f059a 0x21040bc848f0b96)) (q (w 0x28407d84b701a6 0x108437d83030d56 0x1c2c25b80a3073e 0x233a050c04f0e0e) (w 0xa7412682f70656 0x14ce030813c8843 0x193c2d782fb03c5 0x25b425786a30a56))))) (q (q (q (q (w 0x13c1f783ed09de 0x5e411885690b1e 0x108437d848f0146 0x13c05c80fd073e) (w 0x9fa050c7070142 0x2bec355427f949a 0xab405043ed8802 0xab614e895c8143)) (q (w 0x9fa18bc565062d 0xc5c2cd84bb0876 0x1dac3308ae707da 0x191c324871f0dca) (w 0x1bec18181e30c8a 0x1c2c3fa80c1055a 0x28c11880fd0142 0xe7c02780b90802))) (q (q (w 0x28635f8634809f 0x28e11682270c3d 0x3f63e888e503a9 0x1024078872f0245) (w 0x9fe16b833883c7 0x8c448a85f90c9a 0xc5e37b86f902e2 0x18721cfc82709d9)) (q (w 0x20a43a543ed8bba 0x1741f789428843 0x5cc47f86f70b03 0x2c8c2c0459d8dee) (w 0x1bdc18b86fb0b3a 0x1b422cec6f702e6 0x18b22eec355046e 0x65c295877b01ea)))) (q (q (q (w 0x98c0fc81b5115e 0x177416488d3068e 0x17cc3cc85b7067a 0xc642f886e50e3e) (w 0xd6c0ca88b48bdb 0x22f448e854b0c6b 0x19ae02e823307e6 0xa344e08a430ab5)) (q (w 0x1f40b581690222 0x17b417588d3095e 0x16dc3a983190bba 0x1c0c25384210e16) (w 0x1bfc383833d009e 0x198c33586f3051b 0x1be448a85f70d7e 0x81c42d87128bdb))) (q (q (w 0x177409288d301da 0x1c0c2538435051a 0x17438385b7009e 0x1bca146c6ff0632) (w 0x5b414686ab82de 0x1bec2ce85ed0df6 0xa3618b86f90dee 0x13b218bc05d1015)) (q (w 0x6d40ea43bb8776 0x17b629289888b3b 0x2a4419a8871066d 0x1c4e03f816a8d73) (w 0xf3c04e472d89a2 0x1432397c07f02d6 0xd623a5c52306ca 0xe4a3b8c3531662))))))) (q (q (q (q (q (q (w 0x2a423c0c4a30956 0x148c39b479d845a 0xb3416d861c8ff3 0xcd43ce8338900b) (w 0x101c2b2846a8f3b 0xb8430e446b8976 0x134c3694565859e 0xb2a369c5690b62)) (q (w 0xb2e35c879d0392 0x1b9422188a70ef5 0xc842d446b98e3e 0x1b4e369870a8f3b) (w 0x1d3a405c1730245 0x1b4a31bc6370bf2 0x13c38184a713b2 0x9fa369c0f70c6e))) (q (q (w 0x264c2fc864d0462 0x1bfc369870702fe 0x19aa13fc28d01ee 0x4942fb86630d7e) (w 0xbac3f5805702de 0xbec3a9877106ae 0xcc407b863714a2 0x1c0c25385b709ca)) (q (w 0x10245004357809e 0x6c425b8307087e 0x1e0231bc243050e 0x1d9438584210b52) (w 0x1c7c52882fb0c6e 0x17cc2f887990e42 0x1c0c19880f70aea 0xd5c383880b009e)))) (q (q (q (w 0xa3407b8279054a 0x9fe37b86f904fe 0xe4a146c5590531 0xdcc38c435786ca) (w 0x31c13f45a9809a 0x12e07a804a84ff 0x1be22d4c0f50b51 0x65c505427f84fe)) (q (w 0x96e12d81c68c6f 0x18da335c40d06ad 0x14d41ab46378486 0x193c309825a8da7) (w 0x1c36386812684b7 0x1c6625d8407087d 0x152c2a4851f1519 0x147e3368acb07d6))) (q (q (w 0x2412405c40914c1 0x204651c84ed11aa 0x1e12413c27f0ded 0x17f2414c309035a) (w 0x8c43b9482b8926 0x119c23c477387de 0x10342ad4467957a 0x28d44e0828b08f3)) (q (w 0x129c27e8a3102d6 0xa32145c00900f2 0xebc037842b0646 0xa2c3f283f9012e) (w 0x1bcc4b4807900be 0x116c253816d02ea 0x36c00481b90d1e 0xa2c4b4406f81c2))))) (q (q (q (q (w 0x61404284fd07fa 0x1a3c22d84a7095e 0x119c07080db0012 0x1e6413181950e96) (w 0x8c403783390c8e 0xb5c3858009005e 0x1c1c05c80db01c2 0xf6427e406f904e)) (q (w 0xe2428b83e106ae 0x6e409e8049007a 0x116c219835b0216 0xa2c0c786f28517) (w 0xccc3248661117a 0x240dc829905f6 0x116c219835b0d1e 0x103416b836b0462))) (q (q (w 0x10b42198559081e 0x209c38384a708b6 0x234c3b8406f80de 0x6442db829f119a) (w 0x50a145c4a70dfe 0x41c1454467853e 0x1be4383882700de 0xa2e03c809680df)) (q (w 0xa8a3b8c98f0df5 0x23a419c33100de 0x1c2c37d82d70462 0x1bc41989f50172) (w 0x252037c82708b6 0xe943f2483380f6 0x16dc41dc9c90a0a 0x116c25386ff0322)))) (q (q (q (w 0x1be37c806f104e 0x1cf606d80e10e79 0x103c4ad836b0011 0x209c22d873d11a2) (w 0x1be0378827020a 0xa142cd84390b21 0x172c1838567123e 0x90c47986e50e4e)) (q (w 0x1be03787068873 0x98a2c8c3110c85 0x12405c81c70f7e 0x22f2420c143027e) (w 0x13cc0b5484386b6 0x182614f8608908f 0x1be027806f0e05 0x138457c87810ff1))) (q (q (w 0x48c416898e8ff3 0x21563128122905b 0x17c43cc871f1611 0x5aa42dc1230be6) (w 0x1f4397816309c6 0x218602c86f289c7 0x4a23eec5510fb9 0x1e6c1c348719236)) (q (w 0x2402f88328f37 0x116c0c88a1e9067 0x5a4056814c912f 0x29407340ad82d6) (w 0x1d9e3b38a509137 0x129c22d81911075 0x2c7c4eb89ec9077 0x5aa44fc4a706ae)))))) (q (q (q (q (q (w 0x124c27740418082 0x88419b48af87d2 0x7c400c4221860a 0xa7c42943058136) (w 0x22f60dc829090a7 0x2b7a156c0e30559 0x233619c8335045a 0x4ea1e5c1d10795)) (q (w 0x1443c848cf80be 0x1b9438f83ba80a3 0xb6c11483388777 0xc641e586428453) (w 0x18d40e343cb853e 0x8cc02d88c50a96 0x1e460d2850c8c6b 0x13b427484830dcd))) (q (q (w 0x231607c8a968dcf 0xe1c1c1800f06c5 0x239608b8008801f 0x20120c7c18f09f9) (w 0x45c14c48058f52 0x240e20489f891ff 0x5a2482c2331545 0xbec28b83dd07b2)) (q (w 0xa1c142814d0356 0xf761208251049e 0x1d563d487550b95 0x14323d4c1b911fd) (w 0x1bea47fc1a706d6 0xab63858303055a 0x22f40da87d11139 0x203417d870f0522)))) (q (q (q (w 0x21f2387c24d02e2 0x17e42e1864d0f26 0x11323c9c2310bee 0x46c396480d93d6) (w 0x241e1ab842a913b 0x108a48dc3ff08a5 0x6b4542491d8f8a 0x19b249ac283124b)) (q (w 0x255a49bc5c70912 0x1b9437185990a7e 0x97c04786230bb2 0x972047c55f0486) (w 0x90c31c85d90c6e 0x131c24f84fc9287 0x13444cf84fc9297 0x255e0878298929b))) (q (q (w 0x223606a89951119 0x1e7e0cd83610f3d 0x25761c7839107f9 0x128427f818909f6) (w 0x90c58d89d889f7 0xfb4034495f8df6 0xc4448b81d480d3 0x1f436a82b087db)) (q (w 0xc6408d816b07fa 0x273c1c783910296 0x130c25085b70a02 0x90431242b18316) (w 0x6d407682910242 0x131456a41218b22 0xac615887048c4b 0x12841e4811f104d))))) (q (q (q (q (w 0x128615885b70ad6 0x16dc37b883b0e05 0xac6158804f0942 0xbc40d1831106a5) (w 0x16dc41388170536 0x189c14844a18316 0xc441a8823b0c4f 0x93417885b70346)) (q (w 0x205e14d833d102e 0xc9c44a84c9113d 0xac4382840b08aa 0x128625087030b6e) (w 0x128441dc04f0e09 0x17f411181ae912b 0x97c167835d149a 0x108c2a884050806))) (q (q (w 0x1e643b585c315a6 0x4a436685f30bee 0x11fc57e83b902de 0x151a0d7c0cf00ae) (w 0x6ac1f9890f114e 0x163428c8233038a 0x1e6402b825f0592 0x198c2e185b7019e)) (q (w 0xfcc58242238d7e 0x148c1c983770a2e 0x6540d5850d0a32 0xd6c1198905038a) (w 0x1afc1118551084a 0x33c3b580570b86 0x17dc50e4223835e 0x33c02b82b10446)))) (q (q (q (w 0x128444a829b0df2 0x1b3601f87cc8447 0x33c11185f31439 0x15c250829b0df2) (w 0x189c36842238de6 0xd462c483510aae 0x15c0b783190241 0x48617886f880af)) (q (w 0xb2417988d300ae 0x12842db8af506a2 0x205c37c40578632 0x12841118057035e) (w 0xbcc1f640578de6 0x148c2c68a3f05d6 0x141426484470726 0x28d40c985b70a02))) (q (q (w 0x6be44a80570562 0x6bc57e83191139 0x1bdc44a80570326 0x6be2ce851680af) (w 0x16dc19e88531099 0x88e02b8191053e 0x205c037883b0e01 0x6443678223094e)) (q (w 0x3aa158c4e500ae 0x11640878ac91152 0x129c19e88170562 0x15c0c8829f0446) (w 0x13241bb8a7080af 0x13fa075c45915fa 0x11640c880eb099a 0x4244a740eb8b6e)))))))) (q (q (q (q (q (q (q (w 0xac626489aa8447 0x248a19ec4c309f5 0x2bcc14c435180ba 0x2b7c4a243ed849a) (w 0x162c2b485bc888f 0x64c04e44a18b1a 0x7440e9823a89f7 0xd5c252842a8b3b)) (q (w 0x11de23b82be8c4f 0x104c12a8115016d 0x1b3e1f98634816f 0x148630f86b10a41) (w 0x2962358c9330c89 0xb4c2bd86d18ac2 0x158c3684701892a 0x205e16c83328da3))) (q (q (w 0x1d9a0bdc17b045d 0x29ec131422f8486 0x213622c85028ecf 0x143225fc757097d) (w 0x30c54d47578a46 0x85c1eb816490a7 0xfbc50d421788a2 0x227652c8542912b)) (q (w 0x21362da84cb1099 0x139a482ca5b1479 0xc1c48f49179292 0x248e1848a58923f) (w 0x1c561ae851b0e29 0x22ca499c3b10a19 0x62c45148b38996 0x25261d384fe928b)))) (q (q (q (w 0x1eba4b8c49f09fd 0x1c523d7c5b50316 0x3342e54715892e 0x17452b4987817a) (w 0xd4c3cb83589327 0x265622a842a8f2f 0x6ba4cfc48d09cd 0x79446149a1842a)) (q (w 0x13440c2808483cb 0x26ae264844a9187 0x1d82225c4c30895 0x11ec1c947618322) (w 0x23ea4dcc3770ab6 0x69c47f829b13ba 0x143247dc24d10e6 0x270613382c38586))) (q (q (w 0x10c42aa840d1641 0x1c0c13582670f02 0x21ba4e4c04f104e 0x27224e8c5d1081e) (w 0x7540d7853906ae 0x16f24ebc56d0ad6 0x162c2c38535094e 0x145c28585091392)) (q (w 0x275c43280090372 0xa9c13381a3034e 0xfb619183ec8b7b 0x69c4e4c0090372) (w 0x11e62b7847893af 0x18043038aa5033d 0x3dc07885c10b96 0x4a409380330026))))) (q (q (q (q (w 0x8c402e887d038e 0x15f43dd87ce833f 0xb52300c2df02e2 0x223216ac7990e46) (w 0x18440e3460785ca 0x1c3602e870c8c23 0xf4e04f83d30129 0x24123fdc2d90ff5)) (q (w 0x8c440b488d8462 0x12d41f186d8902f 0x27661898adc920b 0x113c23683d506ad) (w 0x224a1eac40b129e 0xb94131489386ee 0x127c4b949eb818e 0xb9c28e857c92e7))) (q (q (w 0x27b62dc835285cf 0xce21cbc39706c5 0x27924fac2df02ea 0x135c1ab49e58986) (w 0x26dc1e3859893f3 0x2fc01986e5126e 0x26d424e86450026 0x217419a87fb0ffa)) (q (w 0xc0c2af82430f06 0x13344a7403385be 0x1e0e0d587a4878f 0x26ea3d2c4b71271) (w 0x1f544db47fb86ca 0x44c4a747d585be 0x24e600180e6926f 0x139a300c49b0c01)))) (q (q (q (w 0x2d443747d78fae 0x26de1248924936b 0x166a18bc3170ffd 0x27e22cdc1c30502) (w 0x46c40649bb89ba 0x1a54388480d8632 0x27e6115854a8d2b 0x21bc2ad847b0ae5)) (q (w 0x220c41e874e9403 0x113423a855a907b 0x156a23ac0a50152 0x10bc23883d5015e) (w 0x142058475085a 0x14c02685c6815f 0xf561d384ac809b 0xf3423ac72b0e39))) (q (q (w 0xfd43dc44ad87a2 0x61c03e83048e3b 0x16cc3ce4305846e 0x190e4ba86428e57) (w 0xdd23dcc35d107d 0x20fe1c183890062 0xf8e25c83e309cd 0x113a441c1f100e5)) (q (w 0x45414a444f86f2 0x38446b497584aa 0x24e6003893891af 0xe5e1c383970709) (w 0x2432505c0790135 0x8642d34a1b86d6 0x27f62b485ab13fa 0x176406a87c50fdd)))))) (q (q (q (q (q (w 0x1f1634c876b0d46 0x14ea3f7ca3b0859 0xc0c19b4a218432 0x941d7836c946f) (w 0xebe25b83ba804b 0x1bda1ddc2190531 0x180638186ff0c02 0x149c29183250ae5)) (q (w 0x143251fc38f0582 0x9ac05b4a478eea 0x1fb620887ec816f 0x69c1c983690ead) (w 0x193c0b883368eaf 0x8c402e83850cce 0x291c1ad86ff0dee 0xa7414c852305f6))) (q (q (w 0x25d408a83930536 0x9343f687570012 0xddc1bc851306de 0x18063008708948f) (w 0xda42868a498a32 0xa6c08a8009034e 0x144c12682910532 0xc8a528ca4706f2)) (q (w 0x143252bca510a4e 0x29860d38a5b86d2 0x25d4126828f13cd 0x104c2ad82c10ae6) (w 0x93452b8a610012 0x291c1c783790a26 0x27742864a5194a2 0x69c43980270052)))) (q (q (q (w 0x144c1268975161a 0x1e1e118878694af 0x298e37b86ff15ea 0x29ee14d8a718592) (w 0x17442bc8570f9d 0xa453d8274950b 0x295c12681a70a1a 0x143253dca4714a2)) (q (w 0xdb420989b9016e 0xde41268a7b0012 0x29245238a5114ae 0x291c5288a570536) (w 0xa744ba8008816f 0x2dc381497585ee 0x2de289837912ea 0x93414d83190521))) (q (q (w 0xa7458e8b0c92eb 0x24b2523c24d05ee 0x1bd437e80c902e2 0xc941648573009e) (w 0x93419582710622 0xb0a160c2c105f6 0x240d380270052 0x156c16080a512ea)) (q (w 0xdec07683910162 0x9341488047052a 0x11e05b8513148e 0x1464382804f0c01) (w 0x69c01480b18a1a 0xa453882748053 0x4440228009034e 0x2dc2898a47049a))))) (q (q (q (q (w 0xa5638180470536 0xdec1c6836d0161 0x3a2058c005000e 0x298c16482750052) (w 0xa6c05b8a470162 0x9342898703008e 0x93414a82990eea 0x11457840298a26)) (q (w 0x69c0d183230532 0x6242304047849a 0x160c0a6843302d2 0x444004836b11f6) (w 0xe441eb821d047a 0x1124022837b071a 0xa4414c826904ce 0x143c12681d30652))) (q (q (w 0x144c523802912ea 0xe3447d8af08163 0xa64134804506f6 0x291c014824d0522) (w 0x11605887d10a26 0x17419989df0709 0x14341ad82310dee 0xadc0ea81a303e6)) (q (w 0xb24058804505f6 0x1162898a4706de 0x4a2058c513008d 0x8760b880b78f26) (w 0x9d405c80e515e6 0x11437b805d0162 0x144c5238029049a 0x11e023850c808b)))) (q (q (q (w 0x144c4ba80450dfd 0x11c41d88392808b 0x11a058ca1b11fe 0xa644dc8365147e) (w 0x2c400481150ba2 0xddc20586930ab6 0x144c014804506f2 0x137c2b94029849a)) (q (w 0x102c1b284310956 0x13741c9404588f6 0x2744229847b008a 0x156c01481150ba2) (w 0x2772022c24d0816 0x23fc13a857f0762 0x2882023ca1b034e 0x145c14c83d90b4a))) (q (q (w 0x2c608e81b908a6 0x112023c0e5008d 0x2c4023800901ba 0xa4126840b0ab6) (w 0x68c17a8274808b 0x6bc0da83ba808f 0x2c6014824d03aa 0x1c2443e87c110ed)) (q (w 0x6ac37f82310dee 0xa6c14e857313ce 0x11ec058832b008e 0x37412685d113a2) (w 0x2684410411590ca 0xa6c47e832b05d2 0x75208ec029049a 0x45211ec2bd1342))))))) (q (q (q (q (q (q (w 0xe4429d41118222 0x15bc36941158ae6 0x240dc8517022a 0x9d40f989c111fe) (w 0x9340e781d10346 0xe4a08ac1110052 0x6bc0ea874b0a72 0x15ac2b680470b7a)) (q (w 0x1c1414e8029049a 0x23ec1f641cf808a 0x144429b8573071e 0x7ce01481af03aa) (w 0x7cc15e89d704e9 0x44414e81cf022a 0x9c208ac24d0ab6 0x156c08a832b047a))) (q (q (w 0xe4a08ac029049a 0x103413382f90e96 0x9d40d388e4839f 0x75410a8539039e) (w 0xa412681af0162 0x67a08ac1150222 0x21dc324860f0bea 0x67e118825902e2)) (q (w 0x67c38485bd0e95 0xa438286f70dfe 0x8b40e6419f808a 0x68c50441af844e) (w 0x14ec19287a8839f 0x9340dc851703e7 0x4540e9838d0052 0x8b608e8365039e)))) (q (q (q (w 0x2417b819f10e5 0x444126811d045a 0x9340e981f2833f 0x7cc08b80b083e7) (w 0x39400481b90a2e 0xe340888029033e 0x237a08bc365039e 0x67e18888210346)) (q (w 0x7ce1c984791441 0xa3c13a80b90439 0x93438785bd0fa2 0x114382819f0052) (w 0x21da022c23100ba 0x157c2cc86ef0c9e 0x1c2c11880450e12 0x67c37f81f30a6a))) (q (q (w 0x45c12682fb0432 0xa40dc85170a56 0x11637b824d0f52 0xa74085c10b1191) (w 0x452022c24d008a 0x47413a852505da 0xbdc0d388ff11f6 0x45c022800901ca)) (q (w 0x67a022c111049a 0x93414d88bd042a 0x44601481b90a2e 0xba441082ef1341) (w 0x23d40528009004e 0x93414d811d0222 0xb7c53140278052 0x1c2402286ff0e06))))) (q (q (q (q (w 0x2722014c0270422 0x2da052c1a70346 0x93405c817100ba 0x84437b80270dfe) (w 0x156c20980a4804f 0x2c4176856d04ea 0x1c141268027008e 0xa40228703009e)) (q (w 0x1c0c02787050236 0x2b02013c029008a 0x3542c240298346 0x175c38440458bae) (w 0x1c0a023c7030df2 0x64c15840a59076 0xbc42db8ab48163 0x83405640b78316))) (q (q (w 0x2872056c59d0476 0x12c2e34111818e 0x414467404b80a2 0x9c4128800880a3) (w 0x2b9a08ac277034e 0x16c44fe41178aa2 0x1c4410289508237 0x127c2528392823b)) (q (w 0xccc3dd87f0833f 0x119a0f9c30305be 0x1334547420d820e 0x8560c4872c8423) (w 0x189210cc1911099 0x1044225421d8ade 0x8ee26d84ac845b 0x11d2106c1830419)))) (q (q (q (w 0xb94022423d89b6 0x99e08383ca808b 0x1e7a134c3711209 0xe441ee428f81ae) (w 0xa5652a86708523 0x1d0a08dc4cb0235 0x37c55c429b85ca 0x13344a488a2853b)) (q (w 0xade23484be8563 0xb060bf83510d81 0x90c14288c704bd 0xbb626389708587) (w 0xbc627f83a70a05 0xa2217ac537100d 0xeba17bc87d0c5e 0xbe62f885fb0d46))) (q (q (w 0xc8e206849f0e99 0x38c46b801d142d 0xca60c08050864b 0x108c20184051499) (w 0x1334517432b8852 0x27d2199c4590286 0xdc44894351846a 0x7ce24d81f286db)) (q (w 0x5e416f84950d3d 0xddc2648a06875f 0xf2e2978a588777 0x16fa10ec5b50439) (w 0x940fb43d98ad2 0x7de18085e8804b 0x246a1eec51d13f1 0x14c1c443ed86de)))))) (q (q (q (q (q (w 0x15e40ed854480a7 0x1e41a1816a8823 0x112e44588208893 0xeac1fd83cf0109) (w 0x1e402f809d012a 0x25606a89c4810b 0x20521d5c8210df1 0x20844bb43cf873a)) (q (w 0xe4a1fdc31d0626 0xd52230c22d1356 0x16aa233c2ef0472 0xc1c15a44698ade) (w 0x23ca15ac5670492 0x26042324117822e 0x136c47044718e2e 0xbfc0b8883688eb))) (q (q (w 0xe0c453854885ff 0x9e01386f888f3 0xc9c23dc0db0011 0x113a24fc40b11a2) (w 0x1a8437c44ad821a 0x92e12589b6897f 0x1eca287c0ff0011 0x21d2288c2e50936)) (q (w 0xf6c0b1402b8056 0x91c52f43db82ce 0xec01c82968a27 0x6860d0829c8077) (w 0x176434287dd04b9 0xa5e50c86ef0dd6 0xe4a14ec7df0851 0x1314234436986d2)))) (q (q (q (w 0x1316481804a88d3 0x8f629a83770479 0x114a08cc119089d 0x9d2227c37709ba) (w 0x2a1226ec25101ba 0x263a29cc17105be 0x143c09f458385b2 0x12042b087d68a1f)) (q (w 0x169600089408b0b 0xa222dec10d0011 0x2672125c2850496 0xac37c45bf8a6a) (w 0x174608488f68057 0x464454847b027d 0x46620581830212 0x11ee4428ae310fd))) (q (q (w 0x6044b489650a1d 0x6de0db888e8a1f 0x175e03e832f02d1 0x27404b81e900e5) (w 0x7a6064883c80e7 0x136e29a84db0b4d 0x1bb42bb89230b31 0x1e8c48f855f0dc2)) (q (w 0x11922d3c6750dca 0x180628d84890a5a 0x18962bc8763131d 0x18be0638a150535) (w 0x189606382e50c49 0x7da34fc51b08c9 0x220438441f785fa 0xaf42b946a1809e))))) (q (q (q (q (w 0x1b4e1b58874857b 0x2a52375c1091349 0x138456846f59202 0x138627087128dfb) (w 0x1722289c5630a25 0x604299470f85b2 0x94612886f88a67 0x12062b084811005)) (q (w 0x1be238bc9b30725 0xfac1c442a18542 0x16d411d4389879e 0x342e5423b8432) (w 0x4a40ae80f301de 0x17ec2ff88cd0246 0x204a006c1710c9e 0x732091c67f0dc6))) (q (q (w 0x21dc19a82270566 0x56c3278823001a 0x3616f81710bfe 0x1be20e6c26f0df1) (w 0x9c437c426f84e6 0x9ce17486f884e3 0x1be2174c2ef0df1 0x9d437c40e381c6)) (q (w 0x9de13b86f884eb 0x1be2073c25901cd 0x37437c40d981b2 0x37e06f86f881bb) (w 0x1be2072c0e50df1 0x93437c426b84d6 0x99613286f8849b 0x1be2127c24f0df1)))) (q (q (q (w 0x69c37c41a38346 0xaa612c82a8834f 0xa8a152c2590549 0x9640d442a384b2) (w 0x9b613686f88353 0x1be2059c2590165 0x1f4437c42ef8ed2 0x17fe43986f8879f)) (q (w 0x1be2396c87f0df1 0x1aa437c47439172 0x1d363ae86f88d53 0x1be23aec8870df1) (w 0x272c37c43c98792 0x1da64f986f88ec7 0x1be23bac78d0df1 0x1a4c37c478d944a))) (q (q (w 0x1e4e52786f88d27 0x1be22e6c5cd0df1 0x96413f475b8eb6 0x3f607e86f884ff) (w 0x1be2037c25900dd 0x23fc37c42918522 0xab615686f88f3f 0x226a3e0c259104d)) (q (w 0x2ae437c47d184b2 0x1e2e3c586f88faf 0x1be2023c259008d 0x298437c40b7816e) (w 0x73e0e786f88fbb 0x24e23abc7570df1 0x45437c425984b2 0x200e4bd86f8822b)))))))))) (q (q (q (q (q (q (w 0x1be2014c0290df1 0x24fc37c43238646 0x205650b86f89027 0x1be2192c3250df1) (w 0x119c37c444b8896 0xfee1fd86f888cf 0x1be226ec4dd0df1 0x11ec37c41a18342)) (q (w 0x143e28786f888f7 0x9d237cc2431345 0xafc04d81ef04a2 0x1fc51883410626) (w 0x22941c342bf842a 0x1640884821838a 0x446183872680b3 0xe4a065c0cb03bd))) (q (q (w 0x77e2db88bf143e 0xf662d783d90b59 0x156a393c0c7045d 0x1f3a413c571049e) (w 0x102c48346598cb2 0xc141d5483788aa 0x9944998430860b 0x1c2a41ec3650ab2)) (q (w 0x2ac2e5484d8642 0x29ac0f040ab924a 0xb7c2bd41e18a3a 0x20c6070883090e7) (w 0x192438f85f50989 0x28e448544c58c8a 0xbe437286a311aa 0x88411485f10bf6)))) (q (q (q (w 0x78e05d81e285f3 0x187c28c82050a89 0x29a416482cd0b16 0x11fc11887cf0dce) (w 0x1c242b4822909d2 0x1afc351870b124e 0x12c2fb85fb05f2 0x1c22025c1e3098a)) (q (w 0xa8423d4205809e 0x1e643b5891c85f3 0x8641d3876088f7 0x6341a742198996) (w 0x94413844c5846e 0x14340fa802c89d3 0xa7c3b846e7834a 0xb9424a85d28ec3))) (q (q (w 0x20ae241882a8ee3 0xe4a43ac3f515b5 0x5c437f440d881a 0x1b943bd48778dee) (w 0x1abc2a5477b8e3e 0x220648185ce90ff 0x82442c4950e11 0x24a2010c07f0036)) (q (w 0x126c439488781da 0x222e1f7899e90e7 0xe0a0c7c459031d 0x8121c1c35d07d2) (w 0x3409143e99482 0x68c18989ec801b 0xc406b8a669137 0x10a4365883f080a))))) (q (q (q (q (w 0xfbc1ae87b90706 0x3240b88b1881af 0xe0e102849b0802 0x15442a685111495) (w 0x109e43487a3084e 0x287a0c7c3f9031d 0x14462db84a70316 0x129c44b827f0e09)) (q (w 0x1bdc28884550b6e 0x14462db84a7112e 0x1bdc3dcc0eb0149 0xc4c4cc48978a22) (w 0x155458182f311a6 0x228e26485b708a6 0x17c43cc87210585 0x228c07689930be6))) (q (q (w 0x47c2db8279054a 0xddc3a98897019e 0xcc42728703014a 0x2cc3f642a58a22) (w 0xcf444f42c3939e 0x130c1c9451188aa 0xb2438d80588fdb 0x1c6e3e0870480b3)) (q (w 0x144615285b70a22 0xb0a3a8c3310ea1 0xb0e152839304f2 0xea437980590b19) (w 0x1c0c28082c307f2 0x16dc3a884cd15fa 0x16637b8511054a 0x20ea161c5110e05)))) (q (q (q (w 0x1c0a02cc2c300b2 0x16242b581df08b6 0x3ac41d81910b6e 0x77e152805915fa) (w 0x20ca161c7b900b1 0x103436a88d101b6 0x20c41d283fd1106 0x234c161845b0a0a)) (q (w 0x64457e81df05d6 0x1662db82a500b2 0x2de02c82a1016d 0x16dc02c81210bd9) (w 0x2b42688b1e83bf 0x77c18983550bba 0xf242b581211312 0x1640c585b7094e))) (q (q (w 0x155444940ad8e06 0x4842db87168317 0x1641e4818b00b2 0x145a0c5c5b7067a) (w 0x5bc119893d0356 0x1bc407686f70de6 0x25141e883cd08a2 0xe4c05884c9016e)) (q (w 0x16dc0c584a9067a 0xf441e685168163 0x3f426486790a02 0x15ac29285230726) (w 0x4842db83c90b1a 0x69c08940fd80b2 0x15542bf84530a1a 0x1d429583de8317)))))) (q (q (q (w 0xfcc119808b0a8e 0x1740c585870a32 0xddc37986f702de 0x13d457e842906b6) (w 0x1afc07e847f09e2 0x17cc2fb876b0bc6 0x4842db816f0252 0x1bcc37b805d0162)) (q (w 0x2bd402c80b7015a 0x13943a980b7015a 0x2040ea40758662 0xa2040c38d0032) (w 0x1b5404081a3004a 0x9609085870ada 0x86053802101d1 0x9d40d38113057d))) (q (w 0x1b5412782c70042 0x1494189835506a6 0xfdc28080250afe 0x4842db83910992) (w 0x64c05b80ad082e 0x10c05900ea 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,216055242866692),(6,311998672226362537705327501332),(7,12102523324817591599174),(10,1477234005500821509),(12,62871669684270893737582734),(16,9335065929424584581175),(19,1499188),(20,139101375668276),(21,534855084593248318369779728436),(25,4686035980413466746912),(29,855785096552194183),(31,113260906021007),(32,8191250689517230932103),(34,8389304373),(35,138552692613170),(37,119989466688488443333574681),(38,218254735982601),(39,16979255381),(40,6789122479188067098759),(41,1477224662806241285),(43,139103321989303),(44,1139534413735321653),(52,22971730602180277816107012),(55,1144053400016183349),(57,62871669612198455084646532),(66,8264934066527495397511),(71,314474551308705532734266056724),(74,1387177410411552821),(76,7674638251220450508936),(80,3023159),(81,224854490431537),(82,16980295892),(85,1002820894471879542148264247300),(86,1139534413735559223),(87,986407080080089235),(89,100067571884085),(90,117661972979867),(101,1387137825643896837),(107,6896831383227184867523021740023861),(108,84122639949876),(110,117107988783156),(111,84122639835188),(113,117108257234996),(114,117107988668468),(115,684629066775560245),(117,1139534415212847257),(133,828762948696744071),(136,767561210076246015320204132358),(137,14429642884),(138,846777894948618292),(139,1540401502701936647),(140,7969961830873352831129),(141,1148557008301686999),(142,1720444885033271343),(144,139101174472756),(145,15938549880221713530900),(169,38388006882171852031696951),(175,138553499295951),(189,1441187618913198097),(190,17114325164),(199,68010268698601747398205585),(207,123709890928846),(208,7121289984299857125428),(209,11611185204),(211,11074052148),(212,94569074032693),(215,4648872275189095120945),(217,27204041017110589860069415),(219,9408731292584417525895),(230,846777896962129972),(231,112713096601652),(236,10921787571317099266052),(238,111225750692521606445121612),(240,37782953514402599168942084),(241,423386195876323347),(242,13154787501),(244,562997787881824281),(246,391858251249369095),(249,4686035991409254129712),(251,1751935993403334700),(253,10921796579615731417094),(255,14094969866804146307119),(257,14093884496541143916583),(258,8322211925),(259,14362730639),(261,7969822202790015082632),(262,972883634666283144),(264,123709488275639),(266,1013423728363749521),(267,549710667369788644338594611334),(268,77077323008161509956657305),(270,1148541614736023735),(272,1441221704109383712),(273,999917878961709188),(276,175926222888992),(278,1013430327178879111),(279,26296424243129542303227924),(285,77077323008161510090875033),(286,1153061706836664527),(287,227057674674255),(293,11437260579116341706756),(294,12282388532),(295,12550823988),(296,12013690932),(297,999917329071923353),(299,436887651124191252),(300,83572884037685),(301,130868618288730361081012232),(306,103915862663220),(307,869298094457692305),(308,436896997912608790),(309,101715899752500),(310,103914923008052),(311,828760198978109492),(312,846777896961998900),(313,106115557187636),(314,846774597487591476),(315,846777896022474804),(319,1139494274447351833),(325,7674566190327542120583),(326,950363987262095510),(327,382851051860410373),(328,767585393573817712984151457814),(330,126035018105748128268910642),(331,2576175537922622588514282166984740),(333,1387177408264028185),(334,1481734860644581396),(336,106115288473652),(337,105565532897333),(340,105565532651573),(342,9371905340282084253748),(343,117661570228367),(344,9445746394417134674080),(346,15385156547615750807578),(347,841828244438998068338845384724),(350,1144052860663316669),(352,436899745752096790),(357,14906410433261427138592),(361,208915598639163),(362,15385147558008749203492),(369,1711436586065240109),(371,208915598639149),(372,106115557072948),(374,9445746396066469290144),(375,968391031027605556),(376,9445746397715736666272),(378,140204578824364),(379,2287643989510319185942),(380,77380661164096558334091316),(383,2398355979149095649300),(386,7674764375102713897012),(391,1783478785128718412),(392,106115691372716),(393,12953575596),(394,140200686117036),(395,436899743537504276),(399,77380661434330680401526944),(401,1013430326977044532),(402,65289853400911828973822004),(403,1139534415213011077),(404,828746454008995975),(405,12544200348022692020230),(409,68010010282024888819695751),(420,940899719710343969995888762940),(424,175930249584657),(427,119861063303365),(436,119860593467525),(438,1477234009930588168),(447,4649079449018291306540),(449,391859901187940377),(452,14021002745424701399048),(453,224306412503116),(459,12102523324816919953412),(461,140204511600833),(463,4058720597062371901472),(465,517280375533267470266346813816649917022214),(466,9445872495206566863053),(469,106115557081140),(471,563003285104500784),(477,1013428127551381657),(478,180326282944580),(479,202317387915312),(482,29319919473864322891063304),(483,1013428677843796100),(484,9445872513898734166068),(485,38388006958742391747100730),(487,139100905914420),(489,7637744768020833730696),(490,1135030266232520913),(492,9408911457463387553982),(493,932349587209011350),(494,202318528774189),(497,1585336894333091919),(500,5839167541),(502,999917324843245639),(509,869299743792201780),(518,117112150016204),(520,114861530230045052840542253),(528,140204712886465),(531,309512818251448978239239135252),(540,8377402727519101574821073043734532),(547,1000275199001013014158245199894),(548,636368282696950539571294249095),(549,636364051456599902767356641332),(551,118211594543254),(560,8302007728900404772999),(562,38386715538020300621275180),(563,77378373754327766762922036),(564,1153061707440677054),(565,15495837029652341907482),(568,945824576877196549957920153644),(570,140202699579596),(571,77379554463051970090590354),(572,13578280910192841883696),(573,15384998935372755279892),(574,9408852908469007302810),(576,4612122919274396745760),(581,1130524467044843668),(591,76472860098354195905847430),(592,9335115473969160388796),(598,972895731106128007),(607,9408969986663806828596),(608,4649011904371877331020),(610,58337681405931764069900433),(615,15827698258648691277843),(620,1148540513009492114),(621,1153061709319692495),(622,959370085729984564),(624,9408771827179080302737),(625,42207532655818064223487422742362464392),(628,846777894948724788),(637,68009752068149049088393352),(643,3186787),(647,7969822186296535294004),(649,126035128822244115048996883),(655,14611478700865866022970),(656,4575283464424686731308),(665,7969682573058819367045),(668,68723839016982),(681,3394583760616229994504),(690,222105442885678),(704,436900843049132052),(705,11363757335096324431892),(706,4612122919274396909628),(712,869295895434592406),(713,123709488038041),(717,7748613367486091248757655659012104),(718,12550807696),(719,1157565308007497906),(720,1157565306933756082),(722,3173191300482848571396),(723,844313494799583576927473614903),(724,423386195876323335),(734,968358042658816132),(735,1153061707440578750),(736,213856219611140),(737,3481897),(738,124824616366432827151122451),(739,218254266122244),(740,4612100396326377136148),(741,222652312633348),(742,77077322904563871630131252),(743,224851335888900),(744,972895730905170073),(745,15385147558008749203476),(746,38387379706384144789012528),(747,9408839372927153684625),(748,3547445),(749,1860020734655873062),(750,633901772789642017670159401105),(751,3318031),(752,1842015131635146758),(753,3481873),(754,3547409),(755,140202833805505),(756,213858904293420),(757,2361467000100808409132),(759,3514653),(762,3449113),(764,3514649),(765,3547417),(766,3320765255823988736044),(767,828760197904244788),(768,314474553006017674840509964332),(769,3252517),(770,3252519),(771,562996688168853554),(772,1153027620096893081),(775,3449129),(776,1771049578256566239240),(777,3547433),(778,216060075294796),(779,222657145061452),(780,217707194990636),(781,124826092304153396034289690),(782,222105241501740),(783,224854020571180),(784,202326044966977),(786,4612235516959246426137),(787,68010121106633660036661453),(790,93089501958331363569598470),(791,4611924736697107136520),(793,1724912745834758182),(794,1657505002644176913),(795,6287762396230307252567782931447812),(796,3547447),(797,3252323),(799,176474837794824),(801,477902286077393015659140661393),(807,3547457),(808,3252549),(810,3318087),(812,37782326356633688952012820),(816,3449161),(817,3481929),(818,3514697),(820,3320792278522472734724),(821,117112150016197),(822,217709342736460),(823,3309667),(824,1878068121400131634),(825,1896082519909613618),(827,69824827482120),(830,4612100396326712680473),(832,1860038328989687878),(834,3449175),(836,1771049574408074199048),(838,4612068860133399461920),(839,100615582834820),(840,139105067180238),(841,117107988676660),(842,38388006882169101574660118),(847,314474552932145121906414510124),(848,186922815889428),(850,1787976885586771972),(851,14648255077280829849604),(852,66498890031595289398247476),(853,9663946777),(855,4575283472122610548780),(856,1445725307562344510),(858,14094442984683359690814),(860,15237758272247530446870),(863,3481969),(864,1585320401322909721),(867,1860053722890649650),(868,3136320334185749331972),(869,180326417072136),(870,75867696095160893629923471),(871,202332153643025),(872,563017580701925422),(873,972895731307413637),(874,106115355779217),(876,29319919505397767626555414),(877,7121289990348714803263),(882,3383679),(883,882800644653645957),(885,7969961819877632319636),(890,111232612746194192492257302),(892,1387155418501275701),(894,9408965491310919418006),(896,114852565040353889917304878),(902,3579091732647238639638),(903,4612100396326712680468),(904,1720444885033271358),(905,8191286718314249896081),(906,1711554783766814797),(908,1540300897656692758),(909,139102583455797),(910,1585320401457348625),(911,3383639),(912,3383607),(913,3416445),(914,3121505),(915,3210012724991399206937),(916,131401304367238),(917,140204712779969),(918,77378373754333814076874804),(919,62568921720526574835605640),(920,13023973324872827199510),(921,229256563695669),(922,1540282755446104086),(923,1153061709319864540),(924,1531274456680013844),(925,1148536666665402521),(926,117108257251477),(927,10268893316),(928,3121521),(929,118210452439092),(930,119859049816219),(931,8302007711854148894856),(932,7969862735735947444360),(933,139102516781220),(934,1148557007965921332),(935,1261055728110739476),(937,10805313600),(938,14943123725194264461318),(939,1139530566317678644),(940,9408708756992618053774),(941,1153061709319774260),(942,1153027619828146228),(943,29319919527919614859411478),(944,93094409386788946069331988),(945,968358592548855860),(946,141295700901952),(947,11364257306673309720596),(948,7859141735599247138868),(949,3416405),(950,29319919527918515348176916),(951,3514721),(952,1878069770600226836),(953,436900845264011296),(954,990910129816936500),(955,3449173),(956,123709488275609),(957,15237582622516214161430),(958,9445881489759491457177),(959,1153061709319610556),(960,139103053717710),(961,950360688727080999),(962,1396149973036736550),(963,35738154639380),(964,84122639433780),(965,959370087072161844),(966,65289927187891973176582196),(967,1148541612990840974),(968,129755526832261),(969,8117526774614707970100),(970,29319919473864323361013792),(971,77378373745327715944538272),(972,3416373),(973,2951794321361308139528),(974,1153061709319626945),(975,129756667355188),(976,29319845709414273399390228),(977,3514709),(978,38388006895682650913603616),(979,9335052421375286984858),(980,104465887019143),(981,1148557008301629628),(982,9445881507353825247385),(983,1148541614803255489),(984,115465033918152339079282710),(985,1391681012522254396),(986,1711437685778554933),(987,1445688469291941908),(989,3121473),(990,563017030140698686),(991,2531625),(992,139098422173749),(993,628941247698974383220416757902),(994,1589824000480477237),(995,3579091739247529984008),(996,3579082725450534092808),(997,3579091732649788833800),(998,1130507972356915350),(999,175926223011872),(1000,684630166488514613),(1001,959382182504931349),(1002,4686035996358868475959),(1003,7121289979352054923316),(1004,37783433305410893599178784),(1005,1387141674270367780),(1006,129756130484276),(1007,2793801),(1008,140202431103154),(1009,9445746381770670342316),(1010,15101321420),(1011,869295895434641558),(1012,10201079841),(1013,106115355779088),(1014,1013432526134952140),(1015,8117526774611486359576),(1016,1711437685778513980),(1017,37782916796576829731733536),(1018,69824827482160),(1019,37783433354950489835978772),(1020,1153061709319758037),(1021,1013428677710028948),(1022,19647332235247982129446932),(1023,193520556802080),(1024,12544200349122673680409),(1025,959367887646138420),(1026,2398351474449956642822),(1027,140204578291884),(1028,1711436586065338413),(1029,1540282755446136851),(1030,8191327264457006448823),(1031,193520556818449),(1032,14611406643272297988128),(1033,1130504672546816052),(1034,950360687451996212),(1035,1441220604597878837),(1036,238047488950280),(1037,180326417088520),(1038,180326417088537),(1039,1711436585126035539),(1040,12102397308690420334600),(1041,563000535318634528),(1042,15385147558010427047996),(1043,140201826934836),(1044,1396185707164639279),(1045,3579087227949844643884),(1046,18135916674775919785852948),(1047,9408852906269715611798),(1048,990910679572750469),(1050,1139548159443697837),(1051,8302025744948517314766),(1052,29319845686869884097691656),(1053,16980295765),(1054,7859236317239742464052),(1055,12102532333116357984324),(1056,4381456084685895995358424278106148),(1057,22013321233),(1058,27808430166941764950343700),(1059,77681785922458677255782542),(1060,140203706245310),(1061,1261038134381191175),(1062,12953575550),(1063,2629913),(1064,19647258394216945212899348),(1065,1787975784867209222),(1066,18135842874288826065534996),(1067,2398346963153747886088),(1068,19647258394216945212899336),(1069,232759023736076107084845989908),(1070,38388006873149807557795872),(1071,1148557008100057199),(1072,9663881225),(1073,762637562979131893020652642354),(1074,137453249159315),(1075,140203706269883),(1076,15790975927630359339028),(1077,62870046267194771252543621),(1078,7969822190145161576469),(1079,14094393499),(1080,18135842811238431282331656),(1081,1711436586065502273),(1082,193520556802065),(1083,12886147105),(1084,563017029469773877),(1085,216193674982400020),(1086,162730942447641),(1087,911161348935222199954134401068),(1088,123625283051928445853417476),(1090,16912228445),(1091,999917329072046103),(1092,4686035991410395021337),(1093,1585335794821480533),(1094,495449289687285792),(1095,1148526769114284198),(1096,1148557008301703343),(1097,1013428677844287695),(1098,193522435891232),(1100,114857435503259685726421052),(1101,5152356028814291307750732745408564),(1102,911161651904591903655729774638),(1104,9445746394416664543327),(1108,7969822190145161576581),(1109,1396163717401862163),(1110,1396149973036507155),(1111,193520556679200),(1112,968380035106267314),(1113,1148541614467752086),(1114,13154680941),(1115,1531305795311542354),(1117,4612235516961729675312),(1120,4686036004055449993264),(1121,123708950913159),(1122,1787976884513071108),(1125,8191210148874247389329),(1128,9335065929974743187604),(1129,139101174472878),(1131,7969952822022145908869),(1132,1720444885033402430),(1133,1950163646374346784),(1134,1153061707238981804),(1137,9445881522746920779964),(1139,67102393472018342376251524),(1140,140204712902849),(1141,140204712845505),(1142,9445881522746786693308),(1143,14967038156),(1144,15237433991081509568534),(1148,1148557009039663292),(1153,1540282755445891091),(1155,8117549295912521187534),(1156,1720444882952609847),(1158,990910129817288852),(1159,180325276237849),(1160,1139534415213011092),(1162,153933775577108),(1163,29319919527918515213860884),(1164,77078319285468826546208958),(1167,1720444884026351671),(1168,76170591758970140204089492),(1170,2140070034721686568964),(1171,1585335794821480513),(1172,999917329072046230),(1173,1531292598890307652),(1174,19647332235236435579551764),(1175,19647258394216945212882952),(1176,2951785314162053398536),(1178,767541564847209835210221961220),(1179,122060287959172),(1181,1824027674583752780),(1182,1771058585455820980232),(1185,8782498778084036313996099833708548),(1187,1648386740299874343),(1189,8302021240249244057760),(1190,68010194893606654997430422),(1191,999917878961684612),(1193,7674638264415596716172),(1194,119860794867909),(1195,7932955736241568268441),(1196,193520556818524),(1197,9335065929974743072916),(1198,14698553488),(1199,6715186846716559532054),(1200,1540298698834763798),(1201,1153060607593250989),(1203,1657384043010195473),(1205,1661881594988331040),(1206,4058720595962860273696),(1207,7969822190145161560199),(1209,1013430326977396884),(1212,77379554463060768196919446),(1214,972895731307823254),(1215,855785096552300583),(1217,1842020078028251140),(1218,846779399948766841137961050116),(1219,1824004580007124998),(1221,563003284903133216),(1222,12617964804669589348377),(1223,1387141674270367764),(1224,990910679573217413),(1225,1261054628464893974),(1226,8302025743299115630788),(1227,9445881505701604622486),(1229,140202162692249),(1235,1153061708313141438),(1236,140204712665261),(1238,972895731106570390),(1239,1855516035382657044),(1240,36875853429412795251048468),(1242,117661972783259),(1245,122609976647877),(1246,122060220809351),(1247,115457101809195093984813111),(1249,7121289990348714901657),(1251,986407079945396372),(1254,16913375373),(1257,1153061706366836926),(1258,549710667148427715454281367700),(1260,7121289990348446367793),(1261,202317522018321),(1262,138554371571901),(1264,202317522141249),(1265,120411020517526),(1266,1013430327178879126),(1268,9408708772936409096342),(1269,1387177408263913497),(1271,1148557009039925468),(1272,1148557009039925461),(1275,2140065532221906542598),(1277,139654017433777),(1278,1153061709319749852),(1279,62266801009150399167463567),(1280,1144052857911525531),(1281,64987511220506084351533190),(1282,554661822953447983371139596436),(1283,8302034750497363517593),(1285,7674638256168252833927),(1286,436899746087698440),(1287,1540353673946349590),(1288,999917328870719671),(1289,968389381894627423),(1290,1391626030229389320),(1295,9445746396616225054880),(1297,1747425245675167748),(1299,68009936535594184767340680),(1300,1148555358832672943),(1301,202315508604967),(1302,1139534415213011140),(1303,999917878961578119),(1305,38386900045993434027507756),(1306,123709689569425),(1307,11806488200064608370720),(1309,119311306506264),(1310,202317522280496),(1313,14161494171),(1314,7933050317332106633369),(1318,3320796782121629925382),(1321,117661570228361),(1324,4612176960270029504558),(1325,129756130738309),(1326,169877768011784),(1330,7932928701997742456968),(1334,1711436585126027349),(1335,7932955736791659626649),(1337,162730942431257),(1338,1585336894333091927),(1339,3579082699059235029000),(1340,4612100396326377136153),(1342,180333262274585),(1343,10330559500991047294984),(1344,37782252628212985899728942),(1345,180325276221465),(1347,175926223028284),(1348,1711436585125765173),(1349,1639378441399312428),(1352,1819524072808636460),(1353,1585320401323032641),(1356,1657368647431487533),(1358,1261055726097432583),(1360,115465033918169381509677135),(1363,9445602264933595349041),(1366,1837518131829506119),(1368,1819484489450373164),(1371,9408708772937214402710),(1374,1387144422915153940),(1375,123324527485173324740878398),(1378,13578136763118928650248),(1379,202317387923521),(1380,65289115526649130328965268),(1381,26575585329),(1382,1783494178157273166),(1383,3320805793169309999122),(1385,169328347815956),(1386,9445881521098123124919),(1387,180325745983495),(1388,19663372337),(1391,1819489987813892140),(1392,237713202851774116047855476780),(1396,140204511576239),(1398,906265805156997944005959802933),(1399,1720444884831682607),(1401,12282159236),(1402,10201243669),(1404,17114587340),(1406,139103322218702),(1407,140202833862860),(1411,684615868541837365),(1413,68725181440053),(1415,37782363340203724858834988),(1417,9445881507353154126017),(1423,139104127500494),(1428,1153061709319749839),(1434,140204712665279),(1435,180326417088529)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2614025,get4 s2614025 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2614025 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2bf41e486910b19 0x16409085b70042 0x96055861c8043 0x86010883b0159) (w 0x27c42918aff13f9 0x21202cc4a70b62 0x80c3c240758302 0x20618487210dca)) (q (w 0x29e384848d0e05 0x21e2055c48f0e05 0x156440140ad8abe 0x109a058c3670f26) (w 0x60438940b781aa 0x50401e897c81d3 0x115c07182a1021a 0x37c0d387d6807b))) (q (q (w 0x1c1c22c86ea81fb 0x62e38282a101be 0xa840c8878d0011 0x48413841df88b2) (w 0xa9606c84e88407 0x1c140c581df0e0d 0x1d341d888f88317 0x64419941df8242)) (q (w 0xa840c5810d0e0e 0x944137418b8e0a 0xba40d042bf81b2 0x2141a2816a8343) (w 0x60c53242c380f2 0xb0e0c682c285d7 0xa8406c82510405 0x58c222886e8667)))) (q (q (q (w 0x1e416183450daa 0x43402f8143010a 0xccc09080fd0012 0xaa0a1c2a1031a) (w 0xa840718457007a 0x14bc03385208057 0x16c4b3839f011a 0xf61f7823302ee)) (q (w 0xf437981430eb9 0x179437286bf1212 0xe5435186970d3a 0xa8425788ef09ce) (w 0xfbc3a1857509ca 0xa84161875c807b 0x22c2f0865a80cf 0x14b429785e506ea))) (q (q (w 0x13bc4b687c90d46 0x1bcc119817700b6 0x1394247803d00ce 0x1c141f7810d005e) (w 0x1c2c19980090316 0x1c14015870301fa 0x1e841ad850c807b 0x1bcc05c81a302ee)) (q (w 0x14643ae83fb0626 0xd4c10f83ef1176 0x1c0c24682a106b2 0x16e40c1855f0056) (w 0xf4384870b09ca 0x156a01ec18b0e0a 0x104c3b181490ae6 0x484139800904a2))))) (q (q (q (q (w 0x58c26b814c811b 0x234003808302d6 0x9cc17481090626 0x1f62003c1830756) (w 0x184379817707e2 0xa84046c49505d6 0x1c2400380df0abe 0x1c1401e82c90242)) (q (w 0x16f2003c70b0316 0x1574514403d8206 0x23615080df011a 0x5b40bb88cb0de5) (w 0xf4514855d0fb2 0xeac16483ef011a 0x1c2424a82e9062a 0x1c0c584df0242))) (q (q (w 0x19c379408d8e0a 0x1e84033c4af02ee 0x40e05c84e5122e 0x1dac391881f116d) (w 0x87c04286f2821b 0x1af4277854b02ee 0x216272810d0d32 0x1394445806709dd)) (q (w 0x8942a4406787de 0x21428e861d0a62 0xcac16984050b96 0x1dac39186bf116e) (w 0xd8403386990d3a 0xfbc05c81350206 0xa841528009005e 0x6da042c70301fa)))) (q (q (q (w 0xfbc0bb87c906de 0x1314379805b03aa 0x68c127831503aa 0xf404287d704e2) (w 0x3f415082a50012 0x62c00387050056 0x2cd44714085811a 0xcc404287090eca)) (q (w 0x1c14003808d0b1e 0x12343a68708810b 0x684111410388fe 0x77c4718475062a) (w 0x163c19887090eca 0x1c1426f8006821b 0x1a643b588b6826b 0x28bc1ff80670282))) (q (q (w 0xa9409a8009089a 0x43407e803d0542 0xac3818103010a 0x1c14003818b011a) (w 0x1bcc2dc872c800f 0xc4c150818309ca 0xb243d2402b8242 0x1c240038177092a)) (q (w 0xba4015870b0242 0x28143c580088057 0x452042c73f00a2 0x16e4027878900a2) (w 0xa840c184e50eba 0x145a028c02b000e 0xdbc4e181d50412 0xe7c3e581a30a56)))))) (q (q (q (q (q (w 0xfd40bb823300b6 0xa843eb8203049e 0x1bcc003870b096e 0x60c44d405180a2) (w 0x14427282a10fae 0x13640b540518e0e 0x45401b82a50eb2 0x1cfc042813b0b3a)) (q (w 0xc841a78007086a 0x3f40c180510542 0x2161508270806f 0x25ba01bc5cd006d) (w 0x7540828083108e 0x3f40d183fb0012 0x214127879704a2 0x20e0c182a10fae))) (q (q (w 0x25bc0a2801d0011 0xdc0418050810b 0x146150875c806f 0x116c192896f00c5) (w 0x20e0c882a1144e 0x184c33086bf0c69 0x23637186dd0dbe 0x269c385855f0af6)) (q (w 0xc4c3f1820f07e6 0xb2424d86f30756 0x144041870305d2 0xdc09087090542) (w 0x22641f9808c80a3 0x20c381849b0de6 0xdc09087090592 0x4c4225408380a2)))) (q (q (q (w 0x1f427c84f302d6 0xcfc0c882a10a1e 0x14404180370756 0x20e150877c80a3) (w 0x25b459b83c30e01 0x1a6c39186610afa 0xfd40bb871d0d32 0xb2438386f3092a)) (q (w 0x7e402881210e12 0x12bc13986d5043e 0xeac041820f0b5a 0x20e01b82e9062a) (w 0x144015c02b0e0d 0x143a041c0370106 0x1b443f9408d88ba 0x1d7c25a83f50fb2))) (q (q (w 0x3b404686f302ee 0xeac50281f9086a 0x14416482a10802 0x1c21a80830696) (w 0xdc0908709092a 0x290c2d0408d8e06 0x1cfc103816302d6 0x3f613284350bfe)) (q (w 0x1da441e8af915d1 0xa8400380fd1026 0xeac1a5833f04e6 0xdc028802b011a) (w 0xae02887070106 0x37c004873f00cd 0x1dac34c849b01b2 0xac10280b90d42))))) (q (q (q (q (w 0x9340854037800e 0x12ec1e585a680a3 0xb4c55087f702a6 0x1b9438f849b0802) (w 0x1a843d186e10cea 0x2e438582050abe 0x37c00480510df6 0x1c150802b01b2)) (q (w 0x19e36786f280a3 0x64402885b505f2 0x198c35f80370e0e 0x1a8433f867b0c26) (w 0x1c0c003802b0172 0xe4a003c02b01c6 0xa7c537402b8c4e 0x14622c823a806f))) (q (q (w 0x862041c11f04fd 0x21e4102408d88b2 0x40e22d849e81fb 0x462085c5b10eb5) (w 0xb64047410d88ae 0x4660f48204811f 0x2da098c19b0c6d 0x90c22340b785ca)) (q (w 0x12e0bf804a826b 0x98a0a0c4df1251 0x218a0a1c2d50fa6 0x15f42bc847f0a9e) (w 0x50c0ca850d0a32 0x11ac28f41438e46 0x53c05d85c7056a 0x59a0a9c0c502aa)))) (q (q (q (w 0x281a0b1c149098e 0x62e48c85af0a2a 0xf62006c2df0019 0x18820d0c32f0a6e) (w 0xcc438384a107de 0x77e26487ec836f 0x21f20f4c40b1329 0x183c37d81430f06)) (q (w 0x192407680f70f32 0xb643e788570c8e 0xcc415480830e12 0x50e11886f700ba) (w 0x6543a585390e11 0x9c37d80f70c22 0x1c1402e82310286 0x1bdc252836503d2))) (q (q (w 0x1b5436d414388b6 0x80e120824f050a 0x7340ca89d90c21 0x49c2f887210406) (w 0x28ca0e6c19301ee 0x14ac101c70b123e 0x10fc1b78517111e 0x8ac0d583ff0882)) (q (w 0x9b430881c30862 0x17c4372871f032a 0x3dc09385f70b86 0x1ec05880648413) (w 0x14344e6809f0136 0xeac36a81f90412 0x73c1ca81cd04e6 0x50c37f81930042))))))) (q (q (q (q (q (q (w 0x1afc36786f307f2 0x49c2fb86630b86 0x1c1401386fb01ee 0x174252836503d2) (w 0x145a03dc45b0dee 0x26c529821b0426 0x2c61d58347013e 0x15e20e6c23712a5)) (q (w 0x10fc2a684071502 0xefc28081ad095e 0x282c10f834d127a 0x93c13a80e50012) (w 0x8438481d50556 0x17c438f85f30e46 0x3dc09385f70d7e 0x2c40e684dd0326))) (q (q (w 0xe342868519139a 0x64c01081cf072a 0x1bcc1fc81430dfe 0x198c2e186bf0d9e) (w 0x1bec07b81270bee 0xd940f48705004e 0x116c37b805d094a 0x16d410141cd80f6)) (q (w 0x12bc28b85010a56 0xffc220843f06de 0x10c411582250356 0x65413586110386) (w 0x64c1fc807b039a 0x1bfc1ca86cf0de6 0x17c4372871f0286 0x17dc35f86630b86)))) (q (q (q (w 0x9c37d80f7024e 0x12941b281e90e0a 0x1ee22d86f700ba 0x7362d682f50b55) (w 0x7e612180f70c5d 0x80e37b805d0e0a 0x149c56a82f50b59 0x65442d850d095e)) (q (w 0xd944f580c705ca 0x49c2f987990636 0x1c2410186fb00ba 0x1ec38286f70106) (w 0x12941b281e908b6 0x8260a186ff0b6a 0xe6c3c78a350d99 0xc6c10480ed0f5e))) (q (q (w 0x80c37d838f071a 0x1c1437b80830e12 0x116c0a186ff00f6 0x826252836503d2) (w 0x6ac2798aa710f5 0x122c3e681670172 0xc6415e8573058a 0x2b2c063887a841f)) (q (w 0x149c3c842138556 0x2c2e3821303aa 0x6ac0dc81b50012 0xa6a109c86506ca) (w 0x2e409485f30f32 0xa6412085590862 0x1d4c18c820f0426 0x139407680f501e2))))) (q (q (q (q (w 0x1bfc10186fb00ba 0x1ec04187090286 0x7a4382845b0dee 0x3c61c784a506ca) (w 0xa544c28437072d 0x1c7c3cc805d0196 0x24f2065c66d0ca2 0x187457781fd0402)) (q (w 0x1c6430b80cb048a 0x1c7c372866305c6 0x17cc2f885f70e46 0x157c33b80f1024e) (w 0x105c1ca82090e16 0x1bdc041870900ba 0xd940f4870508b6 0x21dc03dc07b094a))) (q (q (w 0x87c40c40cb88b6 0xa6404f86e30356 0xb9405480650af2 0x1c2c2af80e704b2) (w 0x1bdc02e87af15e6 0x22032c16d08b6 0x10c443285590f52 0x19435540a98916)) (q (w 0x146429383110152 0x20c384807b076e 0x7a4382845b0dee 0x19606584a506ca) (w 0xed428681ef0351 0x1432032c36500ca 0x18b2011c3b50046 0x1afc54e8ad303fe)))) (q (q (q (w 0x1b7c2fd85d90dca 0x157c2bc86e30dae 0x31c17287af0e16 0x19401183b70a32) (w 0x116c37b80830e12 0x12941b281e90e0a 0x28d435540238196 0x1ec1c7802300cb)) (q (w 0x1bea011c45b0dee 0x20c384802303f2 0xd940f4805d0e0a 0x8e22d86f7094a) (w 0xe2c25781991101 0x1c640b581ad0bfa 0x21f453982ab0cee 0x87c3f5870b0072))) (q (q (w 0x1e43d7828b0626 0x1c7c2e186f31416 0x17dc01786ff02de 0x1d3c00487e90be2) (w 0x1740b680b901ba 0x1aaa041c6f701ee 0x205413a82a70162 0x5b437b84310ab2)) (q (w 0x20e07280828153 0x273404185090151 0x1c141ca838d0a46 0x1bec0e7845b00f6) (w 0xd940f48023004e 0x27ec27d4083894a 0x5ac02180390a2e 0x263421f836f095e)))))) (q (q (q (q (q (w 0x54a021c07901ee 0x1afc3a780a982ae 0x1a0c34386850bf6 0x2401780430d16) (w 0xbe0b683ff081e 0x17dc10f85c314e5 0x9ac136874f069e 0x19dc01784310172)) (q (w 0x1bfc3d783130e16 0x1c141c687e900e2 0x1bdc03d805d02da 0x9c37d81cf08b6) (w 0xedc01187dd03d2 0x20c2868195094a 0x1bdc03d806506ca 0x2b22011c45b071e))) (q (q (w 0x22017c10101b6 0x492021c20b0076 0x4d2018c031006a 0x146c3368617118a) (w 0xb642bd857d0ac2 0x1961b582ee806b 0x18a038c9910fa1 0x81203dc8d701d2)) (q (w 0xe642604083815a 0x2c612a8ab6815b 0x32e22083c1087d 0x39e1ee837f0a85) (w 0x98a058c1010161 0x2c7c39b40f1942a 0x1cac474878109aa 0x136c57e89fc8203)))) (q (q (q (w 0x115411e41438996 0x1440468b1282a7 0x149c0d28a5a80a3 0x16fc2348392811b) (w 0x28e051838a8333 0x50a0d2c1db1531 0x2a2c2a241438b62 0x6a629586ad13c2)) (q (w 0x255a028c5b500a1 0x15542ac832d0316 0x73e29189ee8317 0xbec0fb81a90b5d) (w 0x6a611883370452 0x14ca0e6c3210399 0xf941ee41db8212 0x10e454804283d3))) (q (q (w 0x6cc16884b10b09 0xdcc1f78a2b13ee 0x141c28985c08367 0x66c1b186530bd2) (w 0x6cc43e81c3044a 0xdcc1f783dd00ba 0x2a2456280e68367 0x2a0c1b681b30a36)) (q (w 0x1c8c1f7805d103a 0x15f4056843e81cf 0x15342b08ac7077e 0x8c416e88090a3a) (w 0x6ce40b8026815b 0x1b4a0f7c1f71445 0x7e611181f781c2 0x24320fec0e10011))))) (q (q (q (q (w 0x89451e420186ae 0x155c2c542038a5e 0x134051892e8413 0x1363368247048a) (w 0x102c06d84ad0011 0x83e12d86a28147 0x4a42fc864d0f9d 0x31c16b817f00ba)) (q (w 0x1fbc4c880a28427 0x10d4381840b1476 0x84c37b821988fe 0x86e26f81a08427) (w 0xb2434e86bf036d 0xfbc272877309da 0x1afc55e887e836f 0x8c4323864b0f32))) (q (q (w 0x84e24782128477 0x1bea11ec6b10669 0x213c48a42118422 0x31c48a424d866e) (w 0x1f3c32485f50dee 0x10b212ac2d70fd2 0x43c4af407180e2 0x2444381425981da)) (q (w 0x40a12dc0b901aa 0x1164381840b095a 0x1afc29689da8207 0x1bcc3e7864b0476) (w 0x61427e83e1146a 0x11644f282d708b2 0x1bcc4f28a348477 0x8ec0b6817509fa)))) (q (q (q (w 0x40c243849904b2 0x11fc2ba825b099a 0x84c383825508b2 0x1bec0b680328207) (w 0x16ec266825309fe 0x40c384849b0e06 0x1164198847f0b1e 0x40e109870704aa)) (q (w 0x1c0c45988310079 0x1c2c08d87090936 0x1c1c12a84590206 0x284a081c47f0426) (w 0x198c40e858106de 0x102c02e81290bee 0x1bdc3838173018e 0xa0c0de88708237))) (q (q (w 0x1abc23285650a96 0x20742c083c11276 0x1afc569882907de 0x17dc3cc87210cc6) (w 0x17409485f30be2 0x31c0b982430aea 0x46c37d84930906 0xd8a08dc6f70e0e)) (q (w 0x1d940804213802e 0x40c37f811b0e16 0x40638380ab0aea 0x2212020c0411421) (w 0x1bea080c7070202 0x253a02bc02100ae 0x102c23f899100e2 0x1c2424d870308aa)))))))) (q (q (q (q (q (q (q (w 0x40408186ff00ae 0x130c26488368237 0x1c2424d870308fe 0x46c08186ff00ae) (w 0xd8402941018202 0x170c331882080a7 0x40408f82188237 0x26b210cc707091e)) (q (w 0x384051403d807a 0x1c2424d870308b2 0x40c37f810101d6 0x1c0c20587ef0432) (w 0x47c23f84350936 0x1bfc08080eb0e12 0x1c2a051c2190206 0x1a643ff410191d6))) (q (q (w 0x40e06381730ba6 0xe9c04f421985ca 0x94e3d9898e8477 0x28c0b980c7062d) (w 0x1b0212ac7070dee 0x5fc18b805d041e 0x94c108420f8462 0x31c051870b0abe)) (q (w 0x15c38482e50dee 0x54c0cf421184aa 0x8442da88b300e2 0x1c612a84550816) (w 0x95402b80450e11 0x14a038c0710e06 0x1bfa0a9c361053a 0x104501407180e2)))) (q (q (q (w 0x114381404182d6 0x846266880c808b 0x17ca12cc67d0e05 0x96e381891508f6) (w 0x244419387d1078d 0x1c2212ac25508aa 0xb5c12d82550cb2 0x1c405187e9018e)) (q (w 0xe8403440718dee 0x56c0ae82b30022 0x89c32385ef066a 0x2dc3998869046a) (w 0x1c2416b88230d1a 0x278c3c089068023 0x28ec084840b135a 0x10d4038811f0e06))) (q (q (w 0x6c42ca878480d3 0x12cc06b832b03ba 0x18c432f86bd0f46 0x11ec31584e707c6) (w 0x3541f786f90f8a 0x10a43ef883e816f 0x15942fe865506ba 0x35e16782e101aa)) (q (w 0x28641480a10405 0x35e25984b901ad 0x1a5c20186e508e1 0x245c273876d06ba) (w 0xfbc05b82e101ae 0x28c21a80a101aa 0xeb447740b78aea 0x190c1a7804103ca))))) (q (q (q (q (w 0x16440da82f3106a 0xdc45885570632 0xa7c0c18319148a 0x1c405b86fb021e) (w 0x1bfc080870700d2 0x106424814c806f 0x278c3b080b91241 0x17641728109021a)) (q (w 0x1c1c38487b50dc6 0x1c408f8a3b0816 0x1a63848045086a 0x1a4385899b00e1) (w 0x1bfc01b8709008a 0x13bc3e28702806f 0x47c05184351476 0x1f14277404580e2))) (q (q (w 0x13ac25781f880d3 0x1a432687030ede 0xfbc1188339008a 0xb5c0bc80710146) (w 0x88a01bc707006e 0x2e40fb87fb03be 0x116404a898f0e06 0x842022c2e500e2)) (q (w 0x176402286fb053e 0x1c2c2af857b0dc6 0x3ac38482e500a2 0x1c422c80a30dfe) (w 0x1463bc8070808b 0xcc403882a30b25 0x1d9a034c037008a 0x191c3cc852306d2)))) (q (q (q (w 0x63c37981750672 0xb5c2668afd0446 0x27941dd83930462 0x3540388459021e) (w 0xac204ac0510e06 0x2542dd801102da 0x163c028870301aa 0xeec1c983310146)) (q (w 0x1c422c810f13ca 0x50c0c5882e8023 0x43c008870b0996 0x1164022833100d2) (w 0x1b3a008c071006e 0x184c33080378d7e 0x116351869b0d3a 0x1a74028c52b0235))) (q (q (w 0x5cc53b406992da 0x147411f846480e3 0xa6c312822f0c46 0x157c0638489093a) (w 0x1c6a04ac2e50486 0x198c56b40a38022 0x17dc0cd82130b8e 0x18bc09280f1048e)) (q (w 0x194417280c700ba 0x27ac3df81fa816f 0x2dc07a89830336 0x1274336838b0c0a) (w 0x25420b805d0912 0x1c1402e870b0cee 0x3f438140958022 0x28c384855f012a)))))) (q (q (q (q (q (w 0x1bdc00887050e16 0x1c143e08708812b 0x8c1c940a38022 0x1343db402b8056) (w 0x185c0b880c70596 0x2dc0cd8982809b 0x1764008870513d6 0x8fc336838b0dc6)) (q (w 0x44382870b0dae 0x157c2bd86f7082e 0x2de04a870b0146 0xf741b980c70c59) (w 0x1b8c2ec81ff121e 0x1b7433086d70dca 0x157c2bd86df0d7e 0x146c00887050e16))) (q (q (w 0x28c37b80b707d6 0x200438140b7812a 0x15ec36e8777016e 0x25437b80110e0a) (w 0x2de38580a30abe 0x3dc18481ad05ed 0xb9405140d5844a 0x6744f540b7816e)) (q (w 0xc2c2f5863d0002 0x47415980f701ea 0x186c38c89030e22 0x1b5c2ec871f0dca) (w 0x101c25d855f0dc6 0x15ea06bc0110e0a 0x25437b80d705ca 0x2dc38580a30abe)))) (q (q (q (w 0x1b5c11f804c816f 0x4438282d90fe2 0xfac563404d8e16 0x1b7c35f804d0a36) (w 0x13616c870b0fe2 0x1f940cf80230a09 0x3b417d816707b6 0x1c6451a8711028e)) (q (w 0x118c25d84070c36 0x1b043838189009a 0xcc42dd855f04b2 0x1b5c372871f0aea) (w 0x5ec37986e10ede 0xb643f886e30c9e 0x25400887050e16 0x13605b86f70146))) (q (q (w 0x18ba04ac5550055 0x3dc12180a300ba 0x4438286f70df6 0x66401185e6816f) (w 0x125406bc7070b6a 0x1bfc026831b0146 0x179c38340eb816e 0x1bfc075845f014e)) (q (w 0x13405185750022 0x14042348a34814f 0x8bc430816d05f6 0x90c063862f105a) (w 0x3ae008870501ee 0x3c619080230331 0x1fea04ac09515a9 0x3f605c80f58046))))) (q (q (q (q (w 0x29c05182190e0d 0xbec39341018dee 0x44382819f0b7e 0x94c3418960821b) (w 0x2bfc07e80f70ba6 0x16d408680eb095e 0x28c37f804d0202 0x1c1437b86fb014e)) (q (w 0x29e438140eb8022 0x1bdc05380a301d6 0x1c1a075c0a305ca 0x25207ec6f70206) (w 0x3f42da821d0b7e 0xb94257804d0636 0x198435f80e6812b 0x1a6434d869d0c26))) (q (q (w 0x1c141f784e70d46 0x1342c786f70022 0x13418d80d704f2 0x207204ac095082e) (w 0x179c383888b0876 0x17ec33186991326 0x1ce433f867b0ed6 0x254381845f019e)) (q (w 0x1bfc026870501d6 0x29c05186f70022 0x28e2008606812b 0x83a053cb0b0e05) (w 0x1c143e08709092a 0x33e37b80950022 0x13406780590e0d 0x214412281ae80b3)))) (q (q (q (w 0x33e0638855125a 0x33c06bc7e90129 0x9e437b804d0b1e 0x16438482d9016e) (w 0x25fc43d4059812a 0xcc437b82310552 0x13405b832d012a 0x3b437b80c701ae)) (q (w 0x2c1c04a404d80b2 0x1c140268703040a 0x234c1a7404d8022 0xaac0da818d0fd6) (w 0x186414f86b90de6 0x65c2e386fb0d9e 0x102417d81110026 0x1ec4297825f04ba))) (q (q (w 0x198435f8735087e 0x176438f86e50ef6 0x1a6c34e86390c26 0x13b41b986a30d2e) (w 0x13438584b70db2 0xfbc00887050e12 0x10843ce87808027 0x1bfc00985b300b3)) (q (w 0x4e0088709014a 0xd3c379884303c9 0x41c0c182670b22 0x1ec40da82fb11a6) (w 0x1c7c384870b0d72 0xf5c15740958dca 0x242449240b78f86 0x1c7c37288f11016))))))) (q (q (q (q (q (q (w 0x90c0cb819b135e 0xe7423240c7896e 0x1540e386cb0456 0x242453a851f0d4e) (w 0x1afc3b782850e32 0x1c7c37285c30cc6 0x188c314862b0e42 0x90c1b880c704c6)) (q (w 0x31c13140cf896e 0x33c221868b0bb2 0x55c53a40c7896e 0x15400a40cf8d2e) (w 0x198c35f851f0d4e 0x242408887db0c52 0x1b9414287191016 0xdcc06787210e3e))) (q (q (w 0x31c25b824306e2 0x13414f86fb002b 0x33a06bc0110e0a 0x35c067c4430e3e) (w 0xa7c37d80c7096e 0x35e0088705009a 0x35c385876500b1 0x4438480a50dfe)) (q (w 0x5438240598026 0x31c25b80cf0022 0xc7a00ac0110e0a 0x5438587650642) (w 0x4c0b687090dfe 0x5dc3f5401580b2 0x16440e882f3069e 0x5437d81070632)))) (q (q (q (w 0x1c2437f804d00b2 0x512009c01302da 0x560c187490e7a 0x12543da872512b1) (w 0x25842bd4059896e 0x1a6434b87230e3e 0x33e24a80c792b2 0x35e171874107b9)) (q (w 0x19dc3fa81c1052d 0x35c232852d06e2 0x1a5406385850922 0x39e1f784b70abe) (w 0x197c35e807900cd 0x1dc40b580090c1a 0x2e406d812b01c2 0x1a443a4067809a))) (q (q (w 0xfbc02d823302ee 0x2fc267886881d7 0x7b41ca830f0b8e 0x75443783ff081a) (w 0x59c3978207028e 0x12bc24a824302d6 0x10341d9809881fb 0x10bc0af846f07aa)) (q (w 0x1b9c07e81331062 0x15d4272800b06d6 0x122c1d9823a8133 0x5242ad839306ae) (w 0x59c397840f0166 0x1d404c873f0012 0x11c2578067009a 0x1bcc2ba86fb0486))))) (q (q (q (q (w 0x1c14272849501d6 0xd3446e40998022 0x1bcc04c82370472 0x125406384af01d6) (w 0x39c38583210306 0x1c14026829f0df6 0x6fc08d40fd8022 0x176414387db037a)) (q (w 0x15ec37186df0c72 0x40612185af0aba 0x271c004840f1241 0x59c02f810380c2) (w 0x31c07584af0de6 0x125409c812f026e 0x60c190804701fa 0x90c073870b0aea))) (q (q (w 0x1c14026829f0df6 0x1c2a063c4e50022 0x39e008870500b2 0x36c070812d11cd) (w 0xa1437a830c81fb 0x65416a86310d7a 0x1b430b802d0c82 0x28f2016c243072a)) (q (w 0x270c16a821f0d7a 0x167c28682b9032a 0xaac016840d0a52 0xdac37388dd111e) (w 0xca439f81bb06f6 0x14d437980fd0276 0x404075852b0a6e 0x9e41218047002a)))) (q (q (q (w 0x163c06383ef0aea 0xc8425784b50962 0x44382804d0306 0x4c24a86ff01ce) (w 0x3f437e89fe805b 0x4ec0b5845d0aae 0x1bec083820d156e 0xc8425780c7005a)) (q (w 0x1394008804d0306 0xb637f801301ce 0x244059859f0ef9 0x240b58167081e) (w 0x1bcc02f80610e7e 0x90c023810101d6 0x60c1f7857504f2 0x1b624a8321009a))) (q (q (w 0x11743a284730861 0x59c00d801f0ab2 0xec0048ab70086 0x1b437d80b1020e) (w 0xc8425780c7005a 0x4c073804d0306 0x33c27280110dfe 0x4e00980110e0a)) (q (w 0x1c1425b8045101d 0x14ec28b401b8022 0x1d4271872f0376 0x1752016c183016e) (w 0x161c2ee851908fe 0x1b541a3834d0ada 0xa7c272802d043e 0x1c2c1f787090306)))))) (q (q (q (q (q (w 0xf3435a402d8e0a 0x7d404e86e50b0e 0x29d41e9807f0d2e 0x6ec4b1847f0f02) (w 0xc4c19d834100ea 0xb417d831d0686 0x3b4272801b0de6 0x1bfc009829f0306)) (q (w 0x1c2c38480a5009a 0x1f1a016c0110e0a 0x10b4217847f06b6 0x17c03080088077) (w 0x11400d86f2808b 0x4e409b803b081e 0x1c2c25b802d0092 0x1c1438480a5009a))) (q (q (w 0x265a00dc3ef0022 0xb62d989a90ff2 0x4c0c180ed0036 0x1c24052804d0dfe) (w 0x158c098401b8022 0x7140e383a3035a 0x18e430985d90e46 0x10ec59b86670cbe)) (q (w 0x3ec07c8243096a 0x203a01dc23300b6 0xfbc24a817700d2 0x1bec01d823300b6) (w 0x44382804d053e 0x8e41a689968077 0x26409c810280bf 0x15d4272804d00ce)))) (q (q (q (w 0x5ac02f8079095e 0xec37984af02ce 0xa7c0c180ed0642 0x2ab421e403b809a) (w 0x3442a6851b0b9e 0x1dc438f857b0afa 0x256434c86970e46 0x17e1f78585092a)) (q (w 0x1bec07d80f90076 0x44382804d053e 0x1a5c56786808077 0xd74187888b0b0a) (w 0x214c09e80490aa6 0x100424685c90172 0x1c2c01d870308ba 0x3e407683ef00b2))) (q (q (w 0xa7c37d818301f6 0x6c02686ff0026 0x6e27280110e0a 0xee3ed89090261) (w 0x18a437285c30b35 0x66c06882630c46 0x120c33688c500aa 0x1f6a024c4b70926)) (q (w 0x19dc3fa86230382 0x29745694067847e 0x1540cd80d10456 0x185c2b388c50c3a) (w 0x120c03380490cda 0x4438280130926 0x1b9401d40498142 0x1a8c34b86390bb2))))) (q (q (q (q (w 0x12dc050804912b2 0x44382801301f2 0xec016870a8077 0x3b437f804d0306) (w 0x4438480a50026 0x149410487e6805b 0xee076859105e6 0xc64149874507b5)) (q (w 0xec3c084a30306 0x44052804981da 0x1c2401686fb009a 0xb600d80130dfe) (w 0x3c0cd82d50cbd 0x10ec1878651118a 0x10343f08392801f 0x1384059800f072a))) (q (q (w 0x3ac25786f302ce 0x9e41f780ed00be 0x1c1420b80fb01f2 0xc8402681830022) (w 0x21b42e4400f892a 0x1254007870308ba 0x13402c870b0306 0x6c00980ed0dfe)) (q (w 0xb4008870509ca 0x5ac2368744801f 0x7c01f84310eb2 0x24070813b00c2) (w 0x2c40c186fd0372 0x15642ab831b13d2 0x1174021403f956e 0x2c418d8183007e)))) (q (q (q (w 0xb400786fb01ce 0x1bfc272804d0022 0x3e00d801301da 0x124c24182690c2d) (w 0x28400781590aca 0x13437f829f0df6 0x4e38580110e0a 0x249409880d104c1)) (q (w 0x1afc183880b034a 0x18e42ec871f11e2 0x1a8c34b869d0e62 0x29d200dc243096e) (w 0x1c14007801b0026 0x1c2c05083ef0022 0x13437f829f0df6 0x185c11f86968027))) (q (q (w 0x1594249848309da 0xb61f784b702b2 0x1c2c01fc0a1001e 0x13437f829f0df6) (w 0x2afa02cc0110e0a 0x70c40d835f0502 0x4c42e580550f8e 0x24240d2861f0c3a)) (q (w 0x184c37286610d7e 0x1a5c34d869d0c72 0xfbc25b8a750d46 0x17e07d80f90142) (w 0x1c2c007801300b2 0xa7c37d80110e0a 0x1c12009c04d0dfe 0xfe3858011007e))))))))) (q (q (q (q (q (q (q (q (w 0xfc53a805f0035 0xfbc0088705001e 0x1a5a00dc70b0142 0xb4276852f0ef6) (w 0xec1f784b702b2 0x4c00786ff08fe 0x1c24385801b0df6 0x252016c0110e0a)) (q (w 0x1a5c34d86610092 0x1c24052802d14ea 0x4c25b86ff009a 0x1bec38580110e0a) (w 0x16e430440138036 0x1bfc02680130aea 0x1bec272800f0592 0x2be459440138036))) (q (q (w 0x1d9400dc8ed0efe 0x29400782c90b1e 0xb9400987090022 0xb5c3b9400f801e) (w 0x6ca009c4b702f2 0x3a016c55f0d62 0x44382870b0026 0xee06d81fc8027)) (q (w 0xe4c03e814b03a9 0x604074816b02ce 0x18543598aec807f 0x1afc3b78a3d115e) (w 0x1914325864d0e42 0xb5c0bc87cf0462 0x4c2c784b1096a 0x3c00887050df6)))) (q (q (q (w 0x3c16b81790ee6 0x1c2442f8a3c8093 0x8c432583af0d7e 0x1240bc83ef0f9e) (w 0x4e007801305ae 0x5e400984af0ee5 0xda007c00f05ae 0x192432586610c1e)) (q (w 0x2b7c2b187bc8027 0xd201bc6170bfa 0xd616c83390f76 0x287c1d28a3507f9) (w 0x2282024c4a70a0a 0x55c37987d5146a 0x1c24019808f02ea 0xc0c0c282ed0092))) (q (q (w 0x134007870708b6 0xcc03785ba8067 0xcc438280830e06 0xce385800f0022) (w 0x1ff441180d10069 0x274c0ba823505f6 0x11fc38486f30772 0x1eb40248a350726)) (q (w 0x90c17682f109fe 0x116c269818505ae 0x4438283e90e06 0xd6026800f0e0e) (w 0xbb42828a1f12a9 0x1c7c26086a68093 0x188c24b8485159a 0x16610285830e1e))))) (q (q (q (q (w 0x164311871f0195 0x16610284010b06 0x17e38180a30409 0x1f944a5844912b9) (w 0x67c1b2804906ae 0x186425e890880cf 0x26c4337863b0c2e 0x1224033842b07fe)) (q (w 0x15e4171857b0a36 0x67c37280810dc6 0x1d8446186230bb2 0x64412180b90076) (w 0x116c17286fb0abe 0x15c38483e90e06 0x3c38380110e0a 0x742864069809a))) (q (q (w 0x14a401f8063003e 0x1ec1c9403f8626 0x4f40b389c71486 0x18c002847680db) (w 0xbb42818a3513aa 0xfc0e8806d0686 0x116c0c8813d00ae 0x10ca002c0f50fca)) (q (w 0x14461819f00ce 0xfa4381845b00d2 0x3c383804d0322 0x22aa002c0110e0a) (w 0x15242a5857b0c02 0x1afc371819b0872 0x176442080d70e42 0x8cc1f986230c52)))) (q (q (q (w 0x11417286f3131e 0x5409f80b901b6 0x644008870508b6 0x15c384855f009a) (w 0x14023800f0e0e 0x90c007870700ae 0xcc37f40058df6 0x1637d870b000a)) (q (w 0x116c00285e70545 0x56026800f0e0e 0x3c383845b0bcd 0x191c1a8403f809a) (w 0x160c02287990de6 0x1c2409f80b901b6 0xd42d881850e8e 0x134007870708b6))) (q (q (w 0x1400a803f0dfe 0x44382805f0df6 0x10e2002c6fb0486 0x17643ed898f017e) (w 0x15ec37186d70c72 0x1c14172883108fe 0x116c005855f0022 0x1c24026800f0e0e)) (q (w 0x11c007870700ae 0x13437d82430e7e 0x56007870700ae 0x1c2437d803f014d) (w 0x1400a870b00ae 0x1bea00ac00f0e0e 0xce00a86ff0066 0x1bcc371864f06a1)))))) (q (q (q (q (q (w 0x214022801f0692 0x1cfc38480e1028a 0xb5c2d8818501fe 0x1bfc00286fb006a) (w 0x116c01980150546 0x7e026800f0e0e 0x1a2c36286e30159 0x4d40e581c91286)) (q (w 0x7b402c80c30b96 0x1004102828f05b2 0xcc2c7801f0e06 0x3b400a86ff0462) (w 0x440078705000a 0x132002c6fb0486 0x560078707030a 0xa7c0c883190085))) (q (q (w 0x1340078707000a 0x11fc45a88c0803f 0x1a3c1b58831003a 0x1bcc11983f3003e) (w 0xbc1058709008a 0x140c88057053e 0x134007870708b6 0x3c0378704803b)) (q (w 0xbec146401f8022 0xb401d842b0372 0x13fc02484af0866 0x1400f87090b76) (w 0x134007870708b6 0x1c2c00e86ff002a 0x193c0d9401f8e06 0x1fc44bc86e305f6)))) (q (q (q (w 0x67c25387090b76 0x116c002801f08fe 0x54026800f0e0e 0x1c2c00e86ff05ae) (w 0x1402681070e06 0x1ea44ae8744802b 0x271c51a401d80f2 0x253400e803b0112)) (q (w 0x59c0b5845b09fa 0x1b200ec107030a 0x230c37e803b0ae2 0x81c00e819f094a) (w 0x41c269832d02d6 0x5422d8011030a 0x140078707009a 0x4438283e90e06))) (q (q (w 0x3e0f3809e800b 0x1202008c3690dcd 0x12e42cb40158962 0x12bc4de401d8a5a) (w 0x19b43528384803f 0xc844d3402d8cd2 0x26f4004402f8b6a 0xd61bb85d08067)) (q (w 0xee4ad866b11a1 0x1dd4032803d0f01 0x1438484570816 0x1aa4461803a807f) (w 0x14013403b9062 0xab40bc87948087 0x12dc2c7823107de 0x14d42064047800a))))) (q (q (q (q (w 0x5f40ea83d9104e 0xf3c25088350a46 0x13940db84af0342 0xf62024c0050ad2) (w 0x2be429a86a311b6 0x11fc255878109de 0x8c41f781790092 0x11c27280070e16)) (q (w 0xea023c0050e0a 0x11c383845b094e 0xfc37f800501c6 0xee00280070e12) (w 0x102c1b589bb0065 0x241b284608067 0xc9c22a8a2d01ba 0x1bda01fc7071222))) (q (q (w 0x14432540478076 0x1bec1818a37111a 0x8c40bf805d004e 0x13600283ef0dfe) (w 0x6541bc88870c21 0x1460028277022a 0xb6c1e081ad1055 0x95c43d8839059a)) (q (w 0xf14118817f0f0e 0xf3a02cc3ef00ba 0x16405c80510436 0x1bec15383c5095e) (w 0xfbc026870b004e 0xec272817f0462 0x11c02e86ff0e12 0x1c24205803f000a)))) (q (q (q (w 0x61c0b4403f800a 0x3ac0a680870de6 0x128c3c0831303aa 0x93c218802908fe) (w 0x1d2c13a803311de 0x1c1c090840b09ba 0x802014c00500ae 0x52401940478f02)) (q (w 0x11c48684d70f4e 0x69c089844f0f02 0xa6002840b0052 0x3942c0801f0011) (w 0x102c01480b901ba 0x5cc00280570e0e 0xec37b80570e0e 0x8f200fc709007e))) (q (q (w 0x18644028a910ace 0x8a411081290eaa 0x2044351864f0bf6 0x12dc2d4804b03c6) (w 0xb02014c17f00ba 0x12437d847f01ee 0x5fc014870b004e 0x7c382803b0dee)) (q (w 0xa600286ff0e12 0x6c417f880510b1 0xc0c06a82f70fd2 0x1c1402186fb01ee) (w 0xec37b805d003e 0x2242019c6ff0462 0x1eac0e783cf15fe 0x1c1c25380330e16))))))) (q (q (q (q (q (q (w 0xa600287090052 0x1c3407b80270df5 0x9e00283ef096e 0x9c3b2801b0e15) (w 0x48402b870702e6 0x1c2438280290662 0x1400f803b0dee 0x7e00386f68037)) (q (w 0x24057803d06ad 0xbbc22b840b095a 0xa6382800500ca 0x26fc376876f124d) (w 0xce37f801b096e 0x6c16f817510b9 0x140c23f8a350de6 0x16ec0c287e5143e))) (q (q (w 0xe4c00d858f0aea 0x116c07187fb0646 0x1bfc00280330e0e 0x1400f86f70052) (w 0x290c128855a803f 0x13840b280090b46 0x219c03f80e30a66 0xeba014c0050a6a)) (q (w 0x6c383823107de 0xce00280070dfe 0x8c41a8805b0c7d 0x251c2ef86b68077) (w 0x1afc04589e100ee 0x192c0d881ad0bc6 0xfcc02d81750076 0x21aa01dc23106a2)))) (q (q (q (w 0xa439f879f139a 0x1bcc51a807f0f5a 0xe4c1dc88c30076 0xc8c07a81850fca) (w 0x1bfc385803308b6 0x6c2ba80e3000e 0x2ac200fc005003e 0xa61448285035a)) (q (w 0x169200fc01f0ded 0x17ec372884b003a 0x1a8c34b80bb018a 0x157c3ff8a0d14ee) (w 0x125400f817300ba 0x3b40a0401d8036 0x1a8c1b785fb024e 0x7438587ff141a))) (q (q (w 0x17400d8173092a 0x1a4a00ec705003e 0x67c015842d045a 0x7438384551126) (w 0x7600287050816 0xa2013c173004d 0x62019c61715c2 0x1b5403c846503ae)) (q (w 0x9041278009050a 0xdac285827509ba 0x1c6439087530cee 0xc141f585f10e3e) (w 0x14e437f805d07c2 0x1afc36786f301ee 0x3d42fb85c30cc6 0x7400d80270e0e))))) (q (q (q (q (w 0x6201dc005003e 0x68c3088019843e 0x1fc1488275032a 0xc1401d89730726) (w 0x24c41c283e106de 0x3d429c87530dfe 0x17c439080270e0e 0x6c35f86cf0de6)) (q (w 0x49c2fb85c30cc6 0x7c00e80f700ba 0x1a7c2a1403d800a 0xdbc1ef852b0b32) (w 0x1b942af879b07ba 0x49c2fb86bf0be2 0x8ac344403f80ba 0x110c06280170066))) (q (q (w 0xfc1f5837d0cd2 0x25cc51a839300fe 0x1b3c379803d06b6 0x170c33186bf0e32) (w 0x17c42fb87210e3e 0x19dc07b8417024e 0x1c1c02e80f50fca 0x7c00e801b004e)) (q (w 0x45c0548124802f 0x18e42fd871f0d86 0x197c32e86650cc2 0x17433b80f70cce) (w 0x15f43a08542807b 0x170432983630a36 0x2ec062815702aa 0x1c6448f889c807f)))) (q (q (q (w 0x17dc38f86e50d7e 0x14ac01f874f0be2 0x28d41c9807f07be 0xd6c1b7837312e6) (w 0x3dc20b8a83121e 0x1f9402e867701aa 0x11aa01fc16f0de6 0x55c01687190d0a)) (q (w 0xb605d80c5029e 0x6540d18019038d 0x7ac04d4019800a 0x6428689cd0a52) (w 0x170c4b9839300fe 0xb43a785f70076 0xf401f83e107d6 0x3d400b816f0de6))) (q (q (w 0x1c1c33b8575082e 0x14e402e80270ea6 0x7c00e80f70036 0x92c1af8032802f) (w 0x283a00cc7190f62 0xfe401584fd07fe 0xe341c78023094a 0x150c2ca86a68047)) (q (w 0x119452c851f06be 0x2a0c1ee8019060e 0x1c6402e867701aa 0x75c014401981ee) (w 0xe40b582fb0626 0xf841f580730c2e 0x1e401187e50032 0x1afc38c86cf0de6)))))) (q (q (q (q (q (w 0x1c7c37285c30cc6 0x242f885f70e42 0x2e406e80e50e9e 0x9c3838753002e) (w 0x14e437f805d0cee 0x7c00e80f70036 0x8c0cc4017800a 0x1c1c2da8193109a)) (q (w 0x1a8c36786f3112a 0x1c7c2e186630d7e 0x49c2f885f70bf6 0x6c29c86ff00ba) (w 0x1c2c00f801d01ee 0x3c42f34019802e 0x640b987070b6a 0x14e437f80170e16))) (q (q (w 0x7c00d801d01ee 0x5c02186fa802f 0x19142a785da802f 0x5e416f87bd066a) (w 0x8c40bc83368033 0x2a4a00dc6fb0606 0x6c326876f0156 0x1c2200dc3ef002e)) (q (w 0x6a200ec3ef075e 0x137c247817912d6 0xfbc00b87030e0a 0x13ba00fc5690aea) (w 0x19343b78179091e 0x6c385801d003e 0x1c0c37d823107de 0x1c37f401b802e)))) (q (q (q (w 0x1400d801d8dee 0xc041f380368037 0x5e400c83af1046 0x640d680368033) (w 0x208c4c5801507ce 0x8c40bc82df075e 0x1c0c37d8205091a 0x1400e801b002e)) (q (w 0x2bd42478070802b 0x1c0c00a811f00ba 0x141374015802e 0x6e00282748033) (w 0x37a00ec00501b1 0x14128401f800a 0x9e002824e8047 0x69a014c0050345))) (q (q (w 0x1425f402b800a 0xce00281d8805b 0x1d5a01bc0050215 0x1440a4039800a) (w 0xf600284668077 0x78201fc005104d 0x140034047800a 0x12600282be800f)) (q (w 0x1c1a002c00503dd 0x2964208404b802a 0x278c01c404d961e 0x4242668035126e) (w 0x12c38486f708b2 0x2bd43f4824c806b 0x8c401a811f0e06 0x29fa01ac0170606))))) (q (q (q (q (w 0x8437f403981de 0x8602580350e12 0x5c11881f30e05 0x54c49240358042) (w 0x126c2bb82e70a7a 0x14600386f715ea 0xe141ae8af5056d 0x5436e87770cc2)) (q (w 0x15e00386f700ba 0x166028849b05a5 0x14b428b836f00ae 0x22b446c87110a56) (w 0x5c381855f086a 0x1bfc00386f70042 0x6ac3728721006a 0x22240a8884480b7))) (q (q (w 0x2bd420285c50936 0x1bdc010855f00a2 0xd438186ff000e 0x9ec1408307002e) (w 0x19bc339405180b6 0x4941c289870836 0x1b8c36e85fb0cc2 0x14ac28b836f00a2)) (q (w 0x5c38180210abe 0x1bfc00386f700ba 0xa040d881ab006a 0x243a028c05b04f6) (w 0x1c5415b83e50782 0x17cc2fb876b0cc6 0x15da02fc05d024a 0x19bc28e86c70832)))) (q (q (q (w 0x33405e8987124a 0x492031c1b100be 0x18c37185fb0192 0xa0413d80510b2e) (w 0x10d400a805b060e 0x5c38180210abe 0x1bfc00386f700ba 0x14a028c6e5006a)) (q (w 0x184c331887d0a82 0xd84212867f0cf6 0x2b3428e857680b7 0x18e2e585c70c3a) (w 0x15a02dc0cd00b5 0x4031865706ea 0x3cc2a8824900b6 0x2bbc14482830a5a))) (q (q (w 0x10d445688d90e22 0x1c37b80210abe 0x5c01a87030dfe 0x602886e50e42) (w 0x26f450080230011 0x44c1ff816700af 0x18a02dc00b00b6 0x2c3a032c0ef01e6)) (q (w 0x170c211887d0456 0x4942f985f70ed6 0xa1c2a88af500ba 0x19600386f700ca) (w 0x21f4033cad90065 0x16c03286e30c26 0x157c2ba858f0a5a 0x17400b87030042)))))))) (q (q (q (w 0x1d4c37f80070dee 0x12c2668035002a 0xc1c17d80510e42 0x206202dc0010612) (w 0x109431d867f1596 0xffc02b40698d8e 0x17c0b3827d00d2 0x2c1b080cd0226)) (q (w 0x1c0c2ba84350b1e 0x1c37b805d002e 0xd400a87530dfe 0xbec028804b099a) (w 0x16c2cb8001060e 0x15e010855f0dca 0x1b0c0e180470a85 0xe1c33386650c26))) (q (w 0x15c03283e50782 0x1bdc02e80170e06 0x1c8401a86ff000e 0x4184830700a2) (w 0x157c372805b0b2e 0x478042 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15237978978868055752759),(2,2398360486598288908292),(3,1581209),(6,38085775418257145715695636),(7,62871116268431285492482184),(8,8043708252778291855493),(9,2629649),(10,1491041),(11,213),(12,101167016476820),(13,103366039732372),(14,10268876947),(15,10268876933),(16,968373983966625847),(17,1466515),(18,732878034710687581045199618052),(19,1532083),(20,1417381),(21,1351813),(22,1148555906575171732),(23,140203706294465),(24,1261046930004410375),(25,1333226020949524484),(26,968373983966142519),(27,17114833121),(28,10330559517483923038216),(29,116010826104980),(30,9445602264932588716177),(31,17114480827),(32,9408911438769273659538),(33,183),(34,84122438606985),(35,15238722090952205262903),(36,101166076862611),(37,1835190),(38,517290344743235861669418953372255597838382),(39,16979255381),(40,15237978978868055695399),(41,1477227412390617093),(44,7707793532026232286343504964411410),(45,15237978978868056154167),(49,63140865403067022558986736282128924676),(51,10920733727355027128324),(70,13758734469),(82,16980295892),(90,117661972979867),(137,14429642884),(140,47834460512281),(145,15938549880221713530900),(177,8302021225952035651731),(204,1153061707440554174),(230,1153061707239137452),(237,7969961797884983779461),(244,202318528765997),(249,4686035991409254129712),(258,8322211925),(259,14362730639),(266,1013423728363749521),(267,549710667369788644338594611334),(273,999917878961709188),(347,841828244438998068338845384724),(361,208915598639163),(371,208915598639149),(424,175930249584657),(449,391859901187940377),(452,14021002745424701399048),(461,140204511600833),(478,180326282944580),(502,999917324843245639),(572,13578280910192841883696),(574,9408852908469007302810),(665,7969682573058819367045),(719,1157565308007497906),(738,124824616366432827151122451),(741,222652312633348),(747,9408839372927153684625),(755,140202833805505),(769,3252517),(777,3547433),(793,1724912745834758182),(796,3547447),(816,3449161),(823,3309667),(824,1878068121400131634),(868,3136320334185749331972),(882,3383679),(883,882800644653645957),(912,3383607),(913,3416445),(916,131401304367238),(925,1148536666665402521),(927,10268893316),(937,10805313600),(955,3449173),(967,1148541612990840974),(982,9445881507353825247385),(1027,140204578291884),(1042,15385147558010427047996),(1060,140203706245310),(1081,1711436586065502273),(1086,162730942447641),(1109,1396163717401862163),(1132,1720444885033402430),(1139,67102393472018342376251524),(1159,180325276237849),(1167,1720444884026351671),(1170,2140070034721686568964),(1173,1531292598890307652),(1178,767541564847209835210221961220),(1242,117661972783259),(1246,122060220809351),(1262,138554371571901),(1264,202317522141249),(1306,123709689569425),(1313,14161494171),(1318,3320796782121629925382),(1334,1711436585126027349),(1342,180333262274585),(1345,180325276221465),(1347,175926223028284),(1381,26575585329),(1391,1819489987813892140),(1402,10201243669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2614025 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (w 0x14c1de83eb056d 0x180c0198361019a 0x1ddc330887d1596 0x11c37186dd0c26) (w 0x4183805b0b2e 0x10d400a86e500a2 0x5c38180210abe 0x1bfc00386f700ba)) (q (w 0xf940264001806a 0x33402984291256 0x7a4031403386c2 0x6b40d88033124a) (w 0xe141f68424808f 0x29f2026c361019a 0xffc364845307ca 0x1342e5866f0ce2))) (q (q (w 0x1ba431c828501da 0x1742af88d90dde 0x1640238249060e 0x1aec33a84cd0362) (w 0x19741c485f10072 0x1c0c2af80010dae 0x17401080170096 0xd437f80070dee)) (q (w 0x293420e8030808f 0x29b42bb8a83121e 0x157c296853f0a82 0x17401980668063) (w 0x247a019c87d044a 0xcc12483070c66 0xe4023887d0062 0x182c32e86750d76)))) (q (q (q (w 0x17400086d70be2 0x1c0c37f80070dee 0x5c010855f006a 0x7ca010c7050003) (w 0x1c2400386ff0462 0x5c05287030dee 0x46438140018002 0x600b80010042)) (q (w 0x32010c3830dfd 0x1c2c01b87090936 0x5c000870315ea 0xaec521400d823e) (w 0x76c2ac82170036 0xac39d8109030a 0x132c1118003003e 0x438384590e16))) (q (q (w 0xe37b8705002a 0xb9c1b0854f1269 0x2094455887305a6 0x191432387210e46) (w 0x81416f849b150e 0x4e00983508063 0x34c0e286130245 0x75c56f85cb00aa)) (q (w 0x5ac4da820703aa 0x3ec07c828102ce 0x126c21a801701da 0xce17d820505be) (w 0x24c011859f0f59 0x614299813d0012 0x7c4007403580f2 0x12400d8a350272))))) (q (q (q (q (w 0x3e0c2802302c6 0x19d401280c10b89 0x209420f82410c1a 0x1b9c2b7835b0ab6) (w 0x114004814d0016 0xa428b8035001e 0xdec0ea81bb03ae 0x2d44da820700f2)) (q (w 0x59c0b58215028e 0xbec16f849b0802 0x4c37982fd0602 0x6140188033040a) (w 0x1bfc118870b09a6 0xc37b8007086a 0x438180150e0e 0x1af44f04009802e))) (q (q (w 0xd6c29583e1104a 0x1ac3738849012e 0x5a44da81d5029a 0x209435e400f802e) (w 0xf8428689e106b6 0x11bc1c784fd13ba 0x9c01f82c7082a 0x6e00b81d5100e)) (q (w 0x71c220838108f1 0x183432f86830d7a 0x1b9c002835b104a 0x145c295801b03ae) (w 0x3c0b0807f06f6 0x81420084350376 0xbec2698231009e 0x175a002c02b0016)))) (q (q (q (w 0x2e0e985370082 0x13dc0ea847d0021 0x6401d85ab004e 0x58403f8133005a) (w 0x184005800f000a 0x1cfc08280ff0056 0xbec16f849b0012 0xcc10280130de6)) (q (w 0x1c2c26981850062 0x1c21a86ff0462 0x5438380030dee 0x1600b80010e06) (w 0x7c00e873f11cd 0xbec00986f3000a 0x1c2c26981850062 0x1c00182050dfe))) (q (q (w 0x1c0c00a87070dee 0x1e3a001c0170002 0xf404687290226 0x15540e68199137a) (w 0x16d401783210736 0xc00686ff0ea6 0x4383870b0996 0x843824005802a)) (q (w 0x1400180170e06 0x1c22f85e6800f 0x47c38380050e16 0x400a80170006) (w 0x430df6 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H4 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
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
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h15 h28 h44 h58 h59 h64 h78 h79 h114 h115 h116 h122 h123 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u51 := (R u115 Z2594 115)
  have u52 := (R u116 Z2647 116)
  have u120 := (R u116 (R u115 (R u114 Z2674 114) 115) 116)
  have u124 := (R u116 (R u115 (R u114 Z2675 114) 115) 116)
  have u100 := (R u116 (R u115 (R u114 Z2676 114) 115) 116)
  have u84 := (R u116 (R u115 (R u114 Z2677 114) 115) 116)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u14 := (R (R (R Z3958 u60 60) u78 78) u124 124)
  have u17 := (R (R Z4011 u60 60) u124 124)
  have u81 := (R (R Z4012 u60 60) u124 124)
  have u20 := (R (R (R Z4031 u60 60) u84 84) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u36 := (R (R (R Z4111 u60 60) u100 100) u124 124)
  have u53 := (R (R Z4156 u60 60) u124 124)
  have u117 := (R (R Z4157 u60 60) u124 124)
  have u56 := (R (R (R Z4162 u60 60) u120 120) u124 124)
  have u113 := (R u121 (R u115 (R u114 Z2516 114) 115) 121)
  have good : Claims4 f s2614025 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u21 Z1140 21),(R u57 Z2067 57),Z3488⟩,⟨Z336,Z1358,Z2332,Z3716⟩,⟨Z541,Z1558,Z2485,Z4114⟩,⟨(R u79 Z808 79),(R u36 Z1825 36),Z3193,(R u79 Z808 79)⟩⟩,⟨⟨(R u65 Z66 65),(R u20 Z1187 20),(R Z2139 u44 44),Z3536⟩,⟨(R u1 Z408 1),Z1432,Z2358,Z3763⟩,⟨(R Z586 u28 28),(R u79 Z1589 79),(R (R Z2778 u50 50) u53 53),(R Z586 u28 28)⟩,⟨Z926,(R u37 Z1912 37),Z3240,Z926⟩⟩,⟨⟨(R u65 Z127 65),Z1235,(R (R Z2194 u44 44) u59 59),Z3611⟩,⟨(R u14 Z466 14),(R u85 Z1488 85),(R Z2406 u15 15),Z3830⟩,⟨Z615,Z1637,(R u56 Z2869 56),Z615⟩,⟨(R u20 Z1001 20),(R u37 Z1969 37),Z3317,(R u20 Z1001 20)⟩⟩,⟨⟨Z178,(R (R Z1312 u28 28) u58 58),(R (R Z2274 u100 100) u124 124),Z3654⟩,⟨Z500,(R u14 Z1517 14),(R u79 Z2428 79),Z3878⟩,⟨(R u79 Z761 79),(R u36 Z1727 36),(R u57 Z3111 57),(R u79 Z761 79)⟩,⟨(R u21 Z1083 21),Z2011,Z3390,(R u21 Z1083 21)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u85 Z1156 85),(R u57 Z2080 57),Z3506⟩,⟨(R Z349 u69 69),(R (R Z1366 u28 28) u59 59),(R u14 Z2339 14),Z3722⟩,⟨(R u79 Z545 79),Z1571,(R u116 (R u114 Z2580 114) 116),(R (R Z4165 u60 60) u124 124)⟩,⟨(R u79 Z812 79),(R (R (R u36 Z1844 36) u44 44) u52 52),(R Z3207 u122 122),(R u79 Z812 79)⟩⟩,⟨⟨(R u65 Z70 65),(R u20 Z1193 20),(R (R Z2143 u44 44) u58 58),Z3568⟩,⟨(R u65 Z440 65),(R (R Z1446 u84 84) u124 124),Z2369,Z3773⟩,⟨(R (R Z591 u28 28) u44 44),(R u79 Z1596 79),(R (R Z2803 u117 117) u120 120),(R (R Z591 u28 28) u44 44)⟩,⟨(R (R Z930 u81 81) u84 84),(R u101 Z1934 101),(R Z3259 u123 123),(R (R Z930 u81 81) u84 84)⟩⟩,⟨⟨Z141,(R u57 Z1248 57),Z2214,Z3616⟩,⟨(R u14 Z472 14),Z1500,Z2413,Z3835⟩,⟨(R u79 Z657 79),Z1647,(R (R u56 (R Z2884 u52 52) 56) u64 64),(R u79 Z657 79)⟩,⟨(R u21 Z1044 21),(R u37 Z1974 37),Z3322,(R u21 Z1044 21)⟩⟩,⟨⟨(R Z270 u5 5),Z1326,(R u37 Z2287 37),Z3661⟩,⟨(R Z507 u78 78),Z1527,(R (R Z2458 u44 44) u64 64),Z3882⟩,⟨(R u79 Z774 79),(R u114 Z1757 114),(R u121 Z3132 121),(R u79 Z774 79)⟩,⟨(R u85 Z1105 85),(R u36 Z2022 36),Z3408,(R u85 Z1105 85)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u85 Z1166 85),(R u121 Z2102 121),Z3512⟩,⟨Z385,(R Z1389 u123 123),Z2343,Z3739⟩,⟨(R u79 Z550 79),Z1580,(R u116 (R u115 Z2627 115) 116),(R u79 Z550 79)⟩,⟨Z822,(R u101 Z1895 101),Z3225,Z822⟩⟩,⟨⟨(R u1 Z92 1),(R u56 (R u20 Z1200 20) 56),(R Z2168 u122 122),Z3574⟩,⟨(R u65 Z447 65),(R u21 Z1456 21),Z2383,Z3817⟩,⟨Z600,Z1606,(R u56 Z2816 56),Z600⟩,⟨(R u20 Z944 20),(R u101 Z1939 101),Z3293,(R u20 Z944 20)⟩⟩,⟨⟨(R u20 Z155 20),(R u121 Z1271 121),(R Z2221 u123 123),Z3620⟩,⟨(R u14 Z476 14),Z1507,(R u79 Z2417 79),Z3861⟩,⟨(R u14 Z674 14),Z1654,(R u57 Z2928 57),(R u14 Z674 14)⟩,⟨(R u85 Z1062 85),(R u101 Z1987 101),Z3328,(R u85 Z1062 85)⟩⟩,⟨⟨(R (R Z294 u69 69) u78 78),(R Z1337 u122 122),(R u101 Z2310 101),Z3670⟩,⟨Z516,Z1539,Z2462,Z3895⟩,⟨(R u14 Z789 14),(R u36 Z1770 36),(R u121 Z3144 121),(R u14 Z789 14)⟩,⟨(R u85 Z1110 85),(R u36 Z2029 36),Z3432,(R u85 Z1110 85)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u85 Z1170 85),Z2124,Z3521⟩,⟨Z402,(R Z1393 u123 123),(R u14 Z2347 14),Z3759⟩,⟨(R u79 Z556 79),(R u79 Z1585 79),Z2753,(R u79 Z556 79)⟩,⟨(R u20 Z895 20),(R u37 Z1907 37),(R (R Z3233 u59 59) u64 64),(R u20 Z895 20)⟩⟩,⟨⟨(R u65 Z116 65),Z1222,Z2183,Z3579⟩,⟨Z459,(R u85 Z1478 85),Z2390,Z3825⟩,⟨Z611,(R (R Z1632 u28 28) u64 64),(R u115 Z2851 115),Z611⟩,⟨(R u115 Z982 115),Z1958,(R (R Z3311 u120 120) u124 124),(R u115 Z982 115)⟩⟩,⟨⟨(R u36 Z159 36),Z1288,Z2256,Z3649⟩,⟨Z488,Z1513,(R u79 Z2424 79),Z3874⟩,⟨(R u14 Z687 14),Z1658,(R u121 Z2944 121),(R u14 Z687 14)⟩,⟨(R u21 Z1077 21),(R u101 Z1998 101),Z3339,(R u21 Z1077 21)⟩⟩,⟨⟨(R u79 Z331 79),Z1341,(R u101 Z2320 101),Z3710⟩,⟨Z528,(R Z1550 u78 78),Z2478,(R (R Z4047 u60 60) u124 124)⟩,⟨(R u14 Z793 14),(R u115 Z1811 115),(R (R Z3180 u58 58) u64 64),(R u14 Z793 14)⟩,⟨Z1129,Z2052,Z3437,Z1129⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u21 Z1142 21),(R u57 Z2070 57),Z3491⟩,⟨(R u79 Z343 79),(R (R Z1363 u28 28) u59 59),(R u14 Z2333 14),Z3718⟩,⟨Z542,Z1560,Z2486,(R (R Z4121 u60 60) u124 124)⟩,⟨(R u79 Z809 79),(R (R (R u36 Z1839 36) u44 44) u52 52),Z3204,(R u79 Z809 79)⟩⟩,⟨⟨(R u65 Z67 65),(R u20 Z1188 20),(R (R Z2140 u44 44) u58 58),Z3563⟩,⟨Z429,(R (R Z1442 u84 84) u124 124),Z2361,Z3764⟩,⟨(R (R Z588 u28 28) u44 44),(R u79 Z1591 79),(R u114 Z2796 114),(R (R Z588 u28 28) u44 44)⟩,⟨(R u114 Z927 114),(R u37 Z1913 37),Z3241,(R u114 Z927 114)⟩⟩,⟨⟨(R u65 Z128 65),(R u57 Z1239 57),(R (R Z2195 u44 44) u59 59),Z3613⟩,⟨Z469,(R u85 Z1490 85),Z2409,Z3831⟩,⟨Z616,Z1639,(R (R u56 (R Z2880 u52 52) 56) u64 64),Z616⟩,⟨(R (R (R u20 Z1013 20) u28 28) u52 52),(R u37 Z1970 37),Z3318,(R (R (R u20 Z1013 20) u28 28) u52 52)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z1314 u28 28) u58 58),Z2276,Z3656⟩,⟨Z501,Z1518,Z2429,Z3879⟩,⟨(R u79 Z771 79),(R (R Z1737 u33 33) u50 50),(R u57 Z3112 57),(R u79 Z771 79)⟩,⟨(R u21 Z1085 21),(R u36 Z2016 36),Z3395,(R u21 Z1085 21)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1157 85),(R u121 Z2093 121),Z3508⟩,⟨Z378,Z1368,Z2340,Z3724⟩,⟨Z546,(R Z1574 u15 15),(R u116 (R u114 Z2583 114) 116),(R (R Z4166 u60 60) u124 124)⟩,⟨(R u79 Z813 79),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z3209 u122 122),(R u79 Z813 79)⟩⟩,⟨⟨(R u65 Z71 65),(R u56 (R u20 Z1195 20) 56),(R Z2164 u122 122),Z3569⟩,⟨(R u65 Z441 65),Z1447,Z2372,Z3774⟩,⟨Z594,Z1597,Z2806,Z594⟩,⟨Z936,(R u101 Z1935 101),(R Z3260 u123 123),Z936⟩⟩,⟨⟨(R u20 Z149 20),(R u57 Z1251 57),(R Z2217 u123 123),Z3617⟩,⟨Z473,Z1501,Z2414,Z3837⟩,⟨(R u79 Z660 79),Z1648,(R (R u56 (R Z2885 u52 52) 56) u64 64),(R u79 Z660 79)⟩,⟨(R u21 Z1046 21),Z1983,Z3325,(R u21 Z1046 21)⟩⟩,⟨⟨Z285,Z1328,Z2299,Z3663⟩,⟨(R Z510 u78 78),Z1530,(R Z2459 u64 64),Z3883⟩,⟨(R u79 Z775 79),(R u114 Z1758 114),(R u121 Z3137 121),(R u79 Z775 79)⟩,⟨(R u85 Z1106 85),(R u56 (R u36 Z2023 36) 56),Z3410,(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 Z1167 85),(R u121 Z2106 121),Z3515⟩,⟨Z386,(R Z1390 u123 123),(R u14 Z2344 14),Z3752⟩,⟨(R u79 Z551 79),(R u79 Z1582 79),(R u116 (R u115 Z2630 115) 116),(R u79 Z551 79)⟩,⟨Z823,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3227,Z823⟩⟩,⟨⟨(R u1 Z102 1),(R u56 (R u20 Z1201 20) 56),(R Z2169 u122 122),Z3575⟩,⟨(R u65 Z449 65),(R u21 Z1461 21),Z2385,Z3820⟩,⟨Z601,(R (R Z1628 u28 28) u64 64),(R (R Z2832 u51 51) u53 53),Z601⟩,⟨(R (R Z962 u17 17) u51 51),(R u101 Z1940 101),Z3294,(R (R Z962 u17 17) u51 51)⟩⟩,⟨⟨(R u36 Z156 36),(R u121 Z1274 121),(R Z2222 u123 123),Z3632⟩,⟨(R u14 Z477 14),(R u14 Z1510 14),(R u79 Z2418 79),Z3866⟩,⟨(R u14 Z677 14),Z1655,(R (R (R u57 Z2929 57) u58 58) u59 59),(R u14 Z677 14)⟩,⟨(R u85 Z1066 85),(R u101 Z1988 101),Z3331,(R u85 Z1066 85)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R Z1338 u122 122),(R u101 Z2311 101),Z3680⟩,⟨Z520,Z1541,Z2467,(R (R Z3915 u60 60) u124 124)⟩,⟨(R u14 Z790 14),(R u36 Z1774 36),(R Z3155 u117 117),(R u14 Z790 14)⟩,⟨(R u85 Z1111 85),(R u56 (R u36 Z2030 36) 56),Z3433,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u85 Z1171 85),Z2126,Z3522⟩,⟨Z403,Z1421,(R u14 Z2348 14),Z3760⟩,⟨(R u79 Z557 79),Z1586,(R u56 Z2767 56),(R u79 Z557 79)⟩,⟨(R u20 Z897 20),(R u37 Z1908 37),(R (R Z3234 u59 59) u64 64),(R u20 Z897 20)⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1231 u84 84) u120 120),Z2188,Z3591⟩,⟨(R u14 Z460 14),(R u85 Z1481 85),Z2394,Z3826⟩,⟨Z612,Z1633,(R (R Z2856 u117 117) u120 120),Z612⟩,⟨(R (R Z983 u81 81) u84 84),(R u37 Z1959 37),(R (R Z3312 u120 120) u124 124),(R (R Z983 u81 81) u84 84)⟩⟩,⟨⟨(R u36 (R u20 Z160 20) 36),Z1305,Z2262,Z3651⟩,⟨Z489,(R u14 Z1514 14),Z2425,Z3875⟩,⟨(R u14 Z694 14),Z1712,(R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123),(R u14 Z694 14)⟩,⟨(R u21 Z1078 21),(R u101 Z1999 101),Z3341,(R u21 Z1078 21)⟩⟩,⟨⟨Z332,Z1352,(R u101 Z2322 101),Z3712⟩,⟨Z532,Z1553,Z2482,(R (R Z4062 u60 60) u124 124)⟩,⟨Z794,(R (R Z1813 u97 97) u100 100),(R (R Z3181 u58 58) u64 64),Z794⟩,⟨(R u21 Z1130 21),(R (R Z2058 u100 100) u120 120),Z3439,(R u21 Z1130 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u21 Z1144 21),(R u57 Z2074 57),Z3501⟩,⟨(R u79 Z344 79),(R (R Z1364 u28 28) u59 59),Z2335,Z3719⟩,⟨(R u79 Z543 79),Z1562,Z2487,(R (R Z4130 u60 60) u124 124)⟩,⟨(R u79 Z810 79),(R (R (R u36 Z1842 36) u44 44) u52 52),(R Z3205 u122 122),(R u79 Z810 79)⟩⟩,⟨⟨(R u65 Z68 65),(R u56 (R u20 Z1189 20) 56),(R (R Z2141 u44 44) u58 58),Z3564⟩,⟨(R u65 Z434 65),(R (R Z1444 u84 84) u124 124),Z2366,Z3765⟩,⟨(R (R Z589 u28 28) u44 44),Z1592,(R u114 Z2797 114),(R (R Z589 u28 28) u44 44)⟩,⟨(R u114 Z928 114),(R u101 Z1932 101),Z3251,(R u114 Z928 114)⟩⟩,⟨⟨(R u65 Z129 65),(R u57 Z1242 57),Z2197,Z3614⟩,⟨(R u14 Z470 14),(R u85 Z1493 85),Z2411,Z3832⟩,⟨Z617,Z1641,(R (R u56 (R Z2881 u52 52) 56) u64 64),Z617⟩,⟨(R (R (R u20 Z1014 20) u28 28) u52 52),(R u37 Z1971 37),Z3319,(R (R (R u20 Z1014 20) u28 28) u52 52)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z1319,(R u37 Z2278 37),Z3658⟩,⟨Z505,(R u14 Z1519 14),Z2435,Z3880⟩,⟨(R u79 Z772 79),(R u114 Z1755 114),(R u57 Z3117 57),(R u79 Z772 79)⟩,⟨(R u85 Z1103 85),(R u56 (R u36 Z2017 36) 56),Z3399,(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u85 Z1158 85),(R u121 Z2096 121),Z3509⟩,⟨Z379,Z1370,Z2341,Z3733⟩,⟨Z547,(R Z1577 u15 15),(R (R u114 (R Z2592 u113 113) 114) u122 122),Z547⟩,⟨Z820,(R u101 Z1889 101),(R Z3210 u122 122),Z820⟩⟩,⟨⟨Z87,(R u56 Z1197 56),(R Z2166 u122 122),Z3570⟩,⟨(R u65 Z443 65),(R u21 Z1449 21),(R Z2379 u78 78),Z3810⟩,⟨Z595,(R u79 Z1598 79),(R u56 Z2814 56),Z595⟩,⟨(R u20 Z941 20),(R u101 Z1936 101),(R Z3262 u123 123),(R u20 Z941 20)⟩⟩,⟨⟨(R u36 Z150 36),(R u121 Z1265 121),(R Z2219 u123 123),Z3618⟩,⟨Z474,(R u14 Z1503 14),(R u79 Z2415 79),Z3840⟩,⟨(R (R Z669 u69 69) u78 78),Z1650,(R u57 Z2924 57),(R (R Z669 u69 69) u78 78)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1985 101),Z3326,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨Z286,Z1331,(R u101 Z2304 101),Z3665⟩,⟨Z512,Z1533,(R (R Z2460 u44 44) u64 64),Z3885⟩,⟨Z777,(R (R Z1760 u97 97) u100 100),(R u121 Z3138 121),Z777⟩,⟨(R u85 Z1107 85),(R u56 Z2025 56),Z3424,(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u85 Z1168 85),(R Z2112 u97 97),Z3517⟩,⟨Z400,(R Z1391 u123 123),(R u14 Z2345 14),Z3756⟩,⟨Z554,Z1583,(R u115 Z2639 115),Z554⟩,⟨Z883,Z1905,Z3231,Z883⟩⟩,⟨⟨(R u1 Z103 1),(R u56 Z1202 56),Z2170,Z3577⟩,⟨(R u65 Z450 65),Z1470,Z2387,Z3823⟩,⟨Z604,(R (R Z1629 u28 28) u64 64),(R u115 Z2849 115),Z604⟩,⟨(R u115 Z980 115),(R u101 Z1941 101),Z3300,(R u115 Z980 115)⟩⟩,⟨⟨(R u36 (R u20 Z157 20) 36),(R u121 Z1277 121),Z2250,Z3635⟩,⟨(R u14 Z478 14),Z1511,Z2420,Z3868⟩,⟨(R u14 Z683 14),Z1656,(R u121 Z2940 121),(R u14 Z683 14)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1995 101),Z3333,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨Z300,(R Z1339 u122 122),(R u101 Z2316 101),Z3707⟩,⟨Z521,Z1544,Z2472,Z3930⟩,⟨(R u14 Z791 14),(R (R Z1791 u33 33) u51 51),Z3158,(R u14 Z791 14)⟩,⟨(R u85 Z1112 85),(R u56 Z2031 56),Z3434,(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1180,Z2135,Z3524⟩,⟨Z404,Z1423,(R u14 Z2349 14),Z3761⟩,⟨Z558,(R u79 Z1587 79),(R u56 Z2768 56),Z558⟩,⟨Z900,(R u37 Z1910 37),(R (R Z3236 u59 59) u64 64),Z900⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1233 u84 84) u120 120),(R (R Z2191 u44 44) u59 59),Z3608⟩,⟨Z463,(R u85 Z1482 85),Z2399,Z3827⟩,⟨Z613,Z1634,(R u56 Z2862 56),Z613⟩,⟨(R u20 Z990 20),(R u37 Z1960 37),(R (R Z3315 u120 120) u124 124),(R u20 Z990 20)⟩⟩,⟨⟨(R u36 (R u20 Z161 20) 36),(R (R Z1310 u28 28) u58 58),(R (R Z2270 u100 100) u124 124),Z3652⟩,⟨Z495,Z1515,(R u79 Z2426 79),Z3876⟩,⟨(R u14 Z697 14),(R u36 Z1723 36),Z3105,(R u14 Z697 14)⟩,⟨(R u21 Z1080 21),(R u101 Z2000 101),Z3378,(R u21 Z1080 21)⟩⟩,⟨⟨(R u79 Z334 79),Z1353,Z2325,Z3713⟩,⟨(R Z533 u15 15),Z1554,Z2483,Z4069⟩,⟨Z795,(R u36 Z1819 36),(R (R Z3184 u58 58) u64 64),Z795⟩,⟨(R u21 Z1131 21),(R (R Z2060 u100 100) u120 120),Z3456,(R u21 Z1131 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1154,(R u57 Z2076 57),Z3505⟩,⟨(R u79 Z346 79),(R (R Z1365 u28 28) u59 59),(R u14 Z2336 14),Z3721⟩,⟨(R u79 Z544 79),Z1566,(R (R (R (R (R Z2511 u17 17) u33 33) u50 50) u51 51) u53 53),(R (R Z4138 u60 60) u124 124)⟩,⟨(R u79 Z811 79),(R (R (R u36 Z1843 36) u44 44) u52 52),(R Z3206 u122 122),(R u79 Z811 79)⟩⟩,⟨⟨(R u65 Z69 65),(R u56 Z1191 56),(R Z2142 u58 58),Z3566⟩,⟨(R u65 Z437 65),(R (R Z1445 u84 84) u124 124),Z2367,Z3769⟩,⟨(R (R Z590 u28 28) u44 44),(R u79 Z1595 79),(R u114 Z2798 114),(R (R Z590 u28 28) u44 44)⟩,⟨(R u114 Z929 114),(R u101 Z1933 101),(R Z3258 u123 123),(R u114 Z929 114)⟩⟩,⟨⟨(R u65 Z130 65),(R u57 Z1245 57),Z2203,Z3615⟩,⟨(R u14 Z471 14),Z1496,(R u79 Z2412 79),Z3833⟩,⟨Z618,Z1643,(R u56 (R Z2882 u52 52) 56),Z618⟩,⟨(R (R (R u20 Z1015 20) u28 28) u52 52),(R u37 Z1972 37),Z3321,(R (R (R u20 Z1015 20) u28 28) u52 52)⟩⟩,⟨⟨(R u14 Z261 14),Z1325,(R u37 Z2284 37),Z3660⟩,⟨(R Z506 u78 78),(R u14 Z1520 14),(R (R Z2456 u44 44) u64 64),Z3881⟩,⟨(R u79 Z773 79),Z1756,(R u57 Z3118 57),(R u79 Z773 79)⟩,⟨(R u85 Z1104 85),(R u56 Z2019 56),Z3401,(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1159 85),(R u121 Z2100 121),Z3510⟩,⟨Z380,Z1373,(R u14 Z2342 14),Z3737⟩,⟨Z548,(R Z1579 u15 15),(R u116 (R u115 Z2626 115) 116),Z548⟩,⟨Z821,(R u101 Z1891 101),Z3211,Z821⟩⟩,⟨⟨Z88,(R u20 Z1199 20),(R Z2167 u122 122),Z3572⟩,⟨(R u65 Z446 65),(R u21 Z1455 21),Z2382,Z3816⟩,⟨Z599,(R u79 Z1599 79),(R u56 Z2815 56),Z599⟩,⟨(R u20 Z942 20),(R u101 Z1938 101),(R Z3263 u123 123),(R u20 Z942 20)⟩⟩,⟨⟨(R u36 (R u20 Z151 20) 36),(R u121 Z1268 121),(R Z2220 u123 123),Z3619⟩,⟨Z475,(R u14 Z1506 14),Z2416,Z3854⟩,⟨(R u14 Z672 14),Z1653,(R u57 Z2925 57),(R u14 Z672 14)⟩,⟨(R u85 Z1060 85),(R u101 Z1986 101),Z3327,(R u85 Z1060 85)⟩⟩,⟨⟨Z289,(R Z1336 u122 122),(R u101 Z2307 101),Z3668⟩,⟨Z515,Z1537,(R (R Z2461 u44 44) u64 64),Z3886⟩,⟨(R u14 Z788 14),Z1765,(R u121 Z3143 121),(R u14 Z788 14)⟩,⟨(R u85 Z1108 85),(R u56 (R u36 Z2028 36) 56),Z3428,(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u85 Z1169 85),Z2117,Z3519⟩,⟨Z401,(R Z1392 u123 123),Z2346,Z3758⟩,⟨(R u79 Z555 79),Z1584,(R (R u115 (R Z2646 u113 113) 115) u123 123),(R u79 Z555 79)⟩,⟨(R u20 Z894 20),(R u37 Z1906 37),(R (R Z3232 u59 59) u64 64),(R u20 Z894 20)⟩⟩,⟨⟨(R u65 Z115 65),Z1216,Z2181,Z3578⟩,⟨Z455,(R u85 Z1475 85),Z2388,Z3824⟩,⟨Z605,(R (R Z1631 u28 28) u64 64),(R u115 Z2850 115),Z605⟩,⟨(R u115 Z981 115),Z1957,Z3306,(R u115 Z981 115)⟩⟩,⟨⟨(R u20 Z158 20),(R Z1282 u81 81),Z2253,Z3644⟩,⟨Z479,(R u14 Z1512 14),(R u79 Z2421 79),Z3873⟩,⟨(R u14 Z684 14),Z1657,(R u121 Z2941 121),(R u14 Z684 14)⟩,⟨Z1076,(R u101 Z1997 101),Z3337,Z1076⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R Z1340 u122 122),(R u101 Z2317 101),Z3708⟩,⟨Z522,(R Z1547 u78 78),Z2473,(R (R Z3937 u60 60) u124 124)⟩,⟨(R u14 Z792 14),(R u115 Z1808 115),(R (R Z3179 u58 58) u64 64),(R u14 Z792 14)⟩,⟨Z1128,Z2046,Z3436,Z1128⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1182,(R (R Z2138 u44 44) u58 58),Z3525⟩,⟨Z405,Z1426,Z2356,Z3762⟩,⟨Z565,Z1588,(R u56 Z2769 56),Z565⟩,⟨(R (R Z908 u17 17) u50 50),(R u37 Z1911 37),Z3239,(R (R Z908 u17 17) u50 50)⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1234 u84 84) u120 120),(R (R Z2193 u44 44) u59 59),Z3610⟩,⟨(R u14 Z465 14),(R u85 Z1487 85),(R Z2404 u15 15),Z3829⟩,⟨Z614,Z1636,(R u56 Z2863 56),Z614⟩,⟨(R u20 Z992 20),(R u37 Z1961 37),(R (R Z3316 u120 120) u124 124),(R u20 Z992 20)⟩⟩,⟨⟨Z172,(R (R Z1311 u28 28) u58 58),(R (R Z2273 u100 100) u124 124),Z3653⟩,⟨Z499,(R u14 Z1516 14),(R u79 Z2427 79),Z3877⟩,⟨(R u79 Z755 79),(R u36 Z1725 36),(R u57 Z3106 57),(R u79 Z755 79)⟩,⟨(R u21 Z1081 21),Z2009,Z3388,(R u21 Z1081 21)⟩⟩,⟨⟨(R u79 Z335 79),Z1355,Z2329,Z3715⟩,⟨(R u79 Z539 79),Z1557,Z2484,(R (R Z4076 u60 60) u124 124)⟩,⟨Z796,(R u36 Z1822 36),Z3192,Z796⟩,⟨(R u21 Z1133 21),Z2064,Z3458,(R u21 Z1133 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
