import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2545295 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 5436465223) (lf 138552693194836) (lf 141838207991812)) (node (lf 963870385950048390) (lf 6510321741) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 11879702695) (lf 140753462198448) (lf 11879702695) (lf 11879702695)) (node (lf 68723570810925) (lf 3260675) (lf 68723570810925) (lf 68723570810925))) (node (node (lf 13355786375) (lf 1008921229322190992) (lf 13355786375) (lf 13355786375)) (node (lf 4362346521) (lf 69825498701903) (lf 4362346521) (lf 4362346521)) (node (lf 1466419) (lf 2023607) (lf 1466419) (lf 1466419)) (node (lf 69823216705591) (lf 3211583) (lf 69823216705591) (lf 69823216705591))) (node (node (lf 7748434236364146507923) (lf 990910679573217476) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 161631296610310) (lf 2900067) (lf 161631296610310) (lf 161631296610310)) (node (lf 103366241173668) (lf 68727664902236) (lf 103366241173668) (lf 103366241173668)) (node (lf 35738154827808) (lf 3211631) (lf 35738154827808) (lf 35738154827808))) (node (node (lf 117108257235077) (lf 123709622509721) (lf 117108257235077) (lf 117108257235077)) (node (lf 3288703013) (lf 16980484301) (lf 3288703013) (lf 3288703013)) (node (lf 4228358203) (lf 9445881521099734106302) (lf 4228358203) (lf 4228358203)) (node (lf 5839052807) (lf 2064508) (lf 5839052807) (lf 5839052807)))) (node (node (node (lf 2483200005) (lf 7449862223) (lf 139653010145376) (lf 2483200005)) (node (lf 17593863929864) (lf 139103322218715) (lf 17593863929864) (lf 17593863929864)) (node (lf 16040583343) (lf 1007667) (lf 16040583343) (lf 16040583343)) (node (lf 139100906021045) (lf 3277079) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 1122313) (lf 12470404365078758055954) (lf 1122313) (lf 1122313)) (node (lf 53330676293657) (lf 140202833862875) (lf 53330676293657) (lf 53330676293657)) (node (lf 3959873587) (lf 8389615707) (lf 3959873587) (lf 3959873587)) (node (lf 106115691405495) (lf 3244363) (lf 106115691405495) (lf 106115691405495))) (node (node (lf 46732801122323) (lf 1761367) (lf 46732801122323) (lf 46732801122323)) (node (lf 1499303) (lf 15839297700) (lf 1499303) (lf 1499303)) (node (lf 103366241058964) (lf 1153060609606910172) (lf 103366241058964) (lf 103366241058964)) (node (lf 1153027620231151776) (lf 3252619) (lf 1153027620231151776) (lf 1153027620231151776))) (node (node (lf 30238247673863) (lf 6376087635) (lf 30238247673863) (lf 30238247673863)) (node (lf 7315234853) (lf 15906480301) (lf 7315234853) (lf 7315234853)) (node (lf 16845889723) (lf 9408965512754617893054) (lf 16845889723) (lf 16845889723)) (node (lf 581701) (lf 123157382692916) (lf 581701) (lf 581701)))) (node (node (node (lf 13221798021) (lf 16040714439) (lf 13221798021) (lf 13221798021)) (node (lf 972865490711117960) (lf 139103322218701) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 12953460911) (lf 2023635) (lf 12953460911) (lf 12953460911)) (node (lf 139100905971885) (lf 3309861) (lf 139100905971885) (lf 139100905971885))) (node (node (lf 10268778629) (lf 14698602707) (lf 10268778629) (lf 10268778629)) (node (lf 160531650748420) (lf 140202699612375) (lf 160531650748420) (lf 160531650748420)) (node (lf 12550856883) (lf 17114833147) (lf 12550856883) (lf 12550856883)) (node (lf 140200686117039) (lf 3277139) (lf 140200686117039) (lf 140200686117039))) (node (node (lf 46732801155093) (lf 51682885550102) (lf 46732801155093) (lf 46732801155093)) (node (lf 12282290311) (lf 15973531814) (lf 12282290311) (lf 12282290311)) (node (lf 34088551759894) (lf 1153060608667254972) (lf 34088551759894) (lf 34088551759894)) (node (lf 5704884293) (lf 1245208) (lf 5704884293) (lf 5704884293))) (node (node (lf 10256632912558071889926) (lf 9224371956933029675162) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12684992677) (lf 1958095) (lf 12684992677) (lf 12684992677)) (node (lf 4094124085) (lf 17249067201) (lf 4094124085) (lf 4094124085)) (node (lf 14631420108) (lf 123157516910646) (lf 14631420108) (lf 14631420108)))) (node (node (node (lf 4764803079) (lf 53331750395921) (lf 4764803079) (lf 4764803079)) (node (lf 4093911061) (lf 53332690034775) (lf 4093911061) (lf 4093911061)) (node (lf 12953460909) (lf 2089207) (lf 12953460909) (lf 12953460909)) (node (lf 1564735) (lf 3244331) (lf 1564735) (lf 1564735))) (node (node (lf 10134659219) (lf 51132995510293) (lf 10134659219) (lf 10134659219)) (node (lf 1351813) (lf 53332622934048) (lf 1351813) (lf 1351813)) (node (lf 32988906012708) (lf 17114816699) (lf 32988906012708) (lf 32988906012708)) (node (lf 1581121) (lf 3178861) (lf 1581121) (lf 1581121))) (node (node (lf 99516071190675) (lf 9076798002144061472918) (lf 99516071190675) (lf 99516071190675)) (node (lf 11812520072) (lf 200118431744044) (lf 11812520072) (lf 11812520072)) (node (lf 1107986125593821334) (lf 69827176415294) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 14295801989) (lf 1572928) (lf 14295801989) (lf 14295801989))) (node (node (lf 118207768879239) (lf 8389369947) (lf 118207768879239) (lf 118207768879239)) (node (lf 7449485359) (lf 16040714415) (lf 7449485359) (lf 7449485359)) (node (lf 68723839311925) (lf 141304224555201) (lf 68723839311925) (lf 68723839311925)) (node (lf 7315628109) (lf 138551351017536) (lf 7315628109) (lf 7315628109))))) (node (node (node (node (lf 1106053) (lf 6376005711) (lf 123159664394326) (lf 1106053)) (node (lf 17593863946260) (lf 8389402717) (lf 17593863946260) (lf 17593863946260)) (node (lf 12819243183) (lf 140753461969072) (lf 12819243183) (lf 12819243183)) (node (lf 8389107765) (lf 3293443) (lf 8389107765) (lf 8389107765))) (node (node (lf 13355835527) (lf 5839167571) (lf 13355835527) (lf 13355835527)) (node (lf 6509830169) (lf 69825364451415) (lf 6509830169) (lf 6509830169)) (node (lf 3691421747) (lf 16577650871) (lf 3691421747) (lf 3691421747)) (node (lf 69823216672815) (lf 3326271) (lf 69823216672815) (lf 69823216672815))) (node (node (lf 1220629) (lf 990910679573217428) (lf 1220629) (lf 1220629)) (node (lf 12282355879) (lf 1933508) (lf 12282355879) (lf 12282355879)) (node (lf 103366241173652) (lf 68727664902204) (lf 103366241173652) (lf 103366241173652)) (node (lf 106115691323553) (lf 3285391) (lf 106115691323553) (lf 106115691323553))) (node (node (lf 117110136316053) (lf 123709622493337) (lf 117110136316053) (lf 117110136316053)) (node (lf 4094042157) (lf 16980484269) (lf 4094042157) (lf 4094042157)) (node (lf 12819341499) (lf 9445881521099733975230) (lf 12819341499) (lf 12819341499)) (node (lf 14430101703) (lf 2080894) (lf 14430101703) (lf 14430101703)))) (node (node (node (lf 10000343173) (lf 14027448519) (lf 139654889193596) (lf 10000343173)) (node (lf 972865490711134356) (lf 139103053766869) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 8781505959783715618958) (lf 679987) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 106115557138605) (lf 3178789) (lf 106115557138605) (lf 106115557138605))) (node (node (lf 1677795335) (lf 14430150867) (lf 1677795335) (lf 1677795335)) (node (lf 106113677861009) (lf 123710025162959) (lf 106113677861009) (lf 106113677861009)) (node (lf 12282405043) (lf 8389615675) (lf 12282405043) (lf 12282405043)) (node (lf 140200686117051) (lf 3293515) (lf 140200686117051) (lf 140200686117051))) (node (node (lf 1677893637) (lf 51682885648454) (lf 1677893637) (lf 1677893637)) (node (lf 1368199) (lf 16040648871) (lf 1368199) (lf 1368199)) (node (lf 34088551858214) (lf 1153060609606910140) (lf 34088551858214) (lf 34088551858214)) (node (lf 1153027620231053472) (lf 3187075) (lf 1153027620231053472) (lf 1153027620231053472))) (node (node (lf 47832447000599) (lf 4501428942933745877018) (lf 47832447000599) (lf 47832447000599)) (node (lf 7315365933) (lf 1957999) (lf 7315365933) (lf 7315365933)) (node (lf 9224227824150620029082) (lf 17249067261) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 663623) (lf 139650057355316) (lf 663623) (lf 663623)))) (node (node (node (lf 1105927) (lf 1712209) (lf 1105927) (lf 1105927)) (node (lf 12483518610) (lf 139103053717709) (lf 12483518610) (lf 12483518610)) (node (lf 1450159) (lf 2023603) (lf 1450159) (lf 1450159)) (node (lf 864795044787683500) (lf 3211559) (lf 864795044787683500) (lf 864795044787683500))) (node (node (lf 10268844169) (lf 14430134419) (lf 10268844169) (lf 10268844169)) (node (lf 12148121765) (lf 140202699579599) (lf 12148121765) (lf 12148121765)) (node (lf 12282388627) (lf 16980599003) (lf 12282388627) (lf 12282388627)) (node (lf 140200551866551) (lf 3318163) (lf 140200551866551) (lf 140200551866551))) (node (node (lf 3556941829) (lf 8191327264458147414166) (lf 3556941829) (lf 3556941829)) (node (lf 11879637157) (lf 16510402726) (lf 11879637157) (lf 11879637157)) (node (lf 855784546461073558) (lf 2089087) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 5704818693) (lf 105563317338136) (lf 5704818693) (lf 5704818693))) (node (node (lf 100615582834835) (lf 1810525) (lf 100615582834835) (lf 100615582834835)) (node (lf 15906218149) (lf 1958063) (lf 15906218149) (lf 15906218149)) (node (lf 68723570860085) (lf 141304358772929) (lf 68723570860085) (lf 68723570860085)) (node (lf 6241787981) (lf 138550679928886) (lf 6241787981) (lf 6241787981)))) (node (node (node (lf 4764917767) (lf 6510223377) (lf 4764917767) (lf 4764917767)) (node (lf 6241394709) (lf 69825498701915) (lf 6241394709) (lf 6241394709)) (node (lf 1450157) (lf 17114783959) (lf 1450157) (lf 1450157)) (node (lf 35738356244535) (lf 3260715) (lf 35738356244535) (lf 35738356244535))) (node (node (lf 14161191059) (lf 50583239802948) (lf 14161191059) (lf 14161191059)) (node (lf 12148121765) (lf 53332622835744) (lf 12148121765) (lf 12148121765)) (node (lf 32988906012692) (lf 16846119099) (lf 32988906012692) (lf 32988906012692)) (node (lf 35738289143856) (lf 3244397) (lf 35738289143856) (lf 35738289143856))) (node (node (lf 117108257235091) (lf 9076798001593970114710) (lf 117108257235091) (lf 117108257235091)) (node (lf 11812503688) (lf 2072813) (lf 11812503688) (lf 11812503688)) (node (lf 1107989974220062870) (lf 69826371108926) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 116561924366468) (lf 1736788) (lf 116561924366468) (lf 116561924366468))) (node (node (lf 118209782161559) (lf 68725987057749) (lf 118209782161559) (lf 118209782161559)) (node (lf 4228243495) (lf 17114718415) (lf 4228243495) (lf 4228243495)) (node (lf 68723839311917) (lf 17248821441) (lf 68723839311917) (lf 68723839311917)) (node (lf 15906513101) (lf 139650862661696) (lf 15906513101) (lf 15906513101))))) (node (node (node (node (lf 9798992004) (lf 7449747535) (lf 138552827412566) (lf 9798992004)) (node (lf 13745371906056) (lf 68725718556749) (lf 13745371906056) (lf 13745371906056)) (node (lf 16040468655) (lf 140753327751344) (lf 16040468655) (lf 16040468655)) (node (lf 106115557187765) (lf 3326211) (lf 106115557187765) (lf 106115557187765))) (node (node (lf 13355901063) (lf 6107619411) (lf 13355901063) (lf 13355901063)) (node (lf 6509830161) (lf 69825364418639) (lf 6509830161) (lf 6509830161)) (node (lf 3959857203) (lf 2056315) (lf 3959857203) (lf 3959857203)) (node (lf 11732417495893935570990) (lf 3350935) (lf 11732417495893935570990) (lf 11732417495893935570990))) (node (node (lf 1677893651) (lf 972894631594852500) (lf 1677893651) (lf 1677893651)) (node (lf 1433767) (lf 1933476) (lf 1433767) (lf 1433767)) (node (lf 99517749035156) (lf 68727664771132) (lf 99517749035156) (lf 99517749035156)) (node (lf 869299194305052832) (lf 3309935) (lf 869299194305052832) (lf 869299194305052832))) (node (node (lf 1237015) (lf 123159866687700) (lf 1237015) (lf 1237015)) (node (lf 7315267629) (lf 15906480301) (lf 7315267629) (lf 7315267629)) (node (lf 12685107355) (lf 9445881521099197104318) (lf 12685107355) (lf 12685107355)) (node (lf 14430036103) (lf 100067638165556) (lf 14430036103) (lf 14430036103)))) (node (node (node (lf 11074084997) (lf 14966989007) (lf 11074084997) (lf 11074084997)) (node (lf 972861642219094152) (lf 123709890928845) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1450033) (lf 67076786634802) (lf 1450033) (lf 1450033)) (node (lf 139101174472885) (lf 3195173) (lf 139101174472885) (lf 139101174472885))) (node (node (lf 1677795333) (lf 14698586323) (lf 1677795333) (lf 1677795333)) (node (lf 123708011454617) (lf 140202833862871) (lf 123708011454617) (lf 123708011454617)) (node (lf 12550840499) (lf 8523833435) (lf 12550840499) (lf 12550840499)) (node (lf 106115691372719) (lf 3342667) (lf 106115691372719) (lf 106115691372719))) (node (node (lf 3556974613) (lf 51682885648406) (lf 3556974613) (lf 3556974613)) (node (lf 12282355879) (lf 16510730438) (lf 12282355879) (lf 12282355879)) (node (lf 34088551858198) (lf 1153060609606779068) (lf 34088551858198) (lf 34088551858198)) (node (lf 1153027620096835744) (lf 3219847) (lf 1153027620096835744) (lf 1153027620096835744))) (node (node (lf 47832446984211) (lf 14967087323) (lf 47832446984211) (lf 47832446984211)) (node (lf 11879686309) (lf 201218077605934) (lf 11879686309) (lf 11879686309)) (node (lf 1548349) (lf 141304359002305) (lf 1548349) (lf 1548349)) (node (lf 745551) (lf 105565330604086) (lf 745551) (lf 745551)))) (node (node (node (lf 1543577607) (lf 6510223439) (lf 1543577607) (lf 1543577607)) (node (lf 14631256219) (lf 1135030266232520908) (lf 14631256219) (lf 14631256219)) (node (lf 106114751783057) (lf 2056371) (lf 106114751783057) (lf 106114751783057)) (node (lf 1135012671898730668) (lf 3162411) (lf 1135012671898730668) (lf 1135012671898730668))) (node (node (lf 5570207763) (lf 14698569875) (lf 5570207763) (lf 5570207763)) (node (lf 1417381) (lf 1843297) (lf 1417381) (lf 1417381)) (node (lf 12550824083) (lf 16980598971) (lf 12550824083) (lf 12550824083)) (node (lf 140200551833775) (lf 3228003) (lf 140200551833775) (lf 140200551833775))) (node (node (lf 5704687637) (lf 9076798002144061571222) (lf 5704687637) (lf 5704687637)) (node (lf 11812520100) (lf 135255903748262) (lf 11812520100) (lf 11812520100)) (node (lf 1107989974220161190) (lf 69827176546398) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14295867589) (lf 1474612) (lf 14295867589) (lf 14295867589))) (node (node (lf 118207768879251) (lf 6510321755) (lf 118207768879251) (lf 118207768879251)) (node (lf 15906349229) (lf 17114718415) (lf 15906349229) (lf 15906349229)) (node (lf 35738221977645) (lf 17249050849) (lf 35738221977645) (lf 35738221977645)) (node (lf 7315529805) (lf 139650191573046) (lf 7315529805) (lf 7315529805)))) (node (node (node (lf 4765048839) (lf 15101206735) (lf 4765048839) (lf 4765048839)) (node (lf 6241624097) (lf 53332690001999) (lf 6241624097) (lf 6241624097)) (node (lf 12953460909) (lf 17114783927) (lf 12953460909) (lf 12953460909)) (node (lf 35738356211759) (lf 3309867) (lf 35738356211759) (lf 35738356211759))) (node (node (lf 10403111059) (lf 50583239802900) (lf 10403111059) (lf 10403111059)) (node (lf 12148056197) (lf 53332488618016) (lf 12148056197) (lf 12148056197)) (node (lf 29140413874196) (lf 2072701) (lf 29140413874196) (lf 29140413874196)) (node (lf 35738289143840) (lf 3309933) (lf 35738289143840) (lf 35738289143840))) (node (node (lf 117110136283283) (lf 123709622509781) (lf 117110136283283) (lf 117110136283283)) (node (lf 163831125229612) (lf 1941709) (lf 163831125229612) (lf 163831125229612)) (node (lf 9076653868811560468630) (lf 140204578824383) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1630279) (lf 1753174) (lf 1630279) (lf 1630279))) (node (node (lf 118209782145171) (lf 6510321749) (lf 118209782145171) (lf 118209782145171)) (node (lf 7449468967) (lf 17114718383) (lf 7449468967) (lf 7449468967)) (node (lf 8389140541) (lf 3227907) (lf 8389140541) (lf 8389140541)) (node (lf 14832738501) (lf 117661971955796) (lf 14832738501) (lf 14832738501))))) (node (node (node (node (lf 2483101701) (lf 7449731143) (lf 138553498501216) (lf 2483101701)) (node (lf 17593863946248) (lf 8389369941) (lf 17593863946248) (lf 17593863946248)) (node (lf 16040452263) (lf 1007699) (lf 16040452263) (lf 16040452263)) (node (lf 139101174472891) (lf 3350935) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 13356032135) (lf 5839151123) (lf 13356032135) (lf 13356032135)) (node (lf 6510092321) (lf 123710025195735) (lf 6510092321) (lf 6510092321)) (node (lf 3557187603) (lf 8523849851) (lf 3557187603) (lf 3557187603)) (node (lf 11732696719070832541742) (lf 3195211) (lf 11732696719070832541742) (lf 11732696719070832541742))) (node (node (lf 3556941843) (lf 990910679573102740) (lf 3556941843) (lf 3556941843)) (node (lf 12282290311) (lf 1605796) (lf 12282290311) (lf 12282290311)) (node (lf 846776247694688404) (lf 68726725247036) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1153027620231151792) (lf 3342703) (lf 1153027620231151792) (lf 1153027620231151792))) (node (node (lf 30238247673875) (lf 6376104027) (lf 30238247673875) (lf 30238247673875)) (node (lf 4094009381) (lf 16980484269) (lf 4094009381) (lf 4094009381)) (node (lf 16845873339) (lf 9445881518900173848766) (lf 16845873339) (lf 16845873339)) (node (lf 117661570228358) (lf 105565196386356) (lf 117661570228358) (lf 117661570228358)))) (node (node (node (lf 13221666949) (lf 16040730831) (lf 13221666949) (lf 13221666949)) (node (lf 972865490711134344) (lf 139103322218709) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1369121227842879504) (lf 2056439) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 139101174472877) (lf 3227941) (lf 139101174472877) (lf 139101174472877))) (node (node (lf 10268778631) (lf 14295916691) (lf 10268778631) (lf 10268778631)) (node (lf 1351717) (lf 140202833862863) (lf 1351717) (lf 1351717)) (node (lf 12148170899) (lf 8523833403) (lf 12148170899) (lf 12148170899)) (node (lf 140200686117047) (lf 3227987) (lf 140200686117047) (lf 140200686117047))) (node (node (lf 29138736029701) (lf 47834259308566) (lf 29138736029701) (lf 29138736029701)) (node (lf 11745419399) (lf 16510730406) (lf 11745419399) (lf 11745419399)) (node (lf 30239925518358) (lf 1139548160517701820) (lf 30239925518358) (lf 30239925518358)) (node (lf 1613893) (lf 1179664) (lf 1613893) (lf 1613893))) (node (node (lf 47832446984199) (lf 14832853147) (lf 47832446984199) (lf 47832446984199)) (node (lf 15906250925) (lf 2089199) (lf 15906250925) (lf 15906250925)) (node (lf 68723839311931) (lf 17249067233) (lf 68723839311931) (lf 68723839311931)) (node (lf 181425459019852) (lf 116560447045686) (lf 181425459019852) (lf 181425459019852)))) (node (node (node (lf 2617319431) (lf 6510223437) (lf 2617319431) (lf 2617319431)) (node (lf 2214813717) (lf 1826911) (lf 2214813717) (lf 2214813717)) (node (lf 12953460911) (lf 137455463973042) (lf 12953460911) (lf 12953460911)) (node (lf 1135011022429913260) (lf 3195179) (lf 1135011022429913260) (lf 1135011022429913260))) (node (node (lf 3422740499) (lf 1744981) (lf 3422740499) (lf 3422740499)) (node (lf 1482917) (lf 53332622934096) (lf 1482917) (lf 1482917)) (node (lf 1482805) (lf 17114816731) (lf 1482805) (lf 1482805)) (node (lf 1144019321196298414) (lf 3309923) (lf 1144019321196298414) (lf 1144019321196298414))) (node (node (lf 46732801122309) (lf 9076770979996205891734) (lf 46732801122309) (lf 46732801122309)) (node (lf 11141415048) (lf 1941613) (lf 11141415048) (lf 11141415048)) (node (lf 1107989974220161174) (lf 69827176546366) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 13758931077) (lf 1490998) (lf 13758931077) (lf 13758931077))) (node (node (lf 100615582834823) (lf 68725718605909) (lf 100615582834823) (lf 100615582834823)) (node (lf 4228259887) (lf 17114718383) (lf 4228259887) (lf 4228259887)) (node (lf 4362575925) (lf 17249050817) (lf 4362575925) (lf 4362575925)) (node (lf 7315497029) (lf 123158187999296) (lf 7315497029) (lf 7315497029)))) (node (node (node (lf 10134560903) (lf 15101206733) (lf 10134560903) (lf 10134560903)) (node (lf 1318945) (lf 69825498701911) (lf 1318945) (lf 1318945)) (node (lf 1581233) (lf 2023639) (lf 1581233) (lf 1581233)) (node (lf 69823350956087) (lf 3211569) (lf 69823350956087) (lf 69823350956087))) (node (node (lf 14161207443) (lf 46734747664404) (lf 14161207443) (lf 14161207443)) (node (lf 1368103) (lf 9445746397716005191888) (lf 1368103) (lf 1368103)) (node (lf 32988905898004) (lf 68726792364093) (lf 32988905898004) (lf 32988905898004)) (node (lf 35738289045536) (lf 3342701) (lf 35738289045536) (lf 35738289045536))) (node (node (lf 99516071190661) (lf 119311441764505) (lf 99516071190661) (lf 99516071190661)) (node (lf 12483674284) (lf 1941677) (lf 12483674284) (lf 12483674284)) (node (lf 1531963) (lf 9445881521099734106334) (lf 1531963) (lf 1531963)) (node (lf 5839118407) (lf 1835104) (lf 5839118407) (lf 5839118407))) (node (node (lf 963853893275631750) (lf 68725987057741) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 7449600047) (lf 140753462198480) (lf 7449600047) (lf 7449600047)) (node (lf 4094074925) (lf 3252619) (lf 4094074925) (lf 4094074925)) (node (lf 15906480325) (lf 123159530176596) (lf 15906480325) (lf 15906480325))))))
set_option maxRecDepth 65536 in
private def p2545295 : Prog := (q (q (q (q (q (q (q (q (w 0x54e0a9831302b5 0xd620adc12b02ad 0x6c406f440d864e 0xc1c1ac41ab8356) (w 0x103e18982ce8363 0xd22208c06b0105 0x1056199841385b6 0x93220bc3090299)) (q (w 0x48c0a644198616 0x107619883488837 0x96220fc3270689 0x4ea129c2530622) (w 0xb6c20e4259809a 0xe9a188c3f907f6 0xc9c1aa43a7879a 0x108e091813c8843))) (q (q (w 0xd5a212c30706a9 0x67c1ac4427864e 0x10ae18981428853 0xd42216c11f0399) (w 0xecc1d5442f85b6 0x10c606e81ef073a 0x55a219c22b0485 0x88c11f4157863a)) (q (w 0x10de07680de886b 0xd6221cc1b301bd 0xccc138443b865a 0x10f614882be84e3) (w 0x7c21cec39d01b9 0x1cc002443f83fa 0x60c1a2444180ee 0xcec18b44438506)))) (q (q (q (w 0x7bc1d383c08677 0xcc41af43a785da 0x111e1e4837c888b 0x37a224c0010732) (w 0xea20c4c1890322 0x6460f78001088e 0x92a223c1230271 0x48c0a5444b853e)) (q (w 0xe161c38384889b 0xd021c3c13101bd 0x15411e444f864e 0xb940f8427d84fa) (w 0x82e18183010416 0xb9618180ef05fd 0x702228c33901bd 0x1ac128445382f2))) (q (q (w 0xdfc1be800088ab 0xdfe118833a86fb 0xd0222bc1790689 0x4ac0a041f783ee) (w 0x116e06280de88b3 0x4ea224c44901b9 0x115e22b81790612 0x7ba1ccc39901b9)) (q (w 0x61406f43a98752 0x8ec183834488bb 0x3c6078814288bf 0xb1209ec0510279) (w 0xc241ac42e785ce 0x118e032825088c3 0xd82043c069010d 0x48c0a744658662))))) (q (q (q (q (w 0x11a60ec82c688cf 0x222235c30b049d 0xc241a2446d809e 0x1172238c13b08df) (w 0x7ec180445d8316 0x45422e41fb8606 0x8f208ac1cb0392 0x6b406f4473850e)) (q (w 0x3b40a444758352 0x9c0ac40ed839a 0x45c0e54477804a 0xbac0ee82d488f3) (w 0x2c006814885ab 0x11ee16d834a8017 0x4b4081c103086d 0x10de0e681430292))) (q (q (w 0x11f611580630489 0x2082c10506c1 0x6d421c4385870a 0x10e605e8144836b) (w 0x56a083c10702a9 0x3c40a2415b8642 0xd86228836081e3 0x11fe0c7818701bd)) (q (w 0x12060c5811d0399 0x10de0c684370391 0xc3e1b2830f06cd 0x21b2c25f08f9) (w 0xe0400043678706 0xe061ca80dc8003 0x3721c1c39701b9 0xeac0f740dd8736)))) (q (q (q (w 0x7be1d681ee872b 0x8a21cbc3af0451 0xed416042298762 0xb061db82c08737) (w 0xe321c0c3cb0701 0xf341c1438d879a 0xe3e1e4838e8707 0xe6a1cbc3c9072d)) (q (w 0xf0c000439b8792 0x3761e180dc8003 0xe521b3c3b306cd 0xe941d143958766) (w 0x49c09284488747 0x32419082d2874b 0xcd408d81928757 0xb6c1a88349060a))) (q (q (w 0x4b416f81948327 0x2dc0a48145058a 0xb7410f82fe875b 0xebe091813a85ff) (w 0xec605b812f0289 0x120abc1b502ad 0x6d602d806180c2 0xafa1d9c2ef0601)) (q (w 0x8bc00242bf843a 0xed606482ce845f 0xdf20d6c1ad0395 0xa6c21d406780ce) (w 0x9ae196826a876f 0x69e1c183a1034d 0x5321d0c29b0571 0x9d41d043c38616)))))) (q (q (q (q (q (w 0x19e03480668743 0xe42034c32b0689 0xb8c0d5436786ce 0xf2609581428723) (w 0xd1a1e5c36b0889 0x5bc03440e381c6 0x5be177830280d3 0xfb21e6c2150751)) (q (w 0xdf221dc3f306ee 0xd62022c3a9008a 0xddc1fd432f865e 0xdc4205444986d6) (w 0xd52224c44907f2 0x81615082bb040a 0x38a23ec0110009 0xbbc1b440e381ca))) (q (q (w 0x120e08b80de86d3 0x12161ca83bd05b1 0xb3a243c2ef059d 0xd82244c2f3019a) (w 0xdc408e81170356 0xd8614182b8822f 0x90e121843f0489 0x916150829b0729)) (q (w 0xa6e150829b0751 0x120a10cc2190579 0xc540a2411d823a 0xb84149841c887f) (w 0x120e0bc8342883b 0x122e1c083b905b1 0x6000838900e1 0x3b2038c19f0379)))) (q (q (q (w 0x3b61b981ab0316 0x45a1c4c379086d 0x119208bc31905de 0x6ac0e4443786da) (w 0x7c048448d8902 0x27c15c448f8116 0xb7c05d82c48923 0x125613d841e8927)) (q (w 0x95a083c109020d 0x38c0e044978456 0x1ac12740e382f6 0x50c097847c8933) (w 0xbbc1af449b8292 0x8740f8449d8632 0x1540bb813a893f 0x95a251c1230943))) (q (q (w 0x60c09d4257863e 0xc9c21444a5809a 0x91e14682468853 0x10a2146c2db0589) (w 0x2fc0a84429853e 0x12a608f8304894f 0x16409782330081 0xa9c138404180ea)) (q (w 0x834107830e8467 0x9c60cf814c841f 0x962187c1790271 0x2bc16442598246) (w 0xbe617c83008593 0x10ce031825f0865 0xd22255c23104a9 0x12b619882db06d6))))) (q (q (q (q (w 0x512257c0c902b1 0x4ac0a244b180c6 0x2dc02c81448967 0x12ce05b84b2896b) (w 0x50225bc1790379 0x5520a0c0b7025a 0x88c12744b98642 0x12f618c82cc8977)) (q (w 0xe1225fc0a907a1 0x117a260c04900ae 0x8c4119445f84f6 0x58c06f42318512) (w 0x8ce1a6834901ea 0x110a1a4c3a50275 0x6041a243a5864e 0x4e407483468887))) (q (q (w 0x7412744c38302 0xd82262c06f029e 0x28404144c7814e 0x31c01e807e8993) (w 0x31e212824c80ff 0x1096177831908c9 0x76a1a7c16d069d 0x2b40e5446583fe)) (q (w 0xc9c14f83548397 0x1336032825a8997 0x11e2267c1850281 0x1234240845d0356) (w 0xb3c10881e688f3 0xc1c22544818756 0xaea100c2050402 0x2a40e042058426)))) (q (q (q (w 0x4600881da891b 0xb86170821f0609 0x1052182c36b0849 0x112418844158516) (w 0x10961b884788623 0x12d21b4c31906d1 0x7fc1a84449825e 0x11e60fe801083ff)) (q (w 0x21225ac02f0009 0x7dc11d408580d6 0x16404541f7850a 0x29415e428580ea) (w 0xf8a10dc2830436 0xf8a268c3dd053e 0x2941e744d3883e 0x8a61348228814b))) (q (q (w 0x94a134c05d0761 0xd5200fc01f0042 0xd5a129c32d0546 0x7cc15c43b1882e) (w 0x103c0ac41f38576 0xd9e1b380b0882f 0xd9a0ffc1fd03fd 0xd9e09c813b0012)) (q (w 0x77e15281df0495 0x54c0ab80c3070d 0xa1c02a84708187 0x6460e8819082af) (w 0x5320e8c321095d 0xed21c3c12300d6 0xa7c20643b58642 0x12be01081e688e3))))))) (q (q (q (q (q (q (w 0x118a26ac1dd05a1 0x1262231c15d03ba 0x93226bc14f0616 0xc6421b406d80da) (w 0x1d402d808c886f 0x52e230814a80b7 0xf0e03583c30931 0x12660cc806502b9)) (q (w 0x115226cc3270685 0x49409c4455853e 0x137601281e689b7 0x135a25bc0a9096d) (w 0x5e0358019002e 0x6606083830725 0x862060c22303ed 0xc2c13e41f784fe))) (q (q (w 0x1bc1c242198942 0x92c103842084fb 0xa8c0f74393854a 0x135e06882d28943) (w 0x7ba000c01b0001 0x684197401b865a 0xcb617784bc8343 0x136a197c3950581)) (q (w 0xd3c09d44db82e6 0x15602a8422869f 0x10b2243c319090d 0x6a408e442d831a) (w 0x6b20d4c1cd0392 0x6a40c3847f023a 0x5ac03f8154830f 0xc7406180df0262)))) (q (q (q (w 0x30e0bc834680ff 0xd140aac3090271 0x1bc0f0824e82d7 0x6b605b82c68353) (w 0x44e089811b01bd 0x1fa08dc38b0161 0x6bc0e381110232 0x4460e9819080ff)) (q (w 0xb0a08cc0e10381 0x12bc06c419185b6 0x74e05a82e6835f 0x104a127c2f3059d) (w 0xb9c06f431d86ea 0x36c08081890282 0xc425a414181ae 0xb9e23282c48313))) (q (q (w 0x11920a0c0b70281 0x3e16382c5001e 0x5021c5c313028a 0x6ba0a0c4490312) (w 0x4c420782110226 0x6be06481d10756 0x12224c2eb05a1 0x774224446588ee)) (q (w 0x11de10f81f08893 0xc740c98333043a 0x12d6003813e8327 0xc0203fc33100fd) (w 0x45c17783050722 0x7fe0ff81da822f 0x10da1c8c2f308fd 0xbf4167443785fa))))) (q (q (q (q (w 0x138605b828c89bf 0xb6c05c81ff0585 0x138e11b81ff851a 0x11fc17982db0601) (w 0xddc27184e5823e 0x63c0d5843689c7 0xe44180443788fe 0x7fe08f82db03fe)) (q (w 0x137a1c8c4e307b1 0x137e18c80df08b6 0x37a271c0d10009 0xc8420b42e385c6) (w 0x139e05f8448882f 0x16a170c37505c1 0xc84244405b84be 0x45e1b8811689d3))) (q (q (w 0x55a03fc36d00fd 0xcd417141578306 0x1372171c34d06a2 0xed41d581af0422) (w 0x52c273835a835f 0x67c0a5c29f0896 0x44c10584de86a3 0x112c0ee82d28417)) (q (w 0x4126436d8642 0x614f83510896 0x8ec13984ad07c5 0x34c1d9423b8446) (w 0xb6c162836b090e 0xb0c0e7823a81a7 0x41ef423b85b6 0x10d4024805700a2)))) (q (q (q (w 0xe4411d83d50446 0x616d82c3039e 0xdd40c9829103b5 0xb1416180b90002) (w 0xb6c1c881b9046e 0xa4c0f8400189c2 0x80415d41938516 0x76e090815c8373)) (q (w 0x11fc09d8475019a 0x63e190816d031e 0x80606483210901 0x11d41a580f301a9) (w 0x7440a983150386 0x6f2079c1870192 0x48405084c90932 0xc8406481770276))) (q (q (w 0x2e605c84688387 0x118a0e1c1c307a9 0x66417582d1081e 0xdb418381b106aa) (w 0xf620e8c321053e 0x89413541c38386 0x5fc1ce423b8546 0x63c079417182e2)) (q (w 0x61c04f808300ca 0x5fe1bc83d501e7 0x1fa079c37701e5 0x7441f5407f886e) (w 0x5fc06480f307d2 0xf5c12481c300fe 0x49409d407f87a2 0x94416a80c681e7)))))) (q (q (q (q (q (w 0x13541e140c78642 0x129c03583b105d6 0x58400c417f80d6 0xebc07d801701ce) (w 0x108c1c3814f010a 0x1fc1ea806b0246 0x5d408c813e802f 0x5e00b83d080ff)) (q (w 0x39e14f81b10295 0x1bc0a7801d04a1 0x5e0268016803b 0xf52037c1d503e1) (w 0x67c0734017802e 0x3ee112824c81cf 0x1b200bc01707a1 0xe841e6406d844e))) (q (q (w 0x92a08cc1f30576 0x52e0d8835b05aa 0xd642308325069d 0x70e0518410831f) (w 0x1ba0c6c18d07a9 0x64620981910666 0xb8a113c2a90939 0xbe406f425188fe)) (q (w 0xb6c19a81d30226 0x8540f741918322 0x26c11d82b7042e 0xe141be8119012e) (w 0x1b41d781390012 0xaf204bc123003a 0xf5204dc2170502 0x1b413e41d380c6)))) (q (q (q (w 0x8ec20c801c8477 0x6e200ec06d070a 0x3fc176406d853e 0xc1c0d881b986aa) (w 0x8ee1ca83c50363 0x9cc18182f304a1 0xddc15d82b90426 0x27c0c383d684d7)) (q (w 0x8ee112823a830f 0x5c213ec3770951 0x25c029818f0346 0x7413e831107ce) (w 0xb6c0a0839503de 0x85410981f3067a 0xae413a82730576 0x14e1bb8186803b))) (q (q (w 0x92408f84d104d5 0xa7c00e4097822e 0x25c1f680d307f6 0x814181401d802e) (w 0x66414b81bf021a 0xdac1778305093a 0x4e204bc331003a 0x92a086c12302ee)) (q (w 0xaec0f981eb0476 0x4341fa829f00da 0x7416d82c5015e 0x39c1f5406d812e) (w 0x25c00e806d07ca 0x13940e6401d89c2 0x4e2036c11f06ee 0xf9c09184230132))))) (q (q (q (q (w 0xb6c16280af00da 0x1b600e84e1013e 0x74036805307d9 0x6ba00ec01d014e) (w 0x22200ec01d0492 0x741ef4053896a 0xa3c0c8831c803b 0x2dc1ea406d86ea)) (q (w 0x76036801c812f 0xb32036c27b0689 0x9e41d4409985e2 0x59404940e786fa) (w 0xf7201ec34d007a 0xf425540938002 0xccc0498231063e 0x10541ed403d8512))) (q (q (w 0x12f201ec2a7007a 0x96209cc2fb03c6 0x112412541418306 0x9c24341658842) (w 0x29c0384027865a 0x5c60bc849480e3 0x61e0e481030399 0xcdc19c820b0979)) (q (w 0x63e1b7849d05de 0xaf2031c0630285 0x2620c8c21704fe 0xb74161409983c6) (w 0x726091830e837f 0x7ae07580e50381 0x4fa015c02b010d 0x352043c04d0306)))) (q (q (q (w 0xdbc0b7413f823e 0x7560ea824683e7 0x2620dbc163036d 0x1bc0df4099863e) (w 0x9c0f341bf83e2 0xdc424e4205865a 0x85e0cf83568417 0xbd4159831b0795)) (q (w 0x6e60dc83588463 0x8ee1508215056d 0x562123c1e504ad 0x1f6191813300fa) (w 0x107208cc29b0231 0x424222425786d6 0xdac19883630466 0x13c00384228213))) (q (q (w 0x8d419d400788da 0x8d60b183c88467 0xec11a803f02b5 0xf2401c815a8077) (w 0xec18b816702d2 0x116201dc12b0642 0x37c05d82c501ea 0x56201fc03b019a)) (q (w 0xc8401f812b0072 0x3c408380de8073 0xec01f82cf0072 0x10e201cc12b0642) (w 0xb4a01dc0bd001e 0xc8401d846509c6 0x3c201dc0390256 0xfe09580bb001e)))))))) (q (q (q (q (q (q (q (w 0x5a418b822d037d 0xb2c0f3802502ba 0x13a424980df0256 0x9617883210076) (w 0x34405dc0bd0009 0x3d6234800481e3 0xb4c068c0d101e2 0xc8401d8039004a)) (q (w 0x1405e80f4804b 0xe406882ce81e3 0x9601283210076 0x135a01dc03901e1) (w 0x7c2068c32103ca 0x3c600281d705e2 0xdfc07880bb058d 0xb34066803f01be))) (q (q (w 0xe4095832105a6 0x2ee01280d10076 0x7c41bf848901bd 0x1405e82c703ae) (w 0xe40958321007e 0x2ec0f180d10076 0x1f40024025804a 0xee04983da8073)) (q (w 0xb0a01fc0a507bd 0x99c1d3407d80de 0xd641ab80f90412 0xc9c24181f90376) (w 0x40a049c179083e 0x7d421840bb8262 0x7040de834701ee 0xa32034c0e300d2)))) (q (q (q (w 0x2f616d82c308f2 0x33605b800f0759 0x5ec0dd80e50685 0x39607f842081c7) (w 0xddc12840f1881a 0x5ac16b82c881eb 0x5e40e782390186 0x3e600083e08187)) (q (w 0x2dc267845b027d 0x76c18641038926 0x109c25d819900ca 0xcba083c223064e) (w 0x94c19381070182 0xf84111824b054a 0xcdc11341078002 0x404167412b86de))) (q (q (w 0x812080c31908a2 0x4c60c78249055e 0xb9a09fc32f0619 0x10d205bc1ad016e) (w 0xa8c0f781110982 0x88c0b280c10726 0x4c07c81270612 0x6bc1fa40138196)) (q (w 0xbac08341278492 0xeac1da832103ba 0x5941518394820f 0x30418682c103be) (w 0x41c1f9815b864e 0x88c00081270026 0x88c0ad40138196 0x4c09180cb01f2))))) (q (q (q (q (w 0xf5409883e30262 0xe0018237016e 0x4e1e384a10371 0xefc227844305b1) (w 0x15c02484c101ce 0xdc0884049864e 0x7a413b84bb027e 0x3041118435047a)) (q (w 0x92410083d6806f 0xe11181a90006 0x88c1c98327006d 0x15e09883e2806f) (w 0xde01b804907a9 0xe4c0008237019a 0x12619380c10446 0x88c1c98103006d))) (q (q (w 0xc02483270182 0x6c009400380ae 0x400183e08027 0x136407484468007) (w 0x8c085401b8302 0x5ba011c0cf05a2 0xa7c078403786e2 0x15e235814c8093)) (q (w 0x7c205bc2150575 0xbbc095836f05fe 0x7c4174807c8183 0x1a415e40cb866e) (w 0x64a034c28302fa 0xd02066c1090462 0x33e13f82b703ea 0x1a2073c19d0701)))) (q (q (q (w 0x13442064069814e 0x3c621283d481d3 0xf52081c183075d 0xdd421e410788ba) (w 0x42e03c82468213 0x12940c1828308dd 0x49e00183da8223 0xf52043c0af010d)) (q (w 0x13441b0400b8016 0x4fe141841e8263 0x11420a6c23303e1 0xc2424140cb8196) (w 0x78c168415b8276 0x1740a3415d85e2 0xa6407d405d825e 0x8b4199831681f7))) (q (q (w 0x53609a814c82cb 0x902073c19b01cd 0x13141b3416980de 0xd141d78307008e) (w 0x11e09181830986 0x2da084c21f0211 0x4bc1ea40b7853a 0x284026807e825f)) (q (w 0x120c070815480ff 0x5560ba81eb0382 0xf52059c0b307a9 0x50c1ea4145828a) (w 0x5ae0c283d48287 0xf520b7c18b07a9 0x5241ea4147828e 0x16602c83d48293)))))) (q (q (q (q (q (w 0x65a02fc05f07a9 0x4b41ea4175826e 0x5ee1b283d4825b 0xf5208ac11507a9) (w 0x126c1ea40ed81da 0x10602083d48303 0xf520c1c4b107a9 0x10cc1ea41858966)) (q (w 0x63e14283d48317 0xf520c9c26907a9 0x10ac1ea41978712 0x6761c583d48337) (w 0x5a031c06307a9 0x124c1ea4017826e 0x9601283d4826f 0xf520d4c43f07a9))) (q (q (w 0x1741ea41ad885a 0x8fc185813c80bb 0x11e1418046827b 0x6be19c812d062d) (w 0x5a204ac26f0129 0x3c20b4c25d0456 0xac41af41b98156 0x5120ddc31b066e)) (q (w 0x7e416c41d78626 0x76e0bc83450906 0x46a090c1210289 0x30c22f40e781ce) (w 0x30e13d845702f2 0x3fe07e80ff0899 0x113a08dc12f0285 0x3a41f141dd8506)))) (q (q (q (w 0x77616b81dc83bf 0xe8c126806b0349 0x4e1d38013044a 0xe0412280e5076d) (w 0x8ec1dc83bd090a 0xd5a072c33f05b2 0x80c26340ff81fe 0xd1419482bd00d2)) (q (w 0x3ac07240698506 0x9ec22780cf02c2 0x1b6193840d00da 0xb140e780af0279) (w 0xf6a072c0510586 0x6340a140eb83a6 0x68c07f412f825e 0x24e0cf809281ff))) (q (q (w 0x26c01680670231 0x102016c0890106 0x604002816b012a 0x1060e9817b0316) (w 0x9b40cd818d0529 0x2b4010801f092e 0x74c03c848f011a 0x62c0bd81fd04be)) (q (w 0x7c0ec8040803f 0xd8a00fc3dd02f6 0x86156837301da 0x2c0b6828709a5) (w 0x340d481d70042 0x98404883e107b6 0x17c1ef80ad032e 0x12005c01f07ba))))) (q (q (q (q (w 0xf7c13080ad031e 0x23a005c3dd0016 0x2b41308079005e 0x2e1ee800b07be) (w 0x6b200fc21b079d 0x164097402186ee 0x47c04b80da8083 0x106020800480bf)) (q (w 0xbc020801f07c1 0x17c00580330062 0x7e02c811a8017 0x71a017c3150285) (w 0x2cc0d580df020a 0x524017819b06e2 0x2a020c143025a 0x3a202cc063024e))) (q (q (w 0x7140cc83df0492 0x18c1f1812d023a 0x104124805f84ca 0x18e005802107c2) (w 0x18c247801f0009 0x242006c149001a 0x841f0800d00be 0x36020800b0492)) (q (w 0x27c124813107bd 0x360058041001a 0x341f0837708f5 0xa0c248400d805e) (w 0x61c0968058803f 0x52400680ad06f6 0x861318126801b 0x9240408193024d)))) (q (q (q (w 0x2b4247808b0016 0x882010c00b0042 0xbdc0fd8303041e 0x5bc08381ab0372) (w 0x5ac08e8021001a 0x6640ef402f801a 0x2c124811507be 0x84006818d07c2)) (q (w 0x4c2020c0ab005e 0x6341f0800b0492 0x10401f802f07be 0xf7a017c00d0042) (w 0xdc401740218042 0xbc09f83e2805f 0x6341f0816d0042 0x11ca006c185001a))) (q (q (w 0x88c07c800d0086 0x2e00680eb0016 0x6f403f80f70691 0x22404181c1002a) (w 0xf7a006c04d02ee 0xbcc0114015897e 0x8e0bc815a8043 0x362017c097058d)) (q (w 0x58c0ba403f823e 0x68410380128083 0x1242658455019e 0xc9c14f842908e2) (w 0xc601880388027 0x1340bb80530019 0x6640a5400d8142 0x324063806502a6))))))) (q (q (q (q (q (q (w 0x2405840398642 0x5cc09284db0276 0x42a004c38d0706 0x3f400c40498456) (w 0xc606480308033 0x54c0ac80bb01b1 0x16606480d880a7 0x35a02fc17301e5)) (q (w 0x314127405380a6 0xa34170801080c7 0x104c0b381130586 0xafa008c2db085e) (w 0x25c14640678556 0x7cc172810080f3 0x2b40e6407f85de 0xdc0fd849e8103))) (q (q (w 0x22e177812b023e 0x23e05a82df0589 0xeea04ac1330311 0xf7204dc0b1071e) (w 0x26c0ed40a18006 0x17c24580228137 0xcac04d84da8047 0x7dc011804f034e)) (q (w 0x3dc004839f021e 0x2a40aa848d037a 0xc4029402382f2 0x13e06880c900f6) (w 0xf7a02fc0bd0959 0xf6402f83e10186 0x624089805880bf 0x105c25c80730366)))) (q (q (q (w 0x16617780c9081e 0x127403f813908ed 0x26e095836f055a 0x7c202fc05f0142) (w 0xbbc1b881bb0272 0xc9414b820a8143 0xf8413d8341056e 0xc0408b821305ae)) (q (w 0xdc417783df006e 0x22a01bc05f023e 0xde02f803706e6 0x3c06f812d0289) (w 0x3e09b809700c6 0x28202fc03b07c1 0x47c1b882ef03f6 0xdc18c800e8117))) (q (q (w 0x6bc06f403787b6 0x2a6096837e8143 0x1a2055c31b0199 0x4441f8406982fa) (w 0x1a60538068815b 0x2d416280ef01a9 0x1418b813501be 0xb3c0f282fd06ba)) (q (w 0x113403280bf04b6 0x2e4115831b0836 0xf4a053c199006e 0x2ac1f040b180d2) (w 0x2e400240ab806e 0x97c085825500ea 0x1d601b822b0636 0x39a011c3530045))))) (q (q (q (q (w 0x114c07084b7000e 0x5405880230392 0x1e055808b00ea 0x29c06280cb06d1) (w 0x1c1f684870132 0x1e1ef80370116 0x121c09b80c50141 0xc6c01b822b002b)) (q (w 0x3242434007800e 0x242003c09b000e 0xf82011c05b00c2 0xacc15881f104ae) (w 0xf7a02dc037000e 0xf6400382ad00d2 0xcc011406180b6 0xd8412f809f014a))) (q (q (w 0xdc1e8825f0092 0x8e02d8007052e 0xce00382ad07bd 0x16c01981110045) (w 0xa5c00f80f08047 0x8c030800700b6 0x1c15683df003f 0x13a011c3e3000f)) (q (w 0xf44019c3d7063e 0xa4064805280b7 0x144041808900ca 0xfcc21d81fe80a3) (w 0x142030c0ad07da 0x16c03083230146 0x152028c2b50432 0xe941f0828d015e)))) (q (q (q (w 0x1461ed80510046 0x7c202ac2db01c9 0xdd4084803d00ce 0xa9c1558168807b) (w 0xf612e828f007a 0x14a02dc17700e1 0xc840648159012a 0x186039818880a7)) (q (w 0xf82016c0a30059 0xb41ef4017802e 0x1441fe402d809a 0xb41eb404d87fe) (w 0x8e01183dc805b 0x4cc068847d0585 0x6fc0b282db051a 0x3241f0815d063e))) (q (q (w 0x101a016c3dd005a 0x154202406580aa 0xb4026806500a2 0xf601e83dc805b) (w 0x2f4008405587c2 0x1541f0801186ea 0x34c1f1402d805a 0x102c00f840480ab)) (q (w 0x101200fc055080e 0x4202ac40b000e 0xb400f8055007a 0xb606481d0803f) (w 0x6c200bc017003d 0x7e1cb822903da 0xf61eb8141002d 0x47c064808701a9)))))) (q (q (q (q (q (w 0x3400b803d07b2 0x100c0038408801b 0x3600683d0802f 0x18c03e828b01e9) (w 0xf618f809905b6 0xc0c233820d0999 0x57417881e3017e 0xf40ff4055863e)) (q (w 0xd400f403d86ee 0xe6406e839b061a 0x8dc04780df02be 0xd601b83e2803f) (w 0x844029807703cd 0xc841da83ab009e 0x104040404f801a 0x3408f837b0396))) (q (q (w 0x19603f849c8083 0x6d400281d50299 0x23c11580df0216 0x18c04c82610172) (w 0xcc0064067863e 0x72c0db80808067 0xf62034c11f06f6 0xc7c03180690126)) (q (w 0xcc1f1800d000e 0x7c0814033800e 0xf04091831f00c6 0x6c19380ff0012) (w 0x55c0264009802e 0xf7401983f10012 0x128c2004009809e 0x1a400883f907e6)))) (q (q (q (w 0xc7c003806300ce 0x2bc0864007801a 0x101c01e828d07ee 0xf74004800707e2) (w 0xabc0324007809e 0x11040294009843a 0x18401f4011801a 0x1641f1401780a6)) (q (w 0x2e4008401b801a 0xf5c04983e08023 0x46003801d0022 0x74047804107b1) (w 0x46008800707be 0x261b780090181 0xf7c008801f87c6 0x1c1ef800307b6))) (q (q (w 0x1ec018808c8007 0x8ac08581b507ae 0x341ee800784be 0x6e00d83d68023) (w 0xc00d802d07ad 0x11c00140118022 0x4400e83e10037 0xa016c023003b)) (q (w 0xf64016801100b6 0xc1d2802c8023 0xc600e83dc805b 0xddc20a80550485) (w 0x1240da822b023e 0x4400e83dd04be 0x4601683e1001a 0x3400880070061))))) (q (q (q (q (w 0xf72008c035000f 0x144003805f0036 0xfba00dc0070006 0x6c01c83ed02e2) (w 0xf84001829f000e 0x1c01d83dd0022 0xfc17884ae8023 0xfd406483ab076a)) (q (w 0x4400d8007006e 0xe403683ee803b 0xc00e829f0036 0x5a00ec00707c2) (w 0x6c00383ef0192 0x72006c00d0022 0x1441ee800d0002 0x2a4000c003000e))) (q (q (w 0x18c017806f01be 0x418f81370132 0x2e411780148007 0x1e00080270632) (w 0x361f0800100f1 0x4b400081370329 0x3419e800b0306 0x40e980970292)) (q (w 0x774162400b87a2 0x3404b80030806 0xf7a008c0230002 0x482009c00d0026) (w 0x2fc042814f0086 0x47c06d80d50052 0x56000806b012e 0x64405b802b0089)))) (q (q (q (w 0x3ec05181c30096 0x2c008806b001a 0x5c0038408802f 0x1e008800b0026) (w 0x62001c00307b9 0x38c0a8812903c2 0x67c10b827100ae 0x3400f806b064e)) (q (w 0x44c01080de8023 0x10c04e84108027 0x14009812d028e 0x113c26c816d00ba) (w 0x23c0bf82d70332 0x25c00682c50172 0x241fd40058002 0xc00a8011000a))) (w 0x941eb80070016 0x67400740038002 0x80970006 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2545295 : (runProg 5 (evenMask 217) (s2545295,get4 s2545295 0) p2545295).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h15 h28 h44 h52 h58 h59 h60 h64 h79 h92 h100 h122 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u36 := (R (R (R Z3969 u15 15) u79 79) u100 100)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u51 := (R u60 (R u52 (R u36 Z2655 36) 52) 60)
  have u50 := (R u60 (R u52 (R u36 Z2661 36) 52) 60)
  have u56 := (R u60 (R u52 (R u36 Z2664 36) 52) 60)
  have u20 := (R u60 (R u52 (R u36 Z2667 36) 52) 60)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u185 := (R Z3833 u205 205)
  have u84 := (R (R (R Z3963 u15 15) u20 20) u79 79)
  have u114 := (R (R (R Z3973 u15 15) u50 50) u79 79)
  have u115 := (R (R (R Z3974 u15 15) u51 51) u79 79)
  have u120 := (R (R (R Z3977 u15 15) u56 56) u79 79)
  have u113 := (R u121 (R u115 (R u114 Z2516 114) 115) 121)
  have good : Claims4 f s2545295 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u37 Z1959 37),Z4122,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R Z564 u79 79),(R u14 Z2344 14),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u85 Z1156 85),(R u120 (R Z2907 u116 116) 120),(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨Z1518,Z3323,Z1518,Z1518⟩⟩,⟨⟨(R u65 Z118 65),(R Z2059 u100 100),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u14 Z789 14),Z2390,(R u14 Z789 14),(R u14 Z789 14)⟩,⟨Z1235,(R u121 (R u115 Z3040 115) 121),Z1235,Z1235⟩,⟨Z1566,Z3608,Z1566,Z1566⟩⟩,⟨⟨Z455,(R Z2164 u122 122),Z455,Z455⟩,⟨(R (R (R Z959 u17 17) u20 20) u51 51),(R (R (R (R (R Z2511 u17 17) u33 33) u50 50) u51 51) u53 53),(R (R (R Z959 u17 17) u20 20) u51 51),(R (R (R Z959 u17 17) u20 20) u51 51)⟩,⟨(R (R Z1336 u92 92) u122 122),(R (R (R Z3179 u58 58) u64 64) u190 190),(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩,⟨(R (R (R Z1632 u28 28) u64 64) u160 160),Z3820,(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R (R Z1632 u28 28) u64 64) u160 160)⟩⟩,⟨⟨Z500,Z2256,Z500,Z500⟩,⟨(R u21 Z1077 21),(R u120 Z2793 120),(R u21 Z1077 21),(R u21 Z1077 21)⟩,⟨(R u21 Z1449 21),Z3259,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R u36 Z1774 36),(R (R Z3979 u15 15) u79 79),(R u36 Z1774 36),(R u36 Z1774 36)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u37 Z1972 37),Z4140,(R u1 Z43 1)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z2358,(R (R (R Z591 u28 28) u44 44) u140 140),(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨(R u85 Z1170 85),(R u57 Z2925 57),(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨Z1533,Z3427,Z1533,Z1533⟩⟩,⟨⟨Z141,(R Z2086 u33 33),Z141,Z141⟩,⟨Z796,Z2411,Z796,Z796⟩,⟨(R u57 Z1248 57),(R u57 Z3111 57),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1580,Z3665,Z1580,Z1580⟩⟩,⟨⟨Z469,Z2170,Z469,Z469⟩,⟨(R u115 (R u84 Z971 84) 115),(R (R (R u114 Z2593 114) u116 116) u122 122),(R u115 (R u84 Z971 84) 115),(R u115 (R u84 Z971 84) 115)⟩,⟨(R (R Z1340 u92 92) u122 122),(R Z3205 u122 122),(R (R Z1340 u92 92) u122 122),(R (R Z1340 u92 92) u122 122)⟩,⟨(R Z1655 u92 92),Z3854,(R Z1655 u92 92),(R Z1655 u92 92)⟩⟩,⟨⟨Z520,(R u37 Z2287 37),Z520,Z520⟩,⟨(R u21 Z1083 21),(R u114 Z2798 114),(R u21 Z1083 21),(R u21 Z1083 21)⟩,⟨(R u85 Z1488 85),Z3263,(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨(R u52 (R u36 Z1821 36) 52),Z4041,(R u52 (R u36 Z1821 36) 52),(R u52 (R u36 Z1821 36) 52)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u101 Z1996 101),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z617 u92 92),Z2369,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R u84 Z1213 84),(R u121 Z2937 121),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z1544,Z3495,Z1544,Z1544⟩⟩,⟨⟨(R u84 Z181 84),(R u121 Z2102 121),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R (R (R Z906 u17 17) u20 20) u50 50),Z2420,(R (R (R Z906 u17 17) u20 20) u50 50),(R (R (R Z906 u17 17) u20 20) u50 50)⟩,⟨(R u121 Z1274 121),(R u121 Z3132 121),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z1588,Z3703,Z1588,Z1588⟩⟩,⟨⟨Z475,(R (R (R Z2195 u44 44) u59 59) u171 171),Z475,Z475⟩,⟨(R u115 Z982 115),(R (R u115 (R Z2643 u113 113) 115) u116 116),(R u115 Z982 115),(R u115 Z982 115)⟩,⟨(R (R (R Z1366 u28 28) u59 59) u155 155),(R Z3210 u122 122),(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z1366 u28 28) u59 59) u155 155)⟩,⟨(R u36 Z1723 36),(R (R Z3919 u15 15) u79 79),(R u36 Z1723 36),(R u36 Z1723 36)⟩⟩,⟨⟨(R Z533 u15 15),Z2325,(R Z533 u15 15),(R Z533 u15 15)⟩,⟨(R u85 Z1107 85),(R u120 (R u115 Z2838 115) 120),(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨(R u14 Z1506 14),(R u120 Z3299 120),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z4056,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z2026,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u14 Z683 14),Z2383,(R u14 Z683 14),(R u14 Z683 14)⟩,⟨(R u84 Z1219 84),(R u121 (R u115 Z3036 115) 121),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z1553,Z3521,Z1553,Z1553⟩⟩,⟨⟨(R u65 Z434 65),Z2135,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u114 (R u84 Z925 84) 114),(R (R (R Z2458 u44 44) u64 64) u176 176),(R u114 (R u84 Z925 84) 114),(R u114 (R u84 Z925 84) 114)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R u121 Z3144 121),(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩,⟨Z1606,Z3810,Z1606,Z1606⟩⟩,⟨⟨Z488,Z2221,Z488,Z488⟩,⟨(R (R (R u84 Z1040 84) u92 92) u116 116),(R (R (R Z2776 u50 50) u53 53) u56 56),(R (R (R u84 Z1040 84) u92 92) u116 116),(R (R (R u84 Z1040 84) u92 92) u116 116)⟩,⟨(R Z1391 u92 92),(R (R (R Z3234 u59 59) u64 64) u191 191),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u114 Z1758 114),(R (R Z3966 u15 15) u79 79),(R u114 Z1758 114),(R u114 Z1758 114)⟩⟩,⟨⟨Z547,(R u14 Z2339 14),Z547,Z547⟩,⟨(R u21 Z1133 21),(R u120 Z2842 120),(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨Z1513,Z3306,Z1513,Z1513⟩,⟨(R u37 Z1913 37),Z4077,(R u37 Z1913 37),(R u37 Z1913 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u37 Z1960 37),Z4124,(R u65 Z19 65)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u14 Z2345 14),(R (R (R Z588 u28 28) u44 44) u140 140),(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨(R u85 Z1157 85),(R u120 (R Z2910 u116 116) 120),(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨(R u14 Z1519 14),Z3325,(R u14 Z1519 14),(R u14 Z1519 14)⟩⟩,⟨⟨(R u65 Z127 65),(R u57 Z2067 57),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u14 Z790 14),Z2394,(R u14 Z790 14),(R u14 Z790 14)⟩,⟨(R u57 Z1239 57),(R u121 Z3041 121),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1571,Z3612,Z1571,Z1571⟩⟩,⟨⟨Z459,(R Z2166 u122 122),Z459,Z459⟩,⟨(R u84 Z967 84),(R (R (R u114 (R Z2588 u113 113) 114) u116 116) u122 122),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R (R Z1337 u92 92) u122 122),(R (R (R Z3180 u58 58) u64 64) u190 190),(R (R Z1337 u92 92) u122 122),(R (R Z1337 u92 92) u122 122)⟩,⟨Z1640,Z3823,Z1640,Z1640⟩⟩,⟨⟨Z501,Z2262,Z501,Z501⟩,⟨(R u21 Z1078 21),(R u120 Z2794 120),(R u21 Z1078 21),(R u21 Z1078 21)⟩,⟨(R u85 Z1475 85),Z3260,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u115 Z1808 115),(R (R Z3980 u15 15) u79 79),(R u115 Z1808 115),(R u115 Z1808 115)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u101 Z1985 101),Z4167,(R u65 Z63 65)⟩,⟨(R Z614 u92 92),Z2361,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1180,(R u57 Z2928 57),Z1180,Z1180⟩,⟨Z1537,Z3488,Z1537,Z1537⟩⟩,⟨⟨(R u36 Z150 36),(R u121 Z2093 121),(R u36 Z150 36),(R u36 Z150 36)⟩,⟨Z820,Z2413,Z820,Z820⟩,⟨(R u121 Z1265 121),(R u57 Z3112 57),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z1583,Z3668,Z1583,Z1583⟩⟩,⟨⟨(R u14 Z470 14),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u14 Z470 14),(R u14 Z470 14)⟩,⟨(R u115 (R u84 Z972 84) 115),(R u115 Z2639 115),(R u115 (R u84 Z972 84) 115),(R u115 (R u84 Z972 84) 115)⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),(R Z3206 u122 122),(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z1363 u28 28) u59 59) u155 155)⟩,⟨(R Z1657 u92 92),Z3866,(R Z1657 u92 92),(R Z1657 u92 92)⟩⟩,⟨⟨Z522,(R Z2299 u173 173),Z522,Z522⟩,⟨(R u21 Z1085 21),Z2806,(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨Z1496,(R u120 Z3292 120),Z1496,Z1496⟩,⟨(R u52 (R u36 Z1824 36) 52),Z4049,(R u52 (R u36 Z1824 36) 52),(R u52 (R u36 Z1824 36) 52)⟩⟩⟩,⟨⟨⟨Z88,Z2011,Z88,Z88⟩,⟨(R (R (R Z665 u69 69) u78 78) u79 79),Z2372,(R (R (R Z665 u69 69) u78 78) u79 79),(R (R (R Z665 u69 69) u78 78) u79 79)⟩,⟨(R u120 (R u84 Z1215 84) 120),(R u121 Z2938 121),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R Z1547 u78 78),Z3500,(R Z1547 u78 78),(R Z1547 u78 78)⟩⟩,⟨⟨(R u84 Z184 84),(R u121 Z2106 121),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z920 84),Z2425,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u121 Z1277 121),(R u121 Z3137 121),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z1592,Z3756,Z1592,Z1592⟩⟩,⟨⟨(R u14 Z476 14),Z2218,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u84 Z1016 84),(R (R u115 (R Z2644 u113 113) 115) u116 116),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1388 u92 92),Z3211,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u36 Z1727 36),Z3925,(R u36 Z1727 36),(R u36 Z1727 36)⟩⟩,⟨⟨Z541,Z2329,Z541,Z541⟩,⟨(R u85 Z1109 85),(R u120 (R u115 Z2839 115) 120),(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨Z1507,Z3300,Z1507,Z1507⟩,⟨(R u37 Z1907 37),Z4063,(R u37 Z1907 37),(R u37 Z1907 37)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u36 Z2029 36),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u14 Z684 14),Z2385,(R u14 Z684 14),(R u14 Z684 14)⟩,⟨(R u120 (R u84 Z1221 84) 120),(R u121 Z3037 121),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨Z1554,Z3522,Z1554,Z1554⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u114 Z927 114),(R (R (R Z2460 u44 44) u64 64) u176 176),(R u114 Z927 114),(R u114 Z927 114)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),(R u121 Z3150 121),(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩,⟨(R (R (R Z1628 u28 28) u64 64) u160 160),Z3813,(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R (R Z1628 u28 28) u64 64) u160 160)⟩⟩,⟨⟨Z489,Z2222,Z489,Z489⟩,⟨(R (R (R u84 Z1041 84) u92 92) u116 116),(R u120 (R u114 Z2790 114) 120),(R (R (R u84 Z1041 84) u92 92) u116 116),(R (R (R u84 Z1041 84) u92 92) u116 116)⟩,⟨(R Z1392 u92 92),(R (R (R Z3236 u59 59) u64 64) u191 191),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R (R Z1760 u97 97) u100 100),(R (R Z3970 u15 15) u79 79),(R (R Z1760 u97 97) u100 100),(R (R Z1760 u97 97) u100 100)⟩⟩,⟨⟨Z548,Z2341,Z548,Z548⟩,⟨(R u21 Z1140 21),(R u115 Z2849 115),(R u21 Z1140 21),(R u21 Z1140 21)⟩,⟨Z1515,(R u120 Z3310 120),Z1515,Z1515⟩,⟨(R u101 Z1934 101),Z4078,(R u101 Z1934 101),(R u101 Z1934 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u37 Z1961 37),Z4131,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z2346,(R (R (R Z589 u28 28) u44 44) u140 140),(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨(R u85 Z1159 85),(R u120 (R Z2911 u116 116) 120),(R u85 Z1159 85),(R u85 Z1159 85)⟩,⟨Z1527,Z3327,Z1527,Z1527⟩⟩,⟨⟨(R u65 Z129 65),(R u57 Z2076 57),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u14 Z792 14),Z2399,(R u14 Z792 14),(R u14 Z792 14)⟩,⟨(R u57 Z1242 57),Z3105,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z1574 u15 15),Z3613,(R Z1574 u15 15),(R Z1574 u15 15)⟩⟩,⟨⟨(R u14 Z460 14),(R Z2167 u122 122),(R u14 Z460 14),(R u14 Z460 14)⟩,⟨(R u115 (R u84 Z969 84) 115),(R (R (R u114 (R Z2589 u113 113) 114) u116 116) u122 122),(R u115 (R u84 Z969 84) 115),(R u115 (R u84 Z969 84) 115)⟩,⟨(R (R Z1338 u92 92) u122 122),(R (R (R Z3181 u58 58) u64 64) u190 190),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨(R Z1653 u92 92),Z3824,(R Z1653 u92 92),(R Z1653 u92 92)⟩⟩,⟨⟨Z512,(R (R Z2270 u100 100) u124 124),Z512,Z512⟩,⟨(R u21 Z1080 21),(R u120 Z2795 120),(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨(R u85 Z1481 85),Z3261,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u115 Z1811 115),Z4034,(R u115 Z1811 115),(R u115 Z1811 115)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u101 Z1986 101),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z615 u92 92),Z2366,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1182,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z1182,Z1182⟩,⟨Z1539,Z3489,Z1539,Z1539⟩⟩,⟨⟨(R u36 Z156 36),(R u121 Z2096 121),(R u36 Z156 36),(R u36 Z156 36)⟩,⟨Z822,Z2414,Z822,Z822⟩,⟨(R u121 Z1268 121),(R u57 Z3117 57),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z1584,Z3670,Z1584,Z1584⟩⟩,⟨⟨(R u14 Z471 14),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u14 Z471 14),(R u14 Z471 14)⟩,⟨(R u115 Z980 115),(R (R u115 (R Z2641 u113 113) 115) u116 116),(R u115 Z980 115),(R u115 Z980 115)⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),(R Z3207 u122 122),(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩,⟨(R Z1658 u92 92),Z3868,(R Z1658 u92 92),(R Z1658 u92 92)⟩⟩,⟨⟨Z528,(R u101 Z2304 101),Z528,Z528⟩,⟨(R u85 Z1103 85),(R (R (R Z2829 u51 51) u53 53) u56 56),(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨Z1500,Z3294,Z1500,Z1500⟩,⟨(R u37 Z1879 37),Z4050,(R u37 Z1879 37),(R u37 Z1879 37)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u36 Z2016 36),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R (R Z668 u69 69) u78 78) u79 79),(R Z2379 u78 78),(R (R (R Z668 u69 69) u78 78) u79 79),(R (R (R Z668 u69 69) u78 78) u79 79)⟩,⟨Z1216,(R u121 Z2941 121),Z1216,Z1216⟩,⟨(R Z1550 u78 78),Z3517,(R Z1550 u78 78),(R Z1550 u78 78)⟩⟩,⟨⟨(R u1 Z415 1),(R u121 Z2109 121),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u114 (R u84 Z922 84) 114),Z2435,(R u114 (R u84 Z922 84) 114),(R u114 (R u84 Z922 84) 114)⟩,⟨(R u121 Z1280 121),(R u121 Z3138 121),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z1597,Z3769,Z1597,Z1597⟩⟩,⟨⟨(R u14 Z478 14),Z2219,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R (R (R u84 Z1037 84) u92 92) u116 116),(R u115 (R Z2646 u113 113) 115),(R (R (R u84 Z1037 84) u92 92) u116 116),(R (R (R u84 Z1037 84) u92 92) u116 116)⟩,⟨(R Z1389 u92 92),(R (R (R Z3232 u59 59) u64 64) u191 191),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u114 Z1755 114),(R (R Z3964 u15 15) u79 79),(R u114 Z1755 114),(R u114 Z1755 114)⟩⟩,⟨⟨Z542,(R u14 Z2333 14),Z542,Z542⟩,⟨(R u85 Z1111 85),(R u120 Z2840 120),(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨Z1511,(R u120 Z3304 120),Z1511,Z1511⟩,⟨(R u37 Z1908 37),Z4064,(R u37 Z1908 37),(R u37 Z1908 37)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u120 Z2045 120),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u14 Z687 14),Z2387,(R u14 Z687 14),(R u14 Z687 14)⟩,⟨(R u120 Z1223 120),(R u121 Z3038 121),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z1558,Z3524,Z1558,Z1558⟩⟩,⟨⟨(R u65 Z443 65),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u114 Z929 114),(R (R (R Z2461 u44 44) u64 64) u176 176),(R u114 Z929 114),(R u114 Z929 114)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z3158,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R (R (R Z1629 u28 28) u64 64) u160 160),Z3816,(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R (R Z1629 u28 28) u64 64) u160 160)⟩⟩,⟨⟨Z495,Z2250,Z495,Z495⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u120 (R u114 Z2791 114) 120),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1393,Z3252,Z1393,Z1393⟩,⟨Z1765,(R (R Z3971 u15 15) u79 79),Z1765,Z1765⟩⟩,⟨⟨Z554,(R u14 Z2342 14),Z554,Z554⟩,⟨(R u21 Z1142 21),(R u115 Z2850 115),(R u21 Z1142 21),(R u21 Z1142 21)⟩,⟨(R u14 Z1516 14),Z3321,(R u14 Z1516 14),(R u14 Z1516 14)⟩,⟨(R u101 Z1936 101),Z4114,(R u101 Z1936 101),(R u101 Z1936 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R u37 Z1970 37),Z4139,(R u1 Z38 1)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u14 Z2348 14),(R (R (R Z590 u28 28) u44 44) u140 140),(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨(R u85 Z1168 85),(R u57 Z2924 57),(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨Z1530,Z3328,Z1530,Z1530⟩⟩,⟨⟨(R u65 Z130 65),(R u57 Z2080 57),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u14 Z793 14),Z2409,(R u14 Z793 14),(R u14 Z793 14)⟩,⟨(R u57 Z1245 57),(R u57 Z3106 57),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z1579 u15 15),Z3663,(R Z1579 u15 15),(R Z1579 u15 15)⟩⟩,⟨⟨(R u14 Z465 14),(R Z2169 u122 122),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u84 Z970 84),(R (R (R u114 (R Z2591 u113 113) 114) u116 116) u122 122),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R Z1339 u122 122),(R (R (R Z3184 u58 58) u64 64) u190 190),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R Z1654 u92 92),Z3825,(R Z1654 u92 92),(R Z1654 u92 92)⟩⟩,⟨⟨Z515,(R u37 Z2278 37),Z515,Z515⟩,⟨(R u21 Z1081 21),(R u114 Z2797 114),(R u21 Z1081 21),(R u21 Z1081 21)⟩,⟨(R u85 Z1482 85),Z3262,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R (R Z1813 u97 97) u100 100),Z4035,(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u101 Z1987 101),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z616 u92 92),Z2367,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R (R Z1205 u20 20) u56 56),(R u121 Z2935 121),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z1541,Z3491,Z1541,Z1541⟩⟩,⟨⟨(R u84 Z175 84),(R u121 Z2100 121),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z883,Z2416,Z883,Z883⟩,⟨(R u121 Z1271 121),(R u57 Z3118 57),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z1586,Z3701,Z1586,Z1586⟩⟩,⟨⟨Z473,(R (R (R Z2194 u44 44) u59 59) u171 171),Z473,Z473⟩,⟨(R u115 Z981 115),(R (R u115 (R Z2642 u113 113) 115) u116 116),(R u115 Z981 115),(R u115 Z981 115)⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),(R Z3209 u122 122),(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z1365 u28 28) u59 59) u155 155)⟩,⟨Z1712,(R (R Z3897 u15 15) u79 79),Z1712,Z1712⟩⟩,⟨⟨Z532,(R u101 Z2311 101),Z532,Z532⟩,⟨(R u85 Z1106 85),(R u120 (R u115 Z2837 115) 120),(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨Z1504,(R u120 Z3298 120),Z1504,Z1504⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z4054,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u36 Z2022 36),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u14 Z672 14),Z2382,(R u14 Z672 14),(R u14 Z672 14)⟩,⟨(R u120 Z1217 120),(R (R u121 (R Z2945 u113 113) 121) u122 122),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R Z1551 u78 78),Z3519,(R Z1551 u78 78),(R Z1551 u78 78)⟩⟩,⟨⟨(R u1 Z420 1),Z2117,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u114 (R u84 Z924 84) 114),(R (R (R Z2456 u44 44) u64 64) u176 176),(R u114 (R u84 Z924 84) 114),(R u114 (R u84 Z924 84) 114)⟩,⟨Z1288,(R u121 Z3143 121),Z1288,Z1288⟩,⟨(R Z1605 u79 79),Z3773,(R Z1605 u79 79),(R Z1605 u79 79)⟩⟩,⟨⟨Z479,Z2220,Z479,Z479⟩,⟨(R (R (R u84 Z1039 84) u92 92) u116 116),Z2753,(R (R (R u84 Z1039 84) u92 92) u116 116),(R (R (R u84 Z1039 84) u92 92) u116 116)⟩,⟨(R Z1390 u92 92),(R (R (R Z3233 u59 59) u64 64) u191 191),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u114 Z1757 114),(R (R Z3965 u15 15) u79 79),(R u114 Z1757 114),(R u114 Z1757 114)⟩⟩,⟨⟨Z546,Z2335,Z546,Z546⟩,⟨(R u21 Z1131 21),(R u120 Z2841 120),(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨(R u14 Z1512 14),(R u120 Z3305 120),(R u14 Z1512 14),(R u14 Z1512 14)⟩,⟨(R u37 Z1911 37),Z4070,(R u37 Z1911 37),(R u37 Z1911 37)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u120 Z2051 120),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z777,Z2388,Z777,Z777⟩,⟨(R u120 (R u84 Z1226 84) 120),(R u121 (R u115 Z3039 115) 121),(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨Z1560,Z3546,Z1560,Z1560⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z936,Z2482,Z936,Z936⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z3178,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩,⟨(R (R (R Z1631 u28 28) u64 64) u160 160),Z3817,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z1631 u28 28) u64 64) u160 160)⟩⟩,⟨⟨Z499,Z2253,Z499,Z499⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u120 (R u114 Z2792 114) 120),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨Z1447,Z3258,Z1447,Z1447⟩,⟨(R u36 Z1770 36),(R (R Z3972 u15 15) u79 79),(R u36 Z1770 36),(R u36 Z1770 36)⟩⟩,⟨⟨(R Z560 u79 79),Z2343,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u21 Z1144 21),(R u120 (R Z2906 u116 116) 120),(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨(R u14 Z1517 14),Z3322,(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨(R u101 Z1937 101),Z4115,(R u101 Z1937 101),(R u101 Z1937 101)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2545295 ok2545295)
