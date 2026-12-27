import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s1556958 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13087522846) (lf 57349) (lf 57349)) (lf 1532079) (lf 62128917192781) (lf 974947)) (node (node (lf 110512261177481) (lf 15033172035) (lf 110512261177481) (lf 110512261177481)) (lf 11363716799950764785700) (lf 1540295950055694406) (lf 3449251)) (node (lf 18790645768) (lf 1728707) (lf 69825498701911) (lf 3506497)) (node (lf 123156108116112) (lf 972891882211819656) (lf 16040648871) (lf 3441009))) (node (node (node (lf 1089541) (lf 1335363) (lf 1089541) (lf 1089541)) (lf 15906218125) (lf 114912724066449) (lf 137454121795762)) (node (node (lf 113810124955783) (lf 15772221512) (lf 113810124955783) (lf 113810124955783)) (lf 170432221560870) (lf 14564384969) (lf 3408153)) (node (lf 51131384569883) (lf 117111478853765) (lf 123710025097375) (lf 3195211)) (node (lf 99517413531813) (lf 1679437) (lf 1958123) (lf 3416479))) (node (node (node (lf 4764803079) (lf 16107462768) (lf 4764803079) (lf 4764803079)) (lf 8781505959783715618958) (lf 14430150867) (lf 1040507)) (node (node (lf 14161191059) (lf 125359358771296) (lf 14161191059) (lf 14161191059)) (lf 16845856923) (lf 16846119067) (lf 3227943)) (node (lf 121508719730837) (lf 13893181639) (lf 141302345490593) (lf 3408215)) (node (lf 11745435815) (lf 15906611405) (lf 69826572574799) (lf 98965710602256))) (node (node (node (lf 2751537159) (lf 13087703092) (lf 2751537159) (lf 2751537159)) (lf 132503030849681) (lf 121510330785941) (lf 1720444884832141406)) (node (lf 117108525670547) (lf 103916332482716) (lf 6241820701) (lf 3391797)) (node (lf 105014032031887) (lf 12101532530700077023300) (lf 1876069) (lf 3391845)) (node (lf 101716168335525) (lf 14966989007) (lf 13577312604388730732592) (lf 10469531676)))) (node (node (node (node (lf 548883) (lf 123155906297886) (lf 548883) (lf 548883)) (lf 4094042157) (lf 62127843385361) (lf 1007699)) (node (node (lf 900812294115631236) (lf 876611) (lf 900812294115631236) (lf 900812294115631236)) (lf 101716973740197) (lf 119311441649815) (lf 3547567)) (node (lf 10404369013426366930962) (lf 55530505183301) (lf 69825364451415) (lf 3227973)) (node (lf 417827) (lf 745551) (lf 15973531814) (lf 3539313))) (node (node (node (lf 78582687194285503361908741) (lf 14227767331) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 7449485359) (lf 123709085524113) (lf 7852564565)) (node (node (lf 114910844559501) (lf 123159530176596) (lf 114910844559501) (lf 114910844559501)) (lf 12416622761) (lf 15101272265) (lf 3522841)) (node (lf 10478164998020038606860) (lf 125907840311429) (lf 1008928926708908190) (lf 3440973)) (node (lf 125905424130181) (lf 5436448781) (lf 7584194661) (lf 3539325))) (node (node (node (lf 9597689991) (lf 11274838056) (lf 9597689991) (lf 9597689991)) (lf 3288719377) (lf 14430134419) (lf 8523833403)) (node (node (lf 12013756563) (lf 15033417824) (lf 12013756563) (lf 12013756563)) (lf 499771) (lf 6510321755) (lf 3424553)) (node (lf 8117414157133615939732) (lf 13490512007) (lf 141302345474209) (lf 3539287)) (node (lf 1384489) (lf 5436465223) (lf 16175194319) (lf 116557896908816))) (node (node (node (lf 4899020805) (lf 123157382692916) (lf 4899020805) (lf 4899020805)) (lf 1080961229026328744) (lf 121510330671253) (lf 17248952545)) (node (lf 117110136348821) (lf 12819218590) (lf 121510733455517) (lf 3522869)) (node (lf 122608365592727) (lf 12101532530700077023240) (lf 107598678076773038304280644) (lf 3539301)) (node (lf 828759099802173604) (lf 13893165199) (lf 141303419347153) (lf 117658213859356)))) (node (node (node (node (lf 1335429) (lf 131951999451166) (lf 1335429) (lf 1335429)) (lf 7315365933) (lf 123709085573321) (lf 679987)) (node (node (lf 112710479126669) (lf 16107724912) (lf 112710479126669) (lf 112710479126669)) (lf 103916265447589) (lf 972895731106496662) (lf 3211535)) (node (lf 102814874558611) (lf 55531042086981) (lf 69825364418591) (lf 3342663)) (node (lf 1466531) (lf 1679555) (lf 57731139051561) (lf 3506547))) (node (node (node (lf 11074117765) (lf 15033172003) (lf 11074117765) (lf 11074117765)) (lf 12819243183) (lf 8855378520966094717072) (lf 1040503)) (node (node (lf 7674638247921714299016) (lf 131955623329876) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12819341499) (lf 6376087635) (lf 3522845)) (node (lf 103914386186381) (lf 8412670170696942895236) (lf 1585320401457348688) (lf 3293521)) (node (lf 6641602578041397330052) (lf 100344827939109294114897932) (lf 7315693645) (lf 3441023))) (node (node (node (lf 11208351879) (lf 117659019165736) (lf 11208351879) (lf 11208351879)) (lf 7583703085) (lf 51132995510293) (lf 1711434936395595868)) (node (node (lf 1946329107) (lf 15301853284) (lf 1946329107) (lf 1946329107)) (lf 4094009373) (lf 53332555767885) (lf 3162411)) (node (lf 1302559) (lf 14430036103) (lf 9445746397716005191888) (lf 3408225)) (node (lf 57727649128487) (lf 6375989319) (lf 1974385) (lf 9664552976))) (node (node (node (lf 4899282953) (lf 131953475846196) (lf 4899282953) (lf 4899282953)) (lf 483379) (lf 990909030104334484) (lf 3227907)) (node (lf 118208171532423) (lf 21475328048) (lf 121510330736797) (lf 3473719)) (node (lf 8191210140627843104918) (lf 110514274869385) (lf 107598678076773038304034852) (lf 3309933)) (node (lf 828759099802157192) (lf 8781650092566125265038) (lf 1085498367919390896) (lf 15771861020)))) (node (node (node (node (lf 1597575) (lf 12080021539) (lf 1597575) (lf 1597575)) (lf 12684992677) (lf 123709085573265) (lf 2056371)) (node (node (lf 113809185431687) (lf 117661166649416) (lf 113809185431687) (lf 113809185431687)) (lf 828761849185206420) (lf 119311441764553) (lf 3227925)) (node (lf 837756402579759250) (lf 117111747322053) (lf 123710025195735) (lf 3457353)) (node (lf 55528894308389) (lf 1794255) (lf 909419) (lf 3187075))) (node (node (node (lf 13221798021) (lf 1925155) (lf 13221798021) (lf 13221798021)) (lf 11745419407) (lf 6107603027) (lf 2097336)) (node (node (lf 1204243) (lf 14362173526) (lf 1204243) (lf 1204243)) (lf 12819325107) (lf 14832853147) (lf 3178789)) (node (lf 121506840682637) (lf 47833655336967) (lf 193520556802128) (lf 3473749)) (node (lf 25841275035655) (lf 14027432077) (lf 132507057823917) (lf 86871082516496))) (node (node (node (lf 13356032135) (lf 15771959336) (lf 13356032135) (lf 13356032135)) (lf 7583703057) (lf 12544308434414017740820) (lf 14020074998952721350716)) (node (node (lf 5704425477) (lf 1925246) (lf 5704425477) (lf 5704425477)) (lf 103916399665309) (lf 53332555702301) (lf 3309867)) (node (lf 88521357582479) (lf 40136939708425) (lf 9445746397715736690848) (lf 3514795)) (node (lf 10920940892388331929636) (lf 6375989263) (lf 13577312605488510992464) (lf 86871887822876))) (node (node (node (lf 110512261111943) (lf 14227767363) (lf 110512261111943) (lf 110512261111943)) (lf 12550824083) (lf 12618104422856248672326) (lf 3318163)) (node (lf 117658348609670) (lf 680003) (lf 53332690034775) (lf 3375425)) (node (lf 88521357631633) (lf 119310502109321) (lf 129757741858980) (lf 3309935)) (node (lf 1433773) (lf 62128917192783) (lf 1007733) (lf 10940039198))))) (node (node (node (node (node (lf 548869) (lf 109961766567966) (lf 548869) (lf 548869)) (lf 1925295) (lf 53331750395921) (lf 974931)) (node (node (lf 756683911430455428) (lf 15033983072) (lf 756683911430455428) (lf 756683911430455428)) (lf 11363716799950764785684) (lf 12618104422856248672326) (lf 3457285)) (node (lf 2293768) (lf 1859779) (lf 53332690001951) (lf 3522881)) (node (lf 1335331) (lf 972891882211803272) (lf 15973761222) (lf 3457393))) (node (node (node (lf 1409359877) (lf 1597603) (lf 1409359877) (lf 1409359877)) (lf 1433647) (lf 132506252353741) (lf 958565)) (node (node (lf 44533509398537) (lf 131954818023496) (lf 44533509398537) (lf 44533509398537)) (lf 20804714546) (lf 123709622493385) (lf 3424537)) (node (lf 51131384569877) (lf 125907571875973) (lf 122610245099679) (lf 3244363)) (node (lf 125905692598437) (lf 5436448837) (lf 1925347) (lf 3441021))) (node (node (node (lf 2617368583) (lf 1032227) (lf 2617368583) (lf 2617368583)) (lf 1450033) (lf 14698586323) (lf 1007707)) (node (node (lf 10403111059) (lf 15033262176) (lf 10403111059) (lf 10403111059)) (lf 9224227824150620029082) (lf 9224371956933029675162) (lf 3309863)) (node (lf 121508719730829) (lf 113812943986823) (lf 123709890961617) (lf 3424599)) (node (lf 11342766215) (lf 15906480269) (lf 69826572574767) (lf 9664225296))) (node (node (node (lf 4899020807) (lf 109963242962996) (lf 4899020807) (lf 4899020807)) (lf 132503030833321) (lf 117112149942421) (lf 1720444884832075870)) (node (lf 117110136283283) (lf 103915929829532) (lf 6241755165) (lf 3424565)) (node (lf 122606218076303) (lf 12101424440460528091144) (lf 59930430971973) (lf 3424613)) (node (lf 101716705222823) (lf 16040730831) (lf 141303419363565) (lf 13087506460)))) (node (node (node (node (lf 9518817198302440767492) (lf 125354929586206) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7315267629) (lf 62128917192721) (lf 1007667)) (node (node (lf 1155085) (lf 1925187) (lf 1155085) (lf 1155085)) (lf 101716973740181) (lf 118211661586583) (lf 3358983)) (node (lf 87421711769747) (lf 55531042054213) (lf 52232909938719) (lf 3293509)) (node (lf 811043) (lf 745539) (lf 130857051930790) (lf 3359091))) (node (node (node (lf 10000343173) (lf 14228414548) (lf 10000343173) (lf 10000343173)) (lf 3154436111) (lf 132505178546321) (lf 7852564533)) (node (node (lf 97317584773257) (lf 125358553464916) (lf 97317584773257) (lf 97317584773257)) (lf 12416614568) (lf 1008925627905638600) (lf 3277083)) (node (lf 88521223397525) (lf 125908377182341) (lf 1843297) (lf 3359055)) (node (lf 99517413499013) (lf 6241755205) (lf 62129722662989) (lf 3359103))) (node (node (node (lf 10134560903) (lf 13087604776) (lf 10134560903) (lf 10134560903)) (lf 7583703087) (lf 14698569875) (lf 16846119099)) (node (node (lf 14161240211) (lf 15301697636) (lf 14161240211) (lf 14161240211)) (lf 4094124061) (lf 53332555816989) (lf 3457321)) (node (lf 8117414157133615939724) (lf 14430101703) (lf 123709622460577) (lf 3211615)) (node (lf 26940786663461) (lf 6376005711) (lf 16175194287) (lf 117657408552976))) (node (node (node (lf 2751602697) (lf 125356405981236) (lf 2751602697) (lf 2751602697)) (lf 1466419) (lf 990910679573217476) (lf 17248944352)) (node (lf 117110136283269) (lf 21475328048) (lf 123709890928845) (lf 3359031)) (node (lf 122608365592719) (lf 12101532530700077006856) (lf 107598678076773038304280612) (lf 3211625)) (node (lf 792726454291169416) (lf 16040845519) (lf 141303419347121) (lf 123155772080156)))) (node (node (node (node (lf 1597573) (lf 10604232734) (lf 1597573) (lf 1597573)) (lf 11879686309) (lf 132505178595529) (lf 111830139851395718072385586)) (node (node (lf 918828892453707908) (lf 1032259) (lf 918828892453707908) (lf 918828892453707908)) (lf 101716973625493) (lf 999917878962077846) (lf 3293455)) (node (lf 120407060603027) (lf 55531042021381) (lf 69825364353055) (lf 3375433)) (node (lf 1859747) (lf 1794253) (lf 62129453998121) (lf 3539315))) (node (node (node (lf 13221601413) (lf 15033720928) (lf 13221601413) (lf 13221601413)) (lf 11879702671) (lf 8855446076609906966672) (lf 974935)) (node (node (lf 7674638256168252850316) (lf 14228111444) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12685107379) (lf 14967087323) (lf 3359007)) (node (lf 121506572230797) (lf 8412670172895966150788) (lf 193520556818524) (lf 3375445)) (node (lf 8412490009117514285188) (lf 14027432133) (lf 7315693613) (lf 3506559))) (node (node (node (lf 13355835527) (lf 123156577386536) (lf 13355835527) (lf 13355835527)) (lf 3288670225) (lf 12544308438262509879364) (lf 1711434936395595836)) (node (node (lf 5704425491) (lf 16107044971) (lf 5704425491) (lf 5704425491)) (lf 499757) (lf 6510321749) (lf 3195179)) (node (lf 157232243359758) (lf 7896134315035445444742) (lf 8302034753247350751392) (lf 3440993)) (node (lf 57727112241161) (lf 7449731143) (lf 62129856946225) (lf 15771762704))) (node (node (node (lf 79791760605864921497911300) (lf 12080627764) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 417811) (lf 990910679573102740) (lf 3252619)) (node (lf 86871553228934) (lf 1597507) (lf 1008927827197329612) (lf 3506487)) (node (lf 8191210140627843104910) (lf 119311039013063) (lf 125909316706469) (lf 3211631)) (node (lf 385069) (lf 1712209) (lf 1153054011731607728) (lf 131951865233436)))) (node (node (node (node (lf 1335443) (lf 12080930868) (lf 1335443) (lf 1335443)) (lf 11611185293) (lf 132505178595473) (lf 1859795)) (node (node (lf 96217938927759) (lf 123158724870216) (lf 96217938927759) (lf 96217938927759)) (lf 846776247694688404) (lf 14564384981) (lf 3277077)) (node (lf 981886983952621714) (lf 125907840344261) (lf 123710025195679) (lf 3490121)) (node (lf 55528088969221) (lf 1925327) (lf 876643) (lf 3219847))) (node (node (node (lf 7231862348606289805445) (lf 1335403) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 16040452263) (lf 5704933395) (lf 1769656)) (node (node (lf 1812111379) (lf 15772336214) (lf 1812111379) (lf 1812111379)) (lf 12819325083) (lf 16846151899) (lf 3309861)) (node (lf 121508719763613) (lf 12027628456416746422278) (lf 141302345490653) (lf 3490133)) (node (lf 2751782919) (lf 14832738501) (lf 1080994218401956012) (lf 9663963152))) (node (node (node (lf 7305658333200028598407) (lf 131952670539816) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 91882494582086001678942224) (lf 12544308438262509764628) (lf 1711431637323710524)) (node (node (lf 5704687637) (lf 16107159664) (lf 5704687637) (lf 5704687637)) (lf 103915996946589) (lf 6510321693) (lf 3326251)) (node (lf 87421577519247) (lf 44535120453641) (lf 1859683) (lf 3539297)) (node (lf 10920940888539839889416) (lf 7449731087) (lf 13577312605488510992432) (lf 10940022812))) (node (node (node (lf 92918464454789) (lf 14228676692) (lf 92918464454789) (lf 92918464454789)) (lf 837768498751226002) (lf 1540282755446358086) (lf 3326211)) (node (lf 18790645768) (lf 811075) (lf 69825498701915) (lf 3408193)) (node (lf 123705863954589) (lf 972891882211819716) (lf 125909249589412) (lf 3342703)) (node (lf 1532077) (lf 62127843434513) (lf 958547) (lf 92369580261406))))) (node (node (node (node (node (lf 155655) (lf 116558836432926) (lf 155655) (lf 155655)) (lf 1053944579064430754) (lf 62128917192777) (lf 974899)) (node (node (lf 900812293645844612) (lf 15301640259) (lf 900812293645844612) (lf 900812293645844612)) (lf 11363716796102272647188) (lf 119311441748167) (lf 3482023)) (node (lf 18790645768) (lf 1613893) (lf 69825498701903) (lf 3547567)) (node (lf 303139) (lf 745549) (lf 15973761190) (lf 3482023))) (node (node (node (lf 4630585349) (lf 13422362659) (lf 4630585349) (lf 4630585349)) (lf 3288719399) (lf 123709085556881) (lf 958549)) (node (node (lf 10035389090457605734408) (lf 13422805064) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 170432221560870) (lf 15101272277) (lf 3473689)) (node (lf 51131384569869) (lf 125908377247941) (lf 122609976598687) (lf 3293515)) (node (lf 99517145063557) (lf 6241787981) (lf 2056427) (lf 3473789))) (node (node (node (lf 4765048839) (lf 1335422) (lf 4765048839) (lf 4765048839)) (lf 3288719401) (lf 14295916691) (lf 1007675)) (node (node (lf 12013723795) (lf 15772418144) (lf 12013723795) (lf 12013723795)) (lf 1548349) (lf 1810525) (lf 3375401)) (node (lf 6936696433977169445004) (lf 14430052551) (lf 141302345474265) (lf 3473751)) (node (lf 11745419399) (lf 8707854109071898083468) (lf 13503521126143666798638) (lf 13087408144))) (node (node (node (lf 40134925950983) (lf 116560312827956) (lf 40134925950983) (lf 40134925950983)) (lf 132503030833297) (lf 121510599237829) (lf 1720444884563640414)) (node (lf 99516339626117) (lf 12819316910) (lf 123709890978005) (lf 3473717)) (node (lf 105014031999119) (lf 99135754491495030974873608) (lf 59930430971941) (lf 3457381)) (node (lf 101716168335497) (lf 14966972615) (lf 141303419363537) (lf 109961632350236)))) (node (node (node (node (lf 1106053) (lf 10604077086) (lf 1106053) (lf 1106053)) (lf 4094009381) (lf 101553901283135817486237712) (lf 811091)) (node (node (lf 86321394720901) (lf 1597547) (lf 86321394720901) (lf 86321394720901)) (lf 103915996995749) (lf 999917878962176198) (lf 3383707)) (node (lf 102815008792731) (lf 46734143692805) (lf 69825364418639) (lf 3342661)) (node (lf 1351843) (lf 12175328519692063703106) (lf 62129454227529) (lf 3391859))) (node (node (node (lf 11074084997) (lf 14362001443) (lf 11074084997) (lf 11074084997)) (lf 7449468967) (lf 132506252353681) (lf 7852433461)) (node (node (lf 6493974569610265067656) (lf 14227955796) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 4094124083) (lf 1794139) (lf 3293467)) (node (lf 121506840682651) (lf 7822338331541218279556) (lf 53332690051153) (lf 3178833)) (node (lf 125906229502117) (lf 7315497029) (lf 7584194637) (lf 3383707))) (node (node (node (lf 11208302727) (lf 109962437656616) (lf 11208302727) (lf 11208302727)) (lf 3288703017) (lf 8043744303020015894674) (lf 138004414546106)) (node (node (lf 7748434236364146507923) (lf 15772450916) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4094074909) (lf 6241869909) (lf 3506473)) (node (lf 8117414155484147122316) (lf 118211393151111) (lf 141302345441441) (lf 3318163)) (node (lf 22542605918217) (lf 7449747535) (lf 16040714415) (lf 123154966773776))) (node (node (node (lf 4899086345) (lf 12080472116) (lf 4899086345) (lf 4899086345)) (lf 434227) (lf 990910679573217428) (lf 3162371)) (node (lf 810733704834072708) (lf 2621500) (lf 123709890928797) (lf 3408183)) (node (lf 7010483411371519295630) (lf 114912455614661) (lf 107598678058756990325784612) (lf 3228009)) (node (lf 828755251310133384) (lf 14966972559) (lf 1153054011731837136) (lf 125354795368476)))) (node (node (node (node (lf 1204359) (lf 11274616867) (lf 1204359) (lf 1204359)) (lf 12685025453) (lf 114912858284177) (lf 2056419)) (node (node (lf 9961593105863934074886) (lf 1597566) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 846777897163571364) (lf 999917328870719638) (lf 3326223)) (node (lf 120409073885339) (lf 97926090784102505085681668) (lf 105785658228184424664121374) (lf 3408201)) (node (lf 1351717) (lf 1925325) (lf 1621357445551554600) (lf 3252619))) (node (node (node (lf 11074183301) (lf 15301640227) (lf 11074183301) (lf 11074183301)) (lf 16040468655) (lf 1728595) (lf 17248755897)) (node (node (lf 7674638256168252850312) (lf 123159664394326) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12685107355) (lf 14832853203) (lf 3490079)) (node (lf 121508719730843) (lf 1630279) (lf 1585320401457348688) (lf 3391829)) (node (lf 1368103) (lf 14832771277) (lf 110016382146554406048989228) (lf 3539327))) (node (node (node (lf 11208417415) (lf 125355600674856) (lf 11208417415) (lf 11208417415)) (lf 7583703081) (lf 12544200348022960848916) (lf 1711434936395464764)) (node (node (lf 3557007381) (lf 16108052592) (lf 3557007381) (lf 3557007381)) (lf 499741) (lf 53332555767837) (lf 3244331)) (node (lf 157236471259162) (lf 1646665) (lf 9445746397716005191840) (lf 3473761)) (node (lf 57727649128457) (lf 5302181903) (lf 62129856716849) (lf 131951059927056))) (node (node (node (lf 92918464454791) (lf 13422362691) (lf 92918464454791) (lf 92918464454791)) (lf 12550840499) (lf 1761367) (lf 3260675)) (node (lf 117658348609682) (lf 565315) (lf 1008927827197264028) (lf 3522871)) (node (lf 8191210140627843072142) (lf 119310502125705) (lf 130307497435301) (lf 3244399)) (node (lf 483375) (lf 53331750412361) (lf 1153054011597390000) (lf 10470015004)))) (node (node (node (node (lf 1597587) (lf 548899) (lf 1597587) (lf 1597587)) (lf 15906218149) (lf 123709085556937) (lf 1859763)) (node (node (lf 113810124972175) (lf 125357748158536) (lf 113810124972175) (lf 113810124972175)) (lf 846777897163456660) (lf 123709622509769) (lf 3293461)) (node (lf 1286173) (lf 112713432342661) (lf 123710025162959) (lf 3539273)) (node (lf 88253503491431971867082756) (lf 1794243) (lf 1007723) (lf 3375485))) (node (node (node (lf 1105927) (lf 1925283) (lf 1105927) (lf 1105927)) (lf 16040583343) (lf 6107619411) (lf 17181638840)) (node (node (lf 10134659219) (lf 131955757547606) (lf 10134659219) (lf 10134659219)) (lf 16845889723) (lf 14967070875) (lf 3326245)) (node (lf 103914386137229) (lf 12027664488512300269574) (lf 141302345490649) (lf 3539285)) (node (lf 3154436103) (lf 15906480325) (lf 1067481769849749676) (lf 10939924496))) (node (node (node (lf 1122313) (lf 11275321384) (lf 1122313) (lf 1122313)) (lf 97318524493969) (lf 119311307530437) (lf 14093884496544902529118)) (node (lf 83418980840616371454885892) (lf 103916332548268) (lf 6241820749) (lf 3309873)) (node (lf 105014032031895) (lf 57729259986953) (lf 13060772240729089523746) (lf 3309923)) (node (lf 10920940892388331929608) (lf 100949364644900102929432590) (lf 13577312605488510795824) (lf 92369446043676))) (node (node (node (lf 110510650499205) (lf 14362001475) (lf 110510650499205) (lf 110510650499205)) (lf 1482805) (lf 1540295950055694418) (lf 3350935)) (node (lf 18790645768) (lf 1614019) (lf 53332690034719) (lf 3440961)) (node (lf 123705863954577) (lf 7969930299079227113608) (lf 16040878279) (lf 3375473)) (node (lf 1925293) (lf 53331750395977) (lf 958515) (lf 98966650126366))))) (node (node (node (node (node (lf 548871) (lf 117658348077086) (lf 548871) (lf 548871)) (lf 1417261) (lf 53331750363153) (lf 1007715)) (node (node (lf 900812294115631238) (lf 15302418532) (lf 900812294115631238) (lf 900812294115631238)) (lf 103916265447603) (lf 122610110881991) (lf 3514795)) (node (lf 1269787) (lf 46734412161093) (lf 69825498701855) (lf 3178821)) (node (lf 319523) (lf 647235) (lf 15168225446) (lf 3506545))) (node (node (node (lf 4630683653) (lf 13423108168) (lf 4630683653) (lf 4630683653)) (lf 3288719375) (lf 132506252353737) (lf 958517)) (node (node (lf 114908697043081) (lf 117661971955796) (lf 114908697043081) (lf 114908697043081)) (lf 20804714534) (lf 14564368585) (lf 3490073)) (node (lf 10478164998020038606868) (lf 117111747289221) (lf 1008928926708973774) (lf 3342667)) (node (lf 125906229469349) (lf 7315529805) (lf 1941613) (lf 3506557))) (node (node (node (lf 9666409167489381498887) (lf 98967321215016) (lf 9666409167489381498887) (lf 9666409167489381498887)) (lf 62125695688745) (lf 14698602707) (lf 8523833435)) (node (node (lf 14161207443) (lf 131956428636256) (lf 14161207443) (lf 14161207443)) (lf 4094124061) (lf 53332555817045) (lf 3408169)) (node (lf 8117288054694580748428) (lf 118210990497927) (lf 141302345474257) (lf 3490135)) (node (lf 783718705347707014) (lf 1695823) (lf 13503584176538449985582) (lf 109960827043856))) (node (node (node (lf 2751537157) (lf 117659824472116) (lf 2751537157) (lf 2751537157)) (lf 132503030800529) (lf 119311307415701) (lf 14093884496544902529118)) (node (lf 117108525670533) (lf 12819316894) (lf 123709890977949) (lf 3506485)) (node (lf 122606218043535) (lf 12101532526851584983048) (lf 59930162274341) (lf 3506533)) (node (lf 101716168319113) (lf 16040714439) (lf 141303419363505) (lf 116558702215196)))) (node (node (node (node (lf 1204357) (lf 15771877406) (lf 1204357) (lf 1204357)) (lf 7315234853) (lf 101553901350691461298487312) (lf 811059)) (node (node (lf 95118293082253) (lf 16107044931) (lf 95118293082253) (lf 95118293082253)) (lf 99517816152213) (lf 999917878962176150) (lf 3178761)) (node (lf 120407194837147) (lf 55530236715013) (lf 52232641437727) (lf 3227975)) (node (lf 1368227) (lf 1695949) (lf 62129454227497) (lf 3424627))) (node (node (node (lf 13221568645) (lf 14362632278) (lf 13221568645) (lf 13221568645)) (lf 11879702695) (lf 8265082710607389065360) (lf 8523800663)) (node (node (lf 7674566190327676371080) (lf 15772319828) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 4094124059) (lf 6376104027) (lf 3440925)) (node (lf 86322065875085) (lf 8412634141899923931268) (lf 1585320401457348688) (lf 3211601)) (node (lf 125906229436549) (lf 7315628109) (lf 7584194605) (lf 3408255))) (node (node (node (lf 13355786375) (lf 116559507521576) (lf 13355786375) (lf 13355786375)) (lf 3288702993) (lf 1744981) (lf 7315628093)) (node (node (lf 1220629) (lf 131956697071716) (lf 1220629) (lf 1220629)) (lf 499765) (lf 6241869853) (lf 3522857)) (node (lf 8117414157133615890572) (lf 13893165191) (lf 141302345375905) (lf 3375457)) (node (lf 26940786663433) (lf 5436465167) (lf 1080995317913600174) (lf 125353990062096))) (node (node (node (lf 40134926016521) (lf 15772057652) (lf 40134926016521) (lf 40134926016521)) (lf 3959857203) (lf 972894631594852500) (lf 3187075)) (node (lf 118208171532435) (lf 2621488) (lf 123709890863261) (lf 3424567)) (node (lf 8191075032088930599054) (lf 119310502125765) (lf 107598678076771388835266596) (lf 3309929)) (node (lf 828759099802173576) (lf 16040714383) (lf 1153054011731837104) (lf 10469859356)))) (node (node (node (node (lf 1335431) (lf 11275624488) (lf 1335431) (lf 1335431)) (lf 15906250925) (lf 132506252353743) (lf 2056403)) (node (node (lf 87420906365063) (lf 116561655005256) (lf 87420906365063) (lf 87420906365063)) (lf 846777897163571348) (lf 123709622509781) (lf 3457297)) (node (lf 102815008776339) (lf 97926681079912863791333380) (lf 105785658223678075989245982) (lf 3424585)) (node (lf 55528357437477) (lf 1695939) (lf 893035) (lf 3449251))) (node (node (node (lf 13221666949) (lf 15302156388) (lf 13221666949) (lf 13221666949)) (lf 12819226791) (lf 5839167571) (lf 2097368)) (node (node (lf 7674638256168252833928) (lf 125358687682646) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16845873339) (lf 16846135515) (lf 3522847)) (node (lf 88521223348365) (lf 47834058006599) (lf 193520556818512) (lf 3424597)) (node (lf 3154452519) (lf 15906513101) (lf 132507057823949) (lf 85771570872336))) (node (node (node (lf 13355901063) (lf 11275165736) (lf 13355901063) (lf 13355901063)) (lf 62125695639569) (lf 12544308438262509879316) (lf 1711434935858593852)) (node (node (lf 5704491029) (lf 1032299) (lf 5704491029) (lf 5704491029)) (lf 4094074909) (lf 6510321741) (lf 3260715)) (node (lf 157236471259150) (lf 57729259987013) (lf 9445746397716005126304) (lf 3490145)) (node (lf 10920688686960707141640) (lf 7449862223) (lf 62129722695729) (lf 9664708624))) (node (node (node (lf 110510650499207) (lf 13423370312) (lf 110510650499207) (lf 110510650499207)) (lf 12148170899) (lf 65427317907527) (lf 3293443)) (node (lf 117657878806662) (lf 581699) (lf 1826911) (lf 3350935)) (node (lf 8191210140077751713934) (lf 114912455598217) (lf 129757741859012) (lf 3285391)) (node (lf 10994736881380318609442) (lf 62127843434569) (lf 974965) (lf 10603487262)))) (node (node (node (node (lf 873787397950718084) (lf 1597475) (lf 873787397950718084) (lf 873787397950718084)) (lf 15906349229) (lf 132505178579145) (lf 1728691)) (node (node (lf 113811198713999) (lf 13422649416) (lf 113811198713999) (lf 113811198713999)) (lf 20804157478) (lf 15101272279) (lf 3375385)) (node (lf 51129237069845) (lf 125908377215173) (lf 123710025162911) (lf 3162443)) (node (lf 88255274414894044026257412) (lf 1053962173398220994) (lf 1941739) (lf 3391869))) (node (node (node (lf 2617319431) (lf 16107044899) (lf 2617319431) (lf 2617319431)) (lf 16040452239) (lf 5839151123) (lf 2056315)) (node (node (lf 10403094675) (lf 14362329174) (lf 10403094675) (lf 10403094675)) (lf 12550824091) (lf 14698569883) (lf 3211559)) (node (lf 121506572181645) (lf 118211393167559) (lf 141302345490641) (lf 3359063)) (node (lf 10846892702916925472774) (lf 13758931085) (lf 1957999) (lf 92368640737296))) (node (node (node (lf 1140924423) (lf 12080144436) (lf 1140924423) (lf 1140924423)) (lf 132503030849705) (lf 121510330785989) (lf 1720444884832141422)) (node (lf 99516339626131) (lf 103916332548252) (lf 51132995575837) (lf 3375413)) (node (lf 122606218076311) (lf 57729796874249) (lf 1876195) (lf 3375461)) (node (lf 10920940892388331913224) (lf 14027448519) (lf 13577312605488242360368) (lf 98966515908636))) (node (node (node (lf 110512261111941) (lf 14362894422) (lf 110512261111941) (lf 110512261111941)) (lf 11363464594523139899412) (lf 1540295949585891398) (lf 3416479)) (node (lf 2293780) (lf 1630403) (lf 53332690001999) (lf 3473729)) (node (lf 123705863938193) (lf 972888033719779464) (lf 15235342503) (lf 3408241)) (node (lf 1433763) (lf 62127843418185) (lf 1007735) (lf 10603749406))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a8c46ec7970ea5 0x3fc470c53311bf 0x6ac16d829c91c7 0x69414e41ab81ca) (w 0x190433048e581ca 0x11f2474c63111cf 0x182422948eb886e 0x1e8c39c88ed8ca2)) (q (w 0x1d8c3b286810d0a 0x16a4185858d0ae2 0x180c304866091df 0x5d402b83f091e3) (w 0x8c411a811b0a42 0x1e843b048f38402 0x11ea47bc77f11eb 0x1cfc23dc4810c06))) (q (q (w 0x1206081869f0d1a 0x18b447cc0db0505 0x1eb439f48fb84da 0x1baa47fc71311fb) (w 0x240e34f89018f5a 0x36c13680ff0546 0x241e28388e8920b 0x1d44484c7a10f3d)) (q (w 0xefc1dd814c9217 0x184033800a921b 0x244630e8584921f 0xe7c04980990161) (w 0x53c15a811a8127 0x23f434f4099828e 0x198430582a29227 0x1a1c3d886f3122b)))) (q (q (q (w 0x245e3a187470d02 0x2466302861108f9 0x11b401b80e1003d 0x9b4151491b88d6) (w 0x247e13c82e4923b 0x1eaa490c43708ad 0x19843ce89238f5a 0xa6c0f38296924b)) (q (w 0x42c06f8144924f 0x144448b847c9253 0x11ba496c4371257 0x1dfa497c0eb0642) (w 0xaa431d49319212 0x24d60d381ec9267 0x24de43184a710c9 0x1cfc49cc7ad0e65))) (q (q (w 0x1b8c3cb86ae9277 0x24f63d086fa8d5f 0x1d3a49fc79b0e41 0x250e3d589418f5a) (w 0x24ec22c49458a6e 0x1a343c58612928f 0x25263cb86e28f17 0x1cd24a5c9010dbd)) (q (w 0x253e3a8894d8f42 0x161a4a0c9410e7d 0x1d643ab4951868a 0x12424aac70112a7) (w 0x1e5c39b4957868a 0x256e28f848e92b3 0x11e44aec6090cb9 0x258634387b292bf))))) (q (q (q (q (w 0x124a4b1c31908d5 0x1eb437c4965868e 0x25a648086f892cf 0x25b6177896b8542) (w 0x11ca4b7c1a10409 0x9b413f49718632 0x25ce3d6877c84ff 0xe3436c874d0e49)) (q (w 0x9dc14b497583ee 0x7a4bcc0e312ef 0xf6c4af497b81c6 0x17ec22d43d587aa) (w 0x19f436d43db88aa 0x23c423c445583ee 0x257e4a188e88db7 0x13c41cf497d8a6a))) (q (q (w 0x2554177497f89d2 0xe024c1c5371303 0x1b824c2c37f0766 0x1d6437349878f42) (w 0x116414289898e76 0x1ce24c5c62d04da 0x11644c6c7650f0a 0x253c29c498f8ada)) (q (w 0x26461a38490929f 0xbbc4b3c9670f55 0x253e4a7845a9327 0x18e24cac7590e75) (w 0x191c33049978552 0x266e36c81f69333 0x197c4b9c9730f55 0x267e0e181ee933b)))) (q (q (q (w 0x268625983bb073d 0x268e22581130985 0x7a4d2c8f108f9 0x2262400c7f91002) (w 0xa9a4d3c34b0682 0x229437589a98c62 0x26ae14186df0d1a 0xa944d6c96905d9)) (q (w 0xb5445289af8c62 0x12dc3f2862104d6 0x11bc1dd839f09d2 0x26c645081b508da) (w 0x18ac13682cd1355 0x1f94431857b113a 0x39c01b80eb006a 0x26c406780bd003e))) (q (q (w 0x11040da818f091e 0xa0c4a487a29357 0x136c16b86551293 0x246a4d8c62701aa) (w 0x1904452491b92fe 0x1e8a4bfc26d1362 0x3ac4bd49b38f2e 0x11bc4bf886312f7)) (q (w 0x1f94259839f0776 0x63c45084411236 0x38c4bf8862936b 0x11b42358037003e) (w 0x26ac48d87e5136a 0x22841a988970882 0x15fc02c818f05fe 0x26ae37d82ec92ff)))))) (q (q (q (q (q (w 0xa0c4dac6e10cfe 0xe0c016829a936f 0xc6423983b505c2 0x110c222839f003e) (w 0x12dc31049b98c3e 0x7c1cf82771377 0x11bc23683210632 0x11ca4dcc97b1372)) (q (w 0x7c278831901ce 0x246c2218445073e 0xe7c2788970937b 0x17c433549718886) (w 0x22fa4e0c5bd137f 0x271632a89c38c82 0x11b24e3c24305e1 0x19324d0c46f1342))) (q (q (w 0x272610182010976 0x249632086311249 0x11bc19583271381 0xbfc077801f01d6) (w 0x1be417649cb8882 0x273e49e879e939b 0x1e8436349d185da 0x163c14081d90dc2)) (q (w 0x1bf24e9c19904aa 0x16ea4eac6c90f2e 0xc7c2bd49d7877a 0x276e325862093b3) (w 0x26e448d80e912e1 0xaa40e381f90402 0x25c6253863b031e 0x123c01b80bd003d)))) (q (q (q (w 0x12dc25d846b08da 0x24fc3b949b98882 0x246a4eec5c5071a 0x63c17f83530882) (w 0xaac31d49df80b2 0x1b6a4f1c1c913c3 0x1a0434387b10e8e 0x140415086ef0de6)) (q (w 0x1e5c3a146db8c66 0x198423c87b113cb 0x140436d860b0c22 0x1e5c38b46db8c62) (w 0xda44f4c75313cf 0x1e5c37749eb8a6e 0xa844f6c7b10ddf 0x1e5433849ef8cc2))) (q (q (w 0x27ce00586d513e3 0x15dc2bd821d0b75 0x85c10e81f093eb 0xcd436d49f78b76) (w 0x1e5c36449f9836a 0x27f6262847093f7 0xe3400589f10e45 0x27fe485865493e3)) (q (w 0xa924b7c96f0531 0x27d2500c68d0dd6 0x9b41404a038656 0x281e3ca8722940b) (w 0x11e2504c2c50ca5 0x1c52505c62f0a02 0xd84506c7350f42 0x25b6318896c941f))))) (q (q (q (q (w 0xa82508c2750409 0xb1414b4a138c62 0x285e13682a0942b 0x6642b64a198c62) (w 0x28764a186609437 0xb9250fc5070a6e 0x28860ba816f0576 0x33233dc67d0cf5)) (q (w 0x17ac4eb467d84ee 0x15e40f8857b042e 0xa824ebc2a9034e 0x28962298a238c22) (w 0x114c513c60d0ad1 0x28a633f87350ec2 0x164515c18f038d 0x28be3ac8746945b))) (q (q (w 0x37c4bb4a318de6 0x28ce472801f12ef 0x28d62c7819903b1 0x18bc51bc91708f1) (w 0x8bc0e34a39886e 0x1a043d886609477 0x190432a47438e86 0x19444858538947b)) (q (w 0x6642c8856c9217 0x29063ce8654947f 0x23ea4aac95505d9 0x1a1c521c6e7059e) (w 0x1e8c3284a458e76 0x115c523c7370d02 0x292e4e886549493 0x9b4526c2cf136d)))) (q (q (q (w 0x293e312886b01b6 0x9b422b86030541 0x1e7434686eb01b6 0x29463d186810e6e) (w 0x218c529c4050a71 0x1d445288867068a 0x293a528c79f0cfe 0x19442d385a90af2)) (q (w 0x293e269862514a2 0x17b24ffc9ff0a65 0x18da528c5f3042e 0x5e405a4a558936) (w 0x296612a82ee94af 0x29462f68a510b79 0x296e11781e3038d 0x26ba52ec9cf0ca5))) (q (q (w 0x219c52fc26d059e 0x6d40c781c70552 0x1b3412a81dc94c3 0x10141b4871b0d0e) (w 0x29960388a638b26 0x7042f98851117a 0x22641ef8a61045e 0x22fc45384a706a6)) (q (w 0x1640da833505fe 0xa92530c6370b02 0x9b423d8a319462 0x29a6344871c94cf) (w 0x2982535c5af0ca5 0x28ec2f949f993f2 0x29b63ac871a9477 0x28ec46d4a6f8d9a))))))) (q (q (q (q (q (q (w 0x22941ef807114c6 0x217445984a706a6 0x63c19a82ff13f2 0x18dc2c08059036a) (w 0x28ee2e9865293f3 0x3543eb8a570fe9 0x1a7c08180ff00da 0xf7c37588130d1a)) (q (w 0x2294152850307d2 0x18cc1368a6706a6 0x1b6c4598873094e 0x27e415481e303ca) (w 0x6d419a82ff14c2 0x21924fcc63700b2 0x295e0da82a914be 0x188416a826b135d))) (q (q (w 0x5dc0bc84c10fce 0xe7c217880502ea 0x17bc1f983b7143e 0x8dc11786310be6) (w 0x63c29581c70472 0x10be32088af036a 0x414354c6890d51 0x298c21788b0943f)) (q (w 0x1640da833505fe 0x213c038857f0b02 0x1224459889714ae 0xd2c52a8485090e) (w 0x18e431b89f9068a 0x16a42f78870885f 0xc2c22944878b4e 0x295e06b87de93f3)))) (q (q (q (w 0x1d44530c3f30a71 0x1e7c438867f0be6 0x1b6c527c651149e 0x78c43984870c82) (w 0xcd431c82a903c2 0x18942bf8581036a 0x169c527448789a6 0x7840f185790db6)) (q (w 0x21cc43586410c72 0x15fc2c081b5066a 0x78e24384d30c4a 0xf6c243c9590f45) (w 0x15ec2d383050ca2 0x115a527c6250af2 0x1e8c39d86550c12 0x1b8c37386810d0e))) (q (q (w 0x189416788fb14cf 0x29ce06d84d314e3 0x2a0f1c99703c6 0x299a53ac6730ce2) (w 0x293c4684a678c4a 0x9fc30581950332 0x18941678a670506 0x1cdc22b427f89a6)) (q (w 0xa0c3d186110d02 0x293e3128a670caa 0x299e1ed8a0d06c5 0x78c2bf827f10b9) (w 0x22da13fc42f01b6 0x29de2d385a90aee 0x293a470c8e10209 0x10bc06d84d3059e))))) (q (q (q (q (w 0x33213fc27f0c82 0x188400f864d0982 0x8041448293035e 0x71c1558a4f8406) (w 0x16f253cc639031e 0x17be2f785f3076e 0x299642a8a65119d 0x17ba53dc59106cd)) (q (w 0x71c53281f9045e 0x29960da818f119a 0x216c20285a91215 0x71c0fc822f0bde) (w 0x63c42c885d0c82 0x114c3018a229217 0x1a3433f86eb0e6a 0xd9c389871514fb))) (q (q (w 0xc2c48580710b22 0x134c31281b514ca 0x169c53c85789217 0x23b2532c6410ca2) (w 0x15e42bd85a7060a 0x299443981c7149e 0x18940c787350f3e 0xfcc2f94a7f89a6)) (q (w 0xc141de83630b76 0x80c11785790af6 0xbfc0e38a7903f2 0x1c402c818f066a) (w 0x122453f867f0e2a 0x113c31b84ab090a 0xd5419a890b0a56 0x15fc21781e304fe)))) (q (q (q (w 0x29e617f80590b02 0x1bb453c89a910b9 0x12142448a7f0cfe 0x14ac17f86370956) (w 0xd54227857f036a 0x10bc0f1827f1216 0x18e419a80590b02 0x29e62808a389217)) (q (w 0xcd4431834510ce 0x29de53b88bc9503 0xcd4255836f0db6 0x228a541c44f0a56) (w 0xd14542c89d0b52 0x18dc2bf81b51506 0x7e4101822f0bde 0x10bc0f1890b038e))) (q (q (w 0x2a0e2c08059031e 0x2a1e4268a591145 0x22f436d8a5910a1 0x2a1c1a285330a02) (w 0x1e7c33f86fb0ea2 0x8bc2f78a830ca2 0x19040e381f90406 0x1640da818f066a)) (q (w 0x242c26986250b02 0xa92541c42f03c6 0x1bcc3288a898c16 0x16a434686870f3a) (w 0x11fc46d873f0e8e 0x8bc21b86330bde 0xd140e388bf03f2 0x2a0c46c88d1114a)))))) (q (q (q (q (q (w 0x1640da818f066a 0x242c26986250b02 0x40a541c42f03c6 0x1a7c3eb8a8b80d6) (w 0x1cfc1e1868d0162 0x18cc2f9847f0b76 0x7e411c822f086e 0xdcc0e388bf0aee)) (q (w 0x22941a2836f06ea 0x63c19a885d11b2 0x18dc2bf858100b2 0x14042838806951b) (w 0x31c065853302ee 0x193433f86210ea2 0x7c1c9879f0a4e 0xa240d785bb0ca2))) (q (q (w 0x15dc2bd85f30b4e 0x12ac1a0836f06e6 0x1894227852b05fe 0x2892063c64109a6) (w 0x1a0437683050e6e 0x18c43d1867f0af6 0x12145328a7f149e 0x8dc11780c70912)) (q (w 0x7e410082030472 0x2a0c5468a81038e 0x9fc48586370c72 0x10bc31284d303c6) (w 0x1640da818f05fe 0x40a063c57f0b02 0x1e7c33f81778d42 0x9fe22389da83c7)))) (q (q (q (w 0x21aa293c07114f5 0x2982485c8630616 0x169c34085f10ea6 0x78c1b386510e2e) (w 0x189419a80710b22 0x169c2f841e389a6 0x1944527c3f3144b 0x1d443d18a618a72)) (q (w 0x1cd439b867f0d02 0x298239bc4d30c4a 0x134c312874f0f3a 0x29961d6865094c3) (w 0x26a250ac0cf1429 0x90c1774a7b836a 0x298637c8a6114ff 0x1a3453dc6eb14f5))) (q (q (w 0x1904295866b14c2 0x23743644a818b02 0x1a2436748dd8a72 0x1bd634486f49507) (w 0x90c546c6fb05dd 0x27a41b14a8f8cfe 0x9dc00f4a918a72 0x2a5614b88e51527)) (q (w 0x31a54bc1c10409 0x164c1b44a819502 0x2a6e0388a99880a 0x2a7606d826d0509) (w 0x2272344c6890dd1 0x7da374c313061a 0xef419649f393e6 0x275c2bc857b005e))))) (q (q (q (q (w 0x8040e34a9f834e 0x9dc1c986210c9a 0xe400f832d0892 0x63c17f85770af2) (w 0x27a429c4aa180b2 0x237646e81d69547 0x298c3ea8253080e 0x102c46e4a6380e2)) (q (w 0x228c3e3825500d6 0xe54550440b94c6 0x15e401c81a7065a 0x40a46ec2ff0aee) (w 0x229442e8a6380e2 0x19443cf867f0d42 0x112413b86210c7e 0x63c17f81af003e))) (q (q (w 0x2a42550c5a700b2 0x1c43eb8a91880e 0x17a4452885d0162 0x7e411c822f0b76) (w 0xcb40178033038e 0x2a842bd8305077a 0xbfc46e859f153e 0x237602c818f066a)) (q (w 0x21ca538c0db14e1 0x15fc54088dd14e6 0x134c3128345089e 0x283c22d48dd818e) (w 0x23442c684050616 0xd82507c8a511b6 0x1b540fb4a9f880a 0x2a9624384569543)))) (q (q (q (w 0x189430586111491 0xd1419a8a0e954f 0x15a2507c4d30c4a 0x1cdc2d38aa98c0e) (w 0xd7c42e82670be2 0x1a843b2810500e2 0x101c33f86850fae 0x253c39a873907e6)) (q (w 0x2294468830b08b6 0x18941a28581141e 0x1644467445b89a6 0x1c8e391838c8d0b) (w 0x116e46e8a8108b5 0x253e16d82d90409 0x2a4a507c2a9152a 0x2a4e14e8297034a))) (q (q (w 0x1fd254ac9cf0cb5 0x25ba555c8d9129e 0x18662d28619056e 0x7041548aab1525) (w 0x25be02c818f05fe 0x1e7c22986090ca9 0x1e0a555c67f0e6a 0x17843aa87838f0a)) (q (w 0x8bc0f14aad8a72 0x19442d488db038e 0x1cd43cf84530c12 0x1c41b387150cfe) (w 0x234442e830b0b22 0x63c19a896f114a 0x18941a2858100b2 0x21cc06b80cf09a6)))))))) (q (q (q (q (q (q (q (w 0x2374539845b1502 0xc2c2c6836083c7 0x237608784c288b7 0x25be37087a10d41) (w 0x23d438a4a81820a 0x28d612a8a34955f 0x1b1a558c0d70fe5 0xb40424ab391ea)) (q (w 0x86610c8296956b 0x8124a5c94b0541 0x1e1438c41ab8356 0x295a55bc6a50e33) (w 0x32413d4a5781b6 0x9ee55b81048193 0xa8455cc60b0cc1 0x2aee34686eb0f56))) (q (q (w 0xbba55ec26b0535 0x1b43df4abf8dfa 0x35c5334ac180e2 0x1a3434f810294cf) (w 0x2b1648181029587 0x1164563c94d0d41 0x19b40054ac9820a 0xaa4519466d8cde)) (q (w 0x1a1c37982a68cdf 0x18cc343c47f0e8e 0x1d1e21b81b5066a 0x1a94519c7850d95) (w 0x3fc489847e9597 0x11fa566c4370c66 0x18cc1368a319462 0x2b4656380fe959f)))) (q (q (q (w 0x112c3104ad388ae 0xa844808a6095ab 0x14ac45f866b0c62 0x1cd454785f094c3) (w 0x2a9c22b85a714ee 0xdcc4e18a610c22 0xaa431d84ab06de 0x15fc2c081b50a56)) (q (w 0x219c2698625089e 0x78c063874714e6 0x22f437d8a5886df 0x115c39a87370cfe) (w 0x134c312860b0c22 0xdcc4e18a6086e7 0xdbc0e38851045e 0x160402c81b5031e))) (q (q (w 0xdbe0f180c70e8e 0x71a1b9c2d50ca9 0x114a39bc18f141e 0x18944e249c3860a) (w 0x10e44e149c58f3e 0xe9c2f8838d14ee 0x22e443e86250b4e 0x17fc54449c387e6)) (q (w 0x14e41ec89c30ca2 0x1bac3a980470a66 0x1a8c34686810d16 0x243c00581030d3e) (w 0x19cc33c86710e4a 0xb240fb86d50db2 0x1cd43cf89c505a6 0x20b443e84d30c4a))))) (q (q (q (q (w 0x243c08140479172 0x7dc36a86730ce2 0x1bec17682d30592 0x2144023867f0d42) (w 0x1cdc111822f0382 0x34c06c80d70fd2 0x29cc433836f019e 0x21f441688b91176)) (q (w 0x6d419a82ff0e8e 0x78c2bf858100b2 0x78e3cb86a2808f 0xf6607f836f8dfa) (w 0x19ce43386db10e5 0x2b3233cc633054d 0x63c52d467f81ae 0x1b6621b8a0a8d17))) (q (q (w 0xa7a39ac93d0e69 0x11fa14fc2a70c0a 0x129c1a942a78c66 0x48e09185328e8f) (w 0x40a3cfc441091d 0x1a8c07f493d9226 0xd044b849c38d02 0x25c62bf805905fe)) (q (w 0x7a4e2c4a70c75 0x187c13b8471005e 0x68410a829903e2 0x7a507c97b1526) (w 0xa6431081a5088a 0x13d45078a1112f6 0xe3c1cc839b0e6e 0x186424d84a706a6)))) (q (q (q (w 0x7041548a930c76 0x63c02c897b0afe 0x1d0c23d461985fe 0xcd442e86410a02) (w 0x18ec24d88510c66 0x11fa39bc52b0c32 0x1b6c42e47439446 0x2172507c33510a2)) (q (w 0x12dc310826b135e 0x1f741dd82d5073e 0x110448d846d08de 0x6d40c782ff0696) (w 0x283c42c857f00b2 0x6d406387370c6a 0xbfc0c7805912f6 0x193239bc52b0c32))) (q (q (w 0x16417f83530732 0x283e195857a90b3 0x16f42f8866b085d 0x1884222801f141e) (w 0x1604143829110b2 0x14ac0c780470afe 0xe3c117820103f2 0x25c417f835307be)) (q (w 0x2702143c0590406 0x216613b801f141e 0xe3c4bd852b0532 0x18e417f835307be) (w 0x27060d789c09423 0x18842228a23803e 0xbfc1a983df071e 0xa1c508828d0c72)))))) (q (q (q (q (q (w 0x7e4101822f12e2 0x1642c0857f0a56 0x184423f4287831e 0x1bac39f87429423) (w 0x1934143473f8c66 0xbfc1a983990402 0xa1e02c820312e2 0x126c220891b05c1)) (q (w 0x63c17f82870696 0x80c10081f900b2 0x14e41f989ca850f 0x1a0413b875301e6) (w 0x40c25b86a30c42 0x1c426283bb073e 0x25fc236846f091e 0x295424d84411342))) (q (q (w 0x15fc2c0852b0696 0x63c02c897b008e 0x8bc0fc873705fe 0x10ba170c20312e2) (w 0x7a217c0470c6a 0x111414d86818072 0x25ec23684730c3e 0x9dc34084708d47)) (q (w 0x10bc14b829d0c3e 0x63c02c897b0d46 0x288a340c28705fe 0x18e414b829d04ee) (w 0x216614488589237 0x102c05a81390161 0x111423785750be2 0x2ad44e0801f0366)))) (q (q (q (w 0x18dc42c829b032a 0x131427a891b085e 0x16040da83350d02 0x18640c7897b0afe) (w 0x8e40fc87370a56 0xe641c78287045e 0xbfc170835307be 0x4e602c820312e2)) (q (w 0xbc4143c36f0205 0x186409c81c685c3 0x4e602c818f0a56 0x292a205c68d0e7d) (w 0x10be32089af0bfa 0xb5426d81b51166 0x19ba2bac0470272 0x18660c781c1129e))) (q (q (w 0x1c4337cac314f5 0x1b6c4538345112e 0x213c0da83351166 0x22bc2ba87e70c32) (w 0x4e402382ff00b2 0x15d637c82ee8273 0x22ca340c2cf0ca5 0x4e443281b514be)) (q (w 0x6d452f4047808e 0x216608581488e6f 0xbfc1a984a71379 0x195248dc059031e) (w 0x126c4ef497f8c16 0x236448dc91b068a 0x26f61218a249343 0x1be43ce82f10ca6))))) (q (q (q (q (w 0x2b3c304873f0d1a 0xf7c1a588bf0cd6 0x6d429583351342 0x189c39b80470b02) (w 0x1cdc3fa468d859e 0x17fc4a5468d8d1a 0x1a3406a89b10506 0x9b40da8627059e)) (q (w 0x11ec4a085368d1b 0x252e55b81028e6f 0x268640180710ff5 0xcd40da868d0ce5) (w 0x31e063834b0272 0xbfc31b8a550e8d 0x33c50f875a8ce7 0x10bc43947478a66))) (q (q (w 0x1f7c26d81b505aa 0x4e4346886f1236 0x16402380c70ce6 0x31e2808872808f) (w 0x4e63ac87670ae1 0x1b12339c63113dd 0x522346c6eb0f5a 0x18cc51846eb821e)) (q (w 0x270605f816e9363 0x19424e5c9b50501 0xafc31049df8b52 0x24fc3a542c18582) (w 0xb7228bc517071a 0x1c0417842b5856a 0x14e43abc7570eb2 0x27be12982f0927f)))) (q (q (q (w 0x1b2c32987850f49 0x189c4e98a350c16 0x277a365c5a9059e 0x7ec17149d38f4e) (w 0x25cc2ed42df85be 0x91e2e182470cba 0xb8e317850111cd 0xbba4b9c437159d)) (q (w 0x25a414f47358e6a 0x12a431b4a2385de 0x28c624f8636944b 0x129445f89731165) (w 0xcd431b8973893e 0x9542c981dc946b 0x17cc3d688db0d8a 0x22fc1a983df0e7e))) (q (q (w 0x18dc1178071093e 0x21cc4cb81c710ba 0xbfc19a818f146a 0x1644648a25114a) (w 0x16062c08047036a 0xd4c182838f13e9 0xbfc19a849f06ce 0x1d6438d89e1146b)) (q (w 0x1c42c981dd0d9a 0x9f446c8059114a 0x217436588d104aa 0x2782365c1b511b6) (w 0x15fc3658a5b8952 0x11c464827d0cd2 0x15e446846cb8b02 0x22fa52fc5a70b52))))))) (q (q (q (q (q (q (w 0x11b41a58435159e 0x22cc3fa84ed1236 0xa0c47d80cf01aa 0x189c46c8335036a) (w 0x9b402388c9059e 0x194c2ff8a169237 0x1e843cb86ed0f46 0x297c48d86e10dc6)) (q (w 0x15fc0da863b03c2 0xb3c313866911b6 0x1b2c2c080471192 0x232419a81b512e6) (w 0xef42bc46cb808e 0x29bc1b346e18af6 0x1b8e038830b03ba 0xd1445f84371361))) (q (q (w 0x246e19a86e3114a 0x13142b4830508e5 0x1d84329865b0c0e 0x1b1c3cb87a10f46) (w 0x229403881dd0d92 0x63c0da897112f6 0x95446c805905fe 0x236c2c785a90c46)) (q (w 0x160402388c90cd2 0x21cc31d82a910ba 0x102c3ce47618d96 0x182c1a28653117e) (w 0x22cc371891b114a 0x95419a81b50ec2 0x236c2c785a90c46 0x160402388c90cd2)))) (q (q (q (w 0x21cc31d82a910ba 0x102c36247618d96 0xd1448788bf03ba 0x1b8c48d88a504e6) (w 0x102e4498843066a 0x102c45984ed0d45 0x1fd436a87950ce2 0xb2416982d503ee)) (q (w 0x6d42c78761058a 0x88c42188d705fe 0x95402c818f038e 0x21cc31d82a910ba) (w 0x232433488db0d96 0x1fd2205c581008e 0xb54351876189da 0x1e5c37e82f1058a))) (q (q (w 0x1c42c981dd0d92 0x63c0da8971114a 0x95446c805905fe 0x21cc31d82a910ba) (w 0x232433488db0d96 0xbc2351c581008e 0x77436487970dfa 0x246e46d825500e2)) (q (w 0x1cfc3d686f905e1 0x25c619a8345117e 0x25c445285931235 0x176a48dc8db04aa) (w 0xfdc2bb85c70b4e 0x1c6c1b38369060a 0x1b343cb87590f02 0x1c42c981dd0d92))))) (q (q (q (q (w 0x40406c819e8b8f 0x243c34f86c503ae 0x26c439f82730f5a 0x22941a288bf086e) (w 0x1ae43b986710b8e 0x1b543cc879b0f2a 0xb4c0fb86d10da6 0x1a8c459891b0592)) (q (w 0x88c12a840b11a2 0x18ec15481c710ba 0x16419a818f036a 0x224c42188d70afe) (w 0x21cc2c0866911b6 0x102e02388c90d96 0x23443678a691469 0x1c42c986e303ba))) (q (q (w 0x236c46c833504aa 0x12a445284a51166 0x186433f87f48b8f 0x22fc45985c710ba) (w 0x21cc205849f094a 0xbfc19a81b50d96 0x19a446c857f00b2 0x102e2c080471192)) (q (w 0xc2c32d848708a5 0xf661ec82f08aff 0x18ea2c0c2d505e1 0x1eb43af45c78956) (w 0x19c628886608c33 0x18ea351c60f0ad5 0x2b144d446c98936 0x1b3e03881dc8d97)))) (q (q (q (w 0x26742ed46d18b26 0x1b8e24688668dab 0x1c6e06b84e11241 0x239a30cc6190f55) (w 0x18e239fc6a712c2 0x157c2c3490f8cd2 0x2586506836a9237 0x12324b8c9b30ec5)) (q (w 0x146424649738a3a 0x1124248497b888e 0x1c403587c6933b 0x1c6e312871a8f8f) (w 0x18ea4d9c62908b1 0x2a9432a4a0d8952 0x18943208a1789c2 0x65414e4a3581ae))) (q (q (w 0x29861f385ce94bf 0x18ea534c8ff06cd 0x1e5c3c04a6f893e 0x29ee3be85de94ef) (w 0x1d8a544c51111d1 0x26342b447638f2e 0x1eae49c87aa931b 0xd5421b890b08b1)) (q (w 0x2a3e2d486529273 0x4e62d481390e75 0x19662b889710cb1 0x1c5a39dc7850ec9) (w 0x33c52f471794ee 0xcd42c34765858a 0x4341614a5f836a 0x8dc02a81c694ef)))))) (q (q (q (q (q (w 0x24b6319892c838f 0x1782549c04f0b0d 0x114a498c6511262 0x187414a4a47948e) (w 0x2b0e30e8298954b 0x24c233dc67b0015 0x13843fa49318c82 0x2b660d7829895af)) (q (w 0xa6256dc3490701 0x94c3ea42198432 0x1c143814add84aa 0x2b7e20485e08e07) (w 0x28d2495c62f1255 0x5407a4ae1886e 0x4e422c40f581f2 0x4e62af858281f3))) (q (q (w 0x19c235bc7050d6d 0x18542c546718c82 0x2b9616a87e495c7 0xc5c1c68a070e11) (w 0x19c64c986708e13 0xc6018821b0365 0xc20e3c18f038d 0x16943264031831a)) (q (w 0xd4e17f83528437 0xcca226c3010899 0xbf4196433385fa 0xcbe17e832e865b) (w 0x173a198c2fd0661 0x167c2dd45a58b42 0x16f62cf85bc8b77 0x6c20d9c18d0365)))) (q (q (q (w 0xafc06441b1831a 0x173e2d08a608193 0x6fa2dac5970b69 0xbd418b41bf830e) (w 0xcf617b833c862f 0x67219dc2f70675 0xbd418a419d830a 0x17162cc85c4862b)) (q (w 0x67a2aec59b0ab9 0x1e44cf419f830a 0x264e3168a9c8c9b 0x18ea503c6310cc1) (w 0x18ac51f4a618942 0x245e3188916947f 0x23ba4fbc59f13ed 0x14341ea48ef8c46))) (q (q (w 0x26e61ce89b887ab 0x1962524c6251491 0x18bc33846598c46 0x23ce11988f28ce3) (w 0x2a049c0190125 0x19d400546778cee 0xa634180288017 0x7da33ac6d303ed)) (q (w 0x1c7c1c641f78dae 0x1b4e390838c8d07 0xe3236bc7250719 0x1ca41d8438d8e4e) (w 0xf7639583dc8763 0x184a2aec75d0ab9 0x1e3c309471f8f1a 0x1c963c986128e43))))) (q (q (q (q (w 0x1aca309c7910c25 0x1eb41ee46b38f5a 0x1c7e3d0871e87bb 0xa234bc7850d2d) (w 0x1e5c39040298f0a 0x1a9e3ac86a68e43 0x1ac235ac7590d69 0x1e6434146b18e0a)) (q (w 0x19d63cd86748d07 0x1a62369c79b0da5 0x1e5436046998f2a 0x1c163ca870e8d83) (w 0x2a387c7950ed9 0x1ddc0fb400b8eee 0x1a4e3a6869283ef 0x1ab234ec74d0d39))) (q (q (w 0x1d3438546ad8e9a 0x1c9e3a687308e17 0x1b5a33bc74d0ced 0x1bdc34a46d78e9a) (w 0x1af637b86bc8d2b 0x7a1cbc397003d 0xbf400f43018602 0x1bde40f801e85fb)) (q (w 0x7a394c88d003d 0xbfc00f42f385e6 0xc0e181801e85ff 0x7a1c8c391003d) (w 0x212c00f439d873a 0x1cc6443801e8e57 0x7a3a6c877003d 0x225400f475990f6)))) (q (q (q (w 0x1db6448801e8ebb 0x7a3bbc87f003d 0x218400f47859106 0x1e3e3e2801e8f1b) (w 0xe7a00fc7e3003d 0x208c1cf401d803a 0x4e009839e8f23 0x1e4200cc019073d)) (q (w 0x644064439f907a 0x60e0c186f68193 0xbca37bc83b0e51 0x64c18142f39042) (w 0x15760c5855c8607 0x1cc2394c8170e55 0x209c3a6472b906e 0x1d3641587588e63))) (q (q (w 0x1db23acc8450eb9 0x20bc3bb475d9082 0x1dde41987848edb 0x1e3a3c2c81b0f19) (w 0x1f6c00f478d8f7a 0xf5631783d4803f 0x24a3c7c01511e5 0x23d42b54093801a)) (q (w 0x1d8c35182808f23 0x194c3d487a30d12 0x189c0cc858f0b52 0x1e563118a8e8f27) (w 0x1ed43cbc6f50545 0x69c13b82988f33 0x9642d48ade8f37 0x82c1d689748f43))))))))) (q (q (q (q (q (q (q (q (w 0x1eb62b5856d0b2e 0x1ef6287850b0dad 0x1f16468830b1149 0x1f7a3edc1a50531) (w 0x23aa3f1c2cf05aa 0x1cec2b54817922e 0x1e4c14086070dca 0x16a40cc862b0b1e)) (q (w 0xa523c9c7930c16 0x1c1c18a481f806a 0x15ac2b486830336 0x134c26b840507f2) (w 0x196c2f086070c86 0x23d448487830f2a 0x163c17886fb0dfe 0x208e12a85a90c46))) (q (q (w 0x24242b586070ca1 0x27c2413c62311ea 0xa8a415c43b0872 0x35c1ed46a38d46) (w 0x20f6202836a9077 0x414425cac707b5 0x21de26a80d710c3 0x77a43dcaa306d5)) (q (w 0x2ab43ad85671506 0x1c412a8a5310f6 0x6d40ec487f880a 0x221e27d89989107) (w 0x22361fc84010719 0xa7a448c0df0e99 0x13f42994895839e 0x266612a82f091e7)))) (q (q (q (w 0x2a3e0c3818503b1 0x2a7622480ef0199 0x2a8e06f810b04ee 0x19ea56fc0d301fd) (w 0x40c573c06700c2 0x14141c64ae995be 0x223429c853709a2 0x14ca576cae915d7)) (q (w 0x13ec4438aef9286 0x17041c64af1898e 0x1e0c2f085df0b56 0x2ba4576888d0eaa) (w 0x115413882a295e7 0x77c0ee8197036e 0x2bde13982a295eb 0x2b9e57b8ae715e9))) (q (q (w 0x24043a98aeb1466 0x2bcc34f86a503c6 0x2bd6263845295d7 0x2be626384fb0a65) (w 0x115a263c4c711e5 0x1d3c4a6892311e2 0xa8a478c5330ea2 0x78c57948f38c22)) (q (w 0x1a6a579caf10dfa 0x1aa4081400b8016 0x2bf638182ee95f7 0xbca57fc5070cc9) (w 0x2b9a580c0e301d6 0x2452581c6f51506 0x2c16318848d09ee 0x11b2583c71706d5))))) (q (q (q (q (w 0x159c2f04b0981d6 0x1c4202836b03be 0x2c3604680b69617 0x2c3e038830b06d5) (w 0x236400980190eb1 0x2c4e20085389623 0x1f9258ac0610205 0xd142464b17868a)) (q (w 0x40a58cc4410932 0x3c44b24895912a 0x2c6e0e7810292cb 0x55258ec9230d3d) (w 0x248c48a4b1f8d6e 0x22142d48568922b 0x14e2590c2f505f6 0x16743294b2389a6))) (q (q (w 0x19043ca4b258b2e 0x1942594c8ab164f 0x12642364b2b8b3a 0x3c44c84b2d81d2) (w 0x2cc63228654965f 0x8a432f42cb8596 0xbe417a84529667 0x2cde3548b14966b)) (q (w 0x1cb259cc0270ae1 0x1cb620686838d06 0x2cee2208499091d 0x2cf617b82f50a4d) (w 0xa7a59fc5c50cbd 0x165c5954225844a 0x61c0c281da9657 0x2d0e104865a9683)))) (q (q (q (w 0x2d162d883111451 0x1942598c2c91661 0x2d1e2d883a31552 0x412005c00b01b9) (w 0xc525a4c06701b2 0x2c386810500e2 0xe8c18a470d8cf6 0x2ce60cd8b38862b)) (q (w 0x2d2e2ce85990cb9 0x15a2113c22702ad 0xd142c14b4d875e 0x14dc1e6865c969f) (w 0x11045964b518a0a 0x2d4e5548652965b 0xbf25aac3cf0a6d 0x2cb43ec4b578072))) (q (q (w 0xbb25acc803100a 0x643954b5b8592 0x2d0a5aec013003a 0x19c0ef4b438416) (w 0x12644ab4b5f8336 0x2cb44524b618882 0x77a596c7f51166 0x11c25b1c1051596)) (q (w 0x2d5a5b2c44101d2 0x14143304b57831a 0x165c2cd856896cf 0x2dae324865e96d3) (w 0x2db623783bb09e9 0xbfa5b7c0f10e55 0xe9c4764b71803a 0x2b7c4f84b738746)))))) (q (q (q (q (q (w 0x27c65a484c7162a 0x16d636b87710b69 0x1c8a3b8c77b0b89 0x2b7c4f9477b8e0a) (w 0x1aa45ad8b49162a 0x27ce12682450e06 0x2cc45b983cb12e9 0x1ea429c8533098e)) (q (w 0x9144f9873d0eb6 0x14ca4f9c4d3049a 0x25d24c0c4d31302 0x2d443288539074e) (w 0x2be432084d305a6 0x2be646f8102874f 0x2dce122824d1335 0x7400980190ed9))) (q (q (w 0x27a41b54b759176 0x78c55f49e98a6e 0x145e28b89f116ef 0x2d6a4f8c61b0b05) (w 0x7725bccb31139e 0xbb25bdc2ef13aa 0x188c5254b7d8e06 0x145c5a28a8c96ff)) (q (w 0x145e29c83cb0c46 0xbb25c0c1b716f5 0x2e161648b83850e 0x1c745c28b731605) (w 0x14b436b838d06d6 0x132426b86310a0a 0x2bec3da4b0380e2 0xa25c3ca07170b)))) (q (q (q (w 0xea40cd80671672 0x2c5429c8a750746 0x1aa43b1895315ee 0x1e8c3d287a70dea) (w 0x25d42d886510f52 0x188c122824d1542 0x2b9c2d8838c8053 0x240448489fb0ca2)) (q (w 0xbbc37c86fb0dfa 0x190428284fb0052 0xa63118b790c62 0xa41d4caef140d) (w 0x2e2614382ee95cf 0xbb25c5c43908a5 0x9ea5c6c1e30dfa 0xdbc082427b819e))) (q (q (w 0x19942ff866286df 0x198a332c9230cc7 0x2dca5c7c2ef12ce 0x240448a4b918cee) (w 0x1a4c3bc85c4922b 0x6dc30580950cce 0x55c4d482a30086 0x1a7c35989011246)) (q (w 0x15a2021c6310206 0x564058466792e2 0xd141c04159816e 0x26a44f6890692e3) (w 0x33c259846c9727 0x1aa42e480fb0a52 0x241c0da87b50b12 0x26025cac52b1726))))) (q (q (q (q (w 0x2e5e283898193e6 0x11b423783bb065d 0x2e6e00780e31733 0x106c27a8179015d) (w 0x28f220dc399013a 0x2b9445289d193a2 0x188c20d801309d2 0xcc26288a10a56)) (q (w 0x3ac236846f0776 0x15c5cd80f30e62 0x110424d848f091a 0x73c4d44b9d913a) (w 0x73e38186f505de 0x242422985630ca1 0x1bec30889a9929a 0x7540e982ef12da))) (q (q (w 0x239a0eac6410c52 0x18c40ea802915de 0x209445281d589a6 0x2bbe0388875113e) (w 0x2ba45cfc90315ed 0x2ba6391838d14ea 0x1745ce8aef112d 0x2bbe038889d0f8e)) (q (w 0x2e425cec6291301 0x1bd45ad82ef15ee 0x18c447387b50e06 0x2bbc27b88a51723) (w 0x227c412806100ce 0x1622577c07110ea 0x18945cb4ba18b96 0x221441a88cb11a2)))) (q (q (q (w 0x2e8e1b782ee972f 0x3ca5d2cacb03b5 0x2e6c247848d00ae 0x29d25d3c4410936) (w 0x2b7e58a8adf1692 0x11bc5d4c30506cd 0xbfc35280eb0e32 0x123407883350206)) (q (w 0x110424d8b9b091e 0xb4c2d986589757 0x2b1c2294659832e 0x2ebe00c8b56975b) (w 0xeec5d8c013065d 0x2eaa5d9c46d08de 0x2ed645288450b22 0x2d442b682f50f59))) (q (q (w 0x9c40db81d10396 0x6242fe860b0c1e 0xa8c14f888705de 0x23d45d38bb50c62) (w 0x1a7c49189010d42 0x40c0f187530dfa 0xa7c0e882ee96a3 0x2d4441b889d1756)) (q (w 0x1bf434f8901174e 0x1c325a8c10303c6 0x24043538af7162a 0x21e441486c50d9a) (w 0x136c16a8a4a8d8b 0x292e52e82ec8d9b 0x297628284fb0dad 0x19845c88b370f69))))))) (q (q (q (q (q (q (w 0x292c1648b7314ba 0x1b140ee81db0ace 0x22b4414830f0612 0x1b34318859110f2) (w 0xa20edc6230c82 0x19822b3c5911606 0x20a40ed8567170a 0x19043188879115a)) (q (w 0x197c4f68af683b7 0x1de41c685c50cf6 0x2e4452e850509f6 0x1904318830f0612) (w 0x15c432785328d8b 0x1c0c47a895305da 0x1ed43d787b30336 0x1b142b386611722))) (q (q (w 0x20a40ed81b70376 0x18c42c88879115a 0x2e020edc6410c46 0x240c14f46c5848a) (w 0x13ec39147798206 0x2e7c08149038a0a 0x48c3864b0394ea 0x254c1768af7020a)) (q (w 0x1ecc38186f50d52 0xfd44f541238f6a 0x221c331872307a6 0xc2458189030246) (w 0x48e3188591061e 0x22ca386c94b06d5 0x2d4444b88ab03b6 0x2e9a59bc5d104fa)))) (q (q (q (w 0x2bbc59b4b519756 0xa62698028966f 0x2e062e489a70b11 0x23c647880d91721) (w 0xa631484d30052 0x1acc3a98b5502ad 0x2d56081869f03c6 0x10c0f18253157d)) (q (w 0x1952021cb550206 0x248c4848953074e 0xbbc37c86fb0e02 0x19040148b7903a2) (w 0x1de40db81bb09a6 0x227c43a88a50c62 0x1962014c629104a 0x19ec4cd838d0c86))) (q (q (w 0xff406980d90cee 0x134c43d886107ea 0x2bd21d3c30b0b22 0x19145bf4abf8872) (w 0x1b1426983a70592 0x1c4419e43a78b22 0x2d04559856c95eb 0xc2c1d381850316)) (q (w 0x2ba21d3c6290b22 0x21841fa83fd01b2 0x2ace3188af110f6 0x2d0646c801d1621) (w 0x2d563bc81bb074d 0x23d417781cb0ad9 0x2cf438e87150e06 0x1de45aa8b3d85f6))))) (q (q (q (q (w 0x2dfe2c8830b0c52 0x235c5c8c6310cbd 0x16645b4875f1246 0x16441858b7f0b3a) (w 0x1d3a014c6290052 0x27ac29b83d30cca 0x2c0c574890307ea 0x18c457886e9060e)) (q (w 0x1ba42698ab28dd3 0x227444288351196 0x27ae0e88b888dd3 0x1de40dd88d10dd2) (w 0xa65778b370052 0x11ac23784c50e8d 0x2eca3a3c4410936 0xf94291852704f6))) (q (q (w 0x229446c8813066a 0x22cc220849b0922 0x2ace3188aba84f7 0x2aee220849b08d9) (w 0x14943ac80eb1765 0x9ec40980f10a46 0xc14220849b1736 0x9ee46c84f70e8e)) (q (w 0x2d6c04a869316e5 0x1acc37e815705de 0x9ec081869f03c6 0x27a420383f511ae) (w 0x13dc3a383050b22 0x9ee45988d1114a 0x1a4e31186410d99 0x14945d980e90fca)))) (q (q (q (w 0x110445088030a46 0x24543894b038936 0x17143da8662966f 0x1c143ba81030d52) (w 0x2cdc2934775867a 0x16444f483f50eea 0x1d1c58183050eeb 0x198a581c4f70ba2)) (q (w 0x76c44b4b378b7e 0x10c318827d1606 0x61c0db81bb04f6 0x76e2e884f70ef2) (w 0x2ecc067873f0209 0x148c29284410936 0x76c40588cd1156 0x174413d86310086))) (q (q (w 0x6ec0db818709ee 0x76e0148aef0ef2 0x229446b8893074d 0x9ee46887790376) (w 0x14c626883fd0a61 0x21d439fc4d311e1 0x2cf2478c4f7113e 0x18645a54b038b22)) (q (w 0x164458183a716d2 0x18c431488f10616 0xe9e0dd818709ee 0x14dc29883f515d1) (w 0x1c040f189531692 0x1ba40e882ef0dfa 0xe9c4658885113a 0x2bc43bc81870376)))))) (q (q (q (q (q (w 0x76c27b827b0c62 0x2042014caef0052 0x1c6454d88411756 0x123419a81030d4a) (w 0x1a120edc4410936 0x2b2c081427b8b26 0x5140ad80ae874f 0xb1457283f302f2)) (q (w 0x227c2d48823155a 0x13142c7825510ea 0x3ac2378abb0066 0x123424780570e62) (w 0x22743e3805d174e 0x126c2208b9b00e2 0x1bf406789c282b7 0x148c2928a871766))) (q (q (w 0x1c445081c91342 0x2ec00545318882 0x55407f8533023e 0x1c0435981e312a6) (w 0x14c417786f90dfa 0x225c24d815b09ee 0x2094030806704fa 0x1c4451825510ea)) (q (w 0x18c45798a8682b7 0x21d444f88250392 0x2294451858f04aa 0x56e038889d02b6) (w 0x56c0e48287150d 0x18660dd87788a63 0x1a16469888f16a9 0x233c4208b511162)))) (q (q (q (w 0x5440ed46e984f6 0x2c2a0edc27b174e 0x1bfc4fd89e70f06 0x95445582ef0dfa) (w 0xdac2288a529047 0x78c4f38953020a 0xbbc20286fd0e02 0x9ec37482551046)) (q (w 0xa4298815b03b6 0x1d7401e877483b7 0x148c2928bb1064e 0x236c31880431022) (w 0x9ec3628747060a 0x2e6c46a88cf09ee 0x1a1445884410936 0xa4298815b119e))) (q (q (w 0x9544c1415b83b6 0x76c27b815b080a 0x14ca014c0290a62 0x100c29c415b89a6) (w 0x6440c6829483b7 0x41446f85368807 0x125430d85868a63 0x1b161a884908d0b)) (q (w 0x16a451446e981e2 0x7a3a3c62909a6 0x1f623bac0e901d6 0x208e074877501e2) (w 0x2dc2420c64115cd 0x16f2450c33f068e 0x2ac2f8829b043a 0x26f432840ab8276))))) (q (q (q (q (w 0x1ebc381890905de 0x14a450383eb0f6a 0x13a4450848d09ee 0x2d6423784c50776) (w 0x113c220892f01d2 0x1f643fc880f06aa 0x123209dc8130c82 0xe3c1c984490a52)) (q (w 0x1dc03e83331002 0x4ec1a2897106f6 0x1284295842b0c46 0x1104582413b9016) (w 0x221c5768345100a 0x240449181e312a6 0xbbc37c86fd0e02 0x204412a88130c62))) (q (q (w 0x20343ff84a10276 0x1a4c409413b8fee 0x4ee40587b90276 0x1ee614d80310289) (w 0x253c0a182610165 0x9dc06180ab0f72 0xfac1f680770eb2 0x228424684910702)) (q (w 0x11bc1dd84e91682 0x110449780e9165a 0x21143fa8355089e 0x145a055c42b11b2) (w 0x254c14f810303a6 0x1bf4380890103c6 0x27cc27e82ef0df2 0x2ac45984d31302)))) (q (q (q (w 0x235c42188d10c46 0x12840e487d71126 0x1c9c4cd40ab8052 0x16c42d983cf081a) (w 0x2cac328853504e2 0x24244a982a302ae 0x1ebc3d986f50d6e 0x23a40c381b70f6a)) (q (w 0x141c31186411726 0x3a455d84c50c62 0x2c621e7c5d106aa 0x1ed458b81cf172a) (w 0x1104283835511d2 0x12340e78b9487db 0x13a447488a10f6a 0x2aec41b88cd0632))) (q (q (w 0xfb407483cf08de 0x1104250892f0a0e 0x10c02e8970839f 0x22aa021c5070ba2) (w 0x1f445ce43cf972e 0x10ac3dd87c90f86 0x141c0e783cf0086 0xa409d84a10156)) (q (w 0x7400c875c8087 0x14ac33540ab91aa 0x2bc42c78aea839f 0x10c0e743cf8c62) (w 0x1be448082a28087 0xbb430585ff07db 0x234416a86230d9a 0x13f63188914881b)))))))) (q (q (q (q (q (q (q (w 0x1be428bc2d505d9 0x1034283872789fa 0x1fde07182fe881b 0x4ea3fcc50709f9) (w 0x10e0148043081a 0xe0a09dc441125d 0xbc218ec421063a 0x103616985af152a)) (q (w 0x1232210c9cf05e1 0x2282400c33f0a4a 0x2cec24884bd0632 0x38c07780cd08de) (w 0x203e09d844104ee 0xdfa450c0770701 0xbf246fc9850666 0x208c2378319073e))) (q (q (w 0x1234248852301de 0x1104400813b02a2 0x1dd6071877482a3 0x7c17f84e9073d) (w 0x2a8c3f8880e9047 0xc6441147f18036 0x5443ba846f1576 0x1fc422088010276)) (q (w 0x1c9c3ac41518942 0x123424884f701de 0x1cac34987588e4f 0x12f41ca84f48eeb) (w 0x3344078abb1676 0x6c13b80e301de 0x47409d852b0eea 0x12842208b2f02a2)))) (q (q (q (w 0xbf40c785868277 0x1e34181842b06f6 0x10ac3e9801282a3 0x1a7a1cac381130a) (w 0x1f408187d709fa 0x13dc291839500ba 0x28aa1cac801091a 0x1dd62c385830476)) (q (w 0x5441ca87d38c36 0x27ac3bc41518392 0x75626981d51082 0x12421cac34502a1) (w 0x11240778aa3162e 0xd54295866b072a 0x1d7412a83ce872b 0x1d640c182f30dee))) (q (q (w 0x12320c1c74d0e56 0x168c30d80130a46 0x1f4456e83ce8fe3 0x1f543e783cf8f86) (w 0x1f418e48018f76 0xe562508394863b 0x2c44407c0771309 0x62411c0150fae)) (q (w 0x203e45787c9101e 0x23c603b842b0701 0x1f0c3e886290e7d 0xf447887bb0f9e) (w 0x237c03b88008e7f 0x1494411880f0e7e 0x2cbc249844709ee 0x1284006834701e2))))) (q (q (q (q (w 0x1c9e2248726868f 0xd1c2508151001e 0x1c9c0c14151868a 0x10543f887748307) (w 0x72403e831d0702 0x1f241e787d6863b 0xf3e3dd87d50f9e 0xd14250831d0305)) (q (w 0xd1c1ca8151079e 0x10e01480430276 0x4ee1c0802f06f5 0x15d20a8c33306f5) (w 0x1ac5c4418389fa 0x10e021831d84a6 0xa7a1a3c507171d 0x38c23743959202))) (q (q (w 0x1c9e40f8296879f 0x18da39fc9230cbd 0xa601484a10086 0xc02021c4b70435) (w 0x250c32e47bb8892 0x190432e47d18a66 0x3a44a782968fe3 0x1c42b38b869003)) (q (w 0x6ec09145678c82 0x210426985670ef2 0x22e443e882d04fa 0x22dc44c859100e2) (w 0xa6a091c029117e 0x53c23680310c3e 0x1a7c58d456781d2 0x141c5c987f90306)))) (q (q (q (w 0xc041a18b748ff3 0xd0e41784450886 0x11b427489a716e9 0xe0418c83210686) (w 0x1ac3e5842b0706 0x1b343f4835500ba 0x2e02407c6230c82 0xd0c2098381009a)) (q (w 0xc64190876d16ea 0x11b423984450886 0x1f421a1c355098a 0x2742e283f109ee) (w 0x2dd41e389a70b92 0xb142b384f109d2 0x10bc21581790ee6 0x9340e887cb0cea))) (q (q (w 0x20b40e48253048a 0x1fa431883551172 0x2de42e886410d9a 0x75a0e8c8b70c46) (w 0x16c42b28975036e 0x2d9c51e865105a6 0x248c48489fb110e 0xbbc37c86fb0dfa)) (q (w 0xd0c5bc884103a2 0x20b425380e9101e 0x18c409188b910fa 0x188c32086cd0fd2) (w 0xa43fc8807116e 0x75e335863683a3 0x75445384a703a2 0x21f4416852b117e)))))) (q (q (q (q (q (w 0xa445b81231172 0x74625386368247 0x40a0eac3e30b49 0x16c42b4434386b6) (w 0x21e22b2c6230612 0x18c19e4567966a 0x114a19ec36b06c2 0x23b22e2c767132a)) (q (w 0x253431185b10622 0x90c0f747cb9212 0x28523fcc05d036a 0x16c4523480784d6) (w 0x207e2058584901f 0x139405e801305fd 0x15c235846f09d6 0x210615e821a9047))) (q (q (w 0x1eba443c31f0365 0x24243ca49158e3e 0x80417449718f5e 0x190436a42e785ce) (w 0x1e0c2ec42e98b52 0x2c1c3d046d58e8a 0x13454947a18812 0x14cc4a0847c9303)) (q (w 0x221e19088869283 0xc5e3368707062d 0x16e62dc81ad0af1 0x1c1e2c180470b09) (w 0x27e24c1c5bf0b09 0x157c2bc49a18c52 0x26f62af8576934f 0x128442649c38b4e)))) (q (q (q (w 0x20ee185883a93d7 0x1c1a4f9ca1d0a65 0x28562df89f98abe 0x170419b83d507b9) (w 0xdea1eac92311fa 0x197a1eec4a1068a 0x126c3cf4a15942a 0x48609081548f3f)) (q (w 0x11fa50ec98d08b1 0x289c22c4a4791fa 0x10f621e8940950f 0xbc2549c4c909f2) (w 0x156254ac2d31686 0x12c422b4aad884e 0x62415044b1895e 0x1b43e142a1830e))) (q (q (w 0x422565c17f0206 0x1882356c99b0d5a 0x1a9c07f4ae78abe 0x221431589b695d3) (w 0x1f8416680d515ce 0x9b426080f3021e 0x12f4247827d0192 0xb3c3c94aeb897e)) (q (w 0x36c52284588f27 0xbe424d88790c5a 0x30c5754a4585ea 0x12f425f8a45091e) (w 0x21e40388876948b 0x127c24d88751102 0x30c3f0848f0942 0x12fc26082f51346))))) (q (q (q (q (w 0x11b2575c4b9097a 0x2182576c46b006e 0x35c17a807109c2 0x2bbc1a2887495df) (w 0x43c3f08b0910f2 0x12fc247848d01e6 0x2bac17984b9097a 0x291442f82a91092)) (q (w 0x40c5638b3495df 0x21e4038862509a6 0x127c24d88751102 0xaa44248aef0942) (w 0x6aa522ca4510be 0x2b9c4fc80c90b96 0x149c54c8885111e 0x45408186a50e32))) (q (q (w 0xbd4445882105ee 0x220452284bf0982 0x128443a8071093e 0x1f8208acaeb05e6) (w 0x21e4038811510ee 0x127c24d88751102 0x3fa08ac2f50942 0x35c26a81ab9096)) (q (w 0x212e27089d08983 0x1f84449862505aa 0x2bb443c80f3021e 0x12f424780c305e6) (w 0x1ed254cc4bf0972 0x2bae4838507163e 0x45652281150c75 0x3cc260810f0fc1)))) (q (q (q (w 0x29fa577c2f50186 0x17439e81ef0e06 0x35c26a887707b6 0x2bce57587fe94ff) (w 0x11c53f87e1021e 0x126c43c8aef092a 0x12fc08382f51532 0x4544248a45097a)) (q (w 0x220424f8a98822b 0x2cd208ac893022a 0x2534522c4d30c4a 0xbe423f874114ff) (w 0x2a6643e863305ee 0x1e6e007879b065d 0x2bbe3f0810f0ffd 0x1bd4581c6331239))) (q (q (w 0xbdc17c847f0e92 0x1c44244b058c66 0x7b2583c2a90206 0x9ac4d88b0b836a) (w 0x21243cd8b570532 0x2c04081805d00e2 0x11fc3a486a9160e 0x21d431982f705f2)) (q (w 0x2c1442f8b0108e2 0x12fc1c98a9910f2 0x11b23cdc87d0972 0x2bba54cc4a51602) (w 0x25344498a890e36 0x11fc51787b30e82 0x2bbe31982f705f2 0x164c2ab8669111d))))))) (q (q (q (q (q (w 0x1c41b1836707e6 0x21e2582c2f505ee 0x12e425f8a9915de 0x247442f4aef9102) (w 0x1bd43cd8aef1623 0xbe417b847f0e92 0x1be23cdc87d0c66 0x9641778a47948e)) (q (w 0x10a444787c315df 0xbdc2aa85530cd2 0x12e4254863305f2 0x153c31b4b17897a) (w 0x2bbc4474b1b8952 0xbdc58d85510cd2 0x12e4254863305f2 0x28da25ccb17097a))) (q (q (w 0x1ffc4498a378a22 0xbdc25c87c302fa 0x12e658b863305f2 0x224c577c501122d) (w 0x18cc17b82f908fe 0x12e458dc881162f 0x197a25cc87d0f36 0x1ebc3ce82eb1476)) (q (w 0xb3c38f878b0df6 0x190417d82f904da 0x45608a84b88f37 0x12e617c82f7146d) (w 0xbdc23f4a378c66 0x2cd251dc63305f2 0x21f258fc62509c2 0xc842394b2d88fe)))) (q (q (q (w 0x10b42ab4b3581ce 0x27363c589cc9677 0xbec17c88930c82 0xa6a59ec2cf04da) (w 0x1e2c5204b43835e 0xbec17c826d059e 0x7400982f29483 0x1dd25a8c4171697)) (q (w 0x108c5a84b558abe 0x2d661a2837e96a3 0xbca0a8c13b02a1 0x282a05fc0bf01ce) (w 0x2d9e17c82f715de 0x286e17d82f51435 0x21225b4c6311125 0x6d40e6824303d6))) (q (q (w 0x1744498a1905de 0x1c0c37a86a9020a 0x11644c5873d032a 0x18b417a82f901b6) (w 0x2a424c5c85f039b 0x2a4617a82f700da 0xa145b8c6890ed1 0x2dfe06d8acc96f3)) (q (w 0x49e14186af024d 0x256a25cc4b90ffd 0x35409346af893e 0x49e136862705ae) (w 0x2db216bc3bb08dd 0x256e2208abb0936 0x7ba16bc2d708d9 0x2c1c0388849138e))))) (q (q (q (w 0x11b24e3c10300ba 0x188c2b64b6d96da 0x6bc424888503a6 0xc8401d8195034a) (w 0x129c5b680cb0602 0x20840da89c710ea 0x23d438182fb05ea 0x1aa4081805d0e82)) (q (w 0x1d2435881290116 0x18cc17b82f908fe 0x217c580895b10fa 0x220426d8107024e) (w 0x17f44bf41298fc2 0x1d0448481291362 0x18cc17b82f908fe 0x217c580895b10fa))) (q (q (w 0x1f8444084db024e 0x49e3f082d5020e 0x1a243d48a3d1125 0x4a616786230502) (w 0xfcc4478267016d 0x2a443e1853914a6 0xb3c15589550d63 0x106c447495584fa)) (q (w 0x212408d859110fe 0x217c14d82a9057e 0x4b4099813512aa 0xb5c0098b57005e) (w 0x1f0c19588851116 0x21d423684c51522 0x49c05f846f0642 0x46e44082f3022a))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(5,1703885830509216145507382959587332),(9,1053962173398220933),(12,1053962173398220935),(14,1053962173398220947),(15,702641815212294172),(20,8412683671043752771625),(24,125355601207437),(33,16846135482),(35,13356032097),(73,38884340957047103400135936313234882695),(76,544759509646406076895413289100),(85,8855419053362740494448),(95,7859020125763917627459),(99,810701265616691252),(100,12081062043),(122,14362591383),(124,2353039319908270200254309089968148),(138,120406926213187),(141,4543794605697993819484055288201283),(144,10551960999658220937245),(145,1026920227353051177),(147,67707889638187864087904323),(148,3726656670892244221988),(156,15973785798),(157,972891882211819653),(168,68916741666351189388239046),(172,62870636590030026458628232),(173,193520556818517),(187,3407880),(193,8523595824),(206,10773132750418941878276),(207,10773348927599370608644),(213,50583239688212),(216,810742502202318980),(217,1026915284316102788),(223,1324083581899038726),(227,105014636109975),(230,5704802357),(231,17248944225),(232,17181614281),(234,131957436063918),(235,16107962584),(237,1585320401323008017),(241,3449113),(251,14794766160564486242338),(268,828761849185280148),(269,16846110906),(274,20804149295),(275,1288081173763186719),(291,2576168112700828905866535981408297),(317,1080989261941514281),(319,1017933926738911410),(323,2629640),(335,2539558),(336,20804714531),(339,188022327492678),(346,103915929829531),(352,124258908332187),(357,1711431636249698333),(363,972894631594926228),(367,12685050012),(368,4026925064),(369,210015244525655),(371,1564830),(372,38387748713333109763645488),(377,80273342496835),(382,887298196832829572),(383,896305396087570564),(384,950348591616016516),(385,124804368744580),(394,11953868506667541897220),(395,2028429149014349121198275170451460),(398,335889),(406,954875284611965060),(407,1026932878649892996),(408,1026937276696404100),(409,1026937276964839556),(413,1468216364308684806),(414,812187197062818173496804843588),(417,153937064304711),(419,572017632325533727),(425,963883583378350214),(439,21542109192),(441,1711434936395464733),(454,15053020595190753755202),(456,923326993851793540),(458,3383334),(459,932334193106534532),(462,986377388634980484),(463,119860593524899),(467,2433032),(468,572024229395677276),(472,126941195970631135958433804),(487,7969952822025031950483),(490,1022576860013884418400430186569),(492,4026925076),(493,1531274456545656852),(494,118211460276420),(502,21542912050),(513,103366442524835),(517,13356032126),(518,522479685356355629),(528,25568968752),(535,69825162870822),(542,4353868502242530386007),(550,981902380739747986),(554,15089914065743839068194),(557,99136086627470547662479430),(573,188022797295686),(576,51682885550088),(579,3121493),(600,12544308439912179998740),(604,711638568032460867),(608,53332018757661),(611,1585320401255964703),(638,27717001310),(651,2621469),(659,12101519016052702871593),(664,436900846270316552),(686,222108060508226),(690,13134550210374361784393),(691,1531340429323894851),(698,3375152),(703,287234733837994499554109104188),(704,21475229725),(722,131957436039342),(730,2271899778577775274351287710793772),(732,1085493419445756077),(733,131957301805228),(734,130307430383788),(738,13171497736768634634308),(739,1008923978503880888),(743,131957435981998),(759,77380144857965164661964972),(777,129359564235807841105625138),(780,2751528967),(806,905324691983769735),(812,36876074875927665878343721),(817,210015244632158),(818,227057674862686),(819,115154464449364470646194244),(822,14351864145614343290884),(823,11208220680),(824,69824827228191),(825,572024229193990182),(826,14499618255385133416482),(827,14942159955973048942596),(828,20804460582),(829,15089733908562725355524),(830,7748447747163028619411),(831,47834460635165),(832,1711434936395595829),(833,12433582936723997425730),(834,999917328065151126),(835,531472590289027110),(836,3547445),(837,101716705206406),(838,2548009),(841,69825767153693),(842,3350799),(843,3481873),(844,3252501),(846,3318037),(849,881507004076164967822053384228),(851,3514649),(852,3547417),(854,2150158264725270116431871971909650),(855,1013428127752511638),(856,7139826652580864933231035830313027),(857,3383583),(858,3514655),(859,3547423),(862,3350821),(864,3252519),(866,972895731106103431),(868,14430150840),(869,8523137032),(870,67077994717213),(871,10920940906132697063462),(872,10920981438529343397926),(873,14499618272979467206722),(874,12654975401803033411664),(875,14942340130748496445506),(876,12618144956902162473030),(877,572010484829044774),(880,125909249663140),(881,67103352927916547201744948),(884,972895731106177159),(885,66499000599473590939918484),(887,3449143),(890,3547447),(891,80273342496875),(897,3547457),(898,3252551),(899,15973761121),(900,2150183033198643116711202311913476),(901,3318085),(902,468418346611146760),(903,3252585),(907,3023177),(908,3481929),(909,186922815889437),(911,126035018231867610875183154),(912,127243944051482240049889330),(913,14610298737421724516418),(914,130568490055422470280331314),(915,846777897163571333),(916,756685010740740136),(917,1026900988382969956),(918,2271892346101135253292025345753104),(920,900800198816596040),(922,2793520),(923,436900846740570182),(925,3481957),(927,1860056473280626798),(929,12618969127178843242534),(931,126034686127415642915774532),(934,954843394345042004),(939,23689920560),(940,80273342496894),(942,1080944183911415920),(944,1013431426488451100),(945,3449189),(946,828761841332428821),(950,963850593599782998),(952,1837530228068040750),(954,124258102870150),(955,1008886589873487968),(956,311304),(957,12064648055249806393410),(961,3481969),(962,810728206269186100),(965,124826092412252981700476978),(966,657604719426961424),(967,4564081965550534640428572447301767),(968,126034796825896133218549796),(969,62129185398825),(970,1711434936194211900),(971,29059104818),(972,25703661618),(973,4686004483257514090549),(975,122060220833942),(976,34155991781784304874561544),(981,3137877),(982,32519705015408352836630375904680141983094006906914),(988,4624854909797813294788254985568404),(989,968389929234120836),(990,122407650373614628820762655),(994,1026930674659663941),(995,109960826789897),(997,1878056576125411405),(1000,38387896309803697107091548),(1001,116011765661830),(1005,6789217068525546537093),(1009,12080873533),(1016,1720444884563640414),(1019,64382642513860942950875268),(1020,828755243457372169),(1024,579420320474669516182225436829),(1027,828761841332543509),(1031,302092432161058292111248040004),(1035,572022030171037781),(1039,130857051938942),(1041,38884482953724090928020864300525830295),(1043,15385071003414905454628),(1045,2150145892881844370974053398265860),(1053,12544240884268099248157),(1054,99136086640987943144554504),(1056,16846110911),(1061,572020930055208989),(1068,66497856775239681491239059),(1072,414377899525832712),(1083,436895897662758920),(1085,31435650392705809278074888),(1089,10921224649951651635236),(1091,7859218307238809895077),(1094,123314603042287727034376258),(1096,64079746868077093224218708),(1098,170443093188649),(1104,7969930299079226695815),(1134,75566055071195379098968221),(1135,68916741666347340694356100),(1136,436900847075622920),(1137,53332622934036),(1138,6936804533563372576901),(1139,210015244697694),(1140,25636626526),(1141,1540295950055694421),(1142,114860497171836830669774916),(1143,4169419074803962814500),(1144,8892303531561723240583),(1145,20804714579),(1146,3416421),(1147,3023205),(1148,11363716813695129919538),(1149,169330495422517),(1150,3383639),(1151,2810185),(1152,3383607),(1153,119688342092277903713206338),(1154,7919542325),(1155,210015244525599),(1156,3416445),(1157,8412616116498780954676),(1158,7564052382712138514580),(1159,16175079608),(1160,15973376166),(1161,2810137),(1162,115759148765143262890180658),(1163,23019380830),(1164,188022797295667),(1165,15369552038),(1166,20804714549),(1167,105015374364819),(1168,12544308438262644121620),(1169,3383679),(1170,25569517662),(1171,6936791021115222950025),(1172,56826191963905616159858828),(1173,69824827506719),(1174,69824827531295),(1175,7969952822025367494789),(1176,314471832996706020669338026032),(1177,14496997545),(1178,8449437547607555883144),(1179,977380080823631924),(1180,6896583820305423996690734640431124),(1181,2810197),(1182,2809864),(1183,436899746759016496),(1184,4353868502242530353234),(1185,3137889),(1186,210562987049040),(1187,12654988898856275050516),(1188,14056941434712359321620),(1189,2695176),(1190,3416405),(1191,8633927506343123763357),(1192,124259243991206),(1193,3514721),(1195,972895731106521238),(1196,3449173),(1198,14093884494345342271571),(1199,23690469470),(1200,12581147876616525348872),(1201,8117540287063797637321),(1202,8191327264457543114887),(1203,3137857),(1204,2629943),(1205,176479535513638),(1206,69822344200230),(1207,2531609),(1208,1724945735076323388),(1209,8302007728900404797638),(1210,2150158270771006118241827568320546),(1211,846777897163399315),(1212,959370087072440467),(1213,1013430327178879174),(1214,572010485298987088),(1216,15167725703),(1217,15167963247),(1218,972890232944377992),(1219,3416373),(1220,2793781),(1221,12080291907),(1222,103065206253218178899132484),(1223,2353017036080758018233946767392788),(1224,7969961829224621981831),(1225,169330495365156),(1226,3514709),(1227,17181352105),(1228,175929444237353),(1229,14905446625006743552034),(1230,972895730300797075),(1231,828759099801927815),(1232,12544240884268099321929),(1233,9224371956933029240979),(1234,14094852773213566124119),(1235,15839568036),(1236,1032478869281622954048699932754),(1237,3407932),(1238,2547772),(1239,69823015305254),(1240,391858252256002086),(1241,12544240880419607183380),(1242,2531388),(1243,522450545680990228),(1244,75868175827617996803948678),(1245,1017935026519163058),(1246,15839568068),(1247,9482698440355429875888),(1248,67101286662870320377127054),(1249,15369535597),(1250,14295834808),(1252,16846151855),(1253,522450545680990244),(1254,36876591452319023630876722),(1255,3121473),(1256,69826773745724),(1257,15790962430029173923932),(1258,2629929),(1259,77682118017914992174899336),(1260,1031448573777617060),(1261,1017933926403367090),(1262,277332120402534598015944507438),(1263,14020074998953056968796),(1264,14496989352),(1265,14496989225),(1266,3449175),(1267,3449161),(1268,31435650401713008532815880),(1269,977399327914262568),(1270,3137847),(1271,175925887311889),(1272,15973638342),(1273,4686022498754461679708),(1274,8855491123602639126724),(1275,8855504620654807031944),(1276,15973785697),(1277,3449129),(1278,959382182505381981),(1279,4501528024874528505916),(1280,227057070391334),(1281,72544183284552820330168453),(1282,1387172460931489828),(1283,210015244730462),(1284,1711471770437845100),(1285,12618144956902162448454),(1286,15101141176),(1287,1031448573777313925),(1288,1540295949585793075),(1289,170432825540646),(1290,14094343866455941890145),(1291,36876517525722342774513684),(1292,170432825565222),(1293,107598678058756988245286953),(1294,2353026940507877405000005461770260),(1295,29058301960),(1296,8191138083033805144206),(1297,393254),(1298,17181712585),(1299,107598678076773038304157764),(1300,1032477055597741123325957677124),(1301,95668787273862),(1302,109413085282471),(1303,3514711),(1304,17181712599),(1305,3481897),(1306,572003887423651869),(1307,69824827383839),(1308,572008835561726022),(1309,22951944259),(1310,1711437685174534204),(1311,107598124629397786098835497),(1312,4501537042519009288245),(1313,28723290165),(1314,186923486978115),(1315,1445720357411110982),(1316,4501491993328126410772),(1317,67077994807356),(1318,63775231590420),(1319,1085498363892047953),(1320,77380144857965164662227148),(1321,1585329197751697481),(1322,17181630677),(1323,98966516178965),(1324,21475762217),(1325,123708548481192),(1326,122408425186410819356295234),(1327,15167184935),(1328,14430052536),(1329,18791079977),(1330,14020074998951647486021),(1331,227806659853984634505198280712),(1332,12654934849062871531528),(1333,14020074998953056632877),(1334,3514697),(1335,15101255864),(1336,6174711861),(1337,6510256181),(1338,14647012050793696116740),(1339,75564874335441879278280861),(1340,572010484829167686),(1341,15200626083974682902576),(1342,126045754227898115567419430),(1343,229254684647491),(1344,20736802824),(1345,3547433),(1346,1080989268317151304),(1347,7221379653189542463486212480466964),(1348,210015244443679),(1349,18790817809),(1350,3407920),(1351,1333122667527872547),(1353,64877696344151),(1354,1711543788046614573),(1355,8633913990596103823522),(1356,68010194880097504778567747),(1357,12101573072442572193833),(1358,7932901679850289528979),(1359,99136086640987943144570948),(1360,14610298719827390726178),(1361,968373436358566035),(1362,1022420481855627428),(1363,486439342995562516),(1364,107598936367221066481573956),(1365,15385107025613780713532),(1366,77380144799411771631280288),(1367,2924873),(1368,1080949679992774677),(1369,227057674731558),(1370,900812295524917382),(1371,2695449),(1372,1720444884563509299),(1373,120960709206164),(1374,846776246755033139),(1375,12544308441011691626564),(1376,92368641007625),(1377,1022418282630906004),(1378,2547720),(1379,2793753),(1380,4280027476153482772488),(1381,10331190079714729992259),(1382,47834460635156),(1383,391858252256026662),(1384,2793492),(1385,522468140014780436),(1386,1126024166354862227),(1387,85770363445333),(1388,8449437547608159715461),(1389,972891882211311751),(1390,131951059410985),(1391,14647975849154721423394),(1392,572004987136606237),(1393,138004682817702),(1394,109961632350269),(1395,137454323122354),(1396,3514388),(1397,69825498177562),(1398,990910679573217413),(1399,188574767784023),(1400,572022030372397141),(1401,711638566623010842),(1402,1837515932202229766),(1403,20804714515),(1404,2891784),(1405,3547144),(1406,3547184),(1407,14093884494345342296095),(1409,20804460597),(1410,812156676039908031835794858025),(1411,1261109612636610627),(1412,8117540287063797440645),(1413,828755251175686183),(1414,62870636594536924620849285),(1415,99135754586077220890550313),(1416,170436382867523),(1417,1585329197751697485),(1418,18790817799),(1419,6510272579),(1420,122060220833993),(1421,15033098307),(1422,3137817),(1423,186922681524253),(1424,13135108664975499788355),(1425,193520556744784),(1426,208914994782268),(1427,1711437684973281340),(1428,114856365533520330727522364),(1429,208914994782300),(1430,12618536781614280130627),(1431,7969961829224622055559),(1432,208914994659387),(1433,14093884496544902029359),(1434,8117540287063193264261),(1435,210022760964190),(1436,881448370804924729784841445381),(1437,77380144799411771899379857),(1438,64878971215925),(1439,945896811412547767347884703790),(1440,119860593524862),(1441,8449455562006669197445),(1442,126034796807880084837539917),(1443,940942028534947765913257648205),(1444,153937332477957),(1445,8634058124478225891395),(1446,881448370657337264750505599044),(1447,130857052070089),(1448,72846414721437680798842947),(1449,940942028534965781961638445116),(1450,125907370311814),(1451,108312969494662),(1452,972895730502500488),(1453,2621499),(1454,8634103167071704154212),(1455,10920940921525859852293),(1456,118211795820694),(1457,3837138962656104972296),(1458,8117535783463230546077),(1459,69825498636355),(1460,974915),(1461,1720444884563640379),(1462,67707889651730002742575252),(1463,68916704534140921744228452),(1464,2924853),(1465,14905446625006944854050),(1466,981902380337037398),(1467,2302000),(1468,13171497715325808705556),(1469,468400752277372936),(1470,3547196),(1471,47834460635189),(1473,491528),(1474,3137544),(1476,393224),(1477,12544308438262912557124),(1478,2302012),(1479,69826371108912),(1480,210015244730478),(1481,69825498234911),(1484,68916741670855888258367620),(1485,68916741670855888258637971),(1488,132504440135846),(1489,3221389320),(1490,10367538566328553340936),(1492,12101951378659562012680),(1494,10367592637564782788676),(1495,70730204155725630730969234),(1497,4746648413806832134428326526255252)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1556958,get4 s1556958 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1556958 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c0c178824303e1 0x66442486b10eb6 0x217c13682cf0252 0x221443a811b053a) (w 0xcac190802f16ae 0x131409a8133025a 0xbcc05f846d08de 0x46e4408115024e)) (q (w 0x6d40ca824303d5 0xb3c567828105e2 0x217c13686270253 0x1c431d8849160e) (w 0x40c02e86890e06 0x18cc23f87490d52 0xdf2096c2f705f2 0x14e400983f30682))) (q (q (w 0xc8423984c509e2 0x40c02e812d10ea 0x1d2447e86a90e9e 0x110443e863308fe) (w 0xbe444582f70236 0x45409382f3017e 0x9b409440bf9102 0x40c02e86890e06)) (q (w 0xbe423f87490d52 0x253a08dc63305ee 0x23940f681f1045e 0x222c4108b07034a) (w 0x217c313811a8253 0x17403888490252 0x11fc3a486a90206 0x129c43e88750c66)))) (q (q (q (w 0xbdc17980bf0936 0x2fe08a812705f2 0x46e3ff8aeb1125 0x41c09380bf0216) (w 0xbb205fc881022a 0x3945a1412787da 0xb5442487e10246 0x4a616287270552)) (q (w 0xbcc08582d50fc1 0x9ac136885f0252 0x18c4320878b0caa 0x1e9c39982fb05f2) (w 0x18942698893132a 0x4a643c8881148a 0x4a43ff89071125 0x220452287331246))) (q (q (w 0xd144c2412990f2 0x4a605f8128825b 0x1ccc47e86d91125 0x2fc43c8129148a) (w 0x2d4205fc2f71102 0x189c59e41299116 0x245447442bf8c62 0x13dc44986310c82)) (q (w 0x189c13682fb05f2 0x22143118b2086fb 0x9b4583885e87db 0x1d243a086a90e3e) (w 0x21e443a84790c4a 0x127c25284a910fa 0x18c417d82f905ee 0x13dc48786370c82))))) (q (q (q (q (w 0x2b2c2ab441b8cd2 0x1c6c2b387e1098a 0x1d243a086a9129a 0x21f443c847f0c4a) (w 0xbe417b849f094a 0x1b6633486368d63 0x1b6425486b110e9 0x18c433481290836)) (q (w 0x2c1c56c82f28837 0x33c3f0885f0216 0x2c7c590826b04da 0x253447a871f08b2) (w 0x1ffc3a487410d52 0x21d4496847f0c4a 0x1294254887d10f2 0xbd417c82f7093e))) (q (q (w 0x18ec320863105f6 0x2c8457e87688d63 0x288a43fc8850c46 0x197c2df8585036a) (w 0x21fc2af8afd0f6a 0x217c154884904aa 0x106c44786b1057e 0x18c43208115017e)) (q (w 0x1c0c52c8848822b 0x23a442f87b50552 0x2cb21bec4f706fa 0x265c42f441b893e) (w 0x1d0438f884904da 0x21d423c86250b26 0x1294254887d10f2 0xbe417b863d093e)))) (q (q (q (w 0x14f431d463d85f6 0x13dc32086310c7a 0x1ac612a8afc8c7b 0x106a31ec37d0c79) (w 0x120a20dc2f905ee 0x18da241c2f905ee 0x223c33489170836 0x18f631884f70c7a)) (q (w 0xbe413686270c25 0x184e320863105f6 0x25562548b0710e9 0x1b644adc6b1111d) (w 0x1aa4154884912aa 0x28bc309885f0e92 0x2c140d2884892ff 0x42c0bd829905e6))) (q (q (w 0x13143ff87e1019e 0x21d42888b1f08b2 0x12a443e88790ace 0x25fc31d849f094a) (w 0xbd417c871f04d6 0x2534320863105f6 0x217c3a287190e82 0x18f448b8a2f0c26)) (q (w 0x1b644ad88488c7b 0x21e4252863b0552 0x184c42f863d0c4a 0x21f231ec749145e) (w 0x157c3ba83451476 0x163c2c9888510ea 0xaa436c8849111e 0x18c408a863d0836)))))) (q (q (q (q (q (w 0x18f420d863b017e 0x2fe05f8631022a 0x2fe05f82bf10bd 0x21e451d80db128d) (w 0xbe424f84a510fa 0x6645bc411585ea 0x2fc44942bf9436 0x123402b848e817f)) (q (w 0x127c01488808837 0x36c15f463d88ea 0x18a431e885f04da 0xbdc54f42bf910a) (w 0x36c22c463d85ea 0xbd417c899710be 0x256e4cb898a928f 0x25fe220849b0835))) (q (q (w 0xa8c0aa86b50de5 0x7141f585a48d6b 0x624e3c5870b06 0x12841c0898507c2) (w 0x1634424887500f2 0x271c2af88850b1e 0x223c1a8888b097a 0x12842c688749437)) (q (w 0x186c2af841b110a 0x12842c988749523 0x1540e184931092 0x223c50d8a910b0e) (w 0x256e4ad88489437 0x6250dc3511435 0x124424983e1088e 0x1542508381130a)))) (q (q (q (w 0x11041604a91809a 0x15e40d68879040a 0x253450c885f148a 0x197c3da87af0dea) (w 0x19044fc85bf0bc6 0x208433488931102 0x1cca54fc55f1116 0x22043208a450e7e)) (q (w 0x16fc43c849f1126 0x2a7c2c18a550c6e 0x21d42c888850abe 0x7140e188491522) (w 0x286c1a8888b036a 0x13dc07884948e7f 0x1ebc483865d0ffe 0x188c17c84d31352))) (q (q (w 0x127c36c49078c82 0x12f40af85289353 0x2a7e24d897f0922 0x220454f890710f1) (w 0x16fc2e488931352 0x246c2c4861b110a 0xd4450d873f0b0e 0x106c0af811a8e7f)) (q (w 0x46e30d81070922 0x27a20afc0f115e5 0x17403a87c3080e 0x12f4294816300b6) (w 0x224c0af849509ee 0x21240e185890b92 0x128443c8875057e 0x41c17a811b0936))))) (q (q (q (q (w 0x22042af861b06a2 0x654561885e8237 0x15b431a80cf01b6 0x253447a894708b2) (w 0x18a431e88490e2a 0x128443c8875057e 0xbec17a82f90936 0xfac294415f910a)) (q (w 0x3c402a84bd0b12 0x223c0af84910836 0x186c1a888810236 0xdf4449411b8abe) (w 0x26a431d841b111e 0x46e30d811b093e 0x127c24989a9138d 0x57e1a8858700aa))) (q (q (w 0x21e452287ab11d1 0x1244249844109ee 0xd9c53f871482c7 0x58c24d887900e2) (w 0x220417a82f71126 0x2a44424887502be 0x46c2c380550386 0x2fc44583510e7e)) (q (w 0x58e02a84908237 0xafe24d82bf10f1 0x176208dcb690235 0x16221bec56911ee) (w 0x6d4331863d8b7e 0x217a36dc5010db6 0x189c3cd46138c26 0x22142c7887e8e7f)))) (q (q (q (w 0x7541c0479b84aa 0x26042c181c50f57 0x21243cd855f1236 0x223c1a48a0d0552) (w 0xd9c47f847e920f 0xaa4424859300e2 0x18cc17a82f905ee 0x241c43a863b128f)) (q (w 0x19a4447873f10be 0x224c3198b671102 0x46c43e80bf0c6e 0x29e408a888093d3) (w 0x18e208ac62505ee 0x28ec3a486a912aa 0x21f4255811510be 0x14ac255495590f2))) (q (q (w 0x1aa45838b109437 0x282c3a486390dea 0x21d44aa84a51102 0x21f431982f905ee) (w 0x28bc3d986da92ab 0xd2425488811476 0x224c43e82f712aa 0x21240e189348db7)) (q (w 0x16342c9805d110a 0xbd417b836106c6 0x46c58b887c926b 0x197c2ea82ee92ab) (w 0x1c0c38c87b3126a 0x1d243a28a2f10be 0x223c51d8641022a 0x19a443c88751126))))))) (q (q (q (q (q (q (w 0x255444084a50952 0x2fc4f486db0c6a 0x2fe08d887d0c66 0xa0a08ac06d0205) (w 0x10742a9411b819e 0x131427685668db7 0x35c0358ac88acf 0x5ec0be87e10f86)) (q (w 0x4a249ac2f505f2 0xc7c23941298032 0x27a6222846c92ab 0x4a2505c0191695) (w 0x282a094c4171116 0x8842dd44179116 0x29e62af857a9417 0x29fe28c851d082d))) (q (q (w 0x2a7e290851b082d 0x1cfa520c6411481 0x19a4449888f0c62 0xb4c11586ac8e7f) (w 0xa7c0ab815505aa 0x147c3ff82ed16b6 0x1adc4f2848310fa 0x1ed43d887030dea)) (q (w 0x13dc449863111d2 0xe2c0048889103a 0x5fc048814a82af 0x9643f087c309de) (w 0xbb417782c505aa 0x8ae334888f017e 0xb544e8811f01fd 0x1aac04a81530212)))) (q (q (q (w 0xe1c33a81f70d22 0x240038889103a 0xb4c53541098716 0x1b0454581be823f) (w 0x8b408f8aa10212 0xa7c32f85fd04e2 0x248c48481e30546 0x1bec37e86b31202)) (q (w 0x222440e822b0df2 0x18c4334888f000e 0x154a003c8930c82 0x8ae277810982f6) (w 0x16141c5c1b5053d 0x16fc442855f0907 0x2404484865f0f2a 0xbb437c86fb1246))) (q (q (w 0x1ffc11587e105aa 0x223c3188641000e 0x18dc0ab86691126 0x96420485de800f) (w 0x28dc54f87fe82af 0x16ea348ca7f10fa 0xd045aa46ab843e 0x212443a879b120e)) (q (w 0x223c31d82a9128e 0x18dc334873f10be 0x188425b85528d5b 0x189413b844b126a) (w 0xc7c191887905e6 0x251c20b8875120e 0x27d451b87ff0d5a 0x21243cd888b0abe))))) (q (q (q (q (w 0x223c348863b0552 0x19a4449873f10be 0x3ca356c637000e 0xcb4312800f126a) (w 0x12dc4dc855310f2 0xd1444589f51042 0xd2c20b8447091e 0x1e6c2af815f0eea)) (q (w 0x223c31d82a91092 0x21f4334873f10be 0x18dc44986910d5a 0xb5451a40f3800e) (w 0x139427388790fc2 0x105c22380f30986 0x21f40af87750696 0x21243cd855f0d5a))) (q (q (w 0x217c348863b0552 0x19a439f8893111e 0x2fc17c80070c6e 0x21e453387e0800f) (w 0xbdc26284e509ce 0x95444740f385ea 0x1554162866905d6 0x33c3f08acb0292)) (q (w 0xbe43128459163e 0x1c743548703017e 0xfcc1b18715129a 0x1c417b82f5000e) (w 0x2a6430988928d23 0x29b434888790886 0x3cc17a82f706c6 0x3ce00383f300e2)))) (q (q (q (w 0xd8a309c4470835 0x21f4319847f11fe 0xbdc03880f30c26 0x1c1f982f505f2) (w 0xdb43ba40f390ea 0xaac3cd89f5120e 0x3cc213888f0c76 0x3ce0e480071116)) (q (w 0x7741b1c1b50b15 0x1bc1b2871d1506 0x21d43e1859304ae 0x10641f183df111e) (w 0x3cc20b81290822 0x1c1f982f505ee 0x6d448d83ec81e7 0x1c5454188f503ba))) (q (q (w 0x95c03783650e3a 0x223c43a87c30b26 0x4a4208841907be 0xfcc17a82f7082e) (w 0x130c2a3863680df 0x2fc07986150c36 0x224a037c00700de 0x105c319851b0972)) (q (w 0x1bc53f83e110fa 0x24cc42f406f800e 0x1bc42486370e7e 0x22142c6887e80df) (w 0x223c3e18259137a 0x108c1db842510ea 0x1c037841d0766 0x11fc5be8748800f)))))) (q (q (q (q (q (w 0x21f431982f705f2 0x2b2c0a482c5093e 0x1f8422c8567019e 0x2fc17a8b1f0c4a) (w 0x1d2435484a910ea 0xbe423f8741129a 0x127c43e863305ee 0x1e00384a510f2)) (q (w 0x101439b85011125 0x1c44082f710ea 0x129c5bf887880df 0xbdc4cb863710be) (w 0x1ac43a4406f80de 0x1be03788491476 0x16fc05fc2550bbd 0xafc536878713f2))) (q (q (w 0x101417b85931536 0x1c44084a110ea 0x295431b887912b6 0x1772037c06f10fa) (w 0x1c58d40f38f06 0x95e16782808253 0x1bc15fc5d10cd5 0x2a443ba406f800e)) (q (w 0x2124014855f1236 0x1c440888b0552 0x161a014c87d068a 0xd961a287751522) (w 0xd921b6c9450cc5 0xa431d43ed8abe 0x2902014c4a108ea 0x262a20bc8930c62)))) (q (q (q (w 0x46c55d44b98052 0x105c39284c50d12 0x18c432082cf0c4e 0x9b425c88791126) (w 0xbec17c802910be 0xa4094887c8053 0x46e23382988053 0xaac0e686c910f1)) (q (w 0x736094887d10be 0xb545b9869d01b9 0x2d6c17682ef020a 0x222440e87030d52) (w 0x2852001c0090006 0x224c31886410f6a 0x22040e481cd0246 0x2cfa004c129000e))) (q (q (w 0x1ccc33a89230ee6 0xbbc52282d3048a 0x1c0c0018b5b05da 0x18c40e6827d0012) (w 0x20741c388930c82 0x1c440806f1112 0xa443a80710392 0x189c16789cc8007)) (q (w 0x217c320863104da 0xbe436482a91126 0x2124094887d05f6 0x36c08240098006) (w 0x291439e86a90253 0x1c440800910f2 0x414403878a839b 0x1904312863105da))))) (q (q (q (q (w 0x73442f82a91126 0x1c0c39982fb05f2 0x21e4522873d0d52 0x220400188490012) (w 0xd7c2b641cd800e 0x134c31288850a72 0xaa40f88195034e 0x1ce439d82fb05ea)) (q (w 0x174522894d0ea2 0xd7e03687c304ce 0x7ac0da8a131125 0x217c1368993032a) (w 0x1b43e1826706be 0x1bd434481cd00ba 0x2443c8a450e7a 0xa443a80031092))) (q (q (w 0x1c440806f111e 0x1e18f837a8007 0x7b2004c3410701 0x111c24740298386) (w 0x736213838280df 0x15ea1afc3930a51 0xb3c176438788ce 0x12e648c82a4882f)) (q (w 0x124c24783510f75 0x159e11a85a4891f 0x17760e0825f03dd 0x6c2309c4a50c6d) (w 0x19043e841b18072 0x17dc151469189a6 0x134c55545f78bfa 0x1b0605e89c08d5b)))) (q (q (q (w 0x1cfe208841d0031 0x240431989190545 0x4c055477391fa 0x1bd439e40ab91aa) (w 0x1eee27589628f37 0xb760fc820105b9 0x2a3a3e1c6311085 0x9542c78a130d1a)) (q (w 0x61c334883f1086 0x14044d247d18312 0x28bc3da88430fc3 0x48c15286f30dea) (w 0x6240c387d11062 0x1f4615488150ac2 0x210c31286410e49 0x6240c382a50dea))) (q (q (w 0x1c9621b86330316 0x6160c2818904ad 0x61212bc6330fc1 0xb544ff41858c4e) (w 0x2e3407f47e189b6 0x1ac1298ba28fff 0x2d409b80b0900f 0x1f6e07587da826f)) (q (w 0xa6240ec95d08f9 0x6bc19648218c3e 0x21e62af8b4e9093 0x24422bac9010ae9) (w 0x25a4150487f846a 0x28cc36842a185de 0x284c1f686f1104a 0x20fc421883504aa)))))))) (q (q (q (q (q (q (q (w 0x61c31b89a90fa2 0x20543e188390312 0x197a3e8c49f0552 0x61c3208a1313da) (w 0x16fc42188358312 0x1f44418812313f2 0x11d43e182a9102a 0x20e61de832c8fa3)) (q (w 0x1f4431d4881805e 0x90c527883e9113 0xa8452985390ca2 0x2094414862509a6) (w 0x190444484a10936 0x24243e188350b7e 0x284c37989530dda 0xa860c381891086))) (q (q (w 0x1f441508a6f1061 0x129439288288543 0x1c96150882d0c76 0x210c41f825512d9) (w 0x1c9415488150cd2 0x1c7a392c189030e 0x62c0c48625086e 0x62c30988288317)) (q (w 0x20b415286ed0c82 0x6240c387c30542 0x1b1a0c5c8430e4a 0x140433947258f22) (w 0x6240c388430c82 0x62c41882a1105a 0x62e0e08ba08313 0x1614150c3e706a5)))) (q (q (q (w 0x20644c381848ce7 0x286442141858312 0x61437681891032 0xedc2bb4185830e) (w 0x6262688b12830f 0xede19a83f306f5 0x324087821b0c41 0xbec2ae40c98582)) (q (w 0x15761e18a0a85f7 0x2bfa096c4a10259 0x18cc15147918c62 0x1f2e26e87ca8f87) (w 0x2c3a3c7c3990f1d 0x189455547d18b22 0x20663148a28902b 0x2d4a412c6251689))) (q (q (w 0x188c5a348298c46 0x1036128840c905b 0xf523d0c58d0f41 0x18cc25c43d58a1a) (w 0x2076317881c8973 0x21e043800d0111 0x2092044c4451735 0xe94416482589ba)) (q (w 0xf561fb83d4905b 0x52a418c0bd1339 0x2eba41ac3bb077e 0x2584229483f803a) (w 0x222621b830b1087 0x12e218bc185062d 0xa9a25cc90111fa 0x2dc42b6488b9226))))) (q (q (q (q (w 0x23aa142c62b050a 0x2d72447c0ff1226 0x1d2c28a4907919a 0x23fc15345158da6) (w 0xc242d585688e97 0x1fda2d5c60d0bf6 0x133422947f781d6 0x61433d8317071a)) (q (w 0x13745328452862f 0x90247fc909129a 0x13bc2ab42418b7e 0x3bc24744238846) (w 0x6e00d800f0a3e 0xcea489c34512f5 0x14344ba49358e22 0xbaa4a2c1850a12))) (q (q (w 0x9bc47c49478e06 0x1eb60c287ac84df 0x20aa336c1850cd9 0x61433d482b830a) (w 0x23e60c28a748cf7 0x266a33bc1850ced 0x61422a495b830a 0x25760c28aa088ab)) (q (w 0x7da33ac1850ce9 0x6144ba41f7830a 0x258e0c28b7292c3 0x2a4b6c18515bd) (w 0x181455c400b830a 0x25841848568830b 0x19dc36181be8613 0x25d633b895a8c0b)))) (q (q (q (w 0x93e396824f12c1 0x17c2396cb7d0f69 0x1a3a4c5c21d0426 0x223a039c0730cda) (w 0x643bb468f8c66 0x223e462801d0026 0x7a24cdc67b0719 0x15fa4cec1ef005a)) (q (w 0x87c0a7457f8c46 0x63c54b49b98442 0x161a4e6c5891383 0x1c8a4ffc1c306a2) (w 0x266a505c4ff09f2 0x18741614a15860e 0x16843834a298c2a 0x13c1a94a358b46))) (q (q (w 0x161402c8582946f 0x29062d185a11477 0x291639187050675 0x24d2527c5af12c1) (w 0x1c1c44749358cf6 0x15e40d8857694cb 0x168c2cf81fd0363 0x299e02a8a2a83fb)) (q (w 0x2882535c2c50535 0x60a537c05700a6 0x2bbc23d41838a02 0x23cc1534a758a02) (w 0x127c254835294ff 0x2a3e04083829517 0x84610682110ad5 0x2582548c07116f5)))))) (q (q (q (q (q (w 0x3a42394a9785a6 0x190c26686509533 0x2a7e03881de9537 0x15e20b1c05902c5) (w 0x28aa2cfc5a30b3e 0x22ea550c5851482 0x16845504a319462 0x2c0a101c5a30406)) (q (w 0x295445d49ad935a 0xb3c53989ad115e 0x22ba45dc2a910de 0x21bc16788fb0c26) (w 0x22be45d88c50552 0x1b7c4808b031461 0x21bc45d88c5115e 0x22be31c82030552))) (q (q (w 0x2bbc48c87990cc5 0x9444b048bb8a02 0x16140da8a189463 0x1ea437a85a30b42) (w 0x290454585829433 0x23142d1839b0b42 0x80a1cdc63b146a 0x1e52101c39b0552)) (q (w 0x80c43782cf1432 0x19a446a88d90c82 0x21be4578a35118a 0x80c0fe81e10b09) (w 0xe6c43788cd0b3e 0xd820fec5a30b42 0xbc2101c569155e 0x24643cc436f86de)))) (q (q (q (w 0x18bc1cdc8e9122e 0x194424389a08b3f 0x66431582808b43 0xbc44ea81de8503) (w 0x21be21087948b47 0x2e2a457c50108f5 0x77a462c30b099a 0x103a466c197049a)) (q (w 0xc4c2b646838d06 0xeac29c48d58336 0x115246cc3fd06d6 0x1c41b54917845a) (w 0x25740dd88f886d7 0x190c257865093ab 0x14dc264888c9433 0x9441754a358a66))) (q (q (w 0x134429c4a4185a6 0x10401f874289a3 0x2a86022867a8e87 0x1afa555c19d0ae1) (w 0x6fc13886758cea 0x19d633a81be8d7f 0x76a557c43711fd 0x18408041db89ae)) (q (w 0x10402281dc80c3 0xf2c2ef4ab98676 0x37c3954acb87ae 0x1040394acf81ca) (w 0xc445a6845295b3 0x11e41e987f095bf 0x37c06644798a1a 0x2bce2d9865295d7))))) (q (q (q (q (w 0x234a57ec6450ca5 0xabc0a94aff8bb2 0x9144b1809505da 0x941ac8708812b) (w 0x12c423f810107a2 0x115c22c83ab11d6 0x2abc1c64025886e 0x54e284850d0c82)) (q (w 0x2bca157c3370719 0xb2457e435985a6 0xc3419b899a8757 0xf241e985d88963) (w 0x191e323838c87a7 0x2bce26e84cd0e45 0x12c2580c60b0ca1 0xd9a258c3070672))) (q (q (w 0x812032c33900ca 0x7f4049420583fa 0x280e0fe8a028127 0x17ba4ebc1fd13ad) (w 0x7f44a745ef83fa 0x27d60fe89f4929f 0x4a528c1fd14a1 0x7f400c401383fa)) (q (w 0x760fe801c8033 0x2002582c1fd1765 0x7f4411480183fa 0xd960fe83649047) (w 0x1cfa1f6c1fd07d9 0x7f441f473f83fa 0x27360fe89cc907f 0x1e2a0fec1fd1381)))) (q (q (q (w 0x83c0cf478b84e2 0x83e322878a833f 0x1782322c0130f09 0x10445a0478b84aa) (w 0xf2c1b049c1883a 0x643224b0787a2 0x743944645803a 0x2a8423f4b0f8026)) (q (w 0x2a861c6867915ee 0x11fa588c2d50fb9 0x142c5504b138672 0x63414c4b178a1e) (w 0x36c43541918322 0x2c7e13381ee9637 0x29e22b8c5a90ae1 0x98c1024b21834e))) (q (q (w 0x2cb60f5826384be 0x4c00e8019003d 0x2c3e00c8b0e967b 0x285259fc0bd0f09) (w 0x36433d4a15861a 0xc2c0124b4381a6 0x8f40ba4b4588b2 0x2d2e2e1865e968f)) (q (w 0x161a5a6c5c30bb5 0x173c2c246738ce6 0x2d462c3890f169f 0x1faa5a9c0d70fe9) (w 0xb5450b4b5581ae 0x1b43d04a178c82 0xc0431047a18616 0x97c4ce4b5d8606))))))) (q (q (q (q (q (q (w 0x11645898b42933b 0x1bcc4a68153145e 0x205a0a9c4370dda 0x172c2c24b678a02) (w 0x33c02e8ac896d3 0x1452564c29d03da 0x23f453688eb160e 0x1d7c3b384dd099a)) (q (w 0x2dc6185857111de 0x1162088c1110409 0xa9a568c43715a2 0xf441e583d70daa) (w 0x209458b43cb8a2a 0x36448088fd0ee6 0xbb43ff86f90df6 0x1fe433c46d5886e))) (q (q (w 0x1a7c37a82ef0206 0x23ac3b987490df2 0xa9c1a185388cf3 0x1a9c51780248687) (w 0x9637686f3129a 0x277a3fcc23102e9 0x19ac4cb4aa99552 0x2de6335863896e7)) (q (w 0x282a5bec8390af1 0x1c0c3c44b7f91f2 0x18a42e2856c9703 0x70412e81e88b8b) (w 0x167c0a982a284bb 0x18bc0934b878c5e 0xa7414c82c504d6 0xa7c02e8b0a9717)))) (q (q (q (w 0x1cf435486f50202 0x18a421b830b08b2 0xf419d8acc9617 0x39439187310e0a) (w 0x1374266850d01be 0x285c524859f0fca 0x33c5858a850c82 0xc21b86291716)) (q (w 0x114432a4b0b921e 0x1bb401281531212 0xa64162826b0546 0x1904312862f053a) (w 0x253c11a85889717 0xa414a81e9009e 0xa7c567826b036a 0x285c01287ed0546))) (q (q (w 0x18942cf8b8b019e 0x18bc585889d106e 0x2872014c003086e 0x2b5c2bf4a1d8c52) (w 0x15fe42282c5129e 0x6d422c879b0549 0xa5456480cf04d6 0x1f5c12e857f053a)) (q (w 0x1f1446d85a90f42 0x10dc3148633114a 0x171c01488d1121e 0x23e2014c475089e) (w 0x1d7c57988fd1626 0x167c2b685c50a1a 0x18a421b8b870c1e 0x36406986330616))))) (q (q (q (q (w 0x15fe5a1838c84bb 0x9744c7860f170d 0xc2c3148003086e 0x23f406c8aa08b8b) (w 0x1334568850f0dea 0x19e43b4875f09ba 0x236c5b8857111de 0x14ac00184370b8a)) (q (w 0x1716319830b0c52 0x1cf433cc60f0f2d 0xa40ca85c48f2f 0x1e6e02289348b8b) (w 0x23f414f88ef854e 0x1da43af8ac98dea 0x209c37682a2959f 0x15c42b584510c1e))) (q (q (w 0x10dc06980d9159e 0x3e2567c6330c52 0x1d9c35140f98c52 0x14345678ae90de6) (w 0x229431986290b3e 0xc2e288a3150a 0x29a22e2c029032a 0x1814589833900c6)) (q (w 0x9ac14b894f0446 0x10dc0a9829f0546 0x2512351c6250c66 0x290414f8b31037a) (w 0x1d0438186f51212 0x12c450a82a70e92 0x14243518451060e 0x3643f6859f0a1a)))) (q (q (q (w 0x10dc06780d701a6 0x1812351c6250392 0x2c4c32f80690b86 0x1aa447e89230202) (w 0x2b5e319873d0e66 0xa9c0318a1f0e91 0x2b5c22c84b1142a 0x1434284829f15ee)) (q (w 0x72421b859f004a 0x1a8c32086250c66 0xfdc031857e8d47 0xd841b384dd099a) (w 0x234256bc62508a6 0x171444e88cf0d46 0xa40c68003121e 0xa622784750b8e))) (q (q (w 0x15e22e2c0d715a1 0x2c8431c89d71102 0x20e2351c1a70abe 0xde2bd8579006e) (w 0xa6014844f0d45 0x1924138891516d5 0x20e650680288d47 0xdd62ee83750315)) (q (w 0xa7413a81a10409 0x22064a781a1852e 0x19ac48ac3750c75 0x2d54440863915d3) (w 0x1622585c833019e 0x70c32683490bce 0x239406f87770c9b 0x18e448a894f1102)))))) (q (q (q (q (q (w 0x189450b87eb1066 0x2de43178b67086e 0x24563178b671616 0xa250bc62f16cd) (w 0x265a48ac839122a 0x22043fa4ae995d2 0x33c0c880d715d2 0xa60148839122a)) (q (w 0xa431284d315a5 0x20e448a88c9086e 0x20e619a82a68053 0x293a48ac37913ad) (w 0x54c14f4a4f8b5a 0x2ba631286330b3e 0x72585c1ed036a 0x3e25aac4e709de))) (q (q (w 0x654487887104ba 0x10dc43980031616 0x28240a440f98052 0x287439d80cf0f4a) (w 0x1e14307810b0ad2 0x54c03a807b0546 0x1e842cf87df0f82 0x15342a285a90b8a)) (q (w 0x243c31c863b10e2 0x190449687fd01f2 0x18cc001886910e6 0x1894431886b1216) (w 0xd0a07cc4370052 0x253435488fd0ea2 0x134c4d0873d0e66 0x218c21b886b01f2)))) (q (q (q (w 0x14c5a340f98052 0x2d44339858500ae 0x6d40bd855f1236 0x11d42e28ae90fbe) (w 0x1ff443186250006 0x21cc2cf84f7125a 0x16942c141538052 0x97633983530382)) (q (w 0x28545a1802515ed 0x27d41c7825d007a 0xc1c1c6890f0abe 0x14342848153060a) (w 0x18cc00184750b3e 0x21cc2b088630c4a 0x113c2e3802901f2 0x263422940f988ea))) (q (q (w 0x265430389d282a7 0x16a4312845302a6 0x17845c082ee84bb 0xfcc21487c104b2) (w 0x1f7c26281088687 0x189421b85c504ba 0xcd449e82a68213 0xc141c1837b00ba)) (q (w 0x10dc2d483430212 0x283407c41098952 0x21a450b887281f3 0x2aaa014c02901f2) (w 0xe5207cc2d30c9e 0xaa40144343837a 0x1aec0ce8ace872b 0x3642d487bd0a1e))))) (q (q (q (q (w 0x1ea4564879c8b8f 0xe261e583891432 0xe2436a82d30b8d 0x16a4314843701a6) (w 0x268449d8b128713 0x1e5c2b643cb886e 0x19422e3c62908a6 0x54c4ca86070f4e)) (q (w 0x18a42d8831108a6 0xcdc3a58b068f2f 0x13742868a448e97 0x9645c447bd899a) (w 0xeb4384493b80da 0x1ea41d6c4530ca2 0xbba49ec6250e7a 0xce4534498d8496))) (q (q (w 0xa9a4e9c6331626 0xe3419b8a0994d2 0x274e21b89d31686 0x1be43af80f905d9) (w 0xe3435d874b0ee6 0x274c0318b430cee 0x133426e8629086e 0x3e622880d901a6)) (q (w 0xe22506c59f10e5 0x109c3fe8871125a 0x18cc2aa855102f6 0x13843ef84dd098a) (w 0x3e443184a901b2 0x1ff22a8c4f710d2 0x21cc438892b0212 0x10dc27b85510cd2)))) (q (q (q (w 0xc07c886310d2 0x181207cc3950392 0x40c14f8225007e 0x1be434f86f505de) (w 0x3e447587730e92 0x18cc00180d301b2 0x23f455040f98392 0x1a7c1e883131202)) (q (w 0x3fc566868f15a2 0x10dc26e84cd01f2 0x21ac31486330006 0x7cc0ce40f9872a) (w 0x1b0c14f85c7037e 0x19dc37a873b0d76 0x26841e5873d0e72 0x6fe31984370616))) (q (q (w 0x2c5c2ac817b0ff9 0x19a421386f511fa 0x114c438873d0e66 0x1e5c314863304ba) (w 0x13dc43484a9086e 0x21c43348aac84bb 0x426254817b0212 0x7340de805d0ef1)) (q (w 0xe3443889611686 0x143c1c482c905a6 0x1ff428886d50a16 0x13dc12e83050212) (w 0x295c21b87970c66 0x3640df88630952 0x21a40e4800301a6 0x2b4c1ca8a0d072a))))))))) (q (q (q (q (q (q (q (q (w 0x21ac314843701f2 0x82412d40f9872a 0xbbc1768ad7044a 0x1be438987330dea) (w 0x1d2c15387730e92 0x19dc1c686dd066e 0x274c03680631686 0x10dc06980d908a2)) (q (w 0x20e2084c4cd09ba 0x1ccc0dfc91b11fa 0x736312843708b2 0x18c50a850d10e5) (w 0xa9c3a486a90202 0x6d421b81cd0962 0x9457b829f141a 0x18942b086330212))) (q (q (w 0x17c5c44109899a 0x10a443887c104b2 0x23e42aa85530cd2 0x14343fe8af302f6) (w 0x1f7c26284371256 0x36406984a909c2 0x1143de405f89ee 0x17c0128acd053e)) (q (w 0x42443188730b3e 0x18942b088690c66 0x42619689f480bf 0x724001805f01f1) (w 0x6d40df405f872a 0x10dc2298ae90e66 0xf45a141bf8c4a 0x169c0f08a490ce6)))) (q (q (q (w 0xe342af89bd0af6 0x19040df8305060e 0x17c07c8003086e 0x205c284850d06aa) (w 0xa623a80290c66 0x246a0dfc71906d1 0xa7c15381b5066a 0xe540148872839b)) (q (w 0x78647e88ee8053 0x7843ce87330759 0x36449e86f5053e 0x1424286843701a6) (w 0x19043128633102e 0x21cc21b862515a6 0x3e42b080030052 0x21ca014c05f072a))) (q (q (w 0xe54319802916ce 0x17e18581528053 0x2da207cc10702a9 0x28e2083c20503fa) (w 0x2d320a9c50d066e 0x241401441558496 0x96e4ac845283c3 0x1e6a12ec6a10201)) (q (w 0x11fc47582a507a2 0x249451e4313886e 0xe5638a845a8713 0x7821d6c9011605) (w 0x6d415241e18c66 0x109e31989048797 0x114626e84cd12c1 0x1764285c3051385))))) (q (q (q (q (w 0xdbe12c836e8a1f 0x63c0f4455180da 0xcd431e4555831a 0x15d62ba82a28ab3) (w 0x53a2e3c25905dd 0xcd44d8463d858a 0x1a3e2c28583036a 0x1b0e1f283df0aad)) (q (w 0x17341f583ef1441 0xa8615087748dab 0x162236ec2f51429 0x6bc2bd474b8b92) (w 0x1542c343238646 0x14be3a8852e8f2f 0x1cc23cdcb4f0b0d 0x1ef600e80130032))) (q (q (w 0x2d023a5c3410e95 0x259c0c248398b92 0x15620c2c9af05da 0x10dc5694559836a) (w 0x2bc119826891df 0x18bc40b4233816e 0x249600682a0902f 0xfdc1ea85c114f5)) (q (w 0x24ae3b9869e87ab 0x32e06584bf0899 0x16aa25fc49d1225 0x18cc57b45ab8b1a) (w 0x24f6318891c9227 0x9ba17cc2f91055 0xbdc49a426f8c5a 0x20ae31488d48c5b)))) (q (q (q (w 0x15c2462c6291189 0x189c34045718c46 0x235631189de8d03 0x220249ac6331625) (w 0x100c0d041918322 0x100e31286ac8343 0x23fa356c6291111 0xbd438448818c4a)) (q (w 0x1c263128aae85eb 0x12c2444c2f71489 0x165c52742f785ee 0x23fe314898e8963) (w 0x2b7a3a1c6330e85 0xbe418b49678c52 0xc4e0018312862f 0x22ea04ac2530129))) (q (q (w 0x18c435148bb8c62 0xc5e31283168d47 0x1dd2189c6330625 0x1c4080498f85fe) (w 0x116439e86a9135f 0x26ce18589b29363 0x160a4e1c06d0209 0x104400949d3966e)) (q (w 0x280434f49df883a 0x28360da87789403 0x155a2bac26b0ae9 0x1fe45104a1582f6) (w 0x78c3a181028ff3 0x1bf450ec90111fa 0x28dc4e64a398df2 0x273610085cb0bba)))))) (q (q (q (q (q (w 0x2ea251bc24512c1 0xd42394a45866a 0x29261958a0f006b 0x8124ecc55f13b1) (w 0x6fc3524a4f8462 0x6fe4e1806d0812 0xb1e16382d112b5 0x22bc25c85591039)) (q (w 0x1566070878485a3 0x246a40ec0e110b1 0x1a7a42cc55f169e 0x248c16843ad875a) (w 0x2552168c50111fa 0x7417e48af8946 0xcac192839f0032 0x29a6020862c92ab))) (q (q (w 0x2a4d2c62f1349 0x163c44e4a7b8376 0xbfa550c27b1146 0xc642228443073e) (w 0x11b41a083490642 0x2aae25383810706 0x161c4c0818f0601 0xbc1b8861b088a)) (q (w 0x129c555846d08e6 0x2ab615589c49557 0x24f457789ed1349 0x268c00e493d8a02) (w 0x11fc27f8a68934b 0x64c33949ed88fa 0x2ba00bc017031e 0x19ce1978033005e)))) (q (q (q (w 0x1efa21fc43f08f9 0x216a534c25504b2 0x2ba557ca6915ba 0xf8c00c4ac9812e) (w 0x11543b84acd8766 0x2b3e221846a8ee3 0x2ee13980bb0d69 0x26da1b4c94b06d1)) (q (w 0x9b416686b581aa 0xf2e1e58586859b 0xe024a5c06d0fad 0xc3c2b64ad1809a) (w 0x25d22b6c5910336 0xd3c2c5497584e2 0xc0256bc5cd038a 0x24ac07f439f873e))) (q (q (w 0x23f419a8a7e9257 0x6d434f85891202 0x2b7e31987790206 0x282a050c0a107e1) (w 0xb1c1764ae987fa 0xff426c8538858f 0x2c2e12282ee960f 0x98410242c7858e)) (q (w 0x2c4e04e817284c3 0x23e258bc21504d1 0x166457f4b47807e 0xcd41e54aff8b2e) (w 0x2620a80088797 0x282c29b835b08f5 0x4c1804b07960e 0x104c20f8012969f))))) (q (q (q (q (w 0x2d9e30e877496a3 0x231c5b8c2551711 0x2e0644d885300e2 0x1d1a1cdc5110735) (w 0x2bfa5c3c58d0616 0x23fa57fc8d3080a 0x164418582850c22 0x172409c42858332)) (q (w 0x9c4258865291ff 0x27560db89d49717 0x2e362d4858f0bb5 0x28b62c28a2d0b05) (w 0x1a9c4ca8a2f1689 0x2a1c4354b45886e 0x8f41724a879216 0x127419f848c972b))) (q (q (w 0x186c246433f8a3a 0x2c062fe8b00893b 0x195e32b85f90cb5 0x8e081802301fd) (w 0x168e12682d30b45 0x274417689690bed 0xb4c16489448cb7 0x2bdc011867a92d3)) (q (w 0x1be437e890103c6 0x40c0518536972f 0x28e3b9869f0e9e 0xa7c0118b470205) (w 0x1d6c37a86a915ee 0x28c27f838d03b6 0xb24124895d08aa 0x2a4c17682ef05a6)))) (q (q (q (w 0xfc4cd40a38c66 0x13fc011810303b6 0x78c4a98af7053e 0x1bf438089010ee6) (w 0x18cc54980a30df2 0x2a54598895c8147 0x2554275846a83b7 0xe9410689608493)) (q (w 0x76612a85e103b2 0x242440a8b31152d 0xc0424648158c4a 0x1904437499b85fe) (w 0x1d345b2801e90df 0x7e26284d309b6 0x23ba4fbc02f13ed 0x16f42f848ef89c2))) (q (q (w 0x2d1e0918850952f 0xa16142860d1365 0x2d960c781930b0d 0x63e0c9818f0f35) (w 0x10941154b9b83fe 0x64c0c685788457 0x1b6e27786da973b 0x2e7e0c9818d0dc1)) (q (w 0x63e0ff85d1031d 0x10142698b870a5d 0xa1606d828483ff 0x14be18385ad11d9) (w 0x66414289891325 0x3b627680ec8333 0x1cc2142c6c306a5 0xfc08046c380e2))))))) (q (q (q (q (q (q (w 0x262624f848c91db 0xdfa4c9c19514d5 0xb3c0934a6b8102 0x2e8e4fa89069743) (w 0x1d345298751170e 0xc0c250849b0e62 0x17441ce8391072e 0x2e9e0c782fd003e)) (q (w 0x2e8a5d4c5ad0ca1 0x16fc1b14ba38f26 0xbfc1818b8f1566 0xd8e17786f9031e) (w 0x266c25086c30205 0x1bf40f1836309ee 0x1d640c7825505de 0xa8c03189748d87))) (q (q (w 0x1bbc081802315ee 0x2e9c3c2497583c6 0x223c24d874d120a 0xe7427b89891336) (w 0xc041c8839705fe 0x24163ac8631031e 0x63c17f830313a5 0x1ef42508a6a93a7)) (q (w 0x1e344e987b112ea 0xd8c12c82510496 0x18c43618729120a 0xbf41ce82f30dee) (w 0x63c1c8839705fe 0x137429742f38eb2 0x34c06c867686c7 0x1b0e25886508a5f)))) (q (q (q (w 0x161c2c1823b0b49 0x241624d846e8def 0xbfc18185d10ded 0x4a24e9c18f072e) (w 0x17445d1412980e2 0xe5c17e839d0606 0x11aa535c18f0722 0x129c2354ab389da)) (q (w 0xe7425387bc9747 0x2e9e0c78391072e 0x63c18082fd08d6 0xdfc04084329757) (w 0x3b4237443386f6 0x17445d58ba70866 0x1ef418082ff05fa 0x63c1c88397073a))) (q (q (w 0x3b6535872904fa 0x1ef42548a73111d 0xe441ce80ed0e9a 0xdba219c18f072e) (w 0x2043c680db059e 0x1d34219837f00ba 0xbf4535872901da 0xe5c1ce87bd05fe)) (q (w 0x1e12040c18f0722 0x2cf2076c0811266 0x2b4c06780d70322 0x134c31285870382) (w 0x12a43a6888f086e 0xc0c15480ed094e 0x1ef41798b7505fe 0x63c1c88397073a))))) (q (q (q (q (w 0xc0c4c780810f0a 0xc0c3ba4081831e 0x26bc56389b281db 0x18942d0418f886e) (w 0x10145c3839485e7 0xe5628c841a86df 0xe5e2ff860908fd 0x61e1bd818713e9)) (q (w 0x182430385f900bd 0xe764b182ee80bf 0x1c04219c2ed0592 0x217403881030d4e) (w 0x16860e88997114a 0xb2414b89630ae9 0x1a9c38082ed058a 0x1c1a2bac6330206))) (q (q (w 0x11b42f285f98c36 0x2a3a6c4a71556 0x1e3600189131606 0x1ef64598a9910e5) (w 0x263e055801313a5 0x29ae37d89090cad 0x139427583411681 0x195c4e789989533)) (q (w 0x54259ec2d51607 0x2c7c3354b758682 0x1fd258fc4a50552 0xb145c14b8789b6) (w 0x267e03a899e9707 0x1bcc5178953160d 0x6d440087f5053e 0x1a40f785dd11f2)))) (q (q (q (w 0x2e45c1805d00c6 0x236c133899f0eb2 0x22fc44988d7108a 0x229446482a90fae) (w 0x129c0d2828d057e 0x18e4499849b094a 0x70c58f428d8552 0xa344bc875900ea)) (q (w 0x18e449981a50fae 0x21fc0d040758552 0x494170428d852e 0x1a5c3ad80a50a72) (w 0x3f43fa86a50d52 0x90c14680cf01d2 0x136c29c40a58552 0x3f43fa86a90eb6))) (q (q (w 0x1b420380cf01d2 0x260405281ee81fb 0x6843ac861d0382 0x2e0c1548979052e) (w 0x1d4203806d01fa 0x129c25288a51192 0x21cc45981a51266 0x1d616282ec80db)) (q (w 0x129c45280711705 0x29642e82910c76 0x6d407ecba501fd 0x17ec2968372824b) (w 0xa9c1b48481072e 0xb2c3d6428d80e2 0x136c2c3855b1526 0xcdc48d88d10c46)))))) (q (q (q (q (q (w 0x242447e828d066a 0x1a8434f81b711ea 0x3fc31980fd16c6 0x1c44648893024a) (w 0x26f207ec85d114a 0x234446d89f90bc6 0x3f42c885930c72 0x3a423382930fea)) (q (w 0x229442e8195019e 0x22fc25288c9094e 0x1c0428b40fd8936 0xe9c0ef41258d4e) (w 0xa3646d859304aa 0xafe25388a500e2 0xb2e27f83370901 0xff41b4c4d70a71))) (q (q (w 0x2a4c3ad82cb0dae 0x18cc08185a10d52 0x229444988d70c6a 0x22fc25288c9094e) (w 0x164446c43738936 0x1b5c46887190eb6 0x2a4c0d686a50d52 0x15d410281030596)) (q (w 0x9d438385cb0c66 0xafc1b982970c3a 0x224c46b884501fa 0x22fc25288c9032a) (w 0x129c45280710936 0x19dc16340fd90ba 0x2ec58a80230016 0x1dcc49586f90d3e)))) (q (q (q (w 0x224c46b86330a06 0xafe1a588fe8177 0x188425b866b12aa 0x110423785730c6e) (w 0x2ec45f81231576 0xa24295885d1166 0x1d6205dc8730526 0x2554551852512fe)) (q (w 0x15cc31084b716da 0x2aec22081af08de 0x14ac42e88bf0246 0x1f5c0bc8b1286e7) (w 0x14e4299840709ee 0x2554354810d0eb6 0x40c10d8b6d1082 0x22943108071096e))) (q (q (w 0x2174443857308be 0x1c1a1cbc4c50a56 0x11bc30d85770bc6 0x20e44fc4397872e) (w 0x11b42398443064a 0x2c21cbc1ad072e 0x101c4c087d7012e 0x1644197870d0766)) (q (w 0xc14468835500e2 0xe9c3a688a4874f 0xe43ac81b30426 0x11b4239861b088a) (w 0x262a109c03110ba 0xe9e41f88390826 0x14e42d884ff049d 0x1d6c2b78b310a66))))) (q (q (q (q (w 0x1aa412288f51212 0x2a4c08182e10d42 0xe02122c6230c66 0x1f5c215898b0afa) (w 0xb54122805d00d6 0x156c1d384e90fea 0x7ec1aa80430c42 0xeec22f81b3065e)) (q (w 0x224c46b83050072 0x23442e8885d032a 0x10ac3eb4245898a 0x93e02e806b0706) (w 0x1d6c23f83b70a71 0x40c34f86a911fa 0x28dc0ef424f849e 0x209c5198b310b62))) (q (q (w 0x168c35086a51212 0x229403885910206 0x10d44a084ff049e 0x84c262824508de) (w 0x19ac1cb88d10c46 0x21740ca889311ae 0xdcc3198a930a56 0x204c31b82890526)) (q (w 0x22cc43980fd0176 0x136c3de87f48177 0x3f431d41df898a 0x21cc03680a50176) (w 0x2cf43fa40bb9166 0x91626284ed0427 0x11b455584431381 0xdea122c5a9048a)))) (q (q (q (w 0x22bc18f85471532 0x19a446d824511a2 0x18ec42e82930c26 0x19a414640fd81fa) (w 0x3f445280710c26 0x217405280bb1192 0x22cc0ca887300da 0xd601c803480db)) (q (w 0x296502896f0205 0x272a05dc5b70aed 0x1cda07ec627059e 0x40a122c4ff07ea) (w 0x1104482424f9402 0x3bc0788758851b 0xe5e4d688be86e7 0x3f21d3c3c11379))) (q (q (w 0x1b6036819504da 0x3f62c183eb0919 0x40a1dbc4e90fe9 0x1e5c3ba448180c6) (w 0x13c42748012896f 0x14b61a589728a07 0x15ce05e80c30289 0x22221e7c445079d)) (q (w 0x2b2c55c457587a2 0x53a2d0c47d08fe 0x1ba15ac147056a 0x38c23645a38a32) (w 0x207c09c45fb888a 0x9b435a46978abe 0x1c3628f848e8d6b 0xfd439bc6d70739)))))))) (q (q (q (q (q (q (q (w 0x2cc429c84c707fa 0x1aa448487010eb6 0x134c31286a10d4e 0x190443944c794c6) (w 0x2c2c52e895a8e9b 0xe3c1cc84f48f2f 0xe3c1f18b7489eb 0x283a3d6c5830dee)) (q (w 0x297c23d481f8abe 0x191223dc8fd0972 0x24c443944b989ca 0x109420c8644904f) (w 0x23a425781d8907f 0x28cc3c187b511aa 0x1bb437886f51212 0xb242d48641053e))) (q (q (w 0xba42e085c310de 0x7662c7863104aa 0x25c202fc05f05e5 0x210632088e90fc6) (w 0x170416482d308a1 0x18c412a82e910de 0x1704228487f8b1e 0x12d625a8ae69127)) (q (w 0x123c07880ef1335 0x19263248a06915f 0x1e2a482c4e11679 0xcfc32247178e2e) (w 0x24ae25484410f76 0xefc04082c50ae5 0x4ec03c86f905da 0x261427e884106f6)))) (q (q (q (w 0x191427b853f0a82 0x18dc19f8957091a 0x17442b087ad0c36 0x24ac1a288730952) (w 0x1eaa040c863097e 0x246c43c81c103ca 0x1744040886b14c2 0x296c43183450952)) (q (w 0xef44fb408190c6 0xcfe0d485790af6 0x1eae20281d110c5 0xb0243cc8d5062d) (w 0x9c44ea492b8196 0x66c3928b5e92df 0x2c540dd8a008337 0x1b8a392c6030c22))) (q (q (w 0x167a371c4f70a02 0x183433349718a02 0x16a42c689a111aa 0xd54312886b1216) (w 0x161402c82848ccf 0xa16512855f0272 0x160c2c280590d15 0x272e06580c892e7)) (q (w 0x24864d78ac71241 0x26f2124c2490c89 0x2bb459f49f78b6e 0x13942d1839508da) (w 0x125c220852d0492 0x1a403188f88493 0x125e283897c872b 0x25f624d84410919))))) (q (q (q (q (w 0x2e444ba822905dd 0x1904436885f0c62 0x248c3ad87030ea6 0x1912500c5390e9e) (w 0x1e12502c5230a4a 0x9c17a4a2581de 0xbd61c7835e804f 0x1ff424989651449)) (q (w 0x2c321afc4f70a0e 0xbe4229496580f6 0x12644c84a3781b2 0x8c33b49918882) (w 0x2bdc169822712b6 0x1adc17682ef16b6 0x1ed437c869f0dea 0x217c31888e909fa))) (q (q (w 0x3c43fe803d10da 0x126420d84f71322 0x89e439844110c6 0x1ed40a586b701f1) (w 0x292c4748841058a 0x19143fe846b077e 0x146428f853b0a82 0x1104296864109ee)) (q (w 0x92443585a90c46 0x3e64388a550cd6 0x2aec19780bd0721 0x12e21c8c44115da) (w 0x1e7c41183910776 0xd5407c898912fe 0x206c04082490a5a 0x295433588710882)))) (q (q (q (w 0x926073855881f3 0x25fc3cf80bd05fd 0x19041d4439192fa 0x106e17a832e8753) (w 0x58c1aa80f11236 0x2bb411386c506a2 0xea2113c44108d6 0x89c12487df09b6)) (q (w 0x3e452a866910d2 0x13141d4422789ee 0x19a443484f7044e 0x196a113c0f914aa) (w 0x2bb43f183a9898a 0x89c4bf83910492 0x196a113c4411036 0xd2c32284e90fc6))) (q (q (w 0x2e4a124c4c512fa 0xf942e48589036a 0x281425987fd0c8a 0x89c16b846d0492) (w 0x295407c866910d2 0x3c451240f98882 0x45e08b8a9c844f 0x2372124c5070a65)) (q (w 0x147432243e589d2 0x2bdc53d44998a32 0x126c07c44b9853e 0x154a28cc87301f3) (w 0x2424414455982fe 0x8f42d2464591ea 0xcc1df832c8d8b 0x21ac2d48a868f3f)))))) (q (q (q (q (q (w 0x26ca411c8f5129a 0x253418585a9144e 0xfdc4b0484191ea 0x1b441b585db045a) (w 0x30c0a3436b84aa 0x30e22488310922 0x79c2c3837114f1 0x293a0f3c55f03ca)) (q (w 0x2a5a248c2b1042a 0x62c4e6838f07be 0x1c1c30e880104be 0x1b2615489c50d92) (w 0x276a400c44b1375 0xb543f348dd8896 0x15e410f829a92ff 0x283c17e4989835a))) (q (q (w 0x274c3ae457b8af6 0x15ee2bd81af0ebb 0x266201dc0e50075 0x27bc3ea4287850e) (w 0x14445c7499190b6 0x37c072875c8a23 0x1f1c56e81dc9377 0x276e4aa85768f8f)) (q (w 0xf0e1e183bf1379 0x27be2e782010435 0x1ecc1758b4b12d1 0x1d0451787030e12) (w 0x2582507c6410e92 0x286647481551432 0x289617f82fd06fd 0x19dc15186111269)))) (q (q (q (w 0x23b414f4a279226 0x1a6634c88f901ba 0x19b4297843b1365 0x18c03486b90d76) (w 0x19b651b83da80d3 0x2bcc06980d911f1 0xbac10586528d73 0x273c51e420b85a6)) (q (w 0x1a1a476c2d505d6 0x4340b94687886e 0x45e13c8116939f 0x1eea51bc27d0051) (w 0x129455944a38946 0x1e25380068f77 0xf92527c63116d5 0x189454d43e58886))) (q (q (w 0xe6e317839a94bf 0x1dc207ec34b01f9 0xe3c5ba47718b32 0x91619b824494f7) (w 0x23ba4e6c1f91399 0x11dc1e548ef81ae 0x76e59581da8797 0x11de2ae89b90569)) (q (w 0x9a4dcc26d0d1d 0x9e22984571656 0xbfa543c31b13ed 0x28b254bc34915aa) (w 0x8be2f88585045e 0x2856273851b1429 0x2a66087810b131d 0x157c59081a716f9))))) (q (q (q (q (w 0xe3428486609537 0x12bc32a46478c8e 0xe5408144af8c86 0xff426846439206) (w 0x18c5a180fe89a3 0x10dc4a046618206 0x189c141490389a6 0x2ad414d4ab384da)) (q (w 0x540424ac79376 0x190446a400f801e 0xab615682a291ab 0x207a4a8c55f12a1) (w 0xd3c47f481f835e 0xc0400c89f511ff 0x11bc1e783c10886 0x62565c55f08e6))) (q (q (w 0x23fe2af80bb11fe 0x27a2396c72d1721 0x15d423e49e981c2 0x28c22bac633054e) (w 0x1d045078709044a 0x167c284850d0c66 0x137406c8aa69463 0x114444862d0b5a)) (q (w 0x243c4518a31054e 0x167c14f850d0a12 0x21d444f82a9114a 0x9cc138860b086e) (w 0x1f0e3e1826d10c6 0x1c2403380d904b9 0x2582033c8890c5a 0x1c0c48487090416)))) (q (q (q (w 0x19c15387490e82 0x143428481b70376 0x189421b859f053e 0x21d64b6872280cf) (w 0x2c5407f852f0739 0x27521cec6a90e06 0x9cc138860b0416 0x21fe43f88d492db)) (q (w 0x28c620c851d0aa5 0xc151896d053d 0x514248817292db 0x26ca553c6c10216) (w 0x1c5c3e84ad5886e 0x2d7c46689d48e2f 0xa8c13882550b1e 0xeec0a84aed95ee))) (q (q (w 0x1a3414f4b0786f6 0x139c26146d18da2 0x12cc2794b0d821e 0x422279c14b02de) (w 0x1bdc3ba838f001a 0x34c4f64b138abe 0x2d2407f810314c6 0xad258fc633086e)) (q (w 0x26f42bc879f0346 0x2a6a0d1c55f08ee 0x97215ac55f067e 0x1c431485911082) (w 0xf2441582f884bb 0x1f44293860d0e4a 0x253447a87191366 0x218435086a509be))))))) (q (q (q (q (w 0x1c41858591020a 0x133426e868288ef 0xd8c57e836a89bf 0xc2c2c886290b52) (w 0x1e9447a877f14da 0x1d9c4ca88c50e76 0x258c4ea86ce86d7 0x20ae0388afa8d07)) (q (w 0xf62536c1bb053d 0x137c2b482530c9e 0x26cc1ed83c90c1a 0x1cf43b487d10a4e) (w 0x21f4415825d0e3a 0xc2c2c886291172 0x66443385610246 0x137e5a18af487b3))) (q (q (w 0x159426e860d1341 0x7242ad87749367 0xf2426f803d066a 0x1c74293887d0fa2) (w 0x2bd618583d91056 0x16a4207825316f5 0x1b4c3978af50ad2 0xf2426f80451366)) (q (w 0x1da43e88527118a 0x20ac091871d0e7a 0x1c40cc886707b2 0x18a42b088b910fa) (w 0x23820ccc30b0b22 0x13fc39b43d980e2 0x2cc41ce440f89f2 0x1cf44ca87a7073b)))) (q (q (w 0x1cbe312885f10da 0x2c8c3a8874d0e11 0x10dc39784530746 0x1cbe43288670c4a) (w 0x14bc39bcb0b12b5 0x1c0c3548a95162a 0x10dc22b885f10da 0x219c43286251662)) (q (w 0x1d6c063815a8e9b 0x31e43288670e9a 0x254c58a8b7f02b5 0x31c3d487a70d52) (w 0x21b422b80d301b2 0x219c312843710be 0x63c72f10ca 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,67),(3,1031441426616492230),(4,972891332455571592),(5,207993875794555023565875363844),(7,109962438271113),(9,119860593524869),(11,14362935459),(12,119860593524871),(13,1013428677843869843),(14,119860593524883),(15,532373460936253588940776022109),(17,2293765),(18,6308121575647700780568141032341524),(19,517285692262654453228993308250002845958216),(20,6235476935654773530676),(24,125355601207437),(26,990910679572848773),(27,8449626715836416032917),(29,59244043621148172366184581),(33,16846135482),(35,13356032097),(47,32644834507276464908025929),(48,153934379515911),(50,99135754523020228232028167),(51,421971238951113221465172000898493924581394),(52,102769504914180970155360265),(54,11073994836),(55,999919528296767638),(57,178283314408939000453610389508),(58,2621629),(64,8302003206052813275188),(67,109962438246537),(68,8412688192242479177875),(73,4422080338314117699579800034803847),(74,67132504866394728991300475714307088390),(76,544759509646406076895413289100),(80,71939277558301698171330695),(81,477434892654231569),(82,522450545680875528),(85,1080983771162443888),(93,1085493419445952708),(95,13577312605488242360361),(97,544758907212818263323842863244),(99,841863912067638158110516215849),(100,8338874176205183230107),(101,117661972979867),(118,891805094995083396),(121,15680241429891399680048),(122,14362591383),(124,968391029953650740),(126,1017932277471658191),(131,8892348559309915103394),(132,72543998803593587167133828),(136,6420241645857810899091),(138,18791079953),(139,968376734893375635),(141,65592084914379326806704292),(143,1711434936395636781),(144,10551960999658220937245),(145,1026920227353051177),(146,2301981),(147,7919337522),(148,1261054629807300649),(150,118211258949768),(155,62870636581021727692275848),(156,15973785798),(157,972891882211819653),(168,68916741666351189388239046),(169,572004987136761929),(170,13577375657532561621039),(171,13577312605488242302993),(172,62870636590030026458628232),(173,193520556818517),(175,124259915194503),(177,972895731106242695),(187,3407880),(193,69825498636336),(194,69825297088550),(195,72543998803595785989046468),(196,1585329197751640141),(197,132504440135849),(199,3726634162791054123028),(200,6789217066326523355284),(204,7895661374394757357609),(205,287234733948715503537556365317),(206,10773132750418941878276),(207,10773389486384832880644),(208,6936804533563708219540),(209,39881485090104410153156562367047508116),(213,50583239688212),(216,8707894651362471149736),(217,1026915284316102788),(223,4169432575156477394961),(227,105014636109975),(230,1540401512231657554),(231,17248944225),(232,17181614281),(234,131957436063918),(235,16107962584),(236,38387564214362224923582502),(237,14611532850166011494446),(239,65289225950373755182809140),(240,761166618121920597),(241,3449113),(243,1031434828002959497),(251,1806001728584532012),(254,102266125492391),(255,4169419077553345962057),(257,2353026940507877404997256078737476),(258,102266259734690),(261,1711543788449464365),(263,15237542093418371104827),(264,107598678058756990325727277),(265,5755951666680084267049),(268,828761849185280148),(269,16846110906),(274,20804149295),(275,7932910687049342812212),(277,68010268680581848243609745),(279,8892402629996858441896),(281,594274089346039146732810502280),(288,7010555477762455486575),(290,53332153065545),(291,2576168112700828905866535981408297),(292,1585336894333091871),(295,64874541793288),(299,1720563082667499607),(301,15532680978203457241156),(302,4169419070954866548756),(304,8892168410377017901201),(305,1085469776657326242),(311,1387155418501308469),(317,1080989261941514281),(319,1017933926738911410),(320,11363649245956354228265),(322,77380034136963377419436192),(323,62126433837064),(326,118211795779732),(335,2539558),(336,8818561598410118725766),(339,188022327492678),(342,170432221651003),(343,1010191111911895880212456988738),(346,72543998740536593971847337),(351,132506520838351),(352,124258908332187),(355,1819630178432000029),(357,436896997912944648),(358,7785062429),(360,227057674756183),(363,972894631594926228),(366,12685050031),(367,12685050012),(368,4026925064),(369,210015244525655),(371,1564830),(372,38387748713333109763645488),(377,36876222449880256695910473),(378,123160269267102),(379,262470492369558262365773406226),(380,32039670540121858879045636),(381,27112800355),(382,887298196832829572),(383,896305396087570564),(384,950348591616016516),(385,124804368744580),(388,266401423530833523479219857332663364526229284976967724),(393,846844681832336556171603361796),(394,11953868506667541897220),(395,462801633311871894194208710472142482882564),(398,335889),(401,1031448572972146821),(406,954875284611965060),(407,1026932878649892996),(408,1026937276696404100),(409,1026937276964839556),(413,1468216364308684806),(414,812187197062818173496804843588),(415,8855468603952415973509),(417,27716345863),(419,572017632325533727),(425,963883583378350214),(428,1711434936395538477),(431,35893517101969257939760145451941879860),(433,114860497171839578979016777),(434,124259243991208),(436,193520556703821),(437,485972403691118926742476859359091382124585),(438,572017632325910608),(439,4169419077552741883974),(441,968361341193584766),(442,8892308035160411332777),(446,2353039321721917269672125079879748),(451,8449626718586067517589),(452,572020930659450940),(453,2539687),(454,15053020595190753755202),(456,8191322759755786788996),(458,1787969188669833225),(459,117656200380469),(461,8523538463),(462,1072170926254124765078595584041),(463,65894242622850078675615876),(467,125908914118852),(468,14832099388),(469,208914994790459),(470,18858303541),(472,126941195970631135958433804),(475,995415928467341340),(481,15369609357),(485,11437999191448349106226),(487,972894630655205523),(489,13577312604388730724423),(490,38387564205347329960124464),(492,3579091739247060000788),(493,1531274456545656852),(494,118211460276420),(498,9224371956382870790301),(502,125908511432872),(513,1878054376632254524),(517,13356032126),(518,63779258466349),(519,6490633545776819435165114780041257),(523,2621493),(525,68917036863791566125514884),(528,25568968752),(529,77380144799411770892746909),(531,5839167541),(535,69825162870822),(537,222122824515625),(542,4353868502242530386007),(543,1540295950055694355),(550,981902380739747986),(552,262471398990104467996261335084),(554,1842030525603495980),(557,99136086627470547662479430),(571,32040260844936665711747092),(572,115465033918165533218979919),(573,227064318509143),(576,18791079943),(577,20805697762),(579,3121493),(583,8191327264454925795460),(584,105016045478050),(587,572010485164671007),(588,8302039254097393516596),(590,1022439175701061830),(593,1013427028241260745),(599,1711431636451287100),(600,34156176199688194714189870),(602,1126025815756857522),(603,124258102870167),(604,6287839156371166597503188912480260),(607,123709756727497),(608,53332018757661),(611,32040113270984077713154079),(616,1585320400853246025),(623,25995041419526865906999302),(633,304928229441126236496427224964983665311884),(634,123160135065756),(638,27717001310),(641,995412629462950021),(645,15368822853),(647,111229624522298881059979333),(648,572017631654445087),(650,2555846082366163931527589801771038),(651,2621469),(652,118211795648564),(659,12101519016052702871593),(662,1013428677844287695),(663,1824004582758588422),(664,436900846270316552),(680,508946894093975569),(682,101166882300067),(684,68010268698602297355378833),(686,16108069005),(690,13134550210374361784393),(691,131957436039345),(694,107598678045244540498288645),(696,13134590744420476813348),(697,6936696433976968110220),(698,846783026726225687224508809222),(701,594280438199043157025853948038),(703,262470492295739762522475110406),(704,21475229725),(719,8523595863),(720,4103802676979627215526598036974375003174076457),(721,1013430327178879126),(722,131957436039342),(725,13134590742770001485897),(730,2271899778577775274351287710793772),(732,1085493419445756077),(733,131957301805228),(734,130307430383788),(738,522465391235596317),(739,21475762193),(743,131957435981998),(750,1085468677011480712),(759,9445818464106672685228),(763,2539637),(764,15973638241),(765,990910679572979859),(770,19948973304261589440970756),(777,17181712597),(780,2751528967),(790,2878016373705731522564),(798,8117288054694178029629),(801,5679389157832559521316778461904914),(802,15385071003414905258044),(803,8276168942867644245295767698899010),(804,210015244501051),(806,9482711931910173827207),(811,208914457788476),(812,36876074875927665878343721),(813,8523579452),(816,1842126184927273026),(817,210015244632158),(818,227057674862686),(819,6896583820305645474717058562859060),(822,6896306499370610955911932102082566),(823,11208220680),(824,69824827228191),(825,564563529583925776382690467982),(826,32038674249289998237229062),(827,1823994134176776196),(828,29059104867),(829,1842008532686258180),(830,7748447747163028619411),(831,47834460635165),(832,208915397443637),(833,549945488530273530424690669924237950730244),(834,999917328065151126),(835,531472590490353702),(836,3547445),(837,101716705206406),(838,2548009),(839,1071980961967259698),(840,4686004479957905686613),(841,69825767153693),(842,3350799),(843,15973785726),(844,8052884220101976817372086239641604),(846,3318037),(849,4685995472758717956155),(851,3514649),(852,3547417),(853,131957301805245),(854,257522056942897136030431387656),(855,1013428127752511638),(856,29059063849),(857,3383583),(858,63775701377053),(859,3547423),(860,32039965697034236815646726),(862,3350821),(863,32038415994872966303506438),(864,8191075032088595030158),(865,63140804540991394129941170393159516206),(866,131957436039359),(868,40047821151071299661312038232676081761),(869,8523137032),(870,67077994717213),(871,10920940906132697063462),(872,508946893288841254),(873,14499618272979467206722),(874,1076474121133744278),(875,14942340130748496445506),(876,16175079640),(877,68010268680581851062206621),(878,262470492295739760873408970758),(880,125909249663140),(881,534853572882535417735501570100),(884,972895731106177159),(885,66499000599473590939918484),(887,3449143),(890,3547447),(891,131956563624134),(897,3547457),(898,3252551),(899,15973761121),(900,1878068120661958733),(901,3318085),(902,68010047315125724601565316),(903,3252585),(907,279807093713003214743483785257),(908,3481929),(909,186922815889437),(911,126035018231867610875183154),(912,127243944051482240049889330),(913,14610298737421724516418),(914,5570371591),(915,846777897163571333),(916,756685010740740136),(917,1026900988382969956),(918,69827176546364),(919,529902416523847099285080801321),(920,900800198816596040),(922,2793520),(923,14906410421716085211177),(925,3481957),(927,1013429776953188487),(929,1540401502701559815),(931,126034686127415642915774532),(933,132505044328614),(939,23689920560),(940,80273342496894),(942,131951194325124),(944,1013431426488451100),(945,3449189),(946,828761841332428821),(950,963850593599782998),(952,4132570614954423861292),(953,27716730967),(954,124258102870150),(955,1008886589873487968),(956,311304),(957,12064648055249806393410),(961,3481969),(962,810728206269186100),(965,13577312604388730732585),(966,93694961131920349772955652),(967,557135889458790364289495687303),(968,1720444884026662943),(969,62129185398825),(970,1711434936194211900),(971,53171695959888906963146080612499423273),(972,25703661618),(973,131956563361958),(975,116561655931021),(976,508962288934920209),(981,77379111579021729294065716),(982,72543961910107639308165318),(988,4624854909797813294788254985568404),(989,1013427028241186973),(990,66498889955036294218940468),(993,93700052955779770383769672),(994,1026930674659663941),(995,89469365989437036803989542),(997,229254953082957),(1000,12101519022650443767849),(1001,116011765661830),(1005,7859141737249454235781),(1008,549502932723941405),(1009,12080873533),(1016,1720444884563640414),(1019,7859209291242790887558),(1020,8191151593832687255694),(1023,491540),(1024,1017935026518900883),(1027,2751627281),(1031,302092432161058292111248040004),(1034,69288159443514898147924996251183497262),(1035,69825297309781),(1036,126034501659974905484714052),(1038,66498779238544706425299091),(1039,125908377051269),(1040,950360688592978068),(1041,69290634164908794112155960301735804948),(1042,1878058225996832845),(1043,3651120964902554253792421427445808),(1044,114861087431616193937047612),(1046,14021128834667986427981),(1048,972895730300788883),(1050,7564052382712339865754),(1052,1085498916467212414),(1053,12544240884268099248157),(1054,99136086640987943144554504),(1055,8302016732799110881332),(1056,1032477055782208564062583332884),(1057,2353017033360195295243216618029064),(1060,69218825511269061470101669),(1061,572020930055208989),(1068,131956764688550),(1072,414377899525832712),(1079,572019281861509168),(1082,693278461854829523738739359785),(1083,436895897662758920),(1084,284380816829393035807074161482194311153508494929346564),(1085,31435650392705809278074888),(1087,7707630120313678816456976514793513),(1088,1878068120527716429),(1089,10921224649951651635236),(1091,7859218307238809895077),(1092,32039854985043498058178566),(1093,154487222845510),(1094,123314603042287727034376258),(1095,1008926177124515936),(1096,64079746868077093224218708),(1097,21103786620225480808157291788160581676),(1098,170443093188649),(1104,7969930299079226695815),(1111,8191327264454925869188),(1117,69826371133527),(1122,1531279404750774345),(1126,10920940921525658525704),(1130,1711437684973281372),(1132,106397573658627413568462856),(1134,1017933924859789459),(1135,68916741666347340694356100),(1137,53332622934036),(1138,6936804533563372576901),(1139,210015244697694),(1140,25636626526),(1141,1540295950055694421),(1142,572020930524872733),(1143,63777513578525),(1144,8892303531561723240583),(1145,20804714579),(1146,3416421),(1147,3023205),(1148,1787965337157812228),(1149,169330495422517),(1150,3383639),(1151,1085493418909008007),(1152,3383607),(1153,531478088652611669),(1154,508966137225355293),(1155,1026940575633997924),(1156,3416445),(1157,8412616116498780954676),(1158,7564052382712138514580),(1159,16175079608),(1160,15973376166),(1161,20804460563),(1162,636370399534764111768399028393),(1163,15089936610131060293671),(1164,188022797295667),(1165,15369552038),(1166,20804714549),(1167,105015374364819),(1168,35062243361593710348673044),(1169,3383679),(1170,8818561598410118725765),(1171,6936791021115222950025),(1172,56826191963905616159858828),(1173,1017931177758515355),(1174,69824827531295),(1175,7969952822025367494789),(1176,314471832996706020669338026032),(1177,14496997545),(1178,1540278906820042759),(1179,977380080823631924),(1180,6896583820305423996690734640431124),(1181,7583899665),(1182,69825498636341),(1183,436899746759016496),(1184,4353868502242530353234),(1185,3137889),(1186,2576128491667288936085707345477676),(1187,29058629680),(1188,14056941434712359321620),(1189,79173293514761),(1190,3416405),(1191,851279847053607069),(1192,125908511432870),(1193,3514721),(1194,1031444175731146949),(1195,972895731106521238),(1196,3449173),(1197,1819512527466643500),(1198,1783483730447679532),(1199,23690469470),(1200,262470492037476332793191841836),(1201,1819512527466668073),(1202,62870636635070971340005509),(1203,881516070503235683983752314957),(1204,314468810017979606455774847022),(1205,176479535513638),(1206,940931155359970993492050911236),(1207,262463237486290336104581316612),(1208,8523620439),(1209,130857051824305),(1210,127243796423462813197254700),(1211,846777897163399315),(1212,959370087072440467),(1213,1013430327178879174),(1214,122060220833990),(1215,116558702215229),(1216,15167725703),(1217,15167963247),(1218,972890232944377992),(1219,3416373),(1220,8449626698792509481108),(1221,1085498366040055973),(1222,21475762223),(1223,8855419053362740609158),(1224,11806997163453323280444),(1225,815249399021543461),(1226,3514709),(1227,17181352105),(1228,175929444237353),(1229,67103352950414751847989380),(1230,8892159402078050238597),(1231,828759099802001543),(1232,12544240884268099321929),(1233,9224371956933029240979),(1234,75566055071188231870718099),(1235,15839568036),(1236,16175079639),(1237,3407932),(1238,5838962741),(1239,153936527171604),(1240,35061985084652082872786964),(1242,2531388),(1243,522450545680990228),(1244,1071980961967259701),(1245,1080963426908545158),(1246,15839568068),(1247,9482698440355429875888),(1248,1013429776953188478),(1249,153936526999569),(1250,14295834808),(1251,1080988170349756551),(1252,16846151855),(1253,68312204969552183779631259),(1254,72845676766096442214703273),(1255,67102393593621030745907342),(1256,69826773745724),(1257,80273342496881),(1258,262463237744544753136515039236),(1259,9482657902458339401864),(1260,125908377215140),(1261,8707894651365021622478),(1262,277332120402534598015944507438),(1263,1013429776953188485),(1264,14496989352),(1265,14496989225),(1266,3449175),(1267,3449161),(1268,990910679572783251),(1269,977399327914262568),(1270,6936876267617803863193172152754180),(1271,1130535463906132167),(1272,15973638342),(1273,4686022498754461679708),(1274,1080989819818574020),(1275,132506520756420),(1276,15973785697),(1277,3449129),(1278,959382182505381981),(1279,124259243729031),(1280,445696801116592388890717225004),(1281,8855468603954362417285),(1282,8228216242956611608628),(1283,210015244730462),(1284,31435281412784490321313800),(1285,119687567288493311217205314),(1286,1368072),(1287,56993226477485937149786060586297606192),(1288,1540295949585793075),(1289,170432825540646),(1290,9445746396065931976861),(1291,69825498636373),(1292,285881051003123924546385445212351719305101947429142572),(1293,977398781112287329),(1294,231474914320391),(1295,29058301960),(1296,8191138083033805144206),(1297,393254),(1298,65289410579971019784634500),(1299,1002834806416247871752335015940),(1300,1022421581635739802),(1301,95668787273862),(1302,130857051734184),(1303,3514711),(1304,68010194893611054184792209),(1305,3481897),(1306,123323420617485105863835714),(1307,6678482521300979605589),(1308,21542658055),(1309,15973761159),(1310,1711437685174534204),(1311,107598124629397786098835497),(1312,21475762221),(1313,28723290165),(1314,12101960436988187844616),(1315,1445720357411110982),(1316,8449626720235536687237),(1317,67077994807356),(1318,63775231590420),(1319,210015244632123),(1320,9445818464106672947404),(1321,1585329197751697481),(1322,17181630677),(1323,98966516178965),(1324,21475762217),(1325,123708548481192),(1326,122408425186410819356295234),(1327,208914457780309),(1328,14430052536),(1329,18791079977),(1330,8781668115761466032332),(1331,95668787273879),(1332,92368641335345),(1333,176478864769084),(1334,20804083719),(1335,8191250680721137983623),(1336,6174711861),(1337,6510256181),(1338,69825498636358),(1339,75564874335441879278280861),(1340,15369535652),(1341,8412688191693260447945),(1342,126045754227898115567419430),(1343,1540401504782573638),(1344,20736802824),(1345,3547433),(1346,1080989268317151304),(1347,132506520756425),(1348,210015244443679),(1349,1013429226996031622),(1350,3407920),(1351,7969930299079092674705),(1352,468414496642506790),(1353,64877696344151),(1354,1711543788046614573),(1355,619038332032077601221171757188),(1356,72543150154257864512987270),(1357,8449563658843288051844),(1358,7932901679850289528979),(1359,10920940906132697063460),(1360,1080989268317118505),(1361,968373436358566035),(1362,1022420481855627428),(1363,4503133211751977227388334988443788),(1364,7708197097758624171286529229684804),(1365,990909029970157716),(1366,117111478714536),(1367,131952670801969),(1368,1080949679992774677),(1369,169328817643540),(1370,900812295524917382),(1371,2695449),(1372,807226369961993509482862608425),(1373,120960709206164),(1374,846776246755033139),(1375,12544308441011691626564),(1376,92368641007625),(1377,1022418282630906004),(1378,2547720),(1379,4868273537718307098832657213104262),(1380,62870046294216368882516103),(1381,4807498117893292049611821696581764),(1382,1076480171736342663),(1383,990912329042010308),(1384,7969930299079226876039),(1385,522468140014780436),(1386,12544240881519320178708),(1387,124258706907271),(1388,178284826525543290864759021572),(1389,972891882211311751),(1390,131951059410985),(1391,15972622344),(1392,572004987136606237),(1393,138004682817702),(1394,109961632350269),(1395,137454323122354),(1396,980480551227337205491681534018),(1397,63475284052849770200481939),(1398,51513588722096176306386513598047641608),(1399,188574767784023),(1400,572022030372397141),(1401,14610298739071461736514),(1403,20804714515),(1404,2891784),(1406,1711431637323448379),(1407,13577884560991651110985),(1408,208914457788467),(1409,508966137695273001),(1410,564566552341255224669725327508),(1411,68916926151808524284928198),(1412,8117540287063797440645),(1413,21475221545),(1414,75566165760667020611018909),(1415,981897982156013608),(1416,92369446215720),(1417,8855468596256908558504),(1418,18790817799),(1419,1080967826297438376),(1420,122060220833993),(1421,1026919677798555669),(1422,3137817),(1423,12618834007645150158889),(1424,125907236200617),(1425,193520556744784),(1426,208914994782268),(1427,1711437684973281340),(1428,114856365533520330727522364),(1430,72844643581776435227148424),(1431,7969961829224622055559),(1432,208914994659387),(1433,14093884496544902029359),(1434,8117540287063193264261),(1435,210022760964190),(1436,881448370804924729784841445381),(1437,77380144799411771899379857),(1438,508966137695117341),(1440,119860593524862),(1441,1842018981268070406),(1442,8701445908878597832046021211340820),(1443,8412679167448890220630),(1444,153937332477957),(1445,14093884496544902553647),(1446,111225861386506744799559727),(1447,65894242622850079749456006),(1448,1085487370991116421),(1449,85770363379733),(1450,1013431426018943123),(1451,108312969494662),(1452,972895730502500488),(1453,2621499),(1454,9224173766658688598148),(1455,10920940921525859852293),(1456,118211795820694),(1458,1622179),(1459,108863665012870),(1460,132506319184038),(1463,68916704534140921744228452),(1464,7583637512),(1465,131956429201577),(1467,2302000),(1468,16107962552),(1469,468400752277372936),(1472,1080987069294379104),(1473,1548296),(1474,3137544),(1475,85770363478109),(1476,393224),(1477,63140804540991394056100144305320386606),(1478,13577312605488040771625),(1479,69826371108912),(1480,210015244730478),(1482,16040583354),(1483,1842148727130177542),(1484,68916741670855888258367620),(1485,1966243),(1486,15839568035),(1487,15369609379),(1488,7919280178),(1489,990909030104375492),(1492,14020074998953056895053),(1494,10367592637564782788676)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1556958 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e9c0ad8b31081d 0x25344ca87030ea2 0x189439780c70e7a 0x219c42f886d10ca) (w 0x16cc53582f0818f 0xda2207c24d05a6 0x13fc27c838d111a 0x12c45254369946a)) (q (w 0x170426785fd04e2 0x1cb432d81270b86 0x133e16a862f0c82 0x1cbe317858f05d1) (w 0x1d36164842115f9 0x156c2df88830b09 0x1d8c3c1856b171a 0x1ea43d187a51506))) (q (q (w 0x188c2c7811f032e 0x167a415c6410b52 0x217c3c583a5128a 0x219428c88670b1e) (w 0x1d34415886d0b86 0xe9631185a904aa 0x2a0c47e8b5f144d 0xe943c4877d0dea)) (q (w 0x217c43685c312b6 0x9543a6882b0b1e 0x219c31786230b52 0x163c17488650a32) (w 0x1464433862f04aa 0x296c43143a590ca 0x25821d2c1c9074a 0x744123886307aa)))) (q (q (q (w 0x19ac26484d70a02 0x174442f886d10d2 0x219c439862f0c82 0x21942c783a50a32) (w 0x954439874d1056 0x15a21d2c6230b52 0x37403043d591ee 0x1a7427b843f0cee)) (q (w 0x2d340bd895b0aa6 0x23f43c187fd16be 0x18bc33886a91506 0xfcc3d4879d0f4a) (w 0x3e449888d510ce 0x13b4439882b0e9a 0x21b42528b3d0fbe 0x16a4311858f10be))) (q (q (w 0x24c2264c86504aa 0x1744439866b0f56 0xd24450467790d2 0xe9426486768d3b) (w 0x16a4311858f10ca 0x279c3e843a584aa 0x16a42c785e10f02 0x88c08887848993)) (q (w 0x115401e808d011e 0xb4c47c8149029e 0x2bcc1c682c50592 0x33c59c80d3098a) (w 0x210440c88c51052 0x206c4a688f51212 0x188c2c7885f10da 0x114422941118b52))))) (q (q (q (q (w 0x1d9c1b589950592 0x162c17c855b0ad2 0xcd402285bf045a 0x23342938b8d036a) (w 0x1c543bf8b5f0d9e 0x16a4311858f0d8e 0x4421b5c07104aa 0xdac4208a5702fe)) (q (w 0xfdc20488690f82 0x242c264840507fe 0x158442f886d10c6 0x44612a86230b1e) (w 0x219c12388930e5d 0x154c439808109ee 0x16a42c7885f10da 0x12a4262835504aa))) (q (q (w 0x6e45bd42478222 0x1ac1c684511686 0x91c0bf87c107f6 0xb24169886908b2) (w 0x206430086070c1a 0x21b42b488290e8e 0xfcc12a862310be 0x20b42d48a5f129a)) (q (w 0x6e62c788f51212 0x31e22784d3018d 0x12a41c1805d1711 0xc141ee80c710d2) (w 0xfcc08882550372 0x16a448287df151a 0x16820dcc255074a 0x188c41342478e22)))) (q (q (q (w 0xfee2d4858f04aa 0x114421b862f08f1 0x21cc0408b0b10ce 0x21b417882c905a6) (w 0x21a41fd825510be 0x23f449189531646 0x1e243be87870e06 0x4441aa81b90bc2)) (q (w 0x16a42c78255074a 0x1c2c52f83148223 0x6e61d1895b12c2 0x12a449b80c710d1) (w 0x2192063c8630942 0xbca178c4d30a32 0x21ca179c5b109ba 0x2e4218ac47f0c5e))) (q (q (w 0x21cc2df83a38c82 0x1ebc23f83350b12 0x193c4a343a58e82 0x183c23f856f0e92) (w 0x8941518337033a 0x181435d838d03e6 0x3642978b4309ba 0x24e422988c501a6)) (q (w 0xd5442f886d1216 0x21ca0f9c86b0c46 0x28bc3d9822d1722 0x182c13883590cea) (w 0x1bd4311886d0546 0x120443586330e92 0xe9448487490d52 0x21921fdc633036a)))))) (q (q (q (q (q (w 0x19a437a861303e6 0x22ec5c888690f6a 0x162443985bf0c82 0xfec23f8935066a) (w 0x6d41d288f5129a 0x8f40b941f38c66 0x16144e585cf047e 0x18ec0da84a51236)) (q (w 0x21ac36887df0abe 0x21c40888255099e 0x724155847510be 0x167c280886909ee) (w 0x1f040be890f10e6 0x140418e87fd10d2 0xaac439839b0b3e 0x31c4f141118392))) (q (q (w 0x2b6434340c78222 0x21ca088c6330ef2 0xfc57c43fb92e2 0x257422a88f906d2) (w 0xb2413881268813 0xbbc3168a4688f3 0x444204824b037a 0x103427f80d301b2)) (q (w 0x134c21b890315a6 0x18cc23c80a30c4a 0x254c5cb83688223 0x288c38081bd0813) (w 0x1036319824b05de 0x102631984090e01 0x244c01181110d31 0x1d4c37a86a912ea)))) (q (q (q (w 0x115416a83690eb6 0x31c52082ed12ba 0x217c206863308f2 0x2874204411190da) (w 0x444240c6f90dfa 0x372088c85f10da 0x3fc01f80410d0e 0x400286330206)) (q (w 0xa8c0228a108003 0x1a7c48088fd053e 0xb540fb869b0002 0x290417782ed0496) (w 0x631984791472 0xbbc002c24b0ce9 0x1c0414f8a41007f 0x21b434f86a71202))) (q (q (w 0x21e2020c63308f2 0xa43848af306ba 0x1e341e888f90c16 0x253448489130546) (w 0x1be437d89010ee6 0x211c42f800505de 0x3fc081863308f2 0x21b400080410046)) (q (w 0x1616982d5018e 0x18cc48088fd14fd 0x37437c803e81bb 0x43198479000a) (w 0x1616980c710da 0x11b42a98443107d 0x219427b84a509da 0x5fc47c852f087e))))) (q (q (q (q (w 0x1f044ae895b145e 0xa7c12c824b0de6 0x1f8c16980051446 0x8c319847910be) (w 0x402080ff019e 0x31c088886910da 0xf44257838c800b 0x1dcc06e89090b5a)) (q (w 0x1be437d8b971496 0x49c17685fd0c16 0x217c4368001000a 0x2d2c33a40058c66) (w 0x19044808923053e 0x167c507847e807f 0x167a020c633086e 0xc9c239411189ee))) (q (q (w 0x246c5228a7883ef 0x77454f81b5032a 0x65603889e713f6 0x25a42e084511751) (w 0x2d2c32f88e70592 0x1e8c3d88a4105d6 0x18bc32086250dfa 0xd7622886c284b3)) (q (w 0x184a063c0c7108d 0x132600288710cd2 0x2d12267c7b51721 0x1dbc2ca83391686) (w 0x1c243da86470dae 0x189437686f30dea 0x1c2444444ff8c82 0x11448d83a503e6)))) (q (q (q (w 0xcd427f829f036a 0x10dc43881c910be 0x167c284850d0c66 0x11643680290c82) (w 0x191c5c88271122d 0x1c243d9820b0546 0x28bc37c879d0dea 0x37434387490e82)) (q (w 0x167c2868045062a 0x1894002885f0c82 0x21b42648865086e 0x982002c8730c66) (w 0x14063404584ca 0x144d48866800b 0x219c24f89e0818f 0x10d412d41f3800a))) (q (q (w 0x51432880c90f46 0xca42d386ab098a 0x15e40d183050f3e 0x22bc0d4803714f2) (w 0x157c24f862502f6 0x18c08f803e8193 0x1bec5c484791212 0x18c432082ef0df2)) (q (w 0x189427088ec807f 0x21c4436803e8347 0x21944318625018e 0x219c0f981c901f2) (w 0x3220d4c873000a 0x2194320881b0a3e 0x219c0f9887301f2 0x1942064c0c7000a))))))) (q (q (q (q (q (q (w 0x2e4428985d308a2 0x25d43d187b111d2 0x18c4312864108f2 0x212a0f9c2510496) (w 0x1ff406487df0fc6 0x217c43681a903e6 0x219431280c710e2 0x14433887301f2)) (q (w 0x121c46a40c990c6 0x6a643586410cce 0x51c38a80cf1045 0x22bc19a808d08b6) (w 0xfcc41f897b021e 0x206c28f817d0aa6 0x218c435858d0c4a 0x239c289845084b7))) (q (q (w 0x248c08f83ab1696 0x1c5438986011212 0x25ec19a845b0406 0x217c43683f3107e) (w 0x16a448586250c82 0x1f7c12d87fd0b1a 0x1f040d484c509c2 0x218c064886b0f42)) (q (w 0x31c43880f910ca 0x21cc0028867093e 0x1e54067863c8407 0x163431289091046) (w 0x23a212dc86310d6 0x1264048825b0f5e 0x5fc101855309ee 0x6a426284e10fbe)))) (q (q (q (w 0x32443587a10f82 0x31c438849f10c6 0x21cc07c88650c82 0x202064c00510ce) (w 0x31c43880c906aa 0x75a002c00510ce 0x257a040c0050ba2 0x89c3fe82490a0e)) (q (w 0x21a407c886509a6 0x254c0ad40c7800a 0xd7c50388650f66 0xd14439864101f2) (w 0x1ff2064c00510d2 0x111c2468497140a 0x4ec4c283f316a2 0x21a407c886509a6))) (q (q (w 0x21c403f8345000a 0x32643980c90102 0x1f04133817912c9 0xb4c50083f3080e) (w 0x1ff436689d10fbe 0x189426989f30a0e 0x190407c863110ca 0x21a4064886310e6)) (q (w 0x13dc4f941a9800a 0x31c432806f09a6 0x21a432080f90c62 0x75c0d48873000a) (w 0x141c4f941a9800a 0x17242fc86e28407 0x89e00288690696 0x1a7c5a183431029))))) (q (q (q (q (w 0x242c33081ab0d42 0x21a426980c910c6 0x217c436838d000a 0x16dc19489bc8193) (w 0x89c00983a10192 0x6a457889f30a0a 0x2194269808110e2 0x21a4320863101f2)) (q (w 0x26340ed4081800a 0x3fc08180d3072a 0x1d4438186a91212 0x3263128a530eb6) (w 0x21a2040c08110e5 0x2e6207cc00505e2 0x123a0d4c4410722 0x20440d8873018e))) (q (q (w 0x248c47488728103 0x20427b85330e9e 0x2784002886901f2 0x2041fd88668103) (w 0x21a2040c00510d2 0x31e433800507f6 0xb4c126842106b1 0x136c49f41db8c46)) (q (w 0x6543c0422785aa 0x10144fc85bf017e 0x1c1a05fc59304aa 0x56c3a78923166e) (w 0x926432800510d2 0x21aa12dc75109a1 0x268422986510a16 0x189407c894d1212)))) (q (q (q (w 0x986040849b10ca 0x1f2c132c6610719 0x2e443da87af0d52 0xbc6320885f10da) (w 0x141443287070b7e 0x20424d824909f6 0x190a18ac00510d2 0x1aa44a98af709a2)) (q (w 0x2e443da87b30dea 0x21a4320885f10da 0x21ac4fc85bf000a 0x21cc1248631062a) (w 0x2194431800510d2 0x92604080c70936 0x27cc3a8860304c1 0x3e4002886902b6))) (q (q (w 0x1904040849b10ca 0xbbc3018b32862b 0x1f2c13088151246 0x1d6c3a8874f0e06) (w 0x219407c885f10da 0x98632080810936 0xbc4330822916ed 0x13441c6896110be)) (q (w 0xb4c28284fb04c2 0x21b44e883150592 0x3e4002886910be 0x21cc040849b10ca) (w 0x242c2af886b0c46 0x157c063849b10ca 0x1643180810492 0x31a07cc7cb04b5)))))) (q (q (q (q (q (w 0x1604080050942 0x28b2040c9130cf5 0x2772063c7710446 0x7d459884dd099a) (w 0x1a6034819c83eb 0x2bdc1ca82ad12b9 0x96e32582c28493 0x9c413989d503b1)) (q (w 0x2a0c5af8a4104c3 0x163c43e88b90e06 0x16a40cd42ad84aa 0xab43b4821104c2) (w 0x183c2fe887d1172 0x229a130c2550b1e 0x98443742ad8332 0xc3c2b4426184aa))) (q (q (w 0xc3e2af85b885e3 0xc5655283870539 0x3321a1c2e311a1 0x81439584430566) (w 0x27404d8097120e 0x8121afc83702da 0x26c48383e5056e 0x23c41b809d02ce)) (q (w 0x129c19741678122 0x10d415bc46d08e2 0xe1e31989e508fa 0x50c1c387b105c5) (w 0x59c0b988d109ee 0x23c046813d06be 0xe1e048813102f2 0xe9628d8521120d)))) (q (q (q (w 0xf9607880ef0e55 0xe944608387116e 0x5e41af816702e6 0x4f40468091011e) (w 0x148c48341318262 0x2b5c48341678a4a 0x186c22184450602 0x49a1afc837056e)) (q (w 0x18c457785011232 0xac41af82e4870f 0x24409e81430262 0x29c1f84131811a) (w 0x8dc11e805b014f 0x3c400c8175069a 0x20740a4872b021e 0x26c098808d02f2))) (q (q (w 0x5ba09ec09102ce 0x59c09e813307ca 0x26c046809102f2 0x23044b888d08267) (w 0x90c120413d89da 0x2d2120c1831176 0x2342172c4190f1e 0x15417288c10482)) (q (w 0x1cac00c815d0096 0x5e404d813d103a 0x43c048808d0262 0x29e02780a68483) (w 0x29c02d83df0169 0x5d411b823d0462 0x1cac08780190482 0x5e409e881d0292))))) (q (q (q (q (w 0x26c098808d0122 0x1baa09ec133116e 0x25c445b424189d2 0x23044688133069b) (w 0x4ce09e8091074a 0x25c445b811716dd 0xd3208bc10d02de 0x2304468811702ce)) (q (w 0x814086814909da 0x23404788370266 0x4c41208907013a 0x22da08bc09102f2) (w 0xe940b388c10306 0x230425285528263 0x5bc07888b70306 0x5e412180a90262))) (q (q (w 0x25c097813f0122 0x23408b80e10e56 0x110c3dd40a991a2 0x10642148907065e) (w 0x28bc3da82571182 0x22dc09b86f30dea 0x5bc078804b123a 0x14097809102f2)) (q (w 0x384395809701d2 0x2344318808d022e 0x24f445b40a98152 0x2a41d281671182) (w 0x45c074800511a2 0x18cc4a040a98122 0x13dc31988ea822f 0x23041a187b113ca)))) (q (q (q (w 0x22dc05488ab074a 0x29da097c09102ce 0x192c4d182790286 0x25c48382050e56) (w 0x23c41b809d0136 0x4c6097808d0122 0xb944608a1711a1 0x1cac078804b116e)) (q (w 0x43c0858205120e 0x4c40b989cf02ea 0x2440478179106e 0x4bc05488ab011a) (w 0x3c450b88b68263 0xf7c20c805b1182 0x8dc11880a7016a 0x20dc4688205172a))) (q (q (w 0x2d0c5a2833a80b7 0x1c8c1c682a70e0a 0x1ec43d9888113ca 0xfc42df865f0f5e) (w 0x19042cf84190a12 0x10dc50b88c10c4a 0x29bc51080f1116e 0x232c1e3805b0402)) (q (w 0xf44688631110a 0x285433486f680b7 0x29e4688a171182 0x29c21685a50b15) (w 0x80415e84c30c36 0x2304273810f025e 0x234405488ab142e 0x29e04889070262)))))))) (q (q (q (q (q (q (q (w 0x1e9c138820b06b9 0x945a282a30e02 0x25641d841338c4a 0xe3457985ad08a6) (w 0x3645a186dd11f2 0x233c44e813301a6 0x2d41f9842d0852 0x29c10282230462)) (q (w 0x1894320859f0a1a 0x22dc21b8a171182 0x3c4025805700aa 0x241c256810f02de) (w 0x2214465803d00b6 0x22ac048808b02f2 0x2344318812f0152 0x16e41b808f0262))) (q (q (w 0x10641a98ae31349 0xb642488b95016a 0x71c04287b90286 0x216062808d0122) (w 0x1043ce85d70ca5 0x8f42c4833501ba 0x64446782c5046e 0x784154890f12ee)) (q (w 0x20dc4658355010a 0x1894046872b110a 0x285c4608b1b0c82 0x1ee2042c8b711a2) (w 0x154c0a182970552 0x21444e84290952 0x23439580c51636 0x22dc4688a171182)))) (q (q (q (w 0x12a45478854810b 0x232c44e80670852 0x285c4608641110a 0x8b409987708117) (w 0x1e9c3d9820b0cbe 0x9c40458b450e02 0x21401282a3053e 0x19042cf85090a1a)) (q (w 0x5bc07788b70c4a 0x1cac05c86c10216 0x5e444288cb00b6 0x24405483331156) (w 0x2344318812f011a 0x4fc261405b8262 0x112c15e82b9019a 0x58448382050e56))) (q (q (w 0x59404e809b012e 0x234097813100b6 0x16e41b808f0122 0x2c34042ca731181) (w 0x26c41b8205057a 0x2d54042408b82d6 0x22ac06f8005010b 0xf5c228408f81c2)) (q (w 0xbac473865f1666 0x1ea43ce87031246 0x25845a585b4812f 0x29e473865f07ae) (w 0x2a64b0824b0b69 0x22dc054850d11d5 0x1c0c4f282eb0d5e 0x1a0405387b50f62))))) (q (q (q (q (w 0x2214465826f012e 0x29c426e8a731182 0xf5c2e985b4812f 0x239c32f82eb0d02) (w 0x1a2449186fb0f52 0x137404b86df130e 0x25e44288cb14e2 0x25c31786af116d)) (q (w 0x18fc1628a731182 0x23c4d2814b11a2 0x241c256808b040e 0x274085805b02f2) (w 0x38445580c102d6 0xcc2045c0df000a 0x81410f83c506f2 0x154c24882b1016e))) (q (q (w 0x23e5aa84250296 0x230404bca730009 0x22ac045808f014f 0x5e441b80e101be) (w 0x26c04e810b00b6 0xb8c45b408b82d6 0x247c3ce8a9d1246 0x230431388d1147a)) (q (w 0x253c2628b55000a 0x22c0a28147058a 0x5e441b809d0136 0x241a045c10b00b6) (w 0x12cc05983b507c2 0x20dc0a281470922 0x16c1d284f2811f 0x29a054c17902de)))) (q (q (q (w 0x23c0a080a909de 0x22ac0bc805b02de 0x230421283a4814f 0x2cc02e83f30a62) (w 0x29c0a58491015a 0x23c06780e101be 0x20dc045816f09ee 0x22e085805b02f2)) (q (w 0x2342047c41916a9 0x23c46080a7870e 0x51c45b82c50166 0x2f40778573154e) (w 0x20dc045816502d2 0x22e085805b02f2 0x5ca047c2c5014d 0x23045aa809d0a42))) (q (q (w 0x3bc0a388b7011e 0x42c02d8179017a 0xe24468408f8116 0xb14262862709ee) (w 0x26c4a7800502e2 0x20dc0bc810b02da 0x22dc2cf88d0814f 0x22ac53988c10a3e)) (q (w 0x14053814701c2 0x5b427b809b129e 0x5e441b808f02e2 0x23e045810b00b6) (w 0x38404e80851155 0x24a40a2816d000a 0x22c04785730296 0x21602d81790216)))))) (q (q (q (q (q (w 0x12c02786d507e1 0x27420c80af074a 0x5ec27384ef120e 0x2a9c07b87f88117) (w 0x106441b83a50166 0x13bc483809d02f6 0x23e23a805b09ce 0x2b1c30e861f01f9)) (q (w 0x273c09a8045093e 0x1cac03d807d02e6 0x20dc1d280b3154e 0x2740bd8419015e) (w 0x16c27384ef120e 0x1abc30f8ac68137 0x514086815d008a 0x29c4002809b0922))) (q (q (w 0x1f403d808f116e 0x2bc262872b0056 0x16c20c80b3154e 0xe942738907013a) (w 0x22c41b817b09de 0x13ac0fb402b80b6 0x16e139896e808b 0x27ca03dc4d308ad)) (q (w 0x22e28089410c12 0x23ca047c51b1619 0xf042de409b8dea 0x29e1a2813a813b) (w 0x2a626984db0fcd 0x29e42bc83250b75 0x2b2c4de40b58abe 0x276418f83230526)))) (q (q (q (w 0x17ca05bc63b0abe 0x2f62a580b992e6 0xcb42bc81af0361 0xd4c1c789f50b76) (w 0x16142c181f9038a 0x2a6a060c55f145a 0x3162af8b21122a 0x20f2066c10d1219)) (q (w 0x16fc20285930a1e 0x72070c55f0e0e 0xcac1d340f791ba 0x3f62af8a491406) (w 0x4a086c4a116b1 0x7ec10d412f8652 0xf9c545413195ce 0x4d632584b48267))) (q (q (w 0x22dc468892d1015 0x16a42c6805e826f 0x13dc21a848c80bf 0xdbc0ff805f066a) (w 0x27a44e9413d89a6 0x110c39f413f966a 0x13b409f846d1556 0x8ca09fc4a701d2)) (q (w 0x147c16d8099001e 0x2442778553029e 0x12da007c17f084a 0x147429684930c36) (w 0x48c15540918696 0x50e2c787168283 0x2a0a2cb43055d 0x3fc47586090fc2))))) (q (q (q (q (w 0x1d6c35489410046 0x14cc3a788fd087e 0x52630d89568017 0x52e27784e70025) (w 0x57631286231155 0x58602787f70555 0x5963f380e51121 0x6420b3c9810eb1)) (q (w 0x2b4c3fa80cf06ea 0x189421b866b11de 0x18e425488c909a6 0x141548427000a) (w 0xad44684169884e 0x5a42278a1a82d7 0x16340b54171917e 0x5c4464866911b6))) (q (q (w 0x235c1548997146e 0x22fc0b488a5089e 0x36c5a28a4282d7 0x189431988d70006) (w 0x5a4452816b000a 0x1d0c0804169917e 0x240447e86a70aea 0x1b7c37384dd099a)) (q (w 0x10dc06d88fb14e2 0x109c002416b859e 0x5a60b48933117e 0x28241fb83390afd) (w 0x16a400180710286 0x10dc02f84cd09ba 0x2c57486ac82e3 0x23e43348af31192)))) (q (q (q (w 0x34c19b833911b6 0x63c504817101b2 0xc46887c50b22 0x189421b863311ae) (w 0x2122005c8a500e2 0x15dc2bc892b121a 0x172c2f18205129e 0x236a0b8c55f0b72)) (q (w 0x33c5a9817116e2 0x2294038844f108a 0x9f431b800b0d2e 0x60e45f816910ba) (w 0xa9c1e5827305ed 0x253447e847b08b2 0x94350869f099a 0x157c0c189af1242))) (q (q (w 0xc452800b0ac2 0x189421b863311ae 0x22fc13e816910ba 0x32c573400b8c6e) (w 0xf043fa89ef029a 0x61c2ae89050726 0xa4414988db13ea 0x29e42d385e30512)) (q (w 0x5a442e844f137a 0x157c005863b0c6e 0x9cc31640cb8d2e 0x2d2415383d10796) (w 0x1aa447e847b00c2 0x9422c873d0e66 0x189421b86330006 0xe042f281d4804b))))))) (q (q (q (q (q (q (w 0x1dd411d804d00c3 0x5ca0a6c55f1236 0x134c11f88c902f6 0x114c10284bb01ea) (w 0x262454b8b950cfa 0x3dc2258113129a 0x28945a0874104ee 0xd241a0837108fe)) (q (w 0x94067814d066a 0xc1418d85c50fea 0x157c34b83230196 0x18cc46b88450ac2) (w 0x5a442e8625086e 0x2c1aa8637117e 0x32e12a8b8c804b 0x235c00184d30739))) (q (q (w 0x1d0448487490c4a 0x32c205898281eb 0x232436c88db0f5a 0x113c3a2878301ea) (w 0x44e468816910ba 0x161c2c185e515a1 0xa9c19a87ad0eea 0x5a421b844f0226)) (q (w 0x2eb2089c637117e 0xdec2698b1f060a 0x10dc33485e51192 0x22fc0b4885d0c4a) (w 0x1f2c52f887482e7 0x1e243bf86a91212 0x5cc46d85a90196 0x217446b80030b7e)))) (q (q (q (w 0x42ba417382d2 0x235c48487cb14be 0xa7a0c1c5a9086e 0x60e46d81830dda) (w 0x258c0ee85631601 0x27b418984530dae 0x1f2c480820f1466 0x364069894d1212)) (q (w 0x2b4c350869f0d4a 0x23242698b1f09f2 0x16240da81830cd2 0xc23e83d102e6) (w 0x189421b863311ae 0xd5445f816910ba 0x1dec55c4173866a 0x163c12a83d314be))) (q (q (w 0x232436c88db0b52 0x2a0c48487cb0f06 0x1d243a0874501ea 0x217446b800302e6) (w 0xd5431b827d02d2 0x94089855b11a2 0x6dc34341738016 0x15a40cb83cd0372)) (q (w 0x32c2b5878b0756 0x1b6446d85a90b1e 0x24243c188c91692 0x1d1407a86a911ea) (w 0x5cc23f87490e82 0x9446881130ab6 0x235c001800b06aa 0x22fc31284370c66))))) (q (q (q (q (w 0x1a5a005c16910ba 0xc143e289f71072 0x1aa453188a4804b 0x10dc319847f0e92) (w 0x32e0b4885d117e 0x32c25480f51191 0x2c21b863308fe 0x32e45f816910ba)) (q (w 0x34c31689ed0c31 0x2b4c07a83d101b2 0x12a446484d3022e 0x189421b863306aa) (w 0x3d645f816910ba 0x34c29783570d05 0x114c5988a9501b2 0x189421b80031242))) (q (q (w 0x1a84484894d0672 0x1a9c38086a51466 0x1a5404a8b888227 0x13341c686d70a2a) (w 0x1c4001811309ba 0x1a7c3598339066e 0x25646b86a70e02 0x114c46880251625)) (q (w 0x189421b844f1342 0x44e4528169117e 0x217403880950205 0x14ac45f88a502d2) (w 0x113c06580f50956 0x12b417b40958016 0x23e457984530226 0x25345a489af01a6)))) (q (q (q (w 0x23ac3a487410d52 0x229419b8339012a 0xc065833501ea 0x189421b863311ae) (w 0x5a442e800b117e 0x5ac1d681288017 0x2c00288bf11ae 0x2aca005c16910ba)) (q (w 0x36c04ac2cf136a 0x3d62a887d68197 0x44e18289bd0f89 0x1b4208bc1c116d1) (w 0x15c41d5819713aa 0xffc1b588f51212 0x50c06c80d307ee 0x1f142c685a904ba))) (q (q (w 0x95446b800311a2 0x2ca094c625114a 0x1f5c0bf89bd0f3e 0x8fc3fa83f30b4e) (w 0x16042ef85db02ae 0x159c37e87810b9e 0x65458980910b7e 0x95422781290d2e)) (q (w 0x236c499885d0b26 0x32c002849f0db2 0x236a094c8a50016 0x3320abc8c9017e) (w 0x27dc4308813019e 0x2d0401284d3098e 0x253c102827504fe 0x55c2dc82bf0b96)))))) (q (q (q (q (q (w 0x1c446b88450006 0x48c34b855f114a 0x32c002800b08ea 0x12066c1291192) (w 0x33442e80cb16e6 0x17443041698252 0xa5c2f380cf03de 0x27fc1a8861d0b12)) (q (w 0x23944bb87590386 0xb1420189aa82d7 0x134c154800b02d6 0x32c002899702d2) (w 0x4a446480cd10ba 0xc1459087c482d3 0x14066885d02d2 0xbc4eb40cd8196))) (q (q (w 0x157c4cb8a9b1642 0x178c07088da82d3 0x9fc10240e18d2e 0xa240ab85cb004a) (w 0x1c643c180e10c72 0x44c3528a79043a 0x1c443b8105060a 0x157c34b816910ba)) (q (w 0x14005844f108a 0x1fd45a988a50196 0x9609488c9019a 0x20ec39e87030a2d) (w 0x1fd426a802511a2 0x229409488c9019a 0x12844998096804b 0x2a0204bc00b004a)))) (q (q (q (w 0xb3c02e88fb01b6 0x232425f89c10702 0x12844998005012e 0x25e0058025068a) (w 0x1d6448280c30fe9 0xe042d483bf0096 0x2d0446d83dd0276 0x26a429d85410a7e)) (q (w 0x217446884bf0122 0x186c24689570c6e 0xd14250809706ca 0x2172061c00b004a) (w 0x298406188c90282 0x2c0128475012e 0x79c0e08060812f 0x18dc31d83ed12a2))) (q (q (w 0x12841a280970d2e 0x159a005c00b004a 0x28a40f58589165a 0x289416281c313fe) (w 0x2aec0678831136e 0x2d0417384b3097a 0xe0419083e106e6 0x9b4422810d025a)) (q (w 0x129c49980050c56 0x2c6403689d911a2 0xd1400588b316c2 0xb5c2598b40804b) (w 0x162441883eb08da 0x1e403f81e50eb2 0x2c642208345004a 0x2c45984a7138a))))) (q (q (q (q (w 0x18616789ac804b 0x24cc0028025117e 0x9600588b3094e 0xaaa03cc0610009) (w 0x94c170407f8bf6 0x87c2de406b80d6 0x13942be89be812f 0xe041a08b411002)) (q (w 0x10ac03587d68187 0x1be2065c5470cd6 0x1fd42c080cd81ba 0x90c45f8b4109d2) (w 0x30c19a83450682 0xb1404b80cb0702 0x9dc071829b05ae 0x217403f84450556))) (q (q (w 0x129c03689d9004a 0x2c45981d1138a 0x179c11a8b168187 0x84a065c68b0b12) (w 0x236c33585a9027e 0x1b44ec88d103a2 0x2c459802510ba 0x40c09287f481b7)) (q (w 0x36c2f885cb129e 0xddc1b880970196 0x211407183cf05ae 0x1742628445002a) (w 0x129c012807f0186 0x1b44ec81d1138a 0x2d02061c00b1166 0x13a427888db0e96)))) (q (q (q (w 0xb7416f87931456 0x1fc00a80c3000a 0x2764468802510ba 0x22cc4e284a700da) (w 0x38c14d407f8016 0x9455640c384ee 0x22cc036807f0186 0x1dc3ac407f8016)) (q (w 0x10a4335407780fa 0xd2434e88f100fb 0x2c45981d1094e 0xe0c215807c8197) (w 0x21140658a250642 0x2c45984a703a2 0x3ac155407d80fe 0x89c46440cb88e6))) (q (q (w 0x1fd42a380db87e6 0xd0451280cb0a06 0x21141c1837f0692 0x44e42e87d704a6) (w 0x104c5a080db076d 0x94c094c5470cd6 0xe0418c885d0fae 0x44c1908a250692)) (q (w 0x7444e2802500fa 0x22cc253884500fe 0x3a4155412d8016 0x36c22187f508da) (w 0x94c33584131682 0xe0418c885d0fae 0x44c1908a250692 0x7444e2802500fa))))))))) (q (q (q (q (q (q (q (w 0x22cc253884500fe 0x1e2a06dc12d0016 0x163c2d4855b07aa 0x104446d86f70c46) (w 0xe041f980db0db2 0xc141908a250692 0x2714422807d0226 0x276446881d1094e)) (q (w 0x217400588b300da 0xc0203ec07f004a 0x2e8c065861b1302 0x4a206dc4a7138a) (w 0x21141bb80db076a 0x94c00588b303a2 0x1fc03e80770fae 0x1aa06dc02510ba))) (q (q (w 0xaac035c29b058a 0xdec0b0846f0c3e 0x129c4e2806d108a 0x9442e800b1166) (w 0x1fc03e80770fae 0x11a4035411381b6 0x94155885d00da 0x1f5c4c0861d138a)) (q (w 0x44c190875900ee 0x1f403f800b1166 0x1a9c380858080d7 0x3a407d87f50227) (w 0xaac0358aab019e 0x1dc3eb825301b6 0x217403f807d00ba 0x2c45989c5004a)))) (q (q (q (w 0x55c550883c804b 0x94452807111b6 0x494082406b9192 0x22cc07487f500e2) (w 0x33c01288a50016 0x254002407793c6 0x1dc42e807d9266 0x2c45980cf08ce)) (q (w 0x70c4c081ea80ef 0x179c41c83270602 0x110c00289b90cd6 0x18dc21a861b088a) (w 0x1b4422846d1266 0x22cc03b8abb117e 0x252c170407f8016 0x93a04ac24304ce))) (q (q (w 0x7c40f4805d036a 0x19ac167809501b7 0x59a092c63304da 0x8540fe4129805e) (w 0x9dc09481ed03e2 0x2b0c14c829d04ea 0x1b431a8125000a 0x4a60058025114a)) (q (w 0x14096c26d1741 0x217403f8129132e 0x1dc55d88bf0c66 0xa9203fc00b1166) (w 0x29417089010396 0x40c31382cf0d3e 0x14136863300e2 0x1dc55d88bf014b))))) (q (q (q (q (w 0x94452800b1166 0x1d414d412980fe 0x1c04236861f00eb 0x229403881030d4e) (w 0x2c459806d004a 0xf2c1628abc827f 0x2554468852705da 0x1a9438c8901060a)) (q (w 0x1a7c23d86a70e02 0x5062e480710206 0x81413a864b15cd 0x5041c982b7061e) (w 0x1c1c15085cb001a 0x9445281c9108a 0x117455d88bf00da 0x4fe00588b3027e))) (q (q (w 0x1c0409f861d00e9 0x229403881030d4e 0x1ac005806d004a 0x1c408186a50e32) (w 0x232403b807f0252 0x1d61828025114a 0xa6c03882c505c1 0x2294036846d0c3e)) (q (w 0x24cc42e8255004a 0x22cc25286d911b6 0x44c4d740778016 0x9445288db04aa) (w 0x33c07487f510ba 0x129436c893300ee 0x1d600588b300ea 0x9b406786271499)))) (q (q (q (w 0xe5a03bc075000a 0x1d400282cf1576 0x1d600588b300ee 0xb3c2d489490cad) (w 0x24cc002826d0c56 0x22cc03a8465098a 0x242455440778016 0x1fe2d4862311ea)) (q (w 0x44e33582d50ec1 0x217403f86a1135d 0x2294468858d00ee 0x1d42628305004a) (w 0x44c581407791b6 0x131400588b310ba 0x2c407a412991b6 0xfbc09481e50226))) (q (q (w 0x7542e785a51236 0x15742dd81f9042e 0x1a5c31d85790b4e 0x229403680770abe) (w 0x2c4598465004a 0x1de46d80750776 0x1c542c0876100d5 0x22cc12a807f0df6)) (q (w 0x1d426283050016 0x1dc31b406b91b6 0x2c459807508ca 0x269c51f88d080ef) (w 0x195c32a85a70c0e 0x1b94344873b0f52 0x9b416786270506 0x19457b88f880ff)))))) (q (q (q (q (q (w 0x164401086331416 0xc4688b990246 0x15e2032c8a511ae 0xff4032855f01c2) (w 0x1c643c1875b0a72 0x1a7c35286a91202 0x1403883d9020a 0x232403e885d00fe)) (q (w 0x1b403b86d90c6e 0x13141828025114a 0x1d4234845f08ca 0x15e2032c00b1166) (w 0x157c34b80778bc6 0x12e203ec00b00da 0x1b5c4808701058e 0x2a4c1fe869f0d4e))) (q (q (w 0x18cc165887b14c6 0xc00280710246 0x1fe468859111ae 0x1ea451f86070ca9) (w 0xa0437286890e76 0x188c03f826d059e 0x17fc093407f91a2 0xb3c13686230caa)) (q (w 0x1ea4381841681c3 0x2174499800501c2 0x23445cc802100fe 0x1b6431b88c900fa) (w 0x13141828025114a 0x1d4234845f08ca 0x86032800b1166 0x19ac27680d50fe9)))) (q (q (q (w 0x2c459807500fb 0x217203fc02100ca 0x1fc002893300d6 0x2c459807508ca) (w 0x8446d88d10b1a 0x12035c025114a 0x169c094893300fa 0x1b4035855f0af2)) (q (w 0x1d400588b308ca 0x119431b802100ca 0x8600588b300ea 0x196220849b08d5) (w 0x25844b181b71521 0x2a4c59888d90dae 0x1c643ad8623081e 0x1a8435286a91212))) (q (q (w 0xc2c8807114c6 0x91431988d111ae 0x265c03c406b914a 0x22cc52a88bf10ba) (w 0x1b5c21940758016 0x1a9c3808a9309ae 0x91403a8a6300d6 0x184c45f88c90c66)) (q (w 0x22cc46b800314aa 0x8453c8025114a 0x238a03ac00b00da 0x232427b84c5019e) (w 0xa3403a80650a76 0x6a400588b30042 0x1b453c8025108a 0x2c459849b0042))))) (q (q (q (q (w 0x234431582cc80fb 0x39c3fa806d14f2 0xa3403e80eb000a 0x1f600588b30042) (w 0x1fe16a8071050d 0x217449986b50009 0x1b6446d82d500fe 0x8453c88d10c46)) (q (w 0x94452800b00da 0x13b403087bc80ff 0x84459807f0fea 0x18603e88bf0016) (w 0x1f445f893300f1 0x1ac13e81de80f3 0x29e403c885d014a 0x2324005806d0042))) (q (q (w 0x229403e88bf00c2 0x3a45c34061804a 0x217445280a500d6 0x9403084a51192) (w 0x29e403e88bf1166 0x1e6005806d0042 0x294035882113f9 0x94452885d00f2)) (q (w 0x22fc036802114f2 0x232403a863500fa 0x2c4598061094a 0x9d413180da8043) (w 0x70c0f4406b84d6 0xb140718759012a 0x1ac14a82990fb6 0x494002866b108a)))) (q (q (q (w 0x18cc0368025114a 0x18425280750c6a 0x1f445f800b1166 0x103422a400b8042) (w 0xda2010c00306d2 0xc24040258102 0x244c124807280c3 0xc20680a305da)) (q (w 0x40c3a1802300c2 0x23f43ad86f50d52 0x18cc23c80210e9e 0x157c19f80c480c3) (w 0x1b6566838080d7 0x1d61bf80738b12 0x2a03cc1a70629 0x70c342407d93a2))) (q (q (w 0x2e4203fc35101e2 0x181c3be80819246 0xa1204ac37d0bb2 0x18e42af80b90a86) (w 0x191437d40a38c6e 0x170c43f40a59332 0x954001863105d2 0x16c14f40b98b1e)) (q (w 0x28b2062c0030546 0x191206ac1f90b4a 0x31a06dc5a90616 0x84418440c78b7e) (w 0x38e53482ea81c3 0x17ba073c2c510dd 0x3d64b98a2d03f2 0x1f205bc4a7016d))))))) (q (q (q (q (q (q (w 0x178c335407d85aa 0x4964c08ada8227 0xd92094c38b0b11 0x1dc209fc4a10292) (w 0x213a0a0cb5b1616 0x2a0a4c84d0616 0x3dc102415792e2 0x19ac1878a870b96)) (q (w 0x1db43ba827707ce 0x5862af8323105e 0x27e40b083490299 0x14ac0ab88510246) (w 0x58600286371266 0x3120a6c14d0271 0x2d7c4ea41678dea 0x2a0c57b8a1302d7))) (q (q (w 0x1ea43a682d30dea 0x16a42c7886f04c2 0x189445c80030172 0x120a0b9c2550c62) (w 0x2404491865f0b7e 0x157c0c1ca590df2 0x18c43208173116e 0x214436c88bd0016)) (q (w 0x5ce49988b5114e 0x52e0a58b5505fd 0x95419a80cd05dd 0x61e4ef813a819b) (w 0x1cfc0a881110db5 0x5ec087818713a6 0x259c0db8968821f 0x76440b89590ec6)))) (q (q (q (w 0x10dc12c858f10de 0xc402880d1016 0x43a088c2550ce2 0x1b142c4410f8216) (w 0x1240268a7b02da 0x61c46f873f0096 0x1ee407380848093 0x1244dd83030106)) (q (w 0x43c047818711be 0x186c2ad811102f6 0x5343d686150c3a 0x5840b98933019a) (w 0x1431b866b0016 0x66c02d404984aa 0x16a42c781d90e42 0x1fbc3f6843704b2))) (q (q (w 0xc16a82d312fe 0x57412a86410c66 0x22ac0d187ec80b7 0x1eb42ad805b10de) (w 0x5cc31b8933029a 0x954005800502c2 0x2d2c5c5405b8092 0x248c48485f70546)) (q (w 0xbac37c86fb1202 0x102042c6410006 0x21416a897f0fde 0x1424286805b066a) (w 0xc12a80490b3e 0x140b081730c66 0x53453d40498016 0x534583405b8682))))) (q (q (q (q (w 0x52c33f87f2811f 0x154c02d808f066a 0x1f540be84290d3a 0x205c18e881109ee) (w 0x24cc02488b1125a 0x2e6c005816102e6 0x12600286370cd6 0x16a066c2d515c1)) (q (w 0x2bdc316405b8822 0x78c37780231472 0x1efc12c80410b8e 0x139c2a9842914d2) (w 0x5ec36d805b161e 0x13dc28680cd0fba 0x213c49688170ff6 0x19ac024885710b6))) (q (q (w 0x18dc1aa89330006 0x140b081730c66 0x5340a840418016 0x16e5a4896c8093) (w 0x1be43ce869f0dea 0x18cc15380dd0e92 0x51a06ec4370c4a 0x1fac0bc810b01be)) (q (w 0x1ddc18283bf0b8a 0x4ec1bd808f0092 0x10ac34e80dd066a 0x24b418e88090f9a) (w 0x22a446188530c4a 0x24cc00580410cd2 0x140b081730c6e 0x27ec3c182468083)))) (q (q (q (w 0x1bf437f8b9711fa 0xbbc00081d30df2 0x18cc0018b891446 0x1894477400184aa) (w 0x39e5a480c4811f 0x19ac3bb8b51014d 0x29e07880ef0a46 0x1ed42f286f50251)) (q (w 0x19ac17a88e90092 0x123405384f70016 0x4fc1a283650c36 0x1d3c27e800a814f) (w 0x11d4091884f02b6 0x186c24684f707da 0x42e1a2893306ca 0x159c2d2823f0165))) (q (q (w 0x1a2c11c80b2821f 0x20c087858914ce 0xe0402483bf0096 0x14fc2a0818707ba) (w 0x29c36c84bf0122 0x4fc30d848d0216 0x24cc0208365068a 0x106002863b0c6e)) (q (w 0x1fc4024ca1f0f69 0x17402685890b7e 0x1d7406783490702 0x14ec29f85fb08da) (w 0x29e497863109ee 0x10a4059caaf1445 0x16240da804d0702 0x5408c82010b4a)))))) (q (q (q (q (q (w 0x153c510410b8692 0x1340e280510702 0x1eda087c34900aa 0x44653485c70b02) (w 0x4443f982d51321 0x10a45c887b50e06 0x20434f41118c82 0x17407d81198c82)) (q (w 0x16242df81110702 0x33c074810b021e 0x139430a846d0986 0x128c1a480190dee) (w 0x1b640058933014e 0x29e00286370082 0x1d742fd84e50039 0x24bc25186d9014e))) (q (q (w 0x2662053c0050082 0x235442a87ed05aa 0x1ed43d787031212 0xfc404f8a2a81f7) (w 0xb54396409f8b12 0x2e4407d87f30217 0x27c2df80fb8c82 0x17ec262853b09da)) (q (w 0x18dc499875d0106 0x2c36c8b9b016e 0x20e1a084110702 0x16fc26284ed01f5) (w 0x11b40678104813f 0x16242df8119013e 0xe0402e8083009a 0x24bc05384110682)))) (q (q (q (w 0x2c36c8b9b016e 0x20e00289330082 0x49455580eb0601 0x2d3a053c4450c36) (w 0x43e20e84110e7e 0x1dd427583410025 0x43c09280a70602 0x20c30d8443088a)) (q (w 0x1449986d91736 0x26041bf40838082 0x179453240a78692 0x4c1cf410f883e) (w 0xa6c162865a8223 0x1db2016c00b005a 0xb6005802d12e2 0xb43f582d50cb5))) (q (q (w 0x43c1c1811109e2 0x1dd40eb83410016 0x1114230845f014e 0x187c30d84430882) (w 0xb626286371266 0x1ddc3b68a751089 0x11bc1e787f7014f 0x29c17f410f866a)) (q (w 0x29d400540a7866a 0x1f208cc933168e 0x230403ec7eb0c46 0x29c00e84e90232) (w 0xd240878319063e 0x131419a8341068a 0x1f2087c02d125e 0x221a03ec4c509d2))))) (q (q (q (q (w 0x104c2e480c31316 0x2c32d866b058a 0x13141e789330c6e 0xc7c460807d003a) (w 0x1dc2061c3cf0632 0x1e4432482090baa 0x14d451181850446 0x257c0da8a2b0f6a)) (q (w 0x4a400585890dea 0x1fec00e83c707d6 0x2c6407784f70966 0x24cc0918851027e) (w 0xc7c18c8015098a 0x18cc045401d879e 0x1314077c00b0117 0x30c077801c8233))) (q (q (w 0x43200ec10f098a 0x12c259858900da 0x1ca409f8b1902c6 0x24cc0a6812310a2) (w 0xb408c892f0c6e 0x104041801d021e 0x6d4059406d800a 0x104c1f185890187)) (q (w 0x4361da8019082a 0x13400c874b0cd5 0x4341bd83810632 0x1f405b88c0821b) (w 0x740368777021a 0xb4497810f16ca 0x10400286371266 0x201c3e6401d8106)))) (q (q (q (w 0x163c2d480a4805b 0xb5401688f1118e 0x23043f5834910a6 0xc7c17e80cf01d2) (w 0x2b3c497846d060a 0x24cc41985fb0886 0x1940258072805b 0x1b6220813f02c6)) (q (w 0x156025805500e9 0x288400585111011 0x17341f7818115ba 0x6434e83eb0e96) (w 0x11b418c8acd01d2 0x162430d85bf08d6 0x1b445a88530b0e 0x15601680551266))) (q (q (w 0x6420980090165 0x6d40268381130a 0x26016893300aa 0x1dd43bb861b125d) (w 0x262fd89330012 0x22016c3210195 0xb42fd87770692 0x2a004c9330c76)) (w 0x1b634f805585a2 0x1d6067807381fe 0x186c2218acd0b05 0x3ec46d08e6))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,34156065505715153000628265),(1,67),(2,1474612),(3,1031441426616492230),(4,67707963438706296977006688),(5,126),(7,2676395714179748039590931247786448308740980881),(9,119860593524869),(11,14362935459),(12,119860593524871),(13,1013428677843869843),(14,121510532030516),(15,532373460936253588940776022109),(16,106389641567682918386974764),(17,2293765),(18,7140175737465810475753767560069124),(19,517285692262654453228993308250002845958216),(20,6235476935654773530676),(21,564568668145663767486845976661),(22,66498890031621681100161157),(24,125355601207437),(26,990910679572848773),(27,8449626715836416032917),(29,59244043621148172366184581),(31,38387674926354613821374504),(32,118761484525620),(33,16846135482),(34,8302007727800557142149),(35,13356032097),(36,25702858760),(42,27716755543),(45,7708108024714859132779464135188521),(47,4169419074803962888265),(48,4169441595551012716584),(50,120960709206212),(51,421971238951113221465172000898493924581394),(52,462800802240108670378407211432415934357508),(53,636373724191448522487328317609),(54,18858385495),(55,999919528296767638),(57,6510272532),(58,10000015447),(59,9482711952803915120804),(60,69219010019235597269770409),(61,12544308441011288948756),(62,66498890031626080018923655),(63,999917326118936711),(64,227057674961006),(65,123709555286068),(66,38387748713322112902201392),(67,109962438246537),(68,8412688192242479177875),(69,69825498677335),(71,5839167517),(72,1013428677844263080),(73,4422080338314117699579800034803847),(74,2576153255909089526320508936257604),(75,130307430383805),(76,544759509646406076895413289100),(77,29059104851),(78,130307430523052),(79,594283460587433235082812653695),(80,71939277558301698171330695),(81,77380144857962415681880224),(83,8265105224753342365828),(84,116558702321757),(85,1080983771162443888),(89,131952670801958),(90,1080989818945896612),(92,114852638845349532611026985),(93,1085493419445952708),(94,633898146676414598467282215073),(95,1031386443584970793),(96,72544330858498812869673128),(97,131952670990480),(98,11437512808733021118468),(99,68310507418699501176045612),(100,4169401060405453332546),(102,69824827531293),(106,1080988169208701096),(109,126034686127415642110369852),(110,477429394961907753),(112,266401423530833523479219857332663364526229285178392622),(113,1441244249399894076),(115,93702081728298074239238185),(118,891805094995083396),(119,6510313559),(121,15680241429891399680048),(122,77380144857961865992937640),(123,8338856175002692501651),(124,454916894383251529),(125,72543961648865869866844252),(126,1080989819147559045),(131,8892348559309915103394),(132,72543998803593587167133828),(133,69827176546333),(136,8043730788922128744582),(137,141303285129440),(138,18791079953),(139,132506319184041),(141,65592084914379326806704292),(143,1711434936395636781),(144,10551960999658220937245),(145,1026920227353051177),(147,7919337522),(150,966709),(151,1031444175261311109),(152,1031444175529590957),(153,1076484020563927174),(154,1031445825401086130),(155,1026938373388664917),(156,15973785798),(158,65289926868103960281653321),(159,118210990243990),(160,11806420671360508723241),(161,34156139355743492426506281),(162,17614096576441723279870478517482463238),(164,7822320299544079278120),(169,572004987136761929),(170,13577375657532561621039),(171,794711),(172,62870636590030026458628232),(174,15302557813),(175,124259915194503),(177,972895731106242695),(178,7822234720708013490204),(179,15975411850865570816004),(180,1031440876323643561),(181,402911936814955973493076943699711845785618),(184,349850321036160697527115928806201369010324),(187,3407880),(193,8338500345547522449449),(196,1585329197751640141),(197,132504440135849),(199,3726634162791054123028),(200,6789217066326523355284),(202,15533189891557614288937),(204,7895661374394757357609),(206,10773132750418941878276),(207,10773389486384832880644),(208,6936804533563708219540),(212,564567761267083848147019251844),(213,50583239688212),(217,1026915284316102788),(223,4169432575156477394961),(230,1540401512231657554),(231,17248944225),(235,16107962584),(237,67076987658281),(241,3449113),(249,314470926043983292829918437407),(250,7707602885330767573146007478222907),(257,4686022498754461663263),(258,102266259734690),(261,1711543788449464365),(268,828761849185280148),(269,16846110906),(274,20804149295),(277,68010268680581848243609745),(279,8892402629996858441896),(290,53332153065545),(300,1039908020563933785444881809456),(301,8080529691580627828890),(302,4169419070954866548756),(306,693278461854829523738739417154),(317,1080989261941514281),(319,1017933926738911410),(335,2539558),(336,8818561598410118725766),(339,188022327492678),(342,7896161282199799799849),(351,132506520838351),(352,124258908332187),(360,227057674756183),(371,1564830),(372,38387748713333109763645488),(376,881448370804924729788667076613),(377,4501460464282242752585),(380,32039670540121858879045636),(381,27112800355),(383,896305396087570564),(385,124804368744580),(391,132506520559789),(395,462801633311871894194208710472142482882564),(398,335889),(406,954875284611965060),(407,1026932878649892996),(408,1026937276696404100),(414,812187197062818173496804843588),(419,572017632325533727),(425,963883583378350214),(428,1711434936395538477),(433,114860497171839578979016777),(437,566248636052067572707324525995204094214185),(438,572017632325910608),(454,15053020595190753755202),(456,8191322759755786788996),(458,1787969188669833225),(461,8523538463),(465,25636626542),(468,14832099388),(469,208914994790459),(481,15369609357),(489,13577312604388730724423),(493,1531274456545656852),(516,97020466465669542283067398),(518,4169441595551012896815),(525,68917036863791566125514884),(529,77380144799411770892746909),(535,69825162870822),(542,4353868502242530386007),(550,981902380739747986),(554,1842030525603495980),(571,32040260844936665711747092),(572,966715),(583,8191327264454925795460),(590,1022439175701061830),(599,1711431636451287100),(600,34156176199688194714189870),(603,124258102870167),(608,53332018757661),(615,237503035424878),(616,1585320400853246025),(623,25995041419526865906999302),(634,123160135065756),(638,27717001310),(645,15368822853),(651,2621469),(659,12101519016052702871593),(662,1013428677844287695),(663,1824004582758588422),(682,101166882300067),(684,68010268698602297355378833),(690,13134550210374361784393),(691,131957436039345),(694,107598678045244540498288645),(696,13134590744420476813348),(701,594280438199043157025853948038),(703,262470492295739762522475110406),(719,8523595863),(721,1013430327178879126),(725,13134590742770001485897),(733,131957301805228),(738,522465391235596317),(743,131957435981998),(750,1085468677011480712),(765,990910679572979859),(801,5679389157832559521316778461904914),(802,15385071003414905258044),(803,8276168942867644245295767698899010),(806,9482711931910173827207),(812,36876074875927665878343721),(813,8523579452),(816,1842126184927273026),(817,210015244632158),(818,227057674862686),(822,6896306499370610955911932102082566),(823,11208220680),(825,564563529583925776382690467982),(828,29059104867),(834,999917328065151126),(835,531472590490353702),(838,2548009),(839,1071980961967259698),(840,4686004479957905686613),(841,69825767153693),(843,15973785726),(849,4685995472758717956155),(851,3514649),(852,3547417),(856,29059063849),(859,3547423),(860,32039965697034236815646726),(862,3350821),(863,32038415994872966303506438),(866,131957436039359),(868,40047821151071299661312038232676081761),(869,8523137032),(870,67077994717213),(871,10920940906132697063462),(872,508946893288841254),(873,14499618272979467206722),(875,14942340130748496445506),(876,16175079640),(880,125909249663140),(884,972895731106177159),(887,3449143),(890,3547447),(891,131956563624134),(897,3547457),(899,15973761121),(900,1878068120661958733),(902,68010047315125724601565316),(903,3252585),(908,3481929),(909,186922815889437),(911,126035018231867610875183154),(913,14610298737421724516418),(914,5570371591),(915,846777897163571333),(916,756685010740740136),(917,1026900988382969956),(918,69827176546364),(920,900800198816596040),(922,2793520),(923,14906410421716085211177),(939,23689920560),(942,131951194325124),(946,828761841332428821),(950,963850593599782998),(952,4132570614954423861292),(954,124258102870150),(955,1008886589873487968),(956,311304),(961,3481969),(970,1711434936194211900),(971,53171695959888906963146080612499423273),(972,25703661618),(973,131956563361958),(975,116561655931021),(993,93700052955779770383769672),(995,89469365989437036803989542),(997,229254953082957),(1000,12101519022650443767849),(1001,116011765661830),(1023,491540),(1031,302092432161058292111248040004),(1039,125908377051269),(1042,1878058225996832845),(1050,7564052382712339865754),(1056,1032477055782208564062583332884),(1057,2353017033360195295243216618029064),(1068,131956764688550),(1079,572019281861509168),(1088,1878068120527716429),(1092,32039854985043498058178566),(1093,154487222845510),(1095,1008926177124515936),(1098,170443093188649),(1111,8191327264454925869188),(1117,69826371133527),(1122,1531279404750774345),(1138,6936804533563372576901),(1140,25636626526),(1146,3416421),(1148,1787965337157812228),(1150,3383639),(1151,1085493418909008007),(1152,3383607),(1156,3416445),(1158,7564052382712138514580),(1159,16175079608),(1160,15973376166),(1165,15369552038),(1169,3383679),(1170,8818561598410118725765),(1171,6936791021115222950025),(1174,69824827531295),(1177,14496997545),(1178,1540278906820042759),(1181,7583899665),(1185,3137889),(1186,2576128491667288936085707345477676),(1190,3416405),(1191,851279847053607069),(1193,3514721),(1194,1031444175731146949),(1197,1819512527466643500),(1199,23690469470),(1200,262470492037476332793191841836),(1204,314468810017979606455774847022),(1205,176479535513638),(1206,940931155359970993492050911236),(1208,8523620439),(1209,130857051824305),(1211,846777897163399315),(1212,959370087072440467),(1213,1013430327178879174),(1214,122060220833990),(1216,15167725703),(1220,8449626698792509481108),(1223,8855419053362740609158),(1224,11806997163453323280444),(1225,815249399021543461),(1226,3514709),(1227,17181352105),(1229,67103352950414751847989380),(1230,8892159402078050238597),(1231,828759099802001543),(1232,12544240884268099321929),(1235,15839568036),(1239,153936527171604),(1240,35061985084652082872786964),(1245,1080963426908545158),(1246,15839568068),(1249,153936526999569),(1251,1080988170349756551),(1252,16846151855),(1254,72845676766096442214703273),(1256,69826773745724),(1258,262463237744544753136515039236),(1260,125908377215140),(1261,8707894651365021622478),(1262,277332120402534598015944507438),(1266,3449175),(1267,3449161),(1269,977399327914262568),(1271,1130535463906132167),(1272,15973638342),(1273,4686022498754461679708),(1274,1080989819818574020),(1276,15973785697),(1277,3449129),(1279,124259243729031),(1284,31435281412784490321313800),(1286,1368072),(1292,285881051003123924546385445212351719305101947429142572),(1297,393254),(1301,95668787273862),(1302,130857051734184),(1303,3514711),(1304,68010194893611054184792209),(1305,3481897),(1308,21542658055),(1309,15973761159),(1312,21475762221),(1317,67077994807356),(1319,210015244632123),(1320,9445818464106672947404),(1326,122408425186410819356295234),(1327,208914457780309),(1329,18791079977),(1334,20804083719),(1338,69825498636358),(1339,75564874335441879278280861),(1340,15369535652),(1342,126045754227898115567419430),(1345,3547433),(1346,1080989268317151304),(1348,210015244443679),(1353,64877696344151),(1356,72543150154257864512987270),(1359,10920940906132697063460),(1360,1080989268317118505),(1361,968373436358566035),(1365,990909029970157716),(1368,1080949679992774677),(1370,900812295524917382),(1371,2695449),(1375,12544308441011691626564),(1376,92368641007625),(1377,1022418282630906004),(1378,2547720),(1380,62870046294216368882516103),(1386,12544240881519320178708),(1387,124258706907271),(1391,15972622344),(1394,109961632350269),(1395,137454323122354),(1397,63475284052849770200481939),(1398,51513588722096176306386513598047641608),(1400,572022030372397141),(1401,14610298739071461736514),(1403,20804714515),(1407,13577884560991651110985),(1410,564566552341255224669725327508),(1412,8117540287063797440645),(1415,981897982156013608),(1416,92369446215720),(1417,8855468596256908558504),(1418,18790817799),(1420,122060220833993),(1422,3137817),(1424,125907236200617),(1425,193520556744784),(1426,208914994782268),(1427,1711437684973281340),(1428,114856365533520330727522364),(1431,7969961829224622055559),(1437,77380144799411771899379857),(1441,1842018981268070406),(1442,8701445908878597832046021211340820),(1443,8412679167448890220630),(1444,153937332477957),(1445,14093884496544902553647),(1450,1013431426018943123),(1451,108312969494662),(1454,9224173766658688598148),(1455,10920940921525859852293),(1459,108863665012870),(1464,7583637512),(1468,16107962552),(1469,468400752277372936),(1472,1080987069294379104),(1473,1548296),(1474,3137544),(1476,393224),(1479,69826371108912),(1480,210015244730478),(1482,16040583354),(1483,1842148727130177542),(1484,68916741670855888258367620),(1485,1966243),(1486,15839568035),(1487,15369609379)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1556958 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x48203ac0750245 0x14d417687b50d6e 0x16fc4af86f90cc6 0x1fec2c4800b09fa) (w 0x2c64597816309ee 0x1f7403988510882 0xa4c07489d900ea 0x24cc1f9807d019e)) (q (w 0x22ec00540758c76 0x1ce0398850814b 0x24cc03980a50245 0x33c09f85890b7e) (w 0xe04555804b009a 0x244998075000e 0x18ec01685fb01da 0xd2405340079266))) (q (q (w 0x17ec0168007068a 0x18ec0208083003a 0x48a003c0051266 0x161423a85e3173a) (w 0xbfc0238637002e 0x1ddc39483030eba 0x164450440099266 0x226c45a88c100e2)) (q (w 0xf9c383801d90a6 0x11cc1a983050656 0x3ac21a861b0882 0x24cc19a80091612) (w 0x1f4c58440098bf6 0x2407680091266 0x216a004c5fb1266 0xb642b885100c2)))) (q (q (q (w 0x25f4374841b00c9 0x260456440418882 0x1f430d832f077e 0x3a40bc8b9908e6) (w 0x16fc3964047801a 0x1fac16a8adf009b 0x202418e87cd008e 0x1c4005839b0c82)) (q (w 0x24cc429889b116a 0x55c5a340478012 0x28cc3e340619266 0x104030804680cb) (w 0x15e2020c009001a 0x18dc23682930226 0x23fa023c55f0c76 0x29e2039c5c912aa))) (q (q (w 0x19aa03ac4730526 0x4e4023844300e6 0x10600486370082 0x1f631d895500e9) (w 0x1f418280610039 0x241a8834f0886 0x24cc21a8041066a 0x22d444589ae803b)) (q (w 0x33c03088531136 0x110c03e801d08e6 0xd3c19a8933086a 0x76004804106a2) (w 0x23044d78ab70a4d 0x24cc03088531136 0x240208351066a 0x11b4067846b060a))))) (q (q (q (q (w 0x11c2c24061803a 0x16400e80610abe 0x2d2004c0090082 0x110c0fc846d0526) (w 0xd3c02c895510b2 0x2e6c2fd855f0af6 0x7631d80750db2 0xa4c14581310169)) (q (w 0x1fa2020c63b08da 0x2ca023c6410216 0x5fc05940618126 0x118c4c4826900c2) (w 0x6d42a980410c3e 0x271c1cc8ad707c6 0x7437b81391236 0x18ec03a83251302))) (q (q (w 0x24cc2fd855f0af6 0x7600486d91736 0x1ed438180e31321 0x6cc14d82c51722) (w 0x16fc2b381f90162 0x14c02c85850f36 0x3400589810dee 0xcbc1c783b3077e)) (q (w 0x2e64239861f0c36 0x190400e86d901d2 0x3400489330016 0x1661a885888083) (w 0x95436782c902d5 0x1fb413d8a41164e 0x1f943f787f30fba 0x242457b85170006)))) (q (q (q (w 0x1ebc38186f51506 0x13dc47480758f6a 0x2b7a03ec00b0c62 0x216c45e808380e2) (w 0x24243228795150a 0x227404188b68127 0x2a8442d408390aa 0x242404187950126)) (q (w 0x1cb417685bf0df6 0x2b7a049c64105aa 0x95417480a78b7e 0x1fb43f4807104f6) (w 0x24c3f287f30fba 0x1f40d480938c62 0x24cc00e86d91736 0x104006800b0012))) (q (q (w 0x1d203ec005000e 0x16fc51d40758c62 0x11ac30d80751722 0x7436c807d060a) (w 0x24499800b0c82 0x10600280070082 0x2e441d784b113b9 0x24245928a4b095e)) (q (w 0x1bec2fe892309fa 0x196c23c81270df2 0x1904318800305da 0xf1c162894f0446) (w 0x1b645cd89330126 0xa6c18281110016 0x110c2208473008a 0x2c2407580350c3e)))))) (q (q (q (q (q (w 0x1b642fd80410eba 0x140038009003a 0x1bc420c80648013 0x6d4028829f07e2) (w 0x197c27b85bf0b16 0x190431880750b3e 0x16a4525401d869e 0xd642a885b0c46)) (q (w 0x10631882550109 0x1fbc2e183a112d1 0xb5432f80190fe6 0xc03a859f003a) (w 0x1fa200ec6410c62 0x7600e804585aa 0x1f6201acb110069 0x6fc3db40658142))) (q (q (w 0xcd41f480af0fe6 0x1dd455a82d515ca 0xa6c018801d0222 0x187c30d844108c2) (w 0x2a8427684eb09ca 0x16fc032401d858a 0x1d416a80fb1512 0x1d740228019069e)) (q (w 0x1165cd80eb0722 0x196152868d0f8d 0x25cc1f481b5015a 0x9ac30e8b671222) (w 0xbc019829b013e 0x11bc582800d0072 0x18ec00e80451732 0x151c27584e5098a)))) (q (q (q (w 0x224318853b0a92 0x2c32080351542 0xb1436c893309da 0x24440da8064803b) (w 0x2d5c339829b04d6 0x2c406140339542 0xc455a89730b0a 0x187c30d87270536)) (q (w 0x24cc1f4803308de 0x1d74009800b0c62 0xa6a009c6d90112 0x27c42378b5716ce) (w 0x15242a3809f0026 0x13b40058641006a 0x7406782c51266 0x139427586d90112))) (q (q (w 0x186c04f8a3a8027 0x33c009800d1732 0x2c36c8933003a 0x4c1d4800a8027) (w 0x2b9c10080428027 0x1d741508277145a 0x9a4030401d8abe 0x2ca018c55f1302)) (q (w 0x6b42bc8221015e 0x21641f781b50062 0x7456b8a3b1302 0x27d422f89550a5a) (w 0x1524009855f01fa 0x139436c89330a8e 0x1f3a009c4ed09d6 0x4c31b401d863a))))) (q (q (q (q (w 0xc600c898e8027 0x75a019cb471169 0xa2409a40458026 0x2e744d389db040a) (w 0xc3c2af85cb0bc6 0x6d416a842e80c3 0x1844fc85850fd6 0x2c27a84c50abe)) (q (w 0x1d631189d080cb 0x1f646087eb05aa 0x48c42a8b1100e9 0x2c032807d0116) (w 0x131431d80450c6e 0x24cc00380090026 0x13dc4be4045800a 0x2c3c320834b13e6))) (q (q (w 0x18c404580330246 0x8ba032c00b1266 0x28b41ef81f9013a 0x11ba03ac5c90b06) (w 0x186c14d8b990072 0x274416280750c3a 0x194460888f0c46 0x2c4998013098a)) (q (w 0x11140218ae68073 0x28b43bb820104ee 0x207c44785c91476 0x172403040438abe) (w 0x18ec01c804313f2 0xe600989330c6e 0x75a021c07116e1 0x3a427484f10072)))) (q (q (q (w 0x140048013008a 0x4f442d4009800e 0x48c426884f10aa 0x35c23b401388ea) (w 0x1160dd86d08073 0x2152030cb5f0189 0x137a032c8c10246 0x1f4429381bb07ee)) (q (w 0x2a0c38c81010d9e 0xc39e87390d52 0x1d612a80710616 0xe3454f819f14bd) (w 0x26541ff8a830f4e 0x2bcc22988430e7a 0x2d0c29788f90d76 0x26c403880d901a6))) (q (q (w 0xc50483370672 0x182042c43700e2 0x1bbc062406185a6 0xb4c0b387a88113) (w 0x954318886f0172 0x1ea45418b5e8117 0x227400580b90116 0x228c12a8897113e)) (q (w 0x2d5427380308117 0xab445b403189de 0x2e4484836a8127 0x50c2cc85c107fe) (w 0x18c400185a905d2 0x1f5204ec2550616 0x242402d409f863a 0x1c5438186f50d52))))))) (q (q (q (q (q (q (w 0x25ec19a83670e3a 0x23a2050c63100e2 0x154c06784f70092 0x28c40558425001e) (w 0x1aa4073400f82fe 0x114c39e80498dea 0xc432c852d086a 0x27c050800f098a)) (q (w 0x234c01c87f30c82 0x24cc1858629013a 0x3e005863100e2 0x233a01cc4250ab1) (w 0x24c038800f16e2 0x27ec576400f8116 0x2dec37c86fd1202 0x18c4038800305de))) (q (q (w 0x22c412a88ab115a 0x2860388176813f 0x1c541fb83d306c1 0x10e402f40ab8efe) (w 0xcf41ff838d099a 0x1c4438a85a90156 0x170c4b48a4a8157 0x13142a983f3012a)) (q (w 0x16342d4805f05e6 0x190431284370006 0x42202fc59f09ee 0x2562af80c1124a) (w 0x25442a830b00bd 0x1f743df822b02f2 0x33449d84f70ff6 0x215c005859f125a)))) (q (q (q (w 0x213c428885b109a 0x2b626980c880bf 0x213c42d805f10a6 0x22f202fc003109a) (w 0x22c2058c033017e 0x1c02f80438086 0x2ce00280091266 0x6542df87b11721)) (q (w 0x9542c986410182 0x2141838944816b 0xb240db80b51196 0x10404e86d105a6) (w 0x17c001859304aa 0x54c3128933000e 0x2cc004859f0a12 0x63a05bc0050016))) (q (q (w 0x2c4c46782f30afe 0x234c06e83350672 0x54c2cf8509016e 0x24cc003805f0006) (w 0x24002800b0c82 0x22f2059c0b3086e 0x17c0598093016a 0x2c49980070012)) (q (w 0x18444e4093800a 0x27ec37780411542 0x96428685091626 0x37412a859f066a) (w 0x227c4518899112e 0x17c00586310126 0x24cc00480070006 0x2a840454041800a))))) (q (q (q (q (w 0x124a02fc933109a 0x4bc53c4061896e 0x19040c1408b835e 0x2134451800b0c62) (w 0x17e499805f0abe 0x2b9c4e489ef1459 0x1d7424782770892 0x2445cd85a30116)) (q (w 0x24e2af815f1266 0x27bc10d82011459 0x42413b839315ce 0x2ce589855f0eba) (w 0x15e41c980d50b75 0x122c05981af0116 0x2c4c048815f0126 0x18dc499855f0cd6))) (q (q (w 0x11d4007809e8127 0xd413d809f8016 0xd6499800b0c82 0x2a640a3808d0861) (w 0xa4401d408d801a 0xecc1dc8087029e 0x5ec2a9808d0072 0x147c01a80311376)) (q (w 0x17c31d89330122 0x2d0a006c00d0126 0xffc1fb838d008a 0x97412a8143118a) (w 0x231c2c785a900ea 0x230445488c310a6 0x147c4cd40318006 0x2e6c00d80f1001a)))) (q (q (q (w 0x17c04980130062 0xfa00dc93308ea 0x215c42787fb03e6 0x5744998003013e) (w 0x3c45840358016 0x11d4499803510b6 0x216c2c68854801f 0x6c00740359542)) (q (w 0xd400984750062 0x24020805f0126 0x4e0028933000e 0x19ac007800d0e19) (w 0x24c01a86371736 0x1c009893300be 0x3602080050012 0x190c1c683f506d9))) (q (q (w 0x18c457880030cc2 0xbbc1268796801f 0x248c3808a4f0cc6 0x298c001869f0d4e) (w 0xce4284857e8027 0x3742cf815305e6 0x230c429818f086e 0x25c444d88c11152)) (q (w 0x1400180330c82 0xc624e80608037 0x82c5c883d70281 0x1c4c38189091246) (w 0xcd4293871d0e2a 0xc2c32084f70062 0x1f441e482648063 0x20944f388c50a4e)))))) (q (q (q (q (q (w 0x1ebc3d886a9129a 0x164401888e90f6a 0x230c429815d0616 0xc6001889b1152) (w 0x2404380822505dd 0xe34330869f0d4e 0xb4c164850512c2 0x3e457889d113e6)) (q (w 0x213c31284d30c82 0x48c42b884d0073 0x6c23a80650062 0x174400480070006) (w 0x2c31889330db2 0x4a00dc005001a 0x200c018c7fb101a 0x6bc19688af0742))) (q (q (w 0x178c4de89a7031a 0x24cc4fc85070b7e 0xee27b86370016 0xbc0ac831d0f99) (w 0x1bc2f485eb0f3e 0x6bc045857914f2 0x13dc15f855f115e 0x1b6401d88531066)) (q (w 0x202017c6371266 0x11e4126869f018e 0x20242898b890206 0x214c0388641005e) (w 0x1b642e8803b1136 0x157c00586311266 0x1894318805a805f 0x1c0c37a86a91212)))) (q (q (q (w 0x23a401dc7b50f5e 0x1b6445488c310a6 0xfe017800b1266 0x1ed437a86a91129) (w 0x213a020c663171e 0x27e42df80410d22 0x18c4499802f007e 0xa4c0b8402f8016)) (q (w 0x16fc2f18047134e 0x2c31d897113f2 0x6c01780170c6e 0x340048005000e) (w 0x5c41498036807f 0x23c19a87eb0272 0x22a4461885301ba 0xbc00b803f116a))) (q (q (w 0x18dc31d801b0abe 0x1c004800d0db2 0x732003c0051266 0x1ed43d886f513ca) (w 0x26c3da40099722 0x263188b910012 0x22e4453803b1721 0x36320800910a2)) (q (w 0x3200bc009008d 0x243c00582a90b7e 0x3600280070956 0x19a42af80bd0145) (w 0x1c255890f001a 0x6e2af86e0801b 0xa2457389ef1625 0x2541c9844d0036))))) (q (q (q (q (w 0x157c15482a1002a 0xbe00282a90182 0x2b9c1478099002d 0x540ba89ef089a) (w 0x1b141c983c30036 0x15c1f380530b7e 0x2c4c06080950266 0x14f4005806b0c82)) (q (w 0xbc31c854d0a8a 0x1c00284ab001a 0x263208008801b 0x161419a81b50d0d) (w 0x2c00485bf0272 0x12a445488b50c66 0x362af8007001a 0x157c34b866f0b09))) (q (q (w 0x5a4429889b00e2 0x1c24f84a1000a 0x19045c28b90802b 0x1c400a85bf0016) (w 0x140b488531136 0x34003849f0942 0x565068588801b 0x5200bc6310091)) (q (w 0x149c5c883350b7e 0x76c00b871d0f6a 0x214c038800b0c82 0x128444d830b1186) (w 0x56003849f1182 0x1dc411682291445 0x23a45c883d703ea 0xc3d487b506b2)))) (q (q (q (w 0x270a00dc6410c52 0x18743e68927019e 0x70c4ff899f03de 0x1fac4bb88e50eee) (w 0xbb412182c505aa 0x6c38186a905de 0x54154800b1186 0x128444d80050ba2)) (q (w 0x56003849f1182 0x274335899710a5 0x5400588c70b1a 0x128444d88a91182) (w 0x340038005093e 0x621b8000802b 0x1ed437a8af700cd 0x18cc0018b910d46))) (q (q (w 0x28aa00dc641086e 0x22244a2803d0446 0x1c2437c81f50416 0xa7c37689011212) (w 0xc2df8589036a 0xcd4284850d0c82 0x6c33c87b4805f 0x6e06e802f1722)) (q (w 0x400586410b3e 0x18cc1aa88c310a6 0xbe45a88c10c52 0x1b4c5798311101d) (w 0x17442ca876b0e1e 0x167c335850d0a12 0x18a421b80030c82 0x72401489970016)))))))) (q (q (q (q (q (q (q (w 0x22d44608355005e 0x1c00288c30956 0x2292014c015001a 0xd644b0402f8b3e) (w 0x143428483ab1696 0x24243e587b50c82 0x1f0c37686f50016 0x228c5428001109a)) (q (w 0x227c31986290006 0x600384a9005e 0x213445286410035 0x42e8890f0552) (w 0x12a4002889f005e 0x63198629000e 0x139c52885c9161d 0x5fc21685570846))) (q (q (w 0x13dc2cf800a8037 0x51200dc6690036 0x231456a82a7126a 0x1a7c4a687cb11fa) (w 0xbe21b80030d42 0x10dc56a86b91341 0x2a01bc339066e 0xa8c30582f30c8e)) (q (w 0xcdc21b86331686 0x248c39e86f50672 0x3fc00180370e66 0x1a201bc001005e) (w 0x15c406d8a09041a 0x149c47a80030b1a 0x36418587450e32 0x11fc3a0894d15aa)))) (q (q (q (w 0x2e4201dc4370c66 0x19042cf850d13ba 0xaa40c882230016 0x14001885b1562) (w 0x6c3df403d819e 0xf448782a90fba 0x231456a85270076 0x25343e587190f66)) (q (w 0x11fc3a08745145e 0x140178115006e 0xc2c2e284370c66 0x264a00dc6290002) (w 0x15bc592826b019e 0x23d4484871f15aa 0xc2c21b8629129a 0xbe2cd859d0b2e))) (q (q (w 0xbc3d78b910015 0x400d859d0b32 0x15c2000c633000a 0x23d406d88410eca) (w 0x6e2c6830b0c52 0x6c35086610155 0xaa448788bd0b1a 0x22e40cc830b10a2)) (q (w 0x1400180011132 0x1afa000c0070952 0xa7c15189351696 0x1bb43a087af1482) (w 0x6e32086330df6 0x6443d980cf1689 0x9c422a82231696 0x1b5c1c682fb0e3e))))) (q (q (q (q (w 0x6c4848881023e 0x3340a985090fda 0x233c00586410b3e 0xc0e482a9121e) (w 0x1c254889d000a 0xbe21b86331196 0x190412c811f0111 0x2c12a86330006)) (q (w 0xd412a8085061a 0xbc42a88cb119e 0x1c254889d1212 0xac59d4037916e) (w 0x167c0bd801d09ee 0xdc334800b026e 0x21544a6871b0fda 0x1c40bb88b7005e))) (q (q (w 0x22dc0ae802f10aa 0xa42548001113a 0x600a800d000e 0x22a425480a1112d) (w 0x16fc267401d800e 0xa8c07a86f50016 0xa630786070ab6 0x1bd400587b50745)) (q (w 0x16cc2f680c50b7e 0x2b14062402b8b4e 0x15b4015856b032e 0x18cc456815d0052) (w 0x1c445585910392 0x19a418e87c9085a 0x12a444b88a7121e 0x7447a80071152)))) (q (q (q (w 0x22a425488970086 0x47c0ce401d800e 0x6c1c689090d7a 0x183c30885650ad6) (w 0x16a4320858d0006 0x183c2d4858d05e2 0x6e308801b11ea 0x16fc2d5855b0d1d)) (q (w 0x5545c88a1901c2 0x1ed4594811f0756 0x1bd447a89090f06 0x6c15186ed0de2) (w 0x5742d4850d0a12 0x2c2c686410b3e 0x213c154890f1162 0x12a43198897003a))) (q (q (w 0x22b445488a71156 0xc00680150002 0x15b2000c007000a 0x2424151896d0c1e) (w 0x188c38186f511ea 0x2e4446087b50f5e 0x190431988c30012 0x214c038800b014e)) (q (w 0x126c45a84a71136 0x260038001094a 0x69c08382b30235 0x157c18780791642) (w 0xbb451c8b96801b 0x1f43f584e3071a 0x1400182c5129e 0x143431988c31066)))))) (q (q (q (q (q (w 0x126c45a859f0a12 0x560038001094a 0x1fac51d82d50099 0x68407580e90eee) (w 0x190408b801512f2 0x20cc154800d0016 0x140038001094a 0x1fac16a87fe8037)) (q (w 0x17c200ec0cf01d2 0x27341c783df012e 0x540c5825f0b96 0x6c30e801d052e) (w 0x24154800b001a 0x126c41984a7000a 0x1c00084a5118e 0x12942e88b788013))) (q (q (w 0x3600480070002 0x174400682a91701 0x425284a70012 0xe32000c007000a) (w 0xd8c474850509f6 0x253448489230cc2 0x1d6c3a8874f0d52 0x2620280031646)) (q (w 0x3648080030049 0x8200ac1570001 0x1d6c35387011482 0x164c42b401b8d52) (w 0x1a943c1801b15fe 0x9443ab800c8037 0xb442b806305a6 0x6c53181030046)))) (q (q (q (w 0x36319847908ea 0x96a00dc0550001 0x81422182750582 0xa842e58073129e) (w 0x2d1c2af830f13f2 0x1c002849b105e 0x2c7432e401d8002 0x33c0bc8ac1020a)) (q (w 0x20d448684f70a52 0x188416084950c7e 0x23fc4a785bf0c62 0x9d413f82bf0032) (w 0x172c002830f040a 0x12ac1a884b713f2 0xd54000852b000e 0x2b0436540218abe))) (q (q (w 0xc2011c12b015e 0x18d42fa8243068e 0x29dc1618023052e 0x6d402880210c2e) (w 0x1e7c1de83b30742 0x23fc4c080191236 0x253c2df82bf06a2 0x74255827504fe)) (q (w 0xd542958007002a 0x172c002830f040a 0x862af800113f2 0x122417f82c115d5) (w 0x22c0108775090a 0x157c102827504fe 0x12ac15f8005061e 0x14ac0038015003a))))) (q (q (q (q (w 0x44fc85cb06aa 0x2e7c1968a788043 0x740108011031a 0xe2008c355002a) (w 0x44091885510ae 0x18c400080050006 0x461aa8015003a 0x763508a7d0d3d)) (q (w 0x190426889431721 0x16fc46988b10026 0x2c44fc80bf0936 0x14ac00380050246) (w 0x189400440218002 0x215c42d849b109e 0x1c008802110a2 0x2b2004c0150002))) (q (q (w 0x2400540118006 0xc0c5c189768013 0x17744ce805d009e 0xaa40e0818b022e) (w 0x162010c009000a 0x8e38383030386 0x1a1434f84f70cc9 0x7bc02e804b020a)) (q (w 0x6aa012c1c306a2 0x1cac0b2830b003e 0x8c2df85e7004a 0x39406f84ab0662) (w 0x840c880cf01d2 0x4741aa852b000e 0x2c00282a9132e 0x27e200fc0010012)))) (q (q (q (w 0x42af81a700ee 0x7c010c005132e 0x73c4cb401f8012 0x400f8009000a) (w 0x37c01184aa8013 0x1c00280e901ca 0x200fc0010a56 0xa60028997039e)) (q (w 0x6942558aa30045 0x64c56182190d92 0x1c383801f0c3a 0x1415480010a56) (w 0x945ae401f8042 0x3a407280df0956 0x155413a82bd019e 0x172c2f38b950322))) (q (q (w 0x2c173801f0b7e 0x241aa852b000e 0x400289970552 0x14ac00289970cd6) (w 0x44427401f8002 0x12ac23a812310b6 0x42958007000a 0x382008c01f06aa)) (q (w 0x2a4c23c82ed0ebe 0x103400686230b52 0x18c42b885b0812 0x20c56f824500e2) (w 0x18cc1aa80350006 0x156c008849b168e 0x1c00289f90e0e 0x2d1a006c01f0002))))))) (q (q (q (q (q (q (w 0x1c008849b014a 0x142df801f0002 0x5e456087788023 0xfac25b81b502de) (w 0x173c3cd82bb07de 0x157c1738b950d8a 0x24006823d0022 0x243405d400d803e)) (q (w 0x110c22384aa8023 0x3dc00c81108047 0x5e456081048033 0x2ec0088835019e) (w 0x157c57380230032 0xd54000852b000e 0x9d400f800d05ce 0xaec15e82b1000a))) (q (q (w 0x3e400740118012 0x19442b849b109e 0x2bdc00881230066 0x2e443da86f50d52) (w 0x142df85c9172a 0x34318852b000e 0x19040008009003e 0x6f433640098016)) (q (w 0x1984350801d129a 0xb4c2828961071a 0x3e44e889f30592 0x5244278af109a6) (w 0x19442b849b0c46 0x244fc81230066 0x1c00280030c82 0x7c31883550a56)))) (q (q (q (w 0x2c4b880010016 0x1b453140098002 0x3441ca400d8002 0x6c34f80ff0206) (w 0x1f7442b80030e46 0x132c21e400f8012 0x1364077401189f2 0x1f741228011001e)) (q (w 0x40048633001a 0x16fc023800a801b 0x140068b4713f2 0x4a006c0090002) (w 0x14e416a83fd0fde 0x1ecc381895305da 0x19040548b910f6a 0x27e42df80090016))) (q (q (w 0x48c003849b0002 0x4002800d08ea 0x2c320872c801f 0x464fc85bf1622) (w 0x4403281490981 0x11d41aa852b000a 0x213c00080090fba 0x1c006849b001e)) (q (w 0x3e18581aa801b 0x29740d0822312b5 0xb1416482d313e6 0x1fbc4e8864101f2) (w 0x18a400780cf01ae 0x1b32007c6310006 0x1fb4008c64102ba 0x4c269800e8027))))) (q (q (q (q (w 0x443f3400f889e 0x22dc34987e88023 0x14dc1ad8a748027 0x140434f874f0206) (w 0x4424d801305a2 0x1c010800b001e 0x1415480010012 0xa40064009801a)) (q (w 0x5445340098012 0x1c00488970942 0x126c0ab8898801b 0x24000800d094e) (w 0x48c4f5400d800e 0x40038005168e 0x128445e400f8012 0x5c3da40119146))) (q (q (w 0x19044e8865f05a6 0x214400bc00b0c62 0x18944fc80210b7e 0x44000800d09a6) (w 0x6645c80070012 0x23944bb864d0ed9 0x2c4e88013058a 0x645a382a9132e)) (q (w 0x134c31280050022 0x1284000800d0012 0x16fc00b4011800e 0x1894007884d13f2) (w 0x227c000800d09a6 0x4e00480150022 0x23944bb807f0e61 0xb14572880309ee)))) (q (q (q (w 0x19044e8820313e6 0x4c154800b0c62 0x1400a80110956 0x113c26986250a56) (w 0x400680070012 0x142e88028800b 0x129c24d8898801b 0x22e4250889e8023)) (q (w 0x2c545a482f88027 0x1bf448481e3004e 0x5e31282ef0df6 0x10042d680f30ea9) (w 0x1cd400b40198312 0x1442682550032 0x3c4fc85bf0ac2 0x540098001001a))) (q (q (w 0x1cf200dc0070012 0x128442880050d62 0x5400680070036 0x95400c8016803b) (w 0x6c2508851003a 0x27e42df8561000a 0x4c000800d001e 0x5e0038009002a)) (q (w 0x6642684a110a1 0x2400a800d14da 0xc5a00dc0070dda 0x189403d80d301b2) (w 0x16fc527800a803b 0x1cdc29780fe803f 0x1e9c52f85af003e 0x1ebc00d801d132a)))))) (q (q (q (w 0x1400186fb0d42 0x400789f90ac2 0x5400680190026 0x10e41c280070012) (w 0x142c52f401b802e 0x6c4a68909157e 0x340078001002e 0x1cda00bc625002a)) (q (w 0x6e00189d512d6 0x14bc00d8799003d 0x180c21d80d90e4a 0xc1422983db0c22) (w 0xc2d385af137a 0x2400c801313f2 0x34007894d0c4a 0x1c0008005002a))) (q (q (w 0x1944320800a8007 0xe31289090006 0xfe400187511645 0xe0008005002e) (w 0x4444b84a1114d 0x142698002800b 0x240008007002a 0x2c318812c8003)) (w 0x2 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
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
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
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
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h11 h12 h16 h27 h28 h31 h32 h44 h62 h64 h115 h116 h122 h124 h127
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u115 Z3027 115) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1556958 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3968,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1066 85),Z2025,(R u57 Z2920 57)⟩,⟨⟨Z186,Z4085,Z186,Z186⟩,(R Z1310 u28 28),(R (R Z2195 u11 11) u44 44),Z3333⟩,⟨(R (R (R u12 (R Z589 u11 11) 12) u28 28) u44 44),(R u101 (R u65 Z1703 65) 101),Z2388,Z3618⟩,⟨(R (R Z829 u76 76) u96 96),(R Z1869 u116 116),(R u115 Z2639 115),Z3828⟩⟩,⟨⟨⟨Z35,Z3991,Z35,Z35⟩,(R u85 Z1112 85),Z2050,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z344,Z4109,Z344,Z344⟩,(R (R (R u27 Z1363 27) u28 28) u31 31),(R u124 Z2257 124),Z3433⟩,⟨Z681,Z1753,Z2417,Z3663⟩,⟨Z920,Z1905,(R u101 (R u85 Z2742 85) 101),Z3875⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4010,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1180,(R u121 Z2093 121),(R u62 (R u57 Z3106 57) 62)⟩,⟨⟨(R u65 Z441 65),Z4133,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u85 Z1493 85),(R u101 Z2322 101),Z3501⟩,⟨Z716,(R u115 Z1797 115),Z2471,Z3718⟩,⟨(R u115 Z969 115),(R u101 Z1939 101),Z2814,Z3901⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4037,(R u12 Z149 12),(R u12 Z149 12)⟩,Z1218,Z2150,(R (R Z3234 u31 31) u64 64)⟩,⟨Z492,(R (R Z1550 u96 96) u126 126),(R u62 Z2348 62),Z3564⟩,⟨Z764,(R Z1839 u44 44),Z2541,Z3776⟩,⟨Z1017,(R u101 Z1986 101),(R Z2885 u64 64),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3972,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u21 Z1078 21),Z2030,(R u57 Z2924 57)⟩,⟨⟨(R Z193 u76 76),Z4091,(R Z193 u76 76),(R Z193 u76 76)⟩,Z1316,Z2205,Z3339⟩,⟨(R Z643 u5 5),Z1724,Z2394,Z3635⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1879 37),(R (R (R u115 Z2645 115) u116 116) u123 123),Z3832⟩⟩,⟨⟨⟨Z61,Z3995,Z61,Z61⟩,(R u21 Z1133 21),Z2055,(R u57 Z2954 57)⟩,⟨⟨Z395,Z4115,Z395,Z395⟩,(R u124 Z1435 124),(R u124 Z2266 124),Z3439⟩,⟨(R Z695 u16 16),Z1757,(R Z2432 u127 127),Z3674⟩,⟨Z925,(R u37 Z1909 37),(R u62 Z2764 62),Z3879⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4020,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u32 Z1190 32),(R u121 Z2106 121),(R u57 Z3118 57)⟩,⟨⟨(R u65 Z449 65),(R Z4140 u127 127),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u62 (R u32 Z1504 32) 62),(R u62 Z2332 62),Z3510⟩,⟨Z720,(R u115 Z1801 115),Z2477,Z3724⟩,⟨Z989,(R u37 Z1959 37),(R u115 Z2838 115),Z3907⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4041,(R u12 Z156 12),(R u12 Z156 12)⟩,(R Z1230 u96 96),Z2161,(R u124 Z3307 124)⟩,⟨Z504,(R (R (R Z1604 u91 91) u96 96) u127 127),Z2362,Z3570⟩,⟨Z769,(R Z1843 u44 44),Z2562,Z3783⟩,⟨(R Z1037 u116 116),(R u101 Z1997 101),Z2899,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3977,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1085 21),Z2042,(R u57 Z2928 57)⟩,⟨⟨Z288,Z4096,Z288,Z288⟩,Z1325,(R Z2220 u123 123),Z3384⟩,⟨Z650,Z1729,Z2401,Z3651⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1890 101),Z2663,Z3840⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3999,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1157 85),Z2060,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z402,Z4120,Z402,Z402⟩,(R u85 Z1475 85),(R u37 Z2287 37),Z3458⟩,⟨Z705,Z1762,(R (R Z2457 u16 16) u44 44),Z3694⟩,⟨Z930,Z1931,(R u62 Z2770 62),Z3883⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4024,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u32 Z1197 32),Z2135,(R (R u62 Z3179 62) u64 64)⟩,⟨⟨(R u12 Z460 12),(R Z4147 u127 127),(R u12 Z460 12),(R u12 Z460 12)⟩,(R u32 Z1514 32),Z2340,Z3517⟩,⟨Z724,(R u115 Z1811 115),Z2482,Z3759⟩,⟨Z996,(R u37 Z1969 37),Z2859,Z3912⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4046,(R u12 Z161 12),(R u12 Z161 12)⟩,(R u57 (R u27 Z1248 27) 57),(R Z2168 u122 122),Z3321⟩,⟨Z556,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),Z2373,Z3577⟩,⟨Z773,Z1848,Z2567,Z3816⟩,⟨(R Z1041 u116 116),Z2009,(R Z2908 u116 116),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3983,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1107 85),Z2046,(R u121 Z2941 121)⟩,⟨⟨Z333,Z4104,Z333,Z333⟩,(R Z1338 u122 122),Z2251,Z3415⟩,⟨(R Z665 u69 69),Z1749,Z2409,Z3656⟩,⟨Z898,(R u101 Z1895 101),(R u37 (R u21 Z2716 21) 37),Z3866⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4006,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1167 85),(R u57 Z2070 57),(R u124 (R (R (R Z3100 u116 116) u122 122) u123 123) 124)⟩,⟨⟨Z406,Z4127,Z406,Z406⟩,(R u85 Z1484 85),(R u101 Z2311 101),Z3488⟩,⟨Z712,Z1774,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3712⟩,⟨Z942,(R u101 Z1935 101),Z2792,Z3897⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4029,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u32 Z1202 32),(R Z2141 u44 44),(R u62 Z3183 62)⟩,⟨⟨(R u12 Z474 12),(R Z4161 u127 127),(R u12 Z474 12),(R u12 Z474 12)⟩,Z1532,Z2344,Z3524⟩,⟨Z755,Z1822,Z2486,Z3763⟩,⟨(R Z1011 u28 28),(R u37 Z1973 37),(R Z2880 u64 64),Z3940⟩⟩,⟨⟨⟨Z177,Z4081,Z177,Z177⟩,(R u121 Z1280 121),(R Z2191 u44 44),Z3326⟩,⟨(R (R Z563 u76 76) u91 91),(R u37 (R u1 Z1677 1) 37),Z2383,Z3614⟩,⟨Z805,Z1859,(R (R Z2589 u116 116) u122 122),Z3824⟩,⟨(R u85 Z1060 85),Z2019,(R u57 Z2915 57),Z3962⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3969,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u85 Z1068 85),Z2026,(R u57 Z2921 57)⟩,⟨⟨(R Z188 u76 76),Z4086,(R Z188 u76 76),(R Z188 u76 76)⟩,(R Z1311 u28 28),(R Z2196 u11 11),Z3334⟩,⟨(R (R (R (R u12 (R Z590 u11 11) 12) u16 16) u28 28) u44 44),(R u101 (R u65 Z1704 65) 101),Z2389,Z3619⟩,⟨Z830,(R Z1870 u116 116),(R (R (R u115 Z2641 115) u116 116) u123 123),Z3829⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3992,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1129,Z2051,(R u62 (R u57 Z2951 57) 62)⟩,⟨⟨Z372,Z4110,Z372,Z372⟩,(R (R (R u27 (R Z1364 u11 11) 27) u28 28) u31 31),Z2260,Z3434⟩,⟨Z690,Z1754,Z2421,Z3665⟩,⟨Z922,(R u37 Z1906 37),(R u101 (R u85 Z2745 85) 101),Z3876⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4015 u127 127),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1182,(R u121 Z2096 121),(R u62 (R u57 Z3111 57) 62)⟩,⟨⟨(R u65 Z443 65),Z4135,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1496,Z2325,Z3505⟩,⟨Z717,Z1798,Z2472,Z3719⟩,⟨(R u115 Z972 115),(R u101 Z1941 101),Z2815,Z3904⟩⟩,⟨⟨⟨(R u12 Z150 12),Z4038,(R u12 Z150 12),(R u12 Z150 12)⟩,Z1221,Z2152,(R (R Z3235 u31 31) u64 64)⟩,⟨Z495,(R (R Z1552 u96 96) u126 126),(R u62 Z2349 62),Z3566⟩,⟨Z765,(R Z1840 u44 44),Z2553,Z3778⟩,⟨Z1020,(R u101 Z1987 101),Z2887,Z3948⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3973,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1080 21),Z2031,(R u57 Z2925 57)⟩,⟨⟨Z247,Z4092,Z247,Z247⟩,Z1317,Z2211,Z3340⟩,⟨Z645,Z1726,Z2395,Z3639⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1882 37),(R (R u115 Z2646 115) u123 123),Z3833⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3996,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1141 21),Z2056,(R u57 Z2955 57)⟩,⟨⟨Z396,Z4116,Z396,Z396⟩,(R (R (R Z1441 u76 76) u91 91) u96 96),(R Z2271 u76 76),Z3446⟩,⟨Z698,Z1758,Z2435,Z3680⟩,⟨Z926,(R u37 Z1910 37),Z2765,Z3880⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4021,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u32 Z1191 32),(R u121 Z2109 121),(R u121 Z3150 121)⟩,⟨⟨(R u65 Z450 65),Z4142,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u62 Z1510 62),Z2333,Z3512⟩,⟨Z721,(R u115 Z1808 115),Z2479,Z3752⟩,⟨Z990,(R u37 Z1960 37),(R u115 Z2839 115),Z3908⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4042,(R u12 Z158 12),(R u12 Z158 12)⟩,Z1235,(R Z2164 u122 122),(R (R (R Z3314 u96 96) u126 126) u127 127)⟩,⟨Z505,(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),Z2366,Z3572⟩,⟨Z770,(R Z1844 u44 44),Z2563,Z3794⟩,⟨(R Z1038 u116 116),(R u101 Z1998 101),Z2900,Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3980 u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1103 85),Z2043,(R u57 Z2929 57)⟩,⟨⟨(R Z298 u69 69),(R Z4101 u127 127),(R Z298 u69 69),(R Z298 u69 69)⟩,Z1328,(R Z2221 u123 123),Z3388⟩,⟨Z651,Z1732,Z2402,Z3652⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1891 101),Z2666,Z3841⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4000,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1158 85),Z2061,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z403,(R Z4123 u127 127),Z403,Z403⟩,(R u85 Z1478 85),(R u101 Z2304 101),Z3460⟩,⟨Z706,Z1763,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3707⟩,⟨Z932,(R u101 Z1932 101),(R u62 Z2771 62),Z3885⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4025,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u32 Z1199 32),(R Z2138 u44 44),(R (R u62 Z3180 62) u64 64)⟩,⟨⟨(R u12 Z463 12),Z4154,(R u12 Z463 12),(R u12 Z463 12)⟩,(R u62 (R u32 Z1515 32) 62),(R u62 Z2341 62),Z3519⟩,⟨(R (R (R Z745 u11 11) u16 16) u31 31),Z1813,Z2483,Z3760⟩,⟨Z999,(R u37 Z1970 37),Z2863,Z3913⟩⟩,⟨⟨⟨Z164,(R Z4049 u127 127),Z164,Z164⟩,(R u57 (R u27 Z1251 27) 57),(R Z2169 u122 122),Z3322⟩,⟨(R (R Z559 u76 76) u91 91),Z1659,(R Z2376 u126 126),Z3578⟩,⟨Z774,Z1849,Z2577,Z3820⟩,⟨(R u21 Z1044 21),Z2011,(R Z2910 u116 116),Z3957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3984,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1108 85),Z2047,(R u121 Z2942 121)⟩,⟨⟨Z334,Z4105,Z334,Z334⟩,(R Z1339 u122 122),(R u124 Z2252 124),Z3417⟩,⟨(R Z670 u69 69),Z1750,Z2412,Z3658⟩,⟨Z899,(R u101 Z1896 101),(R u37 (R u21 Z2719 21) 37),Z3868⟩⟩,⟨⟨⟨Z87,Z4007,Z87,Z87⟩,(R u85 Z1168 85),(R u57 Z2074 57),(R u124 (R (R (R Z3102 u116 116) u122 122) u123 123) 124)⟩,⟨⟨(R u1 Z411 1),Z4128,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u85 Z1487 85),(R u101 Z2316 101),Z3495⟩,⟨Z713,(R Z1788 u51 51),Z2464,Z3713⟩,⟨(R u27 Z944 27),(R u101 Z1936 101),(R Z2803 u126 126),Z3898⟩⟩,⟨⟨⟨Z139,Z4030,Z139,Z139⟩,Z1205,(R Z2143 u44 44),(R (R u62 Z3184 62) u64 64)⟩,⟨⟨(R u12 Z475 12),(R Z4164 u127 127),(R u12 Z475 12),(R u12 Z475 12)⟩,Z1543,(R u62 Z2345 62),Z3525⟩,⟨Z761,Z1825,Z2488,Z3764⟩,⟨(R Z1013 u28 28),(R u37 Z1974 37),(R Z2881 u64 64),Z3942⟩⟩,⟨⟨⟨Z179,Z4082,Z179,Z179⟩,(R Z1282 u91 91),(R (R Z2192 u11 11) u44 44),Z3327⟩,⟨(R (R (R u12 (R Z586 u11 11) 12) u16 16) u28 28),(R u37 (R u1 Z1678 1) 37),Z2385,Z3615⟩,⟨Z807,(R Z1865 u116 116),(R (R Z2591 u116 116) u122 122),Z3825⟩,⟨(R u85 Z1062 85),Z2021,(R u57 Z2917 57),Z3963⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3970,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 (R Z1075 u69 69) 85),Z2028,(R u57 Z2922 57)⟩,⟨⟨(R Z191 u76 76),Z4087,(R Z191 u76 76),(R Z191 u76 76)⟩,(R Z1312 u28 28),Z2198,Z3335⟩,⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),Z1712,Z2390,Z3620⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1875 37),(R (R (R u115 Z2642 115) u116 116) u123 123),Z3830⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3993,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1130 21),Z2052,(R u62 (R u57 Z2952 57) 62)⟩,⟨⟨(R Z379 u16 16),(R Z4113 u127 127),(R Z379 u16 16),(R Z379 u16 16)⟩,(R (R u27 (R Z1365 u11 11) 27) u28 28),(R u124 Z2261 124),Z3436⟩,⟨Z691,Z1755,Z2426,Z3668⟩,⟨Z923,(R u37 Z1907 37),(R u101 (R u85 Z2746 85) 101),Z3877⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4016 u127 127),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u32 Z1187 32),(R u121 Z2100 121),(R u62 (R u57 Z3112 57) 62)⟩,⟨⟨(R u65 Z446 65),Z4136,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1500,Z2329,Z3508⟩,⟨Z718,(R u115 Z1799 115),Z2473,Z3721⟩,⟨(R u115 Z981 115),Z1957,(R Z2829 u51 51),Z3905⟩⟩,⟨⟨⟨Z151,Z4039,Z151,Z151⟩,Z1224,Z2154,(R (R Z3236 u31 31) u64 64)⟩,⟨Z502,(R (R (R Z1601 u91 91) u96 96) u127 127),Z2356,Z3568⟩,⟨Z767,Z1841,Z2554,Z3780⟩,⟨Z1023,(R u101 Z1995 101),Z2893,Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3975,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1081 21),Z2034,(R u57 Z2926 57)⟩,⟨⟨Z284,Z4093,Z284,Z284⟩,Z1319,(R Z2217 u123 123),Z3341⟩,⟨Z647,Z1727,Z2399,Z3641⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 (R Z1888 u5 5) 37),Z2659,Z3835⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3997,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1142 21),Z2057,(R u57 Z2956 57)⟩,⟨⟨Z400,Z4118,Z400,Z400⟩,(R u21 Z1452 21),Z2276,Z3447⟩,⟨Z701,Z1760,Z2437,Z3689⟩,⟨Z927,(R u37 Z1911 37),(R u62 Z2767 62),Z3881⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4022,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u32 Z1193 32),Z2112,(R (R Z3155 u126 126) u127 127)⟩,⟨⟨Z455,Z4143,Z455,Z455⟩,(R u32 Z1512 32),(R u62 Z2335 62),Z3514⟩,⟨Z722,Z1809,Z2480,Z3756⟩,⟨Z992,(R u37 Z1961 37),(R u115 Z2851 115),Z3909⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4044,(R u12 Z159 12),(R u12 Z159 12)⟩,(R u57 (R u27 Z1239 27) 57),(R Z2166 u122 122),Z3317⟩,⟨(R Z506 u76 76),(R (R u32 (R (R (R Z1629 u16 16) u28 28) u31 31) 32) u64 64),Z2368,Z3574⟩,⟨Z771,Z1845,Z2565,Z3795⟩,⟨(R Z1039 u116 116),(R u101 Z1999 101),(R Z2906 u116 116),Z3953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3981,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1104 85),Z2044,(R u121 Z2939 121)⟩,⟨⟨(R Z323 u5 5),(R Z4102 u127 127),(R Z323 u5 5),(R Z323 u5 5)⟩,(R Z1336 u122 122),(R Z2222 u123 123),Z3390⟩,⟨Z654,Z1734,Z2406,Z3653⟩,⟨Z883,(R u101 Z1892 101),(R (R Z2672 u51 51) u60 60),Z3854⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4001,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1159 85),Z2064,(R u124 Z3097 124)⟩,⟨⟨Z404,Z4124,Z404,Z404⟩,(R u85 Z1481 85),(R u101 Z2307 101),Z3465⟩,⟨Z707,Z1765,(R (R Z2459 u16 16) u64 64),Z3708⟩,⟨Z936,(R u101 Z1933 101),Z2776,Z3886⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4026,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u32 Z1200 32),(R Z2139 u44 44),(R (R u62 Z3181 62) u64 64)⟩,⟨⟨(R u12 Z471 12),Z4155,(R u12 Z471 12),(R u12 Z471 12)⟩,(R u62 (R u32 Z1516 32) 62),Z2342,Z3521⟩,⟨(R (R (R Z747 u11 11) u16 16) u31 31),Z1818,Z2484,Z3761⟩,⟨Z1008,(R u37 Z1971 37),Z2869,Z3914⟩⟩,⟨⟨⟨Z173,Z4079,Z173,Z173⟩,(R u121 Z1268 121),Z2170,Z3323⟩,⟨(R (R Z561 u76 76) u91 91),(R u37 (R u1 Z1666 1) 37),(R Z2379 u126 126),Z3579⟩,⟨Z775,Z1853,Z2586,Z3821⟩,⟨(R u21 Z1050 21),Z2016,(R Z2911 u116 116),(R Z3960 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3989,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1109 85),Z2048,(R u121 Z2943 121)⟩,⟨⟨Z335,Z4106,Z335,Z335⟩,(R Z1340 u122 122),Z2254,Z3418⟩,⟨Z671,Z1751,Z2413,Z3660⟩,⟨Z904,(R u101 Z1898 101),(R u37 (R u21 Z2720 21) 37),Z3873⟩⟩,⟨⟨⟨Z88,Z4008,Z88,Z88⟩,(R u85 Z1170 85),(R u57 Z2076 57),(R u124 (R (R Z3103 u116 116) u123 123) 124)⟩,⟨⟨(R u65 Z434 65),Z4129,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1488 85),(R u101 Z2317 101),Z3496⟩,⟨Z714,(R Z1791 u51 51),Z2467,Z3715⟩,⟨(R u27 Z953 27),(R u101 Z1937 101),(R Z2804 u126 126),Z3899⟩⟩,⟨⟨⟨Z141,(R Z4033 u127 127),Z141,Z141⟩,Z1214,Z2145,(R Z3232 u64 64)⟩,⟨Z484,(R (R Z1548 u96 96) u126 126),(R u62 Z2346 62),Z3550⟩,⟨Z762,Z1828,(R Z2511 u51 51),Z3773⟩,⟨(R Z1014 u28 28),Z1983,(R Z2883 u64 64),Z3943⟩⟩,⟨⟨⟨Z180,Z4083,Z180,Z180⟩,Z1288,(R (R Z2193 u11 11) u44 44),Z3328⟩,⟨(R (R (R u12 (R Z587 u11 11) 12) u16 16) u44 44),(R u101 (R u65 Z1692 65) 101),Z2386,Z3616⟩,⟨Z812,Z1866,(R u115 Z2632 115),Z3826⟩,⟨(R u85 Z1064 85),Z2022,(R u57 Z2918 57),Z3964⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3971,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1076,Z2029,(R u57 Z2923 57)⟩,⟨⟨(R Z192 u76 76),Z4088,(R Z192 u76 76),(R Z192 u76 76)⟩,Z1315,Z2201,Z3337⟩,⟨Z618,Z1723,Z2392,Z3632⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1878 37),(R (R (R u115 Z2644 115) u116 116) u123 123),Z3831⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3994,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1132 21),Z2054,(R u62 (R u57 Z2953 57) 62)⟩,⟨⟨Z392,Z4114,Z392,Z392⟩,(R (R (R u27 (R Z1366 u11 11) 27) u28 28) u31 31),(R u124 Z2263 124),Z3437⟩,⟨(R Z694 u16 16),Z1756,(R Z2429 u127 127),Z3670⟩,⟨Z924,(R u37 Z1908 37),Z2753,Z3878⟩⟩,⟨⟨⟨(R Z113 u11 11),Z4017,(R Z113 u11 11),(R Z113 u11 11)⟩,Z1189,(R u121 Z2102 121),(R u57 Z3117 57)⟩,⟨⟨(R u65 Z447 65),Z4137,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u32 Z1503 32),Z2330,Z3509⟩,⟨Z719,Z1800,Z2475,Z3722⟩,⟨(R Z983 u91 91),Z1958,(R Z2832 u51 51),Z3906⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4040,(R u12 Z155 12),(R u12 Z155 12)⟩,Z1227,Z2158,(R Z3237 u31 31)⟩,⟨Z503,(R (R (R Z1602 u91 91) u96 96) u127 127),Z2359,Z3569⟩,⟨Z768,(R Z1842 u44 44),Z2560,Z3782⟩,⟨Z1029,(R u101 Z1996 101),Z2894,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3976,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1083 21),Z2035,(R u57 Z2927 57)⟩,⟨⟨Z287,Z4095,Z287,Z287⟩,Z1322,(R Z2219 u123 123),Z3351⟩,⟨Z648,Z1728,Z2400,Z3645⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1889 101),Z2660,Z3837⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3998,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1156 85),Z2059,(R u57 Z3011 57)⟩,⟨⟨Z401,Z4119,Z401,Z401⟩,(R u21 Z1455 21),(R u37 Z2278 37),Z3454⟩,⟨Z702,Z1761,(R (R Z2456 u44 44) u64 64),Z3690⟩,⟨Z929,(R u37 Z1913 37),(R u62 Z2768 62),Z3882⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4023,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u32 Z1196 32),Z2117,(R u62 Z3178 62)⟩,⟨⟨Z459,Z4144,Z459,Z459⟩,(R u62 (R u32 Z1513 32) 62),(R u62 Z2339 62),Z3515⟩,⟨Z723,(R u115 Z1810 115),Z2481,Z3758⟩,⟨Z995,(R u37 Z1962 37),(R Z2856 u127 127),Z3910⟩⟩,⟨⟨⟨Z160,Z4045,Z160,Z160⟩,(R u57 Z1242 57),(R Z2167 u122 122),Z3318⟩,⟨Z551,(R (R u32 (R (R (R Z1631 u16 16) u28 28) u31 31) 32) u64 64),Z2370,Z3575⟩,⟨Z772,Z1846,Z2566,Z3799⟩,⟨(R Z1040 u116 116),(R u101 Z2000 101),(R Z2907 u116 116),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3982,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1106 85),Z2045,(R u121 Z2940 121)⟩,⟨⟨Z331,Z4103,Z331,Z331⟩,(R Z1337 u122 122),Z2250,Z3395⟩,⟨Z656,Z1735,Z2408,Z3654⟩,⟨Z896,(R u101 Z1894 101),(R u37 (R u21 Z2710 21) 37),Z3861⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4002,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1166 85),(R u57 Z2067 57),(R u124 (R (R (R Z3099 u116 116) u122 122) u123 123) 124)⟩,⟨⟨Z405,Z4125,Z405,Z405⟩,(R u85 Z1482 85),(R u101 Z2310 101),Z3467⟩,⟨Z708,Z1770,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3710⟩,⟨(R u27 Z941 27),(R u101 Z1934 101),Z2791,Z3896⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4028,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1201,(R Z2140 u44 44),(R (R u62 Z3182 62) u64 64)⟩,⟨⟨(R u12 Z472 12),(R Z4160 u127 127),(R u12 Z472 12),(R u12 Z472 12)⟩,(R u62 Z1519 62),(R u62 Z2343 62),Z3522⟩,⟨(R (R (R Z749 u11 11) u16 16) u31 31),Z1821,Z2485,Z3762⟩,⟨(R Z1010 u28 28),(R u37 Z1972 37),Z2872,(R Z3917 u127 127)⟩⟩,⟨⟨⟨Z174,Z4080,Z174,Z174⟩,(R u121 Z1271 121),Z2187,Z3325⟩,⟨(R (R Z562 u76 76) u91 91),(R u37 (R u1 Z1672 1) 37),Z2382,Z3613⟩,⟨Z776,Z1857,(R (R Z2588 u116 116) u122 122),Z3823⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2017,(R u57 Z2914 57),Z3961⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3990,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1111 85),Z2049,(R u121 Z2944 121)⟩,⟨⟨Z336,Z4108,Z336,Z336⟩,(R (R (R u27 (R Z1362 u11 11) 27) u28 28) u31 31),(R u124 Z2255 124),Z3432⟩,⟨Z678,Z1752,Z2415,Z3661⟩,⟨Z908,(R u101 (R Z1904 u69 69) 101),(R u101 (R u85 Z2736 85) 101),Z3874⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4009,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1171 85),(R u57 Z2080 57),Z3105⟩,⟨⟨(R u65 Z437 65),(R Z4132 u127 127),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1490 85),(R u101 Z2320 101),Z3500⟩,⟨Z715,Z1796,Z2469,Z3716⟩,⟨(R Z959 u51 51),(R u101 Z1938 101),Z2806,Z3900⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4036,(R u12 Z146 12),(R u12 Z146 12)⟩,Z1215,Z2148,(R (R Z3233 u31 31) u64 64)⟩,⟨Z491,(R (R Z1549 u96 96) u126 126),Z2347,Z3563⟩,⟨Z763,Z1837,(R u121 (R u115 Z2516 115) 121),Z3775⟩,⟨(R Z1015 u28 28),(R u101 Z1985 101),(R Z2884 u64 64),Z3944⟩⟩,⟨⟨⟨Z183,Z4084,Z183,Z183⟩,(R Z1309 u28 28),(R (R Z2194 u11 11) u44 44),Z3331⟩,⟨(R (R (R (R u12 (R Z588 u11 11) 12) u16 16) u28 28) u44 44),(R u101 (R u65 Z1698 65) 101),Z2387,Z3617⟩,⟨Z818,(R Z1868 u116 116),(R u115 Z2636 115),Z3827⟩,⟨(R u85 Z1065 85),Z2023,(R u57 Z2919 57),Z3967⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
