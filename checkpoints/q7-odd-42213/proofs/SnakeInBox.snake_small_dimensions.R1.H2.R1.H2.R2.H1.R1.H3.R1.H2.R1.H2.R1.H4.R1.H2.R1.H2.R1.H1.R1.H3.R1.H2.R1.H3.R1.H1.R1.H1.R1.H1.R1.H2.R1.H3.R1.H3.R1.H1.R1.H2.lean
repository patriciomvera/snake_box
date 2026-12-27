import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s1511454 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 7315234853) (lf 990910679573217428) (lf 3506487)) (node (lf 96217938927759) (lf 1396180759832051750) (lf 53332690001951) (lf 3391859)) (node (lf 118208171548823) (lf 1613893) (lf 8389501029) (lf 123155906297886)) (node (lf 123705863938201) (lf 14832771277) (lf 141304224653501) (lf 117661971955796))) (node (node (lf 11074084997) (lf 91277957943850287122137102) (lf 972895731106496662) (lf 3408201)) (node (lf 7674638256168252850312) (lf 12550824091) (lf 1843297) (lf 9663963152)) (node (lf 119309428072601) (lf 117111747289221) (lf 7315726385) (lf 15033172003)) (node (lf 55528894341157) (lf 14966989007) (lf 137454927200446) (lf 15772450916))) (node (node (lf 11208351879) (lf 401453) (lf 14564270233) (lf 3408215)) (node (lf 46731190509573) (lf 139100906021045) (lf 55531981545509) (lf 12080840756)) (node (lf 1286173) (lf 14430036103) (lf 679987) (lf 125355600674856)) (node (lf 96218610196615) (lf 6510223377) (lf 3482023) (lf 96218610196615))) (node (node (lf 92918464454789) (lf 1482805) (lf 139103053766813) (lf 3457381)) (node (lf 117110136316053) (lf 4228358193) (lf 15973531814) (lf 13087506460)) (node (lf 122606218076303) (lf 936859236700815496) (lf 17181638840) (lf 14228676692)) (node (lf 101716168335497) (lf 14430150867) (lf 3506473) (lf 101716168335497)))) (node (node (node (lf 1597573) (lf 11879686285) (lf 52232641470487) (lf 3408193)) (node (lf 927837191354310790) (lf 101716973658265) (lf 12913153249393756454942) (lf 3244411)) (node (lf 711652314142883974) (lf 46734143692805) (lf 68726792429645) (lf 11275624488)) (node (lf 319523) (lf 15906480325) (lf 17249034479) (lf 15772319828))) (node (node (lf 11074183301) (lf 16040468655) (lf 14564384981) (lf 3539273)) (node (lf 10134659219) (lf 4094124061) (lf 193520556818512) (lf 13087408144)) (node (lf 7969822186296669536392) (lf 8412634141899923931268) (lf 13577299093589848621104) (lf 1925155)) (node (lf 99517145063557) (lf 13893165199) (lf 17249050849) (lf 99517145063557))) (node (node (lf 13356032135) (lf 401425) (lf 14832853203) (lf 3211615)) (node (lf 10182981046450943836164) (lf 139100905971869) (lf 13134568226422340206628) (lf 14228324436)) (node (lf 121508719730829) (lf 57729259987013) (lf 2056371) (lf 13087703092)) (node (lf 783718705347707014) (lf 114912724066449) (lf 3326217) (lf 783718705347707014))) (node (node (lf 110512261111941) (lf 1387141674136125460) (lf 139103053717709) (lf 3228009)) (node (lf 117110136283269) (lf 175926021685296) (lf 57731139051561) (lf 123155772080156)) (node (lf 8191075032088930599054) (lf 745549) (lf 13946297033705294348346) (lf 15033983072)) (node (lf 828759099802173576) (lf 14430134419) (lf 3309867) (lf 828759099802173576)))) (node (node (node (lf 1335443) (lf 15906218149) (lf 12617996332616565440534) (lf 3522881)) (node (lf 114908697059465) (lf 101716906541208) (lf 15101321375) (lf 3441021)) (node (lf 101715631349911) (lf 97926681079912863791333380) (lf 1067481769849749676) (lf 1335363)) (node (lf 1368227) (lf 1695823) (lf 17248936127) (lf 14362173526))) (node (node (lf 1543577607) (lf 16040452239) (lf 119311441666201) (lf 3342667)) (node (lf 12013756563) (lf 4094074909) (lf 141302345474257) (lf 123154966773776)) (node (lf 87421711769747) (lf 47833655336967) (lf 1007735) (lf 16912769148)) (node (lf 125906229502117) (lf 1712209) (lf 3219847) (lf 125906229502117))) (node (node (lf 40134926016521) (lf 97318457409680) (lf 14967070875) (lf 3440993)) (node (lf 99516339626131) (lf 1564735) (lf 129757741858980) (lf 1245291)) (node (lf 8117414155484147122316) (lf 12101532526851584983048) (lf 137454121795762) (lf 123157382692916)) (node (lf 10920688686960707141640) (lf 1008921229322158224) (lf 3490077) (lf 10920688686960707141640))) (node (node (lf 110512261243017) (lf 101716973625493) (lf 9298167940976811344076) (lf 3375473)) (node (lf 5838659603) (lf 565315) (lf 909419) (lf 10603487262)) (node (lf 8191210140077751713934) (lf 1794253) (lf 2056411) (lf 1597547)) (node (lf 1417379) (lf 46734814781461) (lf 3391797) (lf 1417379)))) (node (node (node (lf 1409359877) (lf 7449485359) (lf 119311441748167) (lf 3211591)) (node (lf 6493974569610265067656) (lf 12685107379) (lf 14967038159) (lf 3383707)) (node (lf 101715631349909) (lf 125908377215173) (lf 1958095) (lf 14227767331)) (node (lf 29140078370853) (lf 6375989319) (lf 140754267521246) (lf 15033262176))) (node (node (lf 4765048839) (lf 3288719401) (lf 119311307448473) (lf 3473749)) (node (lf 29139004465171) (lf 8389107741) (lf 1859683) (lf 10604445726)) (node (lf 120407060603027) (lf 14430052551) (lf 1007699) (lf 109962437656616)) (node (lf 1368103) (lf 6510223437) (lf 3326211) (lf 1368103))) (node (node (lf 92919001325703) (lf 12550840499) (lf 139103322218715) (lf 3539297)) (node (lf 99516339658901) (lf 4228341791) (lf 16040648871) (lf 10469269532)) (node (lf 52228882882575) (lf 119310502125765) (lf 2097336) (lf 138550545711156)) (node (lf 10920940892388331913224) (lf 6107603027) (lf 3375401) (lf 10920940892388331913224))) (node (node (lf 112710479126669) (lf 846776247694688404) (lf 9298167940976408625308) (lf 3482023)) (node (lf 5838659591) (lf 1614019) (lf 1958123) (lf 13087522846)) (node (lf 88521357598865) (lf 1794243) (lf 208915598884972) (lf 117661166649416)) (node (lf 1532067) (lf 1531270608053633044) (lf 3522869) (lf 1532067))))) (node (node (node (node (lf 1106053) (lf 7315365933) (lf 972894631594852500) (lf 3522871)) (node (lf 113810124972175) (lf 1396180759832051734) (lf 53332689936415) (lf 3252619)) (node (lf 118207768879239) (lf 46734412161093) (lf 7315693645) (lf 125354929586206)) (node (lf 123705863938193) (lf 15906513101) (lf 1153060609606910172) (lf 123159530176596))) (node (node (lf 13221568645) (lf 11879702695) (lf 999917878962077846) (lf 3424585)) (node (lf 7674638256168252833928) (lf 9224227824150620029082) (lf 193520556818512) (lf 10939924496)) (node (lf 6789122479188201341064) (lf 125907840311429) (lf 7315529777) (lf 15033720928)) (node (lf 88255274378863047984037892) (lf 16040730831) (lf 2105597) (lf 138553766936676))) (node (node (lf 13355835527) (lf 3288670225) (lf 8265118743802991411352) (lf 3473751)) (node (lf 46732801187861) (lf 139100906021021) (lf 57731139018789) (lf 1245251)) (node (lf 1279055281468424212) (lf 7896134315035445444742) (lf 13651140118577370775602) (lf 11275165736)) (node (lf 11745435815) (lf 123709085573321) (lf 3514795) (lf 11745435815))) (node (node (lf 110510650499205) (lf 33538661720085) (lf 139103322218701) (lf 3506533)) (node (lf 99516339626117) (lf 175926021685296) (lf 130857051930790) (lf 109961632350236)) (node (lf 122608365592731) (lf 972888033719779464) (lf 2056315) (lf 14362001475)) (node (lf 828759099802173604) (lf 14698586323) (lf 3522857) (lf 828759099802173604)))) (node (node (node (lf 1204359) (lf 15906250925) (lf 65427317907527) (lf 3440961)) (node (lf 1187857) (lf 12416622761) (lf 12913148743045081579550) (lf 3375485)) (node (lf 963857191810515078) (lf 55530236715013) (lf 139104127590605) (lf 12080021539)) (node (lf 417827) (lf 13758931085) (lf 17249034463) (lf 138552693194836))) (node (node (lf 13221666949) (lf 12819226791) (lf 119311441764505) (lf 3195211)) (node (lf 12013707411) (lf 8389107771) (lf 23623114832) (lf 109960827043856)) (node (lf 7969822190145161576584) (lf 8412670172895966150788) (lf 1657385143260282928) (lf 1335403)) (node (lf 125906229469349) (lf 16040845519) (lf 3162371) (lf 125906229469349))) (node (node (lf 1122313) (lf 97318524493969) (lf 16846135515) (lf 3318163)) (node (lf 86321931657363) (lf 139100905906333) (lf 13134550210374361710628) (lf 14362542166)) (node (lf 6936696433977169445004) (lf 40136939708425) (lf 1859795) (lf 109963242962996)) (node (lf 1384489) (lf 1008921229322191048) (lf 3457297) (lf 1384489))) (node (node (lf 92919001391241) (lf 1387137825643986964) (lf 121510330736797) (lf 3342697)) (node (lf 6641530511650192507012) (lf 21475344432) (lf 7047028777) (lf 125354795368476)) (node (lf 8191210140627843104918) (lf 12175328519692063703106) (lf 2072827) (lf 15301640259)) (node (lf 828759099802157192) (lf 14698569875) (lf 3326251) (lf 828759099802157192)))) (node (node (node (lf 1597587) (lf 15906349229) (lf 12618104422856248672278) (lf 3547567)) (node (lf 97316510998665) (lf 1531963) (lf 14967070935) (lf 3473789)) (node (lf 101715094462601) (lf 117111747322053) (lf 1135037413930401964) (lf 1597603)) (node (lf 1466531) (lf 5436465223) (lf 17248805055) (lf 15772336214))) (node (node (lf 4764803079) (lf 8781505959783715618958) (lf 14564384921) (lf 3375445)) (node (lf 14161240211) (lf 8389107765) (lf 9445746397716005191840) (lf 125353990062096)) (node (lf 102815008792731) (lf 12027628456416746422278) (lf 974931) (lf 98967321215016)) (node (lf 125906229436549) (lf 53331750412361) (lf 3227907) (lf 125906229436549))) (node (node (lf 9740205138888510980100) (lf 1466419) (lf 14698569883) (lf 3473761)) (node (lf 117108525670547) (lf 516155) (lf 125909249589412) (lf 1925272)) (node (lf 8117414157133615890572) (lf 12101532530700077023240) (lf 974935) (lf 125356405981236)) (node (lf 10920940892388331929636) (lf 1008921229187940496) (lf 3522847) (lf 10920940892388331929636))) (node (node (lf 1155085) (lf 846777897163571364) (lf 8265136760400524181660) (lf 3408241)) (node (lf 2080563207) (lf 581699) (lf 876643) (lf 10940039198)) (node (lf 88521357631641) (lf 1695939) (lf 2056379) (lf 16912449603)) (node (lf 1532077) (lf 186922681647172) (lf 3424565) (lf 1532077)))) (node (node (node (lf 2483200005) (lf 3154436111) (lf 122610110881991) (lf 3227975)) (node (lf 7674566190327676371080) (lf 12685107355) (lf 14967038111) (lf 10201726992)) (node (lf 119307817394325) (lf 117111478853765) (lf 1958063) (lf 14228414548)) (node (lf 29139809902597) (lf 7449731143) (lf 140754267521214) (lf 15772418144))) (node (node (lf 10134560903) (lf 401455) (lf 14564368537) (lf 3490133)) (node (lf 46731190509587) (lf 68723570810925) (lf 13060772240729089523746) (lf 1245219)) (node (lf 120407194820755) (lf 13490512007) (lf 1007667) (lf 116559507521576)) (node (lf 3154452519) (lf 6510223433) (lf 3350935) (lf 3154452519))) (node (node (lf 110511187370119) (lf 12148170899) (lf 123709890977949) (lf 3342691)) (node (lf 117108525703317) (lf 12819325087) (lf 15973761222) (lf 10940022812)) (node (lf 10551960982613777399830) (lf 110514274869385) (lf 17181638840) (lf 13422362691)) (node (lf 101716168335525) (lf 5704933395) (lf 3408169) (lf 101716168335525))) (node (node (lf 112710479093893) (lf 846777897163456660) (lf 1826911) (lf 3506545)) (node (lf 87421443301523) (lf 1630403) (lf 1925347) (lf 109961766567966)) (node (lf 123705863954585) (lf 1053962173398220994) (lf 1711436586065690684) (lf 123158724870216)) (node (lf 1053944579064430754) (lf 186922681532436) (lf 3359031) (lf 1053944579064430754))))) (node (node (node (node (lf 1204357) (lf 11879686309) (lf 990910679573102740) (lf 3350935)) (node (lf 96217938911367) (lf 1396180759026647062) (lf 52232909938719) (lf 3449251)) (node (lf 118208171532435) (lf 55530505183301) (lf 8389501005) (lf 138549069316126)) (node (lf 1335331) (lf 14027432077) (lf 1153060609606910140) (lf 125358553464916))) (node (node (lf 11074117765) (lf 12819243183) (lf 999917328870719638) (lf 3457353)) (node (lf 1204243) (lf 1548349) (lf 23623114846) (lf 92368640737296)) (node (lf 7969714099905612644488) (lf 125908377182341) (lf 1657385143260479568) (lf 15301640227)) (node (lf 99517413531813) (lf 14966972615) (lf 17249050849) (lf 16912449643))) (node (node (lf 11208417415) (lf 401449) (lf 1794139) (lf 3490135)) (node (lf 46732801122309) (lf 103915996946589) (lf 59930162274341) (lf 1597592)) (node (lf 1279055281468424204) (lf 1646665) (lf 2056419) (lf 138549740404776)) (node (lf 11342766215) (lf 114912858284177) (lf 3547567) (lf 11342766215))) (node (node (lf 92919001325701) (lf 11363464594523139899412) (lf 123709890863261) (lf 3539301)) (node (lf 117108525670533) (lf 175926021685296) (lf 7047258185) (lf 116558702215196)) (node (lf 122608365592719) (lf 972891882211819656) (lf 8389615707) (lf 14362894422)) (node (lf 792726454291169416) (lf 14295916691) (lf 3195179) (lf 792726454291169416)))) (node (node (node (lf 1335431) (lf 12684992677) (lf 52232641372183) (lf 3473729)) (node (lf 10035389090457605750792) (lf 12416622745) (lf 15101321431) (lf 3391869)) (node (lf 101715094462613) (lf 55531042086981) (lf 139104127590573) (lf 12080930868)) (node (lf 811043) (lf 15906611405) (lf 17249034431) (lf 123159664394326))) (node (node (lf 13221798021) (lf 11745419407) (lf 15101272279) (lf 3244363)) (node (lf 14161191059) (lf 68723570860085) (lf 123710025212121) (lf 116557896908816)) (node (lf 7969822190145161560200) (lf 1630279) (lf 1657385142991847472) (lf 1925283)) (node (lf 125905424130181) (lf 16040714383) (lf 3187075) (lf 125905424130181))) (node (node (lf 40134925950983) (lf 97318390276241) (lf 14832853147) (lf 3375457)) (node (lf 99516071190675) (lf 1135011022429913260) (lf 13134568226422339960868) (lf 15033630816)) (node (lf 8117288054694580748428) (lf 12101532530700077023300) (lf 1859763) (lf 116560312827956)) (node (lf 26940786663461) (lf 8265082710607389065360) (lf 3178773) (lf 26940786663461))) (node (node (lf 110511187435657) (lf 101716973740197) (lf 139103053717661) (lf 3211631)) (node (lf 1237015) (lf 21475328048) (lf 1621353596925313064) (lf 10469859356)) (node (lf 8191210140627843104910) (lf 1695949) (lf 16980599003) (lf 15302418532)) (node (lf 10994736881380318609442) (lf 8043744303020015894674) (lf 3408175) (lf 10994736881380318609442)))) (node (node (node (lf 873787397950718084) (lf 15906218125) (lf 12618104419007622332438) (lf 3227973)) (node (lf 114910844559501) (lf 8254890043) (lf 122610245099679) (lf 3506557)) (node (lf 119307280507017) (lf 125907840344261) (lf 1957999) (lf 13422362659)) (node (lf 1859747) (lf 6376005711) (lf 16846282975) (lf 138552827412566))) (node (node (lf 2617434119) (lf 1450033) (lf 15101272277) (lf 3391829)) (node (lf 7748434236364146507923) (lf 4094009373) (lf 9445746397715736690848) (lf 138548129792016)) (node (lf 120407194837147) (lf 12027664488512300269574) (lf 974899) (lf 11274838056)) (node (lf 6641602578041397330052) (lf 6510223439) (lf 3252619) (lf 6641602578041397330052))) (node (node (lf 84122371432583) (lf 434227) (lf 16846119067) (lf 3490145)) (node (lf 117110136283283) (lf 516143) (lf 129757741613220) (lf 16912679036)) (node (lf 1302559) (lf 12101532530700077006856) (lf 17248755897) (lf 12080472116)) (node (lf 10920940888539839889416) (lf 1728595) (lf 3227941) (lf 10920940888539839889416))) (node (node (lf 86321394720901) (lf 846777897163571348) (lf 9298167940976811344028) (lf 3441009)) (node (lf 47830836371463) (lf 680003) (lf 1007723) (lf 92369580261406)) (node (lf 88521357631633) (lf 1794255) (lf 16846119099) (lf 16913031292)) (node (lf 1532079) (lf 186922681647124) (lf 3473717) (lf 1532079)))) (node (node (node (lf 4630683653) (lf 7449468967) (lf 999917878962176198) (lf 3342663)) (node (lf 7674638247921714299016) (lf 16845873339) (lf 14966972575) (lf 85771570872336)) (node (lf 119307280490633) (lf 125907571875973) (lf 16040714415) (lf 14362001443)) (node (lf 55528894308389) (lf 7449862223) (lf 140754267390142) (lf 138553498501216))) (node (node (lf 11208302727) (lf 3288703017) (lf 15101272265) (lf 3539285)) (node (lf 46732801122323) (lf 68723570810909) (lf 1876195) (lf 1335448)) (node (lf 981886983818403986) (lf 14430101703) (lf 811091) (lf 117659019165736)) (node (lf 2751782919) (lf 53331750363153) (lf 3416479) (lf 2751782919))) (node (node (lf 110512261111943) (lf 12550824083) (lf 139103053766869) (lf 3391845)) (node (lf 99516071190661) (lf 12819226783) (lf 15973761190) (lf 92369446043676)) (node (lf 122608365609119) (lf 119310502109321) (lf 1769656) (lf 13423370312)) (node (lf 92919941079177) (lf 6107619411) (lf 3424553) (lf 92919941079177))) (node (node (lf 918828892453707908) (lf 4228177943) (lf 53332690034775) (lf 3539313)) (node (lf 118207768879251) (lf 1728707) (lf 2056427) (lf 116558836432926)) (node (lf 123705863954577) (lf 1679437) (lf 208915598884924) (lf 125357748158536)) (node (lf 1417261) (lf 119311307415701) (lf 3408183) (lf 1417261))))) (node (node (node (node (lf 1335429) (lf 12685025453) (lf 1761367) (lf 3375425)) (node (lf 927837190414786694) (lf 1396180759831953430) (lf 52232641437727) (lf 3219847)) (node (lf 118208171532423) (lf 55531042054213) (lf 8389500973) (lf 11274616867)) (node (lf 303139) (lf 14832738501) (lf 1153060609606779068) (lf 14227955796))) (node (node (lf 13221601413) (lf 11879702671) (lf 119311441764553) (lf 3490121)) (node (lf 1543675923) (lf 4094124085) (lf 193520556818512) (lf 98965710602256)) (node (lf 7969822190145161576596) (lf 7822338331541218279556) (lf 1657385143260479536) (lf 15302156388)) (node (lf 125905692598437) (lf 16040714439) (lf 2105569) (lf 16913358972))) (node (node (lf 13355901063) (lf 3288670225) (lf 14967087323) (lf 3539287)) (node (lf 10182836931262867980292) (lf 139100905971885) (lf 13134568226422340206660) (lf 13423018056)) (node (lf 121506572230797) (lf 44535120453701) (lf 2056403) (lf 12080144436)) (node (lf 11745419399) (lf 123709085556937) (lf 3383707) (lf 11745419399))) (node (node (lf 110511187370117) (lf 1387141674136125476) (lf 139103322218653) (lf 3211625)) (node (lf 117110136348821) (lf 21475344444) (lf 7047258153) (lf 117658213859356)) (node (lf 7010483411371519295630) (lf 972891882211803272) (lf 8389615675) (lf 15033172035)) (node (lf 828755251310133384) (lf 14698602707) (lf 3244331) (lf 828755251310133384)))) (node (node (node (lf 1597575) (lf 11611185293) (lf 12618104422856248672326) (lf 3506497)) (node (lf 114908697059469) (lf 12416524441) (lf 123710025097375) (lf 3416479)) (node (lf 119307280507029) (lf 55531042021381) (lf 130307497500845) (lf 1597475)) (node (lf 1351843) (lf 15906480269) (lf 17248936159) (lf 125358687682646))) (node (node (lf 7231862348606289805445) (lf 16040583343) (lf 14564384969) (lf 3293515)) (node (lf 14161207443) (lf 4094074925) (lf 123709890961617) (lf 117657408552976)) (node (lf 1269787) (lf 47834058006599) (lf 1657384043480219696) (lf 16912449571)) (node (lf 99517413499013) (lf 8781650092566125265038) (lf 3195139) (lf 99517413499013))) (node (node (lf 40134925950981) (lf 97318457409704) (lf 14967070931) (lf 3408225)) (node (lf 117108257235091) (lf 1135011022429847708) (lf 129757741859012) (lf 15302066276)) (node (lf 8117414157133615939732) (lf 12101424440460528091144) (lf 1728691) (lf 117659824472116)) (node (lf 22542605918217) (lf 1008921229322190992) (lf 3391773) (lf 22542605918217))) (node (node (lf 110512261177481) (lf 103916265447589) (lf 139103053652125) (lf 3342703)) (node (lf 2080563219) (lf 1597507) (lf 893035) (lf 138548935098396)) (node (lf 8191210140627843072142) (lf 1679555) (lf 16980598971) (lf 1925187)) (node (lf 1433773) (lf 1744981) (lf 3375413) (lf 1433773)))) (node (node (node (lf 1089541) (lf 1433647) (lf 12618104422856248573974) (lf 3342661)) (node (lf 114909770817673) (lf 12819341499) (lf 14967070879) (lf 3539325)) (node (lf 119309428007063) (lf 112713432342661) (lf 1648378493627121710) (lf 13423108168)) (node (lf 1351717) (lf 7449747535) (lf 16846282943) (lf 125359358771296))) (node (node (lf 4764917767) (lf 3288719401) (lf 14564368585) (lf 3424597)) (node (lf 1220629) (lf 8389107757) (lf 9445746396616225063072) (lf 10470227996)) (node (lf 102814874558611) (lf 13893181639) (lf 1007715) (lf 13087604776)) (node (lf 8412490009117514285188) (lf 5436448841) (lf 3293443) (lf 8412490009117514285188))) (node (node (lf 110510650499207) (lf 417811) (lf 9224371956933029675162) (lf 3514795)) (node (lf 86321931657349) (lf 516127) (lf 15235342503) (lf 86871887822876)) (node (lf 34636696838159) (lf 114912455614661) (lf 2097368) (lf 15772057652)) (node (lf 10920940892388331929608) (lf 5839167571) (lf 3309861) (lf 10920940892388331929608))) (node (node (lf 95118293082253) (lf 828761849185206420) (lf 9298167940976811278492) (lf 3457393)) (node (lf 5838725143) (lf 811075) (lf 1941739) (lf 98966650126366)) (node (lf 123705863954589) (lf 1925327) (lf 2072701) (lf 116561655005256)) (node (lf 1925295) (lf 1531270608053633044) (lf 3506485) (lf 1925295)))) (node (node (node (lf 10000343173) (lf 4228243471) (lf 999917878962176150) (lf 3375433)) (node (lf 7674638256168252850316) (lf 12819325107) (lf 8265145767599913156766) (lf 86871082516496)) (node (lf 119309428007061) (lf 125908377247941) (lf 7315726417) (lf 14362632278)) (node (lf 55528088969221) (lf 14027448519) (lf 140753462083774) (lf 15301697636))) (node (node (lf 13355786375) (lf 3288703017) (lf 15101272217) (lf 3359063)) (node (lf 29139004465157) (lf 103916399665309) (lf 1876069) (lf 11275534376)) (node (lf 981886983952621714) (lf 118211393151111) (lf 811059) (lf 123156577386536)) (node (lf 3154436103) (lf 5436416017) (lf 3449251) (lf 3154436103))) (node (node (lf 84122371432581) (lf 837768498751226002) (lf 121510733455517) (lf 3424613)) (node (lf 117108257235077) (lf 105015844126878) (lf 15168225446) (lf 98966515908636)) (node (lf 87421577519247) (lf 972891882211819716) (lf 17181638840) (lf 14227767363)) (node (lf 101716705222823) (lf 5839151123) (lf 3457321) (lf 101716705222823))) (node (node (lf 87420906365063) (lf 1396149972701069334) (lf 53332690001999) (lf 3359091)) (node (lf 87421443301511) (lf 1859779) (lf 1941613) (lf 117658348077086)) (node (lf 88521223381137) (lf 14027432133) (lf 208915598770236) (lf 138551887888456)) (node (lf 3288703013) (lf 990910679573217476) (lf 3473719) (lf 3288703013))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb9a2b4c4f50ad1 0x3e400047a985ae 0x1a1432847ab81e2 0x6bc162827a8f5b) (w 0x6a413d41af81c6 0x104a3d8c0e30f5f 0x14e41f947b387ae 0x1a4431c87b58af2)) (q (w 0x197c33085bf0b82 0x140418384e5099a 0x16c03380148f6f 0x1ee6347865c80b7) (w 0x104620b85330821 0x18fa20bc4990839 0x1a642fd47bb8d32 0x1efe347868c8f7b))) (q (q (w 0x1f0e2bc87c18c9e 0x6ec14047c5894a 0x1f2611880868f8f 0x5340a9829b027d) (w 0x14d42a084128f97 0xac06980148f9b 0xa0a3e7c3ff0802 0x160a3e8c0f704aa)) (q (w 0xf5c1fa47d38ad6 0x1f5e080841e8fab 0x1f6606680dd0029 0x1f6e09880d10295) (w 0x1f7607d80ff0029 0xf5c2a980f70829 0x15e43df86728fbf 0xa2c2ae47e18a4a)))) (q (q (q (w 0x1d2c21b874c8fc7 0x10ec22087768fcb 0x1b1c21b86c88fcf 0x10fc3bd47e98fce) (w 0x10f436647eb8882 0x1fbe3f586c70fdb 0x18ca2e7c68f0b9d 0x18223f8c63f0d32)) (q (w 0x1a1c31547f38d1e 0x1fde2b585868feb 0x150a3fcc6990c99 0x155a33fc5c70cfe) (w 0x1a142f947fb8b46 0x1ffe3de85ee8ffb 0x18d2400c53d0995 0x201632788038d1e))) (q (q (w 0x103c403c7f90c7d 0x202e32b86549013 0x203e254880d8c1e 0x1082408c7f30be1) (w 0x1a1431b48138672 0xa341478732902b 0x20662b58584902f 0x1fda40dc6990c0d)) (q (w 0x1ef4303481d8b4a 0x20860b98166903f 0x1b92411c1a503f5 0x1d2a412c6df01c2) (w 0x86c14048278882 0xc4c202421b843e 0x20a60b98168843f 0xbaa132c25504c9))))) (q (q (q (q (w 0x170c2e8482b903e 0x17a4325862e8ba3 0x9d2416c1ed06d6 0x35400a482f84b6) (w 0x7b42dd85ea81ab 0x20c629f84ca8bd7 0xbaa419c2c90b0d 0x126c3eb483585a2)) (q (w 0x20de0b981248faf 0x209406c80db0e99 0x117c235837a904b 0x20ee0b986f49073) (w 0x55c254880d05d5 0xdfc1b2415782b2 0x1a3c2f8415986c6 0x18ec32b85f6907b))) (q (q (w 0xfdc420c26b107f 0x110421987789087 0x198433c8638908b 0x212626583f7108f) (w 0x1b3a425c8050955 0x2044176484d8a02 0x214632b863a909f 0x1562429c5a30ab1)) (q (w 0xe241bd48558516 0x6040b9870090af 0x63c0c881e690b3 0x17a62f481ec90b7) (w 0x7a242ec28f0e7d 0x119c419485f838a 0x111c1c3837a90c3 0xfac09c845690c7)))) (q (q (q (w 0x40c07e80148273 0x1bcc37c801490cb 0x40408180fd0de7 0x1d943ee86fe8df3) (w 0x1bf237cc6f90e3e 0x219e3b0871b0fba 0x1a42434c81f05cd 0x20e43e747fd8ffa)) (q (w 0x21ae34286909073 0x99206ac0e901a9 0x3a60ce8245109e 0x9e2436c5010afd) (w 0xe0416783670042 0x54189840508d2 0x153c1f183e506f6 0x96c22585508a9f))) (q (q (w 0xc6c189801506f6 0x3542a784030802 0xc4c072840481ab 0xf941bd801508d6) (w 0x87a2a7c83907c6 0xf8c1bd821f88d6 0x21c606d883910df 0xc4c1b383810809)) (q (w 0xf8c1f2837b00b6 0x111c22585a090e7 0x100c200831306f6 0x52439c2fb10e6) (w 0x21cc43ac0df019e 0x2044134487385f6 0x21e6036812490ef 0x1e3a43dc24505d9)))))) (q (q (q (q (q (w 0x5e40b7487d89a2 0xc84225847690ff 0x220620184011072 0x218e20188630801) (w 0x13443c2487590ea 0xf8443a841e9107 0x221e2a385a0910b 0x2192444c49b0fae)) (q (w 0x222e1f0810d1102 0x223606b80cb0029 0x1b3a434c8690501 0x223e27f850109a2) (w 0x168408288810029 0x1ae423d80b7083e 0x1ea4253826905a2 0x182432785f305ce))) (q (q (w 0x1a3434885bd0b7e 0x1b541dd888f0afe 0x1b0415882550b46 0x20e414581db0d6e) (w 0x128436986c70d7e 0x22062ae83e10322 0xb9c3f9c7f30d19 0x17c434785da9123)) (q (w 0x139c13381d31127 0xbb244ac19d048a 0x226635688978492 0x16f444dc60905d9) (w 0x9544278266913b 0x22861c48512913f 0x1240c8833710e5 0x21dc176487389b2)))) (q (q (q (w 0x229612480b71147 0x1a5a453c31909a5 0x229420248a98b8a 0xd9c1e483810d36) (w 0x39c43748a58626 0x7bc0fa80d51072 0xa4206ac28b0392 0x784452486f8396)) (q (w 0x10dc15e886f0d7e 0x1b520f0c6c104aa 0x3520f0c1e10b46 0x35621b855d0322) (w 0x10dc2ab81e10ab9 0x1684168886883c3 0x100422e86d5057a 0x1b0421b86d310c6))) (q (q (w 0x218e1f1855104a6 0xa7c1ff84470b41 0x2ac00a825f0636 0x15c42a8855310c6) (w 0x3540f0837b07c6 0x10dc365854f0d6e 0x64417d8339066e 0x135c26c80490372)) (q (w 0xb442d040ab8da6 0x154c2fd80d58502 0xa7e0cb888e83c3 0x17bc34582670afe) (w 0x168c36a81e10b8e 0x153e0dc82550aae 0x17cc431c25504d1 0x15f405b86910b7e))))) (q (q (q (q (w 0x1fec36a84770802 0xe942a785470ac6 0xbec203834306ea 0xac40a080490942) (w 0x21be43788808a9f 0xbec2a786cb067a 0x2ac26b84d90092 0x153e36085570aba)) (q (w 0x153c1b6886f0685 0x135c26c804905f6 0x153e2ae85570156 0x193c437c3bb0955) (w 0xacc2be868d0b7a 0x220636086d50ac6 0x13ac0e9829f0a5d 0x220214fc3bb048a))) (q (q (w 0xbec2a387cf08da 0x2ac36380490322 0x20e23e7c54f0d6e 0x64417d834307c2) (w 0xacc43448398092 0x168436a82d110d3 0x1b2c12a85530b46 0x1f3c41c833d074a)) (q (w 0x6e4360854f0d6e 0x155c05586d309b2 0x177433b829e8a9f 0x18342e0c5bf0b82) (w 0x1a342bc47cf8c16 0x19cc0cb85bd111e 0x13ac122829f03a6 0xc041388402853f)))) (q (q (q (w 0x189c297834d111e 0x17842df85c30cea 0x151c2b1829f0bba 0x1b5419683a50b42) (w 0xa7e27582450776 0x1adc440c2b905d9 0x9143e7829f1072 0x1b4c0dc85a30daa)) (q (w 0x8ac35f85570d8e 0x6442ae828b0392 0x135c26c854f0092 0x1a14311429f8156) (w 0xd4c3e7c6510a9f 0x180c454857a9073 0x954140888f114b 0xa2c0ed86c10566))) (q (q (w 0x8ac36a81c90aa6 0x167c2b1856b05a2 0x22a60dc81910b32 0x22a2455c56b0b31) (w 0x1a0c2d948a98aaa 0x22be267884c915b 0x133c26982110a25 0x82c10881ea9163)) (q (w 0xb1c0fd48b38a26 0x22d634285dc858f 0xb0416348b78cea 0x22b6456862c858f) (w 0x1eaa45cc36b0002 0x15e245dc6c30d76 0x128a45ec5c70d16 0x1f0e29c85050f86))))))) (q (q (q (q (q (q (w 0x22fe2de868d0af9 0x12a435b864f0572 0x230629c81710262 0x154412d88690d81) (w 0x1ae446082d10b1a 0x22ec00b801501ee 0xdac31685b50b66 0x1b4407684090f86)) (q (w 0x150429983d50d86 0x1f042be43dd87ba 0x1f0e3fc85fa8813 0x9da3fcc64d0955) (w 0x17ec14248239046 0x1fe60dc87f90b8e 0x1fe2434c3251161 0xbec299854107ba))) (q (q (w 0x135c02481b90322 0xf761dd86d50d96 0xacc3fcc25504cd 0x13440cb81ab0d82) (w 0x13ac02586bf1166 0x17bc30f834d069e 0x1b4c45883010daa 0x9542b981e09183)) (q (w 0x6ac0d386c103f6 0x1a342bd48c38da6 0x18840f085bd0ac6 0x1b041a782b304aa) (w 0x84c459827b0096 0x230c44784d10a26 0x1b540dc81910386 0x171c36988b10602)))) (q (q (q (w 0x74a0f0c3bb1182 0x13442e181970bc2 0x7bc1a685130c4e 0x1afc0e484eb048a) (w 0x22c418083fd03c2 0x1240dc8191065a 0xeec36984d709b2 0x2306341862c83c3)) (q (w 0x11f445d88ad06d5 0x1b0c368840f082a 0xb4c14348ad8aa6 0x16bc2f287ab03da) (w 0x8ec28b866d0b62 0x180429785250482 0x19142e385c30ce2 0xc1418588ad0c7e))) (q (q (w 0xeec36186d10d76 0xa022d8c55309ca 0x14dc29f857b05c2 0x1a3433a84c70a5e) (w 0x16f42df85fb0cba 0x187c31086230b8e 0x14041dd85b1069a 0x1322170c55309ca)) (q (w 0x6e417045b18a6e 0x1b541ee81e10d9e 0xe9445485590b46 0xd0c1b683910752) (w 0x1b1c14f84290d96 0x12419682fb0156 0x12aa055c4d709b2 0x212c1f941e18c9e))))) (q (q (q (q (w 0x22c4170c301053f 0x18821eec6c90da6 0xd342f2c6350d1e 0x1b3c18384e507e6) (w 0x1b241eb83bb07ba 0xd0c1b685a3065a 0x135c02482fb080e 0x13421eec3450156)) (q (w 0x954140461f8a16 0xb0c16581fa8cdb 0x16e62dd85b88597 0x7ac269820b1141) (w 0x16ee14581ab09a2 0x7cc12f85710aa1 0xf9c19380050a26 0x22862dd837b1162))) (q (q (w 0x106412e85730aa1 0x6b42ae8419802a 0xe240fd84d303b6 0x64417d88a10a1e) (w 0x10640fd48a18092 0x76c0d381ad0aba 0xbec45084d10833 0x228636980490322)) (q (w 0xd1445084e50d9d 0x14e444785789153 0x16f431a868d07e6 0x12c0ee834f0c42) (w 0x1b2436a832d1152 0x1b3c20c84d2869f 0xd3c20cc301060e 0x1b4c024819105f6)))) (q (q (q (w 0xbec20c434f8d92 0x106636980490322 0x14040ee88a10d9d 0xfcc29c8579111e) (w 0x18842de86350d1a 0xd141968419069a 0x131a20cc6c90daa 0x18d432e83f30a7a)) (q (w 0xd3c20c465d8b7a 0xcf426b81c30776 0x521a7c0ab0d96 0x6440e4441981a2) (w 0x194a454c0491143 0x1b5425586510b82 0x202c25145c18776 0x135c0dc85c08ca3))) (q (q (w 0xf742d1834f0d7e 0xfcc18084ce869f 0x170627f88ae87bb 0x1804456c6570c89) (w 0x22ee32684a4915f 0x18fc461c553081d 0xf5c45dc8bb0b8e 0x22c436748c5865a)) (q (w 0x18b41b5837d061a 0x10543d585b30b6a 0xfd4180801d0aa6 0x16fc31f863707e6) (w 0xcb434586910b8e 0x1b4435d86d309ae 0x2ac36483d70d86 0xce4365847d08fe)))))) (q (q (q (q (q (w 0x106413d47ab8d8e 0x7ec14581a5035e 0x1adc11582db0392 0xacc15c85a10d82) (w 0x15e42bf8563054a 0xa420d7c6d30322 0xfac2b8855104da 0x157400a837b03b6)) (q (w 0x1b3c1ac802d062a 0x6bc44785010b82 0x231424086b90f56 0x1240c882fb0daa) (w 0x136419b86d309ae 0xd3c36383390d96 0x20ba0d7c0ab0d92 0x6740e9426d81a2))) (q (q (w 0x168c0d743eb89ce 0x10660ce87b6835f 0x22ea417c4d30d9d 0x1b2c1eb81af08f6) (w 0x1b241a786c70672 0xfd20d7c32d0156 0xc1c417434f8186 0x12aa417c3f30602)) (q (w 0x13a426547c18f82 0x1a2c2be488f833a 0x1b042e382b31177 0x724140828b0bf6) (w 0x106c2cf82d10456 0xf5c36585570ab2 0x64429985390a82 0x20ba462c0490372)))) (q (q (q (w 0x15f434885bf0c6e 0x106c36385990ac6 0x1eac207482f8672 0x15fc34585c70c7e) (w 0xd6426986cf0a02 0x1b2c2218553068a 0x76c36082b3105e 0x135c250832d0516)) (q (w 0x2ac36488c50aee 0x6bc2ac855709b2 0x18fc2e088bc8f57 0x1b2c1ac8553081e) (w 0xe9420d85630686 0x8ac2cf859b08f6 0x64419682fb0392 0x231426b87ab0092))) (q (q (w 0x155c26c80ab0d92 0x18043364359835e 0x154c20786450b86 0x203417345c185a2) (w 0x1b023d5c4a50c8b 0x7241eb85c10516 0x106c23d822b0d96 0x155c2ac85990b36)) (q (w 0x6e40c8832d0ad6 0xd6436a45c18092 0x2ac36481af0b82 0x202425240ab89b2) (w 0xd6640284a4835f 0x15e22e0c41b0aad 0xfd431b85bf0d22 0x22f61eb88c2905f))))) (q (q (q (q (w 0xb9a461c8910af9 0x231e13488c59022 0x1d4a464c86f0e95 0x13fc28084cf0566) (w 0x1292465c5790afa 0x17042cf44098812 0x233621485568b83 0x21f627f850110f9)) (q (w 0xbaa3e8c5530fa1 0x77c0e448cf848a 0x15cc0fd48d18446 0xbb43f9857a91a7) (w 0x77c12748d58566 0x178412281d683bf 0xeec1a986270b86 0x22bc14248d789d6))) (q (q (w 0x178432b862691b3 0x65c0ce88828bc3 0x18242de85f104ce 0xacc46a82ed09fe) (w 0x220e18383f28c4f 0xfd246dc8150d21 0x1a4431d857d0a72 0x17cc2fb85bf0b86)) (q (w 0x16d42d980008be7 0x16fc31b83f48b67 0x15f413486910a82 0x110c2ab45b58be6) (w 0x1ed618087b491bb 0x1df246fc13302d5 0xb40da48e18a02 0x1d2c183875291c7)))) (q (q (q (w 0x239e1de86a691cb 0x178a2eec7ad0bb9 0x171430145e38b8a 0x1eb612d80148c07) (w 0xd4a474c1c303f5 0x17e2475c3bb09d6 0xe2419348ed8b8a 0x16ec26884d30046)) (q (w 0x7d40e448ef8356 0x23ce3e784aa91e3 0x23d60cb830109a5 0x14ec47bc5f304d1) (w 0x7b62f381ec91f3 0x14c429d856301a9 0x16fc2fd86910af2 0x35631986370b8e))) (q (q (w 0xdaa2dfc537098d 0xafc0fd45e78c5a 0x6a43d642bf858a 0x15fa316c27b04ea) (w 0xa7441147ad8fe6 0x15f214ec4fd0a92 0x18d434683f30a72 0x19e433b48238b7a)) (q (w 0x14bc47dc6530cef 0x11ec2d048fd8956 0x12ac3e7834c91ff 0x1f3e1dd830709ca) (w 0x240618384e50699 0x1e8a481c5a30f45 0x4d422b49058f9e 0x134222bc571092e)))))))) (q (q (q (q (q (q (q (w 0xb419349078a1e 0xfae12283ea9213 0x9d2485c7b90bb5 0x19e4312490d841a) (w 0x2c6058825e8c4b 0x243e1dd83c10d55 0x1342488c3cb0145 0x8b40e449138a1a)) (q (w 0x16b42d58000922b 0x16b644e86348b57 0x154244ec4e70f45 0x19e42ef40af815e) (w 0x246646c8414922f 0x23fa27ec4fd11a5 0x19542be84a50ac6 0x183c2de85c30d1a))) (q (q (w 0x232a2e1c2ed0c12 0xfcc29888cb8602 0x18fc31a868d081e 0x193432785c70b7a) (w 0xfca469c3d7094a 0x232e31a868d1196 0x1e3c27f853907b9 0x18d4436857f0afa)) (q (w 0xb5c14343dd8d1a 0x171431e48ff8aa6 0x150414245c587ea 0x17162e286109237) (w 0x234248ec56b0b35 0x16b41a748d18322 0x14d413f491f8562 0x206c31f427f850e)))) (q (q (q (w 0x14d61d288aa850f 0x168240dc4370ab9 0x248e13a89218a92 0x134a48dc91b0829) (w 0x18fc48d4925864a 0x15ea48dc5530bf6 0x91446a49278566 0x15ec0cb887c91ab)) (q (w 0x14ec2be487d84ce 0x17c4346892984d2 0x154c43e492b8b7a 0x17c4346866d0a62) (w 0x18242e385bd0bf6 0xacc12a82e70c0e 0x246c2e388ba8b7b 0x21f640384a88b8f))) (q (q (w 0x24b624088bb8822 0x1682497c0ed02dd 0x13f40fd893185b6 0x1a542fb89289267) (w 0x24d62d187589253 0x15742ab8937851a 0xf2a49cc0ab0876 0x5fc04c80a100f2)) (q (w 0x24f640684aa9277 0x28249bc9370155 0xb3c35a893f82fe 0x235c491804b00a2) (w 0x7bc0fa82230456 0x1f640dc81c90e8a 0x23bc48249418322 0x12417d832d1282))))) (q (q (q (q (w 0x1e2c05584d909ae 0xea449a85a30efe 0xd0c1bb83a5073e 0x24dc2ae84330882) (w 0x24e4055804905f6 0xd0c29a8758920b 0x15642198441051a 0x12417d89050aae)) (q (w 0x157229ac0ab09b2 0x198c26649058866 0x17c04d49358cae 0x24e61f68550926f) (w 0x15724a0c05111ad 0x11042ae49438876 0x2641c283ca928b 0x1a642ec43858142))) (q (q (w 0x10cc3fd49478bf6 0x168c45549498156 0x25241a183a51297 0x252626c804905f6) (w 0x2ac4a484410ff5 0x14414787449293 0xce4219877f0aba 0x154c0ab8795011a)) (q (w 0x17ec2e5866d04fe 0x181c30686990cf2 0x9241e082d705d6 0x5fc0b986b50e0a) (w 0x14449d86b4811b 0x1d1411688d70096 0x157414788d10392 0xce4219833d0efe)))) (q (q (q (w 0x12419681910372 0x55e4a480ab0942 0x59a2e5c5531231 0x494382805b0262) (w 0xf5c2e580ed01ee 0x6e419b88710f16 0x12444687a7065a 0x1ad202dc19105f6)) (q (w 0x25041cf804b0142 0x16c3bf834311ae 0x7243a2822d0456 0x6e42ae828f11a2) (w 0x12417d832d0322 0x1e5429a80ab04aa 0x24e202dc94902ae 0x4cc05881310b1a))) (q (q (w 0x3dc382882902de 0xe941d485cb01da 0x1e2c1a183d706ea 0x6e402d843b0882) (w 0x12417d832d0322 0x135c055825504c2 0x25240ab87950a6a 0x14d44a481b9011a)) (q (w 0x212c1a7405b8156 0x8ac443408d87ae 0xa3c08c81c90802 0x2343c5843b1286) (w 0xdb41ba83a508ee 0x6443bf83430776 0x1bbc250804905f6 0xf5c48f41578f2a)))))) (q (q (q (q (q (w 0x8ac12288730f16 0x157414781c90e8a 0x6443ca81570882 0x1bbc3d384d90092) (w 0x2ac29a894900b6 0xbb4061887682af 0x1d1444282450f16 0xcf42ae828f0222)) (q (w 0xbec0c881570866 0xac412a87a70092 0x14d44a4805b0dde 0xe1435a41578156) (w 0x8b446b89410096 0xa3c46881c90e8a 0x10cc19e877f0aba 0xcb40c881b90672))) (q (q (w 0x252405584a10092 0x2cc2a8438582ae 0x162c24b80b1027a 0x3dc382816f02ce) (w 0x181c34c891b01da 0x8b4115824505da 0x6e40e4874503ea 0x1e54024832d0322)) (q (w 0x2341dd877e8b17 0x250c2ae878b0882 0xe143ca858b051e 0x16c37782b102ae) (w 0x14d413080ab09ae 0x3dc382405b9292 0xe942e5816f02af 0xd0c116822b07ae)))) (q (q (q (w 0x45c0e487950f16 0x10cc21d84410242 0x16c2ac8557051e 0x6440dc894904aa) (w 0x2ac02482fb065a 0x30c47b405b8a6a 0xb5c3364117857a 0x14d61598408870b)) (q (w 0x10222c5c8c504cd 0x14042bc458d857a 0x21c622083428f4f 0x221243bc28f1285) (w 0x2512442c2fb067a 0x7241a18887851e 0x120443e87de918b 0x18ec32b892890fb))) (q (q (w 0x247e1a780c31233 0x202625285311011 0xcb41eb84810a6a 0x148c176453580b6) (w 0x14cc1c245238afe 0x1a44342863707e6 0x1b41b383010a46 0xf0442287790d5e)) (q (w 0x193c25583b10776 0xf7434786090bfa 0x135c0dc85350566 0x192229ac05b0156) (w 0xf64245836b0fea 0x1a14180863707e6 0x148c036869106ce 0xf0442287790d5e))))) (q (q (q (q (w 0xec41ca83b90776 0x1e443b184a50956 0x148e03a89368917 0x1a3c304864f0915) (w 0xb321eec2b307ba 0x534103829b8536 0x2ba245c09f02a6 0x7ec27e812304ba)) (q (w 0x644111809303be 0x2be0c888f08127 0x4c438184190de9 0x1ac05782cd029e) (w 0x144c26780930142 0x54193848b00ee 0x15dc0c8888d0a46 0x24e1a283ef04c2))) (q (q (w 0x12c03588d70db9 0x88c104893283bf 0x77e0ef80a10136 0x5220cc5731261) (w 0x48c098848b80ca 0x172c07681690ae7 0x8ac0e4828f04aa 0x124446832d0372)) (q (w 0x246a31bc19105f6 0x72434c822d125e 0x15742be828f0d16 0x6440dc85a10ac6) (w 0x8ac04386368ec7 0xacc024832d0ec6 0x21e11680868c6f 0x110414780710259)))) (q (q (q (w 0x1b5c446814e8ec7 0x168424b844708a2 0x2841e4837b0ae2 0x88c116822b059a) (w 0x6440f781f503ee 0x1d8c0e4445180da 0xbec0c8888d0feb 0x6443fa48f18092)) (q (w 0x2dc48c83f48feb 0xbec19b84510fea 0x15dc05584d90092 0x5a23fac05b04c2) (w 0x148c00a87dd0262 0xbec1d2839f0752 0x16c48f87f48fbb 0x247c36b47f587ae))) (q (q (w 0x2ac3fa817902fe 0x2323fac3d700b6 0x5fc37d86d70776 0xf5c48f491982f2) (w 0x24c37d491f8566 0x12417d81910fba 0xea41cf836d06ee 0x1b5c0ef86e28127)) (q (w 0x11c448c891f0126 0xdd41d2839f0752 0x1fd41a1837706da 0xbec19681910372) (w 0x15dc25084d90092 0x2ac29a83dd07de 0x24e02d82b309ae 0xb44359824905d1))))))) (q (q (q (q (q (q (w 0x158c18085a1099e 0x15fc2be83f309fe 0x1a3c30786950c6a 0x12ac32a864f0cae) (w 0xbb20efc3bb0f9e 0x12ac32a86570c1e 0x1f3e12483c10c6b 0x135c19681df0d56)) (q (w 0xe9402d82b309b2 0x77e02482fb0686 0x19b23fac24305d9 0x18da48cc5a105a2) (w 0xf0434f869d02e6 0xd3c25284ab08f6 0x18de1eb863b0caa 0x14c40d7847b1231))) (q (q (w 0x180434a857d0ac6 0xcdc22086370cae 0x6e4159809303be 0xf741eb84d9065a) (w 0x135c055805b0a6a 0x77e44685728127 0x1f21eec4770801 0x28404e817f10d2)) (q (w 0x250446b869f0096 0xd141a1836d073e 0x1bea29ac2fb065a 0x2254381853510e6) (w 0x7bc0fb822b0dea 0xa3c46885550392 0x135c02481910372 0x16c15985770156)))) (q (q (q (w 0x245404986fd04aa 0x64437e8943051e 0x14d604980ab0092 0x64411683a91189) (w 0x170a2b9c04905f6 0x18de0bc86ad0492 0x1a643ee86071131 0x3b407d891b027a)) (q (w 0xb4431b816f02da 0x11041a183750b7a 0x6440dc89430aba 0xacc02482fb065a) (w 0x189a31bc5730832 0x954313c73b048a 0x5cc08c83dc8d3f 0x171e07685c687bb))) (q (q (w 0x16f21eec3dd02dd 0xdb41ee488d85ae 0x1a7c43985c70686 0x158c2b8888d0a6a) (w 0x8b411585a10a8e 0xa3c2aa81c903ee 0xbec19681910372 0x128426c84d70092)) (q (w 0xacc04985770156 0x223429a43dd80b6 0x135c0dc83dd0c6e 0x16c04980ab09b2) (w 0x91411585c287bb 0x250c147873d0392 0x1240c883dd0f02 0xacc04980ab09b2))))) (q (q (q (q (w 0x215c26943dd80b6 0x1e140cb849709a2 0x91444a889f0a6a 0x21cc39d8255111a) (w 0x6e414781c903ee 0xacc04984d70322 0xd0c220859300b6 0x12417d83dd074a)) (q (w 0x19e434940938156 0xfac29d85df0af6 0x14d628082b3112a 0xd0c22080930ab9) (w 0x12417d83dd074a 0x183c3d440938156 0x1bf425486550cae 0x189a1eec47b0936))) (q (q (w 0x16842b1855d051e 0x15722e3c2550866 0x8ac0e485df851e 0xf7421981910b8e) (w 0xacc02487770776 0x1b5c03d814a87bb 0x1a3c2fe827f05ae 0x3f4432868d027e)) (q (w 0x15f41bd80ed0222 0x151c2b18571083e 0x8ac16688890b42 0x2bc0e481ef03ee) (w 0x15dc0c881b9051e 0x45c05b855d0866 0x10cc130825511ee 0x91437a407b8566)))) (q (q (q (w 0x10242988385015f 0x12943e182b30b86 0x11ec0dc855d051e 0xeec37d413f8b26) (w 0x1ec24d813e859b 0x1ee219804905f6 0x221443a888b0b41 0xa3c0e481f70456)) (q (w 0xbec0c8894307c2 0x15dc25084d90092 0xcf4055843300b6 0x4fc03d83dc827f) (w 0x135c0498339067a 0x1ee02d80ab09b2 0x170a049c28d0ab9 0x24ec36f813f8572))) (q (q (w 0x8b411586a70096 0x724122894111ae 0x1574147881711a2 0x1d2c25081910372) (w 0x12419684330126 0x2ac26c8339067a 0x100a0fbc07b00b6 0x4640bf807d004e)) (q (w 0x12c2a380a1013a 0x250446b85a10d4e 0x1d2c1b683a5073e 0xcb40dc88730686) (w 0x1d5c26c804905f6 0x1bdc0bc80a0813b 0x235c43e86a70096 0x1d2c1cf83bb1282)))))) (q (q (q (q (q (w 0x1d3c17d832d0686 0x1bdc0b986de8233 0x234c2e184810572 0x16842b188ca870b) (w 0x234c327847b0d1e 0xf761eb83c10956 0x114424080f71175 0x1b405083b1027e)) (q (w 0xcdc1c283dd0d4e 0x91404e874d0232 0x7240f7822d0456 0x205c46885550e9e) (w 0x6440dc828d051e 0x135c02482fb065a 0x16c2bb80ab09b2 0x46204ec1f700f6))) (q (q (w 0x8b40e18733128a 0x1d3402481b90446 0x7dc055809d1286 0x1f741a1411980f6) (w 0x12417d819111e2 0x5b407d813c827f 0xe941d4841902de 0x25141a1422d86ea)) (q (w 0x12417d813f045a 0x8b634a87a6827f 0x1a9a09fc179027d 0x120437b813f07ba) (w 0xcb44a1874d11a6 0x5cc0ef413f8e9e 0x3b436f81df9052 0x18fc17484150572)))) (q (q (q (w 0x193432b86990c1e 0x9241e084ab0caa 0x7ac1078098870b 0x1a9c0bc824d00d6) (w 0x7242b98553070a 0x4fc20c82d103f6 0x234c23d84810dee 0xbec19681910232)) (q (w 0x1d5c26c84d70092 0x250c3a683d700b6 0x7dc3a780ab013a 0x96c245407b80f6) (w 0x24fa08cc27703d6 0x250446b86ad0096 0x88c0e182cf0e76 0x4fe0dc81ef03ea))) (q (q (w 0x23bc34a886d0f09 0x12ac32a81c90cae 0x4fc15284d70776 0x15dc1cf83a90eee) (w 0xd0c1bb832d00b6 0x7dc17d80930882 0x250c0c8807b0092 0x248a09fc0ab013a)) (q (w 0x64431681c90456 0x21143db878e870b 0x5cc16684aa87bb 0x105424080ed0246) (w 0xf741eb8553117a 0x1a3434786410c9e 0x840d985630afa 0x250c00a83ed0aa2))))) (q (q (q (q (w 0x9dc0cb80930882 0x22c40db42cd8fb2 0x9dc1668005064e 0x8ac0e182cf1242) (w 0x135c19681ef03ea 0x4fc15283751286 0xddc1b683a5070a 0x7dc04984410686)) (q (w 0x1ec05581910fb2 0x12426c8577013a 0x46202dc05b05f6 0xa5c0fd820d040e) (w 0x16c0e4829d0b42 0xd0c1bb83a5070a 0x1ec3ec80930882 0xbec0c881f7013a))) (q (q (w 0x16e05584d90092 0x72403dc28f0ab1 0x2ac0248191013b 0x10ec2ab411980b6) (w 0x7de48484d0827f 0x167c1d288710aad 0x8ac14ec2fb0b82 0x124055805b0232)) (q (w 0x10fc2ab405b89b2 0xa74115809c8157 0xd0a04ec0490322 0x167c1d285570fda) (w 0x6440e4822b0b82 0x19b208cc04905f6 0x154c36082b3114a 0xa742de874e853b)))) (q (q (q (w 0xa72166c501053b 0xb3436784d109fe 0xd0c1d2859f05a2 0x155c17d86cd087a) (w 0x6e42b1856b0daa 0x1ffc134429d8092 0xbac40f827e859b 0xe1621e855686ef)) (q (w 0xa742cc83a50686 0x16c08c885503b6 0x12417d84d909ae 0x155a08cc05b0d9a) (w 0x16c08c86cd085a 0x27626c809d0ab2 0x466269838909a1 0x144c45888e309a1))) (q (q (w 0xa7621f809283b7 0xc1c2bf88db07e5 0x22c428981f687bb 0x10ec220834306da) (w 0xd9a0fbc2fb0866 0x6d41c1841980ce 0x114618a84d3099e 0x65c2bd84ff09a1)) (q (w 0x1a3433682670a62 0x1a6434785fb0be2 0xb5c17286070c12 0x11441a188890e02) (w 0x1e5c0fb81db06da 0x1d44159853504aa 0x12417d81910372 0x9140e5879d0f36))))))))) (q (q (q (q (q (q (q (q (w 0x11462f181d283b7 0x9dc2bd81970d2e 0x168415285490ac6 0x1e5c1d285011246) (w 0x1fac0fb834309d6 0x24c14684330882 0x7bc11581db0fb2 0xbec0c881b90392)) (q (w 0x1e6c26c84d70092 0x9140e585a30f3a 0x1b3404e85a700b6 0x72602d809d0b4e) (w 0x1b343f7885d0ab9 0x2742d3805b068a 0x45c37441db8392 0x3b407b870103be))) (q (q (w 0x6440dc82550b96 0x3541f941df87ae 0x23bc3cb8501060e 0x1e0c1eb81df0ea2) (w 0xcb40dc885d1286 0x1e743cd84d909ae 0x1dec0e4873f0b46 0x76c1a183a9074a)) (q (w 0x16c04e85a70f1a 0x1572024c04905f6 0x12436640d58886 0x12602d809d0b4e) (w 0x124366885d1209 0x72404e85a700b6 0x2760b987628093 0x9ac0e4c53f0991)))) (q (q (q (w 0x1a142fc865f03b7 0x77e34b86910c26 0x137a0fbc4290ab9 0x17941aa422b897a) (w 0x122e435865e874b 0x135e3d987f107e9 0x157226cc4910b39 0x65c13d4535887a)) (q (w 0x15ce34286748ac7 0x131a2c9c6850cbd 0x13fc2c24599908e 0x1706280857a8b7b) (w 0xfe22e1c9350c75 0x10fc2ad43f9907e 0x179633c86608b8f 0x188a2f8c0d904f5))) (q (q (w 0x16f426645738ae6 0x9ec13a81970a92 0xa8e09982a2899b 0x7e00f802104f5) (w 0x100a2a4c03f09bd 0x153413945bd81c2 0x17ee1df83548bf3 0x16f2311c54d04ed)) (q (w 0xe0c25b45bd87c2 0x16e62dc80008c4f 0xfca316c05106a9 0x104c31f86990c66) (w 0xd9231bc3d7060e 0x243413b463b8676 0x14001810a8c7f 0x15ce2b9852c8cab))))) (q (q (q (q (w 0x18422b1c2a50ac5 0xefc29746118c26 0x197e102824e8caf 0x1ad2330c083075d) (w 0x12f426d4247848e 0x135e1eb84d68cf3 0x174a342c0230805 0x170c1f945d38c26)) (q (w 0x1dfc15c86e28b87 0xdac46086148c27 0x140428286158622 0x7ec16d859c8d1b) (w 0xc1c3d1469989fa 0xeb43e4469f8efe 0x21e0208086875b 0xd0a12fc19304bd))) (q (q (w 0xbf41f6434385f6 0xcae17c832a87db 0xca2193c2f9064d 0x13dc288432985f2) (w 0x144e27b85128a23 0x6d20dbc18f036d 0xa8405841b5831e 0xa8621585bc8163)) (q (w 0xcd2188c2f10621 0xbcc199433585e6 0x13c627885168667 0x68a25dc4f30975) (w 0x17442f41a3830e 0x148e0bf85228a2f 0x23fa2dec42f0ab9 0x13dc459475781ee)))) (q (q (q (w 0x1a36277868c89ef 0x22dbc5b70001 0x17b411040018b5e 0x16be315836a8443) (w 0xdaa2f6c62f06d5 0x196c25d436b8c62 0x150e34085428977 0x150a2b4c6890ad1)) (q (w 0x1a1c00045438d1e 0x16be34385ae8003 0x186a2eac6830ba9 0x1a0c334461b8d06) (w 0x16de32585b68c57 0x17222f6c64b0bd9 0xdcc00a45c98c0a 0xbf617e801486e7))) (q (q (w 0x5217cc2f90029 0x1dc400a46058e1e 0xbbe17780148c5f 0x5217dc2fb0029) (w 0xdbc00a42ff85fe 0xde61bc801486df 0x52318c7370029 0x1d7400a464b8eda)) (q (w 0x19a63b080148cb7 0x52340c7750029 0x1b1400a46838eca 0x1a263b480148d0f) (w 0x52347c7490029 0x1b8400a46a98d52 0x4e009837a802b 0xdea362c71306f5)))))) (q (q (q (q (q (w 0x3c1bd40098012 0xdee39686c4801f 0x1812058c1930161 0x1cac3174185830a) (w 0xbbe38882ee8c0b 0x12ea17fc19505fd 0x1c2431844bb831a 0x18c6393864a8c5f)) (q (w 0x19a2325c7170cb5 0x1cc4340465b8e36 0x1a0638f86828cd3 0x1a22341c6bd0d0d) (w 0x1c3434746878e46 0x1a3e35186a88d13 0x1a3200ac6db0029 0x6740ed468d85e2))) (q (q (w 0x1f4440f82e283b7 0x20c413342e385ae 0xacc37746a3833a 0x1ee435146a98562) (w 0x1ee426446a3907a 0xbb449586088d8b 0x99a370c0c30562 0x1a4447685930392)) (q (w 0x139c280857b0d2e 0x3dc14141c9833a 0x180c141470f85ae 0x1c4e10985868e23) (w 0x96c13b471b8a22 0x140432b472b8356 0x8bc16f46578492 0xb7e2b588ab0b3a)))) (q (q (q (w 0x10441ef83310b65 0xae436f472d8826 0x1c6c2c147378566 0x1d2616b86fa8e37) (w 0x1f42171c2b105c5 0xb3616b8255059a 0x13223aec2b10f51 0x1d962fa87618bca)) (q (w 0x139c0e482670a6e 0x72429d8501033a 0x1da63df857e8393 0x14043b6c7ad05d9) (w 0x14dc2bc4771848a 0x1dd63dc87bf0992 0x1eb61ed83d91171 0xd523e1c3bb06a9))) (q (q (w 0x23e42da47c991e6 0x1f662b5859c8b6b 0x1f761da83b906d5 0x74a3f5c2590545) (w 0x2d23f6c189030e 0x4c412d83e9020a 0x95c14147ff81a2 0x15be2b785869053)) (q (w 0x107203ec38b00f9 0xe342c348318936 0x764262852e908f 0x21760de828490af) (w 0x217e03a80630145 0x109c432c3390839 0x1404263442787c2 0x13d42bd87a490d7))))) (q (q (q (q (w 0x14043ba487189de 0x21ce27a85788eeb 0xfca43ac5670af9 0x21ca43ec2f505e2) (w 0xaac43a487389de 0x22162df857890eb 0xbe22dfc5bf0af5 0x3c3184889805a)) (q (w 0x2222445c0090026 0xe1c23b4889831e 0x8f42f4488d8806 0x3c3404895846e) (w 0x1a063c980130012 0xfca3c9c8390955 0x202c25543d987b2 0x122e24584c69073))) (q (q (w 0x100420183870651 0x226600788888653 0x230a44fc54509b9 0x242c26548a58572) (w 0x203640684a49167 0x1f6245cc5a31031 0x202c25248c18b46 0x22e427f865c9187)) (q (w 0x232e405886e918b 0x9ca469c39f0795 0x137a46bc193031e 0x1972471c4250a96) (w 0x1ee4263465d8a02 0x23c615c877091df 0x23ce3dc87bf1109 0xa0a47bc7dd0955)))) (q (q (q (w 0x138247cc6070f7a 0xc5c1b348ff8b1e 0x146c45049098792 0x24562b28578921b) (w 0x246615b85070ed9 0x1db628082b90ed9 0xd8a48dc05706c9 0x136a195c1590656)) (q (w 0x2422486c4df121a 0x5641e7490980c6 0x8c1af491f86ca 0x20141fa492186ca) (w 0x211c45c4923894a 0xfa61f482fc908f 0x24ae04d82270cbd 0x12a2497c4370aad))) (q (q (w 0x24c61d9834d0732 0x24ce1828509098d 0x24d6331885107e5 0xbcc178834d0eb5) (w 0x24ee02484dc9273 0xdc423a493f89b6 0xc640db447588f2 0x250606c827488f3)) (q (w 0xf0e24783c30969 0x1542247c5a90ab5 0x10fc247494987da 0x253e21f855c929b) (w 0x15fa2a4c03d0a91 0x254615985010916 0x201e25288070825 0x23f24a9c3c10a5d))))))) (q (q (q (q (q (q (w 0x12aa4aac2490782 0x255e29688fb91f6 0xee093803b0259 0x134a23cc31b08f1) (w 0x1f042bf49598c46 0x170e18385c292b7 0x16e26d805b09b9 0x13424aec4810951)) (q (w 0x12f4267495f897a 0x2624b1c4ff12c3 0x259645080810446 0x11e621b84790809) (w 0x14544b3c4bd00b5 0xfee18383fa92d3 0x25ae0c4818b0501 0x7224b6c4bd0aa1))) (q (q (w 0xac200496f8566 0x201443e497187fe 0x6e40f3480590de 0x25d6220855692e7) (w 0x8c62cf823102dd 0x3dc2cfc481100d 0x39418d840492ef 0x146419b84da92f3)) (q (w 0xa240d5827a92f7 0xf8421587d692fb 0x2606061826892ff 0x4a24c1c2110369) (w 0x1464271498580e2 0x261e18c840289c7 0x21824c4c33906c5 0x1c4432348618ad6)))) (q (q (q (w 0xb7428d891c8e23 0x114622886649317 0x13624c6c61105d9 0x13662d4856b05ba) (w 0x19924c7c28d0ab1 0x5e443c499191da 0x264e146827490f3 0x26560bc806b0245)) (q (w 0x100a1fcc3f904d1 0x10024cbc401070e 0xcf420b488d911a 0x23e647c82e69333) (w 0x5624cdc24305d5 0xfb44b6499d8672 0x26862d38556933f 0x5f425a49a3887e))) (q (q (w 0x2696217855682fb 0x108c1d083e7001d 0x10bc1b281590842 0x268201ec03d008a) (w 0x25bc3a34159885a 0x1b0c14780930e6a 0x6d24d3c7730ed6 0xa3436149a98a1e)) (q (w 0xbd449a888e9357 0xd32447c2f705e2 0xeec27582450ae6 0x223c3b589670a2a) (w 0x1d9c2ac828f0e6a 0x110421f875f0eb6 0x15ce17882f30876 0x1b0a447c545127d))))) (q (q (q (q (w 0x9542a149ad910e 0x26be10a85128a87 0x4924d8c4bd09a5 0x5f24d9c0ed0096) (w 0xefc296417d8922 0x10c26f49b58492 0x12c62588556936f 0x15624dcc5a90aad)) (q (w 0x10fc36149bb8b4e 0x15cc3a349bd9342 0x1b0c2ac85571356 0x26ae122852c8ae7) (w 0xbba4dfc2450e69 0xd9c01480ad0a92 0xe341c1847907fe 0x229c4b088b10422))) (q (q (w 0x21f44d6875f0632 0x15744d384bd0ede 0x99a056c5730b46 0x110436142ef8566) (w 0x16b405644798aba 0x91404987470566 0x1554361828f0e6a 0x15cc2d1877308f2)) (q (w 0x24e44c68628815b 0x1d1c39a82b309d6 0x1d6c2ae8093051e 0x2b4402875a88f3) (w 0x11e22d6c9bd0ece 0x10ec4a1828f137e 0x1dcc36185ad0ebe 0x26f43b3875b0776)))) (q (q (q (w 0x2b62b985a3015a 0xce4486803d09bd 0x1604015827a807b 0x134c268861f064e) (w 0x11e614581ab03ee 0x13522b9c4bd0079 0x12042524581832e 0x187e0d5895e8b5b)) (q (w 0x107a0e2c1c503cd 0x260c26746c387ce 0x1d6e2a5873589a6 0x156a3afc2d105c9) (w 0x33413b455b8b46 0x1c409547678356 0x201610781b48edf 0x3c00480130cb5))) (q (q (w 0xb6c3f547898f12 0x33406e865a8fd7 0x107c1a083e890fb 0xd641a743e98846) (w 0x24e621a855686b3 0x19824c1c02d0369 0x3142dc4661878a 0x4c341498d817a)) (q (w 0x1b4e3698009001e 0x160c109829703f5 0x3fc41b49a78b0e 0x3e442e81a2906f) (w 0x17a40f685b70baa 0x99c100857e935b 0x8063df883d0576 0x1aea15dc3930665)))))) (q (q (q (q (q (w 0x232c30049bd851a 0x61c0c582ee9197 0x180445687b285df 0x154c3e880f7137f) (w 0x1a8403587069383 0xbba4e1c249048a 0xbba427c2b3109e 0x1c2c38381d11126)) (q (w 0x61c0c4828d051e 0x20e641c85f6938b 0x164032872b0309 0x19f44b4852c8e57) (w 0x1c1c0e884eb0bc6 0x20e4177870b0e56 0x1c641dd87b70e4a 0x1574220843b0e2a))) (q (q (w 0x62402589c3138a 0x168c39780b7030e 0x1c1c27587ec83a3 0xbbc152870b12fa) (w 0x18442f188ed05da 0x12ac3db86590e4a 0x10ec38a87190776 0x1c2a41cc1870882)) (q (w 0x20e4094828d109e 0x1c2c0d587249073 0x1c6436c80c30f6e 0x10ec0bf81eb0e2a) (w 0xa3c09481230882 0x92412286a10e0e 0x1cbc0e88839046a 0x74605b81870b46)))) (q (q (q (w 0x7460e885a70e41 0x20e608a81130ab9 0x20ae3ab82d71055 0x213e22088cb0e29) (w 0x1b64440c2491101 0x4b40bc81730d42 0xbbc385828d109e 0x17f441e85a30e5e)) (q (w 0x154c14287bd0c0e 0x1c2a427c18b0312 0x1cbc09682ef051a 0x1c8421f85a902f6) (w 0xa142fe883d109e 0x624080871d0aa6 0x213e41c80ed0316 0x232e17785a30e5d))) (q (q (w 0xb5c13f85fd107a 0x3b442786f10312 0xa943d7870692d3 0x181c17382eb048a) (w 0x61416b827f0f7a 0x3b40c4810301fa 0x1c2c146884f0de2 0xae436c418592d2)) (q (w 0x181c35082e702fe 0x1d5c41587bd0492 0x61438e818905ae 0x168c397884f0de2) (w 0xf5c2a98806830b 0x1c7439087190902 0x4b4219843f0876 0x25a4385828d030a))))) (q (q (q (q (w 0x3b441c884f0de2 0x10220c2c0b703a2 0xeec3c9427f8572 0x1b6612287ec8d43) (w 0x123e21f828d091d 0x244a378c5a90709 0x26f42ac47578362 0x19bc2e480528f5f)) (q (w 0x1726220809280a7 0x168c3d7482b8d76 0x20e645b852c8f5f 0x1aec427c28d1209) (w 0x91441c87ec916f 0x1c5241cc4eb0776 0x13fc4af49138ae6 0x26f61c4832692d3))) (q (q (w 0x176a4e1c29d0d75 0x61c36c85010d8a 0x6363d7872f031a 0x1b1638c89430d75) (w 0x1ebc39781870f6e 0x1c5444386ba830f 0x25620c3c28b030e 0xfd41f980b70602)) (q (w 0x2716437871492b3 0x200c32786bb110e 0x22dc38e83d712b2 0x6ac14589c30e42) (w 0xa2c36281870e4a 0x24c2208714830f 0x19f429686bb0776 0x1c1c12286d90bc6)))) (q (q (q (w 0x1b164e18721030e 0x14544b3818d0e49 0x1c840c387070d8a 0x47439541879386) (w 0x12f42ae85bb0d76 0x139438387250516 0x61c3d7872909d6 0x61c4158714830f)) (q (w 0x6361448994830f 0x13da362c3bd0955 0x1cae26884d30712 0x13743d7c3a70685) (w 0x1c2c41e82ee9057 0x21ec38348b7830e 0x61c38582b3051e 0x250c45b86bb0c12))) (q (q (w 0x156238cc6bb0e32 0x61c38585b503a2 0x624159828501da 0x1c640c3870b0316) (w 0x155c0c285f28317 0x1b6427587150882 0xacc17785f5122e 0x1c2c0c5828f0e0e)) (q (w 0x17f20c2c719030e 0x61635d8185116e 0x14420c5c5a70709 0x20e20e8c38f042a) (w 0x25ac168859b0a2a 0x245c27586d885df 0x1c82177c2ef0bfe 0x1aec2ab82ef087e)))))))) (q (q (q (q (q (q (q (w 0xbbe0c2872f0ad6 0x1aec17789750e29 0x156435d828f0e0e 0x61c465870a85df) (w 0x1cbc2d182ee8be7 0x119c2c34185830a 0x17fe2d4893885df 0x258236cc46d0b0d)) (q (w 0x154c0c247158602 0x13ac4898724830b 0x72c12287ed07d6 0x61c38587290312) (w 0x17d448b81850e3a 0x157414786ba830f 0x1c820c3c1870e0e 0x61c216842f138a))) (q (q (w 0x17dc40581850e3a 0x1aec21985570be6 0x12ea0c2c1850e3a 0xe3c4d7418785ee) (w 0xbde070887c8313 0x1d9a25dc42f1339 0xa344a145f38512 0x1c1e2a9870e8d77)) (q (w 0x211a32bc4e50cad 0x90448c470b8ad6 0xf4c1b683d08e1f 0xf4e12d85f287a3) (w 0xcaa2f9c5a30e15 0x2262385c3630056 0xe941f947198026 0x1c761eb8307074b)))) (q (q (q (w 0x20ca390c5a51155 0x132a2b6c56d08c2 0x256a392c26b1322 0x222a394c3bb0a02) (w 0x1164231872f8f42 0xa2614489408ecf 0x12262d786490911 0x5bc0b881730279)) (q (w 0x3c412b8284827b 0x87610e84f084af 0x6142d585cd018d 0x16be28d84e0818f) (w 0x1682324c5890aa1 0x16c42e047a18a36 0x3c407c80c68b63 0x20ce30e83328fdb))) (q (q (w 0x22d5c1850b55 0x6143d64001830a 0x16e60c285b88f5b 0x16da2d9c1850b65) (w 0x6142f445b7830a 0x17ae0c285ea8bd3 0x1cb20f6c18503d9 0x614416472d830a)) (q (w 0x20e60c28894905b 0x26b2423c1851319 0x10ec3654185830a 0x10cc364487d8852) (w 0x2412445c87d0f02 0x211c1b54895851e 0x68c2db85d69133 0x5fc035812a8baf))))) (q (q (q (q (w 0x232e1dd852c916f 0x4c004800f0d0d 0x16e41b5479b8f36 0x11bc23086d29227) (w 0xbb416988389233 0xcbc1a6483985ce 0x67413543b38766 0x1a603486829273)) (q (w 0x250610a821302a5 0x175a474c19111d1 0x175e13382690036 0x179a063c0a7018d) (w 0x1ea24acc47f08fa 0x207e16b8283103e 0x10124b5c2b11301 0x260618d80df0872))) (q (q (w 0x76201fc03f0685 0x186c199498d833a 0x2a409643338bce 0x141c41645e78256) (w 0x1946328867a8c37 0x99a228c4510991 0x67412a81d91126 0x20ce2dc88329127)) (q (w 0x260e2688983099d 0x4f24c8c0f10825 0x267600580470086 0x2c02280410279) (w 0x228602288a0827b 0x49406b80cb05f5 0x204417249ad82fe 0x9dc06c82ce935f)))) (q (q (q (w 0x1b41b2427384e6 0x3ec4ca44318862 0x17540f649c38196 0x271e2f5866e938b) (w 0xbb24e4c9590945 0x140c47e426384c6 0x13ec27c893e8a07 0x100c06d847689f3)) (q (w 0x203417644fb87fe 0x236e46d8882901b 0x67413349cb8af2 0x273e18383f6939b) (w 0x67e0cf830f0995 0x27460f681bd0b65 0x15ea4e9c24505c9 0xd0a156c567055a))) (q (q (w 0x8ec41649d5808e 0x2766282852493af 0x1f3438349db8fba 0x277e24089dd81ee) (w 0x16ca4f0c47d1059 0x73433649e381f2 0x6f42db41cd85ca 0x2006183880093cb)) (q (w 0x200c4b58541069d 0x3142d949e791da 0xe741ca852c93d3 0x27ae15d840e872b) (w 0xfca4f6c46502a5 0x7524f7c36b061a 0x159c2bd49f18072 0x1b542d288608af7)))))) (q (q (q (q (q (w 0x218636086cd0d6e 0x244a2bdc2ab0af5 0x762489c309065e 0x19fa00cc0190036) (w 0x1492279c4f509e6 0xdaa1c9c3930736 0x8e40f6439b8606 0xe6c1f94239847e)) (q (w 0xe6e29d8578847f 0x244a13ec27d05c9 0x211a489c3030662 0x244c1b5841501ea) (w 0x244e05e83d70606 0x27c20bdc17b0dad 0xc40ea40338066 0xc60198415006a))) (q (q (w 0x2012019c2a50ebd 0x3c420a4025804a 0x75628d8720806b 0x6d23afc0f11051) (w 0x13e40fd48058a1a 0x20a627c886883f7 0xb2a2ddc4f90b75 0x13e415f42cb89f2)) (q (w 0x21a627c88b0857f 0x1a62163c4f9058d 0x13e4004469989f2 0x3e27c800e8013) (w 0x269a009c4f90025 0x13e401e48b189f2 0x15ce27c8572807b 0x23a238cc4f90e31)))) (q (q (q (w 0x3ec33444f989f2 0x269e004868891d3 0x17a24f8c2450a5d 0xb6424449f385aa) (w 0x4c33442d9905a 0x27d622d86d28913 0x269e009800f134d 0x18ba4fbc2010bad)) (q (w 0x7ea4fcc0090026 0xacc2bf49fb85ba 0x27fe29d826693fb 0x1222500c06b0d55) (w 0xb92244c009001e 0x7fe13385d703fe 0xa9e15382af0bd1 0x1b4a4ffc9ff0af9))) (q (q (w 0x146c28c88b108c6 0x15ac35e87210fb2 0xcc420a47218b4a 0x64c0c782769407) (w 0x8c616e8230940b 0x1b022c2c50d0b09 0x1e82503c6b70186 0x3e450147a185ba)) (q (w 0x21640bd86e89413 0x5cc0bc869c82f7 0x20ee41d86dc9417 0x1fda506c1ab1361) (w 0x1a1a507c5a50596 0x280a508c0cb01ae 0x3c00a40f581ea 0x161a501c0090026))))) (q (q (q (q (w 0xe0c1b04a13858e 0x3440718682942b 0x220c3814a178d6e 0x6841334a198df6) (w 0xb5433641a1855e 0x27e2157c4f1043a 0x16e411f49f9801e 0x16407f8122847f)) (q (w 0x30405d823e9437 0x287650d864a847f 0x2dc061817b0245 0x28861c98832943f) (w 0xba415c82b09bd 0x16a41774a238312 0x2896220876e85df 0x1faa513c5010ea5))) (q (q (w 0x227a27ec1fb09fa 0x1fae0e187a10a36 0x220c425c3bb1095 0x28a6504823e913f) (w 0x15f22f8c2c90be1 0x146c49f48db91b6 0x9ec15f86231457 0x7ea516c0d9140a)) (q (w 0xa9413a82591456 0x132c29b84b911b6 0xc1c44186390bca 0x132e06c8a0507ae) (w 0xafc27e84810df5 0x12e43f68a2b0f66 0x164c1f984c9061e 0x1e9c4178691102a)))) (q (q (q (w 0x19040a0855307ae 0x5cc50d4a2f8eea 0x96c240864b0df6 0xa943f682750f66) (w 0xfd41f9857f061e 0x198c2f288510d26 0x190451785370992 0x132c3bd88e10eea)) (q (w 0x28b40cb81a50352 0xf5c0a080d9140a 0x154c14e84bf015a 0x179434a88848997) (w 0x220c280863910a2 0x7aa331c30707ae 0x1f8410383c11402 0x16c515851503f6))) (q (q (w 0x7f41da89d6910b 0x14540fd85250a4e 0x15942b3805b1456 0x19dc1f9830d110a) (w 0x15fc3488693102a 0x188c13b82a504b2 0x23841eb8a0504f6 0x184c2bf4885897e)) (q (w 0xfd442886951403 0x8ec4f04a1b816e 0xa4c25283b50482 0x14540fd87e10a4e) (w 0xa4e25c805b1456 0x164c1f984c9061a 0xf5c3d38691102a 0x27863ba86730c9e))))))) (q (q (q (q (q (q (w 0x13242f286931401 0x65c0d289e10a6e 0x238450d8a05110a 0xf5c26586630ef6) (w 0x132e14e84bf015a 0x19603280590cd1 0xafc0fd82590511 0x1dfc44f879c910b)) (q (w 0x132e1eb829d0996 0x278631880fb0e05 0x134c26883890a25 0x6ba50dc7971403) (w 0x8a411285a108f6 0x7a40258792945f 0x16bc2a2832d145e 0x28be1dd8a2b0386))) (q (q (w 0x28c6076859f13c1 0x6ac4428a2f0f2d 0x28141eb8a2d034a 0xb14500488581b2) (w 0x1df40d5897d0c46 0x3642a9894f110a 0x84c16748858996 0x188c13b84d104b2)) (q (w 0xfd2109c1ab12fa 0x11fc40187bb1452 0x6bc327864d08fa 0x6be2a983d70956) (w 0xfd42be8565047d 0xcbc19888030f7e 0xeec25581af0c9e 0x1df4375829d0f2e)))) (q (q (q (w 0xf5c13d8213054a 0x25f64de84d0859f 0x1df43cb884b07e9 0xdfc04d484b87ae) (w 0x13fc26a832700fa 0xa94103857f04a2 0x17e417f81c10082 0x46c2dd81eb03ce)) (q (w 0x3740668093023a 0x212c1fa88510d2a 0xfbc16780b7053a 0x132c44280ad07ae) (w 0x11f42b2827e80fb 0xcbc1988803047e 0xeec25581af0c9e 0x1bac4a7884b0f2e))) (q (q (w 0x221403e81ab0efa 0x1f626580ad07ae 0x33606c82bf04f5 0x84c06e81c50cd1) (w 0x7ac0f38223019a 0x1e8c0d583d300ca 0x221c265807d0e62 0x376308867c80fb)) (q (w 0x22e20d7c9350999 0x25da0e0c5f30a22 0x214c03e42138aa6 0x70c12581e280fb) (w 0xfbc4dd80d483c7 0x20ca06ac07d080e 0x14d406a42238072 0xc3429b8292847f))))) (q (q (q (q (w 0x20542c983f30992 0x15fc32786730d22 0x18fc0cb82a50eea 0x1af41eb827704ea) (w 0x1a40f542518a02 0x69413d82070a2e 0x96412d8a2b03f6 0x1a635e82510a9a)) (q (w 0x285c02ec05d0389 0x13242bf81970572 0x18e442885e50d2a 0x2dc41783f50a6e) (w 0x1b5428083d700d2 0x8fc36680d5015a 0x2152034c07d0d9e 0x1a6034807d8b46))) (q (q (w 0x9ec12c81a503f5 0x8fe15f81c584ea 0x2834128c35d0b75 0x141430d427f897a) (w 0x35413f855c8527 0x1a22034c07d00d2 0x253c3a840d581f6 0x16c28a88ca84ff)) (q (w 0x1c72167c1eb046a 0xd76025806b11ce 0x19dc3db8197059d 0xd741eb88830c72) (w 0x21aa167c0690d82 0x18e42f282cf0972 0xf5c360827f1106 0x1a447287530e96)))) (q (q (q (w 0xb3e0cb897284ff 0xd7622d84650025 0x9fe034827f0eb1 0x232c292823b0525) (w 0x21d423e89670a2a 0x193c34a83b30946 0x200c42886250cee 0xeec1eb83f30c72)) (q (w 0x13fc47d852487a7 0xc044b389610a2a 0x253c3a883bb07a6 0x1d2c3ac80ad0d82) (w 0xfca13fc06904fe 0x14dc11643d38b32 0x132e1f983d310a2 0x221c13f45118a02))) (q (q (w 0x145e06e82ea84ff 0x214c034827f0d81 0x282213fc28b00d3 0x14d61eb88830fe2) (w 0x132e284830d0995 0x1682284c23b05d5 0xc9c43445938a3a 0x252c11788b08b33)) (q (w 0x1b022fcc56b1182 0x72c034881704fe 0x9fe12c81fa80d3 0x15821e9c30707a5) (w 0xf5c1ee45618882 0x27f230dc50107bb 0x18fe1a788510d2a 0xe405e80c51441)))))) (q (q (q (w 0x19dc1428269082a 0x1a4c30188ed0f76 0xf5c2e086970d16 0xb6201cc2550a02) (w 0x10543d982d50726 0x254216cc2830342 0xacc30d80390a6e 0x1eec33b82d88727)) (q (w 0x1a2c349860311da 0x27f412a83d70d2e 0xe42b28393061a 0xe628082b30c36) (w 0xb6628082b307b9 0x19a21c9c0ff11d1 0xc7426a43dd808e 0x20f44fb45c1835a))) (q (w 0x7fa3f8c5fd0e3b 0x20f4456860701ea 0x2f42fe86010f7a 0xf5c166870705ae) (w 0xf584aa 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1769950938648330244),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(12,10920940892388331790341),(15,846777897163235461),(18,98967322140813),(24,6937316980619277223369842771656711),(25,175934679785520),(26,12618104419007622332435),(28,170160791723599999284980170897051045240854),(29,7969822190145161560199),(30,124259243991208),(31,963883583378350217),(36,1630375),(41,13540234418072678612996),(45,15973761121),(46,905324691513966727),(50,9297920205609078169724),(52,6235476935654773530676),(61,17181253785),(62,16980025513),(67,113260906021007),(70,3579060210201847570461),(73,14496997529),(78,7416352313389977116820),(85,17181712537),(86,67),(87,92369580335134),(88,12081062043),(99,19949194611138482535448580),(102,55617266207344130883035289),(106,54407528636407517608443956),(110,3023169),(116,454896551270359060),(122,19608141394215133495218432892580724767),(139,562996686222671901),(140,125909249663140),(156,9224371956933029240979),(158,549711270910478348705445650567),(159,17181614233),(171,1134993975838171159),(172,1843415),(189,725163659088871452),(190,9445746394416664535185),(194,28317910111549298036120025332288463987451904540676),(195,27381235811),(196,16913375373),(197,1843401),(198,54710129053215347442876561),(207,107598235323386772274356229),(208,1387164214124494893),(209,10773348923201055662084),(215,348491184375956306681301282789338605305924),(218,810742502202318980),(219,1026915284316102788),(224,139103523274924),(226,56826302738953897734586516),(228,563005482785480745),(230,792375321247374367257736323109),(232,15906668685),(234,139103322226863),(237,881506399244266231986032812052),(239,115154169283443240294711316),(240,27918082128),(241,828758550046343313),(246,1783483730447679532),(251,14430150840),(253,102266259734690),(256,1878069767647412269),(265,53332153090079),(269,1396180759026720783),(270,201218077605927),(271,7969952819276588228756),(272,125732343802867218601263118),(273,23576710133423743126618116),(277,15369552038),(278,235303877951589),(280,9445732861074572828822),(284,1783483730447704105),(287,55617266207346879662104724),(291,1134986279256465449),(296,623990999141910309019407786153),(299,1396180761509675027),(303,102266662445202),(305,1441181021038223381),(306,1387141674136010772),(310,846777897163399315),(313,623978001639660807331530440857),(318,1441184869328936983),(319,815249950523097250),(323,2810177),(324,6936791021115223023769),(329,309517956961044677848063229998),(333,1135011022027194523),(334,15100977305),(335,436895898602700868),(336,968391031027835033),(337,75564874335441879278280861),(339,1819512527668027438),(342,1711436585125765173),(343,13504412842718512398389),(349,1468218013576126470),(351,851279847053607069),(355,1139514621721690274),(357,1139514621251829917),(358,391846156487090196),(359,828755249295843365),(364,4612140929824212983861),(367,1153060607727452318),(368,887262458610860112),(369,391842307860848669),(375,1139548159779242141),(379,815235655193903188),(380,887298196832829572),(381,896305396087570564),(382,950348591616016516),(383,124804368744580),(392,11953940561512800755716),(403,954875284611965060),(404,68916741670855888258367620),(405,68916741666347340694356100),(409,262470492037476336092599304198),(410,1468220762757849094),(417,963883583378350214),(423,1531270608053510173),(428,3579091735399373381661),(430,1013431426018943123),(437,15053020595190753755202),(439,923326993851793540),(441,932334193106534532),(443,34088081997846),(444,986377388634980484),(445,119860593524899),(450,17181712585),(457,9297875169613139968124),(458,1657381843852976176),(461,208915598770227),(466,31435207625812043975131144),(470,131401304367238),(473,99135754568063921825587268),(481,77379554463060768935116959),(488,123159329702032),(489,32644834507279763442909257),(492,186923084324932),(494,9298055312498387615868),(500,8191327264454925795460),(501,1333121018595975206),(502,981902380739747986),(508,25692699239116721896177684),(509,1531279404348022804),(516,563017030140936252),(520,1540282755446259734),(523,972895731106570438),(524,7969930299079092543621),(531,122060220833993),(536,7933036810931807658129),(552,267426484283635801780595769380),(555,990912328638914717),(570,1135030266232471708),(572,636377653200402804079133630633),(580,1135026966690889852),(581,14056905430107817787460),(583,139103321890969),(600,123709890953425),(605,118211258949768),(613,4612154448319676563533),(614,59155838735741777352989303377482260548),(619,4353854987594887249940),(620,139103321841823),(625,124258707095718),(632,201218077605934),(633,1860051524471373874),(635,9298226478423836270728),(636,102266125492391),(637,5111721883152247919017177722159257),(638,56826192026963158104268957),(641,3837377684225634443312),(644,21475344431),(648,4612154448319676563524),(649,138554371571884),(651,24763678768),(657,7674552683927042113669),(666,4353886512792279261191),(673,15385134061506068627509),(676,15167725703),(679,3449161),(685,16980312248),(688,140750978744473),(689,828761847171096613),(692,1783493630414766138),(694,1153060607526084765),(695,1153060607593251003),(697,125908511432872),(701,208915598770235),(704,129757741613093),(706,9445872513899338105005),(709,279256165802983460),(710,4612235510914549719069),(713,1126021966526398639),(716,76170776262437474691252356),(719,4353868498393568108566),(725,1751936540138848260),(726,193520556761119),(727,13288988838),(728,940942028867007175288410308644),(729,1787965337157812228),(730,562996686692458516),(731,1823994134176776196),(732,1842008532686258180),(733,9298190461721243885704),(734,14430052536),(735,940942028867007175288410374204),(736,1062975419631083653),(737,32644834507272616415928356),(738,176477321183252),(739,140752589357209),(740,13490364569),(741,3210102802481169088534),(743,3416349),(744,3514653),(745,3547423),(746,3252517),(747,51177306242105847302383458256748167174),(750,2892073),(751,14496899225),(752,2695465),(753,3547433),(754,3481957),(755,7969822190145161552008),(756,1819512527466643500),(757,1842030525603495980),(758,14942340130748496445506),(760,9334881263145278742681),(761,16980222140),(764,1153060607727730850),(765,12101532526851450347528),(767,16980386005),(769,3547447),(770,80273342496875),(776,3547457),(777,1135017067729715261),(778,2150183033198643116711202311913476),(781,4612140929824212983868),(783,129757741490345),(785,1022418282630906004),(786,3481929),(787,77379997225458082443272352),(789,3252585),(790,99135754491495030840434705),(791,756685010740740136),(792,1026900988382969956),(794,53331683147824),(795,35667038344320649416744982),(797,972891882211311751),(799,4612172453921891459101),(802,23689936956),(804,1157556511042060466),(805,900800198816596040),(808,202866405654608),(810,117658348609669),(811,1657393389127671825),(813,954843394345042004),(814,15385147564608570695748),(815,97318457376933),(816,71939277553794800009076881),(817,4612154448319810805833),(820,1134987379439861884),(822,1396180759832076326),(827,3481969),(828,15973785798),(831,15237560108916392214578),(832,981902380337037398),(833,83572682702980),(834,7969952822021810364549),(835,1008886589873487968),(836,810728206269186100),(838,37782953658532082641051652),(839,657604719426961424),(844,9445732860525622345887),(847,9298185943824139460677),(848,468427692459999240),(849,126034354072493372836585513),(852,138548934582325),(861,14295670937),(865,999919528296767638),(866,193520556646417),(873,119860593524888),(876,9445872513898264363165),(880,562996686222655517),(888,16980385993),(889,711649014467035166),(892,689133764974657566),(899,170430141186079),(901,68916741666347340694462600),(903,1024045),(904,1544799547535278102),(905,9445872513899875238061),(906,15839567941),(908,981897982156251301),(909,9445872513899271258316),(910,69288544829097153680861639900603236358),(912,1139534415682814104),(914,257522057164172478927826354196),(916,563005485268672572),(917,76170776262422079179358344),(918,8052963399303364416785811996065796),(919,1026940575633997924),(922,8449626707038980866180),(923,98966516506685),(932,109961766567999),(939,1139536614974202029),(941,8449559153044570308740),(942,175925417467933),(943,1396180761509871635),(944,15680218908594258329636),(945,905316444572688532),(946,11400574283493642354724),(947,9335079445721964462180),(948,229256563884092),(950,68726255124509),(951,65289410679062857581273238),(952,68726255222825),(954,1878069771070382116),(964,981901280825409620),(969,3837359660480806305800),(973,1008926177124515936),(976,137453853073567),(979,208915598884965),(980,21475328031),(981,53332622688316),(982,262468981064678267941168398340),(983,1076477972109123718),(984,6936804533563372576901),(985,12618104422856248696854),(986,14021056828202850025557),(987,563005484463366180),(988,3416421),(989,3383639),(990,3383607),(991,3416445),(992,25569271888),(993,12101532540045925842952),(994,563017030879158366),(995,11437512784544168009769),(996,3837359660480806289416),(997,544759509646406076895413289100),(998,1540282755446104086),(999,6510051345),(1000,1396163717401845791),(1001,140754468831452),(1002,186922815889428),(1003,972895731106177177),(1004,140754468716734),(1005,56826191963905616159858828),(1006,15053020599039849799746),(1007,1540278907021344799),(1008,4612235518062315241552),(1009,14496997545),(1010,977380080823631924),(1011,119307279958088),(1012,14563311688),(1013,122057536118943),(1014,26296571781038489540403204),(1015,14563409992),(1016,51676273884947018364886196351888670726),(1017,3121473),(1018,175925887311889),(1019,140754468700348),(1020,169328817643556),(1021,2072792),(1022,3121461),(1023,968373436358566035),(1024,107598235323379625314820132),(1025,3416405),(1026,76473302878739515617616004),(1027,4353868502242194767894),(1028,4538335942979290284102),(1029,3514721),(1030,53332622671920),(1031,176478126587984),(1032,2629941),(1033,972895731106521238),(1034,3449173),(1035,101715093651496),(1036,140754468831420),(1037,14295834808),(1038,139103322210492),(1039,531457744734248982),(1040,57429843203460139597349006),(1041,1878069769795043388),(1042,689132662241525788),(1043,977380085454143540),(1044,9298190461723391656069),(1045,1017931176953036934),(1046,262470492037476332793191841836),(1047,4612235516961259929620),(1048,972895731106496671),(1049,23576710133423741717233668),(1050,21476401200),(1051,65287861030954679141466247),(1052,1819630178432155689),(1053,6198831172421740118044),(1054,3416373),(1055,2793781),(1056,1535756613347213332),(1057,25692699239112873404039188),(1058,119307279974472),(1059,15089819494550180372486),(1060,257522057164249056065618214932),(1062,125354527137901),(1063,14429888665),(1064,3514709),(1065,2072760),(1066,17181352105),(1067,7464659626082869573744483188940808),(1068,725165861937872926),(1069,101166412488840),(1070,11437512777946494058503),(1071,62871559003799854209179781),(1072,684615319524114460),(1073,169328817643540),(1074,999917878962176201),(1075,7822108621017824526366),(1076,1135033015347019972),(1078,208915598712892),(1079,23623114825),(1080,208924121587772),(1081,25502392427),(1082,25502392379),(1083,14295572633),(1084,65289410566464070132859025),(1085,21475328041),(1086,14564368470),(1087,67102393467516392284758158),(1088,175930249289745),(1089,1531279404348096585),(1091,13490266265),(1092,108312969494662),(1093,14563328084),(1094,623989487689483388551901184148),(1095,2056430),(1096,25568985148),(1097,31435797822528365793714184),(1098,14429790361),(1099,21475328017),(1100,2150158272886700134584118252052486),(1101,27917778992),(1102,1135032458745290793),(1103,454916894383292489),(1104,95668787273879),(1105,270245118056202260),(1106,68727664525341),(1107,1031448573777617060),(1108,109413085282471),(1109,140754468847838),(1110,3514711),(1111,2810167),(1112,77380587633858430155210914),(1113,10957834409676634619940),(1114,3449129),(1115,65288783422203759506407569),(1116,16980476092),(1117,3579091736498750930966),(1118,1540282755446382662),(1119,229256563998780),(1120,16980361406),(1121,28790497374),(1122,126039851594060299825225796),(1123,279256165802983444),(1124,1585377032077582388),(1125,13577299091390355546160),(1126,17181630677),(1127,21475344425),(1128,101716705206406),(1129,1008921229187940551),(1130,563017030878797865),(1131,103366442524835),(1132,1544799546729873430),(1133,37783433323421443952287804),(1134,9445741889717794308248),(1135,67102393593621030745907350),(1136,1026930674592751688),(1137,999917328065151126),(1141,12101501001654193168392),(1142,3547445),(1143,15385071003414905503812),(1144,68726255067165),(1145,15385147566807795408964),(1146,125909248548901),(1147,15054128489496455102530),(1148,531458844917121046),(1149,24763965520),(1150,486445940870873136),(1151,141302211068070),(1152,12101519022650443767878),(1153,141302546006116),(1154,14429913241),(1155,1031448573240516772),(1156,972890232943943813),(1157,2924841),(1158,124258102870150),(1159,109960827248721),(1160,4543769844176756042334519537270920),(1161,31240913386209442337579711619850496613808230096917),(1162,208915598770267),(1163,3481897),(1164,1139532215585317016),(1165,7969930299079226695815),(1166,140754468847806),(1167,67707815819711113755492488),(1168,972891882211819653),(1169,436900846606368788),(1170,1031448573777313925),(1171,1711436586065690677),(1172,1927609364018274324),(1173,515036557509085332374604054664),(1174,3579060207452397232150),(1175,17181614281),(1176,106397573658627413702680644),(1177,107599010100150317097787465),(1179,62870046267194771252543621),(1180,11363649242107862130708),(1181,15973761223),(1182,21542740048),(1183,1949922),(1184,8744747577974843482260),(1185,14295695513),(1186,13490389145),(1187,2548009),(1188,75566202636138020875944082),(1189,16980492510),(1190,139103321915545),(1191,15101001881),(1193,13577290084191100600337),(1194,59380608016401),(1195,495453140125614128),(1196,119687567288493311217205314),(1197,563009333559427132),(1198,1585320400987488287),(1199,15839568036),(1200,15839568068),(1201,15369535597),(1202,415998331756530938785947517062),(1203,15973785697),(1204,15369273453),(1205,1387155418031472669),(1206,137454323122354),(1207,68726255165481),(1208,990910679573217413),(1210,17181515929),(1211,531478088182808607),(1212,8117540287063193264261),(1213,15168299209),(1214,69219342056131922356371588),(1215,118211795476633),(1216,990909029500002437),(1217,8707894651362471149736),(1218,65289410679062857111486612),(1219,8449581680390569533588),(1220,972895730502500488),(1221,140754468331679),(1222,89464348029142593159110664),(1223,17181352089),(1224,12618104422856248672275),(1225,846776247694598292),(1226,55616823417926319323906193),(1227,972894631594926228),(1228,118761685926095),(1229,175926021529617),(1230,549711271242537766876087525511),(1231,75566313316602463133253778),(1232,1843416),(1233,1843353),(1234,17181630665),(1235,981897982156111924),(1236,71637304344289428509073540),(1237,1657385142991847465),(1238,4381493223491685054086858595696774),(1239,169878707732528),(1240,15369535652),(1241,7969714099905477402633),(1242,1657385142991790097),(1243,124255955181703),(1244,16980386008),(1245,1843384),(1247,11474406290286256496662),(1248,3468379745758382301215),(1249,55616823417928518548480145),(1250,1319612968828518444),(1251,1652879341253935148),(1252,980554900497293905711885549634),(1253,37783433354955437638303817),(1254,11363649245956354228265),(1255,12544240880419607224340),(1256,2150098843603384418182525842767876),(1257,175926021685289),(1258,963883583378350231),(1259,262470492037476332793191866412),(1260,13577366648683770806349),(1261,67798092021283112525372815009882153026),(1262,1540401503171960863),(1263,1540401503373287455),(1264,68914417101837637952241694),(1265,14647106643978392584196),(1266,14942159959822749024260),(1267,1950287892530503709),(1268,119989023840511190087385094),(1269,6937391257021265411304865212727302),(1270,68009641365157813406564492),(1271,8276064949556856459018673599397954),(1272,1657384043480219689),(1273,1819512527802286124),(1274,8302030241950336262296),(1275,567642165837511884731821392464893660250118),(1276,981897982156013608),(1277,860289794953199775),(1278,208915598770229),(1279,14020912673427993042980),(1280,1135033015346757796),(1281,981897982155915292),(1282,101167217795220),(1283,810733705034899477),(1284,12618104419007622356999),(1285,725166961448943632),(1286,125907236200617),(1287,9335065932171148804253),(1288,8264848494286016135264),(1289,77380587633858429484122274),(1290,8744680039376146169992),(1291,815235105438089244),(1292,102767107283347884003180574),(1293,76170665572943840261472352),(1294,33234432276462064907950048440422006856),(1295,3732342222063664866699353446924309),(1297,76171071275208273185276037),(1298,7416419872882147139734),(1299,1026919679476473908),(1301,1851567),(1304,37886101462437856832947213441767759954)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1511454,get4 s1511454 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1511454 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x99c43a82d50309 0x23b43df82010506 0xacc32386410c06 0x23b44fb41ff84aa) (w 0x1702425c6470c82 0x17060d6831d1446 0x21ae2fb88510fa9 0xdaa442c28f129d)) (q (w 0x159442386210766 0xc1c46d85351046 0x27f21d9c3d70996 0x1efc4118267098a) (w 0x131612a82b3107a 0x1ecc14283990445 0x128a111c3d7082a 0xaee4ac88bd0576))) (q (q (w 0x12042cf85310811 0x1e5c2a980388813 0x239612a82228a6b 0x1eec40a83f5017a) (w 0x1a5c34586910c06 0x186c28889fd061e 0x1a415980ad0a02 0xabc4ec48e787ae)) (q (w 0x19bc1b585fd0ce6 0x11f41dd88470e3a 0x1ecc3be83990662 0x2f40ff809d082a) (w 0x16d400b86eb016e 0x3fc12a8a31022e 0x2b40e588e70e06 0x1a415980ed0812)))) (q (q (q (w 0x3b429a855307ae 0x5e05680690b4e 0xb643bd87ef0edd 0x95407b811702f6) (w 0x2b403487970a6a 0x28644ca86aa855f 0xe6422089848733 0x20541fa80b712aa)) (q (w 0xf5c28089fd0d22 0x3dc331828f00d2 0x1f3c359439991ce 0x16d438180b7132a) (w 0xacc1eb839912ee 0xabc2a9828f00d2 0x5e2d3828f002e 0xabe00b85a70d99))) (q (q (w 0x211c2d987dd1391 0x19fc2b288e501f2 0x1a2c47682670982 0x140428889fd0d2e) (w 0x193c05e80c50766 0x13142da85fd0c82 0x1a405682b304aa 0x1b3c2a983d70996)) (q (w 0x227a00bc017055e 0xf0445d42af87ae 0xcac24086b5065a 0x1d8c32a870502fe) (w 0x11040768407013a 0x35c1ee432b80e2 0x110419580a90e16 0x20fc4b540a980e2))))) (q (q (q (q (w 0xe6612a832b869e 0xfbc15780a90efd 0x1a41cc86ef0f46 0x55c49640a987ae) (w 0x5cc19683c10e0a 0x22dc095870b0d6a 0x1dfc22080710252 0xe6437780a9055e)) (q (w 0x1e7403483d707de 0xa3c00b87a30b4e 0x7aa00bc0170daa 0x6b42688a1b0416) (w 0x3fc07d8687097a 0x1dec08a80f50e02 0x72c14788870aba 0x1a42a984bf0566))) (q (q (w 0x169c05680170d9a 0x16450f85b48153 0x1a4159855301ea 0x77426940598396) (w 0xe9425e882b0602 0x48c358804b077e 0x5ec02c8a11132a 0x221c3bd80f50e02)) (q (w 0x72c1eb8407051e 0x1ba42a982b3097e 0x1b340348255022e 0x2b400b85a70152) (w 0x22241b7886880b3 0x27f2054c0ff01f6 0x17f43df88230d1a 0x16d406280bd11ca)))) (q (q (q (w 0x1ecc23e847f0566 0x28243f8828481eb 0xcb411580f50372 0x2f406281ff082a) (w 0x72c1eb82550b6a 0x2b41598017097e 0x154c076806900b2 0x4d4098899e8253)) (q (w 0x4ae0b9816b0162 0x1a741dd88fb1369 0xa3c4ca812b0dc6 0xa120eec9670a2a) (w 0x8ac2fe82af8372 0x1054504832d0e3a 0x95415984bf03fe 0x14942828958874b))) (q (q (w 0x16cc32786730946 0xeec1d280f90e3a 0x16440ee86fb074b 0x259c28a858f0b12) (w 0x16d405b80bd018a 0x221c12a839912ee 0x72c1eb840707de 0x1a415984bf04c2)) (q (w 0xe920eec553015a 0x9542a982b3097e 0x1a0a1d2c9670a2a 0x5ac0b7813100fe) (w 0xefe03781750b82 0x1b1c1df87cf0d35 0x259c2c78591074a 0x1ae405b80bd018a)))))) (q (q (q (q (q (w 0xe644bb85b50d6e 0x16409481dd0aa6 0x72c1eb82b3015a 0x270202cc01700d2) (w 0x776240812985ae 0x6b405483a58e0a 0x157408a84bd0e56 0x4aa054c28f0e62)) (q (w 0x259c2c785890b22 0x1bbc130840707de 0x5c05483d70732 0x169c3ce81dd0e0a) (w 0x16436a805900d2 0x1661808962802f 0xfca054c6771369 0x121440188ad1226))) (q (q (w 0x27042fe8601090e 0xf5c16682d70fa2 0xb6c46f41158566 0x16cc30c82ba8257) (w 0x193c47280f90002 0x131426585fd0c82 0x16d406280bd07ae 0x7fc07a41dd8566)) (q (w 0xacc2da80c5017a 0x7fe4f584a281eb 0x171a15dc2550e0d 0x102600b83bf851e) (w 0x12d425983c713e9 0x1fbc24881770786 0x3dc16c86b90d8e 0x154c05684a10072)))) (q (q (q (w 0xe61eb83990d6e 0x13444a0850f13e9 0x24fc34c8519034e 0x12440bb84bd1456) (w 0x155c3f781150d72 0x5c05b80390d9e 0x154c35e80ad0942 0xf5c03483990d6e)) (q (w 0x1a415984090b6a 0x1f7c45787068073 0xe41df86d4822b 0x4d40a64039802e) (w 0xacc1d985b485b3 0xf0e14785608767 0x1a4159861b0ef5 0x236c29883b2878f))) (q (q (w 0x1a415980ad07ae 0x7762a981dc8767 0x2b403483c70766 0xf0c0ee86cc8767) (w 0x2b400b83b3068a 0x1ec36641dd80d2 0xd1403d88dc8767 0xf0e00b840707de)) (q (w 0x7fc23e89db12b1 0x1c7430e864f0ce6 0x3e442585b90b66 0x1b3c4b3851501ea) (w 0x2f406283c300f6 0xecc2a982550b6a 0x5c0e583d703ba 0xe403482b3015a))))) (q (q (q (q (w 0x3d603d86d48073 0x1c1a00bc039002e 0xbaa01cc481137e 0x3dc01c41dd8492) (w 0x7fe19688bc8073 0x92e126824b03f5 0x68a126c7110f65 0x9244a943c3938a)) (q (w 0x102616989f2878f 0x54a259c467141d 0x143440c44b5854a 0x4ac16581fb0983) (w 0x168c00b412b8462 0x13163f785568463 0x12ca265c2cb0b0d 0x14463668a070d7a))) (q (q (w 0x75435c847b0251 0x984366851109b2 0x75422c88b08a23 0x1af42b587d90e42) (w 0x1ae415282cc83ab 0x75425684910b0e 0x1ec2ab85110d9a 0xa3c429407b8ad6)) (q (w 0x158628c894a8a6b 0x161c48c85c1893a 0x1adc35c898b0596 0x156414786bd0b8f) (w 0xe41eb83990ad6 0x154c00b823100f6 0x104a00bc06904aa 0x253439f423191b2)))) (q (q (q (w 0xc1c42144138d7e 0x21041fa4601833a 0x17762ee81d88c33 0x172e0de83310b95) (w 0x18b22fdc0510bf5 0x144475461b877a 0x212429f86008c5b 0x166c1d587d88c03)) (q (w 0xc1c0d743ab8ad6 0x8541ba8910835f 0x704239811b0416 0x20642f98587035e) (w 0x46e2b5828d07de 0x18020d7c7af1219 0x27e210ac19d060e 0x17940ed459b88b2))) (q (q (w 0x76e31e863911da 0xb7416384c10d31 0x1c541f944c18fb2 0x1afc22087388c03) (w 0x3e40de82308cab 0x133c40284d28cc7 0xc740d984d28cff 0x1a7602284de8d0f)) (q (w 0xd6230ec8470c39 0x1c442d43598902 0x1c2e32784a28d57 0x4c004800f0c95) (w 0x85627482148e2b 0x1c764ba82910ab1 0x2072390c4610b0d 0xdc41944ad895a))))))) (q (q (q (q (q (q (w 0x1cae00181b4806f 0x1dbe4c1820509a1 0x13fc274819d0b85 0xb6e16d89fa8b87) (w 0xa422e1c5c31171 0x139c0ed47af887e 0x1f7e27f88b88f9f 0x1b3a3e7c7cf07e9)) (q (w 0x1f3c3f8c77d12ea 0x1f3e1eb88b909fe 0x3c36989750c95 0x1eca402c0090026) (w 0x181c3dd840f006e 0xb444a5847b119e 0x2b41eb83ab0a32 0x2f440280378722))) (q (q (w 0x184443d43ab818a 0x1f3c31e82a5107f 0x11bc1eb83ab07ea 0xa9443143ab88c2) (w 0x1fdc15280e88f9f 0x5323f8c3ab0fe2 0x252c24f816302ba 0x6544a4415d923a)) (q (w 0x146c16580110326 0x1c6c1b8838f02ba 0xdc2b585870b06 0x31405b840707de) (w 0x154c1d587f1017a 0x22e427f81da806f 0x67413282a509ce 0xbb20aec63d11da)))) (q (q (q (w 0x57437582450562 0xf5c1fa863d0c22 0x25d4371415d806e 0x5740618163940e) (w 0x1ef43e84037806e 0x13642f787490df6 0x1c5c40e84b30f9e 0x57601b8467070a)) (q (w 0x1df437182b101d1 0x3a601b815d070a 0x6042c186270e35 0x119c1c286c70ad6) (w 0x58c01b84a10fde 0x1ce201bc0e90186 0x93a01bc0370e3a 0x3a6051809b044e))) (q (q (w 0x6ec1f589470cd9 0x1904018415d85aa 0x21e435240318bb6 0x168c01b416381da) (w 0x155c2208290806f 0x66c41941db90a6 0x135c331861901e2 0xed42a98255117a)) (q (w 0x200c3dd864f0946 0x2b41eb83f50c66 0x1b8c16588b884cb 0xb7434c83990a1a) (w 0x76c38b86fb1182 0xf5c132847b0902 0x9962d18037098a 0xeae285846f0b05))))) (q (q (q (q (w 0x135e24b849d0e29 0x4ac16880ed0499 0x5cc1d584d71182 0x1c5c36386e30df6) (w 0x154c12a803903b6 0x1a62095c56b0186 0x1b8c37d82cb0b0a 0x230411781db0e2e)) (q (w 0x4ac23d84811296 0xdc26280c30ad6 0x155a01bc5a304ca 0xde01b85a30caa) (w 0x214c2ab88270521 0x247201bc5a3006e 0x13fc28a88b90066 0x19dc297852d0067))) (q (q (w 0x12a432c86530c22 0x9141dd84eb0257 0xb4428b89aa83b7 0x11ec4a588c10a2a) (w 0x76c1dd824509d6 0x200c1eb888283b7 0xb2c390424d8c9e 0xeac28c851b13f2)) (q (w 0x128c126874112ce 0x23436e856b0e12 0x14644fc424d8776 0xb2c45885f308c2) (w 0x11ec4a588c1045e 0x15ac04686dd049a 0x76e0ed87090776 0x136415282cd0e05)))) (q (q (q (w 0x1c9c2b584b305de 0x954435896a845f 0x1e5c11786eb049b 0x1d6a117c3d7042a) (w 0x64c003896d064e 0xb2c390879a84cb 0x15ac1d582650966 0x12f449f851b0a32)) (q (w 0x13fc1a3852884cb 0x1eec33b8961081e 0xfe42f785f50602 0xac42a9825512d6) (w 0x9943d783d70dd2 0x12f42ac893f0a2a 0xd141f7822f0aae 0x1f42117c24509d6))) (q (q (w 0x17f448e870105a2 0xb2c351851b1316 0x1c8c18385c3054a 0x12da177c3d70f2e) (w 0xe0c288843f0302 0xbbc23385830e36 0x5ec4d941818ad6 0x190438381d90f66)) (q (w 0x95435185fd0bb6 0xc1c2e182a50aa6 0x1bac374843f033a 0x2dc1eb8181140e) (w 0x10fc37442ef8186 0x155c1328347940e 0xfbc11780c305de 0x91427581db068a)))))) (q (q (q (q (q (w 0x1c9c3b388b0845f 0x118c50142ef8f2e 0x1ba436d88b108b2 0xbbc10a80c30302) (w 0x1ba20c0c56b07ae 0x9942ab87af049a 0x8562ac83ef068a 0x99410a80c3068d)) (q (w 0x146428d81810aae 0x8bc23d894b1182 0x76c1a283ef09d6 0x1cfc05586be8303) (w 0x19fa0c0c18103b6 0x168c0c041db864e 0x26ac01989f08303 0x18f431c86110cee))) (q (q (w 0x2302019c5a3048a 0x202c254847b106a 0x26ac33e867b0c22 0x85612289670a2a) (w 0x8be2ab843f0d81 0xcc10a88830ea5 0x8561eb83bb09d6 0x8ba126c5530c6d)) (q (w 0x1ccc10a87510b46 0x1f0a01bc0370302 0x203c17641818bc2 0x2cc22983ec842b) (w 0x8be33b89f08167 0x95a132c0f90b95 0x154c3af42578aa6 0xd1e1478a2485df)))) (q (q (q (w 0x31a17ac2f50f59 0xafc27e40c7815a 0xfe62a98a088757 0x17ea11fca05047d) (w 0x235c0e2440f89d6 0xbc61788614838b 0xa4a179c2f30665 0x154c118429389de)) (q (w 0xcce2a986628463 0x88a0c2c5530309 0x154c01c4223815a 0x7562d281d48073) (w 0x22aa111c5530445 0x84c28c86b9093a 0x1b342d183d7100a 0x168c164856d0be6))) (q (q (w 0x1714175443f851a 0x1f64168824507ae 0x17cc2c38473088e 0x114e2d1856b07de) (w 0x1ae2231c98b058d 0x1af410982c71316 0x114e22986cd07ae 0x10fe2d1828d087e)) (q (w 0x17c445c82110381 0x10fc2ac44678592 0xa74363443f8b46 0x10fe2d1843f070a) (w 0x1afa259c2fb1219 0x10fe21f87390b92 0xca08dc11d0235 0x1b3c43083fb0776))))) (q (q (q (q (w 0x13ac13085770282 0xfee2d18452823b 0x124435c80f70499 0xfec0ea86cf08f6) (w 0x118c45c411d823a 0x23f410984ff0e06 0xeec01989cf0e4e 0x91427585a307ae)) (q (w 0xd1408d84cc8067 0x119c4a7855b0b46 0x277208dc307051a 0x262c16f870108f6) (w 0x1ac408d82c1058e 0x1eec31285e5081e 0x18f431986390c06 0x1e5c3918307139e))) (q (q (w 0x474146894f0066 0xce2d183d709d6 0x1af40ea82c70959 0x24fc146851b0886) (w 0xcc25e855710a6 0xd1420383ef0b46 0x227c2094033887e 0x46e1eb86bf051a)) (q (w 0xb1c40e85f30b35 0xa3428c851b0886 0x12f42ab8853127e 0x1c242d1811b0e82) (w 0xfbc21f83450066 0x1352019c037080e 0x142c18a85f304de 0x127424b86d28237)))) (q (q (q (w 0x1b3c14e8796823b 0x168c01c85c6849b 0x1b3412a83990ad6 0xfee1eb86c10d7a) (w 0x1312207c033051e 0x214c20784a10b52 0x5a207c03300fa 0x128403d441389ca)) (q (w 0x1b042d185570886 0xd1403dc40707de 0x1f4019840f0a6a 0x3fc50840338066) (w 0x2760b9809d068e 0x2752207c3870b05 0x1464330443f874e 0x271c2784453893a))) (q (q (w 0xcbe16a832f08cf 0x232c4f8820305a6 0x19dc17682eb117a 0x193432986110f76) (w 0x91427584a90cb2 0xb542f544ad8776 0x5aa266c2d3096f 0x140c1b544d5826a)) (q (w 0xf5c40344d78fba 0x11fc23e84d689b3 0x279415344d789b2 0x12ca26cc15d07d6) (w 0x23744bd8009001e 0x84413c854d04b6 0x20642f981c103e2 0xfbc20382c90ada)))))))) (q (q (q (q (q (q (q (w 0x1f7212dc5a3016e 0x13fc23988fd088a 0x15ac40c85f30b0e 0x139c2dc84630b46) (w 0x1adc35c80c1048a 0x3dc07c86d10d9e 0x2b42d183ef014e 0xb441bb44638d7a)) (q (w 0x11ec2dc88c1037a 0x914273880709ae 0x1b3c35b80c10176 0x2b42a983d70da2) (w 0x1ae205dc25b08c6 0x168c23d84810982 0x46c08e40c18d7a 0x1b1c35c88530982))) (q (q (w 0x30436884ad0426 0xcc1eb80bb0d7a 0xdc4c785a3006e 0x168c4c786bf0b46) (w 0x6040ec4033806e 0xf0449e81dc8177 0x127416e85928183 0x1f3414382ea8237)) (q (w 0xe424082d701ee 0x47602f81248073 0x24fa0c0c0f70c6d 0x1b320dec4bd0a32) (w 0xcc2d18037131e 0x12440c086b88067 0x128412681d508f6 0x123c37886c70aa6)))) (q (q (q (w 0x154400983ec8303 0x20742f9825908b2 0x1d5c28d82c703f6 0x15ac25e81bd127e) (w 0x6041f784070d7a 0xce0198037053a 0xfec019818b00f5 0xcc03e80330a6a)) (q (w 0xde06c823e8067 0x1ee163856f03f5 0x1b4a03ec0ff01a9 0x27e206ac3370626) (w 0x10120c0c45d08d2 0x62e19289250052 0x7562b587130fa5 0x1b4a126c6d90d6d))) (q (q (w 0x54a12dc45d08d2 0x229a143c07501ca 0x8940fd43fb897a 0x12f40d68924844b) (w 0xaa415a85e888b3 0x34e06986888553 0x118e01985ff0d91 0x93615282b10499)) (q (w 0xb7428c825b1161 0x1204460894b0d72 0xcc36486bd08f6 0x218a12dc5a30ad6) (w 0xb762b585a3049a 0x17da234c46d0995 0x1b2436082dd1186 0x118c366825b0066))))) (q (q (q (q (w 0x3c00982f885bb 0x4e192831f06f6 0x6160ce81990309 0x1df2131c26303b1) (w 0xbea231c4eb09ce 0xc4c1f283e306f6 0x100419b833b0636 0xdee21b836506ce)) (q (w 0x137c2a4819105f9 0x8c1ad854b07ca 0x10dc1bd8401080a 0x2b412a818486b7) (w 0x15ac4c58468830b 0x18442f1826286f7 0xdb41b8849e84c7 0x13e4006882a88e7))) (q (q (w 0x156428d829108d2 0x75449784bd12ce 0x168c23685870586 0x19342d642c38ad6) (w 0x9c011809a891f 0x16ac2e680c88923 0xf7c4c840c9815a 0xeec122821487bf)) (q (w 0xb7e23982de893f 0x11a416181f50e36 0x168c2b5846d06f6 0x16cc07c872c83eb) (w 0xb4c16a824103da 0x18443dd82e705da 0x2e425486590c9a 0x9340fa86b7017e)))) (q (q (q (w 0x1b4435e80ad080e 0x1b0412d85530ad6 0xb742ff86cd0776 0x1b242d1892f0d8e) (w 0x92435241f58066 0x1fc04d424d848a 0xb7607c885c8587 0x27321bdc9af1399)) (q (w 0x1eec4ef446984aa 0xf8c2a844738f7a 0x130615784de895b 0x5ba171c24505c5) (w 0xaa441c44cb8086 0xb5411b82ea89af 0x11cc247423789ae 0x135e0288792891f))) (q (q (w 0x93a27cc3df0191 0x1b41b344fd840e 0x90420445038872 0x48a286c2ed05ce) (w 0x8f4176451180aa 0xb54284423d856a 0xaa62f6850d0552 0x130215ac0f113c5)) (q (w 0x1432206c32d081a 0x133a260c5ed054e 0x14261e5838306fe 0x7b40f282b5055d) (w 0x1b743ae86f4855f 0x37c3ad456d8e66 0x115e1f184568adf 0x7a22c1c2b50e59)))))) (q (q (q (q (q (w 0x162a2c2c1e504de 0x177425445938562 0x166e12183bd00a2 0xeec12288570f85) (w 0x169633b8625122e 0xeec122825b0255 0x11cc37a412b89d6 0x60443785c10c9a)) (q (w 0xb7c4c5807a8303 0x75438d85870582 0x4ac384856b0302 0x1b3436381f5080e) (w 0xbb440889cc80f7 0x4fc03d412b8562 0x60609f81f480f7 0x226a03dc5a300f5))) (q (q (w 0x17fc03d41d58d46 0x96e183865c80f7 0x113423842b189ca 0x168c46a87a48583) (w 0x212216fc4f509de 0x13a418387250a82 0x10cc2ad44ef833a 0x150621689b889eb)) (q (w 0x1bbc3ca82e30e09 0x120c25342e38e8a 0x6ec2f582930fba 0x14ec29885650502) (w 0x22942bf88750e1e 0x1efc30387bd05ae 0x1ea4307880b0c12 0x169c3a884838572)))) (q (q (q (w 0xce43a5455b8eaa 0x1d3c27581010846 0x129c23d847f072a 0x2b42f582930fba) (w 0xb543e343958eaa 0x14ec2988565072a 0x202c2be857f10ea 0x183c3de87bf0cee)) (q (w 0xbb430386090c1a 0xae42aa82450e1e 0xa3c399855b0dee 0x1d421cac28d015a) (w 0x1b7c3ac83950b4e 0x6ec4e8453b851a 0x16a645f86088ab7 0x19b22d5c24505ca))) (q (q (w 0x16ac29885670ab6 0x181c3de80ad0172 0x99c0cd819904d2 0xb94304883d04aa) (w 0x169c37445ab848a 0x1efc43885ab0b83 0x1aa412282e50c12 0x16ac2d3879c8b57)) (q (w 0x169c39f45ab8a76 0x1cfa2d5c28f0b56 0x61413345c39342 0x171612a860311da) (w 0x20f420486090479 0x61416e82670b6e 0x2e405f855304aa 0xbb205cc2d505a6))))) (q (q (q (q (w 0x1e3405c87bd0c0e 0x2b4061878312fe 0x91416b87010f32 0x1aa44d082451146) (w 0x170c2e0853b04aa 0x2e614785550b56 0x2fe202856f07fd 0x99c2bf819712d1)) (q (w 0xbb4304883d0f7e 0xf0a0c2c2550d52 0x164c46385670036 0x1b7437a82d7114a) (w 0x914120823b0e86 0x954354828f030a 0x13ac4654185897e 0x15cc28a877f0477))) (q (q (w 0x1ea4306867712ce 0x1d1438282e3048a 0xa3c29d86a9030a 0x91409541858172) (w 0x1d143d186ef0257 0x25bc2418702847b 0x14043b442df85be 0xb8e2b687410c12)) (q (w 0xb8c4b782df0dd5 0x1aa41468185047a 0x14ec056828f04aa 0x139c29341858172) (w 0x22a426d423d8a02 0xc2442142df89ba 0x37429542e38336 0x1d34019874e81bb)))) (q (q (q (w 0x134410789828613 0x120e3b28938841f 0x155634080330f11 0x175a22bc45f08ad) (w 0x1d2a2b6c5070a02 0x10722b7c6a700da 0x9d22c9c2fb05fa 0x98415282b9104a)) (q (w 0x159c2b282928b57 0x13de01184f68b83 0x170e24c8493134d 0x63c0c981f104e5) (w 0x280439341f983f2 0x63c0f8857712de 0x1fec39841f1832a 0xa3c317843303e2))) (q (q (w 0x34482828d0d12 0xbda139c011000e 0xa3413b81f90066 0x1c7c0c7800d0326) (w 0xacc172418f84e6 0x20ac14786aa8327 0x6460ca8191001a 0xcc32d843b0ff5)) (q (w 0x64431781f10e62 0x9cc38f818f0d12 0x3400380110d7a 0x3605e89e8800f) (w 0x1c2a008c5171195 0x1d820c7c3bb0562 0x10dc3fd41918a6e 0xbec216841c832b))))))) (q (q (q (q (q (q (w 0x7c6246800705fa 0x1fea0fcc28f09e9 0x168c4664273885e 0x18bc0fc868285ef) (w 0x192a246c2eb048a 0x1e6c3fd842f10de 0xde41b7837303e2 0x1234307880b000e)) (q (w 0x95415988f8891b 0x145e298857c89eb 0x1efc3de82550506 0xacc17386070c12) (w 0x4bc0a745c781da 0x11c40ad80d902fe 0xae415085d31406 0x1bcc0848659054a))) (q (q (w 0x126c07684a50f56 0x1e6c20e842108f6 0x21a439741098cd2 0x21bc32782b1029f) (w 0x10bc214864b0cb6 0xde41b7837305fe 0x424334800705f2 0xbec17c80c10d1e)) (q (w 0x12340f8879b05fa 0x1c1b7837906e6 0x56e2e384208213 0x1a240ad84330d05) (w 0x19a417e82fb0212 0x1a0a084c007091a 0xbec24d84250202 0xb5c379800705fa)))) (q (q (q (w 0x10a420141098212 0xbe417f886882b7 0xa864b7863083e3 0x18e2212c4410d05) (w 0x6461fa882f0322 0x155433488690541 0xdcc08482f905fe 0xa86003837906de)) (q (w 0x1e9c1cd85370905 0x1404273819d03be 0xbfc2bb88690c62 0xbf420180b706de) (w 0x1094150800705f2 0x4ac33f872e83bf 0x19a4236801504aa 0x109415083ff03be))) (q (q (w 0x98417e82f905fe 0xde41b783730396 0xdcc1bc8715000e 0x1c5200ac00706de) (w 0xdcc1b78379084a 0x1c434141df800e 0x5431781df06c6 0xde438a82fb05f2)) (q (w 0x56003836f06e6 0x109400a87e30d11 0xdbc1b983790e2a 0x1c17f84b3000e) (w 0x1c617f890c802b 0x13ac3978a0d0c5d 0xdcc17c837909ca 0x77e00a800706de))))) (q (q (q (q (w 0x196c14589430d05 0xdcc084868100d2 0x1814003837906de 0x1c20efc1df04c2) (w 0x1c600381df05f6 0x18144b780170c5d 0x42434080330cd2 0x1c1bc836f06e6)) (q (w 0x7c20efc01509ca 0xdcc08486810066 0x7c6003837906de 0x1a240f881df0c61) (w 0x21dc34141df80e2 0x1a0a0f8c1df0cb6 0xa860ef865b01b6 0xa84201843b0d05))) (q (q (w 0xbe40e482bd1406 0xdcc0ef865b05fa 0x1a24003837906de 0xa860f8862f00e2) (w 0x53a15ec43b09f5 0xbe417f85770542 0x1c1bc837306de 0x19a433f807a829f)) (q (w 0x77c32d81f1029e 0x1a0417c82ff00e2 0xde41b783730212 0x5600a8345000e) (w 0x53e29885390829 0xf4a0efc5710959 0x15e40f8c5390a6e 0xbfe02b82c28543)))) (q (q (q (w 0xdbe2bf87f310f5 0xdce41e87bf13fd 0x200c3dc880107e5 0x8de2db823686f3) (w 0x25b21e9c3190eb5 0x261a1ffc4550162 0xacc2c543d387a6 0x9142758010884b)) (q (w 0x11b649e87f488ab 0x9140c94483877a 0xb4014815a891b 0xe344b0402d87c2) (w 0x12b634e890c82b7 0x12ce235845f0011 0x15e19d805706c1 0x54a1b0c3e30805))) (q (q (w 0x100214dc14d0536 0x279c32744fb88be 0x24ec33c45558cb2 0x1cdc1b74579897a) (w 0xdb41ba84768b8f 0xe841c089a68b93 0x7bc16f45cb888e 0xd0c26883a70a26)) (q (w 0x11c434831d1112 0x173600284bd095a 0x272a2e9c0d70249 0x3f434441f183e2) (w 0x11c34445d78206 0x17762a583e5095a 0x117622e845f0a75 0x1a9c32c861103b9)))))) (q (q (q (q (q (w 0xd941d883c5094e 0x100422e89a7066e 0xb5c2ee89970652 0x177c2ab89430226) (w 0x175c3a784810876 0x268c3a8807d0dee 0x12b44c3843e83bb 0x7744b384bd0bba)) (q (w 0x177c4d187510bae 0xef426b41dd8876 0xea41cf89370d4e 0x1443e443a9865a) (w 0x259428c84e08803 0x1a9c1de8400887f 0x13a43a8810b087e 0x105c39987530e96))) (q (q (w 0x1d4c3a584e90752 0xc94013831b134e 0x100c4cb845d0602 0x1ccc4d1875112e2) (w 0x77400180050bbe 0x444089843b0aae 0xe041b3410b9286 0x269c1a183211302)) (q (w 0xf8c256805b074e 0x44c085854b07c2 0x177c4d187511286 0x42e0ee80030876) (w 0x1f84339853711dd 0x1d620eec5010a4a 0x6043a743a785ee 0x6063ac85a3074e)))) (q (q (q (w 0x155c2ac84330521 0xea6224896c874f 0x1d6418481f90d81 0xe9c18441f98302) (w 0x7e43ac81810b46 0x41c08285928303 0x37c085410587d2 0x13419a41f98bae)) (q (w 0xeec27589010f86 0x131c48581d68613 0x134c1c484f6866b 0x12f40d6c1ad09a2) (w 0xad615a8958874f 0x1492200c6590955 0x14f424544178776 0x2d612e80b4887f))) (q (q (w 0x3ac1a085d70841 0x170c20f40eb8d12 0x1600283e88917 0x5a409d813108ed) (w 0x6f4513447780fa 0x194c33b83cb13e2 0x6041c083b10b5a 0x11dc34444c78ea2)) (q (w 0x24402f809700aa 0xaf2048c3810b96 0x1f24180805b0a96 0x1d443a581810aee) (w 0xf341ba83a308e2 0x6042bb83810762 0x1ccc26386f6812f 0x12c04b806b0122))))) (q (q (q (q (w 0x12048c1810aee 0x1a2438684330bae 0x242002c05500be 0x172c002874f09d6) (w 0x1603587330e96 0x1d40a3807d02d1 0x12bc258409182fe 0x191425540978ea2)) (q (w 0x1bda0a3c45f0e6e 0x52c247808f0122 0x48408f83cd0e9e 0xa9436084410866) (w 0x12ac32c861105ce 0x11d422683750702 0x16741688557028e 0x15dc1d885cb0896))) (q (q (w 0x156404b84a10302 0x10cc08086c28123 0x4860858124823f 0x25c250813f08e1) (w 0xe0404881810aee 0xf8420e40918d82 0xb6c0b6413f8852 0xa940a58077011e)) (q (w 0x201c23f868d0afe 0xfd400e80b70fda 0x193c40187bf07e6 0x84c37b81750956) (w 0x50422f874d07ae 0x154c2e5870d0e8e 0xd141e7844d088a 0xec40c089a70796)))) (q (q (q (w 0x23e04b84a10702 0x11d4360845d1285 0x15dc1c089a7011e 0x2440c080970942) (w 0xc642a58868811f 0x23f2048c437130e 0x2443a9850109ce 0x15dc44380db0e66)) (q (w 0x1a9c36082490302 0x11c42e483b1078a 0x12841c0808f06ea 0x2460c08577012e) (w 0x10ec06d80050241 0x2441e886c102fe 0x23c1ba84710b92 0x15dc1c080970942))) (q (q (w 0x4fc23840058302 0xf2c4698375011f 0xe7c04740918702 0x1d3a047c38106ea) (w 0x15dc2e580050122 0x24604b84a10302 0x1124048842f10c9 0x143a7808f134e)) (q (w 0x6042bb80970942 0xbc2002c5cb0702 0xc0c1f9408f803a 0x25e02a82c28123) (w 0x3aa09fc0df0d09 0x265c06f80db019e 0xf8421581f90916 0x3ae1ca855681bf))))))))) (q (q (q (q (q (q (q (q (w 0xb62069c0e501a5 0x1efc2df40e588be 0x149433981478f72 0xc9a0fcc50109ca) (w 0x1b1a15ec0270716 0xb663a586e301b2 0xbc63a2828f0da9 0x89614b82070449)) (q (w 0x79a14bc3c905fd 0x12c0e7873b051e 0xba0e7c1970372 0x77c007430381c6) (w 0x38c00a41df8a32 0xcc36540d181a2 0xcc39e43758d92 0x4c26743cb8e76))) (q (q (w 0x1e5408b86e6879b 0x26c21e7c7810e9e 0x12f400983cd1352 0xe3c1c589608027) (w 0xc5450a8960871f 0x10a625e85490676 0xd8a215c4190369 0x1442224c2fb05f2)) (q (w 0x4cc0b6445d81fe 0x47e24a811e88eb 0xf7a069c0e701a5 0x154c16e43df8aa6) (w 0xde6183837885bb 0x1032171c0c505c5 0x13a42d2440b8816 0x26c1138088881b)))) (q (q (q (w 0x13fc2c040898146 0x1efc18089fd06e6 0x8340a942278566 0xa6a012c0250536) (w 0x23a23bc1891282 0x23e1f983f510e6 0x122e50381770d71 0x12f450681ab12f9)) (q (w 0x125614585bc8357 0x95410084090f55 0x743f685b70566 0x3e4078880307e6) (w 0x129449188070c9e 0x834017401d87ae 0xe041bf829b02a6 0x8061c6886881e3))) (q (q (w 0xb02106c4bd080a 0x54c0a5831b062e 0x38e07180750606 0x135214bc079052d) (w 0x48a181c49702e6 0x5ac0988065051e 0x79c10281e8862f 0x10403281cb05e2)) (q (w 0x35c334808503f6 0x1cc40b78131062e 0x2632032c16b0266 0x2ac36a408589d2) (w 0x91c0ec40ab8b4e 0x7a6427879483cf 0x2682033c0670ba5 0x14fc4244205886a))))) (q (q (q (q (w 0x4c433442479086 0x180c30881cc862f 0x19c18b816a839b 0xcac377431782e6) (w 0x16443ac8255062e 0x3b422089750126 0x154c1eb84150daa 0x10641c780f08657)) (q (w 0xe4c078c5cd063a 0x157418b810d0226 0xc5e22081730126 0x25d448f859110fd) (w 0x137c02086d50882 0x259c2a4833b095a 0x12f40de80ab0f3a 0x1bbc1a7875886ff))) (q (q (w 0x1b5422083170126 0xcb419586411006 0xf5c203837f121a 0x2ac3ce8967097a) (w 0xcae4ba86d4862f 0x1e744b383170b22 0xcaa18bc77f0156 0x259c3bf83170b1e)) (q (w 0xe218bc0ab0f3a 0x1c14055879d048a 0x22743a284eb062e 0xd14193432b8e8a) (w 0x55c48683170006 0xfbc45e87b3065a 0x14921a7c4bd0aa6 0x19dc1fb88470fba)))) (q (q (q (w 0xd3c32086431006 0x13fc1c48489088a 0x26c426885150602 0x1e8c0de8967097a) (w 0x1dcc3d28197033a 0x9541eb83330656 0xd3e055879d0e8a 0x156c1dd82030a51)) (q (w 0xfcc1b481d30622 0x145414a85690472 0x1e8c0c389670a86 0x185c40187730f4a) (w 0x31405e85b309b2 0x19dc133826b108e 0x190432185e311da 0xcac3b987a50c8e))) (q (q (w 0x9541eb83330aa6 0xd3c055879d0e8a 0x1dcc3d284d8830f 0x91413e83ea8407) (w 0x80c3fc883d0c12 0x99c0ae82a68473 0x16dc11c85db107a 0x9543b987a5018a)) (q (w 0x12c03681e68473 0x17d42208363122e 0x210c13583010d3e 0x79e12a84bf0472) (w 0x14541dd86511355 0x79c3d18967062e 0x1ecc1ef832d02ae 0x1b541a78187117a)))))) (q (q (q (q (q (w 0x2ac3ce83d70666 0x9542a9832b0e8a 0x4d415e814a82af 0xdf40b9848910d2) (w 0x211c061836b0dde 0x99c13582a5016e 0x61e1f787730f4a 0x102c04882b50829)) (q (w 0x17dc3de87bb10a2 0x79e2a983d70bde 0xc135c3431219 0x26c42688389064e) (w 0x1b540f38187032e 0xc5c1a2826505c6 0x1dcc3d281bd097a 0x1d141eb83ef080e))) (q (q (w 0x1c1423e847f04aa 0x61e055879d0902 0xb7411c88830445 0x176440187bd0f76) (w 0x31405e82030bb6 0x154c1eb89cd1272 0x61c3d1819d04aa 0xd20f3c74502ae)) (q (w 0xc3c18685b905e6 0x154c1eb88471086 0xc444189ef04aa 0x17dc41e87bb10a2) (w 0x1e8c0ce81e70bde 0x55c23f847d030e 0x1e741eb87730f4a 0x154c19587450156)))) (q (q (q (w 0x227c3bf40358eb2 0x1e8c36a828d128a 0xd4055879d07ae 0xeac0d880cc82af) (w 0x1d141228956830f 0x55c4b385150656 0xa344a2877f0776 0x1b54055879d006a)) (q (w 0x15c424b859c806b 0xd43d2801682af 0xaf40d3829a83cf 0x12f423b896109a2) (w 0x1e740b983a4834f 0x19438242038156 0xa6c12a8115021e 0x25841c7850f071a))) (q (q (w 0xa7c180834910d2 0x15742c8858f0406 0x13943d18967097a 0xbc413083d70efe) (w 0x1e7404686ef0396 0x79c01a80f50156 0xd436a88870daa 0x1bbc1ac870480cb)) (q (w 0x1e741eb817f02f2 0xac1ee408d8156 0x2343b183470bce 0x1ac220836506ce) (w 0xf041dd86b50efe 0x2ac3ce80650762 0xd40e582f10daa 0x12f40d681aa8057))))) (q (q (q (q (w 0x1963bf84e50f46 0xeac06881a500b9 0x251436a405d847e 0xfbc3d2806900ca) (w 0xd401581810516 0xd630882a88057 0x19a2032c3390861 0x1e72046c10301fa)) (q (w 0xcb427140ab8156 0x152c1f184150912 0x18444cd40f587aa 0x1343088236821f) (w 0x69625587c90cb2 0x1aec3c5802b03d1 0x24cc0cf82f483cf 0x23da0cfc4e90a7a))) (q (q (w 0x1d320f4c4a508fa 0x42c43c4203840a 0x206c0a08291104a 0x15c069410b8e9a) (w 0x246a02bc21f0626 0xc0419a42378676 0xd7c25c81b90096 0xcdc4bd84e106ca)) (q (w 0xd6c22f89a70a32 0x1a9c02b823701a6 0xeec1e0874b0fca 0x60428084e70762) (w 0x109c3a740578e9a 0x34e253847b0902 0x1bdc08589550d4d 0x1d340e5843701a6)))) (q (q (q (w 0x914297867b1016 0x14bc33d880b1192 0x80c3a885c700ae 0x9140c0850109ce) (w 0x14bc158867280af 0x34e0c0850109ce 0x1d44085c9a30d81 0x9143a580d30776)) (q (w 0x21440a7822c81a7 0xf5c32e83f30c82 0x1d3c196830101da 0x1941b28367135a) (w 0x171c353856f046e 0x268c22087510782 0x139c38683b10d82 0x34c1a281810a02))) (q (q (w 0x23f43a8406580ae 0x140427382451346 0xa442af414f8302 0x12ac3a881cb0b4e) (w 0x914297867b1016 0x10f40c0850109ce 0x202c0a784ab0ea2 0x34c032852f0cf6)) (q (w 0x1404273824500ae 0xc8420240578302 0x157414786c080cb 0x196430888ce81a7) (w 0x1d440698733094a 0x126c37b82d70216 0x34c2b9414f88f6 0x8b602b87528407))))))) (q (q (q (q (q (q (w 0x80e06987330406 0x8de069822d0e65 0x3c3ad838b0135 0x5fc001833f0086) (w 0x12c1d886a7135a 0x1c341a8834d0c36 0x1894275832d0e66 0x34c39983f30c72)) (q (w 0x42c3a882030e96 0x15dc2ab853b0d86 0x108c11b855d0302 0x1d340a7841f07aa) (w 0x43c32c400f81be 0xef437b84ab05ae 0x26b409286a702e6 0x1d6c01080290006))) (q (q (w 0x8dc007830109a6 0x152c2ae85570a76 0x15dc386841f0846 0x53c06987330302) (w 0x42c3a882030e96 0x804267400f8d82 0x944d8409b897a 0x444069809b004b)) (q (w 0x155c29d800f021a 0x157436081810aee 0x1f2c1ff814c8137 0x25b414c825e821f) (w 0x11c4226844b0296 0x11c43e5410f821e 0xaf4191810f07ce 0x444086853b0136)))) (q (q (q (w 0x6042bb855d0aae 0x175c06f82030216 0x1b04007810101fa 0x3e0698733045a) (w 0xd9c0028887017d 0x26e11686c10632 0x1b0404d88870e65 0x221c360409b8096)) (q (w 0xd8c1d882e0817f 0x3c3a783d706ca 0x1a22069c10b0ea2 0x49403380cb0676) (w 0x18cc3dd841501da 0xcb40b9855307ae 0xd9c002802481bf 0xfcc1fa8301016e))) (q (q (w 0x15dc0b980d301be 0xf5c36082130dee 0x42c3a8800f0e9e 0x155c29d80058302) (w 0x6042bb87530aba 0x26c05f874d0d82 0x2fc39980570096 0xd2c0638414804b)) (q (w 0x200c3dd83f30faa 0x145411d86730ce2 0x15742ab8967072a 0x13402b82450ea6) (w 0xf5c2a986c1009e 0x3c3a780250e96 0x26e0c0810b0ea2 0x1b0404d88170ab9))))) (q (q (q (q (w 0x2fe2ef87328137 0x1b02063c2b90e51 0xae431a40bf817e 0x20940bf812081a7) (w 0x91435380d30dbe 0x1d341dd80bf00a2 0x12c012874b0136 0x1b0408587510302)) (q (w 0xfc2a4890c804b 0x76447a87c2807f 0x19f433a85e30a9e 0x12f44b385150476) (w 0x94085875109d6 0x205c02b8753048a 0x44c18140258d82 0x269c01c80050dee))) (q (q (w 0x1d3c18c83150e9a 0x1644122828f001e 0x155c3a889670a32 0x1b0440b80570ea6) (w 0xe0c21540058216 0x26c44b088690422 0x15dc25e8005001f 0x15c3a9828f0302)) (q (w 0x943a586c1102e 0x1572002c55d0dbe 0x42c3a8800501d6 0x255a002c1810d82) (w 0x13ac3a989670a2a 0x1d2c1dd8057048a 0x22f2012c10b0ea2 0x200c3dd83f30692)))) (q (q (q (w 0xf5c251864f0c9a 0x2cc058855080af 0xeb404389b68137 0x26c0b5817102f2) (w 0x162410986f700fa 0x259c0d6858f0b22 0x13943a981bd097a 0x1ccc40b855900d2)) (q (w 0x1d3c3a683d7004a 0x15dc3aa84330876 0x140c0810b0ea2 0x1b02012c6c10e96) (w 0x1600280250882 0x472012c5150475 0x3cc064406981ae 0x231c47c801b01de))) (q (q (w 0x1f616b8255084a 0x25e443c883713c1 0x2c606d81550872 0x81c03d828d0535) (w 0x4cc0af80990496 0x1e3c03a8287029a 0x4b441b810113c2 0x36c0aa8727024a)) (q (w 0x2c6058843b02e6 0x2ce0aa80ff13c1 0x5bc09a849d0e5d 0x1e405981751042) (w 0x32639382da817f 0x14741198095075d 0x2c2022c047008a 0x2fc367404780aa)))))) (q (q (q (q (q (w 0x32c05a409580ea 0x1cbc0fd8631089e 0x20c040807f02c2 0x2cc03c80770e4e) (w 0x25205ac0750d9e 0x25603b80b50192 0x4e412e81490545 0x1cbc0fd86310aea)) (q (w 0x1c9c041808100fe 0x25403a807900ee 0x1cbc0228630816b 0x5bc09a813103f6) (w 0x1c9c05a816d08ea 0x1d403c807702ea 0x1c9c03b82db012a 0x25606586ce808b))) (q (q (w 0x9141dd880f0325 0xf5c13285b312b2 0x2d612a876b0f3e 0x2d43c7843307d1) (w 0x1df43a085b5018a 0x28c367806d00d6 0xdf423583810f0a 0xd743cb80a50e4e)) (q (w 0x23b40e687f8817f 0xf5c05a80910c7a 0x2d62da80c50aa6 0x21e2064c28f1385) (w 0x1d0405a877d0882 0x1b3c08f878f0192 0x2fc39784570f0a 0xd7400287a30f2e)))) (q (q (q (w 0xa9415f82250596 0x59404a814b029a 0x5d439380830102 0xb4409880a5008a) (w 0xe041d0872e814b 0x5341128447013e 0x5a404a87270296 0x4c40228175014a)) (q (w 0x2d605986ce814b 0x154c00e40a5814a 0x1e5c0a0876b0f3e 0x2fc24d878e817f) (w 0x1cbc235878508f6 0x20c0b5844706ba 0x59c04082cb0f46 0x2fe39381750262))) (q (q (w 0x2d405f80950299 0x294098804502ea 0x29404a814a814b 0x25602281750262) (w 0x154c07b85390b3d 0x1bf437284810b1a 0x2d607d8014814b 0xae3ca802b0f15)) (q (w 0x1b5205fc4930d85 0xc7c28940c983ce 0x6d425e89b109a2 0x9c413781528197) (w 0x144c1c683891362 0x1efc04740df8312 0x11f423f85051006 0x21ec406836f0c12))))) (q (q (q (q (w 0x1c2047c3d7048a 0x10a40a881fb026e 0x21a40c481b1071a 0x2dc18089611362) (w 0x1a1c1eb87d507e6 0x2582038c2bf097a 0xfec18c8271041a 0x1fcc49340eb8aba)) (q (w 0x6cc4c140ef8326 0x21a4289832709a2 0x7bc0e3834306da 0x12f416f84dd09b6) (w 0xc0441181e08217 0x283412881aa821f 0x374176411d897a 0x20a4192815a81bb))) (q (q (w 0x1b4a090c4bd0316 0x10bc4c441318026 0x4de24b84d48267 0x166209cc3230011) (w 0x15d41d441498012 0x53e0e185ae829b 0x54628084e503e1 0x5420afc8090f89)) (q (w 0x98c314416187ae 0x1f120b2c0510c36 0xdd20b4c56508fa 0xcc373416d8a82) (w 0xc1c21f41818dca 0x16f436382a102a2 0x127a0c5c6cf0a02 0x14f412341c78902)))) (q (q (q (w 0xeec06941cd89de 0x1efc2d841e1848a 0x204a0f7c5010f72 0x1340cf41f18a96) (w 0x13a431285e506aa 0x1840f2419f860e 0x13a40ce81cc80c3 0x11bc3c441cd860e)) (q (w 0x12cc4b841e588c2 0x80e122823c8403 0x692103c3270e69 0x227c3e483db009e) (w 0x16ea0d2c3bb015a 0x6ac50684790046 0x13f2011c4bd10aa 0x6ae46884e10452))) (q (q (w 0xbf2106c2550255 0x896092806900aa 0x1682116c50111e5 0x8041944233911e) (w 0x242598064846f 0x146424e823280cb 0x8e62a68a2a8467 0xa2c073823f04ea)) (q (w 0x11cc326895c847b 0x14042728416848f 0x472128c7850fd2 0x85208ec4bd035a) (w 0x160c0f642158492 0xb5416982410036 0xb9c176826904ce 0x193430888ed0f76)))))))) (q (q (q (q (q (q (w 0x154c05684a90cb2 0x104212ec3bb04aa 0x275a131c0f90662 0x9042bf88750a0a) (w 0x11f423f82b3015a 0xacc282895a84cb 0x9bc2f6850c84df 0x1844056847f08fa)) (q (w 0x1c3c266426f8566 0x9d6159861105ce 0x8d4120806f055d 0xbb436382d505a6) (w 0x154c056825d05ce 0x65c30186110da2 0x23b413482670036 0x9bc10a869b04aa))) (q (q (w 0xd9210ac2b30da2 0x1114037836701aa 0x1f743f486c70d36 0x8541d883bb0782) (w 0x1b2436880ad04ea 0xc6443686ce81ab 0x1b1c34d806f06ce 0xec41dd83c10fd2)) (q (w 0xafc11e406f8d92 0x283436780c70d6e 0x3542004215800e 0xa942bf42758776) (w 0x140406386b7047a 0x187a11ec9670d9e 0x31c2bf86cf09fe 0x8fc0e286b7054a)))) (q (q (q (w 0x8f428d821507fa 0x143e0828b0fc6 0x1b2436383bb04ea 0x1a5c03784aa838b) (w 0x1415980d50cb2 0x1b240e284370fc6 0x1b340fb86cb00df 0x356364855d086a)) (q (w 0x156406a85a30191 0x7d406a86d48193 0x1b240fb86cb0192 0x35617b86ca8193) (w 0x16a20e2c6c903ea 0xacc03e82e70a62 0x41624d810480fb 0x41435c82d700f9))) (q (q (w 0xf844cc86b70402 0x3b405f407d8d92 0x14c405b881f111a 0x95416b88a5118e) (w 0x5041f082b30942 0x1a6c11a8060817f 0x1a5c308888105da 0x124367850113fa)) (q (w 0x41420e8459005a 0x1f405f86b90936 0x1c365888b07c2 0x71417882b30d92) (w 0x72c1458005051e 0x72c0e282f100de 0x1b32016c28f0516 0xa3c364802d040a))))) (q (q (q (q (w 0x9a413184f8805b 0x19c4476826f0f76 0x7e4128830b0cfa 0x18601685588093) (w 0x102407c801b0b6d 0x95c13382690342 0x180c476866d050a 0x1be2a98255015a)) (q (w 0xc2c1ef82630b65 0x864120826503da 0x94429782ad0b7e 0x191c332867d0d2e) (w 0x1e1428084e500de 0xeec3c382b3015a 0x5e4043406f8fd2 0x219c04d817102d6))) (q (q (w 0x6f42c785910b12 0x1bc25e8967035a 0x1bf421982610372 0x1fa42bb83bb048e) (w 0x1842d387831116 0x1f601680c910ee 0x10c043c09b02e1 0x163c2c8858910ce)) (q (w 0x259c0d6822b1056 0x10cc2d38783097a 0x10e43b86fd0882 0x163c2c880ff0995) (w 0x10cc49f84df1056 0x95402440bf8882 0xeec2a987870566 0x1263f48785018e)))) (q (q (q (w 0xeec159826f04b9 0xd4c0e784c8838b 0xcb40e286290cca 0x12e4024851509c2) (w 0x13943728173017e 0x1e140378501018e 0x91c37e807d0086 0x98444587e90776)) (q (w 0x169c3c185770f0e 0xb4064887700c2 0x1612021c02d0aba 0xd4c297804b046a) (w 0x65c0f786210ce6 0x188c19689930b56 0x28ac0e1814f0a9a 0x31c41286e5047e))) (q (q (w 0x1e0c1dd850109ca 0xb43c28005053a 0x1436487e30fd2 0x15dc016811d0086) (w 0x10e02180050fc6 0x10c024c8770191 0xb40244043805a 0x1b2429a878a805b)) (q (w 0x207a016c043005a 0x274380804381ee 0x954159863f0dd2 0x1dec3f787e3000a) (w 0x154c366850109ca 0x1e64016801707ae 0x121c19888988093 0x4a408a82cd090a)))))) (q (q (q (q (w 0x2d2030c255015a 0x1c040bd816b01fe 0x954159811700c2 0x1624002837d0136) (w 0x1fbc2cc85910b1e 0x6b42bc811d110e 0x1243cb84bd0aba 0xa3c3cc802d07de)) (q (w 0x15dc3c683b30d9a 0x1863fe89fc8093 0x1b4400b84e50989 0x1be01685a7077e) (w 0x1ada03ec8850d95 0x1bc03e409d910a 0x16d4016406f8092 0x52205ac0050566))) (q (q (w 0x122a05fc45b08ca 0x2dc05f81a70086 0xe1408b809d016a 0xefc36784bd037a) (w 0x1bc03e85530b4e 0xfbc00282550566 0x1be0248577005a 0x1b4436584130d9d)) (q (w 0xa2c14e811d0fde 0xb41f7806f0fc6 0x1e32024c0490aee 0x2ac0198375110a) (w 0x12601683ef0092 0x1df42ea895900ad 0x208c1b982270346 0xacc2da80c5015a)))) (w 0xdf 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1769950938648330244),(2,1474612),(3,163),(4,119860593524869),(6,14647097636781151133702),(7,5111734264970492357998291342131353),(8,4058752123908561289264),(9,567042432309113992829350510724),(10,9798992004),(11,761166618121920597),(12,10920940892388331790341),(14,2535593386345843464262454820225052),(15,846777897163235461),(17,8449577176240515096745),(18,13577880051892384825385),(21,138552828133500),(22,1384532),(24,1030001779834429645858621652999),(25,16979255381),(26,130870131088394087104528413),(27,6789217066326523355289),(28,436896998315393055),(29,7969822190145161560199),(30,124259243991208),(31,8338892204900095426697),(33,531472588812468255),(34,8412431456273702166628),(35,4624934147631033090224635966972004),(36,14362681440),(41,13540234418072678612996),(43,31737881856620514922594377),(44,15368822853),(45,15973761121),(46,497707513058930217389110059165),(48,169882935984181),(50,65894427121817113412665477),(51,65289410570969868984828037),(52,65287897924442826694860933),(55,312054715741104605014521422663207999392515776758251560),(56,56497301555116338013003505878065406037),(61,9335079439123485098071),(66,89464237222577361335427080),(67,41542959242559109102093277577377661070),(68,515045321926098099812703469702),(70,9298127371192272715900),(71,309515236545895644655459467305),(72,1531270608053706825),(73,14496997529),(74,68914638489795267929342052),(75,62870046294220767264604295),(77,9224389968032534266011),(82,524934334982823168692584087605),(84,1914090321751908369),(85,16912449632),(86,67),(87,92369580335134),(88,4624934147631033090224635966980196),(89,8412431454075081490532),(92,9482761462708102701152),(93,257520847316015657863791017992),(96,6510067729),(99,563005485268672541),(101,76170776203873085201645700),(102,55617266207344130883035289),(104,99516339626118),(105,563003285104361501),(106,139102516346966),(110,495455338007855152),(111,623993417104085876535144480925),(113,343041848317417799314224559366078448337029),(114,66196547657539709675143308),(116,62870489056614781230874760),(117,9298190456225833492661),(119,4612235516959716188208),(120,188589707405938513214225288527020807262383840911491205),(122,56829608514451508887160503119582519318),(130,972895727884951684),(132,118207298977924),(133,76171108317342700393791656),(135,7268580168327003504700),(140,125909249663140),(141,137452846440607),(142,76170776221905076702585001),(143,120410952949913),(144,1135033014676004997),(149,454892702778335261),(152,567042432309113979084649726084),(153,118210990473352),(155,8080529676185585819798),(156,1031444175261311109),(158,549711270910478348705445650567),(159,7969952822022145908869),(163,126035128867289459990233148),(164,623990999141914818666953277640),(166,1031445825401086130),(167,13288988841),(168,563005484463439945),(171,140752186753183),(172,1843415),(173,125908914118852),(174,531480284924076073),(175,37782916796577929713303622),(176,563005484597682249),(177,4381498177065304712005090233475088),(178,2109610781212800291742022782590993),(180,563009333559517271),(182,139103322144920),(189,725163659088871452),(190,9445746394416664535185),(192,1139528367697264668),(194,9482761462708236943513),(195,567032155258911508934968975513),(196,16913375373),(197,68916704646731460774789205),(198,54710129053215347442876561),(199,4612140935322375200841),(200,309517654655852341341196681236),(201,1441220604396478512),(202,16980287689),(207,70617772839747929048583966434475450409),(208,1387164214124494893),(210,2150192940044204420501379033145373),(211,41875327083781783962512272957468024980),(213,7305761935235260678278),(215,8818561598410118725766),(218,810742502202318980),(219,1026915284316102788),(222,1876175),(224,139103523274924),(227,3579060203603435528223),(228,563005482785480745),(230,3726625148993387438100),(232,15906668685),(234,31435797858561011438977065),(237,5132016674573996467982646822371460),(238,4612181471567781953604),(239,8818561597860631429255),(240,563003284634542109),(241,828758550046343313),(242,9335047913376740253780),(243,138550613057660),(244,15054128489496455077954),(248,1022435877098954902),(253,102266259734690),(255,1540340480276619349),(257,1657393389731881001),(258,1843413),(259,567044850123850723992247009412),(262,55528894308381),(263,8707894651362471116941),(265,53332153090079),(269,1396180759026720783),(270,201218077605927),(271,7969952819276588228756),(272,125732343802867218601263118),(273,6937351633570501068157775008382980),(274,35893435875760034625076810092987433105),(277,15369552038),(278,1878069771070382148),(279,1914089222240337961),(280,3468379744108309430294),(281,13893091487),(283,564565947767651439914572292244),(284,1466543),(285,13577299087540454031401),(291,53332153073695),(293,837766848812695697),(294,11275468849),(301,15385147564608570695753),(303,102266662445202),(309,8338892204900095426694),(310,846777897163399315),(313,16980304073),(319,815249950523097250),(324,6936791021115223023769),(329,37782953658532082238308398),(331,61964864567030738534408327),(336,114852565035854140124340297),(339,1819512527668027438),(349,170430141210655),(350,116561655931021),(351,851279847053607069),(352,9298167940976408625307),(353,62870046294216368882516103),(355,1139514621721690274),(357,1139514621251829917),(359,828755249295843365),(364,900801843922632732),(365,105014904504479),(369,25692699261630871540932613),(375,170430141284371),(376,138550881255464),(378,32039670540121858879045636),(380,887298196832829572),(381,896305396087570564),(383,62871558931741709610090631),(385,8080529675635695755414),(388,54504960142805548793609596094745444393),(403,954875284611965060),(404,68916741670855888258367620),(407,274854728465636479335886438444),(432,986407079945732244),(439,68726724984873),(441,1878069768117198884),(442,139102583947416),(443,34088081997846),(444,15385052987366054633508),(445,30527664611779644701933609),(450,17181712585),(455,15369609357),(457,9297875169613139968124),(460,46734747541533),(461,208915598770227),(467,1135033012528160901),(469,6678505075586893078685),(470,131401304367238),(481,262473513614020486333089488900),(483,1657384043480358929),(485,1139528367697362984),(486,8707894651365021622478),(487,76170222797047273213313074),(488,123159329702032),(489,567041827846181653771925487748),(492,186923084324932),(500,8191327264454925795460),(501,1333121018595975206),(502,981902380739747986),(508,1540278906820042759),(509,125908377215140),(518,15680187379546696523784),(519,9445872513899808006341),(524,7969930299079092543621),(530,562984041838952484),(532,125907840344199),(548,65289410579971019784634500),(552,267426484283635801780595769380),(553,932355637073141905),(554,495449290224156713),(555,120410818732189),(558,55616491376532992417734791),(561,125357748199465),(563,4095654608808867905580),(564,1387164214594281513),(566,436893148346916881),(577,436889300056219665),(580,1135026966690889852),(582,1441220604396478505),(583,6510272543),(584,7674732831760427630725),(586,118210990350505),(598,124258102870167),(602,8117288054694178029629),(603,1842030525939138604),(605,118211258949768),(608,792313664997628419433094881326),(632,201218077605934),(633,1860051524471373874),(634,563014828768534550),(637,8080646798916378140820),(638,103915728519336),(641,7859249834636835233937),(644,8449626722434090123464),(649,138554371571884),(651,208915598860348),(657,7674552683927042113669),(666,16979927193),(672,16980386007),(676,15167725703),(679,3449161),(682,194069506990109),(685,262463237744544753136515039236),(688,16980361423),(689,828761847171096613),(694,51177813408810595619684113652467777542),(697,125908511432872),(700,1949925),(701,208915598770235),(709,279256165802983460),(716,76170776262437474691252356),(717,31435650401709158094372881),(730,562996686692458516),(731,1823994134176776196),(734,14430052536),(736,4612240021110173220910),(738,71946615422696261560994911438455848964),(743,3416349),(744,3514653),(751,14496899225),(753,3547433),(757,1842030525603495980),(761,16980222140),(764,1153060607727730850),(768,1531353631046672466),(769,3547447),(776,3547457),(777,1135017067729715261),(782,12064553466461813907462),(785,1022418282630906004),(789,3252585),(790,12101501001654193168401),(791,756685010740740136),(797,972891882211311751),(804,1157556511042060466),(810,119308286492712),(811,1657393389127671825),(815,97318457376933),(822,1396180759832076326),(827,3481969),(831,76473007717332334281031812),(832,981902380337037398),(833,83572682702980),(848,468427692459999240),(861,14295670937),(866,193520556646417),(873,119860593524888),(880,562996686222655517),(892,689133764974657566),(903,1024045),(904,1544799547535278102),(908,981897982156251301),(916,563005485268672572),(917,810742502202318983),(919,1026940575633997924),(939,1139536614974202029),(950,68726255124509),(951,8707894651362471190696),(952,68726255222825),(954,1878069771070382116),(973,1008926177124515936),(976,137453853073567),(984,6936804533563372576901),(986,14021056828202850025557),(987,563005484463366180),(989,3383639),(990,3383607),(991,3416445),(993,12101532540045925842952),(1002,186922815889428),(1003,972895731106177177),(1005,56826191963905616159858828),(1007,16980082797),(1009,14496997545),(1011,119307279958088),(1012,14563311688),(1013,122057536118943),(1015,14563409992),(1020,169328817643556),(1021,2072792),(1023,968373436358566035),(1025,3416405),(1029,3514721),(1034,3449173),(1041,1878069769795043388),(1042,689132662241525788),(1046,262470492037476332793191841836),(1048,972895731106496671),(1051,65287861030954679141466247),(1053,6198831172421740118044),(1054,3416373),(1055,29058629673),(1058,119307279974472),(1059,15089819494550180372486),(1062,125354527137901),(1063,14429888665),(1064,3514709),(1065,2072760),(1068,725165861937872926),(1071,62871559003799854209179781),(1076,1135033015347019972),(1080,208924121587772),(1081,25502392427),(1082,25502392379),(1084,65289410566464070132859025),(1085,21475328041),(1086,14564368470),(1093,14563328084),(1096,25568985148),(1097,31435797822528365793714184),(1098,14429790361),(1099,21475328017),(1101,27917778992),(1104,95668787273879),(1113,10957834409676634619940),(1114,3449129),(1116,16980476092),(1122,126039851594060299825225796),(1123,279256165802983444),(1136,1026930674592751688),(1137,999917328065151126),(1141,12101501001654193168392),(1142,3547445),(1144,68726255067165),(1147,15054128489496455102530),(1150,486445940870873136),(1151,141302211068070),(1153,141302546006116),(1155,1031448573240516772),(1156,972890232943943813),(1158,124258102870150),(1159,109960827248721),(1162,208915598770267),(1164,1139532215585317016),(1168,972891882211819653),(1172,1927609364018274324),(1173,515036557509085332374604054664),(1176,106397573658627413702680644),(1182,21542740048),(1183,1949922),(1185,14295695513),(1186,13490389145),(1194,59380608016401),(1195,495453140125614128),(1196,119687567288493311217205314),(1197,563009333559427132),(1199,15839568036),(1200,15839568068),(1202,415998331756530938785947517062),(1203,15973785697),(1205,1387155418031472669),(1206,137454323122354),(1207,68726255165481),(1210,17181515929),(1213,15168299209),(1215,118211795476633),(1221,140754468331679),(1223,17181352089),(1225,846776247694598292),(1228,118761685926095),(1230,549711271242537766876087525511),(1232,1843416),(1233,1843353),(1234,17181630665),(1237,1657385142991847465),(1238,4381493223491685054086858595696774),(1240,15369535652),(1242,1657385142991790097),(1245,1843384),(1257,175926021685289),(1270,68009641365157813406564492),(1272,1657384043480219689),(1278,208915598770229),(1283,810733705034899477),(1285,725166961448943632),(1288,8264848494286016135264),(1289,77380587633858429484122274),(1291,815235105438089244),(1294,33234432276462064907950048440422006856)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1511454 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x128c16a847f0525 0x1bc304864f0326 0x140428285210a3e 0x15fc00b85650a0e) (w 0x2b4439857d10ea 0x2562037c2b30396 0x2441fc8057001a 0xc044d8877d0776)) (q (w 0x5c1f981970986 0x1eec279881504ce 0x1a5c345869111da 0x95415985b500de) (w 0xb41eb8553015a 0x7ac12c824a801b 0x3ec00a81a904ee 0x1ac0bc818d08ba))) (q (q (w 0x1bc48784aa80df 0x1bc359407d8df6 0x1f40a886c50e06 0x205440587d5016e) (w 0x1be1eb86910d2a 0x170416a893d05d1 0x147c470805708fe 0x15f42bf80170a42)) (q (w 0x2b408e806f10e6 0x15dc147800707de 0x1401683d70426 0x1242ef8441001a) (w 0xdc11c828880af 0xfbc08e81510dd6 0xb41eb8577051e 0x1ec41368a1c806f)))) (q (q (q (w 0xb6437d861302e6 0x15c15282b9006e 0xa3c109800d000a 0x1242bb85df0882) (w 0x225a01bc02d07ae 0xacc36286590c22 0x5441d3878e80af 0x43c0ad406f8aee)) (q (w 0x1e3c25e8599034e 0x9541e7815100de 0x16d405b857707de 0x1be1dd80050566) (w 0x23b414282cf0ff1 0x15f441186970bfa 0x954299853907e2 0x48c076806f0b6a))) (q (q (w 0x15c357806b02fe 0xacc1e785b5016e 0xa3c1f7800504aa 0x78c06640578aee) (w 0x25540cb86e70d5e 0x140427287b7018e 0xa3c1f7811d0f1e 0x211402b88450aee)) (q (w 0x124003802d006e 0xaa01bc5df0882 0xb41f780370a6a 0x11ec196815e806f) (w 0x1b3c3f5814f0a02 0xa2c221811d00ba 0x84c35c80070fc6 0xdd436a84a107ae))))) (q (q (q (q (w 0x1b2c024802d07de 0x130c1f94057806e 0x1a44476881504ce 0xacc28089fd0d2e) (w 0x180c3dd822280bb 0x8c2035c6970d16 0x14142f58959037e 0x1ac43a89fd0a0e)) (q (w 0x19ac315800101f2 0x31402e84ed0cce 0x342da8345017a 0x15c00282550566) (w 0x1b4400b81cb015a 0xdd436a86cb07ae 0x12401683ef006e 0xee41da80348003))) (q (q (w 0x15fc0b4895b0d2e 0xa2c08e86cf0a02 0xae41cc80050fc6 0x1b541eb80010d6e) (w 0xdc36883750d96 0xb41f780ad0092 0xa2c272818a8003 0x125401186cf0d8e)) (q (w 0xb4000884f07de 0x3442986d4801b 0x36000884f0516 0x161c20d814f0595) (w 0x168c2b587fb0bf2 0x8e0ac8000802f 0x224201ac61105cd 0xde00680050566)))) (q (q (q (w 0xfcc18089611099 0x13fc29c80350c7a 0xacc01b89fd0afa 0xd6016800d000a) (w 0x140429c86010d9d 0x1a5c4fe857d09fe 0x1b3a01bc2b30c7a 0x12627f850112be)) (q (w 0x4cc34d80630209 0x130c36383c7085e 0x40168301060e 0xf6447b4057800e) (w 0x2b40d085eb00ae 0x1ae416982d50da2 0x19dc348881505ae 0x27f434a880b0d26))) (q (q (w 0x23b413381970092 0xacc01a8255006e 0x1401186cd005a 0x7f41e14023801a) (w 0x26c426883890a26 0x65c01186cf097a 0xb4c01b88ed04ce 0x16d4062803505aa)) (q (w 0x9540e585770566 0x1b440068005005a 0x1adc2aa84aa8047 0x246424c8560806b) (w 0x1b1c1dd8035002e 0x14003802d04e6 0x1b542a086cd001a 0x444a80010046)))))) (q (q (q (q (q (w 0x3608180148003 0x6cc13889ed0b31 0x12f44b084d1057a 0x5dc1d5850f002f) (w 0x8e2d383851376 0x5e00b850f01bd 0xbac34d80a90c19 0x1ae416b80170306)) (q (w 0x13ac00185990046 0x146c1c287ef035e 0x5644d089bb0a2a 0x1435b85790b4e) (w 0x1c15282b30572 0x91425e86cd040a 0x5e36a80010d7e 0x1efc41180590afd))) (q (q (w 0x814364889b0047 0x1b5400086bf048a 0x1b2a00bc6cd002e 0xe14363842d02c2) (w 0x5f435c402d8b4e 0x27c416b869b0762 0x182433982e50cae 0x1b1c183802d028e)) (q (w 0x140412285a7070a 0xb600086bf09ce 0x54201ac2d508cd 0x75c027804d05ea) (w 0x139c36884670376 0xedc1cb80010d7e 0x140427389f10bb6 0xadc15586730406)))) (q (q (q (w 0x1b2400b86cf005a 0x1afc12286d5040a 0x2682016c6cd0002 0xb6366802d0fde) (w 0x169c1c2825b0d8d 0x5c36784e7005a 0x1b2400086bf0daa 0x5b200bc6cd040a)) (q (w 0x5e3668017040a 0xb6019807b0df9 0x23b42e280bd04d1 0xb0c35889b50cfa) (w 0x9ac28a8509071e 0x42c0de8149007e 0x5ec4b78797097a 0x95417183990566))) (q (q (w 0x2ac1eb87010f32 0x13ac3c687830066 0x263c00240378e7e 0x11043f7843b006e) (w 0xb440ab85570866 0xb5c38082d305aa 0x15e00080171346 0x1e341eb81510f2d)) (q (w 0x267409e822a80b3 0xfb4324825900df 0x2c001859906e2 0x12f4085826b0b1e) (w 0x8cc2d180ab00b2 0x6ba02cc7830e02 0x1e5c2d080ff097a 0x5ec2b88497026e))))) (q (q (q (q (w 0xacc01b81c90dd2 0xf5c02c80050732 0x1fbc21d878d0f06 0x1cfc16884330882) (w 0xb5c38082d305aa 0x268c02b85a30156 0x5aa01bc001002e 0x20dc07f80db0136)) (q (w 0xeb201fc03f04d6 0x4140b7800300d2 0xf4c04d40598202 0x1122033c06702d6) (w 0x19c08980fb01e2 0x12f401f855d1422 0x3fc181879a80cf 0x16401f80670852))) (q (q (w 0x2e42c7858910b2 0x12f42ae81bd0af2 0x98415981c90f2e 0x168c05587010e7e) (w 0xfc0498004807f 0x268c16b8057006e 0x5c003800105a2 0x25bc3fd80aa806f)) (q (w 0xa34002873f0f2e 0x13ac29340578aba 0x15cc268877b09fe 0xaec133878d032e) (w 0x18343de883d0cee 0x64c15986070c12 0x14542c880ab007e 0x12f42ab85790ff6)))) (q (q (q (w 0xa34002825500ae 0xfe39f82450aba 0x15e2808307028d 0x182402b80230f2d) (w 0x2ac39f84eb13a6 0x8e3c687830066 0xa040ec804f0ab5 0x182c3de88b505de)) (q (w 0xbac2a980ad0c0e 0x91415b82ab09d6 0x9ec4c9819704a6 0x14374828d01b2) (w 0x8c15282b30572 0x1e343c180330156 0xfc21987ef0876 0x1e6401b8017000e))) (q (q (w 0x1baa011c0010e7e 0xfa201bc78512d6 0x29c2ad400d801a 0x14c42b3866d0506) (w 0x8a01fc255015a 0x3a00bc0171346 0xc64007c4bd0126 0x13e0f9825e8047)) (q (w 0x9ac049850f0e55 0x6f44b089b110d2 0x213c0024057897a 0x3407e83e880cf) (w 0x28c287876e801b 0x6c4483406981d2 0x152c089842080fb 0x10cc01e83390976))))))) (q (q (q (q (q (q (w 0x27606181cc8123 0xa841ce819f0d25 0xc1c0c7815103ba 0x2a61dd84eb0a02) (w 0xe44026861d0611 0x281c31089190f86 0x9840ce81cd06f2 0xc1c35f84eb015a)) (q (w 0xd1404787e88157 0xacc25f86cb0d7e 0x413082910aba 0x115c09840b5802e) (w 0xc06986b90d6e 0x110c13583bb038e 0x157428c80b50d8e 0x128413082b30522))) (q (q (w 0x435f82450d96 0x2d600b8967097a 0x143c19384570da5 0xeac0d889b109a2) (w 0x1adc35c85190a36 0xeec00180d3048e 0x1b2c00386c7035e 0x12f400086bf048a)) (q (w 0x2d4002801712ce 0x2fe21b80ea8173 0xb540dd821b0441 0xe6c1dc83b5105a) (w 0x1242bd852b122a 0x6c430186770d2a 0x18e4401885103fa 0x2b403883ab0c7a)))) (q (q (q (w 0x1ae428a85530da2 0x15dc05f86c90072 0x435f8245000e 0x1c600b89670a36) (w 0x1c435b82b9011d 0x2e41a280bf0d92 0x5c25f80b5000a 0x1b2c00086bf0aee)) (q (w 0x9e40cb845080e3 0x13842a684b90372 0x2d619b897b0a32 0x1dc205cc3e309f5) (w 0x1b4c05a80bf854a 0x1fa4073821f0172 0x140427382450d92 0x2d61a2896f000a))) (q (q (w 0x8ba061c33708a5 0x1f5417f86390762 0x1dc0a580b7142e 0x125c3d083ab057e) (w 0x5040038571026a 0x24ac071407782ea 0x1f6c341806310be 0x7fc0d540c982ea)) (q (w 0x1eec0db862308f6 0x16c2a285a1013e 0x146c040868b00c6 0xafc2bf82db01d2) (w 0x34406482a5058a 0x1b4c03c82970792 0x1a6c0ba80c300ee 0x2d401c89550d72))))) (q (q (q (q (w 0x5c2bb80070942 0x1428084e7048a 0x435f86cf12de 0x18e47886b680b7) (w 0x435f86cf00b6 0x7a415b84b680b7 0x914056877105d6 0x18443df880b0af6)) (q (w 0x27c433e86730cf6 0x140402d86c70776 0x5c03886cf09ce 0x1b2c00086bf0da2) (w 0x1c60bc809680b7 0xb0203bc0950029 0x54c0a5802f070e 0x28c04084fd0cbe))) (q (q (w 0x1dc06b805f0a46 0x23a017c07102f2 0x1bac15c80d30776 0x1d043c28245005e) (w 0x1dba017c5770942 0x24c05180e90416 0x259c0d7844100da 0x1e600b8001097a)) (q (w 0x5e400b8001005e 0x492017c05b00e2 0xc6c05982f9019e 0x10ec0bc850300da) (w 0x148c041806480db 0x1bac06d80770172 0x1df412283bb01a6 0x5c000874100da)))) (q (q (q (w 0x1e4036c43b000e 0x16c0bc8071005e 0x24c0c4820e805f 0x93a038c4bd0882) (w 0x1fc05082290412 0x259c03881af0a92 0x5e400b8001097a 0x173c097814480e3)) (q (w 0xbb416d860902ce 0x15405082350412 0x1cc0bc80ff00fe 0x25140f0877c80ab) (w 0xf5c1cc8005051a 0xae402a806d0f0a 0x1c43a080450dd6 0x15dc0038001005e))) (q (q (w 0x77a017c05b002e 0x1aec065804f809e 0x12f400089b1064e 0x156005801712ce) (w 0x6c412f81df040d 0x259c25e800103e6 0x1662036c00b002e 0x1b40da828d1286)) (q (w 0x12f42bb800100aa 0x146c13f864880ab 0x15644a183ed00db 0x1c00081b5051a) (w 0xdc400b8967097a 0x165c2ca806e80e3 0x97c1e683ed12da 0x1c40f9850f0362)))))) (q (q (q (q (q (w 0x2c00b8967097a 0x15408c837106da 0x12f402d8001035e 0x18ea037c01712ce) (w 0x3ec0b840718a92 0x16242c8809b05f2 0x1c4d883fb0b1e 0x155c00b8967097a)) (q (w 0x5c2039c4410126 0x1c6409d84970b22 0x3ec1088961062a 0x1cc19b82fb036a) (w 0x24c038890d075a 0x403784410aae 0x259c25e805b000e 0xc7420c406f802e))) (q (q (w 0x1bc00181af0882 0x5c00084bd12ce 0x6bc49f406f80b6 0x304155832e80e3) (w 0x144241870f0d42 0x90c1de84eb12ae 0xacc1e0846c80e7 0x1d042208093000a)) (q (w 0x1df203cc0170002 0x1e7c359807900e6 0x4017806f0e82 0x11b2017c05b002e) (w 0x110404980050566 0x5c250808b07a2 0x1be00087410762 0x11c058805f00ed)))) (q (q (q (w 0xbac43a8034808f 0x196432786110f7e 0xf1423189570956 0x11ac387872f0722) (w 0xec406d80e5008e 0x11412281790f3e 0xd4149852a808b 0x19dc175887505aa)) (q (w 0x193c32986110f7e 0x12ac23f847d0cb2 0x1143c2801d0e1e 0xec42a980ad0dd6) (w 0x5c06982450f3e 0x91403786b30762 0x16c01780010e82 0x16440208086803b))) (q (q (w 0x2434256858f0b12 0x24c18c83570456 0x1424220800f0aae 0x7425e89670746) (w 0x5c2508001005e 0x2ba00ec05b0aee 0x184430182ed0576 0x182443d86f4805f)) (q (w 0x65c2c5837305ae 0x1a5c4fe84ff09a2 0x1412a82b3005e 0x16c00084410126) (w 0x65c3fc4035897a 0x13fc30484d1107a 0x934487852b05da 0xbe017867d0083))))) (q (q (q (q (w 0xf5c1cc848f0dad 0xbc034817f014a 0x400280130566 0xe3c1b889670a2a) (w 0x5c250836d0a12 0x1f40364013897a 0xa342ac894307da 0x152402a83710026)) (q (w 0xd40d7800b0006 0x12f402d80070002 0x91a009c01712ce 0x25143be802f8776) (w 0x3dc27a8005051a 0x74009870305ae 0x4e02d80170aa6 0x439e82d708a9))) (q (q (w 0x21143c789670a2a 0x7600b801300b6 0x146c06981870dcd 0x7437f82450776) (w 0x1c1468093108a 0x259c000873d00b6 0x7600b80130f1e 0x1de411d883f0cf9)) (q (w 0x5c3c789670a2a 0x91400e80050566 0xd600080130e7a 0x1be418186e10dcd) (w 0x1e0418a831d0d02 0x6f40118591001e 0x91401a84410aae 0x439e805b0aee)))) (q (q (q (w 0x1400b878f12ce 0x3e00986ff003a 0x134401f84ff01dd 0x65c0cd81990f7a) (w 0x123421288c70c0e 0xacc007824505ae 0x12f400e800504aa 0x4c39e87910f1e)) (q (w 0x222c2ae400f8002 0xa344a287790152 0x1cf43c8896f000a 0x3c02d80170002) (w 0x282c37680728027 0x9143b681730dc6 0x5405f801e803b 0x4b4093803b01f6))) (q (q (w 0x5c4b78005003a 0x3c02d89450026 0x1dd42b1857e802b 0x24fa00ec5010f7e) (w 0x14c10e401f8c46 0x74c0ec80310032 0x145400f81970322 0x19cc4f88527076a)) (q (w 0xf5c0b0801d0bb6 0x9140098553002e 0x3c4b780050a02 0x7c28d80cc8033) (w 0x1b943398775032e 0x1f9c1dd80c713e2 0x10ec00b80070032 0x25bc002850100b6)))))))) (q (q (q (q (q (q (q (w 0x5c2808955001e 0x12fc2318015001e 0x5602d8945001e 0x18bc02f89550d49) (w 0x4b4093803b01f6 0x31c39d883b0876 0x1ce4272850102c2 0x3c00b8001002a)) (q (w 0x16c4a281550026 0x1cec06d86dc802b 0x6639c8161018e 0x3843bb80c71049) (w 0x184c1b7401d800a 0x1406c801d02c2 0x15dc280801912de 0x5c0008945002a))) (q (q (w 0x56009800f00b6 0x2f4035895502c5 0x195439c80b7018a 0x5842da89fd00ba) (w 0x16c00b800107ae 0x140415982550026 0x27f200cc00f12de 0x92417686090f7e)) (q (w 0xd84004401d8566 0x3ec31789090636 0x1a94061887901fe 0xa340028001003a) (w 0x18413440098876 0x1ce200ec2b3016e 0x1cec00e80090e52 0x4280896f0032)))) (q (q (q (w 0xacc12a800f002e 0x16c00a828d000a 0x25bc02186f48013 0x562a982550566) (w 0x91401c89430eed 0xa344a2802f0e72 0x400b805b0026 0x139c1dd88fc8033)) (q (w 0x6437a86fb048a 0x54002828d128a 0x400b80130012 0x26007850100b6) (w 0x2421980070209 0x1243da89b0801f 0x8ec33987bf1006 0x1b1c12289670a2a))) (q (q (w 0x400485730d7e 0x238a009c0170d92 0x4240dc8341020e 0x4c0cb81b303a6) (w 0x13ac1dd84a308f6 0x19ec405867d0bc6 0x9144b385150476 0x242b986c7002e)) (q (w 0x412009c0010d7e 0x1c009887d0242 0x4e00484070aee 0xf419c854b1061) (w 0x560048001085e 0x100c33983010459 0x222c4f880e707c2 0x213c00440198d92))))) (q (q (q (q (w 0x140441e8036803b 0x243c17680dd0c12 0xacc0bc8173049a 0x50c43d86dc803f) (w 0x24a441e85d10c12 0x17c09280b704d2 0x1640b583ad025e 0x14542c8801f02de)) (q (w 0x5c0008007127e 0xc15982550202 0x1f5c2a5849b12fe 0x142ab80090866) (w 0x10200fc0090866 0x4942fa81790cee 0x65c014802104ce 0x259c09c85151362))) (q (q (w 0x152c211833d003e 0x5c00087d70936 0x24080811f0866 0x3c00282b304aa) (w 0x1bea007c015003a 0x15cc33b85150476 0x21ec381860d12ce 0x2400b82b312de)) (q (w 0x19c00086f5048a 0x18a007c009001e 0x101c28080a90032 0x6627583bb0da2) (w 0x1adc33e82b9107d 0x4c28a87ff1356 0x2400c86cf12ce 0x1b1c27580170776)))) (q (q (q (w 0x3c35f86b9002a 0x19dc01240138002 0x21ec367860d12ce 0x4c00282b312de) (w 0x1ae412280150d8e 0x5c000800f0d7e 0x15f401f856c801f 0x6c056870f13fa)) (q (w 0x1ef412a88c7084a 0x1efc438883d0c0e 0x15dc15982e70c12 0xb5c46380a701e6) (w 0x13d2009c2550566 0x18243df80130a2e 0xb5c00282b305ce 0x244278013801e))) (q (q (w 0x145422a86c6802b 0x1afc36789670ae6 0x5c16b80090002 0x107200dc009109e) (w 0x26940dc854b11fe 0xddc217803d0672 0x1afc00c82450d8e 0x24000801b003a)) (q (w 0x4c00b800f05ae 0x10bc0f8803c8037 0x1afc00c86c6803b 0x740098017109e) (w 0x4004801b01da 0x259c28a84548027 0x5435f86cf0d8e 0x6c076801d0026)))))) (q (q (q (q (q (w 0x3c16b80090002 0x1fec3d14009802e 0x222007c4330012 0x1d44d6817f0202) (w 0x25ac02586b50dde 0x23b42a788eb0c5a 0x1e2c33e8675065a 0xc090852d121a)) (q (w 0xeec275824504aa 0x14241788005001a 0x1fec28a858f0efe 0x6f42ae8557109e) (w 0x3c25e89670ae6 0x5c25080010866 0x13a006c009000e 0x1c4065831f0016))) (q (q (w 0xac011812100ae 0x2400080930ff6 0x2e00b8967097a 0x76c33f850b081d) (w 0x15ac2d18853051a 0x10ec038802b0006 0x425e800b0882 0x1ec3c2400b8012)) (q (w 0x1e3c481803312ea 0x4006800b0f46 0x534369400b8012 0x284c0fd85f304b2) (w 0x146c1488757058e 0x6f42b585a310a6 0x1b3c36a84bd12ce 0x1c00b80010016)))) (q (q (q (w 0x7343c5400b8012 0x363bf80b701b6 0xc1423f847d0981 0x103405d859b0c1a) (w 0x494112804b0d6a 0x67427487a5015a 0x5cc2a9815d048a 0x4ac377802f0e0a)) (q (w 0x1c4407a400f84aa 0x46c2d088a105a2 0x1941b68519093a 0xf9400780ed0726) (w 0x1d1409586ef0a8e 0xbc382855304aa 0x25941cf84e0801f 0x14435a80830922))) (q (q (w 0x4fc18080270176 0xca420185190006 0x1c140b9800f046e 0xac3ca80b9005e) (w 0x1dfc27484bf000e 0x1bbc0068245033a 0x79c00282550256 0x4004800b0e8a)) (q (w 0x266411b4003802e 0x1bbc00684bf07c2 0x79c00282550256 0x4004800b0e8a) (w 0x6ec153400f8006 0x1c1416b837b06ee 0x5fc09280ed0202 0x12c02685b70d6a))))) (q (q (q (q (w 0x2ec05e80c502ca 0x3c3c58307039a 0x4ac377800d0006 0x13a412a819d048a) (w 0x79c3d2877f000a 0x400b80ad0e8a 0xe3fd800b0012 0x1ce4008893109e1)) (q (w 0xa941658469042e 0x182c2a78609107a 0xb5c175860f1016 0x19f43ef89f0801b) (w 0x21444985e3054a 0x139400b83bb048a 0x19cc4f8400f8016 0x4645c88c509fe))) (q (q (w 0xb1c45c84ff11f9 0xeec017802d1316 0x1c00b8005048a 0x1ddc27485a3097e) (w 0x10ec01583cb0066 0x400480030866 0x20c04c40138016 0x161c0e8820b03ca)) (q (w 0x262c16588b90382 0x14401681730d5a 0x3c01781810096 0x12fc0038017041a) (w 0x15ac00083cb0016 0xac01987770b46 0xc21d80090866 0xa940ea40138026)))) (q (q (q (w 0x5c12283bb0022 0x10ec01583cb09d2 0x222c18380010012 0x10cc00987790016) (w 0xb240c040158006 0x141dd81a50022 0x1e442748307002a 0xf2c00987791116)) (q (w 0xc219843b0056 0x2c00480170002 0x1adc16480108007 0x13a436883bb034a) (w 0xc1c00b80010d7e 0x1b5436486c70016 0x4e00280090006 0x19bc24d800d0d71))) (q (q (w 0x211c2d180110bf2 0xeec00780ab009a 0x2740e686b7048a 0xdd418380330026) (w 0x1c00b80ad0d92 0x1b1c27480090daa 0x2c00080030d7e 0x1c03d80d4800f)) (q (w 0x2400080030daa 0x654001c00b097e 0xc0445983ea800f 0x12e427084030372) (w 0x25ec19b85190a96 0x36c05c821f0912 0x674273820d0dde 0x1b543a281e7000a))))))) (q (q (w 0x240008437000e 0x12d2003c0030016 0x9c244858b088e 0x61409983a105ae) (w 0x24420e89210e0a 0x404088810d0226 0x9540ce854b011a 0x269419c801d0b7a)) (q (w 0xac2208005007a 0x436a874503ce 0x1c001800b0012 0x110421783748003) (w 0xc00380010ff6 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  intro h12 h16 h27 h28 h32 h44 h46 h56 h58 h64 h115 h116 h122 h124 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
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
  have u51 := (R u115 Z2594 115)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u127 (R u124 (R u121 Z3026 121) 124) 127)
  have u60 := (R u124 Z3052 124)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1511454 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u21 Z1083 21),(R Z2166 u122 122),Z3578⟩,⟨Z334,(R (R u27 Z1363 27) u28 28),Z2389,Z3835⟩,⟨Z545,Z1712,(R u56 Z2764 56),Z3972⟩,⟨Z816,(R u101 Z1933 101),Z3199,Z4114⟩⟩,⟨⟨(R u65 Z64 65),Z1154,(R Z2220 u123 123),Z3653⟩,⟨Z404,(R u85 Z1490 85),Z2435,Z3898⟩,⟨Z610,Z1756,(R u56 Z2872 56),Z3999⟩,⟨Z901,(R u101 Z1986 101),(R u127 (R Z3263 u123 123) 127),Z4143⟩⟩,⟨⟨(R u65 Z126 65),(R u56 (R u32 Z1197 32) 56),(R u124 Z2269 124),Z3718⟩,⟨Z477,Z1533,Z2551,(R Z3923 u12 12)⟩,⟨Z671,(R u115 Z1811 115),(R u57 Z2928 57),Z4026⟩,⟨Z968,(R u56 Z2031 56),Z3335,Z968⟩⟩,⟨⟨Z179,Z1288,Z2365,Z3780⟩,⟨Z501,(R u32 Z1608 32),(R (R (R u115 Z2645 115) u116 116) u123 123),Z3948⟩,⟨Z765,(R Z1867 u116 116),(R u124 (R (R Z3104 u116 116) u122 122) 124),Z4082⟩,⟨Z1023,(R u121 Z2093 121),Z3514,Z1023⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1105 85),Z2183,Z3615⟩,⟨(R Z352 u69 69),Z1434,(R Z2406 u63 63),Z3869⟩,⟨(R Z559 u91 91),Z1727,Z2770,Z3982⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1937 101),(R u127 Z3239 127),Z4119⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1159 85),(R u124 Z2252 124),Z3660⟩,⟨(R u65 Z434 65),(R u32 Z1503 32),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3905⟩,⟨Z615,Z1761,(R u56 Z2882 56),Z4006⟩,⟨Z923,(R u101 Z1997 101),(R u124 Z3302 124),Z923⟩⟩,⟨⟨(R u65 Z130 65),(R u56 (R u32 Z1202 32) 56),(R u101 Z2307 101),Z3752⟩,⟨(R Z481 u12 12),Z1545,(R Z2563 u58 58),(R Z3929 u12 12)⟩,⟨Z717,Z1821,(R u121 Z2941 121),Z4037⟩,⟨(R Z983 u91 91),Z2050,Z3359,(R Z983 u91 91)⟩⟩,⟨⟨Z183,(R (R Z1311 u28 28) u58 58),Z2372,Z3795⟩,⟨Z505,(R (R u32 (R Z1630 u16 16) 32) u64 64),Z2663,Z3952⟩,⟨Z772,(R u37 Z1875 37),(R Z3129 u63 63),Z4086⟩,⟨(R Z1040 u116 116),(R u121 Z2106 121),Z3524,(R Z1040 u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1109 85),(R Z2192 u44 44),Z3619⟩,⟨Z386,(R (R Z1441 u91 91) u96 96),(R u127 Z2418 127),Z3876⟩,⟨Z597,Z1735,(R Z2802 u120 120),Z3991⟩,⟨(R u85 (R u65 Z868 65) 85),Z1958,(R u127 Z3246 127),Z4127⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1171 85),Z2258,Z3670⟩,⟨(R u65 Z449 65),(R u32 Z1512 32),Z2475,Z3909⟩,⟨Z645,Z1774,(R u57 Z2919 57),Z4014⟩,⟨Z927,Z2011,Z3320,Z927⟩⟩,⟨⟨Z160,(R (R Z1232 u96 96) u120 120),(R u101 Z2317 101),Z3760⟩,⟨Z491,Z1553,(R (R Z2589 u116 116) u122 122),(R Z3934 u12 12)⟩,⟨Z722,(R Z1842 u44 44),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4041⟩,⟨(R Z1010 u28 28),(R Z2062 u120 120),Z3456,(R Z1010 u28 28)⟩⟩,⟨⟨Z187,Z1328,Z2376,Z3826⟩,⟨(R u27 Z528 27),(R u37 (R u1 Z1666 1) 37),(R u37 (R u21 Z2716 21) 37),Z3961⟩,⟨Z776,(R u101 Z1891 101),(R u127 (R u121 Z3143 121) 127),Z4093⟩,⟨(R u85 Z1061 85),Z2126,Z3564,(R u85 Z1061 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u21 Z1133 21),Z2198,Z3644⟩,⟨Z400,(R u85 Z1478 85),(R u127 Z2425 127),Z3881⟩,⟨Z603,Z1752,(R u127 (R u115 Z2849 115) 127),Z3995⟩,⟨Z894,(R u37 Z1969 37),(R u127 (R Z3258 u123 123) 127),Z4135⟩⟩,⟨⟨(R u1 Z104 1),(R u56 Z1189 56),Z2264,Z3712⟩,⟨Z465,(R u32 Z1516 32),Z2488,(R Z3919 u12 12)⟩,⟨Z651,(R u115 Z1799 115),(R u57 Z2924 57),Z4022⟩,⟨Z936,(R u56 Z2025 56),Z3327,Z936⟩⟩,⟨⟨Z175,(R u121 Z1268 121),Z2358,Z3764⟩,⟨Z497,(R u27 Z1565 27),(R u115 Z2639 115),Z3941⟩,⟨Z742,Z1846,(R u124 (R (R (R Z3100 u116 116) u122 122) u123 123) 124),Z4048⟩,⟨(R Z1015 u28 28),(R u57 Z2070 57),Z3508,(R Z1015 u28 28)⟩⟩,⟨⟨Z288,(R Z1339 u122 122),Z2381,Z3830⟩,⟨(R u27 Z532 27),(R u101 (R u65 Z1692 65) 101),(R u101 (R u85 Z2742 85) 101),Z3968⟩,⟨Z808,(R u101 Z1898 101),(R (R (R Z3179 u46 46) u58 58) u64 64),Z4104⟩,⟨(R u85 Z1069 85),(R (R Z2142 u46 46) u58 58),Z3570,(R u85 Z1069 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u21 Z1085 21),(R Z2167 u122 122),Z3579⟩,⟨Z335,(R (R u27 Z1364 27) u28 28),Z2391,Z3854⟩,⟨Z547,Z1723,(R u56 Z2765 56),Z3973⟩,⟨Z818,(R u101 Z1934 101),(R Z3205 u122 122),Z4115⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1156 85),(R Z2221 u123 123),Z3654⟩,⟨Z405,Z1496,(R (R (R Z2456 u44 44) u46 46) u64 64),Z3899⟩,⟨Z612,Z1757,(R u56 Z2875 56),Z4000⟩,⟨Z906,(R u101 Z1987 101),(R u127 (R u124 Z3291 124) 127),Z4146⟩⟩,⟨⟨(R u65 Z127 65),(R u32 Z1199 32),Z2271,Z3721⟩,⟨Z478,Z1536,Z2557,(R Z3926 u12 12)⟩,⟨(R (R Z694 u16 16) u46 46),Z1813,(R (R u57 Z2929 57) u58 58),Z4028⟩,⟨(R u115 Z969 115),Z2042,Z3337,(R u115 Z969 115)⟩⟩,⟨⟨Z180,Z1305,Z2369,Z3782⟩,⟨Z502,(R u32 (R (R Z1627 u16 16) u28 28) 32),(R (R u115 Z2646 115) u123 123),Z3949⟩,⟨Z766,(R Z1868 u116 116),Z3105,Z4083⟩,⟨(R Z1037 u116 116),(R u121 Z2096 121),Z3515,(R Z1037 u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1106 85),Z2187,Z3616⟩,⟨Z353,(R u124 Z1435 124),(R Z2408 u63 63),Z3873⟩,⟨(R Z564 u91 91),Z1728,Z2796,Z3983⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1938 101),(R u127 Z3240 127),Z4122⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1166 85),Z2253,Z3663⟩,⟨(R u65 Z440 65),(R u32 Z1504 32),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),Z3906⟩,⟨Z616,Z1763,(R (R u56 Z2883 56) u64 64),Z4007⟩,⟨Z924,(R u101 Z1998 101),Z3317,Z924⟩⟩,⟨⟨Z141,Z1214,(R u101 Z2310 101),Z3756⟩,⟨Z486,Z1546,(R Z2565 u58 58),(R Z3930 u12 12)⟩,⟨Z718,Z1822,(R u121 Z2942 121),Z4038⟩,⟨Z989,(R Z2058 u120 120),Z3395,Z989⟩⟩,⟨⟨Z184,(R (R Z1312 u28 28) u58 58),Z2373,Z3800⟩,⟨Z506,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R u56 Z2666 56),Z3953⟩,⟨Z773,(R u37 (R Z1888 u5 5) 37),(R u127 (R u121 Z3132 121) 127),Z4087⟩,⟨(R Z1041 u116 116),(R u121 Z2109 121),Z3525,(R Z1041 u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1111 85),(R Z2193 u44 44),Z3620⟩,⟨Z391,Z1447,(R u127 Z2420 127),Z3877⟩,⟨Z599,Z1749,(R Z2803 u120 120),Z3992⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1959 37),(R u127 Z3247 127),Z4128⟩⟩,⟨⟨(R u1 Z92 1),Z1180,(R u124 Z2259 124),Z3707⟩,⟨(R u65 Z450 65),(R u32 Z1513 32),Z2484,Z3910⟩,⟨Z647,(R Z1788 u51 51),(R u57 Z2921 57),Z4017⟩,⟨Z929,Z2016,Z3321,Z929⟩⟩,⟨⟨(R Z163 u12 12),Z1235,(R u101 Z2320 101),Z3761⟩,⟨Z492,(R u32 (R u27 Z1554 27) 32),(R (R Z2591 u116 116) u122 122),(R Z3935 u12 12)⟩,⟨Z723,(R Z1843 u44 44),(R u57 (R u27 Z3015 27) 57),Z4042⟩,⟨(R Z1011 u28 28),(R Z2063 u120 120),Z3467,(R Z1011 u28 28)⟩⟩,⟨⟨Z247,(R Z1336 u122 122),Z2377,Z3827⟩,⟨(R u27 Z529 27),(R u37 (R u1 Z1672 1) 37),(R u37 (R u21 Z2719 21) 37),Z3962⟩,⟨Z804,(R u101 Z1894 101),(R u127 (R u121 Z3144 121) 127),Z4099⟩,⟨(R u85 Z1062 85),(R (R (R Z2138 u44 44) u46 46) u58 58),Z3566,(R u85 Z1062 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u21 Z1141 21),Z2201,Z3645⟩,⟨Z401,(R u85 Z1481 85),(R u127 Z2427 127),(R Z3895 u12 12)⟩,⟨Z604,Z1753,(R u127 (R u115 Z2850 115) 127),Z3996⟩,⟨Z897,(R u37 Z1970 37),(R u127 (R Z3259 u123 123) 127),Z4136⟩⟩,⟨⟨(R u65 Z116 65),(R u56 (R u32 Z1191 32) 56),(R u124 Z2265 124),Z3713⟩,⟨Z466,Z1518,(R Z2511 u51 51),(R Z3920 u12 12)⟩,⟨Z657,(R u115 Z1801 115),(R u57 Z2925 57),Z4023⟩,⟨(R u27 Z941 27),(R u56 Z2028 56),Z3328,(R u27 Z941 27)⟩⟩,⟨⟨Z176,(R u121 Z1271 121),Z2359,Z3774⟩,⟨Z498,(R u127 Z1595 127),(R (R (R u115 Z2641 115) u116 116) u123 123),Z3942⟩,⟨(R Z747 u16 16),Z1848,(R u124 (R (R Z3101 u122 122) u123 123) 124),Z4079⟩,⟨Z1017,(R u57 Z2074 57),Z3509,Z1017⟩⟩,⟨⟨Z291,(R Z1340 u122 122),Z2382,Z3831⟩,⟨Z539,(R u101 (R u65 Z1698 65) 101),(R u101 (R u85 Z2745 85) 101),Z3969⟩,⟨Z810,(R u101 (R Z1904 u69 69) 101),(R (R Z3180 u58 58) u64 64),Z4105⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R (R Z2143 u44 44) u46 46) u58 58),Z3572,(R u85 (R Z1075 u69 69) 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u85 Z1103 85),(R Z2169 u122 122),Z3613⟩,⟨Z343,(R (R u27 Z1365 27) u28 28),Z2395,Z3861⟩,⟨Z551,Z1724,(R u56 Z2767 56),Z3979⟩,⟨Z830,(R u101 Z1935 101),(R Z3206 u122 122),Z4116⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1157 85),(R Z2222 u123 123),Z3656⟩,⟨Z406,Z1500,(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),Z3900⟩,⟨Z613,Z1758,(R (R u56 Z2880 56) u64 64),Z4001⟩,⟨Z920,(R u101 Z1995 101),(R u127 Z3293 127),Z4158⟩⟩,⟨⟨(R u65 Z128 65),(R u56 (R u32 Z1200 32) 56),Z2276,Z3722⟩,⟨Z479,Z1543,Z2560,(R Z3927 u12 12)⟩,⟨(R (R Z695 u16 16) u46 46),Z1818,(R u121 Z2939 121),Z4032⟩,⟨(R u115 Z972 115),Z2044,Z3339,(R u115 Z972 115)⟩⟩,⟨⟨Z181,(R Z1309 u28 28),Z2370,Z3783⟩,⟨Z503,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R u56 Z2659 56),Z3950⟩,⟨Z770,(R Z1869 u116 116),(R u57 Z3111 57),Z4084⟩,⟨(R Z1038 u116 116),(R u121 Z2100 121),Z3519,(R Z1038 u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1107 85),Z2188,Z3617⟩,⟨(R Z378 u16 16),(R u124 Z1436 124),(R u127 Z2414 127),Z3874⟩,⟨Z594,Z1729,Z2797,Z3984⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1939 101),(R u127 Z3241 127),Z4124⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1167 85),(R u124 Z2255 124),Z3665⟩,⟨(R u65 Z441 65),Z1507,Z2462,Z3907⟩,⟨Z617,Z1765,(R (R u56 Z2884 56) u64 64),Z4008⟩,⟨Z925,(R u101 Z2000 101),Z3318,Z925⟩⟩,⟨⟨Z151,Z1220,(R u101 Z2311 101),Z3758⟩,⟨Z488,(R Z1548 u96 96),(R Z2567 u58 58),(R Z3931 u12 12)⟩,⟨Z719,(R Z1839 u44 44),(R u121 Z2943 121),Z4039⟩,⟨Z990,Z2059,Z3412,Z990⟩⟩,⟨⟨Z185,Z1316,Z2374,Z3820⟩,⟨Z512,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R (R Z2671 u51 51) u60 60),Z3955⟩,⟨Z774,(R u101 Z1889 101),(R u121 Z3137 121),Z4088⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2112,Z3538,(R u21 (R Z1059 u5 5) 21)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1112 85),(R Z2194 u44 44),Z3635⟩,⟨Z395,(R u21 Z1456 21),Z2421,Z3878⟩,⟨Z600,Z1750,Z2806,Z3993⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1960 37),(R u127 Z3251 127),Z4131⟩⟩,⟨⟨(R u1 Z102 1),Z1182,(R u124 Z2261 124),Z3708⟩,⟨Z455,(R u32 Z1514 32),Z2486,Z3916⟩,⟨Z648,(R Z1791 u51 51),(R u57 Z2922 57),Z4020⟩,⟨Z930,(R u56 Z2019 56),Z3322,Z930⟩⟩,⟨⟨Z172,(R u57 (R u27 Z1239 27) 57),(R u101 Z2322 101),Z3762⟩,⟨Z495,(R u32 (R u27 Z1558 27) 32),(R (R Z2593 u116 116) u122 122),(R Z3938 u12 12)⟩,⟨Z724,(R Z1844 u44 44),(R u124 Z3097 124),Z4044⟩,⟨(R Z1013 u28 28),Z2064,Z3491,(R Z1013 u28 28)⟩⟩,⟨⟨Z284,(R Z1337 u122 122),Z2378,Z3828⟩,⟨Z530,(R u37 (R u1 Z1677 1) 37),(R u37 (R u21 Z2720 21) 37),Z3963⟩,⟨Z805,(R u101 Z1895 101),(R u121 Z3150 121),Z4100⟩,⟨(R u85 Z1066 85),(R (R (R Z2140 u44 44) u46 46) u58 58),Z3568,(R u85 Z1066 85)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u21 Z1142 21),(R Z2217 u123 123),Z3651⟩,⟨Z402,(R u85 Z1482 85),(R u127 Z2428 127),Z3896⟩,⟨Z606,Z1754,(R u127 Z2852 127),Z3997⟩,⟨Z898,(R u37 Z1972 37),(R u127 (R Z3260 u123 123) 127),Z4139⟩⟩,⟨⟨(R u65 Z117 65),(R u32 Z1193 32),(R u124 Z2266 124),Z3715⟩,⟨Z469,Z1519,(R u121 (R u115 Z2516 115) 121),(R Z3921 u12 12)⟩,⟨(R Z669 u69 69),(R u115 Z1808 115),(R u57 Z2926 57),Z4024⟩,⟨(R u27 Z944 27),Z2029,Z3331,(R u27 Z944 27)⟩⟩,⟨⟨Z177,(R u121 Z1280 121),Z2361,Z3776⟩,⟨Z499,(R u127 Z1599 127),(R (R (R u115 Z2642 115) u116 116) u123 123),Z3943⟩,⟨Z760,Z1859,(R u124 (R (R (R Z3102 u116 116) u122 122) u123 123) 124),Z4080⟩,⟨Z1018,(R u57 Z2076 57),Z3510,Z1018⟩⟩,⟨⟨(R Z298 u69 69),(R u27 Z1358 27),Z2383,Z3832⟩,⟨Z542,(R u101 (R u65 Z1703 65) 101),(R u101 (R u85 Z2746 85) 101),Z3970⟩,⟨Z812,Z1905,(R (R (R Z3181 u46 46) u58 58) u64 64),Z4106⟩,⟨Z1076,Z2158,Z3574,Z1076⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u85 Z1104 85),Z2170,Z3614⟩,⟨(R Z349 u69 69),(R (R u27 Z1366 27) u28 28),Z2400,Z3868⟩,⟨Z556,Z1726,(R u56 Z2768 56),Z3981⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1936 101),(R Z3207 u122 122),Z4118⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1158 85),Z2251,Z3658⟩,⟨(R u1 Z408 1),(R u32 Z1501 32),(R (R (R Z2459 u16 16) u46 46) u64 64),Z3901⟩,⟨Z614,Z1760,(R (R u56 Z2881 56) u64 64),Z4002⟩,⟨Z922,(R u101 Z1996 101),(R u127 (R u124 Z3296 124) 127),Z4159⟩⟩,⟨⟨(R u65 Z129 65),(R u56 Z1201 56),(R u101 Z2304 101),Z3724⟩,⟨(R Z480 u12 12),Z1544,(R Z2562 u58 58),(R Z3928 u12 12)⟩,⟨Z706,Z1819,(R u121 Z2940 121),Z4036⟩,⟨(R u115 Z981 115),Z2048,Z3341,(R u115 Z981 115)⟩⟩,⟨⟨Z182,(R (R Z1310 u28 28) u58 58),Z2371,Z3794⟩,⟨Z504,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R u56 Z2660 56),Z3951⟩,⟨Z771,(R Z1870 u116 116),(R u57 Z3112 57),Z4085⟩,⟨(R Z1039 u116 116),(R u121 Z2102 121),Z3521,(R Z1039 u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1108 85),(R Z2191 u44 44),Z3618⟩,⟨Z383,(R u124 Z1440 124),Z2417,Z3875⟩,⟨Z595,Z1732,Z2798,Z3990⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1941 101),(R u127 Z3245 127),Z4125⟩⟩,⟨⟨Z87,(R u85 Z1170 85),(R u124 Z2257 124),Z3668⟩,⟨(R u65 Z447 65),(R u32 Z1511 32),Z2472,Z3908⟩,⟨Z618,Z1770,(R (R u56 Z2885 56) u64 64),Z4013⟩,⟨Z926,Z2009,Z3319,Z926⟩⟩,⟨⟨Z157,(R (R Z1230 u96 96) u120 120),(R u101 Z2313 101),Z3759⟩,⟨Z489,(R Z1550 u96 96),(R (R Z2588 u116 116) u122 122),(R Z3932 u12 12)⟩,⟨Z720,(R Z1840 u44 44),(R u121 Z2944 121),Z4040⟩,⟨Z992,(R Z2061 u120 120),Z3452,Z992⟩⟩,⟨⟨Z186,Z1325,Z2375,Z3825⟩,⟨(R u27 Z524 27),Z1659,(R u37 (R u21 Z2710 21) 37),Z3959⟩,⟨Z775,(R u101 Z1890 101),(R u121 Z3138 121),Z4092⟩,⟨(R u85 Z1060 85),Z2117,Z3563,(R u85 Z1060 85)⟩⟩⟩,⟨⟨⟨Z35,Z1129,(R Z2195 u44 44),Z3641⟩,⟨Z397,(R u85 Z1475 85),(R u127 Z2424 127),Z3879⟩,⟨Z601,Z1751,(R (R Z2832 u51 51) u63 63),Z3994⟩,⟨Z883,(R u37 Z1961 37),(R u127 Z3252 127),Z4133⟩⟩,⟨⟨(R u1 Z103 1),(R u32 Z1187 32),(R u124 Z2263 124),Z3710⟩,⟨Z459,(R u32 Z1515 32),Z2487,(R Z3918 u12 12)⟩,⟨Z650,(R u115 Z1797 115),(R u57 Z2923 57),Z4021⟩,⟨Z932,(R u56 Z2023 56),Z3325,Z932⟩⟩,⟨⟨Z174,(R u57 (R u27 Z1251 27) 57),Z2325,Z3763⟩,⟨Z496,(R u32 (R u27 Z1559 27) 32),(R u115 Z2636 115),Z3940⟩,⟨Z741,Z1845,(R u124 (R (R (R Z3099 u116 116) u122 122) u123 123) 124),Z4045⟩,⟨(R Z1014 u28 28),(R u57 Z2067 57),Z3495,(R Z1014 u28 28)⟩⟩,⟨⟨Z287,(R Z1338 u122 122),Z2379,Z3829⟩,⟨(R u27 Z531 27),(R u37 (R u1 Z1678 1) 37),(R u101 (R u85 Z2736 85) 101),Z3964⟩,⟨Z807,(R u101 Z1896 101),Z3158,Z4103⟩,⟨(R u85 Z1068 85),(R (R Z2141 u44 44) u58 58),Z3569,(R u85 Z1068 85)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u21 Z1143 21),(R Z2219 u123 123),Z3652⟩,⟨Z403,(R u85 Z1484 85),Z2430,Z3897⟩,⟨Z607,Z1755,(R u56 Z2871 56),Z3998⟩,⟨Z899,(R u101 Z1985 101),(R u127 (R Z3262 u123 123) 127),Z4142⟩⟩,⟨⟨(R u65 Z118 65),(R u56 Z1195 56),(R u124 Z2268 124),Z3716⟩,⟨Z476,Z1532,Z2541,(R Z3922 u12 12)⟩,⟨(R Z670 u69 69),Z1809,(R u57 Z2927 57),Z4025⟩,⟨(R u27 Z953 27),(R u56 Z2030 56),Z3333,(R u27 Z953 27)⟩⟩,⟨⟨Z178,(R Z1282 u91 91),Z2362,Z3778⟩,⟨Z500,(R (R Z1600 u91 91) u96 96),(R (R (R u115 Z2644 115) u116 116) u123 123),Z3944⟩,⟨Z761,(R Z1865 u116 116),(R u124 (R (R Z3103 u116 116) u123 123) 124),Z4081⟩,⟨Z1020,(R u57 Z2080 57),Z3512,Z1020⟩⟩,⟨⟨Z331,(R (R u27 Z1362 27) u28 28),Z2387,Z3833⟩,⟨Z543,(R u101 (R u65 Z1704 65) 101),Z2753,Z3971⟩,⟨Z814,(R u101 Z1932 101),(R (R (R Z3184 u46 46) u58 58) u64 64),Z4112⟩,⟨(R u21 Z1077 21),(R Z2164 u122 122),Z3577,(R u21 Z1077 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
