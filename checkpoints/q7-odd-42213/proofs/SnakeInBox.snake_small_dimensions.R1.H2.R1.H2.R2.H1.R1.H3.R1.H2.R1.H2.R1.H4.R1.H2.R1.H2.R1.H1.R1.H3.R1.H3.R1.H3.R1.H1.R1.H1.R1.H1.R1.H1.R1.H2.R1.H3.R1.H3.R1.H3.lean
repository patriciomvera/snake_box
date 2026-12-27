import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s2506472 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16107503728) (lf 57349) (lf 57349)) (lf 1482921) (lf 1794139) (lf 16443547861)) (node (node (lf 10182836931262867980292) (lf 138551887888456) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 140200551866551) (lf 105785658228184424664121374) (lf 1157563659344281824)) (node (lf 10773132750418740527108) (lf 57729796874311) (lf 66527500755045) (lf 3227975)) (node (lf 7449485359) (lf 53331750412305) (lf 69826572574799) (lf 13087506460))) (node (node (node (lf 2483200005) (lf 136351522422836) (lf 2483200005) (lf 2483200005)) (lf 12819325107) (lf 51133398294557) (lf 8389615675)) (node (node (lf 10404369013426501148690) (lf 15772336214) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 811075) (lf 53332622835744) (lf 3178773)) (node (lf 127005338443943) (lf 1794253) (lf 132506789388489) (lf 3293533)) (node (lf 1450033) (lf 132505178546321) (lf 140203773255855) (lf 12214255646))) (node (node (node (lf 1188989884648439812) (lf 139650191573046) (lf 1188989884648439812) (lf 1188989884648439812)) (lf 8389107741) (lf 139103053766869) (lf 68727664771132)) (node (node (lf 120958896808090) (lf 131956697071716) (lf 120958896808090) (lf 120958896808090)) (lf 97926681115943859833552900) (lf 486445941139456068) (lf 3244321)) (node (lf 483375) (lf 14832771277) (lf 1958123) (lf 3211631)) (node (lf 3557187603) (lf 1744981) (lf 9445818464107210014896) (lf 1376419))) (node (node (node (lf 1543675923) (lf 16107724912) (lf 1543675923) (lf 1543675923)) (lf 4228341791) (lf 69825498701915) (lf 69826371108926)) (node (node (lf 53328528793617) (lf 136355548954736) (lf 53328528793617) (lf 53328528793617)) (lf 56630687883271) (lf 57731273252903) (lf 3178801)) (node (lf 4094009381) (lf 7449862223) (lf 139104396091621) (lf 100065222246416)) (node (lf 12685058213) (lf 16711868629) (lf 2007219) (lf 16107462768)))) (node (node (node (node (lf 1106053) (lf 100067638165556) (lf 1106053) (lf 1106053)) (lf 136351657132200) (lf 8255168603) (lf 17114800375)) (node (node (lf 47832446984211) (lf 125358553464916) (lf 47832446984211) (lf 47832446984211)) (lf 4228358177) (lf 140202833862863) (lf 3227907)) (node (lf 125905424130181) (lf 468418346611146760) (lf 66527500755017) (lf 3195211)) (node (lf 4228243471) (lf 62128917192777) (lf 69826438094895) (lf 123155772080156))) (node (node (node (lf 13221798021) (lf 13087719478) (lf 13221798021) (lf 13221798021)) (lf 1548349) (lf 53332555767837) (lf 114248139091603012690067514)) (node (node (lf 119859250946194) (lf 139652339056726) (lf 119859250946194) (lf 119859250946194)) (lf 1859779) (lf 1859683) (lf 3162391)) (node (lf 127005338427527) (lf 1053962173398220994) (lf 132506789159081) (lf 3293535)) (node (lf 7583703085) (lf 1728595) (lf 1974385) (lf 14227767326))) (node (node (node (lf 112710479126669) (lf 14228676692) (lf 112710479126669) (lf 112710479126669)) (lf 95509714816837451367415836) (lf 123709890863261) (lf 9445872513900345131228)) (node (node (lf 18144022454295) (lf 15435915366) (lf 18144022454295) (lf 18144022454295)) (lf 125908377247941) (lf 486445941139210276) (lf 3309861)) (node (lf 1417379) (lf 15906480325) (lf 68727060930661) (lf 3342703)) (node (lf 12550840499) (lf 50583239802900) (lf 9445818463007429755056) (lf 12215148598))) (node (node (node (lf 3422740499) (lf 16913031292) (lf 3422740499) (lf 3422740499)) (lf 8523341879) (lf 53332690001951) (lf 9445881521099733975230)) (node (node (lf 6509830161) (lf 139654620758136) (lf 6509830161) (lf 6509830161)) (lf 127007486189767) (lf 495453140528414758) (lf 3277117)) (node (lf 3984766962290204639244) (lf 14966989007) (lf 139104396091565) (lf 116557896908816)) (node (lf 34638307581975) (lf 1761481) (lf 2023603) (lf 12080971828)))) (node (node (node (node (lf 1335431) (lf 116560312827956) (lf 1335431) (lf 1335431)) (lf 8254890043) (lf 14832853147) (lf 17114783927)) (node (node (lf 47832446984199) (lf 131955623329876) (lf 47832446984199) (lf 47832446984199)) (lf 4161241120) (lf 1843297) (lf 3318163)) (node (lf 8412490009117514285188) (lf 647245) (lf 66528037642313) (lf 3342667)) (node (lf 12819243183) (lf 101553901283135817486237712) (lf 140203907735783) (lf 131951865233436))) (node (node (node (lf 4764803079) (lf 123157516910646) (lf 4764803079) (lf 4764803079)) (lf 33539064504349) (lf 68725718556749) (lf 17114816731)) (node (node (lf 51131384569883) (lf 15772418144) (lf 51131384569883) (lf 51131384569883)) (lf 55531042054213) (lf 8634112179769926238370) (lf 3326231)) (node (lf 11342766245) (lf 7315529805) (lf 9150666052579047833768) (lf 3309923)) (node (lf 132503030849705) (lf 6107619411) (lf 62129722499121) (lf 15435874334))) (node (node (node (lf 95667176464518) (lf 15033983072) (lf 95667176464518) (lf 95667176464518)) (lf 103915996946589) (lf 139103053652125) (lf 9335178535360133824700)) (node (node (lf 52229017165847) (lf 139653412798566) (lf 52229017165847) (lf 52229017165847)) (lf 1630279) (lf 9003074085041039229092) (lf 3309863)) (node (lf 1925295) (lf 8707854109071898083468) (lf 68727060930605) (lf 3277179)) (node (lf 1482805) (lf 1761367) (lf 811091) (lf 13423108168))) (node (node (node (lf 115460667555987) (lf 117661166649416) (lf 115460667555987) (lf 115460667555987)) (lf 34638576148511) (lf 69825364451415) (lf 141304359002361)) (node (lf 811043) (lf 118211393151111) (lf 9076870068535266394310) (lf 3350935)) (node (lf 12684992677) (lf 13893165199) (lf 130307497500845) (lf 126453501706256)) (node (lf 34088551759894) (lf 1843413) (lf 1859795) (lf 13423149128)))) (node (node (node (node (lf 873787397950718084) (lf 126455917625396) (lf 873787397950718084) (lf 873787397950718084)) (lf 12819341499) (lf 53332555817045) (lf 2039929)) (node (node (lf 10404224882845128286226) (lf 123159664394326) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1597507) (lf 53332555735073) (lf 3211529)) (node (lf 56628540203047) (lf 745539) (lf 128108608659625) (lf 3178845)) (node (lf 16040452263) (lf 132505178579145) (lf 140203907735727) (lf 286750))) (node (node (node (lf 11208351879) (lf 15772074038) (lf 11208351879) (lf 11208351879)) (lf 4094074909) (lf 105181121531399715726917660) (lf 68727732019293)) (node (node (lf 51131384569877) (lf 139653010145376) (lf 51131384569877) (lf 51131384569877)) (lf 46734412128261) (lf 55531981545509) (lf 3293467)) (node (lf 1044931881915957412) (lf 7315628109) (lf 909419) (lf 3244397)) (node (lf 132503030800529) (lf 14698602707) (lf 508966138500743216) (lf 16643981342))) (node (node (node (lf 96766755192972) (lf 876611) (lf 96766755192972) (lf 96766755192972)) (lf 851282596235411612) (lf 9298154428528259072156) (lf 69826438225983)) (node (node (lf 3468267126628559306766) (lf 16912449643) (lf 3468267126628559306766) (lf 3468267126628559306766)) (lf 56630687899719) (lf 9003074085041038983332) (lf 3244331)) (node (lf 1417261) (lf 7449747535) (lf 110016824881924623630630956) (lf 9663922192)) (node (lf 32988906012708) (lf 47834259308566) (lf 2023669) (lf 15302156388))) (node (node (node (lf 29139004465157) (lf 13422649416) (lf 29139004465157) (lf 29139004465157)) (lf 69823216672815) (lf 52232641437727) (lf 141304358904033)) (node (lf 1859747) (lf 8486466154191170060422) (lf 9076870068535266164902) (lf 3293509)) (node (lf 15906218125) (lf 1712209) (lf 1957999) (lf 11275567132)) (node (lf 12282405033) (lf 1843401) (lf 16712114405) (lf 15302197348))))) (node (node (node (node (node (lf 155653) (lf 16644374648) (lf 155653) (lf 155653)) (lf 16711590057) (lf 6376104027) (lf 16443547829)) (node (node (lf 10182981046450943836164) (lf 139651399532616) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 140200551833775) (lf 105785658223678075989245982) (lf 3162371)) (node (lf 10773348923200854310916) (lf 468418346611163204) (lf 57731273498697) (lf 3293511)) (node (lf 4228243495) (lf 53331750395977) (lf 69826572574767) (lf 109961632350236))) (node (node (node (lf 4630683653) (lf 138550545711156) (lf 4630683653) (lf 4630683653)) (lf 12819325083) (lf 68725718605853) (lf 8523833435)) (node (node (lf 120407060603027) (lf 131955757547606) (lf 120407060603027) (lf 120407060603027)) (lf 1614019) (lf 53332488618016) (lf 3227925)) (node (lf 127005875314855) (lf 1695939) (lf 132506789388457) (lf 3342685)) (node (lf 3288719377) (lf 132506252353681) (lf 8855513644349823500462) (lf 548894))) (node (node (node (lf 1155085) (lf 13422362691) (lf 1155085) (lf 1155085)) (lf 33538661785629) (lf 139103053766813) (lf 68726725247036)) (node (node (lf 990895282651873420) (lf 136354743648356) (lf 990895282651873420) (lf 990895282651873420)) (lf 125907840344261) (lf 486445941139456036) (lf 3178789)) (node (lf 876591) (lf 15906513101) (lf 1925347) (lf 3244399)) (node (lf 3959873587) (lf 51132995624981) (lf 8892402629997261095088) (lf 12080021539))) (node (node (node (lf 1812111379) (lf 16643981379) (lf 1812111379) (lf 1812111379)) (lf 8523341883) (lf 53332690034719) (lf 572024230268092478)) (node (node (lf 6509830175) (lf 138554572243056) (lf 6509830175) (lf 6509830175)) (lf 98530627489893313900199942) (lf 56631493189671) (lf 3244337)) (node (lf 3020201997) (lf 7449731087) (lf 132507057823949) (lf 9664225296)) (node (lf 1098981675319574692) (lf 1761493) (lf 2056439) (lf 16644333688)))) (node (node (node (node (lf 1335429) (lf 12080144436) (lf 1335429) (lf 1335429)) (lf 1531963) (lf 6376087579) (lf 16712130775)) (node (node (lf 30238650327047) (lf 126458065109076) (lf 30238650327047) (lf 30238650327047)) (lf 4228259873) (lf 140202699612375) (lf 3252619)) (node (lf 125906229502117) (lf 114912455614661) (lf 66528037642341) (lf 3244363)) (node (lf 7449600047) (lf 53331750363153) (lf 110620845065368920025317422) (lf 125354795368476))) (node (node (node (lf 1105927) (lf 109963377180726) (lf 1105927) (lf 1105927)) (lf 4094124085) (lf 68725987057741) (lf 17114833147)) (node (node (lf 1286173) (lf 125359358771296) (lf 1286173) (lf 1286173)) (lf 1613893) (lf 6913040483) (lf 3211543)) (node (lf 6715398561535624495238) (lf 1679437) (lf 136904835670185) (lf 3318163)) (node (lf 7583703057) (lf 5839167571) (lf 62129856946257) (lf 14362001438))) (node (node (node (lf 918828891648401540) (lf 14362001475) (lf 918828891648401540) (lf 918828891648401540)) (lf 103916399665309) (lf 139103322218653) (lf 9445872513900345131196)) (node (node (lf 34636831121435) (lf 131956831289446) (lf 34636831121435) (lf 34636831121435)) (lf 125908377182341) (lf 130307766132901) (lf 3326245)) (node (lf 1925293) (lf 13758931085) (lf 62129722662989) (lf 3252619)) (node (lf 12148170899) (lf 46734747664404) (lf 1007715) (lf 548899))) (node (node (node (lf 5570224147) (lf 17046683715) (lf 5570224147) (lf 5570224147)) (lf 4228243487) (lf 69825498701903) (lf 9445881521099197104318)) (node (node (lf 10625756950164884652048) (lf 139654889193596) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 127008023060679) (lf 468430992672604198) (lf 3326269)) (node (lf 11879686309) (lf 16040730831) (lf 132507057627309) (lf 117657408552976)) (node (lf 34088551858214) (lf 2040023) (lf 2056419) (lf 12215189558)))) (node (node (node (node (lf 1597575) (lf 117659824472116) (lf 1597575) (lf 1597575)) (lf 4228341787) (lf 14698569883) (lf 16577781975)) (node (node (lf 10256632915856606773254) (lf 136353669906516) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 34088887386144) (lf 53332690051153) (lf 3326211)) (node (lf 8412526040113556504708) (lf 630851) (lf 13282160193960349040712) (lf 3178833)) (node (lf 16040468655) (lf 101553901350691461298487312) (lf 132507192058063) (lf 136349911810076))) (node (node (node (lf 2617434119) (lf 125356540198966) (lf 2617434119) (lf 2617434119)) (lf 68723570860085) (lf 51132995575837) (lf 17114816699)) (node (node (lf 33537319477269) (lf 131956428636256) (lf 33537319477269) (lf 33537319477269)) (lf 46734143692805) (lf 1876069) (lf 3162395)) (node (lf 11879653543) (lf 6241755205) (lf 9150666052578913616040) (lf 3342691)) (node (lf 132503030849681) (lf 5839151123) (lf 508967238281003088) (lf 876574))) (node (node (node (lf 113261375774854) (lf 15301640259) (lf 113261375774854) (lf 113261375774854)) (lf 139100905971885) (lf 9298167940976811344076) (lf 9445872510601273245884)) (node (node (lf 52231030448159) (lf 16107044971) (lf 52231030448159) (lf 52231030448159)) (lf 47834058006599) (lf 8707908163813707907236) (lf 3326247)) (node (lf 1532067) (lf 1695823) (lf 68726792429645) (lf 3309947)) (node (lf 33538661834773) (lf 52232641372183) (lf 811059) (lf 14228414548))) (node (node (node (lf 29139004465171) (lf 123158724870216) (lf 29139004465171) (lf 29139004465171)) (lf 69823216705591) (lf 52232909938719) (lf 141304359002353)) (node (lf 1351843) (lf 127008023044231) (lf 9076870068535266394278) (lf 3178821)) (node (lf 11611185293) (lf 16040845519) (lf 8855504637150434525356) (lf 138548129792016)) (node (lf 12819292327) (lf 1745097) (lf 1859763) (lf 14228455508)))) (node (node (node (node (lf 1409359877) (lf 12080472116) (lf 1409359877) (lf 1409359877)) (lf 12685107379) (lf 68725987057755) (lf 2056315)) (node (node (lf 10404368998033204142098) (lf 125358687682646) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 565315) (lf 53332622934096) (lf 3293449)) (node (lf 56628540137479) (lf 12175328519692063703106) (lf 132506789404873) (lf 3195229)) (node (lf 12819226767) (lf 132506252353741) (lf 132507191861423) (lf 1335326))) (node (node (node (lf 13355835527) (lf 131953610063926) (lf 13355835527) (lf 13355835527)) (lf 8389107765) (lf 105181121517887267174711324) (lf 68726792364093)) (node (node (lf 2213753419977885646860) (lf 126459138850916) (lf 2213753419977885646860) (lf 2213753419977885646860)) (lf 55531042021381) (lf 59930430971973) (lf 3326235)) (node (lf 385069) (lf 6241755149) (lf 876643) (lf 3260781)) (node (lf 1466419) (lf 14430134419) (lf 132507192107217) (lf 16912449566))) (node (node (node (lf 114361021636750) (lf 1925187) (lf 114361021636750) (lf 114361021636750)) (lf 1135011022429913260) (lf 9298167940976408625308) (lf 69827176546398)) (node (node (lf 2214846493) (lf 16913358972) (lf 2214846493) (lf 2214846493)) (lf 47833655336967) (lf 1892455) (lf 3260715)) (node (lf 3288703013) (lf 6375989319) (lf 110016382146554406048989228) (lf 10939924496)) (node (lf 32988906012692) (lf 51682885550102) (lf 2056437) (lf 15436374118))) (node (node (node (lf 46731190509573) (lf 15772221512) (lf 46731190509573) (lf 46731190509573)) (lf 69823216672799) (lf 69825364418591) (lf 141304224686305)) (node (lf 1351717) (lf 1646665) (lf 9076870067985174806694) (lf 3342661)) (node (lf 1433647) (lf 53331750412361) (lf 69826572574823) (lf 98966515908636)) (node (lf 1499317) (lf 2040033) (lf 16980549861) (lf 15436415078))))) (node (node (node (node (node (lf 155655) (lf 16912810108) (lf 155655) (lf 155655)) (lf 2039989) (lf 6241869907) (lf 16443416757)) (node (node (lf 30238650327059) (lf 117661971955796) (lf 30238650327059) (lf 30238650327059)) (lf 105015844192430) (lf 140202833862875) (lf 3187075)) (node (lf 125905692598437) (lf 468414498119122952) (lf 66528037642343) (lf 3342663)) (node (lf 3154436111) (lf 62127843418185) (lf 69826438291535) (lf 116558702215196))) (node (node (node (lf 4630814725) (lf 139650057355316) (lf 4630814725) (lf 4630814725)) (lf 16845856923) (lf 53332555767885) (lf 8523833403)) (node (node (lf 120409073885339) (lf 136353804124246) (lf 120409073885339) (lf 120409073885339)) (lf 1630403) (lf 15101305041) (lf 3293461)) (node (lf 127004935774343) (lf 1794255) (lf 136904835899593) (lf 3211615)) (node (lf 7583703087) (lf 8855446076609906966728) (lf 9372026984762365821102) (lf 1597470))) (node (node (node (lf 9887797112474236461060) (lf 13423370312) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 68723570810925) (lf 139103322218709) (lf 141304224719037)) (node (node (lf 990895282651873420) (lf 138553766936676) (lf 990895282651873420) (lf 990895282651873420)) (lf 125908377215173) (lf 468429893160960036) (lf 3195173)) (node (lf 10994736881380318609442) (lf 14027432077) (lf 2056427) (lf 3285391)) (node (lf 3691405331) (lf 51132995510293) (lf 9445818464107209818288) (lf 12080930868))) (node (node (node (lf 3422724115) (lf 16644595832) (lf 3422724115) (lf 3422724115)) (lf 4228309039) (lf 53332690001999) (lf 9445881521099734106334)) (node (node (lf 2214830097) (lf 139654083887216) (lf 2214830097) (lf 2214830097)) (lf 98531217785703672605851654) (lf 61029808136231) (lf 3309873)) (node (lf 7315234853) (lf 4058707078566841466894) (lf 132507057823917) (lf 13087408144)) (node (lf 1499191) (lf 15101255881) (lf 2023651) (lf 16912769148)))) (node (node (node (node (lf 1597573) (lf 13087703092) (lf 1597573) (lf 1597573)) (lf 4228358203) (lf 4501428942933745877018) (lf 17114783975)) (node (node (lf 47830836371463) (lf 14227955796) (lf 47830836371463) (lf 47830836371463)) (lf 4094042145) (lf 140202699579599) (lf 3260675)) (node (lf 125906229436549) (lf 14027399365) (lf 62129454227529) (lf 3260747)) (node (lf 4058562945784431820814) (lf 62127843385361) (lf 110621361578709332567638062) (lf 126454307012636))) (node (node (node (lf 1543577607) (lf 116560447045686) (lf 1543577607) (lf 1543577607)) (lf 4094124061) (lf 53332555702301) (lf 16980599003)) (node (node (lf 18143888236565) (lf 126458870415456) (lf 18143888236565) (lf 18143888236565)) (lf 46734412161093) (lf 106993846205060452603936802) (lf 3277079)) (node (lf 8486322024707295297670) (lf 5436448837) (lf 9150666052579048063176) (lf 3342687)) (node (lf 11216124826914795126800) (lf 6107603027) (lf 62129856946225) (lf 15033171998))) (node (node (node (lf 1171471) (lf 14362894422) (lf 1171471) (lf 1171471)) (lf 139100906021045) (lf 139103053717709) (lf 9445872513900345000124)) (node (node (lf 52229017165851) (lf 136354877866086) (lf 52229017165851) (lf 52229017165851)) (lf 7822338331541218279556) (lf 130307497435301) (lf 3211559)) (node (lf 1433763) (lf 15906611405) (lf 62129722662957) (lf 3187075)) (node (lf 12550856883) (lf 50583239688212) (lf 1007699) (lf 1335363))) (node (node (node (lf 3025491222364862709779) (lf 17047249022) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 8523341871) (lf 53332689936415) (lf 9445881518900173848766)) (node (lf 303139) (lf 127007083520135) (lf 495453140528185382) (lf 3211583)) (node (lf 12685025453) (lf 14966972615) (lf 139104127590605) (lf 123154966773776)) (node (lf 34088551858198) (lf 15101239497) (lf 2056403) (lf 1376323)))) (node (node (node (node (lf 1335443) (lf 123157382692916) (lf 1335443) (lf 1335443)) (lf 8254906427) (lf 9224371956933029675162) (lf 16577781943)) (node (node (lf 10256777031044682629126) (lf 138552693194836) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 4161142816) (lf 53332690051105) (lf 3350935)) (node (lf 1368103) (lf 745549) (lf 132506789404901) (lf 3211601)) (node (lf 12819226791) (lf 132506252353743) (lf 132507192058031) (lf 138548935098396))) (node (node (node (lf 4764917767) (lf 126456051843126) (lf 4764917767) (lf 4764917767)) (lf 68723570860061) (lf 68725718556701) (lf 16846119099)) (node (node (lf 51129505521685) (lf 136354475212896) (lf 51129505521685) (lf 51129505521685)) (lf 55530236715013) (lf 59930162520133) (lf 3195163)) (node (lf 11879653541) (lf 7315497029) (lf 1925227) (lf 3342697)) (node (lf 132503030833321) (lf 14430150867) (lf 508967238281003056) (lf 1925150))) (node (node (node (lf 44533509398543) (lf 15302418532) (lf 44533509398543) (lf 44533509398543)) (lf 139100905971869) (lf 8265136760400524181660) (lf 2089087)) (node (node (lf 34636696870935) (lf 16643981419) (lf 34636696870935) (lf 34636696870935)) (lf 56630151028807) (lf 9003056068993060733092) (lf 3162411)) (node (lf 1925307) (lf 5436465223) (lf 68726792429613) (lf 3342715)) (node (lf 29140480991253) (lf 51682885648454) (lf 679987) (lf 14362632278))) (node (node (node (lf 46731190509587) (lf 125357748158536) (lf 46731190509587) (lf 46731190509587)) (lf 69823216705567) (lf 69825364451359) (lf 141304359002337)) (node (lf 1368227) (lf 7896134315035445444742) (lf 8781695141208057757862) (lf 3227973)) (node (lf 15906218149) (lf 16040714383) (lf 9298240007368015970476) (lf 10469228572)) (node (lf 16577388711) (lf 2040021) (lf 9224480056518695862450) (lf 14362673238)))) (node (node (node (node (lf 2483101701) (lf 15772057652) (lf 2483101701) (lf 2483101701)) (lf 12685107355) (lf 53332555816989) (lf 8523849851)) (node (node (lf 10404369013426501156891) (lf 126458199326806) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 581699) (lf 436900847076114464) (lf 3326217)) (node (lf 10846928735012479320070) (lf 1695949) (lf 132506789404841) (lf 3244381)) (node (lf 16040583343) (lf 132505178579089) (lf 140203773452495) (lf 1376286))) (node (node (node (lf 13356032135) (lf 136351656640566) (lf 13356032135) (lf 13356032135)) (lf 4094009373) (lf 139103322218715) (lf 68727664902236)) (node (node (lf 103364630364300) (lf 15301697636) (lf 103364630364300) (lf 103364630364300)) (lf 97926090784102505085681668) (lf 57731139018789) (lf 3178785)) (node (lf 483373) (lf 3984911095072614285324) (lf 1007723) (lf 3309933)) (node (lf 3691421747) (lf 14698569875) (lf 132507192107185) (lf 17046683678))) (node (node (node (lf 114361021636748) (lf 1597547) (lf 114361021636748) (lf 114361021636748)) (lf 1564735) (lf 1826911) (lf 69827176546366)) (node (node (lf 53328528793629) (lf 17046683755) (lf 53328528793629) (lf 53328528793629)) (lf 56629748359175) (lf 61029942616135) (lf 3309867)) (node (lf 4094042157) (lf 7449731143) (lf 110016824881924623630434348) (lf 11275468816)) (node (lf 29140413874196) (lf 1108007568553951430) (lf 2007267) (lf 1335403))) (node (node (node (lf 46732801187861) (lf 131954818023496) (lf 46732801187861) (lf 46732801187861)) (lf 69823216607263) (lf 69825364353055) (lf 1157564759124410592)) (node (lf 55528894341157) (lf 44535120453701) (lf 1908841) (lf 3162439)) (node (lf 3288719399) (lf 62127843434569) (lf 62129856897103) (lf 100066027552796)) (node (lf 1499305) (lf 2040009) (lf 16980549845) (lf 1376363))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 17047027838) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 2039977) (lf 8255152219) (lf 9298276040562678857908)) (node (node (lf 47830836371475) (lf 123159530176596) (lf 47830836371475) (lf 47830836371475)) (lf 4228358193) (lf 140202833862871) (lf 3195139)) (node (lf 125906229469349) (lf 468418346611163144) (lf 62129454243913) (lf 3162443)) (node (lf 7449468967) (lf 62128917192781) (lf 69826438291503) (lf 117658213859356))) (node (node (node (lf 13221601413) (lf 12214362166) (lf 13221601413) (lf 13221601413)) (lf 9224227824150620029082) (lf 68725987057749) (lf 8255135803)) (node (node (lf 102265051635858) (lf 138552827412566) (lf 102265051635858) (lf 102265051635858)) (lf 1728707) (lf 1153045214564942032) (lf 3326229)) (node (lf 127005875364007) (lf 1794243) (lf 128108474212521) (lf 3244383)) (node (lf 3288702993) (lf 8265082710607389065360) (lf 9372022478413690945710) (lf 13422362654))) (node (node (node (lf 86321394720901) (lf 14227767363) (lf 86321394720901) (lf 86321394720901)) (lf 68723570810909) (lf 139103322218701) (lf 141304224653501)) (node (node (lf 120958896808076) (lf 139653278580836) (lf 120958896808076) (lf 120958896808076)) (lf 125907571875973) (lf 486444291670442020) (lf 3227941)) (node (lf 1433773) (lf 14832738501) (lf 1941613) (lf 3309935)) (node (lf 12282405043) (lf 50583239802948) (lf 9445818464106941382832) (lf 12214255651))) (node (node (node (lf 5570207763) (lf 16912449603) (lf 5570207763) (lf 5570207763)) (lf 4228309023) (lf 69825498701911) (lf 9445881521099734106302)) (node (node (lf 6509830173) (lf 138555109113976) (lf 6509830173) (lf 6509830173)) (lf 98531217821735768159698950) (lf 495453140528414790) (lf 3326257)) (node (lf 7315365933) (lf 14027448519) (lf 139104396091597) (lf 109960827043856)) (node (lf 34638307680279) (lf 1843415) (lf 2023635) (lf 17046986878)))) (node (node (node (node (lf 1204359) (lf 109963242962996) (lf 1204359) (lf 1204359)) (lf 4094124083) (lf 14967087323) (lf 17114783959)) (node (node (lf 47832447049751) (lf 15772319828) (lf 47832447049751) (lf 47832447049751)) (lf 4161241136) (lf 1008928926708973774) (lf 3293443)) (node (lf 6641602578041397330052) (lf 1044949476249747652) (lf 66527500738633) (lf 3293515)) (node (lf 11879702695) (lf 62128917192721) (lf 110621361574202983892762670) (lf 15771861020))) (node (node (node (lf 2617319431) (lf 117659958689846) (lf 2617319431) (lf 2617319431)) (lf 8389107771) (lf 68725987057693) (lf 16980598971)) (node (node (lf 51129505521691) (lf 15033262176) (lf 51129505521691) (lf 51129505521691)) (lf 55530505183301) (lf 15504023779) (lf 3293463)) (node (lf 97318121824421) (lf 6241787981) (lf 9150634525732254580904) (lf 3228003)) (node (lf 97318524493969) (lf 5704933395) (lf 62129856716849) (lf 15301640222))) (node (node (node (lf 113809185431687) (lf 15033172035) (lf 113809185431687) (lf 113809185431687)) (lf 139100906021021) (lf 139103053717661) (lf 9445872513899808129212)) (node (node (lf 34636831121431) (lf 138553901154406) (lf 34636831121431) (lf 34636831121431)) (lf 8412634141899923931268) (lf 9003074085041039229124) (lf 3227943)) (node (lf 1532079) (lf 15906480269) (lf 68727060930637) (lf 3219847)) (node (lf 12550824083) (lf 1098999269653364932) (lf 1007667) (lf 1597603))) (node (node (node (lf 14161240211) (lf 116561655005256) (lf 14161240211) (lf 14161240211)) (lf 8523341855) (lf 69825498701855) (lf 9408965512754617893054)) (node (lf 319523) (lf 127008023109831) (lf 135805726957799) (lf 3326271)) (node (lf 15906250925) (lf 16040714439) (lf 139104127590573) (lf 125353990062096)) (node (lf 30239925518358) (lf 16711950549) (lf 2056371) (lf 1597608)))) (node (node (node (node (lf 1597587) (lf 125356405981236) (lf 1597587) (lf 1597587)) (lf 4501284810151336230938) (lf 1810525) (lf 16577650871)) (node (node (lf 1269787) (lf 139652204838996) (lf 1269787) (lf 1269787)) (lf 4026925088) (lf 53332689952801) (lf 3178761)) (node (lf 30239724199943) (lf 745551) (lf 128108608659657) (lf 3342673)) (node (lf 11745419407) (lf 132505178595473) (lf 140203907735759) (lf 139648446742556))) (node (node (node (lf 4765048839) (lf 12214689846) (lf 4765048839) (lf 4765048839)) (lf 4094074925) (lf 105180088500219139439820828) (lf 2072701)) (node (node (lf 51131384602653) (lf 138553498501216) (lf 51131384602653) (lf 51131384602653)) (lf 55531042086981) (lf 59930162520101) (lf 3277083)) (node (lf 15637749925) (lf 5167947789) (lf 893035) (lf 3178861)) (node (lf 132503030833297) (lf 14698586323) (lf 508967238012370992) (lf 16107044894))) (node (node (node (lf 2951695233922430500872) (lf 15436636262) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 139100905906333) (lf 9298167940976811344028) (lf 69827243532351)) (node (node (lf 52231030431767) (lf 16644923512) (lf 52231030431767) (lf 52231030431767)) (lf 43435608825863) (lf 9003074083391570215076) (lf 3195179)) (node (lf 1053944579064430754) (lf 6376005711) (lf 110016824881924623630630988) (lf 85771570872336)) (node (lf 33538661720085) (lf 51682885648406) (lf 67076786634802) (lf 15033720928))) (node (node (node (lf 46732801122323) (lf 126457259802696) (lf 46732801122323) (lf 46732801122323)) (lf 34638307647519) (lf 69825364418639) (lf 141304358969585)) (node (lf 1466531) (lf 8486430125394151096454) (lf 9076843046387410583718) (lf 3260741)) (node (lf 15906349229) (lf 8781650092566125265038) (lf 9298226494919463764140) (lf 10940022812)) (node (lf 1107989974220161190) (lf 16711950537) (lf 16980582645) (lf 15033761888)))) (node (node (node (node (lf 4630585349) (lf 131953475846196) (lf 4630585349) (lf 4630585349)) (lf 16845873339) (lf 68725718605909) (lf 8389615707)) (node (node (lf 10404369013426366930962) (lf 14362173526) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 680003) (lf 53332622934048) (lf 3244301)) (node (lf 10847144907794593103878) (lf 1679555) (lf 128108608430249) (lf 3277149)) (node (lf 16040452239) (lf 132506252353737) (lf 140203773452463) (lf 12080021534))) (node (node (node (lf 1188959098322862084) (lf 138550679928886) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 8389107757) (lf 123709890977949) (lf 68727664902204)) (node (node (lf 120956816408716) (lf 15772450916) (lf 120956816408716) (lf 120956816408716)) (lf 97926681079912863791333380) (lf 59930162274341) (lf 3211553)) (node (lf 876589) (lf 14027432133) (lf 1941739) (lf 3342701)) (node (lf 3959857203) (lf 8043744303020015894674) (lf 9445818464107210014928) (lf 1376291))) (node (node (node (lf 1204243) (lf 16107044931) (lf 1204243) (lf 1204243)) (lf 4228341815) (lf 53332690034775) (lf 69827176415294)) (node (node (lf 2214846481) (lf 17047576702) (lf 2214846481) (lf 2214846481)) (lf 56630687948871) (lf 61029942616103) (lf 3326251)) (node (lf 7315267629) (lf 5302181903) (lf 110016824868412175078228012) (lf 98965710602256)) (node (lf 32988905898004) (lf 15101255893) (lf 2007251) (lf 1925283))) (node (node (node (lf 46732801122309) (lf 136352864600136) (lf 46732801122309) (lf 46732801122309)) (lf 96114251522628260181950494) (lf 105784551419033653416149022) (lf 1157564758855909600)) (node (lf 55528894275589) (lf 57729259987013) (lf 62129454243941) (lf 3211591)) (node (lf 4228259887) (lf 62128917192783) (lf 62129856897071) (lf 10469531676)) (node (lf 2039991) (lf 1117015867253227720) (lf 16980549813) (lf 1925288))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xa42314c53d0c51 0x23be06d88ed84ce 0xf52478c2d907a9 0x20ea479c2df08ca) (w 0x197a47ac8350a0a 0x23e613d88f78c3a 0xf1a47dc3ab07ad 0x197a47ec63d0b9a)) (q (w 0x147c18748ff8b9a 0x194c2ed864e9203 0x194e23788f88c9f 0xa0c333819903ed) (w 0x193c127825702ae 0x134c2ee84d88333 0x1a14361810289a7 0x13ca26cc0070d06))) (q (q (w 0x19722f4c5e90be6 0x17b433249038af6 0x173c0f649058bce 0xf5a484c65f120f) (w 0x6f40f6490b8baa 0x1922487c08f121b 0x244e2fe89118c56 0x190248ac3ab0791)) (q (w 0x23c1ec49178c3a 0x11ec1eb49198756 0x4b248dc3ab011e 0x244248ec19503e6) (w 0x205a488c5f70ce2 0x247e40f88230ac2 0x244a490c4ab09cd 0x201c40287f90ac2)))) (q (q (q (w 0x1c22491c7f31002 0x1d1439d49258e9e 0x249e1f887f68e77 0x18ac32649298fe6) (w 0x24b61d583d49257 0x24be10082051005 0x24c643983f3110d 0x24c41fc83f110dd)) (q (w 0x24ce28285b69263 0x24d643983e91131 0x24de1f383f910e1 0x17441ea4935926a) (w 0x24ee2e884c49273 0x196a49ec561099d 0x173432d493f8c3a 0xeac1e5494187aa))) (q (q (w 0x251630e865c9287 0x24bc3f482071041 0x2526315864a928f 0x252e41583f31059) (w 0x18744a6c2690cbd 0x254633a892a929f 0x24a35ac74f0d69 0x6f40ee49538d56)) (q (w 0x6240c281ea92ab 0x1e0c1fc87888313 0x256612e829492af 0x173c0df865b04fd) (w 0x25762b0864e92b7 0x2042348c6910d5d 0x1c3a357c5ff0bfa 0x51418d86dd0e56))))) (q (q (q (q (w 0x25862cc815692bf 0xd8e1af83631281 0x1b7a4a0c2290c99 0xf5236fc1450d2a) (w 0x174c262496391fe 0x9542ff864c92cb 0x25a62bd866092cf 0x25ae3f481fd1011)) (q (w 0x8044b6c1fb0fd5 0x1df24b8c96b12df 0x1ac24b9c77903fa 0x219400c46b18d2a) (w 0x7f441b48658fc6 0x81c41e49758ffa 0x7fc3f5497783fa 0x11442b3864e92f3))) (q (q (w 0xfa41fe88a492f7 0x21fc1f5887092fb 0xa040ab497d92fa 0x2606311865e92ff) (w 0xf2a4c1c62d0829 0x1b740a249858baa 0x1fdc10388b48dbb 0x26262258966930f)) (q (w 0x6660cc85e10c91 0x28e1de80a30829 0xf5a2f0c5790cc1 0x1e9400c498b91fe) (w 0x8e40ed47a58f36 0x19024c7c1bd131b 0x76a4c8c42f048e 0x38c3d54993837a)))) (q (q (q (w 0x265e13481ea932b 0x76a31ac6350be9 0xe2425049998baa 0x267611d86409337) (w 0x267e18d89250e81 0x9bc14a49a18b16 0x7aa4d2c0e31347 0x18ac33249a7837a)) (q (w 0x26ae3a586889353 0x15d24d6c0070db2 0x26be26784d502ea 0x936126825302ad) (w 0xc6c00389ab0e15 0x26c60de81d89357 0x130a4d9c74b0e15 0x119c1ea49b58b96))) (q (q (w 0x26e615883c6936f 0xf1a4ddc3ab136d 0x15b426749bd8556 0x270613489a6937f) (w 0x55a4e1c5d303d5 0x14a4e2c24f04ae 0x11bc32f4197832e 0x1a5434949c784de)) (q (w 0x4c609884d48d27 0xf1c34ac5d10981 0x272e0e685f49393 0xf1c4e6c2ab099d) (w 0x274630e863c939f 0xf224e9c62d0be9 0x275e21489d580fa 0x76a4ecc2b10799)))))) (q (q (q (q (q (w 0xca24edc1bd0476 0x171c2e083670ad6 0x5bc2df49dd854a 0x8ec148416f8b8e) (w 0x16fc0b7857693bf 0x63c099812a93c3 0x278e31981568267 0x18fa4f2c23b052d)) (q (w 0x68414b49e78aa2 0x27ae23487bc93d3 0x128a329c6530f3d 0x109c4ce49ed86f2) (w 0x1a24003499d8c3a 0x194c40446898d16 0x1a2e2a4863c8ca7 0x205a4f7c3b90c69))) (q (q (w 0x1d224f8c80f0562 0xac441549f38dbe 0xcd431e49f59066 0x27e6090815693ef) (w 0x128a4d6c9ad0289 0x173c0ed49fb8716 0x27fe0e785f493fb 0x512500c3890605)) (q (w 0x97433746d98db2 0x28162e584c09407 0x55a385c70b0635 0x1902125c2510496) (w 0x281e1e382518b9a 0x2826158850d0605 0x1e72505c98503b9 0x11c0634a0d88de)))) (q (q (q (w 0x28462b784d0941f 0xf1a509c5cf0cbd 0x1a0c0034a15884a 0x10a424f46838d0a) (w 0x278e2a289e28d0b 0x7c250bc3bd0be9 0x18ac3334a1984ce 0x4ce07a81329437)) (q (w 0x1e7a50ec3ab07b1 0x98c4f94a1f84f6 0x196c32f818b0b16 0x28864cd87f093e7) (w 0x1902511c4690f41 0x1aca512c1db0b9e 0x119c40346b38e9a 0x11a43cf4a278fea))) (q (q (w 0x16c02483a49453 0x18644a34a2b80b2 0x28be071879c945b 0x275a518c08f0f75) (w 0x1f40ed4a338756 0x28de13389a6946b 0x28e62a882450c7d 0x1c9251dc08f0f79)) (q (w 0x120c492c31b124a 0x87610e825a947b 0x18cc09582810cdd 0xf52140c0f5029e) (w 0x81c3f54a3f8b9a 0x38c3cf4a4183fe 0x27ae23389ea9487 0x18fa522c1b900b5))))) (q (q (q (q (w 0x151c2684a478476 0x292e04787ac9493 0x1eb24c3c619130d 0x9bc32f4a4d946e) (w 0x174c2614a4f88f6 0x171c1a185c094a3 0x139c2e586628687 0xf642e884e68cc7)) (q (w 0x295621a83c894a7 0x13a252bc59f02ad 0xdbc2d24a598956 0x16142c3895e8b4b) (w 0x29762e884ea94b7 0x23e252fc4af09e5 0x152431f4a6188f6 0x299652e83d894c7))) (q (q (w 0x13c2533c2d907b5 0x15843254a698af2 0x13ec2f5866694d7 0x183427b4a6d8c1a) (w 0x29c630984fa94df 0x13ca349c693000d 0x184c27b4a738c1a 0x1eda53ac4af0a2a)) (q (w 0x25fa53bc83b011e 0x15ec2da497f8506 0x29ee2bc866e94f3 0xe342dc4a7d84ba) (w 0xb6425584ea94ff 0x2a0e30e8a4e9503 0x1e7a534c2d114d1 0x1f452a4a8588f6)))) (q (q (q (w 0x2a1e25784f094ab 0x19b4334859913c5 0xc6c4d986f49513 0x17ac26b49b3857e) (w 0x178c3364a8b8c92 0xac4462466b8cd6 0xe40cb466d9102 0x65e2a085a68073)) (q (w 0xbda2d1c5410b45 0xaa425842f7854a 0xbd615282f48963 0xb321dfc2a7077d) (w 0xa8c16742cd8546 0x4ae07a812a859f 0xbe2096c0f50259 0x14fc2b942f9854a))) (q (q (w 0x15d629f85748ae7 0x4422bbc53f0aed 0x3cc087411181e6 0x44e0798112821f) (w 0x16922d3c0f51239 0x14dc2ab45a58a82 0x157e29b855e8aaf 0x156a2aec5370ab9)) (q (w 0x14dc2ac455b8a6e 0x476077811c8ab3 0xb0208fc0ef023d 0xa6c15f42c18536) (w 0xb8e14e82e2857f 0xb92173c29d05cd 0x3b408042e5853a 0x163629c858c8203))))))) (q (q (q (q (q (q (w 0x163a15ec29b0579 0x14e42c5458f8a72 0x12b629d84ac8b17 0x2842081c0ed0205) (w 0x140c540491d8bf6 0x28660478a189423 0x2772540c5fb1515 0x11dc1b1414b8296)) (q (w 0x277629c8a5a86c7 0x256a0ccc62b0331 0x3b426c495b837a 0x1366347800681db) (w 0x1a343c687000d 0x1b540a240078d1a 0x1a3e36b81448d1b 0xc6a0a2c6db0289))) (q (q (w 0x1c2418d46d58e0e 0x1b6e386831a8daf 0xc6a383c70f0635 0x1cbc256431b8e22) (w 0x1c3639984ac8e13 0x18a2256c7310959 0x1d54314470f8ea2 0x18a63a986288e23)) (q (w 0x1bf2354c74d0d51 0x1d3434646fd8e9a 0x1b563a686d48d1b 0x1c6a362c74f0d89) (w 0x1d3c343471b8e9e 0x1a3e3a7868e8d0f 0x1a8a36bc74f0dad 0x1d2c36346a38e96)))) (q (q (q (w 0x1b3e3a586ce8d8f 0x1c0237ac74b0de9 0x1d2c38447018e96 0x1bde3a286f68e13) (w 0x512003c745000d 0x1d1436d41458e8a 0x1a6e395869a8db7 0x1ae2352c72b0d49)) (q (w 0x1cac37c46b98e56 0x1c0e39587028df3 0x1ca2390c72b0e41 0x1cac26c47298e56) (w 0x1c1e395870689b3 0x1b2a377c6f10ddd 0x1bc435d46cb8de2 0x1b4e37886d28d77))) (q (q (w 0x1a9a34ec6f10d39 0x1bc437546a78de2 0x1b9e37886e68dd7 0x62191c3230031) (w 0xa8c00c42a7854e 0x1bc642e80188547 0x6214cc2990031 0xaa400c42a5854a)) (q (w 0xc7e18f80188553 0x62193c3270031 0x215400c472b8fde 0x1cc642280188e5f) (w 0x62399c8490031 0x21b400c474590d2 0x1d3643080188e97 0x623a7c84d0031))))) (q (q (q (q (w 0x215c00c47519052 0x1d5642880188ea7 0x623f7c80d0031 0x1e0400c47658eca) (w 0x5e00b83288033 0xca23c0c7cf0651 0x4c194400d801a 0xca63ef87808027)) (q (w 0x1bc2258c0f90961 0x1f3414c46f18fba 0xaa607c82a88533 0x12b2386c0f10e19) (w 0x3c438444ad81e2 0x1c263e0872a81e3 0x1cc2395c7d90e5d 0x1f4c399472f8fa2))) (q (q (w 0x1cce3f287448e63 0x1d323a2c7e70e95 0x1f543a7474b8fc2 0x1d3e3e487508e9b) (w 0x1d523a8c7db0ea5 0x1f143f747538fae 0x1d6e3ad87648eab 0x66200cc7770031)) (q (w 0x174c0ee41998c22 0x1e06133890e8ecb 0x1e523e7c96503b1 0x26b23efc2390476) (w 0x21923f7c1c1037e 0x235c0068013002e 0x20a611c8296901b 0x2116133808f03d9)))) (q (q (q (w 0x2126091861509ed 0x172431781b504b1 0x17ec2b0864f0c92 0xe6c2df484d8a46) (w 0x5dc32648518ac6 0x243a42bc57310ab 0x9bc148485d84f6 0x21a603e83ca90c3)) (q (w 0x257a436c23910c1 0x131429b815f066a 0xb6440c48d78986 0x16442e04a5b901e) (w 0x6741424a8b8a3a 0x2a3631589a90cd2 0xf6c1d982db0d11 0x11cc3834a8f87ae))) (q (q (w 0x15ec40c4a9188f2 0x99c4204a93903e 0x1e0441d4a9584de 0x6ac14a4a97903e) (w 0x207c28588169533 0x231c28588e49537 0x20cc285883a953b 0x220c28788c6953f)) (q (w 0x1ebc28787a69543 0x142c28888749547 0x20cc287882a954b 0x140428588ca954f) (w 0x8ec120877a9553 0x215e42b86489557 0x2ab63d382671055 0x2abe407850f102d)))))) (q (q (q (q (q (w 0x2316462850f1101 0x29fa558c24111dd 0x8e44774a7f8a22 0x164409184f29567) (w 0x184429184af156b 0x2ae615583ce956f 0x2aee0c8819b00b1 0x26ae1d783ad1355)) (q (w 0x76a55ec3890611 0x18ac3344abf930a 0x2b0e23089809583 0x2b161bf83870635) (w 0x127a563c54b0b65 0x11743324ac988c6 0x14e42da4acb8af2 0x1cf42af4acd8a6e))) (q (q (w 0x7140f64acf8e0e 0x2b4e20c83c695a3 0x106456ac461093d 0x2b663078ac095af) (w 0x7b2564c4191591 0x18bc3264adb8baa 0x9240a286e895bb 0x2b5620e8ad48dd3)) (q (w 0x2b7e13d846f0cc1 0x2b86255857b09cd 0x7aa571c04700b9 0x4c3a24ae58b9e) (w 0xf22573c8df001a 0xe1c2514ae9882e 0x2bb613a865e95d7 0x14dc29e863f11b1)))) (q (q (q (w 0x2bc630e8a6295df 0x175a579c53d0c79 0x18843204af58386 0x19ba11ac23515ef) (w 0x60432e4af98c1e 0xa6c1e34afb82fe 0x6043304afd853e 0x1cdc2ae4aff82fe)) (q (w 0x57c1988b018daa 0x14dc5804b038a6e 0x5f45728afa9603 0x1a343704ae582fe) (w 0x1c4e36a8712960b 0x57c2ae4b078722 0xaf434986fa9613 0x26a2585c29b0046))) (q (q (w 0x19cc56c4b0d8ce6 0x5fc0be81f0961f 0x2bce29b8af29623 0x2bda589c15d0c85) (w 0xd42754af7845e 0x6040be8a58962b 0xf3415b89aa962f 0x139a58ccafd0792)) (q (w 0x2c761ad8b1b86c2 0x1b8a58ac0331629 0xcc45844b1f8d12 0x2c8e2c885c69643) (w 0x1c2a592c4ab0981 0xce42644b2786f6 0x17bc3264b298666 0x1b7c39f4b2b83c6))))) (q (q (q (q (w 0x196a584c5371612 0x197a596c53d0a72 0x2c2a597c2630c4a 0xce42604b0b878a) (w 0x2cae2ff8b2a9663 0xc3a599c4ab1629 0x8a41484b358742 0x2ce6326825d166f)) (q (w 0x11ac25083590cb5 0x15540ae863e9677 0x2cfe1318290967b 0x2d0631c84b70bad) (w 0xa8a5a1ca050c7d 0x9841484b458052 0x1ad404d4b47845e 0x15544da8b3c8137))) (q (q (w 0x5c009872a8d6b 0x57c58949b5801a 0x2cf612e865e9627 0x27225a2c0f31689) (w 0x19ba5a4c32d0662 0x9ac14a4b4b8c36 0x14dc29d84c0969b 0x2d46312865c969f)) (q (w 0x25225a9c5971351 0x2d562ff82530ad2 0x1d5e3ab844f0ee5 0x17fc3b9c6731255) (w 0x2d5e08a81f69257 0x2d66196833111f9 0x2d6e383873d0ab5 0x13ca5aec7490b15)))) (q (q (q (w 0x2cfa5afc51b0b22 0x49c2794b3f845e 0x19cc5aa4b618b2a 0x34009874c96ab) (w 0x257a5b1c8a1002e 0xeb41e34b65965e 0x2da6317865096cf 0x2d125b5c59509f1)) (q (w 0x11843834b458026 0x11843854b6d88d6 0x100c2414b6f88d6 0x2b4e1d68ad28907) (w 0x2b9e46f801715cd 0x127a5b8c417093d 0x10bc24f4b73884e 0xf742f884f696eb))) (q (q (w 0x2de6213883e96ef 0x2dee21385491391 0x12c2484c2691211 0x6742d144b18a86) (w 0x2df630e89028a87 0x2dfe2b3844d1225 0x2e06237826f0cc1 0x2e0e181835b0941)) (q (w 0x2e0a5c2c6cb0201 0x68c5a64b8386f6 0x2e1e231879c969b 0xa525c4cb110529) (w 0x99c3dc4b17962e 0x2c6e16a8b1a9717 0x2e3615785530981 0x47a5c7cafd108d)))))))) (q (q (q (q (q (q (q (w 0xb541814b918d9e 0x2c7658e84a09727 0x1cf2171c03705c5 0x1be62ad82bf0df2) (w 0x2e561e481670046 0x2e5e2a982b711f9 0x19025ccc15b0359 0x2c140d64b9b8c3e)) (q (w 0x2e760968138960b 0x2e7e132811903d5 0x139a5d0c11b03dd 0x2c745d1c35906aa) (w 0x2e961688302963b 0x12825d3c7410b19 0x151c3214ba988da 0x2eb60b281009757))) (q (q (w 0x2ebe2c8851b09e1 0x115a55ac51d1569 0x1e7222bc45b0642 0x1ab4049445b88d2) (w 0x24408f4bb1800e 0x2ed607386849767 0x24fa5dbc2690521 0x184450d4bb98af6)) (q (w 0x2ef633d86489777 0xc125dfc5610c91 0x151c2694bc18562 0x2f162a384c09787) (w 0x2f1e3fc850b1001 0xb562be82d509cd 0x1fea5e4c08f11f5 0xafa5e5c7f10a12)))) (q (q (q (w 0x20025e6c6830de6 0x2f463fd8bcf8a0a 0x200252eca5d11e1 0x11a42504bd38a22) (w 0x12bc2684bd581c6 0x2f662c0865a97af 0xd925edc1651601 0xac4262436386c6)) (q (w 0x12ac27f84c286cb 0x106c22f849e97bb 0x8fc589829697bf 0x2f8610387ec9627) (w 0x2bf25f1c26910d5 0x23c3d14be5884e 0x2f9e14f829d07b2 0x6f42eb4be99096))) (q (q (w 0x2fb6150829f17d7 0x28025dac4671769 0x2fbe14d829d0a22 0xa420a2c1450e1d) (w 0x1924114867317c6 0xf9c425470f8ca2 0xe8c2534be397ce 0x2fce10087ec97e3)) (q (w 0x2f8c4134bf59016 0x2fe6133890c97ef 0x2f9442383e317d1 0x167417484f097d3) (w 0x16443324bfb8c1a 0x2f9c4134bfd8c1a 0x15402d876297ff 0x1340d084a106f2))))) (q (q (q (q (w 0x99c14a809701b2 0x5f40a2404d81c6 0x6f44d3822b0bae 0x211c5f28bf31016) (w 0xa54148815d07c6 0x99c071804d08de 0x21643e5829f0f46 0x13642783190542)) (q (w 0xa8414f821115e9 0x2ffc026884a80ab 0x1364138be3104e 0x6f404bc07d1319) (w 0x1d8e2148b8e8633 0x1942266c4cd079d 0x175a57ac5fd089e 0x2e3e150829f0c36))) (q (q (w 0x2c225f1c6c70205 0x131c02a815d0a16 0x1f2c14a8291098a 0x15618982a10536) (w 0x127a189c23b03b1 0x88c3344be581c6 0xa745004225844a 0x38c14a4bf38536)) (q (w 0x15842684c0184ce 0x301616684d49807 0x150e33285430cd1 0x211a4a7c467129d) (w 0xfa44214c0787c6 0x2efa5f7cbef1813 0x4945374bbf8bf6 0x1c2176c2ed095e)))) (q (q (q (w 0x1712038c1cb0776 0x5e42ba4c0b8322 0x303e25784d4981b 0xa3a535c5fb14d5) (w 0x18c420a4c1184d2 0x2e3c3284c13890a 0x279e11f89e6982b 0x6f460bc26903d9)) (q (w 0x6ac1c685b69833 0xe74024805c871b 0x18ac12a8a6a873b 0x21643e58b049837) (w 0x216607d84d28f97 0xa42582c59b0b81 0x2ffc4254c1d81ce 0xf1c4234c1f87c6))) (q (q (w 0xa6c14f8417183e 0x219c5f48826983f 0x3022433cbf7109e 0xa8414d84c10a1e) (w 0x2f844318bff1096 0x38c1484be98a8e 0x199c3d1825d1843 0x28d43bf89c50b32)) (q (w 0x244c32788470452 0x1f34315860f0ce6 0x307c5fb884f10b6 0x6f45ff884b10ce) (w 0x17f460a4c23904e 0x209c0de8867183e 0x61c0eb8054982b 0x198443089c10796)))))) (q (q (q (q (q (w 0x211c3d1846f01c6 0x213c14d829f182a 0x9a4433863717ee 0x218c5f48c2310d6) (w 0x1f2a02ac82717c2 0x76407487a382b6 0x27140bd8291051e 0x28d45f6877f0c4a)) (q (w 0x2fdc427885b0f9a 0x9a42d481bd10ce 0x209c5f48c2310d6 0x212c60380550452) (w 0x2fcc604405597fe 0x213c02a885f0a16 0x218c5ff884b17ee 0x1d8a02acbf517c2))) (q (q (w 0x1d8e5fb884f0782 0x30202ac05510a5 0x211c3b1877f04aa 0x212c60f804d07c6) (w 0x1e8a026c86717fe 0x2704074828f02fa 0x8a40ec870f04d2 0x2e3c43586510c4a)) (q (w 0x202c0de8c2317da 0x209c5fb884f009a 0x217c2b085fb183e 0x212c5f7886700aa) (w 0x213c5f0886317fe 0x7f43f6404d97ee 0x19442a385b880ab 0x1d8e2fd893c8e1f)))) (q (q (q (w 0x19223bfc67b12b9 0x17ec31585610ce6 0x209e06d886c8f47 0xfa429c4170ca1) (w 0x12245a9469b8d36 0x15602a804c90bf 0x1cc2433c90b03dd 0x223c009800d002e)) (q (w 0x97c03089ac90db 0x24f60f58b9f03de 0x27142ca81b10b81 0x183427849ad8c9e) (w 0xce4201831a946b 0x272e30a89ca96a7 0x2e3e2c8860d09f1 0x2f86139827912bd))) (q (q (w 0x472087c029021d 0x2fa627384eb030e 0xb525f6c4af1091 0x38c3ac42d58a0e) (w 0x27145b4475981d2 0x1fc3494b6982ae 0x109c5034bef80ee 0x142428888ca97e7)) (q (w 0x2eee4bf8bba97eb 0x19240bb821902ad 0x1fbc0ed4bf78c9a 0x2ffe12286408fdf) (w 0x3861c580e10941 0x6f40e080251761 0x2ec61e281db03be 0x2fb22b8c57109ad))))) (q (q (q (q (w 0x2f8c36c4bed8a32 0x2fbc204871097c7 0x138c2eb81db11f6 0x5943214c078756) (w 0xc6c36e84311813 0x1fc03b8bef09b2 0xd6c60381db03b2 0x287427185d70812)) (q (w 0x512603c8fb0756 0x102460382370476 0x28741d584e30bae 0xdd42d1414591f6) (w 0x30240ec45a3833e 0xdc1ec4c07848a 0xb92604c09103de 0x119c4c54c1586aa))) (q (q (w 0x1c1c3144c1f84d2 0x297e0938a5e9847 0xf1a612c7010e85 0x8043df485390a6) (w 0x30a6085891c984f 0x30ae2c8860d1435 0x105c2a382290ca1 0x3a425185b9052e)) (q (w 0xc0a1c7c1ab071e 0xd241664c2d866a 0x1874233865a985f 0x30ce21389149863) (w 0x16325b5c12116d5 0xdbc17a4c35933e 0x30e64248c3789e6 0x30ee1a781790ae5)))) (q (q (q (w 0x175a575c42515d5 0xcbc21d4c3d8c46 0xd542e689b6987f 0x185452f4b3b9676) (w 0x31061bc84a094bf 0x309c3e180ef146d 0x1f0e01482cc81df 0x1722613c5690c9d)) (q (w 0x1f1a621c5670736 0x1efc3cc81fd01de 0x12b615084ac81df 0x1c32078c2a101e1) (w 0xd3c606470d8542 0x1efe2d88b208f33 0x2cca3e3c6731855 0x183455a4b218a02))) (q (q (w 0x30363398c1a956b 0x2daa5a9c53716a5 0x13fc5704b6b8a3a 0x2b862d88b0289ff) (w 0x2d32581c431172d 0x14dc5674b4d81be 0x1ad60ad86b4959f 0x13e24d6c51d1359)) (q (w 0x2d2227ac4f50bca 0x10c45ac44f9865e 0x1064212831a9693 0x2cac2f684cc96b3) (w 0x954227864d0c9e 0x2d1600b8b44899b 0x4d418685c70b36 0x4442b982cf026e))))))) (q (q (q (q (q (q (w 0xf3c0ab80290692 0x18bc31680f302ea 0x2cac32785450bda 0x17f4227825512ce) (w 0x4de61d80c68223 0x1c342eb41758c9e 0x2240f38693059f 0xf5c47b82db05b2)) (q (w 0x3bc0f2804d07aa 0xf1c1d582b10566 0x3fc0ee41e78756 0x2cae0778bcc861b) (w 0x2fc25cbc6751351 0x6dc2e44bcd8cf2 0x2ba43244bf18ad2 0x306e1a387c295d3))) (q (q (w 0x26e41e58bef16b1 0x1f2c58f4c2b81de 0x13a23e5c0ef035a 0x270e0c0817f1386) (w 0x12ac58fc2d909cd 0xc0c1d48ab89877 0x22fc4da4ab987aa 0x15a4129864e917f)) (q (w 0x26d6017811c84a7 0x1b5c622c7250901 0x312616c83d8988f 0x1744157854b0981) (w 0x183c1dc83dc9897 0x2240e281ee989b 0x10c44fb83c6989f 0x31460c3858e93ef)))) (q (q (q (w 0x3bc34186a10101 0x24b41ab830698a7 0x11a4454492d85a6 0x119c3de4c5588de) (w 0x21f262acc550f56 0x2a9655288c10a1e 0x23c23d827b1315 0x295e2a08a569317)) (q (w 0x131426081650ab9 0x2446294c578ba2 0x112c3284c598112 0x183c24383dc98b7) (w 0x5f40c385b698bb 0x2f662e68bd898bf 0x16cc2db815f159d 0x318611f8640959f))) (q (q (w 0x7b40f580330129 0xcd42a6895e98c7 0x319607784c50986 0x319e31184710cb5) (w 0x257a634c70505c9 0x31ae077847108ee 0x1922636c50f0605 0x127a42bc8570ade)) (q (w 0x27ca637c4a1065e 0x3bc4ee49f381de 0x235e07788d693bb 0x1a341c0ef0d05) (w 0x3bc343400781de 0x26ae07789aa8d0f 0x1a22349c0ef0d25 0x3bc26c468981de))))) (q (q (q (q (w 0x1b7607786dc89b3 0x1b6236fc0ef0dbd 0x3bc34646d981de 0x1a3e077868e8d1b) (w 0x2c62547c0ef151d 0x3bc5b24b1981de 0x257e077895e96cb 0x2c2a374c0ef0dd1)) (q (w 0x3bc5844b0b81de 0x51607781449613 0x2f8249ec0ef1279 0x3bc5d84be181de) (w 0x1fbe07787ee9763 0x2f8a5f7c0ef17dd 0xdec4af40ef81de 0xfd41f188a497c7))) (q (q (w 0x31ce1f5888498e3 0x31d626c86d1023d 0x31de41985011069 0x1c7a63cc1fd107d) (w 0x31f661f8c7b8db6 0x1b7263fc26f1841 0x1b4408e4c8189b2 0x320e0308b1509b2)) (q (w 0x257a642c6c30205 0xf5a643cb07034e 0x31c46394c89811a 0x14642794c718c32) (w 0x1b22639c4af0246 0x1b3c08e4c8b89b2 0x11dc330411d8db2 0x323e1c485b6991b)))) (q (q (q (w 0x175c58c84071845 0x308e23386609633 0x5c00680130ea5 0xe642df4c919162) (w 0x1a4c18d4c938ace 0xdec1698302992b 0x2dd60738b74992f 0x269a64cc3891365)) (q (w 0x31a64dc11904f2 0x27e264ec17902ee 0x1c6421b49f981ea 0x8407644378daa) (w 0x269a64fc1d903b6 0x2f844af8945030e 0x9141198431083e 0x196c1ab85b29943))) (q (q (w 0x75c2644ca38b02 0x3296158850f0796 0x11dc653c2d307a9 0xb6c5f7870c9953) (w 0x1a1c4a94cab85b2 0x51c0a7825892a7 0x32be07e81d8995b 0x1c2a658c06118a5)) (q (w 0x162a659c46508be 0x1f45124cb58302 0xab464a4cb7886a 0x32ee2138be49973) (w 0x2e92639c61518e5 0x14542794ba58556 0x13cc01e84f0997b 0x1c2c38082e4997f)))))) (q (q (q (q (q (w 0x330e0c3811e9983 0x79e30e846703cd 0x31a2662c55112bd 0x18540fb4c698d26) (w 0x236c57a878e998f 0x134408784ce8f1f 0x236e04483d6821f 0x1ed2664c0db1345)) (q (w 0x284c0f54ccb81c6 0x333e42287b4999b 0x334636681610d1d 0x1e3a669c2670f69) (w 0x151411482390476 0x105c1e3453f8a7e 0x33560eb83cc8f1f 0x130a66bc0210201))) (q (q (w 0xa3a66cc16102ce 0x8dc36f4cdb8476 0x337e5ac8cdd8456 0x257a670c60109a1) (w 0xb6452e4ce3847e 0xb840488a6494bb 0x187c20f863c94cb 0x339e20b80c699cb)) (q (w 0x257a674c0fb03b1 0x187431f4ceb8afe 0x33be134866099db 0x77a678c41b13b9) (w 0x174458f4cf381f6 0x119c24d4cf591e2 0x15342a5895e99ef 0x33ee15883ca99f3)))) (q (q (q (w 0x2eb62628bad0981 0x33f623585850cb5 0xf5267fcb2109b1 0x340616c83b108e2) (w 0xe4a681c68d0e6d 0xccc25147138e26 0x128a682c3830612 0x341e1c182af1662)) (q (w 0x18f2684c26316a1 0x18fa685c61f0806 0xa3a686c6210466 0x344611f8d0f8352) (w 0x250a689c15f0b65 0xabc1814d158556 0x345e21284a2855f 0x8ac68cc1a512bd))) (q (q (w 0xdc3494d1b846e 0x84e109809c9a3b 0x16e268fc68f0d99 0xd6c1814d21865e) (w 0x347c08f4d2386ae 0x9b413186dc9a3f 0x349610087fe84c7 0x27da693cb211439)) (q (w 0x7f43ff49f78756 0x34ae1f388a09a53 0x34a441c81bd199d 0x34ac667cd25103a) (w 0x56c0ec48b19162 0x13a2696cc9f1a57 0xd644af4d2f8b96 0x23c48588449a63))))) (q (q (q (q (w 0x2443444d3388d2 0x34de12f86d89a6b 0x13a2532c11b14c9 0x22c269cc1830316) (w 0x34ee1488ccb9996 0x34f663180070d59 0x34a441c8cd31a75 0x2076692881c9a77)) (q (w 0x34965a6838112bd 0x10641bd817d12bd 0x127c2508c6f052a 0x332c458885b0a6a) (w 0x7f441c8cd3134e 0x333c45083e910f6 0x14fc447822b046e 0x14d63ff881d1a76))) (q (q (w 0x275a29fc2b11275 0x2be23ffc0970baa 0x333c45085410a8a 0x11bc46f853508ba) (w 0x5540a887b5050a 0x54669485351162 0x55612e8115134d 0x16da29ac07f0d11)) (q (w 0x32c22a0c36106ae 0x2cc1474545806a 0x24434947b5852a 0x20e633a8ac0903b) (w 0x216e15b8b31078d 0x24fa43dc4070bad 0x223e23b83d506ba 0x10e2170c2e11a4d)))) (q (q (q (w 0x26a2450c6db0e3e 0x10e2458c5910c1a 0x30541ea48df862e 0x2be620f8b9a9277) (w 0x127c1aa84190e15 0xeac25083d518de 0x305622d87f69663 0x332e328861b0cb5)) (q (w 0x234a667c6210c7d 0x9a432e4cd38b66 0x34a631485d69a4f 0x77a69dc32d0945) (w 0x172269fc23701fa 0x13d26a0c5610a42 0x18ac5df45e18bc2 0x35161178cce9a87))) (q (q (w 0x351e15982d31929 0x24a6a4c2110bad 0x2d644d986b10006 0x352e20c833300aa) (w 0x1ec21084331929 0xb4c389830880f7 0x14f429d85d68e27 0x35361fc87a6992b)) (q (w 0x16ca6a7c51b171d 0x2bb26a8c35506ba 0x188c18d4aed8c4a 0x354e330865f06ba) (w 0x1984311835d1141 0x32ac61e4d558cbe 0xeac15882ad1a8e 0x160c3304c3d80ee))))))))) (q (q (q (q (q (q (q (q (w 0xd5406784a09aaf 0x83432f4d599aa6 0x35645ac4d5b8c4a 0x354a6accb2d084a) (w 0x20ea6aec0cf065a 0x357e42089f51a86 0x14542c884af1469 0x1bdc16982be9ac3)) (q (w 0x10e438c871f0daa 0x1c1c25646f78666 0x358e16982d90e33 0xb4c6b187071a51) (w 0x359e19c855e9acb 0x35a6218841f0e15 0x35ae439844b0f05 0x35b62b0852109a5))) (q (q (w 0x35be130826b0db1 0x36246fc31111bd 0x85a06cc183030a 0x2caa0c2c0cf0192) (w 0x35c61e483cb0666 0x84620382110e21 0x1eda6b9c3350c85 0x175a6bac7bb1a86)) (q (w 0x76a6bbc1eb042a 0x351c0e08d651a92 0x2fbc1e583ab1ac6 0xeac20c842516b2) (w 0x1e8c40f4d4985a6 0x358e41288171046 0xf1c1ea80230a89 0x151602a83ab11f6)))) (q (q (q (w 0x359633a86731165 0x25741148cf31501 0xb6c6a34a818ac2 0x8644b04cf3855a) (w 0x5c42f28a891352 0x14846b684cf01e6 0x18ac53585610bf6 0x2345f7496182a2)) (q (w 0xab4679831b07b2 0x11e423980770756 0x35b619a85b89a8f 0x100c45083391a41) (w 0x35b418d4d218a82 0x2341ec4d6d958a 0x35ee0e086929af3 0xf626bec08900d9))) (q (q (w 0x8543884d7f8112 0x269c276870d0bae 0x164465e4215837a 0x311265ec60d095e) (w 0x1fc4d986d71a8e 0x11e404983d8988b 0x1c18d86ad06b6 0x1fc02a83ab17de)) (q (w 0x11e43d6400780ee 0xb6c6bc84808d5b 0x436b89b30e4a 0x35e62f584ce8e4b) (w 0x2e5a03dc07500f5 0x133a6c0c60d0b3e 0x2245684d838a2a 0x8c6798c6895a3))))) (q (q (q (q (w 0x361e00d83089b0b 0x2e605c80b50521 0x17ec6c1c4af1b05 0x205c40c891f103e) (w 0x55e0a881569b13 0x27120ccc1510331 0x54412549c582a2 0x26be0a889ae8497)) (q (w 0x25fa4f0c15113c1 0x544126497f82a2 0x360a8800c849b 0x5a009c1510025) (w 0x5445fb401782a2 0x2eee0a88bba97ef 0x2da24d6c1511359 0x5445a24b6982a2))) (q (q (w 0x5460a889f8968b 0x163a4fcc1c31aed 0x34ec18d4d778302 0x154629869301ce) (w 0x1844a94d3b8046 0x1840404d8b80aa 0xc6c4d986a71892 0x1d526c6c02300aa)) (q (w 0x99436e4d8f801a 0x364e2c88a349b23 0x2f844af8271188d 0x365e03d83ca9b2b) (w 0x19441a78c9d0ae5 0x1d3a2b9c0c71256 0x15ca6ccc00d002e 0x15ce12a862b0bfe)))) (q (q (q (w 0x3400b80130ea1 0x367600887a49b37 0x2fbc6cfc1bd1811 0x128c5758c989b43) (w 0x4c6c74c998536 0x56c6b64d8f802e 0x367c0ec8bef193e 0x368e03b83ab037a)) (q (w 0x367600a800b1b39 0x148c082856509a5 0x4642bf84ec9b4b 0x1202655ccab095a) (w 0x1c226d3c311062a 0x5d26d4c00d002e 0x17642fd8b970b76 0x129c315864d0c9e))) (q (q (w 0x36861d58da08b77 0xa5434480911621 0x1b726d5c26515a2 0x31244d94dad9626) (w 0x36b657b8dac9b5f 0x20143f58db19b56 0x2fa658a8be89b67 0x1d844fa85291669)) (q (w 0x15543214b358556 0x1b746c685d70c52 0x97c144811f09c6 0x7145688c4f04ca) (w 0x1a8c3678081000a 0x117c2328cb30e0e 0x40a6c6c0e70046 0x301c3638db5897e)))))) (q (q (q (q (q (w 0xcd42e78cb303b2 0x1fa411d86430c82 0x5fc1484db7900a 0x20fc11d8dad052e) (w 0x36b44114db99012 0x2bf46dc8da11b56 0x24541d583c70046 0x31646c683d89b5b)) (q (w 0x190a6ddcda11b73 0x202441f8dbd8476 0x190c14489069b7f 0x208c62c8dc193ee) (w 0xf1c19a802315fa 0x36f43dd4dc38756 0x39c6dc4dc39b86 0x119465987071b66))) (q (q (w 0x241a6d9c02308be 0x190c073828918b2 0xcb419a89f70946 0x7ec4b888051b66) (w 0x8c57e81d10402 0x156a483c3ab078e 0x173c60381d9097e 0x31e46df823b0c82)) (q (w 0x39c6dd81fd12e2 0xc6c383873d1b5a 0x7f422f84651966 0x245401189071b6e) (w 0x36ce1d583c715fa 0x128c6df80e71b85 0x37026dcc32d066a 0x37061d583c7066a)))) (q (q (q (w 0x40c6e1c5cf03b1 0x8ec2a485510c82 0x202441f8dbf1076 0x97c0a245519b76) (w 0x24340f78d8504ca 0x241c48a414587b2 0x16a40738550920f 0x1c1c6d986c71b5a)) (q (w 0x117c2328cb30636 0xeac1e3802315fa 0x5122a8c907122a 0x5160de80770756) (w 0x36846b6828d1b45 0x241c6dc85509b47 0x24541d583c708d2 0x241c0fe8db68aa3))) (q (q (w 0xf1c57e80230aa2 0x2022a8c3ab122a 0x99c55886a715a2 0x7c2483cc470636) (w 0x1a8401b868d04ca 0x1c32558c08118a6 0x99425a84e30dbe 0x1945688c4f0bae)) (q (w 0x90462c83d91562 0x10246858af918c2 0x34741ec4907920e 0x99c0478a1915a2) (w 0x36c2558cc470636 0x12046e087270e52 0x173c120884518b2 0xc4401189f70c86))))) (q (q (q (q (w 0xeac1e38335062a 0x241c23c879c8623 0x1342a889710402 0xeac1e3802303a2) (w 0x1352393caf7122a 0x149c11481e30be6 0x190c3f581070c06 0xcd418888331056)) (q (w 0x154439382b7055a 0xaac48a81d1009a 0x303a393c3ab078e 0x8044024c0f8a32) (w 0x146441a47278e4e 0xd6c1b084d309ce 0x3ec25f8c451066 0x2be42e785cb03b2))) (q (q (w 0x36fc11d85470c82 0x1342a887eb1012 0x1c9c1e382ab0792 0x12fc64f4d0b8756) (w 0x36f411d8c0703b2 0xf2403b8d9f037a 0x1e7a68ec3ab078e 0x34744838dad88f2)) (q (w 0x8c02685511a16 0x2bdc1d583c9078e 0x36f418849078e4e 0x154448383351b7e) (w 0x1c9c1e383c9009a 0x56c14743118756 0x12b2483c1d9193e 0x18a436c85d70232)))) (q (q (q (w 0x7a4483822b046e 0xfe433684b3042a 0x2ac41ad836107b2 0x136434488b70756) (w 0x1cb40de88451b4e 0x342e271811e842b 0xf4c0f681ef04ca 0x3ac53f858c9b63)) (q (w 0x5940f4829709da 0x76464f890702b6 0x8dc36e4a7f837a 0x2e7c53f8db38456) (w 0x19b444084b3095a 0x175c6d883d907f2 0x1b4410a83170812 0x1a2426c88450d82))) (q (q (w 0x36846cf81bd0e92 0x208c45b807d00ee 0x1342a88311107e 0x1c9c1e483c70046) (w 0x9043bc42158756 0xc5e0fd82148623 0x12fc393cdc30c81 0x1fa46de823b1b6f)) (q (w 0xc1c3f84db983fa 0x134c01687fb0a2e 0xd8407d83d909ce 0x31140ec835b06ae) (w 0x2be400385cf0b96 0x8ec2a383350c82 0x7943f487f91b7a 0xc5c6dc82ab15fa))))))) (q (q (q (q (q (q (w 0x85448a83ab078e 0xc5e10a81fd0aa2 0xc5c2a8cc791009 0x134a10ac21503ca) (w 0x34a218bc5230ac2 0x2b441ec8db104be 0x20462c800500ca 0x56c46b406580aa)) (q (w 0x70c4af8cd9052e 0x36ac69d8c090ba6 0x1fac03280e700ea 0x8c0e882150c6e) (w 0x117c2328707122a 0xadc65986cf0d46 0x80402a83ab078e 0x7c401b8d3a91af))) (q (q (w 0xcd42dc828b15a2 0x200464c84971b1a 0x1de462c8c0d07b2 0x119402a81d1042a) (w 0xeac1e3802308be 0x2bf63fc8807122a 0x26cc622c2db07b1 0x128c69d832d0122)) (q (w 0x1fac57e80e700ea 0x117c232805503a2 0x24541d583c70046 0x2ac246bc20111ae) (w 0x1e74239c47908e6 0x235c02a83ab0fd6 0x2bf615b82bb0402 0xf1a66cc4ab0989)))) (q (q (q (w 0x1fc257ec3ab15fa 0x6a42af4d2987f2 0x2e5c2bc85b30b6e 0x1a243fd87390c1a) (w 0x18dc17e82db05b2 0x363448c879c9b1b 0x363615680551002 0x29ac11488ef0f39)) (q (w 0x1de403a8d291b1a 0x1fe431586751312 0x8c22e88070fee 0x363642287bc9313) (w 0xf241e382011311 0xeac46b8afd12de 0x258246bc1fb042a 0x368403249618ce6))) (q (q (w 0x1c1c18d86a30d9e 0x117c23283ab1966 0x19415b87ae80cb 0x8c02686370156) (w 0x11a41d583c9078e 0x2402351c2151446 0xde41ec881905a2 0x34ec251809105c2)) (q (w 0x39c03a87e913e2 0xadc18d80651b42 0xaac02682150c6e 0x235c1e483c70046) (w 0xb8622f84650756 0xb8440b87ff0f15 0xb8646b8a230d46 0x314a351c6190411))))) (q (q (q (q (w 0xa2c56881f1006e 0xc3c1d0881f0b72 0x1d7c29383d905a2 0x29da1d0c80f18b2) (w 0x368c0a287a712c2 0x3a435183a11b3e 0xcb415683350946 0x18dc22e80ab00ca)) (q (w 0xf1c01182ab009a 0x119423483ab0792 0x85446b8a2308be 0x36ba0a2c2e10966) (w 0x34ec1968d890122 0x39c03a84a31932 0xaac31b83ab0ef6 0x25843c840758046))) (q (q (w 0xab425187831b46 0x1d43ff8065065a 0x288c17084b3028a 0x18dc22e846508be) (w 0x8c155804d042a 0xeac46b83c9078e 0x20ac6a387a080cb 0x134404883107f2)) (q (w 0xeac46b83c9078e 0xfe44f8407580ca 0x34a43fb4145902a 0x22cc45888ac85c3) (w 0xd8449083a187f2 0x1a8e6b2845d06b6 0x10242eb84ab0741 0x11746b286a3188e)))) (q (q (q (w 0x27e436c43a1908a 0x6940d484b5023e 0xd842a085b31242 0x16d2351c35b06ae) (w 0x9940d289a7030e 0x76411582370db2 0x10242eb84b50972 0x12d60de86a3188e)) (q (w 0xd6c1b08921023d 0x18a4623814113f2 0x50636885d70812 0xe844398d6b0b75) (w 0x76411484b51aca 0x11744dc81410972 0x1a2405582150c6e 0x1b446d0872d1b4e))) (q (q (w 0xf1c0118d9f09b2 0xeac1e48077009a 0x19403a81bd108a 0x5140de88450f5e) (w 0x1941d588d7078e 0x11cc3cf414180ea 0xeac40b82b7028b 0x1f442287748743)) (q (w 0x1340a083a1037a 0x235c1e483c70046 0x50603a80650756 0x150449681ab007d) (w 0x16cc2bc866a8743 0x32b41bc854717ee 0x18ac4a884a70c92 0x24462244738cea)))))) (q (q (q (q (q (w 0x203c1568144896b 0x8c026881507f2 0xeac46b83c9078e 0x1b620a2c07500ca) (w 0xf6453f822b046e 0x175c6d884ad1956 0x1f41d08c470812 0x1cb46d386890e92)) (q (w 0x1a5c0de88451b42 0x136436886830d7a 0xe8603b83ab1b3e 0x18a631b844b1ae9) (w 0x29ac18b822919d1 0x35943d686290f22 0x369c595879d0742 0x1f403b872d108a))) (q (q (w 0x5146d08d9f037a 0x19403a81410966 0xaac02682150c56 0xeac1e483c70046) (w 0x1d60de8d8c80cb 0x19446b88251082 0x1d603a882480cb 0x1e720a0c6731001)) (q (w 0x856234814583fa 0x32421d0c1fd0fed 0x15a44bd864f0886 0x1e244bf8597138a) (w 0xa0c6b287d71166 0x1a8e0f289708c53 0x7f417046bd80ca 0xf1c35e81451a8e)))) (q (q (q (w 0xeac10a8055122a 0x8043ce406580ca 0x16d235ec469042b 0x61c14788b18c76) (w 0x1fda46bc95f1622 0x8fc36e49018402 0x10c45488291169a 0x1af4480492d81be)) (q (w 0x200468888d68d7b 0x70c496875d179a 0x11741338a19108a 0x10c423c8403082e) (w 0x8bc14848d7811e 0x180c0838c0e845f 0xa3c45887129203 0x47c4a18b110036))) (q (q (w 0x100c16c82b318a2 0x1946b486cf0862 0x235a389ca1d006e 0x13403289710402) (w 0x1de2458c6bd042a 0x25444b3822911de 0x201431585ff0cea 0x25c41008065082e)) (q (w 0x7ec10a86bd1162 0x1c4c0e1892c842b 0x1d1c1338a19108a 0xd6c3838c471562) (w 0x109c20183ab07b2 0x1e7a35ec0650862 0xfe440786bd011e 0x19421388151016))))) (q (q (q (q (w 0x28a440a46bd842a 0x24643cf4713842a 0x16ea458cd8114b6 0xf2a2ddc675138a) (w 0x100c558807b0566 0x36b421983ab096a 0x203c248880b0ef6 0x854389806507f2)) (q (w 0x1c4c1fc88b10b76 0x105c22e86bd1046 0x25ac10a87c500ca 0x9146ca407b842a) (w 0x3684487899304ee 0x109c1d042158636 0x1c4e25f87248d7b 0x311c10a86bd1061))) (q (q (w 0x109c42784310806 0x55a35ec07b00ca 0x1af2392c1b1036a 0x1ab603284270d5a) (w 0x1a2456882131af9 0x36840ee83cb004a 0x1aec1d58d9f037a 0x1af60a287a08427)) (q (w 0x2d64212870b0426 0x10a4201805508ca 0x22c6032807b08d2 0x7040ed822b1631) (w 0xf2c15d84ab0d12 0x24661d0883091af 0x9ac4af492d9162 0xa5c14881bf02b6)))) (q (q (q (w 0x8e403e809703be 0x2fbc1e5496181b6 0x311c24083330e5a 0x84c38e44818806) (w 0x100c24088df0e46 0x2114109c3ab1b3e 0x6f404b81bd00aa 0x19435688b1125a)) (q (w 0x348c415448180f6 0x134a356c3c507f2 0x20d441588330a2e 0x139c1838547097e) (w 0x174c07d802d0c7e 0x77c1558bb10b9e 0xf6435683cb03b6 0x311c1ad835706c2))) (q (q (w 0x15424884030756 0x8ec03284310902 0xfe441546ad80f6 0x2341ec82db0e3b) (w 0x1a4a396c3ab000e 0x704012863f0e26 0xf2c0ed81df0b9e 0x1ab423c831b0e5a)) (q (w 0x100c1d584310476 0x1ec24080550922 0x359c2d946ad80ca 0x1c7c1b081a90e76) (w 0xac421c88a11a42 0x100c20b83331abe 0x20d2389c82b107e 0xc0c16c85bb1b02)))))))) (q (q (q (q (q (q (q (w 0xfe41bc882b0e26 0x1ab441f8675094e 0x124420b845d0f92 0x1ab6032848100aa) (w 0x2346224145828a 0x76c1598d7a8e27 0xeac38980070796 0x1e02a84790636)) (q (w 0x8ec00381fd1a51 0x12040a284030862 0x1e356806500f6 0x19d456082830b75) (w 0x7f430887c1100a 0x105c22e86ad000e 0x1e4b980650902 0x1543ce847912c1))) (q (q (w 0x27d42fd8472828b 0x20fc33a83f91abe 0x21a40a281fd0f92 0x1c05584350866) (w 0x100c20b845d0756 0x120403d81d100ca 0x100c23c8214800f 0x51621881e5009a)) (q (w 0x353210acb411685 0x8ec1ec8bb11a46 0x10c40a28c4706b6 0x120424880650806) (w 0x79402683ab1b3e 0x175a0a2c07b000e 0x1c4436684339a16 0x1fc03b8da10d0e)))) (q (q (q (w 0x9dc13883330796 0x243c45081ef07b2 0x5141098479011e 0x120424880650806) (w 0x1340de83ab1b3e 0x51603d800703ca 0x1b0c2eb84b90205 0x35f434986830e22)) (q (w 0x9411880b10486 0x10d44aa81db0796 0x6f4026814500fa 0x1ec00381e51b3e) (w 0x1e03284030756 0x201c032c1fd1081 0x201a058c00700f7 0x2c403a80070402))) (q (q (w 0x1fc6c54007800e 0xd448a8be50163 0x51647d83ab07aa 0x1512109c2b11a91) (w 0xeac1e4849f01ce 0x286c1b9848e8463 0x15a40cc42439582 0x9de047879c84e3)) (q (w 0x1a4c25c82110bad 0x11ce0128d710423 0x352416982131855 0x64e0c9824c8427) (w 0xe64649864b0b92 0x84a23cc5ff0ace 0x2552109c4270756 0x6f44c983cb08e6))))) (q (q (q (q (w 0x76c186821088e7 0x5a2108c3cb03ba 0x8dc2a680fd0352 0x1142eb86270db2) (w 0x1a7c1c88b9f0956 0x1c5c634831b037a 0xbf40a286891656 0x8c5f7832d06aa)) (q (w 0x8c407380e900c2 0x127c48a849b078e 0xeac1ea803500aa 0x7ec3f4404591f6) (w 0x19cc13841698fd6 0x9c6100879e8463 0x23ec4b8808f0f3a 0x4c00c4391800e))) (q (q (w 0x269a00cc00d002e 0x16dc0d2828b023e 0x20145188c788903 0x1c02288fb084e) (w 0x29640e68b568a8b 0x15e42cc87fb02ae 0x1fe44bf8bbb0f8e 0x1f043398d430462)) (q (w 0x15fc27442318c22 0x8dc4af809f01b2 0x7743b281df037e 0x1aec5f783cb004a) (w 0xd5456286891982 0x38c5ea80871662 0x1fac11888010f3a 0xeac1ea803500aa)))) (q (q (q (w 0x109420c841711f6 0x9dc02284290ef2 0xf5447d80350426 0x1c02283910756) (w 0x310204fc54500aa 0xaac59a830f01d2 0x38c59840d98a52 0x18403f80b10d12)) (q (w 0xeac1ea803500aa 0x19cc6a180d884ef 0xf2c0fe882b1076 0xeac1ea82d104ee) (w 0x353c0aa87c681b3 0x79453b87b102ab 0x2d6447983ff011e 0x364044847317de))) (q (q (w 0x124430c83d10782 0x84c213841705a2 0xeac1ea88fb006a 0x15400380450722) (w 0x20ca06cc09f0a8a 0xc3c660852711ae 0x1284598837906aa 0xf2c15583d505a2)) (q (w 0x235c6a545458756 0x16dc1ae8cc10e16 0x38c24c8bb1051a 0x109c20c803500aa) (w 0x151224cc3cb084a 0x20aa2a2c05503fa 0x12642a2869f83fa 0x1094213841904ee)))))) (q (q (q (q (q (w 0xf5447d80350426 0x15402283910756 0x27e00380d9013e 0x1b34479835d0901) (w 0x1a1c5ac8ac51662 0x11cc03f8bef0d12 0x106406c809f0112 0x23ec01a8213084e)) (q (w 0x1141c883ab07aa 0x1032022c055000e 0x6844ac409f8c3e 0xb4c6798d9681b3) (w 0x35c2109c4210756 0x94679863f097e 0x77c1e585cf0382 0x11ce57c83ab03b6))) (q (q (w 0x2462240c1fd1061 0x8dc6574499808a 0x327c11586dc8a8b 0x23ec52584988d5b) (w 0x233a24cc045000e 0x16ea336c66d17da 0x35a41e345bb9b02 0x1aee1d582d319e6)) (q (w 0xa5c14881a71add 0xfe434f471f81be 0x3aa39dcd290e5b 0x56c14b805780ae) (w 0xd541af8c9f02c6 0x7645d88d69042a 0x1cec0de808f1a3a 0x1a6435f86bb0082)))) (q (q (q (w 0x1dc03f86870d12 0x295411d8af908e6 0x3ae01a80550756 0xb641058a570ff5) (w 0x6940d48d290dba 0x20045dd85790b6a 0x6641188547193a 0x20143bc86750896)) (q (w 0x1c7a10ac7c10fd6 0x27121afcb4d1b66 0x12bc4a884f70242 0x183422585fb0a32) (w 0x29b40cd805a88e7 0x95c0a8859f035e 0x16a40ba824f138a 0xc2419783790726))) (q (q (w 0xd7c3e4803f0ec2 0x11cc41989f51372 0x112c16c82d3106a 0x20fc3be882b0cea) (w 0x1f416883ab0f92 0x2fbc38b868909b2 0x15403f86870d32 0x8541fc81fd00ee)) (q (w 0x136403e80eb1b16 0x15403b803500fe 0x16ee22585ba842b 0x3040ba82230f8d) (w 0x269a35dc9c502ae 0x1afe08f86dd04be 0x1aec327856902e9 0x151435f817b138a))))) (q (q (q (q (w 0x6f43d884730f5e 0xb646ce844b0cea 0x13641688a310f4e 0xd403f86870d9a) (w 0x1e741fc807700aa 0xf5410a808f01d6 0x1c47d84990756 0x23c3ba80450722)) (q (w 0xeac1ea807d042a 0xe4424c800711f6 0x4c6d44215808a 0x16e43a08d768d77) (w 0xacc17e86870b66 0x151c6a882e105b2 0x1de411881991002 0xf2420b803500aa))) (q (q (w 0x19d43e082150796 0xeac1ea80eb100a 0x1141c8800711f6 0x84c69441998932) (w 0x1fac3ce80870332 0x8541e4803500aa 0x1c47d83ab07aa 0x7f43d041998932)) (q (w 0x8c60098d988427 0x20d2170c66d107d 0x1df43e489f508e6 0xbec16c82e103fa) (w 0xeac1e582d10e5a 0x704679872c85c3 0x66417080970842 0x23ec1ea80eb00aa)))) (q (q (q (w 0xf240228499000e 0xe441d582150796 0x9411b80ec8333 0x2244aa81db0422) (w 0xf241e58199037a 0xf5401a80eb042a 0xe4424c805511f6 0x11600383ab008a)) (q (w 0x1140038a3b11f5 0x9940d28294800f 0x201c003806481db 0x11ec3ce4007808a) (w 0x6660c1811e808b 0x2122022c045000d 0x10ca108c7510a3e 0x7b40f7865704f2))) (q (q (w 0x247c29185c0842b 0xc12170c81f102e 0xe4615983cb0036 0x361a210c2b31971) (w 0xb942c583cb070a 0x1a1c38187490572 0x1b3436886d30dae 0xd742728187023e)) (q (w 0x2243308ccd0c46 0xf5401a8269129a 0xae600388fb0756 0x1163f6804512e2) (w 0x84615482110e5d 0x78a219c15b052d 0x160c32e424b8496 0x116100804488e7))))))) (q (q (q (q (q (q (w 0x216a24cc32f0611 0x262c3cf466d8956 0x116003804512e2 0x1afe003847b0425) (w 0x1c5e32e8cb5051d 0x1c7e33d8395094d 0x1c23d86bf0f39 0xc1c2da83928d7f)) (q (w 0xa3c01680e50cb2 0x56c0b183d90176 0x108467980a102ca 0x77c0e081bf0206) (w 0x1141d58239012e 0x1c541e2847b08ce 0x1b2c36d86b70dae 0x11dc23883330636))) (q (q (w 0xac4159829b000e 0x2ee5f687b08143 0x98c6358afb051d 0x946da41639a7e) (w 0x8ec31f81df02ca 0x1ade2c185b48727 0x6fc0128163057d 0x8e404b81df0b9e)) (q (w 0x1c1c1e280450142 0x11dc19986d50de6 0x228414d800708e2 0x11dc23884670666) (w 0x35a2050c29b000e 0xf1c03b807f0d12 0x1b1c1c941638796 0x58c30e83c51ad2)))) (q (q (q (w 0xf5401a893f06ba 0x32021c9c3ab00aa 0x2ffc6ad807700fe 0x62c1c989170792) (w 0x23ec1ea893f006a 0xeac30e88f700aa 0xe4e35f8045000e 0x12666a9803f0931)) (q (w 0xfe4415826f06be 0x136434486930d32 0x1fc01a89530d0e 0x23ec1e583d500ee) (w 0x1afc02280070756 0xf2a36dc1fd00aa 0x1b6c41888fb04ee 0x1afc02283ab03fa))) (q (q (w 0x254c3498d5884ef 0xf5403b807f006a 0xeac02a88fb0796 0x1b6e35f8045000e) (w 0x8dc0e086df059d 0x9b43118bb112a6 0xeac6aa86f704de 0x2cbc01a83330536)) (q (w 0xb3e16c82b10566 0xa6c41382391761 0x15842fd8d788def 0x1bda38acbbf0a46) (w 0xf5400382cf006a 0x11435f88fb0756 0x70408181dc859f 0x2ec44a986cb046e))))) (q (q (q (q (w 0x1141678bd516b2 0x23ec01a83c50536 0x1c65482b10566 0x1afc1d583d505fa) (w 0x1bde4ee8660859f 0x31fc5d8472d84c6 0x2284383872d046e 0xd416f83330536)) (q (w 0x19841448bb08e5b 0xd541ae8bd50942 0x9da396c72d1982 0x1c7439dc393059e) (w 0x2cbc396484983fa 0x10a420c83330536 0x23ec1ea872d806a 0xeac39d88491062))) (q (q (w 0xe4c35f8045000e 0x103213bc1fd04ee 0x10846a985cf01aa 0xf1c1568ca9187a) (w 0xf5401a8bef00ee 0x20c206ac3ab0792 0x35441583f9028a 0x24541ea80350162)) (q (w 0x15435f800711f6 0xeac022827703fa 0xd7c34c8498828b 0x1a2426c868704de) (w 0x1dc03f8bef0162 0x1c07582cf0796 0xf5401a87ed008a 0x1afc0a288fb0756)))) (q (q (q (w 0x3ae0a28d290922 0xf2405880d51a51 0x1fb4022800701d6 0x23ec1d583d5006a) (w 0x40a06ac6bf028a 0x3ae0ee81db02c2 0x33cc5ac81c10d96 0xeac65482b30562)) (q (w 0x1b6c39683c50832 0xf543f68007084e 0x3543fb86bf11f6 0x9de0a280450756) (w 0x126c5f78d5d0161 0x9dc1e383c9093e 0x11400380d50fee 0xeac1ea80350fda))) (q (q (w 0x35635f814511f6 0x175c3868ca5195d 0x195c139868f16a6 0x7b436686d30306) (w 0xf4c16c821503de 0x79402681bd0756 0xcbc181414588ee 0x1a4c210831b04ef)) (q (w 0x5141ec83910112 0x79402683ab1b3e 0x11dc238804501aa 0x138c1724145800e) (w 0x1b4432b87030bae 0xf4c10a81ef03da 0x15c14a421588ee 0x15e1348ae50312)))))) (q (q (q (q (q (w 0xb3e48382370d59 0x10402b811f0cda 0xcec36086970d9a 0x1a0c34384d9065e) (w 0x58c03f88a10d12 0x27040f2804d0796 0x58e0de809704d2 0x58c0508ca11761)) (q (w 0x11c442e81e5009a 0x8541ec808908ee 0x1c0de8d9f028a 0x28606a83ab008a) (w 0x5164d38cc30cc1 0xae400384670141 0x28606a81e5009a 0x6f41348057059d))) (q (q (w 0xcdc19681e5009a 0x108418d8041056e 0x2174233847108ee 0x368403e83c7000e) (w 0x1a5c34486c109b2 0x1346cf807f0d06 0x2841e4807703ca 0xae402280d50756)) (q (w 0x1e06a81e5009a 0x1c3fe82011035 0x175c0de89748083 0x1c29d853d0756) (w 0x30dc27b40078082 0x1162d284f28083 0x2af202bca5b07a9 0x2282050c01b0046)))) (q (q (q (w 0x117453d40d58666 0x856082891c82c7 0x27ea15cc59509e5 0x11a45f242cf81d2) (w 0xcde33d8bbe865f 0xcee2b0852309a1 0x1a2a1afc56f02ad 0x109c0f34391940a)) (q (w 0x13441a4857483cf 0xe4e61784d08693 0x126632e857909e5 0x1eb2271c03718d1) (w 0x109c1e446579236 0x1afe08c84e88d5b 0x153c66246c18afe 0x1cb648d879e8db7))) (q (q (w 0x197239dc5cb18c9 0x317c63a4849830e 0x22c6003894690d3 0x271246bc3ab078d) (w 0x4241664915833a 0x16743068b96925b 0x158c16184d2928f 0x55c0a882b892b3)) (q (w 0x1c942cc82e092c3 0x18dc3e2824f138a 0x111c6c742e18b52 0x69435b4967887a) (w 0x25ae11d8af08d6f 0xf524b7c91b0f75 0x15e427a498985a2 0x13fe16c84fe93f3))))) (q (q (q (q (w 0x1ee24fdc2ab1785 0x288e41e8a058f02 0x1e82514c025157d 0x179426a4a319506) (w 0xd6c2714a4b8bb2 0xeac1ec88fb03de 0xc1401784ea89c7 0x29663c087ba94af)) (q (w 0x296e218841f12bd 0x288a536c0250795 0x288e00388b103fa 0x320249dc93b0935) (w 0xb444fc4a7b8236 0x29fe2f5821493f3 0x29b60ee8a6d1ae1 0xbb2548c0e91531))) (q (q (w 0x10944d942ed8a4e 0xf2c1e480030a4f 0x1acc3614ab194da 0x8ac0818419013a) (w 0xc044806d046e 0x29b40ed81dd0792 0x1b61d589d7037a 0x51204ec0010a4d)) (q (w 0x27044dd866109ca 0xf2c06a83c8828b 0x149e12f8d9081ab 0x17ec19b85eb0675) (w 0x26ee13789688d67 0x18b41ca839b1689 0xcdc359884d0e2a 0x213601f83088d67)))) (q (q (q (w 0x22824ebc9dd0cc5 0x27143264a6d870a 0x3cc19d87e095e3 0x2c46668811e95fb) (w 0xd9e1b68367094d 0x18ac33383731581 0x2cc604783d69633 0x25fa210c29b0841)) (q (w 0x16fa59ac7c70ad2 0x160439d4b4d8b26 0x2bb4330865f0b06 0x24ec5f787048e77) (w 0x300a49dc3ab0792 0x142c4554b578bf6 0x167c2794bb19166 0x300e1ae8d849787))) (q (q (w 0xb1e1638109181d 0xf443de8c551791 0x105c2f589ce9857 0x17ec2b0895d14d6) (w 0x11602284f6939f 0x3502617c5fb1185 0x4c3974c37873e 0x1fea61ec017001a)) (q (w 0x12f44a14c458a02 0x206a25ec00712aa 0x141445d4c5997d6 0x105c5404c659182) (w 0x55c0a88bc29503 0xb0c4df4bc38c1a 0x26fe2b481568587 0x32062b4816d0b81)))))))))) (q (q (q (q (w 0x177c2ed80a50829 0x95c2cc8bba882b 0x5c42684257938a 0x5ac26845db821e) (w 0x110c328416b821e 0x4544fc4c998c5a 0x6f4422879c9943 0x2542655c7eb194b)) (q (w 0x2d840ab4cad8896 0x16fa657c5eb0c5e 0x2a342cc823106d2 0x271412784510886) (w 0x15843e488410efa 0x2f5e28a8bd686d3 0x36ca655c1ff1955 0x18bc1af4cb989b2))) (q (q (w 0xf2404e83ca86bf 0x1144324409d9562 0x32ac3f44ab18ada 0x330e0df895e9957) (w 0x2714326835f0c9d 0x331620b8bf686bf 0x254442b821904b1 0x186c4a049518c56)) (q (w 0x33ce0d28db299a3 0x297a1afc44b06bd 0x15f46754a5f8b3e 0x342e655880299d7) (w 0xefa688c0e30f71 0x272c113806f0826 0x122c626406f839a 0xefe2908958844f)))) (q (w 0x217a209c3331615 0x1434625485f8cea 0x133630184cc92b3 0xcea4e5c67b1885) (w 0x3e457e433b8bf6 0x2c2e33d8c3695fb 0x2ac25b0c61516c1 0xab18bf6))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,66527433515093),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,981897982155915292),(28,13825794191),(32,609136625549358436973267959942),(34,628947897750361596845895303334),(38,1491011),(42,67),(43,69520614136170277178589236),(50,139649319157814),(54,136129065422604384577782614171630279229446),(55,41543324348218522390642658449754120375),(56,118209647952019),(58,1144013269855035447),(61,17046683702),(75,46732801359901),(77,14499546182396724600850),(78,1182075624587606478117804563423269315850682388),(79,4612109407376003186714),(80,4169432588350818263045),(81,9224371956933029240979),(88,25691666153878105062809606),(92,51131451678741),(93,8449500599101850173470),(106,20605184107795874617124120365495451668),(108,12819243040),(112,436900845800644625),(117,10773348928149528936452),(118,62126098341920),(119,32040223829836485148057604),(120,218259904036963),(128,1315079681447600132),(129,1315106069726666756),(135,604186074354943536044875022504),(136,9445872501803636400285),(137,1026919682631049348),(142,32038674285319895036256262),(143,1324114368627269638),(149,819750800968704134),(150,1035927981531652230),(152,73753035317191153525530791),(153,100067437764742),(155,8855504633851362640029),(160,1157565308946677872),(162,48851704951304102679599776764592037894),(165,633898146676441616215547707565),(168,1040433780048076967),(170,631425893486005651049986580533),(171,102266259734690),(177,9408965512751395758175),(180,11274731572),(181,604186074354943536044875063464),(183,9445818464106941382829),(186,77380587588826833874288797),(194,36874451373274902995132439),(196,30239925592079),(201,9335128965523971645602),(203,1144045712428351662),(204,1324114369768120326),(243,38388006895679902000422967),(264,490279570148915054280358805576),(265,11341840414),(266,9335097462319832473769),(270,1135011022027194523),(274,9445881518899099820187),(275,140202431144134),(279,68723637968928),(280,981897982156128310),(282,68725651234845),(289,633902378470275643323539177662),(293,73751153519583464705507485),(294,1139514621721690274),(296,68725651431484),(297,9445872508950931742893),(299,633902378470253106081599602845),(305,1819524075560099884),(312,11341824030),(315,3837341644433029382212),(320,631423777755100320911433457798),(332,80273342496835),(337,887298196832829572),(338,896305396087570564),(339,950348591616016516),(340,124804368744580),(343,3837377674879584247878),(348,74357830281905344559308966),(350,11953868503918762827780),(351,11953940561512800755716),(352,11953940565911115702276),(353,76473561146694288360972489),(355,9003051565391755419781),(358,954875284611965060),(359,53332488560657),(362,508963389319012425),(368,42540468506036743741594133699188523060),(369,12027664488512367419431),(370,12027736546106405347334),(371,12027736550504854511622),(374,9408879935013365555335),(378,963883583378350214),(379,1035941177416278150),(380,1035945575462789254),(390,454892702778163205),(392,92369446740029),(393,68723033915428),(395,9335137994714465509540),(396,46732935602205),(397,15053020595190753755202),(399,923326993851793540),(401,932334193106534532),(403,986377388634980484),(404,119860593524899),(407,53332488675359),(411,9335178533710396661980),(413,9335137994716478775460),(417,9445818464106941358256),(420,5111771407403501709985382514655396),(431,633901773675247882035317194909),(433,38387453479846891496267846),(434,3837377684775725768740),(435,1153045214430617799),(436,2854839792045893257415637404267495660030705692),(454,508967238012313617),(455,76473782561602588541460497),(456,37783101313563761207640132),(457,4949482416688578056022604863799428),(462,1085480221950582929),(464,15033884768),(479,1085493418036633764),(521,3431418694817707868166),(522,9039904516195933970589),(528,262470492295739760873408970758),(537,32988369035296),(539,2150173130585465956269840052797468),(555,1135030266232471708),(557,92365487071319),(569,572024230469156911),(572,5192923331761462132455273691259042),(576,123156644495414),(577,105785658223679725256687646),(588,609136625549358410580089585726),(598,222108194734179),(600,15436906723),(602,391858252457369607),(606,36573732677505322381123604),(614,9445872502353392214173),(617,1062977070777794724),(620,1823994134176776196),(625,16949421726364764853336076685865533444),(634,1071984270166769830),(636,468429892288651341),(639,4685981958111746515017),(659,1819512527802261548),(666,119989023840511190087385094),(671,3837377677628765970468),(672,508963938873499696),(673,633902378359595187678180262094),(674,55528894382125),(680,16912449590),(683,13429788193594314358860),(684,13429788193594314358828),(685,13429734148748914294828),(686,13429788193594314162220),(687,13429788191944442740780),(696,73752924623204367514050724),(697,9408979013656687059101),(698,1135039063399170220),(699,1135037413527748780),(709,13503521126143398363182),(710,13503584177088541343790),(711,13503584176538181550126),(721,131957436235919),(722,1144046262788087982),(723,126456656355462),(733,77078356093389130800840861),(749,604186074354943536045479067816),(752,70126220825214540153864254),(756,1071984270166614182),(788,5172640918832637084132904761294876),(794,74357940935341590908985522),(807,1153060608667254972),(809,6715425560590581243956),(811,8264713354956952477751),(817,38387453524891684802445374),(821,1153061708313116862),(822,3837386693624248025165),(833,1751936540138848260),(834,436900846605959197),(835,1769950938648330244),(836,1787965337157812228),(837,563017031214735452),(838,1751958533056086060),(839,1769972931565568044),(840,3318039),(841,1842008532686258180),(842,486445941139333188),(845,1823966645782102020),(846,3350793),(847,109962504765494),(849,1499188),(850,3318037),(851,3350805),(852,3186967),(854,563003285440184340),(855,139104663273524),(856,3350807),(857,5192923329040936284947636555161756),(858,563007134804353069),(859,572019282331631663),(860,3318043),(861,119860593524904),(862,442398),(863,4058752127208773836847),(864,4169432591651031146543),(866,3219749),(867,3252517),(869,3350821),(871,3252519),(873,3350823),(874,14352044320389790793794),(875,14499618272979467206722),(876,1783483730447679532),(877,2535581007852476998544656895000622),(878,1819512527466643500),(879,1842030525603495980),(883,3350833),(884,307041168527758110209454997532),(885,3350845),(887,3350847),(888,80273342496875),(890,3252549),(891,2576121063724932449364843182899244),(892,277331515718200808123054522372),(894,3187015),(896,3252551),(897,3318087),(899,14942340130748496445506),(900,92368775725188),(901,14610298737421724516418),(902,224307217989731),(903,5132068673496107718019775329861680),(904,15053110685878018850874),(905,391858252457172999),(906,77380587593330983257538729),(907,906210496653181138926179958844),(908,262474119626695511910847709250),(909,3219805),(910,123707272527926),(911,9335137992517187502287),(912,3318109),(914,1085469776657326242),(915,563000534983155748),(916,3318111),(917,1026900988382969956),(918,6641399871522575147060),(919,900800198816596040),(920,954843394345042004),(921,1134987379439861884),(925,172882219891470141420192829401150930583583),(930,1143994578694602878),(933,1080944183911415920),(934,963850593599782998),(935,819735405523927094),(936,1035908187637710950),(937,1008886589873487968),(938,810728206269186100),(939,8154420226473410658320),(940,9664471073),(941,657604719426961424),(945,9335137996365948010692),(946,54429382639636),(953,9408979022454189686972),(959,9335137994716412084412),(960,47832447229983),(967,121501739794500),(972,138554573168781),(977,1148557009375502556),(978,80273342496798),(986,34088081924117),(991,1639378441399312433),(993,954875284611965093),(995,1148557009375518910),(997,2271773491464582780496249394085892),(999,3837377668281373466660),(1007,138548934582325),(1015,2150098844208105591415719610859524),(1023,53332018634781),(1030,1117012568181407864),(1038,123615875086332472095555588),(1043,69822545387549),(1044,29140279623709),(1052,9408979023552627589310),(1058,47832447205407),(1060,572024227046481959),(1062,653663775765798617456075390980),(1064,77380144857964065217847501),(1065,626473226745202394264494555204),(1066,77380587633871627382128813),(1067,633901773896676373163666931885),(1068,1062977070777794597),(1069,3837377684775725842509),(1070,572004985123282975),(1071,9408979023553701355727),(1072,69823015157791),(1074,1116972980930379896),(1075,423386197419933718),(1076,2292169807571370293487072987627524),(1078,981901280825409620),(1085,441403896880578610),(1095,572025877991931983),(1104,2515281263158786803703400460992540),(1112,57180443811892),(1119,1026940575633997924),(1122,9298185943824139755625),(1131,50583374045252),(1133,423386199232012307),(1135,12839492374438441771036),(1142,32989040082975),(1143,32989040074781),(1144,463922444504809545),(1145,463924093772251215),(1146,8855473083358559150134),(1147,69827377741886),(1148,572025878461472799),(1149,51682885672982),(1150,563009333223923780),(1151,69825297276990),(1152,1040457421158785193),(1153,572024230469492798),(1154,1153061708313116883),(1155,247607957420766206619247853574),(1156,69825297047574),(1157,51682885394454),(1158,34088551882774),(1159,391847256133115935),(1160,1148557009912430812),(1161,9445881522748330311893),(1162,9335128966624020021405),(1163,69827377725500),(1164,15033172022),(1165,572004987136565279),(1166,9335097462319832473764),(1167,8744567407048492089396),(1168,495453140528439366),(1169,633891797232867035849656402004),(1170,12950091770787864870978),(1171,14295564384),(1172,11275075668),(1173,9408979020803512697013),(1174,69218825511269061470003365),(1175,1482872),(1176,6443139144),(1177,4464621033075656753200),(1178,6443155528),(1179,15100198984),(1180,54432134520902),(1181,16949624572749767481173605434639425542),(1182,17614360195764021198591594200123359236),(1183,69827377872990),(1184,9445872513900344999997),(1185,47834460618772),(1186,69827377872958),(1187,9408979015306290381007),(1188,9445881522748867313852),(1189,100061195862070),(1190,69827176415287),(1191,572025878663061559),(1192,348491518001460447786839492307983239905436),(1193,19949268407121976427069444),(1194,30240126828564),(1195,85768350007324),(1196,508962288800735305),(1197,787363113913812898912548536350),(1198,9445872508951536042172),(1199,262470492037476332793191841836),(1200,4990069519723467428909853051265186),(1201,572008835561603134),(1202,468429891147554852),(1203,9335065932723052249140),(1204,572019281996005438),(1205,572025879736918069),(1206,12148080694),(1207,9297731038477850157111),(1208,442420),(1209,10469425180),(1210,876598),(1211,11342381110),(1212,16711483446),(1213,9445872508949925167261),(1214,8053768264),(1215,1148522920622260386),(1216,69825297342526),(1217,9335052421375286984858),(1218,46733808001044),(1219,16711942240),(1220,109407715909714),(1221,69824827285535),(1222,29140413816852),(1223,30240126771220),(1224,563017030140600349),(1225,32989040254996),(1226,117654254436385),(1227,69822679760934),(1228,45633759518740),(1229,508960090515644448),(1230,572025878663045173),(1231,13540387581146570522690),(1232,2271904730338006202848682145497134),(1233,69822209851423),(1234,69825498316831),(1235,34088551882790),(1236,9445881522749001547998),(1237,262468981064678267941168398340),(1238,5192923329041194566386265514852509),(1239,623995533130310267332200071364),(1240,32989040255012),(1241,2150183033198643116711202311913476),(1242,1324087980348203017),(1243,572010484829143110),(1244,454914145604223049),(1245,572019281996005407),(1246,108308070047826),(1247,9335137999111840972962),(1248,69822679785510),(1249,3837386668333064380454),(1250,1139514621251829917),(1251,69827176439839),(1252,3984965149814021595204),(1253,9335137996365679403184),(1254,9003074085041039228997),(1255,633901773564580930591904145490),(1256,69827377856604),(1257,76473634987712128990462130),(1258,414377900465627165),(1259,172880724449102892452884916941992057323564),(1260,454914145604149268),(1261,68723168157716),(1262,314470321470415540720478142508),(1263,68723637919776),(1264,633901471333153050184327495884),(1265,1148555905367113890),(1266,68723033899040),(1267,68727664943149),(1268,11878760480),(1269,139644487065687),(1270,114905475416096),(1271,74357940935341591244529842),(1272,8412616116498780954676),(1273,314473646348532946167048814636),(1274,8412616117598292582454),(1275,563017029469773901),(1276,1044962118283944007),(1277,1044961018638082117),(1278,67623992074260),(1279,75566940623001156505264275),(1280,4169432588350818664516),(1281,9408965512754617892927),(1282,1116958684124471349),(1283,563000536661000252),(1284,4169419070955336572998),(1285,382843355278901268),(1286,92367500353631),(1287,990895282651799685),(1288,463926292795432998),(1289,69825297104947),(1290,436895898602676292),(1291,75566940623001157109170323),(1292,47832447107103),(1293,9445881522749001547966),(1294,47834460635158),(1295,810717756143362100),(1296,7379454296350136188960),(1297,1116985623300464725),(1298,563000534983155732),(1299,1144031964371361887),(1300,3136216737647807332357),(1301,594278926303840326246733062286),(1302,2039860),(1303,11275083809),(1304,819724959559114806),(1305,436896998315434013),(1306,9408911461862038323398),(1307,30240126844959),(1308,563017031214342189),(1309,1143983580423577623),(1310,2555846082063747991168796903096350),(1311,67626274054214),(1312,2039862),(1313,98962556485665),(1314,1085481870748164238),(1315,68727664902197),(1316,9003056068993060470893),(1317,1112516666678870180),(1318,1008859096780546086),(1319,69827176357919),(1320,486445941139071012),(1321,4058752127208035762198),(1322,562996688168853533),(1323,31435871780652443064893447),(1324,1134975281657208885),(1325,2535563671855448907461402672087084),(1326,3837386689776091471910),(1327,9408884439714383716527),(1328,572025877991710751),(1329,563017031214735420),(1330,468430991934283783),(1331,463922444504735766),(1332,9076843046387409870919),(1333,9445872513900143747260),(1334,168798831488399070400004514319924462108700),(1335,9408884439714182512806),(1336,8781690634858913120422),(1337,9408911461862038323366),(1338,8892371100950437871782),(1339,1080963973643952151),(1340,4685981960860727042096),(1341,17614360195764928077432756408097587204),(1342,9408965512753543241791),(1343,9335183032362221281449),(1344,633901773564567401644704571412),(1345,69827377684511),(1346,810717758291107892),(1347,9076870068535266418886),(1348,633902378211998707192077582498),(1349,77380661380311127124476073),(1350,77380661434359819607163062),(1351,119989355976491107170304004),(1352,62128917037073),(1353,8855473082259450224692),(1354,139650191056927),(1355,8855256909476329611295),(1356,62126567981073),(1357,8855464075059792781364),(1358,9372026978707803414633),(1359,8855464076159304409142),(1360,9371972920119112179817),(1361,1026930674324283422),(1362,1080989268317249641),(1363,8412616117600708796470),(1364,1080990362527146085),(1365,98966516506685),(1366,109963377180735),(1367,8412616116501197168692),(1368,9445872513899338244253),(1369,30240126787613),(1370,9408924972110828724393),(1371,9408924972111030050985),(1372,4949452701287430391396619166228550),(1373,105015105691788),(1374,4169432588350818648072),(1375,382843355748802580),(1376,9445881522749001416894),(1377,69825498669118),(1378,123314603042287727034376258),(1379,4169459613798752714829),(1380,436899197338517535),(1381,9445881521099733065823),(1382,62129588469808),(1383,20605326119329653072614739004164243522),(1384,47832917008403),(1385,53332421550148),(1386,572010485097168925),(1387,572010485097603104),(1388,9445881522747390746814),(1389,45633893752854),(1390,9445872510600199241915),(1391,572017632325591071),(1392,37480722203630075017445425),(1393,936845490053587077),(1394,69822679752751),(1395,1144034165945630846),(1396,633901773896676370955582980116),(1397,508960089911697440),(1398,69825297080351),(1399,16912310332),(1400,633901773896676362165463302301),(1401,8389484636),(1402,9335178530960543547549),(1403,8389361723),(1404,68725584339004),(1405,69827176046639),(1406,9335151505511535632496),(1407,69825296998447),(1408,307042983687519092713074475052),(1409,68726255427661),(1410,77380144848956864486310063),(1411,2271892346101135253292025345753104),(1412,307042983687456031321362907180),(1413,9335137994716411928752),(1414,9408979023553701462238),(1415,9408979020803647135934),(1416,262474118187664802384907116550),(1417,68725651120160),(1418,468430992672219143),(1419,3837386693622704234528),(1420,9445881522749001294014),(1421,3837386691975651647561),(1422,3837386691975785865248),(1423,4058752127208774099017),(1424,544992186538844167),(1425,77380661380308928101482672),(1426,486445941273698372),(1427,980480551227314684194674253890),(1428,468429892825489444),(1429,247610980104290664207699984388),(1430,8523702366),(1431,8523595835),(1432,423386199232012319),(1433,468430992873545735),(1434,77078356138431724748464290),(1435,12684083232),(1436,77380587633871626241040416),(1437,4685909891720273322016),(1438,105011884277854),(1439,69827377455136),(1440,37782953708079925550268453),(1441,4612172464368527114300),(1442,981897982156251301),(1443,68723436421151),(1444,68725181653069),(1445,9408947493956987895931),(1446,77380144848956866097184975),(1447,58830852235332),(1448,69826370846779),(1449,15053034108739421585474),(1450,1148557009375109293),(1451,9335137996365948010660),(1452,123314344747336099095494722),(1453,2271899778577775274351287710793772),(1454,15053047628335000698926),(1455,77078097884011393944461478),(1456,8892375605650314944687),(1457,981902380337037398),(1458,2576128491365168170659189658861612),(1459,50583642480708),(1460,626471413061253001856599474333),(1461,9076883578782177681577),(1462,122408425186410819356295234),(1463,119688342092277903713206338),(1464,121502545199136),(1465,563003286044188704),(1466,68725987065885),(1467,74357498236003469619675302),(1468,9297978721614351212598),(1469,37783101295547713162223684),(1470,572025879736934462),(1471,9445881522748665798861),(1472,69826371133471),(1473,3837359659931050475552),(1474,1842000837849948164),(1475,92365487071323),(1476,279253416621113366),(1477,136347495424055),(1478,4612154448320548937801),(1479,9408924972660920205478),(1480,1787985130246430726),(1481,3837386682078973206596),(1482,18611402971251436539972530031500501053),(1483,9408979023553500029150),(1484,11216124826914795069456),(1485,68725651497020),(1486,574473698178451860764287598726),(1487,56628540227631),(1488,463901001544548359),(1489,468430992672694351),(1490,896324634722041929),(1491,14462814868921438027822),(1492,436893149621911583),(1493,130300517253180),(1494,88255422209552704338296836),(1495,77078097884011393944461510),(1496,8855464099249048592480),(1497,88859811269309688327757847),(1498,572010484829167645),(1499,69823015346208),(1500,572025879736934494),(1501,77380661434355418943291554),(1502,76473782561672966145056988),(1503,9445872513900143747292),(1504,3837377677628094857224),(1505,631419546256495266526410383522),(1506,1067410293070250052),(1507,1080989266169765993),(1508,423386199433338911),(1509,1035937876733272169),(1510,9408924968812025708689),(1511,1080956277666685031),(1512,1080990365681393769),(1513,1080956277666685001),(1514,53332153073695),(1515,9003096605238333579428),(1516,572019281391935567),(1517,307042983687519092713074475045),(1518,508966138433806372),(1519,563003285842878496),(1520,2576128490155799620174094440783916),(1521,17614238560735380151456110419145769004),(1522,53332622934047),(1523,5839020087),(1524,88859885128367218314625047),(1525,549493036112338997),(1526,1040457421293019305),(1527,15089819494550180372486),(1528,77380587593332631719485585),(1529,563003285440069692),(1530,1080990362527146057),(1531,633901773896676362166604251298),(1532,30240126787606),(1533,9408884439714182586569),(1534,9445881521099398504670),(1535,563017029805056045),(1536,53330005327903),(1537,1237835655191506640813005993898652233241870342),(1538,4949482416688578056024804088381572),(1539,563000534513369133),(1540,391858251249369095),(1541,77380144857966262831538351),(1542,9408979020804116619421),(1543,9003051565391419875492),(1544,69823015346224),(1545,9408852908469007302810),(1546,123156577378391),(1547,69822679760918),(1548,69822679785494),(1549,995412079304810661),(1550,53330475188253),(1551,572010484828921878),(1552,53330475188255),(1553,572017632325853246),(1554,3006791),(1555,9445872508950931800237),(1556,9335097462319832539309),(1557,9371513496329654018103),(1558,4021858626415561875526),(1559,1139547061609234532),(1560,572025879535558743),(1561,563003285574426644),(1562,2555860942180513008015369606545454),(1564,40878466961410820634091620507504132230),(1565,4058752127208975425609),(1566,981897982156275784),(1567,105181121517887267174752284),(1568,114905475432480),(1570,1035920281392980069),(1571,2555846082366163931527589801771038),(1572,463918595878494230),(1575,47832447107091),(1576,13503584176538181550119),(1577,19949194611137382822494212),(1578,139652338819167),(1579,901257829432703996034072281156),(1580,6641377364520427208759),(1581,76473782561670216627486877),(1582,1148541614467727558),(1583,508963937866604583),(1584,68727664771117),(1585,84023517582450822507380754),(1586,8855473108647326589028),(1587,69826371084375),(1588,252563344724350999821138575364),(1589,2576128491667288936085707345477676),(1590,4464566973385440542788),(1591,53332622811168),(1592,16710811732),(1593,1071983720276615337),(1594,30830043577577798159613956),(1595,8486529194685113376822),(1596,138549807513654),(1597,12876304794493026664514),(1598,20605184100368234344513846969725632540),(1599,69825498415135),(1600,77380587593335931865112749),(1601,17282053276049279438216880597648973828),(1602,1747451633954234372),(1603,152464114477142015958780081212700852887598),(1604,423386199231815687),(1605,1319590975911280644),(1606,572017631654699070),(1607,4169459613798484222000),(1608,1008926177124515936),(1609,77380587593335931865243849),(1610,7181320242),(1611,3837359664329499680836),(1612,9335151509363181977757),(1613,572013781216305199),(1614,130306893258909),(1615,247607957346947703477347958790),(1616,1044962114592628775),(1617,4686022496006420889679),(1618,92364815654965),(1619,423386199232208969),(1620,572004986935435337),(1621,136901278629975),(1622,9408979022453115682973),(1623,5132071149981424160061995609325730),(1624,19949194611138482535448580),(1625,119687567288493311217205314),(1626,13503521126143398363185),(1627,562996686692458525),(1628,262463237855265752722788368388),(1629,563003286044188703),(1630,1148550411634647206),(1631,9076870068535266394247),(1632,2150187984958800258232302042628102),(1633,2150158270771006118239079124811820),(1634,633901773896676346222544699485),(1635,1040435979809603750),(1636,69822209843229),(1637,626471413061253009550160543838),(1638,572008833883758630),(1639,68726724984891),(1640,9445872510600198709309),(1641,8854932610720404930640),(1642,3394583752918373408805),(1643,1315079681447600149),(1644,468430992873914404),(1645,68723637919792),(1646,1842030525804879918),(1647,2150175606465360032561456914800686),(1648,8707908163813708046500),(1649,2535563670948496279326199804018734),(1650,68726725238869),(1651,103364630249565),(1652,90713736257586),(1653,2292187139941694766759676633104428),(1654,69827377856572),(1655,69826371108919),(1656,21104030009139818081447655068085469228),(1657,14905478176593420918833),(1658,4058752127208505663561),(1659,572010485164728400),(1660,2292182188181463838263381710028846),(1661,454910297112125460),(1662,572024229798355023),(1663,1002768005627685544232784904196),(1664,572013783632502857),(1665,1643872141999194156),(1666,3837359658831538552840),(1667,31435797993689342836023328),(1668,8523726907),(1669,98967321772119),(1670,68726724976693),(1671,62126568210477),(1672,136347495702561),(1673,4169459613797343174701),(1674,108307734503444),(1675,436895898468458528),(1676,2292174755704676234238832587186220),(1677,2292174755704676234238832788545585),(1679,32040297616812779986280454),(1681,468426593351049284),(1682,17614238560735380151424580822768017425),(1683,69827176546359),(1685,270245118056210477),(1686,247607957346947703477683503110),(1687,554003234286264358),(1688,2251609936497483573855380341899308),(1689,53332152868895),(1690,119989097627488584571437060),(1691,14610298722576773791788),(1692,468430992672546863),(1694,1744450652739608897727085804568580),(1695,55528894341140),(1698,8389492795),(1701,1182075624587667325345406371240480246419611654),(1704,508966138500735047),(1705,1010197459362776192571587182654),(1707,572019281391763503),(1709,69825297096763),(1712,1148550411634647238),(1713,66497561474192870334038068),(1716,119688268305299409180672066),(1718,67792919959790646135736381902550482992),(1721,563000536124137532),(1724,9261364533069216522436),(1727,391858252256043027),(1728,9408979015306290380975),(1729,9003096605238333579460),(1732,626456903884949910397247062068),(1733,1992383480595245744132),(1735,981897982156111924),(1737,9408924972660920434886),(1741,1035947774888738918),(1743,391858251249393671),(1744,123615875171906914477318165),(1746,1085493417432424617),(1753,1819512527668027438),(1755,37782953708079374922121269),(1758,68726725247029),(1761,67623992074276)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2506472,get4 s2506472 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2506472 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c224d5c29f1355 0x1546294b0982be 0x29e62828a78986f 0x2dda595c29b1655) (w 0x1544a94b778c26 0x310e02a8cb092a7 0x31a2625c6371b11 0x19cc12b4c4d853a)) (q (w 0xd7e2fd835e84af 0x33024d9c29b1365 0x14dc36d4c53853a 0x31a629b8cf88db7) (w 0x270a658c53919d5 0x9cc5a849c38232 0xb8633982e09983 0x27ca675c29d1aa5))) (q (q (w 0xa6c6b649f3965a 0x138e5f384e299f3 0x2bf2088c4cd0221 0x140c61d44cd8bf6) (w 0x2f9e1238cb695fb 0x33aa170c25505c1 0x2b3467c4c3b965a 0x8161028caa959b)) (q (w 0x1e72655c32f0f39 0x33ae0b48cb79236 0x812645cc8b0201 0x18bc4df4cf9840e) (w 0x34764e2864d0c9e 0x34862f185ef03ed 0x25da694c5eb0ca1 0x342c3dc88210f02)))) (q (q (q (w 0x35e4328497799f2 0x162a67cc4170556 0x24bc4bb4c25984a 0x64e0c985be925f) (w 0x19820a7c14f16d1 0x105c655497794d2 0x55c09381f694d3 0x25fc30884af00de)) (q (w 0x342e0ca8cbc80df 0x11540c8840f0cd5 0x158429084790b82 0x9342cc8c0d177e) (w 0x1156339862b14d6 0x11e60d481a50dbd 0x1fe2037c1cd00dd 0x33e41e441cd988a))) (q (q (w 0x1c27e83ab1286 0x25fc3e34521925e 0x143c3fc4c4596aa 0x1fc269dc7f119f3) (w 0x17743254bd397a6 0x7cc2b48c8109e6 0x19cc3e3859112fe 0x27f20f9c6150c56)) (q (w 0x1984058864b8512 0xd745ea84a10cb6 0xf5c4db803506aa 0x314a4fec3ab08ce) (w 0xd449d84250832 0x27f449dc3ab07ae 0x32061d58467136e 0x32046a0c3f90fed))))) (q (q (q (q (w 0x351e40387fd1a87 0x7940fd87e903e6 0x136c02a87c109fa 0x1c67c87f1039a) (w 0x2f244b84cf9925e 0x19cc5fe879d08ba 0x74400381cd0c56 0x24bc30c8cf90412)) (q (w 0x33346508660839b 0x201a650c467136e 0x8240e881cd19d6 0x736497861919f2) (w 0x26dc665835d13e5 0x194430d83ab08ce 0x1f4063878899d7 0x105c33d8ceb102a))) (q (q (w 0x201c4a183c7139e 0x43c0ac817102e6 0x1f041d581fb03e6 0xaac5eb84db0b52) (w 0x15842fd84af099e 0x24bc00384fd039a 0x15842fd885282e7 0xc2c19f82cc83e7)) (q (w 0x4a409985c30617 0x55c2ca82b909e2 0x7840f985e30c5e 0xa40b982091852) (w 0x12bc5eb84cf0556 0x13f430c83ab0782 0x17ec49780070f82 0x25ca014c1cd0ac2)))) (q (q (q (w 0x105c12b897113aa 0x18ac33987a314d6 0x7940e687c10756 0x20644648d428253) (w 0x1c5e582fb00aa 0x2c404e4133925e 0x198432d826f0b9e 0x23ec01a84dd18ce)) (q (w 0xeac23389b713fa 0x25c46a0809d800e 0x4a440381330ffa 0x12cc02a81e503f6) (w 0xa45e582fb039a 0x16fa094c92f000e 0x29ac1cf824d0b32 0x1584315867308aa))) (q (q (w 0x7cc60185208267 0x95456186610c36 0x1e34134894d0112 0x2ed42b085fb106a) (w 0xf5c4db8035165a 0x25c20b9c3ab08ce 0x26dc0b984dd19de 0x15400383ab08ce)) (q (w 0x273a0b9c92f03a2 0x19ec1cf8b0b0326 0x4cc40381730fee 0xa45e581290412) (w 0xeac1e081cd0ac2 0x1c3e084fd0c32 0x1bc0ab4029925e 0x133c64c8b4480df)))))) (q (q (q (q (q (w 0x2714037856f123a 0x297c31584af0bf6 0x10f44a88ac080df 0x1fdc33a86bb090a) (w 0x2fec03787791466 0xb0c3e083c107a2 0x17ec27e8bd3095e 0x2f3c3fd8615178e)) (q (w 0x1be49780070fd2 0x4a62338b2d1901 0x7ec3f4806f1a8d 0x2f4c17d805503ca) (w 0x24bc0038029179e 0x11744c48a3480df 0x13dc08a8a188267 0x1c27e8a1d05a2))) (q (q (w 0x18343ce8173811e 0x2f3c3fd84af100e 0xa403787eb178e 0x1fac65b892f000e) (w 0x9a4650402980de 0x64e5f8876e80df 0xd7426e893b1031 0x1faa0e6c29d000e)) (q (w 0x5c408741e184d2 0x4a2087c4af17ae 0x1c27e83ab00de 0x25dc1ea412980aa) (w 0x24ea0b8c26f08f6 0x143c5ea83d506aa 0x21ac41287bd18aa 0xeac1e888c711ba)))) (q (q (q (w 0x2f0a22ac8b9000e 0x2ff20a5c7250296 0x18ac33985910266 0x1c27e83ab08aa) (w 0x3132099c92f09b6 0x18417f802306a6 0x103c1e483c7091e 0xd45b58bf7082e)) (q (w 0x11741eb83d505a2 0x115433987c717fa 0x17942f585dd01f2 0x1c1d583d10266) (w 0x4ce49784db0052 0x24bc00383f91541 0x259c4d3823088ab 0x48c2ee8bf7088e))) (q (q (w 0x28d45b5811501ea 0x12141ea82d1171e 0x183442f825d08ba 0x18ac3e3859117fa) (w 0xeac099867b08aa 0xa4497800709fa 0x231c28088d08267 0x205c280881888ab)) (q (w 0x31bc1aa8c52891f 0x2f5456483d51912 0x22b43d8846901c6 0xeac28785011192) (w 0x34cc4194853800e 0x214c45587af03fa 0x21ae49781330052 0x140448ec3f910ed))))) (q (q (q (q (w 0x24ee49780070a1e 0x20ca4a8c1fd0051 0x254449d87af0f02 0x24bc0038133091e) (w 0x974330413390d6 0x13d42f9857903ee 0x18544db82d109ee 0x2d4c26344f588ce)) (q (w 0xc6c2e582b7078e 0x1984646865d03ae 0x2b940c38c1118ce 0x2b4403f8bef18ea) (w 0x9a44e084bd1b3e 0xeac09488af1062 0x1c287804d09b6 0x20240378814898f))) (q (q (w 0x22ac03788328be7 0x13f41d585f3098e 0x4cc01481fd000e 0x246c55144c7925e) (w 0x254400383f9154e 0x131c497813310d7 0x26dc27089c0898f 0x22f44558509013a)) (q (w 0x15400383ab1176 0x1c263848f10a6 0x24ba04ec92f0266 0x276099809d10d6) (w 0x4a439a8da11061 0x15426d80070a26 0xf5c01a89528267 0x123e233806f136e)))) (q (q (q (w 0x7cc51989c50f2d 0x2adc5b08caf1172 0x16a426683ab0c2a 0x133c1558029042a) (w 0x13f42fd8561095e 0x21020f9c92f000e 0xf1c20b87a31856 0x4bc54544c78756)) (q (w 0x17ec5eb8673197a 0x131c45c45138ac2 0x133c155882503e6 0x13f42fd8561095e) (w 0x274289892f000e 0x5c43d641f38052 0x5c630a812309ea 0x123c4db830117a9))) (q (q (w 0x195c418448f89fa 0x1fc0b88133091e 0x13f41d5894300ee 0x7f42f94133800e) (w 0x12cc1d581f30266 0x133c15580290b52 0x2742fd8561095e 0x4ce497800709fa)) (q (w 0x13342b0844b1359 0x2d320b8c67b0b52 0x111c1668b45073e 0x19ec0b886b3087a) (w 0x2f5c26781090266 0x1c27e83c1095e 0x15842fd8029125e 0x36845ac4133813a))))))) (q (q (q (q (q (q (w 0x2374468884111e6 0x250c1e384170f46 0x134099809d0756 0x7ce03f8cb882e3) (w 0x367c5cf81d900ee 0x234442081bd12aa 0x123e02683ab11ba 0x252411489b106d1)) (q (w 0x179424786730f46 0xaac18b84cf01f6 0x1c27e8a3302e2 0x2742b085fb0052) (w 0xcea0b8c92f0266 0x1e043d6433b99d2 0x5c4247c83106d3 0x27b42e4417192a2))) (q (q (w 0x39c263c2970342 0xb8420b82290ef6 0x358c40a86731292 0x13f431b8171104a) (w 0x17ec259892f000e 0xa42d4809d0ac2 0xf2c17f8d4a82e3 0x2c601a80b10792)) (q (w 0x2f5433083010399 0x2cb41eb80b104de 0xeac23389b713fa 0x2c649784b3000e) (w 0xaac0ef80fb062d 0xeac29083cb0452 0x7362b085fb0052 0x1984170c4dd07a9)))) (q (q (q (w 0x22b43d6826f08f6 0x1c1d581e50162 0x61c63a4317925e 0x9a44e0866109c2) (w 0x26dc0588909006a 0x15400383ab08ce 0x32e448340b1925e 0x27040de8d9f0232)) (q (w 0x22b4457883104d2 0x1dc03f83170162 0x12cc1d58055039a 0x2c60b88133013a) (w 0x198418bc26f0f3d 0x1c1d589b709ba 0x20640b8881508ce 0x2c6058892f0266))) (q (q (w 0x5c646882570f19 0x217a26ec62b15d1 0x8a419d8d9b0bca 0x25240de843d088e) (w 0x17ec46888350f46 0x1e5a19dc67b0ac2 0x2c2c0d8835f0632 0x16a426688831082)) (q (w 0x254419d85090cf6 0xa404e81330162 0x13721afc92f000e 0x137633d85610bf6) (w 0x112c26e807d12ad 0xcec284835f0f46 0xa400383ab12a2 0x2c42488133013a))))) (q (q (q (q (w 0x367c483433b925e 0x1c721afc269037a 0x7f41af88350a12 0x73403b89cf0452) (w 0x13f41d5833b00aa 0x12cc014892f000e 0x2c433d8133013a 0x14241fc880e813b)) (q (w 0x4cc058809d1032 0xa4100892f000e 0x2c61008028813b 0x17fc1268add02ad) (w 0x1f6428087da8267 0x143c2808876839b 0x21d428488ba8677 0x1644539433b8676))) (q (q (w 0x137607a80f90fce 0x1932290caa918c9 0x1b232bc5eb0bba 0xeac42284bd1b3e) (w 0xfe45d8406d837a 0x2a9417d8a9b00da 0x2744a88a9f00aa 0xa4100892f000e)) (q (w 0x138c2858a76897b 0x2a9417d852109b6 0x6f425e807f00ee 0x2a6c01481fd153e) (w 0x1ebc497809d000e 0x7f454f81bd108a 0x2740038a9b0052 0x12f60148201125e)))) (q (q (q (w 0x138e40f85051031 0x1ace45685051165 0x17d411883bd0e9d 0x18ac3068bfb05da) (w 0x144441581291082 0x25540ee883b0376 0x42407d84db013a 0x133c2b68029181e)) (q (w 0x17ec25789430556 0x12f4497800709fa 0x2024699879e8e6b 0x1cd64a8873510a7) (w 0x8c43a783bd13fd 0x18345fd8bc305da 0xb1c16188410c56 0x20ec288882b0252))) (q (q (w 0x136c2fd809d0f92 0x12f401484af042a 0x4a6497800709fa 0x217e09e822b193d) (w 0xc5420c82bf16cd 0x144442f82bf8e22 0x1bec3868beb0f6e 0x1bc0de8d9f1b42)) (q (w 0x1dc03f81291a66 0x1c27e83ab0c6e 0x254402684bd0966 0x1cd426d892f013a) (w 0x73c50b801680df 0xb0c5fd82ed0eaa 0x18ac3068bc3058e 0x17cc2888825101e)))))) (q (q (q (q (q (w 0x17ec1d5881f0f8a 0x12bc10a809d12a2 0x1c27e84bd0052 0x1bc2474029925e) (w 0x2faa014c9510052 0xc5426a87110952 0x7641558b2b01f6 0x2d646d983c706be)) (q (w 0x13f41d588f3173e 0x12cc0de885f000e 0x1b403b807f09b2 0x9a4233814480df) (w 0x1bc3868beb057e 0x217c34386fb0d9a 0x1b403b807f1b42 0x6f464a8d9f0966))) (q (q (w 0x138c47a86b30756 0x2544026802917ea 0x27449780070c6e 0x1eda014c4bd0bf6) (w 0x1b64a8809d152e 0x6f41fc88450f4d 0x14444a880290e3a 0x1b6497800700da)) (q (w 0x209430681730f3d 0x12bc03688090e5a 0x1b64978951097a 0x211448e85050f6d) (w 0x2fd427188f5037a 0xa404e800700da 0xa6058892f12a2 0x21da036cd330f6d)))) (q (q (q (w 0x1b72037c87d0a0a 0x1fba04ec2631aae 0x2c669f81df01fe 0x17f431588551225) (w 0x51659d84a08253 0x4a20b9c1bb03ed 0x2ff44bf845d16e2 0xa520e7c62b0f8e)) (q (w 0x98c15fc29119e6 0x10f4223886c8587 0x6460c88156858f 0xbb609186151871) (w 0x66220844d0031 0x7da1afc1a904c5 0x9742bc848f8bd2 0x13d42e688ff0cb6))) (q (q (w 0x2fda25ec61508ce 0x2c2271c5eb01f2 0x8f436e44f59b66 0xd7c14b422d845a) (w 0x188c206423d8522 0x25921afc4710762 0x103607f830d056a 0xb0c11e813b1b65)) (q (w 0x8a4146870e8277 0xb0e0df81da847b 0x10ce11b843303bd 0x17a623388ff1941) (w 0x2440f7803707b5 0x30645d989c08be7 0x17f42278af08d67 0x17ac30d84988e1f))))) (q (q (q (q (w 0x4c17a44998bc6 0x1c7628885b28e23 0x13dc279836f0e21 0x18b41e781510592) (w 0x17f42f185ed0c5e 0x331a1b7c519095e 0x178e30d8b3d0bde 0xca400980170545)) (q (w 0x3472165c2cb0592 0x48c25e4127824e 0x49e07a8126897b 0xf5225ec51d0979) (w 0x5a14ec29d053e 0x95c4bd40a38146 0x11042268d8e853f 0x1b6436786b28bdf))) (q (q (w 0x1ed4572811e8d67 0x1a1c35086cd0106 0x270413480550d06 0x1a0c35080828e23) (w 0x234547472d80aa 0x840ec47358d12 0xecc46d47b58e5a 0x128456a8b268fdf)) (q (w 0xecc1eb485598de 0x26da435c72d1b16 0x23fc330811513f2 0x236e1348467132e) (w 0x5fc12f842d12bd 0x128c0ad846508be 0x7644cd82970522 0xe240de823901ce)))) (q (q (q (w 0xe861f883a091eb 0x22e4418885d0f59 0xe861d083f1102a 0x244e3bc88270f39) (w 0x247641e81fd1005 0x1c42497c6df16b9 0x6f44c981d90042 0xe840fe87f28e23)) (q (w 0x262c3d4493b8052 0xe8444b893b105a 0x17ec5eb43a18052 0x5d622781749277) (w 0x20ec4a8c2690bd1 0x255e1b682f492a7 0x3e426e84fb0a36 0x43a4b2c01101ea))) (q (q (w 0x320a087c5610a2a 0x23c0ec81db0042 0x23c41ed85d50ba2 0x17d24b3c2d914ba) (w 0x17544784973876e 0x96410d85f492ef 0xedc3d181290962 0x17f43e382430882)) (q (w 0x1664326870f0c56 0x17f41218a1b0882 0x18b4165421b8c56 0xf3a12ccbbf0e2a) (w 0xdcc2e243b78bfa 0x2ff21b9c3950e3e 0x18dc491470f890a 0x1c7e1d888f08e2b)))))))) (q (q (q (q (q (q (q (w 0x1106220844d1921 0x8543928b0502ad 0x148c2b085eb0c5e 0x1d0e3678742889b) (w 0x1ba12cc44d04b1 0xca4153406f97ea 0x1fc428387fa9313 0x12244a345079002)) (q (w 0x21142ea8c48928f 0x94c09949ad811e 0x19242b6886c939f 0x275613986dc8c93) (w 0x15e41bc816f1775 0x1fac3ce8afd17aa 0x27b63e087f70fe2 0x3844bf83790325))) (q (q (w 0x1ebc10d846917aa 0x18443ec88ab07a2 0x14bc4f688751066 0x74430c84db194a) (w 0x1e7407181ce81c3 0x19544b287f70fd6 0x18ac5fe85910c1a 0x38465287fb07a2)) (q (w 0x1b5c22f871e81c3 0x2c74683858d0e82 0x44408c877901ce 0x1ff43f48a1115fa) (w 0x12ac0f2804d0fe2 0x64e32a85a90a02 0xa4420b82291255 0x9743ba80e7093e)))) (q (q (q (w 0x2ff43e3811108ba 0x73e31587b10f3e 0x1eba0c9cd330326 0x27b20c9c1931a66) (w 0x1fdc0c984db0a5e 0x4ca38fc0e10c32 0x1f6c40c85c70b32 0x9740d087c70a5e)) (q (w 0x19341148291052e 0x127c1bc84170252 0x17f423480e317aa 0x1c7c0e7862b0c32) (w 0x205a094c0e10fee 0x64c094883303f6 0x23fa070c0e10fee 0x297453388f103d2))) (q (q (w 0x1fc44038a270253 0x64e28087f707a2 0x26dc1ae8187125d 0x270459788ff0cc2) (w 0x201c2338b2d04d2 0x64e0de81930a8a 0x1e7447885cd149d 0x151408e41fb8fe2)) (q (w 0x23c42c38b330baa 0x1fc45088afd14ce 0x119c5978b2d0a02 0x178c4a0471f900e) (w 0x1e74227812718fe 0x1fac23385fd1226 0x64c38f88070ff6 0x1fe43fb80e10b52))))) (q (q (q (q (w 0x23c40c38b90824f 0x23fc3308ccd10aa 0x242413480e70122 0x1ff44038a270ef2) (w 0x10b4251419387a2 0x26da2f1c383085b 0x132426182fd0ba2 0x8b414b8b0902b6)) (q (w 0x94c099817b12be 0x127c1bd84170e0e 0x39c56a85e30942 0x201c5138779165e) (w 0x18dc3f687c10ffa 0x44428785a907a2 0x1fc407081270fd2 0x127a070c7f90fee))) (q (q (w 0x38c2348283198a 0x17f41e8879d0436 0x1fac308862b0f82 0x34cc3ce4127900e) (w 0x12c44b9824284a7 0x18440e38c4512fe 0x1fac093862b16aa 0x17f41e887c1100e)) (q (w 0x3094172412784a6 0x26dc272818706ba 0x23fc3308a1303d6 0x119c60f82690122) (w 0x293c2278cd0838f 0x17f43ce891318fe 0x16a417d81c702d2 0x3863fb80e1024e)))) (q (q (q (w 0x9743f581151a41 0x1fc432f894d14ba 0xf444918a270ff6 0xedc1628bcb0c36) (w 0xa431b81d1021e 0x1e8c25985a90bfa 0x49e4ae8bbf0bda 0x90e25985a90e29)) (q (w 0xa5c0d08c410b89 0x1de416580e70b36 0x1fa408889cf076e 0x18b42f685610f82) (w 0x119c4ae8229177e 0x29a401481270486 0x38c0738774824f 0x38609380e08487))) (q (q (w 0x1fda093c1b302ad 0xfcc3f840e181c2 0x9843ce41b39336 0xb161bf841d12be) (w 0x1cb20bac1750f2d 0x38440042cb8fde 0x6ce22d81b281c3 0x3863fb8a2f01c2)) (q (w 0x31bc24f82c50941 0x116c07387fd0fda 0x20a414881a50352 0x200407387e90472) (w 0xb1624880e10ce6 0xa5c14881a90a4d 0xb14129896c85cb 0x29442a242c5900e)))))) (q (q (q (q (q (w 0x5fc584826301fa 0xede11c88290522 0x19543f68193038d 0x98c0d38b068327) (w 0xedc14b82910a1e 0x1c1c0c989710472 0x31bc25085a91676 0x119c56a867f165e)) (q (w 0x186431b82c50caa 0x1ff43f6849101c2 0x64e07380ab0ff2 0x1e720d3c3870859) (w 0x2cec63e8623149e 0x18dc637849f0942 0x201c3fe87ed0052 0x12440708673144e))) (q (q (w 0x64e0c98a2f07a2 0x64c51781b31001 0x2a3c04387348327 0x6ce63d843a810f) (w 0x4dc57a42c59652 0x1fbc40e4137889e 0x242c2f943b7853a 0x1fbc14e8693076e)) (q (w 0xede59688dc853b 0x170a216c4670289 0x43c0b58ccb0af2 0x43e2b08515095e) (w 0x5ae32d818b0b15 0x314a21dc5cd11fe 0xf5e1ea83d7006a 0x10ee38387470875)))) (q (q (q (w 0x2002258c3f31105 0x32d433045ed8f46 0x201c0fd826f1992 0x17b41db87070e8e) (w 0x266c20b841d06f6 0x154234832f17aa 0x2fa41ed41fb8bc6 0x178e47882d90ba2)) (q (w 0x7ee0c981fb0f39 0x17b622f841d093d 0x3820fdc1fb0fe1 0x7ea0a0c4910282) (w 0x25b408741fb87e6 0x23c440387fb129a 0xdec63e83b1080e 0x64c2fe80290c6e))) (q (q (w 0x186433f81fb00aa 0xedc637849101c2 0x12841bc849f082e 0x50451381410fe2) (w 0xfcc22d8a2107a2 0x14e461a40e1945e 0x4642e883b1163e 0x264a087ca5d11e2)) (q (w 0x2b1205bc0b7016a 0x506250849f083a 0x1ec20c9c0790819 0x20a20fdc7a1097a) (w 0x1b8c09f8143035a 0x1fbc14e86890636 0x12841c5837b18de 0x127c20e81bd0be6))))) (q (q (q (q (w 0x103603c898e827f 0x1ed44c9413f827e 0x1ef4315864d0452 0x6f42f98d33027e) (w 0x16a402a85fd0052 0x4fe24f84170fde 0x4fc69981cf0f79 0x16a402a837b021e)) (q (w 0x1b72087c4a118de 0x97c26c8c9f169e 0x104c010817f02b6 0x264c0ec82970522) (w 0x18ac258413f837a 0x17cc09f82290c9a 0x1fbc02a85fd037a 0x9c209fc49f082e))) (q (q (w 0x384087813f1a66 0x19cc69987bc821f 0x2c2087c10f027f 0x19340bd82290f6a) (w 0x39c3ba844f1a3a 0x17f43cd87af0f66 0x1fbc014862b00aa 0x6f42f98d33021e)) (q (w 0x73e69987bd0ce6 0x1e7c07381110ee9 0x4fc0e7810f1a66 0x6cc311894c821f) (w 0x44602a80290c6e 0x8dc33081870d65 0x2cbc38889c104d2 0xec421d413f965a)))) (q (q (q (w 0x47c3a1858a839f 0x2440c388f11952 0x2424666866111fe 0x71c08785a904d2) (w 0x20d2087c5a9021e 0x104e3e3821b0c22 0xedc0c980870e15 0x1f6c2094193918e)) (q (w 0x9744b381930f8e 0x8e4414829102fe 0x74424883d10bda 0x64e250837b18de) (w 0xec4366871b187d 0x104a21dc8f10bc6 0x17f41e8862b1672 0x104e07080650922))) (q (q (w 0x1f9c3e48ab50fb5 0x64c21d841301f2 0x15407080290c6e 0x105c25081d1021e) (w 0x19cc0324193893e 0x64e08780e10326 0x1ef43d086110435 0xa4412e821b8f36)) (q (w 0x74424883d10472 0x20d43ed81708827 0x8a4148825d0f8e 0x10ec3de862b0c9a) (w 0x17f401486370826 0x127c20b84a1021e 0x19cc3de41718326 0x34720b8c19302e2))))))) (q (q (q (q (q (q (w 0x86c3ba8283089e 0x19cc2fe879b0f42 0x5c407180e70f7a 0x43c24883d103a2) (w 0x84a0b8c10f12e2 0x33f4385419381c6 0x178c2e683b10d9e 0x8b210dcb2d11e2)) (q (w 0x2cb443089a315fe 0x15456a870703f6 0xa0e6378145165a 0x31f43118a4f03f5) (w 0x127c637821b0506 0x2cb402a81450942 0x1b443488092828b 0x178c1ed80330766))) (q (q (w 0x7ec16c8a5d11e2 0x18dc0b8814501c6 0x24e08780e10052 0x38401481fd1295) (w 0x1e9a049c10f0126 0x516071810f87e6 0x43c049899b00d9 0x3b411641719a66)) (q (w 0x3820fdc70705ca 0x7f441d421b84e2 0x24c070822d9336 0xfcc34f428382e2) (w 0x3840b882830827 0x1cb2141c0e302e3 0x19fc0ba40a18142 0x4fc114823d0c56)))) (q (q (q (w 0x18642fe80291326 0x126c20b87ef0922 0xb6416d80a104e2 0x105c3f780291572) (w 0x39c3db83890936 0x38404982830bfa 0x84c070409382e2 0x5c40a282830126)) (q (w 0xa74206879e8127 0x8043d183b70636 0x107469987b700aa 0x31bc4cd837b082e) (w 0x24c07084a1093e 0x4443de417181ce 0x31bc0b887a3076e 0x12841bd80931a66))) (q (q (w 0x34cc3db849f082e 0x4a409f41119336 0x5d60de85f30fde 0x171a141c7a30f79) (w 0x165c0dc82db8ce6 0x643ab8797072e 0x148c31b8283089e 0x17a447f80568033)) (q (w 0x3a400c826902ea 0xa4291820101c6 0x5c417d809301c2 0x19fc32740198222) (w 0x8f42dc862b0a8e 0x264c20b8229051a 0x1edc1c480a10936 0x17f401481bd0be6))))) (q (q (q (q (w 0x38c3f784910c32 0x9c408881710032 0x66070811101c6 0xa440ef817f1731) (w 0x15e11c882900f2 0x6b4043895b1a55 0x15c148817f196a 0x178c4b882391052)) (q (w 0x1bbc36986e70e82 0xedc18d870b0dae 0xe2c20b841d0f46 0x128424f8c6f06f6) (w 0x24c07385a900aa 0x39c11640578032 0x15e00c80e100ae 0x15e411b89e90b85))) (q (q (w 0x101c0328c6713e6 0x25c43d183b70366 0xde41bd843b082e 0x18dc250849f18de) (w 0x158429180550052 0x24c07081930b52 0x1e8202bc0570032 0x2ae416882d90176)) (q (w 0x1edc1c4849b082e 0x6402b822d01c6 0x6604980e10bfa 0x220a02bc3f310f9) (w 0x21e2d487a3038e 0x86c0a0840d0539 0x21e4699808700ae 0x15424f841707e6)))) (q (q (q (w 0x28607380190126 0x1e9a043c3f3010d 0xdfc63e83b11662 0xfcc43c808700ae) (w 0x128424f8c6f082e 0x2ee02a80290c6e 0x2ea088c3f30f05 0x6404980a1028a)) (q (w 0x6607080190826 0x1e9a049c3251455 0x22469a40a181c6 0x4646838c348113) (w 0x1ec45088afd0956 0x1ecc315867317fa 0x11741e88c550f5e 0x11a422f846508ce))) (q (q (w 0x2bf446441418b52 0x1540a041458a72 0x1a6c17241418032 0x34144ac82291b3e) (w 0xb140d9813701fe 0x23d41c784a30eea 0x1ecc3db862b0712 0xf4431b8c550f5e)) (q (w 0x119402a85fd0052 0x50400c846908be 0x99412f8d1e8283 0x334a0b8c90d03de) (w 0x2e9a0bac5370a72 0x284410dc6d7030e 0x9c20a2c14515fa 0x38400c84690282)))))) (q (q (q (q (q (w 0x105c11484c68283 0x1e8c339822d94d6 0x3154141c5610c56 0x6407083d10a46) (w 0x7c160429d8282 0x7ba162c3070606 0xb141e982d918a2 0x1b5c37a8741159e)) (q (w 0x117c23284671966 0x1464537440d8712 0x7bc3d88115095e 0xc0c16883d305b2) (w 0x10341c484a30666 0x12cc23487b30f6e 0x1d0412f868e8827 0xf4c16c858f121a))) (q (q (w 0x16e418181a50352 0x103419c83330b66 0xf4e0de846508ce 0x15401486370825) (w 0x640a081bd053a 0xf4c251441381c2 0x104c46e88e50712 0x1540148637053a)) (q (w 0x504259801908ce 0x6423480e104e2 0x38423482128283 0x5060a082138032) (w 0x32ca14ec5230505 0x5121e9c2c50dea 0x2ff43d882d9055e 0xabe31585a90ce6)))) (q (q (q (w 0x284429681150271 0x1cb2209c2fb09b6 0x9740f68ad10122 0x1ec4306859f0cde) (w 0x6bc01080fb0826 0x8f44e2899303b2 0x1d643ba844f026e 0x1e6c15787b701ce)) (q (w 0x18642fe80290f5e 0x119c22e805501c2 0x125c234845f08ca 0x6f431580190282) (w 0x38400c846904e2 0xabe1d98d7e826f 0x104e16c8a650e5a 0xcf41278043018d))) (q (q (w 0x85415585471786 0x12bc28c8c0f09a2 0x8407d84130f62 0x103411e899303b2) (w 0x1dd422787a30f6e 0x18dc3d9879b01ce 0x15407085fd0052 0x50424a849708d2)) (q (w 0x4dc259862b0032 0xabc3434043837a 0xc1c00f803f0d32 0x15416c8a650606) (w 0x3840218270826f 0x644f5801908d2 0x16840cf8a2a8087 0x43c02182128283))))) (q (q (q (q (w 0xb9200cc01908d2 0x7ea021c7071b66 0x79402685ed034e 0x14242828056834f) (w 0x7ee288888280af 0x1fbc2f98d2d052d 0x1dcc63b8229037a 0x13424f84170f46)) (q (w 0x1eba109c50109b6 0x8b43d142718a02 0x9c2116c62b0ac2 0x17f410984690506) (w 0x203a109c01909fa 0x64284821307e6 0x1ec2109c01900ae 0x171a138c8351a66))) (q (q (w 0x117414a81a11882 0x16443e38bfd04ba 0x6427e867304e2 0xfcc03742718c56) (w 0xfcc55242838032 0x21e40d380ba855f 0x64036851106fe 0x20aa036c4a107e6)) (q (w 0x1b405dc83b0a22 0x1b600c82af07e6 0x640d3c5110f4d 0x1b423483f30f6e) (w 0xfcc288880e80db 0x9c403642af903e 0x71c63b406d8426 0x142428284db08aa)))) (q (q (q (w 0xfcc043882a8427 0x12c2043c49f082e 0x1424109808708ce 0x1b400c80570032) (w 0xcec17d81c680af 0x1ef2043c83511a2 0x13f40de8d3311b6 0xfcc55342138032)) (q (w 0x1b400c80870426 0xc044b1408780ae 0x119c0e382690942 0x2bd2138c83511a2) (w 0x8e43cb844f06de 0x6f446d81d90452 0x13f4257821507a2 0xf52172c0e10032))) (q (q (w 0x12846378301039e 0x21044158467085a 0x2f5c07d82e5106e 0x21c2b0827107e6) (w 0x1b402680190bfa 0x2062043c5a900ae 0x21c404882512a2 0x15c036801909fa)) (q (w 0x21e4a988e480af 0x84c0e7c3f31055 0x6427e80870a22 0xabc02b828300da) (w 0x2c6202bc01900ae 0x804070406d8bca 0x13841ed405780ae 0xfcc19d408790ce))))))))) (q (q (q (q (q (q (q (q (w 0x1e8c0e384b08427 0x4462d48111089e 0x119c2f987ef027d 0x113c0de87a311a2) (w 0x4fe014878d1032 0x39c09f85090221 0x80400c80570426 0x44602b80e10326)) (q (w 0x4fe0718aa30031 0x38c09f82fb021d 0xb944a88824821f 0x15841f98bd701f6) (w 0x3842fe810f0a26 0x38c3d0801909fa 0x1e2a087c11100ae 0x80408741118a1e))) (q (q (w 0x7ec472410f81c2 0x64e0d387b6827f 0x69e3c185110f21 0x15c07183f30325) (w 0x38200cc019021e 0x220a00cc01903fa 0x203a02bc8d10a12 0x249a070c8190a12)) (q (w 0x34c533410f8032 0x71e14b828f019e 0x20520fdcadb1891 0x641b442138402) (w 0x84e00c810f0426 0x43c10980190901 0x13640448ba08033 0x43e12f85270db2)))) (q (q (q (w 0xcda00cc3f10031 0x16a4266844504b2 0x6fc42f42138cf6 0x13cc01e82f484b3) (w 0x143c3e8427189e2 0x191c2ed42838fb2 0xb96030872c855f 0xc060d6868d0dc1)) (q (w 0x201a19ec9810e75 0x9cc32f41e183c2 0xac45bd43698c4a 0x1044229436f8a1a) (w 0xbac28f84f6881b 0x234c1c48174883b 0x10b6213864082eb 0x2d3a21dca471035))) (q (q (w 0x164c54344558562 0x12064cc83c888b7 0x38c14882670fd5 0x12f62a38a468963) (w 0x1c2c6b484230e59 0x24e2211c0550d12 0x1282263cba306ae 0xf409544e181d2)) (q (w 0x26ba095c4f309e2 0x2c92289c5d90bca 0x2afa281c2b10a06 0x1fd22c5c07d0472) (w 0x1622c7c8a5040e 0x215c099459380a6 0x1abc4088d8117fa 0x225c0fd890f1116))))) (q (q (q (q (w 0x1ea44c5808f04ce 0x1f4c24889310642 0xfc4442862d087a 0x7f4494413387ce) (w 0xfc4099882d0922 0x3dc07c85f48267 0x2044014881283f7 0x176e00c87f28b43)) (q (w 0x178e00c80290e61 0x1fd22f6c2b11649 0x21b2323c7f30052 0x2e5a326cb630052) (w 0x1604330469b8c1e 0x164416d469f88d6 0x18c4315845285b7 0x16741778a348d67))) (q (q (w 0x35844ab866a8d9f 0x27e41ea46e78cf2 0x266c40f46ef927e 0x183c24388388e23) (w 0x1944315867e8e2b 0x42409c471b8c9e 0x358401e8cbc8e3f 0x1cd6165886a807b)) (q (w 0x2c1a39dc41b0635 0x10da3a1c1a3034a 0x11c423b8217015e 0x1c47b8c6b129e) (w 0x164432e8744815f 0x81c38447578af2 0x20bc014882c8f23 0x1b7c39f855e8f67)))) (q (q (q (w 0xe1e1c38ac68f6b 0xf6a3e4c0e30f51 0x134a40eca531596 0x76c07d85cf097a) (w 0x221a25ec23b03be 0x13da414c0290032 0x184c17580f501f2 0x122c6c748398faa)) (q (w 0x642d04855891a 0x3d453845a19026 0x543c8485781f2 0x1e6a42fc0110016) (w 0x217c3f1486784ce 0x217e2b0893a8fc7 0x4400580150e11 0xed42fe81fa90d7))) (q (q (w 0x348c24988a083f7 0xac44dc885b18da 0x1d540fd87d3012e 0x173c2e585cd0402) (w 0x198424c87570812 0xa0c0fe874f04d2 0x169442f872b10d6 0x1f340a680f30fce)) (q (w 0x13dc168872f0fba 0x1d3430984f30af2 0x5400587e50bc6 0xa0e07a80f90022) (w 0x323c1dac3e70fad 0x3d407981390342 0x5428885e30e9a 0x2c38480110016)))))) (q (q (q (q (q (w 0x16443f08011002a 0x184c27985790506 0x3d43f285e30e9a 0x44005872f01f2) (w 0x219c3a74283802a 0x5412e81f70933 0x184c008800b01ee 0x27ec3ec45a581ea)) (q (w 0xe241b785b30606 0xb441f387d701e6 0x251426e87e109ee 0x13cc2bc87d30b4a) (w 0x144407a80f90c26 0x15e44a284dd0fc2 0x3d407c861309e6 0x4e43e044dd8b4a))) (q (q (w 0xf8c26e45a58342 0x54008800b0e5e 0x102141c7db0506 0x10607c80f50022) (w 0x1f9c3a7898b0f49 0x1f54020860d0c2a 0x4400587db0506 0x14643844041802a)) (q (w 0x4400580150507 0x1d5e541879a89bb 0x2c00a85e30fca 0x18140f1486b8022) (w 0x3dc114823b0f8a 0x54005873101e6 0x3443cd48db8022 0x186c337825d0522)))) (q (q (q (w 0x94432083d507b2 0x13ec16885e30fca 0x4400a87450c1a 0x3d407c87db0016) (w 0xec420183d491eb 0x9de19982769213 0x1cac3f086b51a31 0x543e085190a3a)) (q (w 0x1f3427e80110016 0x16c4162490b8fba 0x147438445b18a92 0x333c2d8890f8e96) (w 0x1c46d828f1216 0x1f3413b870b0dea 0x183427d82d11212 0x3d407c87db0e8a))) (q (q (w 0x442f187e509fa 0x16c63ee800b002a 0xf6a489c2610f35 0xa5c3d280d3019e) (w 0x9dc2d889131216 0xb441b688f51212 0x3d43a2860d09f6 0x1f9446d87db01f2)) (q (w 0x2c00a80110bc6 0x21ac1a984fd000e 0x2c00a80410e5e 0x70c05740cf8022) (w 0x2b940af83391216 0x18fc23b84710522 0x245c4a682691822 0x18543f3874f0c3a))))) (q (q (q (q (w 0x33c17a84fb0c1a 0x178c00387e511b6 0x1f3407c80f50faa 0x4400587db0fba) (w 0x2be02084fd002a 0x1cc2067c339086d 0x5400580d387c6 0x18ac0fd436d8022)) (q (w 0xc0c1c4890e83f7 0x5426e872b0562 0x16c627e80110016 0x1c2223fc92508fd) (w 0x16c41da486b8402 0x1f6c42b836d05a2 0x2c3978041015e 0x1a6a057c0150022))) (q (q (w 0x7dc3a7436d890e 0x25140fbc25d04d2 0x4400580f7002a 0x14643ec45b181ea) (w 0x1a6e2d987c10a92 0xf9c3f087d70712 0x542d887450b22 0x15e427e80110016)) (q (w 0x7f438445b189de 0x1984237879a90af 0x15e43f383e70fae 0x540fb48f5815e) (w 0x3d4008800b01ee 0x1f6c27787e711ea 0x1e6a07bc0af0082 0x28f20fbc99b01c6)))) (q (q (q (w 0x348c486804301a2 0xf443ee87cd03ee 0x7f43a781a50caa 0x1f6c28c872b0a96) (w 0x323c10087550b66 0x4427e83890f82 0x10a0fbc0150016 0x2b4c0fb828b1706)) (q (w 0x804158854b0eaa 0x7f428c874f0e56 0x323c2d981a50f82 0x1f4c1f387d70712) (w 0x3dc2c881fb0fc2 0x1f743e685b10fca 0x13f400a800b0e5e 0x2bc27780110af2))) (q (q (w 0x1a6a07bc7db0082 0x187c48541f789fa 0x152453185b5199e 0xe141be84dd0e56) (w 0x542c887e103ee 0x15e427e80110016 0x7dc3ab87e683ef 0x178c00387e511b6)) (q (w 0x13f405780f70faa 0x2c00a872f0082 0x1c22020c7db0022 0x4400580150a3e) (w 0x3de1f98730815f 0x2bc41c81f7800e 0x2be008800b002a 0x8040d08cdb0ea9))))))) (q (q (q (q (q (q (w 0x2c00a87c10272 0x13f407a80f30022 0x1262057c7db015e 0x5405787c103fa) (w 0x2be02080110016 0x1d34309841d0e11 0x3d405787e50bc6 0x44005801501f2)) (q (w 0x7da020c0410fb6 0x44005801509fa 0x43c6738c06815f 0xa3c3bb80770042) (w 0x264c0de8b9f1362 0x1d3c025823b14aa 0x6840dc875504b6 0xefc09c820103fa))) (q (q (w 0x14140e6874b0f82 0xfcc3e983ab000e 0x54c07a80f30292 0x10426d87dd0f9a) (w 0x2c00a85e30fca 0x3382057c0af0022 0x6b2087c0f901e6 0x1b9421b828f01ca)) (q (w 0x1c1c2338659045e 0x161c2c28b6513ba 0x1cac57e84ff0aaa 0x242419c8547021e) (w 0x1f3430e89170c7e 0x1cc446d82d90fba 0x178c3f28509000e 0x39600580150022)))) (q (q (q (w 0x3d607a80f30b49 0x9fc58d81e914cd 0x1a3c3a486ed0b1a 0x71c14789130dbe) (w 0x1f742a4855501ea 0x12ac072800711b6 0x142457e8a11030e 0x5400885e30fca)) (q (w 0x2245f440f58016 0xd84383870b0da2 0x173430f8c4907aa 0x3d4592863f056a) (w 0x1f342558afd171a 0x1c46d82d90fba 0x442f187e50a12 0x13aa07ac00b002a))) (q (q (w 0x2e8c2d48b1f0436 0x15d42e5861f04ee 0xb2431f86430606 0x43c26a85470556) (w 0x39407a87d90c02 0x1f3407c80f30292 0x236c39882d90fba 0x178c3f28509000e)) (q (w 0x39600580150022 0xe242d781c7188d 0x1d1c379858d058a 0x61c1b087070daa) (w 0x9dc58f84eb07aa 0x172c2e6861d0c3e 0x1f743e6863f0c86 0x1f94284800705b2))))) (q (q (q (q (w 0x2c00a80110bc6 0x1d2c291870881eb 0xfc43eb410f8b56 0x19041ea81c78926) (w 0xc0c27385cb0ba2 0x3d42a384d70556 0x180407c80f311b6 0x142400387310fb2)) (q (w 0x5400885e30fca 0xc0c08782d90016 0x3d42a384d70556 0x3e407987d90c02) (w 0x1c39888db05b2 0x3942f187e50a12 0x1f8c02080af0e5e 0x3d6008800b002a))) (q (q (w 0x1cc446d81c70c81 0x178c3f28509000e 0x3e600580150022 0x136c30e861f0289) (w 0x15545b28144821f 0x190431f80f91212 0x1f743e684c7021e 0x1c46d82d909b6)) (q (w 0x28440c384ab171a 0x178c3f2850915fa 0x3e600580150022 0x3f426c8ccf0db9) (w 0x104c4d88073097e 0x1d540588303003e 0xc1c017852f0402 0x12cc29685a901f2)))) (q (q (q (w 0xb6407284db0c32 0x1f3400388db0fba 0x3d457e8a11030e 0x104057872f0a12) (w 0x2c00a85e30fca 0x1a1a087c7e30022 0x320c36683d90766 0x1d54058810f136a)) (q (w 0xc0c00f802f0402 0x61c2d480f9060e 0x2bf4508852f0a5a 0x39407a84b30956) (w 0xb64284800711b6 0x178c3f280af0e5e 0x2c00a87dd0f9a 0x10426d86190022))) (q (q (w 0x2e8c5c9401f8fc6 0x2c642b874e815f 0x5400580d30e99 0x21ac3e240d38022) (w 0x39600a80110016 0x3d6315867314d5 0x44005801510ad 0x1dc03f8d3c81f3)) (q (w 0x534142410f837a 0x1d2a0e3c0f902a6 0x14140e687d1077e 0x4400580150a12) (w 0x275a079c4db01e6 0x9a45b68c3b1586 0x19cc33d87e70fae 0xcac3ee87cd12f6)))))) (q (q (q (q (q (w 0x139c1ad895e83d3 0x15ec4b485cb0c46 0x1f743e682691206 0x2a44024875a83ef) (w 0x1e9405482670186 0x7dc3a287150fae 0x36cc36f81e90fc2 0x8dc3f2877708a2)) (q (w 0x8a411d82390456 0xcac3ee81531326 0x6f40798b9f0642 0x54008800b0e9e) (w 0x46c51b879a81e7 0x1f743e68db309b2 0x46c59081ee82a7 0x1b6436386890206))) (q (q (w 0xa3a0f4c7dd0f9a 0x1242c941f790ce 0x5340d081ab0eb6 0x6f404b8777063a) (w 0x39407c874f01a6 0x54008800b003e 0x1fc0a987e103ee 0x6f45cf80f300ee)) (q (w 0x3e43a781c701a6 0x10400f874d01ca 0x4400580150fc6 0x6ae37181ac829b) (w 0x43c34481fb81be 0x97c4d382910236 0x26c43e6815b03d2 0x3cc03b807f02a6)))) (q (q (q (w 0x1040e381bd173e 0x3e43a780d30e9a 0x2c3f1801f01ca 0x5342d480150022) (w 0x1dc03f815303ee 0x1040e38b9f01e6 0x1d3c0de80d30e9a 0x2c3f1801f01f2)) (q (w 0x3ce07280150022 0xca411383e905ed 0x38c1da414d8022 0x1d343cd82670522) (w 0x2c00f80f90e9e 0x24ca0a9c0150022 0x15ec5628aeb051a 0x318a0e3c7dd0f9a))) (q (q (w 0x19b42e683af138e 0x71c266872b039a 0x9a4561895f0f82 0x8dc36f84db0f9a) (w 0x2e7c6d986910456 0x8ec3f283e70fae 0x1d3c0de804101a6 0x1d340a987dd01f2)) (q (w 0x2c00a87e3003e 0x14d20e3c0e50022 0x161456f41cd80ee 0x1e940a687e7038e) (w 0xf9c3eb874f09b6 0x1d34079804101f2 0x440058015003e 0xe0c4af40f38fc6))))) (q (q (q (q (w 0x2d640718ac90946 0x1e6c3ee86df0f9a 0x3cc1a983e90e5e 0x8dc1f387d7173e) (w 0x1d3c0de81530456 0x1d3406980e501f2 0x543f18041003e 0xf22005c0110016)) (q (w 0xc0a008c077075e 0x153c47e40158842 0xb8c273401f855a 0xcfc02e404189d2) (w 0x190a069c2cd0696 0xd9c17a40e5878a 0x3e607187a481e7 0xc8c19383e71922))) (q (q (w 0x1d120a6c00b063e 0x185c307874f04d2 0x266c22e83dc82a7 0x183c00582a7054a) (w 0xc8c1f38c91029a 0x71e0058327063e 0xc8c0e383e91879 0x71e0058327063e)) (q (w 0x1d420f4c99b0e5d 0xaa427e850509ee 0x7a0fbc00b054a 0x7a4648401f8862) (w 0xc7c0a683e707d2 0x7a600583270646 0x2bac648421b88ba 0x6a44af873107ce)))) (q (q (q (w 0x139c14a835b07c6 0x173c2e58409173e 0x14142bd890316a2 0xc7c0a682990de2) (w 0x7a400583270646 0xf720a6c1c70e8a 0x20320e3c2a7054a 0x1d3c3a8814d0c16)) (q (w 0x86c0e386170c26 0x2c1938323063e 0x54c10d83dc829b 0x2c15382a5029a) (w 0x142c4d788be829b 0x22fa0a9c5a909fa 0x7a628581530c06 0x86e29285f9135d))) (q (q (w 0x10ac20d846512bd 0x16e425184a10302 0xfcc61e422f8b66 0x2c18f8323064e) (w 0x7bc04787a484ff 0x84408a874f037a 0x2194511850503ee 0x16a445f821b0a26)) (q (w 0x30f415282a30552 0x19345b187310e12 0xc7c193814d04fe 0x54a0fbc00b0646) (w 0xaa44328a230c0e 0x19343988b630546 0xc8c18f8327029a 0x7dc25983fd0016)))))))) (q (q (q (q (q (w 0x9fc38481d1187a 0x2c191831f064e 0x13f42958a2282a7 0x30f40a68b6302a6) (w 0x2c18f8323064e 0x54e13f87310e12 0x7de0a982030ea9 0x80e3028417079d)) (q (w 0x1d540f488b101ed 0x178c15482a302a6 0x7dc432814d16c6 0xc7c1918327187a) (w 0x2d0a0a9c7090016 0xac467d84c903ae 0x13c4091853283d3 0xfc464841f789f6))) (q (q (w 0x126a10dc41b0423 0xfc4648838908be 0x144400387310436 0x5345b185e30e66) (w 0x2c193831f0646 0x86e0a9879110ca 0xb1416c82830ea1 0x32cc30089af0dea)) (q (w 0x18f424d88bf0a9e 0x1bc415485a90d16 0x1c39882a30532 0x2d8c2f187330a22) (w 0xc9c18f8323029a 0xe243c888650016 0x2243a7427f82a6 0x325c0fb83db056a)))) (q (q (q (w 0x257c3a8849505a6 0x604658822f0db2 0x16cc2dc8d0d0af2 0x1764300872b0a92) (w 0x80c3aa8a39079e 0xe2413f84170856 0xa6437882a90b52 0xbec15382a50546)) (q (w 0x1ccc28880070e62 0xc8c0a68b630bc6 0x21940058327063e 0x84410d81530f22) (w 0x2d8c28880070e62 0xc9c18f8323029a 0x54c3c888650016 0x126c23487a48113))) (q (q (w 0x5345b181530712 0x2c193831f0646 0x144400387310422 0x2d8c3c8886502a6) (w 0xc9c18f8323029a 0x18141e741f78016 0x257c24a8ca68423 0x16e407e8181045e)) (q (w 0xe2421584c30b66 0xfc43008c910e56 0x86c14c86f1079e 0x18e431085cd0b96) (w 0x1d542f187330112 0x1cc40fb84170422 0x21940a98511000e 0xc8c0a68b630f22))))) (q (q (q (q (w 0xa8c1538327063e 0x52c51a40898016 0x14742f586310c66 0x52e33c8bfd0b22) (w 0x40a0a6c5cd07b1 0x6fc0ec81db00fe 0xac444241538456 0x7de24883f1126a)) (q (w 0x86e2558d39162d 0xa4117c42711d5 0xa0e29f83c684ff 0x128a142c21b12bd) (w 0x116a15ac3830856 0x6f418942c585de 0xb4e2e78a628593 0xb8e0b3815f052d))) (q (q (w 0x2fe05f821d018d 0xb0210ec0e30f79 0x24b46c142c1865a 0x29b217bc5fb10be) (w 0xaac540431386fa 0x30ba190c3cb0792 0x9045db43298bee 0xd9e33c8b2286a7)) (q (w 0xece2138b490945 0xed62b185230b91 0x55a0cfc19f00a5 0x125414a43bf833a) (w 0x5dc1df43d98cc2 0x5de10c85c90b8e 0x2f721dfc0d108fd 0xf6e2a68a7902b6)))) (q (q (q (w 0xb1206ec0dd0ef5 0x158c6c142c58c26 0x10261ef881487fb 0x67a209c26f11ed) (w 0x144440f419f86ea 0x1c4084375901e 0x10761f383f11026 0xde422dc0e30945)) (q (w 0x1e7c2528815082e 0x158417b87e88933 0x310a17bc0e1155e 0xf5447d8023006a) (w 0x358401e82f4806b 0x25c455588ee85eb 0x1682252c79f0156 0x340a266c82307c6))) (w 0x1376580855d0b12 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,66527433515093),(5,163),(6,119860593524869),(8,50583239565331),(9,119860593524871),(10,17614380537603814786565167115988516870),(11,119860593524883),(12,139102516093015),(15,563012081533165641),(20,16979255381),(26,232759024658543935502294417429),(28,13825794191),(30,1148550411634647175),(32,807170154911494033511581073480),(33,18777495598732707710884514905230524448),(34,628947897750361596845895303334),(38,1491011),(42,67),(43,9371981927318366920809),(50,139649319157814),(54,9445881522747726225598),(55,1080990367828877417),(56,118209647952019),(58,1144013269855035447),(61,17046683702),(67,3874280177923510427670),(68,80273342496881),(73,594278926783455672163181404302),(75,46732801359901),(77,14499546182396724600850),(78,122106193763037307189280812),(79,4612109407376003186714),(80,109957672927265),(81,75566055071188231870718099),(87,3837386691974577856580),(88,80273342496822),(91,418865005472260125),(92,51131451678741),(93,8855337975369738035254),(95,9298149904035226034316),(103,2211045119104011747347490360803356),(105,7822320315492031668356),(106,20605184107795874617124120365495451668),(108,12819243040),(110,6641530481407112257567),(112,8486403092796035375156),(114,4612172453921019101205),(117,10773348928149528936452),(118,62126098341920),(119,32040223829836485148057604),(120,218259904036963),(121,77379554481079015668506758),(122,1148557009375502524),(123,905303798443966548),(124,657599221734318113),(128,1315079681447600132),(129,1315106069726666756),(135,1744497695670285838739836405719046),(136,8412417925680925843484),(137,1026919682631049348),(142,32038674285319895036256262),(143,1324114368627269638),(147,8892168410377017901201),(148,38387232159454252388393015),(149,609138438975003871658447847592),(150,1035927981531652230),(152,73753035317191153525530791),(153,9445872500154973249620),(155,31435871731116695655735312),(157,14905541230839514701856),(159,9372026963314640625769),(160,5172608732391615704774309968060561),(162,313080715180081920597080500675855549800514),(165,77077913371531361771659426),(166,67625804152854),(167,626471413061253009003425054877),(168,1040433780048076967),(169,10773348945742319231020),(170,631425893486005651049986580533),(171,102266259734690),(177,9408965512751395758175),(180,11274731572),(181,906210496653181138927253831743),(183,9445818464106941382829),(184,262474117966281357701614321670),(185,1107989974220062771),(186,1080922741421121609),(187,633898146454972586095898132642),(194,36874451373274902995132439),(196,30239925592079),(200,860289795288826018),(201,1080973869852729374),(203,1144045712428351662),(204,1324114369768120326),(207,16040190086),(211,8855337961076086874140),(213,14610325736477352624144),(217,2515281262251981731506388558430236),(227,74357129229031411410845828),(230,14647097636781151133702),(231,117110202761270),(240,139650191917119),(243,38388006895679902000422967),(244,309517654655852341341196984373),(249,2150145887743282344719585862893574),(251,1013427570681233477),(253,119687788433222472697126943),(257,959382182505652317),(258,16711483479),(264,990909030104334517),(265,9335137994716412027049),(266,9335097462319832473769),(269,468430992873742368),(270,139646433239073),(274,9445881518899099820187),(275,140202431144134),(278,633902378470253129724186075168),(279,9372080965826292457557),(280,981897982156128310),(282,68725651234845),(286,5132068673496107380244853863981089),(289,10469777441),(293,73751153519583464705507485),(294,1139514621721690274),(296,68725651431484),(297,92365487005751),(299,77078356138405333248000157),(300,3689646084756466712582),(305,1819524075560099884),(312,609138438975003871660595593416),(315,468425493705203782),(319,9371513496330056687701),(320,631423777755100320911433457798),(321,31435797966661147733557284),(322,144297005627761392682585259239464449179680),(332,80273342496835),(334,77078356138427322540498976),(335,633902378470253114877692625053),(337,887298196832829572),(338,896305396087570564),(339,950348591616016516),(340,124804368744580),(343,5213205739551393018564695593222312),(346,563003284903239712),(348,74357830281905344559308966),(350,11953868503918762827780),(351,14905478176593488027680),(352,11953940565911451246596),(353,32989308690452),(354,8892375605650516533455),(355,9335065932723455115348),(356,68723168157732),(357,232759024621528827622867386372),(358,954875284611965060),(359,53332488560657),(361,563012082606768179),(362,508963389319012425),(365,77078356138428975969599664),(368,4095650118955552137298),(369,7315234848),(370,3099179117818564100100),(371,12027736550504854511622),(374,574474002033391393988452622470),(378,77077913371533560258347208),(379,5132046380903403782527465351356468),(380,1035945575462789254),(384,33853833920188962826453008),(389,954878033323925636),(390,454892702778163205),(392,92369446740029),(393,20605326109423714648438051064108302364),(395,98964569841716),(396,46732935602205),(397,15053020595190753755202),(399,923326993851793540),(400,633901773564567340621071032340),(401,932334193106534532),(403,986377388634980484),(404,139104663568484),(407,53332488675359),(411,9335178533710396661980),(413,1035953272043544681),(414,21103786607845476247582119300849500191),(417,9445818464106941358256),(420,5111771407403501709985382514655396),(425,572025875844038685),(431,572007736318550042),(433,38387453479846891496267846),(434,3837377684775725768740),(435,77077913376038260135559344),(436,69825297080375),(438,1148557009174143191),(439,4612194980717128228937),(441,633901773564598942793538855088),(442,8855337974270226407476),(451,4169459613798752854093),(454,508967238012313617),(455,76473782561602588541460497),(456,37783101313563761207640132),(457,4949482416688578056022604863799428),(462,1085480221950582929),(464,1144053405653401687),(473,563003285440143392),(474,77380144817418472820965545),(475,17046528094),(479,17614218290707897344691027106951602199),(489,1182081069604079713180101155827970467391127618),(491,2150187986168168849249794175631432),(492,4685968444013792444464),(493,4686017992406457950253),(510,9003096602489420095684),(516,968391029953396788),(518,9298167940976408625307),(521,69827377741855),(522,9039904516195933970589),(526,1013408880325886004),(528,262470492295739760873408970758),(529,2535563671855190644012429787316228),(534,563017030140862524),(537,29140078297108),(539,2150173130585465956269840052797468),(541,810716660591591531),(544,9335061429123894853728),(550,633901773933556344464017268898),(554,481942341511979081),(555,1135030266232471708),(557,53332488618015),(569,572024230469156911),(572,1842034377115516977),(575,2150173131189928875084353894891550),(576,414377898989232148),(577,105785658223679725256687646),(583,74357719601440899886145702),(588,121510062096436),(594,98964435533853),(598,222108194734179),(600,819747497668214815),(602,391858252457369607),(606,8560320682276428357652),(611,3837386685927398170694),(614,959365684998905908),(617,1062977070777794724),(620,1823994134176776196),(622,172884047701676136880272451095916116918316),(624,53332622835729),(625,77380587606840682627981486),(634,1000287592003346619396503273478),(636,468429892288651341),(641,486445391383535689),(643,1080990367829262441),(656,1080990369707925609),(659,1819512527802261548),(672,508963938873499696),(673,633902378359595187678180262094),(674,55528894382125),(680,16912449590),(683,13429788193594314358860),(684,13429788193594314358828),(685,13429734148748914294828),(686,13429788193594314162220),(687,13429788191944442740780),(696,73752924623204367514050724),(697,9408979013656687059101),(699,1135037413527748780),(709,46733808017437),(710,13503584177088541343790),(711,14362280022),(720,1139528365549494324),(721,131957436235919),(723,126456656355462),(733,77078356093389130800840861),(749,1139503072822354004),(752,70126220825214540153864254),(756,70126220505421030774784055),(758,3984965150914137202761),(759,9335047913926496256052),(761,423386197420032007),(788,5172640918832637084132904761294876),(794,74357940935341590908985522),(803,139102583947432),(804,42540427933790804372825411950757920852),(805,553977392339886100),(806,9335034403677772824780),(807,1153060608667254972),(809,6715425560590581243956),(811,1153060608063275196),(817,38387453524891684802445374),(821,1153061708313116862),(833,1751936540138848260),(834,436900846605959197),(835,1769950938648330244),(836,1787965337157812228),(838,1751958533056086060),(839,1769972931565568044),(840,3318039),(841,1842008532686258180),(842,486445941139333188),(846,3350793),(847,572019281593229374),(849,1499188),(850,3318037),(851,3350805),(852,3186967),(854,563003285440184340),(855,139104663273524),(856,3350807),(857,9408970004258476425420),(858,563007134804353069),(859,572019282331631663),(860,3318043),(861,119860593524904),(862,442398),(863,4058752127208773836847),(864,4169432591651031146543),(866,3219749),(867,3252517),(869,3350821),(871,9408884439714182652111),(873,3350823),(874,14352044320389790793794),(875,14499618272979467206722),(876,1783483730447679532),(877,309519165997544756919495245870),(878,1819512527466643500),(879,1842030525603495980),(883,42374031015687956116926990357118828678),(884,307041168527758110209454997532),(885,3350845),(887,574473999819390250738065793106),(888,80273342496875),(891,2576121063724932449364843182899244),(892,277331515718200808123054522372),(894,3187015),(896,3252551),(897,3318087),(899,14942340130748496445506),(900,92368775725188),(901,14610298737421724516418),(902,224307217989731),(903,77380661420846272550281435),(904,72542190441645131721768992),(905,391858252457172999),(906,1148557008301646014),(907,906210496653181138926179958844),(908,262474119626695511910847709250),(909,626472622282310627746025013436),(910,4464621033075992297545),(911,8560320671284265795717),(912,3318109),(914,1085469776657326242),(915,563000534983155748),(916,3318111),(917,1026900988382969956),(918,3099179116718851145732),(919,900800198816596040),(920,954843394345042004),(921,1134987379439861884),(922,232759024621416237632183123972),(925,1010196854899879905402200621122),(929,2150158271677774314972788484874287),(930,1143994578694602878),(933,1080944183911415920),(934,963850593599782998),(935,819735405523927094),(936,1035908187637710950),(937,1008886589873487968),(938,810728206269186100),(940,9664471073),(941,657604719426961424),(945,9335137996365948010692),(946,54429382639636),(953,9408979022454189686972),(959,9335137994716412084412),(960,47832447229983),(967,121501739794500),(972,138554573168781),(977,1148557009375502556),(978,80273342496798),(985,1139528367697477686),(986,307042076882518952194490089516),(991,1639378441399312433),(993,954875284611965093),(995,1148557009375518910),(996,116554742792225),(997,2271773491464582780496249394085892),(999,3837377668281373466660),(1007,138548934582325),(1015,51682885427219),(1023,53332018634781),(1030,1117012568181407864),(1038,5192928283521803164900275335512086),(1043,69822545387549),(1044,1139533859148005463),(1058,47832447205407),(1060,572024227046481959),(1062,653663775765798617456075390980),(1064,77380144857964065217847501),(1065,819754094738202676),(1066,9408843898519966613556),(1068,1062977070777794597),(1069,3837377684775725842509),(1070,572004985123282975),(1071,1139543212379906212),(1072,69823015157791),(1074,1116972980930379896),(1076,2292169807571370293487072987627524),(1078,981901280825409620),(1085,441403896880578610),(1095,572025877991931983),(1104,2515281263158786803703400460992540),(1119,1026940575633997924),(1122,9298185943824139755625),(1131,50583374045252),(1135,12839492374438441771036),(1142,32989040082975),(1143,32989040074781),(1144,463922444504809545),(1145,463924093772251215),(1147,69827377741886),(1148,572025878461472799),(1151,69825297276990),(1152,1040457421158785193),(1153,572024230469492798),(1154,1153061708313116883),(1155,247607957420766206619247853574),(1158,34088551882774),(1160,1148557009912430812),(1162,9335128966624020021405),(1163,69827377725500),(1164,15033172022),(1165,572004987136565279),(1166,16643981366),(1167,8744567407048492089396),(1168,495453140528439366),(1176,6443139144),(1177,4464621033075656753200),(1178,6443155528),(1179,15100198984),(1182,17614360195764021198591594200123359236),(1183,69827377872990),(1185,47834460618772),(1186,69827377872958),(1187,1148557008704381135),(1188,9445881522748867313852),(1190,69827176415287),(1191,572025878663061559),(1194,30240126828564),(1198,9445872508951536042172),(1199,262470492037476332793191841836),(1200,4990069519723467428909853051265186),(1204,572019281996005438),(1205,572025879736918069),(1207,9297731038477850157111),(1208,442420),(1210,876598),(1211,463922444504735795),(1212,16711483446),(1213,9445872508949925167261),(1214,8053768264),(1215,1148522920622260386),(1217,9335052421375286984858),(1218,46733808001044),(1219,16711942240),(1220,65894242622850078675615876),(1221,69824827285535),(1222,29140413816852),(1224,563017030140600349),(1225,32989040254996),(1226,117654254436385),(1227,69822679760934),(1229,508960090515644448),(1230,572025878663045173),(1231,13540387581146570522690),(1232,2271904730338006202848682145497134),(1233,69822209851423),(1234,69825498316831),(1235,34088551882790),(1236,9445881522749001547998),(1237,32039670540121858879045636),(1238,463918595274367007),(1240,32989040255012),(1241,262473514794756239832910438404),(1243,572010484829143110),(1244,454914145604223049),(1245,572019281996005407),(1246,108308070047826),(1247,9335137999111840972962),(1248,69822679785510),(1249,468430989786751023),(1250,1139514621251829917),(1252,3984965149814021595204),(1253,9335137996365679403184),(1254,9003074085041039228997),(1256,69827377856604),(1257,76473634987712128990462130),(1258,122106193731488467680346156),(1260,454914145604149268),(1261,68723168157716),(1262,314470321470415540720478142508),(1263,68723637919776),(1264,633901471333153050184327495884),(1265,1148555905367113890),(1266,68723033899040),(1267,68727664943149),(1271,74357940935341591244529842),(1272,8412616116498780954676),(1274,8412616117598292582454),(1275,563017029469773901),(1280,4169432588350818664516),(1281,9408965512754617892927),(1282,1116958684124471349),(1283,563000536661000252),(1284,4169419070955336572998),(1285,382843355278901268),(1286,92367500353631),(1287,990895282651799685),(1288,463926292795432998),(1290,436895898602676292),(1293,9445881522749001547966),(1294,47834460635158),(1295,810717756143362100),(1298,563000534983155732),(1299,1144031964371361887),(1300,3136216737647807332357),(1301,594278926303840326246733062286),(1302,2039860),(1303,11275083809),(1304,819724959559114806),(1307,30240126844959),(1308,563017031214342189),(1309,1143983580423577623),(1310,2555846082063747991168796903096350),(1311,67626274054214),(1312,2039862),(1313,98962556485665),(1314,1085481870748164238),(1315,68727664902197),(1316,9003056068993060470893),(1317,1112516666678870180),(1318,1008859096780546086),(1322,562996688168853533),(1323,31435871780652443064893447),(1324,1134975281657208885),(1325,2535563671855448907461402672087084),(1328,572025877991710751),(1329,563017031214735420),(1330,468430991934283783),(1331,463922444504735766),(1333,9445872513900143747260),(1338,8892371100950437871782),(1341,17614360195764928077432756408097587204),(1342,9408965512753543241791),(1343,9335183032362221281449),(1345,69827377684511),(1346,810717758291107892),(1348,633902378211998707192077582498),(1350,77380661434359819607163062),(1353,8855473082259450224692),(1354,139650191056927),(1356,62126567981073),(1358,9372026978707803414633),(1359,8855464076159304409142),(1360,9371972920119112179817),(1361,1026930674324283422),(1362,1080989268317249641),(1363,8412616117600708796470),(1366,109963377180735),(1367,8412616116501197168692),(1368,9445872513899338244253),(1369,30240126787613),(1373,105015105691788),(1374,4169432588350818648072),(1375,382843355748802580),(1376,9445881522749001416894),(1377,69825498669118),(1378,123314603042287727034376258),(1380,436899197338517535),(1382,1010193228048634083570570797104),(1383,20605326119329653072614739004164243522),(1384,47832917008403),(1385,53332421550148),(1387,572010485097603104),(1388,9445881522747390746814),(1391,572017632325591071),(1392,37480722203630075017445425),(1393,936845490053587077),(1394,69822679752751),(1395,1144034165945630846),(1397,508960089911697440),(1398,69825297080351),(1399,16912310332),(1401,8389484636),(1403,8389361723),(1404,68725584339004),(1405,69827176046639),(1406,495452590638293065),(1407,69825296998447),(1408,307042983687519092713074475052),(1409,68726255427661),(1412,37480832969660160073408558),(1414,9408979023553701462238),(1415,9408979020803647135934),(1416,262474118187664802384907116550),(1417,68725651120160),(1418,468430992672219143),(1421,3837386691975651647561),(1422,3837386691975785865248),(1423,4058752127208774099017),(1426,486445941273698372),(1428,468429892825489444),(1429,30225949719762040749342724),(1430,8523702366),(1431,8523595835),(1434,77078356138431724748464290),(1435,12684083232),(1439,69827377455136),(1440,37782953708079925550268453),(1441,4612172464368527114300),(1443,68723436421151),(1445,9408947493956987895931),(1448,69826370846779),(1449,15053034108739421585474),(1451,9335137996365948010660),(1452,123314344747336099095494722),(1453,2271899778577775274351287710793772),(1455,77078097884011393944461478),(1457,981902380337037398),(1458,2576128491365168170659189658861612),(1459,50583642480708),(1460,626471413061253001856599474333),(1462,122408425186410819356295234),(1463,119688342092277903713206338),(1465,563003286044188704),(1466,68725987065885),(1467,8560329703775375245478),(1468,9297978721614351212598),(1470,572025879736934462),(1471,9445881522748665798861),(1472,69826371133471),(1473,3837359659931050475552),(1474,1842000837849948164),(1475,92365487071323),(1476,279253416621113366),(1477,136347495424055),(1478,4612154448320548937801),(1482,18611402971251436539972530031500501053),(1485,68725651497020),(1486,574473698178451860764287598726),(1487,56628540227631),(1488,463901001544548359),(1490,896324634722041929),(1492,436893149621911583),(1493,130300517253180),(1494,88255422209552704338296836),(1495,77078097884011393944461510),(1499,69823015346208),(1500,572025879736934494),(1502,76473782561672966145056988),(1503,9445872513900143747292),(1504,3837377677628094857224),(1506,1067410293070250052),(1508,423386199433338911),(1509,1035937876733272169),(1510,9408924968812025708689),(1512,1080990365681393769),(1513,1080973873006977129),(1514,53332153073695),(1515,9003096605238333579428),(1516,572019281391935567),(1517,307042983687519092713074475045),(1519,563003285842878496),(1520,2576128490155799620174094440783916),(1521,17614238560735380151456110419145769004),(1522,53332622934047),(1523,68725181423645),(1526,1040457421293019305),(1527,15089819494550180372486),(1529,563003285440069692),(1531,633901773896676362166604251298),(1532,30240126787606),(1534,9445881521099398504670),(1535,563017029805056045),(1536,53330005327903),(1538,4949482416688578056024804088381572),(1539,563000534513369133),(1540,391858251249369095),(1541,77380144857966262831538351),(1542,9408979020804116619421),(1544,69823015346224),(1545,9408852908469007302810),(1546,123156577378391),(1547,69822679760918),(1548,69822679785494),(1549,995412079304810661),(1550,53330475188253),(1552,53330475188255),(1553,572017632325853246),(1555,9445872508950931800237),(1557,9371513496329654018103),(1558,4021858626415561875526),(1560,572025879535558743),(1561,563003285574426644),(1562,2555860942180513008015369606545454),(1563,1918587496001439842308),(1565,15053115172981817532478),(1566,981897982156275784),(1572,463918595878494230),(1573,76471790025011701868167220),(1575,47832447107091),(1578,139652338819167),(1579,901257829432703996034072281156),(1580,6641377364520427208759),(1581,76473782561670216627486877),(1582,1148541614467727558),(1583,508963937866604583),(1584,68727664771117),(1585,84023517582450822507380754),(1587,69826371084375),(1588,279807395833728110513388732462),(1590,4464566973385440542788),(1591,53332622811168),(1592,16710811732),(1593,1071983720276615337),(1594,30830043577577798159613956),(1596,138549807513654),(1599,69825498415135),(1602,1747451633954234372),(1603,152464114477142015958780081212700852887598),(1605,19949194683203772953444356),(1607,4169459613798484222000),(1608,1008926177124515936),(1609,77380587593335931865243849),(1610,7181320242),(1613,572013781216305199),(1614,130306893258909),(1615,247607957346947703477347958790),(1617,4686022496006420889679),(1620,572004986935435337),(1621,92365487046743),(1622,9408979022453115682973),(1625,119687567288493311217205314),(1627,756674562225774647),(1629,563003286044188703),(1630,1148550411634647206),(1631,9076870068535266394247),(1632,69826370822199),(1633,2150158270771006118239079124811820),(1638,572008833883758630),(1642,3394583752918373408805),(1643,1315079681447600149),(1644,468430992873914404),(1645,68723637919792),(1646,1842030525804879918),(1647,2150175606465360032561456914800686),(1649,2535563670948496279326199804018734),(1650,68726725238869),(1654,69827377856572),(1656,21104030009139818081447655068085469228),(1658,4058752127208505663561),(1659,572010485164728400),(1661,454910297112125460),(1662,572024229798355023),(1663,1002768005627685544232784904196),(1664,572013783632502857),(1667,31435797993689342836023328),(1668,8523726907),(1669,9408924972111030116527),(1671,62126568210477),(1672,136347495702561),(1673,4169459613797343174701),(1674,108307734503444),(1675,436895898468458528),(1677,2292174755704676234238832788545585),(1678,633901773675301922482066571421),(1679,32040297616812779986280454),(1681,468426593351049284),(1682,17614238560735380151424580822768017425),(1683,69827176546359),(1684,9335151509363719110844),(1687,554003234286264358),(1688,2251609936497483573855380341899308),(1689,53332152868895),(1691,14610298722576773791788),(1692,468430992672546863),(1693,1026930677478531177),(1694,1744450652739608897727085804568580),(1698,8389492795),(1704,508966138500735047),(1707,572019281391763503),(1709,69825297096763),(1712,1148550411634647238),(1716,119688268305299409180672066),(1721,563000536124137532),(1729,9003096605238333579460),(1735,981897982156111924),(1737,9408924972660920434886),(1741,1035947774888738918),(1743,391858251249393671),(1746,1085493417432424617),(1753,1819512527668027438),(1755,37782953708079374922121269),(1758,68726725247029),(1761,67623992074276)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2506472 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xadc24d84091021 0x20842d08333065a 0x2052196c823145a 0x204415e83df0712) (w 0x208c51688210b42 0xaf41f489f0857b 0x257c379815b0b72 0x1304012832d0daa)) (q (w 0xcf42c1858118d2 0x19841b4881b1016 0x9ec32f86230b96 0x28b441088230b42) (w 0x168215ec4b311f2 0x2084411833d87d2 0x10264f888f9145a 0x23e451684cd1041))) (q (q (w 0x13342048810899b 0x59426e44098966 0x202c20484c1098a 0x172c33083691036) (w 0x23e413d865f0c46 0x11145de4409857a 0xcc419c849b102a 0x204435784c10a8e)) (q (w 0x207c204885b065a 0x186c41188ff057a 0x23e413d865f0b96 0xaf658a8ba084f7) (w 0xcb6516833d1041 0x127a19eca431029 0x2c3206ec45101ba 0x10544df44098c1e)))) (q (q (q (w 0x363c2218d1d0c9e 0x13363e289c512f6 0x102226ecc570795 0x1bda274c597091a) (w 0xab450a44eb965e 0xb1628a82c489df 0x196c312826d0dbd 0x1cfc181835d0cc2)) (q (w 0x2c042ae846b06f6 0x203c2d4881b1016 0x322a27dc637065a 0xc2418180210062) (w 0x109427c83af079a 0x13040b284fb10b6 0x143c569880b06ca 0x28b4410832d101e))) (q (q (w 0x5ae0b5865e89f7 0x1417383030926 0x1a8438087410102 0x20636a870b0dae) (w 0xdec32d835d0605 0xb9c18244ff88d6 0x20438080010036 0x33ec21484ff0e16)) (q (w 0x174425584ef1372 0x27c456984fb0b96 0x16841e8881b1016 0x203c40b850f0b52) (w 0x2065168821065a 0x168404083e31021 0x205227dca2d1042 0x203c28784fb083a))))) (q (q (q (q (w 0x28b44108817065a 0x28b420e882089f7 0x144e1338c20883b 0x2c044e445259012) (w 0x39c251838306f6 0x260c112815702b2 0x16a4287880b0802 0x177c196880f0c1e)) (q (w 0x16643e28b0f17ee 0x19cc31585a10812 0x10a431b8a2d1042 0xa4c5698ae0844b) (w 0x39c251837b1392 0x363c2b3864f0452 0x13343bd8429044a 0x1024587859904ba))) (q (q (w 0x19cc2d0850f1016 0x28b4410832d101e 0x38c34242258c6e 0x1492149c45d0f3e) (w 0x8a4149877b04ae 0x21543cf85670c9e 0xf8c40889f1044a 0x205433985a10f8a)) (q (w 0x143c27d8825083a 0x208440b832d101e 0x3743cf4225945a 0x20942d0845d10aa) (w 0x3765168821082e 0x27241418ad317b5 0x127c25183570706 0x1664266877b01ce)))) (q (q (q (w 0x20444f880dd0812 0x205411284170bde 0x13ec4128673083a 0xcb4407850f1016) (w 0x28b441085a1102e 0xb9a06ec5a90c6e 0x89618183090062 0x11ac149c37b0935)) (q (w 0xe1c660895e883b 0x15ec25583db0d82 0xf6e231895e870f 0x1322266c46f17c9) (w 0x34e432e44fb82c2 0x62c6ad8ce28a4b 0x14ae30e865f127e 0x2b3a296c15d0529))) (q (q (w 0xe245be869f070e 0x206c405881f1526 0x2dfa1c3cac31032 0x6744d4452f8ce6) (w 0x676315866917ee 0x64229ac37b1751 0x146410a453f8446 0xd2c1664215895e)) (q (w 0x1a5467d4027804e 0x20121a5c2b10a92 0x18cc392454f840e 0x131a2bac5c70cca) (w 0x5b40c844c786aa 0x17645af416d8432 0x48c24741918bba 0x512247c6150a3a)))))) (q (q (q (q (q (w 0x984346414589b6 0xef431a458384d6 0x164e044874a877b 0x15c21dcc3b913a5) (w 0x7622b8c6030216 0x37c3d645a58fbe 0x2f4c40145ab8eda 0x1fd400387f28b5f)) (q (w 0x178e15889c88b63 0x27e1d6841f013d 0x16b41b084031341 0xa3c32f865d0302) (w 0x291c19c863715de 0x17be11d89170c3a 0x190c0bf833112bd 0x2c4c57b82970522))) (q (q (w 0x360c60d885e8c0b 0xce44cf46078ac2 0x187448b863f0e2e 0xd8430e86410806) (w 0x2f8a305c94511ee 0x31bc24f84a10836 0x7b40cc81ee8c6b 0x17ec33a819c8333)) (q (w 0xeec3aa46398896 0xa3c0af863e8cb3 0xcc4616466d847e 0x24fa342c27713a2) (w 0x1a5647b868b8316 0x1102163c445058d 0x17742714441888a 0x7de1f381f6888b)))) (q (q (q (w 0x2f02226c00b0899 0x14dc3da44e38a1e 0x5de0b681768bbb 0xaba1b9c67b06e5) (w 0xac414142af8c8a 0x191601e86e68507 0x1d0a34dc2651711 0x11740e341438286)) (q (w 0x50e0a18c868d5f 0x14aa087c055021d 0x2bcc302452b965a 0x220428488ce8c0b) (w 0x1b8e1cf83668d83 0x1b9641585091069 0x14f429d8c59106d 0x12f668a84bc8dcf))) (q (q (w 0x12f2376c3351655 0x216225ec00709fa 0xf146de87270a8e 0x2fa379c23b0556) (w 0x175a37ac799193a 0x18744a2825d02e6 0xa8438c41738756 0x18740b989f70a76)) (q (w 0xeac1ea847718ce 0xf5629b843a8543 0x2d9a1ebc3b707ad 0x107c57c8ce5172a) (w 0x358221dc3ab062a 0x5c009800d054a 0x63c095453b95ce 0x1c3a2e1c5c309e6))))) (q (q (q (q (w 0x1eea37bc6790c62 0x24fa387c91b0052 0x25fc54442e185c2 0x20fc4c587ba8e2f) (w 0x1d0e06f82948e4b 0x25fa38bc6110e2d 0x12ec5b3474b8016 0x1c20f8ce50876)) (q (w 0x278c0c784f28977 0x22fa0c7c60d0bd6 0xe6c61e853b0a1e 0x164437b816f072a) (w 0x52433c865509fa 0x169c0fa86688293 0x18c42428139025a 0xe6c1668009001a))) (q (q (w 0x369408285c9072a 0x2f2c19d81b50aca 0x19e427e81470292 0x8ec0fc80e08293) (w 0x6e43b880df052e 0x1ec41cd83b50342 0x2f2c19d88cf1b36 0x123c3228d3a83eb)) (q (w 0x7e4407448f8b22 0x1d9c06f82970476 0xe6c1da81a10372 0x142444087a7187a) (w 0x123c5e5833b03ea 0x1c5c3a58489090a 0x19e4005802907a2 0xf0400383f90292)))) (q (q (q (w 0x1e9c047808683eb 0x21e1fc80070a12 0x1b940438bc90f61 0x2a9a043c3f9000e) (w 0x21c17a8aa31792 0xfe41e8845d0912 0x278a043c1f5000e 0x2ff43358d3b1a16)) (q (w 0x19e400585910296 0x158c0978c048297 0x4c2097c5bf0b8e 0x1794097839b059a) (w 0x278c00486650bb2 0x19ac1e08195025a 0x10fc2d2412d8cf2 0x29a097c1bd0052))) (q (q (w 0x304c111825b018e 0x3ec08380e1025e 0x12c31886651496 0xe6c1d18013059a) (w 0x2f2c27e8029072a 0x7d40a586e50676 0x21c33c866b120a 0xf0400383f90292)) (q (w 0x304a007c009001e 0x2f422c40a7825e 0x38405384a70782 0x12c26a80fb020e) (w 0x14fc2ec85e5059a 0x15d40bb85630372 0x2400785bf0b8e 0xcec5e584fd0052))))))) (q (q (q (q (q (q (w 0x24140fa814b0dca 0x2c04386790cd6 0xf0400383f90292 0x366c2848c3c801f) (w 0x66c0dc8050814f 0x1461ca83770b8e 0x31e0de80290b49 0xc9c063812f0145)) (q (w 0x3ec083810901c2 0x29c372833b1796 0x304a051c00707f2 0xb3438f853f0f1e) (w 0x179405184d50556 0x29c31886650bb2 0x3c17c885100a2 0xf443358905025a))) (q (q (w 0x19e400584fd0756 0x21c0a5833b1796 0xfe40fa83c10292 0x14243c6400f800e) (w 0x295452c40518f06 0x1c02883ab0052 0x135401380c48147 0x10fc20a8c130be2)) (q (w 0x78a062c2190446 0x31405180e10c06 0x7d4372833b09fa 0x21c0a58597014e) (w 0x16640ab82210432 0x2c1e08149001e 0x30a062c00707f2 0x28c0978bcd0096)))) (q (q (q (w 0x3ec083810901c2 0x2f2c1118219018a 0x55c0fa86e50676 0x165c053800b0b32) (w 0x524043814b001e 0x12e00383f90782 0x28e1fc80a50145 0x10fc4aa807d00a1)) (q (w 0x41c07080a31826 0x1b9419d8bcb01f6 0x29c2cc815703ea 0x179c0a5800f0b2e) (w 0xf040a4804b1512 0x1c1fc800b010e 0x245ce40a38cf2 0x292c26882cd0b7a))) (q (q (w 0x2a242ec85e50146 0x19e400584fd0096 0x52c19d8bcb03ea 0x1c1e08149010e) (w 0x3e007859907f2 0x3c33c839b094d 0x1f44aa404b810e 0x134c07d810701c2)) (q (w 0x12c224834700a2 0xcec372800f0ac6 0x7d4043814b1796 0x1c27e83c10292) (w 0x1444471400f87f2 0x26f4480404b9102 0x18642d78be706ea 0x21e21a806f154a))))) (q (q (q (q (w 0x2874047c08f0325 0x16bc0fe80bb05a2 0x1c1fc800f0c32 0x29e00685928147) (w 0xdd430181070495 0x18642d781bb037a 0x23c0f740c3954a 0x13dc08a81210186)) (q (w 0x69c0fe80bb0146 0x12bc306804b010e 0x3c2d78aa500de 0xeac30c80290016) (w 0x3e1fc800709fa 0x35a4047c09906bd 0x12b407886b90e0e 0x32540f585d704e6))) (q (q (w 0x4540908c4f0186 0x136c259800b0756 0x298402681a70c3a 0x16bc1e882ed0176) (w 0x2a9425784fd0c32 0x1c014804b00de 0x325438c85d68133 0x240408383488147)) (q (w 0x30c1ba81470c06 0x1bbc23880a3037a 0xbb402680bb0132 0x16bc00584fd07a2) (w 0x136c55284af0966 0x186404381a700de 0x12c447861d13ee 0x21e1d580070052)))) (q (q (q (w 0x180c48081070725 0x11ec0c94099895e 0x4fc04381250dde 0xa42d7806f0096) (w 0x1c27e83ab0c32 0x18542bc8172810f 0x2fbc4a140c398e6 0x1b9c415831b0842)) (q (w 0x27dc44784710186 0x1c27e83ab0dde 0x1540e085d30b9e 0x494015802918f2) (w 0x1c27e80090132 0xa8463c40c38782 0x31cc30a82d10af2 0x12cc26d802917da))) (q (q (w 0x31e2388706818b 0x175c2568ca90dde 0x20fc41b861d13ee 0x30c062804d1056) (w 0x13f41d5802900ca 0x49425984db000e 0x1bbc44780c680cb 0x27dc37385d7095a)) (q (w 0x1c27e83ab0c3a 0x12cc387804d09b6 0x13f40048099024a 0x7940de83c1000e) (w 0x30e1fc800f00ca 0x31601484bd11d5 0x1a1c3668a3b0331 0x30c062807f00ee)))))) (q (q (q (q (q (w 0x1940f281bd009a 0xac26d83f9001e 0x208c54286ee80cb 0x49404c8065104a) (w 0x13f41d580290782 0x241fc800f000e 0x1082032ccb70013 0x28c0e087f10ffa)) (q (w 0x250c1e4829b083e 0x27dc259802b09b6 0xa4402888f0c3a 0xc6a04cc1690756) (w 0x175c23881d315de 0x2fbc3a4870d02d6 0x1940b4809900aa 0xeac30e89f7111e))) (q (q (w 0x136c00780870b52 0x2440284b30056 0x24403802907f2 0x11ec5514009801e) (w 0x231455081250dde 0xeac01480091a76 0x3c1fc800709fa 0x27445ff855a8013)) (q (w 0x1dc5f784230e7e 0x2a8a032c61d00fe 0x2a8401488c51506 0x26600383f9001e) (w 0x287405180690841 0x250c1e482ff083e 0x1c28789f70756 0xf4417687a080d3)))) (q (q (q (w 0x241fc800709fa 0x1c4c3ce8099095e 0x1e9a051c3ab096a 0x27dc1eb80c388f6) (w 0x220c21d861d111e 0x16a41d580a3018b 0x136c1fc800f010e 0x20da051c0990966)) (q (w 0x1a2063c7fd05da 0x223c30e89430536 0x80403a40698756 0x13f440382ed1082) (w 0x3c04c84af0012 0x1d600383d107f2 0x1b9c03480650f3d 0xeac44780550402))) (q (q (w 0x29840f2861d13ee 0x1e7425984db0b52 0x1944b840f194c2 0xf4407880c700d2) (w 0x12cc26d85a909fa 0x223c0038055095e 0x28c30e89f70756 0x3c04380090132)) (q (w 0xeac062807507f2 0xfe400780870b52 0x19604c84b309b6 0x20fc007896f11d5) (w 0xfe41e8880505da 0x1c27e8099095e 0x2601480650012 0xa43608a830f61))))) (q (q (q (q (w 0x142400783f900ae 0xb82032c009000e 0x1b0403288770186 0xfe4007800900ae) (w 0x2600380290756 0x91467681651361 0x187c2018640801f 0x1a6014888880cb)) (q (w 0x7b203ac3831a2d 0x170a043c20f041a 0x13c408681070616 0x360c5eb84af0c26) (w 0x222a04cc6030a2a 0x2332051c0290032 0xa4051888b07de 0x245a061c3e7113a))) (q (q (w 0x24fa059c0b3016a 0xa42062c35906ae 0x2012063c23b01be 0x62c27640f18bb6) (w 0xb0418241098306 0x99c3dd4125860e 0x153c00488e6825b 0x22dc69987ba825f)) (q (w 0x4be4028c79025e 0x1ba2098c0e30f75 0xa44043814982ba 0x99c07182950d36) (w 0xeb41d78420810f 0x26920a5c3cd0792 0x2c920a4c5130292 0xce44d541738a02)))) (q (q (q (w 0x5de15883cd19f6 0xc6c5f086b118c5 0x6662ea83ad075e 0x5e60bc834f0aed) (w 0x16da0e9c4670d29 0x1e7a0b1c49b02c6 0x6dc09341f59976 0x6de236895e824f)) (q (w 0x7e618e832508a5 0x836232837b0941 0x205210cc62b0d01 0x6dc65d41f583ea) (w 0x38c5648b470766 0x31fc0ae84ea836f 0x372110c26f134a 0x2094111c4e90f46))) (q (q (w 0x1d4564880b0442 0x127c20b8cbb1046 0x34bc31e422181c6 0xa542ad817d0302) (w 0x2c4c4af826b0436 0x92e383873d168e 0xe2c411832d101d 0x3a424f84a1084e)) (q (w 0xa6e30284a284b7 0x13b2150c42f0482 0x42414a817d0302 0x126c198863c8583) (w 0x99434642cd8856 0x17541d78c6285c3 0xbe6351865285db 0xbfe40a832d1046)))))))) (q (q (q (q (q (q (q (w 0x133a17cc2f91029 0x184c25784f1174a 0x13ba185c5791526 0x2b3c192c65d0b9a) (w 0x202c25985fb0616 0x208c56183e31022 0x662185c81f0712 0x205c2a589b90a9a)) (q (w 0x1a8c404880b1036 0x11bc20e881107a2 0x203c40f83890936 0xc941c3419987c6) (w 0x66418585191526 0x1fa4351880906ea 0x203c1f1841d1022 0x2054516882105fe))) (q (q (w 0x208a0ccc54705f2 0x1aa417643258102 0x3042176c5590e6e 0x11bc176815f02ce) (w 0x12cc2d483d111fe 0x202417c8199064a 0x20541f188110d46 0x1b5439b855685db)) (q (w 0xc9425982ed09de 0x202c40d81990b52 0xbfc407841d1022 0xbe440a83e31586) (w 0x18458a84208333 0x46c0e2842085db 0x12a417681f103da 0x17ec62584cf0a12)))) (q (q (q (w 0x205c48f82ab0a46 0x206c4dc83c9078e 0x20443f486a31012 0x16a44118a2d1042) (w 0xe0c00d89aa83e3 0x2062176c303060a 0x45416884e514ea 0x142419589a0864b)) (q (w 0x2084405881b05ee 0xbde2d4880f145a 0x178c1768325102d 0xcc210814b05ee) (w 0x7ac0f6865d030e 0x7c42ea85cd075e 0x203c20e88111036 0x20541f18ac305fe))) (q (q (w 0xbe441186a31012 0x6ec1dc41f18332 0xbbc08a8d8f03d6 0xc2c27884f30ada) (w 0x184c25785190bf6 0x178c2bc8a93102e 0x207c1ba83890e3a 0xbe4411819903e2)) (q (w 0x20443f486a31012 0xbfc40783e3083a 0x287c40a8a2d1042 0x25820ccc6a31012) (w 0x184c2578215029e 0x2abc070891f0bf6 0x13f41ba85110a1e 0x203c51688210f8a))))) (q (q (q (q (w 0x2bb40a440e19046 0x1a8c404881b08de 0x109c214817b0f3e 0x6641f18811102a) (w 0x2da453f86508293 0x1f142fd8149138a 0x109c41184170fd2 0x20440cc84290ef6)) (q (w 0x208c040881507c6 0x20540cc8811084e 0x1584040414987c6 0x2020a7c4271046) (w 0x208c0a781490a46 0x1fa40cc8811084e 0x9ea040c3e3102a 0x1e7c351880908de))) (q (q (w 0x1dec0708149902e 0x105c40884270852 0x20541f187e90332 0x57c2ee414f85fe) (w 0x24cc660871d04f2 0x20640afca93070e 0x10940a784b30a32 0x109c214877b01c2)) (q (w 0x1fa40cc84171022 0x20841f186a31012 0x20440f8389145a 0x53e17f880f102a) (w 0x1a8c40484db02bd 0x207c1c48a2d1042 0x271405280c082bf 0xbbc09081511b1e)))) (q (q (q (w 0x15b42bc84f109e6 0xc5c34f830b159e 0x206430984af042a 0x202c3e284b302be) (w 0x3844118419084a 0x204421384290ef6 0xf8c3f48199082e 0x2054040881f0712)) (q (w 0x5240a782ff101e 0x109c214877b01c2 0xf8c4088199082e 0x20617f88150fd2) (w 0x208c351894f1011 0x205404088130b42 0x214a040ca2d1042 0xa82070c8150d46))) (q (q (w 0xcf424f414981ce 0x20541968823084e 0x38440983e31022 0x88c24c82da829f) (w 0x1d7c0dc81f51046 0xf8c40a881104b6 0x20441280e11026 0x266a0a8c7e90a3a)) (q (w 0x203c0a8881f1486 0x1c420a8c815029e 0x20543cf80e30442 0x38440983e31022) (w 0x54440c814f101e 0x13a414e80dc829f 0x204c04088250fd2 0xe3206ec81501c2)))))) (q (q (q (q (q (w 0x2b320a8ca9914fa 0xfc0d0869d0a82 0xc0c1838a2b0566 0xe2416882f10076) (w 0x6c1e5415f8056 0x2d642108693157a 0x1e7c2368087010a 0xea41dd87550056)) (q (w 0x20240a7880b1036 0x205420c84270d46 0x38440983e31022 0x21c04584208057) (w 0x1d5402f879f08da 0xf74168815f0606 0x2094307881b0056 0x1dec0a7845d0102))) (q (q (w 0x20841ba86a31012 0x207c4078389145a 0x204440a8419084e 0x1d7c070881307c6) (w 0x2aec0a0866e8057 0x283c02389c5035e 0x18ac0a8875f0056 0x128c20b84271046)) (q (w 0x1f1440783750712 0x204412860f0fd2 0xf8c408814f08ba 0x20543bd80e11026) (w 0xae40f8a2d1042 0x109c58981b70f3d 0x206c015832d1046 0x207c07688111016)))) (q (q (q (w 0x204c1f186a31012 0x204a015c81501c2 0xf72023c0e107d2 0x183c1b8804f0cb2) (w 0x53c22e8081104a 0x14a027c0e11026 0x89c4af803b02f6 0x1240278d8f0802)) (q (w 0x6e45228ae300ba 0x11c407838b0ebe 0xecc251837906ae 0x208c2138af71626) (w 0x206c3bd802b01ba 0x20943f488151016 0xf8c408814f0102 0xa82015c0e11026))) (q (q (w 0x90403284a306ae 0x53c40580dd1046 0xf8c408802b0852 0xee40a80e11026) (w 0x203c19684a51045 0xec40f84a30712 0x204440a802b0852 0xcf4070881307c6)) (q (w 0x204400488128057 0x28b441083f107ce 0x37c54c402b8056 0x574698403b84ce) (w 0x2b0c5768c6f0942 0xa544308b8115fe 0x1712023c26f01c6 0x165c1ca866b02da))))) (q (q (q (q (w 0x10f42238b630912 0x1f5419b856114d6 0xd6c273404f8c56 0x10f42238b6280a7) (w 0x206242813280bf 0x21e242848916c5 0x85a06ec2670f55 0x38631281c304e6)) (q (w 0x20c56882651a6d 0x40c36486c70d4a 0x17cc39a41338042 0x1a600c80688283) (w 0x53e453812f1129 0x270c0c641518c8e 0x9e40c485870232 0x57e572818c82bb))) (q (q (w 0x9e40c485870232 0x6401488908233 0x66619a86f8831b 0x301c3938643097e) (w 0x28942e6807f078e 0x6de0de8427085a 0x24340f7818314f5 0x2f440034183837a)) (q (w 0x70e0c688e28377 0x225a0f7c0090fe5 0x1e120f8c8a90012 0x21b20fac7870012) (w 0x222a10acb630012 0x77a110c89d0012 0x88e1228ced02ca 0x2262051c0a31139)))) (q (q (q (w 0x110c35d42279052 0x96e034889a848b 0x5a139c42b19e1 0xdac1d2427b877a) (w 0x7642e78a46853b 0x2db409d42db8476 0xa761a2829c8277 0x1e1a176c44b0c9d)) (q (w 0x235a177c7850052 0xde467b42f1884e 0xbe60fe87f485ef 0xbfe0148c33025d) (w 0xa8205ec40d0179 0x15241c842a180ca 0xc2e019810e860f 0x9a460c89c103ba))) (q (q (w 0xa43d54317837a 0x7b418581ea864b 0xa44071830b837a 0x77404581f2865b) (w 0x13418b8c1903b2 0x2dda0f9c1bd03ca 0x7a2198c9c1022a 0x1524183834b0786)) (q (w 0xfec4c341e98a1a 0xcf6289879c866f 0x81c19b8a2d0476 0x5f414743379482) (w 0xd2613389de868b 0x24420a8c3f502a1 0xac43f9434b88a2 0x19c40ce434f8fe2))))))) (q (q (q (q (q (q (w 0xd6e227878686b3 0xcdc10383eb02a1 0xcde006898882a3 0x29a188c3111009) (w 0x26a2053c0170026 0xcda1afc59d091a 0x29a13dc27b0026 0x347a053c44308a2)) (q (w 0x162433043378456 0x347c0bd804486d7 0x1ea2022c4db022a 0x2d40ed43718f02) (w 0x9040de8353122e 0x806100802a816b 0x3965a180e503b5 0x8ec169c54905a6))) (q (q (w 0xb8612f82e086a7 0x1a2464f85530e15 0x187c03980791812 0x19044c986430b9a) (w 0xdd60de8247180e 0xdd43208355147d 0x80c0154377848e 0x31404f895e8407)) (q (w 0xb340b3827d0196 0x23dc320849f0936 0x2bb4213861d13a2 0x1d040b5409f88de) (w 0x9f61bd84930dae 0x200a023c46f008d 0x7bc401438782a2 0x1b8a0f7c3f707da)))) (q (q (q (w 0xc4447743918a36 0x199a1c9c79d0ef2 0x28b21d1c5991816 0x25e440285130476) (w 0x8ec51243b38f3a 0x72e0e5802a876b 0x5fc2198cc303b5 0x127a1dcc291052e)) (q (w 0x35144af43bb8836 0x236400c888c877b 0x23fc27289b68793 0x56c6e143d79846) (w 0x8dc1718297148e 0x78e0f1802a87bb 0xaa1f7c5ff0055 0x72401543f58c06))) (q (q (w 0x41e083802a8393 0xaa085c10b0055 0x744104410d821a 0x44e0e881128413) (w 0xaa12ac2550055 0x1c4015424d849a 0xfee606802a80e3 0xe82200c5730055)) (q (w 0x74415743a183a2 0x2fe0e880be855f 0xf52108c2110055 0x15c401543d583a2) (w 0x10860e886e6881b 0xaa0e8c1d10de9 0x2614186402b8132 0x54444940998576))))) (q (q (q (q (w 0x23dc1b0847e8577 0x77a21dc61d0cba 0x2ee20efc07f1452 0x864335443d96da) (w 0xdd210cc60d0cde 0xddc24d4375885e 0x190429e837508ca 0x91c0f2804d085e)) (q (w 0xc9619287a8848f 0xaee15d80291139 0xdd631981c90be9 0x296c4af82b7060d) (w 0xa8a15bc54919ca 0x122c33242a38016 0x4ba183c60f0c62 0x32c0f6412f8052))) (q (q (w 0x8dc68f40c98192 0x229a065c259120e 0x96611d823906b6 0x127c1c184630e0d) (w 0xbb4453435b8946 0x8a411c823b0f0e 0xdde51b87aa85db 0x26c421fc2e11909)) (q (w 0x2292223c07f065a 0x5b42e04449840e 0x1bcc5f9416d9436 0x113e21383b50476) (w 0x62e0c3818b134d 0x190c310854901dd 0x1eaa077c641180e 0x119415040db81b6)))) (q (q (q (w 0x1fdc1888779093e 0x2eac26942a18fea 0x11664bf86668623 0x39c3f682a11009) (w 0x10bc150c7f70ef2 0x11ee24880ab100a 0x1a4a078c12f01e1 0x11c3ce447f8062)) (q (w 0x12261c584e0890b 0xfc43fb825302d1 0xe041bf81ac82d3 0x160c0bf86e112be) (w 0xa4463783bb168e 0x38c5ea83dd13ca 0x1ff43ce84690476 0xfc43fb80f10fda))) (q (q (w 0xf8c3fa40f182d2 0x1a2c56140f181e2 0x1cf45ad868d16da 0x18ec2ad841d0e6e) (w 0x5241ab8b7482d3 0x10bc320861f0946 0x1fb43fe848484a7 0x200a242c7f70703)) (q (w 0x1e72247c0f107c2 0x18241ac44998826 0x123c10287f486b3 0x16d2078c0f11006) (w 0x8dc0d481d902ca 0x123e11582c2840b 0xe04252c3e70fed 0x1fcc24c812f0fea)))))) (q (q (q (q (q (w 0x32ec3ce438181e2 0x201c3d188050933 0x12b607887f30702 0x266c25ac3e90fe1) (w 0x6ec3fa8801145e 0x3c43f984db095a 0x122c2b686ba8377 0xd643238911091a)) (q (w 0x6ec40185f90766 0xe0440380f10f82 0x257c52d8b9a8377 0x12360dd84a486b3) (w 0x3c43f98009070d 0xfdc47887f0895b 0x1fd41d580091006 0x1fcc0dd87f7091a))) (q (q (w 0x9b46ab41bb81e2 0x123633d84a687ef 0x1bdc33c88510d75 0x1fd416285150b22) (w 0x200c07887f30012 0x12643f942c582a2 0x20143fb849981e2 0xe0440387a3058a)) (q (w 0x1e72162c1bb0ff6 0x56c4d843818076 0x2004517899a894f 0x16c425287f1058a) (w 0x200c07882c50b5e 0xd435642c582a2 0x1fdc23d844f05e2 0x191c09783ab0012)))) (q (q (q (w 0x1fcc0a888030fea 0x145c1f4803581e2 0x6ee0dd87fb058a 0xb1640381e11289) (w 0xa342a389cd17e5 0xe2464784a30b66 0xb142c888010b5e 0x1fc4257844f07ea)) (q (w 0x1fcc402842702a2 0x1a8a162c57901e2 0x1fcc162847b889e 0x2012162c80501e2) (w 0x11ee07887f308f6 0x274431e8b4b100d 0x20042d78a00897b 0x151c267802b0556))) (q (q (w 0x65422783f5097a 0x13cc168847b0256 0x6ec22e82c509e2 0xfa43f88613095e) (w 0x1fcc402842702a2 0x28340dd402b81e2 0x1c6c157824c88f7 0x16bc1c485b30a8e)) (q (w 0x16442cf819d1002 0x1f042bc847b100e 0x184c25781bb08ba 0x12440a883e90fe2) (w 0x1c6a23dc02b0bf6 0x55c351856f055e 0xa0410c81950256 0x1f0440387a3033a))))) (q (q (q (q (w 0x17ec0a881bb08ba 0x283425784f3197e 0x6ec248802b08f6 0xdf42d9402b8c26) (w 0xae01584a48257 0x109c0caca2f0945 0x55c10585dd0503 0xe94195833f081a)) (q (w 0x3c43f984b30f82 0x1fc440087f70712 0x12431b8392855f 0x1cdc27783510abe) (w 0x1a344f783a904f6 0x55c10581c906ea 0x12cc3fe84d70216 0x6a40d282af0a8e))) (q (q (w 0x1fdc1c485b3191e 0x15e41c6875d07ce 0x200407887f30fe2 0x13f4403859f0b3a) (w 0x1f04257861307d2 0x684069802b0a2a 0x1d741f387f7191e 0x13f428a8801071a)) (q (w 0x3c41f487f10056 0x9c02e40498af2 0x684024810d09ae 0x6a40d282af0a8e) (w 0x1fdc1c485b3191e 0x15e41c6875d07ce 0x167440080f10fe2 0x13f428a88070b3e)))) (q (q (q (w 0x1fac25783e90056 0x2a40cd80928093 0x78c06081570396 0x194464e820b0996) (w 0x20143bc86e90c56 0x10a411481a10352 0x128c1488295084e 0x201c3e087fd01da)) (q (w 0xe2424880f10fe6 0x1fc401585151002 0x864517825d07d2 0x1454403845d0922) (w 0x12940dd81510056 0x24c1c0875c8127 0xac28a88010092 0x1260a882090fd6))) (q (q (w 0x544024820907e9 0x1d468d82948093 0x118c23680e31842 0x2b3c2bc82188127) (w 0x38c049807504ba 0x1ff43ce846308da 0x6ec22e84b30fda 0x3c43f981510d46)) (q (w 0xa0440087f70712 0x20041f387f70712 0x13f440380490a2a 0x1fcc1f487f10056) (w 0x28343fb402b81e2 0xac024c1bb07ce 0x2a637f82248057 0x30615683830605))))))))) (q (q (q (q (q (q (q (q (w 0xc82069c52d0521 0x42e03e80970baa 0x66e23a847d0635 0x1a3c2e586ff0081) (w 0x34ba0e4cb510cba 0x15020e5cafb02fa 0x1e720f1c3571a26 0x16a45ad420988da)) (q (w 0x194298816509de 0x113c6de82510e4e 0x12cc3f687fd0476 0x1fcc1d98805084e) (w 0x92a105c7f101e2 0x2e1c51e821981c6 0x201421387ed0ffa 0x30da125c0f10fe6))) (q (q (w 0xf341d782dd0036 0xe0c06081490612 0x109c18a82ad09de 0xa061c4819484f7) (w 0x1424105827b0496 0x20141d984271006 0x1fec1e881bb0fda 0xfa43f880490056)) (q (w 0x2002105c0f10fe6 0x1fc43d1824b8502 0x12440383e90416 0x22c27280148503) (w 0x1fac0f681eb010a 0x24c12486a3041e 0x19bc12e829101a6 0x2b3c51e86eb0af2)))) (q (q (q (w 0x1254212842916b2 0x141c1c482810832 0x18dc3d1862b1002 0x12cc3f687fd0416) (w 0x1fec1e881bb08ba 0x124403860f0056 0x3c43f983e90fe2 0x5625281bb0412)) (q (w 0x1fd40dd80091829 0xae07887f3002a 0x1fdc024c4ad0fe9 0x191c01588030766) (w 0x120200ac0f1002a 0xf9c3fa402b8472 0x161c4a24093895a 0x82613186dd0377))) (q (q (w 0x45e13c8117134d 0x82e4d380331219 0xed40de8c07088d 0x6942a0420f8476) (w 0x1cfc1bd855b0936 0x1b0c365868d0daa 0x13bc6de84fd0206 0x187c310844f0e4e)) (q (w 0x8ec259842d0b9a 0x301a124c3b500fe 0x10b412482818b9e 0x1fb43fe82498476) (w 0x5420b80f10fe6 0xab604987f70fe2 0x1fac049833d0fed 0x1fc2157c2ad0d46))))) (q (q (q (q (w 0x543fb84170496 0x1c4384424b8126 0x4341388cbf0822 0xff426a82c508a6) (w 0x7e43fb824b0a2a 0x24c07880150c6e 0x1c625782ad07ea 0x115c01383470179)) (q (w 0x18345138034817b 0x92c03885150c26 0x1fdc1578229017a 0x3c404980150c6e) (w 0x19b413d8b5a806b 0x10744a6846116fa 0x7843f5861d13a2 0x1ff43078617100e))) (q (q (w 0x5420b84b30fda 0x200c2d887f30fe2 0x24c3fb86370766 0x10f40b4407181e2) (w 0x1074630827b0412 0x2bdc30e891713a2 0x118c2368218817b 0x1ff43ce846d04f6)) (q (w 0x126420b87f30fda 0xd1c267410d81e2 0x150c2f586b3069a 0x4342d486810a62) (w 0x2f4403849908ba 0xd43fd8bcb00e2 0x105c25987ed0ffa 0xab41fa801503f2)))) (q (q (q (w 0x200c07887f30fe2 0x24c3fb86370766 0x1c620b8194806b 0xfec4008389002a) (w 0x24c3fb8035100a 0xe8c12640bd8fe2 0x20043398a6b0ac2 0x39c25183790712)) (q (w 0x105c3e080bd0ef2 0x1fc404987f7002a 0x1fd430788050c56 0x3c43f98035025e) (w 0x1fcc03e802a817b 0xe24038402b81e2 0x114435d84e91002 0x2f401587790886))) (q (q (w 0x24c3fb8015082e 0x4bc3fa88050fe2 0xae07887f3006a 0x52a01aca0d0935) (w 0x24c2424071839a 0x3072015c02b100e 0xfa4015407d84d2 0x2f465587f4817b)) (q (w 0xaa00ac015082e 0x2f600a87f703de 0x1fdc05e83e50fe9 0x2fca00ac02b002a) (w 0x109c11d8dbd1b6e 0x1062c680408057 0x351435b8ca3056d 0x2f62a4861d13ce)))))) (q (q (q (q (q (w 0xc4a054c6d70151 0x178c2dc810d8712 0x5a6286854d0352 0x1b6467d81cd0d45) (w 0xfdc5ec81e10062 0x342433083090606 0xd3c2c0837d1a46 0x1fe43f8850d0caa)) (q (w 0x1fb407887f3002a 0x100c32d41958ffa 0x694634862316ce 0x78668485b30b6e) (w 0x5dc5d680770d25 0x12a41b284c1003a 0x1bfc38284f10d8a 0x15ec3fd82250c26))) (q (q (w 0xc416881e10af2 0x1fb43fe83090606 0x14341e880f10fe6 0x12920f0c0150ff2) (w 0xd3c0ca81e10712 0x3c42d486190a66 0x543fc83e90fe2 0x3f44a68970832b)) (q (w 0x178c26486230806 0x2f40ca854d02d2 0xd3c05587ed0ffa 0x1fc428680f10fe6) (w 0x2f600a87f907d2 0xc401083af186d 0x27644dc82830606 0x1fdc20b8389157a)))) (q (q (q (w 0x9541f78c5b0ca2 0x3c41a780ab0fe6 0x543fc87f10a1a 0x348c244803e8157) (w 0x734343870b0d32 0xa342db416980ee 0x5dc55f835d1706 0x5a428683890606)) (q (w 0x6562a5850d15a6 0xdb438a89150c9d 0x6520f0c44b0cea 0x14341c483030062) (w 0x26603f8098832b 0x7843fb8abd032a 0x1524402862b0156 0x1fb43e087fd0a8e))) (q (q (w 0x143407887f3069e 0x543fc83e90fe2 0x5a2055c0bd100e 0x2af421283030062) (w 0x16ea0b4c38915a6 0x20140b487f7090e 0x1fb43e087fd03d2 0x1fec2f180bd100e)) (q (w 0x174467d80210bda 0xd3c05584c90982 0x1fc428680f10fe6 0x78600a87f907d2) (w 0x1fdc1b784011009 0x178c20b81e107ce 0x1fcc05e88070156 0xfa43f8850d01e2))))) (q (q (q (q (w 0x200a055c0150ff2 0x912055c0ab07d6 0xd2a05ec77312f6 0x2a3424586bb0ace) (w 0x17dc05e824f04ae 0x1f0433b83b309d2 0x78630780ab1002 0x1e7411482570961)) (q (w 0x19cc3e080bd03d3 0x2f6055880109d2 0x2ac40087c103d1 0x2a342b4874a83d3) (w 0x260c052864f15b2 0x25ec35d84430916 0x13a405e85df03d2 0x183c05588010ce6))) (q (q (w 0x1b546918292814b 0x8fc01081010d86 0x2fcc58183cd0506 0x29440284270056) (w 0x7844018d3b15a6 0x1fe41a787ed0ffa 0x1fcc1f487f1002a 0x75c5c240a581e2)) (q (w 0x2b4c1e6831b0042 0x34ec2a985550506 0x200c4e88917083a 0x1ff440283b3084e) (w 0x543fc834f0fda 0x2f607887f30fe2 0x1b0c18480310d05 0x2c0408084f90182)))) (q (q (q (w 0x59c060c021075e 0x272420e82831372 0x335c264410195a6 0x10945ac8b010d96) (w 0x172c5e2865083c3 0x59c27d41e98c36 0x78439b84dc82cf 0x10940f484ff0daa)) (q (w 0x8a45698637082e 0xf320f0c3ef02ce 0x40631b81e10202 0x13fa0f0ccd50505) (w 0x13242628b010b96 0x13fc58084c083df 0x75c1e585cd0ba2 0x4040f0842503de))) (q (q (w 0x406569863702ce 0x1bfc2e5827d0449 0x2c0436b85ed0982 0x73439c4167884a) (w 0xc0c26082d70aba 0x59c27f837b0b96 0x13e401a41ef884a 0x7bc4e4841d1602)) (q (w 0x1ff455f87cf01fa 0x1fe456983d10fda 0xd607887f3002a 0x10741e680c11371) (w 0x13fa060cad31392 0x30420b816703d2 0x3061f78ad30c6e 0x2a627f827d0151))))))) (q (q (q (q (q (q (w 0x13042f185cb084a 0x3020b3cad30bda 0x172c05440c182ca 0x131466c82831652) (w 0xd412a81670182 0x1ff469d8ad30202 0x1fe41a783d10fda 0x1fcc3f880ab002a)) (q (w 0x201c05e863701e2 0x12941c383e9014a 0x5469d8386806b 0x8ec1d68b00814b) (w 0x2c02054cabf0796 0x2ae1d683c304a2 0x2d042eb84071601 0x75c0ea80ab078e))) (q (q (w 0x138a054c1650152 0xd5427140ab85ce 0xd402440bd8612 0x1fdc2138caa8093) (w 0xd43fa812f0092 0x28b201ac0f10fe6 0xa84004880317ce 0x4bc21a802907a2)) (q (w 0xd43bc80f10fe6 0x5940a48b008093 0xdec1c1828315a6 0xd3c05285e30946) (w 0x543fc87ed0fe2 0x39c07887f30852 0x1fd200ac0350ef2 0x1fdc00a804907d2)))) (q (q (q (w 0x12d200ac5a90126 0x10a407384a30712 0xd43bc80f10fe6 0x5440080490fea) (w 0x5602487f5094a 0xd643c84551179 0x12644b898b0649 0x80422482071409)) (q (w 0x2961f888848127 0x2132060c89f02ee 0xa4414780df0f7e 0x1a1c12f86990616) (w 0x73403b873f0db2 0x75c1f8888517de 0x336405780ff0182 0x2e7c15e81f702e6))) (q (q (w 0x18dc0f2804d0956 0x143c10081bd0a8a 0x306049889f04b6 0xbe017803709c5) (w 0xbc63a82650689 0x138a01bc1e5009a 0xa5417380df007e 0x5f434c88df0616)) (q (w 0x784382872304ca 0xdc5f78c750d0e 0x26403b8377005e 0x12440f2804d0632) (w 0xde28781f70c6e 0x31d2078c20b1a3d 0x1840b841018416 0x292002c1bd000a))))) (q (q (q (q (w 0x2740f84037806e 0x19d469187211146 0xbb445084390cf6 0xeb426085470672) (w 0x221467d83cd0ba2 0x26340ed822b07e2 0x79402681f7006e 0x6f42a286370922)) (q (w 0x24c12d850f0402 0xc9201bc0c1113e 0x24c01b8019108a 0xde00a8201037a) (w 0xc92049c3a10401 0x192204ec0a3135a 0x18ac0408947058e 0xa400c80490bf6))) (q (q (w 0x1340de89068093 0x19d4049408183ca 0x5404e84910092 0x269a024c0370032) (w 0x4ba049c2791092 0x11dc1b1409d83ce 0x52052c0c50b0a 0x148c00a40c1820a)) (q (w 0x41629a835a818b 0x52631a853507b5 0x11fa091c1230029 0x59618483030036) (w 0x27520b3c2690bdd 0x20b20b8c279001e 0x4b44d341d596f2 0x225c01488a8825b)))) (q (q (q (w 0x20b4004882e83c3 0x9bc3d541e79062 0x36e06d878683d3 0x2efc30d81e90cbd) (w 0x7be33d804f1152 0x7bc06dc44b01b5 0x166c12641f788ba 0xa5c0d085c50216)) (q (w 0x112c02f8787072a 0x8a433d85610faa 0x6844d187aa83f3 0x13c454856106e6) (w 0x11740f7404f8cf6 0x13c5b1839b091a 0x22140fc8bbf0c5a 0x84c00a404f8cf6))) (q (q (w 0x7dc246404f809e 0x1daa0f7c04f0736 0xdcc09387ab01be 0x18b431781ef16c6) (w 0x158433d87d5177e 0x13e02780db009e 0x29ac02f844d0029 0x13e33d804f0efe)) (q (w 0x5202fc51d0029 0x7f400a40db8a52 0xdc0f7c82f024f 0x7de1fc804f10e2) (w 0x220a083c1070029 0x94446388971372 0x4443c141f9922e 0x48609080148223)))))) (q (q (q (q (q (w 0x20ca103c2f1025d 0x22ac4638875013a 0x23a402b8006813b 0x84e1e18b408413) (w 0x866455850f10e5 0x36633380d90685 0x2d8a11fc26d08e5 0xb92122c40f069a)) (q (w 0x2434105824b8042 0x3e607c8752849b 0x1eca12ac7590b55 0x2ea212dc82f0032) (w 0x8dc66e895f158a 0x13d40a9426581c6 0x1c1c4af86cb17de 0xc0c0188d5116b2))) (q (q (w 0x60420c8425157a 0xe242dc81a90b66 0x257c36581528353 0x9ee20c842516b2) (w 0x8c622884430461 0x52e185820b0295 0x5213ec5230ec5 0x1941dd41398272)) (q (w 0x5de0bb85028527 0x64150c1511019 0xc9c19183e30e9a 0xab6399800b063e) (w 0xaa42c9827d0029 0xfa432642af8546 0xc8c18f8327055a 0xc9c61e87330016)))) (q (q (q (w 0xade0058323063e 0x143c00a827d0e55 0x9f615182a90b26 0xf2a157c2af0e65) (w 0x132462b829103ae 0x1c1c580873d0a4e 0xac456980751706 0x1d3c162c1bd0a8a)) (q (w 0x1cac00a80f903fa 0xa643788089055e 0xadc13e82ad0e62 0x193207cc4910e66) (w 0xc8c18f832707ce 0x3e43a982ad0016 0xf9c3a940f98e66 0xc9c07c82a083fb))) (q (q (w 0x3e60058323063e 0x21a13ec12f0791 0x28c15d4087890e 0xab629e83d48543) (w 0x4ba157c60d06bd 0x17ec30342b796e6 0xb1e30884588577 0x4ba16bc50f0bc5)) (q (w 0x14dc5ad42e58976 0xbc603f830c85db 0x54a0c0c1810395 0x19cc0b6413d827a) (w 0x2f628780bc82a7 0x52052c2df0149 0x146400a416d836a 0x72e28f8014836b))))) (q (q (q (q (w 0x520dcc1b90029 0x6bc00a41b18362 0x4d609a8014835f 0x3e400ac2010029) (w 0x3174209874481f3 0xa9407c8cbb0ea6 0x41c26a4201854e 0x80439842df87ea)) (q (w 0x183c0e3845d07c6 0x1cc404f87450f4a 0x1e9414c86f107c6 0x1cba04fc1fd01f2) (w 0x161c29241c787d2 0x31430084d483fb 0x24f408a81388403 0xaf42a289b101fe))) (q (q (w 0x1cac25585011326 0xa8c37882990402 0x3e411d85930552 0x49c3a78015037a) (w 0x2a2189c15110ca 0x27c3a64315815e 0xfe43a94321800e 0xc84284872f036e)) (q (w 0x219411d83130e62 0x49c00a81510e9e 0x22600580f90112 0x1e92189c60d175d) (w 0x1c3a64321865e 0xfa43a641c7838e 0xb7c395433d800e 0xa8c19e84fd0a02)))) (q (q (q (w 0xaa415283130ea2 0x113c39542df8b26 0x3e427e8501067b 0xaa415283130ea2) (w 0xbec0e382df0b26 0x8d436c40f781ee 0x92c030842f0d12 0x26c44c980ff01fa)) (q (w 0x8d611d80f8838f 0xb7e62483e30e99 0x19c128842f0e59 0xa640e382de80cf) (w 0x26c407f80670de2 0x12ac0de82bd1326 0x19e07c83c10a12 0x8d4033818b0d7d))) (q (q (w 0x1cbc28481270e9e 0x3fe255875301ee 0x80c1f183210e99 0x1d4c15382a301fe) (w 0x3ec2a382da81ff 0x18040628201099e 0x3e415482a30b26 0x3fc6c98750838f)) (q (w 0x80615282a90b26 0xf3c3a6841719ed 0x80e15185d90c26 0x30c432d86af0e99) (w 0xaa410184f10af2 0x3e430e82a5054e 0x6c408980888407 0xc8c2c98197028e)))))))) (q (q (q (q (q (q (w 0x19f44f040898ea2 0x8043a282030112 0x3e430c86370b26 0xc7c1d381c70e56) (w 0xe2c17d83230922 0x19c05840898eb6 0x1d1430e81fd046a 0x12443a884ab01fe)) (q (w 0x71c395850f01f2 0x5e433e85c880cf 0x6e4101837900ba 0x17c10080890e8a) (w 0x186431b859300ce 0x3e424881c70e56 0x1741f8875280bb 0x17600583f30e5e))) (q (q (w 0xfc420b83210ea5 0x2c3a682a70422 0x176151805d07c6 0x3dc18782f70e89) (w 0xa94151850f0e5e 0x1c27e80f9084e 0x1cc4005809f0e9a 0x1c27e833d00ba)) (q (w 0x1cc407c809f0e9a 0x19e005801500ba 0x19c3a983e70429 0x2c18f83270646) (w 0x544432405d80ba 0x2bec180405d80ba 0xd5c032829a80cf 0x22624f80658946)))) (q (q (q (w 0x27e1e88049044d 0x128c250846b16b1 0x5b40d881568163 0x323c14681da81ef) (w 0x7041738b8306ba 0x1a6434b86870dfa 0xc240188055007e 0xc08140318712)) (q (w 0x1a4434680950d86 0x7746d9822b046e 0xc2c0f6811b03b6 0x36f2001c1bd03d6) (w 0x19cc14f4095884e 0x227417a88a281f3 0xfb443885090a22 0x3fe1ef831d0b1e))) (q (q (w 0x1342089c57d0255 0x4ae30084af036a 0x343a0a3c0210205 0x1e0448c4179846e) (w 0xd0432741978f5a 0x71e0dc82548383 0x41e07d8317020d 0x8e012802312a9)) (q (w 0xa42012c2330585 0x23c406b81eb81a2 0x65c00a41fd9892 0x6ee13681ba832f) (w 0x8062aa80fd0985 0x159c2df81530381 0x2ff42c8848b1922 0xabc315860d0fae))))) (q (q (q (q (w 0x80e2458c908383 0x2b620e0c05f0381 0x324424583070c52 0x13a42d487d701f2) (w 0x10540ce42118f12 0x183c2458443151a 0x15742818872842b 0xe8c0e687390732)) (q (w 0x221c11489c51326 0xcac297856712f6 0xaf42a282151922 0x1e241088831037a) (w 0x18ac2d487d7109e 0x22b4255860f09d2 0x70645b82270382 0x14bc22082030339))) (q (q (w 0x183c27487d70bfa 0xac41f48872833b 0x221c45581c10b16 0x70645b8227033a) (w 0x54c3c485991389 0x158407a810b018a 0x221c30787d70382 0x42e45b8227033a)) (q (w 0x140c66c80af17b5 0x48415c419d8956 0x5c02e412180be 0x1f0a006c00d0026) (w 0x3dc2678b571396 0x25745df821f0bd6 0x3142fd85610016 0x12a45e285c08027)))) (q (q (q (w 0x17c2ca81210362 0x1766138716802f 0x16441b3816f031d 0xe6c2b585c481ef) (w 0x16c14e805882df 0x15e42d189330342 0x1c1c06b82be80b3 0x14d403a8ac91336)) (q (w 0x280c15f405b81c6 0x14d44cd870708ba 0x1e8407180751592 0xe241c7876100b2) (w 0x20c4415882d1076 0x18ac4ba860f00de 0x16630c86810bf6 0x5cc04c81950611))) (q (q (w 0x1644fa83891066 0x20c4415882d1076 0x134202cc97500de 0x3062fd856f0182) (w 0x49c02a80591069 0x35e093825a80b3 0x5430c868100b2 0x5ce0ba887880b3)) (q (w 0x1c1c56c825d057d 0x266c03a8ac908ba 0x20ec3d080e30a6a 0x15402c882b105a) (w 0x35c48c812712ea 0xdbc124883280b3 0x20b441f883b03aa 0x16402a81271056)))))) (q (q (q (w 0x226202cc91912ea 0x16400a418f832e 0x20b4003882e80b3 0x70623c831a8363) (w 0xf142ee822b1325 0x15f408981e30956 0x100c0218b1d1706 0x1341c4899b0946)) (q (w 0x6f45cf807503ca 0x14d466e831a8087 0x10c3db85131592 0x6f40f2804d173e) (w 0x16c5fc404380ea 0x13402188cb0f62 0x8ac132404383ca 0xa445cf8aeb1592))) (q (w 0x2ab443b887d0f4e 0x6f40f2804d0086 0x2822021c06f02e6 0x323c4d3800309ca) (w 0xe24071828d0512 0x2dc1bd173e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,17614360279953314336452625570325708830),(2,32040297603305829394718739),(3,66527433515093),(4,123703179010133),(5,163),(6,14631420108),(7,572025875844210733),(8,50583239565331),(9,633901773564567417596147302600),(10,52),(11,633899657944392071698770075716),(12,139102516093015),(15,563012081533165641),(17,37936842579973),(18,68723436593172),(19,116561655931021),(20,16979255381),(21,563005485268770869),(23,4464566976134219358215),(24,1260133678131243870834552710833293587518717956),(26,1026930673384751189),(27,9335079445721493610551),(28,13825794191),(29,62126098210833),(30,1148550411634647175),(32,498227553768943085896983434676336578854958),(33,39881505322969812950420844874773733408),(34,345767763420896643920314199892274473918470),(35,572015433302425631),(36,76472860089295311148228663),(37,9298239987019668201577),(38,1491011),(39,9335137994716412035158),(40,8486403079601895841820),(41,4058752127208774164559),(42,67),(43,9371981927318366920809),(44,631421964071232014733615767606),(45,1260136400722607958984721685802118545240662049),(46,5192928284428313593659594359890082),(47,16175145191),(50,37782510959200007927332896),(51,314473646348532921974772826128),(52,1139536058171293783),(54,9445881522747726225598),(55,1080990367828877417),(56,8052379083746471807875246555832326),(58,436895898267099168),(61,17046683702),(62,572010483016982557),(64,30225433156877087120965638),(67,1148541615004549206),(68,4612122918173207396384),(71,5719953972808401096545890828779538),(73,572024226576769071),(74,563009333559468085),(75,46732801359901),(76,55531041890309),(77,14499546182396724600850),(78,628942456993733378521336307797),(79,9334597489634342150199),(80,109957672927265),(81,1139537163924217958),(82,572025879065714767),(83,1139542661952815261),(84,152464613160789033019430487050509244342309),(85,54168495252367660237337110322134188038),(87,3837386691974577856580),(88,1010197459362789708318875598880),(89,572025874367619093),(90,572025875844210717),(91,418865005472260125),(92,51131451678741),(93,8855337975369738035254),(94,36573732668494825799581704),(95,9298149899636172750901),(96,1139538264443338925),(97,139103657795686),(98,16175145189),(99,562984041838796817),(100,247725469510918171),(101,144296673259828553376508853785938282823686),(103,2211045119104011747347490360803356),(105,4161118240),(106,20605184107795874617124120365495451668),(107,139102583201846),(108,5192928283521803781967651052036128),(109,16175145161),(110,117653516050487),(112,571990141984759834),(114,309517654655852341339720425522),(117,10773348928149528936452),(118,62126098341920),(119,20771479608895618989079653222183116804),(120,2150187976495581556580910224474151),(121,77379554481079015668506758),(122,1148557009375502524),(123,5192928283823850728894325843427490),(124,77078356138414129341022365),(127,77077470622645396767055958),(128,2068969206398035638029838209662980),(129,1315106069726666756),(130,1002763471934460531943395295263),(131,69217091170486281784713246),(132,468430990793498671),(133,5192928280800908504110005765275701),(134,2515298597341651348065471051612188),(135,212951378718396210411173224454),(136,8412616103307057635356),(137,4169450606599632183369),(139,571987392802971655),(140,572013781216280623),(142,32038674285319895036256262),(143,1324114368627269638),(144,1108018014988288175),(145,15503646887),(146,802216581217963555740656402436),(147,183),(148,38387232159454252388393015),(149,1062976521022120100),(150,1134975279509708838),(151,8322211925),(152,138546787393569),(153,2150183032292170018338127460139029),(154,1450149),(155,31435871731116695655735312),(156,127555161342116),(157,2576145826152753955805151369797664),(158,1315106072478310453),(159,9372026963314640625769),(160,1906761929699564254970670710169604),(161,18611342099260499994968271632409772081),(162,20937612818534210775861838628795260994),(163,1315106069726666773),(164,170158797698995302372518127502883069100063),(165,17614137138785050578427537208484732958),(166,67625804152854),(167,138552828133500),(168,249),(169,5172640920948884669455339540160674),(170,631425893486005651049986580533),(171,102266259734690),(174,4685941425712012869679),(175,38387453335714109019439118),(177,42374213577169033840686215347518963760),(178,1012666387158558897180176982034),(179,4686036000755170074677),(180,1260136400722486254623276787297255986724773892),(181,110621398517234025747955790),(182,16174686381),(183,77380144857960215316136109),(184,122106193817080500637327413),(185,1080973868913197153),(186,1080922741421121609),(187,2150190464163683096357859592552452),(188,62126568153133),(192,572014334193311791),(193,17614360195764928077464281604348329988),(194,36874451373274902995132439),(196,30239925592079),(197,61026586763311),(198,1139542655241158743),(199,15034138720),(200,9408942992007232037030),(201,1080973869852729374),(202,1260140484443277444373002236983234921211437060),(203,15033172055),(204,33853944789817235360546820),(205,123315119551120690450546719),(206,168798665294352111656618713062553359515714),(207,16040190086),(211,8855337961076086874140),(212,153825576576400220684860550888633198460981),(213,14610325736477352624144),(215,11879702673),(216,7896161326732369788982),(217,2515281262251981731506388558430236),(218,15638257893),(219,309518863323345474196097916981),(220,16174686353),(221,69827377815599),(224,279806488733480985624857493553),(225,1080932088410931287),(227,132506184982561),(228,172881721430971722680908198335741566500908),(229,15638257865),(230,14647097636781151133702),(231,117110202761270),(232,9298240007367076061237),(233,572025878663061551),(234,9298113876332685008950),(239,46733271146501),(240,1144053407936053374),(241,4169459613798350053421),(243,7896161326732369723446),(244,117656267702335),(245,427876053487443991),(247,14362001462),(248,9371959417022582866041),(249,2576128488947131960393757058433042),(250,8301998720048258031644),(251,1139543211977130070),(252,76775202215699644704063548),(253,119687788433222472697126943),(254,3800421137436625043487),(256,4612154448320548741165),(258,4169459613795531243565),(259,53332153114692),(260,76775940166527386445865045),(261,34088551882759),(262,436896997912944672),(263,2535563673971511876706164468539445),(265,309517956776590751757066608661),(266,633902378470154041183381504157),(268,8412724213887370338400),(269,468430992873742368),(270,139646433239073),(272,8486515701484524347494),(273,572025875709927444),(274,807168341448901064183173947460),(278,633902378470253129724186075168),(279,9372080965826292457557),(280,9335047910076594757686),(286,5132068673496107380244853863981089),(287,69827176570927),(289,10469777441),(290,8744761115165628940374),(291,4612122915423690072093),(293,3099219652964123844614),(294,25389729855899471700000789),(296,68725651431484),(297,4612122903879153352733),(299,77078356138405333248000157),(300,8154424768003639320629),(301,1139528365683712054),(305,1819524075560099884),(306,153825244086824919354070515222223807430687),(312,609138438975003871660595593416),(313,2576175538225075449395465035399212),(315,468425493705203782),(317,17614299425298978765985461321584721964),(318,68177841971287),(319,9371513496330056687701),(320,563017579560869933),(321,3837377681477190885412),(322,144297005627761392682585259239464449179680),(329,563003285842657312),(336,1139537163924963430),(342,8389484597),(346,563003284903239712),(347,436900846740611104),(348,74357830281905344559308966),(349,76473450461726246140805320),(350,3837386691972967055367),(351,14905478176593488027680),(352,468430990793367584),(354,1382798666423659780048968737475623786484506656),(355,77380661420844620061180066),(356,68723168157732),(357,232759024621528827622867386372),(358,563017030140936269),(359,53332488560657),(361,37783101295547712356712501),(362,508963389319012425),(363,4464598510128979419209),(368,1751958533391704108),(369,7315234848),(370,4464616519029595217992),(374,277331515718263861816842534956),(375,1139528367697264668),(376,454910295165779973),(378,77077913371533560258347208),(380,14362796118),(383,53332153114644),(387,1153061708313092311),(389,25995041347460474903707669),(390,454892702778163205),(392,70126147029229946415054908),(394,10231726993504220844709171027283861743597334732837),(395,38386567995581362793119774),(396,46732935602205),(397,15053020595190753755202),(402,139102583947294),(404,139104663568484),(406,240186362662711236554247282709),(407,53332488675359),(408,574474001885821943895132921909),(411,262474118187642284387105824774),(413,1035953272043544681),(417,9445818464106941358256),(420,562980193548107807),(425,4612194982366664106037),(428,20771337580030681127386425495774412844),(434,3837377684775725768740),(436,69825297080375),(437,572008835024666671),(440,954810955395948597),(456,9408924972110761762992),(462,1085480221950582929),(464,1144053400016183349),(465,633902378359595188228338614447),(474,68725651185684),(475,17046528094),(476,2150158270771006118242927549612052),(477,563003286044237856),(478,2535568627544799430176282276905004),(479,17614218290707897344691027106951602199),(489,1182081069604079713180101155827970467391127618),(491,38387195238944507204976679),(492,4685968444013792444464),(494,68723033874464),(507,69826572435503),(516,9408979020804720935127),(526,572010485164662857),(528,100062739447861),(529,2535563671855190644012429787316228),(537,29140078297108),(539,2150173130585465956269840052797468),(541,21104029996758301810123584488713207838),(543,32040223852359431087235076),(546,9445872501254350430382),(547,17614299425296863145720064879922348053),(551,8560320643241886785589),(557,53332488618015),(577,105785658223679725256687646),(580,53332622778385),(583,3959857172),(595,270246217769164845),(611,468430991934496847),(614,69825498677279),(617,1062977070777794724),(620,1823994134176776196),(628,1148557009375387855),(634,1000287592003346619396503273478),(636,468429892288651341),(641,486445391383535689),(649,53330340929567),(656,1080990369707925609),(659,1819512527802261548),(661,314474552378742799696000467005),(666,436892599463444511),(672,508963938873499696),(674,55528894382125),(679,16913473660),(680,16912449590),(705,1751958533391613983),(750,37480722248663321169739820),(752,70126220825214540153864254),(756,70126220505421030774784055),(759,4686036000755170132021),(761,423386197420032007),(773,314474553042897657137050665020),(796,631425893670464097783578378397),(805,553977392339886100),(811,1153060608063275196),(817,38387453524891684802445374),(822,68727664525357),(833,1751936540138848260),(834,4686036001855420047430),(835,1769950938648330244),(836,1787965337157812228),(841,1842008532686258180),(847,572019281593229374),(851,3350805),(858,563007134804353069),(860,3318043),(862,442398),(864,9298194951023394496617),(867,3252517),(871,9408884439714182652111),(873,3350823),(876,1783483730447679532),(877,309519165997544756919495245870),(879,1842030525603495980),(882,8486403093895547002934),(886,32946918257610494450909188),(891,1148550411634614491),(896,3252551),(897,3318087),(899,14942340130748496445506),(901,14610298737421724516418),(902,224307217989731),(909,626472622282310627746025013436),(912,3318109),(914,1135007170179334231),(915,563000534983155748),(916,3318111),(925,1010196854899879905402200621122),(929,34088081940497),(940,9664471073),(946,54429382639636),(953,9408979022454189686972),(977,1148557009375502556),(995,1148557009375518910),(996,116554742792225),(997,2271773491464582780496249394085892),(1015,51682885427219),(1023,53332018634781),(1030,1117012568181407864),(1038,5192928283521803164900275335512086),(1043,69822545387549),(1058,47832447205407),(1070,572004985123282975),(1071,1139543212379906212),(1072,69823015157791),(1076,2292169807571370293487072987627524),(1085,441403896880578610),(1135,12839492374438441771036),(1142,32989040082975),(1144,463922444504809545),(1145,463924093772251215),(1147,69827377741886),(1153,572024230469492798),(1155,247607957420766206619247853574),(1158,34088551882774),(1163,69827377725500),(1166,16643981366),(1168,495453140528439366),(1176,6443139144),(1178,6443155528),(1179,15100198984),(1186,69827377872958),(1188,9445881522748867313852),(1190,69827176415287),(1191,572025878663061559),(1194,30240126828564),(1199,262470492037476332793191841836),(1204,572019281996005438),(1205,572025879736918069),(1210,876598),(1211,463922444504735795),(1213,9445872508949925167261),(1214,8053768264),(1222,29140413816852),(1224,563017030140600349),(1225,32989040254996),(1226,117654254436385),(1227,69822679760934),(1229,508960090515644448),(1230,572025878663045173),(1235,34088551882790),(1236,9445881522749001547998),(1238,463918595274367007),(1240,32989040255012),(1241,262473514794756239832910438404),(1244,454914145604223049),(1245,572019281996005407),(1248,69822679785510),(1250,1139514621251829917),(1260,454914145604149268),(1261,68723168157716),(1262,314470321470415540720478142508),(1263,68723637919776),(1266,68723033899040),(1274,8412616117598292582454),(1282,1116958684124471349),(1283,563000536661000252),(1284,4169419070955336572998),(1285,382843355278901268),(1288,463926292795432998),(1298,563000534983155732),(1301,594278926303840326246733062286),(1304,819724959559114806),(1307,30240126844959),(1308,563017031214342189),(1310,2555846082063747991168796903096350),(1315,68727664902197),(1316,9003056068993060470893),(1318,1008859096780546086),(1323,31435871780652443064893447),(1328,572025877991710751),(1329,563017031214735420),(1330,468430991934283783),(1331,463922444504735766),(1350,77380661434359819607163062),(1354,139650191056927),(1358,9372026978707803414633),(1359,8855464076159304409142),(1360,9371972920119112179817),(1362,1080989268317249641),(1366,109963377180735),(1368,9445872513899338244253),(1369,30240126787613),(1374,4169432588350818648072),(1376,9445881522749001416894),(1377,69825498669118),(1380,436899197338517535),(1384,47832917008403),(1385,53332421550148),(1387,572010485097603104),(1391,572017632325591071),(1392,37480722203630075017445425),(1394,69822679752751),(1397,508960089911697440),(1398,69825297080351),(1406,495452590638293065),(1407,69825296998447),(1409,68726255427661),(1412,37480832969660160073408558),(1416,262474118187664802384907116550),(1418,468430992672219143),(1421,3837386691975651647561),(1422,3837386691975785865248),(1423,4058752127208774099017),(1426,486445941273698372),(1431,8523595835),(1434,77078356138431724748464290),(1435,12684083232),(1439,69827377455136),(1441,4612172464368527114300),(1443,68723436421151),(1449,15053034108739421585474),(1451,9335137996365948010660),(1452,123314344747336099095494722),(1458,2576128491365168170659189658861612),(1460,626471413061253001856599474333),(1462,122408425186410819356295234),(1463,119688342092277903713206338),(1473,3837359659931050475552),(1477,136347495424055),(1478,4612154448320548937801),(1487,56628540227631),(1492,436893149621911583),(1499,69823015346208),(1514,53332153073695),(1519,563003285842878496),(1527,15089819494550180372486),(1534,9445881521099398504670),(1535,563017029805056045),(1536,53330005327903),(1539,563000534513369133),(1540,391858251249369095),(1544,69823015346224),(1547,69822679760918),(1548,69822679785494),(1552,53330475188255),(1557,9371513496329654018103),(1560,572025879535558743),(1562,2555860942180513008015369606545454),(1565,15053115172981817532478),(1572,463918595878494230),(1578,139652338819167),(1583,508963937866604583),(1585,84023517582450822507380754),(1590,4464566973385440542788),(1591,53332622811168),(1592,16710811732),(1594,30830043577577798159613956),(1609,77380587593335931865243849),(1613,572013781216305199),(1615,247607957346947703477347958790),(1622,9408979022453115682973),(1625,119687567288493311217205314),(1630,1148550411634647206),(1632,69826370822199),(1638,572008833883758630),(1645,68723637919792),(1646,1842030525804879918),(1647,2150175606465360032561456914800686),(1654,69827377856572),(1658,4058752127208505663561),(1661,454910297112125460),(1662,572024229798355023),(1663,1002768005627685544232784904196),(1664,572013783632502857),(1667,31435797993689342836023328),(1668,8523726907),(1672,136347495702561),(1679,32040297616812779986280454),(1681,468426593351049284),(1682,17614238560735380151424580822768017425),(1683,69827176546359),(1684,9335151509363719110844),(1689,53332152868895),(1694,1744450652739608897727085804568580),(1712,1148550411634647238),(1721,563000536124137532),(1743,391858251249393671),(1753,1819512527668027438),(1758,68726725247029)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2506472 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa2c0b183c502d1 0x264c0ef830b04ba 0x1e9c3d8838900b6 0x13402180e30f6e) (w 0x5cc30783d103ca 0x16e315863700de 0xac404c80af02ed 0x6f45cf80030956)) (q (w 0x139413b40af8616 0x2d4c23185b30366 0x266c251823919ba 0x28dc07185130a6a) (w 0x6f45cf81e5009a 0x222c44887a90712 0x1bc0b9805b10de 0xf140b2405b8c6e))) (q (q (w 0x16c02c416380ee 0x144c11d804280b7 0x277c010843e8087 0xb241ee802b13b6) (w 0x1bc0b980430f76 0x109c10740438262 0xf4402181318056 0x1ea2021c06f02e6)) (q (w 0x225411d81658a26 0x10e02c805b0086 0x741d6810d0611 0x8c4aa83cd0796) (w 0x16e0f2804d00fe 0x2f43138ae10611 0x61414785030562 0xafc6d9803f027a)))) (q (q (q (w 0x136434b86c30db2 0x5e404286830d12 0x99c01d811b121a 0x2e7c0f2804d146e) (w 0x25e0de809700b6 0x8ec1a98085193d 0x25c08d890d02f2 0x22cc3d68a3704ce)) (q (w 0x22bc44388ad10e6 0x6f40f2804d0086 0x18641ff805900de 0x1c6c12f8b368087) (w 0xac42d985470bba 0x28f45c1836103c6 0x3b42518403082e 0x13430c80751336))) (q (q (w 0x1661c4800703ca 0x672021c0430029 0x1e8c41989f515a6 0x16a441a877d0462) (w 0x49c41580750c6e 0x2a205ec05509d2 0x140c1588365163a 0x95c07a889b0956)) (q (w 0x227443882ef00ea 0x2c2d480bd04b6 0x2a63ff800700aa 0x22611d84270111) (w 0x5402a80a90aa2 0x38c35e40a98086 0x1b92054c0a9017b 0xa054c0a9024e))))) (q (q (q (q (w 0x8ac45d895f0a6a 0x34c14a82c502fa 0x97401a89a70522 0x100c20b8ac10f46) (w 0x16a424482cf08ba 0x19cc31b800700aa 0xe74006410d80ea 0x1dbc09ec2150372)) (q (w 0x16a401a82c50f16 0x18dc0f280550016 0x8b20bbc4e90ce6 0x5da0f1c673018a) (w 0x183c18c81e3021a 0x8a45568290821b 0x1e0c10a800d12f6 0x79400584e9021a))) (q (q (w 0x226a086c3190ce6 0x16a40868871058a 0xd431b800700aa 0x111a086c01503c6) (w 0x26c44c9829702b6 0x40c3b24177800e 0x2e0c58e82b3078a 0x4143dd410384f6)) (q (w 0x36cc36c86c70206 0x2e7c0bb82370456 0x236444088cf058a 0x1542d481bd0112) (w 0x2a4021810d002a 0x16644e282428113 0x3142b080f502a6 0x4f43b840c58c1e)))) (q (q (q (w 0x16a4212819d0f1a 0xac427486730c6e 0x136415e87b08207 0xc2c03b84b70a4e) (w 0x40c4ec82d70506 0xac404c854515a6 0x3a40f280550f5e 0x3140de80e301ce)) (q (w 0x1eac0628035000e 0x38c00380430016 0x4f2062c0a90112 0x21c43c1876709d2) (w 0x52081c6730016 0x7940218103018a 0x39c07480070152 0x4c43dd40c58112))) (q (q (w 0xab446c4103800e 0x38c0548103020b 0x22600a80c50112 0x2d5c12e806d0019) (w 0x3ec1968ab10886 0xc644d8899300a2 0x19cc014862b09fa 0xcec07a82290f46)) (q (w 0x113c00a406d802a 0x13f419d806d0d82 0x1b602180a90112 0x21ea044c1271059) (w 0x2e427a40a9880a 0x257c38381b304be 0x2a60de85450152 0xbf41158b091649)))))) (q (q (q (q (q (w 0x9744908291052a 0x11742048ac10af2 0xaf405484a3093e 0x22242558b1d1a0e) (w 0x211c44685a903c6 0x2e7c33986370c1e 0x1e12062c509037a 0x3a40738769027a)) (q (w 0x13a404481e5018a 0x21bc0218673002a 0x316036888b0fa6 0x8ec09381651059) (w 0x1b40628895002a 0x35c69987a8818b 0xbb41de40d7910a 0x8341608bdf028a))) (q (q (w 0x142416c83dd056a 0x54423888d0f92 0x31444280d7112a 0x222c02185a90caa) (w 0x42a036c06d10de 0x60a062c8b70ce6 0x46c04040d799fe 0x1eb4040ca3704ce)) (q (w 0x276c03b823b0966 0x12ac18a85028207 0x40c45582b11606 0x31409388310592) (w 0x54284884f0b52 0x1b44438873115a 0x2ac404340438086 0x1b631586750c72)))) (q (q (q (w 0xf9c062c2f903cd 0x40e02180090922 0x228c44f80970f55 0x24037810307ce) (w 0xf9c11040978086 0x108a04bc043012e 0x8142e5857d057a 0x204001843f1472)) (q (w 0x276c5cf80ef00ee 0x49c0d881bd0592 0x228c11082d3003e 0x8ec0ef82ad07ce) (w 0x25c021800900de 0x7c0048936803f 0x10a00fc0150086 0x124044409787ce))) (q (q (w 0xb5436d40ef910a 0x17342e883b1148e 0xb6408481fd04c2 0x291c2d68b1e8207) (w 0x40c2e685d119b6 0x3bc44a87a903fa 0x22444458885108e 0x472077c86f00de)) (q (w 0x23457e8a110afe 0x17ec40e80690f52 0x18ac0248cad0bb2 0x8ac44a87850cea) (w 0x8a411d82370472 0x2244446806f01de 0x222c437888505b2 0x7c04b8043002a))))) (q (q (q (q (w 0x25c0fb814e803f 0x1260218009003e 0x56c0e680c70355 0x8ec147820b0616) (w 0x264c5cf80dd0592 0x212c11d85a9037a 0x25c11080c50012 0x2400f84910092)) (q (w 0xda00fc0150086 0x26b43d44043809e 0x222c04b88850112 0x255200fc01f10de) (w 0x8c55e801d0036 0xac22788328037 0x13e1f4801e8093 0xa5a034c37f1751))) (q (q (w 0x9ac13082650382 0x2bac0348707057e 0x172034cac900aa 0x95c006848b0886) (w 0x17633984e901f2 0x111a044c0e300d1 0x1dc02a852701ae 0x1eaa046c32d04be)) (q (w 0x1c04bc89f0112 0x1c44c80c59146 0x228c227812e818f 0x113c46740d79166) (w 0x35c28288ad0542 0x31e06384fd0a42 0x6c44c980dd0659 0x10206ec007024e)))) (q (q (q (w 0x36cc66e87030e92 0x2654255821b163a 0x8ec0a780f51136 0xbec32a80dd0452) (w 0x227400f80c70b52 0x1060038899113e 0x113c0a7825701e9 0x2c44d8787105e)) (q (w 0xadc213806481bb 0x227c0464065825e 0x3744c989b102b6 0x77c02a829700ca) (w 0xcd44d940658ffe 0x81c04a82ad11e6 0x1eac09783ab05ca 0x77c2d4806501c6))) (q (q (w 0x53c07a889a80cb 0x236114823b025e 0x23406d82fb00c9 0x113c45d40658a02) (w 0x19415088cf0056 0x31c06d8041031e 0x7a020c04f003e 0x20b200fc04107f2)) (q (w 0x301a020c12706e2 0x36f2032c3dd092a 0x104442408d8aa6 0x6b200fc01f009e) (w 0x1940a040418dc2 0xb2401081bd0266 0x7c00a404f93b6 0x28c28288a2803f))))))) (q (q (q (q (q (q (w 0xaac18840298052 0x6a416b4065940e 0x26455e80c7832a 0x20ec418883313ea) (w 0x376026882b106e 0xac46918ad31479 0x1a43d387af1336 0xb5a077c03515d6)) (q (w 0xc24018819502d2 0x16c1c482b11412 0x22407487a70f5e 0xb12018c0ef006a) (w 0x21f446087b701c6 0x2aa018c0350062 0x1a5c62f803f06fa 0x1a4c3418c750e0a))) (q (q (w 0xec017890d010a 0x2643d68a3704ce 0x21cc45588b3005f 0xd40988030807f) (w 0x136c32a80318ffe 0xfc27e81b507a2 0x6d427e83d109b6 0xac40638308807f)) (q (w 0x37202dc01b0712 0x13427e81b5007e 0x20c404487a0807f 0x4e2055c8371076) (w 0x26c451580fb0072 0x29c02c823d0eb2 0x1dd431585fb0712 0x113c04487bb0f4e)))) (q (q (q (w 0x31e0b986550632 0x13cc27b82f3033d 0x6bc5b440398072 0x1642dc87590a8e) (w 0x17ec0608389014e 0x2243dd87a70eea 0x6840b98319089e 0x12bc3678655018e)) (q (w 0x7c005803f0156 0x82c069833680b3 0x99c600851302fa 0x1edc053ca3701c6) (w 0x2ac02c817309b6 0x21e40444059803e 0x234c05340c78a22 0x136c02c8193018e))) (q (q (w 0xc202cc01f0156 0x136c32a8059154a 0x7c05583d1009a 0x4d42fd8a488063) (w 0x8ec0d288b70b6a 0x15e464f80cb1456 0x82c3b684f3010a 0xec08a8179121a)) (q (w 0x1eb401c8a3704ce 0x144445781bd09b6 0x12bc25988b310e6 0x1e2430684af0d9e) (w 0xbc45540398632 0x21cc45985110072 0x136c01f80ab0062 0xbe1e8804d003e))))) (q (q (q (q (w 0x25a018c0bb0361 0xe606b844f025e 0xee017801f036a 0x21c4451805b1135) (w 0xec5528035000e 0xbc0c78031009a 0x1c062402f824e 0xee1058c9e806b)) (q (w 0x24d201fc3e7005d 0x84c50340598a22 0xea04bcb4300b7 0x9c05f8159087e) (w 0x1dc20b81d109a6 0x276c07d81df00ca 0x1b40a782c90476 0x183400584b3036a))) (q (q (w 0x2444f804d003e 0xc418c81f5037a 0x53a013c03f005e 0x9c44d803706a6) (w 0xc443888a30a22 0x49c0178009007e 0xe2017c3e9004f 0x9c0c7801f0396)) (q (w 0x1fc3764031805e 0x81c04a8d9f00ee 0x226c09783ab05fe 0xac0e188a28073) (w 0xd454f80390a16 0x9c17d818f0062 0x9a017c127005e 0x1e8a013c02f07f2)))) (q (q (q (w 0x4b441f402f8576 0xd622788308063 0xc401a844f1499 0x32f4091811500be) (w 0xc600f8027005e 0x19cc18380d90019 0x20fc05e862b09d2 0x17c2c8860d1062)) (q (w 0x71c06c4035803e 0x19cc183800d0686 0x1eea01cc62b09d2 0xe445b88d9014e) (w 0x183426d8127006a 0xd600f805f0b22 0x20c44fa81d5140d 0x143c04b40398c6e))) (q (q (w 0x4c443988ab0562 0x6f416489db055a 0x49c01c403b8476 0xd411d803b0073) (w 0xc61e880270062 0x19cc59a81531291 0xc201ac5910c1a 0x1114138403187d2)) (q (w 0x171c2e08397048a 0x5c244876b0372 0x117444d82b10a1e 0x19cc3e389a9005e) (w 0x4bc0a7889910e2 0x7c02f85910c1a 0xbe02f844e802f 0x5c11d801f0072)))))) (q (q (q (q (q (w 0x241c603843e8073 0xeac604850f0842 0x6dc03b807f000e 0xec0f281bd0592) (w 0xbc01c8055076a 0x5c11d818f084e 0xc401385a9003e 0x48c0c88034802f)) (q (w 0xcb44c9402f80be 0x110c3b98229006b 0xba41778191001a 0x269c0aa8319022a) (w 0x324c12e802f105e 0x53c44c86730f8e 0x17c2c8800b025e 0x49c024402f803e))) (q (q (w 0x8ec0c781b700be 0x7c00b82fb005e 0x5e01880270b52 0x3dc367839b0019) (w 0x19e42438bfd0bd6 0x5b40b7400d8dee 0x17ac33282c7010e 0x1644306812309e6)) (q (w 0x3ca017c67900be 0xf46b08065082e 0x16c07240318cf2 0xc444d82b10a1e) (w 0x8ec16489db01f6 0x244388043029e 0xc60de800b001a 0x1dac12e87430f55)))) (q (q (q (w 0x3dc0d081b90cce 0x1834018839f0722 0xbc41786790b22 0x17c00b800d0012) (w 0x36005801f004e 0x13400d838910d1 0x3400a401783ca 0x20b405387a8801b)) (q (w 0x223400f84db024e 0x1a82013c00d110e 0x84041824d05c2 0x2212002c0fd000a) (w 0x49c41683e706e2 0x3600a800d004e 0x9e0e283af0bad 0x252018c2b50291))) (q (q (w 0x52201ccc070332 0x934164403b84c2 0xfe1f1800c807b 0x1e8201ec03d13b5) (w 0xad401d895f04be 0xa441498aad02fe 0x8ec02689e507ba 0x39c12082528077)) (q (w 0x9ac1ee80308087 0xc60718c2104c2 0x225a024c6a70df5 0x4ea02dc46f00d2) (w 0x16c3de87a915d6 0x1eda02dc03f1336 0x5d402d88e5008e 0x109c3d4405b807e))))) (q (q (q (q (w 0x225c3ff879680cb 0x16e02a805a80d3 0xa4414a818119b9 0x1e9a036c43304c6) (w 0x21bc43e88790112 0x269c03d405b80b6 0x36cc135829502fa 0xfc46e87070772)) (q (w 0x10945ac8163012b 0x11b401f88dd0946 0xfc3de84a30806 0x210454a820a812f) (w 0x1c2c03880ab824e 0x124c3de88dd08c6 0x1d401f809706f6 0x2540558bee80e3))) (q (q (w 0x10645ac87bd007e 0x1c4250849f06f6 0xfc46e889700ea 0x173c033407180aa) (w 0xac414a81a301d6 0x98c1158db30566 0x1b421983b9044a 0x1d456b831b02c6)) (q (w 0x2db436387010946 0x1542d483d116de 0x25d2033c46b00ea 0x1b629e85391a4e) (w 0x9a40a5406780ce 0x11bc04ac3d10d7a 0x1b4033849308d6 0xa52033c07100b6)))) (q (q (q (w 0x1c1c5b2826315fe 0x5ac16e8a56812f 0x56c0ec85cf0ba6 0x10cc14b8bef078a) (w 0xc6c24f8097046e 0x12841bd87070e8e 0x19c1db807515ae 0x15402d85a9007e)) (q (w 0x11c3d4405b80e2 0x1c402d888d00cf 0x19c44b405b80aa 0x19e423888d007e) (w 0x21e442180470f4d 0x16e02d803f1106 0x872034c03f00d1 0x2c444c94071807e))) (q (q (w 0x198418580af0316 0xc5c4e082690066 0x2f459781bd182e 0xfc1e88495076e) (w 0x38c04a403381c6 0x1c40368033083a 0x62c330403380b6 0x8c343407184f2)) (q (w 0x318c18586ab079a 0x440de80550416 0x16c01980a08023 0x1c3425c82248067) (w 0x1b4c2eb81dd0e06 0x47c03580610da2 0x1894660857b002e 0x16a00bcc5f037a)))))))) (q (q (q (q (q (q (q (w 0x1982019c0330f92 0x1ea02dc65b0c96 0x11c35e406b807e 0x1ac03ac05512ea) (w 0x3040908b6880d7 0x1ee15d85fb0ac2 0x23aa04ac0c116d1 0x4c430984af00f6)) (q (w 0x237402b813f1542 0xcc27e803f07a2 0x11202bc00b00d6 0x1bc02586570c26) (w 0x13f401f86190cfe 0x15846948b56808b 0x13f419d86c10bf6 0xa5424a805a8097))) (q (q (w 0x136c68f8ae5030e 0x8a411580450096 0x105c4c980fb02c2 0x82c008830b062e) (w 0x9a44ce80471382 0x12441e8805700da 0x1ac0f2804d0066 0x217a025c069008b)) (q (w 0x4440288795020e 0x1b44ce8047034e 0x12c0f2804d0632 0xcc035804507a2) (w 0x54441e403380ce 0x5443dc4045824e 0x23540d282648097 0x38c14a82910456)))) (q (q (q (w 0x54421284190096 0x5445c58127009a 0x5444704045808a 0x11ac1b54045808a) (w 0xdec058404b84d2 0x8dc2478cdd12be 0x6f45cf404d9326 0x1584257809480a3)) (q (w 0x1ee202bc00b00be 0x45c4318689010a 0x6f40f681bd061a 0xca402b405b84d2) (w 0x144466805b1186 0x1340bd804b0e16 0x1141f5886311aa 0x13620b8419084a))) (q (q (w 0x12c5ac811717dd 0x1dc5db81d703e6 0x218c46a83d1009a 0xf44688897d07d6) (w 0x99c01a404b87d6 0x20344bd82290f72 0x23a433984e9042a 0xfac1e8883d0096)) (q (w 0xd6093800b008a 0xd4022c3e31125 0xd41e88c708097 0x10a402240358096) (w 0xd60a880350f26 0x11607183491239 0x12e01a88e70f72 0x8ec47681ff1059))))) (q (q (q (q (w 0x12c1f084270f92 0x1341f08064809b 0x12c01a854f0096 0x12e06188ac806b) (w 0xd40a883e71169 0x1361178896806b 0x9e40c48c5f02bd 0x16e005815680a3)) (q (w 0x172032c00b1389 0x2c07b405d8016 0x1a6005821480cf 0x4a005c00b005d) (w 0x4e22583df0cf6 0x24743c98ab30f71 0x1cc03c8d3c805f 0xe2422d406f837a))) (q (q (w 0x21fc01a87b911c2 0x13343dc4073916a 0x127203cc8e9006a 0xe8c546837908ba) (w 0x25ec2b38065049e 0x19cc02e8069101a 0x183c473862b09d2 0xd43dc80e3008a)) (q (w 0x22d40398079005e 0x214344402f87d2 0xf9c01740358116 0x11611c807c805f) (w 0x4aa017c151005d 0x33c31f405d8a8e 0xe2032c61d122e 0x1fc11d8a070056)))) (q (q (q (w 0x2292015c427076a 0x49c017883d140a 0xe624983d2805f 0x512017c151005d) (w 0x33b2034c45f08ca 0x62c028405d80ba 0x28c4674051837a 0x9d4066821680e7)) (q (w 0x187411981bf15da 0x1ee2e68cfa80f3 0x27744af81091289 0x29468086850446) (w 0xbc01282d90a12 0x188c1c283be804b 0x14407680710a82 0x26a03ecae5047e))) (q (q (w 0x32405680630816 0x2cbc36689930522 0x347c08f822b01c2 0x305c0bc820b00fa) (w 0x18e0de899704d2 0xbc44380331109 0x22e02387a080fb 0x256417803f1081)) (q (w 0x25e468803f1139 0x26e3d5803f0f79 0x28644c803f1171 0x28e44f803f11b9) (w 0xc2a055c25b107d 0x9a460c894d03d6 0x8dc2538c10815b 0x82c056824a815f)))))) (q (q (q (q (q (w 0x306405a89db1362 0x2c611d861d04d2 0x2d944af8495167d 0x2ee30e8cfd0836) (w 0x2ec13180b900c9 0x245c0dd80250e0e 0xb6405286851a02 0x8ec0178509000e)) (q (w 0x94413b80388173 0x1c16c8a671892 0x25da05dc02f0a12 0x28940ed80bd8072) (w 0xbc284800705b2 0x327c05e8726817f 0x142400382d90496 0x2ec05f8061005e))) (q (q (w 0x35cc18140c380aa 0x192062c3830856 0x29468080250166 0x8ec0178509000e) (w 0x26c40a38992804b 0x12e02588ce80cb 0x2702059c101134d 0x2392063c26901e2)) (q (w 0x1782064c8a3007e 0x2704198811508ba 0x4bc43740cb84d2 0x11c19240cd90e2) (w 0x34e13e889e819f 0x72433085cb00a5 0x14e134806d1a4e 0x1e0c43a801310f9)))) (q (q (q (w 0x21c401f88828027 0x366006889681af 0x128206ec42b0e75 0x2ffa070c465098e) (w 0x15402340e58502 0x3a6057805281cf 0x3ae438850f1135 0x20c2076c1671151)) (q (w 0x229a077c0a102ce 0x24d2078c18f03ee 0x1540b340f385f6 0x3cc1f380ea81eb) (w 0xbc0798219005e 0x20d407a804a81d7 0x3b4078404b812e 0xfa400688a3105e))) (q (q (w 0x3ce02a802f07e6 0x8ec0ec80fb00b9 0x19c5fe405d837a 0x19e407f8087072a) (w 0x13f402e88a905ea 0x17400680ec80bb 0x63c451882f01e2 0x3ac0798055005e)) (q (w 0xf9c077405d824e 0x49c017805d00aa 0xf8c15d865080cf 0x3ec31789b10452) (w 0x1584060885f00b6 0x20c445b81210bf6 0x184c03383e71166 0x13f425780f300ba))))) (q (q (q (q (w 0xbc02580eb024e 0x12e0178059024e 0x2c45481e90c15 0x228c44e889f00aa) (w 0xfc4006400b8476 0x20bc0b380599152 0x3c402a802f0016 0x2632005c18f1146)) (q (w 0x6f402a882700de 0x2a02dc2690416 0x66c038405d87ce 0x1eb40428c750d26) (w 0xac4636809909f2 0xbac1f1887300fa 0x3064065820b05a2 0x22bc02a82691382))) (q (q (w 0x20c402580a100be 0x22ac01788ad024e 0x2e005805d1166 0x49c41780371269) (w 0x226c0c7896b114e 0x2c0c7802f00b2 0x32a033c3e7006f 0x21cc037c2eb0396)) (q (w 0x154093883100c6 0x22b445780370016 0x12c01780670142 0x1540f485ee8017) (w 0xfe40318870806f 0x20bc025889f00aa 0xbc02c805d024e 0xaec02b405987ce)))) (q (q (q (w 0x17ec45983e30572 0x22dc0318789022a 0x154058805b1382 0x21cc25781b5115e) (w 0x20c402580a107d2 0x63c4568613024e 0x2e01780590016 0x154400581271461)) (q (w 0x12e017800b0032 0xf44025812703cd 0x1c92025c02f0016 0xbc00c81e501ea) (w 0x53a02bc04b0016 0x2c1e880f50742 0x12e02580570caa 0x2402583f101b1))) (q (q (w 0x12e0058197005e 0xbc03a81270129 0xea02bc4db0096 0x2ac3d080e30a6a) (w 0x12c08283d11056 0xbc02b801909b6 0x160c020403b824e 0xf741488d2502fe)) (q (w 0x2d1c63789e50526 0x106071846917aa 0x13a01dc3f30075 0x276c0028d33048e) (w 0x1602582c9048e 0x6469981050f76 0xbc1e084db0096 0x29c02540578076))))))) (q (q (q (q (q (q (w 0x28c02ec09b00b3 0xbc01d84db00ae 0x76412581da80af 0x19841f18c5480c7) (w 0x18c11580c7030e 0x2bc4cb820b00da 0x136c025890d008a 0x9a432a81bd0782)) (q (w 0x18a01dc0570076 0xb2a022c1bd0122 0x76c0ec80210be6 0x26e404e4021837a) (w 0x13444183ab089e 0x34248894f112e 0x15e31b802f03ca 0x3402b80371151))) (q (q (w 0xbc01d84db0096 0x24c03d889a806f 0x123c07d80c710be 0x82c03e810f062e) (w 0x9a402380af0bd2 0x53c06680d303c2 0x3402a805f006e 0xec26d804b0922)) (q (w 0x1340fc4057805e 0xdc0b3823b036a 0x12c00680550c6e 0xde017803b09b6) (w 0x144400d83f70165 0x1540c6846715a2 0x136134802f0096 0x5c212805112bd)))) (q (q (q (w 0x4428883890d3e 0x2b0c026807d1146 0x2bc60c89970416 0x34c0f0804704d2) (w 0x15c01b814f019a 0x12440de800d00aa 0xbc01d84db0096 0x340158896802f)) (q (w 0x1540b3802f037a 0x1c2278a9c8057 0xbc00688971152 0x15401585a902ce) (w 0x6840c383d8800f 0x3ec2478139018e 0x221418b830b0022 0x2bc4cb85e9022a))) (q (q (w 0x34c0f0805904d2 0xbec0e58007029e 0x3426d804b002e 0x1e01781bd0076) (w 0xf4400688dd00b9 0xbc26d803b000e 0x1c0378032802f 0xbc26d804b0076)) (q (w 0x26744164007802e 0xec0038127002f 0x33a015c4db0096 0xcbc3de403792ea) (w 0x3444b88a904fe 0xbc01d84db0096 0xec015814e801b 0x1540068037001a))))) (q (q (q (q (w 0xec26d804b000e 0x136c025800700d6 0x3740464007805e 0x119422f86df0e0e) (w 0xf4010825f0a4e 0x2e7c02785450476 0x1412381bd00aa 0xf040178019020a)) (q (w 0x192006c1bd108a 0x33744d8829702b6 0x1a4659831b0d8e 0x1541c484970706) (w 0x117c23281bd173e 0xe425580a88057 0x4dc18182cf0666 0x299402a84650056))) (q (q (w 0xae16c81bd173e 0x131c1c483831869 0x33d424483b1026e 0x22045cf802b11e2) (w 0x41400686c100e6 0x6f41e0800700aa 0x63a006c02f0032 0x36006802b87e2)) (q (w 0x8ec01bc5130f55 0xd42414039801a 0xa1c4cd84a3121a 0x6c08985b9047a) (w 0x1ca406485470712 0x36cc36c87730ca2 0x154114822b04b2 0x14240de8b9f113e)))) (q (q (q (w 0x22a431585fd005e 0x25c01c88a7006e 0x3401780d7000e 0x6c11b80368037) (w 0xfc444c401b801a 0x36006801b006f 0x1c46788c90009 0x361f9800c800b)) (q (w 0x12c43b80310f61 0x8ec00380551192 0x53453180688037 0xc616c805514ce) (w 0x2c5403181bf0239 0x28445c681870062 0xc6255820115fa 0x31bc1dd80e10509))) (q (q (w 0x1e9c23480e3168e 0xf0425582010062 0xc602a80430476 0xb409280490105) (w 0x392000c0610002 0x40618063017a 0xb6405d80c5017e 0x7040a1400180aa)) (q (w 0x31bc1dd89e501c2 0x11a40718bd5168e 0xf0401880010f4e 0xb602a80430476) (w 0x142428280410f4d 0x6402a8105005a 0x3400d823b005e 0x49c055402b8056)))))) (q (q (q (q (q (w 0xbc006802b005b 0x3600681ef07e6 0x2942aa8d0112bd 0x2cbc372882b0002) (w 0x253c11d801b148e 0x264408281d3059a 0xf04003805508ce 0x3430e802f0032)) (q (w 0x11c405b84368003 0xa4429b833908ee 0x154676891711ee 0x6e1e082690476) (w 0x33b405c802505c5 0x8ec00d88371056 0x3402a80010096 0xbc00c800d0e4a))) (q (q (w 0x9623381288003 0x9cc29586b9011d 0x841b4817119fa 0x14530800f0fde) (w 0x187432f8c3100aa 0x41416681cf08ce 0x641e084671322 0xbec00d802f0c3a)) (q (w 0x34518800d0002 0x2ac42e87ba8003 0xbc00c800d0002 0x163d58001824e) (w 0x227c00280e7006d 0x225a000c001001a 0x253c00b40058412 0x2d411d8044801b)))) (q (q (q (w 0x63c0f380091832 0x7c0028009801a 0xbc00380010c32 0x27c2848024801b) (w 0x53c03980cd0156 0x1864002800d005e 0xbc0038001003e 0x2104615818e800b)) (q (w 0x400f889703e2 0x22006c02f000e 0x26017800d0002 0x9a423383d71999) (w 0x1cc09780ab1262 0xbec01780070012 0x16093800d000a 0x10ec4ef81851831))) (q (q (w 0x10c420f858506b2 0x1540078641128a 0x267430e8c9b037a 0x264a004c2690476) (w 0x227c004400d815a 0x1c00f88a9113a 0x140008885005e 0x1e433686de8013)) (q (w 0x15413788610336 0x7ba007c23b0c3a 0x198a004c0050012 0x33744ee8b6d1876) (w 0x264c24784f5084a 0x2b0c18580030022 0x227c4428055008e 0x22740de8119015e))))) (q (q (q (q (w 0x1445482690416 0xbc0038001003e 0x1b640e680d4802f 0x172c2e686231636) (w 0x240c4b48d0900a6 0x5c07888a30af6 0x2bc004889f00aa 0x82c44e81bd0232)) (q (w 0x1c00f88a904d2 0x14442802f0632 0x2b7c00140178002 0xa428084df01e2) (w 0x22144e08119002e 0x240a7889d113e 0x144548269037a 0xbc0038001003e))) (q (q (w 0x60178009005a 0x3c47b400587c6 0x245c19c87a104de 0x2c40dd823b148e) (w 0x39a004c00b0c3a 0x337c4c9400f80da 0x16143d4830b0022 0xbec02a811901d2)) (q (w 0xf440de806d0066 0x1ec4017800104d2 0x22c0038005001e 0x282a007c05500da) (w 0x4e4011807f01f6 0x2146d980db09b2 0xa4406481a1022a 0x38c51b81ed0416)))) (q (q (q (w 0x15413380891802 0x6f45cf88dd07a2 0x1c000803f11a2 0x225c04a809b005e) (w 0xcc01f83d1001e 0x1e01780050002 0x349a007c3e90001 0xf2c18285cd09ca)) (q (w 0x75c26c8023003a 0x1f2a00bc0551b66 0x2184147862501be 0x22da006c00d03be) (w 0x221a00cc00107ce 0xf44006401b87ce 0x214134820b015e 0x4a006c0011832))) (q (q (w 0x5c26c88730132 0x16c02a800d1b66 0x7cc134820b1382 0x5740368c19010a) (w 0x41e8800b037a 0x34400b8860801b 0x342bd89bb01d2 0x3c00c801b03e6)) (q (w 0x30640368005010a 0x2c0de815d1382 0x9a410583d1000e 0x237c06a400d8002) (w 0xebc01386230022 0xbc427a84d90e42 0x6c18580030956 0x16c0ae820b001a))))))))) (q (q (q (w 0x1402a81bd04d2 0xf4403680070016 0xf9c41840038002 0xe00380030002) (w 0xc00383e70141 0xe017800107a2 0x1c00083d10011 0x7ea004c003055a)) (q (w 0x336c1a986b5006a 0x99c04081ed13be 0x6f45cf823b00aa 0x26c4ed807f00ee) (w 0xc0048897012a 0xf4400280070016 0xe0178001007e 0x401783e30065))) (q (w 0x24d2002c00107d2 0xbc001800b0a12 0x49c002800107a2 0x2a) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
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
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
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
  intro h12 h20 h28 h32 h44 h58 h59 h64 h76 h79 h92 h108 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u75 := (R u108 (R u92 (R u76 Z601 76) 92) 108)
  have u74 := (R u108 (R u92 (R u76 Z607 76) 92) 108)
  have u80 := (R u108 (R u92 (R u76 Z610 76) 92) 108)
  have u68 := (R u108 (R u92 (R u76 Z611 76) 92) 108)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2506472 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4030 u20 20),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u92 (R u76 Z1434 76) 92),Z2276,(R u121 Z2980 121)⟩,⟨⟨(R Z480 u12 12),Z4112,(R Z480 u12 12),(R Z480 u12 12)⟩,Z1592,Z2406,(R Z3316 u96 96)⟩,⟨(R Z904 u20 20),Z1824,Z2649,Z3645⟩,⟨(R u21 Z1133 21),Z2020,Z2814,Z3948⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4047,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1484 85),Z2336,(R u57 Z3112 57)⟩,⟨⟨(R Z644 u5 5),Z4128,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u37 (R u1 Z1678 1) 37),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3412⟩,⟨Z969,(R u101 Z1891 101),Z2685,Z3747⟩,⟨Z1182,Z2056,Z2852,(R Z3965 u79 79)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4064,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,(R u32 Z1516 32),Z2361,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨⟨(R (R Z720 u74 74) u80 80),Z4144,(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,Z1737,(R (R Z2562 u58 58) u178 178),Z3471⟩,⟨(R u21 Z1050 21),(R u101 Z1933 101),(R u101 (R u85 Z2742 85) 101),Z3820⟩,⟨(R u57 Z1245 57),Z2117,Z2907,(R Z3982 u20 20)⟩⟩,⟨⟨⟨(R u1 Z408 1),Z4096,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u32 Z1556 32),Z2385,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨⟨Z786,Z4162,Z786,Z786⟩,Z1785,Z2604,Z3545⟩,⟨(R u21 Z1081 21),(R u37 Z1972 37),Z2790,Z3902⟩,⟨(R u92 Z1325 92),(R u108 Z2252 108),(R u121 Z2934 121),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4034,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R u92 Z1442 92) u96 96),(R u37 Z2290 37),(R u121 Z3026 121)⟩,⟨⟨Z528,Z4116,Z528,Z528⟩,(R u32 Z1609 32),Z2416,Z3321⟩,⟨Z925,(R (R Z1844 u44 44) u164 164),Z2655,Z3663⟩,⟨(R u21 Z1143 21),Z2028,Z2826,Z3952⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4052,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1500,Z2342,Z3129⟩,⟨⟨(R (R Z670 u69 69) u79 79),Z4132,(R (R Z670 u69 69) u79 79),(R (R Z670 u69 69) u79 79)⟩,(R u101 (R u65 Z1704 65) 101),Z2488,Z3422⟩,⟨Z981,(R u101 (R Z1904 u69 69) 101),Z2692,Z3755⟩,⟨(R u32 Z1197 32),Z2064,Z2859,(R Z3970 u79 79)⟩⟩,⟨⟨⟨Z288,Z4082,Z288,Z288⟩,Z1525,Z2370,Z3205⟩,⟨⟨Z725,Z4148,Z725,Z725⟩,Z1755,(R (R Z2567 u58 58) u178 178),Z3495⟩,⟨(R u85 Z1061 85),(R u101 Z1937 101),Z2764,Z3825⟩,⟨(R u121 Z1268 121),(R (R (R Z2140 u44 44) u58 58) u170 170),Z2911,Z3986⟩⟩,⟨⟨⟨(R u1 Z420 1),Z4100,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u32 Z1560 32),Z2389,Z3260⟩,⟨⟨(R u32 Z797 32),Z4166,(R u32 Z797 32),(R u32 Z797 32)⟩,Z1797,(R (R Z2616 u59 59) u179 179),Z3602⟩,⟨(R Z1102 u150 150),(R u101 Z1986 101),Z2794,Z3907⟩,⟨Z1358,(R u108 (R u76 Z2258 76) 108),(R u121 Z2938 121),(R Z4017 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4039,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1456 21),(R u101 Z2311 101),(R u121 Z3038 121)⟩,⟨⟨Z532,Z4120,Z532,Z532⟩,(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),Z2435,Z3326⟩,⟨Z932,(R u37 Z1873 37),Z2664,Z3670⟩,⟨(R u85 Z1157 85),Z2034,Z2837,Z3957⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4056,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1506,Z2346,(R u121 Z3143 121)⟩,⟨⟨Z681,Z4136,Z681,Z681⟩,Z1726,Z2537,Z3430⟩,⟨(R u92 Z1017 92),(R u37 Z1908 37),Z2698,Z3773⟩,⟨Z1215,(R u57 Z2076 57),Z2875,(R Z3974 u79 79)⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u79 79),Z4086,(R (R Z347 u69 69) u79 79),(R (R Z347 u69 69) u79 79)⟩,Z1543,Z2375,Z3209⟩,⟨⟨Z731,Z4153,Z731,Z731⟩,Z1765,Z2589,Z3505⟩,⟨(R u85 Z1068 85),Z1957,Z2768,Z3870⟩,⟨Z1288,Z2170,(R u57 Z2926 57),Z3994⟩⟩,⟨⟨⟨(R (R Z455 u74 74) u75 75),Z4104,(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,Z1565,Z2394,Z3291⟩,⟨(R u21 (R u1 Z849 1) 21),Z1809,Z2641,Z3613⟩,⟨(R u85 Z1107 85),(R u101 Z1997 101),Z2798,Z3911⟩,⟨(R (R (R Z1366 u28 28) u59 59) u155 155),(R u108 (R u76 Z2262 76) 108),(R u121 Z2942 121),(R Z4022 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4043,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1475 85),Z2330,Z3052⟩,⟨⟨(R Z639 u5 5),Z4124,(R Z639 u5 5),(R Z639 u5 5)⟩,Z1659,Z2450,Z3352⟩,⟨Z954,(R u37 Z1882 37),Z2677,Z3742⟩,⟨(R u85 Z1168 85),Z2049,Z2841,(R Z3961 u79 79)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4060,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u32 Z1512 32),Z2353,Z3166⟩,⟨⟨Z690,Z4140,Z690,Z690⟩,Z1730,Z2551,Z3447⟩,⟨(R Z1038 u68 68),(R u37 Z1913 37),(R u37 (R u21 Z2716 21) 37),Z3813⟩,⟨Z1227,(R u121 Z2102 121),(R (R Z2885 u64 64) u184 184),(R Z3978 u79 79)⟩⟩,⟨⟨⟨(R (R Z400 u68 68) u80 80),Z4091,(R (R Z400 u68 68) u80 80),(R (R Z400 u68 68) u80 80)⟩,(R Z1547 u96 96),Z2380,Z3231⟩,⟨⟨(R Z748 u143 143),Z4158,(R Z748 u143 143),(R Z748 u143 143)⟩,Z1773,Z2593,Z3521⟩,⟨Z1076,(R u37 Z1961 37),Z2775,(R Z3897 u79 79)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z2930 121),Z4002⟩⟩,⟨⟨⟨Z476,Z4108,Z476,Z476⟩,Z1571,Z2400,Z3298⟩,⟨(R u85 (R u65 Z875 65) 85),Z1815,Z2645,Z3639⟩,⟨(R u85 Z1112 85),Z2011,Z2806,(R Z3943 u20 20)⟩,⟨(R u92 Z1422 92),(R u108 (R u76 Z2267 76) 108),(R u121 Z2974 121),(R Z4026 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4031 u20 20),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u92 Z1435 92),(R u37 Z2278 37),(R u121 Z2981 121)⟩,⟨⟨(R Z481 u12 12),Z4113,(R Z481 u12 12),(R Z481 u12 12)⟩,Z1597,Z2408,Z3317⟩,⟨(R Z906 u20 20),(R (R Z1839 u44 44) u164 164),Z2650,Z3649⟩,⟨(R u21 Z1140 21),Z2022,Z2815,Z3949⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4048,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1487 85),Z2339,(R u57 Z3117 57)⟩,⟨⟨Z651,Z4129,Z651,Z651⟩,(R u101 (R u65 Z1692 65) 101),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3415⟩,⟨Z971,(R u101 Z1894 101),Z2686,Z3749⟩,⟨(R u32 Z1190 32),Z2057,Z2855,(R Z3967 u79 79)⟩⟩,⟨⟨⟨Z247,Z4079,Z247,Z247⟩,Z1517,Z2365,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨⟨(R Z721 u80 80),Z4145,(R Z721 u80 80),(R Z721 u80 80)⟩,Z1750,(R (R Z2563 u58 58) u178 178),Z3488⟩,⟨(R u21 Z1052 21),(R u101 Z1934 101),(R u101 (R u85 Z2745 85) 101),Z3821⟩,⟨(R u57 Z1248 57),Z2124,Z2908,Z3983⟩⟩,⟨⟨⟨(R u1 Z411 1),Z4097,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u32 Z1557 32),Z2386,(R (R Z3237 u59 59) u191 191)⟩,⟨⟨(R u32 Z787 32),Z4163,(R u32 Z787 32),(R u32 Z787 32)⟩,Z1787,Z2610,Z3547⟩,⟨(R u21 Z1082 21),(R u37 Z1974 37),Z2791,Z3904⟩,⟨(R Z1339 u74 74),(R u108 (R u76 Z2253 76) 108),(R u121 Z2935 121),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4036,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1447,(R u37 Z2291 37),(R u121 Z3028 121)⟩,⟨⟨Z529,Z4117,Z529,Z529⟩,(R u32 Z1614 32),Z2420,Z3322⟩,⟨Z927,Z1845,Z2658,Z3665⟩,⟨(R u21 Z1144 21),Z2029,Z2829,Z3953⟩⟩,⟨⟨⟨Z88,Z4053,Z88,Z88⟩,(R u32 Z1501 32),Z2343,(R u121 Z3132 121)⟩,⟨⟨Z671,Z4133,Z671,Z671⟩,Z1712,(R u57 Z2490 57),Z3424⟩,⟨Z983,Z1905,Z2693,Z3756⟩,⟨(R u32 Z1202 32),(R u57 Z2067 57),Z2862,(R Z3971 u79 79)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4083,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1532,Z2371,Z3206⟩,⟨⟨Z727,Z4150,Z727,Z727⟩,Z1758,Z2580,Z3496⟩,⟨(R u85 Z1064 85),(R u101 Z1938 101),Z2765,Z3854⟩,⟨(R u121 Z1271 121),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z2923 57),Z3989⟩⟩,⟨⟨⟨(R u1 Z421 1),Z4101,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u32 Z1561 32),Z2390,Z3261⟩,⟨⟨(R Z799 u12 12),Z4167,(R Z799 u12 12),(R Z799 u12 12)⟩,Z1799,(R (R Z2618 u59 59) u179 179),Z3604⟩,⟨(R u85 Z1103 85),(R u101 Z1987 101),Z2795,Z3908⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),(R u108 (R u76 Z2259 76) 108),(R u121 Z2939 121),(R Z4018 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4040,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1461 21),(R u101 Z2320 101),(R u121 Z3039 121)⟩,⟨⟨(R Z533 u12 12),Z4121,(R Z533 u12 12),(R Z533 u12 12)⟩,(R (R (R u32 Z1630 32) u64 64) u160 160),Z2437,Z3327⟩,⟨Z934,(R u37 Z1874 37),(R Z2670 u20 20),Z3689⟩,⟨(R u85 Z1159 85),Z2035,Z2838,Z3958⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4057,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1507,Z2347,(R u121 Z3144 121)⟩,⟨⟨Z683,Z4137,Z683,Z683⟩,Z1727,Z2541,Z3441⟩,⟨(R u92 Z1020 92),(R u37 Z1910 37),Z2699,Z3774⟩,⟨Z1218,(R u57 Z2080 57),(R (R Z2880 u64 64) u184 184),(R Z3975 u79 79)⟩⟩,⟨⟨⟨(R (R Z352 u69 69) u79 79),Z4087,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1544,Z2376,Z3210⟩,⟨⟨Z734,Z4154,Z734,Z734⟩,Z1770,Z2590,Z3506⟩,⟨(R u85 Z1069 85),Z1958,Z2770,Z3871⟩,⟨Z1294,Z2188,(R u57 Z2927 57),Z3996⟩⟩,⟨⟨⟨Z465,Z4105,Z465,Z465⟩,Z1566,Z2395,Z3292⟩,⟨(R u85 (R u65 Z862 65) 85),Z1811,Z2642,Z3632⟩,⟨(R u85 Z1108 85),(R u101 Z1998 101),Z2802,Z3916⟩,⟨(R u92 Z1372 92),(R u108 (R u76 Z2264 76) 108),(R u121 Z2943 121),(R Z4023 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4044,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1478 85),Z2332,Z3105⟩,⟨⟨(R Z640 u5 5),Z4125,(R Z640 u5 5),(R Z640 u5 5)⟩,(R u37 (R u1 Z1666 1) 37),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3357⟩,⟨Z956,(R u37 (R Z1888 u5 5) 37),Z2679,Z3743⟩,⟨(R u85 Z1169 85),Z2051,Z2842,(R Z3962 u79 79)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4061,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u32 Z1513 32),Z2354,Z3178⟩,⟨⟨(R Z692 u142 142),Z4141,(R Z692 u142 142),(R Z692 u142 142)⟩,Z1732,Z2553,Z3449⟩,⟨(R u21 Z1044 21),(R u37 Z1914 37),(R u37 (R u21 Z2719 21) 37),Z3814⟩,⟨Z1235,(R u121 Z2106 121),Z2888,(R Z3979 u79 79)⟩⟩,⟨⟨⟨(R (R Z404 u68 68) u80 80),Z4092,(R (R Z404 u68 68) u80 80),(R (R Z404 u68 68) u80 80)⟩,(R Z1548 u96 96),Z2381,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨⟨(R u32 Z780 32),Z4159,(R u32 Z780 32),(R u32 Z780 32)⟩,Z1774,Z2594,Z3522⟩,⟨(R u21 Z1077 21),(R u37 Z1969 37),Z2776,Z3899⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z2931 121),Z4004⟩⟩,⟨⟨⟨Z477,Z4109,Z477,Z477⟩,Z1572,Z2401,Z3304⟩,⟨Z883,Z1818,Z2646,Z3641⟩,⟨Z1129,Z2016,Z2811,Z3944⟩,⟨(R u92 (R u76 Z1423 76) 92),(R u108 (R u76 Z2268 76) 108),(R u121 Z2977 121),(R Z4027 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4032 u20 20),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u92 (R u76 Z1436 76) 92),(R u37 Z2281 37),(R u121 Z2982 121)⟩,⟨⟨Z524,Z4114,Z524,Z524⟩,(R (R Z1600 u79 79) u96 96),Z2411,Z3318⟩,⟨Z922,(R (R Z1842 u44 44) u164 164),Z2652,Z3651⟩,⟨(R u21 Z1141 21),Z2023,Z2823,Z3950⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4049,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1493 85),Z2340,(R u57 Z3118 57)⟩,⟨⟨Z654,Z4130,Z654,Z654⟩,(R u101 (R u65 Z1698 65) 101),(R u108 Z2472 108),Z3418⟩,⟨Z972,(R u101 Z1895 101),Z2687,Z3752⟩,⟨(R u32 Z1191 32),Z2058,Z2856,(R Z3968 u79 79)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4080,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1518,Z2367,Z3197⟩,⟨⟨(R Z722 u74 74),Z4146,(R Z722 u74 74),(R Z722 u74 74)⟩,Z1752,(R (R Z2565 u58 58) u178 178),Z3489⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1935 101),(R u101 (R u85 Z2746 85) 101),Z3823⟩,⟨(R u57 Z1251 57),Z2135,Z2909,Z3984⟩⟩,⟨⟨⟨(R u1 Z414 1),Z4098,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u32 Z1558 32),Z2387,Z3258⟩,⟨⟨(R u32 Z791 32),Z4164,(R u32 Z791 32),(R u32 Z791 32)⟩,Z1788,Z2613,Z3550⟩,⟨(R u21 Z1083 21),(R Z1983 u167 167),Z2792,Z3905⟩,⟨Z1341,(R u108 Z2254 108),(R u121 Z2936 121),Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4037,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1449 21),(R Z2299 u173 173),(R u121 Z3036 121)⟩,⟨⟨Z530,Z4118,Z530,Z530⟩,(R u32 Z1620 32),Z2425,Z3323⟩,⟨Z929,(R u108 Z1855 108),Z2659,Z3666⟩,⟨(R Z1154 u151 151),Z2030,Z2830,Z3954⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4054,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u32 Z1503 32),Z2344,(R u121 Z3137 121)⟩,⟨⟨Z672,Z4134,Z672,Z672⟩,Z1723,Z2511,Z3427⟩,⟨Z988,(R u37 Z1906 37),Z2694,Z3757⟩,⟨(R Z1205 u20 20),(R u57 Z2070 57),Z2863,(R Z3972 u79 79)⟩⟩,⟨⟨⟨Z300,Z4084,Z300,Z300⟩,Z1533,Z2372,Z3207⟩,⟨⟨Z728,Z4151,Z728,Z728⟩,Z1760,Z2586,Z3500⟩,⟨(R u85 Z1065 85),(R u101 Z1939 101),Z2766,Z3866⟩,⟨(R u121 Z1274 121),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u57 Z2924 57),Z3991⟩⟩,⟨⟨⟨(R Z429 u137 137),Z4102,(R Z429 u137 137),(R Z429 u137 137)⟩,(R u32 Z1562 32),Z2391,Z3262⟩,⟨(R u21 (R u1 Z836 1) 21),Z1801,(R (R Z2619 u59 59) u179 179),Z3608⟩,⟨(R u85 Z1104 85),(R u101 Z1995 101),Z2796,Z3909⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),(R u108 Z2260 108),(R u121 Z2940 121),(R Z4020 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4041,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1462 21),Z2325,(R u121 Z3040 121)⟩,⟨⟨(R Z534 u12 12),Z4122,(R Z534 u12 12),(R Z534 u12 12)⟩,(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2439,Z3328⟩,⟨Z936,(R u37 Z1875 37),Z2674,Z3690⟩,⟨(R u85 Z1166 85),Z2045,Z2839,Z3959⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4058,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1510,Z2348,(R u121 Z3150 121)⟩,⟨⟨Z684,Z4138,Z684,Z684⟩,Z1728,Z2547,Z3443⟩,⟨(R u92 Z1026 92),(R u37 Z1911 37),Z2700,Z3800⟩,⟨Z1221,(R u121 Z2093 121),(R (R Z2881 u64 64) u184 184),(R Z3976 u79 79)⟩⟩,⟨⟨⟨Z363,Z4088,Z363,Z363⟩,Z1545,Z2377,Z3211⟩,⟨⟨Z736,Z4156,Z736,Z736⟩,Z1771,Z2591,Z3517⟩,⟨(R u85 Z1073 85),(R u37 Z1959 37),Z2771,Z3872⟩,⟨Z1296,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u57 Z2928 57),Z3998⟩⟩,⟨⟨⟨Z466,Z4106,Z466,Z466⟩,Z1569,Z2398,Z3293⟩,⟨(R u85 (R u65 Z868 65) 85),Z1813,Z2643,Z3635⟩,⟨(R u85 Z1109 85),(R u101 Z2000 101),Z2803,(R Z3940 u79 79)⟩,⟨(R u92 Z1376 92),(R u108 (R u76 Z2265 76) 108),(R u121 Z2945 121),(R Z4024 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4045,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1481 85),Z2333,(R u57 Z3106 57)⟩,⟨⟨(R Z642 u5 5),Z4126,(R Z642 u5 5),(R Z642 u5 5)⟩,(R u37 (R u1 Z1672 1) 37),(R (R Z2457 u44 44) u176 176),Z3359⟩,⟨(R Z957 u20 20),(R u101 Z1889 101),Z2680,Z3745⟩,⟨(R u85 Z1170 85),Z2053,Z2849,(R (R Z3963 u20 20) u79 79)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4062,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u32 Z1514 32),Z2358,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨⟨(R (R Z718 u74 74) u80 80),Z4142,(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,Z1734,Z2557,Z3469⟩,⟨(R u21 Z1046 21),(R Z1931 u166 166),(R u37 (R u21 Z2720 21) 37),Z3816⟩,⟨(R u57 Z1239 57),(R u121 Z2109 121),Z2889,(R Z3980 u79 79)⟩⟩,⟨⟨⟨(R (R Z405 u68 68) u80 80),Z4093,(R (R Z405 u68 68) u80 80),(R (R Z405 u68 68) u80 80)⟩,Z1553,Z2382,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨⟨Z781,Z4160,Z781,Z781⟩,Z1775,Z2600,Z3524⟩,⟨(R u21 Z1078 21),(R u37 Z1970 37),Z2777,(R Z3900 u20 20)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2222 u75 75),(R u121 Z2932 121),Z4007⟩⟩,⟨⟨⟨Z478,Z4110,Z478,Z478⟩,Z1573,Z2402,(R Z3313 u96 96)⟩,⟨Z901,Z1819,Z2647,Z3642⟩,⟨(R u21 Z1130 21),Z2017,Z2812,Z3945⟩,⟨(R u92 (R u76 Z1428 76) 92),(R u108 (R u76 Z2269 76) 108),(R u121 Z2978 121),(R Z4028 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4033 u20 20),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u92 (R u76 Z1440 76) 92),(R u37 Z2284 37),Z2998⟩,⟨⟨Z525,Z4115,Z525,Z525⟩,(R u32 Z1608 32),Z2414,Z3319⟩,⟨Z924,(R (R Z1843 u44 44) u164 164),Z2653,Z3661⟩,⟨(R u21 Z1142 21),Z2025,Z2824,Z3951⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4051,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1496,Z2341,(R u57 Z3124 57)⟩,⟨⟨(R (R Z665 u69 69) u79 79),Z4131,(R (R Z665 u69 69) u79 79),(R (R Z665 u69 69) u79 79)⟩,(R u101 (R u65 Z1703 65) 101),(R Z2485 u80 80),Z3420⟩,⟨Z980,(R u101 Z1898 101),Z2689,Z3753⟩,⟨(R u32 Z1196 32),Z2059,Z2858,(R Z3969 u79 79)⟩⟩,⟨⟨⟨Z284,Z4081,Z284,Z284⟩,Z1519,Z2369,Z3199⟩,⟨⟨(R (R Z723 u74 74) u80 80),Z4147,(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,Z1754,(R (R Z2566 u58 58) u178 178),Z3491⟩,⟨(R u85 Z1060 85),(R u101 Z1936 101),Z2753,Z3824⟩,⟨(R u121 Z1265 121),(R (R (R Z2138 u44 44) u58 58) u170 170),Z2910,Z3985⟩⟩,⟨⟨⟨(R u1 Z415 1),Z4099,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u32 Z1559 32),Z2388,Z3259⟩,⟨⟨(R u32 Z793 32),Z4165,(R u32 Z793 32),(R u32 Z793 32)⟩,Z1791,(R (R Z2615 u59 59) u179 179),Z3551⟩,⟨(R u21 Z1085 21),(R u101 Z1985 101),Z2793,Z3906⟩,⟨Z1353,(R u108 (R u76 Z2256 76) 108),(R u121 Z2937 121),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4038,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1452 21),(R u101 Z2304 101),(R u121 Z3037 121)⟩,⟨⟨Z531,Z4119,Z531,Z531⟩,(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R Z2430 u79 79),Z3325⟩,⟨Z930,(R Z1867 u68 68),Z2661,Z3668⟩,⟨(R u85 Z1156 85),Z2031,Z2832,Z3956⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4055,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u32 Z1504 32),Z2345,(R u121 Z3138 121)⟩,⟨⟨Z675,Z4135,Z675,Z675⟩,Z1724,(R u121 Z2516 121),Z3428⟩,⟨Z1016,(R u37 Z1907 37),Z2697,Z3769⟩,⟨Z1214,(R u57 Z2074 57),Z2869,(R Z3973 u79 79)⟩⟩,⟨⟨⟨Z333,Z4085,Z333,Z333⟩,Z1536,Z2374,Z3208⟩,⟨⟨Z730,Z4152,Z730,Z730⟩,Z1761,Z2588,Z3501⟩,⟨(R u85 Z1066 85),(R u101 Z1941 101),Z2767,Z3868⟩,⟨(R u121 Z1280 121),(R Z2168 u74 74),(R u57 Z2925 57),Z3992⟩⟩,⟨⟨⟨(R u65 Z450 65),Z4103,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u32 Z1563 32),Z2392,Z3263⟩,⟨(R u21 (R u1 Z842 1) 21),Z1808,Z2625,Z3612⟩,⟨(R u85 Z1106 85),(R u101 Z1996 101),Z2797,Z3910⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),(R u108 Z2261 108),(R u121 Z2941 121),(R Z4021 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4042,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1470 u157 157),Z2329,(R u121 Z3041 121)⟩,⟨⟨Z618,Z4123,Z618,Z618⟩,(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2444,Z3351⟩,⟨Z953,(R u37 Z1879 37),Z2676,Z3696⟩,⟨(R u85 Z1167 85),Z2047,Z2840,Z3960⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4059,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u32 Z1511 32),Z2351,Z3158⟩,⟨⟨Z687,Z4139,Z687,Z687⟩,Z1729,Z2548,Z3446⟩,⟨(R u92 Z1030 92),(R u37 Z1912 37),(R u37 (R u21 Z2710 21) 37),Z3810⟩,⟨Z1224,(R u121 Z2096 121),(R (R Z2884 u64 64) u184 184),(R Z3977 u79 79)⟩⟩,⟨⟨⟨(R Z376 u136 136),Z4090,(R Z376 u136 136),(R Z376 u136 136)⟩,Z1546,Z2378,Z3227⟩,⟨⟨Z743,Z4157,Z743,Z743⟩,Z1772,Z2592,Z3519⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u37 Z1960 37),Z2774,Z3896⟩,⟨Z1305,(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4000⟩⟩,⟨⟨⟨Z469,Z4107,Z469,Z469⟩,Z1570,Z2399,Z3295⟩,⟨(R u85 (R u65 Z873 65) 85),Z1814,Z2644,Z3637⟩,⟨(R u85 Z1111 85),Z2009,Z2804,Z3942⟩,⟨(R Z1393 u75 75),(R u108 Z2266 108),(R u121 Z2973 121),(R Z4025 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4046,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1482 85),Z2335,(R u57 Z3111 57)⟩,⟨⟨(R Z643 u5 5),Z4127,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u37 (R u1 Z1677 1) 37),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3375⟩,⟨(R Z959 u20 20),(R u101 Z1890 101),Z2683,Z3746⟩,⟨(R u85 Z1171 85),Z2054,Z2850,(R Z3964 u79 79)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4063,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,(R u32 Z1515 32),Z2359,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨⟨(R (R Z719 u74 74) u80 80),Z4143,(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,Z1735,Z2560,Z3470⟩,⟨(R u21 Z1048 21),(R u101 Z1932 101),(R u101 (R u85 Z2736 85) 101),Z3817⟩,⟨(R u57 Z1242 57),Z2112,Z2906,(R Z3981 u20 20)⟩⟩,⟨⟨⟨Z406,Z4095,Z406,Z406⟩,(R u32 Z1554 32),Z2383,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨⟨(R u32 Z785 32),Z4161,(R u32 Z785 32),(R u32 Z785 32)⟩,Z1782,Z2601,Z3525⟩,⟨(R u21 Z1080 21),(R u37 Z1971 37),Z2778,Z3901⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),(R u108 Z2250 108),(R u121 Z2933 121),Z4008⟩⟩,⟨⟨⟨Z479,Z4111,Z479,Z479⟩,Z1579,Z2404,(R Z3315 u96 96)⟩,⟨Z903,Z1821,Z2648,Z3644⟩,⟨(R u21 Z1131 21),Z2019,Z2813,Z3947⟩,⟨(R u92 (R u76 Z1430 76) 92),(R u108 Z2270 108),(R u121 Z2979 121),(R Z4029 u20 20)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
