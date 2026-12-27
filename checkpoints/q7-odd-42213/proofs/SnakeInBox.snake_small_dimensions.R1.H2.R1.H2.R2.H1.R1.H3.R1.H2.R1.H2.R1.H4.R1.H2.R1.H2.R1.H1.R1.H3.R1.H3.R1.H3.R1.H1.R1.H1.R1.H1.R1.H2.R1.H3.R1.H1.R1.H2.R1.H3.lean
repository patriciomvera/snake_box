import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s2722917 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1376363) (lf 57349) (lf 57349)) (lf 3557187621) (lf 123709622493385) (lf 139104127525053)) (node (node (lf 3422724115) (lf 15034138710) (lf 3422724115) (lf 3422724115)) (lf 17114325151) (lf 140202833862871) (lf 3162411)) (node (lf 12684861595) (lf 128106595147973) (lf 136904835899593) (lf 3424615)) (node (lf 483375) (lf 62127843385361) (lf 132507057660081) (lf 117657945423896))) (node (node (node (lf 11074084997) (lf 131953475846196) (lf 11074084997) (lf 11074084997)) (lf 1556646) (lf 8255168603) (lf 1148555359906676926)) (node (node (lf 46732801187861) (lf 17047486590) (lf 46732801187861) (lf 46732801187861)) (lf 1859779) (lf 15101305049) (lf 3178813)) (node (lf 1843359) (lf 1679555) (lf 2056427) (lf 3252619)) (node (lf 11879686309) (lf 6107603027) (lf 2007219) (lf 109961632350236))) (node (node (node (lf 891803995215036551) (lf 1925187) (lf 891803995215036551) (lf 891803995215036551)) (lf 68723570810925) (lf 12839352759550854397980) (lf 141303956250849)) (node (node (lf 7822122132367603810436) (lf 16643981419) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 117111478853765) (lf 13134568226422340206628) (lf 3244363)) (node (lf 10773132750418740527108) (lf 14027432133) (lf 132507057627309) (lf 3539325)) (node (lf 91277957943850287122137102) (lf 1531270608053633044) (lf 16443547829) (lf 109961766567966))) (node (node (node (lf 110512261111941) (lf 13422649416) (lf 110512261111941) (lf 110512261111941)) (lf 139100905971885) (lf 9298167940976811278492) (lf 3383707)) (node (lf 14563877001) (lf 98531217785703672605851654) (lf 13208364209916567142438) (lf 3539287)) (node (lf 11745435815) (lf 5302181903) (lf 69826438094895) (lf 125353990062096)) (node (lf 11879686289) (lf 1540282755446259734) (lf 8523833403) (lf 1835043)))) (node (node (node (node (lf 1597573) (lf 16912810108) (lf 1597573) (lf 1597573)) (lf 3557072917) (lf 119311307448473) (lf 9445872513899808129212)) (node (node (lf 14161191059) (lf 15772336214) (lf 14161191059) (lf 14161191059)) (lf 1548465) (lf 140202699612375) (lf 3326251)) (node (lf 52228882915351) (lf 119310502125705) (lf 136905372803241) (lf 3178861)) (node (lf 1532079) (lf 123709085556937) (lf 9445818464106941382832) (lf 10201423896))) (node (node (node (lf 13221666949) (lf 13422362691) (lf 13221666949) (lf 13221666949)) (lf 4228358203) (lf 14967070931) (lf 141304358969585)) (node (node (lf 99516339626131) (lf 131956697071716) (lf 99516339626131) (lf 99516339626131)) (lf 55531042054213) (lf 17248821465) (lf 3547567)) (node (lf 1843357) (lf 1794255) (lf 62129722662957) (lf 3449251)) (node (lf 15906218149) (lf 14430150867) (lf 1859795) (lf 125354795368476))) (node (node (node (lf 40133852209159) (lf 16107724912) (lf 40133852209159) (lf 40133852209159)) (lf 12685107381) (lf 121510733455517) (lf 3162371)) (node (node (lf 17044108140563) (lf 17046683755) (lf 17044108140563) (lf 17044108140563)) (lf 8412670172896167502018) (lf 130307766132933) (lf 3457359)) (node (lf 125905692598437) (lf 15906480325) (lf 139104127393965) (lf 3441023)) (node (lf 16040452263) (lf 121510330671253) (lf 25233924200) (lf 10604036126))) (node (node (node (lf 7379454313395251101828) (lf 138551887888456) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 69823216705567) (lf 69825364451415) (lf 3375385)) (node (lf 32437673631771) (lf 118210990497927) (lf 66527500755045) (lf 3211615)) (node (lf 97318121824421) (lf 14027448519) (lf 140203907735727) (lf 136349106503696)) (node (lf 8855234388183685070992) (lf 122060287959238) (lf 17114816731) (lf 16107044899)))) (node (node (node (node (lf 106662426886276) (lf 109963242962996) (lf 106662426886276) (lf 106662426886276)) (lf 846776247694688404) (lf 136904298930329) (lf 1720444884832075838)) (node (node (lf 29139004465171) (lf 139652339056726) (lf 29139004465171) (lf 29139004465171)) (lf 1597507) (lf 9371954918371161129118) (lf 3375413)) (node (lf 10551960982613777399830) (lf 8560226109437932765320) (lf 1925227) (lf 3342703)) (node (lf 3288703013) (lf 123709085524113) (lf 1007667) (lf 138548666662936))) (node (node (node (lf 1543577607) (lf 14362001475) (lf 1543577607) (lf 1543577607)) (lf 12685107355) (lf 1810525) (lf 17249067249)) (node (node (lf 99516071190661) (lf 876646) (lf 99516071190661) (lf 99516071190661)) (lf 55531042021381) (lf 106993846205060452603936802) (lf 3227975)) (node (lf 1008893188419813520) (lf 1053962173398220994) (lf 68726792429613) (lf 3187075)) (node (lf 8707709976289488437388) (lf 14430134419) (lf 16980582645) (lf 131951865233436))) (node (node (node (lf 92918464454791) (lf 16913031292) (lf 92918464454791) (lf 92918464454791)) (lf 139100906021045) (lf 139103322218701) (lf 3293443)) (node (node (lf 47830433718279) (lf 139654083887216) (lf 47830433718279) (lf 47830433718279)) (lf 1630279) (lf 8707908163813707907236) (lf 3473749)) (node (lf 125906229502117) (lf 15906480269) (lf 1957999) (lf 83572547584016)) (node (lf 62125695688721) (lf 9002984002601856041108) (lf 140754200461528) (lf 138549069316126))) (node (node (node (lf 9887797121270329483268) (lf 125358553464916) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 17114325179) (lf 52232641437727) (lf 3522845)) (node (lf 981886983952629915) (lf 1646665) (lf 66527500755017) (lf 3375461)) (node (lf 128104984289447) (lf 14966972615) (lf 1974385) (lf 86871619387416)) (node (lf 11289668610479358230546) (lf 136903762043093) (lf 68727732019261) (lf 12080971828)))) (node (node (node (node (lf 4630683653) (lf 125356405981236) (lf 4630683653) (lf 4630683653)) (lf 1098981675319459988) (lf 9150562459341049888920) (lf 1153061709118554334)) (node (node (lf 46731190542357) (lf 1925344) (lf 46731190542357) (lf 46731190542357)) (lf 811075) (lf 141302345490649) (lf 3522869)) (node (lf 1302681) (lf 745551) (lf 1007723) (lf 3457393)) (node (lf 3020201997) (lf 8855378520966094717072) (lf 1666398938913718322) (lf 11275567132))) (node (node (node (lf 4765048839) (lf 15301640259) (lf 4765048839) (lf 4765048839)) (lf 9224227824150620029082) (lf 68725718556749) (lf 17249050873)) (node (node (lf 117108525670533) (lf 16912449638) (lf 117108525670533) (lf 117108525670533)) (lf 117111747322053) (lf 59930162520101) (lf 3457353)) (node (lf 811043) (lf 7315529805) (lf 139104396091621) (lf 3416479)) (node (lf 7449485359) (lf 51132995624981) (lf 16980549861) (lf 11275583518))) (node (node (node (lf 110512261111943) (lf 117661166649416) (lf 110512261111943) (lf 110512261111943)) (lf 12684992669) (lf 139103053717661) (lf 3449251)) (node (lf 1677910025) (lf 47833655336967) (lf 61029808365639) (lf 3408215)) (node (lf 1026915284316102788) (lf 6376005711) (lf 69826572574799) (lf 13087408144)) (node (lf 11879702673) (lf 52232641470487) (lf 8523849851) (lf 1597475))) (node (node (node (lf 43433863536647) (lf 131955623329876) (lf 43433863536647) (lf 43433863536647)) (lf 17114325167) (lf 12913288357382577569822) (lf 3211559)) (node (lf 10478020865789331144716) (lf 12101532526851584983048) (lf 66528037642313) (lf 3506533)) (node (lf 1044931881915957412) (lf 62127843434569) (lf 13577312605488242360368) (lf 10201096216)) (node (lf 1532083) (lf 123709622509721) (lf 1711436586065559612) (lf 14362673238))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1925288) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 33538661834789) (lf 136904298930389) (lf 9445872513900345131228)) (node (node (lf 82814444134824463330082835) (lf 125358687682646) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1564861) (lf 123710025162911) (lf 3195179)) (node (lf 14832345237) (lf 110514274869385) (lf 136904835899561) (lf 3457383)) (node (lf 10994736881380318609442) (lf 123709085573321) (lf 9445818464107210014928) (lf 15033630744))) (node (node (node (lf 13221568645) (lf 136351522422836) (lf 13221568645) (lf 13221568645)) (lf 12752142502) (lf 104576584825608357357961242) (lf 141304359002361)) (node (node (lf 46732801122309) (lf 15301656676) (lf 46732801122309) (lf 46732801122309)) (lf 1613893) (lf 141302345474257) (lf 3211583)) (node (lf 1286297) (lf 1794253) (lf 1941613) (lf 3375481)) (node (lf 12685025453) (lf 5704933395) (lf 2056419) (lf 116558702215196))) (node (node (node (lf 1122313) (lf 1597547) (lf 1122313) (lf 1122313)) (lf 68723570810909) (lf 123709890978005) (lf 17249018097)) (node (node (lf 7822230220957885309074) (lf 16644923512) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 125907571875973) (lf 13134550210374361710628) (lf 3293515)) (node (lf 10773348923200854310916) (lf 14832771277) (lf 139104127590605) (lf 3359103)) (node (lf 11879702695) (lf 12544200348022960848916) (lf 16443416757) (lf 116558836432926))) (node (node (node (lf 110512261177481) (lf 15772221512) (lf 110512261177481) (lf 110512261177481)) (lf 139100905971869) (lf 9298154428528259072156) (lf 3178765)) (node (lf 118757524668552) (lf 98531217821735768159698950) (lf 13208364209366475784230) (lf 3359067)) (node (lf 96218610196615) (lf 7449862223) (lf 110620845065368920025317422) (lf 9664512016)) (node (lf 16174686381) (lf 999917878962176198) (lf 17114833147) (lf 15301640227)))) (node (node (node (node (lf 1204359) (lf 17047027838) (lf 1204359) (lf 1204359)) (lf 33538661720085) (lf 136903762026649) (lf 9445872510601273245884)) (node (node (lf 945853788618653843) (lf 131955757547606) (lf 945853788618653843) (lf 945853788618653843)) (lf 2105533) (lf 140202699612319) (lf 3359023)) (node (lf 52231030431771) (lf 119311039013001) (lf 132506789159081) (lf 3309933)) (node (lf 1925295) (lf 132505178579145) (lf 9445818463007429755056) (lf 15771828248))) (node (node (node (lf 13221798021) (lf 13423370312) (lf 13221798021) (lf 13221798021)) (lf 4228341811) (lf 16846151899) (lf 141304358969569)) (node (node (lf 117108525670547) (lf 136354743648356) (lf 117108525670547) (lf 117108525670547)) (lf 46734143692805) (lf 9445746397716005191888) (lf 3178821)) (node (lf 1253521) (lf 1925327) (lf 68727060930637) (lf 3473785)) (node (lf 12684992653) (lf 14698586323) (lf 1859763) (lf 10469818396))) (node (node (node (lf 13745036271621) (lf 16643981379) (lf 13745036271621) (lf 13745036271621)) (lf 12685107357) (lf 123709890928845) (lf 3187075)) (node (node (lf 47830433718291) (lf 17047576702) (lf 47830433718291) (lf 47830433718291)) (lf 7822338331541218279556) (lf 130307497435301) (lf 3375445)) (node (lf 99517145063557) (lf 13758931085) (lf 8855504637150434525356) (lf 3473791)) (node (lf 16040583343) (lf 9003002018649834406084) (lf 136905641238745) (lf 15771877406))) (node (node (node (lf 15944059559941) (lf 139651399532616) (lf 15944059559941) (lf 15944059559941)) (lf 69823216607263) (lf 52232909938719) (lf 3408153)) (node (lf 50029859676187) (lf 118211393151111) (lf 57731273498697) (lf 3318163)) (node (lf 92919941079177) (lf 14966989007) (lf 132507191861423) (lf 138548129792016)) (node (lf 1466419) (lf 122060220809414) (lf 17114816699) (lf 16643981347)))) (node (node (node (node (lf 1089541) (lf 116560312827956) (lf 1089541) (lf 1089541)) (lf 1098981675319574692) (lf 136903761928345) (lf 1720444884831944766)) (node (node (lf 46731190509587) (lf 15302656100) (lf 46731190509587) (lf 46731190509587)) (lf 565315) (lf 9371950412022486253726) (lf 3391797)) (node (lf 10551960982613777367054) (lf 8560262138234951729288) (lf 893035) (lf 3375473)) (node (lf 4094042157) (lf 132505178546321) (lf 811091) (lf 139648178307096))) (node (node (node (lf 4764803079) (lf 14362894422) (lf 4764803079) (lf 4764803079)) (lf 16845873339) (lf 68725718605909) (lf 17249067233)) (node (node (lf 117108257235077) (lf 1925222) (lf 117108257235077) (lf 117108257235077)) (lf 97926090784102505085681668) (lf 128658163130562) (lf 3375433)) (node (lf 303139) (lf 1679437) (lf 110016382146554406048989228) (lf 3219847)) (node (lf 1433647) (lf 14698569875) (lf 16712114405) (lf 136349911810076))) (node (node (node (lf 110510650499207) (lf 17046683715) (lf 110510650499207) (lf 110510650499207)) (lf 12685058221) (lf 139103322218653) (lf 3326211)) (node (node (lf 47830836371475) (lf 138555109113976) (lf 47830836371475) (lf 47830836371475)) (lf 47834058006599) (lf 9003056068993060733092) (lf 3490133)) (node (lf 125905692565637) (lf 8707854109071898083468) (lf 69826572574823) (lf 85771570872336)) (node (lf 1369121227842879504) (lf 9003002017000365523092) (lf 136905574121688) (lf 139648580960286))) (node (node (node (lf 112711552835717) (lf 14227914836) (lf 112711552835717) (lf 112711552835717)) (lf 1564847) (lf 69825364418591) (lf 3522847)) (node (lf 981886983952621714) (lf 44535120453701) (lf 66528037642341) (lf 3391845)) (node (lf 97318121808009) (lf 16040714439) (lf 62129856946257) (lf 10200834072)) (node (lf 1482931) (lf 119311441764505) (lf 68726792364093) (lf 1597608)))) (node (node (node (node (lf 4630814725) (lf 12080431156) (lf 4630814725) (lf 4630814725)) (lf 12752142502) (lf 9150593986187843141784) (lf 1153061709118554302)) (node (node (lf 46730922074117) (lf 16107962480) (lf 46730922074117) (lf 46730922074117)) (lf 1614019) (lf 15101321433) (lf 3309881)) (node (lf 15100797081) (lf 745539) (lf 1941739) (lf 3482023)) (node (lf 7315234853) (lf 8855446076609906966672) (lf 2056437) (lf 98966515908636))) (node (node (node (lf 11208302727) (lf 15302418532) (lf 11208302727) (lf 11208302727)) (lf 1548349) (lf 51132995575837) (lf 141304224686305)) (node (node (lf 117110136348821) (lf 17046683750) (lf 117110136348821) (lf 117110136348821)) (lf 125907840344261) (lf 59930430971941) (lf 3490121)) (node (lf 1351717) (lf 6241755205) (lf 132507057823949) (lf 3441021)) (node (lf 4228243495) (lf 1531274456545771588) (lf 16980549845) (lf 98966650126366))) (node (node (node (lf 92918464454789) (lf 15034024008) (lf 92918464454789) (lf 92918464454789)) (lf 16980091053) (lf 139103053652125) (lf 3482023)) (node (lf 1677893641) (lf 56629748359175) (lf 13208364209916567371846) (lf 3424599)) (node (lf 1026919682631049348) (lf 7449747535) (lf 69826572574767) (lf 116557896908816)) (node (lf 16174686383) (lf 1540282755446358086) (lf 8389615707) (lf 13422362659))) (node (node (node (lf 26939175854089) (lf 136353669906516) (lf 26939175854089) (lf 26939175854089)) (lf 17114325151) (lf 123710025195735) (lf 3227943)) (node (lf 10478164998020038606868) (lf 12101532530700077023240) (lf 136905372803301) (lf 3539301)) (node (lf 1044928033423917192) (lf 44535523123217) (lf 13577312604388730732592) (lf 13087473688)) (node (lf 1466515) (lf 136903762043081) (lf 14020088513050138345532) (lf 1835176))))) (node (node (node (node (node (lf 1106053) (lf 16107503728) (lf 1106053) (lf 1106053)) (lf 29140480991253) (lf 123709622493337) (lf 9445872513900345131196)) (node (node (lf 10403094675) (lf 14362132566) (lf 10403094675) (lf 10403094675)) (lf 1564849) (lf 140202833862863) (lf 3244331)) (node (lf 8117414155484147122316) (lf 128107132035271) (lf 128108474212521) (lf 3506535)) (node (lf 1433773) (lf 132505178595529) (lf 9445818464107210014896) (lf 125354526933016))) (node (node (node (lf 11074117765) (lf 138550545711156) (lf 11074117765) (lf 11074117765)) (lf 8120606745) (lf 14967087323) (lf 141304359002337)) (node (node (lf 99516071190675) (lf 15301697636) (lf 99516071190675) (lf 99516071190675)) (lf 46734412161093) (lf 15101305041) (lf 3309887)) (node (lf 15100780697) (lf 1925325) (lf 68727060930661) (lf 3408249)) (node (lf 15906250925) (lf 6107619411) (lf 2056403) (lf 117658213859356))) (node (node (node (lf 13745036271623) (lf 1925315) (lf 13745036271623) (lf 13745036271623)) (lf 68723570745373) (lf 139103322218715) (lf 17249018081)) (node (node (lf 7822230220957683957892) (lf 16912449643) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 125908377247941) (lf 13134568224772871192612) (lf 3342667)) (node (lf 99517413531813) (lf 15906513101) (lf 139104127590573) (lf 3383707)) (node (lf 12819243183) (lf 1531274456545656852) (lf 9298276040562678857908) (lf 15033679902))) (node (node (node (lf 110512261243017) (lf 131954818023496) (lf 110512261243017) (lf 110512261243017)) (lf 9298010295745849426076) (lf 9298167940976408625308) (lf 3358995)) (node (lf 1269787) (lf 118211393167559) (lf 1908841) (lf 3391835)) (node (lf 11342766215) (lf 7449731087) (lf 110621361578709332567638062) (lf 9664552976)) (node (lf 11879653521) (lf 122060287959250) (lf 16980599003) (lf 835619)))) (node (node (node (node (lf 1597575) (lf 12080144436) (lf 1597575) (lf 1597575)) (lf 11363464594523139899412) (lf 136904298930377) (lf 2089087)) (node (node (lf 1220629) (lf 136353804124246) (lf 1220629) (lf 1220629)) (lf 2105521) (lf 140202699579599) (lf 3178801)) (node (lf 52231030431767) (lf 8560262142083443769540) (lf 136904835670185) (lf 3342701)) (node (lf 128655344124076) (lf 132506252353741) (lf 1007715) (lf 131951596797976))) (node (node (node (lf 7231862348606289805445) (lf 14227767363) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 94905178124558541550665754) (lf 14967070875) (lf 17249067257)) (node (node (lf 117110136283283) (lf 138553766936676) (lf 117110136283283) (lf 117110136283283)) (lf 55530236715013) (lf 1859683) (lf 3227973)) (node (lf 1843353) (lf 1794243) (lf 68727060930605) (lf 3506553)) (node (lf 15906349229) (lf 14295916691) (lf 1728691) (lf 10469859356))) (node (node (node (lf 40133852209157) (lf 16644595832) (lf 40133852209157) (lf 40133852209157)) (lf 16980091067) (lf 139103322218709) (lf 3227907)) (node (node (lf 17044108140551) (lf 136355548954736) (lf 17044108140551) (lf 17044108140551)) (lf 8412634141899923931268) (lf 9003074085041039229124) (lf 3391829)) (node (lf 125906229469349) (lf 15906611405) (lf 9298240007368015970476) (lf 3506559)) (node (lf 8781505959783715618958) (lf 8117540287063797563540) (lf 1153058410180968664) (lf 131951999451166))) (node (node (node (lf 24740957921293) (lf 117661971955796) (lf 24740957921293) (lf 24740957921293)) (lf 1432179320012783646) (lf 69825364451359) (lf 3473689)) (node (lf 837756402579759250) (lf 927851487757353094) (lf 66528037642343) (lf 3514795)) (node (lf 128104447402149) (lf 16040730831) (lf 1080995317913600174) (lf 139647641436176)) (node (lf 3959857203) (lf 123709622509781) (lf 2072701) (lf 16912449571)))) (node (node (node (node (lf 4630585349) (lf 117659824472116) (lf 4630585349) (lf 4630585349)) (lf 1098981675319574676) (lf 9150593986187843240136) (lf 1720444884026638398)) (node (node (lf 46732801122323) (lf 1835110) (lf 46732801122323) (lf 46732801122323)) (lf 581699) (lf 123710025212113) (lf 3424565)) (node (lf 14966579355) (lf 8560262142083443769480) (lf 909419) (lf 3408241)) (node (lf 7315267629) (lf 132506252353681) (lf 811059) (lf 86871887822876))) (node (node (node (lf 2617434119) (lf 1835075) (lf 2617434119) (lf 2617434119)) (lf 12819325083) (lf 51133398294557) (lf 141304224751857)) (node (node (lf 117110136316053) (lf 16107044966) (lf 117110136316053) (lf 117110136316053)) (lf 97926681079912863791333380) (lf 1876069) (lf 3408201)) (node (lf 319523) (lf 5436448837) (lf 110016824881924623630434348) (lf 3375485)) (node (lf 3288719399) (lf 1744981) (lf 16712114389) (lf 138548935098396))) (node (node (node (lf 92919001325703) (lf 17047249022) (lf 92919001325703) (lf 92919001325703)) (lf 12685058205) (lf 139103053717709) (lf 3350935)) (node (node (lf 1253401) (lf 139654620758136) (lf 1253401) (lf 1253401)) (lf 56630151028807) (lf 9003074083391570215076) (lf 3539285)) (node (lf 125906229436549) (lf 1695823) (lf 62129856897103) (lf 11275468816)) (node (lf 11879702697) (lf 9003002018649834291348) (lf 140754200363224) (lf 1376291))) (node (node (node (lf 918820095555379332) (lf 14227955796) (lf 918820095555379332) (lf 918820095555379332)) (lf 1564831) (lf 69825364353055) (lf 3178789)) (node (lf 1286173) (lf 40136939708425) (lf 62129454227529) (lf 3424613)) (node (lf 128104984289445) (lf 16040845519) (lf 13577312605488510992464) (lf 11275534360)) (node (lf 12550840499) (lf 123709622509769) (lf 1711436586065690716) (lf 13423149128)))) (node (node (node (node (lf 9463472261) (lf 12080472116) (lf 9463472261) (lf 9463472261)) (lf 1556658) (lf 6376104027) (lf 1153061709118423230)) (node (node (lf 46732801155093) (lf 16644833400) (lf 46732801155093) (lf 46732801155093)) (lf 1630403) (lf 15101321425) (lf 3326265)) (node (lf 1302673) (lf 12175328519692063703106) (lf 1958123) (lf 3359091)) (node (lf 7315365933) (lf 1728595) (lf 2007267) (lf 10469531676))) (node (node (node (lf 13355786375) (lf 835651) (lf 13355786375) (lf 13355786375)) (lf 68723570860085) (lf 68725718556701) (lf 17249050865)) (node (node (lf 117110136283269) (lf 16107044971) (lf 117110136283269) (lf 117110136283269)) (lf 112713432342661) (lf 59930162274341) (lf 3162443)) (node (lf 55528894341157) (lf 7315497029) (lf 132507057823917) (lf 3473789)) (node (lf 7449468967) (lf 12544200348022960848916) (lf 16980549813) (lf 10603749406))) (node (node (node (lf 92919001325701) (lf 125357748158536) (lf 92919001325701) (lf 92919001325701)) (lf 16980091037) (lf 8265136760400524181660) (lf 3514795)) (node (lf 1261021641035644936) (lf 56630687948871) (lf 13208364209916567371814) (lf 3473751)) (node (lf 1368103) (lf 6375989319) (lf 69826438291535) (lf 117657408552976)) (node (lf 11879686313) (lf 1540282755446358038) (lf 8389615675) (lf 14227767331))) (node (node (node (lf 14027202705) (lf 138552693194836) (lf 14027202705) (lf 14027202705)) (lf 12819226783) (lf 140202833862875) (lf 3309863)) (node (lf 10478164998020038557708) (lf 12101532530700077006856) (lf 132506789388489) (lf 3359079)) (node (lf 1044931881915957384) (lf 62127843418185) (lf 132507192107217) (lf 109961363914776)) (node (lf 1482805) (lf 119311441666201) (lf 1711436585126035516) (lf 15302197348))))) (node (node (node (node (node (lf 1204357) (lf 16644374648) (lf 1204357) (lf 1204357)) (lf 4094074917) (lf 136903762026697) (lf 9445872513900345000124)) (node (node (lf 12013707411) (lf 14362173526) (lf 12013707411) (lf 12013707411)) (lf 2105535) (lf 140202833862815) (lf 3309867)) (node (lf 1302559) (lf 114912455614601) (lf 136905372803273) (lf 3539303)) (node (lf 1532077) (lf 132506252353743) (lf 9445818464107209818288) (lf 10201382936))) (node (node (node (lf 11074183301) (lf 139650057355316) (lf 11074183301) (lf 11074183301)) (lf 20938948660) (lf 16846135515) (lf 17249067261)) (node (node (lf 117108257235091) (lf 15772450916) (lf 117108257235091) (lf 117108257235091)) (lf 55530505183301) (lf 17248821469) (lf 3350935)) (node (lf 1286289) (lf 1695939) (lf 62129722662989) (lf 3424633)) (node (lf 12684992677) (lf 5839151123) (lf 2056371) (lf 15033663516))) (node (node (node (lf 40133315338247) (lf 16107044931) (lf 40133315338247) (lf 40133315338247)) (lf 11658617006051033448476) (lf 139103053766869) (lf 17248952545)) (node (node (lf 7822230220957885309060) (lf 16913358972) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 125908377182341) (lf 13134568226422339960868) (lf 3359055)) (node (lf 95119098552453) (lf 14832738501) (lf 130307497500845) (lf 3408255)) (node (lf 12819226791) (lf 121510599237781) (lf 2039929) (lf 125354929586206))) (node (node (node (lf 7379382255801213173892) (lf 136352864600136) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1564735) (lf 1826911) (lf 3522835)) (node (lf 17044376608787) (lf 113812943986823) (lf 62129454243941) (lf 3178845)) (node (lf 95668787273862) (lf 100949364644900102929432590) (lf 140203907735759) (lf 15771762704)) (node (lf 16174686377) (lf 118761685926086) (lf 16980598971) (lf 1925155)))) (node (node (node (node (lf 1597587) (lf 13087703092) (lf 1597587) (lf 1597587)) (lf 134702322458773) (lf 123709622395033) (lf 1720444884832075870)) (node (node (lf 46730922074131) (lf 138552827412566) (lf 46730922074131) (lf 46730922074131)) (lf 140750240579760) (lf 8265145767599913156766) (lf 3309875)) (node (lf 10551960965571011592206) (lf 7969930299079227113608) (lf 1117024664621449416) (lf 3211631)) (node (lf 1417261) (lf 132506252353737) (lf 1007699) (lf 136349643374616))) (node (node (node (lf 1105927) (lf 14228676692) (lf 1105927) (lf 1105927)) (lf 12819341499) (lf 9224371956933029675162) (lf 141304358904033)) (node (node (lf 117108525703317) (lf 139653278580836) (lf 117108525703317) (lf 117108525703317)) (lf 55531042086981) (lf 6913040483) (lf 3293509)) (node (lf 1843345) (lf 1925339) (lf 68726792429645) (lf 3539321)) (node (lf 15906218125) (lf 14698602707) (lf 1126034062429536434) (lf 15771861020))) (node (node (node (lf 40133852274697) (lf 16912449603) (lf 40133852274697) (lf 40133852274697)) (lf 103916399665309) (lf 123709890928797) (lf 3252619)) (node (node (lf 47830836387863) (lf 138554572243056) (lf 47830836387863) (lf 47830836387863)) (lf 8412670172895966150788) (lf 9003074085041039229092) (lf 3424597)) (node (lf 125905424130181) (lf 14832738445) (lf 9298226494919463764140) (lf 3539327)) (node (lf 1450033) (lf 9003002018649834406036) (lf 140754200461544) (lf 136350046027806))) (node (node (node (lf 42333143965709) (lf 15034122324) (lf 42333143965709) (lf 42333143965709)) (lf 1564859) (lf 69825364418639) (lf 3522841)) (node (lf 981871590655615122) (lf 963883583311200390) (lf 62129454243913) (lf 3309923)) (node (lf 97318121824393) (lf 14027448463) (lf 1144045712696787118) (lf 85772107743256)) (node (lf 3557187603) (lf 119311441764553) (lf 68727732019293) (lf 17046683683)))) (node (node (node (node (lf 2483134469) (lf 15033860148) (lf 2483134469) (lf 2483134469)) (lf 1098977826827436180) (lf 8265118743802991411352) (lf 14093884496544365527102)) (node (node (lf 29139004497941) (lf 1835115) (lf 29139004497941) (lf 29139004497941)) (lf 680003) (lf 15101321437) (lf 3506485)) (node (lf 1302685) (lf 8560262142083443753096) (lf 876643) (lf 3441009)) (node (lf 4094009381) (lf 8265082710607389065360) (lf 679987) (lf 10469269532))) (node (node (node (lf 4764917767) (lf 1835203) (lf 4764917767) (lf 4764917767)) (lf 16845889723) (lf 68725718605853) (lf 141304224751841)) (node (node (lf 99516339626117) (lf 16643981414) (lf 99516339626117) (lf 99516339626117)) (lf 97926681115943859833552900) (lf 59930162520133) (lf 3424585)) (node (lf 417827) (lf 6241787981) (lf 110016824868412175078228012) (lf 3391869)) (node (lf 4228259887) (lf 51132995625029) (lf 16712114357) (lf 139648446742556))) (node (node (node (lf 110511187370119) (lf 116561655005256) (lf 110511187370119) (lf 110511187370119)) (lf 16980091061) (lf 121510330736797) (lf 3416479)) (node (node (lf 1677910037) (lf 139654889193596) (lf 1677910037) (lf 1677910037)) (lf 56630687899719) (lf 9003074085041038983332) (lf 3359063)) (node (lf 810742502202318980) (lf 5436465223) (lf 62129856897071) (lf 98965710602256)) (node (lf 132503030849705) (lf 1761367) (lf 2056315) (lf 12080021539))) (node (node (node (lf 43432789811215) (lf 15772319828) (lf 43432789811215) (lf 43432789811215)) (lf 2089151) (lf 12913148743045081579550) (lf 3227941)) (node (lf 51131384569883) (lf 12101532530700077023300) (lf 66527500738633) (lf 3457381)) (node (lf 792726454291169416) (lf 1712209) (lf 13577312605488510992432) (lf 98966247473176)) (node (lf 12148170899) (lf 136904298930391) (lf 1711436586065690684) (lf 14228455508)))) (node (node (node (node (lf 10000343173) (lf 15772057652) (lf 10000343173) (lf 10000343173)) (lf 1458342) (lf 6241869907) (lf 1153061708313116862)) (node (node (lf 46731190509573) (lf 16913268860) (lf 46731190509573) (lf 46731190509573)) (lf 1728707) (lf 17248821471) (lf 3522875)) (node (lf 15100797073) (lf 1695949) (lf 1925347) (lf 3391859)) (node (lf 7315234829) (lf 5839167571) (lf 2007251) (lf 13087506460))) (node (node (node (lf 13356032135) (lf 1597542) (lf 13356032135) (lf 13356032135)) (lf 68723570860061) (lf 68725718491165) (lf 17249050849)) (node (node (lf 6641530511650192507012) (lf 16108052592) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 125908377215173) (lf 13134568226422340206660) (lf 3195211)) (node (lf 55528894275589) (lf 7315496973) (lf 139104396091565) (lf 3506557)) (node (lf 7449600047) (lf 1531274456545771540) (lf 16443547861) (lf 13087522846))) (node (node (node (lf 110511187370117) (lf 13422608456) (lf 110511187370117) (lf 110511187370117)) (lf 103915996946589) (lf 9298167940976811344028) (lf 3547567)) (node (lf 14563877013) (lf 56630687883271) (lf 13208337187768711561254) (lf 3490135)) (node (lf 1324083581831888902) (lf 7449731143) (lf 69826438291503) (lf 15033565200)) (node (lf 132503030833321) (lf 1540278906820018198) (lf 8523833435) (lf 14362001443))) (node (node (node (lf 1543675923) (lf 139652204838996) (lf 1543675923) (lf 1543675923)) (lf 17114325167) (lf 123710025162959) (lf 3326247)) (node (lf 10537361557) (lf 119310502125765) (lf 132506789388457) (lf 3408231)) (node (lf 1044931881915941000) (lf 44535388905489) (lf 132507057856721) (lf 116558433779736)) (node (lf 4094074931) (lf 136903762043033) (lf 141304224653533) (lf 1376358))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x86246cc2d707b5 0x872108c2110b42 0x52c108421983e6 0x176430948db816e) (w 0x237e1cf83dc91bb 0x23862fa858f0775 0x9c613882790319 0x1c54471c7390de5)) (q (w 0x182c2cd860891cb 0x182e24683e28c13 0x1cda473c7450dad 0x72411148e98e72) (w 0x13442ce84d691d7 0x135e2a9861089a3 0xb32476c5a50c31 0xf2c1e785390052))) (q (q (w 0xeac2dd85e50c06 0x3fc04280ec91df 0xf542cf83cc810b 0x180c2d283ce81db) (w 0x178c30140ff8b76 0xe7c1df43cd8b76 0x23c63a2874287ab 0x17e430988f38e6a)) (q (w 0x23de2ec847311eb 0x23e623f82e507d1 0x23ee05e82c107a1 0x15d42fa88e90e29) (w 0x16dc2de88d291fb 0x18e4322889e91ff 0x240e09087d09203 0x12bc26d4905913e)))) (q (q (q (w 0x104c208885a920f 0x227420788669213 0x10343c1490b9212 0x242e485878f0efa) (w 0x24363a187450e45 0x243e2f186270c0d 0x244636b87450d95 0xef61cf83db077a)) (q (w 0x244e44e81210f9d 0x1c76330871d0b31 0x1f1248ac7330d7d 0x243a48bc12d0232) (w 0xf0248cc2570b7a 0x1024437491b9222 0x101442b491d90b6 0x15e248ec91d081e))) (q (q (w 0xff4440491f89da 0x103c42c492190b6 0xf6a490c92107f2 0x1c6c36e49238b26) (w 0x14342ea49258e06 0x24a62c984c2924f 0x1b32495c2810439 0x1414266492d8e72)) (q (w 0x1a463308690925f 0x1742498c5d90c1d 0x1ca436749338b62 0x24d62c7860e8d9f) (w 0xae41e5493787b6 0x24ee2ec86109273 0xfa249ec5e30c09 0x13a4449493f85d2))))) (q (q (q (q (w 0x250e3a287349283 0x6324a2c5070ba9 0x7740c64947828a 0x252e15c80ec9293) (w 0x20924a6c7450e25 0x174a4a7c5b70b62 0x14e430449518a1a 0x16842d3860492a7)) (q (w 0x16c42dd887a92ab 0x1a1c37586c292af 0x208a4acc183063a 0x87a4adc5bd0b62) (w 0x16dc408495d82ca 0x7dc10a495f90ce 0xd9449b4961815a 0x79c147436186c2))) (q (q (w 0x24de174801086cb 0x181a4b1c2670439 0x259e2de896584ae 0x1a260c186550d11) (w 0x8824b4c2770439 0x7ec10e496b82ca 0x25be2a9861492db 0x25c622c85bb079d)) (q (w 0xc524b9c1f30429 0x6321a0c3130682 0x1ce434949758342 0x213642680108d27) (w 0x25de37b871b0da1 0xf9a4bcc4c30782 0x13cc3c2497b85d2 0x584110497d8f1a)))) (q (q (q (w 0x154c27388fc92ff 0x1b4a4c0c5d90a4a 0x188c2e749838dda 0x261e0968816930b) (w 0x21ba49bc29d126d 0x4b44404989825a 0x26360f3817e9317 0x182224fc49f0c0d)) (q (w 0x1ca4393498f8a46 0x264e49687249323 0x1bc44cac7450df9 0x26662d6821e932f) (w 0x1d0a343c6870305 0x266e308894d929a 0x162232dc65b0e55 0x1684301499d8c8e))) (q (q (w 0x26864c985c8933f 0x268e0ee814502fd 0x16123dfc7bf0021 0x2696285817f0352) (w 0x16ba4d3c7290e75 0x115c4a54427884e 0x26ae21885f89353 0x134a4d6c62d10fd)) (q (w 0x101c2e949af857e 0x10c41e549b18b6a 0x1ca436d49b38bea 0x26d61ed86db8e92) (w 0x186235bc7290d6d 0x1c8432649b78bc6 0x134c0d4854c9373 0x6a40bf49bb899a)))))) (q (q (q (q (q (w 0x6324dec54d034a 0x1b02128c25104c2 0x26e618e80031372 0x1b024a3c947042d) (w 0x1ce435a49bf8e42 0x150c26649c18d9a 0x194e32a86529387 0x1af232ac1f70115)) (q (w 0x198e18e86630e62 0xeec4e2c593097d 0x1bce32b86cd0de6 0x63236fc6ed0dbd) (w 0x17642fa49c783f2 0x272e2c983c09393 0xf524e6c5b70b9d 0x17ac0c649cf813a))) (q (q (w 0x1aee37686ba93a3 0xeea337c65f0cdd 0x2643cd46ed8552 0x2756367873a93a7) (w 0x275e2fc858f077d 0x196432e873b0da6 0xa32cc6950d2e 0x1332326c64f0c9a)) (q (w 0x70c147464f8b66 0xddc2c1465d838e 0x1a562d985ce8b07 0x16142c483450a9d) (w 0x217429288648d2f 0x204415488188da7 0x276e19e85f493b3 0x16ba4eec1f30425)))) (q (q (q (w 0x190c41049df846e 0x18424f0c8190a4a 0x197c34c49e384ce 0xac4155885c8cbf) (w 0x27960a889dc8d33 0xefa342c6850305 0x27a62fa89e793aa 0x1cd41df858f0be9)) (q (w 0x163425f49eb8d96 0x1b06360831c93db 0x25ca4f7c2490319 0x93c0c649f184aa) (w 0x8cc4a3424f84be 0x17e2119c5210b4e 0x1b3439b83bb0b1e 0x1c6c38c425f8cae))) (q (q (w 0xaa427a82f68e6f 0x27ce47186b4928f 0x8524fac0990f41 0x69c10a49f7804e) (w 0x18d631a85ce93f3 0x27ee2d886390b9d 0x19b435cc71b0d71 0x274e04e89d293fb)) (q (w 0x195e32b86cd0789 0x184a4ffc545099d 0x24b43354a018b22 0x192c32480029407) (w 0x192e13b861a8c93 0x2742502c2670431 0x280c1df49d18a42 0x198436b83de940f))))) (q (q (q (q (w 0x8e2330c3bf0d96 0x178c30d423983f2 0x282e16384d29413 0x1f02506c5a10439) (w 0xb1c0764a0f819e 0x284e1f885d29423 0xefa50ac4130ba9 0x17d250bc4c112ee)) (q (w 0xea41f24a198a4a 0x14b412085f69437 0x287e2d985d2943b 0x245618e89150dd1) (w 0x27ba510c59f07c9 0x25342bb49ef84a6 0x10442ea4a238c1e 0x289e3a286f0944b))) (q (q (w 0x15da509c5b51425 0x163430b499b9336 0x11cc1f04a2989b6 0x164c26d4a2b85ae) (w 0x10f41ea4a2d87be 0x1742517c09907ab 0xfdc2e84a318b6e 0x35e06b83de9467)) (q (w 0xefa51ac5530c1d 0x3ac4ac4a37887a 0x25342bc4a3981d2 0x280c06e494d8c1e) (w 0x28ee39487489407 0x28f62da84030ba1 0x168410d4a3f8c8a 0x27064e082fc9483)))) (q (q (q (w 0x280e04c8a030781 0x16dc521c6451465 0x291e4d386f4948b 0x27dc4ee4a498bee) (w 0xf8a525c1f313ef 0xf9a526c3af08f6 0x24a41e04a4f8762 0x120430e4a518552)) (q (w 0x126c1f34a5384ee 0x24441df4a5587d6 0x231c4f74a5791be 0x33c3e14a5984ae) (w 0x92c12c818c94b7 0x2976243861c8497 0x1bf2503ca0701b9 0x13742fb86fd9286))) (q (q (w 0x174a4a1c4af0a4a 0x17e252fc40d0a02 0x176421e89e793ce 0x84a531c09914c3) (w 0x29960c381f502b2 0xbec4fec9fd01b9 0x29a639c86fe94cf 0x842535c03f043d)) (q (w 0x27cc17c4a6d8276 0x15742af895894df 0x15dc39487168abf 0x71c0b34a718e02) (w 0x16b44cc821d14e7 0x29de0ae84dc94eb 0x29ca538ca7109b9 0xf9c10f821d14d6))))))) (q (q (q (q (q (q (w 0x38c09280c494e7 0x59c00580050076 0x29e610f821d038e 0x29ee2ec85531285) (w 0x19861cf82d70cc1 0x12bc2a9852514e1 0x29f64ea85fa94e3 0x1ca437a4a7f8786)) (q (w 0x2a064bb84be8deb 0x1d0a541c0eb01f5 0x28ec38046918d22 0x253251dc6170e87) (w 0x1c6c381494d8bb2 0x29a653486cc8e07 0xf02085c10b01f5 0x2a16178839f13b2))) (q (q (w 0x1f42543c5250bed 0x2a2644788d708e6 0x1bda545c15d043d 0x169c10a46f78e36) (w 0x10c40468a8d8c0e 0x1c9a547c3bb0782 0x17242fc8727934e 0x1c8a548c5d9134f)) (q (w 0x17241f08a9391ce 0x24342e44a9585ae 0x172454983dc952f 0x9bc0c64a99873e) (w 0x2a7636d88de9537 0x237254fc2770435 0x12841f24aa1952e 0x2a961f68a1a9547)))) (q (q (q (w 0x842553c2a30985 0x29b2554c01f0042 0x18cc5294aab811a 0x17244c983be94a7) (w 0x2ab629c86049327 0x2abe43c855310e5 0x2ac6439839f1109 0x130c36bca270dad)) (q (w 0x12bc16b82a907be 0x7160e28974944f 0x1e5439c86cd146d 0x2a842e484730e4a) (w 0x2d41e846cd873e 0x2ace2398a9892eb 0x2ad62ce85ab0425 0x85a55bc38105f9))) (q (q (w 0x16222cec59d0b56 0xa55cc4fd071e 0x1b451c46538ca6 0x192a51cc0fb01fa) (w 0x23dc3e74abb8b36 0x2af616b84e091ef 0x186a55fc43d0bf1 0x71c10f4ac18aa2)) (q (w 0x6340e3c1f30432 0x12bc26e4ac38bce 0x2b1e4d08a36958b 0x196c2e44ac9873e) (w 0x27e410b465b8e32 0x27e624083e48e33 0x882565c7250b91 0x15da566c15d04ce))))) (q (q (q (q (w 0x8ec5364acf8aa6 0x2b46133821a94db 0xb5c569c4af09bd 0x2b5e0d4860895ab) (w 0x186a56cc2770431 0x19142e84adb93a2 0xe7c5314add8b6e 0x2b8604485ae95bf)) (q (w 0x1c02571c7430c29 0x11341e747018e52 0x96c126818c8e53 0x2b9e23987ba95cb) (w 0x992574c0a1146d 0x186a0c4c1850312 0xe7c52b42658b4e 0x2bae13a822094af))) (q (q (w 0x2512339c6a90ce5 0x15a44e84945881a 0x1ab2576c61f0c3a 0x1ab615a831d137e) (w 0x233a4dfc5250a56 0x22b2577c7b1146e 0x2372578c8690552 0x14742b74af388e6)) (q (w 0xbbe14e82ee8adf 0xbb22b6c51d0ad9 0xa8425942ed853a 0xb2614d82c88967) (w 0xb2a167c29b059d 0xa6c16642cb8536 0x23e61fa88f8859b 0x15322a5c51b0a95)))) (q (q (q (w 0x146c2a7454d8a36 0x2bd62db89dc8a9f 0x14da4a2c6411289 0x144c29a45378a26) (w 0x14ce28985328a6b 0x7c20afc13502bd 0xa4c15b41f1826e 0xad614982b4856f)) (q (w 0xb82171c29505c5 0x4cc0a042e1852a 0x159628a85648283 0x158a159c2930565) (w 0x145c25845638a2a 0x50e09981428963 0x27fa4d7c5bf135d 0x16fc50549ff8b72))) (q (q (w 0x25d62e189749417 0x28aa56ac4eb15a9 0x77c4d24a2b819e 0x8ce2cd8232934b) (w 0x29c24dec51b1379 0x139c53d4a7189ce 0x23be19688ee94f7 0x26fa1b0c46f06c1)) (q (w 0x14542af49bf8a26 0x250e27389428abf 0xa547c5bd151d 0x199404140038ca2) (w 0x20e33380828ca3 0x60a332c6810305 0x1a2c0e041838d06 0x7c634781f08383)))))) (q (q (q (q (q (w 0xc72116c69f0459 0x1afc18e46678d7a 0x1a0e361831c8d03 0xd9a18ec6c50639) (w 0x1b241b3468b8d8e 0x1a3e371842286cf 0x12c2211c6e50845 0x1c7c2cc44b18dde)) (q (w 0x19463a286508b33 0x1a2a0e0c7450381 0x1d14347468b8e8a 0x108e39c84228d1f) (w 0xd9a2ccc7390b31 0x1aa433843678e36 0x20e35480828ce3 0x1992116c6a90459))) (q (q (w 0x1cc433346658e62 0x60e39981828ccf 0x19da340c7330d01 0x1c8433d46778e42) (w 0x1a7e39086b08cf7 0xa354c6eb0d5d 0x1bac34140038dd6 0x19fe353867e8d07)) (q (w 0x4234ec6a70d39 0xc9c00846a7908a 0xa7e14f8010864f 0x4214dc29b0021) (w 0x210c00846af8fb2 0xa4614880108d63 0x4214ec29d0021 0xc8400842a18542)))) (q (q (q (w 0xcb619680108643 0x4235ec7f30021 0x20ac00846bf9076 0x1b1641780108d87) (w 0x42363c8510021 0x212400846c990aa 0x1b9641980108dc7 0x42375c83f0021)) (q (w 0x20dc00846ef8ef6 0x1c7e40780108e37 0x42390c7590021 0x3c19840118f3e) (w 0x260048330801f 0x292a006c00d0661 0x4e425843318b6e 0x1cc619188ee8963))) (q (q (w 0x26fa399c4f11529 0x13ac51347398526 0x17f429184d48e8b 0x34007884c8eb3) (w 0x181a3bdc8c30012 0x1f662a5879f835a 0xf3c07683490b4a 0x3fe22680ff0b76)) (q (w 0x206a3f9c2710439 0x1932407c81105ae 0xf741f083a705b2 0x20842a9881a9057) (w 0x22bc154886a905f 0x20de0a582169067 0x20ee27b84e910bd 0x20fe43884f710ad))))) (q (q (q (q (w 0x210e43884f310f1 0x211627484f31169 0x21264cc8165053d 0x12aa3ecc7d90c05) (w 0xd243ec4851870e 0xf342f188558796 0x1942477c44d0b76 0x84a328c1ef01ce)) (q (w 0x26fe53281f5004e 0x17d2159c6ab0565 0x238c47484c10b1a 0xe8c1d089b8944f) (w 0x292e04c83c49373 0x164c108813b0985 0x238c1e283bb011a 0xfc42e84a65925a))) (q (q (w 0x178c30e4a958b6a 0x9c0d4815895ef 0x181c2d38213042a 0x26fc10a4af98c12) (w 0x7640c649bf83ea 0x16941f341d983c2 0x1544233861883c3 0x7dc1d8808a95f7)) (q (w 0x1a0c385853695fb 0x2bfe19e83c48a6f 0x7cc580c2750439 0x9d413b87d29607) (w 0x12de25b871c960b 0xc3a583c27b15ed 0xb943054b0985ce 0x2c2e22a89388c17)))) (q (q (q (w 0x2c36257855309b5 0x184a587c62715ed 0x13043f14b1184d2 0x2772589c1330272) (w 0x23c43344b158276 0x213c29284be962f 0x2c6614982991072 0x144c28c85f71189)) (q (w 0x2c762ec8a869637 0x1882123c6a1048d 0x17742fc46a184ee 0x23ea590c23f163f) (w 0x6e430848fb8b86 0xa4c1dd4b23836e 0x6e430a4b25852e 0x189c49e41b7836e))) (q (q (w 0x18442a88586964f 0x199c38485349653 0xfbc1f245358a26 0x94c57647098752) (w 0x2cae3188277051e 0x1bca596c1930bf9 0x137a379c52f055e 0x6d45624b2f806e)) (q (w 0x1bdc3954b318372 0x2cd61b184da9667 0x2cde12b82550f69 0x2ce62de825712e5) (w 0x12fa01ac035165d 0x95c4ee4b2f895e 0x9dc1474b3b8b7a 0x146428a860e967b)))))))) (q (q (q (q (q (q (q (w 0x2d062918602967f 0x2d0e29881930bed 0xa6a5a2c9ed0bed 0x3435f4b478056) (w 0x2cb25a4c009001e 0x2f43634b2d832a 0x2d362338aa09697 0x12fa5a7c2670c25)) (q (w 0x18425a8c5130a2e 0xd1c2304b538bc2 0x1c0c3954b5587a2 0x278e2a889e296af) (w 0x23825acc00f0539 0x14ca5adc3350672 0x158a5aec6830e16 0x78c57645638e22))) (q (q (w 0x2cae31882771656 0x3c004800d0dc9 0x9cc1474b5f9112 0x2d8e13a828e96c3) (w 0x2bb25b2c3a10775 0x17ea5b3c63104e2 0xbe25b4c4c10b1a 0x2ec4b94b6b855a)) (q (w 0xf8a5b6c5c304aa 0x291c25f48ed91da 0x2dbe29783350bea 0xa3a5b8c2d107d1) (w 0xfc41f24b7384ce 0xd1c1664b758752 0x1c05683cf07a2 0x2de62f3860496ef)))) (q (q (q (w 0x16dc4ee833102b1 0x2df60068b4696f7 0x2dfe1d483f1079d 0x6325c0c6231279) (w 0x85a5c1c1e303b6 0xb441f54b858b4e 0x299411d825e970f 0x2ec05e801084bf)) (q (w 0xb941748b589713 0x3c00686e296b3 0x2b414e4b8b917e 0x2e3e1d488fa971b) (w 0xc4a5c8c2bd062d 0x2e221a0c341059e 0x147c2594b89815a 0xc54011830c8967))) (q (q (w 0x2e5605683d09727 0x1c1a5cbc1cb0ad9 0x15a430d47078cde 0x2cd616a8b349733) (w 0x2e6e153852f097d 0x2382354c6a90e15 0x23a4496852f055e 0xd6c1ab84da8e17)) (q (w 0x1c3e3878564973b 0xf8a5cfc1610435 0x26c1e24ba18912 0x163c4d34ba38562) (w 0x2e961ff85d0934f 0x117e232832308bd 0x882232c6430ba9 0x176447e4ba782ba))))) (q (q (q (q (w 0x176451148fd8aa6 0x15b430d4a238aa6 0x24ce31b89329753 0x2eae3a388e9150d) (w 0x17425d6ca0d0ba1 0x16d41e84baf8c56 0x14942ec899a9763 0x264e1cf89929337)) (q (w 0x1ffa5d9c4ed0ffd 0x127a5dac5c909d2 0x13c42e4449f892e 0x2ee60f9821e976f) (w 0x180a5ddc4111265 0x99c5144bbd8a72 0xaa412f8aca9453 0x2efe27887fe84bf))) (q (q (w 0x29fe2c6859314fd 0x1cf41e1858f0bf5 0x12fc37c86f71306 0x1be44c183c29783) (w 0x29fc2fd84bf0b1e 0x104432285d48787 0x2b2e4718aca8bf7 0x154c2708acd0c21)) (q (w 0x2eb25e1c2d70bb2 0x16cc5d74bad8c8a 0xdb44764bc58822 0x18b42e848ed86d2) (w 0x87c01d80e2978f 0x2f2e31c85d09793 0x1fd25e6c5ad0439 0x189c5044bbf977e)))) (q (q (q (w 0x2ece5d98804979f 0x2f2a5e8c4f90b91 0x239c46f4bcb8b62 0x2f564cc83e697a7) (w 0x16b41f48a6b14e9 0x2f5e31485d494eb 0x287a5ecc057053d 0xdc41764bdb8a02)) (q (w 0xf9c5efc3e517bb 0x155416a84da97c3 0x2f962a9880a97c7 0x2f9e2e180b512e5) (w 0xb5c46c8afb09b5 0x192435582b495f7 0x1aae139821c856b 0x2a425f4c5c30429))) (q (q (w 0x169c10e4beb8476 0x1fea5f7c61d17db 0x8242614bf1825a 0x82649688e30782) (w 0x17225f9c1c90441 0x13dc12f4bf58e46 0x18a427d85ce84bf 0x23ae0e588ea97ef)) (q (w 0x1af25fcc3a907cd 0x87a5fdc0bd015a 0x7cc0e38bfd82ce 0x30061ba856c97ff) (w 0x292a601c1c90ad9 0xb5c1f04a4b8552 0x9961328a9e980b 0x243a603c5a112d1)))))) (q (q (q (q (q (w 0xefa22cc25d08b2 0x18e454a4c09813a 0x30362ac860e9817 0x14d2607c2730319) (w 0x34432945358336 0x1b0418e882b0196 0x30460d2828e9057 0xb4c1b0c3610d15)) (q (w 0x1a2e47888e70ab2 0x173c2ea85b5082d 0xf8449284da9827 0x305e15183ca982b) (w 0x174a60cc3a90795 0x30762808c1b87f6 0x187c30e88eb13a1 0xaa44bc49d184e2))) (q (q (w 0x307e316861c92f3 0x1c94108813b144d 0x14944c985c9011a 0x1c9c2fa4c2189e6) (w 0x294c40585d90b92 0x166c3fd8c210ff2 0x202429285c30fee 0x17043fe84f30b7a)) (q (w 0x1e62393c5b7100e 0x1c9c21e8c218252 0x1fdc2de88090ff6 0xa1459447278b86) (w 0x19740b34b2984ce 0xfd44bd8b290436 0x17d43fa8523071e 0x24b447488f11496)))) (q (q (q (w 0x16842cf87250e46 0x1e6421e85c10ffa 0x1c9c40286470252 0x202c2ec85c30fee) (w 0x1dd42cd87fb14a6 0x2ed42de880917e2 0x16dc40385c10ffa 0x11cc595880a9653)) (q (w 0x1fe40678a5708ce 0x1ee421e80991652 0x201409481210f32 0x16f440487fb0e4e) (w 0x2fc43ba85c30fee 0x202c3198aba8e4f 0x10f43ff84e91522 0x9544f7879911d6))) (q (q (w 0x1fdc40487270476 0x170c2de88070ffa 0x200c2d085b70b82 0xafc1e547278ff6) (w 0x13c55b4b298802 0x308e0e389ee976b 0x26545164c259006 0x100c56e4a2d91ce)) (q (w 0x13c04c80dc984f 0x4bc09487550f32 0x1e663fd8bf10eea 0x1ee4334847317a5) (w 0x33c3fd81210f32 0x33c2398a568f33 0x3040058bfe97a7 0x7cc4fb87fb0252))))) (q (q (q (q (w 0x30943938bf112e6 0x2ace0678ab297ff 0x2ff2614c26f0431 0x1acc17d4c2b8016) (w 0x1822617ca2d185b 0xe3c2c54c31889a 0x13dc40287f51867 0xf8a61ac4e509e6)) (q (w 0x1fe41f683a914d6 0x30de3fd846708e6 0x30c44048c351542 0x6a43fe8c27100e) (w 0x9bc5fd818d02a2 0x7cc4ee897304e6 0x1c9c4018267050a 0x2ffc56c880b184a))) (q (q (w 0x8643fd81210f72 0x44607b8110986b 0x5443fe84f31541 0x9bc3dc818d186e) (w 0x864133827304ea 0x7cc4ee897317f6 0x191c4048807100a 0x2ffc61a863f0c8a)) (q (w 0x1c9c6128ad91016 0x23d2393c7fb1006 0x23d62ec843d0486 0xfdc3fa87990ff1) (w 0x28f43fb8933081a 0x89440387fb0c8a 0x9d43dc82771016 0x2fc43ba87270fe2)))) (q (q (q (w 0x1fdc47a8c208f33 0x201c3fd8645147a 0x9dc4058267044a 0x2fc43ba87270fe2) (w 0x25cc3cc880892e7 0xfdc5108a328f33 0x1e6423384730ff2 0x89440387fb0c8a)) (q (w 0x9d43dc82771016 0x2fc43ba87270fe2 0x1ee654083c08f33 0x81c5a249738552) (w 0x260c37b873f098e 0x2eb43fd4bfb8da2 0x1c9c3f88225100e 0x2eb63cc8bf10eea))) (q (q (w 0x36617c80d907bd 0xb5c10486b50db2 0x1ff43ff82a9095e 0x10343fa84e509f6) (w 0x1fdc1fb87f9073e 0x201c3fd8645147a 0x1dd439387f1044a 0x28342e74bff97e2)) (q (w 0x1fec322879917fe 0x1c9c3f88225100e 0x237a5ffcbf10eea 0x2fec1e04c2588ce) (w 0x1ff4154852509ea 0x10343fa809d0b66 0x1fdc1fb87f9073e 0x201c3fd8645147a))))))) (q (q (q (q (q (q (w 0x1dd439387f1044a 0x2eb45ff880517e2 0x239c35c80d897f7 0xe7c1e086cb0da2) (w 0x138430e8be481b3 0x88410e815d0b4e 0x239c4ca83db08ce 0x1b2c5748c2097cb)) (q (w 0x13943ff82d717ca 0x2ffc4028bfb0b9e 0xfdc3fa87f9073e 0x28f43fb8bad081a) (w 0x89440387fb0c8a 0x2fc43ba87270fe2 0x2f946164bad8f32 0x13c1c087ff05ae))) (q (q (w 0x13941cf812f0eaa 0x173c3fa87f9100a 0x16c420683f717fe 0x1e645d688091266) (w 0x201c3228a3d0fee 0x1dd439387f1044a 0x2c52393c7fb17e2 0x10f452547558476)) (q (w 0x2c5615483c48f33 0x2eb625784e70981 0x20e42798acb1631 0x1724274883c9633) (w 0x1e725f2c92d0e4a 0x2fc621e88350252 0xa5c5f88be50775 0x2f9641c884f0526)))) (q (q (q (w 0x27740bc816113dd 0x1c9c27281e7029a 0x170449687250b92 0x213c5f88be50776) (w 0x203414982971082 0x2d8454d4be5844a 0x79c0a28bf1851e 0x18f412b8b3b0e4e)) (q (w 0x894406884117ca 0xa41e74be5908e 0x2ffe2da8bfb8796 0x3b2610c5690c3d) (w 0x842616c0b90582 0x1940714c35829a 0x30e60968834986f 0xf4261dc25d0c0d))) (q (q (w 0x16ec3944c3d857e 0x30fe32f86fa8e53 0x31061f2837107cd 0x310e1e7834707a1) (w 0x8525aacb55079d 0x16cc5fb4c458b6e 0x311e3a184da97ef 0x239625f88e50ae9)) (q (w 0xa4c14b809d0781 0x18645cb861c9893 0x2e5e28689b08c33 0x30f2625c72d0b91) (w 0x16ec5854c3d8b7e 0x31361d483ef1617 0x2ef2627c409186d 0x16941f24bbd8b72))))) (q (q (q (q (w 0x314e12a8c3498a3 0x3b262ac1e70b15 0x29457e4c57857e 0x316627485c895fb) (w 0x15325bcc53916f1 0xeb461e4c5b835e 0x259631f896498bb 0x1162556c5b91559)) (q (w 0x169430144598b76 0x31861d783e498bf 0x318e32085090ba9 0x1622632c3fb0ba1) (w 0xafc1864c67870a 0x31a6172838509fa 0xc3a635c56b0b09 0x31b61f4805706d6))) (q (q (w 0x3062637c4f70b91 0x178c5294c19857e 0x31ce0fd821e98e3 0x317263ac38f062d) (w 0x6f42b24c5d814e 0x16c431185d098ef 0x16d420585d08c47 0x12fc2188b4098f3)) (q (w 0x31ee10285989683 0x31f62cc81eb0439 0x88231ac5b10c69 0x2d5c2e44c7f84ee) (w 0xf2a641cad31903 0x2f52642c44d0b76 0x12425eac03b007a 0x2d459c4c878646)))) (q (q (q (w 0x3046608893c9913 0x297a645c40b1795 0x104c5ed4a5f8b66 0x7cc2e0821697b7) (w 0x138e0ae84e2991b 0x1e72646c14d1919 0x3c3624c8f84aa 0x324643b800d0012)) (q (w 0x324e0a681f50425 0xbba4a4c1d51291 0xc3418b8373007a 0xa41e482ce992b) (w 0x326602180dc992f 0x136c26f81bd02bd 0x149456584be9937 0x2f8e2778be29597))) (q (q (w 0x24006800f0ddd 0xe240064c9d8f16 0x13e445a4c9f8706 0x8bc0c64ca189e2) (w 0x8be3038603035a 0x2e2e45f80091715 0x96012801d02ed 0x2e8260cc5bf1831)) (q (w 0x9042fc4ba1875e 0x24e622589389947 0xf823a2c39f0e89 0x249616b8ad5124a) (w 0x1f52652c43114ad 0x8dc5704ca78a1a 0x5940c686af0966 0x16dc0f987e7028a)))))) (q (q (q (q (q (w 0x2b8651987e0846f 0x308a654c273173d 0x53411b4c238fce 0xcc410a82130faa) (w 0x8640e3821f1846 0x137a11bc5b703e6 0x308e09c813505ae 0x32b64ca8cab8fca)) (q (w 0x1f52657c411175d 0x1372658c7e90a16 0x32d63f28cb38aa6 0x4d43ea84ff0fd2) (w 0x1c8c4ca84e50272 0x149465887da996f 0x1f8c58984c30552 0x172439288e3196e))) (q (q (w 0x1fac27281390266 0x170c05e88369963 0x71c1198214906f 0x8ce2e181f3015a) (w 0x20dc119895d0d5d 0xe743ea84b30b5e 0x17243928cb70b32 0x176465887dd0b86)) (q (w 0x13940f98139026e 0x2e3a119c2370fd6 0xaa42614b8f87de 0x32de09c81331963) (w 0x1f8265cc9ef0425 0x5c44f7828f0c66 0x9dc54f87d502c2 0x7cc3f382330fde)))) (q (q (q (w 0x1c8c4ca8cb48467 0x139409c81350b92 0x2cec0b68a9f0fde 0x1fac0f982330fda) (w 0x18f45f84cb5846e 0x5140ba8cb50fd2 0x1fb43f382571676 0x8420bac7d50466)) (q (w 0x8ce0e387e713de 0x1f9c11981451535 0x1aba119c219038e 0x59411980a50162) (w 0x277a119c1f3043e 0x5140a6818d0966 0x1f6a107c7e7041e 0x1f841fa892d1496))) (q (q (w 0x119c3ef872507ca 0x1fbc55086cd0b92 0x13a421e827515b2 0x17042de87e30fda) (w 0x8dc3f5879704ce 0x1f741078cb9046f 0x1f9c05680890152 0x71c04682330ee6)) (q (w 0x83e0f987e50432 0x68c4fb859f046d 0x1f740bf826f031a 0x20dc0a580b7003e) (w 0x5943f2820f0d5e 0x1f9c10f81c70432 0x8cc3b9817503e6 0x9cc4bf4175811a))))) (q (q (q (q (w 0x83e021817e8347 0x8440a28c290319 0x32a40ba87e713de 0x119c1ee417583e6) (w 0x5d60ba87d48467 0x308a11bc93507b9 0x16b410b46cd9902 0xea41f78c3c926b)) (q (w 0x2a6e19e82f693bf 0x8425f8c70109b9 0x2b8c26e4c298162 0x32d62db8ba495c7) (w 0x18a628486290b9d 0x173a65cc3490595 0x4d46594cbb8c56 0x9246494cb38272))) (q (q (w 0x90c3cb42498b82 0x4dc04680af041a 0x32f60ba87d70266 0x1f543498409186e) (w 0xf3a65fc7dd0fb6 0x16d420589ab9356 0x33063498cbd11d2 0x130a4d5c5bf1355)) (q (w 0xa8c4d587e309ee 0x23a447181390266 0x32f40768693197a 0x10143f049ab8d26) (w 0x1fac2fc84311356 0x32fc47487dd1982 0x4dc09c8599073a 0x26ae27887e4880b)))) (q (q (q (w 0x1e5a366c4f10d99 0x1f5c20282430246 0x14943f4440582ea 0x14243cbc7e31626) (w 0x1f82589c4e50a06 0x2c4c65fc5d30806 0x33062da88e30faa 0x3304661c2250fd5)) (q (w 0x1dcc0ba87d70fba 0x313c3b94405880a 0x33060ba87d7044a 0x1dca633c56718cd) (w 0x1f5c6608cbd044a 0x26c43f54cbd82ea 0x32f63ea84e5197a 0x16d4272862d0b9d))) (q (q (w 0x32f43ed89ab0fd6 0x1f524d5c5d90fde 0x16d431685cf1626 0x32f647185d90fde) (w 0x174660c14702fd 0x5844a486af031a 0x8840fd81f902ca 0x1dcc13b87e7043a)) (q (w 0x5d43eb82250faa 0x32f43f585d90fde 0x1e5a357c7dd080a 0x1b343ed850b0a0a) (w 0x238c4d587d50fca 0x1f742028cbd0fd6 0x1f82202c6af0d26 0x1abe3b98693825a))))))))) (q (q (q (q (q (q (q (q (w 0x5d43eb86cd844a 0x1f9e2da8cbe8f2f 0x26ae3ee87970fd6 0x26ac6558ca70fb5) (w 0x1e5c3f584050dfe 0x16d432185ce880b 0x1f9427787e91357 0x1fac3ee89b10fb6)) (q (w 0x101620284e50f2e 0x1f6a4cbc997196d 0x2c4c28686f1195a 0x19142e749b189ca) (w 0x1f543f089b1194f 0x17c42624cab8b66 0x197c38e86f7041a 0xf0436a86cb0da2))) (q (q (w 0x1f5c09c8133026e 0x10342ea413782ea 0x1f6c3f08645098b 0x1f544d881370552) (w 0x2741cf8cab0fc6 0x1a4c3b981750fae 0x1a4c3b98cc3080a 0x152a09bc1750fae)) (q (w 0x1faa0d7c351035e 0x8ec14744058f2e 0x1f6c65b87e28be3 0x1f6c4cb8c228d27) (w 0x140c28687e50fc6 0x16c43ea85cf09ca 0x18e409b87ed080a 0x101609b87ed080a)))) (q (q (q (w 0x1fb431c8a3d0fc1 0x4de20287dd026e 0x2f3a202c56915c9 0x1b343f5477384ee) (w 0x4de0ba87d7026e 0x1b362ea83f70fc1 0x190c09b87df0a12 0x167c2d08a728f2f)) (q (w 0x1e5e3cb87d48fb7 0x4dc3ef84e51425 0x265e3168a948fd7 0x1f824d8c1370fbe) (w 0x130c3f682a3190a 0x137437f88e31626 0x1f944d887ef0aa6 0x1fac3f385030fc6))) (q (q (w 0x4e409981350faa 0xfc41d487970fd2 0x1a4a099c1370fbe 0x1f7427285030a1a) (w 0x19143f041338266 0x1f762d88ba48d27 0x15443f78abb15c1 0x1f944ca84dd1966)) (q (w 0x1a4c3ea81330de2 0x1f7c09c813509ca 0x4ce3cb87e9026e 0x4dc3ef86930d99) (w 0xdb42b741338266 0x4de2c2858b026b 0x330a015c02b0595 0x1abc0ba87d70266))))) (q (q (q (q (w 0x4e63a18a348267 0x12c20bacc390ef1 0xd4462d44b18532 0x1a4e1a38c9686a3) (w 0x2dfa357c5b11701 0x31240ba46cd8b6a 0x1de61f78c188e87 0x2b4a3cbc40918b9)) (q (w 0x13a456247d589d2 0x1f7e11281748faf 0x2de23f0c5bf1651 0x16f44b247e38b72) (w 0x1f9e1f78c688fcb 0x1cc23f4c5c11925 0x2443284731888e 0x19462738b0c8123))) (q (q (w 0x1c2a3f5c5c316ed 0x2f940ba470b8872 0x1fbe31288ee8fdb 0x2dba29bc5130a6d) (w 0x16f457c48ef866e 0x26c62798aca92cb 0x31a345c46f0d15 0x1faa061c0c3000e)) (q (w 0x10e437940c7875a 0x1fae21c8b5a8de7 0xd02345c3790d15 0x21321a0c3130052) (w 0x2cea539c80700b2 0x3c5be4acb828a 0x2b8663d83c095a7 0x1bfc36c859b15f5)))) (q (q (q (w 0xad609982b495f3 0x16ba31ac5090c69 0x29a456a4afb8966 0x2c4e1a48608961b) (w 0xb5c1d380cb07bd 0x2d6e28485ce9653 0x12bc5b7c2d709b5 0x2d264538b4896ef)) (q (w 0x11e634086e908f1 0x12fa374c2d707bd 0x164c1538b798a4e 0x2dfe05e8b8c96fb) (w 0x2dfc1e982ff079d 0x10e44ed83ba85ff 0x20da5c0c8e9125a 0x13c44514b8d83e6))) (q (q (w 0x3066145861a97cb 0x22645f381a313dd 0xb5c641889297cf 0x2400787209847) (w 0x26e261cc767001a 0x14ac1df83c50556 0x15e2624c1330be6 0x30320dac1b5037a)) (q (w 0xfb46424c0d8b1e 0x297613d8a5c98b7 0x15d42bc81950a6d 0x177c234860e8a6f) (w 0x33c239823698bb 0x11a42378958846f 0x18945834c698266 0x28e60998a388c4b)))))) (q (q (q (q (q (w 0x19222afc1330abd 0x4cc4dc46498266 0x194e09986529373 0xa326c1330c99) (w 0x4cc34340038266 0x1a2609986888d0f 0x1992342c1330d09 0x4cc0c146658266)) (q (w 0x256609989588307 0x162a099c1331055 0x5940be482b86ee 0x140c4514b0780aa) (w 0x256415384be9907 0x325e21284909927 0x57a655c0030d0d 0x1fc01a80030cfa))) (q (q (w 0x87c0b0818c80ff 0x2b8a656c5a70bce 0x2b8e257855309ce 0x1a14659c67b02bd) (w 0x32f62868c1a996f 0x287a65fc3f71265 0x82437f4a1f8a06 0x25e625789789987)) (q (w 0x3c004800d0e35 0x194c18e4cc59132 0x2aa40fb86ee998f 0x12e453f4cc98426) (w 0xf9225cc595041a 0x14e42c54a7f8762 0xd1c5894ccb871e 0x18242f2845c868f)))) (q (q (q (w 0x10145e74b138c0a 0x149426a8784880b 0x13562d585a10a46 0x2f3e0be802102f1) (w 0x1e8a4cfc5a7133d 0x12fa666c09d012e 0x1b9c2204a6f94de 0x54c2684ccf8cce)) (q (w 0x183c1ac857482a7 0x1cdc39188f10ab2 0xb4c1ed4cd18e56 0x5844e34cd388de) (w 0x3356110821d138f 0x1fce11089c70fe5 0x331a4e3c2710c41 0x10240764cd7854a))) (q (q (w 0xc3a66cc2c10166 0x336e16080ed003e 0x337623980cf07b9 0x337e45f81e71005) (w 0xc94266802b099d 0x1a9a015c51f0a36 0x27dc10a85af0112 0xb82353c51f0a42)) (q (w 0x1812670c6c10d3e 0x338e28d85210b7a 0x90c21e85251781 0x33962d886049783) (w 0xfaa66fc4ed19bd 0x176426b4ce78b3e 0x33a6112881e89af 0x146c15f85bf0999))))) (q (q (q (q (w 0x154c4cd4ceb8a3e 0x146c2908ce49337 0x30762d98c1c99cb 0xae2d98a130055) (w 0x25625b8cb7109c1 0x14042624ced8a5a 0x33be316861a898b 0x3392678c63919c9)) (q (w 0x33ce0c588c714b2 0xa34290851d0c35 0x29646744cf5850a 0x146c0c585210c0a) (w 0x16f46744cf7918e 0x33dc31f8cc499f3 0xc94197832b19f2 0x4b444c4cf7918e))) (q (q (w 0x33de67b878b19f3 0x33dc461828919e1 0x8a43444cf1918e 0x2a1c5f1831d032e) (w 0x265420e8b9b0982 0x23f40dd88e311d2 0x266c29287150e26 0x25342bc84af14e2)) (q (w 0x139428183811692 0xc9449385d510c6 0x2104288832f0656 0x25624cdc5d90aa6) (w 0x13040cb8229083a 0x2a1c5f181bb0bea 0x12bc53885251736 0x13bc2ec88410a22)))) (q (q (q (w 0x33ee16b82f699ef 0x193c01582a31112 0xbc428f851b0a06 0xac67b8b488057) (w 0x265447886b70c22 0x1c4c38b88e311d2 0xe044a685790e2a 0xcbc195832509de)) (q (w 0x3312015c5d90aa6 0xac431864f881a 0xcbc19583251336 0x1f2e09087ca8057) (w 0xfd464e8889046e 0x239c4788899081e 0xcac19285c90e46 0xac4618553065e))) (q (q (w 0x118e0948462881f 0x22642828ceb0956 0x119c2928377114e 0x1cdc51a8acf123e) (w 0xc94391872b11e2 0x17642f68553065e 0x14841d485ae9337 0x147e2e181f30a3e)) (q (w 0x337c207899b0b91 0x33d4465802b1186 0x79461c81e7117e 0x200c192832f0656) (w 0x2f42207ccf1039e 0xe0448f87171322 0xac461840f10c6 0xcac0f28c39039e))))))) (q (q (q (q (q (q (w 0x33c42a98325065e 0x232c40181e7117e 0xae459828d19ea 0x231c0c58a5919c5) (w 0x29642ec8abe851b 0x29c07143258476 0xcbe1d48c5a8657 0x11342dd83a917f5)) (q (w 0x1c5e4cc83e4881f 0x86a48fcaa707a5 0x674260499983e6 0x16c44c24197832e) (w 0x50433b8684833b 0x176c21985f4930b 0x2a9e27f88029337 0xf9a61cc03f07cd))) (q (q (w 0xfc1764c5b85da 0x338e2ab895899bf 0x2262675c5d90bed 0xb5c06c4cf18bf6) (w 0x218c4448cf58552 0x139c44c840d07ee 0x229c43b809d1166 0x173c40f85b30b6a)) (q (w 0x22fc678878b139a 0x146c28e802b0b0a 0x191444c4cf18baa 0x5fa678ccf119ef) (w 0xc33e4cfd8276 0x14244014cff9936 0x135a680ccf1117e 0x2eac3084d0384ce)))) (q (q (q (w 0x3625d5c5530bb2 0x25c67a4d058552 0x11343d7888910ee 0x180c12e881f1466) (w 0x231c67985b119ca 0x22cc272851b0a42 0x14344318503114e 0x33e43c5889919e2)) (q (w 0x148413b8cee99cb 0x28f444c4cf38a3a 0xdf4114895899eb 0x17d420e81bb1686) (w 0x135c2bb8575150e 0x1cf45628be3146a 0x1bdc4ca88f10e2a 0xaa425f86f111c6))) (q (q (w 0x154c2ec8cf510ee 0x33942928cf31196 0x14344538863095e 0x139442085110a06) (w 0x200c68088b319e2 0x2754376451199ee 0x26d451a48418bea 0x164c3808b6e936b)) (q (w 0x154c51a89b50e92 0xa346744b4385ae 0x339615483c0851b 0x192e28e85210c95) (w 0x21dc1548aa7114d 0xbf416b88890a3e 0x172439686bb05f6 0x230c1bb858509ca))))) (q (q (q (q (w 0xe543b3804f0a22 0x14742c3838f10c6 0x33a445f802b0a36 0x230c3c588b31132) (w 0x10c67e402b8a22 0x226228dc2fd0986 0xae01588bf0c8e 0x1d9e154843316c9)) (q (w 0xb5c1d2846907b5 0x22fe16f87d490c7 0x2a9e4ac823f199d 0x2d962ed841d0be9) (w 0x33a606580d10ca5 0x33c62ee823d0bed 0xa32679c4ed1165 0x1e2c28888c30c7e))) (q (q (w 0x230a146c8c71132 0x231e015851119e6 0x192a679c5d91469 0x22cc67988cb0c66) (w 0x231c2e4872311e2 0x230c015828d1132 0xaa44d8464b8a22 0xcdc2ba48b3895e)) (q (w 0x1c94474852b0bea 0x1eba67ac72b0e6e 0x62e0c58255064a 0x17d421e81290f5d) (w 0x1a9c2e088a70a4a 0x147c4ae88770316 0xa342ec802b03e6 0x1484350402b9006)))) (q (q (q (w 0x11cc3e5418b8a3a 0x192c233818b1196 0x1c94474802a851b 0x231c112881f0b92) (w 0x119c3c5818b1196 0xae28888c30c96 0x2264015828d1111 0x62e1cf8b808057)) (q (w 0x1382146c0b91421 0x4b4015432582ba 0x163426e402b9132 0x14762a98a350a23) (w 0x147e0dd81bf09b9 0x30da290c0b301c5 0xaa4494464b87fa 0x1a9e17683ea8d43))) (q (q (w 0x18923c5c3f31435 0xb7c1ef4625890e 0x15ea3d7cce90ca6 0x24c23e5c7eb0a56) (w 0x11bc1ed87eb86be 0x207e56c87b69007 0x30243bc22b03e1 0x222659c8b3b004e)) (q (w 0x1e9c3db863313a1 0x7cc108825504a6 0x323c10848998056 0x130c04680990276) (w 0x24b414982990782 0x18fc4b2429991c6 0x17742fb48a784ae 0x45c09487c49187)))))) (q (q (q (q (q (w 0x1edc59587b0918f 0x5417a82b49197 0x205c3128826802b 0x7c217ac7bb104a) (w 0x62c18e41f18006 0x1896234846f0bb2 0x24a615582d3198d 0x284628e8acd12dd)) (q (w 0x872561c02b1585 0x303a5a7c5d7169e 0x303e015821d04de 0x27c21a843b198d) (w 0xd5c1af8574986f 0x144c4e488c4991f 0x2c462f08b1099ef 0x183c43b835f0d05))) (q (q (w 0x21de59f85911402 0x184e2f082290c25 0xb4c16b86830961 0x9c601582709403) (w 0x2cfe21c84330d81 0x228440b8919113d 0x207e40f879a9233 0x33e644b84530f59)) (q (w 0xb6615282d91251 0x25a2494c277161d 0x18fc4504b0f8b4e 0x2c3c3104cfd8c4e) (w 0x340613b861c961f 0x341e44f8b3b102d 0x342641385e31a01 0x30da685c5a30999)))) (q (q (q (w 0x189c6844c378126 0x15140ab4d09904e 0x636015818c82af 0x93a34bc02b0d2d) (w 0xac4dd424f8056 0x27be01589ee9377 0x712125c02b0495 0xac57241c58056)) (q (w 0x946015825095cb 0x762004c02b0011 0xac00641d98056 0x3e015800e801b) (w 0x2e0a5b3c02b16cd 0xac5ac4b838056 0x274601589d096b3 0x2522117c02b045d))) (q (q (w 0xac64f49498056 0x2b4e0158ad2993f 0x271a66ac02b19a9 0xac20249c78056) (w 0x1fce01587f2880b 0x842015c02b1959 0x4843b84cad93de 0x226a686c9170f06)) (q (w 0x4b43d34d0f9656 0x27c43d34d118246 0x344e004871e93e3 0x29b65138a6d0bf9) (w 0x343e40b8d0f1141 0x1e0c68ac1230f4d 0x12de2f784b69a2f 0x2092123c665048d))))) (q (q (q (q (w 0x30dc1e04d099a12 0xabc3d7831c986f 0xefc1dd8b25011e 0x22d268cc39f1746) (w 0xd7406b4d1b9656 0xefc1dd82af08f2 0x1c8c496829911ce 0x35e1cf85c90e4a)) (q (w 0x7c433e818102bd 0x241c26e82df0006 0x22fc0f84299895e 0xa642b28181037a) (w 0xefc04087af0e22 0x24b42cc89951746 0x12bc1cf87250e46 0x265414c871c8303))) (q (q (w 0x239c0c041f1895e 0x6060fe85c90e46 0x187c3198a19113d 0x2040f88551160a) (w 0x23a42cc8ba3077e 0xe7c3928723125a 0x7f40c085c9095e 0x346c50c88b88103)) (q (w 0x2042e4872511d2 0x35c18c831b0842 0x4843e9408188ce 0x20668680811142) (w 0x514129859b13b9 0x35e0f989d11a02 0x35a041c0e70105 0x60639380d78c66)))) (q (q (q (w 0x1e0a0f8c8e914d9 0xd242a741818302 0x142c2c583111346 0x346214cc1e7071e) (w 0x1c94391892d11ce 0x60406b85c9112a 0x154453b40d78e4e 0x11c423380d68303)) (q (w 0xf7a06bc08108d6 0x21ac473829905a2 0xefc021804f0d96 0x4bc04c8a070eda) (w 0x234432381291196 0x226214cc793073e 0x23404c8a270276 0x14942e489930e4a))) (q (q (w 0x235c45080cf0532 0x119c04080d70f26 0x1e4a040c727096a 0xa6641380d7844a) (w 0x1dbc37f892d15d1 0x1e1c0ae8129158a 0x187c2d38551153e 0x1ddc31982771a02)) (q (w 0xc661cf87910f06 0x274c18dc129102d 0x5745624421813a 0xc6421089928acb) (w 0x20623380810532 0x14942e481f10e49 0x7f40968d0e83e3 0x227a0f8c08d03e2)))))))) (q (q (q (q (q (q (q (w 0x264c0f88299825a 0xc660508ac883e3 0x1ba23e9c9871a22 0x1f4c14c48999222) (w 0x206040846703e2 0x1ec20f8c12d1141 0x1e3461a809904aa 0x17f23e9c08d1152)) (q (w 0x170411d821709aa 0x13563c28c35029a 0x1e4461a8099166d 0x4843ca48bf915a) (w 0x1e9a465c8c70f4e 0x232a488c89318a6 0x24424e8cd0d0132 0x244604687830132))) (q (q (w 0x2cb40dc85dd048d 0x1f2c0c585fd0aea 0xb643568739066a 0x33c04c808f07be) (w 0x2c94151801909aa 0x23a447387370776 0x1c94391872b125a 0x7f4393839f0b92)) (q (w 0x94c5b34019811a 0x91e3c281b9986a 0x91c04c81b90f51 0x11ac00c87d30252) (w 0x23423389d108e2 0x1eda00cc7271222 0x22bc04c8c3504aa 0x22fa0dcc08d0f26)))) (q (q (q (w 0x20404681b90032 0x5844f740198e4e 0x6600c89928373 0x284123c1290edd) (w 0x135600c87830eee 0x1776007800d1a25 0x6600c842109a9 0x13fc0a4853d099d)) (q (w 0x6600c89928843 0xeec47482a30eb1 0x8ec2e489a10e4a 0x5342e08c350b3a) (w 0x4b41cf8893113e 0x28468844d5811a 0x1c9c26a89870b3b 0x134200cc0810032))) (q (q (w 0x20627f81490a7a 0x264a018c03105f5 0x169c30e40198032 0x11e2140c2811256) (w 0x9c45764479966a 0x1ab6233892889ab 0x4a43db40198032 0x22844c987930132)) (q (w 0x53459d47398032 0x2400786bc8eb3 0x1f4e19e85748f97 0x6639c801903e1) (w 0x205a01ac0351935 0x130a39cc783013a 0x58c0bd48bf895e 0x9f613e82209223))))) (q (q (q (q (w 0x24ae3c6809d1041 0x274c3b780a10eed 0x206404e878493a3 0x29b62a8861e93a7) (w 0x30ca534ca6916ed 0x14942634a778a16 0x2c9613887f295db 0x1e6a596cc810fad)) (q (w 0x2b6400c843d0636 0x2cd62338ad91a12 0x2cd459bc2250f05 0x6421e87a70246) (w 0x75c0ef818c9747 0x2e8c356889e83af 0x2e8e2d38d008d5b 0x1ab412382251669))) (q (q (w 0x894494879098a7 0x642338c53087a 0x4b43564b35966a 0x5344ee46ad966a) (w 0x4a44504b358b82 0x1ab400c843d0f6e 0x326e0a28c0e98a7 0xac3f24d098422)) (q (w 0x10c44138acb1142 0x202c00c822511ae 0x7c4356879318a6 0x33c54c40198d5a) (w 0xa3c0ee87f28d5b 0x96c3f94c5384ee 0xdd424747f398a6 0xc6a504caf71412)))) (q (q (q (w 0x2b644e84d0f95b2 0xbd2689cd0f1326 0x2b6421e8777019e 0x344c54c8d0f103e) (w 0x2b644c342f58032 0x2dc37742f585ea 0x108a40fc76f0152 0x7cc4ae4d0f8bb6)) (q (w 0xe3c28585889a27 0x172454983da9a33 0xb4c16c8c369527 0xbd2169c435073e) (w 0x142c1cd4c37966e 0x20a68dc313061e 0x96c147408383de 0x344418c889f0c4e))) (q (q (w 0x1fec13b8b2503ba 0xd4a18cc2f5186e 0xb5c64e877d057a 0x1274242847d092e) (w 0x1bbc3c381ad0356 0x7ec0b2828f1a02 0x87411081dd0b4e 0x8943198277164a)) (q (w 0x33c582821c8357 0xc640d58726893b 0x641cf8a9305ea 0x1f2a0d5c319025a) (w 0x9bc0c642f5801a 0x33c58282188633 0x8943c988271532 0x660d580190f26)))))) (q (q (q (q (q (w 0x6409681ab1141 0x6ae1588cc68033 0x1eac0f982551a11 0xe7c14a86250f5e) (w 0x23c046872311ce 0x1c9c6868a2f0136 0x11cc2e48725125a 0x33a4312408f8032)) (q (w 0x1fb46468b188c4b 0x26c04783df0c4a 0x11cc393839f1a1a 0x1c8c47387250bda) (w 0x23e04680190b92 0x8440a281f3181d 0x2b2423988ca8c4b 0x1eea047c019011e))) (q (q (w 0x2a4e40b87cb8242 0x23e00c8473011e 0x2662564cb39113d 0x189452c827302c2) (w 0x142c64a8d189333 0x2b2c6074a5983ce 0x24164828b1983e6 0x1c9c00c8473011e)) (q (w 0x23e00c84731526 0x64502ca051541 0x2a4c04689989527 0x12c24ccc727011e) (w 0x8ac25b871d09b2 0x23c430786131186 0x1364670422b8bb2 0x34c43b82d90e3a)))) (q (q (q (w 0x1a940df803704da 0x183c1af82930d06 0xe7c47383db11e2 0xa4c1af86830456) (w 0x23c41e083db0c1e 0x10cc49688e911ce 0x2a6439287230872 0x176455085c91326)) (q (w 0x1c9a115c019073e 0x23c4cc822b120a 0x16f412b8a8c896f 0x10c42918a168d4b) (w 0x1e1c3f28605095e 0x2cd409d87850056 0x95c31f8b3b1596 0x1ab43c187910b7a))) (q (q (w 0x8ac393839f096e 0x1e12015c08f1332 0x4a44e841ab8356 0x48455987ba896f) (w 0x6401588170eee 0x1ab6500871c8057 0x924282894902fd 0x28145644877829a)) (q (w 0x9cc18c4905825a 0x227c565896b0633 0x294058822b0e36 0x640968905011a) (w 0x23e047802b0e4e 0x8ae0b1805502ed 0x261a482c52314dd 0x335a015c02b011e))))) (q (q (q (q (w 0x156c308408f8556 0x176421986ac9333 0x245a356c295073e 0x281600c8a0188e6) (w 0xa4c16c81ef0d59 0x89437741ef8552 0x1ab62ad857685b3 0x11cc09082250ee1)) (q (w 0x2cdc0158019140a 0x1e0a502c02b140a 0x193459f4a178242 0xf041dd80950146) (w 0xb8426c8c7c951b 0x10cc59f81ef0d3e 0x2a342ec818b04ce 0xdc478893106be))) (q (q (w 0x1f7c49688e707b6 0x28c655418b873e 0xefc6518613012a 0xdc0df818b1522) (w 0x239c47883db1262 0x1c94391892d11d2 0x2a842e487df1532 0xac00c839f0bb2)) (q (w 0x4a43d54095940a 0x7be0508d148317 0x1724392892d0782 0xb86096802b073e) (w 0x1c9449684b70781 0xac0fe839f0b92 0x7f425b44d985c2 0xb8426c8b368c27)))) (q (q (q (w 0x16e468542e18056 0x13665de84ff0a72 0xb4c09980d31a19 0x334c16b818b086a) (w 0xdc19d82930556 0x1dba099c39f07b6 0x2a6409488cb019e 0x14e416e81aa85a7)) (q (w 0x1dc4619878701a6 0x285c31f81e70a16 0xa4c3c8878d0efa 0xe7c1ed8225006e) (w 0x9b406787868357 0x6542f081830d46 0x15e43078615036e 0x33841ab835f191e))) (q (q (w 0xb4c21a81ab1422 0x1cdc1ed80370266 0x24b4473899511e2 0x2a6439287230e56) (w 0xac00c839f0b92 0xcec1498095140a 0x1e1a099c12d05c2 0x5e20c1c15d0fae)) (q (w 0x22520cacbcf02b6 0x239c1ed813305ae 0x28141cf85c90e46 0x6de09187aa8357) (w 0x26944a9801302b5 0xc742b78ae50ca6 0x5f416e838502c2 0x1940bf88950622))))))) (q (q (q (q (q (q (w 0x216c06981e70a16 0x227c48b889b0c7a 0x7f43068d11086a 0xcec14982a30862) (w 0x225201bc03705a2 0xf6c0d580371422 0x1c8c473899511e2 0x641cf85c91532)) (q (w 0xb8404a8a050056 0x18f414740378266 0x2b9444d81ab83ce 0x9d444a897f1422) (w 0x1e0c44f80cf0f8a 0x237c4788995012a 0xdc2e4872311ce 0x6600c8a050266))) (q (q (w 0xde01581ef1325 0xda04ac3850add 0x1e0a01bc019025a 0x6411289930c26) (w 0x6639380370056 0x22c2015c33705ed 0x145c28a815d09ba 0x17243918995043e)) (q (w 0x1c942cc81eb0032 0x145c1cf85190b92 0x90c53e40198032 0x174a01bcae9087a) (w 0x1e3a099c50d081a 0x249a0f7c7b30132 0x16cc65d426d881a 0xd4401642d38a06)))) (q (q (q (w 0xaf418742e189a2 0x51465643518712 0x2340f98c0f038e 0x7cc38c8c0e8bc3) (w 0x1c6623988c68d47 0x178418d898713a1 0x1f7e4ae884c8bc3 0x86a4c9c64116b5)) (q (w 0x51418c4a058632 0x189405487de942f 0x7cc00c825511b6 0x93c50b8af48c4b) (w 0x93e3128219038e 0x27bc312c31912fd 0x23c457947df84a6 0x99c13a86cb0f9e))) (q (q (w 0xe7c47f8219146e 0x277250bcad911aa 0x1ecc3ef8a171936 0x2bd250bc1f30032) (w 0x285c3ef8c0f028a 0x93e2f081f3049e 0x2a1250bc4af14dd 0x161253ec819161a)) (q (w 0x14244f1c28f13c6 0x17e4410823b03ce 0x1cfc29189e10a4a 0x1b2c4c189e911e2) (w 0x206421e8a370bb2 0x20624f0c5b3129e 0x173c41085030a4a 0x27a440b86451326))))) (q (q (q (q (w 0x2a161cf843d0bb2 0x27644088a690781 0x20bc281850d1032 0x209431c86350b9e) (w 0x208c1cf881b150a 0x208c1cf89e10032 0x2e9c53e49e18032 0x140c286881b1022)) (q (w 0x9dc3168c070b9e 0xc6c3cd89e1104e 0x642f0824f1046 0xc461778310849f) (w 0x161a18dc14913fd 0x226437645e18ad6 0x18ec5de4899873e 0x2ad44ff818c8c77))) (q (q (w 0x5fc0e182510fd2 0x29cc48841c382f6 0x7dc014829b031a 0x2ad410984d313fe) (w 0x14140a687e90422 0x1fa64f68a1884a3 0x244602e80550d8d 0x160a0e1c14d0385)) (q (w 0xb5c5bb82f70aa2 0x1ab659186ac8b07 0x32e24f0c1910aed 0x27b626984cf0052) (w 0x8440fa81450319 0x16dc09941f5842a 0x29a62958cec93ff 0x38a53eca810775)))) (q (q (q (w 0x2d041dd43418682 0x72e0e5822e9503 0x226c117c4110ba1 0x10446314a8596b6) (w 0x2a4e2088adc951b 0x29f254cc5031399 0xaa425785830a46 0x1b4435c86cb132a)) (q (w 0x1342559c39f0dda 0x1172564c53b0576 0x2ad44f64add884a 0x143420b49ed986a) (w 0x29f61548a7c956b 0x280a586c413124d 0x15a434b4a03809e 0x2b825a0c24b04b2))) (q (q (w 0x1ba43a286d9125a 0x1d1625782a9073e 0x16641e082050985 0xbba102c92d11c6) (w 0x130e189831706d2 0x3052570c2d70ca1 0x1ea25d3c46f05ba 0x7f405089d3024a)) (q (w 0x53c16184d0824b 0x143442f49d38a0a 0x30de09d8bac980f 0x227263eca6b0539) (w 0x328e00c8c9b825a 0x14340328bdb0681 0x26d442d890b05a2 0x4643e284731686)))))) (q (q (q (q (q (w 0x228444d85d9112a 0x328c322862d0c86 0x6406a839f076a 0x154c16b8c2e8683) (w 0x9ac2ac8958936b 0x2874579860f1622 0x10e421988e90e9a 0x237c52b86d90dbe)) (q (w 0x15662ec809d08e6 0x298a307c5250f71 0x33c2ac4bdb8486 0x30be09487b28ab3) (w 0x1e3c31988d517b6 0x328e1278019073e 0x328a655cd030441 0x15644654ca38c8a))) (q (q (w 0x228444d855997b6 0x20d43c1862d0c86 0xe7c1a08ca3113a 0x234a1a0c24f0032) (w 0xd0600c83411202 0x2842506c2871419 0x1b7436f87030e9a 0x22642f784be9947)) (q (w 0x238c25782a90e8a 0x32e61cf86e90db2 0x1e3a140c4870501 0x335e00c8cd39936) (w 0x162a670c43d185d 0x11c452b4ced8716 0x194c03780eb063a 0x11402580fd01f6)))) (q (q (q (w 0x1b5450386710106 0x1da4574843d0486 0x33c094812f0f66 0x212c1cf81210f9e) (w 0x335c04e801911a6 0x11c600c889d049e 0x12bc2c185230f71 0x281e28186948b07)) (q (w 0x320c45a82a90c1d 0x4b43c3460f980e 0x14245594d03912a 0x10f45e0878d1567) (w 0x4b409489d10ede 0x342615484af03fa 0x10f45e08ab31135 0x34243c18d110142))) (q (q (w 0x1df2559c4af0552 0x249c42d8d09825a 0x2acc6814d0b9216 0xd0412780191a16) (w 0x142445a4ab388e2 0x20ae291882a9a17 0x2c3442f451b8a36 0xc2c4d24d1d8f0e)) (q (w 0x300234bc5890d2e 0x2a7c6808abb02c2 0x173c600c5a10b36 0xdc25c851a9a3f) (w 0x1b5432f843d0486 0xf0436886f70d72 0xe7c2ec818b0552 0x175420b81e7013a))))) (q (q (q (q (w 0xbc41da83d70a12 0x309468044b981aa 0x239c45d851b893a 0xe7c15483c10d96) (w 0x264c2d0859b013a 0xf5c28485d5082e 0x12e406a82f1076a 0x1b2c4ca85090b06)) (q (w 0xaa41e086d10d72 0x62a25cc09d073e 0x183c292858d006e 0x2741cf8895116a) (w 0x93c1a08ab30972 0x2bac3e6458388e2 0x1ee4067815d0a4a 0x26542578cb915aa))) (q (q (w 0xe7c15483c10d96 0x2f6c45d460f813a 0xe7c2e78c010316 0xed41eb85d5082e) (w 0x12e4307858301aa 0x2acc238834105e2 0xe1c2b744b9849e 0x16142c588eb0b07)) (q (w 0x176401b85230c1f 0x146c4354c258c1a 0x173c2cd85a1184a 0x1e8457486cb11ce) (w 0x79c1cf885b0252 0x1c1c06e451b8a12 0x10c0ae80cf158a 0x1e9c0bf8179118e)))) (q (q (q (w 0x148c2a780370352 0x15bc18f83850b16 0x12d41cf860d0bb2 0x22542a881e7013a) (w 0x1c1c4b488a08e0f 0x1a5c2e785a111d6 0x12d40f385090baa 0x11c41a0851b04da)) (q (w 0x146e25c824f1566 0x3004680849b178d 0x2f6c01b886b0bae 0x1b4c1cf81290f42) (w 0x11c41a0824f10b6 0x146c25c8ab3096a 0x20d41cf85588973 0x300445045599136))) (q (q (w 0x143413685cf0ab2 0x11c41a0851b0972 0x2f1a25cc24f1566 0x4b43c2451b9802) (w 0x12e450385599126 0x1ea234bc34108e2 0x224c1cf812917b6 0x12e42388341140e)) (q (w 0x2172383c24f0d2e 0x2e8a559c89304da 0x1ba41ed849d08ce 0x1b2c47388a305ae) (w 0x22bc09487a915d2 0x1276503839f1126 0x1c1c24e8a071565 0x12e42388341049e)))))))))) (q (q (q (q (w 0x146c457449d8d2e 0x12e62ea85090a06 0x146e24e82990f21 0x21a445c8a2b1205) (w 0x1a5e36588e704da 0x1c1e1e08a0715e1 0xd041cf826d0d2e 0x146c04e849d08e2)) (q (w 0x146e24e889f049e 0x22e4257820915f1 0xb4c65788ad15e2 0x227c5868869073e) (w 0x240c06786e88413 0x9b4434839f1172 0x2bc41e086cb11ce 0x1e4404e839f04da))) (q (q (w 0x146c46b8a070412 0x93c24e834108e2 0x331a104c49d113e 0x2272169c2df05ba) (w 0x6410483418c7e 0xb5c65183da88e3 0x26544788a10893b 0x11cc49488d48a37)) (q (w 0xa2453b469788ce 0x148c2948609119a 0x4f410685950982 0x9a413580f70d0e) (w 0xc7403b8113021e 0x13c329800310ce 0x238c06e80450096 0x19bc339865f0106)))) (q (q (q (w 0x10ec21a86e10db2 0x212c1cf8a5711be 0x4a43d9824f013a 0x33c238812f0ed2) (w 0x4843e7869719ae 0x1fca03bc0190412 0x11c403b88d504ee 0xad203bc2090032)) (q (w 0xf04022804b009e 0x19bc041892d01ba 0x237c21d86e10db2 0x33c04e839f14ae) (w 0x212c1278077008b 0x1da409487b319ae 0x4843e78697025e 0x1a5c65280190412))) (q (q (w 0x82409087cf019e 0x641278cd7013a 0xa3a025c019113a 0x79c29f80778632) (w 0x43e031817e81ef 0x44e02586390411 0x16c431a8a850f19 0x1e1c5dd88948413)) (q (w 0x11c628685ce856b 0x18d444d813310c9 0x242c2e845958b62 0x240e60385ce8fe7) (w 0x175c49688e31501 0xe7c37487450db2 0x3a2c4af0552 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1823994134176776196),(4,119860593524869),(6,119860593524871),(7,119860593524883),(8,702641815212294172),(10,247610980067397176060280905734),(12,66527433515093),(18,792726454290980997),(21,99135754550044025355288644),(24,99135754491495030974504967),(26,108209708009455645025157143),(27,37783433354946641343717405),(34,16617256709241450612849343551823355921),(37,9150346227178059522133),(59,140750106263724),(63,59485062437019034296715756260219330564),(64,1085493417432424617),(65,1072080858955935917306779172883),(66,102265185853589),(71,2150158272886700121074969509773318),(72,124824616379946375282081811),(74,9372031488360315429038),(97,954862087519273109),(99,8412688192242479177875),(107,1143997876692525109),(108,257517825444211009154460098580),(118,990910679573102740),(123,9445872508952072650921),(127,633901773527669425848832401556),(133,703178657696796512912113115156),(135,8560194570494699405457),(136,708130115659372115451963482134),(137,9482387620504831451221),(146,8412728662508999974933),(153,1121530462734983337),(154,139654017458350),(155,77380624486822979772481710),(156,13245334269153927553118),(160,1315079681447600132),(161,1315106069726666756),(169,8707908163811694452869),(171,76473302878739515617616004),(175,161631296610310),(186,548888),(192,13208945208903181590626),(193,108205022752643601323040792),(196,1135011022027219100),(197,15100330012),(198,12483674284),(202,70126110063690805182537894),(203,13134550210374361653293),(206,140204713124072),(209,1433769),(213,1139543209628106921),(215,131957302001805),(218,13577312602188096593959),(219,10268491804),(220,103915996913831),(224,124825649438156246720233486),(225,9335097462316812542088),(226,105015844151461),(227,1482927),(229,77380587633871627516346559),(235,132503634845865),(236,12483698833),(240,138003206561990),(247,9150287705672744869909),(248,17046904958),(250,9002857884217687482516),(258,8458066893528130193255825274339381),(260,9445872513345555136536),(263,1044931881915940873),(264,103366241058964),(268,1556661),(277,6494042136800291659911),(278,130870721258093759498174490),(279,1153058410180911257),(281,1540353673946349590),(283,115465033918161135172050969),(284,1126004373065261210),(291,123705258901528),(292,125906632220841),(293,12685000861),(295,761165517469425716),(296,5132063721736282676480034515263608),(303,54708505568571483967103049),(306,1153061708312854694),(310,1153058408905646249),(312,17114325164),(318,11745411231),(320,140754602959007),(326,8449599696438547423365),(328,80273342496835),(332,16912687228),(333,108311694327940),(334,109411205955716),(335,116008275722372),(336,124804368744580),(345,14315051745353585434628),(346,139104931856408),(347,11953940565911115702276),(356,1026937276964864197),(357,954875284611965060),(358,1026932878649892996),(359,1026937276964839556),(361,2150190460839210870385628521054212),(364,5608467797629438206005),(368,5111761501465224958596606862622853),(369,12027736550504854511622),(374,113263121064070),(375,117661570228358),(378,119860593524904),(383,604181237950603220591672991878),(392,574468863434539216914525257862),(396,1564844),(397,9335097462319832473769),(398,15053020595190753755202),(400,112709740839044),(402,13208620918393929523270),(403,113809252466820),(405,972894627769245832),(406,120406322233476),(407,1139534415213011140),(408,136901815607429),(416,141304224743544),(419,1153060606586691772),(424,68010047270111171421732997),(432,68629144009654251201440942259461283910),(434,1153054008510218409),(435,128452427041132916653998094),(478,28413151353713249686683668),(481,63140865368410444705342629295335899156),(486,9445881522748330311893),(490,12544348967910376710164),(514,1148557009375183037),(519,9335065929974877429893),(528,9003096601389706879145),(529,126035018123768025208995866),(531,9003029042996780351666),(556,140204712829085),(559,1135030266232471708),(561,9298172444576438714572),(562,136905372795096),(568,1153058410180714665),(572,3992004910464290265114664481961371185216765982),(590,314470925970277392874654548041),(591,9335178535359395651772),(600,222108194734179),(601,1868003),(603,1013408882406105109),(604,9445854480805103911012),(609,70125667494969168989585542),(610,1153058409174278345),(616,1062977070777794724),(618,1153061708514443436),(619,14093884498193834369086),(620,77380587593330983257538729),(625,13208620918393862373446),(648,13208422760010325221414),(653,15237582624166152822878),(654,945894393560867997995703713830),(655,13208337187768711503919),(656,972894627769155717),(665,13429734148748914294828),(666,307042983687519092713074475045),(667,500916249433740747871160036878566971506754),(677,1080994217999302828),(678,1135039063399170220),(679,1135037413527748780),(684,15301640216),(687,314470321470415540720478142508),(689,15053047628335000698926),(690,13208620918393929523301),(694,131957436039342),(695,139654017433774),(705,9372031488361389236398),(714,1139547606264709192),(716,1878068121400131634),(718,84118344212501),(750,981897982156111924),(752,77380144848943670346776751),(760,140750240481341),(765,136904768757913),(772,1153060608667254972),(773,9408812373322977894601),(775,633902075796053850299458535600),(777,1013393484746760213),(780,9445881521099331322062),(785,140204713124056),(786,11745460393),(788,1148554810553671849),(794,139104932995241),(797,9335178533710396661980),(804,1751936540138848260),(805,968384432145899668),(806,1787965337157812228),(807,9187460452736961183945),(808,13208440776058035019846),(809,1842008532686258180),(810,945855437886095507),(811,1878051627853185044),(812,11400650838089163833364),(813,24764162152),(814,140750106255527),(815,3547445),(816,31133234447846165530722324),(817,9924825742699498405954),(818,1751958533056086060),(819,14352044320389790793794),(823,3547417),(824,3547421),(825,3547423),(827,3252517),(829,3252519),(831,3350823),(832,14499618272979467206722),(833,14942340130748496445506),(834,1783483730447679532),(835,1819512527466643500),(836,1842030525603495980),(837,15237582624165011775561),(839,124826092304153396034289690),(840,3137845),(841,125359158239381),(842,140754200363237),(843,9335169459981694722079),(844,1026930671908069381),(846,3350841),(847,3252551),(848,107598235323379625314820132),(849,16376045716),(850,1153060607593193620),(851,8191322758109472555142),(852,2990405),(853,1458351),(854,945897415875457571913424764975),(855,1148557009912430780),(856,80273342496875),(859,3449161),(860,3481929),(861,3514697),(862,92368775725188),(863,1026900988382969956),(864,14610298737421724516418),(865,900800198816596040),(866,954843394345042004),(867,1134987379439861884),(868,1143994578694602878),(870,1121517267924459668),(871,3449173),(873,8855464086055177527368),(875,2924887),(877,3137879),(879,3514711),(881,1080944183911415920),(882,963850593599782998),(884,12618036865013211799574),(885,80273342496870),(886,12544240884268099321929),(887,684627416702812184),(889,15385147564608570695757),(890,3449189),(891,3481957),(894,3121511),(896,3449191),(897,3481959),(899,56497382741714502237601805769800040468),(900,122060220833993),(901,1878069770868924493),(903,14462814868921438027822),(907,122060287959206),(908,86320186384471),(909,123155101302916),(910,1860053722890649650),(911,810728206269186100),(912,657604719426961424),(915,168),(916,9335065929974743187604),(920,77380587593325485431103688),(921,4464575988282216226838),(923,3481969),(924,1008905282778734613),(929,186922681524277),(930,348491185511573150503721612688212648960022),(938,134152565792805),(940,139103590326441),(947,12544348975607361216585),(953,17114833134),(956,1031445275377049801),(957,1117012568181407864),(965,122060220833945),(971,1031441426146336915),(972,102763306808172203745714201),(975,77380587633871627382128813),(983,8296352310013454361379438493581316),(988,267426484283635822124312592404),(991,711649014467035166),(997,123707138146334),(1001,111225344864159681416372293),(1002,13208413748962578186278),(1003,13208413752811003355174),(1004,633901773896676373164203933900),(1005,134704671678632),(1006,1153060609539629209),(1007,12685058217),(1008,8449622216635707965641),(1009,9445872508951535780027),(1010,1139548159779504309),(1011,8892362086054467592393),(1012,7708197100478707265419444872773700),(1013,14093884498192559104071),(1014,66527970369603),(1015,631425893449098665299034153170),(1017,9445854496194977923096),(1025,115465033918169381509677135),(1031,900818887359651892),(1039,6678405983748827086872),(1045,9445818460804647592017),(1047,1080962875139153972),(1049,9371972920119111884869),(1051,959366238378991749),(1053,109959283810405),(1055,8412670170691841892436),(1056,309521886043794948981476966473),(1057,8855464092651978825812),(1058,131949516365925),(1060,116009819324548),(1062,1116972980930379896),(1064,77380144799411771899838671),(1066,348491185633614272747359012979740235178194),(1073,12618144960200965808201),(1083,1031434827734524040),(1092,9335007363934308204690),(1100,31133566511758590756855830),(1107,9335079445721897148584),(1113,37783396483986388941447241),(1119,13134550211474074664996),(1121,1711436585125773371),(1123,1286174),(1125,245788),(1132,12618036868861838114889),(1133,846776247090651269),(1134,1720444885033271358),(1135,1540282755446382614),(1136,114860497212369227316109380),(1137,3416421),(1138,279807698323500494243930701892),(1139,3383639),(1140,3416445),(1141,16040476847),(1142,77380661294731738014687439),(1143,37783433336941040001228877),(1144,3383679),(1145,3137917),(1146,38388006882168002063015965),(1147,5030428809146035444571228785328188),(1148,123709488226505),(1149,7969952822025367494789),(1150,314474553079800153585719410768),(1151,134702322122872),(1152,17249017980),(1153,9445854496198266503240),(1154,586815014419263926450411569160),(1155,13208364209916567396422),(1156,136903761535048),(1157,119305065267224),(1158,3137913),(1159,1148557009576755388),(1160,9297920205609078169724),(1161,16643981342),(1162,12950091770787864870978),(1163,1253406),(1164,1008927271266779188),(1165,1544781406935744532),(1166,119307279958088),(1167,59155595265130047685563758155202838564),(1168,119307279974472),(1169,1540285504695230534),(1170,31133566520765789206003734),(1171,1153058408301666473),(1172,17114833118),(1173,8855247886883912065045),(1174,3416405),(1175,73753182891143743537709225),(1176,1720444885033402462),(1177,139104932864216),(1178,1098994319703179412),(1179,968384434159108228),(1180,73752777004220180550230217),(1181,1720444885033402430),(1182,9445881522748867313852),(1183,999917878962102407),(1184,1026943868463816807),(1185,309521886228302928163606331430),(1186,136905372737737),(1187,99136086627470547662479430),(1188,12483698857),(1189,8117540287063462060180),(1190,314474553079809160784370073648),(1191,136905640345652),(1192,1121530462131003561),(1193,9445872508951536042172),(1194,1153060608666992819),(1195,139104663568468),(1196,262470492037476332793191841836),(1197,139104663568436),(1198,11946762375),(1199,1103491867922202676),(1200,1098995419684708499),(1201,1458239),(1202,77380587534779238151790760),(1203,1153060609606779061),(1204,2089138),(1205,12752068743),(1206,1556627),(1207,14093884491596093440062),(1208,9335025395928627650708),(1209,267426484283635822124312633364),(1210,7969952822025031950489),(1211,2924885),(1212,257522661737839327822798422036),(1213,972895731106521223),(1214,8855464059666629992472),(1215,12752117929),(1216,38388006967746293205270608),(1217,3514709),(1218,32038674276312695781498884),(1219,12080848948),(1220,14228332628),(1221,14362550358),(1222,1085495064887853192),(1223,1153060607593250925),(1224,3449209),(1225,1121530463808921769),(1226,3383655),(1227,140204444410069),(1228,14093884496544566591535),(1229,1711436585126027349),(1230,8892402627797768077488),(1231,1153060608667254963),(1232,22885113960),(1233,1044934630963486856),(1234,77380144857947019029061768),(1235,4612231011163079073852),(1236,7969952819276588228756),(1237,136905372795093),(1238,1157562007659987028),(1239,8560320698775009566884),(1240,4612231016111485501508),(1241,7707919829416659544703164241363052),(1242,2576145825548512370900123770863624),(1243,1153061709319880926),(1244,262468981064678267941168398340),(1245,623995533130310267332200071364),(1246,76171182140357687318487176),(1247,9003038032051945513128),(1248,12581147876616525348872),(1249,76473561146694288360972484),(1250,13134568226422340083780),(1251,1148555359906676908),(1252,1711437685778645084),(1253,1531278304836354068),(1254,140754200363189),(1255,12544200349122673680409),(1256,810733705034899477),(1257,1062975419631083653),(1258,3121493),(1259,114860497212360430753120276),(1260,8412616116498780954676),(1261,14020088513049064480837),(1262,134153036538020),(1263,1031442526463664276),(1264,111225344864161882049978405),(1265,7748514366741540756571276482437242),(1266,1099004215777730733),(1267,37783433282889047305846804),(1268,37783433354950489835978772),(1269,15200680126069894455316),(1270,4949482416688061493138747324440740),(1271,12685058222),(1272,1099001466528628764),(1273,2924873),(1274,7379400237759766667285),(1275,1098981675319574661),(1276,1148541614534877394),(1277,16980582632),(1278,1481698022776799240),(1279,1121520015763742889),(1280,84121163128919),(1281,210474592351347642111784828945),(1282,11946786982),(1283,140754200338601),(1284,633902378470176560832933511326),(1285,8560320698775009263749),(1286,2105589),(1287,7379409246058533036055),(1288,115465624213973144286584926),(1289,136904768676053),(1290,1153058409375408281),(1291,267426484357436302620157837320),(1292,14020088513050473963612),(1293,122060287959253),(1294,14020088513050473570349),(1295,136904567357609),(1296,134705074340055),(1297,314474553079800153585719427120),(1298,1153058409375604889),(1299,126035128867289459990429732),(1300,7748766891393960289271083610914886),(1301,103367843513964111937658905),(1302,124825649627337670324174870),(1303,12544348967910376710169),(1304,140754200232117),(1305,1153058410180911319),(1306,14093884496544566927454),(1307,12544348966810663755796),(1308,3166850113202627131669033295454382120826470417),(1309,13245334269153726152766),(1310,140754200305877),(1311,16711950549),(1312,16443228326),(1313,136905574064343),(1314,136904298913973),(1315,3121509),(1316,1607853794636169276),(1317,102762421323924269040902169),(1318,1013430327178879174),(1319,118761685827731),(1320,881516070503235676836121051156),(1321,140204511600855),(1322,123709488251078),(1323,3468402264857574031380),(1324,5192893613643810492470414267678889),(1325,7822131103828367581207),(1326,1153061709118447775),(1327,136904567431369),(1328,38388006841633956014825492),(1329,38388006841633956014825497),(1330,1032498818955718821412696924228),(1331,257515709381291290243394338824),(1332,2535581007852476998544656895000622),(1333,13356122247),(1334,1153061707239112815),(1335,267426484283635815526437519368),(1336,38388006967746293204910118),(1337,9150490364358582894712),(1338,999917878962184360),(1339,77380144848953015792959657),(1340,68010047301624822599319705),(1341,38388006967746293205008422),(1342,267426484283635825972804730953),(1343,122060287959187),(1344,3969995471897891329294467802600914741323513924),(1345,85837127803408787481796628),(1347,14020088513050473963580),(1348,9372081014208897974367),(1349,1458215),(1350,1121528813467279513),(1351,841876607301413200737071677508),(1352,4686036011203080978492),(1353,136904298635417),(1354,140754200223957),(1355,25703686248),(1356,1153058409173917865),(1357,99135939067026007887781958),(1358,1724930340168572950),(1359,17114218662),(1360,4686036011203080994878),(1361,1013431976781865170),(1362,123709958054101),(1363,170158797617900329604000243328580049027116),(1364,103366240837765),(1365,103366240018453),(1366,9445872513900143747260),(1367,1080980467325198420),(1368,117661972086867),(1369,9445854487402173464648),(1370,616564567758230672852181655704),(1371,99136086640974748669059080),(1372,77380144857962415681773744),(1373,140754603122926),(1374,108202919607636519171989542),(1375,14020088513048594579485),(1376,1153061709118161007),(1377,139105066721452),(1378,13208364209916567396390),(1379,37783396443444095414935572),(1380,8892375604549394178212),(1381,139100369035433),(1382,516135),(1383,111225861386506744800010288),(1384,11946737727),(1385,981897982156251301),(1386,13208332683068834390054),(1387,9445872497403912102053),(1388,2089141),(1389,9445881514498905718956),(1390,8265145769249046364316),(1391,38388006850642804537008153),(1392,108203546837467422882717769),(1393,38387564200851427920691238),(1394,16980091054),(1395,6641539505101927538740),(1397,1360031),(1398,107599010140684363212816420),(1399,841875397895834087070221615124),(1400,9298185943824139460677),(1401,14093884498192089202719),(1402,136901815607460),(1403,1153061709319749822),(1405,1126034062563754162),(1406,968373436022988947),(1407,12544276913065118244884),(1408,1458335),(1409,1482911),(1410,12818825246),(1411,1044931881915850887),(1412,65289669037080275546341511),(1413,9335025395928628043977),(1414,1153058407294771353),(1415,140203706269886),(1416,1720444882952609823),(1417,5192923329947888899567644306800796),(1418,12544240884268099248148),(1419,3137817),(1420,16980025513),(1421,208924121587772),(1422,14020097521898996146236),(1423,1711436584052031547),(1424,1711436584052023325),(1425,1720444884831576111),(1426,17114169513),(1427,1148557009576886460),(1428,12618036865012607426579),(1429,140203907596469),(1430,4464607518978239930406),(1431,13134568226422474448964),(1432,13208337187768912715823),(1433,3088741),(1434,125906699329705),(1435,123155503849525),(1436,16980025492),(1437,16980025508),(1438,140754602655920),(1439,119688268305299409180672066),(1440,5192928284126082183796331453481117),(1441,314473646385417427664969064521),(1442,940942028867007175288410374204),(1443,108312969494662),(1444,1026940575633997924),(1445,76170185763930494244798588),(1446,8227819882754733834302),(1447,1720513058311233630),(1448,1603340298196131908),(1449,1720444884026376251),(1450,5111771402567281864138860839272596),(1451,3088743),(1452,8043748802220925706372),(1453,1153058410181042345),(1454,2271899778577775274351287710793772),(1455,981902380337037398),(1456,140750106263727),(1457,140750106263711),(1458,1711436585126060123),(1459,140203907596460),(1460,7708197100478522779962659396091940),(1461,99135754586070623149162501),(1462,14295670941),(1463,108202919607636519910301769),(1464,886432171481282662989499785254),(1465,140750106263615),(1466,136904097587413),(1467,108202919607636520111628361),(1468,107598567378292548068548676),(1469,9187505472788638302376),(1470,107598567378292547061915721),(1471,959376134184804486),(1472,15385147574503101579341),(1473,16174760113),(1474,1130537659036631188),(1475,122060220809287),(1476,959366236432547868),(1477,1080983771162443888),(1478,117110136447109),(1479,968391031363379333),(1480,70125667467949770584162437),(1481,8560262142083443769477),(1482,73752444949314404689027219),(1483,136903493492905),(1484,9445881521099398168751),(1485,107599010100150317097787465),(1486,13208337187768711651407),(1487,104465551450281),(1488,1148538315999994054),(1490,1153058410180829337),(1491,314470019275912684101796749334),(1492,77380661420845721116459182),(1493,38388006967746293205024828),(1494,13134590746619634556964),(1495,1148554810553540824),(1496,9187451443338951557268),(1497,131952670613609),(1498,99136086640974748669124625),(1499,206716307038281),(1500,1482918),(1501,139104932864153),(1502,9445872513900143747292),(1503,109962438058089),(1504,20771479603946580317128939724305834004),(1505,7748766872051073401971520859463753),(1506,1148554809546907801),(1507,140204444647640),(1508,972875386315767943),(1509,16980582616),(1510,1728702),(1511,1044931881915957381),(1512,206716307120201),(1513,38386789365533937760411668),(1514,118761685328007),(1515,1148554810352271576),(1516,7785431306752970793092),(1518,122608969900166),(1519,7969961829224555274374),(1520,972895731106513030),(1521,13208377720165357969481),(1522,1026887242541203529),(1523,1008923426667438233),(1524,959370086871089300),(1525,6973441285742484324444),(1526,2056382),(1527,140754602934462),(1528,15532653963203970875430),(1529,16040575151),(1530,27649843304),(1531,140204444623077),(1532,118761685950662),(1533,9003002018649834406021),(1534,97868213190790),(1535,9187469459386929922181),(1536,1153061708783026345),(1537,131957436039335),(1538,12618036868861838041110),(1540,12544200348022960726041),(1541,139104932782293),(1542,14093884491595489370191),(1543,1458348),(1544,77380661434358717948068013),(1545,77380439978843247753101464),(1546,272378244514564324466885181462),(1547,9003002018649834405957),(1548,1148555359906414781),(1549,1121530463204860105),(1550,136904567349449),(1551,1148555360644874430),(1552,9445881516150320775343),(1553,564568362224612321417430114342),(1555,136904298897589),(1556,846776246755074181),(1557,97868213190803),(1558,8117540287063193264261),(1559,136354542321692),(1560,9445872506202488479932),(1561,77380144848956865694474416),(1562,1031427680908943508),(1563,13134824936549372452965),(1564,972895731106242695),(1565,9445872513900345000093),(1566,8449581680390569533588),(1567,2924853),(1568,118761685926095),(1569,9002984002601856114836),(1570,1121499673456427156),(1571,14130701413602044952646),(1572,3791296843711222888870519410684726025014902790),(1573,28723585128),(1574,1139528917520589001),(1575,959377232891158676),(1576,138003609223383),(1577,140754602655913),(1578,9445818463007429755049),(1579,8449599696438547783828),(1580,206716307038309),(1581,7969961829224957935750),(1582,1720444884026613847),(1583,9445872510601273245907),(1584,122060489294039),(1585,1121528813467664553),(1586,1153058410180829385),(1587,77380661380308926490812592),(1588,2576128491667288936085707345477676),(1589,77380144848956864486310063),(1590,534855084371945943980223701127),(1591,206716307021897),(1592,140204712927447),(1593,1360019),(1594,72846340934460285912645768),(1595,13503584177088541343783),(1596,140754200207513),(1597,126035018141776923609833493),(1598,109413353537668),(1599,2089126),(1600,24093073512),(1601,1121524411662123108),(1602,9335065929974743187652),(1603,9371954918370355814558),(1604,139102516584601),(1605,139104932765849),(1606,125906229469332),(1607,13577312604388730724423),(1608,981901280825409620),(1609,32519615815150316170870776291770212797987491790892),(1610,72241877984119475637133508),(1611,9371954918371362455710),(1612,1261083213888143380),(1613,16644251768),(1614,981897982155882520),(1615,1013429776953188487),(1616,131949516365897),(1618,8153884266779054882836),(1619,136905574121697),(1620,11946811561),(1621,14094060139679618834535),(1622,99517480599700),(1623,1148554810553540761),(1624,107598235323386772274618404),(1625,218256145440774),(1626,1153058408234393753),(1627,3910970977696532979718),(1629,1148554810553598177),(1630,1121530462063894697),(1631,139104932864215),(1632,8560081978854747472005),(1633,888872384004896720123672952885),(1634,123159933731020),(1636,604171565363247490315808981016),(1637,633901773564580930594388123824),(1638,954848886466486293),(1639,262471399174598936929398964252),(1640,113945944521174806136946767),(1641,16643981336),(1642,12752093353),(1644,990909029500002437),(1645,66498890031625530464845957),(1646,12618144951404268347417),(1647,113263121064103),(1648,9150598439203626524757),(1649,18777597050402363529304283675741339692),(1650,12544240880419607224340),(1651,134705074331846),(1652,15089828501747556081668),(1653,1711437685778645052),(1654,77380144848956864352297136),(1655,1148555360645005502),(1656,1711436585125765173),(1657,14093884498193834369118),(1658,113945870734198511432958029),(1659,1711506405389590620),(1660,139103052849180),(1661,99135754595085519656919108),(1662,17249050750),(1663,7261360160768925103073702306693124),(1664,140754603163870),(1665,835608),(1666,257522056758420681496339882004),(1667,123156309180468),(1668,123708480487448),(1669,1121524411662205030),(1670,245784),(1671,126035128804232467466305562),(1672,1253404),(1673,12148088967),(1674,15033638940),(1675,15032614936),(1676,77380144857960215047700649),(1677,37222765392544992020978127761417830536),(1678,9445854454962083921944),(1679,9445881520549575590057)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722917,get4 s2722917 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722917 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x238c10285d71501 0x155c03f4205925a 0x81437f8ad5120e 0xe7c15484af0e8a) (w 0x224a03fc0a305ae 0x16c403f8a07024a 0x251c2b9890680ff 0x1ee410286b50dfe)) (q (w 0xd2051c2a9095e 0x34400186ff0cfa 0x1d1409f82050196 0xe7c4bc82a9095e) (w 0x224a001c2d7013a 0x1fc0518a071776 0xb5c1048175073e 0x642d887f3056a))) (q (q (w 0x184c051878480ff 0xb5c03f8783140e 0xe7c3f98209056a 0x81203fc5b10032) (w 0x15b2065c4af0552 0x178c30d837512fe 0x1fc12741259252 0x11c43d0407f8226)) (q (w 0x173c55a85d08413 0x103409087c0856b 0x26dc25081ca88e3 0x21ac2f18bc70c3a) (w 0xb4a0e5c26d0b62 0x1b6404182050d32 0x82421d84350dc2 0x4a452b83dd182a)))) (q (q (q (w 0x20a425780cf08e6 0x1434559855308e2 0x281c2ca85d1056a 0xe7c1eb83b50b9e) (w 0x27406a81130b62 0x281c3e34083849e 0x1ea40228760840b 0x4841028a07025e)) (q (w 0xf6c36c892d0e86 0xad412e839f05ae 0x32c1da83d701aa 0x16c416b83db0db2) (w 0x154c5144209873e 0x281c4a488a9051e 0x82430385e70c6a 0x1c0c3a683bf0862))) (q (q (w 0x1b7436f892d0196 0x16c41cf83db0db2 0x812065c2d7013a 0x4842d887bd0006) (w 0xad404180cb08e6 0x44c03f80d5049e 0x20e1da83d70b62 0x1d8c06782a91405)) (q (w 0x173c09787c91906 0xe7c48181210316 0xf5c2d880d5056a 0x126c2e840cb876a) (w 0x24a20c5c5b10396 0x140c45784b90936 0x211a0e5c5b10b9e 0xb5c0e580030146))))) (q (q (q (q (w 0xad404e839f0316 0x32c1da83d701aa 0x20c2d885cf0a12 0x93c089807f0196) (w 0xdd457b40038e4e 0x259203fc5e30c36 0x2ff2041c2570942 0xa4c04740a3830a)) (q (w 0x32e2d38b4e811f 0x22940c5ca070e4d 0x2f2c206886112e6 0x18e428b8513073e) (w 0x72e5dd8789013a 0x23404c8cf90d49 0x229454c8800840b 0x1034430820512e6))) (q (q (w 0x145c289839f1796 0x225c5dd87890c72 0x8140e5881c840b 0x9c2001c003112e) (w 0x13944fd41cb8a7e 0x96c0ad40038006 0x8260258806840b 0x16e4266815709a5)) (q (w 0xb4e00188b682af 0xaec56983850b15 0x133c26685e51706 0x12e64a4817c88e3) (w 0x2ab43f185a308e1 0x226a238c5390b72 0x4b444a4595825a 0x82646082088c27)))) (q (q (q (w 0x147233ec00319a5 0x1e1228ec99511e2 0x1a663be878d08e2 0x1fd440284710ff9) (w 0x2c4c1a1858a8e87 0x224c2dc853912a6 0xed40f38123025a 0x1d0c2ca801909ca)) (q (w 0x1a6600c84e50d32 0x1a6431e863f1135 0x19f400c84ed09d2 0xc10446999a06) (w 0x1d0e0b084b88413 0x1394403874580ca 0x219c3c7824d0412 0x826001869915ca))) (q (q (w 0x252429c8c330f05 0x1df43ba878d0f0a 0x1fea3a6c01909ca 0x1d8e3fa87fd1996) (w 0x34642c285391125 0x12e603284b90392 0x1d8c25c812d10b5 0x12e600c84e51706)) (q (w 0x12e443287451009 0x64272824d15ca 0x13b434c824d0e9a 0x340c104801909d2) (w 0x3f40378a388973 0x1943a18ae480df 0x18f443288050f1a 0x6427284ed0972)))))) (q (q (q (q (q (w 0x340c34c824d0412 0x12e627880188413 0x82668182090cfa 0x235211cc5e70471) (w 0x2b2c502467d98a6 0x11c627e84708d33 0xa3c3a1cacb0631 0x139c466874583ce)) (q (w 0x2332128c2511156 0x11430484e701ee 0x11cc3d98769194a 0x244c094812f019e) (w 0x212c104809d113a 0x1d3600188c10096 0x1d344ad82511045 0xc46088070096))) (q (q (w 0xd0400188070cfa 0x946169800310ce 0x2b9412d8625100d 0x1b0a128c00304a2) (w 0xb4e0078009001a 0x205c0f380f71865 0x8943f888111042 0x1c9a1a0c01909ca)) (q (w 0x2114454467d8e8a 0x6433e8805166a 0x89440d43418682 0x1d1600c84ed0cfb) (w 0x1d143ff8b351145 0xd0400c84f309da 0x1d1609087cc8683 0x4843e3474d9136)))) (q (q (q (w 0xd0412847639126 0x5840ca43418412 0x2b943128726832b 0xd061a0862584b6) (w 0x1ee641084ed1035 0x9441048019044a 0x623dec3410c7a 0xd0431e8251108a)) (q (w 0x22a427688a28fe7 0x1fcc5d98b350ffb 0x18f412880190f7a 0x9463de82570682) (w 0x12c1a0c4eb116d 0x1a5c02247bd9182 0x4bc48987b30ed2 0x201c3de889d0252))) (q (q (w 0x824001884b1046 0x13c433e404584a2 0x94410480450032 0x8263f18b82808b) (w 0x22aa33ec14d13d9 0x12c272867d0682 0x94417883b5100e 0x230402282570b7a)) (q (w 0x19f445140038006 0x16f417883b5177e 0x13c427284f704ae 0x94402280030032) (w 0x11615d89c28007 0x180a128c53f0319 0x1f621a0c54308b6 0x338a22dc603068a))))) (q (q (q (q (w 0x10b4079467d8aaa 0x103e1f6840e81e7 0x2df23dec4fd1591 0x18cc52e47e389ea) (w 0xcae1f9832a8fe7 0x26e21a0c5b90681 0x13b45674297852e 0x5614a80148b73)) (q (w 0xbfa14ac62d1a3d 0x144c53442ff8b86 0x3de31e80f68fff 0x2f0233ec5150cf9) (w 0x13bc5a149038142 0x20e31f808292b7 0x2d0224ec4ef0939 0x18dc51e49738c62))) (q (q (w 0x26de2758b7692f3 0x25ca00ac0330029 0x144c624497384ba 0x270e20689329373) (w 0x98e131845312c9 0x2dec06081851855 0x3060f98331042a 0x1812198c5071429)) (q (w 0x195c37f44538352 0x18242f382508caf 0x30fc10642518c0e 0x280e27388b693db) (w 0x22aa4fac9f50ef9 0x15240044a039406 0x28a62d5821c942b 0x28e645784e91175)))) (q (q (q (w 0x297640c84e91035 0x21724a0c9411129 0x1ff241dc83b17ca 0x13b442f47fd908a) (w 0x17943ec484590ca 0x2a061d5877a94d3 0x25c605583ad12e1 0x205a03fc27700fd)) (q (w 0xf32542c81312f2 0x1e7e2dd85e30f3e 0x5e45e781a902b5 0x2ace1c483169533) (w 0x162a55ac37d0ae9 0x267a564c1e701ee 0x21562d385ad10aa 0x317418e85271569))) (q (q (w 0xeb461d80be8a4f 0x11343f080ed0b4a 0x2ad615f863f0802 0x315a567c4f90ae9) (w 0x3c14d4ad38802 0xb1616382c5001a 0x123a163c22510f5 0x1c6a247c31f0646)) (q (w 0x158a574c0a70166 0xa242f045638d12 0x1f622f0cae50c02 0x9dc2478a09088e) (w 0x123e2f185bb1252 0x16ec22383ab0795 0x49613d812495ef 0x72e59381cb051d))))))) (q (q (q (q (q (q (w 0x2b2213dc79f1649 0x247a564c50b070a 0x84a48fc39d0b26 0x13c4334af9828a) (w 0x9c42024b278ed2 0x281c3f8440584b6 0xa7c05f83d29683 0xb140078009001a)) (q (w 0x18125a1c5bb0a86 0x2a640bc8bcf040a 0x13642f282c4840b 0x101c49344d9977a) (w 0x2dde2d283ca969f 0x9460d18ae504a1 0xdbc2f04b7b8b76 0x58418c8365039a))) (q (q (w 0x33142b5818503ce 0x2b520e6c455088e 0x23622b5c9951516 0x194c36f831d074a) (w 0x24943ea80d30e0a 0xa9c023821f02ba 0xb5c17b82fb055a 0x26da023c56b0d66)) (q (w 0xddc2c385511476 0x2b2442d8473008e 0x181444a85a70bae 0xd5444b883501ee) (w 0xd9413381190f8a 0x1d7c2dd81cb1142 0x73457281e70256 0x111c66289411126)))) (q (q (q (w 0x1154662404788aa 0x31ac0c640d3888e 0x168c2f3831b03ae 0x161a0e5c4ff0a72) (w 0x26dc3be41cd871a 0x72c26c41d78f0e 0xa9e08c8b368397 0x282218dc4091615)) (q (w 0x1e7c1918271054e 0xf5c2f687d91232 0x227445085e30b76 0x2bdc06f83d2854f) (w 0xf3a2b5c3ab0b76 0x8ac0bf8ae901c2 0x1e0c2b584c90996 0x33140ea83ab044a))) (q (q (w 0xf34487854315ca 0x16ec2f680d31232 0x22821e6c7fb1142 0x113413d44c980fe) (w 0x150e650884484f7 0x15ae4b38acb1585 0x169c10945e1904e 0x1e7e12b8967029a)) (q (w 0x211620083830955 0x2a0248cc56d0c3d 0x30c2422c7e1108a 0x169c12b8af90a96) (w 0x28262dd844d0fb2 0x28ee20083890955 0x1f62501ca031199 0x243e2f1890f080a))))) (q (q (q (q (w 0x3212540c56f0b0d 0x16ec1628b4318be 0x3414f4a8b889a 0x25c414685a50682) (w 0x11341628a8b190a 0xd064718c36851b 0x128430c831f121d 0x16c42f186230936)) (q (w 0x15442338c14921f 0x256c2c7849c92e3 0xafc20483ca893b 0x16ec5bb860692b7) (w 0x2b262048c3c9517 0x15562aa82dd120d 0xbe25a1c0af01d9 0x236416b839d182e))) (q (q (w 0x2df62a98c5c96ef 0xc5a5d1c63d18a9 0xafc20480650a0a 0x14544db88b09767) (w 0x1a040de870e9777 0x1c3e5dd89b715aa 0x70a022c5a90089 0x146c5fa41c38a0a)) (q (w 0x16403086e29777 0x2f0616884e0977b 0x6ae12b87430355 0x1e325edc505135d) (w 0xc6a5f2c78709da 0xda4177800d008a 0x1945d98af70626 0x11615f85bb0812)))) (q (q (q (w 0x13943fe854317ca 0x136422a83968637 0x2e8c095858506da 0xdb629c81e70c7a) (w 0x20421cbc009053d 0x1df226cc81b09e2 0x2d0a29cc78709e2 0x8dc3e54af78812)) (q (w 0xc323e5c827105e 0x2dea5a1c317007a 0x24f2023c63d008e 0x8140ee82890a96) (w 0x228415385e308aa 0x2b54570815d19fa 0x216c2e48723132a 0x1c9c2e385bb0a1e))) (q (q (w 0x81644d88931282 0xa0c1438ad702ed 0x5944b58319050a 0x102403280e315d2) (w 0x2b941418b9e8bc7 0xdbc187493d8b5a 0x2ba40b282e70082 0x10240328c4f0792)) (q (w 0x11c10285e301a6 0x106393878317ce 0x11e31e844d16f5 0x102102c0410e4e) (w 0x32040eb42e7825a 0x2fec49e8a8a83af 0x60a1b7c5bb0052 0x32c10f87490e02)))))) (q (q (q (q (q (w 0x2fc1d68b0b0fb2 0x1e140fe812906de 0x16ec42a878d0aa6 0x343423980ff089a) (w 0x18fc13d87930802 0x95c15c8a8a8793 0xf243bb85e39412 0x1e4c2a981d70802)) (q (w 0x1e143c6863f04f6 0x113410287fd05ce 0x205a020c7270082 0x10439381ab044a) (w 0x16ec128872683af 0x75e31e81d7089a 0x2284153807f01a5 0x1c8c4ca865119fa))) (q (q (w 0x226c42d82d70b92 0x2082102c5c71126 0x1782128c81115c2 0x1f92153c63f089a) (w 0xa9c1288acb1586 0x17243918995044a 0x81431f827b089a 0x1274239876284a3)) (q (w 0x944454885d115e 0x816102863f04f6 0x1a62092c125091d 0x574112881703e6) (w 0x4944508553158a 0x265444d872707ae 0x10444985c90e46 0x1f12092c1d70ffa)))) (q (q (q (w 0x8dc128c15d15d6 0x49467e8553158a 0x1c8c473899511e2 0x104449889b0b92) (w 0x178a092c1d70ffa 0xa9e200863f089a 0x239c47882250f95 0x9ec15385c90e46)) (q (w 0x1c9c10281250c7e 0x1060eb87fd0082 0x4961c2838b0011 0x33fa0ebc04d16d5) (w 0x28b2102c2d71652 0x18ea068c0d105be 0xf320e5c44d0396 0x1e4a153ccfd0992))) (q (q (w 0x33f4153827b025a 0xb7e2828044854f 0xa9e39382a70081 0x942173c4ff06d9) (w 0x154c24e84e108e6 0x216c16b82e71136 0xb7c2e48723132a 0x10439383d70f06)) (q (w 0x18f40e54251854e 0x1dc42398bba85bf 0xa9c096878d0242 0x1c9c020825105be) (w 0x216c022878284a3 0x139418d84f105be 0xf5c393804104a2 0xa9e31f879e84a3))))) (q (q (q (q (w 0xb9e3f085a917b5 0x341a18dc15d15d5 0x17b41128817029a 0x2ad40a782e686db) (w 0x9ec153882685cf 0xdb467e844d0b76 0x1c9c0208251044a 0xf260908ae684f7)) (q (w 0xa9c41083cd893a 0xdb416f844d0b76 0xb9c40842df844a 0x89413d82df054e) (w 0xdb422680d50b76 0x106393804104a2 0x2d840c642519a06 0x169c2f38af91292))) (q (q (w 0x89440d82570fca 0x113439385bb0c7e 0x1061288041112a 0x1b02128c0550e35) (w 0x81213dc64d0666 0x2dda102c8e7132a 0x19a433688e70d72 0xb7e1b9856c854f)) (q (w 0x169424083f507c5 0x92c14742e794a6 0x25a42d08bc686db 0x132665e8800891f) (w 0x294a290c05f0a41 0x20722f0c27717da 0x232456c85e3844a 0x12045108bae8cdb)))) (q (q (q (w 0x225c3b1c3f70d33 0x2324443866d1182 0xea41f683e28cdb 0x19b633687888f3f) (w 0xfe44fc85a514a5 0x221c464866d112e 0x1f2e09688968cdb 0x1852565cbcd07c9)) (q (w 0x88438b826708ce 0x1c9c0d5881c8c2b 0x13fc3934ad7844a 0x2dae285872695cf) (w 0x2b5e3e58ad70f11 0x23025bbc6351001 0x22c256bcb7715ae 0x196c5674b7789b6))) (q (q (w 0x13e409787650702 0x218465f88c10cb7 0x144c56b88bd11f2 0x196a3b2c8870a2a) (w 0x1eb232dc5150a26 0x33dc567c43d0252 0x21d42e4872511d2 0x196c43082e50f3e)) (q (w 0x13b4458465b918a 0x2e4c358465b8cb6 0xfd449f82e514fe 0x218427888b095af) (w 0x2b5e1c384e515ae 0x2dda5a8c2a916a1 0x2b3c43a879f05a2 0x1c8c474899519ee)))))))) (q (q (q (q (q (q (q (w 0x145c28a85c90e4a 0x196c45e8ad7118a 0x2d445238b1a8cb7 0x27dc45288750476) (w 0x174c3588503171a 0x2b5e0f985b712ba 0x19142558a9508c5 0x167c1f1446387ee)) (q (w 0x118c2e883691637 0xfdc194831f0c8a 0x19b43b2865b1182 0x13942e94463910e) (w 0x218232dc6f516a2 0x132639d865b0992 0x22f432089271001 0xb441fb88b10ca2))) (q (q (w 0x196c58a88608cb7 0x13242db881d013a 0x1cd439d89950d9e 0xfdc28c85130bea) (w 0xfdc1f488c5159e 0x297c66f87168993 0x132445283f707d2 0x22c2264caa510ea)) (q (w 0x264432dc5c909d2 0x21d421e89c90e76 0x1ac446d8b8d0f5a 0x1f7c59a895d114a) (w 0x894393881d03e6 0x1324460851314fe 0x2ccc5a84765918a 0x2cd445284f70b92)))) (q (q (q (w 0x894393881d0fbe 0xfb41fa887510c2 0x1e2426488c10eca 0x118c443866d0f96) (w 0x5a60b4828e88c7 0x2cec12b863f0436 0x89440e81f30e86 0x13263938cbf1182)) (q (w 0x118c44387cb0f12 0x1d96154890288c7 0x21d42728861114a 0x17544938a070f5a) (w 0x145c3228129152a 0x145e3938c63117a 0x13944308a4f15ad 0x25742e98cbd05da))) (q (q (w 0x145c40e81f30b6e 0x1e2426488c50e4e 0x2cd432d88a48a2f 0x17dc11d85e30e4e) (w 0x1d1c3a488e91322 0x231428b88c11262 0x145428c85130992 0x119c23f849b0f12)) (q (w 0x221c33687cb08c6 0x13261ce83ea88c7 0xdb2231c463112d 0x233a1b6c16103ce) (w 0x1c228bc89f0c82 0xcf42994071867e 0x2e741ac8922867b 0x14662848bd6867f))))) (q (q (q (q (w 0x2eb44db813d0cf9 0x1b6436e88e30e06 0x230c2c785db07be 0x2e6c16b85250bee) (w 0xe621efc7350de2 0x178e19183290e62 0x178c1c787e108b5 0x178e1d584450bca)) (q (w 0x175232dc87b12ae 0xc8c19483990afe 0x179422285b10c06 0xe3c262845a8cdb) (w 0x1794222866d0b62 0x178e2dd85e28cdb 0x2052398cc611315 0x1e044b387cb844a))) (q (q (w 0x318400184450bca 0x19b2398c0030e62 0x62c2a54395872a 0x181c30181ad072a) (w 0xc8c630888d0b62 0xc22284ab0bca 0x1a9440943958e62 0x19bc06e8225011a)) (q (w 0x13c41f85c90e5e 0x21b442b863b019e 0xe643e1877f0eb6 0x179419183290bc6) (w 0x484096812f088a 0xe5463084450956 0x152e112877e8733 0x1ca421782310109)))) (q (q (q (w 0x21622285e50756 0x15fc22d85030fed 0x21ec30184ab0b9a 0xe644ab8607010a) (w 0xe5409084450bca 0xe661128812810b 0x15fe4c4877f12ce 0x179422d84c50cb6)) (q (w 0x2141c783910bc6 0x116e1ca84450956 0x116c4ab85e50afd 0x12ac04283910bc6) (w 0x194a042c395088a 0xe4618e80c9019a 0xe56141897f15c9 0x181c2d0895d0d4d))) (q (q (w 0x96c304445b872a 0x1a9a2bfc53f098b 0x116c39345e38016 0xebc23d808507ea) (w 0x11142f283290c7e 0x16c42dd8418875f 0x10b404283950c0e 0xebc22285e50c7e)) (q (w 0x181a042c727025a 0x205220cc59f127a 0x223222dc8130006 0x21ea301c781044a) (w 0x116c30180030a96 0x127c2d8863b8b76 0x10bc09683af12ce 0x179431f87270832)))))) (q (q (q (q (q (w 0x1c9c1ca8085088a 0x18ec1ca8606810b 0x259c39380851386 0xebc31f85e5088a) (w 0x11f46804085825a 0x1d6c0278856875f 0x10bc4bc8b26885f 0x10400186c4888b)) (q (w 0x2a14020882288fb 0x127445b45e59026 0x11c32dc8cd0c77 0x10446a88670e4e) (w 0x72c32d466d92f2 0x72e39380410c7e 0x126c20089290cd9 0x25e402089130d2e))) (q (q (w 0x30c42658a8a8cb7 0x113431f8b3b04ae 0xe0c1b88cda8997 0x113431f8845156a) (w 0x219a336c31f0b76 0x1fc46a866d0396 0x21431f84cb051a 0x3720e5c04112f2)) (q (w 0x219c22284eb054e 0x10445585bb089a 0x5745f842a792f2 0x32c2a9821f0e92) (w 0x2c2c3f787d911aa 0x3fc1b780bf075a 0x11c5018855119a 0x12bc2dd844d0c7e)))) (q (q (q (w 0xa9c40389791156 0x1ecc2f288b7012e 0x1a5c32d81cb0252 0x4bc3c78913019e) (w 0xa3a023c9790082 0x95c3a185e71292 0x72c02387e5114e 0x25e448986970cb6)) (q (w 0x11e31f8041089a 0x32e0238b190fed 0x26d207fc0470fed 0x139443c887f0702) (w 0x2d6c4878857085e 0x18fc2d889c30b9e 0x21cc07f82c70eb6 0x33c09780cb0bca))) (q (q (w 0x11c3bf81210f86 0x1d6411285e48197 0x1dfc31f8a0710f6 0x11c3fb80cb008e) (w 0x32e32e821a808f 0xc64147820903d2 0x7cc12b863f02a2 0x222207fc12f1676)) (q (w 0x113424b886d14fe 0x3fc13188a70106 0x303a041c0470c7e 0x28e0fd800b0146) (w 0x1ca207fc2e507c5 0xea41f6840f017e 0x1fdc09487f902a3 0x20e04180470146))))) (q (q (q (q (w 0xfb41f2847f0519 0x72e44680a38752 0x28c3c087590f95 0x21431f87590396) (w 0x28e4bc8083008e 0x20544bc80470c05 0x20c31f856b008e 0xd1c50441cb889a)) (q (w 0x7a631f82570356 0x11fc1418347001d 0x5440fd8a7f043a 0xfb419781e90252) (w 0x21431f80a30396 0xe6443d40a38106 0x21b43bf8b19197e 0x11e02380830146))) (q (q (w 0x874045826f01e1 0x1822041c1fb0762 0xf9c24b829d142a 0x28e1fa88f907ca) (w 0x12bc27582a914dd 0x54645588b710ce 0x20644088a171035 0x5443fe822513b2)) (q (w 0x5440d4820e82a3 0x148c2a280f70a1e 0x11fc1f284a10c12 0x28c52a82d119be) (w 0x28e31f8cbf010a 0x143c0bf804302a1 0x241f488f905a2 0x1284291854501ee)))) (q (q (q (w 0x181424f814708a2 0x16942cf88490832 0x87c14182850146 0x32fc4ae821d181e) (w 0x18fc09481210106 0x2a8c30340a3810a 0x16842d68395093e 0x28e31f80a30b4e)) (q (w 0x2cba0a8c2a9156d 0x30c05141cb8552 0x11c1da81291632 0x252414482388147) (w 0x5443c241e9850a 0x10c03085450efa 0x940bb84e50362 0x1842012c147179e))) (q (q (w 0x1e1c5f285530a22 0x99c18c802502ba 0x1c5a012c78d051e 0x168424f86070942) (w 0x25740b283950b4e 0x1aec01241478c7e 0x1c8c396899511e2 0x161a012c7930b92)) (q (w 0x129464e83e906e6 0x182422884970942 0x20c07781e901ee 0x11c1da8b190186) (w 0x21412380f50242 0x9207bc0a30c7e 0x1e3c63880f717ca 0x7a40978751197e))))))) (q (q (q (q (q (q (w 0x51c377863f01de 0xed458c80c30106 0x91c07a8121008e 0x961ca80850146) (w 0x148c35a88e30395 0x13c1548609156e 0x222c44188850942 0x281c2e8885909ca)) (q (w 0x16c44e185cf16b6 0xc097875d0c7e 0x2c6440a87810c06 0xe5401280470006) (w 0x11fc1fa80fe804b 0x29fc5c9829e808f 0xe0c1728047127e 0x1c9a041c47f07ea))) (q (q (w 0x9ac4cc4085804a 0x21609680848147 0x3be5af80031921 0x1c9a07bc5050e4d) (w 0x16439340ff82ee 0xf9c2148490828f 0x13bc67d415187d2 0x72c36b88d883d3)) (q (w 0x112c1e5420f873e 0x16b46214239858a 0x7ec04542638b42 0x16b41f1408b8762) (w 0xa7414f83e2851b 0xb163488610854f 0x2b6a163c60d1359 0x2a34393434784e2)))) (q (q (q (w 0xe560fc8b8286df 0x2a342e885a114f1 0x11921ccc4110c82 0xdd4601440f8a12) (w 0x8842d38c1f19de 0xf7a20cc27712d2 0x186a1efc4eb095e 0x25a42d38c1f12e2)) (q (w 0x13ac257862b04ee 0x1f0a214c2d710e2 0x1dfc21480cf0502 0xa06439862b1312) (w 0x1fdc15a85191801 0x26241eb82f1082e 0x10a652085d0856b 0xa0614082c70569))) (q (q (w 0x21ba15ac4671261 0x47c3ad42c78242 0x1f0c27589b50702 0x124329411f88e6) (w 0x1f8c18e811f009a 0x1bc436f8b290dd2 0x2e9c516870508d2 0x21e45578ae1182a)) (q (w 0x26243bf8875105a 0x21cc16b84eb095e 0x11cc16387c2823f 0x168410f815d124a) (w 0x21cc437811f1326 0x33c09087c2823f 0x26243bf8871023e 0x1fdc437828110fe))))) (q (q (q (q (w 0xa061fb8c62823f 0x21ba128c05d04a1 0x2c1a163c0030082 0xafc261896b050a) (w 0x2632222c0650a0a 0x2be418c44518a12 0x119610c81f30fbe 0x143a0fac9ef03e9)) (q (w 0x5ec0f389490492 0x10422d449182ee 0x13ec34a449f902a 0xae19d802a8943) (w 0x1af223bc91508ed 0x2f741f344a58a16 0x130e1f983a90f16 0x132e5ce82d505ed))) (q (q (w 0x4227dc35d12b1 0xbb43cf456b8486 0x16942b386a68bcb 0xcc2302c61d0c3e) (w 0x23c465543318c86 0x19b64d383be8cb7 0x2ec2348ca971261 0x14ac4704695817e)) (q (w 0x19141364697854a 0x1b5e2408aa48d4b 0x1796194847b0bc9 0x1c5e21e89a7158d) (w 0x164c218898f097d 0x1cc61fb83e28e53 0x1baa3a1c2f3097d 0x10e434b475192de)))) (q (q (q (w 0xa7c14e83e68d2f 0xc9c1fc8cc48eb3 0x1f2e3ac8321065a 0xad23ecc2251099) (w 0xa9a15ac3e311e2 0x23c449884670952 0x13b42a985c90e46 0x213431f86c70dd6)) (q (w 0xfd415a43e3948a 0x22cc2e482d30e46 0x170436286c70d7e 0xa7c14e85c30b7a) (w 0x291442684ed0aa6 0x1bac190832d064e 0x86c0b489dc856b 0xad40b4c1f30fbe))) (q (q (w 0x331413386bd07c6 0xad61908327065a 0xad438f87cb05b1 0x10a4380856487c7) (w 0x1afc67984e70e92 0x16c42d984670d8e 0xa74398864507ee 0x1bac2a98267053e)) (q (w 0xcb41908327198a 0x1c7c3e586ef0fb2 0x290c66242b5856a 0xc9c15a83e30ef6) (w 0xf9a15ac32d0642 0xa7c14e8cc507ee 0xf8e190832d064e 0x2d22214c5c30795)))))) (q (q (q (q (q (w 0x15c427284f31376 0x12a42e08b488953 0x13b4375456589e6 0x1cc61f1884d0c7f) (w 0x119c2e4890d0ea1 0xf8c426873107d6 0xad614f829d056a 0xcb419384811989)) (q (w 0xfac15a86c90642 0x2cd215ac29f053a 0x1af438f87318fbe 0x249c3934751844a) (w 0x1f8e31687cb87f6 0x26ea3f2c27717dd 0xf2a280c5010b66 0x21323f7c5b5089e))) (q (q (w 0xf2c4dd840708fa 0x200615085bf0a0a 0x101c20482d91099 0xc84193832d05a6) (w 0x176c21f867c907f 0x2a1c2fe8575027a 0x23a439b8bad19e2 0x1494392872b11c6)) (q (w 0x18cc60048458486 0x1bac42285c89093 0x2bdc187801106ee 0x13cc3ec8c9d00ca) (w 0x16d42dd884d0d8e 0x200435f883f0796 0xa7414d82910ae2 0xb4c15a8b5f053e)))) (q (q (q (w 0x1af41908327065a 0x8940968c9c9003 0x1f640918c9c908b 0x16ec426884508c2) (w 0xc84193832d0b6a 0x18c1cd48459002 0xb6242ac30d0626 0x213423e8461015e)) (q (w 0xa6c2b888550a1a 0xb4c15a8b5f053a 0x1af41908327065a 0x9dc53648899002) (w 0x1cf436487370aea 0x1afc29285fd11fa 0x125425184e50a0a 0x194187831306ee))) (q (q (w 0x1b1c00880bf0486 0xf444448c85089e 0xb4c14f829d0536 0x200421886bd03fa) (w 0xcb41908327108a 0x125628289ba86ef 0xdde375883f06ed 0x1404426863f0095)) (q (w 0x1ac415085711692 0x1b1435e82d30536 0xad41bb80ef16be 0x128e1938321065a) (w 0x213402585c50951 0x2d7c14d86b10542 0xcb415a80ef0d8a 0x12d432783270642))))) (q (q (q (q (w 0x1af40fe82d30946 0xc9c190832d06ee 0x2d7c31f80188097 0xc84193832d056a) (w 0x21521bbc3770d8a 0xddc3bd850d0d4a 0xa6c2b886bd0096 0xc9c19682d3053a)) (q (w 0x27fc42a404b8642 0x143414e829b0ae2 0xc84193832d05a6 0x1baa1bbc04b0e3e) (w 0x93c28086bf09ce 0xddc20386c501de 0x2d7c14d82a10ae2 0xc9c19682d3056a))) (q (q (w 0x17f2077c04b0642 0xdde2928a270eaa 0x1b1416984011989 0x213423e8565049e) (w 0x2d7c150829b01de 0xcb41908327056a 0xdda251c04b0e3e 0x12545a4437791d2)) (q (w 0x10c42e4872506ee 0x1b142e184a30796 0x11f42b286c7049e 0xa842b880ef109a) (w 0xad45af829f0536 0xc84193832d05a6 0xf2a025c04b0e3e 0x12c35e40ef880e)))) (q (q (q (w 0x12c27786ea8097 0x125628189ba86ef 0x93c3628c271989 0xc8419382b516be) (w 0x1af41bb81fd065a 0x12bc481801086ef 0x281c35f81290552 0xddc38f86b10226)) (q (w 0xad45af80030d8e 0x13bc1968321064e 0xc9c66286bd0096 0x2d12251c32d0642) (w 0x23a467284c70416 0x82e154892d11c6 0x3312251c4a30dd5 0xc84193862d147a))) (q (q (w 0x12a625186c5065a 0x331447484031365 0x17642da86e90db2 0xa6c25486c90dd6) (w 0xc9c15a8b5f053e 0x1b14025832d0642 0x80c2fb44a98946 0x238c4748599175a)) (q (w 0x14942ec8ae10dfe 0x169c5d44203895e 0x33c582821d12fe 0x1b243168c790dde) (w 0xad45af86eb0406 0x1c7c025832d064e 0x17b424a86bf06ee 0xc8425186c50b6a))))))))) (q (q (q (q (q (q (q (q (w 0x12a42b882a10536 0x17b424a86bf0a4a 0xc8425186c50b6a 0x80e2b882a10536) (w 0x128c36289791989 0x1b1c1968321064e 0x100c64242038406 0x1fbc2b544a9998a)) (q (w 0x33141ec83df0806 0xa44570849d132a 0xad45af829f0536 0x1c7c1968321064e) (w 0x12c25186c506ee 0x32bc3f7869487b3 0x299a1efc5b50806 0xf7c66244c78092))) (q (q (w 0x125435f83d90d92 0x1b1c2b882a10b6a 0xddc25186c50406 0xc84193829b053e) (w 0xcb425486eb065a 0xa7c19083270536 0x80e35e84a30d8a 0x1f621bbc55316dd)) (q (w 0x2f0a1ecc6ef0406 0x1c8c478899509f2 0x11f4363804b17a2 0xad45af8203109a) (w 0x12e1968321064e 0x8fc12286ad12b1 0x1baa101c43f086e 0x2b64364404b8096)))) (q (q (q (w 0x12e1ec871f0096 0xad61d28b6507b5 0xc84025812d1989 0x17da025c32d064e) (w 0xc8634487ff048a 0xf662c7858d14f9 0x2a1a1e8c0b307a1 0x17644e48cd10406)) (q (w 0x23c439288e90a4a 0x80e39587370e46 0x2fa21efc3d90be9 0x10f412f447d816a) (w 0x16442cb89e6892b 0xeea251c659041a 0x12a649688e30d42 0x12602680490409))) (q (q (w 0x6140d081a9026d 0x68632184a0826f 0x2282102c591150d 0x191445044a1947a) (w 0x128643f88d50942 0x140660781f90319 0x11922b2c5c31729 0x1e4c11288270b86)) (q (w 0x128443f880b03e2 0x25840b286c888cb 0x7cc2e187df0436 0x163632383648ad7) (w 0x5140a583190ad5 0x21fc112880b104e 0xeb42b244a18942 0x12840f887928acb))))) (q (q (q (q (w 0xade19a82b68943 0x12aa19ac47b18c1 0x8322b5c3870c82 0x1bdc32f873d040a) (w 0x8162928bad0df6 0xf422c8c1e702f1 0x11241e742c18582 0xc5c1c489bc87a3)) (q (w 0xa72224c2c313a6 0x227a013c027010e 0x17422e2c623175e 0x18fe20886239202) (w 0x162a327c54119d9 0x2fe229dc53b09fe 0xca4230465987de 0xb940044695863e))) (q (q (w 0xd0c2ee46a196b2 0x2892358c42506d6 0x1bd40e546bd8a06 0x17439346c98e76) (w 0x1f661ec88408eab 0x204a3f7c849178d 0x14243934801849e 0x20fe00280be9017)) (q (w 0xe1e1c3838d0bb9 0x210640b8cbf1049 0x2094420897908b5 0x19145a0445b902e) (w 0x211614087f09083 0x1e6c1c0843d11f9 0x4bc09488110eae 0x20843f885250d4a)))) (q (q (q (w 0x206440d84e5108a 0x16d4409845b1082 0x19141fb85d51486 0x93c275881088b7) (w 0x20642da88130d4a 0x206c3f888418b66 0x1fc2422c45b102a 0xf3440848558a12)) (q (w 0x215441087f10d4a 0xf3622d88151036 0xf361e68845194d 0x2eea22dca9709ad) (w 0x11cc40d88210f72 0x8ec5b98110908b 0x19cc47485f70bea 0x1544498874f0e8e))) (q (q (w 0x79c53b8d190a46 0x33c3998811108a 0x1ddc3cd87bb08e6 0x1fc409681290242) (w 0x127c41285d91036 0x4461e6882307ae 0x19ce270815d0cb5 0x1c8c47883c919e5)) (q (w 0x127c412881b0b92 0x191c3dc882107ae 0x4461e688230222 0x14a42dc81911759) (w 0xf2635287268323 0xfdc20188011029 0x1bd43a18906893f 0x12bc39a873b132a)))))) (q (q (q (q (q (w 0x2ebc42088148b73 0x209a399c81b0ec6 0x1cce39983cd879a 0x205465d88411035) (w 0x1ccc24f84e507ee 0x13221e6c727079a 0x25cc59e449f85a2 0xf361e688168993)) (q (w 0x1494399c4e7165d 0x20065cb87268e87 0x249a1cac395051d 0x9d4565484187f6) (w 0x1b2636483de908b 0x76e0ed8ae50411 0x8262df82390bb9 0x21c1f2842b0b5d))) (q (q (w 0xc3435883e88473 0x274c2c0817e8857 0x177453f832d029e 0xba43f3838b060e) (w 0xc1e15f87790856 0xc5c0308a7f0e3d 0x1de421582e9060e 0x9c10f4307857e)) (q (w 0x177418b87bd02d6 0xba418384250d62 0x1ee43f387f10856 0x136415f89df0ef2) (w 0x1362183ca5d09ca 0x1ee2183c30707de 0x19b2215c4d9071e 0x2ecc39345819342)))) (q (q (q (w 0x19b628587f08b5f 0x205a0edc63d03b5 0x16b41f546b1810a 0xe601c8cb68e3f) (w 0x321a02fc05f17b1 0xcc17147bd863e 0xeea019c2f705fa 0xf4a04dc09b052e)) (q (w 0x16fc15f83ad0156 0xeee0fd8c0e85c7 0x11fc1e9c44b0bb9 0x88a3f3c425102e) (w 0x2a8413383e719be 0x11ec23f85dd0572 0x16840768467060e 0x1f9c1e785bb104a))) (q (q (w 0x205c1e688230752 0x112c40b40ed9436 0xbe41688a4e8b77 0x4bc3ab47e78d76) (w 0xa405f87e7009e 0x1f9e3bb80f50546 0xf9423389631541 0xcbc1e588250b42)) (q (w 0x208c18389870fce 0x205c2dd80ed079a 0x5743ea40ed8752 0x23743a4821f0e02) (w 0xb441f2846712c6 0x196441285a11036 0x82440c86b11272 0xc8c1d4831f102e))))) (q (q (q (q (w 0x312a104c3cd1046 0xc1c104881101da 0x1e6a076c3cd1046 0x205c07682098252) (w 0xc1e10185c881db 0x20fa197c55f120d 0x11fc2ee45bb8016 0x3b440b8aa508f6)) (q (w 0x3b41f6881681db 0x3b436b882681db 0x3be2da80ee8cb3 0xf4a358cb8705f1) (w 0x23a45a243d38886 0x271467246d791c6 0x238c49682a90a4a 0xcfe1ab833e8fcf))) (q (q (w 0x2a9a1abcc5910e1 0x23a44e48ceb056a 0xad639188e70e4a 0x12f419e86a9056d) (w 0x88a0cdc01b0336 0xfa42d682d1064a 0x164c01a42b787ca 0x265447383e107b6)) (q (w 0x324066864c806b 0xcf61d984268193 0xece2698a0b0535 0x554213c04b0dc5) (w 0x27921d9c5c10766 0x12f62e0831913de 0x204c41180191029 0x110c22582f48d53)))) (q (q (q (w 0x7160fc81c485eb 0x1312290c4090a41 0x31dc48344c58a92 0x120448c45498faa) (w 0x1b8e65482770c66 0xf1241fc95d18b5 0x10f4104409b8136 0x205c3938025104a)) (q (w 0x20741be82f30136 0x26e16a82db0eee 0xf041e28439052d 0x24b417e804d01b6) (w 0x13639686bb0e4a 0x24b440b8a370411 0xaac14b84b70e4a 0xb5404d804d054a))) (q (q (w 0x24b427c881d05b6 0x944128bd10e4a 0x9640b87270eee 0xd6c29982ad05ed) (w 0x13628a86830d16 0xac4e483391535 0x1cb435d872511d2 0xc4326402b8b92)) (q (w 0xe9c4ac804d06b6 0x24c41f083db074a 0x1a243428c690e1a 0xc647888e70d0e) (w 0x13646e81bf1261 0x34a03fc62700fd 0x18e43ee409b889a 0x1c60cf807081a7))))))) (q (q (q (q (q (q (w 0x2a9206dc5c312c1 0x7f4127419f8906 0xa5e1298af88413 0x256a156c44b1475) (w 0x100449c42f38b7e 0xbf62f483ae85ef 0x1f9219cc5b50c7d 0x123447643a78c5a)) (q (w 0xf6e13984bc875f 0x1722238c63d08e1 0x13bc1bb44b789e6 0x12f628a856286ef) (w 0x12a20cac1850329 0x102422244a98552 0x145627585b8888b 0x1122060c5b70181))) (q (q (w 0x13cc101444980c2 0x149e27a85268407 0x1f1a2b1c0ab1295 0x22b22dcc7c909d2) (w 0x24c231fc8b909d2 0x148c2a889c911e6 0x10f42398a771a32 0x13dc3b787710efa)) (q (w 0x4a432381e70242 0x1e4400c897d0f0a 0x2ae43be464d8006 0x1e1c5f284f10c8e) (w 0x9244a489ef0392 0x1a1401d8cc88d0b 0x5344a4817902fe 0x139432682490b82)))) (q (q (q (w 0x1d42326c7270032 0x8441098aa9010e 0x5fc01d81b90b82 0x1394124894902f2) (w 0x21e00c8727029a 0x11cc0678a9d15e5 0x4842c685b904ce 0xc3ef863f0ffa)) (q (w 0x193404380190e4e 0x9dc1ed8a38810f 0x1632043c019010e 0x21c39887fd0fbe) (w 0x1082043c7270032 0x87451485430b42 0xdd464e82bb164a 0x1e1430d861d09a2))) (q (q (w 0x17e429184bb0bae 0x128c39f813b0bfa 0x28dc21e82431306 0xbf44e8876f04ee) (w 0x1e4c3bb86330252 0x21c1cf80030f22 0xaee393801909ca 0x79c633853b0bb9)) (q (w 0x139426c87b90856 0x18cc17e8a5d0c66 0x6415d8225104e 0xda15dc0870e4e) (w 0x1df43b78a770a46 0x13c432381e70252 0x1e443c38be50bb2 0xe7c0018111044a))))) (q (q (q (q (w 0xaec3938019010e 0x2744124087825a 0x77c61942bb8f22 0x8c0bf442b8a7a) (w 0x5242c5838d0596 0x20ec0ef853d0102 0x8e31784e5177e 0x27220efc009084d)) (q (w 0x17643ff83210882 0xb2e33386e7063a 0x1424190c6431399 0x12ee2ec8a188883) (w 0x217a29dc25f0fe9 0x163413386110abe 0x80c47888650a76 0x8ec11f82450e46))) (q (q (w 0x21842ec8a910b92 0xabc51b83a11052 0x3d412f89f5078a 0x172229dc5c11076) (w 0x14ec49687251076 0x9dc1b2453b8b82 0x1044518458d8c62 0x1faa2dcc6451022)) (q (w 0xd64498435d86ba 0x10840c6435986b6 0x43a1adc5ab03f2 0x23c4679410f83ca) (w 0x18fe4a785d08c5f 0x2ed2326c12f0ed5 0x274326804f13fa 0x16cc5788509119e)))) (q (q (q (w 0x21f4272850d10d2 0x1ba2326c94f0b6a 0x20fa342c39f1236 0x172c2d0859f1882) (w 0x2c043e845cb8a1a 0x172c4478687819e 0x1e422e5c5a10c9a 0x223a2e5c5cb025a)) (q (w 0x2bc443483f70d0a 0x19362da887d0b66 0x5741338ae30a2d 0x145e10f821d0baa) (w 0x1a2e1fb89010ba9 0x17ec2ea82bb0c99 0x171c47f89010d4a 0x20242e585b510fa))) (q (q (w 0x145c45c464d9172 0x18ac46b811b1512 0x172c3458411144a 0x46e2d085b3115a) (w 0x223c08d86870f21 0x16842e5864d0d16 0x24042e7411b9012 0xaec06c44118236)) (q (w 0x202410482d70f22 0x3664348af1025a 0x1274674846f0a4d 0x1aec389874b03ae) (w 0x154c38289950e06 0x17143c888d715c2 0x36443e84030672 0x22b408d884f118a)))))) (q (q (q (q (q (w 0x22e4467886905ae 0x139428685030a12 0x36644788090822 0x1af438189b71159) (w 0x13bc37481130dba 0x2a34467839f118a 0x82435288688413 0x233c46b88b90aa6)) (q (w 0x46c4048a8d195e 0x2022104c0d9111e 0x1c1a099c11b0266 0x44c127892d013a) (w 0x231437484ef0db2 0x202445c8869073e 0x21f410481330f22 0x233a06cc88f01b2))) (q (q (w 0x46c40480d91326 0x364201862281b3 0x240451940d98236 0x294206cc11b01b2) (w 0x30b2089c92d11c6 0x110c3f0411b889e 0x25240bc41338756 0x3302104c14d0492)) (q (w 0x4dc0ad424980c2 0x79c54f8591179e 0xce606c889e8577 0x227c06c808711a5) (w 0x2c405286c68823 0x53c0bf45179a26 0x16460c4865c8a4f 0x122e2f4848b0c39)))) (q (q (q (w 0x17162e180b50d45 0x24d22e5c59b1709 0x10b407845e98b3e 0x8c408083e5022a) (w 0x223c07189110caa 0x8442e2887d0822 0xfe444f41018bd2 0x10444478101022b)) (q (w 0x31ca080c5c510fa 0x227c1fc80e302d6 0x223c080814b0d8e 0x4062e2887d0822) (w 0x40402a811501c5 0x171443e8411111e 0xe8c04741018a2e 0x23e1e283bf0742))) (q (q (w 0x3042080c1011011 0x65c675411584b6 0x8c647488e30a62 0x1772159c6670565) (w 0x120424286a905ee 0x2aec30d861f0b4a 0x10b613b863305fa 0x1c9a28bc0611721)) (q (w 0x14cc4cd45a58c52 0xd6a299c70d063a 0x18cc17e435b8b42 0xade13382b68bd3) (w 0xb44407879f1029 0x68c1ad821c8c47 0x149e030852686b7 0x10ac1adc31906b5))))) (q (q (q (q (w 0x297432384e509b2 0x10ae1e688230fe2 0x157413480310569 0x1aec4788af30462) (w 0x1c944718b9b0e5a 0x2b542578b6f037a 0xc65db8723132a 0xc4413827704c9)) (q (w 0x2dbc56a855102ba 0x2edc2578723132a 0x13fc408880f1032 0x206c406881d0a16) (w 0x10ac3238085104a 0x1eec1e68823010e 0x8ca018c8170242 0x6b42fb8b670b1e))) (q (q (w 0x1ddc2c580cf0a46 0xe1c11d88e911ce 0x2cf43928723025a 0x44441385c905fa) (w 0x4840f387bb0062 0x191c4118085104a 0x1fc41e688170856 0x6f634485328063)) (q (w 0x17d411d852313c5 0x4a43cd843d0bf2 0x176432387f103ce 0x204c40b8085104a) (w 0x23a4018881501da 0x8ce39188f10e4a 0x13fc3bb8a4b1031 0x1c94119892d130e)))) (q (q (q (w 0xf34411881b176e 0x4a43cd843d0e4e 0x204c40b8085104a 0xad6018881501da) (w 0x204428582330b91 0xf344118727056a 0x162a119c8170856 0x159c2ee85410cda)) (q (w 0x120426a82770c3e 0x205452985eb1706 0x209c17e83870062 0xad640b86470466) (w 0x10843cd87991031 0x21441287f10252 0xbf432c881285fb 0x20445db8725125a))) (q (q (w 0x13544c38777056a 0x294c240859b0b46 0xc440a8233104e 0x208c40b881b0c8e) (w 0x57454f4031879a 0x188c2a885a709c2 0x265413b861f1a02 0xc43dc85c90e46)) (q (w 0xf3441188171036 0x1eec18d84e08467 0x20bc40a8237101e 0x23c44ca88e701da) (w 0xc43dc85c90e46 0x3b61e688231036 0x203c15ac0cf07c1 0x120424388150f76)))))))) (q (q (q (q (q (q (w 0x18cc11942fd88ce 0x239c076882705fa 0x1ee440b85c90e46 0x3b61e688230062) (w 0x3b607689870eed 0x13c1c0802505f5 0x208440b812f0eae 0x1cb435d80310f72)) (q (w 0x20440768813176e 0x1ddc1e688231036 0xadc26b4025930e 0x214412881b105e) (w 0x208c01887b91042 0x9440b83f5079a 0x119c39188f1132a 0x169c17286e281db))) (q (q (w 0x18ba119ca5305ce 0x209c2e4872301da 0xed435487270466 0x205c04288251036) (w 0x208c01887b91042 0x205a076c025079a 0xade07688130cb2 0x20bc62e8cf50565)) (q (w 0x212400d88270bb2 0x23c41e58bad0aaa 0x1c8c15188e3132a 0x20742e489b10e4a) (w 0xf3441187b9101a 0xadc40a840105e2 0x2094292881b095e 0x1f8440c87f1010a)))) (q (q (q (w 0x205c0768813004a 0x209a17ec0311042 0x32a42b6842d0222 0xf3441180310f72) (w 0x16b415b8815004a 0x204c40b83d305fa 0x209a088c7f101da 0x119c23984ab0c66)) (q (w 0x4843dd80cf07ba 0x204c20082fd073a 0x94088838301da 0x20542e4872311ce) (w 0x205c01887b9056e 0x17c2012c3cd1046 0x175c2f585f91292 0x33ca076c2771a02))) (q (q (w 0x1eec076882708e6 0x20840908497094e 0x1c8c478872511d2 0x1ee415b88150b92) (w 0x214412881b0062 0x10c41e68823102e 0x1fc44c38777004a 0x251c24f8ce4804b)) (q (w 0x1cb435d8725125a 0x1ec404c878c8063 0x7dc0528c4481db 0x76c4df8b828223) (w 0x76e0f382570b7a 0x9215bc95312c9 0xe3c52c42fd93de 0xe1e12b80248637))))) (q (q (q (q (w 0x2d2a1e6c33b13b5 0x170c4f781f501b6 0x7cc14b8a0487a7 0x5941e943dd8b86) (w 0xf4e02083dd02c2 0xf764b485a10b49 0x190c2ea85090fe9 0x20121f0c90910ca)) (q (w 0x862210c89b0d4a 0x1652215ca31050e 0x21f21f0c3e10662 0x109a216c88f0822) (w 0x295a055c0b90156 0x160c2c240b9813a 0x33c05c44878b16 0x1f0442c886b08e6))) (q (q (w 0x126c09082811a02 0x215c2cd85090baa 0x216c3218b5b0b6a 0x2d6c2da8857087a) (w 0x18d443440b98c86 0x4a442d40b98172 0x2e63fa80b90f42 0x4dc3378c9908a1)) (q (w 0xdb446f83190dc2 0x232c3d380cf08e6 0x168415d860d013a 0x68432181fd16b6) (w 0x141c5a786a510de 0x210435288810c86 0x2542c242bb8c86 0x26942a740958b16)))) (q (q (q (w 0xdb61c5830b0afa 0xa3c08782750261 0xc7c2a781ad026e 0x2541b685890ade) (w 0x249c35282bb01ea 0x6542f6860d0c86 0x141c0d081fd03ce 0x3d431a842c81eb)) (q (w 0x1c9c4208b4f07c2 0x228207ac6430172 0x6b466a410f8d4a 0x190c0f38b3d04ee) (w 0x92c2458130832b 0x9c40ad828f024a 0x69c59e41258726 0xc2c2b48451024a))) (q (q (w 0x2fdc0ca858b0b0a 0x79c49380f5021e 0x2e428387270d4a 0x2e60fe864307c2) (w 0x1df43ba86a50f05 0x1c9a05cc3e10172 0x3d632185b716b6 0x92087c43d17a5)) (q (w 0x2e605c80f581ea 0x49605c842110c9 0x56e020800310f1 0x252a0cac48918c1) (w 0x19443b42bb8896 0x6e60dc82088617 0x233a104c5c91199 0x894012415b82b6)))))) (q (q (q (q (q (w 0x108610c802486db 0x21e4228c7fd0031 0x7cc5de883710ee 0x7d449583c08917) (w 0xa8c0148ca910f2 0xa343cf8b1b073a 0xe0c23f8047061e 0x35452683511716)) (q (w 0x1122014c3f500c2 0x2b4213428d8a0a 0x68c11081f502ca 0x21e42e182970632) (w 0x7d60f988cd010e 0x1ff41338b4d14fd 0x23443988219084e 0x222c11983f512ba))) (q (q (w 0x233404288cf03ea 0xb4419741f583e6 0x2bbc0148b210742 0x8c43858995087a) (w 0x1ec4076892d11d2 0x82446d87250e46 0x8cc25788d10fbe 0x21e445a88a90ffa)) (q (w 0x122c5c688771116 0x940fa800700c2 0x4b43c68727044a 0x211c44d8085119e) (w 0xa609288cd10ca 0x149c28b82490a9d 0x3b60f3850b1866 0x7d61c786470e4e)))) (q (q (q (w 0xe3c323808501d9 0x8842c8850081db 0x872104c3190432 0x23a46754233872a) (w 0x90c3b742a38f26 0x2141fa81f4865f 0xe560438a5a86a3 0x1fda1e0c1e30c9d)) (q (w 0xc42224c7f9010e 0xc7c002850b00c2 0x21c3c042bd857a 0xaf422443118efe) (w 0x336a15ec351071e 0xaf4200844b05de 0xd44002838f063e 0x21420081f4857b))) (q (q (w 0x2244043887e83eb 0x924293854e8917 0x2140f3850b14ee 0xaf40fa84490c8e) (w 0x1e8a0fac02906a2 0x882124c7a5010e 0xafc18d403b8076 0x7cc2e182970a9e)) (q (w 0x191c0f38a77010a 0xafc64a42bd8802 0xa8c37f431b8802 0x1e140d68183167a) (w 0x90c18d854f1532 0x9411287910ede 0x4b41c78085057a 0x34642a8850b0252))))) (q (q (q (w 0x1c9c0f38a770a46 0x10f443641838c8e 0x23a406e89c9072a 0x18443a787470cde) (w 0x23424582670bb2 0x84459e83650086 0x79c0d481ad1346 0x21421685230242)) (q (w 0xa8e32381290492 0x9415187310a9d 0x15440c18311044a 0x142c0968d1914ee) (w 0x191c042872703ce 0xa6c18641838052 0xcd4350800d001e 0x1a82151c3f50106))) (q (q (w 0xaf61fa8a4f066a 0xfd419a88f90019 0xa8c15e84a48637 0xa40c1831b071e) (w 0x1504540418383ea 0x9bc18c82731706 0xf0410442a3863e 0x21428581290637)) (w 0x17842b743518c8e 0x6140f185410b0e 0x191c04281290412 0x104c31f071e)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,16979255381),(4,119860593524869),(6,119860593524871),(7,119860593524883),(8,702641815212294172),(10,3689691127350883926025),(12,66527433515093),(17,631422266118165427859403776105),(18,1474612),(19,896314743211597958),(20,16107044936),(21,38388007003775638369280070),(24,7647018130938054682027442423013396),(25,6653437518339196800118881595760708),(26,124832438029156795909070918),(27,37783433354946641343717405),(28,3911029531088892821543),(29,12751806599),(32,139102516093015),(34,626467786025512740781800366233),(35,1013428127752904905),(36,8376892688969767052955846304800777),(37,80273342496881),(38,1720444885033271343),(47,950370032562618505),(55,386578382959305066761281567924922548912145),(56,1207024624592855044),(59,140750106263724),(63,17114833103),(64,1085493417432424617),(65,1044958823038181577),(66,2072801),(67,123703179010133),(69,118207835963539),(71,841831266642862133021270769670),(72,124824616379946375282081811),(74,633902075796053850297847906478),(77,139103053717710),(81,14093884496544566468639),(85,1080981019094589574),(92,136905371811912),(96,616563056158103674262595535000),(97,954862087519273109),(99,8412688192242479177875),(100,14647012049144898576388),(101,1153025970829410479),(104,124825649627337670323806215),(105,139104932782233),(107,1143997876692525109),(108,138555177050236),(109,117110606307475),(118,8892344072204908306565),(119,9187469457737461080260),(121,1004404982089474194),(122,16712081460),(123,15638241481),(127,96768164659336),(128,138550613057660),(133,703178657696796512912113115156),(135,314474552120465838824252186644),(136,1121499673456222355),(137,126034354072502719557697556),(138,9445881522748866937005),(141,8302007727800288780421),(143,9187505485976468881481),(146,16711024712),(153,1031448024424554697),(154,139654017458350),(155,9445877012551364354213),(156,13245334269153927553118),(160,1315079681447600132),(161,1315106069726666756),(163,13490004103),(168,76775054659769705311027358),(169,8707908163811694452869),(171,626467786025566774630070681732),(173,1080932088410931287),(175,161631296610310),(180,1153055657777602729),(186,548888),(192,13208945208903181590626),(193,8301953678002321489992),(196,1135011022027219100),(197,17181909221),(198,12483674284),(200,911231467998003576728762228781),(202,140202431152343),(203,13134550210374361653293),(205,4132561611055247695909),(206,140204713124072),(207,123709488275615),(208,16712081637),(209,1433769),(213,139104395632809),(215,131957302001805),(218,13577312602188096593959),(219,10268491804),(220,1044961020316393641),(222,4237311747515620990144027865602393030737117228),(224,124825649438156246720233486),(225,9335083936124767641736),(226,105015374389413),(227,1482927),(229,107598382910852910686052425),(230,77380144857966263972503728),(235,99135754586070623149301765),(236,12483698833),(237,139104395632817),(239,8855419053362740609158),(240,138003206561990),(244,99136086636478846428848196),(247,9150287705672744869909),(248,17046904958),(250,8301940129820044034120),(257,7646782895130054720405976321114141),(258,309519165776233357734404456468),(260,1085491219684499657),(261,8458074322377402419127344983253045),(263,267426484357436314166170918985),(264,103366241058964),(268,1556661),(277,6494042136800291659911),(278,130870721258093759498174490),(279,1153058410180911257),(280,126035202730826948493983789),(281,140753663148220),(283,115465033918161135172050969),(284,604183051560720600715033223315),(291,123705258901528),(292,8301998720048258031644),(293,12685000861),(295,761165517469425716),(296,1008899235532390537),(303,54708505568571483967103049),(305,972894631259168916),(306,1153061708312854694),(310,1153058408905646249),(312,17114325164),(317,507587455961990950705516560388),(318,11745411231),(320,1121528813467656361),(326,623994323798630750735520047237),(328,80273342496835),(330,1148554810285162665),(331,1098977826827509929),(332,16912687228),(333,108311694327940),(334,109411205955716),(335,116008275722372),(336,124804368744580),(337,9445877012549754003647),(339,8191327264453851922564),(342,9445746397715535339721),(345,2150158272584468679683760567369732),(346,12617996332615759814681),(347,77380587593326033307607208),(349,8302007727800557576340),(350,1013428127350202515),(352,73752444949314405024342149),(354,1391682112034029630),(355,139103254290519),(356,1026937276964864197),(357,4237314471934693842526241277829929755719712814),(358,1026932878649892996),(359,1026937276964839556),(361,981897982156275784),(364,5608467797629438206005),(367,131957435981998),(368,5111761501465224958596606862622853),(369,8449599694788474675347),(371,1148541614467653830),(374,113263121064070),(375,117661570228358),(377,8449599694789079015577),(378,1013431426489106600),(379,9003024534998502449353),(382,12685000756),(383,66498779337646440900370566),(387,2576175541247758973851958472359965),(389,1031434827734524057),(392,8301998720047989596184),(396,1564844),(397,77380550699844484099285148),(398,15053020595190753755202),(400,136905372795061),(402,13208620918393929523270),(403,113809252466820),(405,968391028141875336),(406,120406322233476),(407,5756068766864311230488),(408,136905372541081),(410,123709756735703),(412,16913473660),(414,9003029042996780089491),(415,108211478896886720404004943),(416,15385327713541937750117),(419,1153061708312723628),(424,1085491219013378217),(427,13872978480700976848980),(428,1720444885033164879),(429,132506520486057),(430,1720444885033148487),(432,68629144009654251201440942259461283910),(435,128452427041132916653998094),(438,12080586777),(439,136905372737689),(443,108203546837467422681391177),(451,16980090932),(456,2150158270771006118226982751887364),(459,8043730788922128744582),(460,9187564039926839672985),(467,17114800350),(471,9445881502405955821775),(473,594281345004146896828609216646),(477,1409171),(478,28413151353713249686683668),(481,63140865368410444705342629295335899156),(484,16711950537),(486,1711436586065436741),(488,73752555643291296035217556),(489,7859128219849878085719),(490,12544348967910376710164),(492,37178453918299661143810121),(493,15369494709),(494,17114800369),(495,940872212773717115899065573449),(496,136899466231880),(497,1121514514514231428),(514,140204713058493),(519,136905372663977),(520,138546787311701),(524,17114800368),(528,1556532),(529,126035018123768025208995866),(531,131951194325124),(532,8117540287063797563573),(533,16711876789),(534,138552828133500),(535,7822320286348798533641),(544,136905372377257),(546,8449572673190710550681),(548,1013427578130989177),(552,1080989263015370837),(553,77380587633871624093409445),(556,140204712829085),(557,38388007003780587983790142),(559,1135030266232471708),(561,876630),(562,17046683732),(568,1139543212245459132),(571,262472003637517751443241058334),(572,3992004910464290265114664481961371185216765982),(574,959370086871089305),(579,633902075796053850299458519214),(581,9371959417022582866041),(583,17114800344),(584,74960780328980945080451208),(586,54708505568571483497242653),(590,4685981958111276752969),(592,139649050722388),(593,37782326446705681499455508),(596,126034354072506568654004260),(600,222108194734179),(601,1868003),(603,206716307120229),(604,544992185599828041),(605,14020097521898996146268),(606,33854018585804027250196524),(609,968391031296041094),(610,1153060607593390253),(611,257515709381291290243394338823),(612,77380661380308927899893917),(613,886464203882927368394676707396),(616,1062977070777794724),(619,14093884498193834369086),(625,13208620918393862373446),(637,2150170653798176453410861072367660),(640,1425580),(648,13208422760010325221414),(650,115154243088435036375621705),(652,1148554810352140457),(653,15237582624166152822878),(654,124826276857169123925016614),(655,13208337187768711503919),(656,117111478493317),(666,307042983687519092713074475045),(667,500916249433740747871160036878566971506754),(668,900803496478842904),(669,2732147574184601566588560250247401394806628381),(673,131954818097257),(676,60819442221795472521859221434713882694),(677,954846692007116853),(678,1135039063399170220),(679,1135037413527748780),(682,108203030288100962368938063),(684,15301640216),(687,314470321470415540720478142508),(689,66498890031623881197068435),(690,972894630655205523),(693,75264524615086170844102863),(694,131957436039342),(695,139654017433774),(703,1153060609002799277),(704,37783396443447943907213332),(710,140203907317929),(714,16107380848),(716,1878068121400131634),(718,84118344212501),(727,1031441426616492185),(732,9187491968584946090036),(733,810733705035423879),(738,14295670937),(741,138000857333908),(753,8191322758109472555155),(754,8302021239699488178310),(756,17114603739),(765,136904768757913),(769,1117010365533306933),(770,633902378027445694214442565766),(772,1153060608667254972),(773,9408812373322977894601),(775,633902075796053850299458535600),(777,1253478),(778,14094285368042250559598),(780,9445881521099331322062),(786,2072765),(788,1148554810553671849),(794,139104932995241),(797,74958086829595815058268233),(799,1153058408301035572),(804,1751936540138848260),(805,968384432145899668),(808,13208440776058035019846),(809,1842008532686258180),(811,1616842849465696276),(813,15237758272249611034727),(815,3547445),(816,31133234447846165530722324),(817,9924825742699498405954),(818,1751958533056086060),(819,14352044320389790793794),(823,3547417),(824,3547421),(825,8377521569764275185117184251453510),(827,3252517),(829,3252519),(830,279808000370424893023302664236),(831,3350823),(832,14499618272979467206722),(833,14942340130748496445506),(834,31133049971391631775154196),(839,124826092304153396034289690),(840,4686036011203483730014),(841,125359158239381),(842,1135030266232430748),(843,114860497212371975625351241),(844,1148554809278398679),(846,3350841),(847,3252551),(848,981902929958609095),(849,16376045716),(850,136904298799273),(851,8191322758109472555142),(853,1458351),(854,945897415875457571913424764975),(855,1148557009912430780),(856,812155769087243837049380831240),(859,3449161),(860,3481929),(861,3514697),(863,1026900988382969956),(864,14610298737421724516418),(865,900800198816596040),(866,954843394345042004),(867,1134987379439861884),(868,309517654655861357337215934537),(870,1121517267924459668),(871,3449173),(873,8855464086055177527368),(875,126035128867289459990233148),(877,3137879),(879,3514711),(882,963850593599782998),(884,12618036865013211799574),(885,80273342496870),(886,12544240884268099321929),(887,684627416702812184),(889,15385147564608570695757),(890,3449189),(891,3481957),(894,3121511),(896,3449191),(897,3481959),(900,122060220833993),(901,1878069770868924493),(903,487305287043602413890328299680920874065986),(907,37783396443444093938540564),(908,86320186384471),(909,123155101302916),(910,1860053722890649650),(911,122060220711091),(912,657604719426961424),(915,168),(916,7221171720671603320452872726536260),(920,15369412777),(921,13134590746619634556996),(923,3481969),(924,1008905282778734613),(929,13134644792563942072388),(930,131956495745054),(934,16107044894),(938,10268778629),(940,972895726811005060),(945,140204444491991),(946,2535581006341135292618279110483997),(947,12544348975607361216585),(953,17114833134),(956,1031445275377049801),(957,1117012568181407864),(965,122060220833945),(971,1031441426146336915),(983,8296352310013454361379438493581316),(990,1144037465621373086),(991,711649014467035166),(997,140754200223945),(1001,111225344864159681416372293),(1002,13208413748962578186278),(1003,13208413752811003355174),(1004,309517654655852345189689081929),(1005,134704671678632),(1007,12685058217),(1008,8449622216635707965641),(1009,140204444410057),(1010,17181958366),(1011,1032479775865302696978226421780),(1012,7708197100478707265419444872773700),(1014,66527970369603),(1015,9408961005855583174825),(1017,140204511600799),(1022,131956697145449),(1023,309519165997544756919495245870),(1024,16711852233),(1025,115465033918169381509677135),(1029,16712081641),(1039,6678405983748827086872),(1045,9445818460804647592017),(1049,9371972920119111884869),(1053,125357748330601),(1055,65289927305010855410024617),(1057,8855464092651978825812),(1058,122060287959199),(1062,1116972980930379896),(1064,77380144799411771899838671),(1073,12618144960200965808201),(1100,31133566511758590756855830),(1119,13134550211474074664996),(1121,1711436585125773371),(1123,1286174),(1132,12618036868861838114889),(1134,1720444885033271358),(1137,3416421),(1138,279807698323500494243930701892),(1139,3383639),(1140,3416445),(1141,16040476847),(1143,37783433336941040001228877),(1144,3383679),(1145,3137917),(1146,38388006882168002063015965),(1147,5030428809146035444571228785328188),(1149,7969952822025367494789),(1150,314474553079800153585719410768),(1152,17249017980),(1154,586815014419263926450411569160),(1155,13208364209916567396422),(1157,119305065267224),(1161,16643981342),(1163,1253406),(1166,119307279958088),(1167,7221142000137944994869303342424100),(1168,119307279974472),(1171,1153058408301666473),(1174,3416405),(1175,73753182891143743537709225),(1176,1720444885033402462),(1177,139104932864216),(1179,968384434159108228),(1181,1720444885033402430),(1183,999917878962102407),(1184,125359358943337),(1185,309521886228302928163606331430),(1186,136905372737737),(1187,99136086627470547662479430),(1188,12483698857),(1190,314474553079809160784370073648),(1192,1121530462131003561),(1193,9445872508951536042172),(1194,1153060608666992819),(1196,262470492037476332793191841836),(1198,11946762375),(1199,1103491867922202676),(1203,1153060609606779061),(1204,2089138),(1205,12752068743),(1206,1556627),(1210,7969952822025031950489),(1211,2924885),(1212,139104932864213),(1213,972895731106521223),(1214,8855464059666629992472),(1216,38388006967746293205270608),(1217,3514709),(1218,32038674276312695781498884),(1220,14228332628),(1221,14362550358),(1222,1085495064887853192),(1224,3449209),(1226,3383655),(1227,140204444410069),(1228,14093884496544566591535),(1229,1711436585126027349),(1230,8892402627797768077488),(1231,1153060608667254963),(1232,22885113960),(1233,1044934630963486856),(1235,4612231011163079073852),(1236,7969952819276588228756),(1237,136905372795093),(1239,8560320698775009566884),(1244,462804790492092631454458246583918480490502),(1245,623995533130310267332200071364),(1248,12581147876616525348872),(1251,1148555359906676908),(1252,1711437685778645084),(1253,1531278304836354068),(1254,140754200363189),(1255,12544200349122673680409),(1256,810733705034899477),(1258,3121493),(1259,114860497212360430753120276),(1262,134153036538020),(1263,1031442526463664276),(1264,111225344864161882049978405),(1268,37783433354950489835978772),(1269,15200680126069894455316),(1270,13171245513746675957780),(1272,1099001466528628764),(1273,2924873),(1275,1098981675319574661),(1276,1148541614534877394),(1277,16980582632),(1280,84121163128919),(1282,11946786982),(1283,140754200338601),(1286,2105589),(1287,7379409246058533036055),(1288,115465624213973144286584926),(1289,136904768676053),(1292,14020088513050473963612),(1294,14020088513050473570349),(1295,136904567357609),(1296,134705074340055),(1297,314474553079800153585719427120),(1299,126035128867289459990429732),(1300,1859774),(1301,103367843513964111937658905),(1303,12544348967910376710169),(1305,1153058410180911319),(1306,14093884496544566927454),(1307,12544348966810663755796),(1310,140754200305877),(1311,16711950549),(1312,16443228326),(1313,136905574064343),(1314,136904298913973),(1315,3121509),(1316,1607853794636169276),(1317,102762421323924269040902169),(1318,1013430327178879174),(1319,118761685827731),(1321,140204511600855),(1322,123709488251078),(1327,136904567431369),(1328,38388006841633956014825492),(1329,38388006841633956014825497),(1330,1032498818955718821412696924228),(1332,633901773675297423283573186764),(1333,13356122247),(1335,267426484283635815526437519368),(1336,38388006967746293204910118),(1337,9150490364358582894712),(1338,999917878962184360),(1341,38388006967746293205008422),(1343,122060287959187),(1345,85837127803408787481796628),(1347,14020088513050473963580),(1351,841876607301413200737071677508),(1352,4686036011203080978492),(1353,136904298635417),(1359,17114218662),(1360,4686036011203080994878),(1362,123709958054101),(1364,103366240837765),(1365,103366240018453),(1366,9445872513900143747260),(1368,117661972086867),(1369,70125999545371894375547016),(1373,140754603122926),(1374,108202919607636519171989542),(1375,14020088513048594579485),(1376,1153061709118161007),(1377,139105066721452),(1378,13208364209916567396390),(1380,8449568167941815607444),(1382,516135),(1384,11946737727),(1385,8449622216635707891860),(1386,13208332683068834390054),(1388,2089141),(1390,8265145769249046364316),(1391,38388006850642804537008153),(1392,108203546837467422882717769),(1394,16980091054),(1395,16175145189),(1396,1008923424788226182),(1397,1360031),(1398,107599010140684363212816420),(1401,14093884498192089202719),(1402,136901815607460),(1405,1126034062563754162),(1406,968373436022988947),(1407,12544276913065118244884),(1408,1458335),(1409,1482911),(1412,65289669037080275546341511),(1414,1153058407294771353),(1415,140203706269886),(1416,1720444882952609823),(1417,5192923329947888899567644306800796),(1418,12544240884268099248148),(1419,3137817),(1421,1103503968993730758),(1422,14020097521898996146236),(1423,1711436584052031547),(1424,1711436584052023325),(1425,1720444884831576111),(1426,17114169513),(1427,9150485859658302169097),(1428,12618036865012607426579),(1429,140203907596469),(1430,4464607518978239930406),(1431,13134568226422474448964),(1432,13208337187768912715823),(1434,125906699329705),(1435,123155503849525),(1436,16980025492),(1437,16980025508),(1438,140754602655920),(1439,119688268305299409180672066),(1441,8560262142083443753095),(1443,108312969494662),(1449,1720444884026376251),(1450,5111771402567281864138860839272596),(1451,3088743),(1454,2271899778577775274351287710793772),(1456,140750106263727),(1457,140750106263711),(1459,140203907596460),(1460,7708197100478522779962659396091940),(1461,16175145161),(1462,14295670941),(1464,886432171481282662989499785254),(1466,136904097587413),(1468,107598567378292548068548676),(1470,14093884491596093415511),(1471,959376134184804486),(1472,15385147574503101579341),(1473,16174760113),(1476,959366236432547868),(1479,968391031363379333),(1484,9445881521099398168751),(1485,107599010100150317097787465),(1488,1148538315999994054),(1490,1153058410180829337),(1493,38388006967746293205024828),(1494,13134590746619634556964),(1497,8449568166842304110745),(1498,99136086640974748669124625),(1499,206716307038281),(1500,1482918),(1503,109962438058089),(1504,13208765033582005379110),(1506,1148554809546907801),(1508,972875386315767943),(1509,16980582616),(1510,1728702),(1512,206716307120201),(1514,118761685328007),(1519,7969961829224555274374),(1520,972895731106513030),(1521,13208377720165357969481),(1522,1080947481573662744),(1523,1008923426667438233),(1525,6973441285742484324444),(1529,16040575151),(1530,27649843304),(1532,118761685950662),(1533,9003002018649834406021),(1535,9187469459386929922181),(1537,131957436039335),(1538,12618036868861838041110),(1540,12544200348022960726041),(1541,139104932782293),(1542,14093884491595489370191),(1543,1458348),(1545,77380439978843247753101464),(1548,1148555359906414781),(1549,1121530463204860105),(1550,136904567349449),(1552,9445881516150320775343),(1553,564568362224612321417430114342),(1556,846776246755074181),(1559,136354542321692),(1561,77380144848956865694474416),(1562,1031427680908943508),(1564,972895731106242695),(1566,8449581680390569533588),(1568,118761685926095),(1570,1121499673456427156),(1571,14130701413602044952646),(1574,1139528917520589001),(1576,138003609223383),(1585,1121528813467664553),(1586,1153058410180829385),(1587,77380661380308926490812592),(1590,534855084371945943980223701127),(1591,206716307021897),(1593,1360019),(1594,72846340934460285912645768),(1596,140754200207513),(1597,126035018141776923609833493),(1598,109413353537668),(1599,2089126),(1600,24093073512),(1604,139102516584601),(1605,139104932765849),(1606,125906229469332),(1607,13577312604388730724423),(1609,32519615815150316170870776291770212797987491790892),(1610,72241877984119475637133508),(1611,9371954918371362455710),(1613,16644251768),(1614,981897982155882520),(1615,1013429776953188487),(1622,99517480599700),(1624,107598235323386772274618404),(1625,218256145440774),(1626,1153058408234393753),(1631,139104932864215),(1633,888872384004896720123672952885),(1634,123159933731020),(1638,954848886466486293),(1639,262471399174598936929398964252),(1640,113945944521174806136946767),(1641,16643981336),(1644,990909029500002437),(1645,66498890031625530464845957),(1646,12618144951404268347417),(1647,113263121064103),(1648,9150598439203626524757),(1650,12544240880419607224340),(1651,134705074331846),(1653,1711437685778645052),(1656,1711436585125765173),(1657,14093884498193834369118),(1658,113945870734198511432958029),(1664,140754603163870),(1666,257522056758420681496339882004),(1668,123708480487448),(1669,1121524411662205030),(1670,245784),(1671,126035128804232467466305562),(1672,1253404),(1674,15033638940),(1675,15032614936),(1677,37222765392544992020978127761417830536),(1678,9445854454962083921944)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722917 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21ca15dc4010575 0x921b2c885010e 0xd4422443959656 0x59c0e48aba8783) (w 0xeb41a8822305ee 0x2b6405f85bb03f6 0x484096849304ee 0xf0409482ad0576)) (q (w 0x60c18f83230412 0x59e014864703ea 0x170c14b831902d1 0x191c3fa836d03e6) (w 0x59c014812d0efa 0x7d63ef836c8307 0x10f40f9853b052d 0x2cf4147886b0632))) (q (q (w 0x21a439887df10ba 0x1fd40f3836d010a 0x191c3be81290f42 0x59c0c188570052) (w 0x90c2c04167825a 0x88e4b587268413 0x92156cc3918fd 0x33c44ac436d8b8a)) (q (w 0x11265b680248783 0x18f40d58257056d 0x124e0b3885a856f 0xfaa0dcc1b91669) (w 0x2c0c01243098612 0x9a41358958893f 0x25ec5c483ce894b 0xf3e2e183a907de)))) (q (q (q (w 0x223c21683d31011 0x21bc4a0801887a7 0xf92253c5c10b86 0x220455084670612) (w 0x268c4a0859f094e 0x7cc607850b052e 0x1fec10c83db04ce 0x124c0b38029113e)) (q (w 0x2b644504219804a 0x866012821902ce 0xa8e13b838b0545 0xc3c02983270add) (w 0x4c463e83930b0e 0x2c4c64480db078e 0x56413b853f0546 0x2d845b181030d26))) (q (q (w 0xadc4fb8471051e 0x95c59d8b3903b6 0x86431e85bd0356 0x59c014802503e6) (w 0x142c04a41038926 0xc645c1853f0e4e 0x9bc014863d0926 0xa431e823304e6)) (q (w 0x6ae1638880812b 0x1dfa04ac6250129 0x287c39341db9312 0x53e0a787268433) (w 0x215a12bc0031101 0x27541ef411f823e 0x149427a87d88547 0xc2635a8bb4856f))))) (q (q (q (q (w 0x149421e82a31495 0x45613b81148547 0x9208fc11f10d9 0xd7c25e4327939a) (w 0xe2e0d6854e86bf 0x149447188e90fd1 0x14941218b688727 0xea41f883ca878f)) (q (w 0x28741e043df8b6a 0x10f41ec80368783 0x82a1ecc4f50a4a 0x14941c987e70772) (w 0x95c437420b89ea 0x149415486d684af 0x65e0cb8c928773 0x1bd425f8593056d))) (q (q (w 0xeac1e842b78e76 0x11c6622802487a3 0x124e21e809913d1 0xe241c18c9f072d) (w 0xd0c029839a894f 0x77a029c30d0626 0x12ea0efc00f001a 0x2aaa15bc525056e)) (q (w 0xee43f38aed0476 0xee627a82a911c6 0xade15484f5056d 0xa8a1cbc00d072d) (w 0x11540ef42a389ea 0xe240ef4447888e 0x11562b881248713 0x12045104295852a)))) (q (q (q (w 0xa5428487ee897b 0x135624d8d00897f 0x36436980370bae 0x21641cf8003049e) (w 0x215c3d084bf07ee 0x14342818a3d0252 0x18ac14a84e50a12 0x215c2018a1e852b)) (q (w 0x17e458e843d10ba 0xa5443585d90486 0x281c24c8a1e897f 0x136600d82b28933) (w 0x13041278437087e 0x12bc25d85550e66 0x126442e86d309ce 0x238c4308829097e))) (q (q (w 0x1d24380874711d2 0xa5443585d9146a 0x1266233885f10ca 0x10f421b8c8f09b1) (w 0x12ec32887330982 0x217436984e7095e 0x287c43288611052 0x11ec23f82d30666)) (q (w 0x1cdc24c885907ee 0x1d2c47188e90e02 0x176451a87470e92 0x217c432886b0f42) (w 0x2c72169c467052a 0xb4a199ccf311e6 0xb4e09480d90d4a 0x15dc2bd83370cf9)))))) (q (q (q (q (q (w 0x215c00188588933 0x9b41698979197e 0x9b622a82d30c6e 0xb4e3228a0710b9) (w 0x12fe24981290f41 0x115443282d30a4a 0xc1cf80d90bb2 0x100c485885910ae)) (q (w 0xa5443585c707ee 0x318c36984be88ab 0x17641cf84b508aa 0x21ac42b800301b2) (w 0x28845214295852a 0xa5442c845504da 0x9b651f82d31a12 0xeb425342958d4a))) (q (q (w 0xafc09987e1062e 0x81e1038a8685a7 0x14342e98a0d124d 0xc1ea841088ab) (w 0x54e0d2815287ab 0x29a212ac2550049 0x2f8c04743238646 0xfbc2b144bf8b26)) (q (w 0x27dc012445788ae 0x13861728c6c89b3 0x141e29489e10981 0x9201ac2d70069) (w 0x29d41f240bb8176 0x7de0fb80248a2f 0x149e2ad8b230af1 0x275a294c63d0afd)))) (q (q (q (w 0x201a299c6d50e82 0x19c407e453b8a0a 0x922a0c43d0a66 0x84c0124145828a) (w 0x85e10b80248427 0x9210ac2150049 0x2d4012425384a6 0x8461088024816b)) (q (w 0x9205fc1fd017d 0x7f406240b7816e 0x2a60548024818b 0x92052c0a50049) (w 0x2c401240ad815a 0x2f605e80248163 0x922adc5b70049 0x170c01245638b7a))) (q (q (w 0x15ee2e080248acf 0x920a5c14b0049 0x53401241f383e6 0x5560aa8024829b) (w 0x92130c2610049 0x2bd4012457d93ba 0x160e56c80248aff 0x922c3caa90049)) (q (w 0x2a3c012458f92ea 0x71e0e380248b23 0x920c4c1fd0311 0x2cec01245a394ca) (w 0x31e06380248b4b 0x922d6c8fb0049 0x259c01245b7986a 0x170657e80248b7b))))) (q (q (q (q (w 0x922e1ccb50049 0x323401245c5971e 0xbfe17f80248bbb 0x922f0cbe70049) (w 0x2dfc012425f84be 0x30e0fe80c28bd7 0x922f8cac30049 0x1a8c01246239772)) (q (w 0x19360fe87388c5f 0x92327c1fd13a1 0x32b40124655903e 0x197659a80248cb3) (w 0x55a336c9f10049 0x304012415783fa 0x11f623e80248183 0x9214bc2970049))) (q (q (w 0x124401241c38386 0x10a621480248923 0x920b4c1690049 0x1594012467d948a) (w 0x36e06d80248acb 0x921edc3db0049 0xecc01244418882 0x16ee0fe85ba8767)) (q (w 0xe62343ca930049 0x40401241fd83fa 0xe662e580248203 0x922e5cc290049) (w 0x6e40124495892a 0x10ae21580248373 0x92190c3210049 0xf3c01243d387a6)))) (q (q (q (w 0x4460888024879f 0x92185c30b0049 0xc1c0b340258772 0xee621e825f09d2) (w 0x6e432e84e517d5 0x220c1dc88848373 0x180c2c1848b0372 0x4a4124843d0e4e)) (q (w 0x20c444385c7025a 0x6e6042842d10da 0x33444cd86ad0781 0x1c9447485d90a4a) (w 0x1cac39b872311e2 0x82621e82088773 0x122e23a846d0949 0x11da1dcc70b0771))) (q (q (w 0x176430888dd06c6 0xd641ae82fa894b 0x171c096860286bb 0xa5c18c81688b8f) (w 0x171c2b381f30ff2 0x5a644586470372 0x1c9a2e3c53b1375 0xe0c1c44603852a)) (q (w 0xe26475856c8707 0x10c421e877910f5 0x176458e85f91156 0xecc2d48c3c8d13) (w 0xc3418b803d0bd6 0x291c1e143b38aca 0xfbc30543c3965e 0x7c14e460b8752))))))) (q (q (q (q (q (q (w 0xeb4253830d0b76 0x1f8415f82d315a6 0xccc3c242d38266 0xbc40b382250f0e) (w 0xd4440344a78486 0x22ac45b83330052 0x1de41788243094e 0xea415c842901de)) (q (w 0xfd453f8467014e 0x8943c843518576 0x31341a888d3094f 0xea415c842901de) (w 0xd4615d83f5014e 0x3bc1a880d711a9 0x166c52982b90852 0xfd405383a905ee))) (q (q (w 0x8943b742f78576 0x29c17b87b306a3 0x10a407782bb08ae 0x29e1d483f50572) (w 0x12c08d8cd906a1 0x1eca077c2f102ce 0xf3c077884d0236 0x28fc1fa83a912f6)) (q (w 0x166c52980d681df 0x12c66c8bfb0b8a 0xea44bd82f102ce 0x166c5fd40d787ea) (w 0xea446a884d14a6 0xea44bd80d7147e 0x29341c140d787ea 0x171208dc3f519b6)))) (q (q (q (w 0x234c3638cd9094e 0x28fc1fa83a912f6 0x1bf458e42bb810a 0x8943c387850ca2) (w 0x33642e282d10486 0x59c2b8804b0236 0xea44bd877905e2 0xaec06b80ef07ea)) (q (w 0x1a2437e865085ef 0x201a1a8c8b705a2 0xbc41a8802901da 0x90c3bc88ab01ae) (w 0x213415d80ef0b8a 0xfd41d4897b05ee 0xe3c08d40d7947e 0xbdc42680d719b6))) (q (q (w 0x28fc1fa83a912f6 0x35c05382bc81af 0x29c22582bc814f 0xea402381de81af) (w 0x3b6053844b0886 0xbd2023c3a9008d 0xa7414d830d0a16 0xe3c023800d0012)) (q (w 0x110c22580d701da 0x2612023c3f5014e 0x289c1c98b210036 0x1042053c52511d2) (w 0x19042e140038006 0x3b61218abe81af 0x18ea077c2490f65 0x11cc24e411b88e6))))) (q (q (q (q (w 0x45631381148493 0xaee27784af0ec9 0xbd627785250d91 0xbde0f983db0439) (w 0x163214bc567052d 0x1e0444587f903ea 0x135460941f59316 0x18a428485190b36)) (q (w 0x2e43fc82f10c62 0x222c4c581f5111a 0x2be0578ac88173 0xe5a0fac34308c1) (w 0x24bc189834506d2 0x102415f85bf0a0a 0x1e5c02f83ab0b52 0x77a02fc7270b5e))) (q (q (w 0x4cc2258c9f1612 0x109c02b82f3057e 0x102402f82c10f2e 0x10940fa41df8b7e) (w 0x13841f4830f088e 0xd1602b840905d2 0xfc1cd807d02f9 0x2ecc18986950686)) (q (w 0x15c3938505008a 0x1e5c21381df068a 0xbcc2df84090582 0x11615f805f015e) (w 0xc5c18680570539 0xc4c174844480fb 0x102402b804509fa 0x55a0efc727057e)))) (q (q (q (w 0xa84189846100ca 0xe3c0ef829d065a 0x11427e807d0686 0x163c05782f30582) (w 0x16fc3cb840900be 0x2041ad4045857e 0x1c9a02fc2bf0e4e 0x18c45cc407d829a)) (q (w 0x2be2ee87268103 0x85a0abc65d0e4d 0x79c39341df815a 0xb8c227889c83cf) (w 0x1c9c02c8061109a 0x9d447b88d480b3 0x90c514826704ee 0x112c22688d31376))) (q (q (w 0x14141d982d30862 0x11c1c18727111a 0x17c15f85bf0266 0xa7602c87b3008a) (w 0x18c177839b0619 0xb0600587270e12 0xb04426803d00a5 0x1a54212853b003e)) (q (w 0x16a461e83cb08c2 0x16402f82bf0b7e 0xafc2df85c7053a 0x5cc03b405380be) (w 0xf2c39386010bfe 0x840d48a73075a 0x16fc29d89af099a 0x15140d84077857e)))))) (q (q (q (q (q (w 0x303c572816b02de 0x18c03a81a3043e 0x16a461e801f0e4e 0x16402980770b56) (w 0x68c0a4850080a7 0x1c9c1a6850509a2 0xafc2df83ad0796 0x186030872680b3)) (q (w 0x14e029805914e6 0x14e02984011139 0x277c2e280ad084d 0x7cc63e405980be) (w 0xc5a005c00b000a 0x100409983830a76 0x14c02f82bf113a 0x18e0f2872680a7))) (q (q (w 0xcd203ac3ff0a2d 0x6d4288407787ee 0x23c44ca85530a4e 0x5ae39587370e46) (w 0x5be23684750639 0x5ce18283530d41 0x1c9a0d1c51f1331 0x301444641b583aa)) (q (w 0x9b43fa41e590ce 0xa7623d877a84db 0xb06666864f0efd 0x8520b4c1691119) (w 0x842169c563070e 0x1ca42c842e38296 0x238c49682a90b46 0xc16592872685e7)))) (q (q (q (w 0x1c9a09cc1390ca1 0xc5e2e583138296 0xd642ae846f06c1 0x1e0a196c8f111ce) (w 0xd163c88343810a 0x1c9a1a6c1490e4d 0x2fec05f43518c6a 0x16840f981fb04c6)) (q (w 0x112c3938129107e 0xea419a8c41193a 0xa5a1a9c3ed008e 0x4a4197429783e6) (w 0x2a1c3938297065f 0x23a44c88c6f0306 0x1e0457987470e92 0x1dc418c826706a6))) (q (q (w 0x1e4c3c285d904ea 0x1e0c1a1879104ee 0x28fc3c141838f1e 0x13fc24341838306) (w 0x191c5c1853d0e4e 0x1e345f2845a852f 0x1e1c51f878f052e 0xc641a187910306)) (q (w 0x1e4c133827304de 0x32720c1c78304ee 0x13441a58297866a 0x52428281b10106) (w 0xa5a19ac3f51292 0x141419a80830a8e 0x23d43b7824b0e4e 0x1c9a14bc79107ea))))) (q (q (q (q (w 0x29fc49f86ef051a 0xa361fa829708ce 0xc44146857102cd 0x1dfc1788a5f0f1e) (w 0x4a4076876e851b 0x1764308874711d2 0x15445738584852f 0x191c5c1853d052e)) (q (w 0x1e4c1a183db0f22 0x99c137831904ee 0xa5e3c181830efe 0xcc38e83b70bf1) (w 0x12c434f81ed047a 0x1a0c36089590ae6 0x135c4cc86110782 0x23a447886bb0d2e))) (q (q (w 0x1cb423a846d125a 0x2f4455087250e46 0x21c14b878d09f2 0x9d43b8878902ea) (w 0x1e443bf85d9031e 0x1e0c146877d096a 0x1e4c1a1818307b6 0x9cc137831904ee)) (q (w 0x9243c0403384ce 0x16cc52187870f1a 0x1df4019878f0342 0x99c1ed8783051a) (w 0x1e4c18c826f04e6 0xd0c13a877104ee 0x10f425d40338306 0x4a43a3876f11d2)))) (q (q (q (w 0xb5c1de426f89ae 0x1e1c140878108e6 0x10f4154864f0e4e 0x110406042818ede) (w 0x494094828105fa 0x1dfc3c3826f0f1a 0x3b424a40c18f0a 0x1c9447481290ede)) (q (w 0x15c40b384f70b92 0xee4392426f8efe 0xa3626b87868503 0x1e240ba82810b91) (w 0x1cd4478828c8503 0x196432a843d1432 0x7cc2ec814512ba 0x1e344be82810e4e))) (q (q (w 0x1764060878f04de 0xcc3c187850efe 0x1dc41a187910306 0x9cc13a83190f26) (w 0x72a019c26704ee 0xca422e40c189d6 0x2144404183863e 0x9be2f087268397)) (q (w 0x1c9a140c0b101c5 0x944393428d82fe 0x3062128c0070502 0x7540bb83990392) (w 0x9c4393814b00ba 0x52e058825305fa 0x52c0e4c2e30e4d 0xe1c0e4414b8162)))))))) (q (q (q (q (q (q (q (w 0x125468b41c98162 0x35410881551126 0x7540bf42538162 0x1c9c272815500ba) (w 0x10f424a8a911126 0x8ec12a82fd0f4e 0x22840e4810104a6 0x24841ff889d0296)) (q (w 0xdb44c5886f04a2 0x13c4375405d825a 0x55614184208297 0x564325825f10b5) (w 0x1c9a0acc8930422 0x15ec0ac817f828a 0x10f40aa8211042a 0xb4c080886f1a22))) (q (q (w 0x4b438d80a503ee 0x56602e898b06da 0x22742e1828b0221 0x174096871b02b2) (w 0x154393405d9316 0x56628187268223 0x25620e4c3ff0855 0x8fc122847508da)) (q (w 0x2a443488cf502d6 0x176421e85c90702 0x1c9a0b5c55309da 0x23a425d88930616) (w 0xfa42338cf30e8e 0x5d40b5885b05d2 0x1d7c48b889701aa 0x2274688843d0256)))) (q (q (q (w 0x6f20b5c8950392 0x9140df88e91702 0x1a445508725047e 0x97c5db84f11522) (w 0xb3a0dec5d9087a 0x15c270831509fa 0xd541b581bd10b6 0x5d41f38151073a)) (q (w 0x225444b800501aa 0x1ef4233886f1136 0x34440b5860d07d2 0x21bc0e4889d0232) (w 0x325c628400b8016 0x2eda0b5c953155a 0x224c17981bd8e4a 0x13c430682eb02d6))) (q (q (w 0x1ef456e85bc82d7 0x22520dfc3e903c2 0x21bc31e81bf02d6 0x12420b5c3870c1a) (w 0x251c4498727029a 0xe04168803d007e 0xa1c210403d90b6 0x1cb435d803d037e)) (q (w 0x5ac44d84f90b92 0x2274306886f10b6 0xb3c2708d1a807b 0x15c17480050386) (w 0xba41f487bd0e4e 0x18340058101007a 0x1d7c08c81230392 0x160c450400b8256))))) (q (q (q (q (w 0xdb44c5805d0016 0x22fc47181bc8017 0x16dc449803d8552 0xa0c108813b10de) (w 0x72444e88950e4e 0xfc2788894807f 0x262c1b681c9113a 0xfe00580df1242)) (q (w 0x84409d84f10079 0xf403e8892807b 0x24c13d403d8422 0x1bc6628767013e) (w 0x122424686711306 0x308437d86f90996 0x143c45f86b50dfe 0x5f415484af0952))) (q (q (w 0x5340b1813b1126 0x2a4445087270456 0xa2408081b3087a 0x8ec1c382fd0516) (w 0x5d444a84f1007a 0x245c44b802f01aa 0x2274095875f1a22 0x37c070803f0392)) (q (w 0x21bc00583fd1242 0x4b44c5805d06da 0x21fc376886a8017 0x2a444d089a7115e) (w 0xfe1ff8a1e807b 0x21ba02bc5b70e4d 0x864449405d88a2 0x7cc238889c8127)))) (q (q (q (w 0x27c137805c813f 0x15e09680570016 0x7cc23e841501c5 0x1a202ec00b07ae) (w 0x7cc5e48c0f028a 0x17407082110042 0x8602b80f50256 0x15c402ec1031139)) (q (w 0x15c010833105e2 0x52c3614021825a 0x1a602988aa80af 0x7cc01086ab05f9) (w 0x1c8c4ca86728043 0x27e2a985c905ae 0x172080c40f0e4d 0xbc4096805d87c2))) (q (q (w 0x58e2768018828b 0x2a0b5c41308a9 0x5ac45541b3849e 0x2c0b181b309ce) (w 0x26240a287270616 0x21ba0a2c021016a 0x5ae0968021016a 0x37e01080df0855)) (q (w 0x2efc02a814d1319 0x6427285431076 0x2c400588670d86 0x5ac0a28021014a) (w 0x12e444e414581be 0x4b40b580df028a 0x53445140df8016 0x150c02a80df131a)))))) (q (q (q (q (q (w 0xbc427b814b0e4e 0x139401080a50162 0x150c18588a280ab 0x37c44d84f30e4e) (w 0x1720a2c00b010e 0x21c02a81450ae2 0x15606f88b70016 0x2c02a824f0e4d)) (q (w 0x2c06f88728017 0x22543438021016a 0x342c393400b81be 0x17ec5e288a307b2) (w 0x6dc1cf800b112a 0x8468e87268043 0x216a010c62d01aa 0x18b43938295161a))) (q (q (w 0x1760d0841880ab 0x2d646c8467074d 0x28451b86cb11ce 0x154010839f0016) (w 0xe7c53040219a22 0x344402ac0a10486 0xaec30140df8016 0x191411785b3115e)) (q (w 0x8406f88a11176 0x234206fc00b1a22 0x1541da88a103fa 0x3444005802101be) (w 0x1562ec80ec8043 0x37e3d581390f51 0x15439a851d1129 0x5741f382d101be)))) (q (q (q (w 0xa1c2728221179a 0x1d42e885d308ce 0x2c2ec84550fb6 0x216c60e83e107fe) (w 0x844c5812d0246 0x4b41ff848f1142 0x1c9a03ac0211316 0xffc080403f807e)) (q (w 0x228206fc0211316 0x226a0a2c6450c5a 0x22543d388930576 0x2c0f884bd0246) (w 0x2e942d9807507fe 0x404010898b028a 0x52e010898b07fe 0x4b444a82bb1a21))) (q (q (w 0x37c2ca80750016 0x53401f88a8829b 0xfe06f80211316 0x225445185b31485) (w 0x23a402a8d1081bf 0x52c0058cf30e8e 0x262c0a680df007e 0x149c037416b8042)) (q (w 0x1cf433888f10e6e 0x1541c087410e6a 0x225c3af8243087a 0x4b40958d110b3a) (w 0x3540ba816b08ea 0xfc27785d90016 0x262c0a680df00ea 0x8648b814b0042))))) (q (q (q (q (w 0xc4c580d30671 0x254439340218042 0x26246458338807f 0x844c4406f8042) (w 0x8451f88928043 0x102c50f806f0a4a 0x90c68840758042 0x2c03787350bee)) (q (w 0x11cc3c5898a81a7 0x23c46798467122e 0x1764010807501a6 0x1c9a037c72700de) (w 0x28fc44a40758a1a 0x402037c06f0042 0x226a069c0210816 0x8403780d3147e))) (q (q (w 0x840a28c7880df 0xab43ac402180de 0x1fec0a4817680df 0x4b41108319050a) (w 0x24dc64b83cb059a 0x30e45fc8c410f7a 0x1d64096806f07ca 0x2fe2037c1190656)) (q (w 0xcac03785a118fa 0x34e0bd872680df 0x6c206fc22916a5 0x26438b414983c6) (w 0x13bc27c88b68297 0x5ae043877e829b 0x5de0f9895d0e4d 0x15f20b2c1650e4d)))) (q (q (q (w 0x1d0c45d417b82fe 0x6c646b88d1115e 0x6ce36380850e35 0xa0dbc38f0705) (w 0x139c2aa41bd945e 0x20613c8080837f 0x83a0e1cadf0005 0x11c2f241c989d6)) (q (w 0x7861d885e283ab 0x2d72044c0890471 0xa4c15941e38a26 0x7f6274854883e3) (w 0xcb20b9c30102e5 0x17bc63d420f85ba 0x93c25788990182 0x238c45f86850e4e))) (q (q (w 0x13ac1cf86e90db2 0x1c9a10ac2a90006 0x5c439341dd83ba 0x196032872682e3) (w 0x1c9a02dc05b0e4d 0x584393405180a2 0x5b60b6872682c3 0x1c9a0bcc1790e4d)) (q (w 0x1f4269417d82fa 0x79c0be407d8af6 0x12c11281028453 0x8be5ab8ad48457) (w 0x109c40585b50b9d 0x8e64268643109a 0x1c6a127c2770465 0x2b9c03e4251825a))))))) (q (q (q (q (q (q (w 0x94e12882d880fb 0x95612983e31099 0x8e2137c80b1355 0x9443778427044a) (w 0x1afc2758d048473 0x1b1404e84270342 0xb5c12886ef0472 0x1b94375804b024a)) (q (w 0x8e6129884d04aa 0x94e320880b0ba9 0x2134213823901e9 0xf2c24b82a681eb) (w 0xa6c2b383a907da 0xa7c52a42718472 0x1b4435c82f905a2 0x13c04c843d078a))) (q (q (w 0x4bc09487210022 0xaa417880570366 0x1afc11582710d8a 0x94437780f500fa) (w 0x109c14d82a10472 0x1ebc38840118e36 0x265438781fd074a 0x15e4738b2905ae)) (q (w 0x28ac38d81210f7d 0xbec0eb833f00ae 0x265402486bb1736 0x1c8c39688e311ce) (w 0x6cc02582910e4a 0xb5c35f84af09ee 0x944377822b0dd6 0x31bc00886e501ea)))) (q (q (q (w 0x94437786bf0456 0xa8411c807d01ea 0x42025c4270536 0x2a0a008c75518e6) (w 0x1e1a02bc7b303de 0xb0c170407d8042 0x2dac18a40f5829e 0xaa41e141b380ca)) (q (w 0x11fc14e41fd887a 0x136c0dd80388457 0x26542a984d709ba 0x144c11e824111e2) (w 0x946507877c8377 0x1063c880410efd 0x8845e68c3917c1 0x38c059898884e3))) (q (q (w 0x44403740b38eaa 0x9ee5d08cc484f3 0xa062e285650e35 0x2ec4d483d11989) (w 0x19407142858ace 0x331424683e88513 0x1f5a145c1950d42 0x25a40ae85a71582)) (q (w 0x224a148c27718fe 0x1d40ac885b0182 0xa560b28c7e8527 0xa5414bcae901c5) (w 0x2f7c5fc429b80ca 0x1f5437e85fc853b 0x3dc0b988930a46 0x3140ee8073051a))))) (q (q (q (q (w 0xb440fd80270a02 0xf9c4b4815d02c2 0xa5463f81950516 0x117c121843d0512) (w 0x21bc010889d113e 0x1ba039c00b0f4e 0x1be1d483b50166 0xae421481f5061d)) (q (w 0xea45d08cc5189a 0x12cc19e40b38c16 0x16404d81f716aa 0xba417f89370bd6) (w 0xea42b385ad0166 0xc0c13d40598c16 0x51c140860b0572 0x9a401c405980b2))) (q (q (w 0x136c26e84d70d5a 0x154c37f87150e8e 0x7fc102409b8bb2 0x90c19940b38402) (w 0x119c0ae8b70818b 0x26544788a110c2a 0x1413c41738aa6 0x59414b41958752)) (q (w 0x7d644d8b6b0452 0xfa100c37119bd 0xea414e42058ab6 0x87c0e2817c84f3) (w 0x280401a41c58442 0x218c015831d0cfe 0x239c44b883505ae 0x227c2e48723041e)))) (q (q (q (w 0x8444e83d70356 0x11cc67981f484f7 0x247403281190f8a 0x64437827b10b6) (w 0x227c2e4872311e2 0x8444e83d70356 0x1cfc076800a83eb 0x227c2ec83d51306)) (q (w 0xf5c010889d0356 0x23405080ae81db 0x216c022886f01da 0x22740fa894109e2) (w 0x59411440af8042 0x22540578d1481db 0x224c022885a815f 0x6443787d7157a))) (q (q (w 0x2cb20fac021113a 0x8444e88931282 0x320455e427b912a 0x2274022885b09e2) (w 0x9ee13d88950042 0x90c050843d0945 0xa26204829a8503 0x2282145c1fb12d1)) (q (w 0xa5e0ae80af18fe 0xa343d3813b0501 0x1140f3886f0246 0x139427689411136) (w 0x8444e81ab113e 0x19444a800b07ae 0x64144886e808b 0x8444e885b008a)))))) (q (q (q (q (q (w 0xd1a022c0af1142 0x58413d81a70aa2 0x5f414682770466 0x13c400c886f052e) (w 0x22843188895008a 0x5f6010889d015e 0x13c414b8ae71845 0x8444e8895008a)) (q (w 0x1d54145804a8357 0x22840d5817d0222 0x9dc587417d815e 0x15442c988d908ce) (w 0x239c4ca81f509be 0x2bc4508bd10e46 0x8444e84f1052e 0x11644a804505ae))) (q (q (w 0x11444d81e702f9 0x34e0e280d2808b 0x133a0bec165028e 0x12b4257889302b2) (w 0x147c27d41ab912a 0x157c30889071262 0x13020e2c5d9095e 0x14c45248531027a)) (q (w 0x5fc18c41f58482 0x5b60b681368467 0x2c4c56e82ed19cd 0x87c0b284c30306) (w 0x14fc0a48955069e 0x79c14783190a52 0x10f415486568293 0x224c43782910142)))) (q (q (q (w 0x2dac573885b0986 0xa5438d8755051a 0x63412581a70f4e 0x169c0fc80811706) (w 0x2254005828b12d2 0x93c44f8155166e 0x22fc26585348103 0x3b20fcc4af0182)) (q (w 0x992076c14716d6 0x29fa0a3c56902c2 0x12c100ca4f0402 0x4443aa80e10022) (w 0x14040b6814881c3 0x526091816115ca 0x168418c828308a5 0x87c11080ff0b4e))) (q (q (w 0x25417880e10292 0x454182409583ce 0x45623f885081c3 0x3ac00b866300e1) (w 0x12a038c0fb01fa 0x26007800d0012 0x360fd80bf04c5 0x55414782330af9)) (q (w 0xec07f400f83ce 0x187c2d383888077 0x526240827714a6 0x44608887550471) (w 0x5b60d281a90519 0x6960b2805101fd 0x5ee2b1826102f5 0x13720fdc0451101))))) (q (q (q (q (w 0x57455e42339396 0x9dc5f9856c8483 0x1fe44f807f0ee6 0x3454104c0a10411) (w 0x1fe03f85430016 0x1fe03f8b370b05 0x1e44130c405049d 0x51c12542638c62)) (q (w 0x18c43b78277049e 0x18c41308080828f 0x2143c8407f80fe 0x98609682250103) (w 0x9841048225048d 0x1fc2c1812d0a86 0x98c1048146848f 0x12045b38023044a))) (q (q (w 0xe5403f812d048e 0x8e03f8481048e 0x4b42a5407f90de 0x160c011807f028f) (w 0x150c00c88808047 0x13c442d407f8046 0x1141128538848f 0x1fc2b880b90032)) (q (w 0x51a022c86f0046 0x8c02281b9010e 0x15443b983d2808b 0x5744418ac5004a) (w 0x7cc0aa8a9f02ae 0x1c8c4ca87250032 0x222c44288590b92 0x11401185430032)))) (q (q (q (w 0x20ec2bd800e804b 0x15c431880b90032 0x960228023004a 0x574438822f06ad) (w 0x7cc0aa8a9f02ae 0x9442b887310da 0x3d2011c0450046 0xabc5bc402581ee)) (q (w 0x10cc2f98498808b 0x2e6021828c80ff 0x3d644a81631101 0x55e3b782090f21) (w 0x15b43b980731129 0x2f341108c4102c2 0x8c032812307fa 0x522039cb3704ee))) (q (q (w 0x52631982e705ca 0x3d4039c02300e6 0x3d601182f10052 0x1cc07a80870371) (w 0x51c43780738b06 0xc12039c58300e6 0x2dac032828d034e 0x93c011878303ce)) (q (w 0x59c11280730c62 0x1cc2b8802305e2 0xbc42b8810281eb 0x8e011807301ea) (w 0x22039c1fb0f05 0xaa410540f5871a 0x1e3427c877c828f 0x9fc5f989c6834f))))))))) (q (q (q (q (q (q (q (q (w 0xb7c38f4185830a 0x169c0c2821d0c42 0x82e11e8b1e830b 0x109a117c32b126d) (w 0xf9a028c05100b6 0xea40328521045e 0xea4353405b87de 0x2c3a117c023052a)) (q (w 0xea411783eb06e6 0x872117c02304ee 0x1c241174185830a 0x53c146422f8046) (w 0x1302130c06101ee 0x81e47188e9040e 0x1e0c1f981950985 0xbc411784810046))) (q (q (w 0x8e64b68238832b 0x6562c182250329 0x8c0ca805b10b5 0x120459b822f0902) (w 0xa1402c405b845e 0x65442d83ef00b6 0x8c1178481091a 0x16e13a822280b3)) (q (w 0xa320cac63d0129 0x584572422f869a 0x1d42d88c1a84c7 0x1e1c277877c84cb) (w 0x139c034886684f7 0x222034c8b7029a 0x3d2044c0090966 0x314430c407780ee)))) (q (q (q (w 0x18ac24084ab075e 0x25341bc87fe81eb 0x94a13fc5531446 0xfdc07a428187ee) (w 0x1de415c808881eb 0x16ec05f82791882 0xfc43668bff0b6a 0x1da044c3a907be)) (q (w 0x120407a84ab0ad6 0x41203bc3f70c56 0x7c00e800701e6 0x4dc0b2828d00ce) (w 0x303c10f818704b2 0x1e9c08b81e7024e 0x16844378339087a 0xd44321880b0b9e))) (q (q (w 0x10c408083f107f6 0x1ad435840078c1a 0x162c0b08134803b 0x4ec29181790b0a) (w 0x238c089801f8182 0x49c3af804f003a 0x202c2e7859f03ce 0xaa444a84eb0c86)) (q (w 0x15c409281a11126 0xce4326843d0f4e 0x2dd41a8886f0f06 0x32a003c60d000e) (w 0x98c303401d84e6 0x2c0413a85a70442 0xa4a05fc6390b62 0x1d7c2918bb513e6))))) (q (q (q (q (w 0x18e412e81270c12 0x224c15484e5112a 0xb412a40cb82b2 0x6a402882c9034a) (w 0x7640c6808b098a 0x6bc098801d01e2 0x181c30485a70bce 0x173c0ac832318ca)) (q (w 0x30c05f86390b62 0xa4c09d89ec803b 0x267c028852301fe 0x22c10d813103d6) (w 0x3c40da816104e6 0x7411d824d15ca 0x1e0c05f80cb0186 0x21bc44d864d112a))) (q (q (w 0x5641918c6510b6 0x7631c85b10b9e 0xb600384311816 0x864166805b0f79) (w 0x16d404480ab007e 0xf7c1f886cd17fe 0x183421883a916ea 0x1ec17d405b800e)) (q (w 0xde416a836703a6 0x9fc33289590d1a 0x1d2435b874b0aa6 0x253203dc4ef19e6) (w 0x49c3af838103a2 0x32ca044c85b1136 0x136c26e8b3f05b6 0x148c09d81ab17c6)))) (q (q (q (w 0x7b411e8cf1041a 0x216c277808900f6 0x20d444b85b3183a 0x1e9c21c84330aa6) (w 0x1c043a7865f087a 0x1d1c4748a1d0e92 0x226c2ec889519e6 0x1fc598803880f7)) (q (w 0x139c09c8ac5047a 0x287403d88930666 0x1d2c47487010e6e 0x225c67987470e92) (w 0x226c44a8553106a 0x57c119407b8bb2 0x4155892d0e02 0x18440a187470e92))) (q (q (w 0x7b411e8269041a 0x11dc4ac86770cf6 0x10e421985d9167e 0x1fe23a88c68003) (w 0x256400082690589 0x10e421984770bb2 0x73c05c80dc8003 0x4c0a785770192)) (q (w 0x88c11c866f0e6e 0x287418c87410e7a 0x4e2ec818f0a5a 0x1cdc1c081d10af1) (w 0x1844093874b0ebe 0x11dc009800104d6 0x216c277807f167e 0xf5c25a8159183a)))))) (q (q (q (q (q (w 0x22542a98835112e 0x10e421985d91136 0x11da000c43d0f4e 0xf5c0a3807f0136) (w 0x7d42928835112e 0x225425784e70bb2 0x33c459184988027 0x23a4389874b0782)) (q (w 0x11d404d89950e06 0x2c0416887c50ca2 0xfec01f85a11636 0x14940fa801310b6) (w 0x444984af09ce 0x20d444b807b08ce 0x10e421985d9112a 0x193444d843d0f4e))) (q (q (w 0x16c3c1886f0672 0x382000c007005a 0x300c30d40078b62 0x4e10e82210b4e) (w 0x202c0f381a10991 0x226c3f38308805b 0x13ac093875f005a 0x62c44982a9112a)) (q (w 0x10f43d387cb10b6 0xce44cb886f013a 0x1e0c4508145000e 0x6d45b040018002) (w 0x6000889c800f 0x1ecc21e8aa510f5 0x4a4000808511a6 0x34535402d8002)))) (q (q (q (w 0x8ac13c8bf9000a 0x21ec1f6802d000b 0x21446987b3087a 0x409482f10002) (w 0x11c670887a801b 0x219a016c08511a6 0x36000802d001a 0x1e8a016c3f71441)) (q (w 0x21cc43c8871018a 0x51c3d0405b90fe 0x1eac3d48cf30e8e 0x16c21e87b10f6e) (w 0x36401684670252 0x28f4519818b0f96 0x1dc1fb86451796 0x94c2188001001a))) (q (q (w 0x6000800d07ee 0x600080211936 0xa3a006c2770309 0xb613a822104c6) (w 0x17d41d082a503c5 0x24b447483bf078a 0x135c0858a3480b7 0x23c40cf87cf116e)) (q (w 0x17e43a087350ce2 0x233400088d50bb2 0x234c121878f012e 0x1ecc4fc889d010a) (w 0x1de44e83ed0752 0x136c5f182db011d 0x154c03dc9950d9e 0x5342c987350e76))))) (q (q (q (q (w 0x23545308055116e 0x90c46688c10002 0x1fc240800c80ff 0x21446987b3012e) (w 0x1e3c03b887b113a 0x4a444e400d90ce 0x164c0dd400d801a 0x24b447483bf0bea)) (q (w 0x14cc2ec866b0cd2 0x5426d40778cde 0x164c1d182a501ba 0x28d41df83c5021a) (w 0x265447886cf0c22 0x562a987350e76 0x24b438084bf077d 0x1fe67987470e92))) (q (q (w 0x1532044c4831089 0x3dc13084d102a6 0x2ae0a4889c811f 0x712012c0610049) (w 0x2eb427382af027a 0x22ac29288b70e66 0x12a05cc84b1182 0x2e407b802502fa)) (q (w 0x15c07280e90116 0x265447886f501f6 0x1d0439a873b0ce2 0x1ecc061824300aa) (w 0x233404288d30002 0x1e3c023887b013a 0x2243e780ab11aa 0x34094889d07ea)))) (q (q (q (w 0x141f2400d913a 0x227409483a907da 0x1e42b081c0800b 0x199c0ae826b1646) (w 0x19d40bc86650c92 0x6640a182a515ce 0xf14455813b002e 0x1443d8a4b0946)) (q (w 0x3f407480eb01ce 0x1b3c09087cf01f6 0x1cd439d867111e2 0x230400085f90e82) (w 0x25c43381e71096 0x4a43d982430f1e 0x21446985d9001a 0x9dc3024005913a))) (q (q (w 0x1446a8481052a 0x16006889d0c8e 0x1841468b4718e9 0xaf200bcb6b0096) (w 0x4a407680170636 0x79c00283f516d6 0x22740068647010a 0x3dc11740059936)) (q (w 0xe1417281b2801b 0x5c4110401787fa 0x18e42e78275005a 0x14407f40258b62) (w 0x5743af813b00c6 0x7845628bb51962 0x325c4ca86b90dee 0x7436586d10306))))))) (q (q (q (q (q (q (w 0x292c1548553095e 0x225444d87a71126 0xfc43c1885b10de 0x173c272818b07ee) (w 0x9445085b10c72 0x49c3af401d87ee 0x1b4435c8bb5004b 0x62c44982a9078a)) (q (w 0x226c31c809d09de 0x1e0c42d886f112a 0x400e83f707e2 0x164c03d401d800a) (w 0x15453187350e76 0x13bc2a9809d0486 0x23c413584d6805b 0x26e423686cb0ffe))) (q (q (w 0x334263404780fe 0x11d4023405185b6 0x82c2fc805100fe 0xbd408b87c5002a) (w 0x1e9c41a80770bb2 0x23f404e8897005a 0x45c3e2401589de 0x541c08024808f)) (q (w 0x226c44f802d0f4e 0x225c42d886f112a 0xfdc1f880010f06 0xfdc450801d000a) (w 0x27041e24015800a 0x1abc12d8304803b 0x1b4437b82930a46 0x67444982a9078a)))) (q (q (q (w 0x193444a886f00ba 0x961fb83f110de 0xaa41e289770e85 0x14402e889280a3) (w 0x226c3268025113e 0x442d886f112a 0x5400283f707e2 0x13bc27a88a2802b)) (q (w 0x1400a8bca804b 0x21bc3268b1480ab 0x12ec28a88fc80af 0x1de2a980638a4a) (w 0x290c44a88a11126 0xce410c80250b6a 0x1e4521889a80f3 0x5402a89970b6a))) (q (q (w 0x24a03cc0050002 0xce4450886f056e 0x228c15b887280f7 0x274028407f9176) (w 0x1ea2045c87f115e 0x4a40318871005a 0x1fc045855308c6 0x1ec1eb8219004a)) (q (w 0x8643c2402d8672 0x1e1c3c9827b00ee 0xce400a8001005a 0xb603c800500aa) (w 0x13c36080c901b9 0x90c07d807101d6 0x22409487cd0f62 0x2e6c09f88bd108e))))) (q (q (q (q (w 0x1bdc2658cb10182 0x19bc33889950d72 0xf1436a86cb0da2 0x22a427584af0552) (w 0x226c43c809d0432 0x4016878d116a 0x1402a8339002a 0x1934028402d80f2)) (q (w 0x1a6444a886f1126 0x1d8c44d406380ba 0xce403c802d00c6 0x54002800100aa) (w 0x54136885a802b 0x840024015800a 0x23a404d4015802a 0x12ec29281f50f8a))) (q (q (w 0x176458084e7095e 0x2254450889f1126 0x99401f8c1d0b42 0xb61fd83d708c6) (w 0x401686450f95 0xbc40148015000a 0x1400a87e3002a 0x119c6238cf2802b)) (q (w 0x154c1f383e505a2 0x1bdc00f88be805b 0x15c27582a90da2 0xfdc449889510de) (w 0x40409286431426 0x684405857103ce 0xf7400280150002 0x140108015000a)))) (q (q (q (w 0x223408d89128003 0x1646a800110ce 0x154c4ca82410cb5 0x33c43568196802b) (w 0x1bc4389874b150e 0x107423787030e6a 0x127457084af002a 0x37200ac5250bb2)) (q (w 0x14466401f964e 0x234c042889c800b 0x3440af84dc807f 0x19ec1e08735132a) (w 0xcdc47240558d82 0x11bc09c40578676 0x2272031c5d905ba 0x14c43d843d185e))) (q (q (w 0x29ec5668baa80e3 0x23044258ccf0486 0x15c000888d00c6 0x154c29284e7095e) (w 0x1bfc3a381a280ef 0xe7c059859900aa 0x23044258077013a 0x2234031878f0bb2)) (q (w 0x139c25780570002 0x15646a85530a4a 0xccc3a381ff0b31 0x154234841f16fa) (w 0x223403888ab095e 0x22dc46a85d90002 0x164668005007e 0x11cc66e86db19e5)))))) (q (q (q (q (q (w 0x1f4c0f44055873e 0x1c144ca86bb0e26 0x273c43d405786fa 0x1274239891280c7) (w 0x1c6000888d10ce 0x2eb4477801b03e1 0x149425789810e86 0xed402980691156)) (q (w 0x18c17885d91182 0x1b3c37a8cf308de 0x223439a873b11e2 0x15448940638002) (w 0x12ec455805310f6 0x22dc038878f00c6 0x44468005007e 0x21ea031c8cd11aa))) (q (q (w 0x12ec45580531812 0x2df43a3892d11d2 0x22dc0388063074a 0x14000888d0f1e) (w 0x1646688d5007e 0x1f92009c4850025 0xfe31980130c66 0x160028277113a)) (q (w 0x2a7a029c1071225 0x187c2d3855109c6 0x164c23382771a02 0x28ac37481e511aa) (w 0x7c33488e7132a 0x4a409787b3012e 0x1f3c06788b705ae 0x1e3c000888d00a6)))) (q (q (q (w 0x14433889d0c8e 0xde1cf8036803f 0x99c06e8b170c2d 0xe2c0b6828f0086) (w 0x100464a82b90a9e 0x11cc01b887b00be 0x21446980cf0bb2 0x30cc2918001111a)) (q (w 0xe3c5b585890aa2 0x25c0f38647003e 0x227400281290f66 0x10e3c780530f9e) (w 0xd245b3849b0619 0x93c177877b035a 0x10c46a85e918ce 0x2dac0f380ed1866))) (q (q (w 0x7c1c786470002 0x343a002c005113a 0x1200fc46b01d6 0x2acc04740059936) (w 0x10e07b82c3029e 0xc92029c08511a5 0xbec3598221132a 0xe042a982d709de)) (q (w 0x228444a8881009e 0x9d4039889b10b6 0x17e000875f0262 0x1274239811d0f89) (w 0x216c45088951102 0x84000805f1136 0x17e0028419000a 0x1e12031c0210f25))))) (q (q (q (q (w 0x27ec43e40698042 0xe22038c0751002 0x168455d8d0106ea 0x2f2a03bc5cf0b36) (w 0xc19c886f080e 0x12bc273818080f3 0x173c4498abb1482 0x5144ca827700ba)) (q (w 0x6f40e186cb1142 0x225403a880110de 0x22043d380790486 0x402f80731136) (w 0x62c441405d800a 0x191451f886d0576 0x72c4428859111e 0x17e00280011116))) (q (q (w 0x22ba03cc0850671 0xe7c1ec88a3016a 0x94404887ae80f7 0x176c3f9831d0f82) (w 0xdc022813f0bae 0x12bc27381bf078e 0x217c435885d0da6 0x1cfc03d882910c2)) (q (w 0x260c47389950dee 0x10f40e186cb0da2 0x62c08f839f037a 0x3540008645147e) (w 0x17c03c80050486 0x33c3a24045800a 0x28fc43c843d0cc2 0x1e402288b50052)))) (q (q (q (w 0x174002809700be 0x17e4c58780808b 0x1a203cc0210f19 0x1df40ed82bb0316) (w 0x843228081147e 0x14022807900fa 0x25e408f404580ba 0x12034c6370316)) (q (w 0x11602e80450792 0x10cc00a86ff08f1 0x1f9c0e480cf0872 0x12bc292821500a2) (w 0x1e84277818b0f52 0x1eac3d6879d0792 0xb04010876f0c8a 0x2143da8a3f0f46))) (q (q (w 0x1400087a50042 0x5602287b100ba 0x1272022c1cb111d 0x228442d80450e32) (w 0x116419c4051912a 0x4002801500a2 0x14022800300e2 0x114001886f0002)) (q (w 0x47a028c89b0002 0x173202ec4170432 0x16c4034840d00ea 0xc02880d90c6e) (w 0x1460008005008a 0x2202034ca291375 0x11cc02340718002 0x5444a885b093a)))))))) (q (q (q (q (q (q (w 0x1ee002880100e2 0x1403d84191141 0x1ee0028a3f1136 0x12010c0210ee1) (w 0x406a84170126 0x25dc672407f80f6 0x1741cf809d0182 0x225429280d50002)) (q (w 0x14403d807100fe 0x4039885b000a 0x225402a804680bb 0x22840a28076808f) (w 0x1c44378075008e 0x1ec0288015000a 0x226c000807300ba 0x11c0948014808f))) (q (q (w 0x11e002826f002b 0x72028c00110da 0x7f421e804f1056 0x1d7415484eb0486) (w 0x4a409788830f4a 0x79c17884170342 0x15c432181250202 0x4022888501aa)) (q (w 0x202c028809d076a 0x304a028c005002a 0x202c06a800105e2 0x49400280150c86) (w 0x17600280150ae2 0xf2420181a1023d 0x5400280010202 0x13c537405d80ba)))) (q (q (q (w 0xb5c25782a909d6 0xdc3d587a90ea6 0x173c2d0860f0a46 0x176409481a1025e) (w 0x144001880b0c1a 0x354080841703ce 0x4941788001076a 0xde00280150ae2)) (q (w 0x12bc275804f1209 0x20cc3b6860f05ae 0x168426a88bb115e 0x68409785cf0b36) (w 0x79c1788417006e 0x15c400081250202 0x1400a880b01aa 0x190c02e8051076a))) (q (q (w 0x95a01bc015000a 0xdbc3bf4051810a 0x540028073008e 0x62a023c001006e) (w 0x401b80730c82 0x2b5202ec015000a 0x168410f815d1986 0xaa425784eb0b9e)) (q (w 0x202c3c3805d0f0a 0x17c023839f06de 0x401b80730c82 0x15c40928015000a) (w 0xbba000c005002a 0x1c7a002c30d1686 0x884233815d1782 0x265413a8b010a36))))) (q (q (q (q (w 0x89400040158aa6 0x1e0a023c787006f 0xe426e405d806e 0x2874245403989b6) (w 0x176426b8cf50ee2 0x154c040801519e6 0x1743c080590f26 0x23a43c4878d02ea)) (q (w 0x172439188f10e4a 0xbc401b81a7008e 0x69c04f40718002 0x1e340b1804105e2) (w 0x1c40008037008e 0xcc01f805c80e3 0xfe01b80710f26 0x17600080231141))) (q (q (w 0x1c645d80591109 0x1d646b8059111d 0xd1203bc2c7113d 0x15bc0e6407b806e) (w 0x10c429181150012 0x2a4467583ed03aa 0xa3c121877f0312 0x4a4323876f02ae)) (q (w 0x172439288e90f06 0x1643c9804709e2 0x17b401f81e70002 0x1ec01b80330446) (w 0x7d2004c0370f02 0x11cc686407b895e 0x218c3408679006a 0x1e240ba820f0056)))) (q (q (q (w 0x239c00c804105ae 0x13c400485c90e46 0xae01b8001008e 0x57430d85511579) (w 0xcc10e82210b4e 0xfc01587930c62 0x242e48723132a 0xdc000804709e2)) (q (w 0xae04288ac8013 0x228201ac39108ed 0x1d40228059010a 0x11e011887e807f) (w 0x2cba03ac1691101 0x267203fc3cd0a5e 0x3034401408983ce 0x59c000408b88de))) (q (q (w 0x23e01b87830012 0x1e1c5f2801517e9 0xdc3c080590f26 0x24604785710002) (w 0x1ec25782070135 0x1e144be85250f0e 0x20404280430bb2 0x1643c9878907ea)) (q (w 0x8e403080910ee2 0xcc111808f0ae2 0xdc3be80010f02 0x10e01b87830012) (w 0x2f92020c0030081 0xdc00481670ae2 0x4c30e40618002 0x15c40198a870bae)))))) (q (q (q (q (w 0x10c02081670c66 0x4e00480370002 0xdc021832f0081 0x4c3c9407b8002) (w 0x172439288e9163a 0x104004816700f6 0x1e0c03080010086 0xc7c0344013806e)) (q (w 0x4cc2df81b7000a 0x4c3c280f7057e 0xc4420081670ae2 0xf5c004877d0f06) (w 0x10c02080330bda 0x184c002c001006e 0x4e09680048013 0x7ea01bc1230009))) (q (q (w 0x4da020c005025a 0x9c280821d050e 0x8a4146815102c2 0x4640f38b6b002e) (w 0x5e076806501c6 0x76c04a82090531 0x1e9c06a806f050e 0x226c00b8271006e)) (q (w 0x104002800100b2 0x4441008010804f 0x226c00b802717aa 0x242e4872302e6) (w 0x104002800100b2 0x10402c80131142 0x65400240098002 0x15c4000804100b2)))) (w 0x227c1048d108023 0xfcc1fc886f0022 0x40208009000a 0x23)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,983093),(1,8322211925),(2,1245237),(3,17181409455),(4,14496366645),(5,1253428),(6,1031434827399012488),(7,140753864892468),(8,16174088245),(9,1843253),(10,124829523691304324720033895),(11,76775681885097558814564505),(12,66527433515093),(14,257519336601517054287587475464),(15,1032479775090480891390486372381),(16,136899801104408),(17,17114497145),(18,125351909728329),(20,16107044936),(21,125359426076772),(22,4381532852078945090865649607827554),(24,7647018130938054682027442423013396),(25,12819038232),(26,17614197995917684079190267902617116676),(27,1286197),(28,7261375016956312401913240065785900),(29,855780697365053575),(30,5152296604065886121309266762235964),(31,69277555040342),(32,1753141),(34,14362312790),(35,116556689252436),(36,8376892688969767052955846304800777),(37,9798992004),(38,1720444885033271343),(40,16980295892),(41,136354542354552),(42,314474553079777626240525262873),(43,888875104420059277859792461897),(44,17114521721),(45,4649875535350094207453321283246443908527652884),(46,123159530422325),(47,14362001432),(49,139654687866904),(50,13490135177),(56,69277353558102),(57,15034138648),(58,136353804058710),(59,123153624801367),(60,136905304703000),(62,16710942744),(63,940942028867070225683328049229),(65,1044958823038181577),(66,2072801),(67,123703179010133),(68,1085498367651094736),(69,115465033918169383254548559),(81,14093884496544566468639),(82,84122639949876),(83,567611759503734256304188192348828246310941),(84,86321663205428),(86,117107988783156),(87,123155571007575),(88,84122639835188),(91,86321663090740),(93,117108525670452),(94,117107988668468),(99,8412688192242478899252),(105,15570616456),(107,9187564039927040778292),(109,117110606028852),(111,1720444884026368059),(119,9150598488138068492316),(129,66527970263092),(135,314474552120465838824252186644),(143,9187505487084370067540),(146,16711024712),(160,1315079681447600132),(165,37783396443444093938540569),(170,1548340),(173,1080932088410931287),(176,1433767),(178,1368199),(179,123703179214920),(181,8301989679861305368600),(183,123315119551120690450546719),(186,548888),(187,1105972),(189,16979959860),(191,11611185204),(198,12483674284),(200,911231467998003576728762228781),(205,4132561611055247695909),(216,107603770026730503795621956),(218,1450159),(220,1013427578130604118),(226,34897343597550057887119129673395410492580658888748),(227,1433652),(235,99135754586070623149301765),(238,1450157),(239,9002970472558433034292),(243,1974449),(247,9150287705672744869909),(249,1466420),(251,12013690932),(252,267919926185126805109309194408606165095434996236714050),(257,7646782895130054720405976321114141),(258,136903694819380),(260,4612231011162609066013),(263,15237582630763155349583),(264,103365100077108),(265,1098981675118133300),(266,3800484190580992712726),(267,1098976176620339252),(273,1556615),(278,130870721258093759498174490),(280,126035202730826948493983789),(283,115465033918161135172050969),(291,1008916275814801511),(292,4685981958110806876191),(293,12685000861),(303,37783396429937145025208372),(318,11745411231),(320,136905372737751),(326,127555161325704),(337,37783101282028116576018457),(346,12617996332615759814681),(357,4237314471934693842526241277829929755719712814),(379,1876020),(382,12685000756),(387,2576175541247758973851958472359965),(393,11074052148),(395,103364361756724),(396,1564844),(398,15053020595190753755202),(400,136905372794932),(403,140754200363060),(409,38388006967746293205286972),(412,16913473660),(416,15385327713541937750117),(430,945885326617274931470811078664),(431,33854018585800178959499308),(434,1013427578130604134),(438,14295441460),(443,108203546837467422681391177),(477,1409171),(484,16711950537),(528,1556532),(529,126035018123768025208995866),(534,138552828133500),(535,7822320286348798533641),(548,14295474228),(561,876630),(562,17046683732),(581,314468810017930061362114166815),(585,37783433354946641343520793),(586,37783396429933295929032733),(590,4685981958111276752969),(591,1302580),(592,139649050722388),(594,63473212974266446369666769448755249182),(603,206716307120229),(605,14020097521898996146268),(619,14093884498193834369086),(620,1098981675117879348),(640,1425580),(643,911231467481445198121057140781),(653,15237582624166152822878),(655,13208337187768711503919),(667,500916249433740747871160036878566971506754),(672,4612068857383009550348),(684,15301640216),(685,16712114228),(689,16980549684),(691,16443416628),(695,139654017433774),(702,134153036398644),(703,136901815468084),(704,37783396443447943907213332),(705,2089012),(707,103363288014900),(722,16979886132),(732,9187491968584946090036),(736,968358592548855860),(760,139105066647604),(785,1359924),(786,2072765),(791,16375775284),(799,1153058408301035572),(809,1842008532686258180),(818,1751958533056086060),(822,1099001464313249820),(823,3547417),(824,3547421),(830,136904298913844),(833,14942340130748496445506),(839,124826092304153396034289690),(846,3350841),(854,945897415875457571913424764975),(861,3514697),(879,3514711),(889,15385147564608570695757),(890,3449189),(897,3481959),(901,1878069770868924493),(923,3481969),(929,13134644792563942072388),(934,16107044894),(947,12544348975607361216585),(983,8296352310013454361379438493581316),(1003,13208413752811003355174),(1014,66527970369603),(1022,131956697145449),(1029,16712081641),(1049,9371972920119111884869),(1053,125357748330601),(1057,8855464092651978825812),(1073,12618144960200965808201),(1121,1711436585125773371),(1137,3416421),(1139,3383639),(1140,3416445),(1144,3383679),(1152,17249017980),(1157,119305065267224),(1161,16643981342),(1167,7221142000137944994869303342424100),(1174,3416405),(1177,139104932864216),(1181,1720444885033402430),(1185,309521886228302928163606331430),(1186,136905372737737),(1199,1103491867922202676),(1212,139104932864213),(1226,3383655),(1252,1711437685778645084),(1269,15200680126069894455316),(1282,11946786982),(1301,103367843513964111937658905),(1306,14093884496544566927454),(1311,16711950549),(1313,136905574064343),(1317,102762421323924269040902169),(1335,267426484283635815526437519368),(1336,38388006967746293204910118),(1360,4686036011203080994878),(1368,117661972086867),(1378,13208364209916567396390),(1384,11946737727),(1397,1360031),(1401,14093884498192089202719),(1405,1126034062563754162),(1407,12544276913065118244884),(1408,1458335),(1416,1720444882952609823),(1422,14020097521898996146236),(1424,1711436584052023325),(1427,9150485859658302169097),(1428,12618036865012607426579),(1431,13134568226422474448964),(1461,16175145161),(1494,13134590746619634556964),(1543,1458348),(1591,206716307021897),(1631,139104932864215),(1641,16643981336),(1646,12618144951404268347417),(1650,12544240880419607224340),(1657,14093884498193834369118),(1658,113945870734198511432958029)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2722917 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x15d429b843b15fd 0x4ac3af83810062 0xdc3d380a10412 0x21bc42d80d502ea) (w 0x1cac39b8725125a 0x11b423a84670aa6 0x226c00a87c50a36 0x1c8c44a805d0022)) (q (w 0x41f983fd0b92 0x14020800907f2 0x14040ee800c8013 0x5c06987fd02c2) (w 0x402c83fd00ca 0x242728041000a 0x141238894800b 0x600980090002))) (q (q (w 0x1aec39188f106b9 0x10dc00f40058e5a 0x7dc0ef4009874a 0x10fc4e4400d8002) (w 0xdb2009c52b0023 0x9a416540158002 0x176457980090146 0x2b42004c8e90026)) (q (w 0x4190401382ba 0x7e0018044802f 0x85a013c0010425 0x421040318002) (w 0x1060008210806f 0x292021c0010175 0x405640598002 0x18600080b080bb)))) (q (q (q (w 0x502034c0010179 0x4113406f8002 0x206000855a80f7 0x159a047c0010ac5) (w 0x40f940918002 0x256000895e8127 0x15fa04bc0010af9 0x417e409b8002)) (q (w 0x27e0008326813b 0x161a050c0010b05 0x40e340a38002 0x2ae00085a4814b) (w 0x1362056c001018d 0x42e040b18002 0x2d6000825e8167 0x188a05cc0010be1))) (q (q (w 0x431740bb8002 0x2fe000866c817b 0x36a060c0010cf9 0x42dc40c38002) (w 0x31e000863e818b 0x40a064c0010929 0x422440cb8002 0x2a600080a8819b)) (q (w 0x2da068c001093d 0x405340b78002 0x34e00080d6814f 0xc4a005c0010015) (w 0x40bf40d78002 0x36e00082f681b3 0x5ea070c001062d 0x410240e58002))))) (q (q (q (q (w 0x3e000800e81cf 0x552076c00102ed 0x2dc02540018002 0x1df40628866816f) (w 0x3c619c88d2818b 0x10d41d080eb0845 0x21ea079c5df08da 0x11c43d40f58182)) (q (w 0x8c04388a0808f 0x52c122848a8047 0x176426b8cf319ea 0x3de2a9872311e2) (w 0x26e11d813b0135 0x24406180b10095 0x174034804a81f7 0x1a406b803080bb))) (q (q (w 0x1c2c25240318122 0x12a07ec92d0ece 0x194071805900c2 0x632030c0ed07fa) (w 0x2cc020823501b2 0x166070804b00b2 0x3ea032c0d70081 0x2ce04980ed0002)) (q (w 0x196025806900c9 0x1a604980e5181d 0x36406b83bb0095 0x13dc06540d781da) (w 0x196061806481c3 0x1502061c0b310dd 0x2da036c24500da 0x80c25b40a98152)))) (q (q (q (w 0x2a43d380c90196 0x35c0558041113e 0x20d444b80ed0002 0x227406d80c31126) (w 0x2de27581f88157 0x20407680a90179 0x30e1fd80e6817b 0x226c00bc80b002d)) (q (w 0xea41f8802c81c7 0xa8c05e87a6805b 0x13ac257802d10de 0x225419c878310b6) (w 0x30c00580e31126 0x220403480db0156 0x1a60b0827c805b 0x62055c15b1199))) (q (q (w 0x38c44e401981c2 0x194a05ec02d00ee 0x1b7c18e81d71652 0x1c1402b802f0d76) (w 0xb5c032846f08d2 0x101c42d849d06ee 0x139c4808625018e 0x225425780bd0aa6)) (q (w 0x224c03b889f113a 0x20d401683d700e6 0x225202bc0db112e 0x59457587c51456) (w 0xf5c03980310096 0x2b44738093005a 0xbc4637841b0e46 0x2bc1eb889d0196)))))) (q (q (q (q (q (w 0x1de06d8893005a 0x1cc0678b010f89 0x1da056c09307ae 0x2fa00bc89b002e) (w 0x172410187a70086 0x24444b883509e6 0x36c4498057002e 0x2b1400984d68087)) (q (w 0x154c02b899511e2 0x5c449889509ce 0x2eb2009c0db0126 0x1cd43788b1d0136) (w 0x10c44e88950026 0x224c02b80170a4a 0x64449401381b6 0x36c016801310de))) (q (q (w 0x4940568214802f 0xb400b889d112a 0x36c009886f1126 0x15406887c4802f) (w 0x21bc0018017112a 0xb41eb80730026 0x5e06d802b0027 0x1ea200cc2811155)) (q (w 0x8ec125803d087a 0x3b403080591076 0x5443880a5006e 0x34c45580db0c1a) (w 0x5c45480130f0a 0x16a00ac0db1106 0x21c421e809900da 0x1c9402780050166)))) (q (q (q (w 0x4bc3d485c90ec2 0x20e40b3812909e2 0x4c00a80170bb2 0x6406d88a301b6) (w 0x36c45480131106 0x56323800e800b 0x4c04388710122 0x1606d80051152)) (q (w 0x5e320880b013d 0x4c45480051156 0x13a403f400581b6 0xe3c5b580888033) (w 0xec405c8afa805b 0x3b407280b10096 0xde06d808f0126 0x15ba01ec0a90f61))) (q (q (w 0x20c000802d000e 0x4c323860d16d6 0xb60948012800f 0x191c0f38001051d) (w 0xce009800b0066 0x3cc525843b016d 0x21f43da88b90552 0x24b4002884f0fa2)) (q (w 0x1ac07c404391c6 0x37411f80e9006a 0x10bc2368019038a 0x1f0c41688730eb6) (w 0x1cbc338866f0f46 0x265439288e911c6 0x17642e4872311e2 0x8b408480dc8033))))) (q (q (q (q (w 0x165c0e2804f0be6 0x2d43d58753165e 0x1d9c67280fd0de6 0x643f680c90552) (w 0x1764550893b06c6 0x265447886bb0086 0x63c337892d11c6 0x1cbc39287230e5a)) (q (w 0x172404682670632 0x1c0978041051e 0x79c05980d70002 0x118c3238167010a) (w 0xda00cc013000a 0x1a3a01ac0f10c4a 0x5bc34180eb0742 0xf141bf837b0d96))) (q (q (w 0xaa40f7843d003a 0x1a6c34e8769164e 0x1ec097809501ea 0x191c00780b3000e) (w 0x1f3c3d980350bb2 0x35400c88c11096 0x4c002802d0066 0x5c03a80130242)) (q (w 0x13dc0b340198026 0x7600c8013000a 0x4bc14680a300cd 0x79c06b8001000e) (w 0x354272801301da 0xa0400c801d19a6 0x13ac42c40078026 0x1c03a8945110a)))) (q (q (q (w 0x1e00980050032 0x4064803d0081 0x35c07688cf10f2 0x1401480850166) (w 0x233200cc0070026 0x1c44580190182 0x1341af40078026 0x11cc11b82b51622)) (q (w 0x164c1184019800e 0x4200cccdd0032 0x8c40e240118a5e 0x64002401d895e) (w 0x17448f4019800e 0x194c0cd8431005e 0x8fc4618b210f5e 0xbe417d801d063a))) (q (q (w 0x83c4318b2903ae 0xed425782d70092 0x239c47184f70122 0x1aec39188f1132a) (w 0x1c9447480110e5a 0x46002800718de 0x1c9427b8a2b0031 0x31bc39188f111ce)) (q (w 0x4a00cc005000e 0x334a00ac091002a 0x1f0a00ec00b02d6 0x4c04381670032) (w 0x7bc0874019800e 0x7400c887b0f9e 0x2c094812101de 0xf5c00a8051085a))))))) (q (q (q (q (q (q (w 0x4c00b8013000e 0x1ec400888b4802b 0xa4005878d019a 0x2334055808710f2) (w 0x22f442380070026 0x33c3a6400b802a 0x21e40148079042a 0x5400588b50166)) (q (w 0xaa002c005000e 0x19d4037400781b6 0x154c3eb400b8cca 0x3044554011800a) (w 0x141c005401581b6 0x139c134851f0562 0x1d0c5d68553095e 0x1bd439b88b709ae))) (q (q (w 0x1cec39e899511e2 0x1ecc21e84bb0e6a 0x407a80410152 0x30448980b301ae) (w 0x54292846301da 0x21b200ac0050026 0x2a00bc2a3147e 0x4445c400b8036)) (q (w 0x1c8c4ca80bb02ba 0x1427980850b92 0x14a003c013000e 0x4c00380f1197e) (w 0x228c07b85c88033 0x15643e388710f52 0x6e06d80051072 0x2eb435680df0015)))) (q (q (q (w 0x238c389874b0e86 0x1bfc4ca87030326 0x154c4a1801114e2 0x2e00285250bb2) (w 0x2c41e83070f55 0x2a405d815d0036 0x43fe84630082 0x34405980ed01ae)) (q (w 0x36c00280190ae2 0x1e92005c019002a 0x20c40dc80cd060e 0x220c00284f3110e) (w 0x36c009800b008a 0x4a400b87a48023 0x4444683c910b2 0x2c441805f008a))) (q (q (w 0x2e06d80050026 0x88c03280690139 0x243e3801184ea 0x1c8c47388f10116) (w 0x36450240098e4a 0x24407d802702ca 0x242e440158126 0x22943fe80cd0f52)) (q (w 0x21c00285711072 0x36c00980070016 0x2c7411d80148013 0x13cc2e4872511d2) (w 0x2600380050012 0x12bc0c880df0071 0x265447188750aa6 0x1ab439288e9163a))))) (q (q (q (q (w 0x14942ec872b0e6e 0x172439188f110e2 0x15c40048843000e 0x2c0098087000a) (w 0x4c004836501b6 0x1e52003c00b07ae 0x143d187ab00aa 0x14c00940098016)) (q (w 0xd0404b4015800e 0xccc51a823b0e8e 0x1400a85250bb2 0x5e06d80071156) (w 0x5c23980110f9d 0x244003800b116e 0x2c02a8cd28023 0x244c0028007002a))) (q (q (w 0x22dc003801110f6 0x103408f4011800e 0xc07889791266 0x1c00583d70026) (w 0x39a001c0db0022 0x1c00980c51216 0x1543e340078022 0x2c00288711146)) (q (w 0x4a00ac0db0006 0x1a00bc011147e 0x2c03e80210492 0x215a003c0050022) (w 0x4c12480550792 0xc008800b000a 0x22008c007002e 0xe7c004c1290926)))) (q (q (q (w 0x176400580130f86 0x5c00380150a4a 0x2200cc003000a 0x6400888731562) (w 0x5c00380150a4a 0x176400583d70026 0x4a001c0050006 0x1194001c0030242)) (q (w 0x6d4139803a800b 0x34025809d02ca 0x12840488031012e 0x1e0018093008e) (w 0x1f5c3928557014d 0x9144ca85c900e2 0x2ec2c089eb02ba 0x10404684f30a4a))) (q (q (w 0xc21e800101ae 0x2405a81668013 0x10405487b7087a 0xfc07680d70002) (w 0x1c1da88a10046 0xc46a88c9115e 0x2282000c0a101b6 0x21aa003c0a10006)) (q (w 0x400383c90142 0x28403140098006 0x12005c0030002 0x3c46840058142) (w 0x1c32280810142 0x1bc2006c0030002 0xb5c0d88a6f0092 0x22444198525095e)))))) (q (w 0xf2442988af1176 0x1400f85ed0016 0x15c404080071486 0x4004800d004a) (w 0x50800301b6 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  intro h20 h28 h44 h48 h58 h59 h64 h75 h80 h81 h91 h96 h115 h123
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2722917 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4028 u20 20),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u28 Z1290 28),Z2260,Z3204⟩,⟨⟨(R u1 Z414 1),(R Z4124 u48 48),(R u1 Z414 1),(R u1 Z414 1)⟩,(R u91 Z1598 91),Z2414,Z3517⟩,⟨(R u80 Z700 80),Z1847,Z2687,Z3787⟩,⟨(R u21 Z1050 21),Z2030,Z2901,Z3930⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4046,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R (R u91 (R Z1392 u75 75) 91) u92 92) u123 123),(R u37 Z2290 37),(R Z3263 u123 123)⟩,⟨⟨Z478,(R Z4140 u48 48),Z478,Z478⟩,(R u101 (R u65 Z1704 65) 101),(R u80 Z2474 80),Z3598⟩,⟨(R u96 (R u80 Z813 80) 96),(R u101 Z1890 101),(R u101 (R u85 Z2746 85) 101),Z3854⟩,⟨(R u85 Z1103 85),(R u57 Z2070 57),(R u121 Z2934 121),Z3949⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4092,(R Z139 u75 75),(R Z139 u75 75)⟩,Z1518,(R Z2351 u48 48),Z3307⟩,⟨⟨Z507,Z4156,Z507,Z507⟩,Z1753,(R Z2563 u58 58),Z3665⟩,⟨(R Z904 u20 20),(R u101 Z1932 101),Z2795,Z3879⟩,⟨Z1154,(R (R Z2141 u44 44) u58 58),(R u121 Z2981 121),Z3969⟩⟩,⟨⟨⟨Z183,Z4108,Z183,Z183⟩,Z1544,Z2379,Z3341⟩,⟨(R u80 Z609 80),Z1788,(R Z2619 u59 59),Z3724⟩,⟨(R u91 Z967 91),(R u37 Z1971 37),Z2826,Z3910⟩,⟨(R u96 Z1222 96),(R (R Z2195 u44 44) u59 59),(R u57 Z3118 57),(R Z3999 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4032 u20 20),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u28 Z1302 28),Z2264,Z3208⟩,⟨⟨(R u65 Z441 65),Z4128,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u96 (R u80 Z1646 80) 96),Z2420,Z3525⟩,⟨Z737,Z1853,Z2691,Z3810⟩,⟨(R u85 Z1066 85),Z2048,Z2910,Z3934⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4079,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1449 21),(R u101 Z2313 101),Z3295⟩,⟨⟨Z491,Z4144,Z491,Z491⟩,Z1726,(R u80 Z2480 80),Z3620⟩,⟨(R u96 (R u80 Z819 80) 96),(R u101 Z1895 101),Z2766,Z3861⟩,⟨(R u85 Z1109 85),(R u121 Z2093 121),(R u121 Z2942 121),Z3953⟩⟩,⟨⟨⟨Z150,Z4096,Z150,Z150⟩,(R u96 Z1527 96),Z2362,Z3317⟩,⟨⟨Z513,Z4160,Z513,Z513⟩,Z1759,Z2579,Z3684⟩,⟨Z922,(R u101 Z1937 101),Z2799,Z3883⟩,⟨(R u85 Z1168 85),Z2161,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),(R Z3974 u115 115)⟩⟩,⟨⟨⟨Z190,Z4112,Z190,Z190⟩,Z1569,Z2394,Z3432⟩,⟨Z621,Z1800,Z2649,Z3752⟩,⟨Z1016,(R u101 Z1985 101),Z2841,Z3915⟩,⟨Z1231,(R (R Z2221 u75 75) u123 123),(R u121 Z3143 121),Z4009⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4038,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R Z1335 u92 92),Z2268,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z465,Z4132,Z465,Z465⟩,Z1659,Z2432,Z3563⟩,⟨(R Z747 u16 16),Z1867,Z2700,Z3825⟩,⟨(R u21 Z1077 21),Z2055,(R u57 Z2925 57),Z3938⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4083,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1481 85),Z2329,(R u96 Z3299 96)⟩,⟨⟨Z499,(R Z4148 u115 115),Z499,Z499⟩,Z1732,Z2511,Z3645⟩,⟨(R u80 Z825 80),(R u101 (R Z1904 u69 69) 101),Z2771,Z3866⟩,⟨Z1128,(R u121 Z2106 121),(R u121 Z2973 121),Z3957⟩⟩,⟨⟨⟨Z173,Z4100,Z173,Z173⟩,Z1533,Z2369,Z3325⟩,⟨⟨Z521,Z4164,Z521,Z521⟩,Z1765,Z2590,Z3712⟩,⟨Z927,(R u101 Z1941 101),Z2806,Z3895⟩,⟨Z1192,Z2167,(R (R Z3101 u92 92) u123 123),Z3979⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4116,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u96 Z1583 96),Z2400,Z3458⟩,⟨(R Z668 u69 69),Z1818,Z2655,Z3775⟩,⟨Z1022,(R u101 Z1995 101),Z2859,Z3919⟩,⟨(R Z1256 u27 27),Z2252,Z3167,(R Z4017 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4042,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1340 u92 92),Z2273,(R Z3258 u123 123)⟩,⟨⟨Z472,(R Z4136 u48 48),Z472,Z472⟩,(R u37 (R u1 Z1678 1) 37),Z2467,Z3570⟩,⟨(R u96 (R u80 Z809 80) 96),(R u37 Z1879 37),(R u37 (R u21 Z2720 21) 37),Z3829⟩,⟨(R u21 Z1082 21),Z2060,(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z3943 u20 20)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4087,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1496,Z2346,(R u96 Z3303 96)⟩,⟨⟨Z503,(R Z4152 u115 115),Z503,Z503⟩,Z1749,Z2548,Z3656⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1908 37),Z2790,Z3875⟩,⟨(R u21 Z1133 21),Z2124,(R u121 Z2977 121),(R Z3963 u20 20)⟩⟩,⟨⟨⟨Z177,Z4104,Z177,Z177⟩,(R u96 Z1540 96),Z2374,Z3333⟩,⟨(R u28 Z573 28),Z1774,Z2606,Z3718⟩,⟨(R Z932 u81 81),(R u37 Z1960 37),Z2814,Z3905⟩,⟨(R u96 Z1216 96),Z2183,(R u57 Z3106 57),Z3990⟩⟩,⟨⟨⟨Z319,Z4120,Z319,Z319⟩,(R u96 Z1588 96),(R Z2406 u48 48),Z3500⟩,⟨(R Z692 u16 16),(R Z1842 u44 44),Z2664,Z3782⟩,⟨(R Z1037 u92 92),Z2017,(R Z2884 u64 64),Z3926⟩,⟨(R u121 (R u91 Z1274 91) 121),Z2256,(R (R Z3181 u58 58) u64 64),(R Z4024 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4029 u20 20),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1293,Z2261,Z3205⟩,⟨⟨Z429,Z4125,Z429,Z429⟩,(R u96 (R u80 Z1635 80) 96),Z2415,Z3519⟩,⟨(R u80 Z710 80),Z1848,Z2688,Z3789⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2042,Z2906,(R Z3931 u48 48)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4047,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R u91 (R Z1393 u75 75) 91) u123 123),Z2299,Z3291⟩,⟨⟨Z479,(R Z4141 u115 115),Z479,Z479⟩,Z1712,Z2475,Z3608⟩,⟨(R u96 (R u80 Z815 80) 96),(R u101 Z1891 101),Z2753,Z3858⟩,⟨(R u85 Z1104 85),(R u57 Z2074 57),(R u121 Z2939 121),Z3950⟩⟩,⟨⟨⟨Z141,Z4093,Z141,Z141⟩,Z1519,Z2356,(R u96 Z3308 96)⟩,⟨⟨Z508,Z4157,Z508,Z508⟩,Z1754,(R Z2565 u58 58),Z3668⟩,⟨(R Z906 u20 20),(R u101 Z1933 101),Z2796,Z3880⟩,⟨(R u85 Z1156 85),(R Z2142 u58 58),(R u121 Z2982 121),Z3970⟩⟩,⟨⟨⟨Z186,Z4109,Z186,Z186⟩,Z1545,Z2380,Z3372⟩,⟨(R (R Z615 u75 75) u92 92),Z1791,(R Z2620 u59 59),Z3733⟩,⟨Z968,(R u37 Z1972 37),Z2829,(R Z3911 u115 115)⟩,⟨(R u96 Z1223 96),(R Z2217 u123 123),(R u121 Z3132 121),Z4001⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4033 u20 20),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1305,Z2265,Z3210⟩,⟨⟨(R Z455 u75 75),Z4129,(R Z455 u75 75),(R Z455 u75 75)⟩,(R u96 (R u80 Z1648 80) 96),Z2424,Z3536⟩,⟨Z740,Z1862,Z2692,Z3816⟩,⟨(R u85 Z1068 85),Z2049,Z2911,Z3935⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4080,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1458 21),(R u101 Z2316 101),Z3296⟩,⟨⟨Z492,Z4145,Z492,Z492⟩,Z1727,Z2482,Z3632⟩,⟨(R u96 (R u80 Z820 80) 96),(R u101 Z1896 101),Z2767,Z3862⟩,⟨(R u85 Z1110 85),(R u121 Z2096 121),(R u121 Z2943 121),(R Z3954 u115 115)⟩⟩,⟨⟨⟨Z152,Z4097,Z152,Z152⟩,(R u96 Z1529 96),Z2366,Z3318⟩,⟨⟨Z516,Z4161,Z516,Z516⟩,Z1760,Z2586,Z3707⟩,⟨Z923,(R u101 Z1938 101),Z2802,Z3884⟩,⟨(R u85 Z1170 85),Z2164,Z3092,Z3976⟩⟩,⟨⟨⟨Z258,Z4113,Z258,Z258⟩,Z1573,Z2395,Z3433⟩,⟨Z622,Z1809,Z2650,Z3756⟩,⟨Z1018,(R u101 Z1986 101),Z2842,Z3916⟩,⟨Z1235,(R (R Z2222 u75 75) u123 123),(R u121 Z3144 121),Z4011⟩⟩⟩,⟨⟨⟨⟨Z35,Z4039,Z35,Z35⟩,(R Z1336 u92 92),Z2269,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z466,(R Z4133 u48 48),Z466,Z466⟩,(R u37 (R u1 Z1666 1) 37),Z2434,Z3564⟩,⟨(R Z749 u16 16),Z1868,(R u37 (R u21 Z2710 21) 37),Z3826⟩,⟨(R u21 Z1078 21),Z2056,(R u57 Z2926 57),Z3939⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4084,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1482 85),Z2335,(R u96 Z3300 96)⟩,⟨⟨Z500,(R Z4149 u115 115),Z500,Z500⟩,Z1734,(R (R Z2537 u81 81) u115 115),Z3652⟩,⟨(R u21 (R u1 Z836 1) 21),Z1905,Z2776,Z3868⟩,⟨Z1129,(R u121 Z2109 121),(R u121 Z2974 121),Z3958⟩⟩,⟨⟨⟨Z174,Z4101,Z174,Z174⟩,(R u96 Z1537 96),Z2371,Z3327⟩,⟨⟨Z525,Z4165,Z525,Z525⟩,Z1770,Z2591,Z3713⟩,⟨Z928,Z1957,Z2811,Z3896⟩,⟨(R (R Z1203 u20 20) u32 32),Z2168,(R (R Z3102 u92 92) u123 123),Z3980⟩⟩,⟨⟨⟨Z292,(R Z4117 u115 115),Z292,Z292⟩,(R u96 (R u91 Z1584 91) 96),Z2401,Z3467⟩,⟨(R Z670 u69 69),Z1819,Z2658,Z3776⟩,⟨Z1027,(R u101 Z1996 101),Z2862,Z3920⟩,⟨(R u121 (R u91 Z1265 91) 121),Z2253,Z3178,(R Z4021 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z4043 u115 115),(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R (R u91 Z1389 91) u92 92) u123 123),Z2274,(R Z3259 u123 123)⟩,⟨⟨Z474,(R Z4137 u48 48),Z474,Z474⟩,(R u101 (R u65 Z1692 65) 101),(R u80 Z2468 80),Z3586⟩,⟨(R u80 Z810 80),(R u37 Z1882 37),(R u101 (R u85 Z2736 85) 101),Z3830⟩,⟨(R u21 Z1083 21),Z2061,(R u121 Z2931 121),Z3944⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4088,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1500,Z2347,Z3304⟩,⟨⟨Z504,(R Z4153 u115 115),Z504,Z504⟩,Z1750,Z2554,Z3658⟩,⟨Z883,(R u37 Z1910 37),Z2791,Z3876⟩,⟨(R u21 Z1140 21),(R (R Z2138 u44 44) u58 58),(R u121 Z2978 121),Z3964⟩⟩,⟨⟨⟨Z179,(R Z4105 u48 48),Z179,Z179⟩,(R u96 Z1541 96),Z2375,Z3335⟩,⟨(R u28 Z579 28),Z1775,(R Z2615 u59 59),Z3719⟩,⟨(R Z934 u81 81),(R u37 Z1961 37),Z2815,Z3907⟩,⟨(R u96 Z1217 96),(R (R Z2191 u44 44) u59 59),(R u57 Z3111 57),Z3993⟩⟩,⟨⟨⟨Z359,Z4121,Z359,Z359⟩,(R u96 Z1589 96),Z2409,Z3501⟩,⟨(R Z694 u16 16),(R Z1843 u44 44),Z2684,Z3783⟩,⟨(R Z1039 u92 92),Z2018,(R Z2885 u64 64),Z3927⟩,⟨(R u121 (R u91 Z1277 91) 121),Z2257,(R Z3183 u58 58),(R (R Z4025 u20 20) u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4030 u20 20),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1296,Z2262,Z3206⟩,⟨⟨(R u65 Z437 65),(R Z4126 u115 115),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u96 (R u80 Z1640 80) 96),Z2416,Z3521⟩,⟨Z722,Z1850,Z2689,Z3791⟩,⟨(R u85 Z1060 85),Z2043,Z2907,Z3932⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4048,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u28 Z1410 28),(R u101 Z2304 101),Z3293⟩,⟨⟨Z488,Z4142,Z488,Z488⟩,Z1723,(R u80 Z2476 80),Z3611⟩,⟨(R u80 Z816 80),(R u101 Z1892 101),Z2764,Z3859⟩,⟨(R u85 Z1106 85),(R u57 Z2076 57),(R u121 Z2940 121),Z3951⟩⟩,⟨⟨⟨Z146,Z4094,Z146,Z146⟩,Z1520,Z2358,(R u96 Z3309 96)⟩,⟨⟨Z510,Z4158,Z510,Z510⟩,Z1755,(R Z2566 u58 58),Z3670⟩,⟨Z920,(R u101 Z1934 101),Z2797,Z3881⟩,⟨(R u85 Z1157 85),(R (R Z2143 u44 44) u58 58),Z2998,(R Z3972 u48 48)⟩⟩,⟨⟨⟨Z187,Z4110,Z187,Z187⟩,Z1551,Z2381,Z3401⟩,⟨Z618,Z1796,Z2647,Z3735⟩,⟨(R u91 Z970 91),(R u37 Z1974 37),Z2830,Z3912⟩,⟨(R u96 Z1225 96),(R (R Z2219 u75 75) u123 123),(R u121 Z3137 121),(R Z4003 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4036,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1313 u58 58),Z2266,Z3211⟩,⟨⟨Z459,Z4130,Z459,Z459⟩,(R u96 (R u80 Z1652 80) 96),Z2425,Z3545⟩,⟨Z743,Z1865,Z2693,Z3817⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2051,(R u57 Z2923 57),Z3936⟩⟩,⟨⟨⟨Z87,Z4081,Z87,Z87⟩,Z1470,(R u101 Z2317 101),(R u96 Z3297 96)⟩,⟨⟨Z495,Z4146,Z495,Z495⟩,Z1728,Z2488,Z3635⟩,⟨(R u96 (R u80 Z822 80) 96),(R u101 Z1898 101),Z2768,Z3863⟩,⟨(R u85 Z1111 85),(R u121 Z2100 121),(R u121 Z2944 121),Z3955⟩⟩,⟨⟨⟨Z156,Z4098,Z156,Z156⟩,(R u96 Z1530 96),Z2367,Z3321⟩,⟨⟨Z517,Z4162,Z517,Z517⟩,Z1761,Z2588,Z3708⟩,⟨Z924,(R u101 Z1939 101),Z2803,Z3885⟩,⟨Z1180,Z2165,(R Z3099 u123 123),Z3977⟩⟩,⟨⟨⟨Z261,Z4114,Z261,Z261⟩,(R (R Z1574 u27 27) u32 32),Z2398,Z3436⟩,⟨(R Z665 u69 69),(R Z1814 u115 115),Z2652,Z3763⟩,⟨Z1019,(R u101 Z1987 101),(R Z2855 u115 115),Z3917⟩,⟨(R u57 Z1242 57),Z2250,Z3158,Z4013⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4040,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1337 u92 92),Z2270,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z469,(R (R Z4134 u48 48) u115 115),Z469,Z469⟩,(R u37 (R u1 Z1672 1) 37),Z2463,Z3566⟩,⟨(R u80 Z754 80),Z1869,(R u37 (R u21 Z2716 21) 37),Z3827⟩,⟨(R u21 Z1080 21),Z2057,(R u57 Z2927 57),Z3940⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4085 u48 48),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1487 85),Z2336,Z3301⟩,⟨⟨Z501,(R Z4150 u115 115),Z501,Z501⟩,Z1735,Z2541,Z3653⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1906 37),Z2777,Z3873⟩,⟨(R u21 Z1130 21),Z2117,(R u121 Z2975 121),Z3959⟩⟩,⟨⟨⟨Z175,Z4102,Z175,Z175⟩,(R u96 Z1538 96),Z2372,Z3328⟩,⟨⟨Z565,Z4166,Z565,Z565⟩,Z1771,Z2592,Z3715⟩,⟨Z929,Z1958,Z2812,(R Z3900 u20 20)⟩,⟨(R u96 Z1213 96),Z2169,(R (R Z3103 u92 92) u123 123),(R Z3981 u20 20)⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4118,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u96 (R u91 Z1585 91) 96),Z2402,Z3488⟩,⟨Z671,Z1822,Z2659,Z3778⟩,⟨Z1028,(R u101 Z1998 101),(R Z2880 u64 64),(R Z3922 u20 20)⟩,⟨(R u121 Z1268 121),Z2254,(R (R Z3179 u58 58) u64 64),(R Z4022 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4044,(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R (R u91 (R Z1390 u75 75) 91) u92 92) u123 123),(R u37 Z2278 37),(R Z3260 u123 123)⟩,⟨⟨Z475,(R Z4138 u48 48),Z475,Z475⟩,(R u101 (R u65 Z1698 65) 101),(R u80 Z2470 80),Z3587⟩,⟨(R u96 (R u80 Z811 80) 96),(R u37 (R Z1888 u5 5) 37),(R u101 (R u85 Z2742 85) 101),Z3833⟩,⟨(R u21 Z1085 21),Z2064,(R u121 Z2932 121),Z3947⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4089 u115 115),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1507,Z2348,(R u96 Z3305 96)⟩,⟨⟨Z505,Z4154,Z505,Z505⟩,Z1751,Z2560,Z3661⟩,⟨Z901,(R u37 Z1911 37),Z2792,Z3877⟩,⟨(R u21 Z1142 21),(R Z2139 u44 44),(R u121 Z2979 121),Z3967⟩⟩,⟨⟨⟨Z181,Z4106,Z181,Z181⟩,(R u96 Z1542 96),Z2377,Z3337⟩,⟨(R (R Z587 u16 16) u44 44),Z1782,(R Z2616 u59 59),Z3721⟩,⟨Z936,(R u37 Z1969 37),Z2823,Z3908⟩,⟨(R u96 Z1219 96),(R (R Z2193 u44 44) u59 59),(R u57 Z3112 57),Z3995⟩⟩,⟨⟨⟨(R u80 Z399 80),Z4122,(R u80 Z399 80),(R u80 Z399 80)⟩,(R u91 Z1596 91),Z2411,Z3505⟩,⟨(R Z697 u16 16),(R Z1844 u44 44),Z2685,Z3784⟩,⟨(R Z1040 u92 92),Z2023,Z2888,Z3928⟩,⟨Z1288,Z2258,(R (R Z3184 u58 58) u64 64),(R Z4026 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4031 u20 20),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u28 Z1299 28),Z2263,Z3207⟩,⟨⟨(R u65 Z440 65),Z4127,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u96 (R u80 Z1642 80) 96),Z2418,Z3524⟩,⟨Z724,Z1851,Z2690,Z3792⟩,⟨(R u85 Z1062 85),Z2045,Z2909,(R Z3933 u115 115)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4049,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R u28 (R (R Z1416 u20 20) u27 27) 28) u32 32),(R u101 Z2310 101),(R u96 Z3294 96)⟩,⟨⟨Z489,Z4143,Z489,Z489⟩,Z1724,(R u80 Z2477 80),Z3613⟩,⟨(R u96 (R u80 Z817 80) 96),(R u101 Z1894 101),Z2765,Z3860⟩,⟨(R u85 Z1107 85),(R u57 Z2080 57),(R u121 Z2941 121),(R Z3952 u48 48)⟩⟩,⟨⟨⟨Z148,Z4095,Z148,Z148⟩,(R Z1521 u32 32),Z2361,(R u96 Z3310 96)⟩,⟨⟨Z511,Z4159,Z511,Z511⟩,Z1758,(R Z2567 u58 58),Z3680⟩,⟨Z921,(R u101 Z1936 101),Z2798,Z3882⟩,⟨(R u85 Z1166 85),Z2156,Z3052,Z3973⟩⟩,⟨⟨⟨Z189,Z4111,Z189,Z189⟩,Z1553,Z2382,Z3410⟩,⟨Z619,Z1798,Z2648,Z3742⟩,⟨(R (R Z985 u81 81) u115 115),Z1983,Z2840,Z3913⟩,⟨(R u96 Z1226 96),(R (R Z2220 u75 75) u123 123),(R u121 Z3138 121),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4037,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1334,Z2267,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z463,Z4131,Z463,Z463⟩,(R u96 (R Z1654 u92 92) 96),Z2430,Z3560⟩,⟨(R Z746 u16 16),Z1866,(R Z2694 u115 115),Z3820⟩,⟨Z1076,Z2054,(R u57 Z2924 57),Z3937⟩⟩,⟨⟨⟨Z88,Z4082,Z88,Z88⟩,(R u85 Z1475 85),Z2325,Z3298⟩,⟨⟨Z498,Z4147,Z498,Z498⟩,Z1729,(R u57 Z2490 57),Z3639⟩,⟨(R u96 (R u80 Z823 80) 96),(R u101 Z1901 101),Z2770,Z3864⟩,⟨(R u85 Z1112 85),(R u121 Z2102 121),(R (R u121 Z2945 121) u123 123),Z3956⟩⟩,⟨⟨⟨Z159,Z4099,Z159,Z159⟩,Z1532,Z2368,Z3322⟩,⟨⟨Z519,Z4163,Z519,Z519⟩,Z1763,Z2589,Z3710⟩,⟨Z925,(R u101 Z1940 101),Z2804,Z3886⟩,⟨Z1182,Z2166,(R (R Z3100 u92 92) u123 123),Z3978⟩⟩,⟨⟨⟨Z262,(R Z4115 u48 48),Z262,Z262⟩,(R u96 (R u91 Z1580 91) 96),Z2399,Z3439⟩,⟨(R Z666 u69 69),(R Z1817 u115 115),Z2653,Z3773⟩,⟨Z1021,(R u101 Z1988 101),(R Z2858 u115 115),Z3918⟩,⟨(R u57 Z1245 57),Z2251,Z3166,Z4015⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z4041 u48 48),(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z1338 u92 92),Z2271,(R Z3237 u59 59)⟩,⟨⟨Z471,(R Z4135 u48 48),Z471,Z471⟩,(R u37 (R u1 Z1677 1) 37),(R u80 Z2465 80),Z3569⟩,⟨(R u96 (R u80 Z806 80) 96),Z1870,(R u37 (R u21 Z2719 21) 37),Z3828⟩,⟨(R u21 Z1081 21),Z2059,(R u57 Z2928 57),Z3941⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4086 u48 48),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1488 85),Z2339,Z3302⟩,⟨⟨Z502,(R Z4151 u115 115),Z502,Z502⟩,Z1737,Z2547,Z3654⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1907 37),Z2778,Z3874⟩,⟨(R u21 Z1131 21),Z2122,(R u121 Z2976 121),Z3960⟩⟩,⟨⟨⟨Z176,Z4103,Z176,Z176⟩,(R u96 Z1539 96),Z2373,Z3331⟩,⟨⟨(R u28 Z568 28),Z4167,(R u28 Z568 28),(R u28 Z568 28)⟩,Z1773,Z2593,Z3716⟩,⟨(R Z930 u81 81),(R u37 Z1959 37),Z2813,Z3901⟩,⟨Z1215,Z2170,Z3105,Z3983⟩⟩,⟨⟨⟨Z309,Z4119,Z309,Z309⟩,(R u96 (R u91 Z1586 91) 96),(R Z2404 u48 48),Z3491⟩,⟨Z681,(R Z1839 u44 44),Z2661,Z3780⟩,⟨(R Z1036 u92 92),Z2011,(R Z2881 u64 64),Z3923⟩,⟨(R u121 Z1271 121),Z2255,(R (R Z3180 u58 58) u64 64),(R Z4023 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4045,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R (R u91 (R Z1391 u75 75) 91) u92 92) u123 123),(R u37 Z2281 37),(R Z3262 u123 123)⟩,⟨⟨Z477,(R Z4139 u48 48),Z477,Z477⟩,(R u101 (R u65 Z1703 65) 101),(R u80 Z2471 80),Z3596⟩,⟨(R u80 Z812 80),(R u101 Z1889 101),(R u101 (R u85 Z2745 85) 101),Z3835⟩,⟨(R u21 Z1086 21),(R u57 Z2067 57),(R u121 Z2933 121),Z3948⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4090 u115 115),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1510,Z2349,(R u96 Z3306 96)⟩,⟨⟨Z506,Z4155,Z506,Z506⟩,Z1752,(R Z2562 u58 58),Z3663⟩,⟨Z903,(R u37 Z1915 37),Z2794,Z3878⟩,⟨(R u21 Z1144 21),(R (R Z2140 u44 44) u58 58),(R u121 Z2980 121),Z3968⟩⟩,⟨⟨⟨Z182,(R Z4107 u115 115),Z182,Z182⟩,Z1543,Z2378,Z3339⟩,⟨(R u80 Z604 80),Z1785,(R Z2618 u59 59),Z3722⟩,⟨(R (R Z957 u20 20) u27 27),(R u37 Z1970 37),Z2824,(R Z3909 u48 48)⟩,⟨Z1221,(R (R Z2194 u44 44) u59 59),(R u57 Z3117 57),Z3997⟩⟩,⟨⟨⟨(R u1 Z408 1),Z4123,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u91 Z1597 91),Z2413,Z3506⟩,⟨(R u80 Z698 80),Z1846,Z2686,Z3786⟩,⟨(R Z1041 u92 92),Z2024,Z2897,Z3929⟩,⟨(R u28 Z1289 28),Z2259,Z3198,(R (R Z4027 u20 20) u115 115)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
