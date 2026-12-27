import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s2743052 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 12685058221) (lf 66527500738633) (lf 3391869)) (node (lf 10537345173) (lf 127007486189767) (lf 140203907735727) (lf 12080021539)) (node (lf 125355869667493) (lf 132505178595529) (lf 16980599003) (lf 125358687682646)) (node (lf 16040583343) (lf 9298167940976811278492) (lf 3375413) (lf 16040583343))) (node (node (lf 1122313) (lf 1564831) (lf 136905372803301) (lf 117657408552976)) (node (lf 10404369013426501148690) (lf 114912455614601) (lf 141303419347121) (lf 117659019165736)) (node (lf 3288670245) (lf 8855446076609906933904) (lf 139104127525053) (lf 126459138850916)) (node (lf 132503030833297) (lf 123709890896033) (lf 3293515) (lf 132503030833297))) (node (node (lf 756688309946753158) (lf 17248526497) (lf 1941739) (lf 126454038577176)) (node (lf 18144022437905) (lf 1925327) (lf 111830139851395718072385586) (lf 12080472116)) (node (lf 1433773) (lf 14765555860) (lf 141304358969569) (lf 17047576702)) (node (lf 103915996995749) (lf 128108474179749) (lf 3391845) (lf 103915996995749))) (node (node (lf 7674638256168252850316) (lf 55530505183301) (lf 132507057627309) (lf 139648446742556)) (node (lf 15100813465) (lf 1695823) (lf 8121147479) (lf 16107724912)) (node (lf 12684992653) (lf 68725718605853) (lf 3252619) (lf 12684992653)) (node (lf 4094124083) (lf 1044962122311188646) (lf 3457393) (lf 4094124083)))) (node (node (node (lf 13020315782) (lf 16980091053) (lf 62129453998121) (lf 3506557)) (node (lf 47830433718291) (lf 127007083520135) (lf 9372026984762365821102) (lf 15033172003)) (node (lf 10846892702916925472774) (lf 132505178595473) (lf 9372081034554964132026) (lf 131955757547606)) (node (lf 62125695688721) (lf 6510272543) (lf 3350935) (lf 62125695688721))) (node (node (lf 40133852274697) (lf 17114325151) (lf 136904835899561) (lf 139647641436176)) (node (lf 981886983818403986) (lf 936859236700815496) (lf 8892402629997261095088) (lf 15771959336)) (node (lf 128104447402149) (lf 5839151123) (lf 1139548160517701820) (lf 139653278580836)) (node (lf 16174686353) (lf 140752589652128) (lf 3473751) (lf 16174686353))) (node (node (lf 87420906365063) (lf 140750240579744) (lf 1941613) (lf 138548666662936)) (node (lf 53328528744465) (lf 5436448837) (lf 1859795) (lf 138550545711156)) (node (lf 1925295) (lf 12618104419007622332438) (lf 141304224751857) (lf 139654620758136)) (node (lf 103366241173652) (lf 1062975421309026468) (lf 3539301) (lf 103366241173652))) (node (node (lf 12013707411) (lf 13758963909) (lf 9298240007368015970476) (lf 10603749406)) (node (lf 319523) (lf 16040730831) (lf 2039929) (lf 17046683715)) (node (lf 3288719399) (lf 12839366271999406604316) (lf 3547567) (lf 3288719399)) (node (lf 16845873339) (lf 62129454243941) (lf 3391859) (lf 16845873339)))) (node (node (node (lf 4630814725) (lf 139100905971869) (lf 128108608659657) (lf 3408255)) (node (lf 2214797335) (lf 8486430125394151096454) (lf 62129722499121) (lf 16107044899)) (node (lf 11342766215) (lf 123709085556881) (lf 14020088513050675347516) (lf 125359358771296)) (node (lf 97318524493969) (lf 8523538511) (lf 3408201) (lf 97318524493969))) (node (node (lf 110510650499207) (lf 12819341489) (lf 132506789159081) (lf 92369177608216)) (node (lf 121506840682645) (lf 1044949476249731208) (lf 1007733) (lf 139649252048936)) (node (lf 97318121808009) (lf 14698602707) (lf 140754603163886) (lf 136354877866086)) (node (lf 1482931) (lf 6913040483) (lf 3408225) (lf 1482931))) (node (node (lf 96217938911367) (lf 1597507) (lf 68726792429645) (lf 98966515908636)) (node (lf 10805829785) (lf 7315628109) (lf 8389599349) (lf 14362894422)) (node (lf 4094042157) (lf 1761478) (lf 17249050865) (lf 4094042157)) (node (lf 1556658) (lf 108203214782563847118798886) (lf 3457383) (lf 1556658))) (node (node (lf 15944596496403) (lf 1026932878649893058) (lf 62129856897103) (lf 123155906297886)) (node (lf 55528894308389) (lf 1712209) (lf 2097401) (lf 125357748158536)) (node (lf 7449468967) (lf 14832853149) (lf 3277083) (lf 7449468967)) (node (lf 68723570810925) (lf 66528037642343) (lf 3424633) (lf 68723570810925)))) (node (node (node (lf 11208302727) (lf 1564859) (lf 132506789404841) (lf 83572547584016)) (node (lf 10738671764) (lf 12101532526851584983048) (lf 13577312604388730732592) (lf 98967321215016)) (node (lf 15503515783) (lf 8855446076609906966728) (lf 141304224768221) (lf 131956428636256)) (node (lf 11879686313) (lf 6510321697) (lf 3162443) (lf 11879686313))) (node (node (lf 92919001391241) (lf 17248542897) (lf 1925227) (lf 109961363914776)) (node (lf 855771900802187406) (lf 1794253) (lf 1007667) (lf 117659824472116)) (node (lf 1044928033423917192) (lf 14765670596) (lf 140204511707326) (lf 16643981419)) (node (lf 1466515) (lf 107598678076773038304280644) (lf 3514795) (lf 1466515))) (node (node (lf 114909770817673) (lf 1630403) (lf 132507057823949) (lf 123155772080156)) (node (lf 10805813401) (lf 14832738501) (lf 8389566517) (lf 15436636262)) (node (lf 12685025453) (lf 14832853147) (lf 17249018081) (lf 12685025453)) (node (lf 8120606761) (lf 131407277777063) (lf 3342703) (lf 8120606761))) (node (node (lf 10268876947) (lf 56630687899719) (lf 110621361578709332567638062) (lf 136350046027806)) (node (lf 125905692598437) (lf 53331750363153) (lf 8523849851) (lf 131954818023496)) (node (lf 16040468655) (lf 139103322218701) (lf 3227943) (lf 16040468655)) (node (lf 12685107357) (lf 66527500754985) (lf 3539321) (lf 12685107357))))) (node (node (node (node (lf 1204359) (lf 12685058205) (lf 66527500738601) (lf 3416479)) (node (lf 12147957909) (lf 113812943986823) (lf 132507191861423) (lf 1597475)) (node (lf 125356406538405) (lf 114912858284177) (lf 16980598971) (lf 126458199326806)) (node (lf 16040452239) (lf 6510305367) (lf 3391797) (lf 16040452239))) (node (node (lf 40133852209159) (lf 2089151) (lf 132506789388489) (lf 126453501706256)) (node (lf 87421711769747) (lf 128106595131529) (lf 132507057660081) (lf 123156577386536)) (node (lf 3288670217) (lf 8855446076609772716176) (lf 1153060609606910172) (lf 15772450916)) (node (lf 11879653521) (lf 141302345474209) (lf 3342667) (lf 11879653521))) (node (node (lf 900803498022609030) (lf 17248428193) (lf 1958123) (lf 15771828248)) (node (lf 18143888220177) (lf 1794243) (lf 2056419) (lf 15772057652)) (node (lf 1532077) (lf 1761367) (lf 17249067257) (lf 136355548954736)) (node (lf 99517816152213) (lf 1062977070778040516) (lf 3424613) (lf 99517816152213))) (node (node (lf 7674638256168252850312) (lf 55530236715013) (lf 139104127590605) (lf 10603487262)) (node (lf 15100813457) (lf 663631) (lf 8523800679) (lf 16643981379)) (node (lf 15906349229) (lf 68725987057741) (lf 3293443) (lf 15906349229)) (node (lf 12819341499) (lf 1071984270166769830) (lf 3482023) (lf 12819341499)))) (node (node (node (lf 2483101701) (lf 16980091037) (lf 66527500509225) (lf 3539325)) (node (lf 47830836387863) (lf 127008023109831) (lf 9372022478413690945710) (lf 15301640227)) (node (lf 11745435815) (lf 123709085556937) (lf 2072701) (lf 136353804124246)) (node (lf 62125695672337) (lf 8523620383) (lf 3178821) (lf 62125695672337))) (node (node (lf 40134926082057) (lf 140200551866527) (lf 128108474212521) (lf 85772107743256)) (node (lf 1286173) (lf 8560226109437932765320) (lf 9445818464107209818288) (lf 131952670539816)) (node (lf 97318121824393) (lf 1761491) (lf 1153060608667254972) (lf 15435915366)) (node (lf 1466419) (lf 140752589553824) (lf 3490135) (lf 1466419))) (node (node (lf 113809185431687) (lf 1153025970829394080) (lf 68727060930661) (lf 139648178307096)) (node (lf 88521357631641) (lf 6241787981) (lf 1859763) (lf 139650057355316)) (node (lf 1925307) (lf 14430126278) (lf 141304224751841) (lf 139654889193596)) (node (lf 99517749035156) (lf 1062977070777794724) (lf 3359079) (lf 99517749035156))) (node (node (lf 14161191059) (lf 125907840344261) (lf 9298226494919463764140) (lf 13087522846)) (node (lf 417827) (lf 14027448463) (lf 1693419988264583272) (lf 17047249022)) (node (lf 4228259887) (lf 15101305051) (lf 3383707) (lf 4228259887)) (node (lf 1548349) (lf 66527500755045) (lf 3252619) (lf 1548349)))) (node (node (node (lf 1105927) (lf 9298010295745849426076) (lf 128108608659625) (lf 3441023)) (node (lf 10330320810210796666888) (lf 8486466157489704943750) (lf 13577312605488510992464) (lf 16643981347)) (node (lf 15503532199) (lf 132506252353737) (lf 14020088513050675216444) (lf 126458870415456)) (node (lf 132503030849705) (lf 8523538463) (lf 3424585) (lf 132503030849705))) (node (node (lf 92919001325703) (lf 12819341473) (lf 136904835670185) (lf 98966247473176)) (node (lf 1302559) (lf 12175328519692063703106) (lf 958547) (lf 12080144436)) (node (lf 128104447385737) (lf 14430134419) (lf 1153061709118554302) (lf 139653412798566)) (node (lf 12550840499) (lf 106993846205060452603936802) (lf 3440993) (lf 12550840499))) (node (node (lf 113810124955783) (lf 565315) (lf 68726792429613) (lf 13087506460)) (node (lf 10805829777) (lf 14027432133) (lf 8121131109) (lf 15033172035)) (node (lf 4094009381) (lf 14430126278) (lf 17249050849) (lf 4094009381)) (node (lf 1458342) (lf 108203214755541699262988326) (lf 3506535) (lf 1458342))) (node (node (lf 15944596496389) (lf 1630279) (lf 62129856897071) (lf 125354929586206)) (node (lf 55528894341157) (lf 53331750395977) (lf 2040040) (lf 126457259802696)) (node (lf 7449600047) (lf 15101305037) (lf 3375389) (lf 7449600047)) (node (lf 68723570810909) (lf 62129454243913) (lf 3449251) (lf 68723570810909)))) (node (node (node (lf 13355786375) (lf 12819325087) (lf 136904835915977) (lf 98965710602256)) (node (lf 10268868744) (lf 12101532530700077023240) (lf 132507192107217) (lf 11274838056)) (node (lf 1035923583082487942) (lf 8265082710607389065360) (lf 141304224653533) (lf 136354475212896)) (node (lf 132503030833321) (lf 6510223393) (lf 3195211) (lf 132503030833321))) (node (node (lf 110511187435657) (lf 17248542881) (lf 893035) (lf 117657945423896)) (node (lf 104464343359630) (lf 1925325) (lf 811091) (lf 123157382692916)) (node (lf 1044931881915957384) (lf 14765670548) (lf 141304359002361) (lf 16644923512)) (node (lf 1482805) (lf 107598678076773038304280612) (lf 3539297) (lf 1482805))) (node (node (lf 114910844690577) (lf 1728707) (lf 132507057823917) (lf 126454307012636)) (node (lf 10805813393) (lf 15906480325) (lf 7852564533) (lf 1925187)) (node (lf 15906250925) (lf 1126020867820241050) (lf 17248952545) (lf 15906250925)) (node (lf 8120606745) (lf 128108608413863) (lf 3375473) (lf 8120606745))) (node (node (lf 10537312403) (lf 47833655336967) (lf 140203907735783) (lf 138549069316126)) (node (lf 125906229469349) (lf 62127843385361) (lf 8389615707) (lf 136352864600136)) (node (lf 12819226791) (lf 16980353229) (lf 3309863) (lf 12819226791)) (node (lf 16980091067) (lf 66528037642341) (lf 3187075) (lf 16980091067))))) (node (node (node (node (lf 1597575) (lf 16980091061) (lf 57731139051561) (lf 3441021)) (node (lf 12147990677) (lf 127008023060679) (lf 140203773452463) (lf 13422362659)) (node (lf 125356406571173) (lf 132506252353743) (lf 17114816731) (lf 14362173526)) (node (lf 8781505959783715618958) (lf 6510272591) (lf 3522869) (lf 8781505959783715618958))) (node (node (lf 40133852209157) (lf 12819226783) (lf 132506789388457) (lf 15771762704)) (node (lf 102815008792731) (lf 128107132035209) (lf 9445818464107210014928) (lf 125355600674856)) (node (lf 97318121824421) (lf 1728595) (lf 1153060609606910140) (lf 131956697071716)) (node (lf 16174686377) (lf 140752589652176) (lf 3359063) (lf 16174686377))) (node (node (lf 112160656195725) (lf 104466222547104) (lf 1925347) (lf 131951596797976)) (node (lf 53328528777241) (lf 1925339) (lf 2056403) (lf 131953475846196)) (node (lf 1925293) (lf 5839151175) (lf 17249067249) (lf 139654083887216)) (node (lf 103915996881045) (lf 1062977070778040484) (lf 3457381) (lf 103915996881045))) (node (node (lf 7674638256168252833928) (lf 11953832472922519257092) (lf 139104127590573) (lf 92369580261406)) (node (lf 8264866511433774596240) (lf 7449731143) (lf 8523800663) (lf 16644595832)) (node (lf 8707709976289488437388) (lf 68725987057693) (lf 3326211) (lf 8707709976289488437388)) (node (lf 12685107379) (lf 1071983720075411622) (lf 3506545) (lf 12685107379)))) (node (node (node (lf 4630585349) (lf 103915996946589) (lf 132506789404901) (lf 3359103)) (node (lf 47830433718279) (lf 127008023044231) (lf 1974385) (lf 15435874339)) (node (lf 96218610196615) (lf 132505178579145) (lf 68727732019261) (lf 138552827412566)) (node (lf 62125695639569) (lf 8523571287) (lf 3227973) (lf 62125695639569))) (node (node (lf 84122371432583) (lf 12819226783) (lf 136905372803273) (lf 86871619387416)) (node (lf 85835946946058649289785356) (lf 1044945627757707400) (lf 9445818464106941382832) (lf 136350717116456)) (node (lf 128104984289447) (lf 1794259) (lf 2089087) (lf 15772467302)) (node (lf 3959857203) (lf 1153045214430625952) (lf 3178845) (lf 3959857203))) (node (node (lf 96217938927759) (lf 140750240481440) (lf 68727060930637) (lf 86871887822876)) (node (lf 10805829789) (lf 6241755205) (lf 1728691) (lf 13423370312)) (node (lf 128655344124076) (lf 1761490) (lf 17249050873) (lf 128655344124076)) (node (lf 103366241058964) (lf 1892455) (lf 3408231) (lf 103366241058964))) (node (node (lf 945853788618653843) (lf 15369576645) (lf 1957999) (lf 109961766567966)) (node (lf 811043) (lf 16040714439) (lf 17181909224) (lf 117661166649416)) (node (lf 7449485359) (lf 139103322218715) (lf 3375385) (lf 7449485359)) (node (lf 68723570860085) (lf 57731273498697) (lf 3375481) (lf 68723570860085)))) (node (node (node (lf 2617319431) (lf 1564735) (lf 136905372803303) (lf 3473791)) (node (lf 87971199090824) (lf 1646665) (lf 13577312605488510992432) (lf 16912449571)) (node (lf 127004935774343) (lf 132505178546321) (lf 14020088513050138345532) (lf 15033262176)) (node (lf 11879702673) (lf 1843297) (lf 3457353) (lf 11879702673))) (node (node (lf 110511187370119) (lf 17248542909) (lf 9150666052579048063176) (lf 10201096216)) (node (lf 87971601793166) (lf 1695949) (lf 1007715) (lf 13087703092)) (node (lf 792726454291169416) (lf 14832787605) (lf 140754603163838) (lf 16107044971)) (node (lf 12148170899) (lf 15504023779) (lf 3473761) (lf 12148170899))) (node (node (lf 927837191354310790) (lf 811075) (lf 68726792233005) (lf 109961632350236)) (node (lf 15100813471) (lf 14832771277) (lf 8121131061) (lf 15033983072)) (node (lf 7315365933) (lf 761947) (lf 141303956250849) (lf 7315365933)) (node (lf 1556646) (lf 108203214782563847118569510) (lf 3211631) (lf 1556646))) (node (node (lf 29139004497941) (lf 47834058006599) (lf 69826572574799) (lf 15771877406)) (node (lf 88255274378863047984037892) (lf 62127843418185) (lf 17181909224) (lf 13422649416)) (node (lf 11879702695) (lf 16980386013) (lf 3227941) (lf 11879702695)) (node (lf 68723570745373) (lf 62129454243881) (lf 3473785) (lf 68723570745373)))) (node (node (node (lf 13356032135) (lf 17114325179) (lf 136904835915945) (lf 13087408144)) (node (lf 10738671752) (lf 12101532530700077006856) (lf 132507191877809) (lf 13087604776)) (node (lf 1384489) (lf 8855378520966094717072) (lf 141304224653501) (lf 138553498501216)) (node (lf 11879686289) (lf 1585320401323032608) (lf 3244363) (lf 11879686289))) (node (node (lf 110512261177481) (lf 12685025441) (lf 909419) (lf 123155503644696)) (node (lf 1318945) (lf 1695939) (lf 811059) (lf 125356405981236)) (node (lf 1044931881915941000) (lf 14094467220) (lf 17249067261) (lf 16913358972)) (node (lf 33538661834789) (lf 107598382910851810972958756) (lf 3309923) (lf 33538661834789))) (node (node (lf 6493974569610265067656) (lf 1859779) (lf 139104396091597) (lf 15771861020)) (node (lf 15100813469) (lf 15906611405) (lf 8523817079) (lf 1597547)) (node (lf 12684992677) (lf 1810525) (lf 9482770506747171700960) (lf 12684992677)) (node (lf 8120508441) (lf 1071984270166999238) (lf 3408241) (lf 8120508441))) (node (node (lf 12147925139) (lf 56630687883271) (lf 132507192058031) (lf 139648580960286)) (node (lf 125906229502117) (lf 62128917192721) (lf 8389615675) (lf 139651399532616)) (node (lf 11745419407) (lf 14832738461) (lf 3195179) (lf 11745419407)) (node (lf 103916399665309) (lf 62129454227529) (lf 3219847) (lf 103916399665309))))) (node (node (node (node (lf 1597587) (lf 12684992669) (lf 66528037642313) (lf 3473789)) (node (lf 810733705035423890) (lf 118210990497927) (lf 8855513644349823500462) (lf 14362001443)) (node (lf 1368103) (lf 123709085573265) (lf 17114816699) (lf 15772336214)) (node (lf 1450033) (lf 8523620439) (lf 3211583) (lf 1450033))) (node (node (lf 22541666230281) (lf 17114325167) (lf 136904835899593) (lf 136349106503696)) (node (lf 120407194820755) (lf 1044949476249747652) (lf 9445818464107210014896) (lf 126455112319016)) (node (lf 92919941079177) (lf 6107619411) (lf 1153060609606779068) (lf 136354743648356)) (node (lf 132503030800529) (lf 123709823778976) (lf 3408215) (lf 132503030800529))) (node (node (lf 112161730035853) (lf 140750240579760) (lf 2056427) (lf 136349643374616)) (node (lf 53328528777233) (lf 1053962173398220994) (lf 2056371) (lf 136351522422836)) (node (lf 1532079) (lf 5839151127) (lf 17249067233) (lf 138555109113976)) (node (lf 103366241173668) (lf 1044961022799544484) (lf 3506533) (lf 103366241173668))) (node (node (lf 10403094675) (lf 11953940561512599404548) (lf 8855504637150434525356) (lf 98966650126366)) (node (lf 303139) (lf 14027448519) (lf 7986798679) (lf 16913031292)) (node (lf 1433647) (lf 68725718491165) (lf 3350935) (lf 1433647)) (node (lf 12685107355) (lf 1908841) (lf 3359091) (lf 12685107355)))) (node (node (node (lf 4630618117) (lf 139100905971885) (lf 136904835916005) (lf 3383707)) (node (lf 1253401) (lf 7896134315035445444742) (lf 62129722695729) (lf 1925155)) (node (lf 127005338443943) (lf 132506252353741) (lf 14020088513050675347548) (lf 139652339056726)) (node (lf 11879702697) (lf 6107619359) (lf 3375433) (lf 11879702697))) (node (node (lf 92918464454791) (lf 17114325151) (lf 136905372803241) (lf 10200834072)) (node (lf 121506572230797) (lf 1044949476249747592) (lf 9445818463007429755056) (lf 138549740404776)) (node (lf 128104447402121) (lf 1728659) (lf 14093884496544902529086) (lf 131956831289446)) (node (lf 3557187603) (lf 1859683) (lf 3318163) (lf 3557187603))) (node (node (lf 113810124972175) (lf 140750106263712) (lf 68727060930605) (lf 10469269532)) (node (lf 88521357598865) (lf 7315497029) (lf 137454121795762) (lf 14362001475)) (node (lf 3288703013) (lf 14430126278) (lf 141304224686305) (lf 3288703013)) (node (lf 12752142502) (lf 108203214782563847118798918) (lf 3424615) (lf 12752142502))) (node (node (lf 1220629) (lf 15369609413) (lf 69826572574823) (lf 117658348077086)) (node (lf 1351717) (lf 16040714383) (lf 17181909224) (lf 123158724870216)) (node (lf 4228243495) (lf 16980353243) (lf 3522841) (lf 4228243495)) (node (lf 68723570860061) (lf 57731273498665) (lf 3408249) (lf 68723570860061)))) (node (node (node (lf 9597689991) (lf 1432179320012783646) (lf 132506789404873) (lf 3539327)) (node (lf 87971199090824) (lf 12101532530700077023300) (lf 13577312605488242360368) (lf 17046683683)) (node (lf 15503581351) (lf 132506252353681) (lf 14020088509751603462204) (lf 15772418144)) (node (lf 16174686383) (lf 6510321745) (lf 3490121) (lf 16174686383))) (node (node (lf 110512261111943) (lf 12819243169) (lf 9150666052578913616040) (lf 13087473688)) (node (lf 104464343359642) (lf 1679555) (lf 1007699) (lf 109963242962996)) (node (lf 1044931881915957412) (lf 14832672917) (lf 140754603065534) (lf 16108052592)) (node (lf 1532083) (lf 1876069) (lf 3490145) (lf 1532083))) (node (node (lf 114908697059465) (lf 1614019) (lf 139104396091621) (lf 117658213859356)) (node (lf 88521223381137) (lf 15906513101) (lf 8389566565) (lf 15302418532)) (node (lf 11879686309) (lf 16846135515) (lf 17249018097) (lf 11879686309)) (node (lf 3557105689) (lf 108203214782563297027211302) (lf 3285391) (lf 3557105689))) (node (node (lf 99516071190675) (lf 56630151028807) (lf 69826572574767) (lf 131951999451166)) (node (lf 99517413531813) (lf 62128917192777) (lf 2056315) (lf 15772221512)) (node (lf 12819243183) (lf 15101304989) (lf 3326245) (lf 12819243183)) (node (lf 12685107381) (lf 66527500755017) (lf 3506553) (lf 12685107381)))) (node (node (node (lf 891803995215036551) (lf 1564847) (lf 128108608430249) (lf 109960827043856)) (node (lf 87971199090824) (lf 114912455614661) (lf 141303419347153) (lf 109962437656616)) (node (lf 2751782949) (lf 8855446076609906966672) (lf 141304224522429) (lf 139653010145376)) (node (lf 16174686381) (lf 141302345474257) (lf 3260747) (lf 16174686381))) (node (node (lf 110512261243017) (lf 17248526513) (lf 876643) (lf 125354526933016)) (node (lf 53328528793629) (lf 1794255) (lf 679987) (lf 126455917625396)) (node (lf 10994736881380318609442) (lf 120960373522580) (lf 141304358969585) (lf 17046683755)) (node (lf 93091568025196665124454420) (lf 107598678076773038304034852) (lf 3375461) (lf 93091568025196665124454420))) (node (node (lf 7674638247921714299016) (lf 1613893) (lf 139104396091565) (lf 136349911810076)) (node (lf 10805780625) (lf 15906480269) (lf 8121147495) (lf 1925315)) (node (lf 15906218149) (lf 68725987057755) (lf 3227907) (lf 15906218149)) (node (lf 4228358203) (lf 1071984270166999206) (lf 3441009) (lf 4228358203))) (node (node (lf 99516339658901) (lf 118211393167559) (lf 140203907735759) (lf 11274616867)) (node (lf 98967590600869) (lf 123709085573321) (lf 17114833147) (lf 123159664394326)) (node (lf 16040452263) (lf 16980353181) (lf 3309867) (lf 16040452263)) (node (lf 139100906021045) (lf 62129454227497) (lf 3375485) (lf 139100906021045))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x5323a6c1b103a1 0x17023a7c21d044e 0x1d462ee85c18c06 0x16923a9c2030391) (w 0x180c30045a58c1e 0x9123aac5b10c03 0x132c1ef47578256 0x1d6e237852e8eb3)) (q (w 0xb1c023804b00bd 0x12e2628530808f 0x148c19c845704e1 0xcea02fc32d0a02) (w 0x148a3aec523098a 0x183c306475f89fe 0xd423b1c5ff0ec3 0x18042ee476584fe))) (q (q (w 0x1da6249850f0ecf 0x1dae2a685590e39 0x86e10d82250299 0xf3a112c0d10139) (w 0x183c2f6476d8762 0x14f4293476f8c1a 0x20c19d477189fe 0x1c6c06a86788ee7)) (q (w 0x150c2a6874a8eeb 0x38406886708eef 0x13023bdc09d0ef3 0x13ca2b5c56b0bce) (w 0xcac1a645e78836 0x1dfe1f884968efb 0x1ddc3a3853d0e91 0x88c23d85328f03)))) (q (q (q (w 0x1e1611781d48f07 0x7423c3c43309e9 0x10ac1e14789845e 0x1e3608983e08f17) (w 0xd3a2dbc5b90b6d 0x9a419c4285850a 0x1e4627f85248f1f 0x17fa3c9c3eb0e21)) (q (w 0x10b427a47958c1e 0x1e6604186508f2f 0xd023cdc1990299 0x694127479d84d2) (w 0x1e8618983ac8f3f 0x176a3d1c0830d6d 0x10cc27947a58c1e 0x1ea622b852a8f4f))) (q (q (w 0x16823d5c0830d95 0x4fc159857f0b5e 0x1ebe08881d28f5b 0x1ec603e81b50391) (w 0x91a3d9c07d0011 0x81429347b5834a 0x344114824c8f6f 0x1eee195833a8f73)) (q (w 0x7523dec22303a1 0x1f0611087bf8222 0x7423e1c2290175 0x84429347c58372) (w 0x1f2627287488f8f 0x25a3e5c5030299 0x2043cc40978196 0x1f361bf833a8f33))))) (q (q (q (q (w 0x5323e7c1b10391 0x180c2c147d182ae 0x1f4e37280088b07 0x18fa3eac07b0681) (w 0x7523ebc64507f6 0x38435d47d98216 0x1f7607086fe8fb7 0x74a307c60f0b95)) (q (w 0x14041ad47df899a 0x15fe2bf813e86b7 0x932306c7a50c19 0x19ac00447a5834a) (w 0x10c40d2813a8cd7 0x1f8e2f986048fc3 0x144a3f2c3db09e5 0xdf43ce47e786ca))) (q (q (w 0x1fa601d809c8f3b 0x133a3f5c35d0a25 0xb6c23445198a32 0x1fbe13683c68fdb) (w 0x16cc3f8c5f30b25 0x57c23445b38536 0x4f23f9c3c3078e 0x1fd6234815b02be)) (q (w 0xcfa3fbc20f0299 0x7fc3fb47f986ba 0xe743aa851283ff 0x1fee2f5859c8fef) (w 0x72a3fec4b50775 0x118c1e147ff8362 0x15962b385649003 0xf1c0ad84a10fd9)))) (q (q (q (w 0x128607d83c5027a 0x5322b3c5b90b55 0x1d541ce45ab836e 0x1fb610c82488eab) (w 0xb1a401c2f70739 0x12b425382e708c2 0x141c0a6480584b2 0x165e2dc8596900f)) (q (w 0x86a2b7c5690add 0x334127824d040e 0x15842af80008b73 0x29605280b68abf) (w 0x7422b0c1eb0a25 0x71a404c1170b56 0x6c4361480b8362 0x43e087814c901b))) (q (q (w 0x202a2b4c5690b09 0x97c1e3458581fa 0x204617b8296901f 0xaca202c4050e49) (w 0x7dc0a6459d8b3a 0x8340fe814c9027 0x8362f185e083fb 0x7222c8c5c10b21)) (q (w 0x178c2ca45e182ba 0x205623283c48b2b 0x201a40bc2230a65 0x34c1224807888e) (w 0x206e27f85329033 0x2076037835d0675 0x1ac240fc22f0a71 0x133a410c6a1070e)))))) (q (q (q (q (q (w 0x1b2411c32f0372 0x14e2036c07b0146 0xe4031422b8456 0x209e225850e904b) (w 0x1442414c77d0e0d 0x8aa415c44f03e2 0xfc04f422b8a0e 0x204e1008812905b)) (q (w 0x69c412482f8392 0x20c62ac84f0904b 0x20ce1a484bb079d 0x73a026c04d00c5) (w 0xe4c3a440638442 0x74a41ac1dd0446 0x155427748378362 0x15062a084f09073))) (q (q (w 0xd3a41dc7e30b85 0xcac1a7483d8666 0x774418870b107f 0x88441a86789083) (w 0x75c363874d03ba 0x204a41ac84103ba 0x532420c2050e7a 0x172a0fcc1f9040e)) (q (w 0x112c1e885110f2a 0x109c27945cb8762 0x172e26b85ca8f2b 0x71a41ac8311069) (w 0x50e0a181b30202 0x13d2421c8310d8d 0x1ecc0e448458ab2 0x20dc00e81171026)))) (q (q (q (w 0x20c439d81b104b2 0x211e00e81d28f67 0x46c424c21f0e99 0x1ecc0d88847106e) (w 0xbb424447b3823a 0x20d40ee87b29097 0x1ece0ee81d71086 0x12542efc5f30bbd)) (q (w 0x5ec08d48358b9e 0x210e26687df03a2 0x20d6225883507a1 0x172a426c0190139) (w 0x20d22e5c4f908de 0x26241ac3b108de 0x87c0fc484f8106 0x1fb2428c24d049e))) (q (q (w 0x67c0cb814d03f2 0x20c0e547ed90a2 0xde418583ac90a7 0x170e2f985c290ab) (w 0x14422e8c5e30ba1 0xf6c0e948578896 0x178c2e243db869e 0x178e20784f28b8b)) (q (w 0x164a42cc0830391 0x131c0e445938bbe 0x87c0cf814c8bbf 0x216e124824f0432) (w 0x17c242ec117039d 0x13e427585130fc6 0x212440945f189a2 0x1dbe3b784ea8fc7))))) (q (q (q (q (w 0x14aa42fc2190299 0x88c0e7486186ea 0xe4c3be863a90c7 0x88c32582210c5a) (w 0x1ac423800890cb 0x1d32433c34d06a2 0x191c0ec863310ca 0x21623d9c8310f66)) (q (w 0x38404c48698362 0x115c292486b8106 0x1f460bb87d090db 0xcf2437c01b07c1) (w 0x1d9c24c48718106 0x6d40e547678a1e 0x15962b2800090e7 0x204a43ac4f90ecd))) (q (q (w 0x4640e94877832e 0x21ee278873a90f3 0x93c126821f1025 0x1d140c6862890fb) (w 0x22060c6862090ff 0xf52441c3930cf1 0x11b4299488584f2 0x22260bf81ce910f)) (q (w 0x222e28188490299 0x11bc24b85930535 0xec41e8459385f6 0x223e00c81d2911b) (w 0x7522f0c5e10395 0x224e0838891842a 0x73a44ac46f0929 0x5f405d4897842a)))) (q (q (q (w 0x752116c22d03aa 0xec41e9417582ea 0x226e27382791133 0x1d3244ec15f0a55) (w 0x21ac3d9489f8446 0x21ae40385328f67 0xcea2e7c5f30b9d 0x5d412645f386ea)) (q (w 0x7ec0a68175843e 0xe543ed85530412 0x22863d981d90d86 0xea20bcc179100d) (w 0x228e27085f106ba 0x1fbc452c15d01fd 0x1adc35f86bd076a 0xf9c20583f90806))) (q (q (w 0x6400448a7823a 0x2740ea80791153 0x1b2c11188ab8132 0x228e0f586b51146) (w 0x229c45182351155 0x1b2435a83950fb6 0x22860ec87b31142 0x228e10481fb0299)) (q (w 0x6e41a7801b0011 0x26404e8867099a 0x2284453c6b910cf 0x76435a83950fb6) (w 0xe4c33348a18f66 0x88c11086cb1157 0x7641ca87db0492 0x22aa450c8a10f66))))))) (q (q (q (q (q (q (w 0x22a404e48ad8442 0x22a445681d49153 0x151c365809900f2 0x1ad41ca87db1142) (w 0x1ad445387b303b2 0x1ecc1ca81d90fb6 0x5040a382128fb7 0x229e26385329143)) (q (w 0x220a457c3b507b9 0x22a4458c1d50442 0x22a6372809900f2 0x84a459c7db01c2) (w 0x7e44518159036e 0x88c124824d03a2 0x1cec0ba88b30e92 0x5d63ed87b301c2))) (q (q (w 0x5d42a388a90e91 0x7520bac7db01c2 0x22ce08388a98442 0x3840ba88670e15) (w 0x5d641887db0dca 0x1b9631981dd0d8d 0x1f6e0ec81d70c8d 0x5d441886e58dca)) (q (w 0x13843e441758f66 0x14d424088068f67 0x1fec2c647c98a6e 0x21dc42d47fb8566) (w 0x111c284486790fa 0x122e221848a8a13 0x121a149c2590525 0x96414844878886)))) (q (q (q (w 0xa3e12c828e8523 0x1222138c25704e1 0x110423344898886 0x11a6220846888cf) (w 0x212a235c44108d5 0x15543cb484b8886 0x1fe03f87528aab 0x99a084c0e90211)) (q (w 0x10f423c426784a6 0x996129826488f3 0x3d21d9c43f0765 0xfb444d40f581ce) (w 0x17c626e85f08ea7 0x1fd2402c1451009 0xfa441a47f58882 0x172e1f485ca906b))) (q (q (w 0x164a02fc2c300bd 0x14023459387e6 0x62b18000808f 0xaca09fc57d027d) (w 0x166c15945638b32 0x16662cf82b28afb 0xaca2cdc5a10565 0x16f41d942b38b46)) (q (w 0x180c2f484c08767 0x158e2fd85628983 0x15f209fc5fd027d 0x17ac2ba457d8bfa) (w 0x15e62f585788aeb 0x16622c6c5eb0b19 0x16bc00045998bae 0x166e2d7859a8003))))) (q (q (q (q (w 0x222bbc5890aed 0xaf400445898dbe 0x96e12d8008857b 0x2212bc2570011) (w 0x1b74004459f8d06 0x94612880088b43 0x2212cc2590011 0xadc004425d84ba)) (q (w 0xb0e1618008856f 0x222d1c69d0011 0x1b3400445af8dae 0x175e37380088b7b) (w 0x222f4c6eb0011 0x1b4400445eb8dc2 0x17f636c80088bf7 0x22301c6370011))) (q (q (w 0x1ad400446378daa 0x187630e80088d07 0xb1a004c6530011 0x141634007800e) (w 0xb1e07683b2800b 0x20d21d9c80903a9 0x138c2e5465389c6 0x17e15c805e8b97)) (q (w 0xac215cc4290941 0x1286189842304da 0x72c34ec5e10201 0x1400387d28d6b) (w 0x135c42b46cd8e76 0x1b560b185268da3 0xb6c26286d788ce 0xdd43ae833b0682)))) (q (q (q (w 0x1b7607d88728db3 0x168a36fc74f03a1 0x9e435f46e180f2 0x11bc35f46e78d6e) (w 0xfec35e46eb8d8a 0x101c378475d8d8a 0xfec397480987f6 0x44412d483587d6)) (q (w 0x1b5c29148578fbe 0x134c26a86bc8daf 0x1adc20086bc90e7 0x21f608983de90ef) (w 0x9320acc15902f1 0x67442f4179844e 0x217e1278249032a 0x65444dc21f0499))) (q (q (w 0x143a45ac85f1146 0x170430083bb096a 0xbdc14e48b789ae 0x149c0ad87ca9173) (w 0x13fc29a415b8a56 0x71c0af81008f97 0x22ee2958527098e 0x6560ce81950299)) (q (w 0x6c40cec22103a1 0x884111867c917b 0x23062818526917f 0xaa2461c04904ad) (w 0xdec3c748c58506 0x232629e87ca918f 0xf3a465c2290495 0x1a2a466c3b108de)))))) (q (q (q (q (q (w 0x233e07380ed0776 0x1b42468c44b0771 0x88c2ae48d389f2 0x14e246ac24f048a) (w 0x13f428948d78446 0x5b429748d983de 0x14f43c8416b82d6 0x232e2a288ca91b7)) (q (w 0x223246ec22f0f95 0x17d20b4c16d02d2 0x8143e7416d8b8a 0x237e102880a8b8b) (w 0x2262470c223048d 0xac14d489989be 0x114c0a8851091c7 0x16ba0a8c4530ffa))) (q (q (w 0xa12229c007000a 0x137c44642858656 0xcf416c83808ffb 0x239e2e885f491cb) (w 0x92a474c00704b1 0x8a406687c9033e 0x45c1ef48eb8a8a 0x142fd48ed88fa)) (q (w 0x91a477c707000e 0x88412348f1843e 0x23d6261853891e7 0xe7247bc287069d) (w 0x1d3c3e445b38b66 0x1d3c43548f98a8a 0x21ae2a2819f032e 0xa6247dc4c50671)))) (q (q (q (w 0x2143e748fd84c6 0xdec36648ff8406 0x143c41d83b89203 0x240e26b84510592) (w 0x2416180830d0d99 0x9c20f4c1e90285 0x241e19d833d05b2 0x140c292490980fa)) (q (w 0x2436080880a9217 0x1012487c00504ad 0xb9c18c44058812 0x67c0cb814c9223) (w 0x24562ab84f09227 0x2248bc28d069d 0xa1c4744919810a 0x13ec28748e984fe))) (q (q (w 0x246603e89189237 0x121a48ec07d0679 0xccc12d491f8302 0x2140fe81c89243) (w 0x13b629f84ec83fb 0x135c13084510771 0x248e2ea847888a3 0xf7a492c10b039d)) (q (w 0x17da3f2c3dd0fca 0x9b419e49278b6e 0x10b42ab84f49253 0x27401a86e089eb) (w 0xbfc1d5492b8132 0x11bc27c8768925b 0x24c62a584f0925f 0x24aa499c0790131))))) (q (q (q (q (w 0xfdc275492b81c2 0x24de22b8522926b 0x2741a7801b0dc1 0xea249cc32b0132) (w 0x244c44d493b86ea 0x216e42d81fb1146 0x38449ec5531275 0x2506070809c927f)) (q (w 0x75411083930cc9 0x93422d874e9287 0x11ec4354945894e 0x9240f281d090d7) (w 0x156c0708913043a 0x88c126421d8d52 0x164e13c8592928f 0x2512437c01910dd))) (q (q (w 0x1a9c352821d08f6 0x101c1fb84010d56 0x1aa41f388450d5a 0x151c070892b0d3e) (w 0x25160708938908b 0xed43a781570791 0x112c35385370d4a 0x97c13c846d0892)) (q (w 0xa7414d84970932 0x151c35483ab05e2 0x165c1068021030e 0x138427585f70bea) (w 0x87435589450d42 0x1a7c2a38845128e 0x13444a080e11256 0x250a10ec93f0d5e)))) (q (q (q (w 0x1a8404c86e10032 0x874358894101c2 0x20c407089390d5a 0x1a7e2a184f0843b) (w 0x7541c382230d61 0x24e4350809d0032 0x264370821d0d46 0x74c00c809a8d4b)) (q (w 0x1abe2a684f08d4f 0x19941c4834d0d41 0xe2435046e181a2 0x34433286e10656) (w 0x87610e86a30d4a 0x13aa352c53d1035 0x154442d46e1880e 0x211620a84f29037))) (q (q (w 0x126242dc7df069d 0xd412d492b85fa 0x250e06c80989273 0xf3a199c3330699) (w 0x40213bc47104ee 0x90404c49458782 0x1d563aa8516928f 0x168a444c1811111)) (q (w 0x229c431494980fa 0x252e08b8485114f 0x253604580290125 0x23424a7c40f09dd) (w 0x124a468c3b109ae 0x97c19c460d8c1a 0x254e195833892a3 0x9121ecc3d90235)))))))) (q (q (q (q (q (q (q (w 0x19924aac0d3032a 0x14d24abc38b117a 0xd4c41089598a86 0x75426384cd003a) (w 0xe2c332435383a2 0x256e11182210d62 0x131c44483d910c5 0x150c27785350a6e)) (q (w 0x744266834c87b3 0x256c1a983d91042 0xf664ab86b086a7 0x76c34c895b0e99) (w 0x87431883530d5a 0x2086136833886a7 0x1f8a2c9c0290b25 0x183c41947e38d52))) (q (q (w 0x20c435648338b4a 0x256e18984ae92af 0x1a8419588470695 0xcac47b495d8726) (w 0x8844ae866492bf 0x6c43e789490e9a 0x19963f1889f0d62 0x255a3f1c0e31169)) (q (w 0x18c4332869903b6 0x8761a986a3043a 0xd4e1d883e90775 0x133a0b6c16d09d5) (w 0xbac05d4665876a 0x79c10180a8916b 0x25260af80fe8153 0x14924abc03f0135)))) (q (q (q (w 0x257623284ff0412 0x258619d82d90679 0xf3a472c8e50675 0x5d434d496388da) (w 0xee43a884928d37 0x14c448f853492cb 0x259e13683c2923f 0x7224b4c0330275)) (q (w 0x21c41a084cd0a3e 0x25b619588c692d7 0xab24b7c3010561 0x3841d449718512) (w 0xc2c1d349738aa6 0x25de0d284ae92eb 0x20c4bcc26d0681 0x25f6197833a92f7))) (q (q (w 0x24a2485c4571215 0xed41e3497f865e 0x260e2a987b69303 0x148a4c2c2e90a6d) (w 0xb4c16b8339098a 0xcc6198834c85a7 0x13ca169c2d505a5 0xc042564987883a)) (q (w 0x262e24184a69313 0x254a4c6c03304a1 0x13241e1495384da 0x6e400c8250931f) (w 0x1b724c8c1d103aa 0x6e40e9499380ee 0xf1c4a483c2932b 0x8924cbc4c91293))))) (q (q (q (q (w 0xe2433488bf1322 0x1b4c3be86cf070e 0x1a6a4a0c9410cd3 0x38404c8079131a) (w 0x25fa334c9410cd2 0xd404e469b80f2 0x26362a787a89283 0x13c24c8c17108f1)) (q (w 0x14fc27849998a76 0x266e2a484ee8a7f 0x13aa4cec22303a9 0x267e44c88e791ce) (w 0x74a4d0c3750671 0x6c42d49a38226 0x132c0e949a58032 0x26a604185c4934f))) (q (q (w 0x14a24cdc4151335 0xfc04e49ab86ba 0xf5e08383d6935b 0x7424d7c0fb0ffd) (w 0xa3449049b1898e 0x71a490c351069a 0x1e6a0d9c0fb0366 0x6c149479b831e)) (q (w 0x26ce15382b105da 0xb4616883550565 0xf3c1e981710211 0x26de1da878c936b) (w 0x134c225816d0771 0x6c404281ca82db 0x9de1f982769373 0x190c00280070c05)))) (q (q (q (w 0xbfc18580049377 0xfdc203872e937b 0x13e40f987e68e5f 0x26de20989b68fcf) (w 0x121a4dfc3730f1d 0x167a4e0c18305de 0xbdc2d949c380fa 0x271e10f8924938b)) (q (w 0x3a4273827907a5 0x112c1dd49c981da 0x233c41d850e9397 0xf424e6c68b0896) (w 0x4444e149cf88de 0x1f624e1c1b103a6 0x5dc09b49d1843e 0x6c4347882e93a7))) (q (q (w 0x20be0d889c71386 0x8844e1c38b0cc5 0x1a2444f86970e9a 0x20be417867f02ea) (w 0x11bc342842d0d21 0x3b407483d11392 0x239c4e449d587ce 0x1a344e4868493af)) (q (w 0x9224ecc415085a 0xcac49449db81a2 0x277e07b813693bb 0x27324f0c42909e5) (w 0x1a5a4e6c68b09ae 0x3a44e749e38a86 0x20c41649cf81da 0x112c467482d81c2)))))) (q (q (q (q (q (w 0x7dc0d949e58d16 0x6fc0f9864e8367 0x39c075806f0102 0x39e417868109b2) (w 0x39c30087eb0675 0x160c417868109b2 0x1e9611187a48fd7 0x136426083250fd5)) (q (w 0x3ac076882f0d02 0xf7c176828e8fd7 0x275e1fb89d693cf 0x1fac0f989430c9d) (w 0x20bc340858301ce 0x233c22586908b07 0xf9c214842f0d16 0x13cc417868109b2))) (q (q (w 0x20bc34081d70cfe 0x13644f2464f8b82 0x1e323f5c82f0d02 0x76c349494393ce) (w 0x18bc41786810c9e 0x11fc4c445838b06 0x193e279869288ff 0x13e44c4c69f0d2d)) (q (w 0x6e4088859e93cb 0x279e11181d103aa 0x20bc34081d90cfe 0x279434984f90d2e) (w 0xf9c4ec45838b06 0xe4c33144ed89da 0x276611182210d2e 0x38406889c30d11)))) (q (q (q (w 0x279604080989387 0x9342ad83870d11 0x6940ed862f1386 0x20bc34081d90cfe) (w 0x270c4f386969387 0x1a040ec867f13b2 0xb5c15849c3905e 0xed401f87f30786)) (q (w 0xb5c1e149d984da 0x1a2c4ec868c93cf 0x101c1fd83f10d0a 0x13ac348868f07ce) (w 0x7640ed867f0c5e 0x1a0426c850b1386 0x270e2c185ef105e 0x106c34689d513c5))) (q (q (w 0xd74192833a93b3 0x1a5c27c89cd0ad6 0x16fc2b4854301ce 0x1a3420787eb0b92) (w 0x13cc4ec86851392 0x136407680eb09e2 0x160c2e6882f0d02 0x13ca073c9c30d26)) (q (w 0x1a5c422868d13aa 0x1734073869109da 0x39e4e186930b06 0x1a144e488450d19) (w 0x1a4c2c185cd09ea 0x270c32740eb9386 0x10740eb867e864b 0x20bc34089c90d1a))))) (q (q (q (q (w 0x1a344e7898889db 0xc9427686850836 0x39c31780eb0d22 0x270c34985830b9a) (w 0x39c1f3832481cf 0x3ae0db81ce81cf 0x1a52192c1eb048d 0x932276c0e70d5e)) (q (w 0x644026458381be 0x1a2c1fd88ce809b 0x646417868109aa 0x1442b836f0671) (w 0xab415882e70526 0xfc136869b0856 0x1a3c1e689d70d0a 0x135407386950686))) (q (q (w 0x76c31781d90cfe 0x20bc34084ed0d26 0x1a6c144859e8b93 0x25a40db879a8b3f) (w 0xbb42cf828f108e 0xed4089841307be 0x231a2cfc68f136e 0x118c342842b131e)) (q (w 0x1a342e489d704de 0x39c34a83430b3e 0x18bc0ec867f09aa 0x1a04276869303b6) (w 0x88c3524463905e 0xf444e7846d0d2e 0x228a074c0ed01d2 0x14f411188db1296)))) (q (q (q (w 0xe1c34b40ed8d1e 0x1124074868d01da 0x17b42e0860f0322 0x1a2c1fd84eb0bde) (w 0x24fc34484d508c6 0x20bc34081db0c5e 0x13b434980e70d2a 0x3441c4866281d3)) (q (w 0x1a2407486911036 0x1a4c0ed862f127e 0x1a3c073869509da 0x1a4a073c82f0d02) (w 0x139434b84e10d3e 0x1df434340e781ce 0x19a431a40e781ce 0x3b612a82c681d3))) (q (q (w 0x22620c8c53d12b9 0xfac3fe42c787d6 0xb4621d82d088c7 0x233202fc36f00bd) (w 0x13643f344ed87d2 0x172616589028b3f 0x20ca317c5530fc5 0xfec0b6463589ce)) (q (w 0x53e0a7815082db 0x54619182b50641 0x2422190c4e309d9 0x135c0a74323865e) (w 0x1ab401b87d2829f 0x193e07b88de89db 0x1f1a331c007121d 0xdfc04282110bbe))))))) (q (q (q (q (q (q (w 0x16742c682648423 0x117c0d084ae84cb 0x19a616d852a8343 0x9e419480890691) (w 0xf04138467f89ce 0xbdc22587548d03 0x1ad4019825a8d0b 0x139c3984687899a)) (q (w 0x9e41e7468989c2 0x114a345c3b1079f 0x13fc26744538e46 0x5600a81088d1b) (w 0x1a3e01981110271 0x1a4627589270739 0x1a4e27382790691 0x214a03bc0770131))) (q (q (w 0x27a34ac0830d3a 0xbe4348469781c2 0x95c1c0833e8d3b 0x1c3a3e3c2b70586) (w 0x19f23f1c38b0712 0x1f8e3f1866f070e 0x202439284010df1 0x20c34387c68fcf)) (q (w 0x1a1626b86848d0f 0x1c423f5c10d0269 0x1a1a3fec279133e 0x80c102813b12d2) (w 0x4c404f468781f6 0xfc1914809847a 0x202407d813b0d0e 0x1fac0a646878106)))) (q (q (q (w 0x1f1c16280330f36 0x80c26681b511ca 0x72c100820503ee 0x26a0dac083039a) (w 0x72e04181b5024e 0x26a0fbc44b125d 0x72c43486870266 0x187a0dac083036a)) (q (w 0xbdc17e86f7032a 0x14003861c8397 0x1b74191461f8c4a 0xe443d6468780fa) (w 0x159236ec0e7071a 0x39c2af456581ce 0x607380008abf 0x4fa2bfc0e70afd))) (q (q (w 0x39c3d6413f81ce 0xcc088813a81cf 0x39c13083b88f5b 0x1fae3ac81d28f8f) (w 0xed4089841307bd 0x57c0ab84a89013 0x1c0028636905f 0x159415948338e2e)) (q (w 0x215e11188c88567 0x87216cc2d90cd1 0x137c39946698dca 0x16b41b446e589ba) (w 0xb8c24943698ac6 0x11d62fa820d08ea 0x16b61c283830b39 0x75436f810b0b55))))) (q (q (q (q (w 0x1b7e3a785388b57 0x1aa244cc23909e1 0x100c466c737034a 0x111c29248cf87f6) (w 0x101c46648e58882 0x10444b349038816 0x1cda484c4450882 0x23ba487c6250352)) (q (w 0xe4c33a49278efa 0x252e11182210e82 0x16224aec01b051d 0xcac411834f051a) (w 0xaec223894b11de 0xd3e22282c50582 0x21f24a5c1d90d51 0x239243ec4450886))) (q (q (w 0xf7a4b4c2310472 0x21a43214989881a 0x1aa44cfc73b03ba 0x133c03585889387) (w 0x1ae22284470392 0x272118c23110d1 0x8dc0ec86a90066 0x24ca118c2310d86)) (q (w 0x21ec1188589046e 0xfe446642318472 0x774354486987e2 0xb1411889bb10f7) (w 0x1d6a118c2bb0582 0x694118475b89f2 0x137c10a875b0e6e 0x88c3a0834f0e5a)))) (q (q (q (w 0x1cb426f84d10ede 0x8c64b4873d069e 0x2336222844112cd 0xd3c39688690461) (w 0x8c444c873a8463 0xd3e21484ee8463 0x1cf436182050a49 0x110422384d109aa)) (q (w 0x226646686f690d3 0xb0415d8387124d 0x249e2a18741058a 0x1cec0ec899f0d85) (w 0x8fc0ba8833124e 0x1aa416282c10576 0x7643a686c2924f 0x259e35482310e76))) (q (q (w 0x13c2227c44f01cd 0x14ca493c967124e 0x9cc19049678a86 0x1cf442088e492d3) (w 0x8c43a648e58292 0x27261c38832933f 0xb1416082bb0ab2 0x1bdc21588cc939b)) (q (w 0x110c1188538919b 0x76c36149cf888e 0x111c292884113ab 0x275e39e84410292) (w 0x17942db89ab0739 0x20cc17e80c90efe 0x111c0c3823f0aa6 0xb040d1861f0882)))))) (q (q (q (q (q (w 0x1cdc23782bb058a 0x273c3a08927034a 0x2722f2c73d13ae 0x149411e81d50256) (w 0x1cf41188441088e 0x26ae2f28643124e 0x90c0ea87570139 0x179432189ab047e)) (q (w 0x1cea121c9270462 0x90e39e82430d5e 0xfa41f988990e45 0xd5407345e587ce) (w 0x143c1dd815303be 0x1144368827702de 0x10e41d886530896 0xfcc27c84e30db6))) (q (q (w 0x14bc4f0845309ae 0x1704300860f0ec2 0xbec24b85dd0bb6 0xb1416082bb07e6) (w 0x10e627c846f09c6 0x1114223832b099d 0x20b40da46538362 0x10e43d386f68db7)) (q (w 0xbec46687228873 0x83444a877f0896 0x1cec26884eb0bea 0x11bc27185e50872) (w 0x273c12187410e6e 0x249c0d181a50c3e 0xb1416082bb030e 0x10e640681ce8487)))) (q (q (q (w 0x1b0c486823f09e1 0x1aa4207814503ae 0x1f94121872d083a 0x90c39684450886) (w 0x72c17c890e828b 0x143a0a5c6f70296 0x76c21c41cb89f2 0x1cec0ee86a90226)) (q (w 0xb0415d89bb028a 0x90c3968231058a 0x134c46784ea828b 0x112c0a584988873) (w 0x15342ac873d1066 0xb1416082bb030e 0x6d44e1414b89e2 0x1cf4361823f0aa6))) (q (q (w 0x13ac26884d510d2 0x1bda0a2c4e9028a 0x1c8c0a289031212 0x1384121872d0872) (w 0x1aa40ba89c8828b 0x259c3f2841d0e82 0x110c22381450e76 0x111416282c10576)) (q (w 0x20a4121872d0462 0x8fe43e872c828b 0x1f9439d894b0486 0x90c39684450886) (w 0x106c0a584528873 0xb1416082bb081e 0x17d410682430e5a 0x1cea0a2c3e7028a))))) (q (q (q (q (w 0x51439b414b83b2 0x52c121872d082a 0x7520a2c4390d52 0x8c421c8145025a) (w 0xec06f809e828b 0x5144cf86c28297 0x8c60ba821c828b 0x26a121c0df0139)) (q (w 0x19c12c42c580f2 0x106e0d88694881f 0xd3221cc32b1341 0x6c40e744458fbe) (w 0x54c0aa83ba8bcb 0x46c00e883e82a7 0x11ce23980e68c3f 0x15ea34ac4f90a21))) (q (q (w 0x1972000c9b50002 0x27343a0457b8406 0x93a39ec8290a86 0x51405e80c50af6) (w 0x1d5e1b2865c8af7 0x13c23bfc6530e0d 0x164414b473d8e7a 0x2041c043b98772)) (q (w 0x272a2c8c339067a 0x1f9626c83b101e2 0x203639e81db0e75 0x197406d8203049d) (w 0xc6c2bd869106ca 0x51416082bb0e2e 0x1cf439d82f110d2 0x110c223881681b7)))) (q (q (q (w 0x36c47242bb8a8a 0x190c20c887a81b7 0x110c253873d0e76 0xb060a284410e6e) (w 0x110c253843110f5 0x1cf439d81450882 0x36c40686c28af7 0x137425383e70af6)) (q (w 0xaec3a0873d0e76 0x51422084430956 0x9e43bf40db8e6e 0x13ac2fb85970536) (w 0x21a415d874109ba 0x1cec17884a707ce 0xc5c31280290e7a 0x110c25583130dee))) (q (q (w 0x275439b81450882 0x190c160872d01b6 0x275206dc73d0e76 0xe1c38382c18ca6) (w 0x1cea220c73d0e76 0x15ee354873d03ba 0x1c5c15d84410e81 0x17c215dc7370ab6)) (q (w 0x1cec0f582030eae 0xaec06d44418e7a 0x6e403640db8c86 0x2342b2406d865e) (w 0x7b428840898112 0x15ec32142bb89fa 0xf9c1f8823e8af7 0x15ec06d873d0e76))))))))) (q (q (q (q (q (q (q (q (w 0x6c43d7806a847f 0x5240ed86c31082 0x15ec321873d0e76 0x143c165849280d7) (w 0x8342f78601089a 0x88412641498bea 0x110c22388d68c4b 0x26bc03e85888887)) (q (w 0x9140f586d10e46 0x17bc3e080d50c02 0x5141c984eb0cea 0x8fc06d84d10af6) (w 0x13e426e81db0d86 0x1cec32184430e82 0x190a223c06b0e7a 0xb0639e873b0582))) (q (q (w 0xe4c22382210ce9 0x110c3a082c10e0e 0x110447986748583 0xb0438b855d0716) (w 0x1b0c11f84430e82 0x1234035850b03b6 0x1cec0a2864301b6 0x162403c806b8e7a)) (q (w 0x8c404e80990066 0x1ae38b806b01c2 0x1d0206dc3170955 0x1ae221806b070e) (w 0x5160b7817307a1 0x2792035c06b1051 0x9f41a4416f81b2 0x2322044c0890aca)))) (q (q (q (w 0x13f428841738452 0xb062498734847f 0x110606680dd0ce1 0x1b2a125c1870495) (w 0x1f22221c6670f12 0x192a103c8eb040e 0x1596324844790ae 0xf822bdc06b1115)) (q (w 0x87c0a645898232 0x190e03581d10432 0x22ba329c4650791 0x3b232ec40d08f6) (w 0x3b613a82790b36 0x9d622b84230795 0x1ef233ac5c50d95 0x154c38f46a9898e))) (q (q (w 0x1aa429c46c38a7a 0xed423d89888d53 0x1c1e11185348def 0x1c5e38e88df0d75) (w 0x1b2c391c4ff0e0d 0x1cde26183c28e5b 0x1cb6365853d0e59 0x3fa206c40d0785)) (q (w 0xed4206473b88ca 0x1cf6035874e881b 0x11a0a6c06b0299 0x1ac10d404780d6) (w 0xece03583b28437 0xae22dcc06b0b71 0x1ac3f942b980d6 0x1d3e03588128e83))))) (q (q (q (q (w 0x21420fcc06b03f1 0x1ac433475780d6 0x1f2603587d08eff 0x7fa3e8c06b1145) (w 0x1ac42f41ff80d6 0x56e035815a8fe7 0x120cac06b0329 0x1ac003400580d6)) (q (w 0x203603588f8800f 0x244a0fec06b03f9 0x1ac435481380d6 0x206e035881a902f) (w 0x23a23f6c06b0fd9 0x1ac4aa482980d6 0x18be035862e905b 0x26f23cdc06b0f35))) (q (q (w 0x1ac331484180d6 0x1b7e03586de8cc7 0x16aa087c06b021d 0x5cc365406b80d6) (w 0x35431641738cce 0x1f3a2d5c7790c7a 0x38432c48518406 0x214432c485f81b2)) (q (w 0x219e23d83dc90a3 0x1892434c72d0d91 0x354326486b834a 0x1a0a326c4410cb2) (w 0x1cf243dc007000a 0x21f6124824f0332 0x109407c845b0789 0x3e422d83ca878b)))) (q (q (q (w 0x131c29a488b884a 0x1e6a29ac22f0f12 0x1ee443e889583f6 0x1ee629e866701a2) (w 0x7ec39e879b0499 0x21f629e887d0412 0x93c12482190f35 0x1f443cd889a9133)) (q (w 0xeea0fdc89903f6 0x104c4c0489b8762 0x22be23685369147 0xefa466c43112b5) (w 0x3ec45143bf8896 0x233e39e89249147 0x64e0c9819b0299 0x1cca46bc0fb1015))) (q (q (w 0x225431248e5936e 0x91c0cc806a8c4b 0x1cf403548e98446 0x434028801e80d7) (w 0x1c002800880a3 0x1aec4d7871091d7 0x240e16b82aa91f3 0x12b2484c42b0d79)) (q (w 0x268a486c3130862 0x8640a6490f8372 0x4b409283c69227 0x268c265878c924b) (w 0x252e22483ba924f 0x24324aac113039d 0x259e0d284311366 0x1eda4c0c6251131)))))) (q (q (q (q (q (w 0x26022efc2050bbe 0x86a4c0c55301aa 0x26264ed824f0332 0x244a4cfc1110fc1) (w 0xcc09a4913843e 0x212c404410d821a 0x260432449ab936e 0x1fb62ad87ec936b)) (q (w 0x29610d80a50299 0x18f223bc4770929 0x106449349b5936a 0x109422b8736924f) (w 0x118c3204737926e 0xa5a4dec1070226 0x63c0fc49c38596 0xa6244cc8990eae))) (q (q (w 0x212c1ef480f901e 0x6c44e3874e9393 0x25764ae813a9397 0x20524e6c41d09dd) (w 0x120c255481581f2 0x275601985e8939f 0x1b5c29182d70749 0x11de0b584768a47)) (q (w 0x2562227c44d089d 0x37444c49d78452 0xdb41bc887a9133 0xbb40c9895c86f3) (w 0x268c49381b70eb2 0xb9c14947598226 0xc82493c2ad0562 0x270429c495d84f2)))) (q (q (q (w 0x9ec15949c18176 0x2766264874084f7 0xe724edc84704b1 0x3aa4f1c0c905fa) (w 0xeaa11cc79b0472 0xc3425749e98626 0x3640fc824e93d7 0x2e005829893db)) (q (w 0x154c4f7c3870e35 0x26224f8c50b0f02 0x1d22312c0d10c4a 0x1d224c4c38711ba) (w 0x27d61c989f390ae 0x26261c489890cf1 0x117c4fbc913048d 0x5dc0ad49f9834a))) (q (q (w 0x5de0c8873c82b7 0xf3a0c8c1d70439 0x117c39e43cf89ce 0x27f6104810493f7) (w 0x1494123845f0435 0xf0c39d83c693ff 0x1c9c1fe87428e77 0x198c18084ae9403)) (q (w 0xf0c280881304d6 0x28160ec821c9407 0x44c09d803f0eb1 0x28263cd813a940f) (w 0x21b448584c31405 0x1214352486d88ae 0x1e6c0878136890b 0xed40d980fb102a))))) (q (q (q (q (w 0x6ce4e483e0821f 0x193c352c913039d 0x280e0d881131393 0x1f44104873d0909) (w 0x1216211886c8413 0x16f2436c64f1225 0x19ca505c007000a 0x199a506c7111302)) (q (w 0xfc43904a0f9302 0x242c40947258e4a 0x7940f181ce9217 0x9ac40041938326) (w 0x200622f814c83cb 0x130c28188ed0a56 0x105c37d4a118a4e 0xfbc44d4415882a))) (q (q (w 0x24b41bc83a887df 0x226e06b809c86f3 0x2702239c47108e5 0x13440e5422f845e) (w 0x1a2e273868a8397 0x1d6a370c4d10dc1 0x1364415475b89c6 0x1f961f487e49057)) (q (w 0xefa509c4d3104d 0x3743f643bf89ae 0x1e962a287a48fdb 0x3b2413c4d7104d) (w 0x10ec22740ed84aa 0x113e2a889f884ab 0x11ca087c413021d 0x8a41034473887a)))) (q (q (q (w 0x23a629e88e8840f 0x2223acc4190eb1 0xfb4345408989ce 0x3b621f80ec8d17) (w 0x2002103c545040d 0x10fe293852b0a06 0xabc1f182eb0911 0xa2408a801f00a2)) (q (w 0x18c41fc864080a3 0x1ac41fc8732822b 0xdb61b683a8855f 0x962318c4cb03a1) (w 0xfac35f48018512 0x1e4c38949f98d7a 0x18fc1f586408f27 0x7fc460814c942b))) (q (q (w 0x10041f586f29183 0x1bc41fb8720942f 0x1c12e4721942e 0x20d43924a17800a) (w 0x20d626185268e4b 0x1afa4d5c1811355 0x73a50cc6c507e2 0x1484460810b13a6)) (q (w 0x6c407d83cb0a3a 0x1bca28ec8d7041e 0x5ca460c6f907e2 0x111a0b9c3870712) (w 0x8243b84447870e 0x8f423e84ac8ee3 0x1e8420b8a110fa2 0x11f62a983750626))))))) (q (q (q (q (q (q (w 0x1d7a3d0c6af0cd1 0x53236ac4ff0daa 0x10443f7475f822e 0x56c12749d3876a) (w 0x57c082415b8492 0xdbc4804a1b826e 0x250e08989429203 0x22a250ec54d1399)) (q (w 0x113c2574a1f8226 0xe2433c4a21834a 0x287438d8a1f1447 0x11f623e8758943f) (w 0xf7c3c688891095 0x44c2938835098e 0x1f4411987d887bf 0xdd43b8847d07be))) (q (q (w 0x19e21efc55303f6 0x287450f898113ea 0x9643c6447d8f42 0x26ac404478d84ba) (w 0x186c05e894c8fb3 0x260431781fb0cce 0x5cc35d462f8aa6 0x15bc0ed86b70c5e)) (q (w 0x104c43984eb0bf2 0x18be27083e7083e 0x23a21efc34307bd 0xe1c36542098412) (w 0x8240ed86bb106b 0x11f43d0862f07be 0x107c01b805087bf 0x11f61c9862c80a3)))) (q (q (q (w 0x44c104864b1152 0x26ea104c7a107be 0x16ac496836d10aa 0x198a1b6c553072a) (w 0x98413d43df84de 0x1f3213dc29d0536 0x82c1bf8527098a 0x1d403781db0cbe)) (q (w 0x162c133429d8412 0xa740ed89f08c5f 0xe4c50786ba853b 0x5ce14e866902e6) (w 0x253c36c4663943a 0x198c0c8454b8a96 0x1be41ff86f08cc7 0x266c2a54405880a))) (q (q (w 0x152c1c386ba8a97 0x198c104817300de 0xa7450e819082e7 0x5cc46e86ca853b) (w 0x5cc365853d053a 0xdec43d453d853a 0x1b2c1ba87708cc7 0x1aea0b9c29d02e6)) (q (w 0x14f433381730712 0xdbc3314173853a 0x142c4da86688a7b 0x11f4325466382e6) (w 0x192c1c3866302e6 0xe1c325466382e6 0x198c2a5863d0db3 0x215c0b9820900de))))) (q (q (q (q (w 0x152e1c986708413 0x18da331c1d50442 0x154c291477180f2 0x268c0ea84c70fb2) (w 0x148e118811306ea 0x281408986630e3d 0x1aea3d0c5230e36 0x56a291c7a10a46)) (q (w 0x64c50347a18aa6 0xdd420c81131422 0x153c49d41938a9e 0x153e291820901c2) (w 0x1f3620c81a5140d 0xd0c2a7871b140a 0x8c22a7c5230412 0x148c2a786bb0326))) (q (q (w 0x64e35782090686 0x1f44290823d139d 0x108c4c789288a9f 0xce242ac45704da) (w 0x17aa46ec36f065a 0x76c32248e980f2 0x236c4fd8246925b 0x24ee0dd866891b7)) (q (w 0x1d224a6c0d11035 0xc04510494f870e 0x3dc0e3498f8862 0x27fc10d84c71337) (w 0x26ae10281a50f6a 0x26d631380290df5 0x1492017c02f008d 0x11e50d813713fa)))) (q (q (q (w 0x24dc39b850107bd 0x133408586a48a4b 0x10fa39bc1410676 0x414086443f8fa2) (w 0x5040d287370ee2 0x76c31e410d887e 0x1c6c35d810d0e6f 0xc240178636821b)) (q (w 0x39422e807d1066 0x1e7c29585df0a02 0x8140da89ab0f6e 0x10fc0a0810d0422) (w 0xbac2a7402f834a 0x42c48987b5030a 0x120c0a081a503f6 0x4361bd836f1066))) (q (q (w 0x236c38f86250a95 0x43608687d1034a 0x6161b7837b1065 0x8460d2898b0fa1) (w 0x1176320868b0c71 0x1f2a21fc9d1087d 0x120e38f86d50e7a 0xce2280c7230e3d)) (q (w 0xc9c159452b84ae 0xace349867f04ee 0x1ae1ba86d500d5 0x23022a7c1db0e59) (w 0x193c2bd45df8e5e 0x1b5636586258f6e 0x1edc07d84c7038d 0x119c43041c7840a)))))) (q (q (q (q (q (w 0x1b5c26382051336 0xc2c1d246d786ea 0x1cb608587d08e47 0x96a397c1a30499) (w 0x3844f4479f800a 0x1f2e06f881a8f6f 0x281431e89a90d75 0x21a240dc6a303ba)) (q (w 0x19d2430c50b140a 0x159445f80831192 0x21840dd838903ba 0x18622b2c21d0a16) (w 0x159230cc62b018e 0x24ac3144565870e 0x149a33ac74510fe 0x20c19f452791f6))) (q (q (w 0x206e2b2881a90c3 0x1fa2434c0810681 0x46434147e981be 0x230603c85e890ff) (w 0x122a464c55112ed 0xe4412804d009e 0x1cca026c4a9019e 0x10ac158404f8eb2)) (q (w 0x892067c26d007e 0x6d44394825807e 0x1360d3804c90e7 0x69e0da87b90d95) (w 0x1cae21e868b0e55 0xb0621d843d0581 0x1d4c2be81711245 0x99a21dc72b0d16)))) (q (q (q (w 0x10f614d8297001a 0x41c08987530e65 0x215c39488bf03aa 0x21cc27585ed0c1e) (w 0xe1c2b2839509c2 0x16342d6472b8712 0xa5c16687b9887a 0x13ac2fb85970d22)) (q (w 0x134314487389c2 0x9e443982f105f2 0x109422b8759009e 0xedc14a808f01d2) (w 0xd0c3f183870e7e 0x9cc13c88e4809b 0x21cc17b8744809f 0xedc04780e9009a))) (q (q (w 0x1361c3804f0e7e 0x135436587ab135d 0x15943958857009a 0x97c492404d870e) (w 0x1f4414b8631048a 0x1cac02788bf1152 0x17dc2cb839b0712 0x8b427084d509d6)) (q (w 0xe1c42b83430fc6 0x69c02680bd0aca 0xe241c38565072a 0x13e26481e4809b) (w 0x215c3f188250df9 0x15941a18387009a 0x9b4155404d888e 0x233c0ff41a78856))))) (q (q (q (q (w 0x1320f2c1b1041e 0x1ed2026c3870a9e 0x7fe102886d0aa2 0x17143e0807d0bd1) (w 0x1fba116c8570fc6 0xe1c11642ab8856 0x111e10d87be845b 0x8b22a7c0fb11bd)) (q (w 0x13602685650686 0x1a6c13688010559 0x76c50c422d807e 0x19041f886448e57) (w 0x1402788c687e3 0x237415682e70526 0x13e136803f019e 0xf9c39285df07e2))) (q (q (w 0x263c24584a687e3 0x215c08587d1089e 0xfc3f081a50aa2 0x159402683e70e42) (w 0x14941bd831a889f 0x23243e584a705d2 0x1c8622b81a50aa2 0xe541a1844f009e)) (q (w 0x113e02683e70aca 0x28540ff81db13f1 0x113e227804d0aca 0xf7c002825d0785) (w 0x17c16982e9000e 0x6942a888c9094e 0x121202fc3e708ae 0x154448981cf0e5a)))) (q (q (q (w 0x9b444583c30996 0x1594227845700be 0x82202fc04d07ce 0x17c1a187cd03fe) (w 0xfdc37e405f8aca 0xfdc35b42d38e66 0x1474395444f8d7e 0x1c942ef83f104da)) (q (w 0x1341f385650686 0x86407544a780be 0x1f5c01f80eb9412 0x14763f3811307ce) (w 0x5ce0478a0302e5 0x13425385650a3a 0x1cf43ec451d80be 0x8b407d82088bbf))) (q (q (w 0x177c3df472b93a6 0xbb440a872b051e 0x147440489b7076a 0x1341f3805f094e) (w 0x206a026c3430aca 0x3541bc405f8462 0xde636583930cce 0x129e158801b054d)) (q (w 0xba28ec7ab0c95 0x1342748551021a 0x8f42338790805f 0x21f41bd80470332) (w 0x1b0c38f848309fe 0x183c3a9895d020e 0x10d437784eb0bda 0x1e4c02f84e109d2)))))))) (q (q (q (q (q (q (q (w 0x13438c871109a6 0x8ec44e8134808f 0x250448982370466 0x26c3b881110f7e) (w 0xaa2086c03f009a 0x444141801f05d6 0xfc4ab83370ee2 0x11c086804d030a)) (q (w 0x13431e81b5005e 0xdd421f401f80be 0x11e00f805f0aa2 0x1172086c93f003d) (w 0x4d626984e111ce 0x1ac325839306d9 0x9a429341858aa6 0x4d211ec6d7040a))) (q (q (w 0x1ac325846f030a 0x43431f86450aa6 0x17c00f80470e4a 0x7fc0ed86ba803f) (w 0x11e026801f00be 0x11c1ba843f00bd 0x1b0c28040478aa2 0x17b43078321021b)) (q (w 0x1bbc269827909d6 0x13427087110e32 0x1adc4ae86c4826b 0x154c1ba86d4830b) (w 0x193c2bd898284d3 0x183c0ed8269030a 0x138426984eb0bda 0x4d42a9806b06ea)))) (q (q (q (w 0x1ca41c98a0c830b 0x4d42a9806b030a 0x6c44e44135809a 0x223408381db0d76) (w 0x17c42b871f08de 0x13ac2f6860f0e32 0x7c026871109a6 0x61627080470e4a)) (q (w 0xe4c08388a90ce1 0x154c1ba823c84d3 0x8f40ed8378847b 0x4d40c2855300d6) (w 0x11c392801f00be 0x11e03c89d4803f 0x209ac02511f9 0x18d2000c2790cfe))) (q (q (w 0x1492046c08d04fa 0x10941ba898d0422 0x134086418588ae 0x1e8444a824c821b) (w 0xdd4035864b01c2 0x84602686c3021a 0x192a0bbc1770e3d 0x5dc1ba806b12e6)) (q (w 0x5de02686c30422 0x7a108c42b009d 0x1c8211ec05f02ee 0x9a41ea427d884a) (w 0x138413e871908de 0x183c02686ef04f2 0x18f410884eb0bda 0x17c02684e10686))))) (q (q (q (q (w 0x84611e84d5003e 0x7ea0c2c5510309 0x7ee02f855301c2 0x8f40fd898108f9) (w 0x18f20fdc05f0422 0xfdc0c286ef009e 0x23e20c2c3e707e2 0xedc31e86bb0106)) (q (w 0x17c00f818503f6 0x84649f8343009a 0x18b20e3c553038d 0x180c3258393088e) (w 0x235c03e820f03ca 0x7ec1088633135e 0x17c0268343030a 0x3ec38b4185803e))) (q (q (w 0x13428581db0d76 0x1ac0e386ca83cb 0x79402686c306ea 0x17c00f818503b6) (w 0x71c4c088aa80d7 0x1ac0ed81e506ea 0x7e02f801f030a 0x1904026893f0e25)) (q (w 0x23c40a6406b803e 0x131c281899b0f36 0x76c35f82051306 0x1c4c1ba805f0aa6) (w 0x7e035801f009a 0x6d4086852d0a45 0x7c274863d005e 0x2062017c81b009a)))) (q (q (q (w 0x5cc017406b8346 0x8c4017c01f1036 0x5ce49f8208821b 0x7a017c02f003e) (w 0xbe086802f1406 0x5da086c1130bc9 0x8240c9808f0a5a 0x134017801f021e)) (q (w 0x7c0b9804d9036 0x7c1ba81c6803f 0x7e017804d00be 0x2017c9890e35) (w 0xba026c5a50c1e 0x142c3c0402f803e 0x7c38d8387003e 0x147c1a0402f805e))) (q (q (w 0x21c44b0827080bf 0x43e04181c9099a 0xd04266894510a5 0x43c107851f0ee6) (w 0x2620b9c4f30106 0x1534017417791d2 0xbe118802f09e2 0x23b41ee88050299)) (q (w 0x14cc26185050a0e 0x88c2a2847b102e 0x1cd417b82c0830b 0x13cc20e81908327) (w 0x796173883e838f 0xce20fdc125048d 0x22d41d3420f932e 0xc7403388c28423)))))) (q (q (q (q (q (w 0xe9c05b80bb0676 0x9b410883df065a 0x156c435406784de 0x1a2c07984728423) (w 0x16a42e085d106a6 0x12dc27d83490b4e 0x112c26b8511047e 0x16fc228827909ce)) (q (w 0xae41a740f38bfe 0x18ec0ed870a847b 0x24c44fa8774847f 0x9a649e8395003e) (w 0x17ca137c27f0695 0x1c2a138c32b010e 0x76c35c427d8efa 0x9f43be863b0a9e))) (q (q (w 0xae6498823104d2 0x1ae44988269047d 0x8c42a9862504d2 0xb6436b423f86ea) (w 0x9a62a9820503fe 0x9a444c833304e1 0x154c15c823f0872 0x1d7c1f2423f8462)) (q (w 0x24fc11f4269876a 0xd2c26483e4847f 0xb9c002829084e3 0x145425885168573) (w 0x9b421583ca8583 0x186c01d86b685b3 0x197400e86f68643 0x96412d834a869f)))) (q (q (q (w 0xde61b2887486db 0x1faa1f8c9a710dd 0x50408b83b30302 0xece0db8812822f) (w 0x10d627e84fb04a9 0x3ca21cc4730925 0x39a079c3ed0762 0x354108443f88a2)) (q (w 0x243c347878c8423 0x1eb411b8940888f 0x9b411689270f7e 0x244a11bc03f0856) (w 0x1d340d889cb1336 0x119e00f86b888bb 0x270a210c4211291 0x124421e4473859a))) (q (q (w 0x7cc004447b8896 0xa46173829088fb 0x120e3b088910eb5 0x1a0a248c69f0a11) (w 0xd7c48d44b1940a 0x14061bb83408987 0x180a281c377010d 0xdac1d4451583ba)) (q (w 0x148e0ed86028a3f 0xeb62a383ad01c2 0x1e32292c44d0a1d 0x9dc0734527883a) (w 0xf740bf848884ef 0x1d3c0e4417f87c2 0x76c3e944898362 0x73c0fd880a8a9b))))) (q (q (q (q (w 0x114a0fdc1b11396 0x12341f383fb0e82 0x88c4d887068a9f 0x9340ac82488aa7) (w 0x109c3a041598a6e 0x15ee1bb83388acb 0xe0404081d70c05 0x5d415b82c30a16)) (q (w 0x95c12d8339067a 0x169c35785d68b4f 0x169c0ec87d28b4f 0x14ae12d852a8b4f) (w 0xa9c156803d063d 0xe0404085228b53 0x16a421987d3003e 0x23bc12c8257091a))) (q (q (w 0xaf41618a0b06da 0x14ac2d385a3056e 0x124c11188ae8a47 0x24bc30385e9041a) (w 0x10ac2d7844b0582 0xab4178839f07ce 0x13640f9803f0552 0xddc2eb8009010e)) (q (w 0x95c19e85231342 0x6ec505825b04b2 0x14ac1ae85a70b46 0x148e16182b7057a) (w 0x140a2efc42b0e81 0xab42d4833d007e 0x14ac29185fd083e 0x96c12c8257091a)))) (q (q (q (w 0xadc15e82c31416 0x140e2d385a30376 0xa9c2d4839f0671 0x96412b848d0f0e) (w 0xb0c505843304b6 0xcfa291c2b7057a 0x169e1ae83651232 0xb0407781eb1015)) (q (w 0x16a6300844b116e 0x17bc2d485df08a5 0x134419c835d09d6 0x138400f854f0bae) (w 0x97424685230fa6 0xdb4477825b04ae 0xadc15e82c31416 0x1452291c5030d06))) (q (q (w 0x168c12d825710e2 0x145629185030d06 0x95c2b281e90921 0x6c42678523091a) (w 0xb0c50585030d06 0x97412d82b7057a 0xaf416185150d9a 0x13c20f4c50b056e)) (q (w 0x1b3419c81b10a32 0x9740f485d7003e 0xdb4477825b04ae 0x1a0c15b82bd0586) (w 0x228c2d141e98a06 0xff420485fd08a6 0xaf412b82c307e6 0xaca204c1e9056e))))))) (q (q (q (q (q (q (w 0xace27385a50c1e 0x114a214c4290e81 0x16c401085a9047a 0x8f617b88030b66) (w 0x124606288ff11d5 0x1a342eb85a7047a 0x9e412e83870bd2 0x21c430185270bfa)) (q (w 0x7a412b825b0812 0xadc15e836d11de 0x20ca11ec1b10586 0xadc15e823d1062) (w 0x5d42d1423d8586 0x9a40804503847a 0x7f42f081471112 0x6c447589191372))) (q (q (w 0x22c0ce866a83fb 0x1bc2dd856f0126 0xe042d3833f1006 0x2ac062802f0bae) (w 0xac12c81b103fa 0x21c4301823d0b46 0x23bc0f4825704b6 0xaf4281883306da)) (q (w 0x200a0fec2c3056e 0x16d42eb85a70922 0xa6c2f485951332 0x7f42fe8279070e) (w 0xac281883305ee 0x96c12b88710c06 0xadc15e836d11de 0x168c20481e90586)))) (q (q (q (w 0x6f428841fd847a 0x170430084c106a6 0x136427c895d0b9a 0x6f61d884e70896) (w 0x17f40de869f0bd1 0xb0c15e836d11de 0x16bc0fe868303d2 0x95c15b850b0852)) (q (w 0x5fa0dec48d04ba 0x6f420e89cd0a86 0x123412e82bd04b2 0x13fc29d891e82ff) (w 0x24c441983870bd2 0xdb44778987091a 0x175c16182b7057a 0x2684419417f82fe))) (q (q (w 0x3cc2bd847c837b 0xe1c3078833068e 0x96c12b825112ba 0xadc15e836d11de) (w 0x7a40fe86830586 0x9ec01182b281e7 0x11c41a386030fe2 0x1da404085ff0c0a)) (q (w 0xcf41ae83810a1e 0x95c12885a10672 0xc9c19484b704b6 0xbdc1dc826304c2) (w 0xdb447782791066 0x112c16182b7057a 0x12ec1fe84b30bae 0x3cc2f4854103d2))))) (q (q (q (q (w 0x123412e84290b5e 0xadc12b817f0bae 0x3cc29385fc81e7 0xe1c4cc85e881e7) (w 0xaf41b688ef01e6 0x3cc0de82c3056e 0xadc15e82570586 0x17a2079c23104b6)) (q (w 0x20cc1b688ef070e 0xb0c15b82bd01e6 0x11bc1e740f38d3e 0x180c079854c82ff) (w 0xf54449875a837b 0x183c203827908de 0x138437085ed0ec2 0x1f4c00f85d703d2))) (q (q (w 0xaf41b688ef01e6 0x39a0fec2c3056e 0xd840f781f508ee 0xcfc48c81ef86ce) (w 0x284c22586d106ba 0x7f42fe88a30b5e 0x9442d084f90722 0x1804203825b04ae)) (q (w 0x8342f687610bde 0x7c2eb86e10bea 0xaf41b688ef09c2 0x3cc3e982c3056e) (w 0x227c2f441f583d2 0x168c0de868303ea 0x180c07987d303ba 0xf740898436837b)))) (q (q (q (w 0x21a447541f587ca 0x1a0a0fec35d06c2 0xce4438837708fa 0x8f41c18832847b) (w 0x95c27d81fd0a26 0x17bc30084d104b6 0x138400f85d70dc2 0xadc15e836d11de)) (q (w 0x7a407987d30586 0x3f425841fd837a 0x9542838167029a 0x104c0d581e1099e) (w 0xd1407685fd0ad6 0xf242c6843d04f2 0x17a41c285ad0e82 0xe1c2298449089a))) (q (q (w 0x123450985130a1e 0x95c12885a104ba 0x17b420384d104b6 0x17dc2cb85ef0c02) (w 0x138400f85d70dc2 0xadc15e836d11de 0x7f407987d30586 0xcfa076c1e905ee)) (q (w 0xd741b288eb0102 0x175c12d825701da 0xaf41b688ef003e 0x3cc3e982c3056e) (w 0x11f428940ed837a 0x1a0c295835d06ee 0x95c076883310e2 0x17bc30084d104b6)))))) (q (q (q (q (q (w 0x138400f85d70dc2 0xadc15e836d11de 0x7a407987d30586 0x1a5c1c040ed837a) (w 0x28140378133067e 0x1d041e480ef037e 0xb04224844b08a6 0x974246800903e6)) (q (w 0x15a4268825b04ae 0x1b842f786010bf2 0x23bc270801f0bae 0xb0c15b82bd06da) (w 0x6f40f480f30fa6 0x17f20f0c0ed0972 0x10f413c8a050826 0x114c2d687410b1a))) (q (q (w 0x1234160844b089a 0x95c12885a104ba 0x165c2f78601080e 0x175c37085f705ee) (w 0x3cc3e984e1003e 0xadc15e836d11de 0x9120fec1e90586 0x143424c81870452)) (q (w 0xe2433581fd03d6 0x101c17b839d017a 0x17d410685f70b6e 0x17a40f484e10dc2) (w 0x7c2eb80ed09f2 0xdb447780f30fa6 0x7f616182b7057a 0x2040fe85011065)))) (q (q (q (w 0xadc15e825703c2 0x1a0a0f0c1bd0586 0x96c12b81e110e2 0x96c3fc81e1837a) (w 0x1cbc18e41fd84ae 0x20cc07083ad0a8e 0x2450283650446 0x218434181fd0102)) (q (w 0x13e42f481e106ba 0x7c2eb81bd01da 0x7a414a80f30fa6 0xadc12d836d11de) (w 0x12341618257057a 0xa9c4f3874081db 0x11d40f786d081e7 0x180422584f90396))) (q (q (w 0x8342f687610bde 0xb42fd41bd8bea 0x7a601985fa83c3 0x52e27a814b0ce9) (w 0x7344b086810679 0x7be20184ea839b 0x3ec3d38205021d 0x5cc151809a83fb)) (q (w 0x13c4279896b0782 0x1d440a5417383fa 0x1c7c394844b077e 0xe8c12f83c10e8a) (w 0x21c40e683e7085a 0x216426684f30ee6 0x5cc3a580ef109e 0x13ca0a5c4f10d62))))) (q (q (q (q (w 0x251c2784173928a 0x13c20a5c14b039b 0x4cc087809f0482 0x52c07d84f30866) (w 0x2087c6cb0f56 0x16943078597026a 0x139c1d885bf0b8e 0x17c3a5400184f2)) (q (w 0xeec1de84d704be 0x17c225877680bf 0xcac0e4870f0002 0x13c41d886e9099a) (w 0x1a1c2f48013120e 0x10bc21987450dfa 0x1ccc394811d07ce 0x17a2000c4f3130e))) (q (q (w 0x403e81c30f5e 0x132000c0fb01de 0x4e012802309ce 0x43c32580010d95) (w 0x5d438f40018e92 0x17e0ba86b0809b 0x2a405c817d039d 0x19f43a782350482)) (q (w 0xcbc196870f0712 0x5cc38f833d0656 0x5740e281c100be 0x17e3a484f10e92) (w 0x2a617983630739 0x20fc3878389117d 0x6c42f4874d108e 0x1b2c000805f0f62)))) (q (q (q (w 0x600086b1009a 0x192a026c26d132d 0x26943f1405f8322 0x27403c82210bd2) (w 0x1f8a05cc099048a 0x34411d81d50c3e 0x55c0ae84f10172 0x40c07f85e30282)) (q (w 0x2e60dd88310e3e 0x17a026c04d1251 0x26202fc7490172 0x672023c09d008e) (w 0x17c3e085e90372 0x1df438740018002 0x156438f838900bf 0x43a4867d09e2))) (q (q (w 0x190c0db814c8003 0x40e145834a8173 0x17a2023c0e1008d 0x272c0e787b10222) (w 0x1b2c07b89130362 0x3de0ee81db0d62 0x44c50481b712a9 0x3de07b8000821f)) (q (w 0x1a72099c32f1239 0x1c7a0a0c4d106ca 0x230404a414b8712 0x1f0406881d5024e) (w 0x11c0a5867d117e 0x3dc325877d0e1e 0x5060638140808f 0x52e07b80990c95)))))))))) (q (q (q (w 0x3dc00081d90a39 0x60a580470d62 0x1c7c00080d10fc5 0x8c407b864b0efa) (w 0xb241334001808e 0x3de27a86fc808f 0x14020a5c3710675 0xddc1d341578102)) (q (w 0x5f6034825882e7 0x8c20e0c9870461 0x1dac27841c38066 0x27aa0e7c3950393) (w 0xd434141fd88c2 0xad415f8380846b 0x8f61b5887a8477 0x906188830710f5))) (q (q (w 0x1ae202ac18300a9 0xdcc43d4183907e 0x6060c0814c84c3 0x21ea131c6af0d91) (w 0x147c134c305061e 0x12b40b181808517 0x93c14581e3095e 0x60611881a5049a)) (w 0x1afc271876f0eb5 0xd0c23386c909a2 0x517 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,17047003262),(2,119860593524871),(3,119860593524883),(4,85771705958428),(5,99135754459968184181366789),(9,68623504908040331697814292929934729225),(10,1324083581899038729),(15,16979533911),(23,16979918935),(35,1459221260285812740),(37,140754603065555),(38,8560320685028899356820),(39,626467786062473783473385840793),(40,76775645023126359362494599),(42,1076473571243581574),(47,17046683734),(49,11946737823),(51,594280438162181202873798623391),(53,855787294636105873),(54,10671595667),(59,99516540985491),(63,99517748977817),(68,8296352310013454361379438493581316),(70,124825649627337670323806215),(75,716158662683558024),(82,783720903901175965),(84,12987070831176427577376),(92,1425580),(103,1031438677367398553),(109,77380144857966263972266129),(115,262470492037476332793191841836),(116,548888),(117,127554691580040),(118,9798991985),(121,623994323909329235073845215428),(122,10773348923201055662084),(123,1144051210724032584),(129,127008023134415),(132,1324083581899038726),(134,127006345175209),(135,1044962119895031944),(138,8486258962214796730392),(139,15571148975),(153,13154820243),(154,99135754586070623149301765),(159,1769972931565568044),(160,309521584181288440345229762577),(161,1026924081684324520),(162,108203214755541699262930991),(164,933444573054567718107344601165),(165,120410617389204),(166,12483674284),(167,114861087508177387602190381),(168,1080987069898621072),(169,107598678058756990325727277),(171,123708212748441),(172,1153061709185269920),(173,1153060607593250976),(180,108203214755541699464142895),(181,14093884496544902029359),(182,37783396506509884636545092),(183,1286297),(185,123709018079389),(186,1843241),(187,1080951881767895152),(188,1153061704151982240),(190,109413420671110),(191,886403455692537632955101274185),(192,77380144830938615874060340),(193,108863731449908),(194,140203907678439),(200,11274723353),(201,13577884560991651110985),(202,12483698833),(206,1458335),(208,77380587593332631719485585),(211,8449545644995675234440),(217,76775645027646455489609894),(218,123157450399897),(222,513166913346809106055698241195081309110301),(224,16711999713),(225,123705326903431),(227,136904700239897),(228,16711123040),(229,14020097521899533074524),(230,136901882486932),(231,16711950460),(240,7895895594564756512854),(242,14430118095),(244,7895967656007152246870),(247,13872496543863466139689),(250,614090803816416130059610947782),(251,2576175539736601690325922993635408),(252,12685000861),(253,140750240522409),(254,77380144830927622167199917),(255,139104395632809),(259,140203907080349),(260,1139537711398584407),(262,3481969),(263,8560320695475333660840),(264,132506252026015),(269,12819202207),(270,1376296),(274,10671562888),(277,140203705983135),(278,8560329707622726181017),(279,9408965509455545630879),(280,1843368),(282,7416401849686604980276),(283,1031441975902281881),(284,141299123822758),(285,1135030266232430748),(286,8302030241950336450612),(287,2072801),(288,8302016732799110881332),(289,10268844168),(293,1153025970829262897),(296,9798991939),(298,309519165997544756919495245870),(299,13221642374),(300,13355860102),(301,14161166470),(302,15234908294),(304,8302030248547540434996),(305,136901278269492),(306,262470492037476336092465086468),(307,1459221259950268420),(308,8892344073304956895284),(311,118211594543305),(312,1071983719337214118),(314,9335137994714801275044),(315,32702415033070910310111986987623380248706257633324),(317,29961965646353279914391515904291907012083186728964),(318,16643981398),(322,15503909065),(325,4665399905641886328201083825406004),(327,963883583378350214),(328,1035942826683719814),(329,1035945575865442438),(334,76473081297118850762317849),(341,1031448572972048548),(343,9371981909726180876393),(347,13758513286),(348,8486484173537817460935),(349,14020088509751603191861),(350,13892731014),(352,1711436585126035516),(353,14698037382),(354,10268860552),(355,13208413748962578186278),(360,1837528577592639554),(361,9371981927318366920809),(364,1062975419631083684),(400,6641516992599805034512),(401,125357748822163),(402,140750240481341),(408,1794263),(409,1761427),(423,1148550411634647175),(425,107598678099293235598630948),(429,1139531666702352538),(436,262472305979671133941301526556),(438,14429601926),(444,21104030021522241194728415153336221725),(473,16174702769),(479,107599010140684363212816420),(482,1085493419445690537),(487,108202919607636519910301769),(491,108205022599515166208704582),(492,1144013822429503528),(493,1049465721200459954),(495,125908712800453),(503,107598678076772488547999780),(504,1044962118284157063),(514,1080989268317118505),(518,1085497268072390852),(519,109411810058374),(522,1085495618804056136),(525,125356473647257),(528,75264524633102766765932712),(538,37783470270965980770877486),(540,500914421643819640010504582637496452988972),(541,3992146471252161624255490651304732565120294978),(542,812186592599971416576866459718),(543,32519805371484503681167479345375530309060292624428),(544,88521222914078),(545,810745797917704222),(546,1761446),(547,1044962118485704857),(551,8486403092796035375156),(552,107599010100150317097787465),(558,1482921),(561,13208413752811003355174),(563,1139528365549494324),(564,1135039063399170220),(565,1135037413527748780),(569,12101532537847171063878),(571,7748791630851748451635522859499567),(572,13503584177088541343790),(573,54504919637412299927881254596147462193),(575,77380661380308926490812592),(577,15237758272249611034727),(578,9445872508951535886524),(579,1080995317645164718),(580,12148129940),(581,1144045712428351662),(592,1085493419378811016),(595,1044949476249731207),(609,14020088509751603503195),(630,9150490364358582796328),(634,16712081609),(644,1144052860663316666),(658,114852565098911132782657613),(666,17181958303),(670,1139532215585505332),(671,17114800369),(677,1008893186473197655),(678,1116972980929732633),(681,2097407),(682,136905372737737),(687,1787965337157812228),(688,14020376745076497219676),(689,14352044320389790793794),(691,3514711),(692,3547445),(695,3547417),(698,3252517),(699,3350821),(700,3252519),(702,14499618272979467206722),(703,1819512527466643500),(705,1153025970023899281),(706,125906699329709),(708,1044962122311188615),(710,3252549),(712,76170591758966841065111705),(713,314470925933311835585707712529),(715,3514697),(716,14794766178158820032578),(717,14942340130748496445506),(718,14610298737421724516418),(719,14020097521897922011165),(722,3383639),(725,88517128732696),(726,14610298741270619193410),(727,125354124558436),(731,3514721),(732,140749300818077),(734,109960961769544),(736,3416421),(737,3449189),(738,16980025492),(740,37783433336941040001228877),(741,38388006967746293205008422),(743,3449191),(744,3481959),(747,138548264091772),(753,16711999717),(755,16711999689),(756,139647775719550),(757,131951194325104),(760,4686036011203080978492),(765,117657543163990),(766,126453636186214),(768,3416445),(769,83572682702872),(774,14130714927699797540944),(775,3383655),(780,5756068777312087449624),(782,80274013601808),(791,1747451636101980164),(792,1859774),(795,123155101302880),(801,1458348),(806,88517128732700),(809,9335083949869669654692),(814,1148550411634647238),(817,1008897584519708759),(818,1126026915805282482),(820,136351522816152),(821,86871217586206),(831,12618036865012607426579),(833,98965845491764),(834,309519165702428384634585186336),(836,136354877857879),(837,13208364209366677250121),(840,299617157098853710880593018912),(841,12618036865013211799574),(842,14020097521899197530172),(843,123705326993544),(845,125907571515539),(847,2089209),(850,11946786982),(851,97866803740807),(852,17114710206),(855,2072825),(858,1026920232789541012),(870,1117012568181407864),(872,14020088513050473963580),(876,1143997874746089496),(877,110513066680473),(878,314468809722782156182425813036),(879,140204511707308),(880,13872514559911377379401),(882,139653412757623),(883,8486403092793753395252),(885,8855473082259450224692),(899,17181958394),(913,1153045214430601417),(923,1008889887535661109),(925,76473118411324069168709800),(926,17114325164),(928,76171182117838041390874820),(934,1556661),(935,12685058222),(937,13208332683068834390054),(938,309520072655047512638869700640),(939,140749300826269),(940,1085494518152233129),(941,14093884498193834369086),(942,8855464075059792781364),(944,3383679),(945,3137917),(946,14430101705),(947,2535603292889062655211326757535792),(949,141303955292256),(950,108203214782563847118823494),(952,1008890439170834528),(954,1116981226327769118),(955,141303955308668),(956,88520954478622),(957,84121767116830),(958,215),(959,140753663074464),(961,1153061709118578919),(962,17114120351),(964,17114218655),(965,8707894651363880632489),(967,120960373596361),(969,8486529217774857560160),(970,16711983305),(971,140754200436937),(972,84122639171612),(973,12483698857),(974,112713432014996),(975,981900731069595794),(977,900804048113434676),(978,140203907162272),(979,16711753897),(980,9445872508951536042172),(983,11946762375),(984,12617949331),(985,139654620700759),(987,1153054010859135129),(988,446468079780833630306555479992862046208066),(989,14765711508),(990,2089138),(991,12752068743),(992,11342700679),(993,140198471262350),(994,1556627),(995,266401423530833523479219857332663364526229284976967724),(996,105015844151461),(999,12617949332),(1000,16980091054),(1001,136349240836216),(1002,120959433678995),(1004,9372026980363983642793),(1005,136349642825769),(1006,963858841211764822),(1007,1728678),(1009,139652339318881),(1010,107599010140683813456879657),(1012,13490135185),(1014,16175079581),(1015,1044961022799585444),(1017,140750106132625),(1018,76171182140357687318487176),(1019,309521886338924839761984585760),(1020,115461875466333),(1021,11990861078954968186946),(1022,310374739470241607276848575133075726999590),(1023,12148048020),(1025,12987016787981905764384),(1027,140204578291884),(1028,130857387729065),(1029,12617949348),(1030,17114734764),(1031,6653204823395318155408606977638408),(1032,99136086640987943144570948),(1033,16174760113),(1038,14093623317),(1039,140204511707295),(1040,125908847050953),(1041,16779067539),(1043,14020088513050473963612),(1044,981902929958609095),(1045,14020088513050473570349),(1046,855787295776956561),(1047,8892402627796626940069),(1048,2040033),(1050,1144013267908878388),(1051,1482918),(1052,136905372795105),(1053,3121509),(1054,14430027923),(1055,1761478),(1056,1013429776953188487),(1057,126457998540934),(1058,16712081639),(1060,1482927),(1061,1144046262788087982),(1062,91819959591047),(1063,12148015257),(1064,1008905832266203164),(1066,1139543212245459092),(1068,103366241173657),(1069,14430027942),(1070,127006345150639),(1071,88520954478620),(1073,17114218662),(1074,12819038232),(1075,9408924972660920434886),(1078,139101040189609),(1079,1044962122310688903),(1080,115461875736729),(1083,8412616116501197168692),(1084,15503605895),(1085,981897982156111924),(1087,1040430481177460788),(1088,7895855044022208176169),(1089,1116979577530286167),(1090,886400735498763035596462563366),(1091,1153061709118161007),(1092,16040476847),(1093,1085493417432424617),(1094,108203214782563847118823462),(1095,11946500231),(1097,516135),(1099,11946737727),(1100,140752589234333),(1101,86321931624584),(1103,2089141),(1104,1135011022027219100),(1106,103915929796773),(1107,1153061708312854694),(1108,1360031),(1109,810734802868822068),(1110,860286493397803060),(1111,140754602672239),(1112,1116983975576797271),(1113,1302567),(1115,126035128867289459990429732),(1116,99136086640987943144554504),(1117,77380587534779238151790760),(1118,1482911),(1119,12818825246),(1122,7674777890300112208007),(1125,9408924948467973095583),(1126,77380144848953015792959657),(1128,107599010140684363347304516),(1129,14020097521898996146236),(1130,76171477301769266433228960),(1132,14020088509750529450013),(1134,16980336836),(1135,16980025508),(1136,140754602655920),(1137,99135754491495030974652441),(1139,1616858794599284840),(1144,140750106263727),(1145,140750106263711),(1146,140203706310846),(1147,118211594494087),(1151,1482909),(1152,1139547059999326328),(1153,71637415024765417651994760),(1154,9150670547930928717944),(1155,125358420066452),(1156,8597088060841141239860),(1157,9445872508951535780017),(1158,77380144857960215047700649),(1159,15503532179),(1160,8855446076609772716231),(1161,1564844),(1162,2040049),(1163,127008023134343),(1168,1892567),(1171,70126184003803232857030790),(1172,125908175888532),(1173,111225344855152483302244369),(1174,1080947481573720117),(1175,2576175539736601708340871393149008),(1177,10738671763),(1178,13872496543863466156105),(1180,950370032562618505),(1181,136350717378613),(1184,110511657263239),(1185,70126220951341722898866310),(1189,107603142224867673034735652),(1190,139104395452569),(1191,1144050652847808599),(1192,14765670469),(1193,125908847091913),(1196,140204511797438),(1197,77380144848956865694474416),(1198,108203546837467422882717769),(1199,14430052487),(1201,108207678930658481849253958),(1202,2353039321721917269672125079879748),(1203,5192893615155299808382027507990697),(1204,13208765042928458195045),(1206,139102650998985),(1207,8892375592454497796232),(1208,8560329692229227577479),(1210,1013430876196380832),(1212,125908846977172),(1213,1031445274437263513),(1214,14765162643),(1215,125907571474579),(1218,1153061706366836926),(1219,16711999657),(1224,13503584177088541343783),(1225,1031423831812808851),(1226,1360019),(1227,8560320690527531335848),(1229,846776247694762153),(1230,2089126),(1231,1085478022457393287),(1233,15503605929),(1234,14429528199),(1236,16980025497),(1238,110512261300377),(1241,72241878047169870420320452),(1242,9150485859658302169097),(1243,127008962560169),(1245,981897982155882520),(1246,886416151406108129200591118360),(1247,123709152665801),(1248,77078245453459831821435039),(1250,279805884528888644087987830792),(1251,11946811561),(1253,12685058217),(1256,1433769),(1257,127008962584740),(1259,140204511797407),(1260,76171182117838040384241860),(1261,13356122258),(1262,125908511432852),(1263,8560104498502420471974),(1264,16711983273),(1265,12987016787981905371153),(1266,10738704537),(1270,1153018273308319897),(1271,1117015861414002775),(1273,139104864944248),(1275,140750106263724),(1276,8486529193585601749044),(1280,9150666049822886010953),(1282,11275280437),(1289,114852565098913881561800796),(1291,124809201172684),(1292,8855473082259047522356),(1293,71637415128336662732808358),(1297,1116979577060335703)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743052,get4 s2743052 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743052 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x79c1c980b70ccd 0x85412682490f36 0x6043628a190516 0x60611888310d8e) (w 0x6060c080d51155 0x112c35b80cf0d79 0x125430d82f105f6 0x79e0c381a3092e)) (q (w 0x112431880670785 0x17c428886bd06ba 0x79c12281eb0da2 0x85436284d109f2) (w 0x9b4079406781aa 0xf4413986e7075e 0x125c0b5810907aa 0x13e427183a705e2))) (q (q (w 0x1b1436486bf0dd6 0x1b442f886bd06ba 0x83430785ef0c02 0xe442ce85790bea) (w 0x17b43b0838d0d82 0x138c27581490d66 0x286437586c50d7e 0x119c36484f909a2)) (q (w 0xebc1e140f38686 0x1adc35e814504da 0x164c224844b04aa 0x1ac0c3861b092a) (w 0x3cc0f581df048a 0x3540338633011a 0x8541c983910cce 0x1d84106838d0a5e)))) (q (q (q (w 0x17b42fa86010c1e 0x1acc08e84eb0bde 0x134427c86bf09c6 0x1b141a184670d92) (w 0x6042ad8a190dd6 0x19e11888310d8e 0xe1c035c77d0d71 0x1b1c41886bb011b)) (q (w 0x3cc34f86ca81e7 0x23436540f38d8e 0x20c435d869f0213 0x145c21a85128293) (w 0x5ae0f581f902ce 0x21ec24081fd100d 0x1414409847f095a 0xecc12341818a0e))) (q (q (w 0x3640bc89ec83bf 0x65c3e8890a82f3 0x7f622c840c83cf 0x1a0a145c921089d) (w 0xa2c1a882870666 0xa8e11886ba8517 0x152159c1750d75 0x8c2af405585de)) (q (w 0x101c3624023804a 0xa8414840258d6e 0xb26001892106a2 0x2d405380a30701) (w 0x15c02c802d0d06 0xb2435c405785aa 0x15c34186670712 0x119a016c6bb005a))))) (q (q (q (q (w 0xa3a02bc53d03ca 0x113c43b865d069e 0xbfc01240598632 0xb541b5887b04d2) (w 0x21ec17488088147 0x1adc205869905aa 0x20d2053c877089e 0xb5405382bf00b2)) (q (w 0xa2c35c80a30d76 0x9b41da874080b3 0x1b2a053c3e70eba 0x29c1f38387030a) (w 0x1aec02b805905aa 0x61614586b90146 0x72c22486310785 0xf9c489880d0d96))) (q (q (w 0x18041fc86991116 0x1aec136839d0b62 0x286418a861b018e 0x19440c286bf13f2) (w 0x1b241ae82f106e2 0x16405186bb00ae 0xc040538a188147 0xb5402c80a310f6)) (q (w 0x1f0c365405980ae 0xe2405e8667070e 0xbac17f86bb0d22 0xb541ae82f110f6) (w 0x16402b86c909a2 0x28e14286b909c2 0xe1c3658229016d 0x1a441c480bd0cce)))) (q (q (q (w 0x28c1b583590d76 0xbc414286b909c2 0x1b2402c84d106ba 0x244441f40a380ae) (w 0x2de05182d5014f 0x2dc19581030479 0x88405d40b785aa 0xe841b5887b05d6)) (q (w 0x8ac416410385aa 0x8ec365816b0452 0x5441c382e105d2 0x180408186bb0632) (w 0x1ae427084eb0bde 0xb541ae86b3016e 0x1b24362805909a2 0x1ae205bc0a300ae))) (q (q (w 0x199c35d83891242 0x44c3344103816e 0x1af20b5c4e904e2 0x2024039807104f6) (w 0x15bc2cb8093071e 0x17e42fb82310ca2 0x138404584eb06ee 0xa4060816b0d72)) (q (w 0xba417383070c36 0xbc436086b305c2 0x15c364805909a2 0x199c05186b70c66) (w 0x40c11e8103016e 0xb5411e402985aa 0x6240c5843e80e3 0x126425a84fb09fa)))))) (q (q (q (q (q (w 0x18042e0844b1426 0x1ce2fa820d0bde 0x1acc03988090d79 0xba417082f10d82) (w 0x60a039c3070c36 0x8c403984eb09c2 0x13441ae807105ce 0x15c36486c500b2)) (q (w 0x2d2038c0a30d6e 0x172039c0d7015e 0x1b2c1158073032a 0x1aec1c483870cce) (w 0x35c01682eb05d2 0x1c418c823b02a2 0x15c01482d50146 0xb5403889110306))) (q (q (w 0xdac13440298146 0x1e0a02ec029005b 0xe02038c3570a8a 0xe1c3658071040e) (w 0x1df435c83890cce 0x17435d802905aa 0x20a41a8402980ae 0x1e4161405d85aa)) (q (w 0xcac143829f067a 0x21ea02ec35100ba 0x186c328830306e2 0xbc434889e3018a) (w 0x17431982d506ba 0x1b1427585f70b6e 0x15c36484d100b2 0x1c601486bf09be)))) (q (q (q (w 0x1c435d82ff0479 0x324348407185aa 0xc54189861b0d76 0xbc402e863300e2) (w 0x15c36484d106ba 0xa435f84df00b2 0xa4402480b480bb 0x194405f866706a2)) (q (w 0xdc405e805d0052 0xb54184887b06b2 0xa435f84df0d22 0x15c36484d100b2) (w 0xc6a024c35d05e2 0xb541ca804903ca 0xb435d404980ba 0x12c1a540498092))) (q (q (w 0x125c10a824a8097 0x17c4375875b03d6 0xae4174804b0d96 0xe7c1d0836b10f6) (w 0x16416a835d05e2 0x17d410685ed0ec2 0x1adc02486c50dc2 0xa435f84df00ba)) (q (w 0xb5405380570d92 0x199a024c05d0092 0xe2417580bd0f86 0xdc435d887b0d22) (w 0xb541ae82f106ee 0x134402c80490d72 0x1afc26f80570d92 0xd5c117404b8052))))) (q (q (q (q (w 0xe241c080bd0cce 0x13441ae83950d22 0x1b2424686bf09be 0xdac4c2887a80bb) (w 0x88c02e86bb073e 0xa402b82d505e2 0x12c02c80490d72 0x14dc24e824c8097)) (q (w 0x2f433382290a8a 0xb435d86910712 0xd74178804b0d8a 0x137c02b86c909a2) (w 0x12435c80290d7e 0x62436e404b80b2 0x236430d844d092e 0x194412086c50dd6))) (q (q (w 0x1aec1bb836b005a 0x8340e58155070e 0x13ac2f785f50c02 0x1ae402586cb0be2) (w 0xa435f84df0092 0x15c36484d100b2 0xd7417886c10d66 0xec44d402981e6)) (q (w 0xee2a881e6805b 0x25b4414840f06b5 0x1b1c23382870656 0x119c3dd850b04c6) (w 0x14f428582630d8e 0x98c363846704fe 0x23dc34140498a16 0x1b1c2338049107a)))) (q (q (q (w 0x119c195850b04c6 0x12628582630d8e 0x119c27081410d91 0xa41d4404b8d72) (w 0xa0c0d340298756 0x9b43ea4057806e 0x6a42ad80da80b3 0x1c606c809e80bb)) (q (w 0x25a014c5470051 0x21a039c6510f32 0x7e412240978006 0x28e2688694813f) (w 0x10ea053c36b04c1 0x100427540af879a 0x2de26b84c2816b 0x17aa05fc2890b11))) (q (q (w 0x77432240c181da 0x35e1bd85288193 0x1612064c0c90e85 0x194a06dc9130e9e) (w 0xf7c1e140f381fa 0x30408c899c81fb 0xce41b880968207 0x14220a8c32d067a)) (q (w 0x1f220a3c84b028e 0x268c0ea813b036e 0x44c20f8447007e 0xb1c4c8876c82ab) (w 0x258c29c416b89be 0x1b320c2c4f7096a 0x266a0c4c36b06e6 0xdcc391418b8402))))))) (q (q (q (q (q (q (w 0x6a62ad87b6832b 0x1c1a0e5c42b0459 0x136415d41e58a0a 0x36e10f80da83cf) (w 0x5fa115c5510909 0x134c0f7417f87e6 0x13e0e5804e83df 0x4a0dec3fb0379)) (q (w 0x123c23d40138056 0x244c3cd89de8397 0x436089810d0432 0x256a0fec26b03f9) (w 0x209a0cdc45b0336 0x1ec4be422d89f2 0x8f61668524845f 0x132c0db83c50299))) (q (q (w 0xa6c02382988483 0xcb41b58820808f 0x43e3ec810e8497 0x19ea130c01903a9) (w 0x240c1e142638712 0x44c075427184d6 0x7be0f7869881d7 0x7d213dc4310461)) (q (w 0xa6c1d786bf04e6 0x48409183bb07de 0x834249849908da 0x17dc2fa85c10b2e) (w 0x1ae427081ef0bde 0xedc35b82f70efa 0x1aec26983ff091a 0x524363811d0462)))) (q (q (q (w 0xb432841238896 0x63445b861b06ca 0x19a4091844b0242 0x1ae427081ef0bde) (w 0x1b1c11886bb0efa 0xb61ff811d0292 0x24ac30d83210485 0x7bc2fa820d005a)) (q (w 0xffc3be86b909c2 0x47411886bb0cd2 0xa5422581490d8e 0x1df4233402d8246) (w 0xb4091c6c90243 0x14da016c1490d8e 0x199a0f7c2230a8e 0x8c436283930422))) (q (q (w 0x21bc4a141f58d76 0x43e1da8413021e 0x226411c88ad0489 0x6f40f5865101ba) (w 0x1b0408786bd0da2 0x13e41a184dd0d66 0x123436581490d8e 0x37608985ef0c02)) (q (w 0x137437082950d76 0x7d404782090d92 0x52436386cb106a 0x43e41a86bb0462) (w 0x10443a08997137d 0xb435e83b504da 0x1a0a11cc48d0d32 0x92c05f81471046))))) (q (q (q (q (w 0x107c1da8809136e 0x8e402888aa828f 0x123435d810f0d6e 0x23c104883503ea) (w 0x1b445540518d96 0x6f432880510d06 0x51c35e875d09d6 0x123408786b70472)) (q (w 0x134441a86bb03ea 0x1acc36082090d92 0x52436386cb09ba 0x21fa028c06b011e) (w 0x43e0e881d50372 0x1df415983870d71 0xa3434141478d96 0x1a64089890f10b6))) (q (q (w 0x37427541f5828e 0x13740aa87590d8a 0x51c34c80510c66 0x134435c81090d76) (w 0x1b1c0fa84670d92 0x21da06ec6cb0292 0x268c08b80250482 0x1a6406e83e702aa)) (q (w 0x1b1c0288633028e 0x151c0f240258292 0x3763e2868280a3 0x960128223021d) (w 0x1944036823500e5 0x9cc373818280e7 0x15140c087068213 0x45e1c4806a821f)))) (q (q (q (w 0x1ae41c3810f0d95 0x2f41ce82f10efa 0x1b241b289e30d8a 0x18cc06686510092) (w 0x199c069861b01a2 0x43e2fb85b7022e 0x1b1408784310cd1 0x124364836513c6)) (q (w 0x18cc2fb85b70292 0x1944069861b01a2 0x43e08b8667019a 0x1adc227877d0095) (w 0x33430d8651021e 0x524363802501a6 0x52025c1170cce 0xb4345875302e2))) (q (q (w 0x1634103843d0d8a 0x16b414d86cb0af2 0x1acc3608397070e 0x1b9c23985ed0c1e) (w 0xfdc2fb8597052a 0x52436380250d7e 0x1df408b86670d72 0xd9409140158ca2)) (q (w 0x560a486c7002a 0x1b2c016c5450a69 0x1ac087c6c5070e 0x199c00a839d05ee) (w 0x562fb85b7022e 0x614509823d0f71 0xe1c08782970d96 0x1b9c36484d10736)))))) (q (q (q (q (q (w 0x1b043be86b908ce 0x199c11084df0d66 0x183c2f78601022e 0xa542fb85970bda) (w 0x1afc0a486c707ee 0x541cc8015004a 0x1a0c3e08668802b 0x1cc328806d0292)) (q (w 0x1adc02486c906ca 0x1ce00a81170cce 0x67c27b85611195 0x1b2c2a2880d0e0e) (w 0x180408b8667070e 0x1b24268804b0bde 0x1b1c00a86b70092 0x1b1403580730292))) (q (q (w 0x27042638442802b 0x199c11080250d96 0x12340258117011a 0x4843634015802a) (w 0x9040e840498292 0x88406e404b93a2 0x13ac1fc86990f82 0x137c02486c909a2)) (q (w 0x1b1c01286bf002a 0x5608b86670292 0x66c024c9130095 0x27e42ad83e7089e) (w 0x9435f83f90d32 0x229a025c1490d8e 0xe4c36580738446 0xf3c3a9846d020e)))) (q (q (q (w 0x24d41d885ed0c1e 0x10c421286b70d7a 0x134401286bf09be 0x12c2ad823f0d92) (w 0x84433381490d8e 0x2032025c0150d76 0x238413484af02c6 0x12c03386cb03ca)) (q (w 0x1aec2ad8025034a 0x5435d8231002a 0x41c431404b80d6 0x42423684c707aa) (w 0x183c11185370e0e 0x12c50c84eb0bda 0x134401286bf09be 0x5435d823f0d92))) (q (q (w 0xf52035c1490d8e 0xe4c37386671166 0x183c3be86eb0d72 0x12c50c84eb0bda) (w 0x134401286bf09be 0x5435d823f0d92 0x1aa046c1490d8e 0x1aec04686cb0a8e)) (q (w 0x29c4ba406b802a 0x25440b6408d90f6 0xec40a486c709be 0x8fc36480250d7e) (w 0x1aec03588210d7a 0x37602586c5002a 0x6f41c9864d0119 0x19c21586bd09d6))))) (q (q (q (q (w 0x271c24381ef0d96 0x1afc26f86b30d82 0x1b1411f86c909a2 0x1b1c012804b1432) (w 0x1df435c806b0292 0x29c06e832d099a 0xa8a046c0150d76 0xe9a046c08d002a)) (q (w 0x1aec035808d05fe 0x151c36540a7802a 0x3543338393074a 0x1ac04682ff014e) (w 0x5435d877d0d72 0x144c3cd8324811b 0x88c38384f70a0e 0x29c1c986ca814f))) (q (q (w 0x180406a83a30cce 0x1df435c84eb0bde 0x1afc26f804b1432 0x8fc36484d1004a) (w 0x52436380150d76 0x2422053c08d06ba 0xa43658067037a 0x2341bb8651014e)) (q (w 0x137c35986c109d6 0x8fc36484d10d7e 0x286436280150d76 0x52436380250096) (w 0x8c43be86b900d6 0x204a00ac0150d76 0x694102803b0286 0xa63d488ba804b)))) (q (q (q (w 0x259a01dc74f0029 0x81400a404b8626 0x1ae1c3874a80cf 0x302046c4e109d5) (w 0x3dc3a240a7922e 0x19dc27a866c81ab 0x3de48a86f881bb 0x34438c838b01b9)) (q (w 0x13d434f80d501c2 0x179c08d40d581ee 0x6e40e881d3043e 0x250427a89ad0182) (w 0x19da06ac0f701aa 0x1c640d8819d0716 0x245434f87451062 0x814012824e81bb))) (q (q (w 0x37606e801481ef 0x354084c1910c89 0x245437c87a701ba 0x3763d3819081ab) (w 0x1dc087c9410181 0x45e14182a680ef 0x6c43a6823310b1 0x36c3a64121802a)) (q (w 0x32606486aa8247 0x30400a81b10f5d 0x50c4e587b08287 0x35409080c9002a) (w 0x50e0dc80c08193 0x32406a8a050e85 0x1c641c48708828f 0xb1447b80c08293)))))))) (q (q (q (q (q (q (q (w 0x24b401f81490656 0x3543a180c9028e 0x76c3a140c98df2 0x1c620a4c0d5028f) (w 0x6e408741558716 0x19140aa87450f7a 0x43e06486f90292 0x23520a4c74f10b1)) (q (w 0x272c10c886d0f36 0x1d0c0ee874d0d56 0x43c00a80770c8a 0x1de37c80d50192) (w 0x344064c94102ed 0x5560ed8014821f 0x51c0b6c74d0029 0x19dc08786450442))) (q (q (w 0x1de37c80d500ee 0x43e00e80190551 0x322075c41f01d5 0x1f406040c981c2) (w 0x76c22e8014828f 0x1dc06486450462 0x1de06a87430df2 0x28a064c1df03a1)) (q (w 0x1c0a0b8c64b0c02 0x520bbc4e109be 0x9b402541818efe 0x6c40c5810d08d6) (w 0x6944668431047e 0xa044dd410d8ab6 0x9b412582a71366 0x23840b885cc8307)))) (q (q (q (w 0x286c31f8163137a 0x18ac0f9818308d6 0x43400a81db0c92 0x22640d48313047e) (w 0x1124486846d0862 0x156c11881a5119a 0x95c153410d80ee 0xcc44148005000e)) (q (w 0xcc441441718eca 0x9ec0b84183907a 0x65403b810d0626 0x18e2086c0770ab6) (w 0x844118417183b6 0x62c48981fa830b 0x156c11881550362 0x62e07081558c72))) (q (q (w 0x556086815500ed 0x26403c81c30b79 0x1dc0c58155013a 0xe2c336410d821a) (w 0x88c1c586fc82ab 0x62e068866d0dde 0x6e42de87bf1409 0x486090818b03a2)) (q (w 0x48450287a30131 0xe1c376418b821a 0x62c3d286fd0efa 0x43437780770242) (w 0x62e47f80148243 0x15440ff82050051 0x48609081708053 0x227c37e88bd02a9))))) (q (q (q (q (w 0x4343778121002a 0x14b40ee83d88243 0x1ebc199866a82ab 0x55445e81b10fc6) (w 0x55600a852d0716 0x18b20b8c037133d 0x520cac38b117a 0x65400a419b8246)) (q (w 0x6c44248148832b 0x5260aa8015032a 0x48e36d81230835 0x27440aac1dd0d45) (w 0x5c40aa41958e9e 0x18f40ca87b10c6e 0x43403b81490246 0x1c7a091c0150242))) (q (q (w 0x115409f4149913e 0xb9423c85d50afa 0x12d427d83d107a6 0x183c160851311b2) (w 0xd942f785ed0c02 0x1ccc37284d109d6 0x1ba4157874b0cc2 0x2174085889f0e7e)) (q (w 0x41c3a7891302ce 0x80c0f581490362 0x6c410086a50402 0x524000880a8293) (w 0x54091889f021a 0xc415e848a8247 0x12ac0d082a9082e 0x1ec407289db062a)))) (q (q (q (w 0x404111845f1352 0x23c447980b1066e 0x94014822b048e 0x81446f85c501ee) (w 0x6c4091855103fe 0x4840868077002a 0xa600f86fe804b 0x85a058c197048d)) (q (w 0x1c72072c13f0b0e 0x1e41b640f7839e 0x178c48b832b120e 0x2172080c32b0bce) (w 0x21e40a34121843e 0x48e0d881210912 0x19dc34f838b0e89 0x4fe0e08719033a))) (q (q (w 0xe243a289d70ced 0x1c6409f84c7070e 0x6e41ed413f8382 0x40408440a7814e) (w 0x1c244c38123002a 0x29c2794109827e 0x21e407640a78656 0x1a7c1c386fc8247)) (q (w 0x464076413f8dda 0xe2445f87c503aa 0x1d9a08cc109070e 0x13e40f083651102) (w 0x27432b80790896 0x1abc0b780990e1a 0x1c3c26d82f70c76 0x5262258378828f)))))) (q (q (q (q (q (w 0x5240aac6af0e19 0x3643108657031a 0x1a7c387814701be 0x101426d81190c76) (w 0x29c0e3813f05ee 0x1c0206fc1090bc6 0x1a7c3944119870e 0x29c2f180df0232)) (q (w 0x29e4c3821d0bce 0x1ad406fc07d0245 0x178c05380150362 0x1222053c109130e) (w 0x37e0d8812101be 0x46632c885f13c9 0xcf4266819d0a95 0x97c25e81bf00de))) (q (q (w 0x15a42e183bf0776 0x7cc469860b0c0a 0x112c2a1871f0232 0x13c437f802f01ee) (w 0x1a8c07883ff0202 0x1c4406f801509b6 0x7042f189870212 0x64431e402f814e)) (q (w 0x261c06f8015005e 0x21140e080a70212 0x29e0a987c6805f 0x5206fc32d0295) (w 0x641f140838106 0x3c6420825a8033 0xab416a8031063d 0x140604101854e)))) (q (q (q (w 0x21400a4007800e 0xdbc1bd8006810b 0x46618580068213 0x234a090c5630c5d) (w 0x80c00a41238ec6 0x112c226843c827f 0x5264278014828f 0x83a0a5c3e911a1)) (q (w 0x74421415384da 0x5c61a6844506a2 0x5203fc07f0029 0x6ec043418d8402) (w 0x1f603e8014810f 0x84a0c8c1b10029 0x3ec00a41958376 0x3fe0dd80fe81f7))) (q (q (w 0x52082c1bb0209 0x202c00a419f838a 0x6a63ff80148343 0x520d8c89f0029) (w 0x6ec45041c190e2 0x7163e780148387 0x520e3c3230029 0x6ec4cb41df92f6)) (q (w 0x7964c9801483c3 0x520dac1b50029 0x214400a41ef906e 0x7ee0dd873a83eb) (w 0x10820ffc1bb0539 0x6ec45242018376 0x81624480148407 0x52099c1330029))))) (q (q (q (q (w 0x36c00a42078f62 0x5460dd815081b7 0x5204bc1bb012d 0x6ec026401581e6) (w 0x3ce0dd8152809b 0x54e1b8837d000d 0x75403c884d0bf5 0x7a411841bb8132)) (q (w 0x1bfc04c809d00f2 0xc43e942098fba 0x46617f81188063 0xa9c158801b0181) (w 0x80c1e4420f8266 0x962101c3390992 0xcbc07882a7012e 0x92c410826d12f2))) (q (q (w 0x84e195878e8423 0x18aa10bc1db0c91 0x3b4086421983b6 0x43619588f7052a) (w 0x23dc08688310fa5 0x84c0c1410d8656 0xdcc0c1410d821a 0x9bc0034183821a)) (q (w 0x4341b9836b0656 0x95c13d82a68427 0xc4c3b2800504b2 0xdac1b981830426) (w 0x134c05a410d821a 0x116421183c2816b 0x7a434b418384d6 0x6d604181e5036a)))) (q (q (q (w 0x712058c5450161 0x102c2f841c58106 0x796376870f0d42 0x73604181cd0e15) (w 0x7941b287dd0131 0x6c40da8083039a 0x1c3409f865703d6 0x26a033c1c500ce)) (q (w 0x19c34d89291272 0x48c3ad40678106 0x26e418870a8107 0x2cc3f1869f0e15) (w 0x19ba059c09b0dfe 0x524059c0b301a2 0x1d6c10a81ba8247 0x1c3c059802f0e06))) (q (q (w 0x1c2209fc70b0d3e 0x17fc3b0813f122a 0x48c04d86ff0b3e 0x554385869f0e1e) (w 0x279432b409b8e16 0x24a204dc0b30136 0xa0c12c40b38102 0x9b434d89390552)) (q (w 0xa4c08781d28247 0xac415484110246 0x24e419584cd04da 0x1ef43a4410f8d36) (w 0x2091c4d9125e 0xf243de82251106 0x1d0c1b281230892 0x1d1c38d865f0e62))))))) (q (q (q (q (q (q (w 0x9b40f084270846 0xbc449c84c9099a 0x1a6c196810f01e2 0xe02091c32b0136) (w 0x1044091413f85aa 0x43c078813f01e6 0x11a2079c69b065a 0x1e2c07c890505ae)) (q (w 0x132413682ab0f4e 0x1c2091c10f065a 0x1a6c49c80f30102 0xf9c0f040718246) (w 0x1c6136812300e2 0x3ce38682630e39 0x1e7a038ca0500e1 0x1e2c15682d705ce))) (q (q (w 0xcb4264826d0856 0x48e087869b1272 0x42416b820301ad 0x35e19684c50f3e) (w 0x96a084c2030a51 0x1d220a4c4cd0d4e 0xcd40a441b58dbe 0x26a084c4c50212)) (q (w 0x41c44b414993de 0x1c6c1c381b48377 0x119450281b58136 0x108c06b82e90212) (w 0x9b403881e1084e 0x43c078832b098a 0x1c6091869b065a 0x4fa06bc0150369)))) (q (q (q (w 0x35e06b807f80fe 0x35c033801f00fd 0xb543ca879f05d2 0x43c078807103be) (w 0x1334264832d0656 0x19e34d826d098a 0xdcc42088c5000d 0xd4410826d0496)) (q (w 0x1e033869b0182 0x4ea038c41112e1 0x7418f809d00b6 0x33c156823b05aa) (w 0x704502842b009e 0x304003895f006a 0x19c05988210d36 0x1fa418f404f84da))) (q (q (w 0xb5400382e700b7 0x16a03fc0671042 0x207c33c405b85aa 0x5243a484ff0712) (w 0x1c6c02d823b05d2 0xd403f82ad084e 0x1c4af804f0136 0x2cc410869b0182)) (q (w 0x89202dc26d00ce 0x288c38d407f806a 0xac4213807f019f 0x257c027809b00b6) (w 0x1a6c0608035000e 0xd412c400784da 0x802027c2b1054e 0x1f4c12e82ad007e))))) (q (q (q (q (w 0x9b40e0869b04b2 0x16e003842300ce 0x1fe003842309e5 0x1fc04d8225019d) (w 0x16c01a82ad050e 0x1a6c211804f0626 0x8da02dc00704da 0x1c21182ad050e)) (q (w 0x16c502826d006a 0xd613680670382 0xab41c0803f03f5 0xd412c82c304ba) (w 0x108c02782d50626 0x7040598821000e 0x1e136869b00ce 0xe0450b845701f9))) (q (q (w 0x7cc30c8754806b 0x86410b84d503b6 0x14c43cb894e809f 0x74a02dc49b093e) (w 0x16c033c2d9024e 0x1fe279870a80b7 0x1fc02d87a70e35 0x19a02dc3130846)) (q (w 0x1cdc003804f0892 0x104034835100b6 0xdbc1ab8929010e 0xc541808035065a) (w 0xa9c17882d50626 0x108c003826d055a 0x5f4332404f86ba 0x16e19683571252)))) (q (q (q (w 0x9b449d888b0091 0x12a024c4e9000e 0x38c020404b8ab6 0x1c136804b0756) (w 0x12e2ad84a10626 0x962033c13101fd 0xa4a034c04f0666 0x8ea03fc2b503fa)) (q (w 0x13c025c2930096 0x16c01a40b380d2 0x108c05982810312 0x1a4024804f00fe) (w 0x20bc03384a880b7 0x7fc48282ed124e 0x16c46e84571202 0x191c027842304da))) (q (q (w 0x1a4024870b000e 0x274c13a804a8093 0x1a4027826d0092 0x115c2a484a48093) (w 0xa8417685550476 0x12401789270526 0x108c136804f00d2 0x60c25083808093)) (q (w 0x215402684c9006e 0x12404b81511252 0x126211800704da 0xce41a0832f010d) (w 0x126003826d0092 0x60c01b896f0009 0x132419681e104b6 0x108c1368339045e)))))) (q (q (q (q (q (w 0xc0402b404b8092 0xcbc3cf81e104b6 0x45a026c42304da 0x1532002c0050602) (w 0xa9c1e1849f0f2e 0x1ec12c860304ba 0x14003804d1252 0x124025837d06e2)) (q (w 0xaf2024c26d0846 0x24a406f879f000a 0x4cc21180850f3a 0xd2025c26d0092) (w 0x96c15383390626 0x108c12c82b7057a 0x12c13680490266 0x1418684a6806b))) (q (q (w 0x16211826d006a 0x1a4201ac1dd0439 0x192408a861909a2 0x132c4ed404d8c7a) (w 0x13e13680490266 0xd601a81770099 0x132c027888f0559 0x12409980050586)) (q (w 0x19e2026c26d0846 0x15bc049808b11e6 0x191c013839d0b76 0xa1c4d282ac804f) (w 0x1c2c0628026809f 0x191c38d86270d5a 0x6403840278cbe 0x13c01380350512)))) (q (q (q (w 0x128c24d849f0f2e 0x1fbc1e180fb033e 0x129c1788315009a 0x24a419c806f06ba) (w 0x92c19688dd0586 0x124099804b000a 0x16211800704da 0x25fa00cc73d0a65)) (q (w 0xe24385402780f6 0xddc38d89dd006b 0x12e3ed84ec8093 0x9c024804d810a) (w 0x1640264027800e 0x9c1a08007004e 0x12a013c67904da 0x1c042804b80f6))) (q (q (w 0x1c6c114894e809f 0x14e02981730176 0x9c029806d0fa5 0x9e02789dd0e16) (w 0xd04494837f13b1 0xad40278027054a 0x25e2013c00504da 0x134002802702a6)) (q (w 0x14013815300b2 0x12402c4027800e 0x1c49d80370fa6 0x9c066818b0cf2) (w 0x9e003818b0096 0x88c11088830e91 0xdcc1ba87410c62 0x1c2c215820f0422))))) (q (q (q (q (w 0x92c08681190462 0x9c003800504da 0xa4c18f82a68093 0x4cc49d877d007a) (w 0x6c080404b8006 0x98200dc04b0fa6 0x1f43e9804b81b6 0x8ec00d842b1276)) (q (w 0x13241da89290672 0x9c003800504da 0x984020401b8092 0x4cc01880db0083) (w 0x6c3a0842b1276 0x6e003800504da 0x5401889130081 0x9b4215893b0266))) (q (q (w 0x1f6c0254015800e 0xc600384ed0fa6 0x148428d813113ed 0xcbc09983391276) (w 0x1fbc1e1815f0062 0x56003826d002a 0x49c095846502c9 0x27440e986430fa2)) (q (w 0x4cc49d803d008a 0x6c00a84cb0062 0x56013800704da 0xf2c4e880f90171) (w 0xce449d82dd0856 0x1c136832f0266 0x24ea00ac0150062 0x92c08c82b10856)))) (q (q (q (w 0x1c002826d0e36 0x121a00dc19b002a 0x1d0426588f5138e 0x2672013c22305aa) (w 0x9c0d38293003a 0x24ec21580eb0efa 0x1413680ab0476 0xe540cd8015000e)) (q (w 0x88c318401d8036 0x9b449d842b0e82 0xdf40cd8007000a 0x9f200ec01d0cbe) (w 0x74013c749070e 0x208c081401d8036 0x24ea018c4f7076a 0x189c06980650346))) (q (q (w 0x143c30485b713c6 0x1d241c486790062 0x1d1c26c8743070e 0x16406040318c8e) (w 0xa2401883650cbe 0x9c416f82d70892 0xed420887410786 0x1d1c002801504da)) (q (w 0x744a9870b0336 0x66a018c0070036 0x69a01ec0071276 0x1fd415a82d70526) (w 0x1e2a020c42b000a 0x8843e080410c62 0x744a9801504da 0x6c511803d0062))))))))) (q (q (q (q (q (q (q (q (w 0x5600e89530e16 0x5400d838713e5 0x254c3b289008037 0x6e00a801b0e16) (w 0x15fa00ec14504ed 0x31c3aa403183ce 0xbf4063839c807b 0x116306852e8083)) (q (w 0x872024c13d0439 0x504330404b81f6 0x302026c6fd0c52 0x278410e404f8066) (w 0x6e00d872680a7 0x7140c6891302d9 0x166019821c80af 0x16e2a1815912b1))) (q (q (w 0x19e2ac85430e3d 0x19cc1128333009d 0x1a7c035404f93c2 0x3dc274877d0136) (w 0xe2c02740698d5e 0x123427483870136 0x1c42035c0690896 0x1c6034844b1062)) (q (w 0x1364289881d037d 0x1ac4f0807080f7 0x124c17b871080d7 0x27841f385590de2) (w 0x97c0a584f309e2 0x93a038c0690682 0x61c42f86590ab2 0xfcc249849505ee)))) (q (q (q (w 0xd7403880810caa 0x144428781eb03e6 0x13642ff85bf0bb6 0x1dea038c05700d2) (w 0x30404d8033070e 0xce27480790efa 0x1f604785ab0131 0x13c19589690695)) (q (w 0xcc03e83870136 0x1c4307848d09d2 0x13e423787a700d6 0x1df404d403380d2) (w 0x13a40198393009f 0x1ae01781708067 0x26404e82610ee1 0x26c1c985ab1062))) (q (q (w 0x23c3ad821500d6 0x1ae019806909d2 0x19640f9811f00f5 0x12f4083816f0fbe) (w 0x1bbc13c83cf07aa 0x15c0348711000e 0xfd423784e30462 0x184c2e786170ad2)) (q (w 0xcc10e85c10fca 0x13e403586110c02 0x13a4027805700d2 0x1df41c3809a8067) (w 0xce274803300d3 0xbc41880690e25 0x1a2019c03309d2 0x20c438c406989d2))))) (q (q (q (q (w 0xce0198069122a 0x2743e282610bd1 0x1a7c33e88bf01a2 0x13c403383890066) (w 0xd9416040338066 0xcc027406783e6 0x4e410e403389d2 0x20ac00e875a809f)) (q (w 0x1804307876103ce 0xd8c1af85dd0bb6 0x112c1d8892f0926 0x138c17b84f909b2) (w 0x1cc200ec3f308de 0x872034c3f3080e 0xdb42fd406b8f4e 0x1ee2eb801f00e3))) (q (q (w 0xaf403d86af0d99 0x1ee2eb82b70586 0x2c203ec4310439 0x138405a407f844e) (w 0x25e0c886a4810f 0x6f204cc25304c9 0xfac0b540ab89ba 0x2ce22681ca8163)) (q (w 0x87205ac42f0439 0x63c10e40bb8332 0x33e0d1821c818f 0x872069c1a50439) (w 0x106410e40d7884a 0x37e20f821c81b7 0x872075c1250439 0xe410e40f1825a)))) (q (q (q (w 0xfe01f821c8073 0x87201bc0370439 0x42c10e40fb825e 0x406089821c81ff) (w 0x87207cc0f90439 0x4a410e4103824e 0x42e088821c8213 0x872086c1370439)) (q (w 0x47408d410f8276 0x12e02583c68223 0xf82089c0d3021d 0x76c01241158202) (w 0x1f4156411781da 0x35c1e34119807e 0x364489809e8237 0x183c2f68086813f))) (q (q (w 0xdb42de85fb0ea6 0x16bc12b80c10232 0x17f206cc10704b2 0x47607c80d90202) (w 0x151400cc8070031 0x28c1ea800108da 0x17bc2f686010c1e 0x240f9808d09be)) (q (w 0x12c13c8449013e 0x3641fb85fb01fa 0x40407f85fd0efa 0x30403d84d1023a) (w 0x41c15e82c304ba 0x42415685bd01d6 0x23612b82590206 0x2343e988390b21)))))) (q (q (q (q (q (w 0x1ec28582570182 0x42416182b704b6 0x27e05a84f2811b 0x76408c40a38fa6) (w 0x96c12b80c10382 0x151403940d984b2 0x1a2c3a9846d020e 0x183c060877d0bf6)) (q (w 0x13441fb84eb0bda 0x3642de807b09be 0x9340f1819480e7 0x55c070855b049e) (w 0x7cc1b2803c81b3 0x24040833c807b 0x36431b82f9007a 0x34c08780390c3a))) (q (q (w 0x23407c844904b6 0x35c08d85bd0786 0x97412b80c1000a 0x2603d84d10a16) (w 0x30403988670bf9 0x1c201ec25904ba 0x1cc046c5e9070e 0x1ce00485af0bfa)) (q (w 0x1cc06d803d0119 0x2600485af0182 0x17a201ec0d30181 0x19aa039c2230726) (w 0x93403880730442 0x18dc01e80e10ab6 0x15c0ec80c10012 0xf606b804a8013)))) (q (q (q (w 0x1f4a025c0b51071 0x752004c0090066 0x3fc0fc40718202 0x1ce11081d5048a) (w 0x3040ed81d70145 0x302046c0090c06 0x452051c7d3122a 0x30406d825d04b2)) (q (w 0xc9c04485d8816b 0x9e430780af0162 0x19aa044c5a50cfe 0xe1c1c98637030a) (w 0xa6c09a82e30112 0x1704009859708a2 0x9442f785ed0bee 0x1004060807b01da))) (q (q (w 0x17f413c85af0762 0x180c08b81dd016a 0xdb42fd80a30012 0x180c2d78117010e) (w 0xdb42fd80a30012 0x4c0ee803c8027 0x30412b825d011a 0x4e05180090c06)) (q (w 0xf601780330c81 0x18203dc10110c5 0x4a00bc065002e 0x16400940658372) (w 0x21e070809d1266 0x1c6a044c10b03a9 0x221c231409d8066 0x26743de8107098e))))) (q (q (q (q (w 0x76404e40b18446 0x1c377409d80ae 0x3663c983f7016b 0x4c070c10b1339) (w 0x1f12075c03f058a 0x2ec08240ed8446 0x37c080810f009e 0x3e64ed883e809f)) (q (w 0x26540e8817b0221 0x42c05140fd8372 0x28e3c487850372 0x8407d8103101d) (w 0xb1c3b88711012a 0x18c40ea81070216 0xe4c33887790442 0x165c2f6860f04f2))) (q (q (w 0x134427084eb0bee 0x1c6c1a180290e3a 0x8942a540fb8066 0x76407d86ef007e) (w 0x364019871b00ae 0x3661e680330e36 0x36438981010cc5 0x3640ec805681b3)) (q (w 0x43a06cc0330e36 0x1c4207dc10101b6 0x13842318885016a 0x118a05ac0330e36) (w 0x1384388879311ce 0xd0c014871d09a2 0x40e38980330e36 0x1bbc1fb88e71109)))) (q (q (q (w 0x1c7426884e1000e 0xcc38d83430052 0x192003c1030e26 0x764032c07b01c2) (w 0x36438f80330e36 0x267438f407b80ae 0x1bba081c10701b2 0x27406c871f01d6)) (q (w 0x574236801881d7 0x88c06480ff000e 0x1ec081810f0092 0x36438f809d0a8a) (w 0x138406b87fc800f 0x3ac1fb810309a2 0x1c7404e807b0e26 0xd0c019871b0052))) (q (q (w 0x42607680128033 0x1c7c00c800700b2 0x1aa2003c09d01b2 0x183c05a846d0446) (w 0x1c7427086e10bda 0x36438f83430052 0xcc38d83f70206 0x6603d871301d6)) (q (w 0x6438c80d3000d 0x3fc04b4007813a 0x44a00cc18d0076 0xa601b807d0216) (w 0x23201bc1c300fd 0x64c37a405980b2 0x1fe08581ee80f7 0x221204bc0070dfd))))))) (q (q (q (q (q (q (w 0x25c31e409d820e 0x2363e2808c816b 0x1a41f4801b0df5 0x6dc0e8401b8e62) (w 0x3f206cc21b029a 0x112001c02f0006 0x1c7a022c4e308de 0x4413340eb8d3e)) (q (w 0x13c4ca84ec81fb 0x1ce0668072809f 0x3fe3ab80bb1225 0x1cc05d80c701b1) (w 0x2de05b843880e7 0x5c030805500b9 0x884489816102c6 0xc5c07187f3049a))) (q (q (w 0x86c12440178ab6 0x1762a2817880ab 0x16e406680bb00a9 0x83422880b680ab) (w 0x7b40f885c10c02 0x200c34285b10b6a 0x18622583b105ee 0x120a05bc3e903ed)) (q (w 0x11bc04ec60f013a 0x3d407e800a81b3 0xd2404880ac8017 0xa640238567001e) (w 0x5fc01180a10ba6 0x12f425f81ad035e 0x16342b8800b037e 0x166403a81f30aea)))) (q (q (q (w 0x20ac23983690b3a 0x17fc2b985810b1e 0x9e406c83550722 0x884038873100d2) (w 0x1ecc39c86e30cf2 0x13643be86fb0e16 0x1c6c11f874709f2 0x1c2c1c983b70e92)) (q (w 0x1d2401386470efa 0x11dc053400f8e86 0x176c30a86d103ce 0xe442e885ff0b7e) (w 0x25741d880d906aa 0x8e22584f909b2 0x189c4da80c30125 0x1df4458870a808f))) (q (q (w 0x1cc4038c1010e92 0x3c3938a010046 0x9c38d823f0e8e 0x1d243a187390dc6) (w 0x1df437d870b0f66 0x8e11f89ee801f 0x1d1a007c7db001d 0x1d243be870b0046)) (q (w 0x91405d80a48047 0x52048c22103f2 0xb2c4b240a18a16 0x224c04140a5859a) (w 0x1b8c1b481f30b96 0x1df438583910e72 0x112c1f483b1014a 0x1c2c1c384d908de))))) (q (q (q (q (w 0x1c9c1c687490efa 0x1d243be870b0142 0x87c0a1885c8107 0x37c1da80bf0366) (w 0x1cc4080804f0202 0x1d0c00780230106 0x5d4038400f8fb6 0x1d241c3871b0e62)) (q (w 0x17fa027c77d0e16 0x13e426c8513013a 0x1bec1e6806908de 0x112038c77d0e16) (w 0x39c072825505ea 0x1f6c048404589f2 0x1df438583930cf2 0x7c432f804502ce))) (q (q (w 0x1dd403881f303da 0xe1c1c683910726 0x1ce437186fb00d2 0x1161e6877d0e16) (w 0xd4c2e480110131 0x112c1d880b70296 0x1ce400a801b0e4e 0xa541e684f90a16)) (q (w 0x1c2c30285c30722 0x1c9a008c4d90efa 0x142c008822d002a 0x3c011804f008a) (w 0x1d243be870b0f66 0x1df4385838d0e86 0x1f6c051400f8e92 0x1df43858a23001e)))) (q (q (q (w 0x1c6c2a385528023 0x1c6a007c00f0022 0x28c3a44011830a 0x1f6c3be870b070e) (w 0x288c008c00f0022 0x218a00ac77d0e16 0x14dc263846d07ae 0x1d2425d82230e0e)) (q (w 0x169430783930d26 0x197c03a80470ada 0x1a2413c87ed002e 0x4433c808b0e62) (w 0x156c323877d0e16 0x34c37d80150e36 0xfc4021401b801e 0x36c08080fb002e))) (q (q (w 0x1c6c00780d30036 0x1c2a00bc7db002a 0x4433c877d0726 0x1b3416d82a68023) (w 0x1d24028847f0526 0x34c014895b0022 0xc4c2ad877d00fa 0x3c00a871b002e)) (q (w 0x57c08240118fb6 0x256c0808005021a 0xa54008841501a6 0x5438d855b002e) (w 0x7e2002c7db001e 0x3e2dc8055018e 0x125c0a384710ff5 0x34c02e40118932)))))) (q (q (q (q (q (w 0x5e1128004802b 0x5c07682610181 0xd200bc0270452 0x5e00b86790efa) (w 0x1c2c1c3802d0e91 0x1df43858a230efa 0x16404a4017802e 0x157407f82488037)) (q (w 0x2603c80088047 0x204065806d0035 0x5c043871a8037 0x5c38d8175000a) (w 0x7cc1b287f6800b 0xe1c330401789b2 0x1bb417b8016804f 0xe1c27c87090cae))) (q (q (w 0xa63578004802f 0x5e38780170e19 0x14a016c77d070e 0x1844e287290056) (w 0x1d2c13c83f306ca 0x1ccc37487450dfa 0x5c013802d0c96 0xb6002802f0efa)) (q (w 0x195c31d80c5002d 0xb6014802c802f 0x9c01680c50db1 0x5e014877d002e) (w 0x2c0df81ab0339 0x158c2bb81d70b16 0x20ac469836705a2 0x16042c785130a22)))) (q (q (q (w 0xfcc03a80d90bfe 0x13e426c827909ca 0x1b4c0f98391071a 0x1c4c1c986710e2a) (w 0x1bfc32c80f7005e 0x2d438c86ef0e3e 0x143be8029002e 0x2c01980048017)) (q (w 0x192a005c0050d3e 0xcc32440178066 0xb6019863e8053 0xa201ac0dd0009) (w 0x1401a80298d5e 0x20ec03340358016 0x1e54016844b0fca 0xa5403b803d00d6))) (q (q (w 0xd4005800501ba 0x1434f8026805b 0x9e016877d0cae 0x2c01380dd0169) (w 0x12005c0050efa 0x12005c00b1062 0x26c31d4027839e 0x56c1c98440805b)) (q (w 0x3dc3b5820b06fe 0x1f8a01ac155070e 0xd438f8777001e 0x1df4002800b0d3e) (w 0x9c002802903ae 0x740298700804f 0x1c0c38286cf004e 0x763be8005005e))))) (q (q (q (q (w 0x218c0fc80f1048d 0x1c1c29b84c71112 0x9e2a184ef0446 0x2c376801d0e1e) (w 0x1bfc03580050efa 0x19c200ec0050efa 0x2c1c3839300e6 0x150c007401d803a)) (q (w 0xa6039800a801f 0x1df401480270fc5 0x7407580050016 0x3c3a2401d800a) (w 0x2c1c483870cee 0x1c643be8709000a 0x33402d400f803a 0x75c007401d8442))) (q (q (w 0xcc00e862c801f 0xe241c38005002e 0x3c3be802d016a 0x2e00288310016) (w 0x3e0eb8005013e 0x1df400783870059 0x5e0078005002e 0x1400b853f0015)) (q (w 0xe0c1c280ae802f 0x2d4025800a803b 0x5d4002877d001e 0x1df40078017016a) (w 0xc2005c1db000b 0x16340b480b3029e 0x16742cd80110242 0x1c32006c29b001a)))) (q (q (q (w 0x7c38e400f847e 0xa5c16782c08023 0x221200bc2f306c6 0x3c37f4027915e) (w 0x2194044808c801f 0x2e00281d90016 0x1a014c77d0412 0x1e014800b010e)) (q (w 0xa601c80cf0091 0x19408088a90fc5 0x17a016c0070686 0x102018c02d00ca) (w 0xcbc310825f0ff2 0x8402c80391172 0x8600284070016 0x22a4019c38b0cdd))) (q (q (w 0xb401880070202 0x50431140078efa 0x1bc2016c6f30cb6 0x574013804901ae) (w 0x267405c80b1020e 0x135427585ed0c1e 0x3b402c80d3000a 0x151400582230192)) (q (w 0x151401b8583005a 0x2c0038223002a 0x1f8a00ac0d3000a 0x21c04b80278036) (w 0x74394402d8016 0x7cc014801701ae 0x23c0748661009a 0x183c2f786010016)))))))) (q (q (q (q (q (w 0x13ac2fb85970bda 0x9e4246800509aa 0xb400387330dfa 0x25c00f80150002) (w 0x2c043800702ee 0x3840844015800a 0x7ac0118660803b 0x113400b80bd00ce)) (q (w 0xe14408800d0152 0x1d1413c838305ee 0x1ec00e87330dfa 0x165c2db820d002a) (w 0x17d42e086010c1e 0x13ac2f785ed0bee 0x23c07484d509d2 0x25c00f800702ee))) (q (q (w 0x36002800b010e 0x14006801d05a5 0x344079400d800e 0x3b40048059012a) (w 0x343a5808701c2 0x360058005003e 0x21c04b801d0fc5 0x2c006803f044a)) (q (w 0x38407685fa801b 0x25a006c00d0e1e 0x2c0068087070e 0x167c0138656802b) (w 0xfdc27585ef0c02 0x140bb84d50dda 0x1c381800d0a5a 0x5e00a800b0412)))) (q (q (q (w 0xfc00ec2250fc5 0x14b40058209002e 0x25200bc015001a 0x42c38480090042) (w 0x22a44a680d10cae 0x3c005870d0036 0x13ac2fb85b70b2e 0xfdc0bb84d5002e)) (q (w 0x1c00a87030dda 0x14b400787e3000a 0x1e00b8015001a 0x1c01f801d001d) (w 0x342968015002e 0x140ec877d0016 0x66a003c057000b 0xc07c4009800a))) (q (q (w 0x212001c0050322 0x140c8400b800a 0x3e00281a0801b 0xea00ac0050351) (w 0x140c04017800a 0x7600281c68037 0x7d200fc00502d9 0x141024021800a)) (q (w 0x9e00282068047 0x92014c0050361 0x1403f4025800a 0x160028018805b) (w 0x660f580ef001d 0xb400280270025 0x3443281d0800b 0x9f4002800703ba))))) (q (q (q (q (w 0x1c0018004800f 0xc01986fe8007 0xc110801e8007 0x1c6a003c3870007) (w 0x1c00180110392 0x4c08586628023 0x740ee80070006 0x2d438d8025052a)) (q (w 0x2400380030686 0x19c408380628027 0x1c4430783930ea6 0x240068003000e) (w 0x22c0ce8670803b 0x960068343016a 0x2224077894b0955 0x1bc0118015032e))) (q (q (w 0x238c17880250126 0x742b6858f0b7e 0x6c04f80bd0056 0xec413c83ed001a) (w 0xbc06a85570e26 0xd0c05a87190026 0x1c4400884d70006 0x82009c009000e)) (q (w 0x13ac05586590016 0x1b4c00184e507f6 0x4400984d70e2a 0x2e00480070e22) (w 0x1d8444681bb0eb5 0x4400184e50c1e 0xbc38983e908de 0x1c6c00680130e22)))) (q (q (w 0xe00480070016 0x16fc469801906a5 0xbc38980030bfe 0x4c225800b0e36) (w 0x1c388801109ae 0x5d400240038012 0x87c00f40038006 0xc000800f002e)) (w 0x52 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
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
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h47 h64 h66 h75 h81 h91 h96 h106 h108 h122 h123
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u111 := (R u47 Z2382 47)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2743052 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u96 Z1537 96),Z2661,Z3874⟩,⟨(R u106 Z498 106),Z1797,Z2841,Z3983⟩,⟨(R (R Z932 u66 66) u81 81),Z2043,(R u121 Z3137 121),Z4125⟩,⟨(R u85 Z1170 85),Z2379,Z3563,(R u85 Z1170 85)⟩⟩,⟨⟨Z141,(R u96 (R u91 Z1585 91) 96),Z2684,Z3908⟩,⟨(R Z644 u5 5),Z1851,Z2900,Z4024⟩,⟨(R u28 Z1000 28),Z2062,Z3204,Z4141⟩,⟨Z1224,Z2476,Z3668,Z1224⟩⟩,⟨⟨(R Z188 u66 66),(R u96 Z1648 96),(R u101 (R u85 Z2736 85) 101),Z3933⟩,⟨Z782,(R u101 Z1896 101),(R u57 Z2929 57),Z4044⟩,⟨(R u85 Z1060 85),(R (R (R u106 Z2169 106) u108 108) u122 122),Z3296,Z4161⟩,⟨Z1319,Z2583,Z3776,Z1319⟩⟩,⟨⟨Z403,Z1724,Z2795,Z3960⟩,⟨(R u96 Z822 96),Z1958,(R u57 Z3002 57),Z4096⟩,⟨(R u85 Z1110 85),Z2339,Z3322,(R u85 Z1110 85)⟩,⟨(R u21 Z1452 21),(R Z2644 u123 123),Z3829,(R u21 Z1452 21)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),(R u96 Z1541 96),Z2666,Z3878⟩,⟨Z516,Z1801,Z2856,Z3999⟩,⟨(R Z957 u27 27),Z2047,Z3155,Z4129⟩,⟨Z1192,(R u47 Z2389 47),Z3613,Z1192⟩⟩,⟨⟨Z159,(R u96 Z1589 96),Z2688,Z3917⟩,⟨(R Z669 u69 69),(R Z1866 u108 108),Z2908,Z4029⟩,⟨Z1019,(R u57 Z2080 57),(R Z3209 u122 122),Z4147⟩,⟨(R u96 Z1228 96),(R (R Z2484 u108 108) u111 111),Z3721,(R u96 Z1228 96)⟩⟩,⟨⟨Z331,(R u96 (R Z1655 u92 92) 96),Z2753,Z3938⟩,⟨Z795,(R u37 Z1906 37),(R u121 Z2942 121),Z4048⟩,⟨(R u85 Z1068 85),(R Z2194 u44 44),Z3301,Z4166⟩,⟨(R (R Z1337 u92 92) u122 122),(R Z2592 u122 122),Z3783,(R (R Z1337 u92 92) u122 122)⟩⟩,⟨⟨(R u65 Z440 65),(R u106 Z1749 106),Z2803,Z3967⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1987 101),Z3052,Z4101⟩,⟨(R u21 Z1130 21),(R Z2351 u42 42),Z3339,(R u21 Z1130 21)⟩,⟨(R u85 Z1482 85),Z2648,Z3835,(R u85 Z1482 85)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1545,Z2676,Z3882⟩,⟨(R u28 Z571 28),Z1814,Z2875,Z4009⟩,⟨(R u91 Z970 91),Z2052,(R Z3180 u64 64),Z4133⟩,⟨Z1214,(R u47 Z2399 47),Z3653,Z1214⟩⟩,⟨⟨Z174,(R u96 Z1634 96),Z2692,Z3922⟩,⟨Z710,(R Z1870 u108 108),(R u57 Z2915 57),Z4033⟩,⟨Z1027,(R u121 Z2102 121),(R (R Z3258 u111 111) u123 123),Z4151⟩,⟨(R u121 (R u91 Z1265 91) 121),(R u57 Z2490 57),Z3759,(R u121 (R u91 Z1265 91) 121)⟩⟩,⟨⟨Z343,Z1659,Z2770,Z3944⟩,⟨(R u96 Z809 96),(R u37 Z1913 37),(R u57 Z2947 57),Z4084⟩,⟨(R u21 Z1078 21),(R (R (R (R Z2221 u75 75) u108 108) u111 111) u123 123),(R u96 Z3305 96),(R u21 Z1078 21)⟩,⟨(R (R (R u91 (R Z1390 u75 75) 91) u92 92) u123 123),Z2616,Z3789,(R (R (R u91 (R Z1390 u75 75) 91) u92 92) u123 123)⟩⟩,⟨⟨Z460,(R Z1761 u66 66),Z2812,Z3972⟩,⟨Z898,Z2011,(R (R (R (R Z3101 u92 92) u108 108) u122 122) u123 123),Z4106⟩,⟨(R u21 Z1142 21),(R u106 Z2362 106),Z3446,(R u21 Z1142 21)⟩,⟨Z1518,Z2652,Z3860,Z1518⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u96 (R u91 Z1580 91) 96),Z2680,Z3895⟩,⟨(R (R (R Z614 u75 75) u92 92) u108 108),(R Z1842 u44 44),(R Z2885 u64 64),Z4017⟩,⟨(R u91 Z982 91),Z2058,Z3187,Z4137⟩,⟨(R u96 Z1219 96),(R u47 Z2439 47),Z3661,(R u96 Z1219 96)⟩⟩,⟨⟨Z184,(R u96 Z1641 96),Z2700,Z3928⟩,⟨(R Z774 u111 111),(R u101 Z1891 101),(R u57 Z2925 57),Z4040⟩,⟨(R Z1039 u92 92),(R (R (R u106 Z2164 106) u108 108) u122 122),(R (R Z3263 u111 111) u123 123),Z4156⟩,⟨(R u121 (R u91 Z1277 91) 121),Z2562,Z3763,(R u121 (R u91 Z1277 91) 121)⟩⟩,⟨⟨Z397,(R u101 (R u65 Z1698 65) 101),Z2791,Z3952⟩,⟨(R u96 Z815 96),(R u101 Z1936 101),(R u57 Z2953 57),Z4090⟩,⟨(R u85 Z1104 85),(R u101 Z2311 101),(R u96 Z3309 96),(R u85 Z1104 85)⟩,⟨(R u28 Z1409 28),Z2627,Z3825,(R u28 Z1409 28)⟩⟩,⟨⟨(R u106 Z489 106),Z1773,Z2830,Z3978⟩,⟨Z922,Z2029,(R u57 Z3106 57),Z4110⟩,⟨(R u85 Z1159 85),Z2369,Z3501,(R u85 Z1159 85)⟩,⟨(R u96 Z1529 96),Z2656,Z3864,(R u96 Z1529 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u96 Z1538 96),Z2662,Z3875⟩,⟨(R u106 Z501 106),Z1798,Z2842,Z3990⟩,⟨(R (R Z933 u66 66) u81 81),Z2044,(R u121 Z3138 121),Z4126⟩,⟨(R u85 Z1171 85),(R u47 Z2383 47),Z3564,(R u85 Z1171 85)⟩⟩,⟨⟨Z150,(R u96 (R u91 Z1586 91) 96),Z2685,Z3911⟩,⟨Z645,Z1860,Z2901,Z4025⟩,⟨(R u28 Z1006 28),Z2063,(R Z3205 u122 122),Z4143⟩,⟨(R u96 Z1225 96),Z2477,Z3670,(R u96 Z1225 96)⟩⟩,⟨⟨(R Z189 u66 66),(R u96 Z1652 96),(R u101 (R u85 Z2742 85) 101),Z3935⟩,⟨Z788,(R u101 Z1898 101),(R u121 Z2939 121),Z4045⟩,⟨(R u85 Z1062 85),Z2170,(R u96 Z3297 96),Z4162⟩,⟨Z1322,(R Z2588 u122 122),Z3778,Z1322⟩⟩,⟨⟨Z404,Z1728,Z2796,Z3961⟩,⟨(R u96 Z823 96),(R u47 (R u37 Z1960 37) 47),(R u57 Z3010 57),Z4097⟩,⟨(R u85 Z1111 85),Z2343,Z3325,(R u85 Z1111 85)⟩,⟨(R u85 Z1475 85),(R Z2645 u123 123),Z3830,(R u85 Z1475 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u96 Z1542 96),Z2667,Z3879⟩,⟨Z519,Z1808,Z2858,Z4001⟩,⟨(R u91 Z967 91),Z2048,Z3158,Z4130⟩,⟨Z1198,(R u47 Z2392 47),Z3632,Z1198⟩⟩,⟨⟨Z161,Z1595,Z2689,Z3918⟩,⟨Z671,Z1867,Z2909,Z4030⟩,⟨Z1021,(R u121 (R u106 Z2093 106) 121),(R Z3210 u122 122),Z4148⟩,⟨Z1235,(R (R Z2486 u108 108) u111 111),Z3722,Z1235⟩⟩,⟨⟨Z333,(R u96 Z1656 96),Z2764,Z3939⟩,⟨Z804,(R u37 Z1907 37),(R u121 Z2943 121),Z4049⟩,⟨(R u85 Z1073 85),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3302,Z4167⟩,⟨(R (R Z1338 u92 92) u122 122),(R Z2593 u122 122),Z3784,(R (R Z1338 u92 92) u122 122)⟩⟩,⟨⟨(R u65 Z441 65),Z1750,Z2804,Z3968⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1988 101),(R (R Z3073 u44 44) u64 64),Z4102⟩,⟨(R u21 Z1131 21),(R u106 Z2356 106),Z3341,(R u21 Z1131 21)⟩,⟨Z1500,Z2649,Z3854,Z1500⟩⟩⟩,⟨⟨⟨Z88,Z1551,Z2677,Z3883⟩,⟨(R Z587 u44 44),Z1817,(R Z2880 u64 64),Z4011⟩,⟨(R u91 Z971 91),Z2054,(R Z3181 u64 64),Z4134⟩,⟨Z1215,(R u47 Z2401 47),Z3654,Z1215⟩⟩,⟨⟨Z175,(R u96 Z1635 96),Z2693,Z3923⟩,⟨Z724,(R u37 (R Z1888 u5 5) 37),(R u57 Z2917 57),Z4036⟩,⟨Z1031,(R u121 Z2106 121),(R Z3259 u123 123),Z4153⟩,⟨(R u121 Z1268 121),Z2511,Z3760,(R u121 Z1268 121)⟩⟩,⟨⟨Z344,(R u37 (R u1 Z1666 1) 37),Z2771,Z3948⟩,⟨(R u96 Z811 96),(R u101 Z1932 101),(R u57 Z2948 57),Z4085⟩,⟨(R u21 Z1081 21),(R (R (R Z2222 u75 75) u111 111) u123 123),(R u96 Z3306 96),(R u21 Z1081 21)⟩,⟨(R (R (R u91 (R Z1391 u75 75) 91) u92 92) u123 123),Z2618,Z3791,(R (R (R u91 (R Z1391 u75 75) 91) u92 92) u123 123)⟩⟩,⟨⟨Z470,Z1765,Z2813,Z3973⟩,⟨Z901,Z2022,(R (R (R (R Z3102 u92 92) u108 108) u122 122) u123 123),Z4107⟩,⟨(R u21 Z1144 21),(R u106 Z2366 106),Z3451,(R u21 Z1144 21)⟩,⟨Z1519,Z2653,Z3861,Z1519⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u96 Z1582 96),Z2681,Z3901⟩,⟨(R (R (R Z615 u75 75) u92 92) u108 108),(R Z1843 u44 44),Z2888,Z4020⟩,⟨(R Z985 u81 81),Z2059,Z3198,Z4138⟩,⟨Z1221,(R u47 Z2444 47),Z3663,Z1221⟩⟩,⟨⟨Z185,(R u96 Z1642 96),(R u37 (R u21 Z2710 21) 37),Z3930⟩,⟨(R (R Z775 u75 75) u111 111),(R u101 Z1892 101),(R u57 Z2926 57),Z4041⟩,⟨(R Z1040 u92 92),(R (R (R u106 Z2166 106) u108 108) u122 122),Z3291,Z4157⟩,⟨Z1288,Z2563,Z3764,Z1288⟩⟩,⟨⟨Z399,(R u101 (R u65 Z1703 65) 101),Z2792,Z3954⟩,⟨(R u96 Z817 96),(R u101 Z1937 101),(R u57 Z2955 57),Z4092⟩,⟨(R u85 Z1106 85),(R Z2325 u111 111),(R u96 Z3310 96),(R u85 Z1106 85)⟩,⟨(R u28 Z1410 28),Z2630,Z3826,(R u28 Z1410 28)⟩⟩,⟨⟨(R u106 Z492 106),Z1774,Z2837,Z3979⟩,⟨Z924,Z2030,(R u57 Z3111 57),Z4111⟩,⟨(R u85 Z1166 85),(R u106 Z2372 106),Z3505,(R u85 Z1166 85)⟩,⟨(R u96 Z1530 96),Z2658,Z3866,(R u96 Z1530 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u96 Z1539 96),Z2663,Z3876⟩,⟨(R u106 Z504 106),Z1799,Z2850,Z3993⟩,⟨(R (R Z934 u66 66) u81 81),Z2045,(R u121 Z3143 121),Z4127⟩,⟨Z1180,(R u47 Z2387 47),Z3570,Z1180⟩⟩,⟨⟨Z156,(R u96 Z1587 96),Z2686,Z3913⟩,⟨Z647,Z1863,Z2906,Z4026⟩,⟨Z1016,Z2064,(R Z3206 u122 122),Z4144⟩,⟨(R u96 Z1226 96),(R (R Z2482 u108 108) u111 111),Z3716,(R u96 Z1226 96)⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),(R u96 (R Z1653 u92 92) 96),(R u101 (R u85 Z2745 85) 101),Z3936⟩,⟨Z790,(R u101 Z1901 101),(R u121 Z2940 121),Z4046⟩,⟨(R u85 Z1064 85),(R u47 Z2181 47),(R u96 Z3299 96),Z4164⟩,⟨Z1331,(R Z2589 u122 122),Z3780,Z1331⟩⟩,⟨⟨Z405,(R Z1734 u42 42),Z2797,Z3963⟩,⟨Z825,(R u37 Z1970 37),(R u57 Z3011 57),Z4098⟩,⟨Z1128,Z2345,Z3327,Z1128⟩,⟨(R u85 Z1478 85),(R Z2646 u123 123),Z3831,(R u85 Z1478 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1543,Z2674,Z3880⟩,⟨Z521,Z1811,Z2859,Z4003⟩,⟨Z968,Z2049,Z3167,Z4131⟩,⟨Z1201,(R u47 Z2394 47),Z3635,Z1201⟩⟩,⟨⟨Z172,(R u91 Z1596 91),Z2690,Z3919⟩,⟨Z692,(R Z1868 u108 108),Z2910,Z4031⟩,⟨Z1022,(R u121 (R u106 Z2096 106) 121),Z3211,Z4149⟩,⟨(R u57 Z1242 57),(R Z2487 u108 108),Z3742,(R u57 Z1242 57)⟩⟩,⟨⟨Z334,(R u96 (R Z1657 u92 92) 96),Z2767,Z3940⟩,⟨(R u96 Z806 96),(R u37 Z1910 37),(R u121 Z2944 121),Z4080⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R (R (R (R Z2219 u75 75) u108 108) u111 111) u123 123),(R u96 Z3303 96),(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩,⟨(R (R Z1340 u92 92) u122 122),Z2594,Z3786,(R (R Z1340 u92 92) u122 122)⟩⟩,⟨⟨(R Z455 u75 75),(R u106 Z1752 106),Z2806,Z3969⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1996 101),(R (R (R Z3099 u108 108) u122 122) u123 123),Z4104⟩,⟨(R u21 Z1133 21),Z2358,Z3432,(R u21 Z1133 21)⟩,⟨Z1507,Z2650,Z3858,Z1507⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1553,Z2678,Z3884⟩,⟨(R (R Z612 u75 75) u92 92),Z1818,(R Z2881 u64 64),Z4013⟩,⟨Z972,Z2056,(R Z3182 u64 64),Z4135⟩,⟨(R u96 Z1216 96),Z2435,Z3656,(R u96 Z1216 96)⟩⟩,⟨⟨Z176,(R u96 Z1636 96),Z2694,Z3926⟩,⟨(R (R Z772 u75 75) u111 111),(R u101 Z1889 101),(R u57 Z2923 57),Z4037⟩,⟨(R Z1036 u92 92),(R u106 Z2150 106),(R (R Z3260 u111 111) u123 123),Z4154⟩,⟨(R u121 Z1271 121),(R u121 Z2516 121),Z3761,(R u121 Z1271 121)⟩⟩,⟨⟨(R Z352 u69 69),(R u37 (R u1 Z1678 1) 37),Z2773,Z3949⟩,⟨(R u96 Z813 96),(R u101 Z1933 101),(R u57 Z2950 57),Z4086⟩,⟨(R u21 Z1085 21),(R u47 (R u37 Z2278 37) 47),Z3307,(R u21 Z1085 21)⟩,⟨(R (R (R u91 (R Z1392 u75 75) 91) u92 92) u123 123),Z2619,Z3820,(R (R (R u91 (R Z1392 u75 75) 91) u92 92) u123 123)⟩⟩,⟨⟨Z471,Z1770,Z2814,Z3976⟩,⟨Z906,Z2023,(R (R (R Z3104 u92 92) u108 108) u122 122),Z4108⟩,⟨(R u85 Z1156 85),(R u106 Z2367 106),Z3491,(R u85 Z1156 85)⟩,⟨Z1520,Z2654,Z3862,Z1520⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u96 Z1583 96),Z2682,Z3905⟩,⟨(R (R (R Z616 u75 75) u92 92) u108 108),(R Z1844 u44 44),Z2895,Z4021⟩,⟨Z989,Z2060,Z3199,Z4139⟩,⟨(R u96 Z1222 96),(R (R Z2461 u44 44) u64 64),Z3665,(R u96 Z1222 96)⟩⟩,⟨⟨Z186,(R u96 Z1646 96),(R u37 (R u21 Z2716 21) 37),Z3931⟩,⟨Z777,(R u101 Z1894 101),(R u57 Z2927 57),Z4042⟩,⟨(R Z1041 u92 92),(R (R (R u106 Z2167 106) u108 108) u122 122),(R u96 Z3294 96),Z4159⟩,⟨Z1293,Z2564,Z3773,Z1293⟩⟩,⟨⟨Z400,(R u101 (R u65 Z1704 65) 101),Z2793,Z3956⟩,⟨(R u96 Z819 96),(R u101 Z1939 101),(R u57 Z3000 57),Z4093⟩,⟨(R u85 Z1107 85),Z2329,Z3311,(R u85 Z1107 85)⟩,⟨(R u28 Z1414 28),(R Z2641 u123 123),Z3827,(R u28 Z1414 28)⟩⟩,⟨⟨(R u106 Z495 106),Z1785,Z2839,Z3980⟩,⟨Z927,Z2031,(R u57 Z3112 57),Z4113⟩,⟨(R u85 Z1167 85),(R u106 Z2373 106),Z3519,(R u85 Z1167 85)⟩,⟨Z1532,Z2659,Z3868,Z1532⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u96 Z1540 96),Z2664,Z3877⟩,⟨(R Z506 u66 66),Z1800,Z2855,Z3997⟩,⟨Z936,Z2046,(R u121 Z3144 121),Z4128⟩,⟨Z1182,(R u47 Z2388 47),Z3608,Z1182⟩⟩,⟨⟨Z158,(R u96 Z1588 96),Z2687,Z3915⟩,⟨Z657,(R Z1865 u108 108),Z2907,Z4027⟩,⟨Z1018,(R u57 Z2076 57),(R Z3207 u122 122),Z4145⟩,⟨Z1227,(R (R Z2483 u108 108) u111 111),Z3718,Z1227⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R u96 (R Z1654 u92 92) 96),(R u101 (R u85 Z2746 85) 101),Z3937⟩,⟨Z792,(R u101 (R Z1904 u69 69) 101),(R u121 Z2941 121),Z4047⟩,⟨(R u85 Z1066 85),(R u47 Z2183 47),(R u96 Z3300 96),Z4165⟩,⟨(R (R Z1336 u92 92) u122 122),(R Z2591 u122 122),Z3782,(R (R Z1336 u92 92) u122 122)⟩⟩,⟨⟨(R u65 Z437 65),(R Z1737 u42 42),Z2802,Z3964⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1985 101),(R u57 Z3013 57),Z4100⟩,⟨Z1129,Z2349,Z3328,Z1129⟩,⟨(R u85 Z1481 85),Z2647,Z3833,(R u85 Z1481 85)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1544,Z2675,Z3881⟩,⟨Z565,Z1813,Z2872,Z4006⟩,⟨Z969,Z2051,(R Z3179 u64 64),Z4132⟩,⟨(R u96 Z1213 96),(R u47 Z2395 47),Z3652,(R u96 Z1213 96)⟩⟩,⟨⟨Z173,(R u91 Z1598 91),Z2691,Z3920⟩,⟨Z706,(R Z1869 u108 108),Z2911,Z4032⟩,⟨Z1025,(R u121 (R u106 Z2100 106) 121),(R Z3233 u64 64),Z4150⟩,⟨(R u57 Z1245 57),Z2488,Z3756,(R u57 Z1245 57)⟩⟩,⟨⟨Z335,(R u96 (R Z1658 u92 92) 96),Z2768,Z3941⟩,⟨Z808,(R u37 Z1911 37),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4083⟩,⟨(R u21 Z1077 21),(R (R (R Z2220 u75 75) u108 108) u123 123),Z3304,(R u21 Z1077 21)⟩,⟨(R (R (R u91 Z1389 91) u92 92) u123 123),Z2615,Z3787,(R (R (R u91 Z1389 91) u92 92) u123 123)⟩⟩,⟨⟨Z459,(R u106 Z1755 106),Z2811,Z3971⟩,⟨Z883,(R u101 Z2000 101),(R (R (R Z3100 u92 92) u122 122) u123 123),Z4105⟩,⟨(R u21 Z1140 21),(R u106 Z2361 106),Z3439,(R u21 Z1140 21)⟩,⟨Z1510,Z2651,Z3859,Z1510⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z1574 u27 27) u32 32),Z2679,Z3886⟩,⟨(R (R Z613 u75 75) u108 108),(R Z1839 u44 44),(R Z2884 u64 64),Z4015⟩,⟨(R u91 Z980 91),Z2057,(R Z3184 u64 64),Z4136⟩,⟨(R u96 Z1217 96),(R u47 Z2437 47),Z3658,(R u96 Z1217 96)⟩⟩,⟨⟨Z177,(R u96 Z1640 96),Z2699,Z3927⟩,⟨(R (R Z773 u75 75) u111 111),(R u101 Z1890 101),(R u57 Z2924 57),Z4038⟩,⟨(R Z1037 u92 92),(R u106 Z2161 106),(R (R Z3262 u111 111) u123 123),Z4155⟩,⟨(R u121 (R u91 Z1274 91) 121),Z2541,Z3762,(R u121 (R u91 Z1274 91) 121)⟩⟩,⟨⟨Z386,(R u101 (R u65 Z1692 65) 101),Z2790,Z3951⟩,⟨Z814,(R u101 Z1934 101),(R u57 Z2951 57),Z4088⟩,⟨(R u85 Z1103 85),(R u101 Z2310 101),(R u96 Z3308 96),(R u85 Z1103 85)⟩,⟨(R u28 Z1408 28),Z2620,Z3823,(R u28 Z1408 28)⟩⟩,⟨⟨Z488,Z1771,Z2815,Z3977⟩,⟨Z920,Z2028,Z3105,Z4109⟩,⟨(R u85 Z1157 85),(R u106 Z2368 106),Z3496,(R u85 Z1157 85)⟩,⟨(R u96 Z1527 96),Z2655,Z3863,(R u96 Z1527 96)⟩⟩⟩,⟨⟨⟨(R Z139 u75 75),(R u96 (R u91 Z1584 91) 96),Z2683,Z3906⟩,⟨(R (R Z617 u92 92) u108 108),Z1845,Z2899,Z4022⟩,⟨(R u28 Z991 28),Z2061,Z3200,Z4140⟩,⟨(R u96 Z1223 96),Z2475,Z3666,(R u96 Z1223 96)⟩⟩,⟨⟨Z187,(R u96 Z1647 96),(R u37 (R u21 Z2719 21) 37),Z3932⟩,⟨Z781,(R u101 Z1895 101),(R u57 Z2928 57),Z4043⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R u106 Z2168 106) u122 122),Z3295,Z4160⟩,⟨Z1313,Z2567,Z3775,Z1313⟩⟩,⟨⟨Z402,Z1712,Z2794,Z3958⟩,⟨(R u96 Z820 96),(R u101 Z1941 101),(R u57 Z3001 57),Z4094⟩,⟨(R u85 Z1109 85),Z2332,Z3321,(R u85 Z1109 85)⟩,⟨(R u21 Z1449 21),(R Z2642 u123 123),Z3828,(R u21 Z1449 21)⟩⟩,⟨⟨Z497,Z1796,Z2840,Z3981⟩,⟨(R (R Z930 u66 66) u81 81),Z2042,(R u121 Z3132 121),Z4124⟩,⟨(R u85 Z1168 85),(R u106 Z2374 106),Z3524,(R u85 Z1168 85)⟩,⟨Z1533,Z2660,Z3873,Z1533⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
