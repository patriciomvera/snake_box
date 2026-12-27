import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2749370 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 139648446742556) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1433647) (lf 123709085573321) (lf 2040021)) (node (node (lf 7379454313395251101828) (lf 16644374568) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 105015642742935) (lf 51132995575837) (lf 3350935)) (node (node (lf 12416360585) (lf 138551887888456) (lf 12416360585) (lf 12416360585)) (lf 581699) (lf 59930162520101) (lf 3490121)) (node (lf 56628540137479) (lf 936859236700815496) (lf 110016824868412175078228012) (lf 3482023))) (node (node (node (lf 4630814725) (lf 16107044894) (lf 4630814725) (lf 4630814725)) (lf 3288719401) (lf 8855378520966094717072) (lf 8523833403)) (node (node (lf 936845489248239752) (lf 138550545711156) (lf 936845489248239752) (lf 936845489248239752)) (lf 1531963) (lf 9298167940976811344076) (lf 3293473)) (node (node (lf 51129237069845) (lf 131955757547606) (lf 51129237069845) (lf 51129237069845)) (lf 117111747322053) (lf 128108608413863) (lf 3473749)) (node (lf 26940786663461) (lf 5436448837) (lf 69826572574767) (lf 3441021))) (node (node (node (lf 4764917767) (lf 14228414548) (lf 4764917767) (lf 4764917767)) (lf 132503030833297) (lf 121510330671253) (lf 1720444884831944766)) (node (node (lf 10537312403) (lf 13422362691) (lf 10537312403) (lf 10537312403)) (lf 68723570810925) (lf 69825364353055) (lf 3309867)) (node (node (lf 1297089471254331408) (lf 16644866148) (lf 1297089471254331408) (lf 1297089471254331408)) (lf 56630687948871) (lf 136905372803301) (lf 3318163)) (node (lf 6789194545579406164104) (lf 1695823) (lf 9372026984762365821102) (lf 98965710602256))) (node (node (node (lf 9740061023700435124228) (lf 16912769148) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1387137825643986964) (lf 104576584825608357357961242) (lf 141304358969569)) (node (node (lf 47830836371463) (lf 16107724912) (lf 47830836371463) (lf 47830836371463)) (lf 8523341871) (lf 6510338129) (lf 3350935)) (node (node (lf 88255274378863047984037892) (lf 17047576702) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 8486466154191170060422) (lf 893035) (lf 3408231)) (node (lf 1925307) (lf 13893165199) (lf 141303419314353) (lf 92369446043676)))) (node (node (node (node (lf 1597573) (lf 12080021534) (lf 1597573) (lf 1597573)) (lf 7449468967) (lf 123709085573265) (lf 2072757)) (node (node (lf 95118293049477) (lf 12080144436) (lf 95118293049477) (lf 95118293049477)) (lf 101167352037526) (lf 123709890978005) (lf 3514795)) (node (node (lf 101165137297544) (lf 125358553464916) (lf 101165137297544) (lf 101165137297544)) (lf 1630403) (lf 1603340847750594596) (lf 3244363)) (node (lf 100617059377319) (lf 647245) (lf 139104396091565) (lf 3391859))) (node (node (node (lf 13221568645) (lf 11274616867) (lf 13221568645) (lf 13221568645)) (lf 3288703017) (lf 6107619411) (lf 68727732019293)) (node (node (lf 10134659219) (lf 109963377180726) (lf 10134659219) (lf 10134659219)) (lf 12685107355) (lf 69825498701915) (lf 3227943)) (node (node (lf 990878240020267148) (lf 125359358771296) (lf 990878240020267148) (lf 990878240020267148)) (lf 125907571875973) (lf 1071984270166769830) (lf 3408215)) (node (lf 1333088032240467976) (lf 7315497029) (lf 69826438094895) (lf 3359103))) (node (node (node (lf 11208302727) (lf 15033720928) (lf 11208302727) (lf 11208302727)) (lf 1080961229026328720) (lf 1540282755446358038) (lf 141304358887615)) (node (node (lf 12147990677) (lf 14362001475) (lf 12147990677) (lf 12147990677)) (lf 139100906021021) (lf 140202833862875) (lf 3391797)) (node (node (lf 417827) (lf 15772467302) (lf 417827) (lf 417827)) (lf 98531217785703672605851654) (lf 128108474212521) (lf 3490145)) (node (lf 8560118009301034107016) (lf 6375989319) (lf 62129856946225) (lf 116557896908816))) (node (node (node (lf 110510650499207) (lf 100066832859176) (lf 110510650499207) (lf 110510650499207)) (lf 846777897163456660) (lf 122060556427418) (lf 141304224686305)) (node (node (lf 10256777031044682629126) (lf 16913031292) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 69823216705567) (lf 141302345490641) (lf 3473729)) (node (node (lf 99517145063557) (lf 16913465468) (lf 99517145063557) (lf 99517145063557)) (lf 40136939708425) (lf 1941739) (lf 3539303)) (node (lf 4094042157) (lf 8781650092566125265038) (lf 9445818464107209818288) (lf 13087506460)))) (node (node (node (node (lf 1335443) (lf 13422362654) (lf 1335443) (lf 1335443)) (lf 11879702671) (lf 132506252353741) (lf 17249018041)) (node (node (lf 1171471) (lf 117659824472116) (lf 1171471) (lf 1171471)) (lf 12416639145) (lf 123709890928845) (lf 3211529)) (node (node (lf 10404224882845128286226) (lf 16644735060) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 55531042054213) (lf 15638241477) (lf 3359055)) (node (lf 127004935774343) (lf 1679555) (lf 8855504637150434525356) (lf 3252619))) (node (node (node (lf 13221666949) (lf 12214255651) (lf 13221666949) (lf 13221666949)) (lf 7583703081) (lf 51132995625029) (lf 14020088513050138345532)) (node (node (lf 1220629) (lf 125356540198966) (lf 1220629) (lf 1220629)) (lf 4094124085) (lf 69825498701903) (lf 3408169)) (node (node (lf 6375596055) (lf 131956428636256) (lf 6375596055) (lf 6375596055)) (lf 8412670170696942895236) (lf 136904835916005) (lf 3539287)) (node (lf 92919941079177) (lf 15906513101) (lf 140203907735783) (lf 3473791))) (node (node (node (lf 11208417415) (lf 15436374118) (lf 11208417415) (lf 11208417415)) (lf 3959873587) (lf 122609976533143) (lf 140754603065534)) (node (node (lf 14295670933) (lf 15301640259) (lf 14295670933) (lf 14295670933)) (lf 1564735) (lf 140202699612375) (lf 3522869)) (node (node (lf 1351717) (lf 139653412798566) (lf 1351717) (lf 1351717)) (lf 118210990497927) (lf 136904835670185) (lf 3342691)) (node (lf 1433773) (lf 7449731087) (lf 1657386792527724592) (lf 126453501706256))) (node (node (node (lf 9731907717) (lf 116559507521576) (lf 9731907717) (lf 9731907717)) (lf 1396149973036711974) (lf 68725718605909) (lf 3162371)) (node (node (lf 14429642887) (lf 117661166649416) (lf 14429642887) (lf 14429642887)) (lf 140200551833775) (lf 140752589668572) (lf 3227973)) (node (lf 8412526040113556504708) (lf 1477220814650114056) (lf 62129722662989) (lf 3211631)) (node (lf 11879686309) (lf 62128917192783) (lf 1007699) (lf 123155772080156)))) (node (node (node (node (lf 1409359877) (lf 15301640222) (lf 1409359877) (lf 1409359877)) (lf 16040452263) (lf 123709085524113) (lf 8523849851)) (node (node (lf 792713258540826760) (lf 12080472116) (lf 792713258540826760) (lf 792713258540826760)) (lf 136901614280873) (lf 123709890863261) (lf 3211543)) (node (node (lf 119857237680274) (lf 125358687682646) (lf 119857237680274) (lf 119857237680274)) (lf 55531042021381) (lf 1612349146651181094) (lf 3342673)) (node (lf 8486322024707362447522) (lf 1925327) (lf 69826572574823) (lf 3309947))) (node (node (node (lf 1543577607) (lf 1597603) (lf 1543577607) (lf 1543577607)) (lf 132503030849705) (lf 1531274456545771540) (lf 1153060608667254972)) (node (node (lf 46732801187861) (lf 131953610063926) (lf 46732801187861) (lf 46732801187861)) (lf 4094074909) (lf 69825364451359) (lf 3522857)) (node (node (lf 794655) (lf 126459138850916) (lf 794655) (lf 794655)) (lf 56630151028807) (lf 132506789404841) (lf 3277149)) (node (lf 128104984289447) (lf 15906611405) (lf 140203907735727) (lf 9663922192))) (node (node (node (lf 1122313) (lf 16107462768) (lf 1122313) (lf 1122313)) (lf 29140480991253) (lf 14430027926) (lf 141304359002361)) (node (node (lf 30238650327059) (lf 1925187) (lf 30238650327059) (lf 30238650327059)) (lf 4228309039) (lf 1144037465621446862) (lf 3473719)) (node (node (lf 55528894308389) (lf 2031851) (lf 55528894308389) (lf 55528894308389)) (lf 127008023044231) (lf 9150634525732254580904) (lf 3457381)) (node (lf 1433763) (lf 16040730831) (lf 141303419363537) (lf 138548129792016))) (node (node (node (lf 110512261111941) (lf 126455112319016) (lf 110512261111941) (lf 110512261111941)) (lf 11437260579116744491030) (lf 68725987057749) (lf 3252619)) (node (node (lf 963870385950048390) (lf 13422649416) (lf 963870385950048390) (lf 963870385950048390)) (lf 516157) (lf 6913040483) (lf 3375433)) (node (lf 30239321546759) (lf 128106595147973) (lf 68726792429645) (lf 3375473)) (node (lf 12684992677) (lf 62128917192777) (lf 679987) (lf 15771861020))))) (node (node (node (node (node (lf 1106053) (lf 286750) (lf 1106053) (lf 1106053)) (lf 3288719399) (lf 132505178595529) (lf 2039989)) (node (node (lf 86321394720901) (lf 138549740404776) (lf 86321394720901) (lf 86321394720901)) (lf 855785096552431766) (lf 68725718556701) (lf 3416479)) (node (node (lf 101165137297544) (lf 139651399532616) (lf 101165137297544) (lf 101165137297544)) (lf 680003) (lf 55531981545509) (lf 3539273)) (node (lf 88858040197222780681601030) (lf 1044945627757707400) (lf 132507057823949) (lf 3506545))) (node (node (node (lf 9463472261) (lf 2031646) (lf 9463472261) (lf 9463472261)) (lf 26941189333009) (lf 5839167571) (lf 8255135803)) (node (node (lf 1204243) (lf 139650057355316) (lf 1204243) (lf 1204243)) (lf 4228358203) (lf 9298154428528259072156) (lf 3227941)) (node (node (lf 6241361941) (lf 16644751446) (lf 6241361941) (lf 6241361941)) (lf 125907840344261) (lf 131407143297191) (lf 3490133)) (node (lf 22542605918217) (lf 6241787981) (lf 62129856700463) (lf 3473789))) (node (node (node (lf 4765048839) (lf 14362001443) (lf 4765048839) (lf 4765048839)) (lf 132503030800529) (lf 120960574849172) (lf 1720444884026638398)) (node (node (lf 12147925139) (lf 13423370312) (lf 12147925139) (lf 12147925139)) (lf 68723570810909) (lf 105784551419033653416149022) (lf 3326251)) (node (node (lf 1335331) (lf 138553766936676) (lf 1335331) (lf 1335331)) (lf 47834057990151) (lf 132506789388457) (lf 3342687)) (node (lf 8560118009301034123428) (lf 5436465223) (lf 9372022478413690945710) (lf 100065222246416))) (node (node (node (lf 9740205138888510980100) (lf 17046683683) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 11363464594523139899412) (lf 14967087323) (lf 141304358904033)) (node (node (lf 47832447049751) (lf 2031683) (lf 47832447049751) (lf 47832447049751)) (lf 8523341855) (lf 1585320401457348688) (lf 3375425)) (node (node (lf 99517413531813) (lf 16644964464) (lf 99517413531813) (lf 99517413531813)) (lf 8486466157489704943750) (lf 909419) (lf 3424615)) (node (lf 1053944579064430754) (lf 16040845519) (lf 9445818464107210014928) (lf 98966515908636)))) (node (node (node (node (lf 1204359) (lf 12214255646) (lf 1204359) (lf 1204359)) (lf 7449600047) (lf 123709085556937) (lf 1876181)) (node (node (lf 112710479093893) (lf 13087703092) (lf 112710479093893) (lf 112710479093893)) (lf 104465886920854) (lf 139103322218715) (lf 3547567)) (node (node (lf 12349259912) (lf 126458065109076) (lf 12349259912) (lf 12349259912)) (lf 1613893) (lf 1603336999258325028) (lf 3260747)) (node (lf 127005338443943) (lf 745549) (lf 132507057627309) (lf 3424627))) (node (node (node (lf 10000375941) (lf 11275624488) (lf 10000375941) (lf 10000375941)) (lf 26941055115281) (lf 5839151123) (lf 1711436586065690716)) (node (node (lf 10403094675) (lf 116560447045686) (lf 10403094675) (lf 10403094675)) (lf 12819325083) (lf 53332690001999) (lf 3309863)) (node (node (lf 990895282651873428) (lf 126458870415456) (lf 990895282651873428) (lf 990895282651873428)) (lf 8412670172896167502018) (lf 127558852591782) (lf 3424599)) (node (lf 1333091880732508168) (lf 7315628109) (lf 110620845065368920025317422) (lf 3383707))) (node (node (node (lf 13355786375) (lf 15301640227) (lf 13355786375) (lf 13355786375)) (lf 3691421747) (lf 1540278906820018198) (lf 141304358756543)) (node (node (lf 14295474325) (lf 14362894422) (lf 14295474325) (lf 14295474325)) (lf 103915996946589) (lf 123710025162959) (lf 3424565)) (node (node (lf 811043) (lf 131956831289446) (lf 811043) (lf 811043)) (lf 118211393167559) (lf 136905372803273) (lf 3514795)) (node (lf 385069) (lf 7449731143) (lf 1657386792662171728) (lf 117657408552976))) (node (node (node (lf 11342520455) (lf 11274838056) (lf 11342520455) (lf 11342520455)) (lf 1499191) (lf 1810525) (lf 141303956250849)) (node (node (lf 12282159251) (lf 17046683715) (lf 12282159251) (lf 12282159251)) (lf 69823216672815) (lf 141302345474257) (lf 3522881)) (node (node (lf 125905424130181) (lf 17047683198) (lf 125905424130181) (lf 125905424130181)) (lf 44535120453641) (lf 1958123) (lf 3178861)) (node (lf 7315267629) (lf 1712209) (lf 9445818464106941382832) (lf 109961632350236)))) (node (node (node (node (lf 1597587) (lf 14227767326) (lf 1597587) (lf 1597587)) (lf 16040468655) (lf 123709085556881) (lf 16712016057)) (node (node (lf 113809185431687) (lf 123157382692916) (lf 113809185431687) (lf 113809185431687)) (lf 136901614297257) (lf 139103322218709) (lf 3326217)) (node (node (lf 102814874558611) (lf 138552693194836) (lf 102814874558611) (lf 102814874558611)) (lf 46734143692805) (lf 1062977070777794724) (lf 3178833)) (node (lf 127005875364007) (lf 1794253) (lf 9298240007368015970476) (lf 3449251))) (node (node (node (lf 13221798021) (lf 12215148598) (lf 13221798021) (lf 13221798021)) (lf 62125695639569) (lf 51132995624981) (lf 1711436585126035516)) (node (node (lf 29139004465171) (lf 126456051843126) (lf 29139004465171) (lf 29139004465171)) (lf 8389107771) (lf 69825498701855) (lf 3424553)) (node (node (lf 2080612369) (lf 16644833376) (lf 2080612369) (lf 2080612369)) (lf 8412670172895966150788) (lf 128108608659625) (lf 3391835)) (node (lf 128104447402149) (lf 14027432077) (lf 132507192058063) (lf 3506559))) (node (node (node (lf 13355901063) (lf 1335403) (lf 13355901063) (lf 13355901063)) (lf 3691405331) (lf 14899929286) (lf 140754602934462)) (node (node (lf 99516339626117) (lf 15302418532) (lf 99516339626117) (lf 99516339626117)) (lf 4228341815) (lf 140202699579599) (lf 3359031)) (node (node (lf 29140078370853) (lf 16107044971) (lf 29140078370853) (lf 29140078370853)) (lf 127007083520135) (lf 9150666052579048063176) (lf 3375461)) (node (lf 1417379) (lf 100949364644900102929432590) (lf 132507192107241) (lf 15771762704))) (node (node (node (lf 110510650499205) (lf 117659019165736) (lf 110510650499205) (lf 110510650499205)) (lf 1396149973036711958) (lf 51133398294557) (lf 3187075)) (node (node (lf 14429905047) (lf 123158724870216) (lf 14429905047) (lf 14429905047)) (lf 105015844192430) (lf 1153045214564942032) (lf 3293509)) (node (lf 1368103) (lf 1477224663142154248) (lf 62129722662957) (lf 3244399)) (node (lf 12685025453) (lf 53331750395977) (lf 1007667) (lf 125354795368476)))) (node (node (node (node (lf 4630585349) (lf 15435874334) (lf 4630585349) (lf 4630585349)) (lf 16040583343) (lf 132505178546321) (lf 8389615707)) (node (node (lf 936828446616682632) (lf 15772057652) (lf 936828446616682632) (lf 936828446616682632)) (lf 16711622837) (lf 139103322218653) (lf 3277079)) (node (node (lf 119859250946194) (lf 126458199326806) (lf 119859250946194) (lf 119859250946194)) (lf 97926090784102505085681668) (lf 1612345298024710182) (lf 3375445)) (node (lf 8486285992611741450374) (lf 1794243) (lf 62129856897103) (lf 3375485))) (node (node (node (lf 2617319431) (lf 13422362659) (lf 2617319431) (lf 2617319431)) (lf 132503030849681) (lf 1531270608053633044) (lf 2089087)) (node (node (lf 46732801122309) (lf 16644489270) (lf 46732801122309) (lf 46732801122309)) (lf 8389107765) (lf 69825364418639) (lf 3162411)) (node (node (lf 237585) (lf 15301697636) (lf 237585) (lf 237585)) (lf 56630687899719) (lf 136904835915977) (lf 3293533)) (node (lf 128104447402121) (lf 14832738445) (lf 140203773452495) (lf 9663963152))) (node (node (node (lf 40134925950983) (lf 2031651) (lf 40134925950983) (lf 40134925950983)) (lf 33538661720085) (lf 1794139) (lf 141304359002353)) (node (node (lf 47830836371475) (lf 1597547) (lf 47830836371475) (lf 47830836371475)) (lf 4228309023) (lf 1144036915530088654) (lf 3506487)) (node (node (lf 55528088969221) (lf 16912449643) (lf 55528088969221) (lf 55528088969221)) (lf 8486466157489772093634) (lf 9150666052579047833768) (lf 3506533)) (node (lf 1532079) (lf 14027448463) (lf 141303419363505) (lf 139647641436176))) (node (node (node (lf 11342585993) (lf 11275165736) (lf 11342585993) (lf 11342585993)) (lf 105015777091751) (lf 53332555767837) (lf 3260675)) (node (node (lf 10134659209) (lf 15772221512) (lf 10134659209) (lf 10134659209)) (lf 175926021685296) (lf 106993846205060452603936802) (lf 3408201)) (node (lf 56628540153895) (lf 128106595147913) (lf 68726792429613) (lf 3408241)) (node (lf 11611185293) (lf 53331750363153) (lf 1666398938913718322) (lf 131951865233436))))) (node (node (node (node (node (lf 1204357) (lf 1335326) (lf 1204357) (lf 1204357)) (lf 4228259887) (lf 114912858284177) (lf 2072805)) (node (node (lf 95118293082253) (lf 139649252048936) (lf 95118293082253) (lf 95118293082253)) (lf 104465954168998) (lf 68725718491165) (lf 3449251)) (node (node (lf 10067542152) (lf 117661971955796) (lf 10067542152) (lf 10067542152)) (lf 811075) (lf 59930162274341) (lf 3162443)) (node (lf 88859811084653856798556166) (lf 1044949476249747592) (lf 132507057823917) (lf 3539313))) (node (node (node (lf 10000343173) (lf 16912449566) (lf 10000343173) (lf 10000343173)) (lf 62125695688745) (lf 6107603027) (lf 114248139091603012690067514)) (node (node (lf 1543675923) (lf 12214362166) (lf 1543675923) (lf 1543675923)) (lf 94905178124558541550665754) (lf 1826911) (lf 3309861)) (node (node (lf 121506572181645) (lf 138552827412566) (lf 121506572181645) (lf 121506572181645)) (lf 112713432342661) (lf 130857454854342) (lf 3539285)) (node (lf 10920688686960707141640) (lf 7315529805) (lf 69826438291535) (lf 3506557))) (node (node (node (lf 9597689991) (lf 14362632278) (lf 9597689991) (lf 9597689991)) (lf 797232803100295312) (lf 1761367) (lf 14093884496544365527102)) (node (node (lf 14295408787) (lf 14227767363) (lf 14295408787) (lf 14295408787)) (lf 68723570745373) (lf 105785658228184424664121374) (lf 3522863)) (node (node (lf 303139) (lf 139653278580836) (lf 303139) (lf 303139)) (lf 56630151012359) (lf 136904835899593) (lf 3375457)) (node (lf 8560118005452542083208) (lf 6376005711) (lf 1974385) (lf 9664225296))) (node (node (node (lf 9731907719) (lf 17046986878) (lf 9731907719) (lf 9731907719)) (lf 1387141674136010772) (lf 14832853147) (lf 141304224751857)) (node (node (lf 47832446984199) (lf 2031811) (lf 47832446984199) (lf 47832446984199)) (lf 34638576148511) (lf 123710025212113) (lf 3408193)) (node (node (lf 95119098552453) (lf 138554572243056) (lf 95119098552453) (lf 95119098552453)) (lf 1646665) (lf 876643) (lf 3457383)) (node (lf 1417261) (lf 14966972559) (lf 9445818464107210014896) (lf 100066027552796)))) (node (node (node (node (lf 1335431) (lf 548894) (lf 1335431) (lf 1335431)) (lf 91277957943850287122137102) (lf 132505178579145) (lf 1876149)) (node (node (lf 112711552966797) (lf 109963242962996) (lf 112711552966797) (lf 112711552966797)) (lf 101717107974313) (lf 123709890977949) (lf 3383707)) (node (node (lf 12349243528) (lf 15772319828) (lf 12349243528) (lf 12349243528)) (lf 46734412161093) (lf 13134568224772871192612) (lf 3293515)) (node (lf 100616656707719) (lf 12175328519692063703106) (lf 139104127590605) (lf 3506547))) (node (node (node (lf 13221601413) (lf 12080021539) (lf 13221601413) (lf 13221601413)) (lf 7583703085) (lf 6107586579) (lf 1711436586065690684)) (node (node (lf 10403111059) (lf 117659958689846) (lf 10403111059) (lf 10403111059)) (lf 104466222637210) (lf 69825498701911) (lf 3326247)) (node (node (lf 990895282651873420) (lf 15033262176) (lf 990895282651873420) (lf 990895282651873420)) (lf 7822338331541218279556) (lf 130857387475110) (lf 3473751)) (node (lf 1333091880732491784) (lf 14027432133) (lf 110621361578709332567638062) (lf 3408255))) (node (node (node (lf 10134610055) (lf 15302156388) (lf 10134610055) (lf 10134610055)) (lf 3959857203) (lf 1540282755446259734) (lf 140203773386943)) (node (node (lf 12147925125) (lf 15033172035) (lf 12147925125) (lf 12147925125)) (lf 139100905906333) (lf 140202833862871) (lf 3473717)) (node (node (lf 1351843) (lf 16644882534) (lf 1351843) (lf 1351843)) (lf 127007486189767) (lf 136905372803241) (lf 3228003)) (node (lf 483373) (lf 5302181903) (lf 1657386792662171696) (lf 123154966773776))) (node (node (node (lf 13490004103) (lf 13087604776) (lf 13490004103) (lf 13490004103)) (lf 34638307680279) (lf 53332555817045) (lf 1157564759124410608)) (node (node (lf 14429642899) (lf 17047249022) (lf 14429642899) (lf 14429642899)) (lf 69823216672799) (lf 1153045214564942032) (lf 3547567)) (node (node (lf 125905692565637) (lf 139654889193596) (lf 125905692565637) (lf 125905692565637)) (lf 1477224663142154308) (lf 1941613) (lf 3309933)) (node (lf 7315234853) (lf 53331750412361) (lf 9445818463007429755056) (lf 116558702215196)))) (node (node (node (node (lf 873787397950718084) (lf 14362001438) (lf 873787397950718084) (lf 873787397950718084)) (lf 12819226791) (lf 132505178579089) (lf 141303956185273)) (node (node (lf 113261375774854) (lf 125356405981236) (lf 113261375774854) (lf 113261375774854)) (lf 16711622839) (lf 123709890928797) (lf 3178773)) (node (node (lf 120407060603027) (lf 139652204838996) (lf 120407060603027) (lf 120407060603027)) (lf 55530236715013) (lf 1892455) (lf 3211601)) (node (lf 127005875298439) (lf 1695939) (lf 9298226494919463764140) (lf 3187075))) (node (node (node (lf 7231862348606289805445) (lf 1597475) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7583703057) (lf 51132995510293) (lf 16980484317)) (node (node (lf 46732801122323) (lf 12214689846) (lf 46732801122323) (lf 46732801122323)) (lf 68723570860085) (lf 69825364451415) (lf 3457321)) (node (node (lf 253981) (lf 138553498501216) (lf 253981) (lf 253981)) (lf 1630279) (lf 136905372803303) (lf 3440987)) (node (lf 101716705222823) (lf 14832738501) (lf 132507192058031) (lf 3539327))) (node (node (node (lf 13356032135) (lf 1925283) (lf 13356032135) (lf 13356032135)) (lf 1482805) (lf 122060220711062) (lf 1153061708313116862)) (node (node (lf 7822230220957683957892) (lf 15435874371) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 4228341791) (lf 1144037465621479638) (lf 3408183)) (node (node (lf 55528357437477) (lf 16108052592) (lf 55528357437477) (lf 55528357437477)) (lf 127008023109831) (lf 9150666052579048063144) (lf 3391845)) (node (lf 1532077) (lf 14027448519) (lf 132507192107217) (lf 131951059927056))) (node (node (node (lf 11342520453) (lf 123156577386536) (lf 11342520453) (lf 11342520453)) (lf 1396146124410372118) (lf 68725718605853) (lf 3195139)) (node (node (lf 118209782145171) (lf 125357748158536) (lf 118209782145171) (lf 118209782145171)) (lf 139650796044462) (lf 140752589668560) (lf 3211591)) (node (lf 30239724216359) (lf 1477224663142137864) (lf 68727060930637) (lf 3285391)) (node (lf 11879686285) (lf 62127843418185) (lf 811091) (lf 126454307012636)))) (node (node (node (node (lf 2483200005) (lf 876574) (lf 2483200005) (lf 2483200005)) (lf 16040452239) (lf 132506252353681) (lf 8389615675)) (node (node (lf 936845489248256140) (lf 131953475846196) (lf 936845489248256140) (lf 936845489248256140)) (lf 16711622825) (lf 121510330736797) (lf 3195163)) (node (node (lf 1286173) (lf 14362173526) (lf 1286173) (lf 1286173)) (lf 97926681079912863791333380) (lf 1612349146650951718) (lf 3391829)) (node (lf 8486322024707295297670) (lf 1053962173398220994) (lf 62129856897071) (lf 3391869))) (node (node (node (lf 4764803079) (lf 13423108168) (lf 4764803079) (lf 4764803079)) (lf 97318390276241) (lf 12544200348022960848916) (lf 1720444884832075870)) (node (node (lf 10182836931262867980292) (lf 138550679928886) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 8389107757) (lf 52232641437727) (lf 3195179)) (node (node (lf 794653) (lf 15772450916) (lf 794653) (lf 794653)) (lf 47833655336967) (lf 136904835915945) (lf 3211615)) (node (lf 128105521225897) (lf 15906480269) (lf 140203773452463) (lf 10939924496))) (node (node (node (lf 40134925950981) (lf 2031779) (lf 40134925950981) (lf 40134925950981)) (lf 1387141674136125476) (lf 6376104027) (lf 141304359002337)) (node (node (lf 47832446984211) (lf 1925315) (lf 47832446984211) (lf 47832446984211)) (lf 8523341879) (lf 1843297) (lf 3522871)) (node (node (lf 55528894341157) (lf 16913358972) (lf 55528894341157) (lf 55528894341157)) (lf 7896134315035445444742) (lf 9150666052578913616040) (lf 3539301)) (node (lf 1925295) (lf 14966972615) (lf 132507191877809) (lf 10469228572))) (node (node (node (lf 13490069641) (lf 15771959336) (lf 13490069641) (lf 13490069641)) (lf 105015777091735) (lf 68725987057741) (lf 3293443)) (node (node (lf 12416376981) (lf 131954818023496) (lf 12416376981) (lf 12416376981)) (lf 1597507) (lf 1876069) (lf 3424585)) (node (lf 56627600613383) (lf 128107132035209) (lf 110016382146554406048989228) (lf 3441009)) (node (lf 15906349229) (lf 62127843385361) (lf 2072825) (lf 16644276252))))) (node (node (node (node (node (lf 1335429) (lf 11274616862) (lf 1335429) (lf 1335429)) (lf 7449485359) (lf 132506252353743) (lf 2072789)) (node (node (lf 112710479126669) (lf 100067638165556) (lf 112710479126669) (lf 112710479126669)) (lf 104465954168982) (lf 105181121531399715726917660) (lf 3482023)) (node (node (lf 12349259924) (lf 123159530176596) (lf 12349259924) (lf 12349259924)) (lf 1614019) (lf 1603340847750594628) (lf 3195211)) (node (lf 88859811120685952352403462) (lf 1044949476249731208) (lf 139104396091597) (lf 3359091))) (node (node (node (lf 11074084997) (lf 17046683678) (lf 11074084997) (lf 11074084997)) (lf 7583703087) (lf 5704933395) (lf 2072701)) (node (node (lf 1812111379) (lf 13087719478) (lf 1812111379) (lf 1812111379)) (lf 12819341499) (lf 53332690034775) (lf 3211559)) (node (node (lf 846763051944411276) (lf 139652339056726) (lf 846763051944411276) (lf 846763051944411276)) (lf 117111478853765) (lf 130857454854310) (lf 3359063)) (node (lf 1333091880732508196) (lf 6241755205) (lf 69826438291503) (lf 3539325))) (node (node (node (lf 10134560903) (lf 15033172003) (lf 10134560903) (lf 10134560903)) (lf 1080961229026328744) (lf 1540282755446358086) (lf 141304358887647)) (node (node (lf 10537312389) (lf 14228676692) (lf 10537312389) (lf 10537312389)) (lf 103916399665309) (lf 123710025195735) (lf 3375413)) (node (node (lf 319523) (lf 15435915366) (lf 319523) (lf 319523)) (lf 56630687883271) (lf 136904835899561) (lf 3408225)) (node (lf 8560118009301034123400) (lf 7449747535) (lf 62129856946257) (lf 13087408144))) (node (node (node (lf 92918464454791) (lf 98967321215016) (lf 92918464454791) (lf 92918464454791)) (lf 12416622757) (lf 14967070875) (lf 141304224751841)) (node (node (lf 10256632915856606773254) (lf 16912449603) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 69823216705591) (lf 141302345490653) (lf 3440961)) (node (node (lf 125905692598437) (lf 139654083887216) (lf 125905692598437) (lf 125905692598437)) (lf 44535120453701) (lf 1007723) (lf 3506535)) (node (lf 3288703013) (lf 16040714383) (lf 8892402629997261095088) (lf 10469531676)))) (node (node (node (node (lf 1597575) (lf 1597470) (lf 1597575) (lf 1597575)) (lf 11879702695) (lf 114912724066449) (lf 1745077)) (node (node (lf 918828892453707908) (lf 116560312827956) (lf 918828892453707908) (lf 918828892453707908)) (lf 12416639157) (lf 139103053766813) (lf 3178761)) (node (node (lf 1269787) (lf 131955623329876) (lf 1269787) (lf 1269787)) (lf 55530505183301) (lf 1603340847750348836) (lf 3342667)) (node (lf 127005875314855) (lf 1695949) (lf 130307497500845) (lf 3539315))) (node (node (node (lf 11074183301) (lf 12080930868) (lf 11074183301) (lf 11074183301)) (lf 3288670225) (lf 1744981) (lf 1711436586065559612)) (node (node (lf 84672462880915) (lf 123157516910646) (lf 84672462880915) (lf 84672462880915)) (lf 1548349) (lf 53332690001951) (lf 3375401)) (node (node (lf 990895282651824268) (lf 15772418144) (lf 990895282651824268) (lf 990895282651824268)) (lf 8412634141899923931268) (lf 132506789404901) (lf 3490135)) (node (lf 97318121824421) (lf 14832771277) (lf 110621361574202983892762670) (lf 3441023))) (node (node (node (lf 13355835527) (lf 15435874339) (lf 13355835527) (lf 13355835527)) (lf 3557187603) (lf 12617996332616565440534) (lf 140754603065566)) (node (node (lf 14295408773) (lf 15033983072) (lf 14295408773) (lf 14295408773)) (lf 1135011022429913260) (lf 140202833862863) (lf 3506485)) (node (node (lf 1368227) (lf 138553901154406) (lf 1368227) (lf 1368227)) (lf 127008023060679) (lf 132506789159081) (lf 3309923)) (node (lf 10994736881380318609442) (lf 7449862223) (lf 1657386792661942320) (lf 125353990062096))) (node (node (node (lf 110512261111943) (lf 109962437656616) (lf 110512261111943) (lf 110512261111943)) (lf 34638307581975) (lf 68725987057755) (lf 1157564759124345056)) (node (node (lf 12282159239) (lf 116561655005256) (lf 12282159239) (lf 12282159239)) (lf 140200551866551) (lf 123709958095056) (lf 3178821)) (node (lf 6641602578041397330052) (lf 12101424440460528091144) (lf 68727060930661) (lf 3342701)) (node (lf 7315365933) (lf 62127843434569) (lf 1007715) (lf 117658213859356)))) (node (node (node (node (lf 1089541) (lf 15033171998) (lf 1089541) (lf 1089541)) (lf 11745419407) (lf 132506252353737) (lf 140754200363192)) (node (node (lf 97316510998665) (lf 126455917625396) (lf 97316510998665) (lf 97316510998665)) (lf 12416622761) (lf 139103322218701) (lf 3227925)) (node (node (lf 120409073885339) (lf 123159664394326) (lf 120409073885339) (lf 120409073885339)) (lf 55531042086981) (lf 1612349146651181126) (lf 3244369)) (node (lf 6715398561535624495238) (lf 1794255) (lf 1957999) (lf 3219847))) (node (node (node (lf 1105927) (lf 1335363) (lf 1105927) (lf 1105927)) (lf 97318524493969) (lf 1531274456545771588) (lf 16980484285)) (node (node (lf 29139004465157) (lf 15772074038) (lf 29139004465157) (lf 29139004465157)) (lf 4094074925) (lf 52232909938719) (lf 3506473)) (node (node (lf 253969) (lf 139653010145376) (lf 253969) (lf 253969)) (lf 47834058006599) (lf 132506789404873) (lf 3490139)) (node (lf 97318121824393) (lf 13758931085) (lf 140203907735759) (lf 85771570872336))) (node (node (node (lf 7305658333200028598407) (lf 16107044899) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 33538661834773) (lf 14899929238) (lf 140203706269886)) (node (node (lf 1237015) (lf 15436636262) (lf 1237015) (lf 1237015)) (lf 8523341883) (lf 1144037465621479630) (lf 3424567)) (node (node (lf 29139809902597) (lf 2031723) (lf 29139809902597) (lf 29139809902597)) (lf 118211393151111) (lf 8855486620552901755048) (lf 3424613)) (node (lf 1925293) (lf 14966989007) (lf 132507192074449) (lf 16644177936))) (node (node (node (lf 13490004101) (lf 125355600674856) (lf 13490004101) (lf 13490004101)) (lf 1396149973036613654) (lf 53332555767885) (lf 3227907)) (node (node (lf 118209782145159) (lf 126457259802696) (lf 118209782145159) (lf 118209782145159)) (lf 4228358193) (lf 140752589652176) (lf 3342663)) (node (lf 56628003282983) (lf 114912455614661) (lf 68727060930605) (lf 3342703)) (node (lf 15906250925) (lf 62128917192781) (lf 811059) (lf 10469859356)))) (node (node (node (node (lf 4630683653) (lf 1925150) (lf 4630683653) (lf 4630683653)) (lf 1450033) (lf 8855446076609906966728) (lf 8523833435)) (node (node (lf 936845489248256136) (lf 16644472884) (lf 936845489248256136) (lf 936845489248256136)) (lf 1116994424628740264) (lf 139103053652125) (lf 3293467)) (node (node (lf 33537051025429) (lf 15772336214) (lf 33537051025429) (lf 33537051025429)) (lf 97926681115943859833552900) (lf 131407277777095) (lf 3424597)) (node (lf 1384489) (lf 1679437) (lf 69826572574799) (lf 3416479))) (node (node (node (lf 2617434119) (lf 14227767331) (lf 2617434119) (lf 2617434119)) (lf 132503030833321) (lf 1531274456545656852) (lf 1720444884832075838)) (node (node (lf 10182981046450943836164) (lf 139650191573046) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 8389107741) (lf 69825364418591) (lf 3244331)) (node (node (lf 794641) (lf 131956697071716) (lf 794641) (lf 794641)) (lf 56629748359175) (lf 128108608430249) (lf 3244383)) (node (lf 128104984289417) (lf 8707854109071898083468) (lf 8855513644349823500462) (lf 92368640737296))) (node (node (node (lf 40134926016521) (lf 16912449571) (lf 40134926016521) (lf 40134926016521)) (lf 1387141674136125460) (lf 8255168603) (lf 141304358969585)) (node (node (lf 30238650327047) (lf 16107044931) (lf 30238650327047) (lf 30238650327047)) (lf 4228243487) (lf 6510338141) (lf 3391803)) (node (node (lf 55528894275589) (lf 17046683755) (lf 55528894275589) (lf 55528894275589)) (lf 8486430125394151096454) (lf 1925227) (lf 3359079)) (node (lf 1532067) (lf 16040714439) (lf 132507057856721) (lf 10940022812))) (node (node (node (lf 13490266249) (lf 131952670539816) (lf 13490266249) (lf 13490266249)) (lf 101717107859607) (lf 68725718556749) (lf 3326211)) (node (node (lf 12416376969) (lf 16644636744) (lf 12416376969) (lf 12416376969)) (lf 565315) (lf 59930162520133) (lf 3457353)) (node (lf 56628540203047) (lf 1044949476249747652) (lf 110016824881924623630434348) (lf 3457393)) (node (lf 15906218125) (lf 101553901283135817486237712) (lf 2040037) (lf 138548935098396))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x111a312c5670c49 0x12ac223496f8676 0x5a413449718682 0x186432040d381a6) (w 0x11224bac2ed12e7 0x7ec09349778846 0x17c421b41f983f2 0x1e8439081fb8c56)) (q (w 0x1d5c3ac86850d0e 0x1a1e2b783110a1e 0x1d524bcc5f10c81 0x25f63bd897b8f3e) (w 0x1c9a4bfc4d308a5 0x260e37c89818f56 0x1e724c2c7ab0da5 0x26263a389878f3e))) (q (q (w 0x864145498b8c56 0xb340f182f10ca2 0x18fa4c6c6390592 0xaa408d498f8b32) (w 0x9ca4c8c129025e 0x1ebc36d86410be6 0x1cac39786850d12 0x26562fc84489327)) (q (w 0x38c4cbc24b04e5 0x266e21184389333 0x1e6c4cec7ab0f51 0x26863178641133f) (w 0x112a4d1c619097e 0x11224d2c42301c6 0x108c07184bf1326 0x132c1a58454934f)))) (q (q (q (w 0x26ae4c3877a9353 0x25a24d6c5cb0c56 0x145a4d7c6030c12 0x17f445049b189f2) (w 0x1c6a4dac89f1367 0x1b924dbc7270f56 0x1e5c38349b98f3e 0x26f620b84ec9377)) (q (w 0x10ea4dfc7ab0e89 0x1e1c2fd49c1936e 0xa6c44047878d1a 0x1e4c36549c3852e) (w 0x1d943c0872c938b 0x27264c286c6938f 0x142a4e5c5510c2d 0x272c40349cd8bea))) (q (q (w 0x1c724e7c8231022 0x274e3a389d18f3e 0x1b1a4dfc9bf0e4d 0x63c29549d58d1a) (w 0x27663a5874893af 0x9824edc9b90d91 0x11624eec6830d92 0x1e4c38f49df869e)) (q (w 0x278e2f8863c93c3 0xa7444f49e5888e 0x19024e1c9c310ce 0x1eac37149e785ba) (w 0x27ae20b838493d3 0x1e6a34ec7970d39 0x1a6407349ed8f56 0x27be4c286e28d33))))) (q (q (q (q (w 0x1fb24f8c54b0c2d 0x40a4f9c7e301a2 0xc8422149f58192 0x27e6369827093ef) (w 0x1de24fdc41709ed 0x27fe3af89fd8f56 0x24424d9c6031365 0x1d043864a018c0e)) (q (w 0x280e0e7838d0d82 0x281630485fd113d 0x2792503c18d0511 0x521e6c3cd07a2) (w 0x58c13443d186a2 0x73c34086c293cb 0x28261a884588d87 0x223a505c5f70a15))) (q (q (w 0x27ce4f980c90196 0x28361c183ad0709 0x52507c79f0d91 0x22ea472c85d11ca) (w 0x18e2508c291053a 0x1b3a509c49f0b0e 0x98450ac7230e96 0x92c50cc43b142f)) (q (w 0x1d643c087209437 0x287e285843b143b 0x1ea2177c2ef03c5 0x17e421e49e993d2) (w 0x1d2c3914a2184c6 0xf4618483d09447 0x28960a6814f0389 0x1d4c513c7ab0ebd)))) (q (q (q (w 0x28ae30f86409453 0x10ea516ca290a35 0x1b040e74a2f8bf2 0x28c623584f68d83) (w 0x13c24fec9fd0f51 0x27f431f4a3388ca 0x28de0c881c6946b 0xf7c2e14a398a7e)) (q (w 0x28ee0c782888b87 0xf7423183b50739 0x11a251ec4f509ee 0x25e42244a3f822a) (w 0x3c407680149483 0x201440780149487 0x205407880ed101f 0x53c1448832948b))) (q (q (w 0x3bc0758014948f 0x1e82524c8ed117e 0x292e12f89c5938a 0x18ba526c7930f41) (w 0x12744fb4a4f938a 0x1fbc09a8814893b 0x294e03e810494a3 0x4fc09c87cb148a)) (q (w 0x248432f892694ab 0x18643d0862e94af 0x194436589270d0a 0x92c10a82bb04ba) (w 0x21cc456819702b2 0x53c14e82950c22 0x17fc48c86031122 0x24142fe892508f2)))))) (q (q (q (q (q (w 0x15bc52b4a598c02 0x295e31786330c32 0x205252dc0590219 0x267c4f34a5d8272) (w 0x26143cd4a5f8c32 0xb74317827114c3 0xa6c4474a638c32 0xa5414d888694cb)) (q (w 0x29a614a88aa94cf 0x9c2535c4a513cd 0x30400a4a6d85ba 0x26e43ce4a6f818e) (w 0x29c615d8a629373 0x1b24539c79f0d61 0x8c412e81a714eb 0x2c40844a7782b2))) (q (q (w 0x29ee063810c94f3 0x1ace35987930dcd 0x1b74227868b0e61 0x29fe527825c94fb) (w 0x16ac1c689bb0ee1 0x2a0e3c9872a9503 0x2a1e2238a858f5e 0x1b5a544c7930df9)) (q (w 0x9c436bc7af0f26 0x1e4433b4a8b8c82 0x2a3e00086bf151b 0xe340008a8d0e11) (w 0x262e4c584e2951b 0x2a46341879d0c5d 0x9724c4c9890c5d 0x1e443844a938496)))) (q (q (q (w 0x2a5e2f78508952b 0x1bea54cc4ad088d 0x27e254dc71d0f3e 0x17dc13849f98d1a) (w 0x2a7e1258270953b 0xb2616482cd03c5 0x19fa550c1590a15 0x17e4138467f8d02)) (q (w 0x17d42834681886e 0x1c743aa84371547 0x26043cd47558d06 0x2a9e3a5872e954b) (w 0x5640d34aa98db6 0x18bc17c89729557 0x1a34342879b0f5e 0x108c22387270e56))) (q (q (w 0x1a1a17cc4790c32 0xb7454f4aad82b2 0x2ac616e8a8a955f 0x186425982ed1515) (w 0x2ad63cd862e9567 0x111a55bc2bb04bd 0x7dc2f14ab98846 0x7de2f185950bd6)) (q (w 0x2aee10781b5032d 0x6aa55ec1b5048d 0x1c0434486b70462 0x9d255fc3f906e6) (w 0x15dc3164ac19552 0x1c02562c2bb1587 0x2b2635b8ac78e96 0x18b2565c1ab06e6))))) (q (q (q (q (w 0xc4421b4acd8b92 0x2b464f087a0959f 0x1c8c31785f10871 0x1b3c34286890f42) (w 0x19dc00046cb8d96 0x1c7c21c46778cf2 0x1e842fc86798d0a 0x2b4e365862f04be)) (q (w 0x108c21c89b71531 0x29ce539871c95ab 0x165256bc3eb0bc5 0x2b662f285eb0762) (w 0x23f217cc4ad05f1 0x1a0256dc8f50ade 0x1a3434286d30e3e 0x2252340c79b0f42))) (q (q (w 0x1dda342c88d0622 0xc44454468d8d86 0xea4315471f9162 0x2b7e1fd87c095bb) (w 0x1b7235cc68b0d71 0x2a8443f46dd8d16 0x2b8e18888fc95c3 0x1b42572c3f906e5)) (q (w 0x2a3c0e74ae78d16 0x2ba6365825e951f 0x1afc0e74aeb8be6 0x2bb656884388d7f) (w 0xe32577c5ef0a0d 0xb1c0f147098e12 0x17c431742c78596 0x1a0c38e879d086e)))) (q (q (q (w 0x1dfe3c0877e8d07 0xdb2578c4a50cad 0x2bd61fc8af38622 0x2aaa57bc97b0df5) (w 0x25ec3584af98462 0x1744345878495f7 0x2724536468b8dd6 0x1bfe3c086fe95fb)) (q (w 0x190257fc083025d 0x11dc21b4b018be6 0x19cc33880009607 0x26cc0ac89428ce3) (w 0x1e0435a46738bfe 0x2c1e560844a960b 0x295c584c5ff1231 0xb6c13b4a578f3a))) (q (q (w 0x2aee0a78aba9617 0x1a32586c4231531 0x190410585ab05ae 0x4e44134b0f8c7a) (w 0x2c4e171880a9623 0x18b2344c6890f49 0x18441434b158576 0x2c662528456962f)) (q (w 0x21404e4b1b81ae 0x2c7e2f9862e963b 0x4d44044b2184be 0x2c962f9825e9647) (w 0x2c863d286cf1641 0x2b52593c7ab0df1 0x296a23dc0b908f6 0x2c40834a5b8162))))))) (q (q (q (q (q (q (w 0x1d2c3ad850e9653 0x2cb609c88249657 0x201a597c0710135 0x4e44084b318272) (w 0x2cd609c88209667 0x2ac259bc5fd1659 0xecc20f4ab18496 0x17c3e7809f0132)) (q (w 0x23d449f8abf00b2 0x2bd445443b389ba 0x1d2c36c8701155e 0x2be435a86b70f02) (w 0x17bc3a98ae0883f 0x12cc3698ab10f56 0x23f44108aaf0622 0xece1d9841f1172))) (q (q (w 0x1b4c20fc7ab0d5d 0x202a558caf90e03 0xbb44d34ae18272 0x2a7c16d882695eb) (w 0xb0c05c8ae89673 0x204c1258ab29677 0x2ace3008173122a 0x1b5459ec2db153d)) (q (w 0x298c5884b3f8f3e 0x92c55984790576 0x2ace5708b3702e6 0x19025a0c6cb04c5) (w 0x15bc3154b4385c6 0x3cc17c8814968b 0xaec5948ad2968f 0x204c5a384790c32)))) (q (q (q (w 0x18445598b110272 0x2ace59b83350c02 0x1a32538c24b14e1 0x82c2fd85ab0296) (w 0x171c15a8257078e 0x18f44b9856103de 0x1e34315862f09c6 0x1d2c3cd87450f5e)) (q (w 0x1cac39787ab0f26 0x108c5868ad50e4e 0x1a3625684790c32 0x26fc271472b902a) (w 0x1c8c3a58b2095ab 0x2d1e02c8102961b 0x1cf25a4ca83088d 0x2624ddc38d1376))) (q (q (w 0xa7455d8197042e 0x1f4041810d052a 0x1fbc0a788f114aa 0x295609f87cb027a) (w 0x2c225a5c083165d 0x29bc52a83f915e6 0x1e7c37d813d0fde 0x53c49082bb14ae)) (q (w 0x11e402a8309066a 0xaa615482ce94ab 0x274097812903e6 0x25c55e810c94af) (w 0x201a04bc65f041e 0x27c03d8819155a 0x295c04285ff012e 0x954313814f14de))))) (q (q (q (q (w 0x1ee409e84790fba 0xe5c1ea83e10942 0xc241b2835d071e 0x10bc31384dd00aa) (w 0x1fc0864097827e 0x1ee2556c29d14af 0x29bc0954abd827e 0x195c23184670fba)) (q (w 0xb3c04f840f073a 0x7741078217042a 0x1f40a781d103b6 0x43414a819694df) (w 0x10e25a6c14f155a 0x29bc5a680b1161a 0x154184834d00fa 0x11e412a86270a46))) (q (q (w 0x25c55e8811166e 0x197c09c8a550846 0x4f459b82bb1566 0x4e4559865f1042) (w 0x295606b844a812f 0x9e4537caa90895 0x25c3008812957b 0x4e440940978272)) (q (w 0x18b43c087a2961b 0x29dc57c85f30d6a 0x115a35ac56f0576 0x3cc5704b4d81e6) (w 0x85432b4b4f88ae 0x2d460a7829d032e 0x290c0cb80750219 0x2d4432b8457042a)))) (q (q (q (w 0x2d3c1258ae90162 0x11e415d814f169a 0x2c43088106969f 0x11e415d824b15d2) (w 0x20441fc882095d3 0x1c7a5a8c4e30272 0x17c421b85ff162e 0x1e7c3d2871d0c5e)) (q (w 0x2d443a487470e96 0x1294228864b15d2 0x1541848479169e 0x180458682bb0cbe) (w 0x148c5598097069e 0x4e44044097966e 0x25e04b86030e93 0x185a559c7a51689))) (q (q (w 0x53c0cb8ae9853a 0x2d3e04b852100aa 0x18f45a8c9fd0b99 0x2d562d0822516a7) (w 0x25c29082950c2d 0x2d6630c89e696af 0x1ad44874b5b895a 0x29942ff8ad91212)) (q (w 0x180431381730c2e 0x18aa532c60110e2 0x1a1416e856f0d02 0xecc443889d112a) (w 0x21a21d9c61908f2 0xd541d9886714e2 0x2b6417c8a59069e 0x5cc30b86030bfe)))))) (q (q (q (q (q (w 0x11e410b8627066a 0x83c0c5805514ca 0x2d5c5a781d103ba 0x2cdc2908523012e) (w 0x251435a89668767 0x180c2ff88a315b2 0x19441d988850c4e 0x77410782150316)) (q (w 0x25c5ab8b4f03a2 0x148c2908173166e 0x29dc56c8966812f 0x251415d824b03a2) (w 0x22fc0cb888512da 0x2aec2fe85ff1146 0x185c3018295053a 0xece0a7817312c2))) (q (q (w 0x185c14a829d032d 0x53c1d98651042a 0x272412f43b380aa 0x292e525862c8d03) (w 0x1b243cf86d51671 0xa4016809a8d93 0x148c29083b294b3 0x1b260b986c88767)) (q (w 0x290c4938423160d 0x434083807501ae 0x92c364825f0162 0x1ad4442818f117e) (w 0x18043088945122a 0x53c0b982bb0bfe 0x199c4b68309066a 0x25c49b866b12ce)))) (q (q (q (w 0x15b42e646c98766 0x1b2430188a29487 0x299656884368d93 0x24a2538c3110c66) (w 0x224c35a8abb8bfe 0x196449a81730c06 0x198404b865f1262 0x69a5a7c3b30d92)) (q (w 0xb6c40b4b578d72 0x2cee2418b3a96bb 0x2d7e3f88135102d 0x1d4a3cecb3f0f39) (w 0x141c3698b3f8f56 0x1e7431685ef153e 0x23cc40b831105b6 0x1b4e15d856f069e))) (q (q (w 0xcd40b980e3160d 0x245c40b84230496 0x63c45781730da6 0x18044838b4f10ea) (w 0x197c49885ff1252 0x198449a86031126 0x25c1d986c90cb2 0x1b2625f8b428767)) (q (w 0x984369c5f70a11 0x1e4c36887570f3b 0x1b463d387a10dda 0x120c4cd8ad10c5d) (w 0x17925a1c2c30172 0x17325a7c5eb0762 0x17bc3224a35946a 0x17d428b4b618a2e))))) (q (q (q (q (w 0x18f25b2c44b16c7 0x120c21c4b678b32 0x2dae59f87a896d3 0x15525b6c9fd0b9d) (w 0x2dbe1c08383082e 0xbd25b8c7930f5d 0x14aa5b9c1d103aa 0x2a6c1ba4b758a62)) (q (w 0x180c144888696ef 0x2936526875696f3 0x114a5bdc50f0c5a 0x131c2294b7d8996) (w 0x2e0607a845896ff 0x2e0e4bb89b70871 0x146431689ed0ebd 0x18ba4f6c4f90ade))) (q (q (w 0x2e162418aed95da 0x271c2254b878c32 0x1e7c3b04b898a3a 0x14c02a82889717) (w 0x2e3e0a88268971b 0xdc25c8c3df0b81 0x169c5014b9395ee 0x17d428d4b958b4a)) (q (w 0x17344ff8516972f 0x2e6e4c183709733 0x17345cec7930ef9 0x8540cd4b9f8ec6) (w 0x2e8e3bc85ce9743 0x42a5cfcb9f0a31 0x2e345d04ba58092 0x3cc22c8289050e)))) (q (q (q (w 0x18642cc89ec9743 0x266c4db844a93db 0x25d25d3c4230676 0x25f42e64ba9897e) (w 0x1d2c3b3851a9757 0x2882397c72f0bee 0x288605c82c30906 0x2af25d6c5ef0a2d)) (q (w 0x13da397c44b0e5e 0x18c255ec4970816 0x2ec621e8baf95a2 0x1d5a5d9c3170af2) (w 0x293428447578f26 0x2ed62bd81550c62 0x2ede47d854b12a9 0x1ea25dcca1d0a0d))) (q (q (w 0x2dc43b147a993aa 0xfac25284f493ab 0x1d963c0876496e3 0x146c38ecb8b0e39) (w 0x108c342843a9717 0x101c27a4bbb86ca 0x2efe0798a46977b 0x132c27a4ba19742)) (q (w 0x126427b4bc1880e 0x13c25e2c4111787 0x2f262638bc7891a 0x29ea20fc41f0ebd) (w 0x15bc3164bcb80ee 0x2f3e19a852c979b 0x25ca5e8c5970c9d 0x2dea5e9c4a505a2)))))))) (q (q (q (q (q (q (q (w 0x20925bdc3110ade 0x2f56492896d097e 0x18c2595cb2b0e45 0x2882318c50f149a) (w 0x10f2510c7210d9a 0x14841444bd7942a 0x2f66079852188b2 0x2f6e0b980d70511)) (q (w 0x41a3acc7810eb1 0x185a3c0c10b004a 0x2f7e3358bdd8a6a 0x174437ecb9d0df9) (w 0x2e7602f83fd06ea 0x25da5cbcb970895 0x2c45c74be1950a 0x242c211891a971f))) (q (q (w 0x1c9e59f872697c7 0xcec188844b0a16 0x2f845d44b3f89f2 0x14aa5f2c0e3097e) (w 0x26ac2e84be78096 0x19fc0004be98c56 0x2fae26384548cff 0xdd25f6c61917d1)) (q (w 0x6541444bef80be 0x1cbe19d872e97e3 0x2fce45c80e31041 0xbba4d1c2e31345) (w 0x120c31742ef85e2 0x15bc241863297eb 0x183430789411222 0x2fe627c851897ef)))) (q (q (q (w 0x3e25fdc4cd08ad 0xa0a5fec0050006 0x30060b98bff85a2 0x195a601c5990b99) (w 0x8bc3ea4c058b2e 0x120c4d14c078462 0x1bb43754c09857e 0x302e16882848dd7)) (q (w 0xa1a606c3fd0ba1 0x10740504c0f85de 0xcec27c851a9823 0x1b2454284489827) (w 0x18ba60ac619097e 0x8cc4b24c178c32 0x14dc1c24c198fb2 0x2c9c1b84c1b882e))) (q (q (w 0x1d7e60983110ebe 0x1d8a593c9d50c85 0x9ac5df47638f26 0x307605c8b68977f) (w 0x2d225c1c4231705 0x18ca5a4c7af097e 0x2dea344c7230d12 0x2cac21b47238c32)) (q (w 0x307e28f864e9657 0x1b2260dc3531835 0x2a543784c218c32 0x308e18e8a95871a) (w 0x22f2612c56f0aea 0x250a613c82501c6 0x25ca614c9010622 0x53c0cc4c2b897e))))) (q (q (q (q (w 0xd8e18483628333 0xd6a2dfc56b0b7d 0xc241af435b8612 0xd76184835c86bf) (w 0xcca195c3070655 0xc1c1964333860e 0xcbe183832e865b 0x65a198c3070661)) (q (w 0x53c0ce4197829e 0x66e0a7819a833b 0x17021b0c30906c1 0x15a42c845c18ad6) (w 0x164e2b485928b23 0x5ba2cac5690b29 0x5340b8416f829a 0x170e2b585c282e3))) (q (q (w 0x2e42339c5fd0ce5 0x19ac4f84b918ad6 0x16062b08580985b 0x15f22bfc5610afd) (w 0x51c0c1457d8ac2 0x61e0a381868307 0xc7a0c2c1470309 0xbfc18e431f85fe)) (q (w 0xd261808348863b 0xc6a2d6c5630b59 0x158c2d7431b85fe 0x16ae2b185aa8b5f) (w 0x58227dc56509f5 0x1bc51c4161828a 0x29264328a489473 0x28f2585c0e31615)))) (q (q (q (w 0x11fc5d94a3d860e 0xf3625d83cc9767 0x2fda5cec2331739 0x15846124bf78c06) (w 0x2e562b18b94984b 0x25d0c26b1741 0x19d4000467d8cfa 0x633d80008ceb)) (q (w 0x73a33dc6bb039d 0x1b1410641cf8d7a 0xa9636f82a4841b 0xe3235dc7050719) (w 0x1c2c1c646bd8e0e 0x1b7e386838c8d8b 0xf4a1c6c70f0719 0x1ccc23043d38e22))) (q (q (w 0x1c1e39b84608e0b 0x13ea230c73508c1 0x1d4427d470b8e9a 0x13ee3a784fa8e1b) (w 0x17ea387c7890bf5 0x1e3c2fd47118f16 0x17ee3c685fa8e67 0xf4a312c7990c49)) (q (w 0x1e7c15243d38f56 0x1c163cf8704854b 0x1c42387c79f0e1d 0x1d2c38347118f26) (w 0x836376820c8e0f 0x1aea33dc7950cf5 0x1e5c33a46bb8f2a 0x73e3cb81ce8ceb)))))) (q (q (q (q (q (w 0x1a5a35ec7970d79 0x1e4435146978f22 0x1aa63c886a88d47 0x1c2a376c7910de1) (w 0x1dd400046f18f22 0x1b163ba86c48003 0x1a8234fc7410d3d 0x1d0437946a18e82)) (q (w 0x1c2e3a0873a8de7 0x1b7a33ec7410cf9 0x1b8435646df8e82 0x1a4e37086928d5b) (w 0x52370c8dd0029 0xc1c00a4395872a 0x1cd641a8014860f 0x5239bc8db0029))) (q (q (w 0xc2400a42fd85fa 0xe461c880148613 0x521cdc39b0029 0x234c00a473b90da) (w 0x1d2e46180148e83 0x523a6c8c70029 0x23b400a474f91d2 0x1dd647080148ea3)) (q (w 0x523c4c8cb0029 0x235c00a478b914e 0x1e3e46780148f1b 0x523c8c88b0029) (w 0x1fa400a47938f8e 0x4e009839c802b 0xe723cac8390739 0x3c1ce40098012)))) (q (q (q (w 0xe7642a8794801f 0x1cd2370c8550dc1 0x214c39b41438286 0xbf641b82fc8e6b) (w 0x13ea386c14b0e19 0x52c37844fb8296 0x1cde415873a8de3 0x1d2a39dc84d0e81)) (q (w 0x21043a64741907a 0x1d36430874e8e97 0x1dd23a7c8650ea1 0x21143c4475190b2) (w 0x1e26419878a8eeb 0x1e3a3c5c8510f19 0x20bc3c8478d9092 0x1e463de87928f1f))) (q (q (w 0x26ba00ac7df0029 0xbfc612479397ee 0x1e5e0ac879c8f2b 0x9723ccc1590a1d) (w 0x306a3cec1591416 0xaec3ff479f80da 0x93454747ab8572 0x97c0ab87bd849e)) (q (w 0x25ec3ce47c784ca 0x4c472479d941e 0x1f7e4ac8009001e 0x1fa607780eb060d) (w 0x20d607780eb11c9 0x19cc480805f0359 0x1b4c12e48398bfa 0x1e9c3d08ae70eae))))) (q (q (q (q (w 0x1b4e0ac856f0c5a 0x215616d80e304e5 0x1ed4436c6dd04e5 0x1324267800e9117) (w 0x7140f88170914f 0x64429f8a391187 0x232e1768998918f 0x233e11a856f1819)) (q (w 0x234e20b854f0709 0x15840f583a91405 0x225a46bc5090a16 0xbca46dc88d0676) (w 0x237632786530436 0x1134215833d0ced 0x12dc36f48e18892 0x166444b48e9897a))) (q (q (w 0xc4448148ed913a 0x92c42a4a0b928a 0xe0a5fbc8b91473 0x3ac07787e90612) (w 0xaec15f87e2981b 0x309620384ec9837 0x1a044cc4c2f899e 0x30c616d86818496)) (q (w 0x30ce07780eb0e6d 0x1e3a61ac99312ed 0x149a61bc0ef01d6 0x1d642844c39831e) (w 0x1b4c12e85ef0d9a 0x1b4c2f9856f02b2 0x279a61dc2af0da7 0xfac0504c3d8c42)))) (q (q (q (w 0x3106377831a987f 0x261c28485ef0c55 0x10945464c4392f6 0x28bc12f4a8d884e) (w 0x2b4a517ca0f13a2 0x5f45474ad395d6 0x5ec28c4aeb82ee 0x28aa622c4f90b32)) (q (w 0xfdc1c64a2b8952 0x5ec5fc43f787e2 0x165c252864e988f 0x15842b185cc9893) (w 0x51c0a281a69897 0x1b7c3b68580989b 0x31461298272989f 0x10da27fc4ff0e1d))) (q (q (w 0x5ec28d4c5388da 0xdd262bc4f918ab 0x166428b43758dfa 0x17cc13846fd89f2) (w 0x316e0bc827498b3 0x2584004800f0e9d 0x20c03980a098bb 0xba6174864080e7)) (q (w 0x5140a585091095 0x239c2b7850698bf 0x318617f830511a2 0x15842b3862d12b5) (w 0x319630c8bcc98c7 0x310a633c9131212 0xcba621c56f08f2 0x18aa016c3b7005a))))))) (q (q (q (q (q (q (w 0x18743174c698ace 0x814103863e98d7 0xc0c17f843698db 0x1aec3b5857e98df) (w 0x1aec3894c718ac2 0xd3c229471387fe 0x31d60f5857e98e7 0x193a63bc65b0c9d)) (q (w 0x15942844c798b62 0x31a62b08c6898f7 0x146a63ec2b318d5 0x80c5fc4c7f8082) (w 0xf3c28b4207840e 0x31fe01f8c7e9903 0x143a641c4f90a0d 0x18f2642c3a70756))) (q (q (w 0x141a643c5670ac6 0xd3c2924c898756 0x323627c8c7e9917 0x18b263dc56118f5) (w 0xcc1834c8f95de 0x324e00e81a89923 0x24009800f0e75 0x32460a68c90992b)) (q (w 0x1d5264bc4a508a9 0xffa1d0c3a1074a 0xcd464b4c998e2e 0x326e3b985aa992f) (w 0x32762b085650a0d 0x193a64fc6210c7d 0x4c1844ca18b6e 0x1b7c3b6857c9947)))) (q (q (q (w 0x88411486c0994b 0x16d40c98526994f 0x2400787749953 0x1902655c91f0026) (w 0x6aa656c6e3133a 0xbbc32946b38d66 0x32c62128436995f 0x5ec2858afb0351)) (q (w 0x29342834cb389f2 0x311c1e5851a949b 0x1b0265ac17b09f2 0xcd422a4cb785d6) (w 0x100c20687de9973 0x32f617a82849977 0x55415e857b0c61 0x32fe36e87688c63))) (q (q (w 0x12a625884a90e11 0x1aba629c42518a5 0x4c62e49f993f2 0x1ed43214c5d92c2) (w 0x11e42b787549983 0x33164bd85069987 0x328e1a583511945 0x2554009800f0ea1)) (q (w 0x1b8c4c28272998f 0x283419983829993 0x149410c81969997 0xa41bf4ccd8a56) (w 0xccc1bf4ccf870a 0x334e10d85be99a3 0xe0266ac6530c9e 0x32fc13b4cd7808e))))) (q (q (q (q (w 0x2fe40d085cc99b3 0xe0266dc77f0a12 0x186431e4cdd8666 0x33862db81f699bf) (w 0x1a1a671c087025d 0xce46404ce588f2 0xc3c2bc85069903 0x33a663788c499cf)) (q (w 0x1db2675c2db04e5 0x33b62be831d0de6 0x33be16c817f04e1 0x208a678c18104e9) (w 0xf0c28b4cf3826a 0x1dc42d643c7878e 0x33d626884528b5b 0x18ec29283b30a4d))) (q (q (w 0x147c1ef835e99ef 0xf74228835c99f3 0x100427a4cfb80a6 0x166430c89ac99fb) (w 0x33fe38787ac935b 0x2d4e2cc861916a5 0x2f32680c5bf0ca1 0x34163d68d03930e)) (q (w 0xac1dd8125011d 0x23e04d809f03ea 0x28d2092c3dd06c5 0x4320fac56f0c32) (w 0x2e8251ac077019a 0x1dfc2e74d078a42 0x1d5c551843c9a13 0x342e31987a113c2)))) (q (q (q (w 0xdd61fe8375119d 0x2ec2686c56f191d 0x10f25d8c5ef0bea 0x33e43274d0f9446) (w 0x344e025835e9a23 0x345622b84590996 0x20268bc0710841 0x1074208800f0012)) (q (w 0x2f9e0248be69a33 0x42268dc0b90fc1 0x343268ec2890092 0x17c42244d0d8576) (w 0x15bc52686329a3f 0x2a443d64a4d8576 0x1c40864d218c32 0x1162692c0c71a47))) (q (q (w 0x197c30b4d2781e6 0x34ae1bd84589a53 0x116422b83dd06bd 0x166c19c85169a5b) (w 0x34c62cc86429a5f 0x432699c0e312ed 0x145a69ac107008e 0x34de19d896f1892)) (q (w 0xc7633886ef0639 0x25da69cc9ff0a39 0xc445954d3b9302 0x30406387369657) (w 0x149404b85269a7b 0x25bc4db8ace9a7f 0x31c03881029a83 0x3516028819a9a87)))))) (q (q (q (q (q (w 0x167c19b83cd07a5 0x145a1e6c99d1302 0x351e22683d3938e 0x16645b389fd0b95) (w 0x13e41888a1e9a93 0x26045138b649a97 0x353620b85ec96cb 0x186424182c31341)) (q (w 0x353e4ea863e9343 0x10fa6a8cbb90875 0x13e42844d538622 0x355e20b84f49aab) (w 0x35660a3814904e1 0x97a6adc61911cd 0x4e44064d5d8496 0x358615d86d29abf))) (q (q (w 0x239c36a86190e1d 0x1984333827311d6 0xb6c6af88cd09e2 0xc0c22b80d7101a) (w 0x92c2328467060a 0xa6c4444d63914a 0x20326b1cd631acb 0x19ac2104d67826a)) (q (w 0x2f2c27884ef00e2 0x359c3f380c7021a 0x11942338393072e 0x359c09c88cc9acf) (w 0x115c05682fd101a 0x29ea6b1cd6308ce 0x14f41af4d6780ea 0x11e46374d698aa2)))) (q (q (q (w 0x12fc4c9844e9ad7 0x12b416e89929adb 0x235462a886a9adf 0xfe446f85350a9a) (w 0xc1417f830106da 0x20326b8c7650dfe 0xc046b9c44b01c6 0x26046b94d758606)) (q (w 0x23146b9cd6b0e36 0xc042fe88e70c02 0x22946b188c90606 0xc0c1808d729aef) (w 0x23ac32c88e69ae7 0x2314180847b1ae6 0x343c590447b8c02 0x199c4738c1b0906))) (q (q (w 0xbfc181847b119a 0x180446288890fce 0x35dc27888cc88f7 0x334063847b1643) (w 0x232423284670162 0x2c8223dc8a51ac6 0x18fa590c46508ce 0x1e6c566c2fb159a)) (q (w 0x1c3c3c386e50f5a 0xc14181824b0576 0x4326b9c2dd0c32 0x345e51a84ef1a2e) (w 0x35e64068c090fcd 0x35cc444829b1a2d 0x199c47588df11ce 0x233268bc6610cd6))))) (q (q (q (q (w 0x2c8468b8d5f9abe 0x119c1c9839708f6 0x239a23dc8a508ca 0x199c51f88eb1af2) (w 0x11ec59082fd0cc2 0x233430088c51192 0x119c2328d631aee 0x2c862418c6e88f7)) (q (w 0x13ca637ca1504bd 0x238a68bc669083a 0xd34292447b88f6 0x2ad26bbc5bb1ac7) (w 0xc0c12582bb0f0e 0xfac2774ab5860a 0x35ee04589909af3 0x1f126bec05906e1))) (q (q (w 0x10042774d7f826e 0xc046b64d818996 0x112a6b6c0e30606 0x19526c1c3030602) (w 0xbf232ac5b7099e 0x101c6c2c0130012 0x2f5e5eb825e9b0f 0x2a826c4c0b904bd)) (q (w 0x4226c5c30505fe 0xc0462a4d8d80fe 0x10446c34d8f860a 0x33466678cd09b0f) (w 0x1d72436c86d0e61 0x8c0824b5796ae 0x238a6c8c0c7025e 0x102427a4d938bfa)))) (q (q (q (w 0x365e573875c9b2b 0xf7422c4d9984c2 0x35b44064d9b88ae 0x1e1c363825e9adb) (w 0x35b616e8d6c9b3b 0x40a6cfcb6b0a0d 0x2b3c4684da180f6 0xc0c05c8bd69b47)) (q (w 0x92c3c34bd785fe 0x361e46c8d869b4b 0x2d626d3c2ab0ca5 0x13ba6d4caa70f66) (w 0x2ad446f846b1b0e 0x266255ac6191ae6 0x232416d80e314fa 0xc0c18084cd101a))) (q (q (w 0x33fc5ac4dab894a 0x12946d588eb0c32 0x36ae12583050606 0x357c3308da711b9) (w 0x275428b4dad91c6 0xc042cc898f1b5f 0x180c4444db1860a 0x36b44758ab51b67)) (q (w 0x238c6c988e71abe 0x318223dc8a508f6 0xaec5e64ab58bfe 0x17fc30188d11112) (w 0x180c6d588889b5b 0x364c47388a508f6 0x1d4a23dc8e31abe 0x17fc63088891b4a))))))))) (q (q (q (q (q (q (q (q (w 0x364e18283030c06 0x13ba6d2c2dd0c7d 0x174431583eb08d6 0x25ec3ac877b0f46) (w 0x239c468856f18c2 0xc0c12585fa9b6b 0x145a6dbc619060a 0xc141808a2717a2)) (q (w 0x362c0ac8d9897a3 0x114c02984569b33 0x36ee233811a9b73 0x11526dec0590209) (w 0x36ac6af435786ae 0x42a6dfc6031112 0x36fc6dc4dc180d6 0x36c616e8db09b7f))) (q (q (w 0x36fc6e1c5fd11cd 0x11626dfc47b114a 0x371e2958dc580a2 0x16f41794dc986b2) (w 0x19846d3864f0ca6 0x13dc2098d7e9b4f 0x229c40681190932 0x198400588d908ce)) (q (w 0x172a6bfc47b1b4e 0x1a226d3c50712fa 0xaec6b584790ade 0x17fc44488c511a2) (w 0x357a344c6030c02 0x1a244734d7f9afe 0x356c6c946898bfa 0x26944064d5b8bfa)))) (q (q (q (w 0x239c6db8aa71b27 0x18042fe8889118a 0xc046bf88eb0c06 0x35fe6df88c9114a) (w 0x36de12582dd04e5 0xc041b68af718c1 0x18646d84dcb85fe 0x19ac47588e711be)) (q (w 0x3a6d8c6610cce 0x13dc23383d70822 0x26046c94dcd89e2 0xc042178ce90e36) (w 0x231424a81189b27 0x2c23584651b26 0xaac6804119919a 0xf5c08d84db03b6))) (q (q (w 0x13c427b8dcd08ce 0x23646d881190016 0x46646488d5119a 0x11ea232c6dd14d9) (w 0x35fc4528dbf0232 0x11ee0bd8a8a8233 0x1cc436e817b1615 0xc0418184af089e)) (q (w 0x28e44444d9381c6 0x364c43589cb0532 0x12bc22787310dba 0xc0c180880d01c6) (w 0x23544528dbf1192 0x35d26c9c1191afe 0x36c66c78767154e 0x1f1446f82430bd5))))) (q (q (q (q (w 0xfac1fd83f90b2e 0xbfc180836d0a2e 0x1bfc3b28d71060a 0x36c44358d750e5a) (w 0x36fc4648d931182 0x4646bf88d5114a 0x197c5ad88ea9ae3 0x23ac4738a99150a)) (q (w 0xc0c180865f0cca 0x35d434488de9aeb 0x35d606b810a8d13 0x232408c86891ae1) (w 0x138a08cc8a51b7e 0x35b4475468987d6 0x35c624d84f09adb 0x238a6bfc24b0e1d))) (q (q (w 0x119c51941198232 0x28ce20584ee88cf 0x33a6235849519d1 0x36126c3c00f1b0d) (w 0x23646c34d85801e 0x23646c24d87880e 0xd5e07883569b0b 0x7fc2c94d938996)) (q (w 0x36c626384688b27 0x3612637cc6f0875 0x11a26dfc4c70996 0xb0c5eb4dcd8992) (w 0xe126e7c7e717af 0x29f44654dd180fe 0x1dc1c048cb81c6 0x22241258bd694fb)))) (q (q (q (w 0x231447387e70c06 0x11ac24884970932 0x239c6b988de97af 0x1984333866b11d6) (w 0x180c44484f71ba7 0xaf45614bd797ae 0x22945eb88e29587 0x33a667484f697af)) (q (w 0x12946df8ab91191 0xc0437e88eb17a2 0x37564688a271302 0x366405c8ce90fcd) (w 0x375446a853d10d6 0x2344125875b1446 0x17fc44488c518c2 0x229430186010bfa))) (q (q (w 0x2f42674cbd711c6 0xc0437e88eb1b56 0x12346e74bd1944e 0x36146e68d9988d6) (w 0x1e1a6d5ccf70b76 0x23546d588eb0c32 0x239c468824b17a2 0x17f42ff8889118a)) (q (w 0xc0c67486030c02 0x238c08c88a5060a 0x17f455a4bd197ae 0x2f443a988e3156b) (w 0x8d41fe85ce97a3 0x36ae5508db299d3 0x129432282ed1019 0x1c443d78d9909da)))))) (q (q (q (q (q (w 0x16c46c288eb0c32 0x7dc12585970b66 0x17fc44488c511ce 0x14d430186010bfa) (w 0x1c46182830311b2 0x232e47588cb1019 0x129418183010992 0x361426788ca9b9f)) (q (w 0x129418183011b9e 0x13d46b28dbf1192 0x232e45288e317ae 0x363c3b0897b1b55) (w 0x15042a688d110d6 0x1c4446a88cb0c2e 0xc1417f8bd111be 0x1c465eb88e3114a))) (q (q (w 0x1c44465cdd31b65 0xbf2388c8a511c6 0x2dd46304bd1818a 0x6ac6c7817311aa) (w 0x1be435c897b144e 0x17c1b787030df6 0x237c46087c50466 0x361c200840907aa)) (q (w 0xfac17f83011b0a 0x92c6cc4bd78c4e 0x11a444488c51acb 0x22945eb86030c02) (w 0x2f5e38888e30232 0x5cc46a8b751b45 0x274451381ab1b1e 0x1c0c37d86f90d72)))) (q (q (q (w 0x1f14119805f06de 0x10241ea88df1182 0x23146c28d870802 0xc0423584930916) (w 0x13c41f582ff0606 0x239c3338711114a 0x35b25bac8e317ae 0xf5c4648d850992)) (q (w 0x1c444528b751b7e 0xa646e7888896eb 0x2f5e2a688de8533 0x23ac14c86171ab6) (w 0x36fc27484c91192 0x23146b288e68533 0x18042fe888908d2 0x238c08c88a50c06))) (q (q (w 0x229447187110532 0x23aa08ccb7510d6 0x237c4658d5b0c9e 0x36146c383d707b2) (w 0x1c4447188a50232 0x17f42a38dca8233 0xfac471829d0c2e 0x104446f840b1182)) (q (w 0x2ad214cc7110232 0x17c1b786fb12f6 0xbfc180829910d6 0x102c46083eb11c6) (w 0x104c3e2841111be 0x36d214cc7110232 0x239c30c82350bfe 0x198433384e911d6))))) (q (q (q (q (w 0x104c46f87c50532 0x238c38881190822 0xa6611885ce8233 0x972388c2bb0c65) (w 0x12bc40647c58576 0x232e3d28710914b 0x333255ac6dd1981 0x2dd629d834f1b8e)) (q (w 0x2825e8c0cf17a1 0x105620a8cc1810e 0x144a201c4030bd5 0x67c2ac4d5b82a2) (w 0x46608c8d5e8ab3 0x114a6afc06d0209 0x4045d04d6586be 0x35b607989df00fe))) (q (q (w 0x115a6c2c2d10515 0x63c68a4d879b7e 0x363e08c80f30512 0x111a6ccc417070d) (w 0x712452c981114a 0x36ae0b58da3831e 0x3bc6d9c06d0215 0x34760778d1c9b6b)) (q (w 0x10ea6dfc04b0215 0x35c0834dc79652 0x42a6e7c0b11b97 0x17fc4714dd380b2) (w 0x375e14a88e29bab 0x376625283eb09e5 0x376e47582f911cd 0x239c6308a1d1ad5)))) (q (q (q (w 0x35ac6e14a1d8bfa 0x370e38d8601118a 0x370a6eec2590e1d 0x22961818301114a) (w 0x17f430b865f1bb5 0x14d430088c50602 0x22944714dc391aa 0x377e6eb81189bb7)) (q (w 0x232408c80f3020e 0x36fc5e84de19bb6 0x46407984591bc2 0x2f466ed88c91bbe) (w 0x4646dfc0f3050d 0x1d1c34483869bc3 0x66c4e8855100fe 0x25c6b5847906be))) (q (q (w 0x239c25283dd171a 0x3cc2fe845708b2 0x238c6f082150232 0x23146ed88c91bbe) (w 0x377c08c80f30512 0x1a265e88ddb1192 0x1ad46b68d8f10d5 0x19ac46f81070216)) (q (w 0x239c6ea88d10c2e 0x222434488cd0bfa 0x3cc14481730c06 0x341a35ac119052a) (w 0x132c5c686b51ad2 0x233414a845708b2 0x1ad608c80f30d12 0x20364ce8c211019))))))) (q (q (q (q (q (q (w 0x2f4617f83030875 0x362c6308bd710d5 0x2ca45e84bd791a2 0x23025e8c119052a) (w 0x4345e5805906e2 0x10f2683c2ff0602 0xbfc18180b90906 0x1f9c0638d06887b)) (q (w 0x3bc07582fd087a 0x1d6c5638a2317a2 0xa542fe88e717ae 0x180c4448dd50232) (w 0x1e6a21ec601118a 0xaec30c8bcd101a 0x19ac33088df11d6 0x180c444843d0c2e))) (q (q (w 0x17f447386b51192 0x37544688119052a 0xe1a21ec689119a 0x10f4471468980fe) (w 0xa40188108887b 0xa9e15386388053 0x135a35ac04b1a4d 0x185c199864b0726)) (q (w 0xde41a585ff0c02 0xa45c0828708ae 0x238a1bcc29501e6 0x87c17d480d8c02) (w 0x17fc1984bd185a2 0x10f46b4c02917af 0x360c06b8d6b901a 0x1f9c0188d069adb)))) (q (q (q (w 0x239c6b58b210fd2 0x1cb44e886ff0bfa 0x46441b8d6d0e52 0x1f9e40688c5087a) (w 0x1f9c46480f31ad1 0x1f9e08c880d087a 0xa41bc8a0905f9 0xde621e811901e6)) (q (w 0x31843ad8a231b8d 0x30b446f8d870646 0xc0c07983790bfa 0x231421e811905fe) (w 0x13b21bcc7e7101a 0x1bf425288eb0cc2 0x1d4c4c08a27088e 0xccc63083b5075a))) (q (q (w 0x10f4181830111a2 0x260452a47e9901a 0x31843f487530052 0x17f461688df0bfe) (w 0x1f9c21e83030602 0x2322181c3791192 0xc0c4668379114a 0x370c33588cc8607)) (q (w 0x14ec30b83791192 0xde63f3830311aa 0x1e8c47586191b59 0x318446687590cc2) (w 0x239c1bc88df143a 0x235429d86170bfa 0x23143f385ff0606 0x1fc0854303901a))))) (q (q (q (q (w 0xc0e18188e286f3 0x193a21ec0310219 0x133c65047e7899a 0x203625284f28fd3) (w 0xc0e08c8dd70605 0x338208ac115015d 0x2296331838f080e 0x235606080c70e95)) (q (w 0x23ae24c80870251 0x9d416980a5151d 0x2a2a50ec27119de 0xb7430c8a6309be) (w 0x2c8610985c094ab 0x110601884410665 0x304c19d81a306e1 0xeac22e838c8347))) (q (q (w 0xb9c1758a0298c3 0x146c10481829943 0xa4c4e541838a2e 0x2d405d867e99c3) (w 0x35a623c86829a0f 0x3a6b5c48b1b61 0x19426b6c4010816 0x246634d8385de)) (q (w 0x19fc6304cc792aa 0x18bc12f862d003a 0x1ef412f4d8784ba 0x362e07984548f7b) (w 0x5826c7c53313ad 0x19f435180e518b6 0x18ca6d6c6c10d7e 0xf9c2df41ed83da)))) (q (q (q (w 0x7b412e4db1843a 0x7b64c38a0f0582 0x370e0e881db059d 0x1f126e3c3c30691) (w 0x25da3e2c1450292 0x38c6eac6db154e 0x4e44014dd79332 0x2c146de81a49bb7)) (q (w 0x20c41188a6d0db2 0x51c14e82951052 0x36f608381450292 0x8c43dd807b1051) (w 0x36f44314ddf846a 0x211c335866110ae 0xbea6dec0b11bb6 0xb744c28de18dc6))) (q (q (w 0x378e0a4814714da 0x378c15d86031059 0x1eea6f1c66110c6 0x200c0a1813700e2) (w 0x11c6f1883101d6 0x1eee09c88468287 0x1eea0a1c8030286 0x50c3ddc85f0cce)) (q (w 0x376c42341439006 0x377c42b866b1bb7 0x1f143dd41438286 0xb6c13b86d5141e) (w 0x1eee0a382951062 0x200c3dd81430219 0xa6c08647bb81ae 0x36f40a187bb105a)))))) (q (q (q (q (q (w 0x108c59f41438162 0x2cfe1188c4c8f77 0x146a626c18f0509 0x36f60a581470676) (w 0x142a5eccbd91741 0x52c0a28ddf8622 0x379625284529bc7 0x11226f3c41d013d)) (q (w 0x16c432849e393c6 0x356416d88029bd3 0x2c9e59385189007 0xb746acc6d70c7d) (w 0x37b62528b669bd7 0x37be30c84ad0c79 0x216a6f8c4791335 0xf7c1ae4df38c06))) (q (q (w 0x1ac0814df58a4e 0x283c3e24df781de 0x215a6fccdf3105a 0x15344258c5f0ade) (w 0x1f144164c5f8a8e 0x16dc2014dfb9be6 0x2cfe59f88568807 0x37f641f860110b5)) (q (w 0x378a6ffc5b119ed 0x212c4278c131452 0x152c2a085351076 0x2b9c6fd4e01828e) (w 0x200c6fc86d49c07 0x5140a48b409007 0x36f25a0cdf3105a 0x1d4c41d884f144e)))) (q (q (q (w 0x213e62f85510a7a 0x215c4148a771095 0x185c700884f0bfe 0x20b415d8149028e) (w 0x216c14a8dfd1be6 0x2f32401c8031062 0x215c30c87870f36 0x524330866b10c6)) (q (w 0x50c5a041498296 0x108c0a4884708f2 0x216c6f9882d0576 0x212a0a1c8031bfa) (w 0x50e42d81430bfe 0x37cc41682bb0291 0xef40ff85908293 0x20ec6f1884a8b23))) (q (q (w 0x217c2fe885a9007 0x277436a41438286 0x27765738768909f 0x13da5a0c07f0209) (w 0x187c38743d787ae 0x36f629a8dfe98bf 0x20c26fcce030f4d 0x35c13e82d104ee)) (q (w 0x13345fd86170ca6 0x50e0a18843028e 0x1f1436389851bb6 0x17f442f8df3105a) (w 0x378c6cb8dfa828f 0x180441f854b1076 0x17f442f85ff1096 0x20c432f81469063))))) (q (q (q (q (w 0x378c4fd883a828f 0x305c2358479108e 0x1b3457387590f4e 0x212c300883f0f8a) (w 0x37cc41682bb0bfe 0x17f442f814710c6 0x11e46fc862e9063 0x1864418866b108e)) (q (w 0x217c15d814710c6 0x20b430085fd107e 0x1e9c31741479be6 0xcd41c148318c32) (w 0x2c140a38b3e9077 0x11e456948438d9a 0x5240a14b3f8576 0x10c430c884710c6))) (q (q (w 0x18cc286862d08f2 0x212c42f856f0576 0x52c0a285ff0bfa 0x180441f814710ae) (w 0x1b1c4c28df3105a 0x2b9c3d386cd0eb2 0x151c2a888028287 0x20a40a18601107e)) (q (w 0x50e36687591086 0x20b42fe87c510bd 0x50e42d81431be6 0x277a0a2c4cd09e1) (w 0xb44329414781da 0x52e20e84f48293 0xb2218c41109ed 0xb609784430c16)))) (q (q (q (w 0xa1a286c6b50721 0x13ea3e2c4570c96 0xc1437844fb860a 0xc16182870c8de3) (w 0x11021dec3bd0b25 0x196c6f44441876a 0x1c363318c2e8b27 0x37da401c56118c1)) (q (w 0x2c69648298522 0x20fe1cc88a4905b 0x313a421c003118d 0x101c68c48478ac2) (w 0xf3625d83cc9097 0x135626a839709b1 0xe82037c06f1085 0x105c42543a18746))) (q (q (w 0xf361f783cc8747 0x13661c180311995 0x210e23684770719 0x10ea425c4f91541) (w 0x1ca469b48579bba 0x1644097485b8ec2 0x133c32745918c72 0x31fc547485f8b76)) (q (w 0x97410282a3014a 0x2a7c13a81a704c2 0x92c36e86b915ce 0x972102c14302f6) (w 0x2b9c10281a703d2 0x7a60bd824b0d72 0x81c10589f9034d 0x19f2102cc4702f6)))))))) (q (q (q (q (q (q (q (w 0x9d400f8c7f014a 0x25ec4c282610a16 0x92c35886af141e 0x56427c826b0232) (w 0x982103c14302f6 0x92c57381e90032 0x1cca431c26b0232 0x19f418d861b084e)) (q (w 0xda41d485c918ea 0x142c28488d70036 0x69c01e88630eba 0x1bcc3b582070352) (w 0x9ac08c86c10cf6 0x13e40bd851b196a 0x158c0ac824b040a 0x1cca102c143188e))) (q (q (w 0x1cca103c623085a 0x1bb430e831b151a 0x50c1d4870918e2 0x19c42128c408637) (w 0xc6c31182070e66 0xea42e481eb040a 0x1d74285850906d2 0x32d4135811910c6)) (q (w 0xf40d38c470ac6 0x13e40bd851b0352 0x2e5437842078286 0x7bc10582a30d7e) (w 0x31a431589730c7a 0x261c38787050f66 0x29c4bb8729154e 0x9ac08c825301ba)))) (q (q (q (w 0x1afa053c1430846 0x18f40f7820b0546 0x1ecc634862b12e6 0x112c3948aa7130e) (w 0x1a5c338833d01ca 0x50c13581190d2a 0x7bc1518cb68637 0x1ecc634862b12e6)) (q (w 0x50c3948aa7130e 0x18ac0f786be86d3 0x1e1c3d6879b190e 0x9b415182eb0e1e) (w 0x47c383442d8286 0x31a412b838d017a 0x1eb43d989870e1e 0xcec182842d0c82))) (q (q (w 0x19fc1b48447066e 0x46407286770cfa 0x95e0a1831b04d6 0x1b7c230811f0221) (w 0x19ec3b5857d0b3e 0x18f40f782a305d6 0x1a7c634862b12e6 0x2a0c1b489870f66)) (q (w 0x95c4bb8729154e 0x108c1358119014e 0xc34189831117ca 0xc143c340a78286) (w 0xcec06e826d0cfe 0x111c2248973067a 0x9ac08c8981133a 0x29c21c411f8286))))) (q (q (q (q (w 0x47c3cd871b0c5e 0x29e21183110626 0x1ddc182856f0b55 0xbac0f785fb0d86) (w 0xcdc19d826d0546 0x18f4643862b0c5e 0x1e94223844912e6 0x1c6c5118981133a)) (q (w 0x50c21180a7086e 0xc445bb8436814f 0x50c18e411f8846 0x9b632e864e84af) (w 0x304a151ca1504c9 0x68c285431b8e3a 0x1c8451386ff0eb2 0x13e42118acf0e36))) (q (q (w 0x10ec6838842863b 0x142a1b4c143159e 0x2da2216c2611b2e 0x17cc2fc862f15a2) (w 0x17ee54e851888c3 0x13e4311c33b0a2d 0x1bce49e8c948d2f 0x712383c49b0b21)) (q (w 0x1d3a38ec06b031a 0x352452c0f101da 0x1312463c00b0006 0x112a39ec6bd0e7a) (w 0x32fc13a48d78676 0x94c13a49f99826 0x2b7421b4a8d81ba 0x2a3e4c389d108fe)))) (q (q (q (w 0x2f254ec2090b5d 0x2f60a186710d2a 0xdca56ec297020d 0x2dde19b8ab9078a) (w 0x41a617c0cd1a45 0x249a627c0ed0186 0x209a259c4b3095e 0x12ce2598815095a)) (q (w 0x2f32630c5bd0a51 0xa4451d4c75952e 0x92c15d8a54992b 0xf5e1eb84f094ab) (w 0x32d606e80e50179 0x32de20084cf09e5 0xb741258cc905f5 0x9c401f80e89993))) (q (q (w 0x12c22a40e984e6 0x2db4321404b808e 0xea42b98a0296db 0x34660a1850b0a12) (w 0x3372691c34f16fd 0x18f2034c00300d2 0xd22696c61f096a 0x12ec5014d378dee)) (q (w 0xbea6edc143096a 0x226f1c7a70dd6 0x2c3a6f4c4130812 0x50c5ca4b0f8286) (w 0x1f1e0a187c6972b 0x19c2575c14315d5 0x50c00046718286 0x19d60a186748003)))))) (q (q (q (q (q (w 0x19da33fc1430cfd 0x50c33e46778286 0x1b060a186c08cfb 0x1afa361c1430d85) (w 0x50c33d46bf8286 0x73e0a181ce8cf7 0x280a470c14311c1 0x50c6534a038286)) (q (w 0x28760a18a1c994f 0x1ef2650c1431941 0x50c6c347bd8286 0x341e0a18d069b0f) (w 0x24e20a1c1431b59 0x23926d6c53d0a8e 0x6126f9c0c1018e 0x1b026fbc67d0d56))) (q (q (w 0xcfc28d4df98cfa 0x16ac33b87729bf7 0x25bc54c83cb067a 0x37f607084488ee7) (w 0x149a6ffc0f31929 0x21ca700c18f0a66 0x702701c91902b2 0x341c1c64e0580f6)) (q (w 0x13e42cc8b269c0f 0x1a3e338868e9c13 0x382e0b0867d0d49 0x173a706c07b0215) (w 0x37044724e0f87f2 0x1e326e0cd67106a 0x24bc0098009001e 0x161c20685e29c23)))) (q (q (q (w 0x161e33f838c881b 0x384e1f6833706d9 0x169c1758d59153d 0x5641304e1582fe) (w 0x1c843ac884a9c2f 0x70a6a9cd530622 0x2cea013c1c7004e 0x4ba70ccb430be6)) (q (w 0x141a0fec1ff03fa 0x12c08241ff9726 0x74705404b81e2 0xc125c9c25d04be) (w 0x382e19d833d1a0e 0x14aa34cc6750d31 0x1c2270dc19106b2 0x362270ec4ab094e))) (q (q (w 0xc342c34e1f8572 0xc9c06784429c43 0x110c01283809c47 0x5640d64025864e) (w 0x6545c6852c9c4b 0x3cc1444e278ad6 0x186425680a69c53 0x42c054810c814f)) (q (w 0x213e42782729c57 0x161a716c17b153d 0x263a717c0dd01ca 0x16640fa4e318c32) (w 0x25cc25c8b949c67 0x36e46b244b98c7e 0x147665c851c9acb 0x185a65cc5771405))))) (q (q (q (q (w 0x7bc10245458a8a 0x92c716825d05ce 0x1abc5138985141e 0x564358897b0a12) (w 0x35141434e3589f2 0x2d5c2844d45850a 0x38de188831c96af 0x43271cce35034d)) (q (w 0xcec1b64e3b819e 0x34de33f8d369c7b 0x112271fc6d31135 0x1445d24e4181ba) (w 0x14dc29f8246974b 0x1b52721c1dd03ae 0x226c54f82bb1a06 0x24f430189550c32))) (q (q (w 0x10742f14d0392ba 0x15ac69f892f0cd6 0xb8c40f4e458ad2 0x3926079810a9c8f) (w 0x9141238e4512b1 0x32d2722c1dd03ae 0x207a65ac437003e 0x39364978e4b8272)) (q (w 0x41406380c10611 0x11cc24087089c9f 0x194205ec677017a 0x14d44ac448185e6) (w 0x7740eb82471c8a 0x394629e89589c8b 0x258261cc56b1871 0x15ac16882dd0cae)))) (q (q (q (w 0x17f42ff8d029ca7 0x25840b981b517be 0x256429e8cf70a4e 0x3934722856b1ca6) (w 0x340c07988b69a07 0x389c1ae4e5388ae 0x14b472181bd1ca6 0x340c45b818f1872)) (q (w 0x340e72283990ad6 0x2a2a713ce511c89 0x257444d86190496 0xb743338e518c06) (w 0x34fc1d98617125e 0x149c0b981b512b2 0x1294722856b1c4e 0x6f40854e539a06))) (q (q (w 0x394c45b8c39037e 0x6fe6818e4519f6 0x389e2b58e270a51 0x15ac71381b90a49) (w 0x17f47284e279c8a 0x22dc25282dd12b2 0xecc4ac4e519872 0x390c68181731ca2)) (q (w 0x149c7228e27037e 0x15ac71381bf1c86 0x340e0298362837f 0x185a3f3c56b0fcd) (w 0x198432882f30526 0x7742b58e4b125e 0x1d82179c95903c2 0x25e44b74e27945e))))))) (q (q (q (q (q (q (w 0xbea721c981133a 0x17f44ae49db93b6 0x39463338e4c9c8b 0x6042d28d071005) (w 0x279c12f862d182e 0x283c4c38a9f0c7e 0x1b8c3728985133a 0x186416e824b05f6)) (q (w 0x77465e48038576 0x226a4f3c29d03c2 0x17f4301895d1006 0x6fc4a4821f11b2) (w 0x180448689e7116e 0xbce179896112b2 0xb7445b82930509 0x56471c49e785a2))) (q (q (w 0x1f41c24cbd82f6 0x394e301889a9c73 0x87c49e8e55997a 0x17fc43e81bf1292) (w 0x9341278aea9caf 0x395c14a88b69cb3 0x396c17a8d449cb7 0x18ec0ee81bf03c2)) (q (w 0x25641798e57116e 0x3516188884a83c3 0x15ac20e86630bc5 0x7844b08e4d0ad2) (w 0x75c1798245048e 0x1a3c03141e183ba 0xd1c0728b96848b 0x1a3e23c8e4485e7)))) (q (q (q (w 0x2e5e30d84710c55 0x392c497866112b1 0x2bcc2e386969caf 0x25ec37f87650a0e) (w 0x108c22387290e5a 0x243427c833b0622 0x180449e88fb12aa 0x25242a385510a9a)) (q (w 0x1c9c6a24e5b837e 0x180c211889b088e 0x247c19d8601121a 0x15045db893d1cbb) (w 0x396c43e82470b8a 0x247c4ac864f094a 0x392c4978e570fce 0x25240ee856b03ae))) (q (q (w 0x207a72bc1e1037e 0x25842228e5d097e 0x150449e887d1cae 0x75c12385c5176e) (w 0x6fc4a481e103ba 0x247c14a8e28903f 0x395445b481f903e 0x6fc4a4821f103e)) (q (w 0x91c2a0893d10fa 0x25840f081dd03ae 0x38cc722481f9cae 0x25542a3893d043e) (w 0x25840f0881f0a9a 0x391c0df89491cae 0x2b3a0f0ce5712c2 0x7844ac481f8846))))) (q (q (q (q (w 0x38ce079828a83c3 0x395622c8d130209 0x67272bcaeb034d 0x396e0858ba501e6) (w 0x6de02481b70335 0xd7a6e2c0551b89 0x2c40864e5d80aa 0x39862ce8a029cbf)) (q (w 0x7741358ba50339 0x398e0f081b5037e 0x25745d384830ff1 0x17f406b88fb018e) (w 0x42c26c80b10dc2 0xd8c2ff810d1c56 0x6dc4a48399123e 0x24340c681dd037e))) (q (q (w 0x6d473188b70c02 0x396c4ac81e10372 0x6d40ee81bf036e 0x2bec55541b783c2) (w 0x15045db893d1a8a 0x5cc0df8949043e 0x171443e895903c2 0x6dc0ee81d7048e)) (q (w 0x1b863358e4c8373 0x7740db81d7048e 0x6e414a861712b2 0x7840ee81b70332) (w 0x25647298959037e 0x664300890c8333 0x107c5fc419992b2 0x8c46f041b79556)))) (q (q (q (w 0x28a410241b9930a 0xb0415a81591aaa 0x21f20dfc56f0da6 0x24f415d86d3053a) (w 0x391430185ff1136 0x15ac0cc85e512aa 0x2e4a0ebc6170ad2 0x38b412f8273014a)) (q (w 0x2b0c5e681810496 0x1b7430c82bb155e 0x1eb44c387b515ce 0x2aba0eec2dd1c62) (w 0x149c45b81e182e6 0x279a20fc56b1872 0x25244f68e3102e6 0x26743d386dd083e))) (q (q (w 0x258430c8bcd0f36 0x180c44d82bb0cc2 0x392c497866b12aa 0x107e0eb85fd12ba) (w 0x255420f86d310f9 0x226c15d81d70cd6 0x2574725892f0c06 0x17fc49e41d78bfa)) (q (w 0x1d5c66d41d783ae 0x1e6c3d087a3144e 0x2e8445b441f89f2 0x247c05d8a2703d2) (w 0xc746a9875d0ea6 0xc4443e884b02b2 0x157c4aa8bb70a9a 0x252427c81d711b2)))))) (q (q (q (q (q (w 0x22dc693891e83d3 0xdbc65983350676 0x1f4c3ad805f158e 0xfac20e884b02b2) (w 0x15342f4831110fa 0x15a42b58955176e 0x138a0ccc1d70332 0x10da1b7c3f9095a)) (q (w 0x1a3c271455f8846 0xe6466a84a507f2 0xc44283875b13b2 0x154447d8601121a) (w 0x25742a689550ade 0x14f44a484f90bfa 0xe660eb8547127a 0x1f9c48f842310b5))) (q (q (w 0x141c4bd8399125e 0x23ec300890d0622 0x14f44a484f90aa2 0x24f42fe895d0ade) (w 0x75c2a689550a8e 0x173417b898e8733 0x261c3bc87b1179a 0x15bc3b08a270eca)) (q (w 0x367a2b4c6190b32 0x391c4868e310622 0x15bc1cc89610c02 0x154447d85fd12ba) (w 0x24f427c854d12aa 0x75c29e89490a8e 0x15ae4ff86228733 0x1f4e2838af706d9)))) (q (q (q (w 0x39323f3c61b1405 0x1fe643e83990cc2 0xe6643e8e510731 0x1dfc28383670b95) (w 0x38c43d687b112f6 0x15bc2b486fd1c8e 0x25842cc839912ba 0x23ec4aa84f90ff2)) (q (w 0x15442a68949127a 0x75c43e853d0a8e 0x180c0f4889a8733 0x180448685350d1e) (w 0x75c4aa8541127a 0x180c0cc889a83d3 0x180448681e9125e 0x150449e85351292))) (q (q (w 0x394a0ccc1d712aa 0x1b840cc41e98576 0x15c4501419992aa 0x2654445468f8ae6) (w 0x1fe65688ace8dc3 0x2a1c5b3487d8c56 0x180c0f48e3e9117 0x17fc2fe893d12ba)) (q (w 0x188a0ccc3990332 0x222c3d785f50ec6 0x7a619d859916ce 0x92c71689c904b9) (w 0x226e0ac825c8733 0xbea45bcde31799 0x23ee71888d993d2 0x6660eb86130331))))) (q (q (q (q (w 0x9720ebc3110875 0x944138490d849a 0xc442388cb0923f 0x10a425a8446925f) (w 0x2946fc493d8676 0x8a40d64949803a 0xc64285495582aa 0xb5c64f495d82b6)) (q (w 0x15c41d085d092c3 0x265620c84ee8743 0x279e35f81790ced 0xbea4f4c2310ba1) (w 0xad431649ed8462 0xa341434af78c3a 0x2ede30c8b6695f7 0xaf461cc22d05f5))) (q (q (w 0x32c601e8676993f 0x336e0c281cf0d4d 0x354e17082d70d81 0x2a3a5d6cbad131d) (w 0x34540854a8f8846 0x9940a987c69a2b 0x6660cc89589b3f 0x2d9c4acc5ef0a31)) (q (w 0x39433b4de38b32 0xbec0d08a9e9c7f 0xbce0c082f29c8b 0x3a607480010d35) (w 0x6a2723c1790cf9 0x218e0ac84f910c6 0x2732725c3f909c5 0x393656789cd8622)))) (q (q (q (w 0x173a728c0bb0ced 0x194a729c3cf078a 0x322421b4e5b8cba 0xf2c66f4c89862e) (w 0x121a731c4bb088e 0xd22362c6c50e72 0xd2637b838d125e 0x80c0c346f78cfe)) (q (w 0x6a239cc1a9035a 0x1874316492f8086 0x399e2e589529ccb 0x2c52734c2350ba1) (w 0x992735c5610ace 0xe32736c1590572 0x12d425d8619151e 0x39c618b8b029cdf))) (q (q (w 0x39ce15b815d04c9 0xdfa0d0c1a117f1 0x399273ac537082e 0xcdc2c34e778566) (w 0x5dc5014e798626 0x4fc0314e7b8682 0x378c6008d309cfb 0x39fe0ca852a9803)) (q (w 0x6b2649c0191925 0x1e1a740c019003a 0x1ce2741c5670aca 0xf2c2e54e858d4e) (w 0x88c35f43c38786 0x54c15b82648447 0xba631082e89d0f 0xf2c744c61f0719)))))))))) (q (q (q (q (q (w 0x1e1a745c6430c82 0xc3473c8e0b0c3e 0x382e05a84230622 0x1e5c13281ef0afd) (w 0x16843214e8d82b2 0x19fc37b83049d1f 0x11fc23887089d23 0x88e11582229d27)) (q (w 0x8ae15b82b11cad 0x88c10182450351 0x80e18186770d7e 0x1afa111c2b51219) (w 0x69a122c2d505be 0x80e1818aeb0406 0x39e2137c26f05f5 0x341a16ac30d067a))) (q (q (w 0xb541c6844b01c2 0xb7e05a8423061a 0x24ba486c49b13f5 0xe40d4403d807a) (w 0xf601e844b007e 0xa12497c05f0fb5 0x9341014e57829e 0x3a5e06e844a9d2b)) (q (w 0xf2425e80e70895 0x341c000838d0d36 0x2d405d83030846 0xcf402d83708003) (w 0x1a6e077874c81cf 0x314274cc5bd04d9 0x6640f14c5181ba 0x26360cc898c83c7)))) (q (q (q (w 0x2b6251ec1991479 0x6641644ad98332 0xb1e0cc82c68593 0xbba0fbc19903ed) (w 0x66460742ef8332 0x260cc8008981f 0x4a007c199001d 0x66445340138332)) (q (w 0xe8e0cc83a2914f 0x32ba651c1991945 0x6646c14caf8332 0x35b60cc8d6c9b07) (w 0x1e1a0ccc1991bd1 0x29434c4de984a2 0x18746f44e9b8606 0x3a76004878e9bd3))) (q (q (w 0x1b0274fc3c90e79 0xb9439e4ea185b2 0x1e22172cca11406 0xa62650c0090026) (w 0x19742784ea38b32 0x3a9e009874c9d4b 0x102c2008d6d0012 0x102c2008c5c9d53)) (q (w 0x4c007878a9d57 0xf141b64ead8012 0x26dc46b43c58792 0x1fc2a78d989d5f) (w 0x3ace0078e9c9d63 0x320439e4eb58026 0x131222fc5ef08be 0x17321c4c3890716))))) (q (q (q (w 0x4c39b438b8efe 0x17542c84eb78012 0x13cc31c860504da 0x60e63f81828bab) (w 0x97275cc0830069 0x16c40fb4ebb8be6 0x240078ea69d7b 0x2e4c0f382fa9d4f)) (q (w 0xadc36041e784ba 0x3aec3174ebf8562 0x234e03f88d29d83 0x2042761c33d0895) (w 0x13e42854ec594ae 0x1f8409a88069d8f 0x3b2e42a88269d93 0x35c41dc83b0895))) (q (q (w 0x3b3e32e8d709d9b 0x3b2a768c0e51d85 0x1ec0864ecb8496 0x175616485d49da7) (w 0x1f8276ac56f0a1d 0xb1c4f24ed7826a 0x1f024f2c2f105de 0x19742ea4ed9826e)) (q (w 0x3b6e4e8885a8bab 0x3b7606080c70f19 0xe9c3a18d070875 0x3b7e22e873d098a) (w 0x21ba761c0e11d85 0x42a770c7bf132a 0x240c6b3807f1492 0x1dc7))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,465523892145839736004465362548655567052806),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(18,8117526773515532419205),(19,8560118009301034123397),(20,108314244595845),(22,8117526769116613157012),(30,103374078441400680801665031),(37,122060220301447),(52,564564738657337360201624461447),(55,69823878703367138647023751),(57,7674750854955835465861),(71,8154397711225463095432),(75,1121523314164293729),(83,314474552489432276285918879799),(94,17614157418716658088526419101206233092),(105,6936804533563372576901),(115,12101455965657785245703),(116,51509329287318229683920250671667920900),(138,986374640124461203),(140,1491011),(143,30528771538038851413549064),(146,1035950524204638342),(161,28317776298909169624835092882556359134184931999748),(162,1153061707440685271),(163,127008023060627),(164,140754602934335),(165,1153054010859307153),(176,10773348923201055662084),(183,810742502202318980),(184,1026919682631049348),(193,886453927976544622506294968343),(194,10847144907794660253702),(195,10847144912193109417990),(203,819750800968704134),(204,1013429776952729733),(205,1035923583082487942),(206,1035927981531652230),(208,108202919603131817482592293),(209,7261914757906635710466344683380773),(219,33249260523574189116170278),(220,1400681610680434729),(223,37783101291044110716018729),(231,1769972931565568044),(235,12544240880419607224340),(238,38388006967746290856157237),(240,1396207702229049397),(241,102266259734690),(243,435612606965043339685143058709363996901382),(244,38387896287281850478157897),(246,15385147558008279416877),(250,38388006967750141495722032),(251,633901471333153050184327495884),(252,779213455781740692),(253,114860497212369227316109380),(254,1067474069576982676),(255,32644723813290777401393160),(257,402911936794601760948778541626901246558212),(258,886396201694690895436865437737),(259,59488956659663841706005026728650768388),(262,130870278536229392593764366),(273,1387177408666705956),(277,402911936794586906575333554695848488747012),(290,1783483730783207455),(299,247610980104290664207699984388),(310,1148557009174143198),(311,11806186453391546572823),(332,1657386792661942313),(337,1535760461839237140),(338,126035017979635242799349786),(339,9445872506202152755387),(340,1135011022027194523),(355,851279847053607069),(356,1139514621251829917),(362,2150158273491421285300415744196626),(367,3813571723627890767800320986483685151341797397),(370,144295676237479092629783422816950273032236),(372,1720444882952609823),(375,1148522920622260386),(377,13209409044479287418887),(380,4686035998007800537158),(382,80273342496835),(385,67),(386,224307217989731),(387,887298196832829572),(388,896305396087570564),(397,12581143384562709635110),(398,255046176864326375480163336233),(399,11953940565911115702276),(405,1026937276964864197),(406,954875284611965060),(407,1026932878649892996),(408,1026937276696404100),(409,1026937276964839556),(420,4549814825290597219311190835733957231352758278),(427,122060220784775),(429,1035945575865450695),(430,963883583378350214),(431,1035941177416278150),(432,1035945575462789254),(433,1035945575865442438),(436,3791270980257251462960290220463081835398078470),(439,106390158108042179981795401),(442,37783101282021519170609160),(444,110513268007062),(452,12913288357932668919838),(453,1914091971422289968),(454,15053020595190753755202),(456,923326993851793540),(458,932334193106534532),(460,31132127521588059002183716),(461,986377388634980484),(462,119860593524899),(464,126044094007425630628061232),(465,8892344073304956797065),(473,1121523314164293758),(478,138554573168781),(481,1657386792527716423),(482,1477232909882040388),(483,1612345298024800335),(486,15237582624165011775561),(488,7933005284632488460420),(489,1544795152240623686),(491,140752589652175),(507,123314603042287727034376258),(513,77380661380308926490812592),(518,77380587593335931865243849),(522,8892253978219175354504),(527,115154353777909426801123369),(534,30528992813381748808515604),(536,1153054010859290829),(542,108314244481157),(544,125359158239381),(559,487305287266716347775416693389886440882206),(560,37782326446705681365180436),(562,1950128461331185702),(563,140752589643931),(573,314473646016437487651898409001),(576,9445881514498637349038),(590,959379434061930644),(596,119688342092277903713206338),(601,139652338819167),(604,519972560685230346670207241320874834755615),(618,139653010940118),(620,70126110207819738898407560),(637,222108194734179),(639,126035018191326966817792050),(646,64987326793604341106286724),(654,108207052178234428816678950),(656,8597223188072423153814),(674,1153058409174081720),(684,9150634525732254580777),(687,1531274456680013892),(692,13245334270803194994789),(693,13614192578988086059081),(702,13429734148748914294828),(703,13429788193594314162220),(704,13429788191944442740780),(707,262470492037476332790507159556),(712,633901773527669423098173825172),(713,1148557009375518910),(714,1135037413527748780),(725,13503521126143398363182),(726,14462814868921438027822),(727,13503584176538181550126),(735,1080995317645164718),(736,1144046262788145326),(737,1144045712428294318),(746,5172640914601323059104852558979220),(765,108210298332287599078989862),(785,13208364209366475923529),(786,14905536733288342437946),(792,37783433323425291303231529),(810,9445881516150522241214),(824,1751936540138848260),(825,136897519493157),(826,1769950938648330244),(827,1787965337157812228),(828,1896066026362781716),(829,1751958533056086060),(830,1823994134176776196),(831,1842008532686258180),(832,26296424243129542303277076),(833,15385147558010427047996),(834,8412616116498780954676),(835,37783101282031965672382500),(836,1044949476249731241),(837,1445717610041311280),(838,314474552673922235021151223861),(839,2292182188181463838263381710028846),(841,3350793),(843,13208364209366677250121),(844,19949268407121976427069444),(845,9297983254904349687932),(846,3219739),(847,3318043),(848,3318049),(849,3252517),(852,3252519),(854,3350823),(857,1445681871416770568),(858,118209782030471),(860,3547433),(861,14352044320389790793794),(862,14499618272979467206722),(863,1783483730447679532),(864,1819512527466643500),(865,1842030525603495980),(866,2515281263158786803703400460992540),(868,1720444884831887391),(869,11400650838089163833364),(872,14056905428455328612372),(873,4612194980714644938793),(875,3137847),(878,3547447),(879,14942340130748496445506),(880,115767265224433358701256726),(885,3547457),(886,3252549),(888,218259904036963),(889,1026940575633997924),(891,31058303734153268455932658215818346623107611017220),(894,13208440776058035019846),(895,3481929),(896,2548009),(898,126035018123768025208995866),(899,633901773527669425846952894612),(900,14610298737421724516418),(901,3318109),(902,1148550411231920335),(903,1878068121400131634),(904,1711436585126035509),(905,2271892346101135253292025345753104),(910,8560118013149324804231),(911,8412616117598292582454),(913,314474553079768617940953825316),(915,2924887),(917,4340750129734131392958632408031262),(919,255041945254959779763485720598),(921,1945622115810689074),(922,80273342496875),(923,756685010740740136),(924,732949363068065805943653335046),(925,1026900988382969956),(926,2555846082366163931527589801771038),(928,900800198816596040),(932,12080390196),(933,954843394345042004),(934,1134987379439861884),(935,1143994578694602878),(936,1080944183911415920),(938,15385071001765033975876),(939,3449189),(940,3481957),(943,255046176679849920946541740040),(945,3449191),(946,3481959),(953,31241013747733101957821688735509081228391831715844),(954,963850593599782998),(959,3481969),(960,12349259909),(963,1860053722890649650),(964,819735405523927094),(965,1035908187637710950),(966,1008886589873487968),(967,810728206269186100),(968,657604719426961424),(969,1711467371786895389),(970,309519165997544756919897989124),(971,107605761626495690282967060),(972,13134568224770857803817),(974,15385039458423552778281),(975,1085494518890438791),(980,3137845),(981,138548934582325),(989,31133566489239492302766102),(990,51177427936563469212387987540404125700),(994,9482774990001538523286),(995,51177427936563469212387987541813526534),(1001,32644723813294625893433412),(1007,136354073264332),(1011,2535605765745535260714062871642156),(1012,1153061708514468047),(1020,14056873898312282554441),(1025,314474552710761668426156384304),(1030,1153045214430625887),(1031,80273342496798),(1039,12544240884268233564233),(1044,100616656552071),(1046,1035946125218201747),(1048,1945624866401779772),(1050,136351724003460),(1052,89469698030819364701544465),(1053,846821111985211654453968125974),(1055,77078319244940828349309135),(1057,123314344747336099095494722),(1059,307042076661112988414421516332),(1061,13134545706772720951337),(1063,18740379584593130716053524),(1066,1396163716932059167),(1067,8458606640825314068308624958464037),(1069,1030043493346195127218651938889),(1071,1153061707843379407),(1073,71951727107389222510579413653704220710),(1078,1544768760739938326),(1086,309521886043794948981476966473),(1093,314473646385412919117069566022),(1101,11363649245956354228265),(1106,1144032512986611838),(1107,1148541615004549255),(1115,37783433377473434231472176),(1121,4706083584322330999130647692378244),(1123,954862087519248519),(1125,1927609367239819317),(1127,13577366650332836864017),(1129,1085491218744918185),(1130,954849442665644116),(1131,12618036865013211799574),(1132,210560637960240),(1133,8486403092793753395252),(1134,1153061707239080118),(1136,983027757818548728225922727940),(1138,136349240836228),(1140,122407650373614628820762655),(1141,8301958157414907936913),(1142,8855473082259450224692),(1149,38388006967746290587762736),(1158,9445872508951267451037),(1167,1396149973305188390),(1175,9371594577064925405193),(1182,12618144960200965808201),(1188,2150098843603384418180325745795078),(1194,1333121018059104264),(1196,1612356293946564646),(1198,13134536697925339521029),(1200,210015244632123),(1207,12618036868861838114889),(1208,12618036870511105556559),(1209,1720444885033271358),(1210,14093884498192558907423),(1211,1540282755446382614),(1212,1720444882952806462),(1213,3416421),(1214,3023205),(1215,140202162643142),(1216,3383639),(1217,2810185),(1218,3383607),(1219,3416445),(1220,1589839396126556220),(1221,37783433354953239219109968),(1222,5192928284428129117191315299475606),(1223,14093884496544566927422),(1224,8117549263472565567628),(1225,12655038443398636167190),(1226,1013431976714641553),(1227,1396149973036736534),(1228,11437373172956055117855),(1229,1531274456680013844),(1230,3383679),(1231,3137917),(1232,38388006882168002063015965),(1233,4686035995259021262879),(1234,12617964806318856790047),(1235,4685864854623212724255),(1236,1013428127551529110),(1237,3121521),(1238,38388006967749042118557776),(1239,1482876),(1240,1612349146651205702),(1241,16711122996),(1242,12080611380),(1243,2810197),(1244,3121473),(1245,12950091770787864870978),(1246,9445818456959444811977),(1247,2892119),(1248,1544781406935744532),(1249,12415565864),(1250,3121461),(1251,2941271),(1252,2548021),(1253,1153058407294894249),(1254,13134536690778379984932),(1255,1153022664508768286),(1256,3416405),(1257,2892117),(1258,3137895),(1259,1044962120432017577),(1260,3514721),(1261,169878707732528),(1262,2941237),(1263,127008023060630),(1264,3449173),(1265,115465033918161135642271766),(1266,5172487397643522999219932435292308),(1267,17613609726801645310645872814238875652),(1268,1657386792527724585),(1269,8892375602350102462600),(1270,1441214007326769193),(1271,2629943),(1272,1153058409979388088),(1273,81919253839900),(1274,828761847775805576),(1275,990909029768831124),(1276,255046176679795867854066466838),(1277,1153054010859290825),(1278,3137905),(1279,3023207),(1280,16980574292),(1281,262470492037476332793191841836),(1282,2072628),(1283,828762948092739719),(1284,118210990096519),(1285,9371972920119111884869),(1286,1044947826982305928),(1287,3416373),(1288,12416524342),(1289,9445872508949925167261),(1290,2793781),(1291,1535756613347213332),(1292,25692699239112873404039188),(1293,25692699239113973116993556),(1294,421967749342159458715783104809592705564676),(1295,30528992889958886600376340),(1296,128150748948012475185659933),(1297,3514709),(1298,1044936279962443912),(1299,3383655),(1300,2941285),(1301,1720444883154198590),(1302,1607841698397339686),(1303,15384967400829514850324),(1304,140752589553757),(1305,1013431976714674377),(1306,110513268105349),(1307,70126220762169645747732615),(1308,1396163716932083743),(1309,1040432681274646678),(1310,1153045213625245893),(1311,999920078253432979),(1312,115465033918152339079282710),(1313,1657454962584436784),(1314,83021986971678),(1315,101166009729078),(1316,1143997327339405366),(1317,37783433354932895502188564),(1318,37783101282035264676986933),(1319,1391681012522254396),(1320,14362574934),(1321,110510986133649),(1322,4686035998005652791334),(1323,110513268007060),(1324,936857034120347781),(1325,12348203017),(1326,14362091606),(1327,1715941285405900855),(1328,3121463),(1329,38388006873147058443141158),(1330,1715922041267961924),(1331,136901613240372),(1332,1121512867863625782),(1333,1720497661725851703),(1334,1396185707164614694),(1335,1400667318371532822),(1336,309517654545131344502293340220),(1337,2793769),(1338,2531625),(1339,34155880916661281571020838),(1340,101165137199125),(1341,101165606961285),(1342,936859236700815493),(1343,37783433282875301464260644),(1344,2271904730338006202848682145497134),(1345,3449175),(1346,3137879),(1347,1724930340168548422),(1348,3449161),(1349,38387896201690914952200230),(1350,1396163716931960851),(1351,15385147574503235821645),(1352,1878069772278267964),(1353,1387141674270367780),(1354,11990861078954968186946),(1355,1603349094557589540),(1356,12618144956902162448454),(1357,2793801),(1358,13503584176538181550119),(1359,1396149973036736550),(1360,13134536697924198768681),(1361,1603340847750471748),(1362,3121495),(1363,3514711),(1364,2810167),(1365,10920927384338698674214),(1366,136902687924372),(1367,1396185707164639270),(1368,11474383776134128279590),(1369,15790975944126590918748),(1370,1400689310483333182),(1371,1387177408264028180),(1372,1540282755446382662),(1373,136904230862944),(1374,1153060607928934601),(1375,34155733401264832295256072),(1376,1544764912113598486),(1377,1711436586065731629),(1378,14020088513050473570349),(1379,3514697),(1380,2695465),(1381,24181209932205710035435528),(1382,7748821399743546596138860742688828),(1383,12544240884268099321929),(1384,3121493),(1385,4612100396326377136148),(1386,1544788004811014224),(1387,9445818464107210014801),(1388,633901471333153050184327233708),(1389,8855464086055177527368),(1390,99517144940692),(1391,6641476438213530296372),(1392,12214607926),(1393,8855337936885488721989),(1394,12101573072442572193800),(1395,3547445),(1396,140754200363177),(1397,2150190453584585897409895756611588),(1398,37783433282889047305846804),(1399,1603349094557589572),(1400,140203706007647),(1401,12101519022650443767878),(1402,572004987136565279),(1403,1711436585125765173),(1404,10920981453922841731110),(1405,855784546662424726),(1406,1391682107537244198),(1407,8117414155483744444549),(1408,1720444882952634419),(1409,12544222866021097775172),(1410,3481897),(1411,26297162157928486757777430),(1412,136903559774294),(1413,1396163716931960863),(1414,14227873876),(1415,7748194942241286634894017040072748),(1416,17046683745),(1417,100064081469494),(1418,1711436586065690677),(1419,1157562006184059030),(1420,14429634655),(1421,14429184023),(1422,7674638263315883761806),(1423,1711436584052031539),(1424,1144046262788145329),(1425,12080021533),(1426,1387176309222187028),(1427,38387453520385336395939878),(1428,12349259797),(1429,32644723786275777512284196),(1430,16912449633),(1431,936828446616682629),(1432,11275083816),(1433,13422567496),(1434,16107044961),(1435,16711123041),(1436,11438125309278198079526),(1437,562996686222671901),(1438,1396146124611698719),(1439,563003285439946772),(1440,110512261218452),(1441,4612235505416387600413),(1442,14020088513050473963612),(1443,101165137297417),(1444,14130777965448451899423),(1445,936835043887792261),(1446,14899929271),(1447,9445818464106941358256),(1448,1724940787072729136),(1449,38388006967749042118574128),(1450,38387896287284599256899625),(1451,32644723813277031559643172),(1452,1720444885033271351),(1453,14093884498192760496183),(1454,123151745278007),(1455,15033663584),(1456,945894393560854486646461612094),(1457,1612349146651058246),(1458,15237506057473788264470),(1459,14093884496544566927454),(1460,12544348966810663755796),(1461,3137893),(1462,38387564232372776082063408),(1463,5030607103040759198264794079887496),(1464,140752588628049),(1465,17047216301),(1466,9187518998432269648040),(1467,103375259033023050030850056),(1468,9187307302308324753460),(1469,309521886228262385869476298788),(1470,123709488226502),(1471,123709756727494),(1472,118210789040275),(1473,3468402264857574031380),(1474,37783433251362199170162708),(1475,38388006841633956014825492),(1476,33249260460539738727956502),(1477,1535784104359411750),(1478,109413756493959),(1479,846777897162416149),(1480,1144046262788087982),(1481,51177306242105847302383458256748167174),(1482,314470321470415540720478142508),(1483,1711436585126027349),(1484,34156213174254881468891184),(1485,1544774809060671496),(1486,4169450589554852831249),(1487,34156213174254881468710950),(1488,1035946124144730280),(1489,1855545176266244144),(1490,12349399175),(1491,31133234447846165530722324),(1492,14093884498192089145375),(1493,1607847196761096240),(1494,945894393560868001294238400574),(1495,12581242475300793319484),(1496,309517654471344368206515503124),(1497,309521885785468468857410125844),(1498,309521885785527021148983107625),(1499,14093884498193834369118),(1500,1535786853340037188),(1501,841868142126996347231526092820),(1502,1153054010859307215),(1503,118209849516195),(1504,1153054010859249871),(1505,1153045213625295005),(1506,1153054010859167901),(1507,1153045214564933789),(1508,1153045214363574429),(1509,110513267908741),(1510,14020088513050473963580),(1511,130857387212871),(1512,175934679687228),(1513,1720497666020860029),(1514,1144052858179518559),(1515,1121512868871184516),(1516,1049456923026841768),(1517,101167350997015),(1518,1153058409979633848),(1519,1121528813870391480),(1520,1724930340168572950),(1521,1035945576267300947),(1522,4686035992510107934751),(1523,127558852092039),(1524,37783433377477284535599152),(1525,1013430327111630998),(1526,38388006967749041380261936),(1527,12101424440460393652241),(1528,1040432681274491015),(1529,1080963973643952151),(1530,14020088513048594579485),(1531,93700606277005852295995423),(1532,1612349146651205670),(1533,140202833797270),(1534,117659959222405),(1535,828762947891413055),(1536,7748766889280406320438368174661726),(1537,13577375657532561612848),(1538,140202632265839),(1539,131951059410985),(1540,4686035992510107738141),(1541,101167352037439),(1542,70125113953013925757911172),(1543,9408668240540165488790),(1544,8892344050210917417096),(1545,13208332683068834390054),(1546,4686035992509906411542),(1547,1711437685778513980),(1548,9298239956233342033961),(1549,98966516506685),(1550,12544348966810663952413),(1551,9445881511752878506183),(1552,1720444885033213983),(1553,2150183033198643116711202311913476),(1554,9445818456959444811983),(1555,1135007169977704471),(1556,9298185943824139460677),(1557,14093884498192089202719),(1558,1121528813467541688),(1559,101167217647749),(1560,3210003715043230998548),(1561,824251100920053800),(1562,38386863152510234679238678),(1563,824257697989820468),(1564,1441214007326769197),(1565,6973432271944817221673),(1566,1720444882952609847),(1567,792713258406576209),(1568,14315051745353585434628),(1569,126035128889805808591347748),(1570,108203546837467422882455593),(1571,13208364209366676987945),(1572,140754602025055),(1573,202317723689008),(1574,1040435979876753577),(1575,118209849499795),(1576,1396163717401862163),(1577,1531277205727518788),(1578,13208332681418425950249),(1579,13208332683067693391913),(1580,1396183508611162150),(1581,11437229051169969717255),(1582,1144034165945630846),(1583,15385156568508619440178),(1584,9408884439712303276198),(1585,208924121587772),(1586,14020097521898996146236),(1587,940910600596194861120471334972),(1588,208915598762076),(1589,1711436584052031547),(1590,1720444884831576111),(1591,25692699239116721896177684),(1592,307042983687519092713074475052),(1593,127008492937417),(1594,940942028867029695485570416676),(1595,1148557009375576286),(1596,1153061708514517214),(1597,195720251220004),(1598,208915598639163),(1599,1612345298024325127),(1600,13208332681420103868489),(1601,1603340847884836932),(1602,1603336998922854436),(1603,210015244607582),(1604,107606942186589563183054925),(1605,1071984270166909129),(1606,1612345298225651719),(1607,114861087508179586625601596),(1608,108312969494662),(1609,1333088032240345093),(1610,127005875314838),(1611,118207567093831),(1612,119687788577355255106830352),(1613,14610325770565971460142),(1614,195720251220036),(1615,1441220607819104301),(1616,8043708269823003770934),(1617,65894390187793823386845316),(1618,2271899778577775274351287710793772),(1619,1819512527466668073),(1620,1085495069048758447),(1621,981902380337037398),(1622,1445725307562344510),(1623,9445881505702342918306),(1624,14647034586384019038212),(1625,31133566403654604560826376),(1626,462799306899207946952516221462738133770261),(1627,9445881507354093674697),(1628,20771479616327491572077834781940203566),(1629,1117025213370474697),(1630,38387195256937462955900969),(1631,2941239),(1632,7674768869354344947848),(1633,126035128889805808591347780),(1634,1878060425020194884),(1635,1080983771162443888),(1636,4685743240939995267094),(1637,70126110207819738898301060),(1638,8560329690579020873862),(1639,1044949476249747589),(1640,70126110207823587592184006),(1641,1080995317645164735),(1642,9445881515601102094542),(1643,7674750867053080666247),(1644,1616826354777767958),(1645,262474118076930293647676858374),(1646,564564738657337360201624387716),(1647,1720444885033402462),(1648,1153058407294886057),(1649,8117490733720443977873),(1650,37783101282034714451451940),(1651,13134644785966536564809),(1652,1657386792661884945),(1653,1396146124410314774),(1654,277331515718200808123054522372),(1655,1396172513025081391),(1656,11437445226701466550279),(1657,2031645),(1658,140202431144134),(1659,1148554810150944999),(1660,1076488417469587590),(1661,122608969900183),(1662,1153045214564835529),(1663,1724945734069534770),(1664,77380661375804227284615342),(1665,1035945575865442455),(1666,14130768977492731273276),(1667,15089819494550180372486),(1668,1914091971422060592),(1669,309517654545131344501353709588),(1670,114861087508182335404671029),(1671,15827720793143261036564),(1672,77380661344274631443931270),(1673,1035941177416278153),(1674,8486515702033475371158),(1675,9335137992517187502225),(1676,484580867991042345405566264820243863289892),(1677,6198808617041080418325),(1678,101167351890055),(1679,1540298698834763798),(1680,1724948484660625468),(1681,1040455223679312073),(1682,101165607035013),(1683,14430027959),(1684,1148554810352271544),(1685,1049456924167422089),(1686,1720444884026613847),(1687,13208377720165357969481),(1688,14093884491596093440062),(1689,12617996332616766644255),(1690,12349243527),(1691,252563344724350999821138575364),(1692,1661888742552027174),(1693,1860038328989687830),(1694,756691059061342248),(1695,1121527164670107745),(1696,255046176938135870873455444041),(1697,828748653166469253),(1698,107598198429891477224464425),(1699,33249260510085932839911446),(1700,38387896287284599861264464),(1701,31133566480230643780583444),(1702,77380144848956865694474416),(1703,1616862093402554430),(1704,32644723813297375276466196),(1705,1819524075560099884),(1706,1603340847884836900),(1707,1153054010859307209),(1708,1400689311288770622),(1709,1062977070777794597),(1710,1387141674270367764),(1711,110510986133639),(1712,563012082606710825),(1713,1071984270166843593),(1714,1035949974515990728),(1715,101166412439685),(1716,15385147560759206117436),(1717,1139534415481462938),(1718,1013429776953188487),(1719,12655038445049581330454),(1720,1153060607929073821),(1721,4686036006802551136309),(1722,12349145111),(1723,1148545463832142025),(1724,123709958094929),(1725,66498963782544987180384389),(1726,1477255999223545924),(1727,15385134050509878386741),(1728,1013430876867518665),(1729,9445881514498435940514),(1730,100616455241791),(1731,34714098371530974360876913147404806476809793323014),(1732,11363577188362316300317),(1733,122060220711095),(1734,905324691513852052),(1735,1040457421293019305),(1736,990895282651840645),(1737,123709488226439),(1738,1153045214564835473),(1739,2924853),(1740,8892375602350102446216),(1741,14430101654),(1742,36875853429412795251048468),(1743,6247244621162532862840330308976646),(1744,828755250236260497),(1745,70126220762173494038659208),(1746,1720444884832075831),(1747,34156213174253781957345348),(1748,1544804499565822007),(1749,574474002143936741095100186757),(1750,1121524411662123108),(1751,1724939137335443526),(1752,131957436235919),(1753,110513267851399),(1754,110513268121735),(1755,1396185707164639254),(1756,14899929223),(1757,122608030015634),(1758,140204444623079),(1759,118210252177591),(1760,9150413823508030398610),(1761,138551150149807),(1762,14429773959),(1763,12027736547755672788998),(1764,127558852731015),(1765,12349243415),(1766,1148541614803345562),(1767,12348219413),(1768,1044949476249747625),(1769,12349259785),(1770,1400671166997897238),(1771,28412966877252667945951263),(1772,1153045214429700177),(1773,2576128491667288936085707345477676),(1774,126035018141776923609833493),(1775,13134536697925339783204),(1776,226503556562992),(1777,115465624213973144219402278),(1778,14430027871),(1779,8892344050210917433480),(1780,15237573608719084118071),(1781,1400689311288770615),(1782,14094316844858177626215),(1783,14093884498193632993367),(1784,12544348973408069525524),(1785,136349979156614),(1786,70126220897290830721892486),(1787,252559716987521837668862312452),(1788,262463237744553761983627837444),(1789,13208332681418627137543),(1790,12617996332616565121031),(1791,127008022913193),(1792,1071983720276615337),(1793,8412679160296561352741),(1794,6789194545579406164113),(1795,2150158272886700134584118252052486),(1796,38387564200851427920691238),(1797,37726427255218218923819748748294928732881879736326),(1798,101166412382353),(1799,13577312605487772540976),(1800,1008926177124515936),(1801,12101501009351378804804),(1802,4686022490505305563183),(1803,11363649242107862130708),(1804,562997787881807901),(1805,1044962121572753543),(1806,119687567288493311217205314),(1807,1387155418031472669),(1808,17614096571487847391846150224063021060),(1809,120960574890117),(1810,10920927384338698674184),(1811,13245145088279206862868),(1812,118209849516198),(1813,12349235336),(1814,11437445230550093045801),(1815,2150158273491163044391432973639684),(1816,14093884498193834369086),(1817,118210252169382),(1818,89767428043307229095829545),(1819,31133566511758590756855849),(1820,1044949476249747601),(1821,117110337503365),(1822,12101528030949210136644),(1823,119989097627488584571437060),(1824,12617996332616565317651),(1825,124826276812127629019258942),(1826,792375319181330021054232731685),(1827,122406174453919455710953476),(1828,118209849516168),(1829,12987016787982040137801),(1830,107606942186586264648097828),(1831,7342533810797765787782),(1832,119989023840511190087385094),(1833,1657386791655301168),(1834,8486470661089399062676),(1835,104465954168995),(1836,2150190453584401461496005454520324),(1837,1148557008301703358),(1838,1035941177416278183),(1839,12349145109),(1840,18777597050402363529304283675741339692),(1841,115465033918169381509677135),(1842,1711436585125773371),(1843,13577884562641187070032),(1844,1657386792527724561),(1845,208915598762037),(1846,11363649242107258052628),(1847,8458775002182810373307018299220034),(1848,12544240887016878391373),(1849,1387164214124453908),(1850,8892371098750475092164),(1851,208915598770235),(1852,144294679154210597108698960016868626284550),(1853,144296839210555928168030771995941166981159),(1854,9740317759665520820228),(1855,1044962120432017543),(1856,1333091880732368901),(1857,227056332455986),(1858,970634455073768626038872539142),(1859,1387137825308483604),(1860,123315119627687931564097602),(1861,8276168942867201469388755357417534),(1862,60487095108641117244522027164792856596),(1863,14093884491595489198127),(1864,31058303734153268415367839008515005775213108445188),(1865,119688268305299409180672066),(1866,3300654586221377613315109151041090200673501188),(1867,12617964804669589348371),(1868,9408979015306290380975),(1869,1992383480595245744132),(1870,65894058146388948185825332),(1871,2555846082366163931526489954598942),(1872,14905446627756328017964),(1873,13577375657532225880105),(1874,1148557008301703388),(1875,1135026966690889852),(1876,9298172442926567202940),(1877,9371959419221405409406),(1878,1035947774888738918),(1879,12581143376865792696342),(1880,1085491218744901801),(1881,8043708269822869651508),(1882,981897982156111924),(1883,8043708269822064246824),(1884,59243416400319521383055493),(1885,1387176309222187044),(1886,5192928284126082183797983338430668),(1887,1819512527668027438),(1888,114859316620739711664037924),(1889,12617964804669790478343),(1890,828755250101420062),(1891,1603338098971279396),(1892,11275567144),(1893,11438125309280345579573),(1894,846821111985211662703593709650),(1895,1148557008301703325),(1896,12617964804669790674951),(1897,101166412365969),(1898,13134644792563807584292),(1899,92369446043679),(1900,98965710602271),(1901,844352487453388085983783305289),(1902,1008892638194090080),(1903,31058314884524870678572741831332925412393342976006),(1904,68010268698575899948548112),(1905,76773578708542734853537846)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749370,get4 s2749370 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749370 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4e4772c0bb1d35 0x3ba61ef864e9dcf 0x41a775c36307ba 0x3c00a4eed8182) (w 0x1c12777c0090026 0x2b3c40c4ef18c36 0x1a6c45e4ef39022 0x3bd61bc888c8d37)) (q (w 0x3bde15b815d04b9 0x126c32e81fd1319 0x175674c85d49df3 0x2a7a74cc1370fb1) (w 0x2a762d78a9d05b2 0x3ada2eac49b0ba9 0x3c6504eb7801e 0x3bee1bc89029943))) (q (q (w 0x388277ec59d0b9d 0x12fc4034e218626 0x3c0661088069dff 0x22a2781c5a10c7d) (w 0x187c3624f0594ae 0x3802783c34116ce 0x3b126c7cd8f1722 0x172417d4ec58522)) (q (w 0x18b45628d530c7e 0x3092784c6190576 0x31b417d4c258cd2 0x3c2e2d085cc98db) (w 0x2d405d86771d25 0x37e2786c43b086e 0x111a787c0b50176 0x34da5cdc33b1736)))) (q (q (q (w 0x5c40e14f118786 0x32452b4f13804e 0x3be677c8c0e9e2b 0x307424182c3175d) (w 0x208c3018808975f 0x20bc301885c9e2f 0x2784567888c9e33 0x235c4e38c129e37)) (q (w 0x14f46fa852a9e3b 0x3c7e5c885269beb 0xab2790c4bf1e2d 0x58c47281e3015a) (w 0x634163826901a6 0x279457d82850312 0x62630180d392d6 0xd2156cd67186d))) (q (q (w 0xbba4f2c513077a 0x2bee14281c103e6 0x258c3b089870f25 0x13e433185970a32) (w 0xa044a686530cae 0x9a457d8173031e 0x250441a807502d2 0x1a0c3b047938c1a)) (q (w 0x25340b98c130622 0x363451d828911fe 0x25a424182bf0f26 0x25ac3fe89410c12) (w 0x1e4e30180b10c1a 0x25a2791c4af1045 0x35c4118609182a 0xc445a38b9a9e4b))))) (q (q (q (q (w 0x28ec4a68d8d11fe 0x18344a084231e4a 0x108c7928adc968f 0x305478b4add8162) (w 0x1d3278bc0d70846 0x3c9e07780eb0bfa 0x41a56ec60315b9 0x227c4d980b11e2e)) (q (w 0x1d244494add95ba 0x3c5e09e88928e93 0x23fc20583250701 0x63c4a683631e3a) (w 0x5a41348afb02e6 0x35c41a80ef00ea 0x5a63068941088a 0x23fc27c8edb159d))) (q (q (w 0xa1c6c6894d0c96 0x120c3ef81691476 0x25043fe84cf0992 0x1834211860312d6) (w 0x5a63c989af0162 0x180c3fe813d1265 0x5a6058818902d2 0x5a405882ad020d)) (q (w 0x22720c4cf1915ba 0x22342a68a710ade 0x120c44a89cb0c2e 0x26d42ff86611836) (w 0x1f8c78b87e3113e 0x2b740b488a30312 0x208a0b4cf190846 0xe9c3624189897e)))) (q (q (q (w 0x1e4e7908b468c97 0x23924dac37911fd 0x3340618add940e 0x2e1257dc4231e4a) (w 0x1e4a5a3c619057e 0x324069479395f6 0x1ff2069c79310ba 0x34e069879399e6)) (q (w 0x395a57dcbe10d91 0x180c0694b8585ea 0x2f8633089ca81a7 0x378a156c0d30559) (w 0x1cb455387650f66 0x2d265a48c209db7 0x34c44f826b16f1 0xc6c5dd4b79855a))) (q (q (w 0x227c2ff8ef5112a 0x5cc1568169112e 0xab60698b79031e 0xc6e2118b471365) (w 0x22745a3c54d1a51 0x288c3d286330ade 0x225460d848316d2 0x228c21185ff1366)) (q (w 0xab444f87e30636 0x227a069c16901a6 0x34e0698293051a 0x233c0b4c9ab1799) (w 0x8dc11c87d712c6 0x62c78e894c846f 0x1fe460b418b82e6 0x22ec5f28822851b)))))) (q (q (q (q (q (w 0x12b46d48976855b 0xab606982ac8637 0x1f7a5b4c5b50a4d 0x104c3ef4b79891a) (w 0x1bfc6be4bbb8812 0x5440b9872d0382 0xcec3dd8f1d11ae 0x8e456c8539129a)) (q (w 0x13f421186630b72 0x1ec3eb42398622 0x1dfc0e08d29919e 0x8dc5bd87a302a2) (w 0x1ab41a44237979a 0x3b4446b81850792 0x288c13c844b12ee 0x1d4c3ad86dd1302))) (q (q (w 0x17cc2f785070eba 0x8da6bec3110846 0x29c423f8d7d0316 0x80411c89630ade) (w 0x108c15782c70596 0x62e313885d033e 0x31e40d78cfb0a51 0x198c2d8853915b2)) (q (w 0x5443dd894d09fa 0x30120d7c8ff01ae 0x89c0f185cd0556 0x61458542378402) (w 0xd2425286ad046e 0x112c4bb8ed10792 0x2604511877b0256 0x25ec235847f0dba)))) (q (q (q (w 0x1a1c3ae87530eb6 0x6bc4b1856f1daa 0x9a40a881630f76 0x208c06482db0316) (w 0x22ec08c819f0846 0x35c4b5862710ba 0x34c78a88ff0622 0x44c0f141af855a)) (q (w 0x9a40b180af0472 0xb6c1ba818b12c6 0x208c47287d701c6 0x16403a806b00f6) (w 0x217431380c90206 0x12643ef40af8622 0x23fa089c4cf0992 0x6bc78a896b015e))) (q (q (w 0xab406988bb0232 0x58e09c8822815f 0x1e4c057818b9266 0x6be20e84f6815f) (w 0x8de2568d6f12ed 0x2b3a11cc1350ff9 0x26ba156c4231d5e 0x18344a040af815e)) (q (w 0xd2607188228597 0x136a057c0af0595 0x37471042cb8726 0x1ab63fc862e8d0f) (w 0x15343fcc66b0c2d 0x1ffc09a882495b3 0x2bbe5778b449afb 0x23ca053c479014d))))) (q (q (q (q (w 0xbcc33f4da99666 0x1d32757c971071a 0x206277ac07500d6 0x12bc40c4f178272) (w 0x3c765f288189e33 0xe3c1ea8333070d 0x180c05743339996 0xdb42538686815f)) (q (w 0xcec4b7897111ae 0x2f2343c4231da2 0xdc456783c50032 0x26045638a231572) (w 0x37407287530eb6 0xcec6a587bb0a16 0x66188842309f2 0x2f656789d306dd))) (q (q (w 0xf161b789bf1531 0x2b5a4c7c99d131d 0xcec34b836d0b2e 0x2b5e0218d36937f) (w 0x32e2790cbe51041 0x199c4e54cb98aea 0x7fc52d8d509e4b 0x108c44b88db09f2)) (q (w 0x236e3428895111a 0x296e4518be51011 0x236c29e86170cc2 0x224c56c889d0ade) (w 0x1a1a46dc895113e 0x14f444e889707f2 0x2272343c89f0a9a 0x34fc6de85971c1e)))) (q (q (q (w 0x72410f820f033a 0x36f444e4f29838a 0x227c00c8ce5112e 0x64460988968033) (w 0x33960e28f2902e6 0x16403d8adf023d 0x640a88ce495bf 0x289c05388a3113e)) (q (w 0x1c8437f86870efe 0x108c567871b1302 0x2b7c0698119110e 0x221c46d80af08f2) (w 0x2bc44a888d01a6 0x37d400181708033 0x1a1e0e281c703e2 0x236e24684990025))) (q (q (w 0x17fc05780191141 0x296a00cc0af113e 0x35d418d4a5b97c2 0x2b7e5dc84368637) (w 0xc02a88c3038d 0xe1c1c183d506c6 0x225c27c8adf0616 0x227c2a88423088a)) (q (w 0x17bc55948c3912a 0x15bc21b8adf1446 0x1dec0a88c429567 0xfac1d985cb038a) (w 0x2acc18583870706 0x15bc4618d3f0b2e 0x227423c8423112a 0x154430b88a30cbe))))))) (q (q (q (q (q (q (w 0x224c18d85ff113e 0x221c44f807f14b6 0x6405788a101a6 0x66057889f0bfa) (w 0x2be5e58e2b0f1d 0x208a069c3eb16d9 0x22ec18dc2dd134e 0x640cf89c29127)) (q (w 0x2b3c4db8ed08033 0x1e9431548c38846 0x10dc56f8a230bde 0xd24dbc579062e) (w 0x305441140358112 0x202252dc4230113 0x1ecc5b04bb985b6 0x111c3968aa70eca))) (q (q (w 0x2d861a084bb0b4a 0x1f7a5bcc49916f1 0x2b7a621c4c9099e 0x236c7594ce58622) (w 0x3ca624c8eb3891a 0x3cae24584971d69 0x1eec39489d110ad 0x13e4188842311ae)) (q (w 0x10ec12c850a90af 0x3cb64e8897b0e1e 0xe340a88d071a95 0xf1c0b981c11e5f) (w 0xdb46098c7f00b2 0x3cb437d876106e2 0x13e423f847110ae 0x2534188833b0d5a)))) (q (q (q (w 0x153c29c85e111fe 0x3cc647180190846 0xf1c0b98f2f0389 0xdb46098c7f00b2) (w 0x3cb437d876106e2 0x108c27c88570676 0x3c32797c3110032 0x12ec4e88aa71da2)) (q (w 0x9cc61a86d50db6 0x25aa799c24b05ba 0x286a79ac66314b6 0x19dc6838a1b82be) (w 0x11c423f8e93071a 0x2d645428ab89e6f 0x3cdc542c4bb066e 0x22ec79cc0dd01ca))) (q (q (w 0x253479a80d71476 0x1ab423f84711e5e 0x238c21188ff0622 0x198c4b586191e62) (w 0xde2798c0190576 0x25ac52d8f3b81ae 0x296e33189411e62 0x3ce2798c4231e65)) (q (w 0x31b2799c3110846 0x3ccc5084c6d85c2 0x108c47f86ad1e6a 0x25ac30c82bb11c6) (w 0x29bc1394f358cc6 0x234c12582dd066a 0x29be00c84231422 0x92c18580b118dd))))) (q (q (q (q (w 0x3ce65088eb11682 0xaec2118a6f01ae 0x6479a866312d6 0x3a4252dc94114b6) (w 0x141c1e1833d016a 0x1d5c3bf844b0876 0x1e843d1898113c2 0x2f3442b815f0f36)) (q (w 0x29c423f831116f6 0x1bda537c4230ade 0x235c22583c3067a 0x25ec4c08a230ef6) (w 0x2d405d87530eb6 0x29bc2f78d510a0e 0x108c1888a7108fe 0x30c445d46f78ade))) (q (q (w 0x43441a80b11046 0x23fc03f8d670216 0x120c51188ca94df 0x1bdc53748cb983a) (w 0x232c3fe82bb11c6 0x2dee21180190ade 0x10ec3eb80b11b41 0x108c5378311119e)) (q (w 0x1dfc3d089e10576 0x40a6d0c0d70f46 0x25ec058877b1a52 0x29bc18885071aa2) (w 0x17bc2b782bb0846 0x2dec06b8da1162a 0x6421188cb0ffa 0x3c425bdc9630ade)))) (q (q (q (w 0x13e402180b50176 0x1dfc13a825f0896 0x1b7457389810f0e 0x2f343d3879b0f46) (w 0x34a6125856f0846 0x25dc16c83c305c9 0xb961398ef70896 0x1b7457389810ef6)) (q (w 0x11fc3ae875312f6 0x15bc2118a4d0a0e 0x34a430d85ef0496 0xb926d0c2bb0dee) (w 0x1b7457389810efe 0x108c3d3879b0f46 0xf0c39e42e58496 0x26043bf844b12ee))) (q (q (w 0x30c412f86c70d9a 0xc5c1728711086a 0x1bdc694861b1b42 0x92c2b782bb0846) (w 0x2ddc467806085cb 0x2acc79b88ff0d22 0x2ec2818b410cea 0x1dfc12f825d0162)) (q (w 0x2b9c4c087871512 0x1e9c3cd87a10f46 0xaec471819f179a 0x140e00c824b0846) (w 0xfbc19b8ac715e5 0x29c42838f370eb6 0x15bc15d84230622 0x28441a482e48e7b)))))) (q (q (q (q (q (w 0x6431d88e309ba 0x258c3368b7b0f0f 0x296e4b4894114b6 0x41c5bbc0d71829) (w 0x2dee21180b11042 0x27441bc8ae30875 0x1b2460a87ad01ae 0x259c2118b7b1042)) (q (w 0x2dee771880095c7 0x1bdc6948ec51e09 0xc0c00c810701ae 0x35c37b89029a53) (w 0x34a43648107155a 0x2f343cd899d0606 0x3c2a694c0190576 0xd0c2234da1844e))) (q (q (w 0x36843de8ddb1406 0xc445bd825f049a 0x39cc238824b02be 0x2ecc12f86d10876) (w 0x1dfc69480b115a6 0x1e8c573898113c2 0x232c3d3879b0f42 0x108c571856f179a)) (q (w 0xd0e18180190576 0xc4408380b11aa1 0x1b466b38ee31492 0x374072873d1df5) (w 0x200436882e501ae 0x18644b3856f1196 0x108c18183430bde 0x19841a1c4dd0032)))) (q (q (q (w 0x41a368c29d0cd6 0x2e43ff8d671e4e 0x2f5457d4ae38162 0x2bee4b68445104a) (w 0x12fc26c83351115 0x20942a8807f1b1a 0x389c34b4b7b9202 0x253c2cc8b7b0622)) (q (w 0x2b8c57d80d7192a 0x25b4211842f117a 0xb744d3882495f7 0x2bee4b68afb134f) (w 0xe0c5bdc335088d 0x30a42a8807f17aa 0x2604511843b0616 0x2b8c12f86c70d9e))) (q (q (w 0x22f25d9c423088a 0x17cc5d989a7934e 0x2bee4b6801915f6 0x42c08380c11de9) (w 0x2ecc79389a69767 0x6457d87ab1ace 0xf541b149a792da 0x259257dc383070e)) (q (w 0x1984368866b134e 0x165c29446d194b6 0x2ece19d86fc934f 0x34a625d83411a8d) (w 0x1b4652d829d0da1 0x41c69a80eb0e75 0x2c405c87f31ace 0x111c73c88f49a8f))))) (q (q (q (q (w 0x274454183790876 0x1ebc06b847f08e2 0x12fc06d80e10f5a 0x20643648c151346) (w 0x351c211861911a2 0xaec33088d1928a 0x172458a4e278032 0x389c78e88b09ce7)) (q (w 0x250c14e8661128a 0x2e22368ca5b0da2 0xfbc2e38f0d0076 0x18bc21a836d06e2) (w 0x274419d82bb162a 0x1cb437f8729130e 0x1f5a2e3c42311ae 0x37043fe4a5b826e))) (q (q (w 0x235c39489d1183a 0x6421180d701d6 0x6ec1444e27929a 0x2b72748c1031cf3) (w 0x370256ec0c70182 0x389c09a87fd1dda 0x3b1647f88230a66 0x20d471380751b55)) (q (w 0x40a6d5cec511fe 0x1ec52d4add95ba 0x36ac411810b1c4f 0xd9453782389b57) (w 0x6415d88231b56 0x3b162dd835c9b57 0x36ae4b48dab0da1 0x36aa771c40b0fbd)))) (q (q (q (w 0x235c3784dab8522 0x12d43878aa70e12 0x1b5436d830d0976 0x108c1398f31186a) (w 0x1bc616e86190496 0x2a9c3718ec303cd 0x1b5436d8985141e 0x30c442a82db016a)) (q (w 0x50a77dc24b0846 0x9cc12e8c7d05b2 0x1b74573898703da 0x92c15d87310e52) (w 0x1bac57381e69e0b 0x305c2388e2083cf 0x79c39287a71e1a 0x1bc407280dd150a))) (q (q (w 0x92c15d842305ba 0x23fc77d88228de3 0xaec47184fd033e 0x341a542c0191176) (w 0x1b7c12f84fb05e6 0x1c3c5478765154e 0x12ec25a8a0f1cde 0x30d436a86d90db6)) (q (w 0x108c30c82dd04e6 0x58227dc24b0576 0x25dc64f88e90d4a 0x283c55386e304ba) (w 0xb6c36a86db130a 0x67c05d882310aa 0x25a415d88e309fa 0x1a964b180d70496)))))))) (q (q (q (q (q (q (q (w 0x26042258e9f12ed 0x1a94618825f0d8e 0x238c211847f08e2 0x35c12589690576) (w 0x1c441858a6491d3 0x1fc78285751d9a 0x2b4c05a80bb0d4a 0x25ac331896311d2)) (q (w 0x137421180d709f6 0x22ec15d88e309fa 0x36ac54285490032 0x29ba532c6d112d2) (w 0x108c31d866d1e72 0x92c59d87fd0576 0x2a141b280191176 0x299436889691b56))) (q (q (w 0x25dc1e48ede951f 0xdc4c08a230896 0x97c47286c70d9e 0x31c0608c3115a6) (w 0x13742118b410162 0x2cec3fe82bb11c6 0x299454783490496 0x25a46d588bb150a)) (q (w 0x37d2532c6d10032 0xc143994a85831e 0x1b9456647339a0e 0x79c50787a70f6a) (w 0xb7407280dd04be 0x2a3e30c82bb0496 0x1b4653285ff0da1 0x5ac1948da315f5)))) (q (q (q (w 0x1524148883501de 0x2c45a04a6580fe 0x1bec709838c959b 0x230c6b4861b1a0e) (w 0x11e44db83110d5a 0x141438848c38846 0x283c4c38d6904ba 0x36ae12584790576)) (q (w 0x5cc0c78c131299 0x3a7e09f83fe9cdf 0x129c68384e30e32 0x108c75782f312e2) (w 0x2b5a38cc0bb016a 0x112c4bb82750792 0x371c2714ad78846 0x62a55cce1d1572))) (q (q (w 0x305440b4dc78da2 0x25da766c9371d5f 0x209c76fcc17154a 0x3b3423c84b30272) (w 0x22fa259c423088a 0x2512146c8b1051a 0xa340538ad31186 0x29e23c82bb0846)) (q (w 0xa3623c84ad1dbd 0x6415d865f0965 0x2ab44794ecd81ae 0x6418182bb0dee) (w 0x15bc46587f1018e 0x108c494878d1262 0x260441d4edf8032 0xc2c408879b0aa2))))) (q (q (q (q (w 0x2acc37b80750e22 0x2064410880f0ade 0x6415d84230272 0x3ac76f84790606) (w 0x20ee76680d701de 0x22bc49482e51261 0x2b5e1258ad69dbf 0x2d433b83471016)) (q (w 0x112c4bb84391c3a 0x1e8436e898113c2 0x1c4418c87a70f36 0x20842b786f71566) (w 0x11e409c8303136e 0x206421180190576 0x3b7c782c0d70272 0x3b34337863b1076))) (q (q (w 0x646e386d101ae 0xaec259483b8606 0x4245038edc8967 0x1fc479788f300fe) (w 0xa7423f848308e2 0x29e421c4a078606 0x1e8447989e100fe 0x24ac5038c170d5a)) (q (w 0x24a449b8c950c32 0xa7400c82bb0846 0x188c1048c12940f 0x325470989511406) (w 0x35a42bd86fb0ec2 0x17bc30c861b0c3a 0x26dc356831114e2 0x19e2766c42308f2)))) (q (q (q (w 0x305c02087a11dca 0xaec21182f90272 0x5cc5c5467988f2 0x13641448439066a) (w 0x1fc08484f90162 0x108c2178ecd1206 0x32544a884790606 0x281c33c8945053a)) (q (w 0x6415d826b0966 0x140431644b38a9a 0x283c4c3870f04ba 0x281e79986ac8a03) (w 0x5cc0e3807f11e6 0xbec5368273043e 0xb7428086e50daa 0x24a449b824b0c32))) (q (q (w 0xc0c15d8423115e 0x4240588ad294db 0xa7415d890300fe 0x305c52f86789717) (w 0x29c5c584ad051a 0x11e418180190576 0x19bc2a684b314da 0x371c14e86d10032)) (q (w 0x288c786428d9076 0x1f4c01c875b07de 0x13e419d81ff0a0e 0x108c1888a3b1256) (w 0x15bc181829d0032 0x13620ffc65f1262 0x1fc0848edd171a 0x12ce14e88f30aa2)))))) (q (q (q (q (q (w 0x1fc425981ff0ded 0x24a4498856f1196 0x6415d8423085e 0x206a0ffc65f0606) (w 0x10e42538001068e 0x26044f0844b12ee 0x15bc388879b0f42 0x6409c8a3b1042)) (q (w 0x26dc135865f053a 0x621181ff08f2 0x4e434c8c8d1035 0x289c4f08439016a) (w 0x1c4418c879b0f42 0x28ec59a856f1566 0xa7400c84230002 0x11e4135865f0606))) (q (q (w 0x60ff8f1703fe 0xcdc0ffc6fb15e5 0x17bc79b850107de 0x108c39e831114e2) (w 0x12ce2b7824b0576 0x394259837911e5 0x24a44988edf01ba 0x12ce1818019115e)) (q (w 0x10e40588d8d1de5 0x15bc38887a113c2 0xa7400c84231042 0x19e678b813908f2) (w 0x18ec32f80010966 0x1b4414e883b051a 0x353c5fc40019b8e 0x1cf62118d40851b)))) (q (q (q (w 0x1b4441dcb2d1269 0x31fc77340018002 0x2604513843b0896 0x2bcc37d86f913a2) (w 0x108c18883f90676 0x285470f46d189f2 0xdc401d851a942b 0x171c37f87650bde)) (q (w 0x108c76180e10e5a 0x260c1b6403b8676 0x12f41f784470b8f 0x10d401d867f071a) (w 0xcec211847f08e2 0x201dc0bb016a 0x672000cdc70bfe 0x7240e2819d841e))) (q (q (w 0x2bce16d8dd694bf 0x14cc6d14b8b895e 0x35062cf8a02991b 0x280a6c6c3e10701) (w 0x2aca6e3c47f08e2 0x2b544b74ab38622 0x167c69b4ad587f2 0x25bc2f783d29a6f)) (q (w 0x30021e9c1e90676 0x1cb455387650f66 0x22606b80889d9b 0x111c19b82d51e19) (w 0x1ebc23889d11506 0x268c06d80e10f5a 0x36e60a8c21097e 0x2241bc88ff1046))))) (q (q (q (q (w 0xaec47184230522 0x1b52044c01912d2 0x108c27d82730a02 0xb7412586190576) (w 0x108c50386f089f7 0x2a3a280c6190576 0x2b3479c89630a06 0x39428088ff14de)) (q (w 0x1ff427d80d701ba 0x22445d824b1676 0x238c0cf84230c32 0x24cc00c89690576) (w 0xab431485068113 0x25ec27c831110ae 0x13ee21188d70e52 0xa4409a8d670ff9))) (q (q (w 0x1ff2281c8351046 0x208c148813515ba 0xd8a378c8231c4e 0x140c37844038806) (w 0xb7c7618f0c8a07 0x12f425b89d1154e 0x26646eb86d50db6 0xaec2118c3105b6)) (q (w 0x64378c82305bf 0x215e45d896911c6 0x92c503ca151839 0x234c51e8eb0942b) (w 0x29843884a8f882e 0x208c2ba82db1332 0x25044748ad30d4a 0x29bc54789630f0e)))) (q (q (q (w 0xaec000885711fe 0x28543fe808912d6 0x644b485031176 0x1bc2044c9330846) (w 0x140c45d86a591c6 0x208a378c01912d2 0x1bc447f8acd1862 0xaec28188bb0112)) (q (w 0x2d6a044c01912d2 0x2ae2281cc17133e 0x39433a86770dea 0x1d1c3b0871915ae) (w 0x36ac4db86d50e52 0x2b4c05d80b50846 0x222378c2bb08f2 0x274c271408982c6))) (q (q (w 0x13243ef46f58872 0x1e1e0a88da28e33 0x387a42bc29d15b1 0x215c04448e9941e) (w 0xaec1a188d09333 0x17fc4cc82930032 0x13ec3c548d18112 0x43406b80eb00ea)) (q (w 0xec55949b7820e 0x2c44db403b8846 0x3ac3a049b78032 0x26dc3f581071ace) (w 0x351c30b853d1a3a 0xa4c4e580b10172 0x404480190bfe 0x252c27c885a936f))))))) (q (q (q (q (q (q (w 0x288c3ac87a51a1a 0xc4421d872113a2 0x3bc39d49d38846 0xa22530c10b1c56) (w 0x1ac0dd873b01d6 0x4d43f98d6714c2 0x14f42ff89d31032 0x1d02537c2930c2e)) (q (w 0x42a547c0eb01de 0x1fac6b38a8f1cf2 0x185c5378adb1196 0x17fc14989cb0846) (w 0x40448019136e 0x36b2465c99911a2 0x24fc4a288b103ba 0xa7430b85470686))) (q (q (w 0xc0c04480010032 0x252c6e584fa8687 0x372c37b48d18162 0x234605882bb11a2) (w 0x23f408380d705c9 0x2c426e88d11152 0x22c477d881885cb 0xaec0cf82e511ea)) (q (w 0x273a172c019053a 0x234615d88a91862 0x274c4588c311031 0x185c29e82e511a2) (w 0x67c14e85ff1396 0x6415d80890002 0x232c18183430c76 0x1bf44b642e59332)))) (q (q (q (w 0x1c6c4e88a2710b6 0x30a42118ae30876 0x13e44e589010676 0x151c4a1853d129e) (w 0x21521a1c29d0c2e 0x209442dc9a51552 0xcec1a188bd0496 0x185c480853d129e)) (q (w 0xb944b2829d1396 0x266404480010032 0x2a145f3868685cb 0x17fc29e8293031e) (w 0x1a1e09c881a8687 0x153430b48cb9256 0x234600080890526 0x252c4ccc4791565))) (q (q (w 0xec6a849b79256 0x108c49888170ade 0x208201dc4f90622 0x11e4368873d095e) (w 0xc0c13580190076 0xd0c6d48423136e 0x22400c8255088a 0xa4c00089cb11a2)) (q (w 0x3c6456a403b8112 0x272c47a83431272 0xec494893f08f2 0x954211844511a2) (w 0x2242ff82930032 0x117a01dc2e50002 0x1be41c48f2d144e 0x1641b88b9b0df6))))) (q (q (q (q (w 0x31bc6838a790e86 0x13e406b850101ca 0x13ec19d824b05be 0x22bc495829d0622) (w 0x4640cf842311e6 0x2b4a16fc0190576 0xe2623c82bb1186 0x22e4459854d137d)) (q (w 0x15b437d87610712 0xc445598a711ad2 0x46404480010846 0x117e23c80190576) (w 0x1bc42e28f050cf1 0xb7c22f84fb9152 0x13f408c80890032 0x117e14e89ca85bf))) (q (q (w 0xb7e044800105be 0x24c437b80d70965 0xa74536863b1b7a 0x6415d811911e6) (w 0x22e2259c53d09fa 0x2acc05383891b7a 0x13f400c81190846 0x6425984fb08f2)) (q (w 0xb7c22f84fd0232 0x22c2000c0890002 0x17fc40c40a78bfe 0x2aec09c808905bf) (w 0x23d2000c0890002 0xb9400040898bfe 0xb9441d40018076 0x53c0e140018002)))) (q (q (q (w 0xd042c3403b829a 0x322436242e5868e 0x190c2f7861f0b3e 0x25ec3d98acf0d92) (w 0x25dc3948aa713a2 0x35c41184bf05c6 0x108c05880b91d22 0x238c00086270032)) (q (w 0x25dc06b8a3a8713 0x1c6c4c08823097e 0x108c2a983890876 0x25ac47f831109fa) (w 0x24cc33489630cba 0x275469843898002 0x3ac6e044b39766 0x13ee05c87fd1476))) (q (q (w 0x111c3218335134d 0x10ec38d8981133a 0x12cc4a6818f09f6 0xe2441184bf05c6) (w 0x1974334896b12c6 0x400c84231266 0xe260b188ff0622 0x25aa259c6d11299)) (q (w 0x24cc000865d0636 0x13ee5c588228637 0xe2445d831b8636 0x3b3422343898032) (w 0x86c14145018676 0x25340c78e011b1e 0x14064b1896b0a02 0x32343d98d311299)))))) (q (q (q (q (q (w 0x25dc03a816b154e 0xb8c28080d7106a 0x25ac4b18823097e 0x1406211865d0cd2) (w 0x62a2a9c1391265 0x224c280c8ff0a02 0x161e1c480011282 0x25ac32e84fb1265)) (q (w 0x250428088bb0b0e 0xe2600080190712 0x168429f87871a31 0x25342f7861f0b3e) (w 0x34c436482e90c86 0x1ca4553897b0f66 0x13ee17184bf11c6 0x12fc27d8f3b12ed))) (q (q (w 0x13ee4b1807f1046 0x224a280c8e90da9 0x62c000866909f6 0x111453288928b0f) (w 0x161e2c3894106f2 0x13fa33ccdd510a9 0x1b7c2e884370c4a 0xe8427084df0562)) (q (w 0x1dfc37189d105f6 0x92c13986d9130a 0xb647388a028743 0x274477b83a105a6) (w 0x62a1d0c24b141e 0x161c000896b0cba 0x161e42a882289ff 0x13fc1c446258daa)))) (q (q (q (w 0x13fe34582fa8713 0x641c4831b1421 0xe2662f87ac8637 0x1b543bd8a9d0b95) (w 0xc5c56f875509f2 0x210c1fb838d0ae2 0xc6450d468b8eee 0x1bc643689768da3)) (q (w 0x192e21d864b0871 0x1bde36082270ba1 0x6405c8d710ff9 0x3b3c3fe47438002) (w 0x25ac3c3c823026a 0x24cc25280010312 0x122c24b87de90ab 0x230e1a488ba90db))) (q (q (w 0x23460c08347160d 0x23a616982d91bf1 0x208a42acf2310a9 0x1d0c49949a7826e) (w 0x2e6c4a647438636 0x14b24dbc0591476 0x2e541e0894d06ba 0x3bdc2cb8c890d8a)) (q (w 0x2c0432185ef0c3e 0x6422282e90d92 0x2b3c47180010c4e 0x208c171842311fe) (w 0x20a452b88ff1cde 0x1ecc6db88bb1422 0x2b9c4e8897b0eca 0x1ca43968aa70dba))))) (q (q (q (q (w 0x2c44b589770e62 0x20d2414c0190172 0x3be44dfc0eb1af6 0x273e24d885d0522) (w 0x273c45d824b0cf1 0x133c26488230fbe 0x2e43fe87431052 0x215400080190162)) (q (w 0x3ac427d46799266 0x2844185831111fe 0x27446db843b1176 0x25dc39887290dba) (w 0x13ee00c842312d6 0x19e427d87870001 0x23fa3a1c93310aa 0x1c6a3c3c933157a))) (q (q (w 0x108c188843b1a76 0x133c26487df0f0e 0x13ec18d80010e86 0xc6e42a89330cf2) (w 0x230c14889b70205 0xc4405888550846 0xc6c06b8acd11fe 0xcec51d894c89f7)) (q (w 0x10ec38d8981088e 0xa444da84230622 0xc6c42a88c301ae 0x3a8218dc16309f6) (w 0x216c41144fb85a6 0x1d0e1718d308cf3 0xc6c414c6051281 0x17f4000431b8002)))) (q (q (q (w 0xfd436240018636 0xf4e2cc83d290ab 0x81a257c4af1035 0x1b1c18c88c3944e) (w 0x13e471a8261085a 0x11224dac24b02b2 0x39446849b79582 0x5641888a1891a3)) (q (w 0x274e50b8438939f 0x10d431c856d0f31 0xfec5f74a1188d6 0x14d42a0893887f7) (w 0x1d4c35c88c2942f 0x13e40ac85090eba 0xf8c32948c38496 0x108c05e4a1b8ca2))) (q (q (w 0x283c4bd8e8c817b 0x29b62fb8a1e94cb 0x56418889cf939e 0x29e620c87c294df) (w 0x1bc2547c2ff1c41 0x178a378c4bf05da 0x18d43ef8cbb0b66 0x38c3784635891e)) (q (w 0x3940bc89b68de3 0x1bc612586f0936f 0x2892028c0510a55 0x2a7641e8a2580fe) (w 0x81a554c74709c5 0x25ec582876512ba 0x56427c86d50db2 0x26746f14ab98496))))))))) (q (q (q (q (q (q (q (q (w 0x1bc44114abd944e 0x2b0678f852a8de3 0x4c004800f0e81 0x2b5e4868792959b) (w 0x16246c14add9266 0x14d429b88fe95bf 0x16240f985e495c7 0x360c6eb88ba9717)) (q (w 0x129416888231716 0x217463c85b10b26 0x2f9e334818a9717 0x18e2378c6f11175) (w 0x854231819715be 0x103429383530fbe 0x164c5c58d770a4a 0x217432d8c790b62))) (q (q (w 0x103608b8468832f 0x10322c9c5b31ac5 0x18e42c481e309aa 0x1ff450986350fbe) (w 0x217422284dd027a 0x103665485930bfa 0xc2c22383351ce9 0x288c411843b097e)) (q (w 0x99436386cf1302 0x24343fe80b90572 0x564211840d1266 0x17f447f896b140a) (w 0x25ac50286f115c6 0x83c2f2440d8bfa 0x1ff416485b516d2 0x103431b8add027a)))) (q (q (q (w 0x17f447f885d15c6 0x23fc4a0819717ce 0x65e57185fd140a 0x25dc21c81391d35) (w 0x1ae44c08a23007a 0x12b43ae87530eb6 0x2ae4716420f8846 0x38b226ac2dd081b)) (q (w 0x92c16e8e1f1392 0xb342dc8d828b27 0xb9454c45b98592 0x83c4c0847708da) (w 0x2d405d84230ea6 0x17962fe8162841f 0x23fc32d890d0471 0x17944b589331046))) (q (q (w 0x31c46aa46358bfa 0x274c366846d0eb2 0xac4101824f04c2 0x287c18b8319056e) (w 0x2a62101c4f902b2 0x3a6c0208c7f138e 0x24cc56b88fe8c6f 0x11b463846f182c6)) (q (w 0x27444bd87970872 0x10410186b1141e 0xc5c3138a9912e2 0x13e42118159143e) (w 0x93c3384203856e 0x1d94130876b18fe 0x1ca43968ae714ca 0x243627c81590e62))))) (q (q (q (q (w 0x31c43498e7d12a9 0x274c6aa861f1086 0x93c58287591b3a 0x4e413286990d9a) (w 0x2a644b882030082 0xc5c18c8627121a 0x13e42118159143e 0x2e546948c708083)) (q (w 0x99474387970562 0x1ca42368ae712f6 0x1044bb8b830e62 0x189c2118a1f062e) (w 0x10625684f902b2 0x1c5416b869d0221 0xffc30f87051456 0x1ecc27183c70e26))) (q (q (w 0x2a9c09f87650e8a 0x25dc394872d1302 0x212c31b8317086a 0x2ec05a820f0272) (w 0x24cc256813d0082 0x255c2e284230cd2 0x1bc427c815911c6 0x65c4a6826b0c6a)) (q (w 0x1062fe889f1282 0x22ec1258ab90b0d 0x227c4a0894d0082 0x10630281970bfa) (w 0x10602085fd1101 0x190431e82d71729 0x80e0ac8b2a832f 0x83e125885b102d)))) (q (q (q (w 0x21e419d885b100d 0x384c073836887ff 0xc442118ac71446 0x5cc5e7836c86d3) (w 0x329c2bf8aab07e6 0xf4683867d0ede 0x1f7c4c086ff0b66 0x2b3c247871b0e42)) (q (w 0x189c5098a110c72 0x1ff405a80bb0b8a 0x1adc2118a6f0172 0x143c2b68d45129a) (w 0x97415882af1dee 0xc443ad8aa10bee 0x255c47183690d9e 0x260c70943f382b2))) (q (q (w 0x18f458785a90ee6 0xfcc32d896b095a 0x35142fb85ef1dee 0x1ecc367875b1542) (w 0x238c4ab85c506d2 0x29bc05a80bb0622 0x12fc5bd43698846 0x25ac41187290a52)) (q (w 0x16e43ce81930b6a 0x19a442e82af0592 0x30941ee852487e7 0x78c08b87df0b66) (w 0x18e409585891952 0x19a442e83f31426 0xcdc2d543f38936 0x18842528645088e)))))) (q (q (q (q (q (w 0x8a46538d171aa6 0x61c02f8aab0fae 0x19f43bb86ab0e72 0x1ca43d680e71a0e) (w 0x8044b586b10df6 0xabc16485b90f3a 0x217447189570b8a 0x2d405d831102b2)) (q (w 0xda4499849b0cd2 0x108c53780b90ffa 0xa84653418784d6 0x5cc0c98aab03c6) (w 0xf419a867d0a5a 0x129435c8981088e 0x1e64279875d0ea6 0x15b42c485df0ba6))) (q (q (w 0x255c1f981870c72 0xc440ac885d11c6 0x19a405a80bb0162 0x1ff41b489330936) (w 0x14542118a6f0172 0xabc3ce8624830f 0x161a19bc24b0622 0x15b43cc875d0dba)) (q (w 0x22ec12583370c72 0x126c3348311030e 0x2e43fe83691266 0xdb20c3c42314de) (w 0x260456384471bb2 0xcec6a287530eb6 0x19a424d8187129a 0x2e43fe83691266)))) (q (q (q (w 0x20a4211831114de 0x1042fe889f1102 0x1ae44c0803c8083 0x2eac6aa41879a0e) (w 0x26c1088246866f 0x292477643698142 0x22fc5e58db50e9e 0x321c5b58c7a87e7)) (q (w 0x5d433e8ebe891f 0x2abc628803d05f6 0x26144c08b050dca 0x98436386cd141e) (w 0x108c12586d105ba 0x93c74a450f82b2 0x15fe35786c704c2 0x5d457c8701153d))) (q (q (w 0x9bc4bb42d985b2 0x1b1c50789810dca 0x19f475f825d14ee 0x5641188423136e) (w 0x2be2137c2d90496 0x3940bc83a10d62 0x12ac253868b1a0e 0x2ec313842304de)) (q (w 0xe861188303016a 0x1cb22c3cb351261 0xfdc224859f1a12 0x108c6838ee51086) (w 0xfde23684ad0606 0x162635887290079 0x1ebc35c8a830079 0x16846a0403d8f6a))))) (q (q (q (q (w 0xac42f7803d0c7a 0x25ec3ce850b056e 0x11b409c83f70b12 0x8c4211843508ee) (w 0x12b40ac848f04de 0xfde05d80b50606 0x1e74247c6e505f5 0x19f41c68ebf062e)) (q (w 0xc0c05a80bb1a0e 0x5e45588db68b53 0xb7416c85a901ca 0x16641c545a98462) (w 0x3a1c17087c68717 0x3b6c22345b585f6 0x211a2dcc17d068e 0x174e14c85cd074a))) (q (q (w 0x2c9c3da85f708c9 0x25bc21a85c688cb 0xfe42118ad50676 0x200409a88268b8f) (w 0x189650d8d008bbf 0x174a31ac85b0fb9 0x1c84573877f1d0e 0x192c2e9c2310e4a)) (q (w 0x251a31bc4bb096a 0x158c2b28c4b0ad6 0x2f61fb80bc8ad7 0x25dc705824b1dc9) (w 0x27444c08139086e 0xf143a38745067a 0x12b4181842306de 0x15c41228e8a86df)))) (q (q (q (w 0x341c33b8ee50ae6 0x162422389770f32 0x27444c0899d0eb2 0x564211871b0e42) (w 0xc0c05d826f0622 0x12d42d44245816a 0x39c7098e06878b 0xfde21a847708da)) (q (w 0xb542d4c05b15c9 0x138c25584a71c42 0x2a244ec83f7086e 0x1dec3be878313a2) (w 0x191605a83f90846 0x1c0c37c8153030d 0xfdc2cf8847071a 0xa642e8847708da))) (q (q (w 0x189c211864506de 0x2f41fc83030462 0x321c4fe8c4a817b 0x2f611884ad017a) (w 0x61e2b88bab1909 0x6b4223836b0531 0x1ec435c8a830efe 0x1b1469687b50f5e)) (q (w 0x27a20c3c231030e 0x15c41fa8c8512fa 0xf342cf8ba286d7 0x2cc443a436f87de) (w 0xfde2cd8e60879b 0x127c2078087077d 0x1c62207c58d0646 0x126c2788787196e))))))) (q (q (q (q (q (q (w 0x25ac499865d11fe 0x17f42f288230472 0x11de38c84f088db 0x8aa2c6c15304b9) (w 0x24c165422b84b6 0xd4c0ca805700d2 0x1a603e81051be6 0x20d4165c0c715fd)) (q (w 0x1f5c20c899500d2 0x111421782af026e 0x208c45d84fd0c76 0x19164ed826480d3) (w 0xae43fe849b00d1 0x143c41182e30c8a 0x8c4471895702b2 0x58c499896311fe))) (q (q (w 0x10444f888108da 0x143e2fe88290bfa 0x1bf469689611cf5 0xc642bf8a27133a) (w 0x287c0be85730ae2 0x56427c81b7066e 0x8c447189570846 0x25342cc8881113e)) (q (w 0x1042fe89630a1e 0x108c31b417d88da 0xd042e945718c4e 0x26044ce84471a5a) (w 0x34b22bfc5990e36 0x1dac243858116a2 0xb846a9867b0e16 0x19ec0bb81aa890f)))) (q (q (q (w 0x16041c0876b00b2 0x1dfc22385cd066a 0x1ec41f586b91506 0x34c45b687b50f5e) (w 0x10e418583a7090e 0xac42b8857f0876 0x189c21182b9056e 0x111a243c5990462)) (q (w 0x174e4c0899d1e0e 0x174c37186c70b69 0x15fc21d8439074e 0x189c21185710b72) (w 0x308a2b8c5990462 0x16d65b0864502ae 0x4ec1c0807d0fad 0x111c14c833507d6))) (q (q (w 0x1b1c36689810efe 0x11cc2da82e11b3e 0x10ec21c830b074e 0x189c21185b90afe) (w 0x23fc11888e312ae 0x121c2b881890b32 0x58c287894d02fa 0x227c44088e312ae)) (q (w 0x17f44b1846d11fe 0x12ec1e2417d8082 0x238c4ab806904de 0x2e43fe80b50176) (w 0x1044b188811052 0x24cc24d846d11fe 0x5f405c87fd0bca 0x972034c5fd113e))))) (q (q (q (q (w 0x1b944ce8a0f1602 0x208c17182fb0dc6 0x34dc32143a78312 0x26044ce8dfd088e) (w 0x12fc17182fb0dc6 0x108c28a80691046 0x11b4440823111c6 0x2d405d804112c6)) (q (w 0x1a62fe889f02fa 0x1e142528d790531 0x2bac35786b9157a 0x8c415b82b10456) (w 0x2364698422b8b32 0x8c42dc867d1aa6 0x8ac1d381530312 0x24cc24d8069129a))) (q (q (w 0x2ec05a87fd0bca 0x108c236817d0172 0x8c444f88e312ae 0x17f4440804112c6) (w 0x2204537882880d3 0x17f42118069113e 0x283c580825e82fb 0xbec37186e5133a)) (q (w 0xb744ed825e8313 0x1974383422b8496 0x13f441181391266 0xe9e05c87fd0162) (w 0x17521e2c2af1052 0xe841378933094a 0x2c442e88e312ae 0x2e43fe80b50176)))) (q (q (q (w 0xf144b5426f92d6 0x1042fe817d113e 0x1b2401e867c8743 0x1b142d0861f1d7e) (w 0x914567836b030e 0x108c4a08823097e 0x2ec47189570c4e 0x8c41b7825b016a)) (q (w 0x2e44408963017a 0x2f603288e4807b 0x1a41d086050079 0x17f444f817d0082) (w 0x195c67d828a807b 0xbbc2de819318c2 0x25041d382cd0592 0x2e43fe885d0aba))) (q (q (w 0x20a20c3c3650c0a 0x22ec4b1888104de 0x1a40be896b030e 0x61e2fe8041113e) (w 0x24cc235865d0b21 0x250418884b3063a 0x171a0c9c94d12c6 0x18140c942459e46)) (q (w 0x1dfc521898c8327 0x25bc3ef872d137e 0x286c2cb84a50992 0xb341778d830ca6) (w 0x24cc32e849b0326 0x8c442e8423048a 0x2e43fe80b112c6 0x19e20c9c26b129a)))))) (q (q (q (q (q (w 0xcec0c988bb0496 0x1044b58187129a 0x227c0be80691102 0x54c36040698bfa) (w 0x2c0433e85a104ba 0x283c6fe82e90c86 0x1b8c3728981133a 0x8c425f82e305f6)) (q (w 0x258c05d80b51046 0x108c4ab88e31102 0x5f40348041007a 0x235201ec5fd113e) (w 0xa4438e40418196 0x5f614b8f1480d3 0x355a0c3c29d06f1 0xbfc12b41938cd6))) (q (q (w 0x95e1818698848b 0xb52137c48308c1 0x158465c42978602 0xb562b0868e859b) (w 0xfda172c30105c9 0x56410342e98ac6 0xbfe2528192840f 0xc062cc84651a61)) (q (w 0xc7609e81390fb9 0x21b5cae1115d 0x257c00043a191f2 0xe862a883a0874f) (w 0x2a121e2c32d0a25 0x199c57443f781de 0x119615c822a88c3 0x11b65138b05040d)))) (q (q (q (w 0x22239c2e50a35 0x146a243c40b0802 0x37cc08344b3997e 0x43422083808a1f) (w 0x11de1eb84768883 0x21b428dc4cf19f9 0x197447f878708ee 0x336462244779266)) (q (w 0x1e74358455d82f6 0x2be47238ebe8ae3 0x1c408242d985b2 0x16460bd872e8aff) (w 0x221c2dac0b90fc9 0x1fac05c888c8b73 0x174e05c87f48b8f 0x33ba01ec6090079))) (q (q (w 0x175616e85a7156a 0x3a7212bc34704ad 0x182626488a70026 0x158c2b28cff0c7d) (w 0x89c36145658ace 0xc6c01e4637845a 0xcb201ec5fd12ae 0x303a18dc377075a)) (q (w 0x4dc3ed432d8522 0x192e06b8db686ef 0x1d2a32dc07f11f9 0x3442e86798c02) (w 0xa22345c011000e 0x12fc68f468f829e 0xbbc14546938d92 0xadc116822a8d33))))) (q (q (q (q (w 0x23841e58c9a8d3b 0x3a121e5c44d13c6 0x82c4bc46ab8cea 0xf2e1e589e30892) (w 0x50e0ac81530285 0x29020d2c1530349 0xb746db8d6f0dae 0x26741e546b7895a)) (q (w 0x92c0a143cb9302 0xcba0a1c26b0232 0x1a5405f46c194b2 0x3902362c3030ce2) (w 0x10ac22446d18856 0x203a378c6c51d36 0x8d43df4701826a 0x3ac51d47058462))) (q (q (w 0x108427747078522 0x1c4e0728c5a8e17 0x2c40d68a7504c9 0x1c56085810700b2) (w 0x280238cc0370f8d 0x276c44d471d807a 0x1c762fe871c8e4b 0x812397c24b1135)) (q (w 0x324c70b4739944e 0x35543ae86b915ce 0x5ec12581591186 0x1dce573889a8ed7) (w 0x2c1c13a85f50965 0x1e1e6de88508967 0x304a3cbc4c918f1 0xc54285479982f6)))) (q (q (q (w 0x2f6c609450b82b6 0xcec4c08a27089a 0x211e29f8dd09087 0x1da22aec2ed0ab9) (w 0x90c0e347738ee6 0x1ae40bd886290b7 0x229e26784f490c7 0x38c4c986e11481)) (q (w 0x87c04f46e185da 0x8ee11d81e29187 0xe02368c6d10d89 0x17c41e948d580fa) (w 0xd044d841e983d2 0x82c2d543d38b36 0x1664696420b8c7a 0x53c70287908b57))) (q (q (w 0x44003800d029a 0x238606e8e3e91b3 0x24362b18697128d 0x25562b085631ccd) (w 0x304c35e82090b59 0xc7a104c90d0d2e 0xc7e1b9836d0036 0x1a4433a842b1d2d)) (q (w 0xdb41b9801b00c2 0x186181833b05e6 0xbce3fa81351035 0x320c1b683a518e1) (w 0x10ae05286c4874b 0x16b64a8876b1289 0xe2621483891455 0x972214c4bf0dc1)))))))) (q (q (q (q (q (q (w 0x1a9c0af81cf0562 0x39477b81851bee 0x2b9c54f8c5104e6 0xe920e7c24b0dba) (w 0x190c5b08b95061e 0x7a419d8c3d12f2 0x1a9e72187530df2 0xe9418783151c5d)) (q (w 0x1ebc3b186970b4a 0x1be43a98ef70d4e 0xe240f48e430d8e 0x92c25682dd0d6e) (w 0x330a1c4c4f90676 0x133422943a58622 0x24b409c881c8d4f 0xd3c29f852a8d6f))) (q (q (w 0x254c1fc89548dc3 0x185c13e8652921b 0x17e450f427d899a 0x25560ac8311085a) (w 0x31ec3ac87a31629 0x25862b3856102b2 0xf7c67c8c2d0b7d 0x193c2298db905e2)) (q (w 0x133433086170ca6 0x25e658a889885e3 0x1adc4bec0f317f5 0x1ade48e88b512be) (w 0x115c16884a50c85 0xa546df49838506 0x261c3018978931b 0x159c2b086430f5a)))) (q (q (q (w 0x256c4c682d10ac6 0x255c0798b190bfa 0xc4464e4567916a 0x24742b386b692f3) (w 0x26c45148c7a8acf 0x2e622b1c56302b2 0x14ec29246b78462 0x264e59187e2931b)) (q (w 0x1ffa4dbc17513cd 0x11d436249bf826a 0xc0c33b87091d26 0x24d43358964938f) (w 0x1e9c739863e93a7 0x8ac3638ae7133a 0x276e30c824b04be 0x1e9c5ac84df182d))) (q (q (w 0x278e3638ae7133a 0x245432f88cf121d 0x1d943bc87b11856 0x24244898c13144e) (w 0xb4430b85ff0bfa 0xa1c48281730376 0x3ac416890b0512 0x1d2c47787c90e0e)) (q (w 0x1d403f807b00d6 0xba2383c8130526 0x1d946aa869702ba 0x112c394872d12f6) (w 0x18b473285f10c36 0x2d924f3c33b0ade 0x210e19d88431892 0x1e6c3a98ce713cd))))) (q (q (q (q (w 0xd0c48584f91086 0x180c4478d6110e2 0x241447788c50cc2 0x319a1a1c26b14d2) (w 0x210e3138c21133e 0xa32462c56f0b99 0x34ca0bfc2eb02fe 0xc4c50c428d897e)) (q (w 0x197466a42eb82ae 0x27f66dc835e93cf 0x2242500c48b09e1 0x248a508c88f007a) (w 0xf43a54a138e3a 0xd2c2294a1b8c0e 0x28ae4bd8c829453 0x28a251dc3111905))) (q (q (w 0x132c67e4a298996 0xc1c6518e749483 0x4c0048cc71d5a 0xf44204a43801e) (w 0x26d2524cbbf108a 0x1e2c452873b0172 0x1cdc3c4878f002a 0xd7a452c0ed01e2)) (q (w 0x36524dac3d5001e 0x131c5004a598996 0x16ec1aa852494cb 0x3dc07a830694d3) (w 0x15dc2b78b9294df 0x2a162668e5a94eb 0x25ba298c5310a49 0x1c9e2118a3b0e4e)))) (q (q (q (w 0x25ec3b181a10a11 0x16645a987ad0f5e 0x6862b784f9176e 0x2a663e0807d1119) (w 0x1bc22c6c2c10b19 0xc2422946d18da2 0x1834285873a8de3 0x2ac639a82bd136e)) (q (w 0x9743d4c7a90c7d 0x1cdc12582dd02b2 0xaec14a829d0f12 0x1cec2cb86190f1e) (w 0x17fc293874d0c06 0x2ad629a85fd17be 0x22de16e8619116d 0x261c276846b0e21))) (q (q (w 0xbec27f86e507d6 0x1d3c26686610292 0x203a0a4c56f116e 0x167c16a4abd8272) (w 0x187c31086430b42 0xb5636484bf05c6 0x1606361876f0b01 0x244a2d0cb0d120d)) (q (w 0x180c44785fd1ac2 0x243c364c5ff1212 0x1dbe29e88710a6a 0x21c256bc5fd1225) (w 0x33dc6b08649189a 0x17f448486171226 0x180c44785ff0ede 0xa5448a8dbd121e)))))) (q (q (q (q (w 0x2b7604b82888edf 0x210c4388dff1209 0x204c48482bb1ac2 0x223c2fe89130bfe) (w 0x16823b7c76f0c06 0xa543b7890f17be 0x1c409b87c88edf 0x3ac3a58813021a)) (q (w 0xa5407787ed0082 0x66a020c813026a 0xa1c1448215174a 0x168456fc29510ae) (w 0x42a020c76f0082 0xb32383c2950e0e 0x24223b7c61d0c36 0x1b244384ae38bfe))) (q (q (w 0x1b26020890f0e0e 0x383a383c2bb05f5 0x2f844384ae59a72 0x24244218d61122a) (w 0x1a5a57fc2bb0bfe 0x2604513844f1892 0x8c447d444f8676 0x210c1a189148d2f)) (q (w 0xaec57f85ff1212 0x2c3448385fd1226 0x35c07989051026 0x223c020890f0d92) (w 0x14aa020c2950c06 0xd0e422834f029e 0x226a364c1350fc5 0x210e12582bb13c6)))) (w 0x212201dc54d0075 0x2efc616878914aa 0x1c00686030f1e 0x278e2fe88610022)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,92915846799445),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(12,761166616981053492),(18,8117526773515532419205),(19,8560118009301034123397),(20,108314244595845),(22,8117526769116613157012),(26,59243748473242993550229637),(29,9187564017384435294371),(30,16979255381),(32,136903426236500),(37,122060220301447),(40,1044962120431755399),(48,59489890207579233004888689874076762128),(52,1044935730206638215),(55,69823878703367138647023751),(57,7674750854955835465861),(68,136902620250184),(71,8154397711225463095432),(75,1121523314164293729),(83,136901412290614),(87,60755311648188494861353012),(94,1116972981668618372),(105,63171060056826333945643056),(109,172884213733421723996520405304915253436447),(115,12101455965657785245703),(116,51509329287318229683920250671667920900),(137,9408956494009484419229),(138,986374640124461203),(140,1491011),(143,30528771538038851413549064),(146,1035950524204638342),(161,421967749017621098016838501415330152333316),(162,1153061707440685271),(163,127008023060627),(164,22747128357464108040748162113431943520112165167152),(165,1153054010859307153),(176,10773348923201055662084),(177,2031713),(180,13614260143428863828028),(183,810742502202318980),(184,1026919682631049348),(190,110513066680477),(191,38387896273771052065546287),(193,886453927976544622506294968343),(194,10847144907794660253702),(195,136902687924374),(196,38386863039906499495591956),(197,2031840),(201,1121528813467713737),(203,7748194942240954539450896461873196),(204,1013429776952729733),(205,1035923583082487942),(206,1035927981732978822),(208,38388006967746293205286953),(209,7261914757906635710466344683380773),(210,89462466222551896017911816),(215,1153054010859290769),(219,33249260523574189116170278),(220,1400681610680434729),(223,37783101291044110716018729),(231,589386673847065438610858651662851745628200),(235,12544240880419607224340),(238,38388006967746290856157237),(240,1396207702229049397),(241,102266259734690),(243,71946493676245762537683182017566621702),(244,4685981958111276752969),(246,15385147558008279416877),(250,38388006967750141495722032),(251,633901471333153050184327495884),(252,779213455781740692),(253,114860497212369227316109380),(254,1067474069576982676),(255,15348145979623324852294),(257,267425577257171169380632272937),(258,886396201694690895436865437737),(259,7261835529744121302002566739337220),(260,3992146471252161624255490651304732565120294978),(261,7748786679091591283086777245089855),(262,130870278536229392593764366),(263,67703388065141287540940853),(273,1387177408666705956),(277,4685743240939995267092),(283,4685909891720541560854),(284,16644276255),(285,8892168410377017901201),(290,30225949719762040749342724),(299,255041944849045824154621853700),(310,1148557009174143198),(311,4612068857384486019092),(318,633902378322638640888633811095),(326,12618144951404469870623),(331,262470492369558262365773406226),(332,1657386792661942313),(337,1535760461839237140),(338,126035017979635242799349786),(339,9445872506202152755387),(340,1135011022027194523),(342,31133566511758590756855830),(355,851279847053607069),(356,1139514621251829917),(357,990895282651799685),(358,309519165997544756919495245870),(362,945824577578258403048146092063),(364,402913099930017104501879787373371544715268),(367,16710926366),(370,262474421489161483201370275844),(372,279808000370424893023302664236),(373,210474592351280099663320088581),(375,1148522920622260386),(376,77078208514932941027475639),(377,15436316774),(380,4686035998007800537158),(382,80273342496835),(383,1121528813467541599),(384,38387564200847577482453030),(385,67),(386,224307217989731),(387,887298196832829572),(388,896305396087570564),(397,954878033323925636),(398,1278049),(399,812186592452325406393152118854),(405,1026937276964864197),(406,9408663730893022838934),(407,1026932878649892996),(408,1026937276696404100),(409,70126110207823037634510980),(411,34156213174254881670037540),(417,1044962120633180246),(420,136345280765975),(427,122060220784775),(429,1035945575865450695),(430,963883583378350214),(431,1035941177416278150),(432,1035945575462789254),(433,1035945575865442438),(436,72543223797123918272233608),(437,15033876534),(439,4685981949314176983088),(442,37783101282021519170609160),(443,139647641436191),(444,110513268007062),(452,172884047579961869799550168332800952295477),(453,15680304481935450497072),(454,15053020595190753755202),(456,923326993851793540),(458,932334193106534532),(460,31132127521588059002183716),(461,986377388634980484),(462,119860593524899),(464,9187527980335105744968),(465,8892344073304956797065),(466,126035128889805808591347785),(467,1144007222541082709),(473,1121523314164293758),(478,138554573168781),(481,1657386792527716423),(482,584377824689800799288105926788),(483,1612345298024800335),(485,68623971425745345577507974570825662468),(486,15033761832),(488,7933005284632488460420),(489,13208377720165559361615),(491,140752589652175),(505,9371851314135160569910),(507,75264155630653003640676503),(509,12101501001654058950673),(511,569503196165815055808589086760),(513,42540468476323464228437028212485521542),(518,31133566480219647456485417),(519,9335083938325132976273),(522,8892253978219175354504),(527,115154353777909426801123369),(532,69824827285535),(533,3099179117818564100100),(534,30528992813381748808515604),(536,1153054010859290829),(542,108314244481157),(544,68916926115773679280783496),(551,8377269068681075484414153811632150),(559,140754200109225),(560,1139547610493493417),(562,4685720721842011086868),(563,140752589643931),(566,8621046651157975999391358970568708),(569,59485103001838242485684987619474292740),(571,1148557009844174920),(573,314473646016437487651898409001),(576,9445881514498637349038),(579,1013429776953188485),(583,228702579818544),(590,959379434061930644),(596,119688342092277903713206338),(599,1035883995898568791),(601,31133049903827740552118294),(604,519972560685230346670207241320874834755615),(618,38387195256953955764576297),(620,70126110207819738898407560),(637,1819512527802261548),(639,4169450593402741030960),(640,1400666216913584157),(641,38388006895682650913603639),(645,13134536697924534214661),(646,64987326793604341106286724),(647,1116993873194958982),(653,1153061707440578761),(654,108207052178234428816678950),(656,8597223188072423153814),(664,1121527164602982598),(674,1153058409174081720),(681,16644833311),(684,9150634525732254580777),(686,314470925933374876084416536598),(687,1531274456680013892),(689,3948067158065498464297),(690,572015982051573810),(691,7181353014),(692,13245334270803194994789),(693,8486011239493997764656),(696,10957820880733260390441),(702,13429734148748914294828),(703,82473305383045),(704,307042076882518952194490089516),(707,16107962480),(708,15348082927576656674823),(710,11363757328498919055401),(712,255041945254959779763485745174),(713,38387195184879868917915677),(714,1135037413527748780),(720,15034122324),(724,99136086609449551411879943),(725,14093884491596093415511),(726,628943061603883831368224251945),(727,13503584176538181550126),(730,6715317451105015078933),(732,6715425576530815139861),(735,1080995317645164718),(736,1144046262788145326),(737,1144045712428294318),(739,7379508363184359145493),(745,8486204891529061244949),(746,4685936917164583174191),(751,17046929534),(754,2072673),(765,108210298332287599078989862),(772,77077323039681759478710324),(785,13208364209366475923529),(786,9445881515601101832366),(792,37783433323425291303231529),(794,47151317081283818200383516),(795,1842034377115516977),(802,2287666510257906286612),(805,1396198906136027189),(810,9445881516150522241214),(813,1080956828496298056),(824,1751936540138848260),(825,136897519493157),(826,1769950938648330244),(827,1787965337157812228),(828,1121476580557750356),(829,1751958533056086060),(830,1823994134176776196),(831,1842008532686258180),(832,26296424243129542303277076),(833,15385147558010427047996),(834,8412616116498780954676),(835,15435874401),(836,1044949476249731241),(837,1335380),(838,314474552673922235021151223861),(839,101167352012950),(841,14094852773211485233174),(843,38388006967746290587762729),(844,9408663730892821512342),(845,9297839136966555172918),(846,4685981931720245878804),(847,3318043),(848,3318049),(849,3252517),(850,614056042328513177039824937013),(851,140202833797318),(852,3252519),(853,49183504813245866964854251157456994308),(854,309521885785499995704404811836),(857,1445681871416770568),(858,118209782030471),(859,34156213174254881468891177),(860,3547433),(861,14352044320389790793794),(862,14499618272979467206722),(863,1783483730447679532),(864,68916446482412814499717262),(865,1842030525603495980),(866,3099179116718851145732),(868,98966515908639),(869,11400650838089163833364),(872,6936816843473492701227592122941444),(873,4612194980714644938793),(875,3137847),(878,3547447),(879,14942340130748496445506),(880,1040449724912836774),(885,3547457),(886,3252549),(888,8191322731717166416004),(889,1026940575633997924),(890,29319919527918515348176916),(891,1000366777087442415700165476396),(894,13208440776058035019846),(895,3481929),(896,80273342496797),(898,92368641335345),(899,1441220604396478512),(900,14610298737421724516418),(901,594279229125681128751108784272),(902,1148550411231920335),(903,1878068121400131634),(904,1711436585126035509),(905,11437373169107428777991),(906,55616121995740172823896100),(908,51178016225478991900676069276831260692),(910,2072663),(911,8412616117598292582454),(913,314474553079768617940953825316),(914,30527664611779644701933609),(915,32644797613789417134792777),(917,4340750129734131392958632408031262),(919,11363649245956488470569),(921,588028202835370778104799794103038349844486),(922,80273342496875),(923,756685010740740136),(924,1022569606016082725675769102377),(925,1026900988382969956),(926,31133566520768538924982345),(928,900800198816596040),(929,14093884491596093440031),(932,15033860148),(933,954843394345042004),(934,1134987379439861884),(935,1143994578694602878),(936,1080944183911415920),(938,15385071001765033975876),(939,3449189),(940,3481957),(943,255046176679849920946541740040),(945,3449191),(946,3481959),(949,3984960646211910934569),(951,37783470270965980770877486),(953,13245217141474728493097),(954,963850593599782998),(959,3481969),(960,12349259909),(963,1148554810351706214),(964,819735405523927094),(965,1035908187637710950),(966,1008886589873487968),(967,810728206269186100),(968,657604719426961424),(969,2031772),(970,309519165997544756919897989124),(971,9445881516150925041883),(972,108202661339699891323461673),(974,15385039458423552778281),(975,1085494518890438791),(980,1391682112034029630),(981,138548934582325),(989,31133566489239492302766102),(990,51177427936563469212387987540404125700),(994,9482774990001538523286),(995,51177427936563469212387987541813526534),(1001,32644723813294625893433412),(1007,136354073264332),(1011,2535605765745535260714062871642156),(1012,1153061708514468047),(1020,1121528813937500344),(1025,314474552710761668426156384304),(1030,1153045214430625887),(1031,80273342496798),(1039,12544240884268233564233),(1044,16980574308),(1046,1035946125218201747),(1048,1945624866401779772),(1050,136351724003460),(1052,89469698030819364701544465),(1053,16913268860),(1055,77078319244940828349309135),(1057,38388006913699796054614057),(1059,1040445876622377129),(1061,13134545706772720951337),(1063,18740379584593130716053524),(1066,168798831488399070400004514319924462108700),(1067,136905372737705),(1069,72846340749786860317974664),(1071,1153061707843379407),(1073,1072164276793168497290850508841),(1078,1139547060267884750),(1086,309521886043794948981476966473),(1093,314473646385412919117069566022),(1097,1116992771669549141),(1101,11363649245956354228265),(1106,345765104721474054072374532804511806816341),(1107,1153061707440586959),(1115,38388006967745190941876272),(1121,936828446616649777),(1122,13577366650333441073200),(1123,954862087519248519),(1125,15436873830),(1127,13577366650332836864017),(1128,3800421137435417001991),(1129,1085491218744918185),(1130,936859236700815505),(1131,12618036865013211799574),(1132,828759099802148880),(1133,1013431426018943123),(1134,1153061707239080118),(1136,14647106643980540108804),(1138,136349240836228),(1140,262463237929061735117369688068),(1141,8301958157414907936913),(1142,8855473082259450224692),(1149,38388006967746290587762736),(1158,1657456611449118793),(1167,1396149973305188390),(1175,9371594577064925405193),(1182,12618144960200965808201),(1188,2150098843603384418180325745795078),(1194,30528992889953937791459348),(1196,1612356293946564646),(1198,13134536697925339521029),(1200,563008784071827497),(1207,12618036868861838114889),(1208,12618036870511105556559),(1209,1720444885033271358),(1210,14093884498192558907423),(1211,1540282755446382614),(1212,1603340297994674249),(1213,3416421),(1214,140202833797303),(1215,140202162643142),(1216,3383639),(1217,945851176566060885467527635054),(1218,3383607),(1219,3416445),(1220,1589839396126556220),(1221,37783433354953239219109968),(1222,1121527164602753222),(1223,15237582629114559127614),(1224,8117549263472565567628),(1225,12080873524),(1226,1013431976714641553),(1227,1396149973036736534),(1228,37783101282034714451525705),(1229,1531274456680013844),(1230,3383679),(1231,3137917),(1232,38388006882168002063015965),(1233,4686035995259021262879),(1234,12617964806318856790047),(1235,2031633),(1236,1013428127551529110),(1237,3121521),(1238,38388006967749042118557776),(1239,1482876),(1240,1612349146651205702),(1241,16711122996),(1242,8486484173537817460935),(1243,2150098843603716459575852614696964),(1244,3121473),(1245,12950091770787864870978),(1246,9445818456959444811977),(1247,138548935098399),(1248,1544781406935744532),(1249,12415565864),(1250,3121461),(1251,2535563671855190644012429787316228),(1252,2548021),(1253,1153058407294894249),(1254,13134536690778379984932),(1255,2048733844561170060473979378106388),(1256,3416405),(1257,9482761497890326970464),(1258,3137895),(1259,1044962120432017577),(1260,3514721),(1261,314474553079592963810383011860),(1262,2941237),(1263,127008023060630),(1264,3449173),(1265,616566985277756434693758115878),(1266,5111761501465224958596606862622853),(1267,77078356133924276428062926),(1268,1657386792527724585),(1269,8892375602350102462600),(1270,1441214007326769193),(1271,2629943),(1272,1153058409979388088),(1273,81919253839900),(1274,828761847775805576),(1275,990909029768831124),(1276,255046176679795867854066466838),(1277,1153054010859290825),(1278,8486502191234996043975),(1279,3023207),(1280,1153060607929073883),(1281,262470492037476332793191841836),(1282,2072628),(1283,4612068869479248314397),(1284,118210990096519),(1285,9371972920119111884869),(1286,1044947826982305928),(1287,3416373),(1288,1139528367697461300),(1289,16980574422),(1290,4612068869479382556701),(1291,1121528814003601508),(1292,25692699239112873404039188),(1293,1139490979067232343),(1294,421967749342159458715783104809592705564676),(1295,30528992889958886600376340),(1296,128150748948012475185659933),(1297,3514709),(1298,1044945626817962147),(1299,3383655),(1300,123709488226505),(1301,1878060425154437188),(1302,1607841698397339686),(1303,15384967400829514850324),(1304,140752589553757),(1305,1013431976714674377),(1306,110513268105349),(1307,70126220762169645747732615),(1308,1396163716932083743),(1309,13134568225872584286281),(1310,1153045213625245893),(1311,999920078253432979),(1312,1153045214095073481),(1313,4564081967666118052877509807964262),(1314,83021986971678),(1315,101166009729078),(1316,1139527266306810019),(1317,37783433354932895502188564),(1318,37783101282035264676986933),(1319,1391681012522254396),(1320,14362574934),(1321,110510986133649),(1322,4686035998005652791334),(1323,110513268007060),(1324,1153045214095073425),(1325,16644177951),(1326,14362091606),(1327,574473698252265855907775185030),(1328,8412544060557433536612),(1329,38388006873147058443141158),(1330,1153060607929049303),(1331,136901613240372),(1332,1148545463832207567),(1333,1720497661725851703),(1334,30528513261094473547677716),(1335,7932987261437885997188),(1336,309517654545131344502293340220),(1337,2793769),(1338,419248647526212502388084480795719975976966),(1339,34155880916661281571020838),(1340,8301976196004551507984),(1341,101165606961285),(1342,936859236700815493),(1343,37783433282875301464260644),(1344,2271904730338006202848682145497134),(1345,3449175),(1346,1148557008301646014),(1347,1724930340168548422),(1348,3449161),(1349,38387896201690914952200230),(1350,1396163716931960851),(1351,262470492295739760873408970758),(1352,1878069772278267964),(1353,1387141674270367780),(1354,11990861078954968186946),(1355,1603349094557589540),(1356,810723254305456144),(1357,2793801),(1358,1044936279962443848),(1359,1396149973036736550),(1360,13134536697924198768681),(1361,1603340847750471748),(1362,3121495),(1363,3514711),(1364,1873550777609060432),(1365,10920927384338698674214),(1366,136902687924372),(1367,1396185707164639270),(1368,2182409103810457234000173528448513124815501492799408496658),(1369,37783101282031965672456265),(1370,5050916748231969354111182571602047),(1371,1387177408264028180),(1372,93997782959226897801060393),(1373,136904230862944),(1374,80273342496865),(1375,34155733401264832295256072),(1376,9372026980913873535142),(1377,1711436586065731629),(1378,14020088513050473570349),(1379,3514697),(1380,2695465),(1381,24181209932205710035435528),(1382,981897982156275784),(1383,12544240884268099321929),(1384,3121493),(1385,4612100396326377136148),(1386,279805582297442758076450619465),(1387,136903425753172),(1388,1121528813467402409),(1389,8855464086055177527368),(1390,75264155563090213136941153),(1391,9187564042676491182230),(1392,12214607926),(1393,136903425556564),(1394,279807698139001512914401493030),(1395,3547445),(1396,140754200363177),(1397,2150190453584585897409895756611588),(1398,37783433282889047305846804),(1399,940942028867029695485570678852),(1400,140203706007647),(1401,3468379745757912539167),(1402,572004987136565279),(1403,1711436585125765173),(1404,10920981453922841731110),(1405,70126184003803232857030790),(1406,1391682107537244198),(1409,12544222866021097775172),(1410,3481897),(1412,136903559774294),(1413,1396163716931960863),(1414,14227873876),(1416,17046683745),(1417,100064081469494),(1418,1711436586065690677),(1419,1157562006184059030),(1421,14429184023),(1422,7674638263315883761806),(1423,1711436584052031539),(1424,1144046262788145329),(1426,1387176309222187028),(1428,12349259797),(1430,16912449633),(1431,936828446616682629),(1432,11275083816),(1433,13422567496),(1434,16107044961),(1435,16711123041),(1436,11438125309278198079526),(1437,562996686222671901),(1438,1396146124611698719),(1439,563003285439946772),(1440,110512261218452),(1441,4612235505416387600413),(1442,14020088513050473963612),(1443,1148554810351878313),(1444,4686035992509906731039),(1445,936835043887792261),(1446,14899929271),(1447,9445818464106941358256),(1449,38388006967749042118574128),(1450,38387896287284599256899625),(1451,32644723813277031559643172),(1452,1720444885033271351),(1453,14093884498192760496183),(1454,123151745278007),(1455,15033663584),(1457,1612349146651058246),(1459,14093884496544566927454),(1462,38387564232372776082063408),(1463,5030607103040759198264794079887496),(1464,140752588628049),(1465,17047216301),(1466,9187518998432269648040),(1467,5571488736138276519967),(1468,1117016417478754461),(1470,123709488226502),(1471,123709756727494),(1472,118210789040275),(1474,9371783760142495236259),(1475,38388006841633956014825492),(1476,33249260460539738727956502),(1478,109413756493959),(1479,846777897162416149),(1480,1144046262788087982),(1483,1711436585126027349),(1485,31133308234820811101863944),(1486,4169450589554852831249),(1487,34156213174254881468710950),(1488,1035946124144730280),(1490,12349399175),(1491,31133234447846165530722324),(1492,14093884498192089145375),(1494,945894393560868001294238400574),(1495,37783433354946641343717405),(1496,309517654471344368206515503124),(1497,108203546837467422882717769),(1498,309521885785527021148983107625),(1499,14093884498193834369118),(1500,98960274808884),(1501,1117016417277452433),(1502,1153054010859307215),(1503,118209849516195),(1504,1153054010859249871),(1505,1153045213625295005),(1506,1153054010859167901),(1507,1153045214564933789),(1508,1153045214363574429),(1509,110513267908741),(1510,14020088513050473963580),(1512,175934679687228),(1513,1720497666020860029),(1514,1144052858179518559),(1515,1121512868871184516),(1516,1049456923026841768),(1518,1153058409979633848),(1519,1121528813870391480),(1520,9408960997607635091625),(1521,1035945576267300947),(1522,4686035992510107934751),(1524,37783433377477284535599152),(1525,1013430327111630998),(1526,38388006967749041380261936),(1527,12101424440460393652241),(1528,1040432681274491015),(1529,1080963973643952151),(1530,14020088513048594579485),(1531,93700606277005852295995423),(1532,1612349146651205670),(1533,140202833797270),(1534,117659959222405),(1535,828762947891413055),(1536,7748766889280406320438368174661726),(1537,13577375657532561612848),(1538,140202632265839),(1539,131951059410985),(1540,4686035992510107738141),(1541,101167352037439),(1542,70125113953013925757911172),(1543,9408668240540165488790),(1544,8892344050210917417096),(1545,13208332683068834390054),(1546,4686035992509906411542),(1547,1711437685778513980),(1548,9298239956233342033961),(1549,98966516506685),(1550,12544348966810663952413),(1551,9445881511752878506183),(1552,1720444885033213983),(1555,1135007169977704471),(1556,9298185943824139460677),(1557,14093884498192089202719),(1558,1121528813467541688),(1559,101167217647749),(1560,3210003715043230998548),(1561,824251100920053800),(1562,38386863152510234679238678),(1563,824257697989820468),(1564,1441214007326769197),(1565,6973432271944817221673),(1566,1720444882952609847),(1567,792713258406576209),(1568,14315051745353585434628),(1569,1148554259522642124),(1571,13208364209366676987945),(1573,202317723689008),(1574,1040435979876753577),(1575,118209849499795),(1577,1531277205727518788),(1578,13208332681418425950249),(1579,13208332683067693391913),(1580,1396183508611162150),(1582,1144034165945630846),(1585,208924121587772),(1586,14020097521898996146236),(1587,940910600596194861120471334972),(1588,208915598762076),(1589,1711436584052031547),(1590,14094753694022032130095),(1593,127008492937417),(1594,940942028867029695485570416676),(1595,1148557009375576286),(1598,208915598639163),(1599,1612345298024325127),(1600,13208332681420103868489),(1601,1603340847884836932),(1605,1071984270166909129),(1607,114861087508179586625601596),(1608,108312969494662),(1610,127005875314838),(1611,118207567093831),(1612,119687788577355255106830352),(1615,1441220607819104301),(1616,981897982156128310),(1617,65894390187793823386845316),(1618,2271899778577775274351287710793772),(1619,1819512527466668073),(1621,981902380337037398),(1622,1445725307562344510),(1623,9445881505702342918306),(1624,14647034586384019038212),(1625,31133566403654604560826376),(1626,462799306899207946952516221462738133770261),(1630,38387195256937462955900969),(1631,2941239),(1632,7674768869354344947848),(1634,1878060425020194884),(1635,1080983771162443888),(1636,4685743240939995267094),(1637,70126110207819738898301060),(1638,8560329690579020873862),(1639,1044949476249747589),(1640,70126110207823587592184006),(1641,1080995317645164735),(1642,9445881515601102094542),(1643,7674750867053080666247),(1645,262474118076930293647676858374),(1646,564564738657337360201624387716),(1647,1720444885033402462),(1648,1153058407294886057),(1649,8117490733720443977873),(1650,32644723813301223768604745),(1652,1657386792661884945),(1653,1396146124410314774),(1654,277331515718200808123054522372),(1655,1396172513025081391),(1656,11437445226701466550279),(1657,2031645),(1658,140202431144134),(1659,1148554810150944999),(1660,1076488417469587590),(1661,122608969900183),(1665,1035945575865442455),(1666,14130768977492731273276),(1667,15089819494550180372486),(1669,309517654545131344501353709588),(1671,15827720793143261036564),(1672,77380661344274631443931270),(1673,1035941177416278153),(1674,8486515702033475371158),(1677,6198808617041080418325),(1678,101167351890055),(1679,1540298698834763798),(1680,1724948484660625468),(1681,1040455223679312073),(1682,101165607035013),(1683,14430027959),(1685,1049456924167422089),(1686,1720444884026613847),(1687,13208377720165357969481),(1688,14093884491596093440062),(1690,12349243527),(1694,756691059061342248),(1695,1121527164670107745),(1697,828748653166469253),(1698,107598198429891477224464425),(1700,38387896287284599861264464),(1701,31133566480230643780583444),(1702,77380144848956865694474416),(1703,1616862093402554430),(1705,1819524075560099884),(1706,1603340847884836900),(1707,1153054010859307209),(1708,1400689311288770622),(1709,1062977070777794597),(1710,1387141674270367764),(1711,110510986133639),(1712,563012082606710825),(1714,1035949974515990728),(1715,101166412439685),(1716,15385147560759206117436),(1717,1139534415481462938),(1718,1013429776953188487),(1721,4686036006802551136309),(1722,12349145111),(1725,66498963782544987180384389),(1726,16912711804),(1727,15385134050509878386741),(1728,1013430876867518665),(1730,100616455241791),(1731,34714098371530974360876913147404806476809793323014),(1732,11363577188362316300317),(1733,122060220711095),(1734,7674777890300112265352),(1736,990895282651840645),(1737,123709488226439),(1739,2924853),(1740,8892375602350102446216),(1741,14430101654),(1742,36875853429412795251048468),(1744,1657394489444892719),(1746,1720444884832075831),(1747,34156213174253781957345348),(1751,1724939137335443526),(1752,131957436235919),(1753,110513267851399),(1754,110513268121735),(1755,1396185707164639254),(1756,14899929223),(1757,122608030015634),(1758,140204444623079),(1761,138551150149807),(1762,14429773959),(1763,2535563671855448907461402672087084),(1764,127558852731015),(1766,1148541614803345562),(1767,12348219413),(1768,1044949476249747625),(1769,12349259785),(1771,28412966877252667945951263),(1773,2576128491667288936085707345477676),(1774,126035018141776923609833493),(1775,13134536697925339783204),(1776,226503556562992),(1778,14430027871),(1779,8892344050210917433480),(1780,15237573608719084118071),(1781,1400689311288770615),(1782,14094316844858177626215),(1783,14093884498193632993367),(1784,12544348973408069525524),(1785,136349979156614),(1786,75264155630653002701127814),(1787,252559716987521837668862312452),(1789,13208332681418627137543),(1791,127008022913193),(1793,8412679160296561352741),(1795,2150158272886700134584118252052486),(1796,38387564200851427920691238),(1798,101166412382353),(1800,1008926177124515936),(1802,4686022490505305563183),(1803,11363649242107862130708),(1804,562997787881807901),(1805,1044962121572753543),(1806,119687567288493311217205314),(1807,1387155418031472669),(1809,120960574890117),(1810,10920927384338698674184),(1812,118209849516198),(1813,12349235336),(1814,11437445230550093045801),(1816,14093884498193834369086),(1817,118210252169382),(1819,31133566511758590756855849),(1820,1044949476249747601),(1821,117110337503365),(1822,12101528030949210136644),(1825,124826276812127629019258942),(1826,792375319181330021054232731685),(1828,118209849516168),(1829,12987016787982040137801),(1830,107606942186586264648097828),(1831,7342533810797765787782),(1832,119989023840511190087385094),(1833,1657386791655301168),(1834,8486470661089399062676),(1835,104465954168995),(1836,2150190453584401461496005454520324),(1838,1035941177416278183),(1839,12349145109),(1841,115465033918169381509677135),(1842,1711436585125773371),(1844,1657386792527724561),(1845,208915598762037),(1846,11363649242107258052628),(1850,8892371098750475092164),(1851,208915598770235),(1855,1044962120432017543),(1856,1333091880732368901),(1857,227056332455986),(1859,1387137825308483604),(1860,123315119627687931564097602),(1863,14093884491595489198127),(1865,119688268305299409180672066),(1868,138548129792031),(1869,1992383480595245744132),(1871,101553901355195060925857864),(1873,13577375657532225880105),(1874,1148557008301703388),(1875,1135026966690889852),(1876,9298172442926567202940),(1877,9371959419221405409406),(1878,1035947774888738918),(1879,67704531934416691828244502),(1881,68010231742057156204273716),(1882,981897982156111924),(1883,981897982156013608),(1884,59243416400319521383055493),(1885,1387176309222187044),(1886,5192928284126082183797983338430668),(1887,1819512527668027438),(1888,114859316620739711664037924),(1889,12617964804669790478343),(1890,77077839584549018143350918),(1891,1603338098971279396),(1892,11275567144),(1893,11438125309280345579573),(1896,12617964804669790674951),(1897,101166412365969),(1898,13134644792563807584292),(1899,92369446043679),(1900,98965710602271),(1902,1008892638194090080),(1904,68010268698575899948548112),(1905,9150598490336890831049),(1908,1153061707239252167),(1909,9445881510102470025350),(1910,101165607075987),(1911,981897982155915292),(1912,126035128804232467466305562),(1914,1135000024628928636),(1915,1387164214124494893),(1918,13577312601638340788271),(1919,756674562762661928),(1920,14094069146878873362472),(1921,14093884496544566591535),(1924,8195039380925048233427537897537589),(1927,2150145887743171664255145149112326),(1929,574473093789347045242760929446),(1931,15301640289),(1933,1042405966010553703604840710196),(1936,72540235212884004620116023),(1938,9335174021312796885161),(1939,1121496922663714940),(1940,8302030241948725649460),(1941,9335065932723052249140)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749370 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x295454582ff1091 0xa543c482dd0496 0x1e3c430861913c6 0x16643a886030bfa) (w 0xbfe00680070022 0x77c0ec865f0901 0x278e2ff884c8903 0x2c064308aff9ac2)) (q (w 0x1204583c8590bfa 0xa6c14a87370f1e 0x340038011053a 0x1fc3708a5e961f) (w 0x1b866b0882b0aa2 0x218442c86030f1e 0x17fc2fe84810e76 0x53c0a68b0f177e))) (q (q (w 0x120600680070022 0x2144415853d0685 0x1cda1a1c5991ac2 0x30b454e88491086) (w 0x1cec1a187510a96 0x445df85ff0f12 0xd94222800d000e 0x1e2c0bd82fe8687)) (q (w 0xa5439b8b750f12 0x340038011053a 0x180c1a1878e85ff 0x219417f85fd10c2) (w 0x1c00885970902 0xec3a842ff801a 0x226c5e6821f1056 0x1bac573898705f6)))) (q (q (q (w 0xaec31f87b50f5a 0x1cec3c782dd0496 0x2efc2ff86030f12 0x1c008861905fe) (w 0x35647164343801a 0x1e3c3c4878b05ba 0xa6c14a873716ea 0x4430c8343053a)) (q (w 0xd0e17f800d000e 0xd0c240c5fd10c1 0x1dcc623434390ca 0x1e2c2ff87738e76) (w 0x1e245ba824b0576 0xa6c14a87370f1e 0x340038011053a 0x27c2587c5fd10c2))) (q (q (w 0x1b8442c4b198cbe 0x180c39d878f1632 0x21845878bbf0bfe 0x53417f83430bfa) (w 0x340038011029e 0x297c03d824885ff 0x53400681d30386 0x21220a6c1d9029e)) (q (w 0x4411a8149027e 0x74e15d800d000e 0xbec16d8a450215 0x87c2e687850dd6) (w 0x74c3c888d900f6 0x2efc3c484450ade 0xaec008800d000e 0x2bfc39b41d393c6))))) (q (q (q (q (w 0x44006800703a6 0x1cda0e9c5fd10c2 0x2d1c2ff87870ee6 0x1e2412581d30ea2) (w 0x440068007177e 0x74e2fe88610576 0x226c4208d971bbd 0x1cec30084f902b2)) (q (w 0x2d1c2ff87870e6e 0x92600680070022 0x13fc1a1c2db1009 0x440a4884907f2) (w 0x15bc15d800d000e 0x87c11a88d88293 0x5342a3884c8dc3 0x20ac37085150292))) (q (q (w 0xaec124885915fe 0x2efc3c4824b10c2 0x1d042fe86030f1e 0x34003801105fe) (w 0x214429e85268293 0x216457f882b0292 0xaec0e985970492 0x1e24430878f0496)) (q (w 0x53c5df85fd0c06 0x3400382ff0e82 0x2bfc42c41498022 0x1cdc3c38b0683a7) (w 0x52414d878f053a 0x9260088007001a 0x1b54507889b13c5 0x218415d880f167a)))) (q (q (q (w 0x92c124817b0bfa 0xa5439b878f0f12 0x440a4829d0536 0x21020a4c00d000e) (w 0x180439b873b09aa 0x7743a888570bfe 0x34301878f106e 0x2b02124c011000e)) (q (w 0x1e241248851156a 0xbd409c8e331092 0x77c0ec814f101e 0x1c008814910ca) (w 0x746fb4249801a 0x291a17ac03f014a 0x1c0088789052a 0xb741cc42ff801a))) (q (q (w 0x1e2407982fe8733 0xbfe00680070022 0x1cec39b81590731 0x7743a885410a9a) (w 0x20dc00680070022 0x74c39b47738576 0x1dcc42885350a7a 0x1dce00680070022)) (q (w 0x9243b98603105d 0x120417f814910ca 0x38b465f87988293 0x390c15d8de08493) (w 0x212410f84ad0712 0x20ac14e88570076 0x214c41b82dd0492 0x1e2414a8b848077)))))) (q (q (q (q (q (w 0x76400680070022 0x210c43041df83be 0x2a7433288490e6e 0x1c00889f1185a) (w 0xbfe41e854b001a 0x8a415887650409 0x38b465e83990db2 0xbfc14e873702b2)) (q (w 0x3400380110076 0x4450d403b85ba 0x77a1c4c00d000e 0x52442288650076) (w 0x1c00686030f1e 0x32044b7403b8022 0x11c439487610412 0x1cdc71b879d08fe))) (q (q (w 0x210418884230002 0xaec58c86010e82 0x214c41b838910c2 0x44003800d0f1e) (w 0x18ec27c85150b8a 0x2a4c4ee82048713 0x218416982bb0af6 0x1dac0ac803d081a)) (q (w 0x44003800d0f1e 0xa5439b87890cf2 0x211401d8389053a 0x1c00686030292) (w 0x1ea4549403b8022 0xf443082bb0c32 0xa7439b81590d16 0x16cc1ae836505fe)))) (q (q (q (w 0x14ac29382dd0b2e 0x1e1c29a886503be 0x21140a7803b10a2 0x2174301878f0292) (w 0x278c0088007001a 0x774240403b90ba 0x1e3c41b863b03be 0x1c006885d0c06)) (q (w 0x77e01d88590022 0x1b645828af913c5 0x2174301878f1c5a 0x34003801102f6) (w 0x189217fc03b10b2 0xbfc1688b010cb2 0x145401d885903b2 0x180c3c781df0e9e))) (q (q (w 0x34003801110ba 0x18b473287e683b3 0xfd41f78cef1dee 0x13fc4c28a0f130e) (w 0x1c1c2b786e30dca 0x92c42988370576 0x218401e867885ff 0x1d0439d834305fe)) (q (w 0x1b840a685510a8e 0x9ac0ec882b053a 0x180c3c78149108a 0x4428a803b10b2) (w 0x53642e8007001a 0x76614a86011491 0x112c39886eb0e0d 0x1cda17fc4230676))))) (q (q (q (q (w 0x17fc22f873b1ac2 0xd0e00680070022 0xbfc00082310e6d 0x180442083430e82) (w 0x214c00680070022 0x1a3c06b8e5705a2 0x4e442442ff852a 0x76443082ff0cc2)) (q (w 0x1d3c0a68789101e 0x1e3c0a4884503be 0x1c006885d0c06 0x53601d88590022) (w 0x37d414e853d1449 0x21820a7c14f001a 0x53c39b81d31436 0x1e3c01d814d10a2))) (q (q (w 0x21740a488450c06 0x1e00680070022 0x9b2006c9bb0985 0x104c2774011899a) (w 0x526171880e8077 0x1414221846b0c65 0xce41b6414d8616 0x28ca0e9c3c7029f)) (q (w 0x2ec07441d98932 0xa7a0efc24b016a 0x3942136c1071682 0xe9455442ff816a) (w 0x7ea1a1c3f908f2 0x1b320fdc30d0aea 0xe2612586c708da 0x13da1ccc4950885)))) (q (q (q (w 0x122427843c78826 0x10d4319440d898e 0x120600386f088db 0x130e1cd85fd0fbd) (w 0x18960038391072a 0x2ac232cc4cd0de1 0xbec2fb825304a2 0x1cdc118827304ee)) (q (w 0x43403e807b0e82 0x1e3c06487df0536 0x1bac36e897b1b6e 0x1e245ac87b50f5a) (w 0x1e4422c80d701e6 0x203c09a81371dde 0x120425284cd0e9e 0xe6c17e86250e9a))) (q (q (w 0x1c1c883950612 0x120455e8e108903 0x1c1c883950736 0x12040a4874e8903) (w 0x1206238862e8293 0x52455e86591c21 0x1c1c883950736 0xd9e1b385068293)) (q (w 0x17020fdc47f03f5 0x189629585250432 0x1bca32cc47909c5 0x3aea345cd610bfe) (w 0x1a3e56282c102ba 0x52465587350001 0x1c1cd8391072a 0x1b8434587368dc3))))))) (q (q (q (q (q (q (w 0xf43a686030f1e 0xe441ca81491956 0x7fa1cdc0070736 0x19e20ffc3f9074a) (w 0x1c0400a439b8736 0x19e61cd88e4874b 0x112a345c4c71b71 0x2a6c71e46e18be2)) (q (w 0x2802380c423086e 0x17bc67247738cba 0x1e4631587878be2 0x1ea607580ef0ee9) (w 0x1f9e03880650ee9 0x4c66380090735 0x13dc264840b1ada 0xe6e33084f107ae))) (q (q (w 0x201629d834d19a1 0x2bb241bc9871d81 0x1b2c13185f30bf2 0x261c58f889a84c7) (w 0x283c41b46cb941e 0x25ec4e68436906f 0x19c51b443793a2 0x5ec27c8b5680cf)) (q (w 0x2841ed8098907b 0x69e11881a687b7 0x21060bd833b0965 0x2f32421c2310e0d) (w 0x1e8c12e88458be6 0x35543ae875915ce 0x12444da484d8ade 0x214627884f50912)))) (q (q (q (w 0xf8e29283e308a5 0x2df2028c0511999 0x131c22b485386aa 0x2176248843090b3) (w 0xb1616285770c65 0x4a609482a9025d 0xaa633585410c2d 0x13b242ac3ef10a9)) (q (w 0x39d2430c4070cd6 0x371452f4865869e 0x5ec51648d9838a 0xe224dac4f91096) (w 0x92c44d89b5062a 0xe660658398936b 0x20a24ddc49509dd 0x7e40b748298bfa))) (q (q (w 0x7e60388e9882df 0x2e40c449cd821a 0x114a4eec7ff0f56 0x133433082f1183e) (w 0x9f613e8bfa93c7 0x2806651834b0011 0x18941c783d91009 0x3084404498d931a)) (q (w 0x289616e88fa9437 0x299c60d8d2116b1 0x104c2048eb4945b 0x28de09b88089467) (w 0x35ea522c4c9178d 0x3ad2523c3930932 0x43430883d708ce 0x4bc09580230116))))) (q (q (q (q (w 0x207c4464467818e 0x214c4f088051122 0x2fb475a87a107d6 0x11ac24c848d0c56) (w 0x223c1578c1b08ce 0x26cc30c856f0c02 0x207e2ff88950462 0x3cc4ce8a1b1121)) (q (w 0x22dc31688870f36 0x22542b78231103e 0x286e4d986190bfe 0x202409a8d670fc5) (w 0x2a6e017810c9493 0x2a7603a821f0392 0x286c43389c31491 0x306c79484669437))) (q (q (w 0x1e1437582fb055e 0x299c1188bb9118a 0x33dc30b85971386 0x286c451866110be) (w 0x119e4d985ff112a 0x114450dc14b1db1 0x202414a8ccd01f2 0x227442b866b17be)) (q (w 0x119e001800508ce 0x1294727846b1459 0x10740a5807109ee 0x228c66681370f82) (w 0x2f7c6de8809052a 0xc41788570cd6 0x22da417c4671366 0x270c5338231103e)))) (q (q (q (w 0x1e044d985ff112a 0x207e417889d08ce 0x306c524c0c70209 0x1dc3c286eb05f6) (w 0x8c45dc835d118a 0xa544e18a67199a 0x2fec30b8ae90b2e 0x228c330885f19ee)) (q (w 0x119c417889d103e 0xc2ff88951366 0x223403b8a0c88cf 0x49475a88910e4e) (w 0x129426484cd099e 0x8c45cf85970c9e 0x225c27c80030ade 0x1644f5888c8e4f))) (q (q (w 0x2c143b281ab0f32 0x22447758b0b0db2 0xd7a40fc89702f6 0x198426686a71aae) (w 0x231610e8094905f 0x10740388de70bd6 0x207c10f822f0f82 0x227441f8809105e)) (q (w 0x270c533817b0e4e 0x19843008617111e 0x225c00185ff112a 0x311a393c62708ce) (w 0xee427b481f9a9e 0x3b621dcc1f70bc6 0x189c40483b9083a 0x299c16e881f0b2e)))))) (q (q (q (q (q (w 0x1c9c45186191386 0x17fc44a8467112e 0xb7440f88ed0cd6 0x17fc44a89c314ce) (w 0x228c30c8467112e 0x302c0fa43b98e4e 0x5cc0bd8231110e 0x19ac44e856917f2)) (q (w 0x178e2ff88950c2e 0x2a740e28151066d 0x5cc2f1886700ea 0x23b42b7856917f2) (w 0xee430b866b113a 0x17fc44a87271146 0xcde4d98467112e 0x132c27a83d508a5))) (q (q (w 0x23a1dcc3370c2a 0x66408284f507ca 0x1f02233c39700e2 0x2ff423385e3946e) (w 0xa5419b86150772 0x31c5238eb28773 0xee43648467800a 0xac05043b99012)) (q (w 0x1c420e802b821a 0x215c433822f0f82 0x1d5c51d4727843e 0x18cc447882f8f42) (w 0x359c0868c1b019e 0x219c29e8075112e 0x1c9c44e856f0462 0x17fc44a89b3066e)))) (q (q (q (w 0x306c3428d0a8e4f 0x2c406780c7111e 0x217c23349eb912a 0x228c09d86610fc6) (w 0x1f042ab83fd17da 0x1c9c086807100ea 0x27ac2e2888d0772 0x26cc23588950ade)) (q (w 0x22424f5c5ff066e 0x38dc67c8a3788a6 0x2254300888f0c9e 0x223419b80030bfe) (w 0x225c42b88670cd6 0x286c4044a9d97be 0x306a558c66b1553 0x4dc17d87c11a4a))) (q (q (w 0x129432087b50dd6 0x26cc30c82e31562 0x38dc4484ab19012 0x2a7430084cd111e) (w 0x219c44b8ab11146 0x27ac44e885717be 0x11ac2ff88950e4e 0x2d121dcc3b9111a)) (q (w 0x264a393c975133e 0xee403b8003015e 0x4145208bfc815f 0x18544c980c708ce) (w 0xee403b80af052a 0x18545e540af866e 0x129424184f10fc6 0x23b420f81a1168a))))) (q (q (q (q (w 0x15bc1cd88a30c32 0x22744338897111e 0x152c2a8853b1c46 0x17fc44a89b3066e) (w 0x5a42e843b9815e 0x4bc11983fd055e 0x15bc03880230f82 0x1082011c619018e)) (q (w 0xabc165812f0116 0x8c445b84f707ae 0x8c0868a670c2a 0x26cc19b85ff112a) (w 0x17141dc888d015e 0x291c3044023818e 0x228c33084f107ae 0x2bc00280c70046))) (q (q (w 0x141c2fa887c8047 0x18645a287a10eae 0x15bc1dc8685111a 0x223c24185ff112a) (w 0x8c3f189b30c02 0x1f0402f811e8117 0x13341f581991122 0x198427884f70992)) (q (w 0x223c241808b1146 0x2bc01187e30c02 0x17fc44a83b9111a 0x344435340239366) (w 0x223c00c8891099a 0xc44c86610c02 0x28da045c3b9066e 0x15a437e8bb3066a)))) (q (q (q (w 0x17fc44a83b9111a 0xcdc29e88971366 0x8c433808b1146 0x87c01587c082d3) (w 0x35245a983eb07fa 0x228c30c8169094a 0x14f403a88970116 0x15bc01188671386)) (q (w 0x26cc19b85ff112a 0x29ea011c3b9111a 0x16457a87e314ce 0x108c71b8b9b0906) (w 0x219c44689b3112a 0x14d444b880910ae 0x1a1419b8023113a 0xee42528601111e))) (q (q (w 0x10c475a402b8bfe 0x224426584c70117 0x227433580af0056 0x19ac4048a1b0046) (w 0x193a015c023113a 0x22a0b4c4ed0bae 0x228c38681690992 0x8c44e866b0056)) (q (w 0x13da011c337015e 0x228c3308ed91466 0x225c71b888c8057 0x21f2045c5350a96) (w 0x2be2b784230f0e 0x3ad401584990d91 0x228c26484cf1012 0x1e8429d8f1a8057)))))))) (q (q (q (q (q (q (q (w 0x22740d08b45112e 0x228443386190116 0x223c50884230032 0x264a045c4451132) (w 0x22540458169892a 0x11ac01584a50bfe 0x2a0c4bb888e8117 0x20243d7849501c6)) (q (w 0x11ac2528b59145a 0x22c30b8a670056 0x124c508408b89ce 0x22e222808b1142) (w 0x14d42a588a51a29 0x1c9c44e419990ae 0x18ec011826b0332 0x124444786191012))) (q (q (w 0x17fc44a8a2d0c2e 0x228423584a50056 0x132c75a84991e56 0x22c44884e708c6) (w 0x14840c38d148333 0x66444380f317b2 0x228424c8a2d0c2e 0x22442658f2b1d6a)) (q (w 0x11ac27384630116 0x223a045c02b094a 0xe6402f8891023e 0x3ad419787c1098e) (w 0x22341f58411083a 0x27ec43384f707ae 0x17fc44a88570cd6 0x29aa08fc08b0046)))) (q (q (q (w 0x22745a2879b133a 0xac30c8993023e 0x22420ccc5ff112a 0x27cc3c786b51336) (w 0x41c08580b10182 0x6644438a67186e 0x22745a287a113c2 0x8c4c9811d023e)) (q (w 0xac30c85ff112a 0x1a145ce8866823f 0x36d403587c1111a 0x3044f9878f00ca) (w 0x17fc08e81070216 0x8c4438c3714ce 0x2e945ff89728333 0x3143cd878f133a))) (q (q (w 0x223c60d8107179a 0x30dc0cc87e30906 0x1294011888714ce 0x22542b7811f0c32) (w 0x34120d0c02b0bfe 0x225430c8b591836 0x68401584a50bfe 0xacc15e8dc68467)) (q (w 0xb740fa88b70b3e 0x15bc30c823116aa 0x47c0d08601111e 0x17fc44a84a50056) (w 0x33020fac8891132 0xfac1f787c11532 0x17342e5821f046a 0x36841598dc70b3e))))) (q (q (q (q (w 0x261c3bf8bcd1586 0x3ad44ba87ad0f62 0x224426584c71012 0x129444c88890032) (w 0x7d4433856f0c32 0x6841198601111e 0x47c01585ff112a 0x19ac0d785e28057)) (q (w 0xae045802b113a 0x26ca045cbdf15bd 0x47e278802b8056 0xf64669853b0d09) (w 0x25ec32785070ca6 0x2fa43bd88a30bde 0x15bc11a85d117da 0x1f041f5889d112a))) (q (q (w 0x13d430b85ff111e 0x68608f802b08d6 0x193c057851f146d 0x223c2ff889519aa) (w 0x106444684090c2e 0x47c23584f50342 0x219a057c02b113a 0x26b444b853d0462)) (q (w 0xfac05788a317da 0x11ac015861709ea 0x2254450856f023e 0x193a057c89d0bfe) (w 0x2fb475a88a307b2 0x1b241f583af091a 0x2bc4e1823109ea 0xac450856f1012)))) (q (q (q (w 0x11ac2ff8895113a 0x13c2057c5fd023e 0x2be057802b02d2 0x2ba08fc0ed0f1d) (w 0x47a057c02b1552 0x15a437e411f81e2 0x47e08f845682d3 0x2a0c1468601111d)) (q (w 0x221c4048ba90f5e 0x228408f8891186e 0x2bc33088a30cce 0x27ca0d0c0230056) (w 0xafc0cc810717ca 0x1eb44c38bcd1836 0x18642b782e31856 0x199c450811f1122))) (q (q (w 0x19ac44e86611146 0x2254011802b015e 0x184440481a10bfe 0x2d2a011c749015e) (w 0xae03b84051b1a 0x1b740bd8c59103d 0xc02057cc470ed2 0x17ea08fc2dd02f6)) (q (w 0x33520ccc6dd0ec6 0x1334229834b069e 0xd9c4d841a18cc2 0x1e6c3d08a270eae) (w 0x15bc64141f589f2 0xa364c484e28467 0x9444db430188f2 0x1ed40cc87ae866f)))))) (q (q (q (q (q (w 0x74478941998c7e 0xd9e29d86168697 0x23121dcc9fd19e9 0x182c19743e787ce) (w 0x10161ea897e865f 0x1664513899d1759 0x108663f8cf0883f 0x17d422983350a2d)) (q (w 0x119e03683808863 0x279a249cc910705 0x134c63b451f899a 0xc3458145218b6e) (w 0x82e10586408bc7 0x12c625883ed09c5 0xa222fdc35908b1 0x28ac3bd460981ea))) (q (q (w 0x412342c8cf0ade 0x261c64746c98196 0x172c3bd870d92f6 0x86c2e047278ade) (w 0x140638a468437 0x15bc55181d68e93 0x1e3e4bd89d10622 0x1fc1a7853f1995)) (q (w 0x1d0c4ea86fc8f83 0x202614e88828fc7 0x12ec6a983ab0dbd 0x337c31f862d0c5e) (w 0x2b9c4ce87a71a5a 0x124a40fc6190d8e 0x20b2249c147069e 0xdec68948679a56)))) (q (q (q (w 0x822443cd9b08b2 0xa7442d42098a2a 0xd4c73f485b80f6 0x223e10d85269113) (w 0x21ca3a8c6790ea1 0x205a448c871007a 0x225e3e68895826e 0x9be59d80b904dd)) (q (w 0x1fec4908423140d 0x2e3244cc90f12ca 0x296c411489d852a 0xcb40b380689147) (w 0x2c40b740698a66 0x386415d86450ffa 0x258c4b489230462 0x36140a889111102))) (q (q (w 0x14c1ac8195113e 0x181408d860d0ea2 0x1d440298069113a 0x59e0ea860b000e) (w 0x193432484ed0315 0x144c18d83b50516 0x3c2c7860b02ce 0x6542938053113a)) (q (w 0x65400386990ea2 0x1a620b3c75100a6 0x1d440ca8053000e 0x244401e892282df) (w 0x654029828a8637 0x17c3eb432d8ea2 0xefc1f5841306e6 0x23454485530932))))) (q (q (q (q (w 0x386438387fd0dce 0x25a449188230462 0x244444088ff12c6 0x1834302860b113e) (w 0x1c0348359066a 0x1d440298353113a 0xcb416885110b1e 0x1d44007816702de)) (q (w 0x10942388ef080d3 0x12242488eb682cf 0x1d4429b838282df 0x18b2196c309060e) (w 0x7ae15e82fb03d6 0x13d2151c2a30875 0x12443ef4353898e 0x26e460b443b8912))) (q (q (w 0x154e16e82bf05f6 0x1ea2322c5fd1425 0x13243b9464d81e6 0x1dce2a6885a8d33) (w 0x16020eecd7303b9 0x1452345818ac2 0xf8e1aa83e28f53 0x81a137c2c304dd)) (q (w 0xe7452142078496 0x20161c78804873b 0x395221bc311086d 0x2ec175485b9b36) (w 0x77e18181de85d7 0x28404d82110129 0x20dc2b68d5a913b 0x261c18584350e22)))) (q (q (q (w 0x7f409448a58576 0x198c3cb41fd877a 0x1e5e4ce8f00877b 0x32ba462c38f0945) (w 0x1c17748ed800e 0x2626004875085df 0x1ddc1c684b50415 0x349c3c4420b9d12)) (q (w 0x117431747778612 0x162c1df49938c36 0x2ab406582f28b17 0x18645a242f391ee) (w 0x3b4078878c9337 0x22e14a808a93ab 0x3a92446c6031119 0x104c75649e7899a))) (q (q (w 0x27ce303890a93d7 0x2f244fec6671299 0x27aa503c03d1236 0x27f427b49eb8812) (w 0x27ae24d8a0713d6 0x27f620484cb09dd 0x206a4f5c9eb13e5 0x27ae4f587d1026e)) (q (w 0x20924f9c2e30311 0x281e12580d719d6 0x10147538bc71af9 0x198427884f5075e) (w 0x101427a4a11899a 0x9f6330827c880b 0x286e27883af09e9 0x270621189c111ad))))))) (q (q (q (q (q (q (w 0x256c515c0011249 0x42a516c6011226 0x184c29e8a2d110e 0x5246b389be945b) (w 0x184c07680f1104a 0x28ac516854d12ca 0x184e300891312b6 0x24944128bd515e5)) (q (w 0x3bd479380ed117a 0x19840868d671457 0x2e43ff880915d2 0x180448989b30162) (w 0x28aa516c8830c26 0x2ba4086866100ea 0x180448989b3053a 0x27044924a2b8c26))) (q (q (w 0x220a519c9011226 0x3cc52f4a2b9456 0x1d34018802f15f6 0x3ec05484d900a6) (w 0x52401788d8946f 0x30a451980f301e2 0x215c07d8965146e 0x180448985ff1012)) (q (w 0x145451688830c26 0x223a46cca2b0152 0x63c62686610cd6 0x75a447cce10526) (w 0x38ac3a64a2b8846 0x28ac480807f00de 0x274412f87ab1ace 0x92c50386d5141e)))) (q (q (q (w 0x17fc4a189b3135e 0x223a4d7c6011226 0x22f44eb83f7069a 0xfde3098925135e) (w 0x359c50787ab04bd 0x1d341258a070daa 0x3cc07880ed117a 0x23644a7880907ee)) (q (w 0xfde44189b3145a 0x1e040a48eed137d 0x202442b8965111f 0xfdc41288830bf6) (w 0xb4470489d291b3 0xa24143861702e6 0x1f8c4e949af8526 0x23644a78ae90fc7))) (q (q (w 0x25b419a84a5104a 0x1374508845908ae 0x220c30985ff1286 0xccc1b143f787ee) (w 0x244c4ad800091b3 0xfdc49288830c02 0x253c6e4888e87ef 0x129441289650fc6)) (q (w 0x2b6430b896d066a 0x1374508845908ae 0x26bc4a747e381ae 0x25b46138bd5192a) (w 0x35c26e8ae90cc2 0x250c30987e3124a 0x220c1fb88090bfe 0x184e300891287ef))))) (q (q (q (q (w 0x209416d89b31bae 0x2bd448947e3894a 0x3692404c8250c02 0x377a447c5270b2e) (w 0x11ac27849af92f6 0x1f8c36a89d1159e 0x108c404896d0cc2 0x26cc51c88248fc7)) (q (w 0x17fc4a147e38fc6 0x12643ff47e38fc6 0x283c7548e1f09ee 0x28e43f186d51202) (w 0x26cc14a88bd0496 0x13247538a11124a 0xd8c2204a07899e 0x28ac480836700ee))) (q (q (w 0x22f451180ef1e4e 0x1eac7368c310d9e 0x250c508892507ee 0x1ffc05c8a070bfe) (w 0x132475384f70932 0x281e48989b3099e 0x1f645f78ac91071 0x104c4808c291832)) (q (w 0x281c1f58ea90822 0x133c2648ea70bfe 0x273a41cc91307ee 0x240461487ff0172) (w 0x334c753853b178e 0x13c41ec85d7075e 0x249421189b309ea 0xfdc33986171422)))) (q (q (q (w 0x194c32785ff1286 0x1f6409d87fe8baf 0x24047548419178e 0xa5445e84f50fc6) (w 0x1f8e50889250bae 0x10bc3f188391049 0x22c4b247e38c26 0x30c438a88bd0462)) (q (w 0x41c05883f70f56 0x19cc4d98a11124a 0x389238ac7e307ee 0x240460c8a2b14e6) (w 0x13dc1be83a30826 0x132475387150932 0x250c0588059099e 0x185c083810b0bae))) (q (q (w 0x26cc1fb819f0bfe 0x244c3f18a11124a 0x36f44b243a38c02 0x2d405d894f05b2) (w 0x250c70b8ab91136 0x1b645078b050bfe 0x22f41258a390daa 0x239c4ad83a3052a)) (q (w 0x284449289b307ee 0xb6641286011226 0xe8e14a88091179 0x340a092c1250881) (w 0x42c220845107ba 0x106403e84f509ee 0x13da220c3670a8a 0xd9c2a284f5024a)))))) (q (q (q (q (q (w 0x2f5414282d101a6 0x22f40db80f302e6 0x35c51a855d1142 0x2094715810b0e9a) (w 0x25942cc85451286 0xd9c4a782d912da 0xfdc61684411832 0x35c2ae869a81a7)) (q (w 0x34c00580030216 0x250c41282d912da 0x25941b3894f0a8a 0x2492069c3f7185a) (w 0x157406b80e310ce 0x231426d4125929e 0x3bb427a84f708c6 0x49445e8f271702))) (q (q (w 0xdf41bd806d0e9a 0x250c4b280d300ee 0xfdc2a28367185a 0x180441282d912da) (w 0x30a44e740d38c2e 0x108c2ff86731286 0x180448983f7124a 0x343a092c0d31202)) (q (w 0x11ac36781b78bea 0x92c27b8e17085a 0x22f44a18c290826 0x2f642ff86731d4e) (w 0x22840928a5910b2 0x20408380b10186 0xfdc0cf80050016 0x34c30b86011226)))) (q (q (q (w 0xd643c0874c86fb 0xdf430b888708b2 0x309c1768c3486b3 0x4921bec825117a) (w 0xd661ac89b31652 0x1eec60c8bdf129d 0x17fc33981ad1286 0x1cc479386b900e2)) (q (w 0x24945ea897706fa 0x244c16c896d07ee 0x16406989010c02 0x6b2220c35901ae) (w 0x1b6429a8b051832 0x92c6598273129e 0x250c614807105da 0x17fc339874d117a))) (q (q (w 0x110407680f31366 0x1641ac80d7008e 0x209416c896d07ee 0x34c30b86011226) (w 0x35c058884e81a7 0xbb4125810b021a 0x26cc3398bd9117a 0xb644b683f7033e)) (q (w 0xd660698617104a 0xd644d98e5f0249 0xe8c49240d381a6 0x49606982d912da) (w 0x132c7538499137d 0x49441284f506a6 0x104c74c435389ee 0x13c426383599d4e))))) (q (q (q (q (w 0xd4c092882507ae 0x1ffc28082728883 0x92c22b8bc901ae 0x14062048e9888c7) (w 0x13941d784631d4e 0x180448983530882 0x22f445082ed024a 0x209406982950536)) (q (w 0x2092069c2d912da 0x49620487d9026e 0xabc3d582cb1d31 0x3c40768cc90e9a) (w 0x21641ac42d981ae 0x13ac4e9823105b2 0x1374330896d024a 0x22f2092c3f701a6))) (q (q (w 0x13a44128125169a 0x2fc43a6412581a6 0x7a47768781129e 0x25b448083a306fa) (w 0x34c26e89d30cc2 0x106474c4353924a 0x25b425f835306b3 0x277449280d30cc2)) (q (w 0x25b40928925097e 0x34c4e982310cc2 0x250a1a9c3f709ba 0xd7429889e905aa) (w 0x253c2cb877f0f66 0x2db43968aa701de 0x24044bb837d03d2 0x249425f823111ce)))) (q (q (q (w 0xd4c280835901ae 0xfac1fb84dd13a6 0x34c330896d024a 0xb8c4124125904a) (w 0x34c330896d05ab 0xd4c09289b286a7 0x277406389cc824b 0x3c9c4128bd505c6)) (q (w 0x19844b6829501e6 0x137406989d30462 0x24921a9c9b307ee 0xd4c45e83599012) (w 0xdf6069866112da 0xda409381d50235 0x1f6424680710106 0x1d3409b82d9018e))) (q (q (w 0xdf407880ed104a 0x22f466482af0f56 0x67c06b89b306a6 0x8c4330896d0cd6) (w 0xfdc26e80d313a6 0x2f5c1df411b824a 0x277c0fe8081010e 0x47c4ee894f0182)) (q (w 0x115c75384a509ce 0x19ac0cf874d1b36 0x49421783f70462 0x19844b682dd04aa) (w 0x216426e80d313a6 0x19474c40818236 0x47c0fc8080823f 0x18440854081904a))))))))) (q (q (q (q (q (q (q (q (w 0x20604080d30236 0xd62092c0771491 0x34c330896d0102 0x42c02482888103) (w 0xbea0fcc295024f 0xa243d581730d66 0x1640fc874d0182 0x8c408581070f02)) (q (w 0x20445e82d5052a 0x34c4e9866112da 0x20608d83f709ba 0x30c3a6811f1049) (w 0xa6c08581070f02 0x184c08d80810046 0x34e51e8d988103 0x280208dca6d1431))) (q (q (w 0x1bac722411f83b2 0x2044b441f98dba 0xb561ae8ccc83fb 0x34fa0fec1fd1075) (w 0x136468e42d98b62 0x8540cd8b8d0092 0x17fc14a8b170512 0x3c4076874c86a7)) (q (w 0xd765fe810486b3 0x333c0e485dd1915 0x297a1b4c54f14be 0xda62a78369069e) (w 0x10e42128427151d 0x3c46d9437d887e 0xebe0768bfa8747 0x15d4213c2e90c45)))) (q (q (q (w 0x118e35d8c408883 0x1d42272c4cd18e5 0x42c5e58e2b00a6 0x16740bb851889cf) (w 0x15e423f887c89d7 0x8ee120823a8a03 0x1e4228cc4830aa5 0x1f47274531905e)) (q (w 0xe5c250454586a2 0xbc0b844a1871e 0x25c0e381c503e2 0x157a04bc55109b2) (w 0x17c4548455388f2 0x132c6c5455d8e8e 0x31c2bf455f86aa 0x175e1cb8cd48aff))) (q (q (w 0x180c011c023113d 0x17f449281bf0bbb 0x6fe49185ff1232 0x71452f80550705) (w 0x213452681510616 0x241401184790576 0x2f843008603122e 0x6fc439807f0aa2)) (q (w 0x2494135851509f2 0x17fc48c89270bfa 0x25c55641bf9246 0x1b4c48b887300fe) (w 0x185c01186610576 0x246c300853b0c06 0x24942ff8919037e 0xa7449189270bfa))))) (q (q (q (q (w 0x2c452b40979246 0xaec04b82dd13b6 0x8c14e85fd124a 0x3a04bc9230c06) (w 0xa920dfc68b1b26 0xb9e310825105ce 0x414083807b053d 0x2b9c0fc8a928c23)) (q (w 0x184e2fd875083f3 0x1b42129c253066d 0xea46764337803a 0xd3c23387508753) (w 0x134422b4467828e 0x124624889f68c43 0x1e043a881471741 0xde607983a306f2))) (q (q (w 0x188e07b80f50ea1 0x19ce29b834f199d 0x12602480470505 0x3d4537830906fd) (w 0x131c4de40f781ee 0x1c1c4dc8b1486ff 0x1ace45286828d37 0x24d2368c5f31629)) (q (w 0x192430b47158102 0x275c29383df0436 0x63c149853d050a 0x37921b5c36b0437) (w 0x7fe0ff8343066a 0x1e6c4ce8c211015 0xd3c15d88ad18ca 0x2f844c68023117e)))) (q (q (q (w 0x22f414e86010c06 0x17fc458853d0bfa 0xd0e1b5821b1172 0x19e42418d670fc9) (w 0x7147158bb10322 0x1f0c769807b0162 0x1d5c3bf8507119e 0x31940a887a10f46)) (q (w 0x22fc15d87230e3e 0x198401188ab0ade 0x17f4301860107ee 0x22a429e819f0c2e) (w 0xd0c14e85ff1162 0x64610d88b906d6 0x2f0a10dc49b0c71 0x358401143438826))) (q (q (w 0x22f4434836b8c06 0x64445c88b10bfa 0x1e9464743df8bfe 0x141e3908a230eb2) (w 0x1e043bb8eed1dad 0x3cc5ec88071b92 0xf7c14a8191000e 0x31943cb879a8c73)) (q (w 0xc442838a2a8c93 0x2214330836710de 0x64431c88730c92 0x35841ef82950ade) (w 0xc441ba45078576 0x2f2c038886f0f7e 0x41c0868c3300b2 0x141c05880b90fc2)))))) (q (q (q (q (q (w 0x1040c88d61052a 0x1b0a1bac3df0c02 0xdd42ee4507857a 0x1e04776867886eb) (w 0x206231cc29517e2 0x18e4324c0d7182a 0x1b0e70c87f30846 0x19e43a48a450011)) (q (w 0x217c31c80ef01d6 0x1fcc36189450cc2 0x1ad439d46399c32 0x1fcc77687490216) (w 0x206442c86f3026a 0x1b0e14a855f01e6 0x177436186391231 0x17fc1ba86010082))) (q (q (w 0x17c4525437587be 0x97a31cc2bb0bf2 0x35843f946c38da2 0x1bce2098eb68da3) (w 0xdd4391c5fd0101 0x42c776850c86eb 0x4d460387fb1a86 0xb8c3ce86e505f6)) (q (w 0x3cc14a80070576 0x21fc4f1850d92ce 0x9f42864791852a 0x208442c8cc70f22) (w 0x9f643f855f01e6 0x8bc15d85711c49 0x1643a880710faa 0x41c69a810d01d6)))) (q (q (q (w 0x2484211811b0162 0x23f4188829504fa 0x20449f802302b2 0x139a117c87f0bfa) (w 0x4dc3fd87d500fa 0x26344b388211812 0x243c14a83670cc2 0x9f62fe80810a76)) (q (w 0x24841a781a11319 0x243c117853b04fa 0x17fc1ba86030c02 0x161c117c3df0322) (w 0x1d6423c8e4c84fb 0xd9e3678a230d9a 0x1d421bac6230c25 0xd3c4c643df8f02))) (q (q (w 0x114c30b86470a76 0x143629d834f1a7e 0x184e48181ff12d9 0x19e23c8cd611249) (w 0x43469a80eb00e2 0x17d408d4797820e 0x17f40fe47b392aa 0x1f8e78b8d610fc3)) (q (w 0x64459885ff04fa 0x261c63a48098bba 0x24a241cc56f12f6 0x20ee43a836b86d6) (w 0x20ec427c5fd1269 0x8bc2ff819104fa 0x374c0d441919012 0xc440b9879d0d62))))) (q (q (q (q (w 0x1c5447982890576 0xa5407985fd13be 0x1804483422f82b2 0x17fc494822f04fb) (w 0x106c44b422f915e 0x38ac196480991e6 0xe1c03e8849087a 0x225444487cd00fa)) (q (w 0x20244798535052a 0x82a196c191115e 0x341c30c8e630a02 0x1eb46de80e7126e) (w 0xa8c3ce86fb0e52 0x7f421183110576 0x23342e28515007a 0x24a413e8159125a))) (q (q (w 0x17fc11789170322 0x108c75740e7865a 0x245c06b86010082 0x17f438a8dff192a) (w 0x39c43a8dbd126e 0x39e2ee8191115e 0x22117cbdf0321 0x8ba151c499091a)) (q (w 0x271460b422f852a 0x8c2dc82bb1cda 0x120c2ff88b10c06 0xcb630088ab0fca) (w 0x1d6436781b71541 0xb0c05c8a2104ca 0x34a0dbc48302b2 0x101c15140d3882e)))) (q (q (q (w 0x6dc27a84f10fca 0x3fc069871f19f6 0x180c0118ccd0c2e 0x17fc11788b11156) (w 0x64429a866b0c02 0x10f6391819f0006 0x21a22dcc29517bd 0x64421e822f10ae)) (q (w 0xb5467d8bbc845f 0x14c18480d301da 0x215c5ef80ff00a2 0x64433585351066) (w 0x6442dc80e7045e 0x39c045805181ce 0x28c460b40ff8322 0xaec20b8ae70f4e))) (q (q (w 0x398c683820a845f 0x140439487ad0b12 0x564188811b0f3a 0x3282105c4230c32) (w 0xcb427b848d0932 0x18042ff8417100a 0x22fc42b88690cd6 0x3fc2fe80811b7a)) (q (w 0x328216ac0e70322 0x22b44298859178a 0x1c7c0db820b0fca 0x20415d82d51152) (w 0x36f42fe8023117e 0x22ac42b860310d2 0x3fc08c88b51162 0x39c335860100a2))))))) (q (q (q (q (q (q (w 0x6442e285ff0a2a 0x642073cae100a3 0x3fe073829517ba 0x82e18881590f65) (w 0x1440798add1a4d 0x14216ac0e7052a 0x7f216ac2d514ba 0xcb60c880ff0cca)) (q (w 0x1e6c05d8e9b0795 0xbe43178ad3067a 0xc0c300804108f2 0x39c0c885c50a2a) (w 0x4e430c82d5095a 0x204419682bb00a2 0xb562ee80510272 0x205207bc0f713bd))) (q (q (w 0x18bc3cd899d1bde 0x186409c82bb08f2 0x1042cb86030046 0x176400380f70c02) (w 0xb5407f80511a7e 0x7f40c8853501ce 0x3de0c880ff0cca 0x7f419a81390e55)) (q (w 0x10407b8673199e 0xb5433280e70a2a 0x176430180230c02 0x64429a80511a7e) (w 0x2c4402840e781fe 0x64407f865f01ce 0x39e29e8ae880a3 0x2ada07bc3a7124d)))) (q (q (q (w 0x37c40fe40ff8496 0x26147654191807a 0x17fc4a242d58d8e 0x92c442889b065b) (w 0x249c15d82d500a2 0x226a16ac0510046 0x180c16a43a78576 0x249c01e81fd01ee)) (q (w 0x2f245e28c5c81ef 0x3b544b3866b10a6 0x1b341b38759126e 0x20041d380f70622) (w 0x240c1888159036e 0x6de19680510496 0x6de0db85fd12d9 0x1c1c2f78cc50dc9))) (q (q (w 0x209c2b782db0d36 0x17f41fb89451416 0xb5602881b70bfe 0x24dc07b86130659) (w 0x52216ac5fd05aa 0x19c0e48e2b005e 0x14f414e807b1da6 0x221407b82350fb6)) (q (w 0x19e16a821f036e 0x2c409f8ed30fb5 0x25b415d847915a6 0x6dc442829d0bfa) (w 0xb5442b893685ab 0x6dc442806712ce 0x124c1b440678bba 0x1fc3e0806f0a1a))))) (q (q (q (q (w 0x10bc028826b053a 0x3dc03386030a76 0x348c755884680df 0x19c1a7806f126e) (w 0x1441358b7501ee 0x19e2ff80f700ce 0x19c037c6011229 0x25ec4c38aee80cf)) (q (w 0xa6c01140f78ade 0x36f44a98000836f 0xd9e300890e85ab 0x113216ac2d51b7a) (w 0xa3219ec0e5067a 0x223a146c46f0c36 0x298c3cd8173133a 0x1f221b4c619182e))) (q (q (w 0x22dc05882351da6 0x14416e836713b6 0xaec30085ff1212 0x4fc3e443a7853a) (w 0x241c52a81730ee6 0x180402883a70cd6 0xe9e29e829d0c2e 0x13ec072801d0cf9)) (q (w 0x2a3412e825f1dee 0x1b745738a9f04ea 0x9d6125826b0232 0x19c07386610b41) (w 0x39e2ee8601074e 0x39e073860115ad 0x15bc2418787175d 0x248414e8bde874f)))) (q (q (q (w 0x198479089668797 0x14414e8ae917be 0xf2e1e580e70a7a 0x36f40338be5102d) (w 0x1441e58931122e 0x407343cb81ce 0x19a21ec917125a 0x14f430b866106d2)) (q (w 0x113615d80510496 0x14f4249c66115d1 0xb742b280008a03 0x39c211850100ce) (w 0x140601180510496 0x8d40588ed30f95 0x19c16e88b713b6 0x14f414e8ae90cc2))) (q (q (w 0x10f428082bb00a2 0x192211ac0230796 0x2c414e81070bfe 0x140607380670846) (w 0x1404286c2dd13b5 0x8c15d805100ce 0x14f411a84931612 0x8d630183cb087a)) (q (w 0x8d41e5c5fd0e29 0xfe41888726846b 0x36f4490809711e2 0x246415d836900ce) (w 0x14f469f85970bfe 0x14430180230496 0x25e2fe81fd08f2 0x20644cc8aad1021)))))) (q (q (q (q (q (w 0xaec09c8ad30162 0x19bc16a842308f2 0x180c01185ff09ba 0x17f40fe853d0c2e) (w 0x8d40738097053a 0x14ac36e81e085ab 0x1a346f783350f6a 0x25c16a8dbd00ce)) (q (w 0x8c2cb85fd03fa 0x14428a86031a7e 0x25e11a80e70a7a 0x37c20f0c03f03bd) (w 0xaec4e88237196a 0x4645ad85030f5a 0x8d623c842304d6 0x35c32186d71b6d))) (q (q (w 0xb742298459094a 0xb562fa8a4c846f 0x1e9c36e81e11b6d 0xb7452a8139182e) (w 0x2a6c0e241e18576 0xecc076875100ea 0x33dc323845308ae 0xa7430b80671b7a)) (q (w 0xd2a1d9c53d1c36 0xd2e5c88b210a46 0x36942e483cf1501 0x318c58a82fb18da) (w 0x1b744c386e30f6a 0x2abc54586d5130a 0x11c41a5852702e6 0xaec226861908fe)))) (q (q (q (w 0x1454312866f07ee 0x92c0cf826b0232 0x185c2fe85ff0046 0x14416e863b0a7a) (w 0x359c4ea84568697 0x186454587f1094a 0x149c38a81731676 0xa742fe824b1a7e)) (q (w 0x1441d982dd0a7a 0x2c408a84d6887b 0x2b9c12e82610f56 0x115c25286430f6a) (w 0x9c0a8830901da 0x176c11b85230386 0xd2c335843d0b2e 0xf8c1d9863b05ba))) (q (q (w 0xa7430b85fd1c36 0x14430180230496 0x1c04b80e70a7a 0x9e458d8974804f) (w 0x25e17686d50f5a 0x9da073c0f10ea1 0x9ac08c827304a6 0x14416e80668387)) (q (w 0xf43038812846f 0x208440a8d610e2a 0x94e2668819100e 0xb6c30180230ca6) (w 0x1443308dbd0bfe 0x14411b8b5d05a2 0x17fc1b54237804e 0x36f449885fd0e2a))))) (q (q (q (q (w 0x35841e5426190ea 0x15bc188870c85db 0x98601382608697 0x2aea1d9c2bb0bb9) (w 0x21d411883b3116e 0x9840338051004e 0x884392857c87c7 0x1b7c540876d0396)) (q (w 0x18fc22e83ab079e 0x305c0e5c62d16b2 0x92c0fc87a70f6a 0x46428a86030046) (w 0x21d4496823704d6 0x19c30c8051004e 0xf2c1d983e304c2 0x94c51c892084c3))) (q (q (w 0x1b1c4c284f1099a 0x19846de893f0e5e 0x318c0e5425380a2 0x7e43d387b5182e) (w 0x92c13581190c32 0xf5429641cb8576 0x216444c43ab8b76 0xeac6638bc70912)) (q (w 0x24821d5c4f51436 0x35c1d584cd17e6 0x261454f827302e6 0x94c49f872f0d8e) (w 0x198415d824b04d6 0x1c540e580671b7a 0x14411b80270bfa 0x94e2ff82610a2a)))) (q (q (q (w 0x21cc40386dd1471 0x3adc5ac84c70f6a 0xf5c2788411094a 0x19c1b4846b09ee) (w 0x21fc29a866b1b7a 0x14412582bb04a6 0x9c13085fd0e2a 0x39e073845684a7)) (q (w 0x41a129c2530bb9 0x2f343d386dd0c96 0xaec4ed80b10c32 0x167c0bc8d8686d3) (w 0x283c5ac8da5155e 0x1ed405283ab930a 0x332437186e50f4e 0x21dc118884303f2))) (q (q (w 0xaec4ed83691276 0x17fc30180230496 0x144129826b0232 0x8dc2fe87150c32) (w 0x15841d54369804e 0x1b943d387b5014a 0x7e4664869b0dc6 0x9ac08c82311086)) (q (w 0xaec4ed824b0c32 0x31942ff88768757 0x1c5414d80230576 0x97478182f4879f) (w 0x2b9c4ce8db7155e 0xf3c3d3879b0dba 0x92c15d89db0756 0x18641b4829b0046)))))))) (q (q (q (q (q (w 0x14413581190a2a 0x8dc2fe871504a6 0x346c43842f5804e 0x13c439b816f0546) (w 0x13341d7804b14b2 0x73c12f88730162 0x1e9c382822715ce 0x9ac08c8bcd0d36)) (q (w 0x15bc43d82bb0496 0x89c01f89488097 0x2a7c139825d04be 0x1b7457382fb193e) (w 0x92c13581190dd6 0x1324379416f8576 0x73e27884f707ae 0x1efc467839b10dd))) (q (q (w 0x1e9c388846b039e 0x12c30e816f0f0a 0x145443d88770ade 0x180c01185ff0b8a) (w 0x26da025c0510cc2 0x187454f8273014a 0x5be125826b0232 0x37a40908433017d)) (q (w 0x19c418282a50d2a 0x5e4052867f136e 0x9ac08c8a9f04e6 0x97c12e815702de) (w 0x92c507858d0576 0x55c0b7862f130a 0x261c2c6825d04be 0x1b9449d8985141e)))) (q (q (q (w 0x12c42186d30dc6 0x180c011824b0576 0x94c17a80670bfe 0x14428a85fd0e2a) (w 0x12e1308027046e 0x115a05fc60f0045 0x1bea073c0e701da 0x20e2090c3fb086e)) (q (w 0x261c2b7870d029a 0x5be16e81ca829b 0x1b740fc871311d1 0x73e125826b0232) (w 0x72e09c81cb100d 0x12c11bc5ff1e2d 0xb7416c806684a7 0x98629a804b00a2))) (q (q (w 0x9ca151ca971629 0x358459842a589f6 0x12c12985dd166a 0x34d40a44253804e) (w 0xa6c62780c9185e 0xa6e6b082de8293 0x94a0b7c62702dd 0x72c03342d99b7a)) (q (w 0x1454301802305b2 0x12c3138051004e 0x9e12982610b8a 0x9e0138b2d0095) (w 0x9a025c49f1321 0xc4443840278bfa 0x524011405190de 0x5262438cce80cf))))) (q (q (q (q (w 0x2c842e0821d0139 0x87621488168397 0x1234129c00f1311 0x94a130c49911b6) (w 0x2f2452c82538026 0xf0c1b642d9878e 0xbd63bd86fb07de 0x9ca182c49b05b1)) (q (w 0xb742fc85f11bd6 0x3b541578b8e86d3 0xc444bd834b0f1e 0x16ec269864e8757) (w 0x11bc30d898a879f 0x261c63243d5894e 0xfee205825287c7 0x2b9c3ac87a70545))) (q (q (w 0x97615d825d0d9a 0x1bda151c2bb0a19 0x261c3bf868f15ee 0x15bc36a86d9141e) (w 0xf5c2648252887b 0x9821e3c3c709e2 0xe6e330839b0a36 0x15441d0860111dd)) (q (w 0x3ba46b243a18926 0x23c4266844d88a6 0x154433080270742 0x319404443a18926) (w 0x11761d089030586 0x1214010c02108c5 0x320c284801908ea 0x2b6c27c899b07a6)))) (q (w 0x230422e85ff11ea 0x1eb44c3897b11f2 0x18645b387af0ec6 0x23dc47e83a11206) (w 0x22ec4a5004e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,92915846799445),(3,163),(4,119860593524869),(6,2150173131189928875084353894891550),(7,119860593524871),(8,1148557009174143191),(9,119860593524883),(10,702641815212294172),(12,761166616981053492),(16,2150158272584468679683760567369765),(17,1474612),(18,8117526773515532419205),(19,2040039),(20,108314244595845),(21,7637857377803532640389),(22,8117526769116613157012),(26,59243748473242993550229637),(29,1013431976714674321),(30,16979255381),(32,136903426236500),(36,855785096552194183),(37,76472601794365677871710348),(40,7822320299544079278120),(48,59489890207579233004888689874076762128),(51,9187446908948635852852),(52,42374010715946587046437488984683856004),(55,139654687866964),(57,7674750854955835465861),(64,138555177050236),(68,136902620250184),(69,1121528813467394198),(71,8154397711225463095432),(75,1030031097134276649949784752159),(83,136901412290614),(87,38387453520386983515840553),(94,1116972981668618372),(95,1744948),(105,77380144830938617283666056),(109,172884213733421723996520405304915253436447),(115,131956295262340),(116,51509329287318229683920250671667920900),(123,15385147569556373078084),(127,1387177408398270484),(137,9408956494009484419229),(138,986374640124461203),(140,1491011),(141,30528513261094473681895444),(143,557140121105158536195325837469),(144,2048763558144870203021163397152785),(146,110511455912069),(147,101167351906439),(148,76170444013856571673182348),(161,421967749017621098016838501415330152333316),(162,1153061707440685271),(163,127008023060627),(164,8560302679977648242821),(165,1153054010859307153),(166,126038375674401963643805756),(167,12101528027100852330564),(176,10773348923201055662084),(177,2031713),(179,15385147559110341468186),(180,4686036006804967432262),(183,38388006963242140734758953),(184,1026919682631049348),(190,110513066680477),(191,38387896273771052065546287),(193,886453927976544622506294968343),(194,10847144907794660253702),(195,136902687924374),(196,38386863039906499495591956),(197,2031840),(200,1531277205459083284),(201,1121528813467713737),(203,7748194942240954539450896461873196),(204,38387896273771049448300582),(205,1035923583082487942),(206,1035927981732978822),(208,9408961005855583166665),(209,7261914757906635710466344683380773),(210,89462466222551896017911816),(211,1333127614860410916),(215,1153054010859290769),(219,16711622708),(220,1400681610680434729),(223,123709488201863),(225,767554863178799545422083964932),(229,76775645059159007155069068),(231,71946615422696261450314445896686911492),(233,108210962383546307593183300),(235,12544240880419607224340),(236,1013431975708008605),(238,4686036006804967055413),(239,6287759928510736227634059071889414),(240,2576175533993429202830646627966997),(241,102266259734690),(243,71946493676245762537683182017566621702),(244,4685981958111276752969),(245,14020966716627682312237),(246,15385147558008279416877),(250,115154243088435036375621705),(251,633901471333153050184327495884),(252,15975159623998408925225),(253,114860497212371975625351241),(254,2064508),(255,64984374999267035268685897),(257,267425577257171169380632272937),(258,886396201694690895436865437737),(259,886454532439467932373360123908),(260,487305287043602413890328299680920874065986),(261,3726625148993387438100),(262,130870278536229392593764366),(263,67703388065141287540940853),(269,9445872506202488275101),(270,1008876141962518583),(273,1387177408666705956),(277,4685743240939995267092),(279,765124324423164410108444647477),(281,13134644792563942072388),(282,38388006895679902000275484),(283,16710926433),(284,16644276255),(285,1085469776657268881),(290,30225949719762040749342724),(292,255046176679795871702692831273),(297,131956026753228),(299,255041944849045824154621853700),(302,4612172462716038299684),(304,1080987620459790493),(305,37782326446705681499455508),(310,9150490384152678023316),(311,68725181423645),(314,1072088114281993254781722206246),(318,136904230830164),(326,4612122919274396909628),(331,262470492369558262365773406226),(332,1657386792661942313),(333,9187041560786742091806),(337,4686036006801745813524),(338,122112945239815046994165782),(339,9445872506202152755387),(340,1121528813736173752),(342,31133566511758590756855830),(354,14020088508101261893661),(355,851279847053607069),(356,1139514621251829917),(357,990895282651799685),(358,309519165997544756919495245870),(362,37783101282031965538123829),(364,77380107905922524633079953),(367,16710926366),(370,262474421489161483201370275844),(371,15385156547615750807578),(372,279808000370424893023302664236),(373,25692699261630871540932613),(374,9186987510997029658665),(375,140200551833772),(376,77078208514932941027475639),(377,9187514493730982510664),(378,15348200035463169908804),(380,4686035998007800537158),(382,80273342496835),(383,14647097636781151133702),(384,37783433305411993446514748),(385,67),(386,77380587588825184271048849),(387,887298196832829572),(388,896305396087570564),(397,139104865665236),(398,1278049),(399,812186592452325406393152118854),(405,1026937276964864197),(406,139654687866980),(407,959378884239335556),(408,1026937276696404100),(409,70126110207823037634510980),(411,6936816843473492732753889496047622),(414,12617996332615961337863),(417,1153045213423575185),(420,136345280765975),(421,126035128889805807785943100),(425,5213195832404227413127376074506390),(427,122060220784775),(428,1135025313731870844),(429,1035945575865450695),(430,963870385748639877),(431,1035941177416278150),(432,1035945575462789254),(433,1035945575865442438),(435,136905304703060),(436,572017631386066966),(437,75264044995183321272811561),(439,4685981949314176983088),(442,8855477605104289464452),(443,139647641436191),(444,1080982121559294135),(446,841831266642862133021270769670),(447,77380144799410672321093833),(452,93393320049403090404974596),(453,15680304481935450497072),(454,15053020595190753755202),(456,923326993851793540),(458,932334193106534532),(460,123709353918621),(461,9408961005855583051933),(462,557138912068617926376648736870),(464,1148554809278013512),(465,118210990375047),(466,85771705958532),(467,309519165702374335941498544157),(468,33853944789817235360546820),(469,1032497610029993788973370744905),(471,140202833797267),(473,16711131197),(476,77077507502626044510847176),(478,1148550411634614491),(481,1657386792527716423),(482,584377824689800799288105926788),(483,9445881515600766533777),(485,16711123040),(486,15033761832),(487,1153061707843297487),(488,7933005284632488460420),(489,13208377720165559361615),(490,4612172460519565484112),(491,140752589652175),(493,932341889620869256),(495,1080965075706200198),(497,15385156583353502965820),(499,16040190086),(505,9371851314135160569910),(507,1135044010395533352),(509,8855450585157538005193),(511,569503196165815055808589086760),(513,42540468476323464228437028212485521542),(514,9445881507354227957967),(518,1153045214363574485),(519,9335083938325132976273),(522,8892253978219175354504),(527,15237582624166085443646),(528,108210298300759652438523911),(531,487303126865555194244120209429155826581548),(532,69824827285535),(533,3099179117818564100100),(534,30528992813381748808515604),(536,13208868674098198011987),(539,15385039471619370197028),(541,1117016417478811854),(542,1000349550337257283003001471029),(544,3992003550497998489720630091124939186430754860),(550,9445881510103007027400),(551,8377269068681075484414153811632150),(558,41377089704250805617356187918792196125),(559,140754200109225),(560,1139547610493493417),(562,4685720721842011086868),(563,72544072541028086879649924),(566,114852565035843692616187925),(569,59485103001838242485684987619474292740),(571,1148557009844174920),(573,314473646016437487651898409001),(576,14020088513048997437500),(583,228702579818544),(584,1013427027905683604),(590,959379434061930644),(592,1135030266232471759),(596,119688342092277903713206338),(599,1035883995898568791),(600,12987079838376689000521),(601,31133049903827740552118294),(604,519972560685230346670207241320874834755615),(609,76472159068007057859854468),(618,38387195256953955764576297),(620,70126110207819738898407560),(626,1148544913673740489),(627,8855342488319442526344),(629,13208377720165357707305),(637,1819512527802261548),(639,4169450593402741030960),(643,15089999660526044921902),(645,13134536697924534214661),(647,1116993873194958982),(652,4686035991408582983709),(654,108207052178234428816678950),(655,77078356133924276428005582),(656,1148557009375387855),(664,37782916823603376103792713),(674,64987179291709346206105745),(681,12544348973408069525572),(684,9150634525732254580777),(686,1589839394113216572),(687,1040455223410811063),(689,3948067158065498464297),(691,7181353014),(692,13245334270803194994789),(693,8486011239493997764656),(696,10957820880733260390441),(703,86321730297989),(704,37480722248663321169739820),(707,16107962480),(708,15348082927576656674823),(709,72845898136035275568423052),(710,11363757328498919055401),(712,255041945254959779763485745174),(713,38387195184879868917915677),(714,1135037413527748780),(724,99136086609449551411879943),(725,14093884491596093415511),(726,628943061603883831368224251945),(727,13503584176538181550126),(730,6715317451105015078933),(735,1080995317645164718),(737,1144045712428294318),(739,7379508363184359145493),(745,8486204891529061244949),(746,4685936917164583174191),(747,9445881515601102094555),(750,2039860),(751,17046929534),(753,12544222866021097775177),(754,2072673),(765,127008022642823),(772,968375087236694163),(776,9150404814658233073809),(784,140202431144086),(785,1080982120351064196),(792,37783433323425291303231529),(794,47151317081283818200383516),(795,1842034377115516977),(796,563009332619681812),(802,2072790),(805,1396198906136027189),(806,100615448461398),(810,9445881516150522241214),(812,12987070831177568526416),(813,1080956828496298056),(826,1769950938648330244),(827,1787965337157812228),(828,80273342496881),(829,1751958533056086060),(830,1823994134176776196),(832,26296424243129542303277076),(833,15385147558010427047996),(834,37783101291044111924101137),(835,15435874401),(836,1044949476249731241),(837,123709756727431),(841,14094852773211485233174),(843,38388006967746290587762729),(844,140204712927451),(846,4685981931720245878804),(847,3318043),(848,3318049),(849,3252517),(850,614056042328513177039824937013),(851,140202833797318),(852,3252519),(853,49183504813245866964854251157456994308),(854,309521885785499995704404811836),(857,8458339278116590256567403608973333),(858,118209782030471),(859,34156213174254881468891177),(860,3547433),(861,14352044320389790793794),(862,14499618272979467206722),(863,1783483730447679532),(864,68916446482412814499717262),(865,114859316620748507757060116),(866,3099179116718851145732),(868,117108525678728),(869,126035128835757662777286697),(872,68914527665196939723743260),(873,4612194980714644938793),(878,3547447),(879,14942340130748496445506),(880,1540298698364862486),(885,3547457),(886,3252549),(888,8191322731717166416004),(890,29319919527918515348176916),(894,13208440776058035019846),(895,3481929),(896,31133234447846166000902212),(899,1441220604396478512),(900,14610298737421724516418),(901,594279229125681128751108784272),(902,15385147566807593812028),(903,1878068121400131634),(904,1711436585126035509),(906,138555176222816),(908,51178016225478991900676069276831260692),(910,2072663),(911,8412616117598292582454),(913,16711950460),(919,11363649245956488470569),(921,588028202835370778104799794103038349844486),(922,80273342496875),(923,756685010740740136),(924,1022569606016082725675769102377),(925,1026900988382969956),(926,31133566520768538924982345),(928,900800198816596040),(929,14093884491596093440031),(932,123708816728197),(933,954843394345042004),(934,1134987379439861884),(935,1143994578694602878),(936,131951194325124),(938,15385071001765033975876),(939,3449189),(940,3481957),(943,255046176679849920946541740040),(945,3449191),(946,3481959),(949,3984960646211910934569),(951,37783470270965980770877486),(954,963850593599782998),(955,7932829615108083712054),(959,3481969),(960,12349259909),(964,819735405523927094),(965,1035908187637710950),(966,1008886589873487968),(967,126035128889805807785943060),(968,76170222351147474696445993),(969,2031772),(970,309519165997544756919897989124),(971,828762946683412593),(972,108202661339699891323461673),(974,15385039458423552778281),(975,1085494518890438791),(980,1013422626637512837),(981,138548934582325),(989,31133566489239492302766102),(990,51177427936563469212387987540404125700),(994,9482774990001538523286),(995,51177427936563469212387987541813526534),(1001,32644723813294625893433412),(1007,136354073264332),(1008,2039932),(1009,9187505431551314141225),(1011,963850594338021462),(1012,1153061708514468047),(1020,1121528813937500344),(1025,314474552710761668426156384304),(1030,1153045214430625887),(1031,80273342496798),(1039,6267579042081335271672296522612780),(1044,2072676),(1046,1035946125218201747),(1047,14056905429558061867081),(1048,1945624866401779772),(1050,136351724003460),(1051,15385147558008749203492),(1054,32644797613767974040444964),(1055,77078319244940828349309135),(1056,31133049917338539434254358),(1057,11806479219254102499369),(1058,14020088508101865996339),(1061,13134545706772720951337),(1062,37783101291044111051563044),(1063,136904231059552),(1064,77379738971042149819809991),(1065,127008694264015),(1066,20605326109423714648438051064108302364),(1067,136905372737705),(1068,123709756727446),(1069,1035946125218201748),(1070,1153054010859233485),(1072,9187564039927511089359),(1073,1072164276793168497290850508841),(1074,8892371098751414640836),(1078,1139547060267884750),(1093,314473646385412919117069566022),(1094,136902620020788),(1096,1139528367697362984),(1097,1116992771669549141),(1102,7674773355910401163398),(1105,2031760),(1106,1032512118910716580204273639445),(1107,1153061707440586959),(1121,936828446616649777),(1123,954862087519248519),(1125,15436873830),(1127,13577366650332836864017),(1128,3800421137435417001991),(1129,1085491218744918185),(1130,936859236700815505),(1131,12618036865013211799574),(1132,38552277396536743466215520819259424900),(1134,1153061707239080118),(1136,14647106643980540108804),(1138,136349240836228),(1141,8301958157414907936913),(1142,1153061707239055532),(1149,38388006967746290587762736),(1158,1657456611449118793),(1167,1396149973305188390),(1175,9371594577064925405193),(1182,12618144960200965808201),(1196,1612356293946564646),(1198,13134536697925339521029),(1200,563008784071827497),(1207,12618036868861838114889),(1208,12618036870511105556559),(1209,1720444885033271358),(1210,14093884498192558907423),(1211,1540282755446382614),(1212,1603340297994674249),(1213,3416421),(1214,140202833797303),(1215,140202162643142),(1216,3383639),(1217,945851176566060885467527635054),(1218,3383607),(1219,3416445),(1223,15237582629114559127614),(1224,8117549263472565567628),(1225,1711436584253612092),(1226,1013431976714641553),(1227,1396149973036736534),(1229,14020097521898996146268),(1230,3383679),(1231,3137917),(1232,38388006882168002063015965),(1233,4686035995259021262879),(1234,12617964806318856790047),(1235,2031633),(1236,1013428127551529110),(1237,3121521),(1238,38388006967749042118557776),(1239,15385039474917905080356),(1240,1612349146651205702),(1242,255046176163273525740431646761),(1243,2150098843603716459575852614696964),(1244,3121473),(1245,1013431976244936861),(1246,9445818456959444811977),(1248,31133049971391631775154196),(1249,12415565864),(1250,3121461),(1251,2535563671855190644012429787316228),(1252,2548021),(1253,1153058407294894249),(1256,3416405),(1258,1008924524165496928),(1260,3514721),(1263,127008023060630),(1264,3449173),(1266,5111761501465224958596606862622853),(1267,1148557008301686999),(1268,1657386792527724585),(1269,1139537164662710374),(1270,1441214007326769193),(1271,2629943),(1272,1153058409979388088),(1273,38386863030895451614470164),(1274,828761847775805576),(1276,255046176679795867854066466838),(1277,1153054010859290825),(1278,1013430876867518609),(1279,3023207),(1280,8043748802220925706402),(1281,262470492037476332793191841836),(1282,2072628),(1284,118210990096519),(1285,9371972920119111884869),(1286,1044947826982305928),(1287,3416373),(1289,16980574422),(1290,4612068869479382556701),(1291,1121528814003601508),(1293,140752589668557),(1294,421967749342159458715783104809592705564676),(1295,30528992889958886600376340),(1297,3514709),(1298,38388006967746290453504048),(1299,3383655),(1300,123709488226505),(1303,15384967400829514850324),(1308,1396163716932083743),(1309,13134568225872584286281),(1311,999920078253432979),(1312,1153045214095073481),(1318,37783101282035264676986933),(1319,1391681012522254396),(1320,14362574934),(1321,110510986133649),(1322,4686035998005652791334),(1324,1153045214095073425),(1325,16644177951),(1326,14362091606),(1327,574473698252265855907775185030),(1328,8412544060557433536612),(1329,38388006873147058443141158),(1330,1153060607929049303),(1332,1148545463832207567),(1336,309517654545131344502293340220),(1338,419248647526212502388084480795719975976966),(1339,34155880916661281571020838),(1340,8301976196004551507984),(1341,101165606961285),(1342,936859236700815493),(1343,37783433282875301464260644),(1346,1148557008301646014),(1347,1724930340168548422),(1348,3449161),(1349,38387896201690914952200230),(1350,1396163716931960851),(1351,262470492295739760873408970758),(1353,1387141674270367780),(1354,11990861078954968186946),(1359,1396149973036736550),(1362,3121495),(1363,3514711),(1365,10920927384338698674214),(1366,136902687924372),(1367,1396185707164639270),(1369,37783101282031965672456265),(1372,93997782959226897801060393),(1373,136904230862944),(1374,80273342496865),(1375,34155733401264832295256072),(1377,1711436586065731629),(1378,14020088513050473570349),(1379,3514697),(1381,24181209932205710035435528),(1382,981897982156275784),(1383,12544240884268099321929),(1384,3121493),(1385,4612100396326377136148),(1386,279805582297442758076450619465),(1389,8855464086055177527368),(1392,12214607926),(1393,136903425556564),(1394,279807698139001512914401493030),(1395,3547445),(1397,2150190453584585897409895756611588),(1400,140203706007647),(1401,3468379745757912539167),(1403,1711436585125765173),(1404,10920981453922841731110),(1405,70126184003803232857030790),(1406,1391682107537244198),(1410,3481897),(1413,1396163716931960863),(1414,14227873876),(1416,17046683745),(1417,100064081469494),(1419,1157562006184059030),(1420,1148554810352017592),(1422,7674638263315883761806),(1426,1387176309222187028),(1430,16912449633),(1431,936828446616682629),(1432,11275083816),(1433,13422567496),(1434,16107044961),(1435,16711123041),(1436,11438125309278198079526),(1438,1396146124611698719),(1439,563003285439946772),(1441,4612235505416387600413),(1444,4686035992509906731039),(1446,14899929271),(1447,9445818464106941358256),(1449,38388006967749042118574128),(1452,1720444885033271351),(1455,15033663584),(1457,1612349146651058246),(1459,14093884496544566927454),(1462,38387564232372776082063408),(1463,5030607103040759198264794079887496),(1464,140752588628049),(1465,17047216301),(1467,5571488736138276519967),(1468,1117016417478754461),(1470,123709488226502),(1471,123709756727494),(1472,118210789040275),(1475,38388006841633956014825492),(1476,33249260460539738727956502),(1478,109413756493959),(1483,1711436585126027349),(1486,4169450589554852831249),(1487,34156213174254881468710950),(1490,12349399175),(1491,31133234447846165530722324),(1496,309517654471344368206515503124),(1498,309521885785527021148983107625),(1499,14093884498193834369118),(1501,1117016417277452433),(1504,1153054010859249871),(1506,1153054010859167901),(1508,1153045214363574429),(1509,110513267908741),(1510,14020088513050473963580),(1512,175934679687228),(1513,1720497666020860029),(1521,1035945576267300947),(1525,1013430327111630998),(1530,14020088513048594579485),(1531,93700606277005852295995423),(1534,117659959222405),(1536,7748766889280406320438368174661726),(1537,13577375657532561612848),(1538,140202632265839),(1539,131951059410985),(1540,4686035992510107738141),(1542,70125113953013925757911172),(1543,9408668240540165488790),(1544,8892344050210917417096),(1545,13208332683068834390054),(1546,4686035992509906411542),(1547,1711437685778513980),(1549,98966516506685),(1550,12544348966810663952413),(1552,1720444885033213983),(1559,101167217647749),(1560,3210003715043230998548),(1564,1441214007326769197),(1565,6973432271944817221673),(1566,1720444882952609847),(1567,792713258406576209),(1569,1148554259522642124),(1573,202317723689008),(1575,118209849499795),(1577,1531277205727518788),(1578,13208332681418425950249),(1579,13208332683067693391913),(1586,14020097521898996146236),(1587,940910600596194861120471334972),(1588,208915598762076),(1589,1711436584052031547),(1590,14094753694022032130095),(1593,127008492937417),(1598,208915598639163),(1601,1603340847884836932),(1611,118207567093831),(1612,119687788577355255106830352),(1615,1441220607819104301),(1618,2271899778577775274351287710793772),(1619,1819512527466668073),(1622,1445725307562344510),(1624,14647034586384019038212),(1631,2941239),(1636,4685743240939995267094),(1637,70126110207819738898301060),(1640,70126110207823587592184006),(1642,9445881515601102094542),(1643,7674750867053080666247),(1645,262474118076930293647676858374),(1646,564564738657337360201624387716),(1647,1720444885033402462),(1648,1153058407294886057),(1649,8117490733720443977873),(1652,1657386792661884945),(1655,1396172513025081391),(1657,2031645),(1658,140202431144134),(1667,15089819494550180372486),(1679,1540298698834763798),(1681,1040455223679312073),(1682,101165607035013),(1683,14430027959),(1687,13208377720165357969481),(1688,14093884491596093440062),(1690,12349243527),(1694,756691059061342248),(1698,107598198429891477224464425),(1701,31133566480230643780583444),(1702,77380144848956865694474416),(1705,1819524075560099884),(1706,1603340847884836900),(1707,1153054010859307209),(1710,1387141674270367764),(1711,110510986133639),(1712,563012082606710825),(1716,15385147560759206117436),(1717,1139534415481462938),(1722,12349145111),(1727,15385134050509878386741),(1728,1013430876867518665),(1732,11363577188362316300317),(1736,990895282651840645),(1737,123709488226439),(1740,8892375602350102446216),(1741,14430101654),(1742,36875853429412795251048468),(1747,34156213174253781957345348),(1751,1724939137335443526),(1752,131957436235919),(1754,110513268121735),(1755,1396185707164639254),(1757,122608030015634),(1761,138551150149807),(1763,2535563671855448907461402672087084),(1766,1148541614803345562),(1767,12348219413),(1768,1044949476249747625),(1773,2576128491667288936085707345477676),(1774,126035018141776923609833493),(1780,15237573608719084118071),(1782,14094316844858177626215),(1785,136349979156614),(1789,13208332681418627137543),(1793,8412679160296561352741),(1795,2150158272886700134584118252052486),(1798,101166412382353),(1802,4686022490505305563183),(1803,11363649242107862130708),(1804,562997787881807901),(1806,119687567288493311217205314),(1809,120960574890117),(1810,10920927384338698674184),(1812,118209849516198),(1813,12349235336),(1814,11437445230550093045801),(1816,14093884498193834369086),(1819,31133566511758590756855849),(1820,1044949476249747601),(1821,117110337503365),(1828,118209849516168),(1829,12987016787982040137801),(1833,1657386791655301168),(1836,2150190453584401461496005454520324),(1838,1035941177416278183),(1839,12349145109),(1844,1657386792527724561),(1845,208915598762037),(1851,208915598770235),(1856,1333091880732368901),(1857,227056332455986),(1859,1387137825308483604),(1863,14093884491595489198127),(1865,119688268305299409180672066),(1871,101553901355195060925857864),(1873,13577375657532225880105),(1883,981897982156013608),(1884,59243416400319521383055493),(1886,5192928284126082183797983338430668),(1887,1819512527668027438),(1889,12617964804669790478343),(1890,77077839584549018143350918),(1891,1603338098971279396),(1892,11275567144),(1896,12617964804669790674951),(1897,101166412365969),(1902,1008892638194090080),(1904,68010268698575899948548112),(1905,9150598490336890831049),(1910,101165607075987),(1918,13577312601638340788271),(1919,756674562762661928),(1924,8195039380925048233427537897537589),(1927,2150145887743171664255145149112326),(1931,15301640289),(1938,9335174021312796885161)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749370 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x120c23a83c30041 0x266c37e8c830a12 0x230447a8adb09f2 0xe7c2ff88fd11f2) (w 0x23c426384cb159a 0x261c3b1877f08ba 0x1eb43d787b112f6 0x240c3f5861916ce)) (q (w 0xe8401388f711fa 0x2fd46334021894a 0x180c30080230586 0x120c48a42c38c32) (w 0x15bc30080230e22 0xb0e16189450c06 0x13a4641830b0d11 0x22fc4a28ce10ade))) (q (q (w 0x11762a8802712a2 0x2e341ee837906c5 0x3384274807f070a 0x11745db88b30526) (w 0x1e6c3d0899d0eae 0x842ff85510586 0x9c1d084a50102 0x268417188208043)) (q (w 0x180c3008023121e 0x12941d0802112ce 0x267c63240218102 0x306c161cbb70527) (w 0x1fd43f988010c06 0x9c2ff80210ff6 0x8604084a50742 0x1fd44d082f31215)))) (q (q (q (w 0x8c01381dd05ba 0x8425286030102 0x97a179c3a10bbe 0xafc1258c170246) (w 0x1eb457389870bba 0x259c3fd8b590f6a 0x12941d0802105e6 0x13a46e840218102)) (q (w 0x196c14e845f09ce 0x48e01088fd0aa2 0x17fc3d683e311e9 0x9c47b8903176e) (w 0x3742179c4a50742 0x272c274807f09ce 0x2041798551053a 0x2232010c1230042))) (q (q (w 0x82091c02302fa 0x97a010c0810766 0x283c4c3870d08da 0xba41e189b082fb) (w 0x39dc5cb847f1b8e 0x82174c56f0c66 0x16546a640218bfa 0x7dc2e1821303a2)) (q (w 0x820fbc41719a2 0xcd40b4402190ae 0x9c47b88f108a6 0x23f400085fd0102) (w 0x240c47c802110ae 0x180404488ef0742 0xfac1858da68003 0xcd403f8dd10706))))) (q (q (q (q (w 0x166427c856f02d2 0x1fcc5e58a6082d3 0x20645a689191812 0x1fc14e88b11212) (w 0x2042a881690bfe 0x5a40ee85dc82d3 0x5a604080010042 0x139c55685ff09b1)) (q (w 0x84e14e807f0aa2 0xc4459837915f5 0x231c06b80d51b6e 0x9c55681871c56) (w 0x95403f829d0aa2 0x120c60b87a70dba 0x177415d82130fea 0x118404081691216))) (q (q (w 0x42a880270c02 0xbc37840d58b8a 0x9c1bc83a314be 0x1fc7158aad0aa2) (w 0x30345fb402f853a 0x1ed40918bcb0dba 0x15446048c210ff6 0xa74792808100fe)) (q (w 0x24840c38601121e 0x215c0108001005e 0x1c06a88571042 0x48e27c8a4c81ab) (w 0xdda018c03115f5 0x14c4138dd10832 0x38ac0c385510e9e 0xc20b4c29d00fe)))) (q (q (q (w 0x2ab401781690006 0x1c06a885700fe 0x154401083a1004e 0x21140be40018002) (w 0x69a010c56f130e 0x17fc2ab402f82f6 0xffa018c0270c2e 0x28ea06ac24b004e)) (q (w 0x9644bd870f0c52 0x112c15687bb0e52 0x13e402880d71382 0x17fc01888770116) (w 0x10bc06a8869052a 0x137401e87150846 0x9c43c833b06ca 0x21fc77f81e88063))) (q (q (w 0xc4330866b110a 0xc62ee802710f2 0x29645e483431d6d 0x5a61938afa81ab) (w 0x13c420584c71d6d 0x114a0beca4109ee 0x175a0c3c02710a2 0xc7a0d3c0270992)) (q (w 0x10b2109c56f0aea 0x138a12cc31902be 0x265a179c3f10956 0x32c24e437781ae) (w 0xece4c984c48743 0x21d21e1c6011101 0x132c43043e38272 0xffe46882fe87e3)))))) (q (q (q (q (q (w 0x2b4a064c0c90045 0x13441dc442d8576 0x38c42043b9872e 0x346068802288bb) (w 0x8a134c2690045 0x33401140c38186 0x117e3068022819b 0x8a133c2670045)) (q (w 0x95414f428f851e 0x5c612a8170853f 0x8a167c255059d 0x9546e142c7858e) (w 0x118e627802288c3 0x231a236cc2f0045 0x9542e3446f84aa 0x9b612a826c88eb))) (q (q (w 0x4a2242c9f50045 0x954308412984aa 0x8e1d5802284ab 0xeae48880271215) (w 0x3622243c89312d5 0x11bc69a44898496 0x12760638eb88927 0x160c2f683ad0a25)) (q (w 0xfee20083fa893f 0x371c501831701ed 0x3de2b78987172e 0x17cc12f89c505d1) (w 0x1dec3b0884d02ba 0x175a174c2bb0042 0x13d46ab83fb1a46 0x3b8c27b4401899a)))) (q (q (q (w 0x13165208b791792 0x119a26bc2b30a0d 0x2132233c34f14fa 0x1b0a160c2c102ba) (w 0xfea26cca0f130e 0xe42012c02516fe 0x17141294501800e 0x18044a6439d873a)) (q (w 0x28a41ce8d230a07 0xe040238750873b 0x277c1a780250152 0xc84248850310ca) (w 0x1162012c39d0816 0xc22023c35119ae 0x2a671180c5000e 0x11c71180c50a01))) (q (q (w 0x11e20583210922 0xd444d48beb001d 0x180407d8b6e8613 0x1d44183845911a6) (w 0x145430581bf0152 0x1c0628e23008e 0x1c1834025804a 0x940df8443064e)) (q (w 0x2b42344025808e 0x9400984c708ae 0x12e2012c0471452 0x28a421d40478c32) (w 0x2802012c0250c02 0x2442054c48b092e 0xf40fe40fb8bfa 0xc1e2668404837f))))) (q (q (q (q (w 0xe3c1cb84a307ad 0x2f0443684f68643 0x1b407881048703 0x19ac3c88920873b) (w 0x5ec52a44058cce 0x1f2c09b88148817 0x2412002c0050fce 0x1a143bd8311029a)) (q (w 0x10ee76987cb119e 0xaec3f7821b1249 0x43210dc2af0572 0x29421aec35d052a) (w 0x16002835d018e 0x1d640d4801b1095 0x1cbc3668389160a 0x5ec3b5856d0436))) (q (q (w 0x1e4404589208037 0x6c45685fd0c9a 0x246c4398e03080a 0x6e48c8005004e) (w 0x1dec4678e0d0f95 0x15bc21d80b109b2 0x17f432689250576 0x400280271236)) (q (w 0x1642b8921053a 0x36744828cef05d1 0x136431c86010daa 0xaec2b7843b0162) (w 0x427c88c9123a 0x246c42b8921053a 0x14456824b004e 0x143228924800b)))) (q (q (q (w 0x177449189190036 0xa4c71840059246 0x6643b289588037 0xb7455785990db2) (w 0x248c2ff80048117 0x11e40f0842c800b 0x1452e89168333 0x7862b78530800b)) (q (w 0x7c103421b88f2 0x7e1258e171096 0x289c54f82d30409 0x1cbc2bd86c7130a) (w 0x35a2103c17b0ed6 0x11e421682bb114a 0xba6064810c8527 0x208a1aec0c9020d))) (q (q (w 0x13ac3de44059346 0x97c0a981570bee 0x89477e443b84ca 0x289c5b18446844b) (w 0x12ac2cd83411302 0x11a633186548887 0x2b9c40f87a71589 0x198444244918c32)) (q (w 0x12e61fd84ec8947 0x1e5c08586b51a79 0x77443480f3052a 0x17fc440406780ce) (w 0x17340f782fa89b3 0xc444041ef845a 0xc643783c310e2 0x1962275c2e11d1d))))))) (q (q (q (q (q (q (w 0xfbc2e5450187f2 0x2dfc345835e8a07 0x142660481be8a0f 0x141a286ce19037d) (w 0xfa21cbc027072e 0xbfc1be4217842e 0x8d611a81be86fb 0x16642f88ded0861)) (q (w 0x3adc5008b7c87d3 0x10c64158499091a 0x3adc26381371dc1 0x3b440387370f52) (w 0x34f42188d8106ca 0x220c0ee88688a0f 0x19ac333835310fe 0x220443c83c30bba))) (q (q (w 0x221422c817d06f6 0x41439b8147075e 0x10c469e8507024a 0x332c30a888086a7) (w 0xc1a8806d0746 0xf0c218817d06a6 0x5f640383e309b2 0x1c446b48505106d)) (q (w 0xd464c384790576 0x21521a9ca0112fd 0x19c251437b87f2 0x220c34287bf01aa) (w 0xf0c028886f0bfa 0x1364013887910ee 0x1461e6888102fa 0x19ac5e08bc51d6d)))) (q (q (q (w 0x5f41cb805110fe 0x1464408b3110ea 0x19ac2a5883f03ed 0x13242764067804e) (w 0x105c1c9848d03ee 0xf0c0338eb681ab 0x12644fd406789b2 0x13642a580d500ce)) (q (w 0x220433580271122 0x21ca033c0510786 0x3da018c0510062 0x1eb4113822d0566) (w 0x337c5a982c307a6 0x6fc2b785690b32 0x21fc1cd88851dfe 0x9c43c803100ce))) (q (q (w 0x21dc435887b1102 0x21c4028887309b2 0xc676483cd0786 0x133432e86990971) (w 0x19e26387de80a3 0x35647c89791275 0x30820bec4291045 0x11521e1cc65133e)) (q (w 0x186c240411f823e 0x10ec5758dfa879b 0x17dc126824f02ae 0x14aa126c25f04ca) (w 0x25321f1c5271d8a 0x10c6491896b03d2 0x36e21182bb01b5 0xdc21fec3fd1cd1))))) (q (q (q (q (w 0x72401840438086 0x10ee65f8c548393 0x239222ac46d0fad 0x482240c0ed01e2) (w 0x15b41df41218622 0x12e62a981be8947 0x2b2a035c06b0061 0x56409044d982f6)) (q (w 0x9c076882c8243 0x436980308a0b 0x1e244da873a8003 0x144e2c285e88a0f) (w 0x10aa0e2c1c50061 0x1154472401d803a 0x234208858a8857 0xd76147835c88ab))) (q (q (w 0x30e06680c30749 0x203c09d80710f71 0x1c43db413b8fba 0x4ec09a8137002a) (w 0x41c69a810d01d6 0x30c0778126802b 0x561ae828f002a 0x177441181370855)) (q (w 0xa3c00a80ef01d6 0x30e55e878c802b 0x49e26884d304a5 0x2352025c3930095) (w 0x153c018413b8836 0xe44261874c851f 0xfea1aec007072a 0x17f41fb4391882e)))) (q (q (q (w 0x69e33081a6872b 0xbc217cc2f9037d 0x126401d42f1804e 0xe9624a89948077) (w 0x12721fbc4d318e5 0x2d0c0df43fb80e2 0x12760138cd48857 0x5fa0c3c025030d)) (q (w 0x1584652417f8b4e 0x96605d82588987 0x50a268c61918d9 0xa74018414382ae) (w 0x3772269c617053b 0x13e41568a3b0c52 0x1bfc0d180310032 0x13f406a872d0eca))) (q (q (w 0x25ec76389c106ca 0x6fc21188d70e52 0x153401840198622 0x68e11e803081ab) (w 0xc211ec23f0061 0x151c018416582ca 0xab62a88030847f 0xc228dc5430061)) (q (w 0x152401845238a66 0x14ce29c80308a63 0xc229ac53f0061 0x6f401842438486) (w 0x6d60da8030837b 0xc203dc07b0061 0x1d4018407f80fe 0xa46148803080eb)))))) (q (q (q (q (q (w 0xc20ddc1bb0061 0x5ac018418f831e 0x1e603c803082d7 0xc20d8c1b10061) (w 0x63401841b38366 0x7060e08030831b 0x66a018c1c70061 0x67c123419b833e)) (q (w 0x91e0cf855a838f 0x155229cc19f0aad 0x67c14f453b833e 0xa7e03f8382833f) (w 0xe0e14e80d50ff1 0x30e3a888e50186 0x17fc15d82070e75 0xd7414a81b70f12))) (q (q (w 0x30c47280270f16 0x6441118f0e840f 0x278426884230b12 0x1eb43ba8bb515ce) (w 0x13e43d387a10dca 0x305c365877702b2 0x17fc15d840b0e76 0x1864061873505fa)) (q (w 0x11e43c5865f0e9e 0x9c00386010e96 0x81c30b866b0f1a 0x17741ae88e50ea2) (w 0x1774472420791ca 0x646e7811a85fb 0x18043a583110846 0x1e2c19d8507052a)))) (q (q (q (w 0xaec2a58741004e 0x30c17e815906ba 0x1d4410385410e76 0x9641c4411b91ca) (w 0x92c397874b09a3 0x46c00287770c02 0x1cec27c82fd0576 0x1e2c06182070a82)) (q (w 0x1d444728027000e 0x90c60840c386ba 0x1fc0e2411b8106 0xa4471442078522) (w 0xfec025832a85fb 0x3b624080ed0106 0x1ac402d80430351 0x11e438840438df6))) (q (q (w 0x5ac19489e48353 0x5a6001816886bb 0x141e03f828f0709 0x6ee14881bb0511) (w 0x30a033c4cb00cd 0x4e009800f0012 0x286c5e08d57072e 0x166c281453d8cd6)) (q (w 0x284022809c8a07 0x42c07780c2808b 0x124061453f9c56 0x30406140498a7e) (w 0xade15b8c388a83 0x15022a1c07b0215 0x3cc08581070d6a 0x30a2a3c7810a83))))) (q (q (q (q (w 0x1cba2a4c0ef01d6 0x2e341af454d9392 0x9c079829508b2 0x2c143b2801e86bf) (w 0x1b5436c8a0f12f6 0xd7e6cd835e88b3 0xb6c59e89ef1085 0x24d40bd88170a9f)) (q (w 0x4245048edc8aa3 0x1346268872e8aa7 0x2c2a0a1c2d30285 0x6e60bd82db0372) (w 0x2a346778143005d 0x1b344c28b0504e2 0xbe0bd824b0d8e 0x3420a1c65f09a5))) (q (q (w 0x5345e680b1164a 0x1d408640d1930e 0xb4e06a814284e3 0x260c25281730a39) (w 0x1664513899d1802 0x34c464b841e8a3b 0x38ec29f441f933a 0x199406a84d28aab)) (q (w 0x349c1ee8e5c8aaf 0xbf60138b4d05fa 0xa1c10ac2150335 0x3d607a8609050f) (w 0x1e3407582870511 0xa54013806d00ee 0x5cc3af890680db 0x1e3407582890c02)))) (q (q (q (w 0xa7402c806b00ea 0x1de013892b0676 0x5cc49880d50389 0x289c3ac8c130466) (w 0x75c0a8871b0e42 0x35c08480b11a96 0x6fc00c84230622 0x1dc14e80271256)) (q (w 0x1de13e85ff1252 0x3b720ebc21d126d 0x876083810b00d6 0x1804483820f0bb9) (w 0x23cc19d8077115e 0x71203bc0271256 0x25da0cec1c9033a 0x2e7c4c0859715e2))) (q (q (w 0x24c4119856f0ea6 0x205c60a89371632 0x13e40b98281043e 0x35c0e281c9033a) (w 0xcc0df84231252 0x241c18583290052 0x1114001816915f6 0x1fc14e80271256)) (q (w 0x332a001c077055a 0x17fc0c6860111b2 0x5a6156807f004e 0x7140b48ba50339) (w 0xab403f829d004e 0x7c40b885dc82d3 0xccc1b180550062 0x1fc14e80271996)))))))) (q (q (q (q (q (q (q (w 0x17fc3008169055a 0xe22280770006 0x24dc40b8d751829 0x108c6b089311632) (w 0x17744948907037e 0x1de00185ff0c02 0x17fc49a836b1261 0x22bc0eb85fd1632)) (q (w 0x1b6001807700da 0x1d74300895d120d 0xaec39782750712 0x24ac27c817b125a) (w 0x191449a4077804e 0x22bc2ff892900ee 0x11140368295036e 0x1ae4555406d8006))) (q (q (w 0x1e644da82f70ed2 0x1de19d817b0492 0x2b1c0b4c1d3138d 0x1d6c4bd8043144e) (w 0x2ec05a847f0ea6 0x6fc71b8d450622 0x56430089070416 0xc03688f3125a)) (q (w 0x1774013892b09f2 0x166424840039576 0xe001893280db 0x6de22583c90891) (w 0x247a0e9c18f0511 0x75e1148ca709f6 0x7c60c785230a55 0x11ca107c18d0511)))) (q (q (q (w 0x18a46ce824f1cb2 0x355421c857b08e2 0x1b3c51387591446 0xc5c18c86c70d9a) (w 0x13e40ac8a1f04ca 0x22a124c1bf0846 0x122c009408b82f6 0xd542294275892e)) (q (w 0x23741d882a6850f 0x2d3453284ed0012 0xf3c13a8a8501ce 0x2a43534009899a) (w 0x1562028c00700a2 0x101c2db85eb0a26 0x9d620380128153 0x2f04206885d0025))) (q (q (w 0x1ac03a80c2854f 0xc6648688f885ef 0xe32199c003122d 0xc1c28f43558c6e) (w 0xa44724436b8cba 0x126c1ec84f28763 0x133432e851f0022 0xd161a285168023)) (q (w 0x27c043809304a5 0x1024129409f808a 0x113204fc09f0826 0x4a1e4c4cd0cc6) (w 0x16141e243cf8932 0xf6653a8502878b 0x1fc1488bcb0a7d 0xd76298835c87bb))))) (q (q (q (q (w 0xf3438485750c65 0xd4c009440d9d26 0x26f40038499091a 0xba21a9c4cd0cc6) (w 0x67221cc07f1386 0xd1202ac1c500aa 0x1e542f782450b36 0xf34319862f0aea)) (q (w 0x6764c384791ad2 0x42a004c65d0011 0xbbc142424585ee 0xd162088012850b) (w 0x14cc2d8818f0a4d 0xf8c029828888e7 0x122e0c785230a56 0x17342e5821f187d))) (q (q (w 0x125e6a288b08923 0x71a276c33f0b51 0x188408f42118422 0x84404d411f899a) (w 0x33d419282528423 0xd3c1fb846701ce 0xc96207853a84a7 0xeca024c7810091)) (q (w 0x210c00a43b39ca6 0x7b41d481a887ef 0x103e05881288753 0x163202dc05b151d) (w 0x151471c44f38496 0xad463544fb81e6 0x144e15d8a7e856b 0x7e21e7c48d079d)))) (q (q (q (w 0x3afc3de448d8576 0x2660d180988a3f 0x7360e684c315ed 0x2092067c0cf0185) (w 0x1d3a261c1390c0e 0x3a8a293c0c1018e 0x35144a2452b87f2 0xdca298c90312a2)) (q (w 0x10da02dc36d00b6 0x93c547436d82b2 0xd7e079835e8a77 0x2c322adc0271035) (w 0x15860b1860108f2 0x188c22880791419 0xab414a86170f8a 0x15845964127824e))) (q (q (w 0x9c34344518bca 0x151e14a85468ac3 0x19ac153456581e6 0x19ac1bf8396854f) (w 0xfc433584f7068a 0xe5e300890706ff 0x5121f8c2bb13e5 0x77448a81458cc2)) (q (w 0xeac48789071156 0x1c541cb86010082 0xe5e228846b0bfa 0xb744c2864b083d) (w 0x22c2b288ae8afb 0x9c00580f48b07 0x3d6743824c8017 0x5ec59e8ab91575)))))) (q (q (q (q (q (w 0x24ac40b8565115e 0x26bc04b4585804e 0xc40e4817302a2 0x13e4479850505ee) (w 0x9c49585ff1252 0x2752018c29d0496 0xc403f85531796 0x50c49b8803043e)) (q (w 0xa7440b88cd01aa 0x9c4958565115e 0x9cc06b821c8063 0xc449880210daa) (w 0x1594457824b05b6 0xa742ff8929102e 0x17f438a82bb0b0a 0xdfa04bc39708a2))) (q (q (w 0x104c009414388d6 0xb6c23d421d8812 0x104e45c88210496 0x8c434b8a251625) (w 0x280c26a81cc88f7 0x7e426082290f4e 0x104c16d88031c2a 0x11ec4a988b91042)) (q (w 0x1cca0e6c6190576 0x7e411581790866 0x8c4171824b0a9e 0x252c40d88b31ac2) (w 0xaec0138619039a 0x1594181847f08e2 0x153a0bcc46b06fe 0x259c45f81cd82f6)))) (q (q (q (w 0x5e40a28951104e 0x9c235856506fe 0x11442fe8715072e 0x38ac0614097812e) (w 0x5e603f8bcb0746 0x43407880c70185 0x5e428282f70216 0x1f9204bc097053a)) (q (w 0x1020fcc7fb0116 0x1a5c171880b0c02 0x8a61bf83670116 0x1eac11486011215) (w 0x2d7c01385fd0e2a 0x1be5af814500de 0x2452114c38306cd 0xeac02088ab03ba))) (q (q (w 0x17f438a82290c02 0x1be5af814500de 0x1fc4114c4830795 0x1220a1c1430457) (w 0x3cc14a82d10016 0x120c3fd81f90d2e 0x50c2fe87150f56 0x2c11487f48017)) (q (w 0x8a4400400b804e 0x11ac11581450016 0x34bc171800c8017 0x13e42b4801b0586) (w 0x20043fd87f30002 0x11c423f87f50fee 0x17f438a87ab0906 0x51400583830bfe))))) (q (q (q (q (w 0x25c181806f0456 0x11442358445004e 0x358430589408017 0x27c04180c2801b) (w 0x1ec52d401b87b6 0x13bc20e8a5a80df 0x13c42088066812f 0x4a20a1c6690702)) (q (w 0x274080809503a2 0x2760438415008a 0x87c120840f07e1 0x11404e850e83a3) (w 0x25a4411808703a2 0x1d24208848114b6 0x132c266806712d6 0x25c0a18823094a))) (q (q (w 0x114449980979046 0xdc204ec00b08d6 0x2e0402c88ff066a 0x12c0828a5304aa) (w 0x1b9c05884351512 0xb8c25289ed0312 0x1d24240896b1046 0x181c4888067010e)) (q (w 0x133423582d90cda 0x258c11884511266 0x1120e8c00b013a 0x37cc0ea81db038e) (w 0x4b409780ab1b76 0x27423581d1055e 0x19c04384c71776 0x2ae00584511266)))) (q (q (q (w 0x187c2c084f91afd 0x1de41bd8491084a 0x17542be8b6d0f5a 0x23fc4a685990e86) (w 0x92c71c85290562 0x6d402781890d3a 0x2c445d821f037a 0xec4050809b113a)) (q (w 0x2ac03d810b020a 0x72c31386071222 0xb645dd80870cda 0x129408e88e312ae) (w 0xb8c1cf84c70996 0x258c266896b1046 0x19c3a48481013a 0x2c228893308d6))) (q (q (w 0x2ae1488540809f 0x2c411804f14b5 0x67c69280e6809f 0x2744118a5b169a) (w 0x582096c00b009e 0x54435180ed09fa 0x283c1738a930d7e 0x332410086d5045a)) (q (w 0x35c15782c91b6e 0x5c063857f0596 0xec408788bb01ce 0x26545dd807b1ad6) (w 0x181c277896312ae 0x1c278863b0cda 0x3cc3c080aa802f 0x5c52d40ab8522))))))) (q (q (q (q (q (q (w 0x11ac027809d1046 0x2c2288933025a 0xb3c04a809881db 0x39c165808308c2) (w 0x2eec6e6868b022e 0xbdc4f384ef13fa 0x25ac52d8099875e 0x274027812d01da)) (q (w 0x2c499846b1046 0x2e005879308a2 0x13e4a784791215 0x120204ec2ad0c2d) (w 0x293c6ae40ed80ea 0x4b661d8940821f 0x6264d488590025 0x78a03cc07906b9))) (q (q (w 0x1c16341b5800e 0x72e003823a838f 0xf420e8c0070a89 0x1c60741d5800e) (w 0x47e003811e83b7 0x43a003c00709f5 0xc2c091410f8c32 0x2cc05b80e883c7)) (q (w 0x1b7457380ff0496 0x298c09a87a70302 0x92c15c82dd182e 0x2de09988228167) (w 0xbda074c3ed029d 0x4ce08581070182 0x36606f80d90ced 0x15b41df86050661)))) (q (q (q (w 0x13a43a480870922 0x1ec00b82d900ce 0x126c3038ce90fae 0x7742be89690ef2) (w 0x62c05588bb0b32 0x23fc4a689630f26 0x4dc01d87d6802f 0x1e4c6f98357001e)) (q (w 0x6c10f8706801f 0x26143ef87d70dc6 0x12041398749026e 0xb6c007810501ae) (w 0x4417b89691046 0x25ac1dc83af099a 0x2ac45d824b002e 0x43a007c7930316))) (q (q (w 0x2de40a189690576 0x4140588df31b26 0x50a00bc7930016 0x120400b401b8936) (w 0x4dc3eb807b0236 0x5e3c980ab1176 0x208c00b83c912d5 0x832007c18b001e)) (q (w 0x26c3da81770122 0x40404387430b02 0x15043ef84a51a8a 0x216c4fe84ef1222) (w 0xfd424d86071b22 0xabc15887d707d6 0x4dc601829912d2 0x1de442181ef13da))))) (q (q (q (q (w 0xb8c20f86e30ea6 0x22ec07988591046 0x1e4c4b585990116 0x8c447f894d0316) (w 0x22ea048c00f12c6 0x25a441181cd12fa 0x25344b180910022 0x4600787930316)) (q (w 0x38b445d80f310b5 0x1e9c36e882305c6 0xaec4b58df3182e 0x25a41e484cb06ae) (w 0x4404b801b16f2 0x62c4a6800b001e 0x27c3eb400f8f26 0x2fac50681bd026e))) (q (q (w 0x3046f981d50612 0x5e403f812504da 0x62c007882307ba 0x265452d40118f26) (w 0x44240874900ce 0x208c262866d0936 0x463c9818b001e 0x1e436a80211281)) (q (w 0x120407e82bb04e6 0x14408f896901ae 0x9448889630022 0x22ec16d824b02f2) (w 0x62c007882307ba 0x5c4b540118f26 0x3c411801106a6 0x1a008c7930316)))) (q (q (q (w 0xe4409b87d7064a 0x22ec07988590312 0x13144b5866d0116 0x62c3c9800f1046) (w 0x1e008894d12c6 0x25a407981cd1175 0x258c0038051023e 0x62c0078823129a)) (q (w 0x2f2a003c0110f26 0x26a40798481033e 0x44003809716f2 0x1e3c9818b001e) (w 0x37ca007c5bd0369 0x182c09640118bf6 0x12040824017805a 0x125406580168037))) (q (q (w 0x4200bc18b0f26 0x3fa008c0c70902 0x9cc57380df003a 0x18cc12e86d50f4e) (w 0x15bc0a6824b05b6 0x182c05589411176 0x25a441182bb002e 0x2c48886070196)) (q (w 0x5e4b18793023a 0x2ac411825514b5 0x1724664401d8f26 0x96c00e80d706d2) (w 0x1d545678011087e 0x1c00589d1086e 0xc443c980ab1176 0x30f466d401191fe)))))) (q (q (q (q (q (w 0x37c22b84a509d6 0xadc59e827301ae 0x4437286d50f5a 0x255c004896b1052) (w 0x92c00b89630a2a 0x22ec003882305b6 0x463c9818b0156 0x1b740f380df04e5)) (q (w 0xb6c1258c170f4e 0x264385401d8576 0x29a40738b790e92 0x148c00e896b099a) (w 0x22ec471800b1282 0x1e4c00380ab1046 0xb54559401d8316 0x10b405a801d0622))) (q (q (w 0x23fc005801112d2 0x6a008c01712c6 0xabc3eb80590596 0x1ac44f68137035a) (w 0x82c1b680b10dca 0x208c171882902b2 0x2c24d800912d6 0x62c00b80070f26)) (q (w 0x258c008823111fe 0x305c4dc88428013 0x26da00dc2bb05c6 0x261c0f6827718fa) (w 0x1b8c37280d7130a 0xb6c0cf8843020e 0x1f7a00ec26b0496 0x22ec079855f10b2)))) (q (q (q (w 0x13340738749003a 0x2d4411801b12d6 0x25a421680b10176 0x2c00b80110012) (w 0x62c003895711c6 0xdd2004c9630f26 0x214c5bc40118182 0x1e4c0c58009012e)) (q (w 0x348c1c84009800e 0xe1441181391266 0x241a7853500fe 0x440cf4017800e) (w 0xedc472804b0746 0x126c6c087df0e92 0x131400b81470cda 0x348c1c884670f26))) (q (q (w 0x4600480070316 0xe4400884cd04a5 0x24003818b1a46 0x1e7c0a488e48023) (w 0x4429b818b1a46 0x1c0048147069e 0x264c3840c800f 0xcfc19c86b105fe)) (q (w 0x8c415d8abf0356 0x5e1e0876e8023 0x266c2cc81f51359 0xc1c130401d8ade) (w 0x254400d881a8043 0x240400d8810805b 0x3c471d86788097 0x141414e82f70216))))) (q (q (q (q (w 0x397c2164079966a 0x2cb2048c9431212 0x2460488b0d03fe 0x24204bc0411155) (w 0x17f428282f70bfe 0xec445c4091853a 0x1e40488b348133 0x1c540f0827c80f3)) (q (w 0x1e449589311252 0x17fc013800b0bfa 0x397c5d84079800e 0x24e4188856f149a) (w 0x48a048c2bb1216 0x26e4a289151416 0x22c43cd80f30a39 0x26c00e81dd182e))) (q (q (w 0x77a00ec2bb0122 0x3fc5ac84210262 0x26412582dd1b6e 0x1b745738a27133a) (w 0x13e431787a70f36 0x243c49f86190576 0x111400e894b12ce 0x141417b85ff004e)) (q (w 0xa742fe84dd0e2a 0x1984226401d8c02 0x2c03c801d099a 0x22a200ec007004e) (w 0x397c07f40798762 0x1c443d38ae700f2 0x742fe890115b6 0x2c2ff829d05ee)))) (q (q (q (w 0x2c4200ec0070a0a 0x12a203cc5610116 0x138c25885e306fa 0x2a244ec83e909da) (w 0x1e0c4e88a27133a 0x14ac3bd87790efa 0x1594400409187f2 0x4f42b08091117e)) (q (w 0x180403c8567012e 0x12203cc303088a 0x147437189ed05a2 0x22bc15c80f3052a) (w 0x24dc2c1808b0fe2 0x9c28280791256 0xb601680808093 0xb7415d848d1061))) (q (q (w 0x1fd42e9846480f3 0x242c03c894f13d6 0x8c401389510c02 0x2040e688268123) (w 0x2642fe80068133 0x1c00e80910116 0x17f401640998016 0x1a846a9402d804e)) (q (w 0x300c67485770282 0x9bc60b87a30efe 0x20400d82bb11f6 0x166430080970bfa) (w 0x11142b3823109ba 0x151c24983de8037 0x2046b089450c16 0x22fc07982950bfa))))))))) (q (q (q (q (q (q (q (q (w 0x141404c802d0036 0x2c003801d0092 0x1fec18287d48037 0x243c4108593026e) (w 0x9c4a586670c02 0xb403c8080805b 0x1c4b3801d0016 0x4d42a387fa805b)) (q (w 0xb445c80f31042 0x6e003801b0b0e 0x8da016c0271195 0x4e441280499ac2) (w 0xb62fe802d0aa2 0x12445e85650ffd 0xb601685fd027a 0xb449a8d611575))) (q (q (w 0x13340c3402d8bfa 0xc1c24e40498cc2 0xb601684cd0cc2 0x17fc29c87c50c2d) (w 0x26601380f3052a 0x1fea04dc02d0b0d 0xaec50784890042 0x2cf4040890f0daa)) (q (w 0x1984410836b0092 0x22e40bd809b028a 0x6c016894b0132 0x6e00e8007004e) (w 0x23f448185fd0095 0xdac0e689008043 0x22a459988f31022 0x23dc47e80210132)))) (q (q (q (w 0x9c005801d0036 0x263c3cd401b800e 0x206430c8c1705c6 0x9c0008939128a) (w 0xddc45c401d8576 0x19042528b4d08ae 0x1e9c3cd86dd133a 0x208430c8c1705c6)) (q (w 0xe5415d801d12ce 0x2742ff83650cde 0xa7a00ec29d0bfa 0x3554185815100aa) (w 0x862b7807f0466 0x1a1a016c1271699 0x1c443d087570042 0x1c42024cf170ade))) (q (q (w 0x842b787590f46 0x161c024892b1252 0x740d0802d0fc2 0x9c2ff829d055a) (w 0x862ff8006803b 0x252c00e80911195 0xa541bc402d804e 0x9c01688b30093)) (q (w 0x1abc1588738805b 0x25142b98af914ee 0x92c04585ad02f6 0x12c0248ae08097) (w 0x156013801d005a 0x22c44578d610e45 0x9c00e802d0096 0x1c00d802100aa))))) (q (q (q (q (w 0x1c00d80490016 0x243c30389648097 0x22e202ac4d500f2 0x7402a80498092) (w 0xb40258967127e 0x8400580070036 0x144343884e805b 0x252c49c8d61129e)) (q (w 0x1f8c00e404b804e 0x734028871480ab 0xbb402588191252 0x24a414a82f080a3) (w 0x15402882ed1162 0x18741024051803a 0x1b2c289857b0ec2 0x17f44b280558576))) (q (q (w 0x740ac824b0ed6 0x12c028893f0092 0x6c00e8021005a 0x202a00dc0070016) (w 0x7609c88130332 0x180417e8b2d1622 0x253a010c4450aae 0x17e4289402d82de)) (q (w 0xaec30c81590d5a 0x12647b894f1272 0x22ca025cd451031 0x102c596402d805a) (w 0x12a028c02d15c2 0x1243d088110eae 0x10415d8c170272 0x9c0288b2d0bfe)))) (q (q (q (w 0x17f430080210b8a 0x2cc45740219622 0x241c01882fd0fe2 0x24dc49586010e2a) (w 0x9c22283830aae 0x1fd2024c0210606 0x206c07981350a8e 0x125a028c0271166)) (q (w 0x2042040c8a90bfe 0x14f43f8404b8096 0x4d44b984a50a8e 0x3cc2ff804b05c6) (w 0x1d5c04b80510102 0x1e6c3d08079133a 0x17f438a82bb182e 0x8602480210c02))) (q (q (w 0x151c24987810185 0x218c45f80f3052a 0x25143ae8753144e 0x257c48a85ff0a62) (w 0x124300802112a2 0x2cf2010c505004e 0x5ec412894308b2 0x5643b580550093)) (q (w 0x17fc12585fd1e2e 0x12e2b0802105a6 0x4c4c885210941 0xe34061839f0106) (w 0x216c0748c5301e2 0x10c37d8a231a0e 0x16d43e1836d0eb6 0x1c7c6a281590162)))))) (q (q (q (q (q (w 0x22a4458820b0242 0x9c1dc85050606 0x8416985ff09ba 0x25c22285670ac2) (w 0x38b2009c6010096 0x22bc16d82bb0a9a 0x205c38a892b1576 0xb4c0138607054e)) (q (w 0xf24495404b86be 0xf244944051804e 0x23ba02ac0270bfe 0xe243ac82590a16) (w 0x13e4125872f0d9a 0x2041e488ae8103 0x17f438a82bb00aa 0xd7c009804b00a2))) (q (q (w 0x4e013802105a6 0x111448a801d1225 0x664588402184d6 0x17f42228021165a) (w 0x111400e40218c02 0x2f4c5a6401d8c02 0x267400e80f3162e 0x152c2698c170f36)) (q (w 0x760098b370576 0x8400e83b1117d 0xa2200ec01300fe 0x27c45048b17042a) (w 0x8601380f3052a 0xe1c0e8832906b1 0x1ffc03e841b1c72 0x4fc09e89430fb2)))) (q (q (q (w 0x25ec5828765003e 0x2abc36a86d9141e 0x7e4a7896d02f6 0x9c00f80791621) (w 0x74009854b0bfa 0x4c00e802115c2 0x5742528196803b 0x98c2128317169a)) (q (w 0x2e460e843f115e 0x1fc44ce89e10166 0x305c018879b0f42 0x24ac49489070c32) (w 0x17fc1c18601126e 0xaec1818027088a 0x7e2fe801d0e2a 0x24544a28ab91671))) (q (q (w 0x24dc0bd80250bfe 0x1c54013807912a2 0x7c009801d0bfa 0x2ed417180468063) (w 0x13e43d6880b0446 0x8bc365839f02b2 0x19ac30c81f71162 0x22fc45980250bfe)) (q (w 0x7c0108031115e 0x9c00e87150576 0x4c2a585fd0606 0x204c27c84d0803b) (w 0x12415d81391032 0x7e3438ae10496 0x860bd8ab91679 0x2aec4838817115e))))) (q (q (q (q (w 0xa5400f84011256 0x197c2ff82d30c02 0x4c2fe801d1632 0x2c00380270036) (w 0x2e5538970800f 0x4e1a084bb1115 0x6e046858f077d 0x76125817b0965)) (q (w 0x173c109859b1529 0x347c317401f8ba2 0x1d1c3a289871302 0x2a3c38040259c96) (w 0x138c2ae8ad48063 0xbcc206404987f2 0x35a451187470f4a 0x18f2025c4790972))) (q (q (w 0x16ec32b4051950e 0x45c007865680ab 0x248a007c0550fbe 0x1c02ac96b02fa) (w 0x186465683f68103 0x23614881d28117 0x2f2048c0c5019d 0xd441d4409980e2)) (q (w 0x2ec15d89870d06 0x155204dc479085a 0x15445d409d8522 0xeb46214055800e) (w 0x250204fc4f109ee 0x25a415d860b01a2 0x1b54507809f0cba 0xe6402a88231472)))) (q (q (q (w 0x258c45d8923092a 0x58c4998793000e 0xbfc004872880ab 0x108c12588d111ae) (w 0x1a940df4009837e 0x23fc02a80ab9222 0x1c45d892312ae 0x310c1d28a5a80ab)) (q (w 0x2ce0b189330742 0x1ed4059869312d5 0x28e436d86dd154e 0x244436480d71046) (w 0x18ba059c0071246 0x11ac1308711002e 0x2840438c43132a 0x106410f822712d6))) (q (q (w 0x1ed43eb87071842 0x1b7409b89870dc6 0x28e416d86d5130a 0x2cc0df82bb1046) (w 0x258c3c9805500fe 0x24cc003892311c6 0x27a00bc8bb02c6 0x1ed4610896b0cc6)) (q (w 0x25a44118a390dba 0x1ff424a83990c0e 0x24cc003892319e6 0x5c04fc8bb02c6) (w 0x255c47f80ab0167 0x2f645d80071246 0x30844b5866301a5 0x1ed40598911037e))))))) (q (q (q (q (q (q (w 0x141c4118a390dba 0x2f420b807f051e 0x1c49188bb002e 0xbda00bc1631266) (w 0x1e4c099855501d6 0x2ce00b82911222 0xb1438884411299 0x25ac51387a50916)) (q (w 0x187438d8a231282 0xe9c5c385ef0c36 0x2e4241842b183a 0x258c00b829111c6) (w 0x6fc15d88ff0846 0x2e600389230166 0x10c44a0833503e1 0x208c25f83c31692))) (q (q (w 0xaec211801712d6 0x2f60038923037e 0x33e081820f1be5 0x1be00b806f0522) (w 0x5cc1408c051711 0x68c14240d181ae 0x3440e081370fae 0x122c0b5894d0676)) (q (w 0x208c49188ff0846 0x20c0b2812881a3 0xff423587d707f6 0xd2c2b78ab30ef6) (w 0x310c06889410656 0x20d403a8749018e 0x1ff405e882300de 0xf40df82bb0172)))) (q (q (q (w 0x23fc059842f0846 0x58c49980071246 0x1be4b180170522 0x2ce44e83e1165d) (w 0x5c03783dd0f25 0x27604e801680df 0xbdc06280eb020d 0x27600b8291013a)) (q (w 0x6fc2118b491045 0x253419d809d1222 0x33c3fe40b9811a 0x5c1488823026a) (w 0x310c11e88ec817b 0x146c0b587490392 0x6409a89410ffa 0x25ac3318473129a))) (q (q (w 0x35c41a8823182a 0xa440b18933017a 0x6fc211806f002e 0x248c47f809d1222) (w 0x3ac05c40bd800e 0x248c00b80bd05ee 0xf1205cc8ff000e 0x11543ef40c5893e)) (q (w 0x314198883f16f2 0x4d43fe8df3022a 0xa24411823d0362 0x25ac33181db0376) (w 0x1ac03a80eb0172 0x27418d80bd05ee 0xa440b18933000e 0x5c2035c06f002e))))) (q (q (q (q (w 0x634103828316e6 0x1424488860b0122 0x1ff4003892312d6 0xa4084882307ba) (w 0x1fc6cc80170522 0x1ac14781631266 0x8f4201402980de 0xa433181db041e)) (q (w 0x5c1488007011a 0x1bc20b8507051e 0xa60b1893300d6 0xa044b5846906c5) (w 0x24440e28509031e 0x20d407783270066 0x141c3fe88230052 0x1fc14783dd1b32))) (q (q (w 0xa44037806b082e 0x24cc0038923002e 0xcec26c401782c6 0xce04f80548053) (w 0x15b429782031281 0x5c2d985e90bd6 0x2a400389230846 0x22ec01980aa80ab)) (q (w 0x23fc003892312ae 0x1ae38e89688067 0x5c17184bf0116 0x1c491896b0066) (w 0x872037c9631046 0x1d627884f70992 0x2444303800d12d1 0x1b7a006c963002e)))) (q (q (q (w 0x1ec478481fb079a 0xaec37487a30e42 0x255c47180da8117 0x248c4b581bf11fe) (w 0x381a046c823000e 0x9340fd83cd097a 0x27444c38ec312de 0x1b944c08a27141e)) (q (w 0xbbc4f681e50dc6 0x6fc15d842305a2 0x2c7402280948123 0x4a423081f3010a) (w 0x86402b4045825e 0x26447285bf1b62 0x8741ad8a3f0cae 0x15e2bf84ef0812))) (q (q (w 0x2c4573876501e9 0x21c02287310e5a 0x310c26784e912de 0x248c4ab88e3094a) (w 0x58c4998017000e 0x195c23085be812b 0x15c20488350596 0x108c1e3809509de)) (q (w 0x238c4ab8091007a 0x208c4a681370fae 0x14343fe81bf0576 0x248c006803300de) (w 0x24cc47f8963000e 0x85a02bc01702c6 0xd84145819b0432 0x1ca204ac10500ca)))))) (q (q (q (q (q (w 0x25406b88d70d66 0x10b426784090162 0x1f5c02b846b04c2 0x25341238091026e) (w 0xaec211895711c6 0x14343fe8d611282 0x58c499806f11fe 0x340df89630066)) (q (w 0x208c00b80071246 0xa642d1853a80af 0x28bc3bf87c704be 0x79437286e9141e) (w 0xa2c16882ef13da 0x41401b81950162 0x116c51f809911ca 0x238c27783eb043a))) (q (q (w 0x4dc3eb857f12ae 0x6fc15d882300ae 0xcc037850d0ffa 0x258c0038923001a) (w 0x5c0b1893311fe 0x654034852c806f 0x21c0228df30182 0x133c26484e90c8e)) (q (w 0xf42bf80371886 0x250409b87d7078e 0x6fc41180571ac2 0x14343fe89630066) (w 0x1c491800d002e 0xde0b1893300de 0x5b401a851107c5 0x20c3cb812904fe)))) (q (q (q (w 0x20d407780c700e2 0x4dc3eb803d006e 0x208c02b8d611282 0x1bc28687fd037e) (w 0x1c491800d0066 0x1b8201ac01712c6 0xf343178a8f01c2 0xcd44c089870d06)) (q (w 0x27b429686e30dca 0x195c0df82d104f6 0x16ec05880b50f2e 0x98421683c1099e) (w 0x4dc3eb803508d6 0x1ff415d882300ae 0x340df806f0a1a 0x1c491895712c6))) (q (q (w 0x23fc0b18933002e 0x310c0a5400d8066 0x244201ac66310ba 0x182c3604037811a) (w 0xe644dd838f07ca 0xe4c041832e80af 0x32c02b84db008a 0x1e4c50989bb0732)) (q (w 0x58c499841d000e 0x269c3eb8037001a 0xdc2358404806f 0x284c4b482bb1246) (w 0x15c201bc96b000e 0x1f5a022ce250622 0xdc33189a7035e 0x15e0b18933001a))))) (q (q (q (q (w 0x269c3eb824100a9 0x2444621840711da 0x11ac24a849916f2 0x1e4c01b866300ae) (w 0x24cc47f8033001a 0x248a006c01702c6 0x1ff2019c00700d6 0x1c646f94037816e)) (q (w 0x1cc41a81050162 0xbec0f5821f0442 0x1eb43758ae7130e 0xaec61082e30f6a) (w 0x1e4c41180811176 0x1f450989690c32 0x238c4b588a30832 0x5c003892312ae))) (q (q (w 0x1560b18933001a 0x22ec0cf8e5f1861 0xaec00b80071246 0x34451807d0066) (w 0x24c04740579046 0xca401540699be6 0x9840348105106a 0x282015c07d0832)) (q (w 0x21c191801b0422 0x15c01589951886 0x2504451841900fa 0x258c3c980331ac2) (w 0x58c499800d002e 0x14c6af401780aa 0xed444e813b08de 0x11dc1908c430776)))) (q (q (q (w 0x1f401a89fb0296 0x105c1b280370fae 0x15400b8663001a 0x355a00dc1631266) (w 0x6c015c9fb0226 0x3402a80170cc6 0x182006c1631266 0x5e4c08a271512)) (q (w 0x6e003831d0665 0xb32019c2ad09a5 0x143440940358976 0x140068601026a) (w 0x40444037800e 0x34391801a80a7 0x15e300800c80ab 0x24e2030c0070009))) (q (q (w 0x24fa034c0270bfe 0xcec31a406b8bfe 0x92c3f680270fea 0x1bc01987ea80df) (w 0x1fec0ee88010cc2 0x1eda037c0270fea 0xc4406b86850a86 0x1fd42ff87f30032)) (q (w 0x1c614a87ed004e 0x1c42ff80010fe5 0x1fbc02b806f0fca 0x15415d800d000e) (w 0x601b87fb0036 0x1543fd85ff0da1 0x600680370002 0x12d4166838b0115)))))))) (q (q (q (q (q (q (w 0x1a5c17082d706de 0x6e11882bb03d2 0xde00384c30665 0xccc02ac5610019) (w 0x3a1c28f406f800e 0x1742ce86c50cfa 0xa406e802f15ca 0xc0c118817b01ca)) (q (w 0x2c32014c3f90676 0x241c0038005037e 0x1c00281bf006e 0xc6201bc00d0e46) (w 0x140a02ece6b1356 0x280a038c3d313fe 0x261c0f68cef056a 0xc7c38186fb0dba))) (q (q (w 0x12ac2538e1d0dda 0x1e82040c24b0676 0x15d4388879b002e 0x5e1fc83030102) (w 0x2a4c12f833d066d 0x1c0c37c8ae71302 0x92c22e40818496 0x92c01488408117)) (q (w 0x1de422186ba8053 0xfe418f801f0dde 0x9c257401f8676 0x23841ff8ba6811b) (w 0x111a047c4230496 0x2946b48981052e 0xa3437a87470e8a 0xfe40468501004a)))) (q (q (q (w 0x13c4858be311ee 0x189c0068027128e 0xccc01b82bb00ae 0x5a012c007000a) (w 0x88a00bc13f09be 0x19ec0a884430d8e 0x8b437781c90d76 0x7c18f821f044e)) (q (w 0xa341b9847d00b2 0x4e400b80810092 0x10411f88ab053a 0xcec18182bb1212) (w 0x15dc0d4401787f2 0x98c51181610f4a 0x7e23c82bb0322 0xad42bb85ef084d))) (q (q (w 0x261c3b281a90c5e 0xc3415d87290e5a 0x2b5425383f90e02 0x60a024c4790846) (w 0x261c513862f0bde 0xe41b986fb0df2 0x7c683804911ae 0xe3435186a9011e)) (q (w 0xc4c25384ab1c3a 0x11e43808ad5061a 0xfe402e80170846 0x2ccc18182bb0676) (w 0x15c000811d001a 0x1c0028333006e 0xb041524017804a 0x1b7c12588e1087a))))) (q (q (q (q (w 0xc5418788ab0e12 0x1c43e983d50082 0x3419d83f90436 0x17427c856f00ae) (w 0x9400b8b33006e 0x1c00283330606 0x4740148096802f 0x3402e80570002)) (q (w 0x1c0028055006e 0xe401f8010803f 0x235c05a84a70062 0x1242168ad512e2) (w 0xfe400f842308f2 0x17400380050606 0x1b52008c055006e 0x73c50e8769033a))) (q (q (w 0x5ec01788d109e6 0x108c6b082bb0496 0x11e421680bb016a 0x5c0088b32803f) (w 0x222a008c0070666 0x11fc6e38ddb0682 0x2c3200bc6190846 0xccc59f802580ae)) (q (w 0x2bea014c037000e 0xc2c14e807f1a6a 0x92c46882ff0096 0xdc15d8027000e) (w 0x2c400682ad0846 0x2bec0f188188063 0x42440580ef0bfe 0x11e4013829d00fe)))) (q (q (q (w 0xa401880b1055a 0x9400680370ac2 0xc0c0038333000a 0xccc09c881d0022) (w 0x95c2234029800e 0x2b4415a40318892 0x8943ca82cd0972 0xc425384e113d2)) (q (w 0x108c394877b12e2 0x2ec05a83030272 0x1e5201cc479085a 0x6a41e687670016) (w 0xaec4c3819d1ad2 0x312c00f400b8846 0x2ec005877b0072 0x8c46b0842d016a))) (q (q (w 0x9423c85610052 0xd941818333000a 0xdc00680070022 0x18c0d2400b8b0e) (w 0x1a4409f8a1d03ae 0x19f433a86d50d62 0x92c468817b0136 0x4605d80b50846)) (q (w 0x3fc31c844f0d8d 0x34d405180f8803f 0x57c00f80b10d8a 0x15bc4fc884d0302) (w 0x245433085ff1212 0x4cc12581dd01ae 0x10447788ab053a 0x3401380071216)))))) (w 0x2c02b8001023a 0x7e03080370576 0x35c2118c151035 0x53))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16107405365),(1,15033172055),(2,1753174),(3,1761333),(4,10323037393355816232918790453007320142479383248917),(5,16107962421),(6,2031669),(7,5172628537014318862675250055979163),(8,11419230527675636115895011869531681982292632608789),(9,38387896287281850008354895),(10,1499188),(11,1416267480067650669642932407658787813928058924),(12,3800484190580992712726),(13,172884213875445638383925652476604782649385),(14,31133049903827740753469462),(15,8855337937434103423016),(16,31133566480215799031472159),(17,1032497607963904402924228911156),(18,6510247989),(19,2040039),(20,69518806116577316828799061),(21,77380661411839072892690589),(22,623991299749646361289153749033),(23,765081100343942785382335553577),(24,6936839128509930937064058498727940),(25,140754200109096),(26,21104030014093391553518117065037660206),(27,1015861),(29,1013431975707648145),(30,16979255381),(33,15348019869485292093447),(34,250089580302808506279102062600),(35,63473212974265539158703144723340951583),(40,38387896273766103323918406),(41,616562149020733341355322343477),(42,6845898805),(43,1744949),(45,54500497985454437562986660933270839314),(48,704565),(51,1117016417613045964),(52,16710942820),(53,136905304703076),(54,51344007512731205239976233224437727285),(55,15033221173),(57,7674750854955835465861),(58,1153061707440685201),(59,31133566489232894025179177),(60,4686035995256873721897),(61,9731907624),(63,13490004008),(68,136902620250184),(69,31133049917338539635580959),(75,136903425425462),(83,136901412290614),(87,38387453520386983515840553),(89,62871485077200974396833925),(95,1744948),(97,9798992004),(100,10537312308),(102,10000310324),(106,136905372803112),(108,14647012062339440762884),(109,2576175536713327825012629216600095),(118,1117010915222429736),(123,567611759503734255396903468784800263159852),(125,16980279380),(127,1387177408398270484),(140,1491011),(153,101165607075880),(177,2031713),(179,15385147559110341468186),(180,267917366293711336552422567042894677569193321487712260),(191,4686022490508392587311),(194,10847144907794660253702),(197,2031840),(201,1121528813467713737),(203,7748194942240954539450896461873196),(211,1148554810285105371),(212,14020088505352818696245),(215,1153054010859290769),(217,128104313167912),(218,12483674284),(219,1540278906820091926),(220,34155954825238614974472223),(223,8322211925),(225,767554863178799545422083964932),(227,103915527053364),(229,132503634845841),(231,71946615422696261450314445896686911492),(236,1013431975708008605),(238,4686036006804967055413),(253,114860497212371975625351241),(254,2064508),(260,487305287043602413890328299680920874065986),(261,3726625148993387438100),(270,123709689569425),(282,4685909891720541560860),(284,16644276255),(289,132503030603816),(290,101165137281064),(292,17614360282429496646496306924706144276),(304,1080987620459790493),(307,12416491572),(308,846777896022474804),(311,68725181423645),(312,101165002956840),(314,1085491219885859020),(323,127008492937423),(329,126039077015468333349904437),(333,9187041560786742091806),(334,16711622696),(337,4686036006801745813524),(340,1121528813736173752),(342,136904835670056),(364,77380107905922524633079953),(367,16710926366),(370,262474421489161483201370275844),(372,101165606961204),(373,25692699261630871540932613),(378,15348200035463169908804),(379,9799016488),(380,572010484829167686),(383,14647097636781151133702),(384,37783433305411993446514748),(385,67),(397,139104865665236),(405,1026937276964864197),(406,139654687866980),(408,1026937276696404100),(409,15034138720),(417,1153045213423575185),(418,1085491219885859022),(420,136345280765975),(421,126035128889805807785943100),(424,15385147562959034818613),(426,279806488733480985624857493553),(448,77380587624862778054598864),(449,136905372737576),(454,15053020595190753755202),(461,9408961005855583051933),(462,118210990080135),(469,14227914836),(471,140202833797267),(473,517290349306787930545568802147488231718942),(478,1148550411634614491),(483,9445881515600766533777),(487,123709890871453),(491,140752589652175),(492,275398427799808423770866049754244378379878682562019334),(494,110513200799784),(499,16040190086),(505,9371851314135160569910),(509,882795697455374469),(532,69824827285535),(534,563000536660877332),(540,110511455109160),(541,11474338738489728098345),(559,1876020),(561,118209849221172),(566,101164801630260),(570,7379400237759766896661),(576,136353871487108),(578,828748653166395444),(579,1144050657008476245),(583,228702579818544),(593,8117504253867792105581),(604,1531277205459083332),(610,9445849982156366487709),(619,1842040974185308206),(626,1148544913673740489),(627,8855342488319442526344),(633,11363757329598632009769),(639,4169450593402741030960),(652,4686035991408582983709),(659,1144000627015204990),(665,132506789404712),(671,101167351791748),(676,12282159236),(684,9150634525732254580777),(685,16710942750),(689,3948067158065498464297),(693,8486011239493997764656),(703,86321730297989),(708,15348082927576656674823),(712,255041945254959779763485745174),(725,14093884491596093415511),(727,13503584176538181550126),(730,6715317451105015078933),(750,2039860),(792,37783433323425291303231529),(832,26296424243129542303277076),(833,15385147558010427047996),(847,3318043),(852,3252519),(853,49183504813245866964854251157456994308),(859,34156213174254881468891177),(862,14499618272979467206722),(863,1783483730447679532),(878,3547447),(895,3481929),(902,15385147566807593812028),(906,138555176222816),(919,11363649245956488470569),(926,31133566520768538924982345),(932,123708816728197),(959,3481969),(967,126035128889805807785943060),(969,2031772),(971,828762946683412593),(974,15385039458423552778281),(995,51177427936563469212387987541813526534),(1012,1153061708514468047),(1025,314474552710761668426156384304),(1030,1153045214430625887),(1047,14056905429558061867081),(1054,32644797613767974040444964),(1107,1153061707440586959),(1121,936828446616649777),(1127,13577366650332836864017),(1128,3800421137435417001991),(1136,14647106643980540108804),(1141,8301958157414907936913),(1149,38388006967746290587762736),(1175,9371594577064925405193),(1182,12618144960200965808201),(1198,13134536697925339521029),(1200,563008784071827497),(1207,12618036868861838114889),(1208,12618036870511105556559),(1210,14093884498192558907423),(1211,1540282755446382614),(1213,3416421),(1216,3383639),(1218,3383607),(1219,3416445),(1224,8117549263472565567628),(1226,1013431976714641553),(1230,3383679),(1233,4686035995259021262879),(1234,12617964806318856790047),(1249,12415565864),(1251,2535563671855190644012429787316228),(1252,2548021),(1256,3416405),(1268,1657386792527724585),(1272,1153058409979388088),(1277,1153054010859290825),(1281,262470492037476332793191841836),(1282,2072628),(1290,4612068869479382556701),(1291,1121528814003601508),(1308,1396163716932083743),(1321,110510986133649),(1324,1153045214095073425),(1325,16644177951),(1336,309517654545131344502293340220),(1340,8301976196004551507984),(1341,101165606961285),(1348,3449161),(1349,38387896201690914952200230),(1350,1396163716931960851),(1362,3121495),(1369,37783101282031965672456265),(1377,1711436586065731629),(1384,3121493),(1393,136903425556564),(1395,3547445),(1401,3468379745757912539167),(1406,1391682107537244198),(1410,3481897),(1413,1396163716931960863),(1416,17046683745),(1420,1148554810352017592),(1433,13422567496),(1447,9445818464106941358256),(1464,140752588628049),(1467,5571488736138276519967),(1468,1117016417478754461),(1486,4169450589554852831249),(1487,34156213174254881468710950),(1499,14093884498193834369118),(1509,110513267908741),(1512,175934679687228),(1534,117659959222405),(1537,13577375657532561612848),(1539,131951059410985),(1547,1711437685778513980),(1560,3210003715043230998548),(1569,1148554259522642124),(1579,13208332683067693391913),(1588,208915598762076),(1612,119687788577355255106830352),(1615,1441220607819104301),(1624,14647034586384019038212),(1646,564564738657337360201624387716),(1649,8117490733720443977873),(1690,12349243527),(1705,1819524075560099884),(1712,563012082606710825),(1716,15385147560759206117436),(1751,1724939137335443526),(1754,110513268121735),(1773,2576128491667288936085707345477676),(1780,15237573608719084118071),(1806,119687567288493311217205314),(1819,31133566511758590756855849),(1820,1044949476249747601),(1845,208915598762037),(1851,208915598770235),(1856,1333091880732368901),(1857,227056332455986),(1859,1387137825308483604),(1865,119688268305299409180672066),(1871,101553901355195060925857864),(1886,5192928284126082183797983338430668),(1896,12617964804669790674951),(1910,101165607075987)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2749370 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x11ac46780750fa1 0x24e41a58ab30ef6 0xa44a886610bfe 0x9c47b829d0266) (w 0x22014c4230576 0x1dfc07f80b507b2 0x112c398872d15ce 0x234414e813301ae)) (q (w 0x108c18182bb0496 0x6445840098676 0xa7409985ff01ae 0x3a0c3cd8e6a8073) (w 0x26211824b0012 0x3ac2a482f714f5 0x2401c82950266 0x2c030801f0052))) (q (q (w 0x14c0068001006e 0xdc15d800b001a 0x43405882a28013 0xf7414e807f1166) (w 0x29e41c2401f804e 0xa7403f84e7026e 0x7c0ee82ad1016 0x30c41f9401f87ba)) (q (w 0xe6c08680b1104e 0x2400f829d00fe 0x2c000800d00c2 0x206a004c0370576) (w 0x251c48588f701b6 0xc0c006802700ae 0x7e0038005006e 0x2044118856b0035)))) (q (q (q (w 0x77447d82e3012e 0xdc15d8057003e 0x3401380090462 0x6e00380050606) (w 0x358400fc0690019 0x204a014c0370012 0xe615d80970372 0x1e143d383b312dd)) (q (w 0x13cc0e7873f0e62 0xbac01780dd11c2 0x8c419d856b003a 0xaec0dc824b0846) (w 0xaec26e81b91022 0xa401c8303004e 0x2400380050036 0x3401b80570016))) (q (q (w 0x149c032853e803b 0x1f6c14a8797018e 0x229c1304029917e 0x1f3a017c3c7043a) (w 0x19840d3802f0bfe 0x358414d81370052 0x4006801b003a 0x6e01b80090016)) (q (w 0x9c48581dd012d 0xa66b08068803b 0x65c0ab82e51b5d 0x9942fb824f1bb6) (w 0x1864036825f1d0e 0x23ec16b82e10b32 0x59a01cc2bb0462 0x15d43b080391bb6))))) (q (q (q (q (w 0x1a7c35b85170222 0x93c3e38d53068e 0x166412f8e870bee 0x23ec16b82e105c6) (w 0xe615d806d0462 0x54c56189870b11 0x11fc0098017138e 0xb8421186190606)) (q (w 0xaec11888fb05ae 0x300a009c0bb016a 0x1dfc5db85ab006a 0x5e3cd87a3133a) (w 0x305c73580130071 0x23ec17082d7002e 0x8c415d801d0052 0xe6c19640138606))) (q (q (w 0x358400d80050026 0x47400680070012 0x2c02b80370002 0x252c00c806a8013) (w 0x1a044104013804e 0x22e408682dd0162 0x4c47e83dd00fe 0x4e14e813301ae)) (q (w 0x17fc47e8019127d 0x35c00989670736 0x9c4a5829d0266 0x23f406d88208027) (w 0x3fa00bc95311be 0x6e125817b15fa 0x2f2c06185491dd9 0x265200ec2951b6a)))) (q (q (q (w 0x11ac5458c07094a 0x1e40bd82dd1006 0x5c00e88b90496 0x237c013894b0c32) (w 0x15c48782bb0026 0xdc00480071242 0x5e005800d0002 0x301c02f804500d5)) (q (w 0xe6c01788fd0faa 0x5c4b38661034e 0x248448782bb0026 0xdc02b800b0012) (w 0x600680070002 0x12ec2d2834100a1 0x2e4e48a388013 0x9c49c881b0e5e))) (q (q (w 0x4e0038005001a 0x2a2a00bc3830665 0x1e430c846b101a 0x204a00ec24b05ba) (w 0xaec571872f0016 0x25c1c180fb0e2a 0x34012833300ae 0x2e00380050002)) (q (w 0x4e4012c2df0019 0x15e43b082088053 0x29c46b484a70956 0xbe401483110e7a) (w 0x171415d80550676 0x11e421183030002 0x2c0038005037e 0x3400380170053)))))) (q (q (q (q (q (w 0xf5c1a240178002 0x92017c66b09ee 0x5c002801f0116 0x1dc0094025800e) (w 0xaec00b802509fa 0x1c002800b037e 0x43402c86aa804b 0x2ec3ce80430d62)) (q (w 0xc440ac80b1016a 0xa5430b8a170416 0x19ac18180271166 0x6fc15d80170002) (w 0x3401280050016 0x9600380290666 0xb7c1b980db125d 0xfac4b7872d0dfe))) (q (q (w 0xc0c27884f7094a 0x5c012833b0846 0x6bc002800b037e 0x34000866b08d6) (w 0xd600380290666 0x16a01bc5ff1275 0x2a2449e896f16e2 0x1e6c3d080b51302)) (q (w 0x18640048c17085a 0xaec000866b0846 0xccc006800b037e 0x1c002833b0052) (w 0xd41968017004a 0xba01ac00d006e 0xf3c33584f10992 0x4d43f9802f8fd2)))) (q (q (q (w 0x19ac01a85ff05be 0xa4199800d0002 0x1d840b44029800e 0x1e74021847f0df6) (w 0x38dc2b180b50176 0x82c188815909f2 0xaec012833b0052 0x1400581bf002e)) (q (w 0x3a7c2714017800e 0x6a2012c7171c3a 0xc5c2bc84b915a2 0x1ca40184029837e) (w 0xa4c11a8139095a 0x5c21188f51206 0x3400f800101aa 0x10b405d80b504de))) (q (q (w 0x1c00281bf08f2 0x1fc08640358016 0x2c4006829d006a 0x140df8479085a) (w 0x22201ac00b000e 0xa7401a80379632 0xd600b8001001a 0x12b460b8aa50061)) (q (w 0x108c006832d0272 0x10b405d80b50576 0x1c00281bf08f2 0x42018c01f0016) (w 0x7c018807912be 0x5c18180010b8a 0x6fc23c8035085a 0x7e0058007000a))))) (q (q (q (q (w 0xc601b8295014d 0x44741879b18d1 0x7c03480310496 0x17140068035085a) (w 0x11e400b84230606 0x140df80010006 0x3262008c00b000e 0xc04216813f05fe)) (q (w 0xbe42568009068e 0x108c18185c50c32 0x6fc15d8479002e 0x4400080030052) (w 0x7e00380050016 0x1c0028b110005 0x9200fc06f003e 0x25c42c482ff12c2))) (q (q (w 0xcc5998002804b 0x5c000801f0cbe 0x7e0038005001a 0x1ca43a380250ab5) (w 0x56409c8351085a 0x11e40088029003e 0x42e2800d0006 0x2c21181bf0606)) (q (w 0xe00b8007000a 0x25444f882950059 0xf42e2802711ee 0x5c00380050016) (w 0x3400183830cd6 0x11fc4e340118002 0x1e446880b50176 0x341c1824b0036)))) (q (q (q (w 0x108c00480030002 0x1400581bf0c32 0x2ddc4084009800e 0x23d412480b1020e) (w 0x2445482950552 0x108c18188f91206 0x40068383002e 0x2c0df82bb0006)) (q (w 0x6e0088007000a 0x27ec23589a31015 0x2c0df82bb0012 0xa540088007000a) (w 0xc335801b13e2 0x209a004c00d0002 0x22fc0c984a515e6 0xa5400380050016))) (q (q (w 0xc335801b13e2 0x7200fc00d0002 0x7c00488b502f6 0x6c4f88417052a) (w 0x1400581bf0022 0xc1c1866b000e 0x22ca004c001001a 0x23dc4f882950026)) (q (w 0xe0c3358017004e 0x1400581bf0576 0x3400185ff000e 0x19ac01740118002) (w 0x23d423a82488027 0xe0c00b830311f2 0x1400581bf0576 0x4c00885ff000e))))))) (q (q (q (q (q (q (w 0x3400080030012 0x1f7401087f28037 0x22d4124401d942a 0xa5400e80310b6a) (w 0x44009801b13e2 0xe0c15d80090bfe 0x108c00b80030cd6 0x4006800b037e)) (q (w 0x600380050606 0x172c2e683eb1185 0x17341f783548007 0x104413a40078b96) (w 0x2e1218a5a8013 0x3af2006c0650185 0x405f40118cc6 0x5e00085dc8027))) (q (q (w 0x281200dc00108bd 0x400a401d8002 0x7e0e585e6802b 0x30a010c0011385) (w 0x40648d3508da 0x9e0df8004804b 0x332014c00104d1 0x4133402d8002)) (q (w 0xc600081c6805f 0x1212019c00108c5 0x406440358002 0x8e0008022806f) (w 0xba201cc0010871 0x10741c040018002 0x3201ec669002e 0x3601b81050afe)))) (q (q (q (w 0x208c11c86630055 0xfe06c81c28057 0x296c52c8b7905b1 0x189c2e2863b0cda) (w 0x208c11885190ffa 0x407681068083 0x63c98021006e 0x5d412884b71405)) (q (w 0x9cc4bb81b7193e 0x260437481fb1616 0x2c144e88987130a 0x6fc21186b10d5e) (w 0x7f2021c2db01c6 0x5c0c5401d803a 0xcd421d8276808b 0x5ec22b845301ae))) (q (q (w 0x12e00a88ba8093 0x13e00d80171281 0x11400b803d14b5 0x7f42fe89631046) (w 0x14600b8000807b 0x1074671806709dd 0x18aa029c037002e 0x178471c4055905e)) (q (w 0x120404180730166 0x13141ce8a5300fa 0x15e20e8037002e 0x1eb419884a30e19) (w 0x19c4ba8749010e 0x14c27782af094a 0x15c47f8311083a 0x6c02280171222))))) (q (q (q (q (w 0x25ec4ae803e80a7 0x11c3da87ad0dba 0x5fc02a86bf0af2 0x7a01fc61909f2) (w 0xfc2cb856d0542 0x25342ac80af00aa 0x2de43188067050e 0xc44029846b0932)) (q (w 0x1f5c20e805711fe 0xb7430c804f026e 0x244409a87fd12ae 0x6c02280170026) (w 0xf418180171046 0x5c4b1401f80a2 0x5c025401f803e 0x121a00fc005003e))) (q (q (w 0x244400f863b002a 0x244200fc0170026 0x11400080130082 0x22ec00e8005003e) (w 0x9c2000c017002a 0xcc1228481005a 0x208c2148000800b 0x3372000c0171176)) (q (w 0x200ec01b03b2 0x6c4a04001802a 0x840028922803f 0xb607b86d4800b) (w 0x62019c0390f25 0x7c00989110692 0xcc47f88bb000a 0x2d3c0084019802a)))) (q (q (q (w 0x16c433183bd0012 0x208a008c01b0a66 0x25ac4a680110016 0xc6c00c81631266) (w 0x400284450026 0xc02683e68017 0x6cc29640038b2e 0x94400340118052)) (q (w 0x8040c285af04f2 0xc29280110062 0x35c16d89a5066a 0x1f5c03d80351046) (w 0x233c3548771006e 0x3a4c35e87fd1da2 0x120c36a87290ef6 0x8c17a847108fe))) (q (q (w 0x25344ab81191566 0x15bc01084231176 0x14222802712c6 0xcc47f83110016) (w 0x6400983ab1282 0x5c00a801b0002 0x4c00b89108007 0x6000896a800b)) (q (w 0x13e426682db0091 0x208c00d80031282 0x22ec47f84e5129a 0x1e00a80010316) (w 0xb2005c02b11fd 0xaf4159859b0b3a 0x5ec0dc8b9f04ee 0xb6c2b7823109f2)))))) (q (q (q (q (w 0x46001800501c6 0x13bc00e834d04c1 0x2b44c840198026 0x1324043849911d6) (w 0x4145fe80191886 0x4dc3eb841900fa 0x25044ab8011129a 0x22ec013892311c6)) (q (w 0x6c002803712c6 0x6ac6588c568023 0x1b543588761151a 0x5540ad80f70d7e) (w 0x2e7c2ce859b107a 0xc2b784f902f6 0x37a43cd4019800a 0x108c27c80191cee))) (q (q (w 0x14001856f0462 0x4d400887fc8033 0x2e00588ff1046 0x461a18c4309e9) (w 0x400380150015 0xbc1fd40078316 0xec006832b0902 0x6c26683af004a)) (q (w 0xd9409b87d70026 0x40c580071046 0x443eb400b8f26 0x25341de8009026e) (w 0x108c16d80e30b22 0x2c45d80071246 0x140c580010cc6 0x70a006c8230006)))) (q (q (q (w 0xaf436e878f1d02 0x27a427f87850ef6 0x14001856f0462 0x6d4155800e8023) (w 0x338c0958201010a 0x255c15784d7025e 0xd2c247400f806e 0x4e00180050462)) (q (w 0xabc0078ce31885 0x441f7838d0026 0x11ac16d80e30086 0x108c559847108fe) (w 0x25044718019129a 0xc002803712ae 0x2e743eb88230036 0x250418880270ade))) (q (q (w 0x6c00180051246 0x62c45d800d12c6 0x54003800b0002 0x17a45e88650801b) (w 0xef42d886630012 0x15b44a689630dca 0x29c471b8ab30d06 0x343fe82bf0906)) (q (w 0x2c49180270846 0x44a080070622 0x6c00180050316 0x2e) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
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
  intro h16 h28 h32 h44 h52 h58 h59 h64 h76 h79 h108 h122 h188
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u80 := (R u16 Z777 16)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2749370 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3960,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1129,Z2042,(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨Z190,(R Z4031 u60 60),Z190,Z190⟩,Z1384,Z2347,Z3328⟩,⟨⟨(R u76 Z605 76),Z4112,(R u76 Z605 76),(R u76 Z605 76)⟩,(R u37 (R u1 Z1672 1) 37),Z2548,Z3658⟩,⟨Z956,(R Z1866 u108 108),Z2778,Z3830⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3977 u79 79),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u32 Z1187 32),Z2060,(R u57 Z3118 57)⟩,⟨⟨(R Z405 u80 80),Z4048,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1447,Z2376,Z3473⟩,⟨⟨Z678,Z4129,Z678,Z678⟩,Z1749,Z2630,Z3712⟩,⟨Z990,(R u37 Z1906 37),Z2815,Z3876⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3996,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1224,Z2161,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u76 Z486 76),Z4079,(R u76 Z486 76),(R u76 Z486 76)⟩,Z1518,Z2402,Z3524⟩,⟨⟨(R u16 (R Z799 u12 12) 16),(R Z4145 u60 60),(R u16 (R Z799 u12 12) 16),(R u16 (R Z799 u12 12) 16)⟩,Z1782,Z2684,Z3756⟩,⟨Z1036,Z1958,Z2856,Z3901⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4014,(R Z162 u12 12),(R Z162 u12 12)⟩,(R (R Z1312 u28 28) u58 58),Z2299,Z3296⟩,⟨⟨Z530,Z4096,Z530,Z530⟩,(R u32 Z1562 32),(R u16 Z2444 16),Z3613⟩,⟨⟨Z906,Z4161,Z906,Z906⟩,Z1815,(R u37 (R u21 Z2710 21) 37),Z3786⟩,⟨(R u85 Z1073 85),(R u101 Z1997 101),Z2903,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3964 u79 79),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1142 21),Z2046,(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z290,Z4036,Z290,Z290⟩,(R (R Z1391 u89 89) u123 123),Z2356,Z3337⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4116,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,(R u101 (R u65 Z1698 65) 101),(R (R Z2563 u52 52) u58 58),Z3665⟩,⟨Z967,(R u37 Z1873 37),Z2794,Z3835⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3981,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u32 Z1193 32),(R u57 Z2076 57),Z3166⟩,⟨⟨(R u65 Z434 65),Z4053,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1481 85),Z2385,Z3501⟩,⟨⟨(R Z719 u80 80),Z4133,(R Z719 u80 80),(R Z719 u80 80)⟩,Z1754,(R Z2643 u113 113),Z3718⟩,⟨(R (R Z1013 u28 28) u52 52),(R u37 Z1911 37),Z2826,Z3880⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4000,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1232 u96 96),(R (R Z2193 u44 44) u59 59),Z3246⟩,⟨⟨(R u76 Z497 76),Z4083,(R u76 Z497 76),(R u76 Z497 76)⟩,Z1536,Z2411,Z3564⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4149,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1788,Z2689,Z3762⟩,⟨Z1041,(R u37 Z1969 37),Z2863,Z3907⟩⟩,⟨⟨⟨Z174,Z4018,Z174,Z174⟩,(R Z1335 u89 89),(R (R Z2325 u105 105) u125 125),Z3304⟩,⟨⟨(R Z534 u12 12),Z4100,(R Z534 u12 12),(R Z534 u12 12)⟩,Z1569,Z2469,Z3617⟩,⟨⟨Z923,(R Z4165 u60 60),Z923,Z923⟩,Z1822,(R u101 (R u85 Z2736 85) 101),Z3792⟩,⟨(R u21 Z1078 21),Z2009,Z2909,Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3969 u79 79),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1158 85),Z2051,(R u122 Z3091 122)⟩,⟨⟨Z300,Z4040,Z300,Z300⟩,(R u76 Z1428 76),Z2366,Z3352⟩,⟨⟨(R Z639 u5 5),(R Z4121 u60 60),(R Z639 u5 5),(R Z639 u5 5)⟩,Z1726,(R u122 Z2581 122),Z3680⟩,⟨Z972,(R u101 Z1890 101),Z2802,Z3854⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3985,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u32 Z1200 32),Z2122,(R Z3183 u58 58)⟩,⟨⟨Z459,Z4057,Z459,Z459⟩,(R u32 Z1501 32),Z2390,Z3509⟩,⟨⟨(R u16 Z731 16),Z4137,(R u16 Z731 16),(R u16 Z731 16)⟩,Z1762,Z2675,Z3724⟩,⟨Z1018,(R u101 Z1934 101),Z2837,Z3884⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4004,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u57 Z1248 57),Z2214,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u76 Z501 76),Z4087,(R u76 Z501 76),(R u76 Z501 76)⟩,Z1553,Z2420,Z3570⟩,⟨⟨Z883,Z4153,Z883,Z883⟩,Z1800,Z2693,Z3774⟩,⟨(R u85 Z1060 85),(R u37 Z1974 37),(R (R Z2885 u52 52) u64 64),Z3911⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4023,(R u76 Z178 76),(R u76 Z178 76)⟩,(R (R Z1363 u28 28) u59 59),Z2335,Z3317⟩,⟨⟨(R u76 Z547 76),Z4104,(R u76 Z547 76),(R u76 Z547 76)⟩,Z1597,(R (R Z2484 u80 80) u108 108),Z3635⟩,⟨Z934,(R (R Z1842 u44 44) u52 52),Z2765,Z3820⟩,⟨(R u85 Z1103 85),Z2019,(R u57 Z2924 57),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z3973 u79 79),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1168 85),Z2055,(R u57 Z3106 57)⟩,⟨⟨(R Z400 u80 80),Z4044,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1435,Z2370,Z3424⟩,⟨⟨(R (R Z666 u69 69) u79 79),Z4125,(R (R Z666 u69 69) u79 79),(R (R Z666 u69 69) u79 79)⟩,Z1732,(R (R Z2616 u52 52) u59 59),Z3696⟩,⟨Z984,(R u101 Z1896 101),Z2811,Z3871⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3992,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1215,(R (R Z2140 u44 44) u58 58),(R Z3208 u125 125)⟩,⟨⟨Z478,Z4061,Z478,Z478⟩,(R u32 Z1512 32),Z2398,Z3515⟩,⟨⟨(R u32 (R u16 Z787 16) 32),Z4141,(R u32 (R u16 Z787 16) 32),(R u32 (R u16 Z787 16) 32)⟩,Z1771,Z2680,Z3746⟩,⟨Z1022,(R u101 Z1939 101),Z2841,(R Z3897 u79 79)⟩⟩,⟨⟨⟨Z141,Z4010,Z141,Z141⟩,Z1296,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3291⟩,⟨⟨Z524,Z4092,Z524,Z524⟩,(R u32 Z1558 32),(R Z2433 u79 79),Z3577⟩,⟨⟨Z898,(R Z4157 u60 60),Z898,Z898⟩,Z1811,Z2697,Z3780⟩,⟨(R u85 Z1065 85),(R u101 Z1987 101),Z2893,Z3916⟩⟩,⟨⟨⟨Z183,Z4027,Z183,Z183⟩,(R Z1367 u59 59),Z2341,Z3322⟩,⟨⟨(R Z564 u79 79),Z4108,(R Z564 u79 79),(R Z564 u79 79)⟩,(R u32 (R u16 Z1609 16) 32),(R u57 Z2490 57),Z3652⟩,⟨Z944,Z1847,Z2770,Z3826⟩,⟨(R u85 Z1107 85),Z2028,(R u57 Z2928 57),Z3956⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z3961 u79 79),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1130 21),Z2043,(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z284,Z4032,Z284,Z284⟩,(R Z1388 u89 89),Z2348,Z3331⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z4113,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,(R u37 (R u1 Z1677 1) 37),Z2551,Z3660⟩,⟨Z957,(R Z1868 u108 108),Z2791,Z3831⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z3978 u60 60) u79 79),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1188,(R u57 Z2067 57),(R u57 Z3124 57)⟩,⟨⟨Z406,Z4049,Z406,Z406⟩,(R u21 Z1449 21),Z2380,Z3491⟩,⟨⟨(R u16 Z684 16),(R Z4130 u60 60),(R u16 Z684 16),(R u16 Z684 16)⟩,Z1750,Z2639,Z3713⟩,⟨Z992,(R u37 Z1907 37),Z2816,Z3877⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3997,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1227,(R (R Z2165 u105 105) u108 108),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u76 Z488 76),Z4080,(R u76 Z488 76),(R u76 Z488 76)⟩,Z1519,Z2404,Z3525⟩,⟨⟨Z830,Z4146,Z830,Z830⟩,Z1783,Z2686,Z3757⟩,⟨Z1037,(R u37 Z1959 37),Z2858,Z3902⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4015,(R Z163 u12 12),(R Z163 u12 12)⟩,(R Z1313 u58 58),(R u101 Z2304 101),Z3298⟩,⟨⟨Z531,(R Z4097 u60 60),Z531,Z531⟩,(R u32 Z1563 32),(R (R Z2456 u44 44) u64 64),Z3614⟩,⟨⟨Z920,(R Z4162 u60 60),Z920,Z920⟩,Z1817,(R u37 (R u21 Z2716 21) 37),Z3787⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1998 101),Z2906,Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3965 u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1144 21),Z2048,(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨Z291,Z4037,Z291,Z291⟩,(R (R Z1393 u89 89) u123 123),Z2358,Z3339⟩,⟨⟨(R (R (R u76 Z616 76) u80 80) u108 108),Z4117,(R (R (R u76 Z616 76) u80 80) u108 108),(R (R (R u76 Z616 76) u80 80) u108 108)⟩,Z1712,(R (R Z2565 u52 52) u58 58),Z3666⟩,⟨Z969,(R u37 Z1875 37),Z2795,Z3837⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3982,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1194,(R u57 Z2080 57),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u65 Z437 65),Z4054,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1487 85),Z2387,Z3505⟩,⟨⟨(R Z720 u80 80),Z4134,(R Z720 u80 80),(R Z720 u80 80)⟩,Z1759,(R (R Z2644 u113 113) u123 123),Z3719⟩,⟨(R (R Z1014 u28 28) u52 52),(R u37 Z1913 37),Z2829,Z3881⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4001,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u57 Z1239 57),(R (R Z2194 u44 44) u59 59),Z3247⟩,⟨⟨(R u76 Z498 76),Z4084,(R u76 Z498 76),(R u76 Z498 76)⟩,Z1543,Z2413,Z3566⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4150,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1796,Z2690,Z3763⟩,⟨(R u21 Z1044 21),(R u37 Z1970 37),(R (R Z2880 u52 52) u64 64),Z3908⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4020,(R u76 Z175 76),(R u76 Z175 76)⟩,Z1341,Z2329,Z3307⟩,⟨⟨(R u76 Z541 76),Z4101,(R u76 Z541 76),(R u76 Z541 76)⟩,Z1571,Z2475,Z3619⟩,⟨⟨Z925,(R Z4166 u60 60),Z925,Z925⟩,Z1825,(R u101 (R u85 Z2742 85) 101),Z3810⟩,⟨(R u21 Z1080 21),Z2011,Z2910,Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3970 u79 79),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1159 85),Z2052,(R u122 Z3093 122)⟩,⟨⟨Z333,Z4041,Z333,Z333⟩,Z1429,Z2367,Z3359⟩,⟨⟨Z650,Z4122,Z650,Z650⟩,Z1727,(R Z2590 u113 113),Z3689⟩,⟨Z980,(R u101 Z1891 101),Z2803,Z3861⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3986,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1201,Z2124,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z465,Z4058,Z465,Z465⟩,(R u32 Z1504 32),Z2392,Z3510⟩,⟨⟨(R u16 Z779 16),(R Z4138 u60 60),(R u16 Z779 16),(R u16 Z779 16)⟩,Z1763,Z2677,Z3735⟩,⟨Z1019,(R u101 Z1935 101),Z2838,Z3885⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4007,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u57 Z1251 57),(R (R (R Z2217 u105 105) u108 108) u123 123),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z502,Z4088,Z502,Z502⟩,(R u32 Z1554 32),Z2425,Z3572⟩,⟨⟨Z894,Z4154,Z894,Z894⟩,Z1801,Z2694,Z3775⟩,⟨(R u85 Z1061 85),Z1983,Z2886,Z3913⟩⟩,⟨⟨⟨Z180,Z4024,Z180,Z180⟩,(R (R Z1364 u28 28) u59 59),Z2336,Z3318⟩,⟨⟨(R u76 Z548 76),Z4105,(R u76 Z548 76),(R u76 Z548 76)⟩,(R (R Z1600 u79 79) u96 96),(R Z2485 u80 80),Z3639⟩,⟨Z936,(R (R Z1843 u44 44) u52 52),Z2766,Z3821⟩,⟨(R u85 Z1104 85),Z2022,(R u57 Z2925 57),Z3953⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z3974 u79 79),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1170 85),Z2056,(R u57 Z3111 57)⟩,⟨⟨(R Z401 u80 80),Z4045,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u76 Z1436 76),Z2371,Z3427⟩,⟨⟨(R (R Z670 u69 69) u79 79),Z4126,(R (R Z670 u69 69) u79 79),(R (R Z670 u69 69) u79 79)⟩,Z1734,(R (R Z2618 u52 52) u59 59),Z3707⟩,⟨Z985,(R u101 Z1898 101),Z2812,Z3873⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3993,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1218,(R (R Z2141 u44 44) u58 58),Z3211⟩,⟨⟨Z479,(R Z4062 u60 60),Z479,Z479⟩,(R u32 Z1513 32),Z2399,Z3517⟩,⟨⟨(R u32 (R u16 Z791 16) 32),Z4142,(R u32 (R u16 Z791 16) 32),(R u32 (R u16 Z791 16) 32)⟩,Z1773,Z2681,Z3747⟩,⟨Z1025,(R u101 Z1940 101),Z2849,Z3898⟩⟩,⟨⟨⟨Z151,(R Z4011 u60 60),Z151,Z151⟩,Z1305,Z2276,Z3292⟩,⟨⟨Z525,Z4093,Z525,Z525⟩,(R u32 Z1559 32),(R Z2434 u79 79),Z3578⟩,⟨⟨Z899,Z4158,Z899,Z899⟩,Z1812,Z2698,Z3782⟩,⟨(R u85 Z1066 85),(R u101 Z1988 101),Z2894,Z3917⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4028,(R u76 Z184 76),(R u76 Z184 76)⟩,Z1372,Z2342,Z3323⟩,⟨⟨(R u76 Z593 76),Z4109,(R u76 Z593 76),(R u76 Z593 76)⟩,(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2511,Z3653⟩,⟨Z945,Z1854,Z2771,Z3827⟩,⟨(R u85 Z1108 85),Z2029,(R (R (R u57 Z2929 57) u58 58) u59 59),Z3957⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z3962 u79 79),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1131 21),Z2044,(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨Z287,Z4033,Z287,Z287⟩,(R (R Z1389 u89 89) u123 123),Z2349,Z3333⟩,⟨⟨(R (R (R u76 Z613 76) u80 80) u108 108),Z4114,(R (R (R u76 Z613 76) u80 80) u108 108),(R (R (R u76 Z613 76) u80 80) u108 108)⟩,(R u37 (R u1 Z1678 1) 37),Z2560,Z3661⟩,⟨Z959,(R Z1869 u108 108),Z2792,Z3832⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3979 u79 79),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1189,(R u57 Z2070 57),Z3129⟩,⟨⟨(R u1 Z408 1),Z4051,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1470,Z2382,Z3495⟩,⟨⟨Z715,Z4131,Z715,Z715⟩,Z1751,(R (R Z2641 u113 113) u123 123),Z3715⟩,⟨(R Z1010 u28 28),(R u37 Z1908 37),Z2823,Z3878⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3998,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1229 u96 96),Z2170,(R Z3237 u59 59)⟩,⟨⟨(R u76 Z489 76),Z4081,(R u76 Z489 76),(R u76 Z489 76)⟩,Z1520,Z2406,Z3543⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4147,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1784,Z2687,Z3758⟩,⟨Z1039,(R u37 Z1960 37),Z2859,Z3904⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4016,(R u76 Z172 76),(R u76 Z172 76)⟩,(R (R Z1314 u28 28) u58 58),(R u101 Z2311 101),Z3301⟩,⟨⟨Z532,(R Z4098 u60 60),Z532,Z532⟩,Z1565,Z2463,Z3615⟩,⟨⟨Z921,Z4163,Z921,Z921⟩,Z1818,(R u37 (R u21 Z2719 21) 37),Z3789⟩,⟨Z1076,(R u101 Z1999 101),Z2907,Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3967 u79 79),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1154,Z2049,(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨Z293,Z4038,Z293,Z293⟩,Z1422,Z2359,Z3341⟩,⟨⟨(R (R (R u76 Z617 76) u80 80) u108 108),Z4119,(R (R (R u76 Z617 76) u80 80) u108 108),(R (R (R u76 Z617 76) u80 80) u108 108)⟩,Z1723,(R Z2566 u58 58),Z3668⟩,⟨Z970,(R u37 (R Z1888 u5 5) 37),Z2796,Z3840⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3983,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u32 Z1197 32),(R u57 Z2083 57),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u65 Z443 65),Z4055,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1496 u89 89) u125 125),Z2388,Z3506⟩,⟨⟨(R Z721 u80 80),Z4135,(R Z721 u80 80),(R Z721 u80 80)⟩,Z1760,(R (R Z2646 u113 113) u123 123),Z3721⟩,⟨(R (R Z1015 u28 28) u52 52),(R u101 Z1932 101),Z2830,Z3882⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4002,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u57 Z1242 57),(R (R Z2195 u44 44) u59 59),Z3257⟩,⟨⟨(R u76 Z499 76),Z4085,(R u76 Z499 76),(R u76 Z499 76)⟩,Z1546,Z2414,Z3568⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R Z4151 u60 60),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1797,Z2691,Z3769⟩,⟨(R u21 Z1046 21),(R u37 Z1971 37),(R (R Z2881 u52 52) u64 64),Z3909⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4021,(R u76 Z176 76),(R u76 Z176 76)⟩,Z1353,Z2330,(R Z3312 u96 96)⟩,⟨⟨(R u76 Z542 76),Z4102,(R u76 Z542 76),(R u76 Z542 76)⟩,Z1572,(R Z2482 u108 108),Z3620⟩,⟨⟨Z928,Z4167,Z928,Z928⟩,(R (R Z1839 u44 44) u52 52),Z2753,Z3816⟩,⟨(R u21 Z1083 21),Z2016,Z2911,Z3950⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3971 u79 79),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1166 85),Z2053,Z3096⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4042,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u76 Z1430 76),Z2368,Z3412⟩,⟨⟨Z651,Z4123,Z651,Z651⟩,Z1728,Z2594,Z3690⟩,⟨Z982,(R u101 Z1894 101),Z2804,Z3866⟩⟩,⟨⟨⟨Z87,Z3990,Z87,Z87⟩,(R u32 Z1202 32),Z2135,(R u122 Z3201 122)⟩,⟨⟨Z469,Z4059,Z469,Z469⟩,Z1507,Z2394,Z3512⟩,⟨⟨(R u32 (R u16 Z780 16) 32),Z4139,(R u32 (R u16 Z780 16) 32),(R u32 (R u16 Z780 16) 32)⟩,Z1765,Z2678,Z3737⟩,⟨Z1020,(R u101 Z1936 101),Z2839,Z3886⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4008,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1288,(R (R Z2218 u105 105) u108 108),(R Z3261 u125 125)⟩,⟨⟨Z510,Z4089,Z510,Z510⟩,(R u32 Z1556 32),(R Z2431 u79 79),Z3574⟩,⟨⟨Z896,Z4155,Z896,Z896⟩,Z1808,Z2695,Z3776⟩,⟨(R u85 Z1062 85),(R u101 Z1985 101),Z2888,Z3914⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4025,(R u76 Z181 76),(R u76 Z181 76)⟩,(R (R Z1365 u28 28) u59 59),Z2339,Z3319⟩,⟨⟨Z554,Z4106,Z554,Z554⟩,(R (R Z1603 u79 79) u96 96),(R (R Z2486 u80 80) u108 108),Z3644⟩,⟨Z941,(R (R Z1844 u44 44) u52 52),Z2767,Z3823⟩,⟨(R u85 Z1105 85),Z2023,(R u57 Z2926 57),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z3975 u79 79),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1171 85),Z2057,(R u57 Z3112 57)⟩,⟨⟨(R Z403 u80 80),Z4046,(R Z403 u80 80),(R Z403 u80 80)⟩,(R u76 Z1440 76),Z2373,Z3443⟩,⟨⟨Z671,Z4127,Z671,Z671⟩,Z1735,(R (R Z2619 u52 52) u59 59),Z3708⟩,⟨Z988,(R u101 (R Z1904 u69 69) 101),Z2813,Z3874⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3994,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1220,(R Z2142 u58 58),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R Z480 u12 12),Z4063,(R Z480 u12 12),(R Z480 u12 12)⟩,(R u32 Z1515 32),Z2400,Z3519⟩,⟨⟨(R u32 (R u16 Z793 16) 32),Z4143,(R u32 (R u16 Z793 16) 32),(R u32 (R u16 Z793 16) 32)⟩,Z1774,Z2682,Z3752⟩,⟨Z1033,(R u101 Z1941 101),Z2850,Z3899⟩⟩,⟨⟨⟨Z157,(R Z4012 u60 60),Z157,Z157⟩,(R (R Z1310 u28 28) u58 58),(R u37 Z2278 37),Z3293⟩,⟨⟨Z528,Z4094,Z528,Z528⟩,(R u32 Z1560 32),Z2435,Z3579⟩,⟨⟨Z901,Z4159,Z901,Z901⟩,Z1813,Z2699,Z3783⟩,⟨(R u85 Z1068 85),(R u101 Z1995 101),Z2895,(R Z3940 u79 79)⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4029,(R u76 Z185 76),(R u76 Z185 76)⟩,Z1373,Z2343,Z3325⟩,⟨⟨(R u76 Z594 76),Z4110,(R u76 Z594 76),(R u76 Z594 76)⟩,Z1659,Z2541,Z3654⟩,⟨Z946,Z1863,Z2776,Z3828⟩,⟨(R u85 Z1111 85),Z2030,(R u122 (R u121 Z2973 121) 122),(R Z3958 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z3963 u79 79),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1133 21),Z2045,(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨Z288,Z4034,Z288,Z288⟩,(R (R Z1390 u89 89) u123 123),Z2353,Z3335⟩,⟨⟨(R (R (R u76 Z614 76) u80 80) u108 108),Z4115,(R (R (R u76 Z614 76) u80 80) u108 108),(R (R (R u76 Z614 76) u80 80) u108 108)⟩,(R u101 (R u65 Z1692 65) 101),(R (R Z2562 u52 52) u58 58),Z3663⟩,⟨Z962,(R Z1870 u108 108),Z2793,Z3833⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3980 u79 79),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u32 Z1191 32),(R u57 Z2074 57),Z3158⟩,⟨⟨(R u1 Z411 1),Z4052,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u85 Z1475 85),Z2383,Z3500⟩,⟨⟨(R Z718 u80 80),Z4132,(R Z718 u80 80),(R Z718 u80 80)⟩,Z1753,(R (R Z2642 u113 113) u123 123),Z3716⟩,⟨(R (R Z1011 u28 28) u52 52),(R u37 Z1910 37),Z2824,Z3879⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3999,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1230 u96 96),(R (R Z2191 u44 44) u59 59),Z3245⟩,⟨⟨(R u76 Z496 76),Z4082,(R u76 Z496 76),(R u76 Z496 76)⟩,Z1532,Z2409,Z3563⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4148,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1785,Z2688,Z3759⟩,⟨Z1040,(R u37 Z1961 37),Z2862,Z3905⟩⟩,⟨⟨⟨Z173,Z4017,Z173,Z173⟩,(R u122 Z1329 122),(R u101 Z2317 101),Z3302⟩,⟨⟨(R Z533 u12 12),Z4099,(R Z533 u12 12),(R Z533 u12 12)⟩,Z1566,Z2464,Z3616⟩,⟨⟨Z922,Z4164,Z922,Z922⟩,Z1819,(R u37 (R u21 Z2720 21) 37),Z3791⟩,⟨(R u21 Z1077 21),(R u101 Z2000 101),Z2908,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3968 u79 79),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1156 85),Z2050,(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨(R Z298 u69 69),Z4039,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u76 Z1423 76),Z2365,Z3351⟩,⟨⟨Z618,Z4120,Z618,Z618⟩,Z1724,(R (R Z2567 u52 52) u58 58),Z3670⟩,⟨Z971,(R u101 Z1889 101),Z2798,Z3841⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3984,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u32 Z1199 32),Z2117,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z4056,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,Z1500,Z2389,Z3508⟩,⟨⟨(R Z723 u80 80),Z4136,(R Z723 u80 80),(R Z723 u80 80)⟩,Z1761,Z2674,Z3722⟩,⟨Z1016,(R u101 Z1933 101),Z2832,Z3883⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4003,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u57 Z1245 57),(R Z2196 u59 59),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u76 Z500 76),Z4086,(R u76 Z500 76),(R u76 Z500 76)⟩,(R Z1548 u96 96),Z2416,Z3569⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4152,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1799,Z2692,Z3773⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1972 37),(R (R Z2884 u52 52) u64 64),Z3910⟩⟩,⟨⟨⟨Z177,Z4022,Z177,Z177⟩,Z1358,Z2332,(R Z3314 u96 96)⟩,⟨⟨(R u76 Z546 76),Z4103,(R u76 Z546 76),(R u76 Z546 76)⟩,Z1592,(R (R Z2483 u80 80) u108 108),Z3632⟩,⟨Z930,(R Z1841 u52 52),Z2764,Z3817⟩,⟨(R u21 Z1085 21),Z2017,(R u57 Z2923 57),Z3951⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3972 u79 79),Z35,Z35⟩,(R u85 Z1167 85),Z2054,(R (R Z3103 u108 108) u123 123)⟩,⟨⟨Z391,Z4043,Z391,Z391⟩,(R u76 Z1434 76),Z2369,Z3415⟩,⟨⟨Z654,Z4124,Z654,Z654⟩,Z1729,(R (R Z2615 u52 52) u59 59),Z3691⟩,⟨Z983,(R u101 Z1895 101),Z2806,Z3868⟩⟩,⟨⟨⟨Z88,Z3991,Z88,Z88⟩,Z1214,(R (R Z2138 u44 44) u58 58),(R u122 Z3202 122)⟩,⟨⟨Z476,Z4060,Z476,Z476⟩,(R u32 Z1511 32),Z2395,Z3514⟩,⟨⟨(R u32 (R u16 Z785 16) 32),Z4140,(R u32 (R u16 Z785 16) 32),(R u32 (R u16 Z785 16) 32)⟩,Z1770,Z2679,Z3739⟩,⟨Z1021,(R u101 Z1938 101),Z2840,Z3896⟩⟩,⟨⟨⟨Z139,Z4009,Z139,Z139⟩,Z1294,(R (R (R Z2219 u105 105) u108 108) u123 123),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z512,Z4090,Z512,Z512⟩,(R u32 Z1557 32),(R Z2432 u79 79),Z3575⟩,⟨⟨Z897,(R Z4156 u60 60),Z897,Z897⟩,Z1809,Z2696,Z3778⟩,⟨(R u85 Z1064 85),(R u101 Z1986 101),Z2891,(R Z3915 u60 60)⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4026,(R u76 Z182 76),(R u76 Z182 76)⟩,(R (R Z1366 u28 28) u59 59),Z2340,Z3321⟩,⟨⟨Z558,Z4107,Z558,Z558⟩,(R u32 Z1608 32),(R (R Z2487 u80 80) u108 108),Z3651⟩,⟨Z943,Z1845,Z2768,Z3825⟩,⟨(R u85 Z1106 85),Z2025,(R u57 Z2927 57),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z3976 u79 79),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1182,Z2058,(R u57 Z3117 57)⟩,⟨⟨(R Z404 u80 80),(R Z4047 u60 60),(R Z404 u80 80),(R Z404 u80 80)⟩,(R Z1442 u96 96),Z2375,Z3447⟩,⟨⟨Z677,Z4128,Z677,Z677⟩,Z1737,Z2626,Z3710⟩,⟨Z989,Z1905,Z2814,Z3875⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3995,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1221,(R (R Z2143 u44 44) u58 58),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R Z481 u12 12),Z4064,(R Z481 u12 12),(R Z481 u12 12)⟩,(R u32 Z1516 32),Z2401,Z3521⟩,⟨⟨(R u32 (R u16 Z797 16) 32),Z4144,(R u32 (R u16 Z797 16) 32),(R u32 (R u16 Z797 16) 32)⟩,Z1775,Z2683,Z3753⟩,⟨Z1034,Z1957,Z2855,Z3900⟩⟩,⟨⟨⟨Z160,Z4013,Z160,Z160⟩,(R (R Z1311 u28 28) u58 58),(R u37 Z2290 37),Z3295⟩,⟨⟨Z529,Z4095,Z529,Z529⟩,(R u32 Z1561 32),(R u16 Z2439 16),Z3591⟩,⟨⟨Z903,Z4160,Z903,Z903⟩,Z1814,Z2700,Z3784⟩,⟨(R u85 Z1069 85),(R u101 Z1996 101),Z2897,Z3942⟩⟩,⟨⟨⟨(R u76 Z187 76),Z4030,(R u76 Z187 76),(R u76 Z187 76)⟩,Z1375,Z2346,Z3327⟩,⟨⟨(R u76 Z599 76),(R Z4111 u60 60),(R u76 Z599 76),(R u76 Z599 76)⟩,(R u37 (R u1 Z1666 1) 37),Z2547,Z3656⟩,⟨Z954,(R Z1865 u108 108),Z2777,Z3829⟩,⟨(R u85 Z1112 85),Z2034,(R u122 (R u121 Z2974 121) 122),Z3959⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
