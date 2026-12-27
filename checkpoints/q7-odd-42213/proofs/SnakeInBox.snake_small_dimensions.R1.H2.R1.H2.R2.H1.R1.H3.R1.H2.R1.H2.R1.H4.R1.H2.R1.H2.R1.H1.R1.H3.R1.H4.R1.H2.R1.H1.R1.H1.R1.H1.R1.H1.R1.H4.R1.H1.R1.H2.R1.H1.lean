import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s2670501 : Store4 := (node (node (node (node (node (lf 57349) (lf 1107989974220161190) (lf 16040960177) (lf 57349)) (node (lf 29139004497941) (lf 106115691421857) (lf 7382745150) (lf 29139004497941)) (node (lf 119857237680274) (lf 15101206735) (lf 3285391) (lf 119857237680274)) (node (lf 7315365933) (lf 139103053766869) (lf 7315365933) (lf 7315365933))) (node (node (lf 13221568645) (lf 68723839311931) (lf 2023669) (lf 13221568645)) (node (lf 99516339658901) (lf 1630279) (lf 3326217) (lf 99516339658901)) (node (lf 10625756950164750401552) (lf 14698602707) (lf 123155503644696) (lf 10625756950164750401552)) (node (lf 12819243183) (lf 6510338135) (lf 12819243183) (lf 12819243183))) (node (node (lf 13356032135) (lf 103916399665309) (lf 16980549813) (lf 13356032135)) (node (lf 47832447000599) (lf 745551) (lf 3260715) (lf 47832447000599)) (node (lf 30239724199943) (lf 47834259308566) (lf 2064508) (lf 30239724199943)) (node (lf 1450129) (lf 141302345490593) (lf 1450129) (lf 1450129))) (node (node (lf 44533509398537) (lf 35738356211759) (lf 68727664902204) (lf 44533509398537)) (node (lf 1253401) (lf 5436465223) (lf 3244363) (lf 1253401)) (node (lf 11141415048) (lf 53332555816989) (lf 123159664394326) (lf 11141415048)) (node (lf 32988906012692) (lf 130857051930790) (lf 32988906012692) (lf 32988906012692)))) (node (node (node (lf 1204357) (lf 9076653868811560468630) (lf 140753462198448) (lf 1204357)) (node (lf 46732801155093) (lf 1153027620231151792) (lf 17248821441) (lf 46732801155093)) (node (lf 51131384602653) (lf 1843409) (lf 3187075) (lf 51131384602653)) (node (lf 12684992677) (lf 139103322218709) (lf 12684992677) (lf 12684992677))) (node (node (lf 13221798021) (lf 35738221977629) (lf 2007219) (lf 13221798021)) (node (lf 117110136316053) (lf 1761479) (lf 3277077) (lf 117110136316053)) (node (lf 123708011454621) (lf 50583239802900) (lf 100066027552796) (lf 123708011454621)) (node (lf 16040583343) (lf 12913153249393756520526) (lf 16040583343) (lf 16040583343))) (node (node (lf 84122371432583) (lf 106115557138589) (lf 16577650871) (lf 84122371432583)) (node (lf 10256777027746147745798) (lf 14631420108) (lf 3309873) (lf 10256777027746147745798)) (node (lf 1433767) (lf 1108007568553951382) (lf 105565330604086) (lf 1433767)) (node (lf 3557187603) (lf 9445746397716005126304) (lf 3557187603) (lf 3557187603))) (node (node (lf 3422724115) (lf 4228309039) (lf 139105067049149) (lf 3422724115)) (node (lf 13745371906056) (lf 7449731143) (lf 3178833) (lf 13745371906056)) (node (lf 163831125229612) (lf 68725987057749) (lf 163831125229612) (lf 163831125229612)) (node (lf 1098981675319574692) (lf 8389501005) (lf 1098981675319574692) (lf 1098981675319574692)))) (node (node (node (lf 4630585349) (lf 4228341787) (lf 140753327751344) (lf 4630585349)) (node (lf 83418980732527781374738436) (lf 1153027620096835744) (lf 3227907) (lf 83418980732527781374738436)) (node (lf 35736342732825) (lf 6107603027) (lf 123154966773776) (lf 35736342732825)) (node (lf 3288719399) (lf 139103053717709) (lf 3288719399) (lf 3288719399))) (node (node (lf 4764852231) (lf 68723570810925) (lf 2023603) (lf 4764852231)) (node (lf 7822122132367603810436) (lf 14430036103) (lf 3326235) (lf 7822122132367603810436)) (node (lf 1351717) (lf 1098999269653364932) (lf 123155772080156) (lf 1351717)) (node (lf 1450159) (lf 122610177982670) (lf 1450159) (lf 1450159))) (node (node (lf 84122371432581) (lf 139101174472861) (lf 8389615675) (lf 84122371432581)) (node (lf 100615582834823) (lf 6241755205) (lf 3211583) (lf 100615582834823)) (node (lf 12282355879) (lf 6376104027) (lf 138550679928886) (lf 12282355879)) (node (lf 12282405043) (lf 811077) (lf 12282405043) (lf 12282405043))) (node (node (lf 10134659219) (lf 105565935583406) (lf 9445872513900345131196) (lf 10134659219)) (node (lf 88520954929289) (lf 16040845519) (lf 3178845) (lf 88520954929289)) (node (lf 12483674284) (lf 68725987057693) (lf 12483674284) (lf 12483674284)) (node (lf 1499191) (lf 15906480301) (lf 1499191) (lf 1499191)))) (node (node (node (lf 4630814725) (lf 12819325083) (lf 811091) (lf 4630814725)) (node (lf 117108257235091) (lf 14295867589) (lf 3326211) (lf 117108257235091)) (node (lf 53330676293661) (lf 12470404365078758055954) (lf 100065759117336) (lf 53330676293661)) (node (lf 7449468967) (lf 1826911) (lf 7449468967) (lf 7449468967))) (node (node (lf 10134560903) (lf 95509714816837451367415836) (lf 1859795) (lf 10134560903)) (node (lf 30238247673875) (lf 114362498449544) (lf 3309863) (lf 30238247673875)) (node (lf 11611185285) (lf 1098999269653250196) (lf 1572928) (lf 11611185285)) (node (lf 1450157) (lf 53332622934048) (lf 1450157) (lf 1450157))) (node (node (lf 1187977) (lf 139100905906333) (lf 16980598971) (lf 1187977)) (node (lf 118209782145159) (lf 15906513101) (lf 3293511) (lf 118209782145159)) (node (lf 11879620745) (lf 14967070931) (lf 138551351017536) (lf 11879620745)) (node (lf 12282388627) (lf 7315431461) (lf 12282388627) (lf 12282388627))) (node (node (lf 29138736029715) (lf 35738289143856) (lf 9445872510601273245884) (lf 29138736029715)) (node (lf 87971199107208) (lf 1513262256791076940) (lf 3211615) (lf 87971199107208)) (node (lf 7315267629) (lf 105181121531399715726917660) (lf 7315267629) (lf 7315267629)) (node (lf 34088551759894) (lf 1958095) (lf 34088551759894) (lf 34088551759894))))) (node (node (node (node (lf 155655) (lf 1107989974220161174) (lf 16040730801) (lf 155655)) (node (lf 46731190542357) (lf 106115691323553) (lf 17249050849) (lf 46731190542357)) (node (lf 119859250954395) (lf 15101206733) (lf 3309935) (lf 119859250954395)) (node (lf 11879686309) (lf 121510733455517) (lf 11879686309) (lf 11879686309))) (node (node (lf 11074117765) (lf 33539064504349) (lf 2056437) (lf 11074117765)) (node (lf 117108525703317) (lf 179225630400518) (lf 3326221) (lf 117108525703317)) (node (lf 10625756967207516209168) (lf 14430134419) (lf 138548666662936) (lf 10625756967207516209168)) (node (lf 12819226791) (lf 6510338127) (lf 12819226791) (lf 12819226791))) (node (node (lf 1122313) (lf 139100906021045) (lf 16443416757) (lf 1122313)) (node (lf 47832446984211) (lf 181425459019852) (lf 3309867) (lf 47832446984211)) (node (lf 161631296610310) (lf 51682885550102) (lf 100067638165556) (lf 161631296610310)) (node (lf 1466419) (lf 1153045214564942032) (lf 1466419) (lf 1466419))) (node (node (lf 2951695233922430500872) (lf 4362592311) (lf 68727664771132) (lf 2951695233922430500872)) (node (lf 18143619768341) (lf 6376005711) (lf 3260747) (lf 18143619768341)) (node (lf 11812520072) (lf 68725718605909) (lf 138552827412566) (lf 11812520072)) (node (lf 29140413874196) (lf 135255098441894) (lf 29140413874196) (lf 29140413874196)))) (node (node (node (lf 9798992004) (lf 4228358203) (lf 130857723101360) (lf 9798992004)) (node (lf 29139004465157) (lf 1153027620231151776) (lf 3162371) (lf 29139004465157)) (node (lf 6936696433977169445004) (lf 1712273) (lf 3219847) (lf 6936696433977169445004)) (node (lf 15906218149) (lf 123709890928797) (lf 15906218149) (lf 15906218149))) (node (node (lf 1543577607) (lf 68723839311925) (lf 2056439) (lf 1543577607)) (node (lf 99516339626117) (lf 14430036103) (lf 3211543) (lf 99516339626117)) (node (lf 123708011454617) (lf 46734747664404) (lf 105563585773596) (lf 123708011454617)) (node (lf 1450033) (lf 123710025195735) (lf 1450033) (lf 1450033))) (node (node (lf 10268778631) (lf 139101174472885) (lf 2056315) (lf 10268778631)) (node (lf 10256777044238822162438) (lf 5436448837) (lf 3309875) (lf 10256777044238822162438)) (node (lf 12282290311) (lf 1108003719927611542) (lf 116560447045686) (lf 12282290311)) (node (lf 3959873587) (lf 1153045214564843680) (lf 3959873587) (lf 3959873587))) (node (node (lf 3422740499) (lf 11732417495893935570990) (lf 141304224522429) (lf 3422740499)) (node (lf 17593863946248) (lf 7449862223) (lf 3211601) (lf 17593863946248)) (node (lf 1433773) (lf 53332555767837) (lf 1433773) (lf 1433773)) (node (lf 1098981675319574676) (lf 8389500973) (lf 1098981675319574676) (lf 1098981675319574676)))) (node (node (node (lf 1409392645) (lf 4501284810151336230938) (lf 1007715) (lf 1409392645)) (node (lf 83418980840616371454885892) (lf 1613893) (lf 3252619) (lf 83418980840616371454885892)) (node (lf 53328528777241) (lf 5704933395) (lf 85772107743256) (lf 53328528777241)) (node (lf 4228259887) (lf 121510330736797) (lf 4228259887) (lf 4228259887))) (node (node (lf 2617434119) (lf 68723570810909) (lf 2056419) (lf 2617434119)) (node (lf 7822230220957885309074) (lf 14027382921) (lf 3326241) (lf 7822230220957885309074)) (node (lf 3557138469) (lf 990909030104334484) (lf 138548935098396) (lf 3557138469)) (node (lf 12953460911) (lf 1843297) (lf 12953460911) (lf 12953460911))) (node (node (lf 10268778629) (lf 103915996946589) (lf 1007707) (lf 10268778629)) (node (lf 118207768879239) (lf 7315497029) (lf 3326271) (lf 118207768879239)) (node (lf 12282290311) (lf 6241869907) (lf 116561118134336) (lf 12282290311)) (node (lf 12550840499) (lf 6644342821) (lf 12550840499) (lf 12550840499))) (node (node (lf 7748434236364146507923) (lf 105015844192430) (lf 9445872513900345000124) (lf 7748434236364146507923)) (node (lf 720660063086346376) (lf 1712209) (lf 3277149) (lf 720660063086346376)) (node (lf 1417261) (lf 68725718556749) (lf 1417261) (lf 1417261)) (node (lf 34088551858214) (lf 138554371571884) (lf 34088551858214) (lf 34088551858214)))) (node (node (node (lf 9463472261) (lf 9224227824150620029082) (lf 811059) (lf 9463472261)) (node (lf 99516339626131) (lf 13758931077) (lf 3350935) (lf 99516339626131)) (node (lf 35736342700049) (lf 14430150867) (lf 105563317338136) (lf 35736342700049)) (node (lf 7449600047) (lf 53332690034775) (lf 7449600047) (lf 7449600047))) (node (node (lf 11208302727) (lf 106115557187765) (lf 1859763) (lf 11208302727)) (node (lf 47830433718291) (lf 13289160840) (lf 3162411) (lf 47830433718291)) (node (lf 12148056197) (lf 1761367) (lf 1736788) (lf 12148056197)) (node (lf 12953460909) (lf 53332622835744) (lf 12953460909) (lf 12953460909))) (node (node (lf 1253513) (lf 1564735) (lf 2072701) (lf 1253513)) (node (lf 819738705199775878) (lf 14832738501) (lf 3342663) (lf 819738705199775878)) (node (lf 96768164659336) (lf 1810525) (lf 117661971955796) (lf 96768164659336)) (node (lf 1482805) (lf 59380205125668) (lf 1482805) (lf 1482805))) (node (node (lf 46730922074131) (lf 35738289143840) (lf 8188182622) (lf 46730922074131)) (node (lf 87971199090824) (lf 1513254010252525584) (lf 3318163) (lf 87971199090824)) (node (lf 4094009381) (lf 105181121517887267174711324) (lf 4094009381) (lf 4094009381)) (node (lf 105015642841239) (lf 1958063) (lf 105015642841239) (lf 105015642841239))))) (node (node (node (node (lf 141838207991812) (lf 1107986125593821334) (lf 17248690353) (lf 141838207991812)) (node (lf 29138736029701) (lf 106115557105825) (lf 17249050817) (lf 29138736029701)) (node (lf 1286173) (lf 1712333) (lf 3342703) (lf 1286173)) (node (lf 12685025453) (lf 139103053766813) (lf 12685025453) (lf 12685025453))) (node (node (lf 11074183301) (lf 68723570860085) (lf 2007267) (lf 11074183301)) (node (lf 99516071190661) (lf 14430101703) (lf 3178773) (lf 99516071190661)) (node (lf 106113677893785) (lf 1744981) (lf 1277980) (lf 106113677893785)) (node (lf 16040452263) (lf 6376087639) (lf 16040452263) (lf 16040452263))) (node (node (lf 1188959098322862084) (lf 139100906021021) (lf 2023639) (lf 1188959098322862084)) (node (lf 47832446984199) (lf 1695949) (lf 3326251) (lf 47832446984199)) (node (lf 12282355879) (lf 1108007568553951430) (lf 105565196386356) (lf 12282355879)) (node (lf 3691421747) (lf 1013431976714698912) (lf 3691421747) (lf 3691421747))) (node (node (lf 6493974569610265067656) (lf 4362592303) (lf 563017030879117372) (lf 6493974569610265067656)) (node (lf 13745439023113) (lf 7449747535) (lf 3293515) (lf 13745439023113)) (node (lf 11812503688) (lf 68725718605853) (lf 138553498501216) (lf 11812503688)) (node (lf 32988905898004) (lf 135255903748262) (lf 32988905898004) (lf 32988905898004)))) (node (node (node (lf 1409359877) (lf 4094124083) (lf 1153052362329948336) (lf 1409359877)) (node (lf 46732801122309) (lf 9445602264933595480224) (lf 3187075) (lf 46732801122309)) (node (lf 1318945) (lf 1728595) (lf 83572547584016) (lf 1318945)) (node (lf 15906349229) (lf 139103322218701) (lf 15906349229) (lf 15906349229))) (node (node (lf 2617319431) (lf 68723839311917) (lf 2023651) (lf 2617319431)) (node (lf 117110136348821) (lf 1630343) (lf 3277079) (lf 117110136348821)) (node (lf 1008894837687255184) (lf 50583239688212) (lf 116558702215196) (lf 1008894837687255184)) (node (lf 1369121227842879504) (lf 123710025162959) (lf 1369121227842879504) (lf 1369121227842879504))) (node (node (lf 10268778631) (lf 106115557073053) (lf 1024123) (lf 10268778631)) (node (lf 100615582834835) (lf 6241787981) (lf 3178813) (lf 100615582834835)) (node (lf 1499303) (lf 1108007568553853078) (lf 117659958689846) (lf 1499303)) (node (lf 3691405331) (lf 1153045214430625952) (lf 3691405331) (lf 3691405331))) (node (node (lf 5570224147) (lf 106115691405495) (lf 139104127525053) (lf 5570224147)) (node (lf 17593863929864) (lf 14966989007) (lf 3227987) (lf 17593863929864)) (node (lf 1532077) (lf 68725987057741) (lf 1532077) (lf 1532077)) (node (lf 1098977826827436180) (lf 16980484301) (lf 1098977826827436180) (lf 1098977826827436180)))) (node (node (node (lf 2483200005) (lf 12819341499) (lf 1007699) (lf 2483200005)) (node (lf 86321931657363) (lf 5704884293) (lf 3260675) (lf 86321931657363)) (node (lf 35736342732817) (lf 6107619411) (lf 1245208) (lf 35736342732817)) (node (lf 7449485359) (lf 139103053717661) (lf 7449485359) (lf 7449485359))) (node (node (lf 4764917767) (lf 95507501207548606221221916) (lf 2056403) (lf 4764917767)) (node (lf 7822230220957885309060) (lf 13960265924) (lf 3211559) (lf 7822230220957885309060)) (node (lf 3557072901) (lf 1098999269653364884) (lf 1474612) (lf 3557072901)) (node (lf 11879702673) (lf 53332690051105) (lf 11879702673) (lf 11879702673))) (node (node (lf 1122437) (lf 139100905971885) (lf 1007675) (lf 1122437)) (node (lf 118209782161559) (lf 7315628109) (lf 3350935) (lf 118209782161559)) (node (lf 11879637157) (lf 6376087635) (lf 117660629778496) (lf 11879637157)) (node (lf 12148170899) (lf 892997) (lf 12148170899) (lf 12148170899))) (node (node (lf 1220629) (lf 1581121) (lf 9445872513899808129212) (lf 1220629)) (node (lf 87971199107220) (lf 53331750412305) (lf 3293533) (lf 87971199107220)) (node (lf 3288703013) (lf 68725718556701) (lf 3288703013) (lf 3288703013)) (node (lf 34088551858198) (lf 1957999) (lf 34088551858198) (lf 34088551858198)))) (node (node (node (lf 10000343173) (lf 1548349) (lf 679987) (lf 10000343173)) (node (lf 117110136283283) (lf 14295801989) (lf 3211529) (lf 117110136283283)) (node (lf 53330676293657) (lf 14698586323) (lf 116558433779736) (lf 53330676293657)) (node (lf 7449468943) (lf 6510338139) (lf 7449468943) (lf 7449468943))) (node (node (lf 13355786375) (lf 106115557187741) (lf 1728691) (lf 13355786375)) (node (lf 30238247673863) (lf 13960265864) (lf 3195179) (lf 30238247673863)) (node (lf 98967590576260) (lf 51682885648454) (lf 1753174) (lf 98967590576260)) (node (lf 11879686289) (lf 53332488618016) (lf 11879686289) (lf 11879686289))) (node (node (lf 9887797121271134789636) (lf 35738356244535) (lf 68726792364093) (lf 9887797121271134789636)) (node (lf 963853893275631750) (lf 15906480325) (lf 3162443) (lf 963853893275631750)) (node (lf 11812520100) (lf 53332555817045) (lf 123159530176596) (lf 11812520100)) (node (lf 33538661720085) (lf 135255903977670) (lf 33538661720085) (lf 33538661720085))) (node (node (lf 29139004465171) (lf 35738289045536) (lf 8188182590) (lf 29139004465171)) (node (lf 1270064574820999186) (lf 15101206735) (lf 3211631) (lf 1270064574820999186)) (node (lf 7315234853) (lf 123709890978005) (lf 7315234853) (lf 7315234853)) (node (lf 105015642742935) (lf 16040714415) (lf 105015642742935) (lf 105015642742935))))) (node (node (node (node (lf 1106053) (lf 1107989974220062870) (lf 140753462198480) (lf 1106053)) (node (lf 46730922074117) (lf 869299194305052832) (lf 141304224555201) (lf 46730922074117)) (node (lf 33537319477269) (lf 15101206733) (lf 3252619) (lf 33537319477269)) (node (lf 15906250925) (lf 123709890928845) (lf 15906250925) (lf 15906250925))) (node (node (lf 13221666949) (lf 35738221977645) (lf 2007251) (lf 13221666949)) (node (lf 117108257235077) (lf 1695943) (lf 3227925) (lf 117108257235077)) (node (lf 123705863938201) (lf 50583239802948) (lf 98966515908636) (lf 123705863938201)) (node (lf 12819226767) (lf 6376054863) (lf 12819226767) (lf 12819226767))) (node (node (lf 1188963496369373188) (lf 106115557138605) (lf 2023607) (lf 1188963496369373188)) (node (lf 10256632912558071889926) (lf 1794253) (lf 3178801) (lf 10256632912558071889926)) (node (lf 11745419399) (lf 999917328870719638) (lf 123157382692916) (lf 11745419399)) (node (lf 3959857203) (lf 1153045214564941984) (lf 3959857203) (lf 3959857203))) (node (node (lf 1543675923) (lf 4228341815) (lf 139105067180253) (lf 1543675923)) (node (lf 17593863946260) (lf 6375989319) (lf 3342667) (lf 17593863946260)) (node (lf 483375) (lf 53332555767885) (lf 483375) (lf 483375)) (node (lf 846776247694688404) (lf 1108016365385072806) (lf 846776247694688404) (lf 846776247694688404)))) (node (node (node (lf 2483101701) (lf 4228341811) (lf 140753461969072) (lf 2483101701)) (node (lf 83417800140907063963435012) (lf 1153027620231053472) (lf 3195139) (lf 83417800140907063963435012)) (node (lf 18143888220177) (lf 5839167571) (lf 1179664) (lf 18143888220177)) (node (lf 8707709976289488437388) (lf 139103322218653) (lf 8707709976289488437388) (lf 8707709976289488437388))) (node (node (lf 4764803079) (lf 68723839311901) (lf 2023635) (lf 4764803079)) (node (lf 117110136283269) (lf 14430101703) (lf 3244315) (lf 117110136283269)) (node (lf 1008911880453062800) (lf 121510330671253) (lf 117658213859356) (lf 1008911880453062800)) (node (lf 12953460911) (lf 123160269373646) (lf 12953460911) (lf 12953460911))) (node (node (lf 1122439) (lf 139101174472877) (lf 8389615707) (lf 1122439)) (node (lf 118207768879251) (lf 7315529805) (lf 3277117) (lf 118207768879251)) (node (lf 1368199) (lf 9076798001593970114710) (lf 123157516910646) (lf 1368199)) (node (lf 11289668611578937106450) (lf 1859683) (lf 11289668611578937106450) (lf 11289668611578937106450))) (node (node (lf 3025491222364862709779) (lf 106115691372719) (lf 9445872513900345131228) (lf 3025491222364862709779)) (node (lf 88520954929301) (lf 14966972615) (lf 3277139) (lf 88520954929301)) (node (lf 1532079) (lf 53332555702301) (lf 1532079) (lf 1532079)) (node (lf 1098981675319459988) (lf 16980484269) (lf 1098981675319459988) (lf 1098981675319459988)))) (node (node (node (lf 4630683653) (lf 12685107379) (lf 1007667) (lf 4630683653)) (node (lf 99516071190675) (lf 5704818693) (lf 3293443) (lf 99516071190675)) (node (lf 53328528777233) (lf 5839151123) (lf 98966247473176) (lf 53328528777233)) (node (lf 4228243495) (lf 139103053652125) (lf 4228243495) (lf 4228243495))) (node (node (lf 4765048839) (lf 95509714830349899919622172) (lf 2056371) (lf 4765048839)) (node (lf 1237015) (lf 114362498449544) (lf 3227943) (lf 1237015)) (node (lf 12148121765) (lf 1098995421161226388) (lf 1490998) (lf 12148121765)) (node (lf 12953460909) (lf 53332622934096) (lf 12953460909) (lf 12953460909))) (node (node (lf 10268844169) (lf 139100905971869) (lf 16980599003) (lf 10268844169)) (node (lf 118209782145171) (lf 14027432133) (lf 3227975) (lf 118209782145171)) (node (lf 11208532105) (lf 14967087323) (lf 123158187999296) (lf 11208532105)) (node (lf 12550856883) (lf 565285) (lf 12550856883) (lf 12550856883))) (node (node (lf 15944596496403) (lf 35738356260897) (lf 9335178535360133824700) (lf 15944596496403)) (node (lf 84122707067016) (lf 53331750395921) (lf 3342685) (lf 84122707067016)) (node (lf 4094042157) (lf 105180088500219139439820828) (lf 4094042157) (lf 4094042157)) (node (lf 30239925518358) (lf 201218077605934) (lf 30239925518358) (lf 30239925518358)))) (node (node (node (lf 11074084997) (lf 35738222026805) (lf 67076786634802) (lf 11074084997)) (node (lf 86321931657349) (lf 116561924366468) (lf 3227913) (lf 86321931657349)) (node (lf 53330676293649) (lf 14295916691) (lf 117657945423896) (lf 53330676293649)) (node (lf 11879702695) (lf 53332690001999) (lf 11879702695) (lf 11879702695))) (node (node (lf 11208417415) (lf 139101174472891) (lf 16980549845) (lf 11208417415)) (node (lf 47830433718279) (lf 13960249480) (lf 3244331) (lf 47830433718279)) (node (lf 1368103) (lf 51682885648406) (lf 1835104) (lf 1368103)) (node (lf 1581233) (lf 123710025212065) (lf 1581233) (lf 1581233))) (node (node (lf 86321394720901) (lf 4362592315) (lf 68727664902236) (lf 86321394720901)) (node (lf 963870385950048390) (lf 15906611405) (lf 3195211) (lf 963870385950048390)) (node (lf 96768164659336) (lf 68725987057755) (lf 138552693194836) (lf 96768164659336)) (node (lf 32988906012708) (lf 135255903977638) (lf 32988906012708) (lf 32988906012708))) (node (node (lf 46732801122323) (lf 35738154827808) (lf 8188051518) (lf 46732801122323)) (node (lf 1270064576834273307) (lf 1712335) (lf 3244399) (lf 1270064576834273307)) (node (lf 4094009357) (lf 139103322218715) (lf 4094009357) (lf 4094009357)) (node (lf 855784546461073558) (lf 17248936173) (lf 855784546461073558) (lf 855784546461073558))))))
set_option maxRecDepth 65536 in
private def p2670501 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7fe0ff8431040d 0x79e0f3842903dd 0x79a0f7c1d10405 0x11fa103c0ab0276) (w 0xc3c19f4567889a 0x117c20a83268ad3 0x15b620a847e8ad7 0x11d623c842308e9)) (q (w 0x11e60e2808903c1 0xf7a2b7c08901cd 0x39a2b8c4310876 0x105c0fa45738182) (w 0x15de20e833e8aeb 0xcce19c84270665 0xca219cc1c503e9 0x10bc1a64579861e))) (q (q (w 0xeb41528347868e 0x2bc14e8336869b 0x15f604081e08af7 0xcd22bfc42b08dd) (w 0x142c26f45818152 0x1616095853e8b07 0xf8a2c3c3090785 0x15241548445029a)) (q (w 0xaa41a545898aaa 0x1636226847a8b17 0xcc22c7c41508f5 0x113423e45918532) (w 0x160622185808b27 0x1656226826308fd 0x14922cbc3090579 0x12ac0634599824a)))) (q (q (q (w 0x10c621881ea818f 0x78a2cdc1b702e1 0xa64199459d838a 0x1686131827c8b3f) (w 0xf322d1c1bf0521 0x13ec27245a58612 0x169e0b482c30986 0x7aa2d4c14b0409)) (q (w 0x16b604e85ab83aa 0x2a2d7c1bf0511 0x92c23945b18556 0x126c26245b38882) (w 0x109c1a544c582d2 0x16de18d83348b6b 0x11ca020c04102c1 0x5c22dcc2570882))) (q (q (w 0x10fc19a45bb88b2 0xb5c15e45bd872a 0x60c0b842d78576 0x16fe1f684748307) (w 0x76400545c1872e 0x171612b81ea8b87 0x5922e3c14503fd 0xf0423945c9837e)) (q (w 0x172e187832a8783 0x8122e6c45308fd 0x11fa2e7c42f087a 0xe341e145d1882e) (w 0x175620e832a8ba7 0x58a261c4c302d1 0x170c10245d7829e 0x170e0a68447055a))))) (q (q (q (q (w 0xbbc1ab82db0591 0x12022ecc3cb079a 0x6fc20745db87ea 0x6e420845dd8612) (w 0x15b419f45df87de 0x178e22482048bc3 0x17160e884410b89 0x9ea2f2c1bf02c5)) (q (w 0x7140f045e784c6 0x17ae1b884628bd3 0x118a079c05701e5 0x113423045ed889a) (w 0x17c613181f28bdf 0xcf204fc09f01f5 0x160c27e45f38742 0x9942fac3f70586))) (q (q (w 0x17e628384908bef 0x5c22fdc005097e 0x13822fec24304aa 0x17e616180050bf2) (w 0x7ca2ffc1c503bd 0x9640b84601838a 0x126c24c4245848a 0x12660ea807284b3)) (q (w 0x171224dc09b0b55 0x113422f45ab8156 0x180e13186008b8b 0x101a302c26d0515) (w 0x101c1f9840f030e 0x149e04185268c0f 0x124624984910009 0x67e0d1819f0511)))) (q (q (q (w 0x124e0f1841d0651 0x102420782d907e5 0x18261d0853c85b3 0x117a305c0b701cd) (w 0x7440f442d385a6 0x183e0a481708c1b 0x5a2308c0890b39 0x105c0f045fb8bf6)) (q (w 0x12fe25f81688c27 0x1856194841508bd 0x5c2270c4e10585 0x9040b846178476) (w 0x6240f5424184a6 0x94e04481e28313 0x14aa293c0890a4d 0x1230cc11d0226))) (q (q (w 0xca2245c48d0916 0xc3c2f9448d86d6 0x18761b583b88c37 0xee230fc0b70685) (w 0x7140fb46218742 0x189604280ec8c47 0x179a313c14d0a91 0x11342324629845e)) (q (w 0x18ae1ca833488cb 0x13e6161858309f1 0xcf22c1c05b01f5 0x91c30b462d882a) (w 0x18be18d83368c2f 0x15e2318c0830a51 0xca2319c08306ea 0xeac1a2463586ea)))))) (q (q (q (q (q (w 0xc8c1a543218642 0x5c231bc44901ae 0x17b211ec23d049a 0xd6c1e1424d86ea) (w 0xee01d80f88c73 0x29407d801f03d9 0xa44137823c8c77 0x8f4302463d851e)) (q (w 0x18f40dd81b302e2 0x18f618183cc8c0b 0xeb41e5463f871a 0xa841f346418602) (w 0x191621b81ea8c87 0xa44136826f0b35 0x544100428b8516 0x7400f81e68b37))) (q (q (w 0x60e0d081828c8f 0x110c18d80a9066d 0x192e184840e8c93 0xf8a12cc2590009) (w 0x68c102464d888a 0x166a327c1d103de 0x6240f6459b888e 0x2400380de8313)) (q (w 0x194e1cc83c68ca3 0x1956127823f02e1 0x165a19bc021066d 0x75406f4657855a) (w 0x13c2eb40df83a2 0x125e24b80048baf 0x12247c48f0009 0x12ec0b44005892a)))) (q (q (q (w 0x12ee25e8168892b 0x73a0b4c4c102d1 0x137416141cf8996 0x130626f82c2897b) (w 0xb0a265c4e30585 0x139c16144dd89ca 0x137e27683188587 0x125218cc4ef0631)) (q (w 0x142425e44958a12 0x123e285848e897b 0x130225dc50b0975 0x141c24f44c18a16) (w 0x129e28384a6893f 0x135a25bc507096d 0x141c26f44d78a0e 0x16280800489bf))) (q (q (w 0x132a0b4c50102d1 0x13ec26c44cb8a02 0x138e27d84f489b3 0x137224bc4fb092d) (w 0x135426944dd89f6 0x12c626a84b089a7 0x128a250c4d50941 0x135425944a389aa)) (q (w 0x344066800a8967 0x139614e800a89ab 0x139e0e481c70bf5 0x534276c44707c5) (w 0x13d6068800a89df 0x74427dc13b03d9 0xc041e145018882 0x141e137828e8603))))) (q (q (q (q (w 0x112c1f383f508f9 0x940f445098866 0xc4c18885f883d3 0xdac041832c8a17) (w 0x196e2ea81e08cb3 0x11d423981870b75 0x197605c84908b77 0xd2a2e6c39d0b99)) (q (w 0x14256465f886a 0x7d2065c0cb095b 0x198e05c8661839a 0x19961ae839d0771) (w 0x11ca333c41d03e9 0x5a4267466988b2 0x12a211cc239099f 0x2b419a4005800a))) (q (q (w 0x16461c885908953 0x1972335c41703e5 0xda41de465d817a 0x8d626682348cdb) (w 0x15ea228c45108c5 0x65423e457b8886 0x644335866f8326 0x12f4274466b8326)) (q (w 0xaa41a242fb85f6 0x7440f544e9888a 0x36406b800a8ce3 0x64c0c881f88ce7) (w 0x1600280928323 0x24e220824b0ce1 0x1832326c2a90c99 0xdea338c4410496)))) (q (q (q (w 0x1244279807b00ee 0x11fa265c4e10996 0x19d612f84f388aa 0x9ea33bc2a907b9) (w 0xb9423d4679843a 0x9ea172c3a30776 0xc6c254467b84be 0xa4005467d8886)) (q (w 0x19fe18d858a8053 0x2a340c26504f9 0xe8c23f4683815e 0x1a1e22a847c8d0b) (w 0x1a2616582cf0ad5 0x19ea345c50507ed 0x5441ef467b8442 0xc44193468d87f6))) (q (q (w 0x13a618d84e88d1f 0xf92348c2a90579 0xe74270469387f6 0xa9c1f246958746) (w 0xda41dc469787f2 0x1a6e17b83bc8d33 0x6ce0dd81b302e1 0xd3e1a7843907c5)) (q (w 0x15ea34ec2a50591 0xa6c15f469f8636 0xb5c14f82ba8537 0x1a0e04e86828d43) (w 0x1a8e15e80210569 0x7aa352c29f0569 0x3641a341e983d2 0xc8c00546a78556))))))) (q (q (q (q (q (q (w 0x2b412081ea8d53 0xfa414a856a8d57 0x1ab6021815e8ad7 0x1abe14b80870659) (w 0x1872358c22b08c1 0xefc1e046b38232 0x19540d985068783 0x17b2283c28b047e)) (q (w 0x3ea35ac3710466 0xe407d46b780a2 0xc6c1a546b981ea 0x1af618484108d77) (w 0xca235fc0d90d75 0xd02360c35106aa 0x98c0fa46c38182 0x7ac0ea80288d8b))) (q (q (w 0x20407346c783ce 0xe8435946c98226 0x8a408c85e68d67 0x1b3618483c48d97) (w 0xd2a33bc4450ced 0x94423a46cf888a 0x1b4e02d80f68da3 0x1a922c5c4450b15)) (q (w 0xc241f686a58d46 0x8cc0f046d58d7a 0x1b6609483c88daf 0x164236dc3a10b29) (w 0x18aa2c8c31b087e 0x1b5a315c43f0146 0x98c13c46d7838a 0x1b7e02d82bc8dbb)))) (q (q (q (w 0x1b8622282a907c9 0x162a362c1c50d89 0x7142be46e38646 0x42e02f810a8afb) (w 0x134372c2ed056d 0x16da373c0d3068e 0xc2415f46e98152 0x34402680f88dd7)) (q (w 0x1bb61ab83ae809b 0x1bbe184805b057d 0x3da378c14d0409 0xeba010c021004e) (w 0x70c0f046f3858e 0x1bde06a858a8deb 0xad435182dd053d 0x1bee2bb81f68df3))) (q (q (w 0x1bf604b80a50015 0xd1c1a482b10d51 0x6c420446a9888a 0x102623a824507f6) (w 0x1bfe0a481b102c5 0xd02380c4470401 0xd441614703861e 0x111433f470585aa)) (q (w 0x99c13485a68cff 0x1c2608f850e8e0f 0x962385c11d0a29 0xb22386c07f011a) (w 0x7d2387c2fd0606 0x5c2388c0c10aee 0x11cc237818d042a 0x8c00d815a8e27))))) (q (q (q (q (w 0x8e27381e08037 0x11c2273c2330bd5 0x17ae212843304a2 0x3140fb80370681) (w 0x1c5e17082a28e2b 0x178613183a10bc1 0x2be22180af09f5 0x140227dc0d90b51)) (q (w 0x44407345a9814a 0x13fe26b84fe8e33 0x7b22c7c58f067d 0x4dc0ae471b887a) (w 0x11341d0847a8e3b 0x15e61b485788e3f 0xd0a349c1490d25 0x4e40b2472181c6))) (q (q (w 0xdee166837a8e47 0x1c961d0811d0771 0xb9417084150be5 0x1b8e06786e28e4f) (w 0x1042394c0750da5 0x1702395c3ed060e 0x110c37445c184a2 0x170624285c08dd3)) (q (w 0x13ea35fc4490d7d 0xdcc2b544fb8892 0x1aae22186aa8ad7 0x1b52284c42b0a11) (w 0x2405a46d58906 0x10b41f240b38166 0xdcc34440b587c2 0xaec01386a087c3)))) (q (q (q (w 0xf9609b8670804f 0x1042216c13503c5 0x16e2344c3ef037a 0x11d22dcc457070a) (w 0xc241e4472d85ba 0x82c10681f28e5f 0x1cce06080e88e63 0x9561f7825508e9)) (q (w 0x52e025814b02c1 0xb4e1b982d3064d 0x15ea35bc0a50d6d 0x56a057c0af087a) (w 0x56407d457b828e 0x16c0b14159850a 0x56605481590e6b 0x12c0d9857b02e1))) (q (q (w 0x91c11d81d50016 0x2a422181e703da 0x8ec307457b815e 0x37a11dc57b026e) (w 0x8ec0f586c70c92 0x110c0ab80f7007e 0x179206fc57b0152 0x7ac0ea800b0096)) (q (w 0x37c05780a90886 0x2be2bd80df02b2 0x32206fc3550631 0x3260fa81f30066) (w 0x55e01c803d068d 0x56622282a90641 0x8ee22983a508f5 0xa8a18cc57508f9)))))) (q (q (q (q (q (w 0xe9c2d3432189b6 0xb341dc4355874a 0x8ac2f642cd8776 0x125c25c81428aeb) (w 0x15ee1d384808973 0x101e1f68305080d 0xc8c22480d70691 0x1cb616d872c8c93)) (q (w 0x58c39bc0550015 0x58c00f815c8e73 0x224040852c8e77 0x1cfe30780b48e7b) (w 0x12f625e84f106ed 0x61e0c681870519 0x1382063c48f018d 0xfda1cdc39f0736))) (q (q (w 0x111c37844f1832a 0xa7405383328de3 0x71406081f48e83 0x1d1615080b48e87) (w 0x135e27084d70545 0x1d1e07c807101f5 0x3ea3a4c08901d1 0x3041a1474b814e)) (q (w 0xc8612c83208e9b 0x187e10482a10c3d 0x1d3e0fb841d0d85 0xea3a8c0c3067d) (w 0xb8c2fc403b807e 0x17e60d586dc85c7 0x1b0a3a9c5d103e5 0x802333c0c10cce)))) (q (q (q (w 0x15c15e475583a2 0x96c05b820880af 0x1d6608e827c8eaf 0x1d6e227836308bd) (w 0x7922bac3690ae9 0xe843a6475d8262 0x1d7e036841e8e9b 0x16da3b0c3a70585)) (q (w 0x2fc12c45b7887e 0xb43a740bb8176 0x3fa3a7c0c1005e 0x12ec25a40ff8422) (w 0x97c26142118286 0xc3c169425f84ca 0x121c1c786d08ec7 0x1d9609f81f88da3))) (q (q (w 0x3da34dc36d0d35 0x12b40644767814e 0x1da617982b6895b 0x9e23b5c13f0c01) (w 0x1c0a083c27d020e 0x83413c476d8056 0x16320e7c1cf041e 0xe9c19e820f85d2)) (q (w 0x83e173820e8edf 0x13dc1bc82c10545 0x2fc05d811109b6 0xaec02180e901da) (w 0x1c5c19e43798542 0xd8c22784628ee3 0x1dd61f584608ee7 0x24c33880250161))))) (q (q (q (q (w 0x19c612d8592804b 0x73408780ff00dd 0x128412c80450cc6 0xa5c3a782c30962) (w 0x15cc39986c105a2 0x1b0c17383290656 0x1be0608569061e 0x4a4243838f0e5d)) (q (w 0x43e094853e81ff 0x7920e6c26308f9 0x133c11b445d88ba 0x2ec1d287608943) (w 0x89c09981e48963 0x133e11687748267 0x2d2397c3090569 0x54c1f145db8bb6))) (q (q (w 0x9b4137817082a7 0xb0a3bac2030ec3 0x99c279445388a6 0xdcc1b184e089e7) (w 0x120c24285568eef 0x30e06186608ef3 0x1452063c067018d 0x98426145858b0a)) (q (w 0x8d624a823484c3 0x1c5216ec2dd07e5 0x43c29244c3838a 0x198605b80f4821f) (w 0x3fe2a380ff0a4d 0x10c23bdc24b0b45 0x16c2cb44318842 0x1df611385a68b2f)))) (q (q (q (w 0x5c23bfc1c102c5 0x14e20dcc1b10372 0x10c3b447818b32 0x31a3b4c0ed0776) (w 0xe1416440c7811a 0x18c63188518870b 0x144c04d80ab0015 0x1e1632a82888f07)) (q (w 0x4823c3c1d90de1 0x744378478980c6 0x1bc421d84ee8f17 0x2ec17082c28f1b) (w 0x21c1dd8665059a 0x1c023c7c3a101c6 0x3fc28b4791829a 0x92c32285b281ff))) (q (q (w 0x21c12c46458882 0x19bc13c425980f6 0x1cec09e815c8f27 0x170e2e1878c8f2b) (w 0x5fe0bf817700c5 0xc3c2b4878f0679 0x1c06880b08f1f 0x1643bf40b180e2)) (q (w 0x1e5e1fd83de8eff 0x165a1fec3fd0819 0xec2020c05b0082 0xf0c14f82ef058e) (w 0x120c37785970612 0xf0c1c6829e8787 0x12c00543c38dde 0xdc190404b80a6)))))))) (q (q (q (q (q (q (q (w 0x74c09b81708f33 0x9043cdc1eb03ce 0x1e7e15086c28f3b 0x15a23d0c19908f9) (w 0x4a430247a38182 0xf0c32880208c0b 0xdfc1c682c88043 0x1e4e13287928787)) (q (w 0xcaa3d2c3f50169 0x176437743d387a6 0xeda2ecc3090b2e 0xc1420847718ee2) (w 0x1ea637c86bc8f4f 0x1da23d2c2a10f49 0x97413047698542 0x98600781e484bb))) (q (q (w 0x82c3d5c17b0941 0xfbc3b082888f5b 0xe5c1c247af837e 0xa9c1fc80b4870b) (w 0x1ec61eb832a872f 0x136a3d9c3f9081d 0xc3c19487710e1a 0x108421283dc8ee3)) (q (w 0x43414684730802 0x11ec1dd825b0896 0x135c17482e10af6 0xd6c1b3835d08ea) (w 0x15a415080350ee2 0xf7618783a10be6 0x1612200c14d0e69 0x112e0df829107ba)))) (q (q (q (w 0x93c11f860f0f29 0x112e0ed81bf0896 0x58a2c2c1d70e01 0x1e5602d87358366) (w 0xd6c1b587830c89 0xdfc2d946458c42 0xfec0b882c908b2 0x1cac32585df07f2)) (q (w 0x175c32285210612 0x19160df85a3021a 0x74c005809703d5 0x1bfc0b282730276) (w 0x1914200805b0bae 0x112c29a84410512 0xd6c1dc4645837e 0x183c3ca85168f07))) (q (q (w 0x1914127823f0496 0x192a225c4850896 0xf943b0460f87f6 0xf761ee85348c8b) (w 0x14dc3d786bd0a7d 0xf743d18795837e 0x5c40cf879687bb 0x7ac09b843b03a6)) (q (w 0x110403a843103ce 0x1ede06085368f6b 0x6fc14486450ad2 0x22407f43dd87ba) (w 0xf5c2e540ff81c2 0x3fc29a87b98b3a 0x1e541ee83990742 0x15ca07fc3dd0742))))) (q (q (q (q (w 0xf763da85a3021a 0x6fc29b86450511 0x3fe22580ff07ba 0x14d42e583d703c9) (w 0x15ce307854e87bb 0x94410e852707b9 0x121422580ff0496 0x85438040ff8a72)) (q (w 0x1eca0dcc1b9042e 0xfbc0b8421785fe 0x1164346847507bb 0x1e92225c4730866) (w 0xd6c3894527827e 0x1e0608287808e27 0x1a32395c4830e55 0x11141a7468d888e))) (q (q (w 0x31e04480c6869f 0x126a3cac4850f5d 0xcd224dc44104ae 0x11041ca81eb087a) (w 0xf7212bc257015a 0xf76239847508b2 0x10dc10447a5848a 0x13fc1fb47af8856)) (q (w 0x8601086ee89ff 0x7e23d9c0430571 0x21c06086c30f32 0x1e6a361c0c3061e) (w 0x4743b447998bfa 0x1e3a3b4c3a10be6 0x9dc309478f8742 0xeec23d8481018e)))) (q (q (q (w 0x17cc01a82e105d2 0x9de18783a1067e 0x1dc41b3835d09ad 0x9dc187833f006a) (w 0x9de18783a10be6 0x17cc3a985270901 0x184e131835d8742 0x1b0a13bc30f04ee)) (q (w 0xa8438146c3874e 0x1c0c258833c8ea7 0xa4c168829706f2 0xc3c04485cb0652) (w 0x82412d848085a3 0xf8c05a843b07ea 0x17cc19f82a1016e 0xf6a1bcc3a1088e))) (q (q (w 0x104c14a83270e0a 0x15ec23e81dd0586 0x66436e823b0902 0x23438684b90cd6) (w 0x180c3dc84c30186 0xc3c13b854f04c6 0x150c30985468187 0x14fa061c30f0186)) (q (w 0xde42a341dd84ee 0x3fc061814d061e 0x18e2061c0ff03ba 0xa4c19e83270732) (w 0x14542cb86ef0542 0xecc187830905a2 0x120c07f845b0a6a 0x2843ce40c38186)))))) (q (q (q (q (q (w 0x11043cc41dd8dfe 0x534187837884ef 0xb4608d80e6852b 0xb4429085a909a9) (w 0x3fc14a877f0a22 0x30c3c580b7029a 0x9dc3a98692852b 0x111c05b829500ea)) (q (w 0x146214ac0c30f16 0x172c30982930ed2 0x16c0ee42d1861e 0x1acc18786130a52) (w 0x101415c41dd85a2 0x2c2eb82ad0b76 0x17f413b80a5012e 0xd6c290805b0dfe))) (q (q (w 0x172c149832900de 0x110418781dd0a9e 0x29614a80ff0186 0xc3c309878f0a31) (w 0x9dc02d86fe83bb 0x3fc06181dd0573 0x1b0c3d141dd80ea 0xb4415c852085a3)) (q (w 0x1d40ee854f04c6 0x3fc0618295014a 0x14243898328814b 0xc3c38182a10d26) (w 0x111c05284830882 0x1c0412d878b016e 0x776061814d03a2 0xa8403a869304ed)))) (q (q (q (w 0x111c05b870303ba 0x5c20eec0c30f16 0x9de22085fd0cd2 0xa5613b81b10c1d) (w 0xfec39f879f0ae5 0x5be13b816f0362 0xd6c1edc2550529 0x120c061830f0652)) (q (w 0x98c16843e3814a 0x101607f838f0c62 0xc3c202825502dd 0xf8c0ee84830766) (w 0x41a0b7c0c3014a 0xb2428982170356 0x120c1bf838d071e 0x98c18485df052a))) (q (q (w 0x30c1f1816f0a32 0x77407f80a50906 0xc9419d81dd0042 0x10942394021814a) (w 0xb942fb40a58866 0x8a061c56d08f6 0x3fe09981e5026a 0x137438b83530679)) (q (w 0x2fc19f410789b2 0x5be1fd840e826b 0x16942258655050a 0x121c1c484470612) (w 0xa56223844a83bb 0xeea1a9c3150be5 0x70c10443e38e4e 0x19540f0876102a2))))) (q (q (q (q (w 0x546223821d049e 0x4f2202c02f0641 0x104e0ae873b0316 0x572258c1a102e1) (w 0x1d8423884c38316 0x1bc40ff84370506 0x104226cc507029a 0x14460df85098f2a)) (q (w 0x78417282650ef9 0x107420a83150ada 0xe841bc8675059a 0xe441644521823a) (w 0x1d5c13d43818702 0x1ab21c8c1110e32 0x150e13f80ed0356 0x150a290c14d0a41))) (q (q (w 0x148429f45438eba 0x8a437a83908a43 0x105418a80c28723 0x4741d082cd06f2) (w 0x30e0a685210a8e 0xfd405a85710c3d 0x10542b6847b04b6 0xde622383a106f2)) (q (w 0x30e0a680c30aae 0xe3e1c4838f0a59 0x1ebc1ef81a904e1 0x111c23980a508b2) (w 0x120c0d4c38f029a 0x39c05b8543043a 0x111c0a683910042 0xa84329834287bf)))) (q (q (q (w 0x6a405280b709de 0x2d20d4c021071e 0xa840af83c90806 0x15dc1a080430732) (w 0x3fa0afc41d01d2 0x82412d82790cde 0x4c40af80b7017e 0x7840f281c3082e)) (q (w 0xe441c781a9043a 0x120c0108447029a 0x14e429a83df021a 0x10fc29d40c38186) (w 0x1362061c0210186 0x2dc37881510852 0x3fe283810d01ce 0x3fa0a8c4870a6a))) (q (q (w 0xde42a340ff890a 0x30c0a8814d01fe 0xde2061c5150a6e 0x71c0f040ff829a) (w 0xf9c21d870082a3 0x15b415083f504b6 0x111c19f83430b1e 0x6a621f81dc82bf)) (q (w 0x15b41fa86430679 0x1d1433341c38902 0x1d94060831907ea 0x82613181dd8182) (w 0xc5c25c43198a8a 0x5ec10582108683 0x1ccc2f481970e9e 0x7142ce874303ee))))))) (q (q (q (q (q (q (w 0x149c2c743798182 0x14d21c8c74d0df6 0xd02061c0c306f2 0x1c4437d833f04d2) (w 0x5d413f43418182 0xe421efc22703ca 0x14521c8c3a10182 0x18fc16440c38186)) (q (w 0xe842b6835c87cf 0x100e01b834286bb 0x14a226cc0c503ee 0x14860a681490f4a) (w 0x1e9434684390669 0xec2293c395087e 0x161c1cb85bd063a 0x149419d85438712))) (q (q (w 0x20403a83890a42 0x14c22a3c43f0186 0x1d42a3854f0a4e 0x8429d80c30102) (w 0x14840d884128a4f 0x14a41ca84090f4a 0x30c04080ff087e 0x6c6010853b0a4e)) (q (w 0x10260d884830a7d 0xd0c2c782e90809 0xe8403c808501ca 0x1c5c1a9837a81cb) (w 0x2fc05d84db09ee 0xeec39280e501d6 0x116c07f8549023a 0xe8404280810042)))) (q (q (q (w 0xa52072c0c30812 0x6c214ac251072a 0x39629a80e5090a 0xe442ab87790a85) (w 0x7dc2a9852b027e 0x304010833b0d8a 0xc6403a8081038a 0xf1a0d8c0e50186)) (q (w 0xe6429f8487071e 0x3ac3a68343021a 0x8425c802d006e 0x9a40e280c103ee) (w 0x21404080e50e86 0x30e0d880c300f2 0x30437d84030681 0x30e061853481cb))) (q (q (w 0x6c61d28315067d 0x24624584a50121 0x145218cc3170ea1 0x3343c340c38186) (w 0x264053800a8683 0xdee095853886a7 0xe3e24183890b49 0x53422581b90801)) (q (w 0x111c2418389087e 0x8a42f341b98186 0x6e429b837b0a4a 0x30c1c78127021a) (w 0xdee262868a8373 0x14ec29a81b90a7d 0x68c32a41b98042 0xcd2147c28f0522))))) (q (q (q (q (w 0x16c2f243958132 0x5ac0b68272878f 0x5b6095838e82d7 0xff2198c4350661) (w 0x8fe11f86550366 0x14221c7c65507b9 0x2a1eec1bf05fe 0xc7419a80990082)) (q (w 0x1063a083b1027a 0xef204cc25504ed 0x13fc151425586de 0x7cc2f9819905d2) (w 0x3142b684810ba2 0x3161d085e104c6 0x5c208cc1190a49 0x45c28641b5836a))) (q (q (w 0xc6404841178a26 0x10fc198847286df 0xf8e1d083e28663 0xff623d819b07ed) (w 0x135a200c4150ada 0x100e19e833f006a 0xd6c20783fb071d 0x12141dd83b905e6)) (q (w 0x14dc026800a871f 0x16c2c18747014e 0xd84265404d821a 0xee4166834305c2) (w 0xbdc12a43618776 0x127402283610736 0x3403b8491091e 0xc840428378808b)))) (q (q (q (w 0xc642c7803705d2 0x1201bc0c10686 0x340178045062e 0x3ac073833f0686) (w 0x8ec13283f6800b 0x12142d740458b9a 0x8ee125864500ef 0xcec0df8609071d)) (q (w 0x30401b86fa84ab 0xc741ca40378742 0xab415382c90016 0xafc15e87410532) (w 0xeec1dc82f306b6 0x30c21f83a100b6 0xab605482b884cb 0x10fc15682550a35))) (q (q (w 0x9542a442b984ca 0x95621f82b90722 0xab428c42b9818a 0x100a15cc2650572) (w 0x41c2818401008a 0x141dd82cd017e 0xae41f183a10e4a 0x76c010845b04aa)) (q (w 0xa3c1e3400584ca 0x30c29c81bf090a 0x1452022c005021a 0x14da022c045055a) (w 0x314022c0450722 0x4740268518820f 0x160028045020e 0x11618f809d0669)))))) (q (q (q (q (q (w 0x1612026c26101d9 0x12083c73504da 0x102002c53f01fe 0xc242cb82ef0bbe) (w 0xe2421f84830b0e 0x95624183da8083 0x9860a684470ea9 0x10212ac38904a9)) (q (w 0x95400280c30676 0x19c0484005800a 0x6b424a84c68083 0x95618d83448123) (w 0xd12132c4890db1 0xdfc2c3428f884e 0x46e08d850e855b 0x121c156c3ab0559))) (q (q (w 0x58c02780dc8573 0x5142e3820103b2 0x11cc14082850caa 0xafe209847481bb) (w 0x53438082810506 0x115c1bf85b30852 0x115c1bf80dd090e 0x111c09582b9090e)) (q (w 0xae6243850681bb 0x6cc14440dd81ba 0x8ee11d80c2859b 0xc02177c2a50689) (w 0xf7416442f3875a 0xc5e06e84870e5a 0xa9415b86a70e6d 0xade1d6864905fa)))) (q (q (q (w 0xadc1e1879508e9 0x1ce215bc487062e 0x5142e380d901ae 0xadc14082850caa) (w 0x1dd215bc4870a0e 0x7441f2802501ae 0x6a415b855a804b 0x112401241a98476)) (q (w 0x1cc1368102804b 0x76419180d70406 0x171c32a40738892 0xf041a441038502) (w 0x10dc214843d0206 0x121c28384490de2 0x75c0fd82cc8407 0xa2410d81b283f7))) (q (q (w 0xa0c0fe84c28437 0x141c238821b0ec2 0x7ec06e86050202 0x6c0c7423b890e) (w 0x119c00dc00b0272 0xa243b081fd057e 0x121c11d84590366 0x104c00d418f81b2)) (q (w 0x86c3b0828303fa 0x141c0fd818f0846 0x121c30280730202 0x6e10180d901ba) (w 0xa1432a81450e71 0x1cc10180d90036 0x181428380250166 0x6a419280dd090e))))) (q (q (q (q (w 0x121c18485108037 0x943058102804b 0x141c297810d0106 0x121c00d851f0c0a) (w 0xbba00dc1a90042 0x1a8c0054025875a 0xbf415286a70c92 0x4ac15c4073875a)) (q (w 0x10842bf401b8036 0x376210828e8167 0x40632082ad07cd 0xaf2081c4870256) (w 0x1c3c16483ad02ae 0x121c156869d0016 0xaac01c82d682af 0x6a6215865e831f))) (q (q (w 0x6a405985b508dd 0x2cc2c886f88167 0xaac1818487071a 0x2ce0ab800b031e) (w 0x55e24382ad0591 0x2ce059800701b5 0xd1c1a58359075d 0x63e119857c81b7)) (q (w 0x7ee075800d01cd 0x7f6116822106a9 0xca401580110a15 0x80e07380ed065a) (w 0x17ea0c8c19104f9 0x7ec07581cb005a 0x198c0c881f503f2 0x7ee1cc858c8323)))) (q (q (q (w 0x5840a580530015 0x15720a5c341029a 0xea210dc021000a 0x234256423b89f2) (w 0xca2140c1c500fe 0x185203fc07f0626 0xe2c33e428386d2 0xc541d28134851f)) (q (w 0x20403c8377092e 0x4d627180850112 0x1ee03d8087092d 0xaae1c983830591) (w 0x18f2012c4450049 0x5e413f42b7870e 0xaa439742b98302 0xafe1c583c4857b))) (q (q (w 0xef2022c4430089 0x1e9a166c36907c2 0x33c1a542d787e2 0x12041da827c85df) (w 0xc6615886be862f 0x8d211ec23d0519 0x159a146c26704d2 0xa64164431f8742)) (q (w 0xc6c01282bd02b2 0x95622282548643 0x1712146c2630519 0x11ca193c32707aa) (w 0xaea194c47707fe 0xb1437940298052 0xcd61fe847e858b 0x8121a0c2b10d9d))))))))) (q (q (q (q (q (q (q (q (w 0xd0e22481d901ae 0xd22053c0a7066d 0xe1c1644337888a 0xade24482b68693) (w 0x19fa1a4c37d0691 0xa21aac29d0ce6 0x12c2014c6e30552 0x6160ad8215030a)) (q (w 0x1894042800f0b39 0x111c1588152842b 0x1474010851e82a7 0xbac1a885f486b3) (w 0x9e423f847d032a 0x17b422686b105aa 0x75c0c141958456 0x1bc40ff818382c6))) (q (q (w 0x52e0a6814b00b6 0xd4601080050a75 0x8b413c817908c1 0x159c0cd858c84f3) (w 0xe0e22185ac86c3 0x1502177c32305dd 0x121411f438f8036 0xe462428510847f)) (q (w 0x9b43b081b30e39 0x15420d9c14d04c2 0x1be010852300de 0x572130c7610f21) (w 0x43c1e4415d837e 0x1562136c3b30912 0x1ba1c7c021071e 0x1be01085230106)))) (q (q (q (w 0x172c07482930f65 0xb0a1c9c7030542 0xf5434743958176 0x1ca21cdc3630eb6) (w 0xa4c38185cb016e 0xea62cb86ef0542 0x65435883eb04bd 0x4226808f075f)) (q (w 0x135c28d84a70006 0xb9c132877709ba 0xc2438185690732 0x84291856b0736) (w 0x61ad83a90a26 0x1e22001c44d075d 0x13c41fb827d033a 0x4c28c8263039a))) (q (q (w 0x145c047878b001a 0x99417c851b0006 0x12cc1cc84eb09fa 0x100c26084dd094e) (w 0x11343b787770586 0xe6c184830f0766 0x144c01085230ad6 0x19c05b835b0752)) (q (w 0xbc3b640018002 0x6740908063008e 0x97c337859304fa 0x146c11681fd00ba) (w 0xa5c1ea82650bde 0x43bb85cb093e 0x1374226830906b6 0xe6416184b30946))))) (q (q (q (q (w 0x130427582f90806 0x148c3b7856b0736 0x144c1d9830f0042 0x148c19383750752) (w 0x618780210752 0xb7c16383b104c9 0xe3c037400d8822 0x4e00080e10c66)) (q (w 0x96c0ee85930aa1 0x11e0c6828b030e 0x3413681fb0a65 0xcec02383f305be) (w 0x85c18484110042 0xfd413a8013021e 0x424481bf0c96 0x1ac1c9400d8766))) (q (q (w 0x14da009c1cf00d2 0xe5438182a109de 0xf3c1e885cb010e 0xc3c2b5876f083e) (w 0x164a023c44d0412 0xc12f801309e2 0xe6c26084dd09fa 0x133c2b5830f0ede)) (q (w 0xe6c1048047089a 0x96414b85ca8007 0x1e72009c0bf0176 0x111c2778693084a) (w 0xfac0bf85ee808f 0x11c2a482d10e0e 0xc407585450246 0x135c01780750112)))) (q (q (q (w 0x4c38183930542 0x130425984eb05f2 0x15ac001852b0586 0xecc1cd86330ede) (w 0x340008309061e 0xcd2000c0210a82 0x114c28282c3074a 0x17bc0be85fe8007)) (q (w 0xda4231400d8462 0x3ac05e82588027 0x1d84100402f81da 0x154c00085548063) (w 0x83410581f4808f 0xad416d86a480bb 0x19e02a872280c7 0x1a6053843d0c75))) (q (q (w 0x160202bc2a900ad 0x167a035c31d06fa 0x1c6a037c3870152 0x110c05480a7003e) (w 0x23e0e885e2803f 0xd82053c14d020d 0x47433640bb8742 0x43e0de81b4820f)) (q (w 0x17ba090c0550535 0xac43c641238572 0xd0c39d800b01b2 0x117a06cc14d037e) (w 0x5fe1b683b7059e 0x11c20c3c3f50ce1 0x185c29a418d847e 0x6d61258534833b)))))) (q (q (q (q (q (w 0xaea0dec4830ba5 0xd020e7c2a906aa 0x3c403441dd81a6 0x1dbc20140698886) (w 0x89422840f18742 0x1740cb87aa83f7 0xb8a0cbc1f703ea 0xc4400882cb017a)) (q (w 0x39c1de80ed0626 0x20c24686590c3a 0x18ba041c11306d6 0x1b4a0fbc4430d8e) (w 0x1a8a04bc097019e 0x19c1f941fd8552 0x6c0df86bd0242 0xfca033c3090912))) (q (q (w 0xc240fe412185be 0x6ee0dd82d683fb 0x8261e583570799 0x14b2106c0890925) (w 0x57211fc52f0002 0x1af41f9818b029a 0x576244801b037e 0x12240ec81bb04c1)) (q (w 0x2c01c86568317 0x19c0ae85c30316 0x17bc0be81e48073 0x6cc29a40678462) (w 0x13b42f5812c82bb 0x29c0a6805b0566 0xfbc28383910616 0x195424280390ec2)))) (q (q (q (w 0x86c2b040a784de 0x121405385ae82fb 0xf1c3bf812c814f 0x94432a8507028a) (w 0x29e2428039014e 0x62e25d84d104d5 0x13120d9c4170d61 0x6cc0f041bb845a)) (q (w 0xfe415780b48367 0xd601a80c683b3 0x1502063c6730b15 0xa0210dc0210af2) (w 0x180c0f1822d8066 0x92e0e282630d8a 0x7140fa822d03e5 0x2dc09f834e83e7))) (q (q (w 0x14d2116c6c50c06 0x1c3c35141f783ee 0x1554117852e84a3 0x154c0108554845f) (w 0x926124853484b3 0x1c5424883e909c1 0x1054227807d0116 0x8cc23185e908ca)) (q (w 0xb84316407d838a 0x22e119807d08c6 0x162a0f4c1e90a69 0xf641964261816e) (w 0x9b61d384bc84cb 0x94a137c2a50dcd 0x22420d841907a6 0x48e091825e8503))))) (q (q (q (q (w 0x14d2145c28f0a69 0xc1c0de40ad815a 0x2860508534837b 0xee20eac1d50a69) (w 0x2041ef428f86be 0x34c33f429b8222 0x4de09b85348543 0x14d20f6c1ed0a69)) (q (w 0x7ac29a41ef83de 0x91e123853483d7 0x14d2054c0a90a69 0x81c29a41e783ce) (w 0x2ae0558534840f 0x14d204dc09b0a69 0x110429a409d813a 0xace22185348563))) (q (q (w 0x14d209dc13b0a69 0x74c29a41d183a2 0x90e121853483a7 0x14d209ec1db0279) (w 0x16ac29a42b98c1a 0x9061208534858f 0x14d2167c6470a69 0x17f429a41898312)) (q (w 0xb5e327853485a3 0x14d216dc5010a69 0x1aac29a40938126 0xb862d9853485bf) (w 0x14d2171c6fd0a69 0x1a7c29a42e78932 0xc1e374853485f3 0x14d2188c5b90a69)))) (q (q (q (w 0x1adc29a40af815e 0xc763c585348627 0x14d2193c4310a69 0x126c29a425784ae) (w 0x9de13b8534866b 0x104a0dcc1db0371 0x26429a434183b6 0x30e0ed80c28133)) (q (w 0x14d2022c0450a69 0x1a0c29a41db8706 0x1ae0358534869f 0x14d2047c08f0a69) (w 0x1dec29a401f803e 0x1a6034853486c3 0x14d204bc0970a69 0x12a429a406f80de))) (q (q (w 0xa5c2ea842c86eb 0xcac20e8252852f 0x8ea007c011001e 0x113423e856705d6) (w 0x94e32e80e88023 0x1f211dc6c10475 0x22c1db407d86e2 0x1f61b8807d073e)) (q (w 0x22e29d80210a79 0x1af20ddc2210375 0x1a721bec489037e 0x2ca1bfc37f071a) (w 0x40c012834d0646 0xac40da81ea804b 0x8601085408167 0x3ea081c2e50b4d))))))) (q (q (q (q (q (q (w 0xa4430c42e58142 0xc2415f4291821a 0x48e091827a857f 0x134c19f80c104d5) (w 0xe2fa8003062a 0xd7c0bc867b0205 0x4743c9827f06da 0x113411585ed0d62)) (q (w 0x5e61ce828e8207 0x542135c38b06e9 0x5d42ff428f843e 0x22422e820c82eb) (w 0x7ce04481f2841b 0x1740fc81410469 0xcc19c405d817a 0xb2c10140338c02))) (q (q (w 0x23414b4141865a 0x80e1c685be811b 0xd620b6c16d0115 0x5b60b6851f000a) (w 0x10ac21a83bf0689 0x1cb211ac47108ea 0xaf41f686bd050a 0x40401282c9090e)) (q (w 0x121c0f8816d055a 0xc8415486f8804b 0xa9437c41018606 0x404190815705fa) (w 0x8d4234818c8203 0xeb432082f301ba 0x40424382a505fa 0x6d439e85e881bb)))) (q (q (q (w 0x55c1c68475043a 0xc8408086d101ba 0x22c012c025090e 0x192c17882c881bb) (w 0x115c14c81bf0b0e 0x121c0da82e10662 0x1772080c0dd0712 0xe24243830105e2)) (q (w 0x6941a0415781ba 0xec422b84730caa 0x161c1be81bf0bba 0xe24012848702ae) (w 0x9608080dd087e 0x37613487a10c01 0x97a080c1850401 0x98c0ca4157899e))) (q (q (w 0x2e405e848a82db 0x9400d854c830b 0x6ec3378680831b 0x5e426e82c30246) (w 0x47e226811f0d36 0x48e09584890bb1 0x7aa0bcc24903cd 0x7aa0d2c4250876)) (q (w 0xd820ddc427087a 0x16c43504235890a 0x25c02d85c90276 0xd2a04bc0af0a7a) (w 0x34c07b803d0376 0xa1c0868698807b 0x2bc29d856704b6 0x25c19d8609037e))))) (q (q (q (q (w 0x67c1e340af8a7e 0x2cc14481d304e6 0x150424281bf0126 0x12242d14093815e) (w 0x160a049c0930256 0x1492057c53f0256 0x87405785ed06e2 0x24c0da85410492)) (q (w 0x86c31a85308127 0x8404980a100ea 0x14ec04b8001061e 0x2a049c0930152) (w 0x82c34340978dc6 0x2ce1fd86e0815f 0x734095c2eb06f5 0x8a0cfc4170ba2))) (q (q (w 0xac13d829b0326 0x8a407680e704fe 0x5402040238102 0xb440a281008083) (w 0xac416d81e9003a 0x4200ec13b03a2 0x42f6836306e6 0x143a080c53f0a82)) (q (w 0x44428a4193822a 0x1c2c29f41bb8a4a 0x14ec000853c83d3 0x454028850e8417) (w 0x3ec06685250016 0x14608680f50d72 0x23c0248193047d 0xb8c058803b01f2)))) (q (q (q (w 0xee08680510152 0x43401d80a101e9 0x1354034820a8093 0x43407d804901aa) (w 0x14fa01dc03b0142 0x2c18980498e12 0xec08680d1019a 0x1a601d853e80a3)) (q (w 0x122047c0a10231 0x434034808f01e6 0x22a01dc0510076 0xb1c12b800b09f6) (w 0x1460e88541066a 0xb9a034c1d109f5 0x81c005809b0646 0x42a047c0010a7a))) (q (q (w 0x23c06b800b0156 0x43413a82710432 0x874000853d0236 0x96c22d83b30202) (w 0x23e01d851500a2 0x2c02f82cf00c9 0xb5c0d381a101ae 0x96c080821d011e)) (q (w 0x116c08d83b3021a 0x144000853d00d2 0x81a02fc03b0a2a 0x35c005859b0482) (w 0x14f4034805f03de 0xb7a02fc1d10002 0x17c29d81d10b36 0x159c1d2826c80cb)))))) (q (q (q (q (q (w 0x17bc16a806504b6 0x7ac29e821d0bda 0x14ec15980ad0516 0xecc08281d100be) (w 0x9ac29d405180a2 0x10bc224853d0002 0xec0f480510842 0x14ea01dc03b0376)) (q (w 0x35c18e40518642 0x112427d801d0016 0x7442a083510a7a 0x17e2418202803b) (w 0xc2032c7630041 0xc8436a406983a2 0x26e1cd8020811f 0x1e4a050c22b0365))) (q (q (w 0x21c00740ab889a 0x9ec0bb8190801f 0x19c0c5408784fa 0x24633780908163) (w 0x7e40e58199033d 0xba400140cd83ea 0x1c7c3a6817f09e6 0xe8436d831f0176)) (q (w 0x133c06640d1889a 0x3362268263039a 0x35e02983430015 0x3ec15581c1025d) (w 0xa743a081630dd6 0x15433940f38bca 0xaa41aa867f0576 0x42e18486908203)))) (q (q (q (w 0x58438081390ec1 0x8a40268022822b 0x5e2011c1110102 0x13d407c404d815a) (w 0x1428e41118e8e 0x10ec0e1411b8a46 0x2dc0ff820504b6 0x4e6223814d02be)) (q (w 0x78a0afc01b0a31 0xcca0bcc0790392 0xb24005835700e2 0xc1417f804f00aa) (w 0x1d9a038c2b50576 0x75c08a405380a6 0x6dc0d7813d02e2 0x4560a6816302c2))) (q (q (w 0x35437b814d0b9d 0x4463a581108323 0x81206bc14d01ad 0x58a0c1c1ff0306) (w 0x5c2ce4193829a 0x8940a840178032 0x5460c181608033 0x91c0ce814500d1)) (q (w 0x5860b5828880d3 0x6c2a54183849e 0x8f200dc553004a 0x4dc3b041298252) (w 0x6fc03482890572 0x181c17883b080d3 0x67e15b83cb0412 0x27a0afc15f0a45))))) (q (q (q (q (w 0x20c292409f824a 0x49c17241258a2a 0x224141412780b6 0x974030827c8343) (w 0xbd416184dd005e 0x1462017c2f7023a 0xa0a030c5490126 0x117a0d3c36904ca)) (q (w 0x12fa0c0c4630302 0xc2c02b41af84a6 0x11ac01e81f680af 0x188a01ec3070152) (w 0x46429c41b38cba 0x19ec08f80908233 0xcb400b848e8123 0xcc06481f30956))) (q (q (w 0x128200bc07f038a 0x1eb40f140af815e 0xbcc16440c983c2 0x6de24181bd055a) (w 0x1a240a287610f09 0x6fc18580590bca 0x89411884be828b 0x6f61bf80628377)) (q (w 0x3e407a80950095 0xbfc15286de812b 0x1224184819e81eb 0x12240b7812881f3) (w 0x4f432880528253 0xd7c0fd40538306 0x154027800a827b 0x59c0a1873080ab)))) (q (q (q (w 0x13342478237096a 0x5ec0cb81850172 0x12fc10881b28173 0x5be019821082cf) (w 0x98c30185a10cd6 0x19742574183823a 0x84c1ce833901fa 0x5422a84f304ce)) (q (w 0x78403c80810bfe 0x6342aa40fd838a 0x63600c81ae830b 0x158a00dc01b0abd) (w 0x942914185830a 0xb04200402582be 0x4a206fc4df01be 0x4a6244840f030e))) (q (q (w 0x62c2c9812b0acd 0x14fa095c0670032 0x10fc14a415f8206 0x61e2a08537090a) (w 0x3f20c5c389036d 0x54c005419f844a 0x89c0ba86dc82a7 0x71c11181e082eb)) (q (w 0x6160c28560835f 0x2ba0d9c01b0ab9 0x5bc30140af87ea 0x61c292416f84c6) (w 0x3642a741878a72 0xd6c2db41b78aae 0x14fa0e0c3b900ea 0xfec12241c38642)))))))) (q (q (q (q (q (q (q (w 0x71e241805f080e 0x72e0ad82690ed5 0x32c0bc806d0f61 0x39a036c02b001e) (w 0xe042db41798382 0x32409f807503b2 0x71419c862304d2 0x19fc05b86c9030e)) (q (w 0x59c0df81ca8193 0x2f42a981310086 0x20c2ce821501da 0x20408981af0d92) (w 0x70610b82c8830f 0x65c05e808d0171 0x61c29d84790c22 0x29c2a540b9838a))) (q (q (w 0x1fc06541878aa6 0x3b4015836b001e 0x1fe04081130d92 0xca2053c0a70a6d) (w 0x10cc2128385048a 0x162405a81d90166 0x1fc053852b0c4e 0xaa406480b9030e)) (q (w 0x87c07e407f8a82 0xe640bc40a78306 0x2d633f84e9016e 0x1b407640b98a82) (w 0x474036c0890ade 0x47405380b90a76 0x2f40b3407f80fe 0x2bc0d7810901ce)))) (q (q (q (w 0xd6c06e80a50cee 0xf5c195832d082a 0x11e4308821d011a 0x1de40e181b30112) (w 0x23c0df8538811b 0x236154808d036e 0x10c18682610e91 0x22414986910656)) (q (w 0xc840d9872f0612 0x236154808d0aca 0x8b409f83990bb5 0x1c2047c2630c06) (w 0xc84274854f06aa 0xb22038c2a90cfe 0x152c0ac8073038e 0xa7a039c55d0a5a))) (q (q (w 0x1cbc241863f04a2 0x1b4086853f02b2 0x150403882a900e6 0xaa40468023011e) (w 0x1502036c53d00fe 0x17a2036c06d0186 0x1492038c59d02f6 0x20429d831b0b7a)) (q (w 0x1b403880750112 0x10c0e7853680e3 0x1ce33f80b701d2 0x18bc2de83550a51) (w 0x10fc03980750102 0xc429c407f8636 0x14dc0a684ef0876 0xc6154844502e6))))) (q (q (q (q (w 0xc409980890a75 0x1504038806d00fe 0xc4061853c8063 0x47405a40318a82) (w 0x4002801a80db 0x188a00dc17d030a 0x59c0c6865d005a 0x1c62f481bb0032)) (q (w 0x3740e28067085a 0x236018807f889a 0x234039c0730a79 0x6840d3820c811b) (w 0x236018808d0a76 0x107c1e7864d0a79 0x13f4311813f01be 0x12ec0b484bf017a))) (q (q (w 0x340e2807902ce 0x21422680dd033e 0x1e6018808d0112 0x14f429c80d90a6d) (w 0x64058407980f2 0x83c39083e28033 0x4f4001408d8742 0x5fc00c808d0bea)) (q (w 0xe8405d871f0ace 0xc42268079006e 0x1c2001c0310206 0x19c226821501ba) (w 0x32c0e4875e8033 0x1cc29d800f0502 0x39c076802b0032 0x6da007c031089a)))) (q (q (q (w 0x66c2c683990d9a 0xb541ad83650022 0x63c2f785ed0256 0x4a200cc53d0466) (w 0x6dc1848539037e 0x14f400c807f0a4a 0xc018800f021a 0x66028853c801f)) (q (w 0x3c04480030a7e 0x14e401c8536801f 0xde1bc802b8a7e 0x14fc15f80f90a55) (w 0xe6401680eb021a 0x14ec07286230422 0x304006826704d2 0x22419d845b0e86))) (q (q (w 0xac01b8081010a 0x3e00780030062 0xa8a015c2a90f51 0xc540d8833d017e) (w 0x55a016c2c1074a 0xb542268195026a 0xde11585ed0bde 0x136c27b802d06ed)) (q (w 0xdc1478067098a 0x17bc16a80ab0002 0x57c011822b0bda 0x8e0188003001e) (w 0x62016c3210a79 0xc29f80230112 0x196c1ec81e4806f 0x8c00c822b0142)))))) (q (q (q (q (q (w 0x14fc018800f006e 0x1392001c5150006 0x3e02a86eb0cae 0x3ca00cc0210235) (w 0x54426a80ef0d2e 0x534223805b0222 0x25c37687408047 0xa84274810b01ea)) (q (w 0x42c29f403180b6 0xde001805b0a7a 0x34c025809f0015 0x42a025c095019e) (w 0x8742fc406780b6 0xa02fc05f0e56 0x13540a5404b8096 0x3c00485370006))) (q (q (w 0x14fc000853b0a7e 0x142a04009806e 0x14e2038c03702da 0x14fc03880030246) (w 0x6e42a040718012 0x11a039c03702da 0x2403880730246 0xdc001853f0676)) (q (w 0x28c36b852a8013 0x153201bc00300ea 0xc01880030046 0x35406b80f68047) (w 0x14da023c31906a6 0x24011807181fe 0x77c02081e08047 0xcda020c00301c2)))) (q (q (q (w 0x12041cc86090636 0x10410f816f0332 0x1b2c0ba85f10066 0xc940048339016e) (w 0x8e0118263038a 0xc07084d906dd 0x7140f081df002a 0x1e0433086fa802b)) (q (w 0x2ec006852b0422 0xc2ac803700fa 0x13cc0e284d9000a 0xa1a006c0090742) (w 0x166412d821d037e 0xe8403e8567002a 0xc9400685410006 0x3600280090046))) (q (q (w 0x241d081390a91 0x14da00ac023001a 0xc006805b022a 0xc42aa400d802a) (w 0x5600680230006 0x1664292804b0a79 0x139c0018015001a 0x592019c44d0012)) (q (w 0xc0df848500a6 0x54018805b0ac6 0x3400181f10066 0x15540238548802b) (w 0x16c08a854c8067 0x3400a80330062 0x3c2006c0030046 0x1554187809b00ca))))) (q (q (q (q (w 0x56226816d0aa6 0x5bc0d58199062d 0x5c098828f02b6 0x4fc2ad824b03e6) (w 0x98c0ba85f106ba 0x16c00a854104b2 0x34004800301c2 0x23c29c4015838a)) (q (w 0x150200ac0150552 0xa242cc84850d6a 0x180410e825b050e 0x58c098813f0bfe) (w 0x5e00181bf02ca 0x5a010c0210a75 0x54004800300b6 0x5e0458540802b))) (q (q (w 0x4e42a485750a95 0x241d0800d002a 0x5e00680170a7a 0x8e001805b0229) (w 0xe8410d80350ad1 0x24011854b0c36 0x2600b8015001a 0x5c00480230a99)) (q (w 0x64429b4009802a 0xe00180150012 0x36c162829f04dd 0x1c06982a10d52) (w 0x2a003c2a9088a 0x11140ee82af05de 0x75404e81ec8013 0x1a140488758801b)))) (q (q (q (w 0x1134131811d04f2 0x5e001804c802b 0x1552006c0030019 0x8e001851f0126) (w 0x1cc434a84b70285 0xda41b3823909e6 0x6b2018c00302ee 0x504017807b0992)) (q (w 0xc41dc83bd0746 0x20c3358177017a 0x1684332808704f6 0x7aa017c11d04c6) (w 0xc12340318006 0xd600181e68067 0x27201bc0030159 0xc0ea40418006))) (q (q (w 0x12e00182b2808f 0x74a026c00303a1 0xc12140538006 0x1ce00181b480cb) (w 0x62203ac0030339 0xc17040798006 0x1f600182f880f7 0xc4203fc003060d)) (q (w 0xc19340818006 0x21e0018276810b 0x112044c0030131 0xc14640458006) (w 0x23600181da8117 0x7a047c003069d 0xc0fb401f8006 0x25600182348123))))))) (q (q (q (q (q (q (w 0x1ba04bc00302b9 0xc035406f8006 0x26600180a880d7 0x17204dc0030491) (w 0xc049405d8006 0x76001801c8127 0x4ea04ec0030349 0xc01d409f8006)) (q (w 0x28600181368077 0x1a2051c003024d 0xc03040698006 0xe001803c80c3) (w 0xf603f80f50555 0x46429b86290a49 0xf62a0803d0a72 0xbb4206810f025d))) (q (q (w 0x954032846d01f6 0xabc0018091003e 0x11140ee800907f2 0x1fc01e862b0702) (w 0x14f428a831b0132 0x14da001c53b0a7e 0x1b42a04009802a 0x14e429e853b0012)) (q (w 0x14ea001c53f0006 0xe29e80030202 0x9c02486790069 0x1c15480570052) (w 0xc94131851500b6 0x14da003c5370006 0xc003853f005e 0x17424840078a72)))) (q (q (q (w 0x15ac0c0808b0d2a 0x1abc041844d0bda 0x2404586628013 0x20c22685ed0302) (w 0x560c885148013 0x7e01d86990039 0x41c166811f05f5 0x199400f83a3003a)) (q (w 0x1c00180150076 0xe29e85390a7e 0x14c0b881470f2d 0xc4042809d0016) (w 0x26c050809f011a 0x1e0258037002e 0xe0200ac48500f5 0x21400a832f0dca))) (q (q (w 0x15435d83470352 0x1f4039808d0b62 0x5e0398076802b 0x23c005809f0069) (w 0x24c28a401d811a 0x5401f85e4803f 0x23403e80550016 0x14ec001854100e6)) (q (w 0x5600385248017 0x44c1dc839909d1 0x2c29d801506e2 0x2e29f8003003e) (w 0x56027814f0bc9 0xa013c1490165 0x22c2b34029803e 0xda400980090302))))) (q (q (q (q (w 0x2040e04009889a 0x15040df84850b82 0x9d409281050012 0x2c01480030126) (w 0x2e04b85368013 0x14f429f80030012 0x68c3c180868007 0x51402c816b02c6)) (q (w 0x2600b8485037e 0xc19d80c504b1 0x160018541000a 0x1400186db0a71) (w 0x140388002800b 0x254004812c800b 0xa4404980030742 0x6fc2a08073090a))) (q (q (w 0xc0498019000e 0x16408b4009800a 0x7403a86210dfe 0x1c2898371002a) (w 0x2400180d10126 0x25c0304013800a 0xdc4310401584ea 0x1c04b85290226)) (q (w 0xc0028013002a 0x8400140078012 0x3440054007800e 0x140018007003e) (w 0x6f42c340038a7e 0x160c584830612 0x38c20e82d30475 0x66413e85f103f2)))) (q (q (q (w 0x98c00183b30cd6 0x11340e6859505d6 0x260168002800f 0x222005c05f0591) (w 0xc24154802700c6 0x150400480030906 0x19c00140138a7a 0x8fc117824c802b)) (q (w 0x156c13a80030146 0x14540098009002a 0x2400a80228013 0x5601981608027) (w 0x5435e82dd0579 0x9422d8489037e 0x146c01181f10006 0x18200bc0130012))) (q (q (w 0x4c28d80170072 0x1502004c0090006 0x2c2a04005800a 0xc00283ad0756) (w 0x1dcc110837a800b 0x1c13c80110582 0xc1d985930ad6 0x14422682630012)) (q (w 0x54a002c003000a 0xaa406386370872 0x14001853703fa 0x1e0288002800b) (w 0x14e424481bf0055 0x1c19280030612 0xb22002c53d000a 0x6ac0c94007854e)))))) (q (q (q (w 0xec075827d0086 0x80412d8205016e 0x260268447029a 0xc2436f806f000d) (w 0x429d800300d6 0x55420540078006 0xd2409083f9072e 0x104022800d00f2)) (q (w 0x12c184800f008e 0x400c851d08b6 0x1e0028003000e 0x143db80cd0a6d) (w 0x2c1a885408017 0x24005c0050a72 0x6c2a0400984ea 0xa22006c33b0766))) (q (w 0x164c12d83fb00ea 0x6fc00a82d907ea 0x116c001800b0912 0x122422380688017) (w 0x24001800b0a72 0x24006853b0096 0x1c00280030002 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2670501 : (runProg 5 (evenMask 217) (s2670501,get4 s2670501 0) p2670501).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  intro h15 h28 h44 h52 h58 h59 h60 h63 h64 h79 h92 h100 h108 h114
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
  have u127 := (R u63 Z3211 63)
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
  have u50 := (R (R (R Z3973 u15 15) u79 79) u114 114)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u51 := (R u60 (R u52 (R u50 Z2649 50) 52) 60)
  have u56 := (R u60 (R u52 (R u50 Z2658 50) 52) 60)
  have u20 := (R u60 (R u52 (R u50 Z2662 50) 52) 60)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u185 := (R Z3833 u205 205)
  have u84 := (R (R (R Z3963 u15 15) u20 20) u79 79)
  have u115 := (R (R (R Z3974 u15 15) u51 51) u79 79)
  have u120 := (R (R (R Z3977 u15 15) u56 56) u79 79)
  have good : Claims4 f s2670501 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z1389 u92 92),(R u120 Z2889 120),(R u1 Z3 1)⟩,⟨Z471,Z1635,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),Z471⟩,⟨(R (R Z666 u69 69) u79 79),(R u120 Z2045 120),Z3823,(R (R Z666 u69 69) u79 79)⟩,⟨(R u21 Z1085 21),Z2361,(R u21 Z1085 21),(R u21 Z1085 21)⟩⟩,⟨⟨(R u65 Z65 65),Z1504,(R u121 Z2930 121),(R u65 Z65 65)⟩,⟨Z497,Z1765,Z3359,Z497⟩,⟨(R Z799 u15 15),(R u121 Z2102 121),Z3931,(R Z799 u15 15)⟩,⟨(R u85 Z1157 85),(R u63 Z2388 63),(R u85 Z1157 85),(R u85 Z1157 85)⟩⟩,⟨⟨(R u65 Z130 65),Z1532,(R u121 Z2979 121),(R u65 Z130 65)⟩,⟨Z522,(R u37 Z1879 37),Z3522,Z522⟩,⟨Z953,(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R Z3979 u15 15) u79 79),Z953⟩,⟨(R u120 (R u84 Z1227 84) 120),Z2471,(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩⟩,⟨⟨Z372,Z1558,(R (R (R Z3180 u58 58) u64 64) u190 190),Z372⟩,⟨Z565,(R u37 Z1959 37),Z3665,Z565⟩,⟨(R (R (R u84 Z1039 84) u92 92) u116 116),Z2333,Z4124,(R (R (R u84 Z1039 84) u92 92) u116 116)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R u115 Z2643 115) u116 116),(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1393,(R u120 (R Z2907 u116 116) 120),(R u65 Z21 65)⟩,⟨Z475,(R Z1654 u92 92),(R u120 Z3310 120),Z475⟩,⟨Z687,(R u120 (R u100 Z2054 100) 120),Z3866,Z687⟩,⟨(R u85 Z1107 85),Z2367,(R u85 Z1107 85),(R u85 Z1107 85)⟩⟩,⟨⟨(R u65 Z71 65),Z1512,(R u121 Z2934 121),(R u65 Z71 65)⟩,⟨Z501,(R u115 (R u100 Z1799 100) 115),Z3417,Z501⟩,⟨Z819,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3945,Z819⟩,⟨(R u85 Z1170 85),(R Z2404 u15 15),(R u85 Z1170 85),(R u85 Z1170 85)⟩⟩,⟨⟨Z172,Z1538,(R u121 Z3041 121),Z172⟩,⟨(R Z534 u15 15),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3550,(R Z534 u15 15)⟩,⟨(R u115 (R u84 Z969 84) 115),(R Z2219 u108 108),Z4050,(R u115 (R u84 Z969 84) 115)⟩,⟨(R u57 Z1245 57),Z2485,(R u57 Z1245 57),(R u57 Z1245 57)⟩⟩,⟨⟨(R u1 Z414 1),(R u63 Z1571 63),Z3194,(R u1 Z414 1)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u37 Z1970 37),Z3689,(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2341,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R Z1336 u92 92),(R u50 Z2770 50),(R Z1336 u92 92),(R Z1336 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u21 Z1461 21),(R u120 (R Z2911 u116 116) 120),(R u1 Z39 1)⟩,⟨Z481,(R Z1658 u92 92),Z3321,Z481⟩,⟨Z789,(R u57 Z2070 57),Z3909,Z789⟩,⟨(R u21 Z1130 21),Z2372,(R u21 Z1130 21),(R u21 Z1130 21)⟩⟩,⟨⟨(R u1 Z101 1),Z1518,(R u121 Z2938 121),(R u1 Z101 1)⟩,⟨Z507,(R u115 Z1811 115),Z3449,Z507⟩,⟨Z883,(R Z2164 u108 108),Z3952,Z883⟩,⟨(R u120 (R u84 Z1215 84) 120),(R (R Z2434 u79 79) u127 127),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩⟩,⟨⟨Z178,Z1542,(R u57 Z3112 57),Z178⟩,⟨Z546,(R u37 Z1910 37),Z3608,Z546⟩,⟨(R u115 Z980 115),(R u37 Z2278 37),Z4063,(R u115 Z980 115)⟩,⟨(R u121 Z1265 121),(R u52 (R u50 Z2544 50) 52),(R u121 Z1265 121),(R u121 Z1265 121)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z1603 u79 79) u127 127),Z3206,(R u65 Z434 65)⟩,⟨Z596,(R u101 Z1998 101),Z3742,Z596⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2345,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨Z1341,(R u120 Z2795 120),Z1341,Z1341⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u85 Z1487 85),(R u57 Z2926 57),(R u1 Z45 1)⟩,⟨Z489,(R u100 Z1749 100),Z3327,Z489⟩,⟨Z793,(R Z2086 u33 33),Z3924,Z793⟩,⟨(R u21 Z1142 21),Z2382,(R u21 Z1142 21),(R u21 Z1142 21)⟩⟩,⟨⟨(R u65 Z116 65),Z1525,(R u121 Z2942 121),(R u65 Z116 65)⟩,⟨Z515,(R (R u100 Z1867 100) u116 116),Z3505,Z515⟩,⟨(R u84 Z921 84),(R Z2169 u108 108),(R (R Z3966 u15 15) u79 79),(R u84 Z921 84)⟩,⟨(R u120 (R u84 Z1221 84) 120),(R (R (R Z2458 u44 44) u64 64) u176 176),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),Z1546,(R u121 Z3138 121),(R u100 (R u84 Z186 84) 100)⟩,⟨Z558,(R u101 Z1934 101),Z3649,Z558⟩,⟨(R u84 Z1027 84),(R u101 Z2313 101),Z4077,(R u84 Z1027 84)⟩,⟨(R u121 Z1277 121),(R u50 Z2560 50),(R u121 Z1277 121),(R u121 Z1277 121)⟩⟩,⟨⟨Z462,(R (R (R Z1628 u28 28) u64 64) u160 160),Z3210,Z462⟩,⟨(R (R Z616 u92 92) u108 108),(R (R Z2032 u36 36) u56 56),Z3752,(R (R Z616 u92 92) u108 108)⟩,⟨(R u21 Z1080 21),Z2353,(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨(R (R (R Z1366 u28 28) u59 59) u155 155),(R u120 (R u115 Z2838 115) 120),(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z1366 u28 28) u59 59) u155 155)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z1390 u92 92),(R u120 Z2895 120),(R u1 Z9 1)⟩,⟨Z472,Z1640,(R u120 Z3304 120),Z472⟩,⟨(R (R Z668 u69 69) u79 79),(R u100 Z2048 100),Z3824,(R (R Z668 u69 69) u79 79)⟩,⟨(R u85 Z1103 85),Z2362,(R u85 Z1103 85),(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z67 65),Z1506,(R u121 Z2931 121),(R u65 Z67 65)⟩,⟨Z498,(R (R (R Z1788 u33 33) u36 36) u51 51),Z3380,Z498⟩,⟨(R Z801 u15 15),(R u121 Z2106 121),Z3938,(R Z801 u15 15)⟩,⟨(R u85 Z1166 85),(R u63 Z2390 63),(R u85 Z1166 85),(R u85 Z1166 85)⟩⟩,⟨⟨Z141,Z1533,(R u121 Z2982 121),Z141⟩,⟨Z528,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3524,Z528⟩,⟨(R (R (R Z959 u17 17) u20 20) u51 51),(R (R (R Z2195 u44 44) u59 59) u171 171),Z4034,(R (R (R Z959 u17 17) u20 20) u51 51)⟩,⟨Z1235,(R Z2482 u108 108),Z1235,Z1235⟩⟩,⟨⟨(R Z376 u136 136),(R u63 Z1560 63),(R (R (R Z3181 u58 58) u64 64) u190 190),(R Z376 u136 136)⟩,⟨Z566,(R u37 Z1960 37),Z3666,Z566⟩,⟨(R (R (R u84 Z1040 84) u92 92) u116 116),Z2335,Z4131,(R (R (R u84 Z1040 84) u92 92) u116 116)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R u115 Z2644 115) u116 116),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u21 Z1449 21),(R u120 (R Z2908 u116 116) 120),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z476,(R Z1655 u92 92),Z3317,Z476⟩,⟨Z718,(R u120 (R u100 Z2056 100) 120),Z3868,Z718⟩,⟨(R u85 Z1109 85),Z2368,(R u85 Z1109 85),(R u85 Z1109 85)⟩⟩,⟨⟨(R u1 Z90 1),Z1513,(R u121 Z2935 121),(R u1 Z90 1)⟩,⟨Z502,(R u100 Z1800 100),Z3424,Z502⟩,⟨Z822,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3946,Z822⟩,⟨Z1182,Z2409,Z1182,Z1182⟩⟩,⟨⟨(R u84 Z175 84),Z1539,Z3105,(R u84 Z175 84)⟩,⟨(R Z538 u15 15),(R u37 Z1906 37),Z3560,(R Z538 u15 15)⟩,⟨(R u84 Z970 84),(R Z2220 u108 108),Z4054,(R u84 Z970 84)⟩,⟨(R u57 Z1248 57),(R Z2486 u108 108),(R u57 Z1248 57),(R u57 Z1248 57)⟩⟩,⟨⟨(R u1 Z420 1),(R Z1574 u15 15),Z3200,(R u1 Z420 1)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u37 Z1972 37),Z3690,(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨(R u85 Z1060 85),Z2342,(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨(R Z1337 u92 92),(R u50 Z2771 50),(R Z1337 u92 92),(R Z1337 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z1470 u157 157),(R u57 Z2923 57),(R u1 Z40 1)⟩,⟨Z484,Z1712,Z3322,Z484⟩,⟨Z790,(R u57 Z2074 57),Z3918,Z790⟩,⟨(R u21 Z1131 21),Z2373,(R u21 Z1131 21),(R u21 Z1131 21)⟩⟩,⟨⟨(R u1 Z102 1),Z1519,(R u121 Z2939 121),(R u1 Z102 1)⟩,⟨Z508,(R u100 Z1851 100),Z3475,Z508⟩,⟨(R u50 Z901 50),(R Z2165 u108 108),Z3959,(R u50 Z901 50)⟩,⟨(R u120 Z1217 120),Z2435,(R u120 Z1217 120),(R u120 Z1217 120)⟩⟩,⟨⟨(R u84 Z181 84),Z1543,(R u63 (R u57 Z3117 57) 63),(R u84 Z181 84)⟩,⟨Z547,(R u37 Z1911 37),Z3612,Z547⟩,⟨(R u115 Z982 115),(R u37 Z2281 37),Z4068,(R u115 Z982 115)⟩,⟨(R u121 Z1268 121),(R u50 Z2551 50),(R u121 Z1268 121),(R u121 Z1268 121)⟩⟩,⟨⟨Z455,(R (R Z1605 u79 79) u127 127),Z3207,Z455⟩,⟨(R Z613 u108 108),Z2011,Z3746,(R Z613 u108 108)⟩,⟨Z1076,Z2346,Z1076,Z1076⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R Z2804 u114 114) u117 117),(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z1363 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1496,(R u57 Z2927 57),(R u65 Z62 65)⟩,⟨Z491,(R u100 Z1751 100),Z3328,Z491⟩,⟨Z794,(R u121 Z2093 121),Z3925,Z794⟩,⟨(R u21 Z1144 21),Z2383,(R u21 Z1144 21),(R u21 Z1144 21)⟩⟩,⟨⟨(R u65 Z117 65),Z1527,(R u121 Z2943 121),(R u65 Z117 65)⟩,⟨Z516,(R (R (R u100 Z1868 100) u108 108) u116 116),Z3517,Z516⟩,⟨(R u84 Z923 84),Z2170,(R (R Z3970 u15 15) u79 79),(R u84 Z923 84)⟩,⟨(R u120 Z1223 120),(R (R (R Z2460 u44 44) u64 64) u176 176),(R u120 Z1223 120),(R u120 Z1223 120)⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),Z1553,Z3158,(R u100 (R u84 Z187 84) 100)⟩,⟨(R Z559 u79 79),(R u101 Z1936 101),Z3651,(R Z559 u79 79)⟩,⟨(R (R u84 Z1036 84) u92 92),Z2329,Z4114,(R (R u84 Z1036 84) u92 92)⟩,⟨Z1288,(R (R (R u50 Z2566 50) u58 58) u178 178),Z1288,Z1288⟩⟩,⟨⟨Z463,(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191),Z463⟩,⟨(R (R Z617 u92 92) u108 108),(R (R Z2034 u36 36) u56 56),Z3756,(R (R Z617 u92 92) u108 108)⟩,⟨(R u21 Z1081 21),Z2354,(R u21 Z1081 21),(R u21 Z1081 21)⟩,⟨Z1379,(R u120 (R u115 Z2839 115) 120),Z1379,Z1379⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R Z1391 u92 92),(R u120 Z2905 120),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z473,Z1646,(R u120 Z3305 120),Z473⟩,⟨Z671,(R u120 (R u100 Z2049 100) 120),Z3825,Z671⟩,⟨(R u85 Z1104 85),Z2365,(R u85 Z1104 85),(R u85 Z1104 85)⟩⟩,⟨⟨(R u65 Z69 65),Z1507,(R u121 Z2932 121),(R u65 Z69 65)⟩,⟨Z499,(R u100 Z1796 100),Z3412,Z499⟩,⟨Z815,Z2117,(R (R Z3940 u15 15) u79 79),Z815⟩,⟨(R u85 Z1168 85),(R u63 Z2394 63),(R u85 Z1168 85),(R u85 Z1168 85)⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),Z1536,(R u121 (R u115 Z3039 115) 121),(R (R Z164 u20 20) u36 36)⟩,⟨Z532,(R u101 Z1889 101),Z3525,Z532⟩,⟨(R u84 Z967 84),(R Z2217 u108 108),Z4035,(R u84 Z967 84)⟩,⟨(R u57 Z1239 57),(R Z2483 u108 108),(R u57 Z1239 57),(R u57 Z1239 57)⟩⟩,⟨⟨Z400,(R u63 Z1562 63),(R (R Z3182 u64 64) u190 190),Z400⟩,⟨Z567,(R u37 Z1961 37),Z3668,Z567⟩,⟨(R (R (R u84 Z1041 84) u92 92) u116 116),Z2339,Z4139,(R (R (R u84 Z1041 84) u92 92) u116 116)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R u115 Z2645 115) u116 116),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u21 Z1452 21),(R u120 Z2909 120),(R u1 Z37 1)⟩,⟨Z479,Z1656,Z3318,Z479⟩,⟨Z777,Z2064,Z3895,Z777⟩,⟨(R u85 Z1111 85),Z2369,(R u85 Z1111 85),(R u85 Z1111 85)⟩⟩,⟨⟨(R u1 Z91 1),Z1515,(R u121 Z2936 121),(R u1 Z91 1)⟩,⟨Z504,(R u115 (R u100 Z1801 100) 115),Z3427,Z504⟩,⟨(R Z825 u79 79),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3950,(R Z825 u79 79)⟩,⟨(R (R Z1205 u20 20) u56 56),Z2413,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩⟩,⟨⟨(R u100 Z176 100),Z1540,(R u63 (R u57 Z3106 57) 63),(R u100 Z176 100)⟩,⟨Z541,(R u37 Z1907 37),Z3598,Z541⟩,⟨(R u115 (R u84 Z971 84) 115),(R Z2221 u108 108),Z4055,(R u115 (R u84 Z971 84) 115)⟩,⟨(R u57 Z1251 57),(R Z2487 u108 108),(R u57 Z1251 57),(R u57 Z1251 57)⟩⟩,⟨⟨(R u1 Z421 1),Z1580,Z3204,(R u1 Z421 1)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u101 Z1986 101),Z3701,(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨(R u85 Z1062 85),Z2343,(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨(R Z1338 u92 92),(R u120 Z2793 120),(R Z1338 u92 92),(R Z1338 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 Z1475 85),(R u57 Z2924 57),(R u1 Z43 1)⟩,⟨Z486,(R u50 Z1729 50),Z3323,Z486⟩,⟨Z791,(R u57 Z2076 57),(R (R Z3919 u15 15) u79 79),Z791⟩,⟨(R u21 Z1133 21),Z2374,(R u21 Z1133 21),(R u21 Z1133 21)⟩⟩,⟨⟨(R u1 Z103 1),Z1521,(R u121 Z2940 121),(R u1 Z103 1)⟩,⟨Z511,(R (R (R u100 Z1865 100) u108 108) u116 116),Z3500,Z511⟩,⟨(R u50 Z903 50),(R Z2166 u108 108),(R (R Z3964 u15 15) u79 79),(R u50 Z903 50)⟩,⟨(R u120 Z1218 120),Z2439,(R u120 Z1218 120),(R u120 Z1218 120)⟩⟩,⟨⟨(R u100 (R u84 Z183 84) 100),Z1544,(R u63 (R u57 Z3118 57) 63),(R u100 (R u84 Z183 84) 100)⟩,⟨Z548,(R u37 Z1913 37),Z3613,Z548⟩,⟨(R u84 Z1016 84),(R u37 Z2287 37),Z4069,(R u84 Z1016 84)⟩,⟨(R u121 Z1271 121),(R u52 (R u50 Z2553 50) 52),(R u121 Z1271 121),(R u121 Z1271 121)⟩⟩,⟨⟨Z459,Z1606,Z3208,Z459⟩,⟨(R (R Z614 u92 92) u108 108),Z2020,Z3747,(R (R Z614 u92 92) u108 108)⟩,⟨(R u21 Z1077 21),Z2348,(R u21 Z1077 21),(R u21 Z1077 21)⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),Z2806,(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1500,(R u57 Z2928 57),(R u65 Z63 65)⟩,⟨Z495,(R u100 Z1753 100),Z3352,Z495⟩,⟨Z796,(R u121 Z2096 121),Z3929,Z796⟩,⟨(R u21 Z1145 21),(R u63 Z2385 63),(R u21 Z1145 21),(R u21 Z1145 21)⟩⟩,⟨⟨(R u65 Z118 65),Z1529,(R u121 Z2944 121),(R u65 Z118 65)⟩,⟨Z520,(R (R (R u100 Z1869 100) u108 108) u116 116),Z3519,Z520⟩,⟨(R (R Z934 u81 81) u114 114),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R Z3971 u15 15) u79 79),(R (R Z934 u81 81) u114 114)⟩,⟨(R u120 Z1224 120),(R (R (R Z2461 u44 44) u64 64) u176 176),(R u120 Z1224 120),(R u120 Z1224 120)⟩⟩,⟨⟨(R Z272 u5 5),Z1554,Z3178,(R Z272 u5 5)⟩,⟨(R Z560 u79 79),(R u101 Z1937 101),Z3661,(R Z560 u79 79)⟩,⟨(R (R (R u84 Z1037 84) u92 92) u116 116),Z2330,Z4115,(R (R (R u84 Z1037 84) u92 92) u116 116)⟩,⟨Z1305,(R (R u115 Z2641 115) u116 116),Z1305,Z1305⟩⟩,⟨⟨Z465,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191),Z465⟩,⟨(R (R Z640 u5 5) u15 15),(R u100 Z2042 100),Z3820,(R (R Z640 u5 5) u15 15)⟩,⟨(R u21 Z1083 21),Z2356,(R u21 Z1083 21),(R u21 Z1083 21)⟩,⟨Z1384,(R u120 Z2842 120),Z1384,Z1384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1392 u92 92),(R u120 (R Z2906 u116 116) 120),(R u65 Z19 65)⟩,⟨Z474,(R Z1653 u92 92),Z3306,Z474⟩,⟨Z683,(R u120 Z2051 120),Z3854,Z683⟩,⟨(R u85 Z1106 85),Z2366,(R u85 Z1106 85),(R u85 Z1106 85)⟩⟩,⟨⟨(R u65 Z70 65),Z1511,(R u121 Z2933 121),(R u65 Z70 65)⟩,⟨Z500,(R u115 (R u100 Z1797 100) 115),Z3415,Z500⟩,⟨Z816,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3944,Z816⟩,⟨(R u85 Z1169 85),(R u63 Z2399 63),(R u85 Z1169 85),(R u85 Z1169 85)⟩⟩,⟨⟨(R (R Z165 u20 20) u36 36),Z1537,(R u121 (R u115 Z3040 115) 121),(R (R Z165 u20 20) u36 36)⟩,⟨(R Z533 u15 15),(R u101 Z1891 101),Z3545,(R Z533 u15 15)⟩,⟨(R u84 Z968 84),(R Z2218 u108 108),Z4041,(R u84 Z968 84)⟩,⟨(R u57 Z1242 57),(R Z2484 u108 108),(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩,⟨⟨(R u1 Z408 1),(R u63 Z1566 63),Z3192,(R u1 Z408 1)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u37 Z1969 37),Z3670,(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨(R u21 Z1050 21),Z2340,(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨(R Z1335 u92 92),(R u115 Z2646 115),(R Z1335 u92 92),(R Z1335 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u21 Z1458 21),(R u120 (R Z2910 u116 116) 120),(R u1 Z38 1)⟩,⟨Z480,(R Z1657 u92 92),Z3319,Z480⟩,⟨Z788,(R u57 Z2067 57),(R (R Z3897 u15 15) u79 79),Z788⟩,⟨Z1128,Z2371,Z1128,Z1128⟩⟩,⟨⟨(R u1 Z92 1),Z1516,(R u121 Z2937 121),(R u1 Z92 1)⟩,⟨Z505,(R u115 Z1808 115),Z3445,Z505⟩,⟨(R Z827 u79 79),Z2161,Z3951,(R Z827 u79 79)⟩,⟨(R u84 Z1213 84),(R (R Z2432 u79 79) u127 127),(R u84 Z1213 84),(R u84 Z1213 84)⟩⟩,⟨⟨(R u100 (R u84 Z177 84) 100),Z1541,(R u57 Z3111 57),(R u100 (R u84 Z177 84) 100)⟩,⟨Z542,(R u37 Z1908 37),Z3602,Z542⟩,⟨(R u115 (R u84 Z972 84) 115),Z2222,Z4056,(R u115 (R u84 Z972 84) 115)⟩,⟨(R Z1256 u17 17),Z2488,(R Z1256 u17 17),(R Z1256 u17 17)⟩⟩,⟨⟨(R Z429 u137 137),Z1584,Z3205,(R Z429 u137 137)⟩,⟨Z592,(R u101 Z1995 101),Z3703,Z592⟩,⟨(R u85 Z1066 85),Z2344,(R u85 Z1066 85),(R u85 Z1066 85)⟩,⟨(R Z1340 u92 92),(R u120 Z2794 120),(R Z1340 u92 92),(R Z1340 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u85 Z1478 85),(R u57 Z2925 57),(R u1 Z44 1)⟩,⟨Z488,(R u50 Z1732 50),Z3325,Z488⟩,⟨Z792,(R u57 Z2080 57),Z3923,Z792⟩,⟨(R u21 Z1140 21),Z2375,(R u21 Z1140 21),(R u21 Z1140 21)⟩⟩,⟨⟨(R u1 Z104 1),Z1524,(R u121 Z2941 121),(R u1 Z104 1)⟩,⟨Z512,(R (R u100 Z1866 100) u108 108),Z3501,Z512⟩,⟨(R u84 Z920 84),(R Z2167 u108 108),(R (R Z3965 u15 15) u79 79),(R u84 Z920 84)⟩,⟨(R u84 Z1219 84),(R (R (R Z2456 u44 44) u64 64) u176 176),(R u84 Z1219 84),(R u84 Z1219 84)⟩⟩,⟨⟨(R u100 Z185 100),Z1545,(R u121 Z3137 121),(R u100 Z185 100)⟩,⟨Z554,(R u101 Z1932 101),Z3645,Z554⟩,⟨(R u84 Z1018 84),(R u101 Z2304 101),Z4070,(R u84 Z1018 84)⟩,⟨(R u121 Z1274 121),(R u52 (R u50 Z2557 50) 52),(R u121 Z1274 121),(R u121 Z1274 121)⟩⟩,⟨⟨Z460,Z1609,Z3209,Z460⟩,⟨(R (R Z615 u92 92) u108 108),Z2026,Z3749,(R (R Z615 u92 92) u108 108)⟩,⟨(R u21 Z1078 21),Z2351,(R u21 Z1078 21),(R u21 Z1078 21)⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z2829 u51 51) u53 53) u56 56),(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z1365 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1501,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u65 Z64 65)⟩,⟨Z496,(R (R Z1763 u97 97) u114 114),Z3353,Z496⟩,⟨Z797,(R u121 Z2100 121),Z3930,Z797⟩,⟨(R u85 Z1156 85),Z2387,(R u85 Z1156 85),(R u85 Z1156 85)⟩⟩,⟨⟨(R u65 Z128 65),Z1530,(R u121 Z2978 121),(R u65 Z128 65)⟩,⟨Z521,(R (R (R u100 Z1870 100) u108 108) u116 116),Z3521,Z521⟩,⟨Z936,(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R Z3972 u15 15) u79 79),Z936⟩,⟨(R u120 (R u84 Z1226 84) 120),Z2465,(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩⟩,⟨⟨Z284,(R u63 Z1557 63),(R (R (R Z3179 u58 58) u64 64) u190 190),Z284⟩,⟨(R Z564 u79 79),(R u101 Z1939 101),Z3663,(R Z564 u79 79)⟩,⟨(R (R u84 Z1038 84) u116 116),Z2332,Z4122,(R (R u84 Z1038 84) u116 116)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R u115 Z2642 115) u116 116),(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z469,(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191),Z469⟩,⟨(R (R Z642 u5 5) u15 15),(R u120 (R u100 Z2043 100) 120),Z3821,(R (R Z642 u5 5) u15 15)⟩,⟨(R u21 Z1084 21),Z2358,(R u21 Z1084 21),(R u21 Z1084 21)⟩,⟨(R Z1388 u92 92),(R u120 Z2887 120),(R Z1388 u92 92),(R Z1388 u92 92)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2670501 ok2670501)
