import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s1968621 : Store4 := (node (node (node (node (node (node (lf 1161947396767268868) (lf 123159664394326) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 1026919682631049348) (lf 1679555) (lf 16980599003)) (node (lf 110512261243017) (lf 1062946280693858444) (lf 1744981) (lf 3350935)) (node (lf 117110136316053) (lf 1499191) (lf 1004422578034032798) (lf 125354526933016)) (node (lf 120409073885339) (lf 1614019) (lf 132506789159081) (lf 11275321384))) (node (node (node (lf 13221568645) (lf 15772450916) (lf 13221568645) (lf 13221568645)) (lf 127005875364007) (lf 13758931085) (lf 1040481)) (node (lf 113809185431687) (lf 16040452263) (lf 1108007568621101254) (lf 3211615)) (node (lf 47830836387863) (lf 106115288719529) (lf 1876069) (lf 125354795368476)) (node (lf 52231030448159) (lf 125908377215173) (lf 139104396091565) (lf 117659958689846))) (node (node (lf 10134560903) (lf 101716705222821) (lf 16040714439) (lf 3293443)) (node (lf 172051) (lf 106114751766697) (lf 977398781112287384) (lf 3178881)) (node (lf 118207768879239) (lf 33539064504349) (lf 60480119693382) (lf 125354929586206)) (node (lf 53328528793625) (lf 118211393167559) (lf 132507192107241) (lf 15772155968))) (node (node (lf 40133852274697) (lf 1433773) (lf 132505178595473) (lf 3227943)) (node (lf 29138736029701) (lf 837769598330101906) (lf 1826911) (lf 15771762704)) (node (lf 13745371906056) (lf 106115691405495) (lf 57731273269289) (lf 1925155)) (node (lf 55528894341157) (lf 468418346611163144) (lf 2023651) (lf 125357748158536)))) (node (node (node (node (lf 1204359) (lf 131955757547606) (lf 1204359) (lf 1204359)) (lf 56628540153895) (lf 1794243) (lf 139105000128748)) (node (lf 42333143965709) (lf 3288719375) (lf 50583239688212) (lf 3227975)) (node (lf 117110136283269) (lf 3691298838) (lf 6510338081) (lf 138548666662936)) (node (lf 120409073868947) (lf 46734412161093) (lf 893035) (lf 116560312827956))) (node (node (node (lf 11074183301) (lf 131956831289446) (lf 11074183301) (lf 11074183301)) (lf 1035923583082487942) (lf 7449747535) (lf 1024065)) (node (lf 113811198828687) (lf 8781505959783715618958) (lf 1108007568553853078) (lf 3178861)) (node (lf 30238650327059) (lf 101716973658265) (lf 57181383196708) (lf 138548935098396)) (node (lf 3468267126628559273998) (lf 8412670172896167502018) (lf 9298226494919463764140) (lf 15772074038))) (node (node (lf 13355835527) (lf 101716705222793) (lf 1712209) (lf 3244303)) (node (lf 12013707411) (lf 132504104607917) (lf 14967070875) (lf 9663963152)) (node (lf 100615985488007) (lf 68723570810909) (lf 9076870068535266394278) (lf 10604232734)) (node (lf 53328528744465) (lf 127007083520135) (lf 132507057856721) (lf 13423370312))) (node (node (lf 92918464454791) (lf 1417261) (lf 123709085556881) (lf 3260715)) (node (lf 46732801187861) (lf 4026966036) (lf 53332689936415) (lf 85772107743256)) (node (lf 119307280490633) (lf 106115691307167) (lf 57731139051561) (lf 98967321215016)) (node (lf 99517413531813) (lf 119310502109321) (lf 1859763) (lf 131954818023496)))) (node (node (node (node (lf 1409359877) (lf 126458870415456) (lf 1409359877) (lf 1409359877)) (lf 88859811084653856798556166) (lf 7315529805) (lf 139105000128748)) (node (lf 112710479126669) (lf 7449468967) (lf 134154915848340) (lf 3244363)) (node (lf 7822230220957683957892) (lf 7010591510958326464662) (lf 123709958062288) (lf 98966515908636)) (node (lf 51129237069837) (lf 55530236715013) (lf 1925347) (lf 126455917625396))) (node (node (node (lf 1105927) (lf 16912449643) (lf 1105927) (lf 1105927)) (lf 26940786663433) (lf 5302181903) (lf 14167666970339222224960)) (node (lf 2951623176328392572936) (lf 35737416572945) (lf 123709622509769) (lf 3309933)) (node (lf 84023517438318590189256710) (lf 1531963) (lf 130307497435301) (lf 98966650126366)) (node (lf 122608365592719) (lf 1630279) (lf 110621361578709332567638062) (lf 13087801408))) (node (node (lf 7305658333200028598407) (lf 8560081976655523119240) (lf 53331750363153) (lf 3277079)) (node (lf 1220629) (lf 132504104607889) (lf 53332555816989) (lf 105562780467216)) (node (lf 6715326495144419672198) (lf 69823350956087) (lf 9076870067985174806694) (lf 12885426211)) (node (lf 319523) (lf 7896134315035445444742) (lf 1085498367919390896) (lf 15302418532))) (node (node (lf 110512261111943) (lf 4094009381) (lf 132505178546321) (lf 3211569)) (node (lf 99516339626131) (lf 99517816152213) (lf 123710025195735) (lf 98966247473176)) (node (lf 7969822186296669536392) (lf 1581121) (lf 132506789404901) (lf 109962437656616)) (node (lf 125906229469349) (lf 8560262138234951729288) (lf 16980549813) (lf 123159530176596)))) (node (node (node (node (lf 4630683653) (lf 138553498501216) (lf 4630683653) (lf 4630683653)) (lf 100616656707719) (lf 7315496973) (lf 8523604031)) (node (lf 1171471) (lf 11879702695) (lf 51682885550102) (lf 3178833)) (node (lf 30238247673875) (lf 9076653869361651826838) (lf 123709958062288) (lf 109961632350236)) (node (lf 10537353356) (lf 11953868503918762827780) (lf 139104396091621) (lf 105565330604086))) (node (node (node (lf 2617434119) (lf 138554572243056) (lf 2617434119) (lf 2617434119)) (lf 468400752277372936) (lf 14966989007) (lf 3227907)) (node (lf 936845489248256136) (lf 132503030849705) (lf 123709622493337) (lf 3285391)) (node (lf 118207768879251) (lf 12819325083) (lf 9003056068993060733092) (lf 109961766567966)) (node (lf 18144022470681) (lf 47833655336967) (lf 131407143362735) (lf 123158187999296))) (node (node (lf 40133852209159) (lf 483373) (lf 123709085573321) (lf 3178789)) (node (lf 29139004465171) (lf 12148170899) (lf 53332555767837) (lf 117657408552976)) (node (lf 18143619768341) (lf 69823216672815) (lf 57731273498665) (lf 14362001443)) (node (lf 55528357437477) (lf 44535120453701) (lf 2056437) (lf 1597566))) (node (node (lf 92919001325701) (lf 15906250925) (lf 745557) (lf 3277117)) (node (lf 99516339658901) (lf 1098979476296319140) (lf 123710025097375) (lf 109961363914776)) (node (lf 87421711769747) (lf 12953567416) (lf 132506789404841) (lf 125355600674856)) (node (lf 810742502202318980) (lf 745549) (lf 16577781975) (lf 15772319828))))) (node (node (node (node (node (lf 1106053) (lf 125358687682646) (lf 1106053) (lf 1106053)) (lf 1368103) (lf 1794253) (lf 16980598971)) (node (lf 7379454317793297612932) (lf 1433647) (lf 6241820741) (lf 3227973)) (node (lf 99516339626117) (lf 34638307581975) (lf 1843297) (lf 126454038577176)) (node (lf 102815008776339) (lf 1630403) (lf 1080992019110461608) (lf 105565196386356))) (node (node (node (lf 10000375941) (lf 131956697071716) (lf 10000375941) (lf 10000375941)) (lf 127005338427527) (lf 15906480269) (lf 1040449)) (node (lf 96217938927759) (lf 12819226767) (lf 999917878962077846) (lf 3277151)) (node (lf 30238247673863) (lf 106115288719513) (lf 59930162274341) (lf 126454307012636)) (node (lf 52228882882575) (lf 117111478853765) (lf 139104127590605) (lf 123157516910646))) (node (node (lf 11208302727) (lf 97318121808009) (lf 13893165199) (lf 3326211)) (node (lf 188435) (lf 97318390276241) (lf 1008925627905540248) (lf 83572547584016)) (node (lf 118209782161559) (lf 68723570860085) (lf 60480119693350) (lf 126454441230366)) (node (lf 18143888220177) (lf 127007486189767) (lf 132507192107217) (lf 131954281152576))) (node (node (lf 40134926016521) (lf 1532077) (lf 123709085556937) (lf 3309863)) (node (lf 46730922074117) (lf 1482805) (lf 53332690034719) (lf 131951059927056)) (node (lf 17593863946248) (lf 106115691405471) (lf 7584161893) (lf 16107044899)) (node (lf 55528894275589) (lf 468418346611146760) (lf 2023603) (lf 126457259802696)))) (node (node (node (node (lf 1597575) (lf 138552827412566) (lf 1597575) (lf 1597575)) (lf 56628540203047) (lf 1053962173398220994) (lf 139105000128748)) (node (lf 9887797121271134789636) (lf 7449485359) (lf 119311307415701) (lf 3342663)) (node (lf 6641530511650192507012) (lf 34088551759894) (lf 6510321697) (lf 10201579544)) (node (lf 837756402579759250) (lf 55530505183301) (lf 909419) (lf 117659824472116))) (node (node (node (lf 13221666949) (lf 138553901154406) (lf 13221666949) (lf 13221666949)) (lf 1384489) (lf 5436465167) (lf 925793)) (node (lf 927837190414786694) (lf 1450033) (lf 123709622509781) (lf 3195245)) (node (lf 30238650327047) (lf 106115288604825) (lf 486445941139210276) (lf 10470015004)) (node (lf 87421577519247) (lf 7822338331541218279556) (lf 1957999) (lf 131953610063926))) (node (node (lf 11208417415) (lf 128105521225897) (lf 53331750412361) (lf 3260687)) (node (lf 10403111059) (lf 132503030833297) (lf 137453853434010) (lf 92368640737296)) (node (lf 118208171532423) (lf 95509714830349899919622172) (lf 8781695141208057757862) (lf 11274616867)) (node (lf 53330676293657) (lf 127008023109831) (lf 132507057660081) (lf 14228676692))) (node (node (lf 110510650499207) (lf 3288703013) (lf 132505178579089) (lf 3309867)) (node (lf 83418980840616371454885892) (lf 3557064724) (lf 69825498701855) (lf 86871619387416)) (node (lf 828746454143238280) (lf 105015911309471) (lf 7584161865) (lf 100066832859176)) (node (lf 95119098552453) (lf 8560262142083443769540) (lf 1126035163149254834) (lf 138551887888456)))) (node (node (node (node (lf 2483101701) (lf 15033262176) (lf 2483101701) (lf 2483101701)) (lf 88859811120685952352403462) (lf 6241755205) (lf 16980541676)) (node (lf 918828891648401540) (lf 4228243471) (lf 1098997070629994644) (lf 3260747)) (node (lf 7822230220957885309060) (lf 9076653869361651925158) (lf 123709958062288) (lf 100066027552796)) (node (lf 51129237020685) (lf 55531042086981) (lf 2056427) (lf 131953475846196))) (node (node (node (lf 1543577607) (lf 16913358972) (lf 1543577607) (lf 1543577607)) (lf 26940786647049) (lf 7449862223) (lf 3162371)) (node (lf 792713258540826760) (lf 62126769446953) (lf 123709622509721) (lf 3342701)) (node (lf 84023517546408279781031942) (lf 4228358203) (lf 9003074085041039229124) (lf 100066161770526)) (node (lf 999903581552459926) (lf 47834058006599) (lf 132507192058063) (lf 109964048269376))) (node (node (lf 1122313) (lf 8560118005452542083208) (lf 62127843385361) (lf 3244315)) (node (lf 15944596496403) (lf 8855234388183685070992) (lf 51133398294557) (lf 13087408144)) (node (lf 7895918115861830975622) (lf 34638576148511) (lf 1908841) (lf 1597475)) (node (lf 1351717) (lf 8486430125394151096454) (lf 1085498367650955440) (lf 15436636262))) (node (node (lf 84122371432581) (lf 7315234853) (lf 132506252353681) (lf 3244337)) (node (lf 117108525670547) (lf 101716973625493) (lf 123710025195679) (lf 100065759117336)) (node (lf 972878684850667656) (lf 106115691389105) (lf 128108608659657) (lf 116559507521576)) (node (lf 125905424130181) (lf 8560262142083443769480) (lf 16443547861) (lf 125358553464916)))) (node (node (node (node (lf 4630814725) (lf 15033417824) (lf 4630814725) (lf 4630814725)) (lf 127005875314855) (lf 14027432133) (lf 69826371108926)) (node (lf 9961593105864873598982) (lf 12819243183) (lf 122610110881991) (lf 3244369)) (node (lf 47830433718291) (lf 9076653868811560468630) (lf 15101264080) (lf 116558702215196)) (node (lf 86321998758028) (lf 11953940565911115702276) (lf 132507057823949) (lf 13087719478))) (node (node (node (lf 4764917767) (lf 16107159664) (lf 4764917767) (lf 4764917767)) (lf 468400752277356552) (lf 16040730831) (lf 3252619)) (node (lf 936845489248239752) (lf 106114751783057) (lf 119311307448473) (lf 3252619)) (node (lf 87421443301511) (lf 16845889723) (lf 9003074083391570215076) (lf 116558836432926)) (node (lf 18144022470673) (lf 56630687948871) (lf 1080995317913600174) (lf 125357211287616))) (node (node (lf 22541666164741) (lf 385059) (lf 132505178595529) (lf 3227941)) (node (lf 15944596496389) (lf 12550856883) (lf 53332555702301) (lf 123154966773776)) (node (lf 13745439023113) (lf 69823216672799) (lf 7584161895) (lf 15033172003)) (node (lf 29139809902597) (lf 40136939708425) (lf 2007267) (lf 116561655005256))) (node (node (lf 110511187370117) (lf 11611185293) (lf 696339) (lf 3326269)) (node (lf 117108525703317) (lf 1098979476296319124) (lf 122610245099679) (lf 116558433779736)) (node (lf 102815008792731) (lf 12953567408) (lf 128108608430249) (lf 126455112319016)) (node (lf 1026919682631073957) (lf 745551) (lf 16577781943) (lf 131955623329876))))) (node (node (node (node (node (lf 1204357) (lf 126458199326806) (lf 1204357) (lf 1204357)) (lf 30239724216359) (lf 1695939) (lf 2072701)) (node (lf 7379454317793767399558) (lf 3288719399) (lf 5704818709) (lf 3342661)) (node (lf 117108525670533) (lf 4161200166) (lf 6510338141) (lf 15771828248)) (node (lf 120407194820755) (lf 1859779) (lf 1049465172316979368) (lf 13087703092))) (node (node (node (lf 11074117765) (lf 138553766936676) (lf 11074117765) (lf 11074117765)) (lf 127005875298439) (lf 1695823) (lf 1024113)) (node (lf 113810124972175) (lf 16040583343) (lf 1108007568621101206) (lf 3318163)) (node (lf 47830433718279) (lf 106115288703145) (lf 59380608049220) (lf 15771861020)) (node (lf 3468132018089646800910) (lf 125908377247941) (lf 139104127590573) (lf 125356540198966))) (node (node (lf 13355786375) (lf 128104984289445) (lf 16040845519) (lf 3350935)) (node (lf 10134659219) (lf 132503030833321) (lf 1008925627771322520) (lf 85771570872336)) (node (lf 118208171532435) (lf 33538661785629) (lf 57181517430822) (lf 131951999451166)) (node (lf 35736342732825) (lf 127008023060679) (lf 132507192107185) (lf 138551351017536))) (node (node (lf 40134926082057) (lf 1532079) (lf 132505178579145) (lf 3162411)) (node (lf 46732801155093) (lf 33538661720085) (lf 69825498701911) (lf 138548129792016)) (node (lf 17593863929864) (lf 106115691372719) (lf 7047258185) (lf 16912449571)) (node (lf 88255274378863047984037892) (lf 119310502125765) (lf 2056419) (lf 13422649416)))) (node (node (node (node (lf 1597587) (lf 14362329174) (lf 1597587) (lf 1597587)) (lf 56628540137479) (lf 1679437) (lf 16980590836)) (node (lf 86321394720901) (lf 4228243495) (lf 134154915848388) (lf 3162443)) (node (lf 7822230220957885309074) (lf 105015777091751) (lf 6510223393) (lf 86871887822876)) (node (lf 981886983952621714) (lf 55531042054213) (lf 1941739) (lf 123157382692916))) (node (node (node (lf 13221798021) (lf 15436071014) (lf 13221798021) (lf 13221798021)) (lf 26940786663461) (lf 6375989319) (lf 925761)) (node (lf 927837191354310790) (lf 26941189333009) (lf 119311441764553) (lf 3244397)) (node (lf 47832447049751) (lf 833265998702641304) (lf 130307766132901) (lf 10603487262)) (node (lf 105014032031895) (lf 8412634141899923931268) (lf 69826438291535) (lf 138550679928886))) (node (node (lf 13355901063) (lf 6789194545579406164104) (lf 44535523123217) (lf 3326223)) (node (lf 12013756563) (lf 132504104607913) (lf 53332555817045) (lf 98965710602256)) (node (lf 118209782210711) (lf 95509714830349899516968988) (lf 9076843046387410583718) (lf 12080021539)) (node (lf 87046201075363972919820304) (lf 127007486173319) (lf 1085498367919587536) (lf 14362894422))) (node (node (lf 92919001325703) (lf 4094042157) (lf 132506252353737) (lf 3326251)) (node (lf 99516071190675) (lf 32988905898004) (lf 69825364418591) (lf 10200834072)) (node (lf 972861642219094152) (lf 105015642808479) (lf 7584161833) (lf 105564391079976)) (node (lf 125905692598437) (lf 7969930299079227113608) (lf 16980549861) (lf 13422805064)))) (node (node (node (node (lf 1409392645) (lf 15772418144) (lf 1409392645) (lf 1409392645)) (lf 100617059377319) (lf 7315497029) (lf 8523735135)) (node (lf 918828892453732493) (lf 7449600047) (lf 134154714382484) (lf 3293515)) (node (lf 1237015) (lf 9076653869361651925142) (lf 15101313240) (lf 105563585773596)) (node (lf 86321998758028) (lf 55530505150469) (lf 1941613) (lf 138550545711156))) (node (node (node (lf 2617319431) (lf 1032299) (lf 2617319431) (lf 2617319431)) (lf 468400752277372964) (lf 6375989263) (lf 3187075)) (node (lf 7674638247921714299016) (lf 91882494649641645491191824) (lf 119311441666201) (lf 3162479)) (node (lf 87421443301523) (lf 4228341787) (lf 9003074085041039229092) (lf 105563719991326)) (node (lf 999903581552459918) (lf 56630151028807) (lf 132507192058031) (lf 116561118134336))) (node (node (lf 22541129293831) (lf 8560118009301034123400) (lf 101553901283135817486237712) (lf 3277083)) (node (lf 29138736029715) (lf 12282405043) (lf 53332555767885) (lf 109960827043856)) (node (lf 7896026205551422750854) (lf 69823216705591) (lf 7047274597) (lf 13422362659)) (node (lf 29140078370853) (lf 8486466157489704943750) (lf 1085497268139327664) (lf 16107724912))) (node (node (lf 92918464454789) (lf 7315365933) (lf 8855378520966094717072) (lf 3260721)) (node (lf 117110136283283) (lf 134702322458773) (lf 123710025162959) (lf 105563317338136)) (node (lf 972878684850651272) (lf 106115624272048) (lf 128108608659625) (lf 117659019165736)) (node (lf 125906229502117) (lf 8560262142083443753096) (lf 16443547829) (lf 126458065109076)))) (node (node (node (node (lf 10000343173) (lf 126459138850916) (lf 10000343173) (lf 10000343173)) (lf 127004935774343) (lf 15906513101) (lf 1040509)) (node (lf 87420906365063) (lf 12819226791) (lf 119311441649815) (lf 3244381)) (node (lf 17044108140551) (lf 106115288719541) (lf 15504023779) (lf 117658213859356)) (node (lf 10537304204) (lf 117111747322053) (lf 132507057823917) (lf 109963377180726))) (node (node (node (lf 4765048839) (lf 16912466044) (lf 4765048839) (lf 4765048839)) (lf 92919941079177) (lf 14027448463) (lf 3260675)) (node (lf 1204243) (lf 132504104607919) (lf 123709622395033) (lf 3187075)) (node (lf 118208171548823) (lf 12550824091) (lf 9003074085041038983332) (lf 117658348077086)) (node (lf 18144022437905) (lf 56630687883271) (lf 1076488969238724782) (lf 126456722931776))) (node (node (lf 40133852209157) (lf 483375) (lf 132506252353743) (lf 3162407)) (node (lf 29139004497941) (lf 12282388627) (lf 51132995575837) (lf 125353990062096)) (node (lf 18143619768329) (lf 96114251527134608856891438) (lf 7047274569) (lf 15301640227)) (node (lf 55528894308389) (lf 468418346611163204) (lf 2007219) (lf 117661166649416))) (node (node (lf 110512261111941) (lf 15906218149) (lf 745559) (lf 3244351)) (node (lf 99516071190661) (lf 1098977826827436180) (lf 122609976598687) (lf 117657945423896)) (node (lf 120407194837147) (lf 106115624272048) (lf 132506789388489) (lf 131952670539816)) (node (lf 1026915284316102788) (lf 1486246157188972620) (lf 16577650871) (lf 138552693194836))))) (node (node (node (node (node (lf 1597573) (lf 15772336214) (lf 1597573) (lf 1597573)) (lf 30239321546759) (lf 1794255) (lf 8389369917)) (node (lf 7379454317793767399556) (lf 4228259887) (lf 51132995510293) (lf 3211591)) (node (lf 117110136348821) (lf 4161200150) (lf 6510338129) (lf 131951596797976)) (node (lf 120409073901723) (lf 1613893) (lf 1080992018976014504) (lf 109963242962996))) (node (node (node (lf 13221601413) (lf 15301853284) (lf 13221601413) (lf 13221601413)) (lf 819750800968704134) (lf 5436465223) (lf 1024097)) (node (lf 113810124955783) (lf 16040452239) (lf 1108004270018969750) (lf 3342687)) (node (lf 47832447000599) (lf 106115288703129) (lf 59380608049188) (lf 131951865233436)) (node (lf 3468267126628559306766) (lf 125908377182341) (lf 8855504637150434525356) (lf 126456051843126))) (node (node (lf 11208351879) (lf 128105521160357) (lf 16040714383) (lf 3244301)) (node (lf 10403094675) (lf 106114751766673) (lf 6241869851) (lf 86871082516496)) (node (lf 118209782145171) (lf 68723570810925) (lf 9076870068535266394310) (lf 138549069316126)) (node (lf 53328528777241) (lf 118210990497927) (lf 132507191877809) (lf 12885934144))) (node (node (lf 84122371432583) (lf 128655344124076) (lf 132506252353741) (lf 3244331)) (node (lf 29139004465157) (lf 4026966052) (lf 53332690001951) (lf 9664708624)) (node (lf 84122774184073) (lf 106115691372703) (lf 7047258153) (lf 1032227)) (node (lf 88255274414894044026257412) (lf 119311039013061) (lf 2056371) (lf 15772221512)))) (node (node (node (node (lf 106662426886276) (lf 125359358771296) (lf 106662426886276) (lf 106662426886276)) (lf 88858040197222780681601030) (lf 5436448837) (lf 16980590828)) (node (lf 95118293082253) (lf 3154436111) (lf 118761551593620) (lf 3195211)) (node (lf 7822230218758660702340) (lf 105015777091735) (lf 436900847076114464) (lf 10469269532)) (node (lf 1286173) (lf 46734143692805) (lf 1958123) (lf 125356405981236))) (node (node (node (lf 7231862348606289805445) (lf 16108052592) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 22542605918217) (lf 7449731143) (lf 794689)) (node (lf 44533509529617) (lf 26941055115281) (lf 119311441764505) (lf 3260781)) (node (lf 47832446984199) (lf 864792845495894168) (lf 128108474179749) (lf 92369580261406)) (node (lf 105014032031887) (lf 8412670172895966150788) (lf 69826438291503) (lf 12214845494))) (node (node (lf 13356032135) (lf 8560118009301034123428) (lf 53331750395921) (lf 3277077)) (node (lf 801725406134829203) (lf 132503030800529) (lf 68725987057755) (lf 100065222246416)) (node (lf 118209782145159) (lf 1564735) (lf 9076870068535266164902) (lf 12214255651)) (node (lf 303139) (lf 127008023044231) (lf 1085498367919587504) (lf 15033983072))) (node (node (lf 110511187370119) (lf 7315267629) (lf 123709085524113) (lf 3178801)) (node (lf 117108257235091) (lf 101716973740181) (lf 105785658223678075989245982) (lf 92369177608216)) (node (lf 972878684850667668) (lf 860289795624386718) (lf 7047028777) (lf 13087604776)) (node (lf 99517145063557) (lf 8560226109437932765320) (lf 16980549845) (lf 117661971955796)))) (node (node (node (node (lf 2483200005) (lf 131956428636256) (lf 2483200005) (lf 2483200005)) (lf 127005338443943) (lf 7315628109) (lf 8523735103)) (node (lf 918828892453707908) (lf 4058562945784431820814) (lf 1761367) (lf 3342667)) (node (lf 17044108140563) (lf 9076626847213796245654) (lf 15101313232) (lf 13087506460)) (node (lf 10537353364) (lf 55531042021381) (lf 110016824881924623630434348) (lf 12080627764))) (node (node (node (lf 4764803079) (lf 1925246) (lf 4764803079) (lf 4764803079)) (lf 468396903785332744) (lf 14027448519) (lf 3195139)) (node (lf 936845489248256140) (lf 106114751783081) (lf 123709622493385) (lf 3244399)) (node (lf 100615582834835) (lf 34088887476250) (lf 8707908163813707907236) (lf 13087522846)) (node (lf 999903581552427150) (lf 56630687899719) (lf 132507191861423) (lf 117660629778496))) (node (node (lf 22541666164743) (lf 8560118009301034107016) (lf 101553901350691461298487312) (lf 3326241)) (node (lf 46730922074131) (lf 12550840499) (lf 68725987057749) (lf 116557896908816)) (node (lf 1253401) (lf 34638307647519) (lf 57731273498697) (lf 14227767331)) (node (lf 24741763391493) (lf 1646665) (lf 2023669) (lf 16913031292))) (node (node (lf 110510650499205) (lf 11879686309) (lf 712789) (lf 3326257)) (node (lf 86321931657349) (lf 828761849185206420) (lf 123710025162911) (lf 13087473688)) (node (lf 10404369013426366930962) (lf 106115624272048) (lf 132506789404873) (lf 123156577386536)) (node (lf 125906229436549) (lf 647245) (lf 16443416757) (lf 14227955796)))) (node (node (node (node (lf 11074084997) (lf 15301697636) (lf 11074084997) (lf 11074084997)) (lf 100617059360903) (lf 15906480325) (lf 1040497)) (node (lf 96216999387271) (lf 11745419407) (lf 135804653068439) (lf 3277149)) (node (lf 30238650343447) (lf 101717107974297) (lf 1053968771944571074) (lf 123155772080156)) (node (lf 1302559) (lf 125907840344261) (lf 139104396091597) (lf 116560447045686))) (node (node (lf 9597689991) (lf 101716705222823) (lf 14966972615) (lf 3285391)) (node (lf 1543675923) (lf 132503030849681) (lf 1008925627905638552) (lf 3219847)) (node (lf 100615582834823) (lf 1126004372998078618) (lf 1892455) (lf 123155906297886)) (node (lf 35736342749209) (lf 12027736550504854511622) (lf 1974385) (lf 12885778496))) (node (node (lf 22541666230281) (lf 10994736881380318609442) (lf 123709085573265) (lf 3211559)) (node (lf 46731190542357) (lf 12550824083) (lf 105181121517887267174711324) (lf 9664552976)) (node (lf 17593863946260) (lf 96114251527134608856825886) (lf 7047274537) (lf 15435874339)) (node (lf 55528088969221) (lf 468414498119122952) (lf 2056439) (lf 123158724870216))) (node (node (lf 110512261177481) (lf 15906218125) (lf 712723) (lf 3277119)) (node (lf 117108257235077) (lf 1098979476296204436) (lf 1008928926708908190) (lf 123155503644696)) (node (lf 120407060603027) (lf 12953518256) (lf 132506789388457) (lf 138549740404776)) (node (lf 1026919682362613892) (lf 1695949) (lf 135805122822326) (lf 14228111444))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc4618885e30631 0xbde17b85dd05fd 0x24a18cc27b0329 0x1764307483f8842) (w 0x394174460f8c26 0x21061db84988c27 0x14f2421c0e502bd 0xc1229bc5370bb6)) (q (w 0x97c29ec359040a 0x18ec32c866703ca 0x431986390c6a 0xa9e15380aa908b) (w 0x178e2f185e90a91 0x102c04b80a10169 0x166401583ac8143 0x1804304848d0922))) (q (q (w 0x4b418348478bde 0x13d41e084a29093 0x4241d184929097 0x1ff42cc87f2909b) (w 0xc9c3b6484f8ff6 0xda413348518652 0x1afc347485386c6 0x1a7c35c86ae8d1f)) (q (w 0x1f7c25a88008d5f 0x12cc25e87dc90ab 0xf1c028485590aa 0x21661e2854c90af) (w 0x1bd242dc3c5094d 0x214642886ef064a 0x206a42ec39d0919 0x128a42fc7ed097a)))) (q (q (q (w 0x18fc3254861878e 0x192e2aa880e8c7f 0xc12431c2c104cd 0x123a147c293051e) (w 0xb341bf4293873a 0x219e236851a90cb 0x183a434c5950c21 0x17bc3c4486b8b32)) (q (w 0x1e5c08087fe90db 0x21b62f8886c90df 0xff433586a50d29 0x86418b469584be) (w 0x21c616683768433 0x1832439c1e905ed 0x191433648758be2 0x180c133466d84be))) (q (q (w 0x21e62f7849090ef 0x183a43dc27704cd 0xf1c253487d8b3e 0x17ec2a7487f8bbe) (w 0x85418848818436 0x220e2ca860e842b 0x132a442c4f70945 0x19ac12f48878c02)) (q (w 0x22262ee86088cd7 0x3a0bfc17f0995 0x17f418b47378e6e 0x4fc09b800e9117) (w 0x1f7209bc7d90f5e 0xc12446c3cb0786 0x3dc0ba488f86a2 0x1b0e03186c281ef))))) (q (q (q (q (w 0x199c448c6bb0c71 0x224434848938002 0x132a448c3fd0002 0x1914321489582fa) (w 0x19160ee82348c87 0x17aa44bc2db04cd 0xd841bc48998c02 0x1eec1c687b29137)) (q (w 0xa6411f8226913b 0x228606f8710913f 0x18e631d86390001 0x18ee14e829906ed) (w 0xa7614e829906f5 0x58a451c56907bd 0x19445148a580be 0x1e1c1c6878e9147))) (q (q (w 0x1e941c6879c914f 0x88444b83149153 0x22ae16a82f8912f 0x99a456c33b0bd5) (w 0x39417548af842e 0x224e449825e9163 0xf7a333c66704bd 0x1a441fe48b380ca)) (q (w 0x22d606f87188d23 0x210a45bc01f0105 0x39445048b9823e 0x22ee06682e09143) (w 0x1b2e03280610d95 0xc2a45ec5a50a69 0x71c38a48bf823e 0x18cc00048c18396)))) (q (q (q (w 0xd6c45f46338c6a 0x230e0e788b08c6b 0x1cca462c12302c5 0x15a411b48c78242) (w 0x23c05b48c983ba 0x232603288c89197 0x1a82466c17d032d 0x1a3e27783fd0d1e)) (q (w 0x173a467c29f0155 0x2b2468c5d3083a 0x9dc0fe429f853e 0xedc276849891a7) (w 0x179c13b82f891ab 0x160a46bc2790c16 0x12c41f683f108da 0x1400181528b07))) (q (q (w 0x236627a84a082a7 0x129a46dc4f10941 0x14a246ec5fd028e 0x17c36a48df871a) (w 0x7f417c48e180ca 0x5ca471c26305ae 0x226c13348e58086 0x226e1bf82c9057a)) (q (w 0x214a473c4630a35 0x23a61bc837f0592 0x23ae22e84f50a31 0x3da476c4f10a29) (w 0x45418b40f780f6 0x740b748ef8406 0xb1c42948f182e6 0xc4a479c37906fe)))))) (q (q (q (q (q (w 0x187438448f58442 0x23e61b0826691ef 0x1c1a47dc17b067d 0x7c17b48fd8c3e) (w 0x5ec0cb48ff803a 0x23de47b870a9203 0x240e2b7855f0fc5 0x1ff2482c5990c15)) (q (w 0x187441549078c3a 0x242e30e87ae9213 0xdfc43dc29b10f5 0xbfe17d82ff05ae) (w 0xdd2486c1010925 0x17a417c490f86de 0x114c1f149118bb6 0x24362fb890c88a7))) (q (q (w 0x2489c41d0a35 0x13c425146438c86 0x15c42fc854c922b 0x18c1f149178a3a) (w 0x15b42b388229233 0x247630e87fe9237 0x20ca48fc61f1079 0x2e2490c8370c3a)) (q (w 0x11742e94923813a 0x249e30e87c4924b 0x151247ac5fb11e9 0x9f43074929876e) (w 0x11b42bb83f29257 0x10c02380b2925b 0x24c6429837c925f 0x1e5a499c61f0f2d)))) (q (q (q (w 0x18743ca49358c3a 0x24e64998792926f 0x124a49dc51d0a8d 0xf24496493d8042) (w 0x188c316883a8793 0x15bc2b687e8925b 0x2506164837e927f 0x182a29dc5e50a75)) (q (w 0xbec17f85e70b1a 0x189448f42ff86f2 0x9413d81fc923f 0xa9e22382a69287) (w 0xa7a41fc027107d 0x11c467429f808e 0x16f62c785bc808f 0xf4a1eac38307a9))) (q (q (w 0xe1428f43d38706 0xf461c183d0870b 0xeba1d4c3810751 0xe041d543af8702) (w 0xeb61c083ac8757 0x16ea28fc4b11095 0x16342d3458f8b1e 0x16a62c685a88b4f)) (q (w 0x24322ddc33d1175 0x16242cb484b895e 0x83e0e8820e8b2f 0x842109c1d10425) (w 0x162c2d8421183a2 0x7960e781e48b63 0x22f20f3c1cf03cd 0x155c49448bb8bda))))) (q (q (q (q (w 0x233e09088d4917b 0x211a44bc5fb112d 0x2c05048478812 0x21160e788448143) (w 0x2320c6410001 0x18f400046378c6e 0x18f6332825e8003 0xff212fc66904bd)) (q (w 0x1a4c1fe46658d1a 0xff634b83fc8cd3 0x1ad232ec6bd0cb9 0x1af431e468d8d7a) (w 0x199635e86648c7b 0x18da349c6bf0d55 0x1aec32d46378d7e 0x198635d86608cb7))) (q (q (w 0x1a22341c6bb0d05 0x1ae433a46898d76 0x635c80008ceb 0x19a212fc6b904bd) (w 0x1a9432046698d72 0x1936340864c8c83 0x195a33dc6810cf5 0x1a0433b46578d02)) (q (w 0x1016202800e8cef 0x3a1c0c381001d 0xe0c00746818ea6 0x1006200800e8707) (w 0x3a204c409001d 0x1f4400746978ede 0x1aae3e4800e8d4b 0x3a35ac7cb001d)))) (q (q (q (w 0x1f5c00746b98f62 0x1af63ec800e8d77 0x3a35fc7d5001d 0x1e6c00747538f9a) (w 0x1e6e3e9800e8edf 0x3a37bc6f7001d 0x1e1400747b18f9e 0x1b4e369800e8f0b)) (q (w 0x102a007c717001d 0x1c205400d801a 0x2e005840a800f 0xc42205c5f111ad) (w 0x100c4234717912e 0x28600180a08f93 0x14aa3e5c1dd05d5 0x1bc1e447cd83ba))) (q (q (w 0x15bc2b387e08793 0x1f462fd854c8f9f 0xd6c42447d38436 0x11b42c083f28fab) (w 0x11fc1dc86388faf 0xe343f647d98932 0x15944134847904e 0x159439c48978fda)) (q (w 0x15ac3f048d58e82 0x15943ce48d78ac6 0x15943ed49458f4a 0x188c41e49478fe6) (w 0x1e3a4a5c6291293 0x1faa4a6c7870aca 0x23e24a7c8250aca 0xdfc1bc82bb058e))))))) (q (q (q (q (q (q (w 0x25461c3849491f3 0xb5c4a9c02905f1 0xa6c13388e391c6 0xbfc1bf83790816) (w 0x255e4a1819c92ab 0x256623d84791121 0xbdc4adc1d30a51 0x18324aec48901a2)) (q (w 0x9e443b495f8bbe 0x255243bc60f0c1a 0x9f40fe49558be2 0x179c17c82fb0052) (w 0xbea4b0c60f0c1a 0x99a471c2d711c6 0x2ea4b1c2c70576 0x74c4a1823b00a6))) (q (q (w 0x46431c49658456 0x169c2f3861092cf 0x250c047809105fa 0x150a048c5f1033a) (w 0xb5c47d49698412 0x25ae1bd89630c06 0x25b60e881cf0469 0x225630084fb1129)) (q (w 0x5e416c8145019d 0x432840cf81e2 0x48c32141338266 0x58c07180d712df) (w 0x35c0af497182ca 0x15c32149738232 0x25c64b9897100b6 0xc524bac119060d)))) (q (q (q (w 0xb5418e814d06ce 0x23bc0af49778bfa 0x6c2444979846a 0x1ebc1b387488037) (w 0x25f618e88aa92f7 0x18324bfc11f02bd 0x2741c049818c06 0x2616000864e9307)) (q (w 0x25e204bc421012d 0x22ac17d81d301a2 0x25e62fe82d5063a 0xbf44c3c02d0759) (w 0x12542f384ad083e 0x41c306860f0922 0x34c0af49898be2 0x41c248498b8232))) (q (q (w 0x3435c498d8be2 0x8da4c7c0070016 0x7440e7830902ba 0x1941c683e282bb) (w 0x264e10383089323 0x20dc003800b0d79 0x23403b80ba932b 0x265e18e8374811b)) (q (w 0x2ca048c1030121 0xc524ccc09d011e 0xd9c4cb499b863a 0x15c08e8162932f) (w 0x73c293875c933b 0x259e0918966933f 0xc1a4d0c14f0d79 0x52c43049a3823e))))) (q (q (q (q (w 0x58c06d896e90c3 0x6524b7c1651316 0x35c31c41958356 0x27435d41ab81c6) (w 0xd7c12f867e934b 0x344248467f8666 0x26a61a7837a934f 0x10844d5c0270759)) (q (w 0x41c0ce8495135b 0x12b424849af8bee 0x1ecc4d9c1071363 0x21324dac5f70e2a) (w 0x23c497484d8bee 0x1ac04e814b10ae 0x2344b586bd10a6 0x20ec41b86e708e2))) (q (q (w 0x23c429496b819e 0x52c42b892f036e 0x24435f806b013a 0x246067882f0dc6) (w 0xcba371c11d1121 0xcbe17b82fd05aa 0x15c0b18039046d 0x26de4bb8746925f)) (q (w 0xad42cb86930ce1 0x26ee13784111373 0x26f633286a90b2d 0x26f24dfc05b046d) (w 0x262439d49bd8b12 0x270e429837a9383 0x270404889c58b42 0x6c446540918b1a)))) (q (q (q (w 0xdec36b87f910a6 0x26f20d8c9c11312 0x18f433749c184de 0x64295463d856a) (w 0x19963328698938f 0x1a662fc83c50941 0x1a124e4c26f0b2d 0x272e00c83990c86)) (q (w 0x273616a831d05f5 0x25bc256898d0e55 0x165c35987ff0ece 0x263625684a492df) (w 0x58c4e7c2310611 0x274e00c816493a3 0x18dc0ef805b0a56 0xad24eac1190246))) (q (q (w 0x1a3a337c6330cde 0xa14185468f8dc6 0xa1c182430b850e 0x7440e782368dc7) (w 0x26164c280ea93af 0x1fb441685f91319 0x1f1c4bb8748931b 0xec2a249d98f5e)) (q (w 0xa2c14285428077 0x18dc09189d093b7 0x1caa4eec2b50ce2 0x25ae41e87ed12d6) (w 0x5924efc5f105f9 0xc124f0c05b01c6 0x27744f1c287050a 0x27964ec897313c2)))))) (q (q (q (q (q (w 0x149a4b5c96b0e91 0x27a613789e784d6 0x27964f4876713c9 0x27ae244839312b1) (w 0xe4c3e3831d12b9 0x27ac06b864307fa 0x20d44ce89e10f5e 0x27be18e82f693db)) (q (w 0x27b44f8c11f13a1 0x2724116852693db 0x13bc2d883f90a86 0x278c15a49f393b6) (w 0x19d627786a30cea 0x1a4c4e889c913a9 0x278c1fc82b50ce2 0xf844e546758cea))) (q (q (w 0x77c02d852b02ca 0x272409181190c6e 0xad4338869313a2 0x19d41fb842d13c6) (w 0xe6233ac76713b2 0x16c4e9469380ca 0x27944f4867493a7 0x58c05f86428ceb)) (q (w 0x275611981df02ca 0x14ac11b89d30d25 0x19dc15a828513aa 0x26f434883fd0d06) (w 0x3444f787ae8cef 0x1a4e0e9823302ca 0x20f44e9c5f11399 0x27960af80d10f5e)))) (q (q (q (w 0x19c431b83950a51 0x26343ff4395856a 0x276c11b80650ce3 0x45408b8395050a) (w 0x267433b869313ca 0x7f21cac8350ece 0x17c44e982f90052 0x1ebc16a831d107a)) (q (w 0x8ac3e3839504d2 0x138c27489ed13e2 0x1d9c28385090cea 0x18bc313862109c2) (w 0xe401d43958c56 0x19d604580b08077 0x19de277809b07f2 0x19dc1fb84350ce9))) (q (q (w 0x18e435386470c92 0x5944f080df12e2 0x17c0b181190246 0x5404d80b0886b) (w 0x1a8435186370c7e 0xefc1f086708c7f 0x1ab435b868b13e6 0x18fc27086390c86)) (q (w 0x19343594649855a 0x14ac05885970136 0x19240ef8019002a 0xabc31f84ef07f2) (w 0x25a4338409b855a 0x26c216843307c2 0x4540918119086a 0x1d9c4ec816302ca))))) (q (q (q (q (w 0xab4157805f09c2 0x2c420c85248137 0x68c08b868f0726 0xab602f816313c2) (w 0x544c280890d1d 0x5940d181170162 0x20d4156899d02c6 0x26c02f876705c6)) (q (w 0xe5404d84e309d2 0x18bc31585090a0e 0x19ba00ac6210c4e 0x2264f480e301ae) (w 0x20f404dc9890e55 0x273c0b040e38ffe 0x9641af83068347 0xc2c33e8673056a))) (q (q (w 0x68e0d581a2855b 0x68a071c1c701c5 0xad20d1c2ad1326 0x9ac11681ab8dc6) (w 0x19cc35689c90a4e 0x12241cb83930c72 0x68c0ac81230232 0x38e0e4815d01c6)) (q (w 0x103c0acc9c90a4d 0x5760b284890466 0x1acc0ae89e30111 0x2264e8812312e2) (w 0x27220d1c40f0731 0x1a140d1852b0822 0x8cc31c86430d5a 0x20f20d1c06500b6)))) (q (q (q (w 0xc2e31082ad8c4e 0x77c31c86730355 0x1d220d5c26b045a 0x9a4116c8371386) (w 0xa144dd852686bf 0x46409181ab046e 0x68c317862713a2 0x274408c81230112)) (q (w 0x18bc313862101c6 0x96c4dd899e8113 0x189c31780890357 0x272424285248113) (w 0x5944eb89710d66 0x14944b787ec84b7 0x46412d89cb107a 0x58c0b289d70246))) (q (q (w 0x17c1578451089e 0x2764071850f0112 0x22631086270c5e 0x57408b86390d59) (w 0x38e4f0899d02be 0x10ac1ae8177034d 0xad422a825907f6 0x26ec292840f071a)) (q (w 0x69c23c817682bb 0x57412e82870512 0x19f432986730d36 0x38c06b80df0c72) (w 0x68a071c9e1133a 0x26740af8165022e 0x68e032823682bb 0x18e433989e70569)))))))) (q (q (q (q (q (q (q (w 0x77c4e342599376 0x2674060825884b7 0x3064dd815d04b6 0x1acc31989d5137d) (w 0x277c3e242598d52 0x74c3d782d513de 0x574068815b046e 0xa1c14282890352)) (q (w 0x143c0d580e30182 0x17c445540c18382 0x1f1c41e80e3863a 0xc5c18e87c682bb) (w 0x80c11b41ab85aa 0x4540ae81d30356 0x7043d785fd02c6 0x7044f880c100be))) (q (q (w 0x189c31080150112 0x14aa00ac62b0c5e 0x137a044c413082e 0x18e434f80d701a6) (w 0x99a060c6910cd2 0x9bc4dc40d7811e 0x2244e0852684bb 0x22e0c9808a856b)) (q (w 0x183a0c9c5a110a5 0x179c306435d938a 0xfe62f882fd072b 0x1aca209c8830a49) (w 0x10662c489c90cda 0x3ae26684d101d5 0x18e405886470115 0x59405f812313ba)))) (q (q (q (w 0x121c4e5408b82c6 0x10b628580148857 0x1eba21ac9b50f69 0xa240d4415d82ba) (w 0x105c2924289850e 0x135426d8984889f 0x432780eb07fa 0x59408c81230c86)) (q (w 0xfe441e40eb82c6 0x8cc0b280d108a3 0x17dc3fe423383a6 0x10d44e989cd08ab) (w 0x138e26684d1090b 0x30426a84db0909 0x16c02b80d109c6 0x3060b1815f00ca))) (q (q (w 0x12163e389d3136d 0x34c341869d09bd 0x34e243842b0732 0x976144825d0a55) (w 0x972144c5f71361 0xfdc1fd848501a6 0x16c02b805f01a2 0x58c0af80c100ca)) (q (w 0x266a060c7af106a 0xb542fe87c712f6 0x10d4179837e81a7 0x97626684d109c6) (w 0x136c21a831d06fd 0x190c12e83fd09aa 0x20d411b806500b6 0x454069899d022e))))) (q (q (q (q (w 0x1b9c23880b484bb 0x19402f883b0fda 0x109414f823700a6 0x6ac10182ab04ba) (w 0x34c0cf85fd02ba 0x5744a187af022a 0x1414119822b0182 0xcdc33d834c816b)) (q (w 0x9bc4e484190d66 0xad412d80db098e 0xa140b2808901d6 0x3064e882370606) (w 0xf84218835f0115 0x2724295842b0896 0x24bc15586390d5a 0x274408f81190112))) (q (q (w 0x22e11b828502ca 0x36c4e486af09bd 0xfec04589e104b6 0x20d417181650182) (w 0x562045c7c70112 0x464045823104b2 0x2d4497808913a2 0x54310842d0466)) (q (w 0x5631087670c56 0xfba044c3c50a8d 0x15dc1e2808b88e2 0x20ec3f6882d0dce) (w 0x563178014816b 0x26ca060c06507c1 0x2fc4c240d38bee 0x566016838081d7)))) (q (q (q (w 0x1ce439d80d30e19 0x1e7c144879c81a7 0x56313801482bb 0x209a0d5c2210635) (w 0x15c46242318c42 0x5e00b82368467 0x1c006800b0d49 0x5600a823084b3)) (q (w 0x9760ef805b0475 0x3aa137c4ad10b5 0x8e40b181650072 0x41c0ae403992da) (w 0x1152075c7130f3e 0x42435d415d8be2 0x18843e342898ffa 0xad631087ae853f))) (q (q (w 0x189c14f815d12f1 0xad63178015056a 0xbce24884ad135d 0x2341f78421075d) (w 0xb442bb83c5033a 0x1f6c36b87f508e2 0xc2410482f30ff6 0x1ad2181c15f01a2)) (q (w 0xbca19bc0cf013a 0x6c404842f3820e 0x1ff423882d10c1e 0xbcc3fd87db0dae) (w 0x5741158303023e 0x3d405083808123 0x124424685a10c02 0x183c306884d10ba)))))) (q (q (q (q (q (w 0x1ca4256847105a2 0x1c9c38c86c50e36 0x17c21a80910e4a 0xb8c01c805300ca) (w 0x1cd201cc15d04ba 0x45408f84a309f6 0xe040af83c70016 0x124424680d101ea)) (q (w 0x1f04256884d10ba 0x6c606889508123 0x194225816507c6 0x1a4421280910f66) (w 0x8cc3df87b50c72 0x18843f6409182ba 0x57424884ad0607 0x11c41688922869b))) (q (q (w 0x20e437282890e8e 0x11c416880a08513 0x1b9c35e86010b42 0x1834307883b106e) (w 0x12341ce82890c42 0x3d40ae8303095a 0x57c08f834d0212 0x1ffa050c34d01a2)) (q (w 0x17c05042898c42 0x244144805300ca 0x28622583be8123 0xd341c383e307be) (w 0x8e40688209092a 0x1a1c144809102ca 0x134426d898b0c6e 0x189c0ae8039031e)))) (q (q (q (w 0xad4119896d04ba 0xe631780150c56 0x2e41bd82a304cd 0x11c416886030b42) (w 0x1b3c43a860f0123 0x1ea43d587ad0f3a 0xd941b080d6831f 0x11c416883750176)) (q (w 0x20cc39487eb0dca 0x24ac0fe40d79072 0x9764e980e30052 0x17c0c7831d01ae) (w 0x35e115805300ca 0x63e4f783f90f59 0x3440c781d30475 0x18ac14f80d702ca))) (q (q (w 0x136426b862f002a 0x27c35d42b58072 0x20cc16b82d904ce 0x47c04e8746813f) (w 0x344078815f0d76 0x2ec047809f05fa 0xb4404689650172 0x20e439486e508e2)) (q (w 0xfe204fc05f00a6 0x18844b5434d92ae 0xe6615e826686bf 0x16342d0860306be) (w 0x20ea1afc60f10ea 0x57c08f835f0c42 0x17c115834d01a2 0xd7e0328303013e))))) (q (q (q (q (w 0xd7e1af86210e55 0x5da1fbc0cf1349 0x13a40d281a9066a 0x2641fb8747023e) (w 0x11c4168808d0172 0x1ca43f586e50d22 0xd7c2f888391062 0x18e4029806500be)) (q (w 0x25b44b980010caa 0x149204cc23313c2 0x8ec24381d90b2e 0x18e4356809902ca) (w 0x27844b9896d053e 0x136426682b50466 0x18bc01c84d709aa 0x2e201cc0150c56))) (q (q (w 0x11c4168808d066e 0x1fec36b808d8fb6 0x3d44c1409985e6 0x2134248848d0172) (w 0x1c6c256847105a2 0x26439387190d8a 0x1b5c046871a8133 0x23604c85f70ff6)) (q (w 0x266029806501a6 0x1f6c03580770d69 0x5de17980cf0dae 0x1ac24880f5001d) (w 0x1b1438d84ad00ee 0x21620bbc1770e32 0x1fec3ed87f50aee 0x5dc2eb85db0bee)))) (q (q (q (w 0x25dc04680eb0412 0xcba046c20301a6 0xa6443b40d392ae 0x1ac23888570172) (w 0x40c35c809d0296 0x1ecc06785f101a6 0x1f0439a86d10f8a 0x72c0ab88c10f86)) (q (w 0xd72035c1c90382 0x1f9c36a873905a2 0xe2067c7eb0fd2 0x13c25440398a16) (w 0x1f044c740d38636 0x5de317829e81d7 0x14aa0d2c62702b9 0x12b43f641a983a6))) (q (q (w 0x21fc35e42998922 0x1fb4256883d0c1a 0x424068815f022a 0x189c310829901ea) (w 0x74c22842998512 0xa7e0b280d10476 0xa6403286270c42 0x14920d2c1a5002a)) (q (w 0x24214cc40f0822 0x183c373883b106e 0x35c3f6809f0c1a 0x2d2048c05f00a6) (w 0x13a4219813312d2 0x57c4f583870186 0x1d9c04880df0912 0x15c02989e1106a))))))) (q (q (q (q (q (q (w 0x150405a409f80be 0x12242148427070e 0x24428780df13d6 0x14c4f088350ece) (w 0xa7c04f805f00ae 0x2442f8883c8123 0x5431586270c42 0xe60bb81a50072)) (q (w 0xf7c34582090141 0x8cc4b882391322 0x74c0e78627031e 0xe340b2823b01a2) (w 0x6940bb803900ca 0x23411c4039802a 0x1ca2046c4350132 0x1ffa048c7fd135e))) (q (q (w 0x189c31080910136 0x54315808d07ae 0x7240e081cb038e 0x189c035408d8072) (w 0xf4448406b8456 0x11e423d82990896 0x19411c899107be 0x8ec0ef8091871a)) (q (w 0x1d443df806b00ca 0xb4441d406b8396 0x18844b580998dce 0x7240e081c70c4e) (w 0x1624048406b80d6 0x73c0ef838d0a4a 0x23403580650476 0x5600a862b0072)))) (q (q (q (w 0xc2201cc5890a49 0x341c1406b823e 0x5600a8230811b 0x2461bd81930ba9) (w 0x5600a85670461 0x26e2da82210a91 0x34003800b0ea5 0xd941bb409f900e)) (q (w 0x188440640a1863a 0x53c2534015802a 0x184205ac5fd078e 0x82411b40c38c06) (w 0x4ce168837a81af 0x24616884710121 0x15644b4842f0a89 0x12b434c418f8412))) (q (q (w 0x151c15082668327 0x16842f286030a9a 0x12420d2c60f0c1a 0x1684305423381ea) (w 0x2c0ac429984ce 0xad600383ac853f 0xbce41b800d1329 0x12a2197c2c90731)) (q (w 0x23219ac1150762 0x1afa046c3c1078e 0xcde417800d0016 0x89a1aec0f50705) (w 0x89e2a685470542 0xfaa1afc5910709 0xfaa010c3f30042 0x254c17d4385875e))))) (q (q (q (q (w 0xfce02083ec8733 0x28e15f80a3016d 0xc2215fc41f0759 0x19044b3820d841a) (w 0x15021fbc66b0cce 0x6321fdc429084e 0x116428c44118196 0xf52214c4f90833)) (q (w 0x17c417f442b887e 0x10b61b3837885ff 0x1e021efc38d07bd 0x165429244338c42) (w 0x1de42b1877c886b 0x11460a184a68897 0x129c252843f07a5 0x1dc42ae877a88ab))) (q (q (w 0xb429781fc88e3 0x5bc0208174890b 0x131e2fb82fa890f 0x13362ce81f50a69) (w 0x14d2268c56b0ef9 0x12c11444d58a3a 0x9ce13989bc8453 0x1f6408d81250c85)) (q (w 0x123226bc69107fa 0x137e25b84db8742 0x114a271c4ab0921 0x11b42ea445380c2) (w 0x13be1c6848889d3 0xc1220cc4f50831 0xc94432450583a2 0x123401584908a0f)))) (q (q (q (w 0xbec16c81588a13 0x3740af450b85ee 0x18fe2f7860c8b23 0x41608283a3091d) (w 0x191e25285d70921 0x151a324c4730a2d 0x17e4044464d8786 0x193e2fc84a68113)) (q (w 0x145a329c4e10a2d 0x17e442d46558892 0x7c419282f68cd3 0x19be29884948cdb) (w 0xe12338c4ad07e1 0xd3c1be43858042 0x19d61ad89a28ce7 0x136250804d0949))) (q (q (w 0x14d233bc41f0b4d 0x12c253467b8b32 0x16642cf83ac8cfb 0x1a1e03081628d0b) (w 0x1a2e25685ef10b9 0x12bc2f780fb0921 0x1a4e2f689048d1f 0x145234cc9130c1d)) (q (w 0xc9c088469b8966 0x146a088c17302da 0x1664061469d8892 0x1a7e27888868187) (w 0x1232350c04d0705 0x153a351c5ef0836 0x173a352c5f9078a 0x173a353c5d50876)))))) (q (q (q (q (q (w 0x11b41fa46ad8b6e 0x1ace03781728d5f 0x17f418d46cf827e 0x1d4e191889a8e4b) (w 0x1512148c2910b61 0x17bc246477b8406 0x1efe10d83168f53 0x1f062fe804508a1)) (q (w 0xcfa3f3c27b03f1 0x1dc1f6433f8306 0x8420f83ae80ef 0x3435a402187d6) (w 0x1fe63fc800b000e 0xbe2403c5f90949 0x20de0f8883385ae 0xf4242bc2b710c5))) (q (q (w 0x21662a4854b0bf2 0x1a52137c5f904dd 0x7e234ac35506b2 0x3437b485b805a) (w 0x1c1638280070016 0x218e2ae856b1051 0xcda432c127060d 0xb8219bc82f000e)) (q (w 0x1642177c0c905de 0x17cc26d487f8372 0x221e07682fe89b7 0x196c097899303c9) (w 0x224633586670c82 0x68a455c1d11251 0x8620d1c1cf03a2 0x12b44264219829e)))) (q (q (q (w 0x231630e87669183 0x1d9a482c6210ecd 0x248e3a889138c46 0x1a02495c6210eb5) (w 0x1d92497c0ed01fa 0x12ec4264953918a 0x18b63168750909b 0x1d8a4abc4730171)) (q (w 0x5924b2c7511136 0x187c4b2496b80be 0x25963b087670c46 0x25924b7c7c102e5) (w 0x25964898751063a 0x238c19d869305a5 0x444133806d00ce 0x3f4205829b0282))) (q (q (w 0xde4497810101f2 0xc9c17f837f110e 0x44649185f10ec2 0xace2b682b312d9) (w 0x1d7c0f8859909a9 0x17c42b2855d0eba 0x223c3b348878aa6 0x5ca4b8c1d1111f)) (q (w 0xc244eb811500a6 0x1d3c4b9c1d10e96 0x4540b9497792ca 0x260e0e8830892f3) (w 0xdfc122883310ad 0x25dc31685f10ec2 0x1d7a122c5530ec6 0x16042bc87551156))))) (q (q (q (q (w 0x154c12289730aa6 0x25943a781110eb2 0x1b4497816e8223 0x1d3a122c11512f2) (w 0x25dc12289651306 0x18b6497850a848b 0x11b404083c907ea 0x158c3aa875f0ec6)) (q (w 0x4442f885650aaa 0x244429a43f5848a 0x20ce0f885f10b32 0x94c29c821d0c59) (w 0x1d543af80810a3a 0x20cc3b1856b0ab6 0x17c41fa875d03e2 0x14ca129c2450222))) (q (q (w 0xf242cc892f0a16 0x1d7c3ae87630a3a 0x157c2b3856d0eaa 0x914129874b0ade) (w 0x1a02088c5f10222 0x916003800b001a 0x1b24129c4730a35 0xacc4b687630562)) (q (w 0x16d406182668563 0x166429a85cd03ea 0x1d7c3ae846d0a3a 0x157c2b387630eaa) (w 0xac42a9856d0ade 0xca4193874b0ea2 0x4462f887610222 0x744193888f0ea1)))) (q (q (q (w 0x1d8a158c9650e9e 0x1d4404e82b312ae 0x5ac364837d125e 0xd3c02980630556) (w 0x1cb428289d712da 0x15bc4c18115025a 0x1d8a04ec9650e9e 0x1832159c56b110e)) (q (w 0xdfc42b83790676 0x2743a589710ea2 0x17c44b2874f0ec2 0x12cc3ac84bd0eaa) (w 0x1d2a04ec2b10222 0x1d7a088c2b30ade 0x128c1d883c50a8a 0x1d6439684b109ee))) (q (q (w 0x260c08a8127023e 0x1d3c04e86ed03a2 0xc941bc42b192ca 0x14140d1834f0e96) (w 0xac43aa89650e9e 0x244c3a8809d0dda 0x215c10b824e813b 0xc940f8883704ce)) (q (w 0x15b42ad874b0ebe 0x1d842cc85a50ec6 0x13a20d1c5530be2 0x1d2c2b68763057a) (w 0x14d40fa81f104ce 0x68c30585e50c06 0x244c3a885f10ec2 0x27408887550aa6))))))))) (q (q (q (q (q (q (q (q (w 0x1d2c28387628223 0x4443ae85670ac6 0x2764898751013a 0x274088c9050eb5) (w 0x68e20f83aa813b 0x12a204ec09d12a5 0x10dc42c42b1822a 0x70c0b242b38a96)) (q (w 0xb342bc82548677 0xfd6155837a8793 0xe862f983a10929 0x11b4282c4b70a35) (w 0x173625e88668ac7 0x18b6211827f0b4d 0x912340c32b06f1 0x145435184f909e6))) (q (q (w 0x4443b084b90a36 0x744184812d0e5a 0x23143b284770eae 0x10e428d41d18dda) (w 0x180430646c98a2a 0x146c21c85010e5b 0x17bc1918515085a 0x24143ad89230972)) (q (w 0x1d5c4628765092e 0x7443a786ed08ee 0x6744d5849483a3 0x374387886b10fa) (w 0x1d8c2b182eb01a2 0x1d342f781cf0c3e 0x11dc3ab81d1013a 0x1d9c49588c50eca)))) (q (q (q (w 0xcac03c817483a3 0x9163b08244885b 0x1d9a280c1390cd1 0x16f2387c7630c3e) (w 0x1d2e2e785d50876 0x1d3e2cf84670ba9 0x19a23a8c2ab06fd 0x1a6c0884669896a)) (q (w 0x138a34dc1d10eb2 0x230c06887570bde 0x7443ac81cf05d6 0x276088809d0e9a) (w 0x146a088c69b0dda 0x13c412281cf88ce 0x24143ad84b309ea 0x1c3c088809d0dda))) (q (q (w 0x2760e887590eca 0x67424785f31359 0x187404e41118922 0x12b426d409d8ece) (w 0x91625a850083a3 0x150a280c5550a89 0x155401d469b8aaa 0x137e2f984de8ddb)) (q (w 0x862061c5ed0185 0x12dc43c42198bfa 0x1d362aa85268e1f 0x1062119c5f70465) (w 0xc7444d47558962 0x1d662b489908eaf 0x25823adc5d712bd 0x17c414c475d8be2))))) (q (q (q (q (w 0x1d7e2ac85288533 0x2160428003010d 0x21e08680050225 0x4362a585e10a9d) (w 0x14a2089c55912d1 0x19bc1fc454b83ba 0x1786083854f8c1e 0x16dc14fc00d053d)) (q (w 0x91c12083e70ba6 0x107c0fe85a7075a 0x125417d8267005a 0x180c300827d0922) (w 0xfe430785930bce 0x91e2f7810710ea 0x1be21f3c90308e1 0x152a238c8e10d86))) (q (q (w 0x220c3e645938aaa 0x18b40ce466f8aca 0x224a3b0c60f0d87 0xa1c19980bf0076) (w 0xc2411a82eb05ce 0x2fe04e8209060a 0x2fc11a826d05cd 0x4417540bf8412)) (q (w 0x44c2c580bf817e 0xa1e1048559046e 0x17522c5c1e305d5 0x21d2165c5a10596) (w 0x107c30747638c02 0x1d9e237851a8ecb 0x145428b846d0981 0xa2e14585429067)))) (q (q (q (w 0x58241bc3b70a81 0x187441d4859824e 0x203a433c91f1072 0x208412c42318462) (w 0x20862d0860e84b3 0x221e23684b70a21 0x1af2447c035041d 0x1e02449c1410272)) (q (w 0x18ac41d48ab8ace 0xd76084835c9187 0x5ba0f3c26b03cd 0xc22135c13901da) (w 0x40426348c5824e 0x238625c8174898f 0x2032481c2cd10cd 0x1d22273c4eb09ce))) (q (q (w 0x1396273873d09ca 0x1fa2273c62b105d 0x13ae46b88230aca 0xdfa417c6211079) (w 0x99a46bc327056e 0xbec16b88d709ce 0x40417b81e90bee 0xdfa273c507064e)) (q (w 0x17dc17d82d710ae 0x139c40a83270202 0x235e30e881a89cf 0x187440c49059032) (w 0x1c00686d29227 0x1ea2370c6e10016 0x114251491f8956 0xf1446d49238082)))))) (q (q (q (q (q (w 0xe8c03b492b8bf2 0x11a422f800680ef 0x254e2ed8494925f 0x6fe09081bf02c5) (w 0x2319c09d0c65 0x27431b4001813a 0x255e04e89588c6f 0x18e2321c09d0c85)) (q (w 0x2743204639813a 0x19ae04e866a8c83 0x97a333c09d0ccd 0x2743ec425f813a) (w 0x256604e89ea8fb3 0x19fa31ec09d0c79 0x2744b3467f813a 0xfde04e83f692c3))) (q (q (w 0x1a5226bc09d09ad 0x2744484695813a 0x19043318210813b 0x22062bc88808cc7) (w 0x224640181dd0ee9 0x34003800b0f61 0x190c1fe4815902a 0x259e104830892cb)) (q (w 0x25a62fe81470949 0x25b612a801f049d 0x22e2444c5e71111 0x70c38649718372) (w 0x37438d470d837a 0x25de174897381ca 0x6724bcc4b30a35 0x9e41bd498384fe)))) (q (q (q (w 0x8741e7854c930b 0xe244b249898bf2 0x1efe2fd87be8713 0xe8c07f84bb091d) (w 0x123c00e83ec9317 0x42424a498d8746 0x183c490498f8bee 0x77411d458d8b1a)) (q (w 0x121c285890c9243 0xc12486c5f70202 0x82445f49918412 0x2656068815e917f) (w 0x5824cdc1bd02c5 0x824462499d81ca 0x267e1048238918b 0x8a618982290629))) (q (q (w 0x216e29a885b0a65 0x23924d2c0ef0705 0x31c1c148e58096 0x137434840c78056) (w 0x17bc28449ab89a6 0x26c61728488935b 0x9d613882750a4d 0x152a4d9c5dd0625)) (q (w 0x824494454b871a 0x26de032823a936b 0xb9a33ec04f0cf9 0x1241e949b983ba) (w 0x26fe1a788649377 0x144a4e0c36706f5 0x115a289c4f70956 0x1941f144578cca))))) (q (q (q (q (w 0x199c10386388ccb 0x46c0928642840f 0x49c01a83088237 0x271623985d09387) (w 0xa5614682950a85 0x2fe0ee80bf046d 0xfc41f7846d097d 0x271e4e987ae897f)) (q (w 0x1f163e2861d0f8d 0x8dc11d82850425 0x272602b8160850b 0x1e024e5c8330ec1) (w 0x187c3d549cd8c3a 0x267c0f38236939f 0x97c33c41e78412 0x188c3cb425f8696))) (q (q (w 0x24d43ca434b8f06 0x11bc00380928cf3 0x168c30084c108b2 0x145c0ce851504fe) (w 0x163430785ed0c1a 0x1e0e310879688df 0x177c43b829d0635 0x16342f6860d06f6)) (q (w 0x15dc23683ea926b 0x2756193837e93a3 0x15324ebc7510475 0xd9413349d9844a) (w 0xc562c6831506c2 0x183c1fc85950351 0x4600880168353 0x5e384831f0f59)))) (q (q (q (w 0x249a142c65f0509 0x16d42a8431f8c46 0x24d42f68394924f 0x19be1c6866e93b7) (w 0x27760ee81d51089 0x217c4efc32302dd 0x217e38587c70f5e 0x20ea4e3c9c70f2d)) (q (w 0x163438587af0ea6 0x1c9a4f0c7c70ea7 0xc9c17b49e38ec2 0x271e4e3883c93cb) (w 0x1f9a4f3c60105e5 0x17942994025804a 0x14742b885328fcf 0x99e2c6826693d3))) (q (q (w 0x1c5a429c58d10a5 0x163447447178b1a 0x1d5e2c6875691d3 0x226a43dc58d10f5) (w 0x1634479489b8b1a 0x24c62c6893091e7 0x2552003c58d000d 0x163447c49558b1a)) (q (w 0x21de2c6887691f3 0x2a4b1c58d12c5 0x1634006400b8b1a 0x2462c68090801b) (w 0xa620d2c58d0349 0x163415a42998b1a 0xcbe2c6832e856b 0x215a046c58d0119))))))) (q (q (q (q (q (q (w 0x163449748578b1a 0xa7e2c6829e925f 0x1bca2c6c58d115d 0x1e12457c31d064e) (w 0x343b74785800e 0x3435d49eb800e 0x34005879a93db 0x1d5c433479b800e)) (q (w 0x27c62d585d293df 0x24c616689411261 0x1e16006800b0f09 0xdd6429885706e9) (w 0x1a5e003800d0d2d 0xade1bf82b710ed 0xd8442b49418be2 0x27b24f9c37f06f2))) (q (q (w 0x1e324f6c0070016 0x1f5a4fac6ff01ca 0x1bc23ebc4bd0102 0x1ba645086e901d2) (w 0xae615c82c504cd 0x99a450c12110fd 0x6e40af49f782f6 0xdac13349f98242)) (q (w 0xc844f9436b86da 0x27ee435892c93e7 0x3a4fec5dd11f5 0x3e003800d0016) (w 0x27fe23685810ba5 0x27aa34bc00b0d2d 0xd8413349eb8016 0x280e4f987ae9403)))) (q (q (q (w 0x1f4a502c87d05e5 0x8422f4c7bf0bd2 0x5ec1ba4211851a 0x117c05c4375832e) (w 0x1f4e16088528173 0x2802340c68106fe 0x15fc1004a0186ca 0x1b3a126c24d04aa)) (q (w 0xe3c1c44255897a 0x1b3e22e85168713 0x1f9a2f4c5790bd1 0x1a4c2bf85990bda) (w 0x79613881e48fcf 0x1a02237c46f1395 0xd3c1bc46818656 0x281e197837a9397))) (q (q (w 0x1c2a4a0c3251281 0x22ea504c72b01be 0x21cc1ba48bb83da 0x21ce2da854886eb) (w 0x145a505c4f90d9d 0x1a44cc4a0d883a 0x26662d2826680d3 0x1aea507c06d0d79)) (q (w 0xbda03cc07900da 0xac0d14a1181f2 0x1a20d1c5390a6a 0x7cc1d540698586) (w 0x19b448881a283e7 0x14e603083e08587 0x19b6133858d10e5 0x182c1bc85a510a5))))) (q (q (q (q (w 0x285602c81609427 0x4d609d81350d79 0x259209dc36d0635 0x1a9a1b6c3bd0776) (w 0x15fc2cc80c30572 0x97e138825e8777 0xb342d08a0106ed 0x214c1bc46a78642)) (q (w 0xdfc3e9837892cb 0x27760ed89dc8fa7 0x6ca50bc29b10ed 0x102c4294a1990a6) (w 0x229250dc37f06f2 0x214c1bd48a58392 0xc4c31d8228943b 0x5e60bc83188453))) (q (q (w 0x99a086c5b30219 0x1684429431991f6 0x174a50fc60b06ee 0x23ec1974a218b66) (w 0x1d941d548fb86f6 0x15c42998535005a 0x288e28e85ed0b32 0x1752025c04b0a99)) (q (w 0xcbc1cf829f08b6 0x289629a85330c02 0x289e3bb8567101d 0x112a33dc5ed0cf5) (w 0x1cb419b444b9236 0x28a649f87709237 0x1a4c06185e51449 0x209a512c5990bda)))) (q (q (q (w 0x15b441d48ab9156 0xcac15b4a2b8f02 0x15f62be8a24856f 0x214c5034a25901e) (w 0x1c00586aa945b 0x15544164a2f801a 0x209c2be87ec9463 0x22c40f286129467)) (q (w 0x28d630c886483cb 0xcba51bc9f30f55 0x7c416140c38186 0x16cc07541f1864a) (w 0x1d9434985cf0c02 0x14d442d853304ee 0x1ef42f685990a3a 0x15b42af87bb0f86))) (q (q (w 0xb0e2a9822b0ace 0x2882086c3c30219 0x187c3e3453588b6 0x16cc17947c38f86) (w 0x28862d0826690b7 0x28e62ec81810995 0x149a326c5b30c99 0xa1c4164a3b8ab2)) (q (w 0x135251ec1dd0f5e 0x180c4cc44d58ae2 0x15e02b81629333 0x266630689990c1d) (w 0xb9a09dc2210275 0x17ec09d4a3f83aa 0x25e01380968277 0x26b2495c4b11255)))))) (q (q (q (q (q (w 0x15dc08649ad8956 0x17862fa85e0821b 0x193204dc5fb0135 0x157c4cf464d8aee) (w 0x152e2b4854a933f 0x2662520c5f90951 0xc9449849998bda 0xdd619283749263)) (q (w 0xa2a0f8c5f503e1 0x774143428b8416 0x284e2f68a12850f 0x20da123c5e1048d) (w 0x19442c45e18aae 0x183c3018a209487 0x16dc2e94a458c1a 0x18044f54a4788b6))) (q (q (w 0x1b52524c60d10fa 0x179c18d4a4b88be 0x76c1754a4d8bbe 0x2946191889a949f) (w 0x238a529c5ab0225 0x22d437c4a558be2 0x25561938954916b 0x1c8e38180df0e45)) (q (w 0x1de252bc7cf0ee1 0x1f3e3e78a570aca 0x134649f84d11451 0x1de249fc5db0c15) (w 0xbca514c5650ade 0x295e2ef86010c9a 0x209a52cc5df10e5 0x192c4084a319462)))) (q (q (q (w 0x17c44c082668c97 0x15942aa87e29303 0x1f842ae881c94b7 0x176c306481d94b6) (w 0x156c3f14a5b8bca 0x1804304455b8fd2 0x29762da85d28fc7 0x21da52fc029091d)) (q (w 0xd9415dc37b0576 0x20ec2bb809090ef 0x4cc36b4a618dce 0xaf41bd4a638ff6) (w 0x299e25b876694cb 0x29a640d87ed0dce 0x29627c80a5036d 0x285e1bc8a1706fd))) (q (q (w 0x93c4b6827d0401 0x1fe42798832849f 0xb3c2398a5c92db 0xd1433542cf948a) (w 0x11fc3314a5d8682 0x49c432830906b2 0xaa44fb81b494d7 0x12620dac43b0872)) (q (w 0x2c1e84439807a 0xe942a685490882 0x180c30084950b1a 0x15d428e85ef0bbe) (w 0x17242f143d189be 0x341c0458d9112 0xe961d383a50016 0x18343b085a507a1))))) (q (q (q (q (w 0x18dc14243a78c1e 0x19342b98760850b 0x10fc22284c10a8e 0x132421187f90d92) (w 0x11bc52d8197033a 0xaea1e8c71b0c1e 0x6744c1883f1402 0x15e092805688df)) (q (w 0x496307846f0929 0x2760ee81d50139 0x49c184843914d5 0xb7616e86bc8873) (w 0x17bc39581250f5d 0xe9c1968a1688df 0xc042f7872b1036 0x15e416743a788de))) (q (q (w 0x19403087810dce 0x11be09388c6859f 0xf342a8844700a1 0x15ce3208a5c80a3) (w 0x1ea22e4c12f1325 0x2c003800d0702 0x146c36487c908ce 0x1c5a2f1c4b90b9a)) (q (w 0x168451647179402 0x1f26306860f0c06 0x20fe06c80e70c81 0x1fe2444c3ad0f51) (w 0x20fc52e417d82fa 0x21f40be8196907f 0x34441f871b1416 0x17b426a417d8fee)))) (q (q (q (w 0x17542d08a00918f 0x9840fe499386ee 0x29542f38299109a 0xc9c2be82f705f6) (w 0x162a426c5ef09ce 0x188446140e781ce 0x27de2f787c89187 0x28b62aa855d1465)) (q (w 0x7040af80d110f1 0xadc353870b08de 0xade3a485ef0c1e 0xba2237c12d12cd) (w 0xb9451d4a33934e 0x21ac2ca8a330462 0x183c09081c102be 0xadc3c0846f13c2))) (q (q (w 0x16fc28185ef105a 0xade310874906e2 0x183452d821714b1 0x85e2f78579148a) (w 0x8c424880d10f95 0x85c3c085ef10d6 0xade3108503056e 0x1b9a172ca510f5d)) (q (w 0x27dc15b49e18266 0xb9215bc1771186 0x20b43c0874908de 0x1b9c43b8a4485cb) (w 0xb943858121114a 0x17bc3c0846f0f5e 0x1262172c749105a 0x1fb41db8a03025a)))))))) (q (q (q (q (q (q (q (w 0x1d2424b84e50976 0x183452389e69467 0x29562f7887d148a 0xb3451984c30b02) (w 0x20b4281849705ca 0x188446182b713ee 0x1f2c0d887cc85cb 0x183c43585950462)) (q (w 0x17bc25d87ed0ade 0x6c631087810a06 0x15dc52282bd14a9 0x17bc24b81b10986) (w 0xb9446182b70a06 0xb9446182170c42 0xc941bb41b182ee 0x177c4934217859a))) (q (q (w 0x21d44108a5b1302 0x85c4df870a856f 0xb96237878109ce 0x126410183b1056d) (w 0xb9441687970612 0x4b63cb8503025a 0x1d2409687570f5d 0x125c3cb88c309ca)) (q (w 0xc1a096c6210362 0x4b40bb42b7869e 0x1e5c437884c825b 0x1c2c09388a485cb) (w 0x82445e87ed05ca 0x85c09987810dce 0x11be3cb850308ee 0x7a619281e905f1)))) (q (q (q (w 0x1c2c49482e50fd9 0x28b42818477118a 0x179c0f487810412 0x214c1b183690532) (w 0xa663cb85ef08de 0xa64172c86b104d 0x214c2f381e88533 0xb341928217143e)) (q (w 0x298403287ec83d3 0x49c45281c702c6 0x1e0429089550e16 0x1cac14c882d05ca) (w 0x17bc3cb81e9048e 0x102c06181fc8533 0xc7407189970212 0x7a414c87af138e))) (q (q (w 0x17bc30287971186 0x4b431586210362 0x1415f412d82ee 0x6c617782e1092a) (w 0xe920f4ca010451 0xa6634987e70c02 0x1caa172c6010d25 0xbbe06880dd024a)) (q (w 0x1f32205c5e30e15 0x183c2ca8495070e 0x11be2f787cb01a2 0x1e343bb880f144e) (w 0x280450344bb825a 0x183c30685a10c06 0x12ec2f1832d0bde 0x174225dc5ef142e))))) (q (q (q (q (w 0x21ac25d44e5888a 0x139e311881a8977 0x11bc41347e78f72 0x11ba426c8ab0f02) (w 0x188c3b687bb0586 0x12ec1a584bb109a 0x11be2f186f48587 0x22f2161c86b0585)) (q (w 0x231440844bb8412 0x290a426c7a30eee 0x19343ef84c3134e 0x20543d186ff109a) (w 0x180418e83270b3e 0x1d7452d860f0bbe 0x1ddc2f7849710ea 0x4b440d86230f72))) (q (q (w 0xd6c183464d8586 0xc741cc81fc909b 0x19321ccc2d501c6 0x1f243a4464d90d6) (w 0x1fb403281630372 0x16c4089882d14ae 0x49c21282830d1a 0x1c2c17989810d82)) (q (w 0x209c39586310f5e 0x16fc09686050f02 0x20841cc8371048e 0x21d43008a5b0bde) (w 0x2134505872e8227 0x214434b876b024e 0x21d4300875d06e2 0x1bae50586ea8e5f)))) (q (q (q (w 0x1d7445787050faa 0x167c43a860112aa 0x1f2439b476b8c1e 0x21460058007001a) (w 0x17bc1fc84850929 0x58402f80ce890b 0x6a2067c1271486 0x33a0d4c5ef12a2)) (q (w 0x16fc30287d50ac6 0x27e43e48732914b 0x6a406888a50e26 0x1cbc12385670ed6) (w 0x20841cc860f0b3e 0x34445247138bde 0x11742db85d3090a 0x1e9412c8981065e))) (q (q (w 0x44c39787130e02 0x17bc410839912aa 0x167c43a86010c06 0x44e32682c30c1e) (w 0x1934205862308dd 0x158c3f643998226 0x1cac0e2816300ca 0x91c09387810f8e)) (q (w 0x45409d882c8817 0x6fc0b183b70e92 0xe1c3f680651146 0x17bc43c8495096e) (w 0x11be02f8a688277 0x4ec068816500ca 0x1ebc0e2898105aa 0x209c3e387810e56)))))) (q (q (q (q (q (w 0x4ee41082470816 0x11240e180a30da1 0x25c032866502c6 0x158c24a87b3070e) (w 0x260412387150bde 0x1f5439a81271042 0x1eca04bc6230ace 0x25c0688a430ac6)) (q (w 0x188c3b682c30f32 0x10d430440978c9a 0x16d42fd85510bca 0xedc1d887bd0442) (w 0x12dc1c387b31146 0x28e2f78879092a 0x5241b58a4d0c19 0x27e435c8735043e))) (q (q (w 0x28c06880f50212 0x1c542b38981012e 0x4ec311876d0f76 0x91c09685ef0732) (w 0x44c161864d1042 0x1f543d1409790d6 0x183c4fb86a70e7e 0x23bc45e40a39036)) (q (w 0x2192089c3b70932 0x28c04b413b9352 0x28e09687e7025a 0x22ec15c86ad04cd) (w 0x15fc2cc85e50c06 0x7161dd82988293 0x87e31f86011409 0x1fb4110c5e11059)))) (q (q (q (w 0x27fc2e98579104e 0x109422e85b70b62 0x18c4360868d043e 0xdc42df812d0c0a) (w 0x17bc5228283059a 0xa0e2f7872c843f 0x174214cc5ef10a1 0xa0c14c859f08ce)) (q (w 0x1c3c0d842c3859a 0x1704170824f0192 0x17bc30086090bd6 0x32443e82988193) (w 0x16d4150835f0bfe 0xb3424b87d50586 0xc042f78a4504ca 0x6c60e186868193))) (q (q (w 0x292214cc0dd05d1 0x87c4f980c90bde 0x2142064c0970146 0x18042cf89eb0faa) (w 0x32443a860f0142 0x87c2f78a45059a 0x1d0a050c0970146 0xaa40548739106e)) (q (w 0xc241a786170406 0x1f54375812710ca 0x15e42a989ff0bc6 0x16dc166845d0ba6) (w 0x1cca054c5ef148a 0x1e743d388cf1416 0x87c4f980a90de6 0x27fc22e85d30af2))))) (q (q (q (q (w 0xb342f78a450b6e 0x28c04b80a10bc6 0xb3c1db882c8143 0x882054c1bf0932) (w 0x1d3c2e885790b56 0x119c30486030572 0x1fb414182f30b3e 0x3262b185ef104e)) (q (w 0x15e42d585e10f79 0x180c15c874f0ba2 0x3ac2cf84670c12 0x1eec2f787b30506) (w 0x32606486230ac6 0x13e43a481210151 0x1f1c3f686cf09c2 0x158c2f1870b0bde))) (q (q (w 0x17bc28488888153 0x1e6444087bc81d7 0x10fc39a87d5119e 0x1bd436784f9088a) (w 0x188c3d980a90bc6 0x2842b180c90152 0x25c0e280a3012e 0x205c30f881a812f)) (q (w 0x28e04b812d0143 0x1a8c00583810919 0x146c39680ff01de 0x2a62f784b910f2) (w 0x1f2c06880dd13c5 0x12dc06740c99046 0x3444fc848d0f56 0x6a43938765063a)))) (q (q (q (w 0x3243c982470eba 0x1df441187071236 0x6fe22585ef0c0a 0x28f210fc9e70c19) (w 0x37439583a7024a 0x17bc17187cb01a2 0x12dc3f642218e16 0x34424687af1486)) (q (w 0x1d740d48765063a 0x1c2c10f82210f2e 0x6fc30f8781104e 0x2a4225812d0bde) (w 0x6fe24b80970146 0x1f0a10fc8fd0e15 0x168c30742a9925a 0xa0e14183370573))) (q (q (w 0x18fc30082b905e5 0xaa40df82830c3e 0x12e436441bf812e 0x1d1425b84288507) (w 0x3443d589f9019e 0x1d740d48727063a 0x1c1c0648793048e 0x112c302877d1046)) (q (w 0x11bc42c40cf8506 0xc7406887af1486 0x8843cb875d0352 0x187c3c088270e16) (w 0x112c1548283019e 0x28c04b812d092e 0x25943a240cf837e 0x4b618087d5065a))))))) (q (q (q (q (q (q (w 0x6a60b081151269 0x34406e81250e4d 0x4b43d58a010352 0x179c30785a50f26) (w 0x183426f87e900ca 0x4b6383877d0bde 0x1542110c5ef0a9d 0x88e2dc8223079a)) (q (w 0x1eac0f4c31d03d1 0x10141118829118a 0x4b4110810901ea 0x177c2f3860304ce) (w 0x183c3068a5b0b4a 0x17bc3be87071076 0xcb44e5412d8506 0x6a2161c30110ca))) (q (q (w 0xb0c3d78a0105de 0x16942f385ef0f2e 0x137c3f680650c1e 0x6a63c0870b0c7e) (w 0x20b446281e90f5d 0x42407a86bd0446 0x169413381a90442 0x17942f386030c1e)) (q (w 0x1e04385863f0bbe 0xaa4141812d0c3e 0x28c04b81bf019e 0x3d6431855a819f) (w 0x18fc30188570275 0x28c06780a9043e 0x187c51b40a9812e 0x33c05481099406)))) (q (q (q (w 0x4ec08440a9812e 0x180c42b8283043e 0x28c05485ef0c1a 0x25c15480cf012e) (w 0x28e062810a812f 0x2a625b84630a21 0x33e07586a30a35 0x17bc075c3a50919)) (q (w 0x11dc04b82888213 0x4b623b80970fe2 0x1d341c582751379 0x15940ee85931372) (w 0xb543ad81128353 0x11f40d48789063a 0x17843cf86150b5a 0x1fcc3b986050976))) (q (q (w 0x5f2089c477012e 0x14f417582e70b92 0x1cea0bec47703ba 0x1ffc0d4c7d50f92) (w 0x5820dfc09708ee 0x4841e881e981a2 0x25c37d84971142 0x270439d422188ee)) (q (w 0x77411d82ab0442 0x11dc04b85fb0ee6 0x88e12e87888443 0x294437d80650442) (w 0x1dcc2b281bf0f3e 0x1fcc3ff81130fea 0x11dc3ed812d0b7e 0x5f439d41bf812e))))) (q (q (q (q (w 0x5f623b87730faa 0x294437d80650441 0x6fc436817d0f3e 0x15943ff81130fea) (w 0x11dc3b987f30fb6 0x44e2df812d012e 0x6fe3da86230ffd 0x44e04b84770226)) (q (w 0x1fec11dc61f0ffd 0x25c23b81130507 0xa262d085d08227 0xedc43286170a81) (w 0x10e4070858a8587 0x1bec16188650c32 0x1cec49886810f12 0x1ffc31187b50faa))) (q (q (w 0x8ac2b28477012e 0x188c4f987b48587 0x25c161879f0ffe 0x1f6c089828308ee) (w 0x44e23b80970fe6 0x16d4161c8211301 0xedc2b78544859f 0x11dc3b987db0412)) (q (w 0x1a7406042e1812e 0x1dcc3ed856f025a 0x130437d809708ee 0xedc170879f14a2) (w 0x1f6c24b8a230fea 0xa0c23b80970226 0x25c0df809708ee 0x1f8c3fc42e188ee)))) (q (q (q (w 0xb343a785d508ba 0xbbe2f685990afe 0x4b408984770506 0x11dc0df809705c2) (w 0x82405f4113812e 0x1ffc0be812c817f 0x5f604b84770fe6 0x1ffc0be886d0351)) (q (w 0x1d320bec09708ee 0x1dcc0d4c1dd1106 0x298a170c09708ee 0x17c36b82cb1402) (w 0xb843fa85770442 0x294437d846d0b7e 0x4b40be879f0ace 0x11dc3b987f30226))) (q (q (w 0x5f43cf8223012e 0x44c2be809708ee 0x6fc04b84770506 0x19aa0bec477012e) (w 0x2194105864106aa 0xc8435a879f017a 0x12fc127807100fa 0xe1c10183b1077a)) (q (w 0x78c292869b0a82 0x125c171874d03c2 0x16542c082cd0fee 0x8863f985550df6) (w 0x264c39d87d50f3d 0x8843c483251262 0x16ac2c084e908da 0x1fec2e682cd13fe)))))) (q (q (q (q (q (w 0x1ffc31187b50c3e 0x25c089812d02fa 0x1f5439d422188ee 0x14d4353879f12da) (w 0x1d3c2e682210fea 0x1fec166858109d2 0x1ffc311861f0f6a 0x44c23b8097092e)) (q (w 0x6fa089c17d025a 0x5f4089828305de 0x25e04b8477025a 0x14d2089c9f10a85) (w 0x26142d3412d8aee 0x6fe193890c82fb 0x190a02dc05b0235 0xdd208dc0e101aa))) (q (q (w 0x1f1c3958797020e 0x106c29942218e92 0x15743f64223883a 0x15743c3424f905a) (w 0xedc45942cb8f22 0x326064879285c3 0x283a177c86f0e15 0x23c40b9835f81de)) (q (w 0x4840dc816286d7 0xe6613282c286eb 0xe9e1e2857b0a99 0x2921dec4ab0941) (w 0xe3401c43cd829a 0x10162d9893a87a3 0x27f2103c205040d 0x187c406440b8bb2)))) (q (q (q (w 0x10d623b841b9012 0x1fba21cc5ed0b4d 0x11d42588445812e 0x112e28a8403080e) (w 0x1840b1833507c1 0x112c23688330fb6 0x1bec36b81bd0892 0x175c30643358a2e)) (q (w 0x2ca19ac601066a 0xc00e80ad815a 0x98413c827f021e 0x183c2f685a70ec2) (w 0x1cec19a86490c1a 0x21d40bf8403080e 0x2254222427f8c02 0x1a4c3fd427f84fe))) (q (q (w 0x12c43ed89470ad6 0x145413f80970fde 0x9fe300863f0c02 0x25c300863f0fdd) (w 0x112e30f87fa866b 0x59403086d70c92 0x21d43c480dd0ffe 0x11cc141446f8fb6)) (q (w 0x11bc0e185170dae 0x12c425586fb0e36 0x1454300827f066a 0x12e4259844484ff) (w 0x5f213fc51504fe 0xcd6306860f0bda 0x11be45385250f1d 0x1da2242c61f1011))))) (q (q (q (q (w 0x6e40b2806513e6 0x12ee3c387310e22 0xbc204814f01a5 0x18342f683a903f6) (w 0x98c19c833d012a 0x17f430084030316 0x28040d5826681a7 0xcf636581648357)) (q (w 0xcf436a896b0ee1 0xf4c41081aa867b 0x32c0c480cd0952 0x11d404280d30012) (w 0x21c2fe8403080e 0xf4a042c60110ea 0x2418685870566 0x62c52d837b0bda))) (q (q (w 0x98c163860d0b1e 0x276c0be40cd84c2 0x12740668a010c1e 0x23e43008403080e) (w 0x145c4f980850c92 0x145425984ab0962 0xcd2066c4f10d3e 0x192406684a9061e)) (q (w 0x1804201808511f2 0x12ac25985fd0d3e 0x13c428b85150962 0x258c1bd408593e6) (w 0xa9c2c68724819b 0xf4c0668475008e 0x5340db84a90092 0x100c203818706ce)))) (q (q (w 0x28041bd40478bfa 0x2b2024c32f0b42 0x43c00e83650006 0x5f42d3808f12c6) (w 0x17b402484750d86 0x5fc30781810c1a 0x100c2038047010a 0x12cc34f860110ea)) (w 0x145c28a84b10956 0x4789e2 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289377796),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,981897982155915292),(8,468396903785209861),(10,8412530502476195242009),(11,9297992278594801811480),(13,414377897445457925),(16,586853704731496090487578239174),(18,98967322140813),(28,58830852235332),(29,57181517045767),(35,9335065931624144707767),(37,74357498236005667501695111),(38,1108007568621101191),(40,609136323133350497794323972231),(43,391835709717291015),(45,15089828488003660734473),(52,6383334645262242160775),(53,30239120154649),(59,65289853509024612403519621),(60,9297920205609078169724),(67,954862087519273109),(68,8781695141208057897161),(69,72846340826363998915141768),(70,8043748802220925706372),(72,76473450466214450725904529),(75,2072663),(76,869292043318198288),(77,8892375605650314944687),(78,17614035657403322253988199937570127876),(79,981902380337037398),(80,16107962464),(81,6641530511650326749316),(82,8301967182756440096913),(84,1013431976244912329),(90,972895730502393991),(92,8301967175058919112840),(95,32040371606481295364235305),(96,3837283095438648746009),(97,1139543212245393585),(99,896324638145159302),(100,76473413554700354488442905),(103,9335079445721628975304),(107,3837386668332527419400),(113,1139516820879220900),(115,55528894210053),(117,9003042552146193719502),(122,131956832010345),(123,7969898764533234868357),(130,972894630990553221),(132,9335083945472965648590),(134,1085494517682479270),(136,972894630923444372),(137,72846340857877095504470054),(141,1842001386330562566),(146,76473561061106101345558676),(150,1085494517682479280),(153,132504104714385),(154,716156463525953662),(155,689133764974985270),(157,869291490944671769),(164,9335183037310023884969),(169,963857191877664901),(172,108312969494662),(174,134702322122836),(187,1572961),(188,6383316630863732703379),(190,8855504633850288939198),(199,463926292258414633),(201,1040453574143418569),(202,5866771763604195762316),(209,604184865318429938479321612437),(210,76473634987720376200257734),(212,1139467337351995433),(216,328778717394550801),(218,4239536171769933726358021361344654),(223,972894630453878937),(226,1139543212245557417),(231,132506252411085),(232,125908511531209),(242,88255274563517779733061636),(243,5922721126927988574507789111590916),(244,81915294171144),(248,70126147101307336226414761),(249,69218825511269061470003365),(259,262460819782225059435908317188),(262,56628539998215),(263,10846928735012546469894),(264,10847144917140509089798),(265,10847144912193109417990),(266,7010591510958125162646),(267,1085473625820537001),(268,7932928714643804070023),(271,16107372568),(272,64381535461464658292228124),(273,9003056068993060839629),(275,609136625549358428175966994566),(276,609136019684333933976354177192),(278,869291496649506846),(280,15302656100),(281,118761551470739),(285,14228004948),(290,1040449724912705683),(291,139102516584605),(294,4888516330822665503396764843049092),(295,126457259999337),(297,132506252411025),(298,8301940157861751627911),(300,1026940575633997924),(301,3984965149810598518789),(302,9335079428127228076200),(303,307041168638452088749129244700),(307,12483674284),(309,7969961814929628668051),(311,1040449725718405270),(313,37480832969667857997201445),(314,57181383139373),(319,1139534415682822228),(321,16107864148),(322,2109623154869799301617614323761156),(323,463926290647785513),(324,9335137999663073198253),(325,468430989786751023),(327,3691372559),(328,13503584177088541343783),(329,972894631259349140),(330,57181517373487),(332,32988905840665),(334,12953444519),(335,981897982156251301),(340,1966272),(342,16912466017),(344,1108007568553852951),(346,8412697195593711812805),(347,12818243606),(348,16980418765),(349,1139544859096891537),(351,1067478469435760772),(353,139104395632814),(357,1035937877538447412),(359,1139543212916793525),(366,824257147093155966),(368,31435871731112847029379097),(370,139104396026075),(375,671105619348324376),(377,119860593524862),(379,101167217803412),(383,1139516820946329748),(385,13422567496),(389,2064481),(392,855785096552431766),(394,74356059178275094828253334),(396,75564874290398735776342173),(399,16913006719),(407,132504104681649),(411,1080983771162443888),(413,130618134431408136),(414,7379454313388203778068),(415,9224227823600260079763),(421,12886376500),(422,9335079421529151479956),(430,959376134184804486),(431,64381535583108583180501118),(437,534854479060341769344822452350),(438,262474421489161483201370275844),(442,391830211957825544),(448,108311694327940),(449,109411205955716),(450,574473094970082798742581878982),(452,262470492295739760873408970758),(458,16980541619),(460,139104395681973),(464,125908377215124),(466,1031444175731146949),(467,74357461319993474833260710),(468,1026937276964864197),(469,954875284611965060),(470,1026932878649892996),(471,1026937276964839556),(477,1139543212245508265),(478,9076811516241478590662),(484,72846303896839356083912840),(486,68010010385624174936973457),(488,481942341511979081),(490,1035945575865442438),(495,3837377677628094857224),(499,126457260343401),(505,65289669010057028514799751),(506,12953567281),(507,2150190451166623586725042732548100),(508,139100368961684),(509,57181517520975),(510,1837526928123871308),(512,112709740839044),(514,74357830281905344760897734),(516,120406322233476),(517,1103486374861070493),(520,981886983952621719),(521,139095201062980),(524,1013428677844263113),(525,16107880534),(532,1013428677307343007),(533,1035950524204638342),(534,7969862727489610219653),(537,11275083816),(538,16107880533),(540,9335156015163040694444),(546,139102583947348),(549,131955623452756),(551,468429892825489476),(552,9076770979995400462489),(553,4169432575156343218193),(554,74357424381469331073187974),(555,277330608876325199904686833680),(567,68916151226370660313505844),(568,900803498021822473),(578,131955757670486),(579,972878684850651271),(605,4056959820900496028465888021913620),(611,959367887847833753),(614,73753367372096930460377261),(616,131954818482281),(618,9003096605238333579428),(619,2150168177918503742550628840448004),(621,125908578640073),(623,125909182619849),(625,1099002018566676628),(626,8892393615649570152624),(627,15033172033),(629,131956697792617),(631,454914145604149268),(640,56631627399206),(642,123709354016969),(643,132504104640681),(644,134154915848325),(645,9002898418264070848646),(649,1013428127954239647),(655,1013428127551529110),(667,1062977070777794724),(668,3837283095438648614929),(669,9261364533069014925476),(677,454910296507981865),(689,132506252386505),(697,262461726402811794713726730244),(702,1139543212245459137),(705,4665518777507808689520197888180360),(709,55528894136325),(711,131957436039342),(712,238708374383042582),(715,13429788193594314162220),(723,1080994217999302828),(724,1135037413527748780),(733,100067639189659),(734,131407076245678),(742,132506252288153),(753,1139543211977121945),(756,72846303919357355160314006),(775,2072812),(777,46733271146521),(790,131957302001805),(793,213856219611140),(794,571987391796207641),(795,216055242866692),(796,218254266122244),(797,106115221545127),(798,277330607695589446404865884176),(799,16980590805),(800,222652312633348),(802,3837377660034230853670),(803,8191327264458348347540),(804,132506252460177),(805,1035953273654026336),(807,1040450275608412310),(809,15101198431),(810,15101313105),(811,3350817),(813,3252517),(814,3186983),(816,3252519),(817,30829305680793252013326340),(818,3837283095438514528281),(819,1783483730447679532),(820,1040449724912705686),(821,1819512527466643500),(822,609139345669368582630597296297),(823,9334507411593541099561),(824,70125630596977422077821064),(825,106115221553215),(826,69822679605273),(827,1080994217999245484),(828,16912908340),(829,9335137996365948010660),(830,1108004270018715783),(831,311992928795602618697247981598),(833,3252549),(834,9335137999112780685444),(836,3252551),(837,1139528917520589001),(839,1139528917520195737),(840,1783483732595425356),(841,139105000104165),(842,314468809833471633321831620652),(843,981897982156013608),(844,139103322177741),(846,15101263953),(847,1139534415481462938),(848,74357129233564151653220484),(849,1139529467276435661),(850,8781695141207319584934),(851,9335137999112310808745),(853,900800198816596040),(855,72846340934460285912645768),(857,7969898764532966408327),(858,954843394345042004),(860,864771401797632064),(861,1134987379439861884),(862,80273342496894),(863,1080944183911415920),(865,1080994217998917780),(868,15101264079),(869,756683907134595081),(871,132506252460239),(873,657604719426961424),(880,981897982155816976),(881,30239858483238),(884,810733705034899477),(886,56631627014151),(891,684627416702812184),(898,981897982155882520),(902,711654505246302225),(907,8523265057949247438998),(913,8486204919017993052181),(918,16980541659),(923,711649014467035166),(933,8892393620598848618670),(934,59380540940324),(935,9335137996365679403184),(936,12953518129),(937,869264004831690776),(938,123709488226505),(939,132504104657077),(940,3726625152843020312601),(943,463926291520102436),(944,1139542662422175892),(945,16980336821),(946,16980222149),(947,123709555286161),(951,819735405523927094),(957,91816201084998),(961,12080390196),(962,981897982156111924),(973,1035947774888738918),(980,139102718173380),(984,1008886589873487968),(991,8523224525002509721750),(992,7969961814377993674887),(994,16913006656),(997,55528894308372),(998,3984965149812410720297),(999,125357748715625),(1000,8560329705973257527462),(1001,106115221495967),(1002,69824827285535),(1003,8892344063958369771673),(1004,14647138180724011745284),(1011,15033958496),(1020,981901280825409620),(1027,1040453574210543766),(1034,1008926177124515936),(1038,126459139653737),(1040,16980517037),(1047,16912449633),(1051,495453140528324681),(1055,32038784961280736659415046),(1056,463922444504735766),(1057,382835107532316694),(1058,21103644616109065870213369427272974340),(1059,1026930674659663941),(1060,47832917008415),(1061,968391031027835033),(1062,69822679605270),(1063,8744711522236567945300),(1065,106115691282591),(1066,977365238222078024),(1067,106115355779241),(1069,8892407130847169839230),(1070,1098997070630068425),(1071,371426746689951715474949980184),(1072,8191327264457543114887),(1074,47832917008409),(1075,2064624),(1076,139105000128621),(1077,16980517093),(1080,1085473625820561577),(1081,74357830281905344559308966),(1082,16980590773),(1083,9335151485721265954961),(1085,105015844151461),(1086,16980517069),(1087,238707824627228694),(1089,2072685),(1090,8302007728899599098006),(1091,1085491220154327241),(1093,7932928714643804045462),(1094,1040445326731427912),(1095,10846928735012546469897),(1096,8412679160296561352741),(1097,968358042658701438),(1098,1139531116677685405),(1099,125357748371561),(1100,9335160520960953245874),(1101,132504104665271),(1102,8412616123095850721344),(1103,833265998501306502),(1107,8412616116498780954676),(1108,8412616117598292582454),(1110,9076897086831811059890),(1112,46732801245209),(1114,7379400274594278998037),(1115,7379454324941129851014),(1116,3136194219649335025689),(1117,9335097462319832473769),(1119,3800308532600386084889),(1120,968391031363379333),(1121,1966177),(1122,463918594066292761),(1123,9335137998565105508516),(1124,3726571094801937383449),(1125,7674638263315883761806),(1126,120407194837140),(1128,1085498367650930864),(1129,1026918033095172228),(1130,1026930676807311390),(1131,15033409632),(1132,9076811512942943658182),(1133,9076811514592278274246),(1134,972895730301067411),(1135,468429892288585764),(1136,8301994201055266766984),(1137,9003038031501988372648),(1138,972878685790216327),(1139,123709555318985),(1140,132504104665247),(1141,1085491219751690447),(1142,123709756735703),(1145,106115221414033),(1146,8523251547150365376687),(1147,16912678936),(1148,106115221610641),(1149,75566755925857045056839837),(1151,101167217582213),(1152,102815008792724),(1153,138551418560681),(1154,16913268832),(1155,138552693219412),(1156,138553901178982),(1157,12214837302),(1159,58337533813963676439658654),(1160,124806919266468),(1161,138553498525792),(1162,8302021240249378193558),(1163,8892371100950437871782),(1164,3837283095438514528273),(1166,14228103252),(1167,1139534415213011140),(1168,3837377660034230853640),(1169,999917878961578119),(1170,8892402627797768069296),(1173,1040455223679312073),(1175,1013429776952729733),(1177,12080521268),(1179,138550545735732),(1180,16107601972),(1182,9002984002597694808197),(1183,139105000063203),(1184,139101174407337),(1185,125355601207437),(1186,1026930678417924150),(1187,1026937276695650388),(1188,16912449601),(1189,2064449),(1190,1026930678283706420),(1191,1135032463845720169),(1193,124808865546388),(1195,3911092592480805240836),(1196,262473817100029646078455365636),(1197,90716689440836),(1198,55617265892057517652615236),(1199,16980566260),(1200,1787959290313760772),(1201,106115355779217),(1202,106115221520543),(1203,56628540153878),(1204,999917878961954963),(1207,65289927187904617560326279),(1208,3136194219649267900441),(1209,954848886466486293),(1210,34088551653395),(1211,954848886936477721),(1212,123709488234649),(1213,869299739899117598),(1214,1098984424232886436),(1215,247715573772001300),(1216,139100369043628),(1217,130303739011220),(1219,1026932878649893029),(1220,8560329705974398263431),(1221,117111478493317),(1222,7969952820925856006277),(1223,117111143178373),(1224,56629010030633),(1226,81915763957782),(1228,16980418734),(1229,139625333820366856),(1230,382835107062530056),(1231,463901001410486280),(1232,7932924193449842868350),(1233,34088551702553),(1234,7859209275848755560580),(1236,12953452607),(1237,14610298739071461736477),(1238,1139534415213011077),(1239,1026937826452086941),(1240,3394583752918373408805),(1241,9076901570639759335590),(1242,3837386685926861103145),(1243,3837251556495415607321),(1244,55529364168745),(1245,1035941177416278159),(1247,105009199374361),(1248,106115154444447),(1249,391843405828792327),(1250,8892402629996791070865),(1252,184661330094096391),(1253,12953518143),(1254,11275313192),(1255,131953610186806),(1256,72846304040972138493558980),(1257,1139516820879220884),(1258,106115020226713),(1259,7121271931960679497736),(1260,74357498236005667501957255),(1261,9335083931727325225110),(1262,2576128480483544409433133333757958),(1263,7969862735186191630484),(1264,1085473625820086288),(1266,869294244891926676),(1268,9003096605238333579460),(1270,1135026966690889852),(1271,138551418609845),(1273,12953510057),(1274,8264952076524132671509),(1275,1139543211171651743),(1277,16980418625),(1280,106115691372716),(1282,1139543211507302526),(1283,132504104714426),(1284,702645113209921557),(1285,132506252337311),(1286,130307229204685),(1288,828761848245624985),(1289,9335178527110910640287),(1290,328776518169952263),(1291,139104597057720),(1292,8191223658023794983062),(1293,1139516820946329759),(1294,106114684649631),(1296,1139543212782207150),(1297,9335137995816192082120),(1298,76473450430185653706457184),(1299,1026943871617933408),(1300,125355600715849),(1301,131952670654569),(1303,981897982156275784),(1304,126459139047529),(1306,572009385317294105),(1308,1103503969194827933),(1309,486445391383175204),(1311,32988905971753),(1312,1040453574143295638),(1313,3210062261837581459476),(1314,139104597450926),(1315,8892375592454497632431),(1317,8301976199304294498320),(1319,29139809763333),(1320,132504104657049),(1321,1076416942568824873),(1323,626473528865954336380101927038),(1325,2072803),(1327,972894630655074437),(1330,132504104714415),(1331,123709353959569)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1968621,get4 s1968621 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1968621 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1263c484770f15 0x2802042c5d71365 0xc8c1bf837904f2 0x3943e58774811f) (w 0x11dc40186fd13e6 0x17b404788750092 0x183c300863f0c1a 0x11c31f8445008e)) (q (w 0x27cc12e40478c02 0x18ec4af83128093 0x28041bb80c305a6 0x23e407182d503ea) (w 0x126024808f863a 0x1282056c60502ba 0x23741c040cd8782 0x33c34580b5011a))) (q (q (w 0x11c255891f135a 0x374092871c819f 0x1f2c069c5ef01a2 0x1e2c37e87751006) (w 0x13d436740cf819e 0x1b0c21187f9024b 0x37438d860f033a 0x1e243f987cb01a2)) (q (w 0x33c3f786fb0ee6 0x33e0238097015a 0x57627a86cf0895 0x11c0ae82b90ff1) (w 0x33c04b87ef0ffe 0xef44b486a082bb 0x12ac4d6810909ea 0x1b3c242417f8bfa)))) (q (q (q (w 0x62643b89988303 0x17b40b281bd0db2 0x1cf43c586fd01a6 0x34e023817f09f2) (w 0x19436c8a670fb9 0x60440641ab80be 0x1bf43ba81ab01a6 0x27a069c04702fe)) (q (w 0x5740bf80d30572 0x25c02380ad019e 0xe3429240ad93e6 0x34e22085d0819f) (w 0x34407289d30f15 0x17c4024415d88ee 0x1664242404993e6 0x1dd43e58803101a))) (q (q (w 0x574024878b13e6 0x2b423b860f0dfa 0x13d425880cc8093 0x1d041b383cc819b) (w 0x5940e181b90dba 0x1f84032872101be 0x1c043e586f082bb 0x13dc32a417f8dde)) (q (w 0x1f2c25d87870eb2 0x2b412e86e902fe 0x145a0c0c9f30092 0x1d0423481ab89ee) (w 0x5940e181b90dba 0x1f84390825900ca 0x1ba40bf80470302 0x27cc02480ad04ba))))) (q (q (q (q (w 0xace1c68412854f 0xb1e3e787710ef2 0xb1c0c0815d054d 0x2b402486e902fe) (w 0x3220aec9f304ba 0x13d436780c98c3e 0x96443e80c88303 0xb1c02388270302)) (q (w 0x27cc024825d02fe 0x1f2c23740c9815a 0x1f3c05682c70192 0x183c2ca89f304ba) (w 0x1c1407287848193 0x6743b08423024a 0x57430780c901a2 0x27cc056804704ba))) (q (q (w 0x53420840c98092 0x280408789db032e 0x1204023800d000e 0x2b44f9808f0092) (w 0x180c30785a50b46 0x24a087c5ed0c1a 0x10440cc81970046 0x117c21b84a9029a)) (q (w 0x180c08784f50a2e 0x183c30685a30b4a 0x17b402485fd008e 0x1b1443f86c68047) (w 0x53410f815f0e1a 0x10dc2fe84a9022a 0x1ba4092851708be 0x3242f6808f0046)))) (q (q (q (w 0x12427a80ad13e6 0x1b2c2388770821f 0x5fe10f816502bb 0x5fa0c0c2b90e09) (w 0x166400786e10386 0x1ba40c0860f0b46 0x8c023810f0312 0x27cc06485ed011e)) (q (w 0x5344ed400f815a 0x3c37884bb06ce 0x23c02480230dd2 0x2b44f980c90bda) (w 0x1fb430f87e8801f 0x1c640dc87388047 0x23e0af816100ca 0x2b62688a2307cd))) (q (q (w 0x1b4a02fc05f1335 0x45439b805f0ece 0x23425084a709ee 0x1a5c005800d000e) (w 0x27cc02388e70eaa 0x12400784b10bfa 0xe0404689d08193 0x3400383370f36)) (q (w 0x239a087c4b10016 0x124007817f8962 0x6043aa87048303 0x11c024800f0192) (w 0x12621a8282801f 0x3263ba85671005 0x11dc04f85fd08a1 0xe041c187a90ff2)))))) (q (q (q (q (q (w 0x239c364800d000e 0xc8c02384bd04aa 0x1a6423a4047801e 0x294402386c90a36) (w 0x11e007832311f2 0x60604f84770ff1 0x294402384b30091 0x12e40234049801e)) (q (w 0x1eba007c00f0092 0x1a643fc4047939e 0x12cc28a84f10d92 0x24641c682588093) (w 0x28bc34b86e10b32 0x1b24307869908ea 0x2b43e741898892 0x145427889790312))) (q (q (w 0xbca056c0490966 0x66619b81898c3e 0x13c4056825308d2 0x12cc4bc85150d92) (w 0xe0448f40ad8902 0x1fe4005800d04a7 0x11d212ac469125e 0x95402485e30d46)) (q (w 0x25e428a86c909e2 0x1a024c4b3015a 0x12cc34c40ad8d32 0xb3430f833684ab) (w 0x3400586bd06fe 0xcac47680ad04aa 0x11a056c4b30092 0xd3c2518115060e)))) (q (q (q (w 0x1241958379001e 0x13d428c843711d6 0x662024c4b3015a 0x1d5425988ed11ce) (w 0x12602485cd0092 0x1cdc056c4f70a29 0x12437b84b10cea 0x95635e800f0ede)) (q (w 0x23b412a87550015 0x34003817f0962 0xa6212ac4b111da 0x180c19f425d8692) (w 0xa9e2f980ea8533 0x151215cc347147d 0x1bb40b18035006e 0x17dc08384e2806f))) (q (q (w 0xb4e31186bc858f 0xcba187c4f304fd 0x25c3c5433585b6 0xe0e2cc88c6867f) (w 0xf721d2c3a50759 0x22121dec3fb076a 0x163a1e6c4b3027a 0xa862a685470542)) (q (w 0xdfa1e9c0651339 0x12321eec37910f6 0x187c35e43e78bee 0x101e27a804c8807) (w 0x1252211c4f10099 0x71c11044358bee 0x10120e5c1cb0382 0x14bc0ff42218796))))) (q (q (q (q (w 0xb452f4405805a 0x5cc1af816e8883 0x7c0ba4135826a 0x243a09ac13501fe) (w 0x5e2130c26104c6 0x1a603486bd01e6 0x52e0a2814b0d79 0x3aa0bcc0dd05d5)) (q (w 0x3ae2f984f509e2 0x189c461886b1079 0x12ac075851486bf 0x3ae3ff835f1036) (w 0x206a1afc4af0921 0x19406b44518c4e 0x11be4c8882c81af 0x89a242c1471341))) (q (q (w 0x19c43f6404b8096 0x7c00a87971192 0x51c24281590e16 0x12c10182250286) (w 0x1e0441384970a9a 0xa44a9404b8bf2 0x125c00a81ff005a 0xa424941598f02)) (q (w 0x1c2c2578893005a 0xab20acc5db02b2 0xa424982258bde 0x12ee449802d044f) (w 0x1c2c00a844103fd 0x564025849d0976 0x1d22025c781092e 0x704059872b032a)))) (q (q (q (w 0x4543738163038e 0x7240b1415980ca 0x5663f6815900ca 0xa413b8227095a) (w 0x7fc0fd8405003e 0x250c3c08497002a 0x12ea025c04b022a 0x12e025870b095e)) (q (w 0x6562fc83cb11b1 0x124416380d1011d 0x17dc255811510ba 0x24ac1d683e6811f) (w 0x7fc385808f05e6 0x65422088930296 0x1e04025881b0956 0xf9c1c3875e8097))) (q (q (w 0x74c0ff84ab104e 0x1104025882d0f02 0x54385404b8956 0x65624b884b011f) (w 0x12bc25681590e15 0x6540fd82770882 0x250c00f802d0052 0x12c40d8781022a)) (q (w 0x224c04781fe82b3 0x125c025881b02b2 0x1d7c416404b8f02 0xbbc1af870a811f) (w 0x7fc17185f7002a 0x1ffc0758781092e 0xa4112849482b3 0x5663ff8159005a))))))) (q (q (q (q (q (q (w 0x7fa0cac4ab0881 0x656255819507ce 0x592047c807011d 0x21743f681fb80ca) (w 0x13c43a4829f0372 0x1cac04784f509ee 0x74c06882ef020e 0xe1c2558781104e)) (q (w 0xb40ff85f705c6 0x12c0ac881b032a 0x17dc24887ff01d6 0x12ac0ca802d03fe) (w 0x3ac3ff81591036 0x23e27886468097 0xa7c1ce88970a51 0x175c25384a5087e))) (q (q (w 0x23c1c3882703a6 0x28c4294408f8922 0x206c112849082b3 0x5e4395408f811e) (w 0x10440cac19b02f3 0x52c449870b03a6 0x13435e41ff805a 0x7fc0ca80cb0992)) (q (w 0x1e5c100826304f6 0x1c2c0e985d70bee 0x206a026c02d1126 0x1342484195855a) (w 0xe1c4ad404d811e 0x209c02684ad112e 0x1e5c0bc870a809b 0x1af41ae80ef01e6)))) (q (q (q (w 0x74c2fc84a7079e 0x564026848b005a 0x3ac1c3882703a6 0x564413408f8ffe) (w 0x5e60e982ea82b3 0x1cac0dc89950099 0x1d240bc8797020e 0x454449814b0e16)) (q (w 0xb402680d1011e 0x254a026c0eb0ffe 0x8f435e83a7018a 0xf141f8801f0082) (w 0x28c425685f904de 0x206a00fc553112e 0x23e433891f1186 0x23ac0e788ed05e5))) (q (q (w 0x13404786271036 0x141c3cb41798ffe 0x12c06881d305d6 0x247c249881b02ee) (w 0x23c0bc883d0bde 0x1f1a047c7ff009a 0xf3c16e41799296 0x7fe46185e90f7e)) (q (w 0x7ac50080850929 0x86c19084850052 0x1c5c0f581fe810b 0xc84255881b010a) (w 0xbac0688494810b 0x7fe2ee82d50f2e 0x143c31584cf0b2d 0x12a434886b109c2))))) (q (q (q (q (w 0xf641da86410c72 0x9a42a280bd0762 0x86418a82030d7a 0x20d401b81ff062e) (w 0xe2c3a683210bfa 0x1a410040378722 0x1cac17186e70e92 0x71c0e581c90382)) (q (w 0x7c41381d3006e 0xb6c10a8266806f 0xdc0f583151402 0x1dea01bc3210bfa) (w 0x7fc0b1831307b6 0x7ac3a48a010382 0xdc08a8485029a 0xc84042882d02b2))) (q (q (w 0x1fb4257870b03a6 0x7c255881b095a 0x12ac40d81770bfa 0x3ac025804d011e) (w 0xadc1bd401f8ffe 0x27dc3a44037859a 0x20f401b811f009b 0x1ebc31388c302ee)) (q (w 0x12ac385881b003e 0x1ffc025808f095e 0xde1b589de803f 0x12e406809713dd) (w 0xbb2034c51d0fa1 0x20f40e980dd0692 0x4844bd4085812e 0x7e413b837b02c2)))) (q (q (q (w 0x1fb4068802900ca 0x2143958563033a 0x1e5c1808781004a 0x189c433881b13e6) (w 0x12c4068097107a 0x219a025c01f0ffe 0x7c4068097042e 0x1ebc00f880d137e)) (q (w 0x68424c40858096 0x198c4e1803d02c6 0xd1c1a1867f07ee 0xb9c14680d501c2) (w 0x1e5c432830905d6 0x74c41a822b010a 0x49c1b88097107a 0x12c3d7801f101a))) (q (q (w 0x3841a18206810b 0xbac17382b901aa 0x74c41a87970612 0x1e040938097107a) (w 0x189c2b1881a811f 0x1fb405ec097107a 0x3ae3c0856f1456 0x1caa05ec0bd1019)) (q (w 0x5663f681b1135e 0x2ec23984c30925 0x11cc261849082ef 0x250c45b803f016e) (w 0x5dc2358986807f 0x564373803f0176 0xfe2fb81571286 0x14c433284490ba9)))))) (q (q (q (q (q (w 0x65205bc571070e 0x1caa05dc80d012e 0x2dc21a4159833a 0x20b415580d1007e) (w 0x1fb446289b71486 0x1e0409381d3017a 0x219c40680eb011e 0x25c02587af010a)) (q (w 0xfe00f880d0ffe 0x5e2025c56f136d 0x7c4068097007e 0x34417682ee807f) (w 0x252a042c03f03a6 0x23e00f880d012e 0xda014c0290859 0xde19587af026e))) (q (q (w 0x98410085f30921 0x121c12181550466 0xc04195813511c2 0x2de25c8029006e) (w 0x240c195824d10cd 0x2f625c802903da 0x5ba075c27704c1 0x2de25c832b016e)) (q (w 0x239408080bd0401 0x2dc07786bd00da 0xa401b830101d6 0x1ffc04b84b9026a) (w 0x1f1c195801f101a 0x114401f870b011e 0x7c4068097107a 0xde00f80ba8053)))) (q (q (q (w 0x1ffc25c81bf0f2d 0x1c2c04787c7006e 0xd240ac4037807e 0x25c41e81d305ce) (w 0x9640682e3004a 0x3ec39583490109 0x1c2c0148037004a 0x203404b883d007e)) (q (w 0xe6a00fc7ff003e 0xc8c4b74025881e 0xe0c0f989e88053 0x13c425240378bda) (w 0x2161e289d0807f 0x1752047c4fb0e91 0x1a05bc59b0afe 0x129c046c08d0782))) (q (q (w 0x23ac0e787848177 0x119c3c240bd91da 0xcfc49b40eb88ba 0x4de25580bc826b) (w 0x227a0aac33506ed 0x13e2a38549009e 0x88209bc1370f19 0x18ac3c641598bf2)) (q (w 0x5342fe84a882ef 0x17402c8638829b 0x6863c1878c80b3 0x1e1201dc03b0419) (w 0x12c4476841911ce 0x1e4a0bbc177067e 0x1e342588177017a 0xc620bbc783067e))))) (q (q (q (q (w 0x16842ec85dd10a6 0x5620e5c60f148a 0x15d44c441598ae2 0xf3c32741eb8a3a) (w 0x7e616889c483e7 0x24f20bbc177126d 0x4dc3c940ff81fe 0x132a09bc7831266)) (q (w 0x1e12063c48d018e 0x163a0ffc4f109ea 0x15d445d4201854a 0x10841d5420d8a3a) (w 0x5740b04215804e 0x85e27989ec82bb 0x45e08b811d0c71 0x247210dc31f1079))) (q (q (w 0x187435e422188ee 0x1ffa113c6bb044b 0x133211ec80d08ee 0x100c35f42438bea) (w 0x17ec1e789d8849b 0x28040fa897c84c3 0x11dc37e42698bea 0x37419d427b8df6)) (q (w 0x14041488540853f 0xc1c10883088523 0xade25b885c855b 0x21214cc3630531) (w 0x15941ef40858962 0xb762b082e0858f 0x295a014c13f0051 0x166401b413f8bca)))) (q (q (q (w 0x35e2b080d6806f 0x6d20aec15702b9 0x156405f41b5887a 0x1fac2ae882a817f) (w 0x1dfc2b6883885c3 0x1c24072879485db 0x5e618f817885df 0x1dfa189c327063d)) (q (w 0x1dfa18ac8250ace 0xb8218bc7eb0ade 0x1f3a127c24f0c3a 0x43a170c4eb059a) (w 0x2140ac892b073e 0x20a18cc5bf0a7e 0x8d2002c0050012 0xccc18340838dc6))) (q (q (w 0x117c2348a2e846b 0xcd630f88288667 0xd263fe84771015 0x14521afc4b90966) (w 0x184372436b89e6 0xe462b489208717 0x20621cdc3551079 0x3b435d439f905e)) (q (w 0xd7c0b743a781fa 0x11dc0df87fc8757 0x6fc1af839e837f 0xb9c41f82ea837f) (w 0x1cc03386ba875b 0x202c18c839e80cf 0x20bc26f881880e7 0xc5c18a84770ffa)))))))) (q (q (q (q (q (q (q (w 0xc5c2af882b00e6 0x1ce3bf82ed062a 0x4e60a081390d75 0x6fe40581bf0435) (w 0x6fa10dc3270435 0x5bc0ba80ff0272 0x206425c85f70202 0x1e207fc82f0436)) (q (w 0x11dc405817504d6 0x6fe19480ff0ffa 0x6fc10dc4b3073d 0x3fc3fe84771016) (w 0x11e423d8388837f 0x1e410d817285db 0x6fc07e80ed0272 0x1ff423b880b0652))) (q (q (w 0xbb4244407981fe 0x186c21783e08273 0x1d1c09c835b089a 0x1eb427084f70dca) (w 0x1f04491806701a2 0x12cc0b9816f00a6 0x20c43f5882f1032 0x2441e807900e6)) (q (w 0x11dc40581410062 0x1aca09cc0ff0ffa 0x20620dfc141096a 0x3e4259872909b2) (w 0x11dc405816b02e6 0x222a176c0ff0ffa 0x79c1df431585aa 0x24641f0838d071e)))) (q (q (q (w 0x79e348865b0d12 0x10c40588191034d 0x6ec34e83e103ce 0xd6c39484dd09a6) (w 0x248c3a380f909c2 0x206425983cd02de 0x1b9418a87ad0c42 0x14c03380450086)) (q (w 0x6fc3f5813905da 0x1cc3bf82e31062 0xc4004883d00f2 0x1ff423b880b0282) (w 0x10e41e831301fe 0xeac3a381151099 0x219c40c832711d2 0xe9c41e8621063e))) (q (q (w 0x86c0b740678086 0x19c3d680170286 0x202c0ab8043074e 0x5e07f87fd08ee) (w 0x12041eb81570981 0x200434e87588087 0x152c3c58521002a 0x16c0b240438086)) (q (w 0x17cc26a405b82be 0x1ce2b780c080cf 0x126203cc2150501 0x12cc05e40b18242) (w 0x68205ec1a1067e 0x21f43ca40ff8a2e 0x68407f81ff0c3a 0x3fe3cb81350f2e))))) (q (q (q (q (w 0x4e60d084f10269 0x9fc3008693114d 0x4e41f189370342 0x11cc07586cd00c2) (w 0x6843c380ff0892 0x3ae3cb81770f2e 0x2da07fc1770f2d 0x4d43cb40b788ce)) (q (w 0x4dc01b8936826b 0x1da416680b7026a 0x1e1c165894d0ade 0x3ac3cb81a10696) (w 0x48c50a40eb81fe 0x1bc405e867881ff 0x1844cd40bd81d6 0x2f605e893881d7))) (q (q (w 0x1c1a09ac4431375 0xcba09bc72701be 0x250409cc0c311c6 0x5de19385f113aa) (w 0x4e616685f10271 0x2012041c2050105 0x17bc24a4191917e 0x1f742e686fc8343)) (q (w 0x6843f7838d1162 0x183c2ca87cd070e 0x32444887cb01a2 0x3263ba886b1006) (w 0x168442986750e79 0xdec00787a10c1e 0xb341bf832b0dfa 0x15442c240c98192)))) (q (q (q (w 0x117436785d3087e 0xa74503809f054a 0x167c2ef8601057a 0x21ac52d82c30732) (w 0x2504307856310ea 0x4340c8873c813f 0x167c14e83690302 0x21d430782c30c02)) (q (w 0x5dc37e800f0f42 0xdec1a789410eea 0x1dd43f780430fba 0x10e0bb86fd1282) (w 0x200c0218399065d 0x32405e886b013e 0x18743db88011016 0x106c40686230c42))) (q (q (w 0x25c31387fc8087 0x108c203800a813f 0x14742b882428193 0x5de25588ec821b) (w 0x23ea09cc13906fd 0x1d2a0c0c5dd0bb2 0xdcc42983690b3a 0xbac0ad82368323)) (q (w 0xd5408c812313ba 0x56e104830512ce 0x16bc105828b052d 0xcda0d3c359051e) (w 0x12c447688e70eaa 0x188440b80971012 0x6ee3f4883b10ce 0xc1c11a828d04bd)))))) (q (q (q (q (q (w 0x55411441e78612 0x7fe258851a82ab 0x884021420588da 0x3c10dc349042b) (w 0x742bb86ae8453 0x11b44c6848f07aa 0x90e1d184b70006 0x1d1a12fc3c313a1)) (q (w 0x10ac28c427f8c3a 0x90c12f800308da 0x217a12fc4b70746 0x1b12140c7090c3a) (w 0x4841ba81630e1a 0xa2c13f87488517 0xdc40a9828100a6 0x10c00e85030602))) (q (q (w 0xfb403d8429001e 0xe8c121825f00ee 0x8a423684b7020a 0x2f200ec1bb040a) (w 0x158c11440778eae 0x2320a9c1bb00f7 0x12c40a388dd007e 0x147c005408d8bfa)) (q (w 0x17f4258814f0846 0x3c0468226828f 0x7600e8153028e 0x1ea0a3c4b70525) (w 0x760dd801d02fe 0x1ee3f5861d0fd9 0x1f7a00ec01d001e 0x17520a7c01d0606)))) (q (q (q (w 0x54e2b885990186 0xcba0bfc32110e1 0x188448942059202 0x740ca4229803a) (w 0x2f418e81390452 0x25c02141958376 0x6ec4108a008453 0x97e2f78a448487)) (q (w 0x97c3f889f50f95 0x18841718777101e 0x654121817f0afa 0x97e0dd801d029e) (w 0x1e0441381a91059 0x90c0bf819504be 0x5fe0dd814f0afa 0x5fa0cac0971001))) (q (q (w 0x8a20bfc1bb14a2 0xdec2bb85c50112 0x1dda044c60f14b6 0x2240bf41a98866) (w 0x29940dd814f0486 0x200a044c2430376 0x22a4292414f812e 0xd9447a417f8f4a)) (q (w 0x97e2a588248487 0x4be09783b90931 0x9fe3b8838d0ee5 0x200a140c4630331) (w 0x1832145c74109ee 0x5ba147c60f0872 0x3840b0413d827a 0x47c075416f80ba))))) (q (q (q (q (w 0xa5e2bb86a48527 0x1a5a083c1070179 0x1df447688eb039e 0x104a152c7810c3e) (w 0x1a4c3bc8a2904fe 0x21f409286970c02 0x12c43b8861f0efa 0x1dd43c082a50956)) (q (w 0x6a44e6877f012e 0x3e607c80bc824b 0x14ea0d4c2d90179 0xc9c05e427f8bb2) (w 0xaf62ba81f0854b 0x2f2161c2f90179 0x40405e42cb85f6 0xb6617e80bc8203))) (q (q (w 0x42a176c2f70179 0x40c05e410b85c6 0x3c607880bc8207 0x2f2076c0ed0179) (w 0x17c405e40fd81fa 0xbe62fb80bc85ef 0x2f217dc5f50179 0xc9405e42f585ea)) (q (w 0x7be0f780bc85fb 0x2f216ac2d50179 0xb5c05e42f185e2 0x7d60fa80bc85af) (w 0xcb20fbc1f70179 0xb8c2dd430385c6 0xc5647f80bc8627 0x2f218bc84b0179)))) (q (q (q (w 0xbfc05e43199222 0xc764ae80bc85ff 0x2f2071c0e30179 0x5405e431f87f2) (w 0xc9628580bc802b 0x2f2193c8750179 0x1d8c05e43299182 0x9ae13580bc865b)) (q (w 0x2f2123c2470179 0xb8c043433786ba 0xcfe4c780bc810f 0x2f21a5c9410179) (w 0xd3405e43559422 0x7c60f880bc869b 0x28a1acc9810179 0x279405e40a385c6))) (q (q (w 0xdd626380bc86bb 0x2f2119c2330179 0x9a405e438787ce 0xe2650d80bc84d3) (w 0x2f2171c2e305dd 0x4e405e4017802e 0x43608680bc8273 0x2f2167c2cf0179)) (q (w 0x4c45840bd857a 0xbbe09189c8857b 0x4c41a983570cd5 0x600086410ca2) (w 0x293a098c061053d 0x1164140429f81c2 0xe6616b82d88503 0x721cfc68b0f89))))))) (q (q (q (q (q (q (w 0x721d3c3d70c3e 0x3c41e83d70c4a 0x263446d8280803b 0xe9c00e42818962) (w 0x1a2c4a5839e803b 0x2522046c01d011a 0x18a400e839f0d16 0x1a00ec01d073e)) (q (w 0x17f406684b111da 0x94c35d401d803a 0x2d400e86bd0c3a 0x43a00ec08d0962) (w 0x221c19a408d8312 0x2d649584f1105a 0x43e416868b1211 0x2363aa80b50119))) (q (q (w 0x10412640b5821e 0xf1414080c507da 0x175c05a808504de 0x118c1ce8147056e) (w 0x129a020c4b1011a 0x1c22042c3c707e6 0x23630e87470cea 0x20f4385825d0e55)) (q (w 0x242c3d6408d811a 0x2692046c08d016b 0x3cc113410f9316 0x2140a3868b020a) (w 0x118c1ce82b70bae 0x3bc20041898962 0x13dc05442279316 0xe1c345801d011a)))) (q (q (q (w 0xadc2eb8085044e 0x51c2588463073a 0x31c00640858312 0x28c085851f0946) (w 0x12c42eb85df0a12 0xfc05d408d810a 0x28e25880c902a2 0x12c428f89150015)) (q (w 0x184443340a9878e 0x2ee0c582630cee 0x2ec26587550331 0xe04054849f110e) (w 0x175c2ef8509091a 0x740e884b10146 0x23425240bb810a 0x31428f800d09e2))) (q (q (w 0x21425880090466 0x2405680ba8013 0x59c2c140098962 0x9341c084a70fae) (w 0x74425880c9021e 0x3bc4c580850a7e 0x50405440418082 0x1042eb848d0702)) (q (w 0x214258898b01de 0x2a424f85148083 0x932046c4b1010a 0x12c4082808d0ac6) (w 0x236020800901e6 0x28c126846d0a25 0x414079808d0192 0x7425880410012))))) (q (q (q (q (w 0xe8c1c04009810a 0x12442eb80c9091e 0x7625880850012 0x13c425280cb0995) (w 0x1764066801d001a 0x21400484910bae 0x1a1448f40098962 0x76004860f135a)) (q (w 0x1ee43ef8a251031 0x1b243b283a48083 0x247c00489ad11da 0x47414240098956) (w 0x23616680b6810b 0x1bc25a814102d9 0x28e185890480df 0x136c256822909be))) (q (q (w 0x2de2cc80a28153 0x15e02d80570235 0xb1a02dc9b111bd 0x66205dc3e3084e) (w 0x168c1b982a30172 0x183c15d83590c02 0x2e62f68a17064e 0x169413b827f1425)) (q (w 0x23cc4b2837f0dba 0x1b52062c00f0606 0x79a063c33d0386 0xbac4bf82e90372) (w 0x239c17940cb823e 0x33625888ed0eaa 0x6ea077c4770085 0x239c12a40f38c3e)))) (q (q (q (w 0x41611484b10eaa 0x42e36484ab0451 0x8a2087c32b0249 0xf2c254411b8092) (w 0x4544c887030bf2 0x9ec27a89cb060e 0x46c18181250216 0xeec10f411d8602)) (q (w 0x1bec08e82b30e02 0x46c08286f90216 0x1c0c0ac8706823b 0x15942ae856b0e02) (w 0x46c37c827b023a 0x145a08ec10b020a 0x524305414788be 0x21c01786b48293))) (q (q (w 0x29c0bd8183012a 0xb0412088570492 0xdec0db81b3014a 0xbe3e984f907fe) (w 0x1c6c4bb858b0ae5 0x112a043c7f712e6 0xbc1b480870396 0xea40ab81150232)) (q (w 0xec08283ff0a42 0x47408587ff034e 0xb34225402f8aca 0xbc183834f06f6) (w 0x24fa017c10b0ffe 0x215c0be854d0c06 0xdec166824b047e 0xf2c2fc87d307fe)))))) (q (q (q (q (q (w 0xc1c08a8a40810f 0x8a41e58087069e 0x13e4290802f0fea 0xe42017c10b0e76) (w 0x49418180650ea2 0x4740ab8301005e 0x21e33a87fe805f 0xbe085811d005e)) (q (w 0x1814307823b109d 0xc0a017c10b005e 0x13e40a340958afe 0xc0c42b81b4814b) (w 0x16941328369053a 0x183c4cc8a170a2e 0x215c1bd40a78bda 0xc0c2d2860310a6))) (q (q (w 0xc0450b860f0c1a 0x5462f6811d02ae 0x23a42cc81490605 0x2541bf41498bda) (w 0x11742cc80c30baa 0x5443a4861f0e8a 0x25608e81570602 0x16c01c844f12ad)) (q (w 0x208a01cc38d03c6 0xe441386cf0c3e 0x39417482eb01fe 0x109408e809509ea) (w 0x249202dc02f01de 0x207427582e10b66 0x25402d81518aa6 0x51c36f405b820a)))) (q (q (q (w 0x13d402d80cb0526 0x181401780ef01ca 0x1492017c11d06e2 0x1f840f189590906) (w 0x183c05381230b2a 0x1094180871903ce 0xba407784f502ae 0x1f94065873905d6)) (q (w 0x47408587db01ca 0x414017860506e2 0x70c05286d480b7 0x3943f280cb0e72) (w 0x1f6c3028371023a 0x16c01781050216 0x21144d58958812b 0xcc15e811912c2))) (q (q (w 0xd0404a81650b22 0xbac13887ed00b6 0x3943f2842505d2 0x42c082802f0fb6) (w 0x227c1bd4033823a 0x8343e9854d10a6 0x17e4446851d03d6 0x154c0a480f509a2)) (q (w 0x292c28b405b82a2 0x16c39c88b9037a 0x11dc07784f50066 0x4740ab802f0fb6) (w 0xbe08283010216 0x4143f686750e71 0x8e08280228067 0xc0c16688211439))))) (q (q (q (q (w 0xc04019802311d2 0xb843a7402382ae 0xa9c517803389d6 0x25c3ee84ab11da) (w 0x8c37c405b8aa6 0x1f6c23b87dd0092 0x8e017810500b6 0xa8428d849b0a2d)) (q (w 0x17e428e85ed0446 0x1a7c189889880b7 0x25402d8198812b 0x3d42f6851d0bf2) (w 0xbc082830109d6 0x1cb412c405b8aa6 0x494166874f0aca 0xbc2a980230ade))) (q (q (w 0x1c844b888d4812b 0x176c3368a39030e 0x13c434f8821012a 0x4142fc803704b2) (w 0xb343a78565005e 0x16c2a9856f024a 0xb943cd40958046 0xb343a78095103a)) (q (w 0x154c017810500b6 0x8c2b781250aba 0x1c1c0468036812b 0xda046c7030e02) (w 0xb344a387f50e9e 0x124046805b012a 0x15942ae8553020a 0x8c2b781250ad6)))) (q (q (q (w 0x71440440378452 0xad202dc097029e 0x12ac47681090066 0x49401b805b123e) (w 0x4142b785650ad6 0x8e0118553005e 0x1bec18780870e75 0x33c3a040338ff2)) (q (w 0xf4440f40378e72 0x165401b80cb0fca 0xdc4302860f10d6 0x16e01180e5020a) (w 0x183c28b85cb1439 0x16e02d84f71042 0x1c02043c595019d 0x1804349808d8566))) (q (q (w 0x41402d86f90e0a 0xcc0778023005e 0xce08d802f10fa 0xcc04b801d0085) (w 0x23b43b28198803b 0x74017891f0956 0x1d420440338452 0x6bc25480b3008a)) (q (w 0x258c316817d035a 0x232022c185030e 0x1bec37c860f0b46 0x16e01181050066) (w 0x183c14785a50119 0x1bec02d81990c02 0xcc00e802f0df2 0x209a02dc023020a))))))))) (q (q (q (q (q (q (q (q (w 0x168c03ac8230c3e 0x183c2ca8525003a 0x114062408d8046 0x32c22987410dba) (w 0x175c1d4881f1046 0x1804147860d0b4a 0x2340cc84f10d3e 0x181430785950a4a)) (q (w 0x39400e802f06e2 0x8c082803300b6 0x11d40228302811b 0x32c3a0851706fe) (w 0x169413c85d7103e 0x1804307828f0c1a 0xc040cc84f10d3e 0x7401783710c0a))) (q (q (w 0x256082805b01ca 0x209c33a828b0a2d 0x25430785a3083a 0x183a04ac05b092e) (w 0x11423a40a5941a 0x1cb430785170bae 0x13dc05281990d3e 0xe343f280ca808b)) (q (w 0x14840728525006e 0x32c0468738806f 0x11401b85890a46 0x25429087cb024a) (w 0xdc430280e51162 0x8c082801d005e 0xcc00e828300b6 0x111200ec11b0452)))) (q (q (q (w 0x3bc15282ff0202 0x251a011c01d0092 0x15bc092855303e2 0x1405c402f8fb6) (w 0x260c3018599031a 0x183c0cb834d065a 0x17c38d86d7064e 0x3440b1873b0372)) (q (w 0x1f6c092806502c2 0x282c22540058df6 0x13dc18780a50ff2 0x8c1a587ff000a) (w 0x16082801d0452 0xdec167828910a5 0x26dc06b82ab0fea 0x1f6c1a58125005e))) (q (q (w 0x2943fc845d020a 0x47c39d830f09ee 0x8a401186fb000a 0xb3c2c24033803a) (w 0xdcc2d085d50ba2 0xde1a5838910a6 0xaac19882070471 0x76401b837b140e)) (q (w 0x21ac3f9803303be 0x46401787f708ba 0x494032830f0ff2 0x1cec27b80a50696) (w 0x1bec3ed8005023e 0x41400e82290046 0xe02002c7ff0896 0x12ac3b282330192))))) (q (q (q (q (w 0x177c114891f135a 0x1600e8005064e 0xbe504861f026d 0xce17e81ef05d9) (w 0xd2a01bc0df0675 0x31c38c4045803a 0x96202dc6f9116a 0x1804435859f019e)) (q (w 0x2363078595064e 0x1d62b7852500e9 0x58428b811f0515 0x1d41c6870100ca) (w 0x168c20e859508ee 0x1804011808d0332 0x15bc00e860f064e 0x1d60028045024a))) (q (q (w 0x1d4068834d005d 0x8c04681990b46 0x7419386010c1e 0x114092856f000a) (w 0xffc36785a6805f 0x1c8a03ac27d09ea 0x24c2a380d7033a 0x117c21d8437043e)) (q (w 0x16640fb852d0a2e 0xc7c0e9827d00ea 0x296c307802301a2 0x1400e83270bbe) (w 0x13d41ff8045024a 0xac40ae4075805e 0x145c22f8437043e 0xc9c2ef81050046)))) (q (q (q (w 0xbc27a8045003a 0xbc27a86cf00ea 0x12a421b800a805f 0x1ce427b80a50a2e) (w 0x57435581bd022a 0x34408180f102ca 0x11c402d86d5069a 0x1fa202dc6f9024a)) (q (w 0x13d4517861f0b3e 0x183c02d83330a2e 0x1fb419386010bbe 0x16c2cc80f280b7) (w 0x114307802f0fda 0x14011801d020a 0xe2002c00501de 0xe3430988b1077a))) (q (q (w 0xd4c424401d8076 0xe62ab80ce805f 0xee08c81230c65 0xc244ce80350559) (w 0x79432c865d0076 0xc5c17c8324806b 0x121a01dc101054a 0xec2578101054a)) (q (w 0x235c00b403b8086 0x16e30e8016808b 0x45409e884d0e7d 0xa940b881430f46) (w 0x49203ac81b01fa 0xc5403a408d84ae 0x21a42954075854a 0x7dc4078a27071a)))))) (q (q (q (q (q (w 0xd7401985e703a6 0x3f415282f70596 0x1fc403a88550146 0x5d2019c03b0086) (w 0x3f401984b3062a 0x5a019c043054a 0x124259826b044a 0xbdc1654075854a)) (q (w 0x3b40d480450127 0xcc03a82a50f62 0x2f440740338086 0x15bc2b28811024a) (w 0x5a40f940458aba 0xa941bc40758282 0xdfc16680a0812b 0x264409240a5854a))) (q (q (w 0x275a052c34f014a 0x5ac0e980a780a6 0x50415280f906aa 0xa94053816a8167) (w 0x22b413340a78282 0x237c407851d03ea 0x74c05382f505e2 0xa940df87df0bf2)) (q (w 0x15440288200814f 0xc14253820302d2 0x50417d81a30ae2 0xc641e785f9069e) (w 0x255c11780ba80a3 0xc740ef84dd060a 0x144407838d11be 0x2cc38f80a706ba)))) (q (q (q (w 0x20441a788130062 0x6fc3ef8045014a 0xc63f88095054a 0x1b410e83c90141) (w 0x2944088031024a 0xdfa018c2a5012a 0xa9404a80310536 0x11607180a28063)) (q (w 0x86402288d306fd 0xc43d182d504d2 0xcc04a82a50006 0x20b2001c0430076) (w 0x14c30e899f00ea 0x18743d7806d024a 0x5cc014837f0556 0x12cc00b84870282))) (q (q (w 0xcc00182a50092 0xa631380038086 0xa9409c88c30005 0x1af2001c029002e) (w 0x88400140298c42 0xa9417f801706ea 0xa941ae83dd05ae 0x3c03b8866802f)) (q (w 0x1e7c011805a8063 0x40400184770062 0x40424b823d002e 0x1fc2011c003002e) (w 0x8c0808003013e 0x11dc0014017802e 0x119c4bc4003802e 0x182c301832e802f))))) (q (q (q (q (w 0x13ec40a40238baa 0x90c0aa403189fa 0x208452286a71402 0xee39684fe8067) (w 0x1ae2022c9a30f5d 0x143b7404985a6 0x492024c049001e 0x7044bf40518b02)) (q (w 0xa402487b080b7 0xb7c14c40298d76 0xc627b80308093 0x272036c5550521) (w 0xb14092407583b6 0x2761668124812b 0x49204fc57f0249 0xc8409240a58af2))) (q (q (w 0x2ce17e8124814f 0x49203fc07f0249 0x1c409240818102 0x2e60f6812480e3) (w 0x49203ec07d0249 0x8ac0fe40bb84a2 0x3161158302817b 0xfc2014c2250051)) (q (w 0x22a040c4b50102 0x27203fc05100fe 0x1d62045c2ab0722 0x13e410b40c78caa) (w 0x199428681cc8193 0x12c06d8019055e 0x75c2b7816302c2 0xd441ad86950422)))) (q (q (q (w 0x21943ec8059076e 0x11fc09783090932 0xff432b86910cc2 0x6651a812708fa) (w 0x58439480d11199 0x27b437280610362 0x145c22e846708e6 0x13b402cc7471032)) (q (w 0x32e405812709c2 0x1d1c40c80c900b1 0xecc00c840d0c42 0x20e4432849906b6) (w 0x6640588310c3e 0xf41db816f0cc5 0x58400982ea807b 0xe6c335401381c2))) (q (q (w 0x16600986411062 0x2094064c0a90fd5 0x202c0ea81e1007a 0x164183403d8692) (w 0x202c24c847f007a 0x20941d087ea80b3 0x83c10981dd076e 0x197c24c834900b2)) (q (w 0x202c009847f0c6e 0x1054293405981a2 0x1fac05488250a52 0x202c41883b706da) (w 0x26dc06440a98692 0x199c13a826d104a 0x2a43318213046a 0x12641a4883105ce))))))) (q (q (q (q (q (q (w 0x18dc32f863908fa 0x2a6405801308fe 0xba411a822f111d 0xf402c866b02c2) (w 0x190424c88310152 0x4c23f86370cbe 0x11ec31940139016 0xbe416c403d81fe)) (q (w 0x12a41f284a480b3 0x32605983768153 0x166c04e809f0ba9 0x6ac3a340d788ce) (w 0x38627b8a1881b7 0x38e07d84b90221 0x17f4188867d08a9 0x296c2a340ed8286))) (q (q (w 0x3be2bb83c50bf2 0x3be07785c30c1d 0x2052078c0d505d5 0x294c02840f388b6) (w 0x1ec207ac5d50ba2 0x3e643084a3028a 0x218407c83370921 0xba207cc32905f2)) (q (w 0x25c05140fb8686 0x22e40dc871e81fb 0xc4264873f0336 0x2a408a830881ff) (w 0x2ec059820301fe 0x9c01586ff011a 0xe141d7885507d2 0xae3d183d70fe2)))) (q (q (q (w 0x17bc01dc0310075 0x2054044802b0326 0x17e41e2812d0146 0x3f402180b70c96) (w 0x107c1eb85bf0f72 0xea015c5530baa 0x16a40c985ef025a 0x9f402183af0c96)) (q (w 0xac07e802d0a62 0x139c2a985d5083e 0xae27387b9013a 0x204440781530145) (w 0x139c3dc855f0ace 0x23605981388077 0x1cfc08f81bd1086 0x1c43f880290092))) (q (q (w 0x1bfc36d84ad00fa 0x20403f83eb07de 0x192c2da83c504ce 0x2242cc85a10f46) (w 0xf5c2df80a3032a 0x2742ea85d30056 0x154c27387b90076 0xee2be864a8057)) (q (w 0x652024c5c30c15 0x28c01d80a301de 0xae27387b90056 0x173c40a86010091) (w 0x16642f681590446 0x1474051819502a6 0x159404e8811101e 0xac3ef856f0aba))))) (q (q (q (q (w 0x28427387b90aa6 0xee45f808c8057 0x1261e285770349 0x15dc19780f51021) (w 0xbdc30580230c06 0x18141b883d70082 0x8c2ca85268047 0xcb40e9881508b6)) (q (w 0xbdc06882d910fa 0x18141b883d70082 0x180423280f280e3 0xbdc2fc804880fb) (w 0x182c03e80228093 0x63c4ab402385ee 0xe5c16180b305de 0x1d3429281d30726))) (q (q (w 0x204c03880491022 0xf5c02082f7032a 0x8c2ca860506e2 0x10416b8a068083) (w 0x1cfc01185a110a6 0x12b407c40418cea 0x167c01880410fe2 0x19d439f81950046)) (q (w 0x1062f383268047 0x2cc05e802d067d 0x344020809305b2 0x1b6c03081c302ca) (w 0x16642d088530266 0xb6123871f05ee 0x183a020c43701a5 0x1f7c33a873f005a)))) (q (q (q (w 0xcbc020402d8046 0x180430184a1102a 0x203a024c60b0bbe 0x1242ca8599019e) (w 0x1fc4262887d0062 0x1cfc01187df005a 0x55c0ca82f70cea 0xb604e837a8047)) (q (w 0x168440788530f96 0x39433a873f0b32 0x1fc2011c60f0046 0x19d439f802313ee) (w 0x8e050802b1036 0x212018c4e50951 0x17c12d80f11476 0x1b6c03281dd0f96))) (q (q (w 0x203c0198133014e 0x16542cc85e706ca 0x17f4307863f148a 0x27dc39f85ef032a) (w 0x1e8c2df80890f46 0x183c043880e8067 0x1e8c2df808910d6 0x28401180330fe2)) (q (w 0x8c3d180770056 0x43c1bf40238142 0x3bc0104033813a 0x1f7c42a83c50aee) (w 0x183c2ca852b071a 0xcc14381dd1022 0x65404b868f0fe2 0x29443d1886b101e)))))) (q (q (q (q (q (w 0x8c37f80030056 0x15431e40218142 0x3641038645046e 0x20c1a28341075a) (w 0x39c4dc81dd0f96 0x8438f80330093 0x29443d1886b101e 0x2842df802b1026)) (q (w 0x8c37f800306e2 0x76c00882ea8043 0x8244c882b90002 0x28a000c1290256) (w 0xbaa008c7e70042 0x9ca010c1dd01d2 0x8e01c8529077a 0x122015c09d06fd))) (q (q (w 0x26a418240498ace 0x30c1c1882d0412 0x1a3c3958049104e 0x1ebc41a801f0ffe) (w 0x19a2024c7c70006 0x1fb44168307022a 0x227c2e3829680ab 0xe141a780f706f6)) (q (w 0xf1403780550052 0x1fb425a82450aee 0x20b4068887d0cde 0x8405f87cb0e56) (w 0x1ebc41a886b0462 0xcc02484810006 0x18ac05187c70452 0x294400886210c5e)))) (q (q (q (w 0x44310862f0f8e 0xafc013819c8043 0x1cac30781a10b32 0x132013c0d101ba) (w 0x4fc01340498382 0x7743a687cb105a 0x183c2ca85990462 0x1c2c051863f10fa)) (q (w 0x1ffc00886210042 0x52026c0110c42 0x28c04b804d10d6 0x4431080210e16) (w 0x2cc1ca82c2809b 0x18fc3ff40558bde 0x1be00886210146 0x225c518868b027d))) (q (q (w 0x1c62f285530cf6 0xbcc42d83cb0a8d 0x23442da8a4480fb 0x44a03ec5ef00fa) (w 0x2ec373820308c2 0x9c0b2805300c2 0x175203fc09d0fda 0x1fc22d8a471442)) (q (w 0x1f4416887d05e6 0x13402a809d0092 0x17942ef80210e16 0x1bc03886030c02) (w 0x1f1c114801f0ffe 0x4431080a30c5e 0xc6020803080fb 0xf6c08b86b700d9))))) (q (q (q (q (w 0x16542d08525045a 0x177c21284610062 0x184373811500ba 0x9c0b2815f140a) (w 0x144118882d0fda 0x1c403e809f014a 0x27402a806f0c02 0x7c3ff8049009a)) (q (w 0x18bc3e382290c56 0x1884010870b0146 0x21f4051401f8022 0x540ee88b0804f) (w 0x1c2c05180970462 0x7c00886210042 0xbca00ac0a310d6 0x173c2ea843b05ca))) (q (q (w 0xc604e8599013e 0x80c18282950cfd 0x7240b280530176 0x20d43a480910dce) (w 0xba402887c7013a 0x78402d82eb03a6 0x1fb404487af05d6 0x8a020c0e50f8e)) (q (w 0x13bc01c8479082e 0x8e0728041071a 0x1ebc01d88e90e91 0x3241a782b30112) (w 0x8c451880230166 0x189c315882d0062 0x7c010870b0146 0x1f1c00a809d004e)))) (q (q (q (w 0x8e00886210c5e 0x165a018c0a71135 0x13bc29286a9082e 0xbac0f081e3007a) (w 0xe342b280310f5e 0x12a201cc0e50f8e 0xee08a811f011e 0x70439588950e91)) (q (w 0xbcc01d8843038e 0x22409683c50f5e 0x8c404680390fda 0x27401185f910d6) (w 0x1c2c00f8027002a 0x1f1c05182290042 0x189c315862f0c42 0x1884315883b0022))) (q (q (w 0x3401440118022 0x104a003c0070016 0x188c4138847112e 0x188c3ff89fb019a) (w 0x2e04b80430022 0x1ed4002800f0f3d 0x140078046801b 0x5fa00ac0110552)) (q (w 0x104a00fc86b1106 0x21ac3dd889d0aca 0x4400687b3002a 0x251400f40218016) (w 0x84002800f10d6 0x54008800b001a 0x25c0ff8042800b 0x54008800508da)))))))) (q (q (q (q (q (q (w 0x4404b80430012 0x167404a85d4800b 0xe2c1f04009813e 0x1b92005c44908e6) (w 0x140bc400d88e6 0x209200ac37b001f 0x1ff438487ad003a 0x97c3fe401d9056)) (q (w 0x1eb44d18746803f 0xf4c38440218e12 0x4bc00940238ffa 0x49c1848865051a) (w 0x9e00288668027 0x93a014c10f06f9 0x8541af4039800a 0xee00280110966))) (q (q (w 0x1ffa01ec0050435 0x1ea020c005120e 0xec28a4047800a 0x3141bc40498022) (w 0x3c00a809d0092 0xb4007404d804e 0xd6c4c8402d804e 0x20f441587ad0e8e)) (q (w 0x259c035800080a3 0x1ebc41687490412 0xb4028861d106a 0x14008804d09ee) (w 0x601e84970072 0x1360078033004d 0x8404f819111d1 0x6c1fb401d803a)))) (q (q (q (w 0x82c07d83470c0e 0x25d407288b10c26 0x1ebc416870b060a 0x7400dc61d106a) (w 0x9c0078005009a 0xd3c02380410072 0x56c384401d8002 0x20f4418882b0f5a)) (q (w 0x1400e80490036 0x41a780410072 0x187423787ae8037 0x6c27b801d00a2) (w 0x4401e8001069e 0x4cc3724001800a 0x1c241db800a8037 0xedc29c401d9056))) (q (q (w 0x1874416870b0dce 0x12ac2248043003a 0x4428a85170c92 0xe40238027000a) (w 0x1447b401d8002 0x1460e780068093 0x15625584f509e2 0x210202dc0130f59)) (q (w 0x18743d7882d024e 0x138402a804300b6 0x440148049003a 0x401c8047000a) (w 0xa60078027013a 0x2b202dc4b90a29 0x1143a4405d8956 0x12400280210c3a))))) (q (q (q (q (w 0x1eb430e897a8043 0x67c02e804310ca 0x1400880490042 0x861a78001001e) (w 0x72030c0050169 0x76000801100b6 0x20ac4c88617106d 0x26d4416406b907a)) (q (w 0x11c002806b0c3a 0x154021406b8072 0x9c008802900d6 0xa600e800100c2) (w 0x154021806b0065 0x400e80290042 0x184013800f0022 0x1d1c14986e48003))) (q (q (w 0x9c04e80c8803b 0xfd44cf4021801e 0x194002882b0053 0x12402380610042) (w 0x15600780010006 0x15430e80291059 0x124023802100ca 0x18400780010006)) (q (w 0x2cc01580268043 0x6000800f0053 0x11ba015c9911055 0xd3c000802b0c3a) (w 0x603080050042 0x4007889b004d 0x400780a70043 0xc8c01d80ec8057)))) (q (q (q (w 0x15601e8001001e 0x53200dc1bd0035 0x1ae27b81b7026a 0x7ec08a801b0e8e) (w 0x3c00282e30046 0x44000803d004e 0x11c02a80490082 0x6f44f040238056)) (q (w 0x1b4035874880db 0xf4c0b2861d022a 0x124032802301ca 0xf4013800f00aa) (w 0x10401580110002 0xc8c0104023808e 0x16f2010c001001e 0x11cc0fc88cb088e))) (q (q (w 0x6e4372872900ab 0x167417181fb037a 0x443a3854b104a 0x11c020802b000a) (w 0xcbc1b38a0106ca 0x3c000802306c2 0x1ae0108049004e 0x6e437380550e55)) (q (w 0x209c4bd859d037a 0x3942a581650c3a 0x84024806500d6 0xd941b08a01065e) (w 0x44020802b0046 0xc040238027001e 0x294438440218002 0x140008027001e)))))) (q (q (q (q (w 0x23ac0bb80508047 0x76c01240518956 0x1a0c057804b0722 0xff4348845700ae) (w 0xb74039840f07f6 0x14402183b708fa 0x20ac011803100ca 0x1400885031062)) (q (w 0x11c01385bf001e 0x8424080010072 0x16fc3a9800e8047 0x18740008301004e) (w 0xa7c26b40258046 0x11241fd865308fa 0xedc16e8073081e 0x9c00880510086))) (q (q (w 0x187441688350042 0x11c01280390046 0x1dc01340218056 0x600780210002) (w 0x147402785c712f1 0x18c04588250ae2 0xde400a82d10dca 0x13402380010bf2)) (q (w 0x3c0138005007a 0x1a010c0490022 0x45401f8017802e 0x184010834f060e) (w 0xf447580010bf2 0x124008802706be 0x3c0138a51000a 0x13e400340218092)))) (q (q (q (w 0x29443d6402386d6 0x10c01187470faa 0x8402d8051039e 0x9c002883d06be) (w 0x86008800f0092 0xec47588ed002d 0x440248027007a 0xeb4071872a802f)) (q (w 0x4bc23f835700ea 0x1d4c41a8849005e 0x10c01187490066 0x16c02881cf09c2) (w 0x8430e80170972 0x16fc00780110092 0x209200bc047004e 0xec400582c70012))) (q (w 0x45405d8a4100a6 0xc1c27b88530406 0x19d41a78747060a 0x4417581d306f6) (w 0xb8c01e883d008e 0x5c0ab80050082 0x9c04e8001014a 0x9801e)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1884360),(1,12953264180),(2,253),(3,14631420108),(4,64080447695708362170081320),(6,9298244504368895197200),(7,192),(8,224),(9,41875022609920596736404674804974002201),(10,1556656),(11,13422207000),(12,5111697096845005078265621253398550),(13,623994624701762404509957742617),(14,76168156455435451186470937),(15,76170739305850545184874537),(19,240),(20,12952436776),(22,1556520),(24,132504104656936),(26,252569994295902161458660843524),(27,382821912922955784),(30,1753300),(32,1736788),(33,1753174),(34,819724405574983705),(35,1638472),(36,1245208),(37,328789163828871193),(40,132506252402901),(44,959364588171853876),(46,123709488275615),(47,184664628830322705),(48,1490998),(51,8892393620049025999012),(52,8560329707622524969126),(59,132504104656948),(60,71334445677578613339562148),(69,72844901872186523944132616),(76,869292043318198288),(77,8892375605650314944687),(78,132504104607784),(82,132506789404712),(83,106115288719400),(88,423386198426509337),(92,125905692565544),(96,3837283095438648746009),(98,833265996822650921),(99,68010268162601914626023449),(101,41875570457816054833182543895410958361),(107,8892362091551488745512),(109,9298172441277232021534),(112,68010010322563882938482838),(117,328779816906178577),(129,86321663090740),(131,117108525670452),(134,1085494519158644788),(152,328791911802544145),(153,132504104714385),(157,869291490944671769),(165,968361341193584766),(172,1085494519158989007),(183,328791911534084101),(192,9039990069743500648605),(244,81915294171144),(253,328785314934104084),(255,123709488234697),(258,8892199935573537038484),(304,8560329705974398378119),(322,2109623154869799301617614323761156),(329,328793011448389649),(363,12550823988),(369,9297843628468399939605),(407,132504104681649),(460,1098981124422664244),(489,3136275284443231625238),(517,1103486374861070493),(642,123709354016969),(667,1062977070777794724),(677,454910296507981865),(794,571987391796207641),(804,132506252460177),(825,106115221553215),(826,69822679605273),(940,3726625152843020312601),(1065,106115691282591),(1074,47832917008409),(1075,2064624),(1081,74357830281905344559308966),(1101,132504104665271),(1116,3136194219649335025689),(1140,132504104665247),(1163,8892371100950437871782),(1191,1135032463845720169),(1233,34088551702553),(1247,105009199374361),(1248,106115154444447),(1280,106115691372716)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1968621 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x22e40de86490dc9 0x167403c85368017 0x2c3a388530172 0x56400384f1002a) (w 0x44004894f01ae 0xf40208005002e 0x9c04e8001014a 0xc43d64007801e)) (q (w 0x3c0138005000e 0x19d44748746800f 0x9c0078061018a 0x20f400b800702ae) (w 0x4cc0554009800a 0x6c3a384f7036e 0x342ea400b822a 0x1d1c197859d037a))) (q (q (w 0x2c1b383611402 0xf4c004809b04c2 0x7ec2b8851d02b2 0x1041718007003e) (w 0x9c0078011007a 0x5c02381570002 0x32c0094007800a 0x11c01380110a06)) (q (w 0x5c0218005107a 0x10c4df802c8013 0x1c00b801100a2 0x29c1bf400b804e) (w 0x27400587ad001b 0x2e0028027001e 0x15c4034830d06f5 0xa140ee88250027)))) (q (q (q (w 0xec41dc889b05a2 0x2c40b7847f0dca 0x3c09084ed00be 0x10c03280010a7e) (w 0x5c02880090f5a 0x440138007107a 0x14023800b0ade 0x6e4e087ac802b)) (q (w 0x147403385c50a91 0x20940e982030ae2 0xaac045804b0472 0x17ec00a87470036) (w 0x19402880090f5a 0x44003800b0ade 0x4013800f000a 0xd2003c017008e))) (q (q (w 0x181c244838d071e 0x11c000853f05d2 0x5c0728061000e 0x27409d40098082) (w 0x4400480510086 0x1840078027002e 0x9c007809d001a 0x11404c86728013)) (q (w 0x31447487490526 0x9c2df800f00c2 0x1c30e801702ae 0x302005c0470012) (w 0x245c2ea83b10892 0xdec500830d0b3a 0x152c41385711136 0x9c007803d0082))))) (q (q (q (q (w 0x1c30e80170002 0x2c02380090ade 0x7740098826801b 0x12641d883b9050a) (w 0x354373864909c2 0x4840b7816101d6 0x3c44d89c10e92 0x1c30e80010a7e)) (q (w 0x2c18080650ade 0x9c00680510086 0x2402380170022 0x3441028748801b) (w 0x454395816101d6 0x8e4101831b0262 0xcbc04c8a0105b6 0x3c00682ab0592))) (q (q (w 0x1c30e80270b7e 0x11c00480650ade 0x400585fb002e 0x260078029000f) (w 0x9c03b867500c1 0xc0248005107a 0x36a005c00f000e 0x17402087590892)) (q (w 0x1240088009104a 0x1d1c02380070006 0x10a006c00f000a 0xd3c006801390ca) (w 0x3c00380030092 0x49c0658018801b 0x4401385030086 0x1c0018049008e)))) (q (q (q (w 0x56002883d001e 0x184005800d06f5 0x3c003802700ee 0xdbc19c81968017) (w 0x18d40f4820310e6 0xdec4298747023e 0x17e403b883d0e52 0x36086851d0ae2)) (q (w 0x1b940dc847301b5 0x3406f803702ca 0x10403280010016 0x1dc030801500a2) (w 0x440048005004e 0x3c00380030092 0x454070400b808e 0x6041cc817b03d2))) (q (q (w 0xd8c0e980370e52 0xcbc02586e5003a 0x2c15582d10592 0x18400a80510082) (w 0x194008802700ee 0xc02480470012 0x2e002800f000e 0x209a006c34f1345)) (q (w 0x13dc429810d018e 0x144020800d0e92 0x187403b80610002 0x44004800b004e) (w 0x3c00380030092 0xdec1a78013008e 0x124013807700c2 0x600780070006)))))) (q (q (q (w 0x40c01e814b01c1 0x5ec2058399020e 0xaac02581d3065e 0x264149874910a6) (w 0x2400180490b7e 0x1dc03080470022 0x9c00082c9000e 0x36005861d001e)) (q (w 0x1ffc0fd80d100b1 0x3439580370386 0x26402582d703a6 0x16fc00082ab065e) (w 0x11c0048065004e 0x3c00380030092 0xf2000c00b0c3a 0x219c23681ff0a0a))) (w 0x8011000a 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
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
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h41 h44 h58 h59 h60 h64 h80 h81 h94 h110 h127 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := posOk (f:=f) (i:=41) ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mpr h41)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u105 := (R u41 Z2064 41)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u41 Z2924 41) 57)
  have u49 := (R u57 (R u41 Z2926 41) 57)
  have u25 := (R u57 (R u41 Z2928 41) 57)
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u33 := (R u41 (R u37 (R u1 Z1677 1) 37) 41)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have good : Claims4 f s1968621 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z4124,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,(R Z934 u81 81),(R u101 Z1890 101),(R u121 Z3137 121)⟩,⟨Z187,(R Z1128 u94 94),Z2117,Z3613⟩,⟨Z501,Z1341,(R Z2434 u127 127),Z3932⟩,⟨Z654,(R u101 (R u65 Z1692 65) 101),Z2692,(R Z4033 u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4143,(R u65 Z65 65),(R u65 Z65 65)⟩,Z980,(R u101 Z1938 101),(R u64 (R u60 Z3270 60) 64)⟩,⟨Z333,(R u85 Z1168 85),(R Z2217 u105 105),Z3752⟩,⟨Z519,Z1425,Z2541,Z3953⟩,⟨Z734,Z1752,Z2794,Z4055⟩⟩,⟨⟨(R u65 Z116 65),Z1026,(R u101 Z1996 101),Z3325⟩,⟨(R u41 (R u1 Z415 1) 41),Z1219,(R Z2273 u124 124),Z3887⟩,⟨Z547,Z1506,(R (R (R Z2615 u49 49) u59 59) u179 179),Z3973⟩,⟨Z784,Z1796,Z2886,Z4074⟩⟩,⟨⟨Z159,(R u85 Z1060 85),Z2047,Z3501⟩,⟨Z473,(R Z1282 u81 81),Z2382,Z3913⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1580,Z2657,Z4006⟩,⟨Z901,(R (R Z1843 u44 44) u164 164),(R u121 Z2936 121),Z4106⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4129,(R u65 Z25 65),(R u65 Z25 65)⟩,Z945,(R u101 Z1898 101),(R (R Z3205 u110 110) u128 128)⟩,⟨Z262,(R u21 Z1132 21),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3645⟩,⟨Z505,(R (R (R (R Z1365 u25 25) u28 28) u59 59) u155 155),(R u64 Z2445 64),Z3938⟩,⟨Z663,Z1723,(R u37 (R u21 Z2710 21) 37),Z4039⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4150,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z985 u81 81),(R u37 Z1961 37),(R u64 (R u60 Z3277 60) 64)⟩,⟨Z346,Z1180,(R Z2222 u105 105),Z3810⟩,⟨Z524,Z1434,(R (R (R Z2565 u49 49) u58 58) u178 178),Z3959⟩,⟨(R Z749 u143 143),Z1759,Z2804,Z4060⟩⟩,⟨⟨(R u65 Z127 65),Z1032,Z2011,Z3385⟩,⟨(R u65 Z440 65),Z1223,(R u101 Z2317 101),Z3898⟩,⟨Z555,Z1519,Z2642,(R Z3980 u127 127)⟩,⟨Z795,Z1801,Z2897,Z4080⟩⟩,⟨⟨Z173,Z1076,Z2052,Z3522⟩,⟨Z478,(R (R (R (R Z1311 u25 25) u28 28) u58 58) u154 154),Z2391,Z3918⟩,⟨Z606,Z1587,Z2663,Z4017⟩,⟨Z920,Z1859,(R u121 Z2943 121),Z4110⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4134,(R u1 Z37 1),(R u1 Z37 1)⟩,Z959,(R u37 Z1908 37),(R (R Z3209 u94 94) u110 110)⟩,⟨Z288,(R u21 Z1142 21),(R (R Z2166 u105 105) u110 110),Z3665⟩,⟨Z510,Z1388,(R (R Z2482 u110 110) u128 128),Z3944⟩,⟨Z680,Z1728,(R u101 (R u85 Z2745 85) 101),Z4043⟩⟩,⟨⟨⟨Z88,Z4158,Z88,Z88⟩,Z995,(R u37 Z1971 37),(R u64 Z3288 64)⟩,⟨(R Z375 u136 136),Z1199,Z2254,Z3816⟩,⟨Z534,Z1447,Z2586,Z3964⟩,⟨Z770,Z1765,Z2830,Z4066⟩⟩,⟨⟨Z139,Z1038,Z2029,Z3427⟩,⟨Z459,Z1228,Z2333,Z3903⟩,⟨Z559,Z1560,Z2646,Z3987⟩,⟨(R u21 (R u1 Z842 1) 21),Z1813,(R Z2909 u128 128),Z4088⟩⟩,⟨⟨Z177,(R u21 Z1081 21),Z2056,Z3546⟩,⟨Z491,Z1322,Z2409,Z3923⟩,⟨Z615,Z1606,Z2674,Z4022⟩,⟨Z924,Z1868,(R u121 Z2979 121),Z4115⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4139,(R u1 Z44 1),(R u1 Z44 1)⟩,Z970,(R u37 Z1915 37),(R u64 Z3221 64)⟩,⟨Z300,(R u85 Z1156 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3689⟩,⟨Z515,Z1392,(R (R Z2486 u80 80) u128 128),Z3949⟩,⟨(R (R (R Z721 u80 80) u94 94) u110 110),(R Z1734 u33 33),Z2790,Z4050⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4163,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z1014 u28 28) u148 148),(R u101 Z1986 101),Z3321⟩,⟨(R Z404 u80 80),Z1215,Z2262,Z3823⟩,⟨Z542,(R u85 Z1487 85),Z2591,Z3969⟩,⟨Z778,Z1774,Z2851,Z4070⟩⟩,⟨⟨Z150,(R u21 Z1046 21),Z2042,Z3488⟩,⟨Z465,(R u121 Z1271 121),Z2342,Z3908⟩,⟨Z566,Z1571,Z2651,Z3997⟩,⟨Z896,Z1819,(R u121 Z2931 121),(R Z4102 u127 127)⟩⟩,⟨⟨Z181,(R u85 Z1106 85),(R u57 (R u41 Z2070 41) 57),Z3602⟩,⟨Z497,(R Z1336 u94 94),Z2417,Z3928⟩,⟨Z645,(R (R (R Z1655 u80 80) u94 94) u128 128),Z2680,Z4026⟩,⟨(R Z930 u81 81),(R u37 Z1875 37),(R u121 Z3039 121),Z4119⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4125,(R u65 Z19 65),(R u65 Z19 65)⟩,Z936,(R u101 Z1891 101),(R u121 Z3138 121)⟩,⟨Z191,Z1129,(R u41 Z2122 41),Z3635⟩,⟨Z502,Z1358,Z2435,Z3933⟩,⟨Z656,(R u101 (R u65 Z1698 65) 101),(R Z2695 u124 124),Z4035⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4144,(R u65 Z66 65),(R u65 Z66 65)⟩,Z981,(R u101 Z1941 101),(R u64 (R u60 Z3271 60) 64)⟩,⟨Z334,(R u85 Z1169 85),(R Z2218 u105 105),Z3754⟩,⟨Z520,Z1426,Z2560,Z3954⟩,⟨Z742,Z1753,Z2796,Z4056⟩⟩,⟨⟨(R u65 Z117 65),Z1027,(R u101 Z1997 101),Z3327⟩,⟨(R u41 (R u1 Z421 1) 41),Z1220,(R Z2274 u124 124),Z3895⟩,⟨Z548,Z1507,(R (R (R Z2616 u49 49) u59 59) u179 179),Z3974⟩,⟨Z788,Z1797,Z2888,Z4075⟩⟩,⟨⟨Z160,(R u85 Z1062 85),Z2048,Z3505⟩,⟨Z474,Z1288,Z2386,Z3914⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1582,(R u60 Z2658 60),Z4009⟩,⟨Z903,(R (R Z1844 u44 44) u164 164),(R u121 Z2938 121),Z4107⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4131,(R u65 Z27 65),(R u65 Z27 65)⟩,Z954,(R u101 (R Z1904 u69 69) 101),(R (R Z3206 u94 94) u128 128)⟩,⟨(R Z272 u5 5),(R u21 Z1133 21),Z2158,Z3651⟩,⟨Z506,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u64 Z2451 64),(R Z3939 u127 127)⟩,⟨(R Z665 u69 69),Z1724,(R u37 (R u21 Z2716 21) 37),Z4040⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4152,(R u65 Z70 65),(R u65 Z70 65)⟩,Z989,(R u37 Z1962 37),(R u64 (R u60 Z3281 60) 64)⟩,⟨(R Z349 u69 69),Z1182,Z2250,Z3811⟩,⟨Z529,Z1437,(R (R Z2567 u58 58) u178 178),(R Z3960 u127 127)⟩,⟨Z761,Z1760,Z2806,Z4061⟩⟩,⟨⟨(R u65 Z128 65),Z1033,Z2016,Z3386⟩,⟨(R u65 Z443 65),Z1224,(R (R Z2325 u105 105) u110 110),Z3900⟩,⟨Z556,Z1524,Z2643,Z3981⟩,⟨Z796,Z1808,Z2901,Z4082⟩⟩,⟨⟨Z174,(R u21 Z1077 21),Z2053,Z3524⟩,⟨Z484,(R (R (R (R Z1312 u25 25) u28 28) u58 58) u154 154),Z2392,Z3919⟩,⟨(R Z612 u80 80),Z1591,(R u60 Z2664 60),Z4018⟩,⟨Z921,Z1865,(R u121 (R Z2945 u105 105) 121),Z4112⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4135,(R u1 Z38 1),(R u1 Z38 1)⟩,Z962,(R u37 Z1910 37),(R (R (R Z3210 u94 94) u110 110) u128 128)⟩,⟨(R Z296 u69 69),(R u21 Z1143 21),(R Z2167 u105 105),Z3666⟩,⟨Z511,Z1389,(R (R Z2483 u80 80) u110 110),Z3945⟩,⟨Z689,Z1729,(R u101 (R u85 Z2746 85) 101),Z4046⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4159,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1001,(R u37 Z1972 37),Z3317⟩,⟨(R Z400 u80 80),Z1200,Z2256,Z3817⟩,⟨Z538,(R u21 Z1449 21),Z2588,Z3965⟩,⟨(R Z773 u80 80),Z1770,Z2838,Z4067⟩⟩,⟨⟨Z141,Z1039,Z2030,Z3445⟩,⟨Z460,Z1231,Z2336,Z3905⟩,⟨Z560,Z1565,Z2647,Z3990⟩,⟨Z883,Z1814,(R Z2910 u128 128),Z4090⟩⟩,⟨⟨Z178,(R u21 Z1083 21),Z2057,Z3547⟩,⟨Z492,Z1328,Z2412,Z3924⟩,⟨(R Z616 u80 80),Z1637,Z2676,Z4023⟩,⟨Z925,Z1869,(R u121 Z2980 121),Z4116⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z4140 u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,Z971,(R u101 Z1932 101),(R (R (R Z3237 u59 59) u61 61) u191 191)⟩,⟨(R Z326 u5 5),(R u85 Z1157 85),Z2201,Z3691⟩,⟨Z516,Z1393,(R (R (R Z2487 u80 80) u110 110) u128 128),Z3950⟩,⟨(R (R Z722 u94 94) u110 110),(R Z1737 u33 33),Z2791,Z4052⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4164 u127 127),(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R Z1015 u28 28) u148 148),(R u101 Z1987 101),Z3322⟩,⟨(R Z405 u80 80),Z1216,Z2264,Z3854⟩,⟨Z543,(R u85 Z1488 85),Z2592,Z3970⟩,⟨Z779,Z1782,(R Z2856 u127 127),Z4071⟩⟩,⟨⟨Z155,(R u21 Z1049 21),Z2043,Z3491⟩,⟨Z470,(R u121 Z1274 121),Z2344,Z3909⟩,⟨Z567,Z1572,(R u60 Z2652 60),Z3999⟩,⟨Z897,Z1822,(R u121 Z2932 121),Z4103⟩⟩,⟨⟨Z182,(R u85 Z1108 85),(R u57 (R u41 Z2074 41) 57),Z3604⟩,⟨Z498,(R Z1337 u94 94),Z2421,Z3929⟩,⟨Z647,(R (R (R Z1656 u80 80) u94 94) u128 128),Z2683,Z4027⟩,⟨(R Z931 u81 81),(R u37 Z1879 37),(R u121 Z3040 121),Z4120⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4126,(R u65 Z21 65),(R u65 Z21 65)⟩,Z941,(R u101 Z1894 101),Z3158⟩,⟨Z192,(R u21 Z1130 21),(R u41 Z2126 41),Z3641⟩,⟨Z503,(R (R (R (R Z1363 u25 25) u28 28) u59 59) u155 155),(R u64 Z2438 64),Z3935⟩,⟨Z657,(R u101 (R u65 Z1704 65) 101),(R Z2697 u124 124),Z4037⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4146,(R u65 Z67 65),(R u65 Z67 65)⟩,Z982,Z1958,(R u64 (R u60 Z3275 60) 64)⟩,⟨Z335,(R u85 Z1170 85),(R Z2219 u105 105),Z3756⟩,⟨Z521,Z1431,(R (R (R Z2562 u49 49) u58 58) u178 178),Z3956⟩,⟨(R Z746 u143 143),Z1755,Z2797,Z4057⟩⟩,⟨⟨(R u65 Z118 65),Z1028,(R u101 Z1998 101),Z3328⟩,⟨(R u65 Z434 65),Z1221,(R Z2275 u124 124),Z3896⟩,⟨Z551,Z1517,(R (R (R Z2618 u49 49) u59 59) u179 179),Z3977⟩,⟨Z789,Z1799,Z2889,Z4077⟩⟩,⟨⟨Z161,(R u85 Z1066 85),Z2049,Z3517⟩,⟨Z475,Z1305,Z2388,Z3916⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1584,(R u60 Z2661 60),Z4013⟩,⟨Z906,Z1846,(R u121 Z2939 121),Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4132 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,Z956,Z1905,(R (R (R Z3207 u94 94) u110 110) u128 128)⟩,⟨Z284,(R u21 Z1140 21),(R (R Z2164 u105 105) u110 110),Z3661⟩,⟨Z508,Z1372,(R u64 Z2455 64),Z3940⟩,⟨(R Z670 u69 69),Z1726,(R u101 (R u85 Z2736 85) 101),Z4041⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4153 u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,Z990,(R u37 Z1969 37),(R u64 (R u60 Z3282 60) 64)⟩,⟨(R Z352 u69 69),Z1188,Z2251,Z3813⟩,⟨Z531,(R Z1444 u124 124),Z2580,Z3961⟩,⟨Z762,Z1761,Z2823,Z4063⟩⟩,⟨⟨(R u65 Z129 65),Z1036,Z2018,Z3390⟩,⟨(R u65 Z449 65),Z1226,Z2330,Z3901⟩,⟨Z557,Z1526,Z2644,Z3983⟩,⟨Z801,Z1810,(R Z2906 u128 128),Z4084⟩⟩,⟨⟨Z175,(R u21 Z1078 21),Z2054,Z3525⟩,⟨Z488,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2401,Z3920⟩,⟨(R Z613 u80 80),Z1596,(R u60 Z2665 60),Z4019⟩,⟨Z922,Z1866,(R u121 Z2977 121),(R Z4113 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4136,(R u1 Z40 1),(R u1 Z40 1)⟩,Z967,(R u37 Z1911 37),(R u64 Z3219 64)⟩,⟨(R Z297 u69 69),(R u21 Z1144 21),(R (R Z2168 u105 105) u110 110),Z3668⟩,⟨Z512,Z1390,(R (R (R Z2484 u80 80) u110 110) u128 128),Z3946⟩,⟨(R (R Z718 u80 80) u94 94),Z1731,Z2753,Z4048⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4160 u127 127),(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R Z1011 u28 28) u148 148),(R u37 Z1973 37),Z3318⟩,⟨Z402,Z1206,Z2258,Z3818⟩,⟨Z539,(R u21 Z1461 21),Z2589,Z3966⟩,⟨(R Z774 u80 80),Z1771,Z2839,Z4068⟩⟩,⟨⟨Z147,Z1040,Z2034,Z3446⟩,⟨Z462,(R u121 Z1265 121),Z2340,Z3906⟩,⟨Z564,Z1566,(R u60 Z2649 60),Z3993⟩,⟨Z894,Z1817,(R Z2911 u128 128),Z4096⟩⟩,⟨⟨Z179,(R u21 Z1085 21),Z2060,Z3548⟩,⟨Z495,Z1334,Z2413,Z3925⟩,⟨(R Z617 u80 80),(R (R Z1653 u80 80) u94 94),Z2677,Z4024⟩,⟨Z927,Z1870,(R u121 Z2981 121),Z4117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4141,(R u65 Z63 65),(R u65 Z63 65)⟩,Z972,(R u101 Z1934 101),(R u64 (R u60 Z3265 60) 64)⟩,⟨Z331,(R u85 Z1166 85),Z2205,Z3745⟩,⟨Z517,Z1421,(R u121 Z2516 121),Z3951⟩,⟨(R (R (R Z723 u80 80) u94 94) u110 110),Z1749,Z2792,Z4053⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4167 u127 127),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1018,(R u101 Z1988 101),Z3323⟩,⟨Z406,Z1217,Z2267,Z3866⟩,⟨Z545,(R u85 Z1490 85),Z2593,Z3971⟩,⟨Z782,Z1785,(R Z2858 u127 127),Z4072⟩⟩,⟨⟨Z156,(R u21 Z1050 21),Z2045,Z3498⟩,⟨Z471,(R u121 Z1277 121),Z2347,Z3910⟩,⟨Z570,Z1575,(R u60 Z2655 60),Z4001⟩,⟨Z898,(R (R Z1839 u44 44) u164 164),(R u121 Z2934 121),Z4104⟩⟩,⟨⟨Z183,(R u85 Z1109 85),(R u57 (R u41 Z2076 41) 57),Z3609⟩,⟨Z499,(R Z1339 u94 94),Z2426,Z3930⟩,⟨Z648,(R (R Z1657 u80 80) u128 128),Z2685,Z4030⟩,⟨(R Z932 u81 81),(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u121 Z3041 121),Z4122⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4128,(R u65 Z23 65),(R u65 Z23 65)⟩,Z944,(R u101 Z1895 101),(R u64 Z3174 64)⟩,⟨Z193,(R u21 Z1131 21),Z2135,Z3644⟩,⟨Z504,(R (R (R (R Z1364 u25 25) u28 28) u59 59) u155 155),(R u64 Z2443 64),Z3936⟩,⟨Z660,Z1712,(R Z2699 u124 124),Z4038⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4147 u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z983 u81 81),(R u37 Z1959 37),(R u64 (R u60 Z3276 60) 64)⟩,⟨Z344,(R u85 Z1171 85),(R Z2220 u105 105),Z3757⟩,⟨Z522,Z1432,(R (R (R Z2563 u49 49) u58 58) u178 178),Z3957⟩,⟨(R Z748 u143 143),Z1758,Z2802,Z4058⟩⟩,⟨⟨(R u65 Z126 65),Z1030,(R u101 Z2000 101),Z3375⟩,⟨(R u65 Z437 65),Z1222,(R u37 Z2285 37),Z3897⟩,⟨Z554,Z1518,Z2641,Z3979⟩,⟨Z790,Z1800,Z2895,(R Z4078 u127 127)⟩⟩,⟨⟨Z172,(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2051,Z3521⟩,⟨Z476,(R (R (R (R Z1310 u25 25) u28 28) u58 58) u154 154),Z2389,(R Z3917 u127 127)⟩,⟨Z593,Z1585,(R u60 Z2662 60),(R Z4015 u127 127)⟩,⟨Z908,Z1855,(R u121 Z2941 121),Z4109⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4133,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z957,(R u37 Z1906 37),(R (R (R Z3208 u94 94) u110 110) u128 128)⟩,⟨Z287,(R u21 Z1141 21),(R (R Z2165 u105 105) u110 110),Z3663⟩,⟨Z509,Z1373,(R (R Z2457 u44 44) u176 176),Z3941⟩,⟨Z671,Z1727,(R u101 (R u85 Z2742 85) 101),Z4042⟩⟩,⟨⟨⟨Z87,Z4155,Z87,Z87⟩,Z992,(R u37 Z1970 37),(R u64 (R u60 Z3283 60) 64)⟩,⟨Z373,Z1194,Z2253,Z3814⟩,⟨Z532,(R Z1445 u124 124),Z2583,Z3963⟩,⟨Z764,Z1763,Z2824,(R Z4064 u127 127)⟩⟩,⟨⟨(R u65 Z130 65),Z1037,Z2026,Z3417⟩,⟨(R Z455 u105 105),Z1227,Z2332,Z3902⟩,⟨Z558,Z1553,Z2645,Z3985⟩,⟨(R u21 (R u1 Z836 1) 21),Z1811,(R Z2907 u128 128),Z4086⟩⟩,⟨⟨Z176,(R u21 Z1080 21),Z2055,Z3545⟩,⟨Z489,Z1317,Z2408,Z3922⟩,⟨(R Z614 u80 80),(R Z1605 u127 127),(R u60 Z2667 60),Z4021⟩,⟨Z923,Z1867,(R u121 Z2978 121),Z4114⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4137,(R u1 Z43 1),(R u1 Z43 1)⟩,Z969,(R u37 Z1913 37),(R u64 Z3220 64)⟩,⟨(R Z298 u69 69),(R Z1154 u151 151),Z2170,Z3670⟩,⟨Z513,Z1391,(R (R (R Z2485 u80 80) u110 110) u128 128),Z3948⟩,⟨(R (R (R Z720 u80 80) u94 94) u110 110),Z1732,Z2777,(R Z4049 u127 127)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4161 u127 127),(R u1 Z92 1),(R u1 Z92 1)⟩,(R (R Z1013 u28 28) u148 148),(R u101 Z1985 101),Z3319⟩,⟨(R Z403 u80 80),Z1213,Z2260,Z3821⟩,⟨Z541,(R (R (R Z1470 u25 25) u61 61) u157 157),Z2590,Z3968⟩,⟨(R Z775 u80 80),Z1773,Z2842,Z4069⟩⟩,⟨⟨Z149,Z1041,Z2035,Z3475⟩,⟨Z463,(R u121 Z1268 121),Z2341,Z3907⟩,⟨Z565,Z1570,Z2650,Z3995⟩,⟨Z895,Z1818,(R u121 Z2930 121),Z4100⟩⟩,⟨⟨Z180,(R u85 Z1103 85),(R u57 (R u41 Z2067 41) 57),Z3551⟩,⟨Z496,(R Z1335 u94 94),Z2415,Z3927⟩,⟨(R Z643 u5 5),(R (R Z1654 u94 94) u128 128),Z2679,Z4025⟩,⟨Z929,(R u37 Z1873 37),(R u121 Z2982 121),Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4142,(R u65 Z64 65),(R u65 Z64 65)⟩,Z979,(R u101 Z1937 101),(R u64 (R u60 Z3269 60) 64)⟩,⟨Z332,(R u85 Z1167 85),Z2215,Z3746⟩,⟨Z518,Z1423,(R Z2537 u81 81),Z3952⟩,⟨Z724,Z1750,Z2793,Z4054⟩⟩,⟨⟨(R u65 Z115 65),Z1020,(R u101 Z1995 101),Z3324⟩,⟨(R u1 Z408 1),Z1218,(R Z2272 u124 124),Z3868⟩,⟨Z546,(R Z1496 u94 94),Z2594,Z3972⟩,⟨Z783,(R Z1791 u33 33),Z2859,Z4073⟩⟩,⟨⟨Z158,(R u21 (R Z1059 u5 5) 21),Z2046,Z3500⟩,⟨Z472,(R u121 Z1280 121),Z2354,Z3912⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1577,(R u60 Z2656 60),Z4003⟩,⟨Z899,(R (R Z1842 u44 44) u164 164),(R u121 Z2935 121),Z4105⟩⟩,⟨⟨Z186,(R u85 Z1112 85),(R u57 (R u41 Z2080 41) 57),Z3610⟩,⟨Z500,(R Z1340 u94 94),(R Z2432 u127 127),Z3931⟩,⟨Z651,(R (R (R Z1658 u80 80) u94 94) u128 128),Z2686,Z4032⟩,⟨(R Z933 u81 81),(R u101 Z1889 101),(R (R Z3050 u124 124) u127 127),(R Z4123 u127 127)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
