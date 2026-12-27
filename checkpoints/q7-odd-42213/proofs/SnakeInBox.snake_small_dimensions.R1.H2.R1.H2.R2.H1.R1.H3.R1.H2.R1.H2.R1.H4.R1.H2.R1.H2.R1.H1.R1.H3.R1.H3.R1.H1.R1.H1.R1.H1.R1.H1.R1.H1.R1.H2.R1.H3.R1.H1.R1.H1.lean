import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2570404 : Store4 := (node (node (node (node (node (lf 57349) (lf 12819226791) (lf 6376087635) (lf 68727664902236)) (node (lf 9961593105863934074886) (lf 16980091067) (lf 123710025195679) (lf 3211559)) (node (lf 1228936) (lf 127008023109831) (lf 9076870068535266164902) (lf 3309935)) (node (lf 1324114368627269638) (lf 16040845519) (lf 1071986469257216176) (lf 2031736))) (node (node (lf 11074084997) (lf 1450157) (lf 68725987057749) (lf 69826371108926)) (node (lf 936845489248256136) (lf 17114325179) (lf 1843297) (lf 3309875)) (node (lf 121508719730837) (lf 110514274869385) (lf 16712016103) (lf 125353990062096)) (node (lf 97318121808009) (lf 114912724066449) (lf 2056439) (lf 125358687682646))) (node (node (lf 10134560903) (lf 252230719546621972) (lf 139103322218709) (lf 3326211)) (node (lf 46732801122309) (lf 46734143692805) (lf 194620404039779) (lf 3342661)) (node (lf 999886538786652302) (lf 5436448837) (lf 1639378441399271468) (lf 1294366)) (node (lf 12483674284) (lf 14430134419) (lf 16980549813) (lf 12483674284))) (node (node (lf 11342520453) (lf 4501284810151336230938) (lf 53332690034719) (lf 3277079)) (node (lf 7822230220957683957892) (lf 1026932878649892996) (lf 9003056068993060733092) (lf 3277149)) (node (lf 55528088969221) (lf 6376005711) (lf 16040911055) (lf 139649252048936)) (node (lf 15906349229) (lf 1098999269653250196) (lf 8523849851) (lf 15906349229)))) (node (node (node (lf 1106053) (lf 8781505959783715618958) (lf 14832853147) (lf 68726725247036)) (node (lf 113810124955783) (lf 12684992669) (lf 140202833862863) (lf 3326247)) (node (lf 10404369013426366930962) (lf 1035941177416278150) (lf 57731273498697) (lf 3187075)) (node (lf 95668787273862) (lf 53331750395977) (lf 1007715) (lf 123158724870216))) (node (node (lf 13221601413) (lf 3959857203) (lf 68725987057693) (lf 1148555360443547838)) (node (lf 3422724115) (lf 1144019321196232862) (lf 436900847076114464) (lf 3244349)) (node (lf 990895282651873420) (lf 1044945627757707400) (lf 16712016101) (lf 92369446043676)) (node (lf 1044931881915957412) (lf 14027399313) (lf 2056419) (lf 125359358771296))) (node (node (lf 13355901063) (lf 846776247694688404) (lf 139103322218653) (lf 3260685)) (node (lf 12147925139) (lf 11953868503918762827780) (lf 59930162520101) (lf 3293511)) (node (lf 18144022470673) (lf 7315497029) (lf 16980484301) (lf 123155906297886)) (node (lf 7315267629) (lf 51132995510293) (lf 17114800375) (lf 7315267629))) (node (node (lf 13490069641) (lf 1548349) (lf 69825498701903) (lf 3326235)) (node (lf 1252017190627065862) (lf 56630151028807) (lf 61029942616135) (lf 3342687)) (node (lf 125905692598437) (lf 5302181903) (lf 16040714415) (lf 123157382692916)) (node (lf 4228259887) (lf 47834259308566) (lf 8523833403) (lf 4228259887)))) (node (node (node (lf 1089541) (lf 1369121227842879504) (lf 1810525) (lf 1139548161054572732)) (node (lf 44533509398543) (lf 9298010295745849426076) (lf 140202699612319) (lf 3309867)) (node (lf 981886983952629915) (lf 57729259987013) (lf 57731273269289) (lf 3342715)) (node (lf 22542605918217) (lf 12396644407632502292496) (lf 811059) (lf 138551887888456))) (node (node (lf 1105927) (lf 12148170899) (lf 105181121531399715726917660) (lf 3162371)) (node (lf 7748434236364146507923) (lf 1556668) (lf 123709958095056) (lf 3211583)) (node (lf 34636831121431) (lf 745549) (lf 16712016073) (lf 116558702215196)) (node (lf 1044931881915941000) (lf 6107603027) (lf 1859763) (lf 136354743648356))) (node (node (lf 40134925950981) (lf 1098981675319459988) (lf 139103053652125) (lf 3293455)) (node (lf 10537312389) (lf 125907840344261) (lf 486445941139456068) (lf 3244363)) (node (lf 1297054836638056464) (lf 14832771277) (lf 1135037413527748780) (lf 139648580960286)) (node (lf 7315365933) (lf 50583239688212) (lf 17114783959) (lf 7315365933))) (node (node (lf 86321394720901) (lf 33538661785629) (lf 52232909938719) (lf 3326241)) (node (lf 14429708439) (lf 56630687948871) (lf 495453140528414790) (lf 3309923)) (node (lf 125906229436549) (lf 4058707078566841466894) (lf 16040960233) (lf 138550545711156)) (node (lf 3154436111) (lf 999917328870719638) (lf 16980598971) (lf 3154436111)))) (node (node (node (lf 4630683653) (lf 1450159) (lf 68725718605909) (lf 2089087)) (node (lf 2951695242168969052172) (lf 1432179320012783646) (lf 140202699514015) (lf 3260721)) (node (lf 33537051025429) (lf 468414498119122952) (lf 66527500509225) (lf 1179664)) (node (lf 3837174991453258285064) (lf 123709085573265) (lf 2056437) (lf 126458065109076))) (node (node (lf 4764852231) (lf 29140480991253) (lf 139103053766869) (lf 3252619)) (node (lf 46732801122323) (lf 1613893) (lf 15101313232) (lf 3178821)) (node (lf 2287540397372235497486) (lf 1794253) (lf 1941613) (lf 136349911810076)) (node (lf 163831125229612) (lf 14430150867) (lf 16712114389) (lf 139653412798566))) (node (node (lf 110510650499207) (lf 4094124083) (lf 9298167940976408625308) (lf 3277077)) (node (lf 14295408773) (lf 125908377247941) (lf 130307766132901) (lf 3211601)) (node (lf 29140078370853) (lf 13758931085) (lf 1648386740300070990) (lf 123156577386536)) (node (lf 12684992677) (lf 990909030104334484) (lf 16712122612) (lf 12684992677))) (node (node (lf 112710479126669) (lf 11658617006051033448476) (lf 105785658228184424664121374) (lf 3260709)) (node (lf 10067542152) (lf 113812943986823) (lf 9076870068535266394310) (lf 3309933)) (node (lf 25841275035655) (lf 14027448463) (lf 15906709681) (lf 1753174)) (node (lf 11879702695) (lf 9076798001593970114710) (lf 68727732019293) (lf 11879702695))))) (node (node (node (node (lf 155653) (lf 16040452263) (lf 8255168603) (lf 68727664902204)) (node (lf 9961593105864873598982) (lf 12685058221) (lf 123710025162959) (lf 3227943)) (node (lf 1212552) (lf 118211393151111) (lf 9076870067985174806694) (lf 3342703)) (node (lf 96218610196615) (lf 1712209) (lf 130857723101360) (lf 2064508))) (node (node (lf 13221568645) (lf 11879653521) (lf 53332555767837) (lf 140203773386943)) (node (lf 936845489248239752) (lf 12819226783) (lf 53332690051153) (lf 3326259)) (node (lf 846763051944411276) (lf 1044949476249747652) (lf 15638257865) (lf 138548129792016)) (node (lf 128104447385737) (lf 15101206733) (lf 2023651) (lf 126458199326806))) (node (node (lf 13355786375) (lf 270245118056103956) (lf 123709890928797) (lf 3350935)) (node (lf 10182836931262867980292) (lf 55530236715013) (lf 15504023779) (lf 3211591)) (node (lf 999903581552459926) (lf 6241787981) (lf 16980484325) (lf 109961766567966)) (node (lf 1417261) (lf 1744981) (lf 16443547861) (lf 1417261))) (node (node (lf 13490004101) (lf 12819341499) (lf 53332690001999) (lf 3293463)) (node (lf 1237015) (lf 1026937276964839556) (lf 9003074083391570215076) (lf 3211615)) (node (lf 55528894341157) (lf 7449747535) (lf 16040911023) (lf 1474612)) (node (lf 8707709976289488437388) (lf 1761367) (lf 8389615707) (lf 8707709976289488437388)))) (node (node (node (lf 1204357) (lf 1450033) (lf 14967070931) (lf 139104127525053)) (node (lf 927837190414786694) (lf 16980091053) (lf 123710025097375) (lf 3162411)) (node (lf 87421711769747) (lf 1035945575865442438) (lf 57731273498665) (lf 3219847)) (node (lf 126455515504774) (lf 53331750363153) (lf 1007699) (lf 125357748158536))) (node (node (lf 11074183301) (lf 3557187603) (lf 68725718556749) (lf 1148555359906676926)) (node (lf 3422740499) (lf 12819341489) (lf 53332622934048) (lf 3277117)) (node (lf 990895282651824268) (lf 1044949476249747592) (lf 15638241481) (lf 98966515908636)) (node (lf 8560081976655523119240) (lf 15101206673) (lf 2056403) (lf 126458870415456))) (node (node (lf 13356032135) (lf 1098981675319574692) (lf 139103053717709) (lf 3293453)) (node (lf 14295408787) (lf 11953940561512800755716) (lf 55531981545509) (lf 3342663)) (node (lf 53328528793629) (lf 5167947789) (lf 16980484269) (lf 125354929586206)) (node (lf 4094009381) (lf 50583239802948) (lf 16712130791) (lf 4094009381))) (node (node (lf 13490266249) (lf 33539064504349) (lf 53332689936415) (lf 3211553)) (node (lf 10671546515) (lf 56630687899719) (lf 61029808365639) (lf 3162467)) (node (lf 125906229469349) (lf 7449862223) (lf 140203773452495) (lf 125356405981236)) (node (lf 3288719375) (lf 51682885550102) (lf 13946306041455445753914) (lf 3288719375)))) (node (node (node (lf 1409359877) (lf 11879702697) (lf 53332555817045) (lf 1139548160517701820)) (node (lf 44533509529617) (lf 1564735) (lf 140202699579599) (lf 3326251)) (node (lf 981886983818403986) (lf 40136939708425) (lf 66527500738633) (lf 85771570872336)) (node (lf 26940786647049) (lf 123709085573321) (lf 679987) (lf 139651399532616))) (node (node (lf 1543577607) (lf 1482805) (lf 123709890978005) (lf 3187075)) (node (lf 1220629) (lf 12752224432) (lf 123709958095056) (lf 3244351)) (node (lf 52229017165847) (lf 745551) (lf 16712016041) (lf 123155772080156)) (node (lf 385069) (lf 5704933395) (lf 1728691) (lf 138553766936676))) (node (node (lf 40134926016521) (lf 66524279119913) (lf 9298167940976811344076) (lf 3326223)) (node (lf 12147990677) (lf 125908377215173) (lf 486445941139456036) (lf 3293515)) (node (lf 1297089471455674396) (lf 15906513101) (lf 1957999) (lf 98967321215016)) (node (lf 11879686309) (lf 121510330785941) (lf 16577781975) (lf 11879686309))) (node (node (lf 95117487743109) (lf 68723570810925) (lf 69825364418639) (lf 3178789)) (node (lf 14429642887) (lf 56630687883271) (lf 495453140528414758) (lf 3342691)) (node (lf 810742502202318980) (lf 14027448519) (lf 16040960209) (lf 139650057355316)) (node (lf 7449468967) (lf 1108007568553951382) (lf 17114816731) (lf 7449468967)))) (node (node (node (lf 4630814725) (lf 11879686313) (lf 51133398294557) (lf 69827176546398)) (node (lf 792713258540826760) (lf 1432213954964701214) (lf 8265145767599913156766) (lf 3326257)) (node (lf 33537319477269) (lf 468418346611163144) (lf 15638257893) (lf 109960827043856)) (node (lf 3837174995301750325256) (lf 14027448465) (lf 2007267) (lf 136353669906516))) (node (node (lf 2617434119) (lf 33538661720085) (lf 121510733455517) (lf 3260675)) (node (lf 29139004465157) (lf 46734412161093) (lf 15101296848) (lf 3227973)) (node (lf 3468267126628559306766) (lf 1794255) (lf 68726792429645) (lf 138548935098396)) (node (lf 1433773) (lf 14698586323) (lf 16712114357) (lf 139654620758136))) (node (node (lf 11342520455) (lf 8254890043) (lf 1826911) (lf 3293461)) (node (lf 14295670933) (lf 117111747289221) (lf 9003074085041039229124) (lf 3244369)) (node (lf 55528357437477) (lf 15906611405) (lf 1648378493358686254) (lf 125355600674856)) (node (lf 11611185293) (lf 1098999269653364884) (lf 16712122600) (lf 11611185293))) (node (node (lf 918828891648401540) (lf 11658900734477227884572) (lf 105785658223678075989245982) (lf 3309861)) (node (lf 10067542152) (lf 127008023060679) (lf 9076870068535266394278) (lf 3342701)) (node (lf 56628003282983) (lf 14966972615) (lf 15638077617) (lf 1835104)) (node (lf 12819243183) (lf 1794139) (lf 68727732019261) (lf 12819243183))))) (node (node (node (node (lf 155655) (lf 12819226767) (lf 4501428942933745877018) (lf 68727664771132)) (node (lf 96217938927759) (lf 12685058205) (lf 140202833862871) (lf 3260711)) (node (lf 50029859676187) (lf 127008023044231) (lf 1908841) (lf 3252619)) (node (lf 127005338443943) (lf 53331750412361) (lf 130857454665904) (lf 2080894))) (node (node (lf 10000375941) (lf 1450153) (lf 68725987057741) (lf 1148555360443678942)) (node (lf 1543675923) (lf 17114325167) (lf 53332689952801) (lf 3178813)) (node (lf 990878240020267148) (lf 936859236700815496) (lf 15638257833) (lf 139647641436176)) (node (lf 128104984289417) (lf 14027432081) (lf 2023635) (lf 138552827412566))) (node (node (lf 13355835527) (lf 270246767524872212) (lf 139103322218701) (lf 3178761)) (node (lf 10182981046450943836164) (lf 55531042086981) (lf 1876069) (lf 3227975)) (node (lf 999903581552459918) (lf 7315529805) (lf 15906676941) (lf 116558836432926)) (node (lf 3288703013) (lf 51132995625029) (lf 16443547829) (lf 3288703013))) (node (node (lf 110512261111941) (lf 12819325083) (lf 69825498701911) (lf 3195163)) (node (lf 47830836371475) (lf 1630279) (lf 9003074085041038983332) (lf 3277151)) (node (lf 10773348927599370608644) (lf 6375989319) (lf 17114718415) (lf 109963242962996)) (node (lf 1433647) (lf 51682885648454) (lf 8389615675) (lf 1433647)))) (node (node (node (lf 1204359) (lf 26941189333009) (lf 14967070875) (lf 1139548161054703836)) (node (lf 927837191354310790) (lf 16980091037) (lf 140202699612375) (lf 3195179)) (node (lf 102815008792731) (lf 1646665) (lf 66527500755017) (lf 3277179)) (node (lf 1384489) (lf 12396644407632502292552) (lf 1007667) (lf 126457259802696))) (node (node (lf 13221666949) (lf 1378133375302656018) (lf 51132995575837) (lf 1148553160883421374)) (node (lf 10403111059) (lf 12752224432) (lf 53332622835744) (lf 3309885)) (node (lf 1302559) (lf 1044949476249731208) (lf 15638241449) (lf 1277980)) (node (lf 1044928033423917192) (lf 1728595) (lf 2056371) (lf 139653010145376))) (node (node (lf 1122313) (lf 1098981675319574676) (lf 121510330736797) (lf 3326221)) (node (lf 117108525670547) (lf 11953940565911115702276) (lf 59930430971973) (lf 3162443)) (node (lf 53328528793617) (lf 7315628109) (lf 15906480301) (lf 136350046027806)) (node (lf 7315234853) (lf 50583239802900) (lf 16712130775) (lf 7315234853))) (node (node (lf 7379454313395251101828) (lf 68723570860085) (lf 69825498701855) (lf 3244321)) (node (lf 14429642899) (lf 47833655336967) (lf 56631493189671) (lf 3195235)) (node (lf 99517413499013) (lf 6375989263) (lf 140203773452463) (lf 126455917625396)) (node (lf 7449485359) (lf 122609976533143) (lf 17114833147) (lf 7449485359)))) (node (node (node (lf 4630585349) (lf 11879702697) (lf 68725987057755) (lf 9335178535360133824700)) (node (lf 2951623176328392572936) (lf 69823216705567) (lf 122609976598687) (lf 3178801)) (node (lf 1286173) (lf 44535120437257) (lf 66527500738601) (lf 86871082516496)) (node (lf 3837174995301750325284) (lf 14027448521) (lf 67076786634802) (lf 117661971955796))) (node (node (lf 4764803079) (lf 33538661834789) (lf 139103322218715) (lf 3195139)) (node (lf 29139004465171) (lf 1556656) (lf 15101313244) (lf 3326271)) (node (lf 52231030448159) (lf 181425459019852) (lf 15638012073) (lf 125354795368476)) (node (lf 483373) (lf 6107619411) (lf 16980582645) (lf 139653278580836))) (node (node (lf 9740205138888510980100) (lf 1531963) (lf 9298167940976811344028) (lf 3178773)) (node (lf 14295474325) (lf 117111478853765) (lf 468429893160960036) (lf 3342667)) (node (lf 1297089471455658000) (lf 14832738501) (lf 69826438291535) (lf 1376296)) (node (lf 11879686285) (lf 121510330671253) (lf 2039929) (lf 11879686285))) (node (node (lf 112709673787525) (lf 68723570810909) (lf 52232641437727) (lf 3195173)) (node (lf 963857191810515078) (lf 12027736546106405347334) (lf 468430992672604198) (lf 3178861)) (node (lf 1026915284316102788) (lf 14966989007) (lf 16040927409) (lf 1638472)) (node (lf 7449600047) (lf 1108003719927611542) (lf 17114816699) (lf 7449600047)))) (node (node (node (lf 9463472261) (lf 11879686313) (lf 68725718605853) (lf 69827176546366)) (node (lf 936828446616682632) (lf 1432213954964602910) (lf 9371954918371161129118) (lf 3162419)) (node (lf 103914386186381) (lf 468418346611146760) (lf 128108608659657) (lf 116557896908816)) (node (lf 3837174995301750308872) (lf 123709085556937) (lf 2007251) (lf 138552693194836))) (node (node (lf 4764917767) (lf 270246767524986916) (lf 139103053766813) (lf 3293443)) (node (lf 46731190509573) (lf 55530505183301) (lf 1859683) (lf 3260741)) (node (lf 122608365592727) (lf 14631420108) (lf 68726792429613) (lf 139648446742556)) (node (lf 1532077) (lf 14295916691) (lf 16980549861) (lf 139654889193596))) (node (node (lf 13490004103) (lf 8254906427) (lf 53332690034775) (lf 3326229)) (node (lf 117108525670533) (lf 125908377182341) (lf 9003074085041039229092) (lf 3293521)) (node (lf 29139809902597) (lf 15906480269) (lf 1648386740299874350) (lf 126455112319016)) (node (lf 15906218149) (lf 1098995421161226388) (lf 16712106216) (lf 15906218149))) (node (node (lf 918828892453707908) (lf 12685107381) (lf 123710025195735) (lf 3326245)) (node (lf 1228948) (lf 118210990497927) (lf 8781695141208057757862) (lf 3244399)) (node (lf 56627600613383) (lf 16040714439) (lf 130857723298000) (lf 1867876)) (node (lf 11879702671) (lf 6376104027) (lf 68727731888189) (lf 11879702671))))) (node (node (node (node (lf 141838207991812) (lf 16040583343) (lf 14967087323) (lf 563017030879117372)) (node (lf 113810124972175) (lf 16980091061) (lf 123710025162911) (lf 3309863)) (node (lf 10404368998033204142098) (lf 963883583378350214) (lf 66527500755045) (lf 3162491)) (node (lf 127004935774343) (lf 53331750412305) (lf 129757943038128) (lf 116561655005256))) (node (node (lf 11074117765) (lf 1450129) (lf 53332555702301) (lf 1148555360443678910)) (node (lf 1812111379) (lf 17114325151) (lf 53332622934096) (lf 3195197)) (node (lf 990895282651873428) (lf 8560226109437932765320) (lf 128108608430249) (lf 86871887822876)) (node (lf 792726454291169416) (lf 15101206729) (lf 2023603) (lf 139652339056726))) (node (node (lf 11208417415) (lf 134702859460773) (lf 123709890863261) (lf 3326217)) (node (lf 10537312403) (lf 55531042021381) (lf 59930162520133) (lf 3260743)) (node (lf 999903581552427150) (lf 6241755205) (lf 15906676909) (lf 117658348077086)) (node (lf 4094042157) (lf 46734814781461) (lf 16443416757) (lf 4094042157))) (node (node (lf 11342585993) (lf 16845889723) (lf 53332690001951) (lf 3244315)) (node (lf 47830836371463) (lf 47834058006599) (lf 1892455) (lf 3318163)) (node (lf 95119098552453) (lf 7449731143) (lf 17114718383) (lf 116560312827956)) (node (lf 3288719399) (lf 51682885648406) (lf 8523833435) (lf 3288719399)))) (node (node (node (lf 9798992004) (lf 26941055115281) (lf 9224371956933029675162) (lf 1139548161054703804)) (node (lf 1187857) (lf 139100905971885) (lf 122610245099679) (lf 3244331)) (node (lf 120407194837147) (lf 44535120453701) (lf 66527500754985) (lf 3309947)) (node (lf 26940786663461) (lf 12396576851988690042896) (lf 811091) (lf 136352864600136))) (node (node (lf 13221798021) (lf 12550840499) (lf 68725718556701) (lf 9408965512754617893054)) (node (lf 14161207443) (lf 12752224432) (lf 53332488618016) (lf 3326269)) (node (lf 34636831121435) (lf 647245) (lf 128108474212521) (lf 109961632350236)) (node (lf 1044931881915957384) (lf 5839167571) (lf 1859795) (lf 126459138850916))) (node (node (lf 40134925950983) (lf 1098977826827436180) (lf 139103053717661) (lf 3162383)) (node (lf 117110136283283) (lf 117111747322053) (lf 59930162274341) (lf 3195211)) (node (lf 53328528777233) (lf 14027432133) (lf 139104127590573) (lf 138549069316126)) (node (lf 4094009357) (lf 46734747664404) (lf 17114783975) (lf 4094009357))) (node (node (lf 9887797121271134789636) (lf 68723570860061) (lf 69825364451415) (lf 3293473)) (node (lf 10671546503) (lf 56629748359175) (lf 61029808136231) (lf 3228003)) (node (lf 125906229502117) (lf 7449731087) (lf 1144045712428351662) (lf 136351522422836)) (node (lf 4228243495) (lf 1108007568553951430) (lf 16980599003) (lf 4228243495)))) (node (node (node (lf 2483200005) (lf 11879702673) (lf 53332555816989) (lf 1139544861982818492)) (node (lf 2951695233922430500872) (lf 69823216607263) (lf 140202699579551) (lf 3244337)) (node (lf 33537319477275) (lf 468418346611163204) (lf 57731139051561) (lf 98965710602256)) (node (lf 3837138962656239321096) (lf 15101206735) (lf 2023669) (lf 123159530176596))) (node (node (lf 1543626759) (lf 33538661834773) (lf 123709890977949) (lf 3227907)) (node (lf 46731190509587) (lf 1540272) (lf 123709958095056) (lf 3350935)) (node (lf 52228882882575) (lf 1695949) (lf 9150634525732254580904) (lf 126454307012636)) (node (lf 483375) (lf 5839151123) (lf 16712114405) (lf 138553901154406))) (node (node (lf 9731907719) (lf 4228358203) (lf 9298154428528259072156) (lf 3227925)) (node (lf 12147925125) (lf 125907571875973) (lf 486445941139210276) (lf 3178833)) (node (lf 1351717) (lf 15906480325) (lf 69826438291503) (lf 109962437656616)) (node (lf 15906250925) (lf 1098999269653364932) (lf 136905708437736) (lf 15906250925))) (node (node (lf 95118293082253) (lf 68723570745373) (lf 69825364418591) (lf 3227941)) (node (lf 10134659209) (lf 118211393167559) (lf 495453140528185382) (lf 3244397)) (node (lf 1026919682631049348) (lf 16040730831) (lf 15906709713) (lf 1736788)) (node (lf 4058562945784431820814) (lf 1108007568553853078) (lf 2072701) (lf 4058562945784431820814)))) (node (node (node (lf 10000343173) (lf 11879686289) (lf 53332555767885) (lf 69827176415294)) (node (lf 936845489248256140) (lf 12819325087) (lf 9371950412022486253726) (lf 3277107)) (node (lf 103914386137229) (lf 114912455614661) (lf 128108608659625) (lf 123154966773776)) (node (lf 92919941079177) (lf 14027432137) (lf 2007219) (lf 139652204838996))) (node (node (lf 4765048839) (lf 270246767524986900) (lf 123709890928845) (lf 3318163)) (node (lf 46732801187861) (lf 55531042054213) (lf 6913040483) (lf 3293509)) (node (lf 855771350710796430) (lf 1679437) (lf 1639370194458083372) (lf 98966650126366)) (node (lf 1532079) (lf 14698602707) (lf 16980549845) (lf 1532079))) (node (node (lf 9731907717) (lf 8254873627) (lf 69825498701915) (lf 3211543)) (node (lf 117110136283269) (lf 954875284611965060) (lf 8707908163813707907236) (lf 3178845)) (node (lf 55528894308389) (lf 5436465223) (lf 17114718439) (lf 138549740404776)) (node (lf 12684992653) (lf 9003002017000365523092) (lf 2056315) (lf 12684992653))) (node (node (lf 25840603750407) (lf 12685107357) (lf 140202833862875) (lf 3162407)) (node (lf 10067542152) (lf 127007083520135) (lf 9076843046387410583718) (lf 3285391)) (node (lf 1324083581899038726) (lf 13893165199) (lf 130857723297968) (lf 1884262)) (node (lf 16040468655) (lf 8255152219) (lf 68726792364093) (lf 16040468655))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf923dfc2eb07c9 0x3a3e0c2f108c6 0x167c12847c380be 0x178430f42498492) (w 0x1f161d783e68b3f 0x1f1e300858b0795 0xa8615082a50381 0x3a3e4c58b0c3d)) (q (w 0x184a3e5c05d00c6 0x932309c6170b32 0x124c1f74617850a 0xbac1f547cd8ba2) (w 0x137c2cd84e48f9f 0x16942d5862489bf 0x1f4601682e089cb 0x18341eb83db0a86))) (q (q (w 0x1f4e1dd85bf0bde 0x1f5624584810679 0xf661f0859d07b1 0xf862df85ed0c19) (w 0xfca3ebc3af0799 0x3a3ecc0f10ba2 0x18123edc0c901ae 0x3bc00747dd8bc2)) (q (w 0x16941fb47df81d6 0x120c17b83f187e2 0x1f862cb824c87ef 0x37c3f1c2d507b9) (w 0x1a1637f868481bf 0x1f963b885430ed5 0xa7e14f82a30381 0x18423f3c4bf09e1)))) (q (q (q (w 0x36c1ed47e98bda 0x1fb61d783e48fd7 0x176e2ee85970bb5 0x1fa22eec70b0d9d) (w 0x13523f7c2870b82 0x14bc26d47f18b1e 0x13fe17d84fe8fe7 0x17623fac2fb07e9)) (q (w 0x162c30d47f78b6a 0xf5a3fdc3e50ff3 0x17b430747fd859e 0x1fae2e387ea8fff) (w 0x3a2332c70b0cc9 0x14c42ed48018cbe 0x1cac06d87309007 0x201e10d81c0900b))) (q (q (w 0xada404c2cf07b1 0xe9c25d480b844a 0x1d8c06d8776901b 0x1dbc06d879a901f) (w 0x20462a186128edf 0x1e7a31fc63f0cc5 0x1b4a331c77301b6 0x6e419a86910dce)) (q (w 0xa2c2b381c09027 0x17342ec48158502 0xda41b787fa902f 0x1fee11282ae86df) (w 0xad240cc2fd001d 0x190c349481b854e 0xee41ed46938372 0x207e15082ae903b))))) (q (q (q (q (w 0x1f62410c59109a9 0x3543b347d9892e 0xcaa3b3c80501a6 0x702402c329069e) (w 0x1524309482383a6 0x14e4309482588a2 0x20a61d783ce904f 0x187a415c48707e1)) (q (w 0x150c2bf482d8bce 0x20c62c983ce905f 0x1762348c6910371 0x80415448338b92) (w 0xd5419e483584c6 0x12ec1bd8407106f 0x3b400748398972 0x34c081483b81e6))) (q (q (w 0x20fe14682b6907b 0x2022420c4290c09 0x1340814843889a 0x211e0348100908b) (w 0x40a424c4110c09 0x164c11f484b81a2 0x213e2f68624909b 0x1a3c428c7050c6d)) (q (w 0x21443684853800e 0x1b42428c335000e 0x162426948558e0a 0x216623283e490af) (w 0x43e087843d081d 0x190242dc15f09a9 0x163c26846418c86 0x177c30f46438796)))) (q (q (q (w 0x57c0ca485d8526 0x21862f0860090bf 0x218e21180bf0799 0x21960af851709a9) (w 0xcf2433c2690565 0x16142bf83730a9a 0x16140eb857c90d3 0x21b62be855110d7)) (q (w 0xa7a437c5f50381 0xadc15a88718512 0x21d615f83ca90e7 0x1a43bc5bb0bad) (w 0x136a31bc6390c6e 0x164c1e646398b6e 0xd4c2a848798482 0x181243dc57f0b0a))) (q (q (w 0xafc3b5487d84d2 0xafc3ba487f8eca 0xd2430048818efa 0x2216118800e9107) (w 0x6e2443c1850381 0x1a3c0dc485390a6 0xf342c586008d1f 0x222e2c484d09113)) (q (w 0x702368c6d10669 0x162c302488d84fa 0x902448c3cb111f 0x76412648939062) (w 0x225e20f83ca912b 0x18c63198631000d 0x12aa319c4230955 0x17b4313489988b6)))))) (q (q (q (q (q (w 0x22761d788589137 0x3a44fc4230e59 0x42c09348a18046 0x22962c686049147) (w 0x108c3eb48a7847e 0x113c1ed48a9817e 0x22b605980fc9157 0xfca457c14b0955)) (q (w 0x177437148b18772 0x40a23dc47b066a 0x3ac08945dd80d6 0x22320a2c147028a) (w 0x53c255488d8506 0xdcc2c248b38852 0x22de15c83d8916b 0x181245cc3b907b9))) (q (q (w 0x22f613a88bb885e 0x22fe120859109a5 0x2fc460c42f0fad 0x16141a9857e9187) (w 0x231e0e98174918b 0xac0ba81d3056d 0x163c27848c9849a 0x85c44648cb87d2)) (q (w 0x92a466c2b50562 0x16842d3860f09b2 0x13662dd85db0bb2 0x183c2d681d30495) (w 0x5bc14f41d783ae 0x233e12582b11192 0x1762468c42f0799 0x16ec3b148d38b72)))) (q (q (q (w 0x235e2dd881691ab 0xfba46cc48307dd 0x92246dc3bf08fa 0x70246ec2b703a6) (w 0x22ea13fc27f0512 0x5d412548bb8bc2 0x92a46fc1bd045e 0x155c40948c99192)) (q (w 0x163c27a48e18aaa 0x40c010824e91c7 0x86415a48e581ae 0x23a6446829f11cf) (w 0x2192467c8cf0506 0x23ae25f8865857e 0x1012476c39d0975 0x14f43034105820a))) (q (q (w 0x23c6298877491df 0x17342ed877905d6 0x1d0423b87ec91e7 0x5d4127880f119e) (w 0x1d8c47288c90506 0x233e2628785031a 0x13c2082c3b50209 0x95408288f591c2)) (q (w 0xe042c182210522 0x10cc19e83970972 0x14ec15c83d7087e 0x23bc26984d50a72) (w 0x17dc0af8233097e 0x11dc08a82690bc2 0xf6c1d187d091ef 0x16942cb84bb07ae))))) (q (q (q (q (w 0xf7401182e08fa3 0x23e62d285970206 0x104409088f70e59 0xe5c25c87d50e82) (w 0x48621f8433067a 0x414269853b11e9 0x9d415488ef04aa 0xac415b872d03f6)) (q (w 0x1d0447c81210886 0xe5c25c845b0faa 0x104421f8433067a 0x1dd447587770fa2) (w 0x169428285e10a62 0x57c25f84c50f0a 0x17242e68779119e 0x1f42082c5970b4e))) (q (q (w 0x1dd447587770882 0x4143c184c50a62 0x169c2cb85db119e 0x17343bc85c911e6) (w 0x486294877c820b 0xa7a082c5db020a 0x95615882b70442 0xf3a298c4bf09e9)) (q (w 0x1f4618683af10fe 0x1762467c4870971 0x120c25c48d591aa 0x111c25d48ef872e) (w 0xbac1f448f38746 0x2196432877c91eb 0x235443284bf0ef9 0x16e43bb85d90b6e)))) (q (q (q (w 0x176c47881050bb2 0xa4c2cf41058efe 0x1ef423b874e8bb3 0x14842ed47a58f4a) (w 0x40400f80fc90cb 0x416432810491ef 0x223414f81f90569 0x87c14f48f98506)) (q (w 0x82247dc2b1056e 0x23e414f8217010a 0x82647d8283111a 0x135247cc21904fd) (w 0x8412448fd8572 0x43409348ff803e 0x1464287878c821b 0x8c445083dc9203))) (q (q (w 0x88415b48a18b66 0x24162a1860e9207 0x1e62483c4770f9d 0x241446449099176) (w 0x75c0e0822f04ce 0x208a133c2b703f6 0x232615b882383f6 0x242e1268251045e)) (q (w 0xa0c15b81d304a1 0x243606d83dc84a3 0x1e0c14382670561 0x23fc4424267831a) (w 0x20f40208885849a 0x5d2487c28501a6 0x2446450824f11ca 0x1cb445d87770b8e))))))) (q (q (q (q (q (q (w 0x3dc13482850506 0x231c12449138082 0x245e2af8624922b 0x16c62cd85b1049d) (w 0x24662e383b91219 0x189a2a8c35b0aa1 0x245248dc2b503fe 0x115a48ac2b711fe)) (q (w 0x15dc25c84bb080e 0x138c27088a10a8a 0x8401188e50b62 0xe9c2c245b18b8a) (w 0xd7403e48a18a56 0x1b41d5809f0b06 0xad410282071142 0x1904003435d8432))) (q (q (w 0x228623e83f08c83 0x86415a82070b05 0x247e24283f0923b 0x1de2490c0530639) (w 0x35c407883b1182 0x20f4081872d0166 0x239a491c2330202 0x244c3c288e78542)) (q (w 0x3f448a8283111a 0x10bc44083d09227 0x34c064872d0f96 0x2442489c9130166) (w 0x171c07e82510082 0x6344898777101e 0x2232488c9230466 0x243c2d8888506ba)))) (q (q (q (w 0x63407e82510082 0x24442e289230bee 0xd7614982b084a3 0x1e143ee859f04d2) (w 0x16c61f8891f08b6 0x10c2d887d70ef1 0x1f6c07b872d085e 0x94405980d3101e)) (q (w 0x1e0a07bc2331246 0x3de07b82670b82 0x13da128c2bf07a1 0x12fc279426785d6) (w 0x203e44a824e8b63 0x2216005800901e9 0x189a44ac2eb0a61 0xb4c0ba490f90de))) (q (q (w 0x244e12783dd1223 0x24561d385230655 0x70248fc29f0569 0x2342491c28b0502) (w 0x6fc14848d1817e 0x130c27c41bf8376 0x249e01183dc924b 0x165c06c89298206)) (q (w 0x94c3c0492b8b4a 0x3dc082892d8ec6 0x4162f0861c81ef 0x21ba17fc2ff1229) (w 0x245631686290ace 0xb2c19a88550d75 0x240e141890290ab 0x1834497c5a909c5))))) (q (q (q (q (w 0xa1c48582b09263 0x18ac2d0862c9217 0x1e4415f87b28c57 0x24ce11880f48c5b) (w 0x9e01381db02e9 0x1f8230bc0d30c2d 0x171c48647e18b4e 0x22562848894921b)) (q (w 0x75a498c5bd1261 0x11cc1b741d7851e 0x24d621488ae86df 0x1a31ec63d000d) (w 0x18ec00346358c6a 0x18ee34581b8800f 0x8b20dcc68d0371 0x1a84116468b8d3e))) (q (q (w 0x1a7634e822c8d1b 0xcd2116c6a30459 0x1b3c19a469f8d9a 0x1a8e36983348d43) (w 0x130219ac6d50669 0x1bcc26046cd8dde 0x1b4e37684c08d9f 0x130236ac6f10981)) (q (w 0x1c342f544c18dd6 0x1bb638885ea8dd7 0x17aa377c70f0bd5 0x1c2432745eb8e0e) (w 0x19fe384867e8c9f 0x1a7231dc7090c75 0x1c2434f469d8e12 0x130638484c08d3f)))) (q (q (q (w 0x19d22f5c7090bd5 0x1c2c35346758e16 0x18d638586348d4f 0x1a820dcc70b0371) (w 0x1c2c36946a18e16 0x195e38286568da7 0x1a0a33bc7050ced 0x1c1435d46838e0a)) (q (w 0x1b1638286c48d77 0x19e2366c7050d99 0x1bfc35e46798dfe 0x192637f86488d7b) (w 0x1b1a34cc6ff0d31 0x1bfc00346c78dfe 0x192e373864a800f 0x196a328c6e70ca1))) (q (q (w 0x1b9c337465b8dce 0x1afe37386be8cdf 0x1b72364c6e70d91 0x1b9c31e46dd8dce) (w 0x1a8e37386a28c7b 0x194a35ac6b70d69 0x1adc33e46538d6e 0x19a635b86688cfb)) (q (w 0x191a344c6b70d11 0x1adc32e46478d6e 0x1abe35b86ae8cbb 0x19c2326c6b70c99) (w 0x1adc34d46718d6e 0x8b635b822c8d37 0x1f4a0ebc5c103ad 0x57c45f46b78672)))))) (q (q (q (q (q (w 0x1bc60af84d68dcf 0x1bce0af88210479 0x1e2a17fc05d05fd 0x214a37fc5190a2a) (w 0x8fc0ae822b0452 0x122419e4705848a 0x364007470788fe 0x14d419547098196)) (q (w 0xbac3b6470b874e 0xbb431b470d8eca 0xede1f383eb076e 0x1c3e23a84710d45) (w 0x1c463be85130ee9 0x1f4e24483970961 0x92a410c3bd001d 0x237c11788bf8056))) (q (q (w 0x75c0fd81c111bf 0x75e48582b70562 0x9e12480270255 0x24de26985890c01) (w 0x163c124815709a9 0x24e61e883cb0166 0x8fa49dc45b07f1 0x173446948319062)) (q (w 0x5ec0be8852927b 0x25062f68628927f 0x75e14385c103ad 0x93401581dd02e9) (w 0x184c30885ad0496 0x8bc46f824c9287 0x87c10b81c091bf 0x251614982ac842f)))) (q (q (q (w 0xfd2416c45f1059 0x118425549478b56 0x123c1df810e9293 0x104c1e5410f8bde) (w 0x253622f84aa9297 0x6040ca494f8826 0x254e2e8894092a3 0xa724aac411104d)) (q (w 0x1d0214dc29b036e 0x252214ec785054e 0x131c2ca49498826 0x253620b894c92af) (w 0x1ff24acc4390679 0xa9c159495b8896 0x257e14a861e92bb 0xb824b0c6a504f1))) (q (q (w 0xfc24b1c3590052 0x17943024495892a 0x37a4b3c26f12cb 0x7b430e40df8b8e) (w 0x7b4310496983d2 0x152c3ff496b83d2 0x152c150895292db 0x1bd42a0496f8ffe)) (q (w 0x18ec34a49718d3e 0x6426b46958422 0x1b5e34f86d692e7 0xbec1f74975871e) (w 0x7242a049778ba6 0xb2432086c092f3 0x25bc3c242c98032 0x25ee0e3860892df))))) (q (q (q (q (w 0x190e29d82c50c85 0x16c24bec03d09e9 0x134a4bfc1ed03ce 0xdac2784981897e) (w 0xa1c142873a9307 0x25f601d897c930b 0x13424c3c55f0b09 0x5844b94989897e)) (q (w 0x262e1c286d092e7 0x101c1ad84930679 0xa1c3f487ff12de 0x25be3c187850b82) (w 0x26361a3834d09ad 0x25e44c7c6930df5 0x264e2af862a9323 0x1d024cac2fb09f1))) (q (q (w 0x71c3014997892e 0x13242ca49998a7a 0x222c30144c98bf2 0x265e4cb87849117) (w 0x3a4cdc3850635 0x12fc2ca499d805e 0x7a40f58138933f 0x14f442b89989343)) (q (w 0x26662a5817490af 0x25ea4d1c0170331 0xee43fa497b8392 0x269e149861e934b) (w 0x156a4d4c2270e31 0xa3c4b649ab8dfa 0xd143e3428f8b82 0x884159496d8682)))) (q (q (q (w 0x14fa4d6c2a7122a 0x7444d7c6a30df2 0x26ce381855a9363 0x244a4dac5390b0d) (w 0x171c11880cf101e 0x464202491381be 0x26e61d883ca936f 0x243a4ddc2a11229)) (q (w 0x243e11082190542 0x243c291855f1189 0xee44bb49bd8abe 0x148c17d832a92ef) (w 0xe541cf833c937f 0xf741aa82e09383 0x2c06789c387b6 0x33e2f8860e8017))) (q (q (w 0x27161e584cd0c01 0x20de1ed883707b9 0x271e234845f0d45 0x2726234845f0da1) (w 0x22324a5c3b11295 0x23ec10488cd040e 0x88410c81c08413 0xa3e14782a091f7)) (q (w 0xfe24e5c5ad049d 0x10843c149cd85ca 0x24e41348890939f 0x1d14104871c93a3) (w 0x275617b833c93a7 0x201640282e30651 0x16602c83a90655 0x275e19580230645)))))))) (q (q (q (q (q (q (q (w 0x9324ecc2e30645 0x10419248bf917e 0x27761e0800e93b7 0xf824efc5e10c35) (w 0x92a2a4c5490896 0x169c30788bf1332 0x177c43e48bf8b42 0x260e174898290fb)) (q (w 0x1be24ccc35705c1 0x278629f82cb0d7e 0x278e1e681d10032 0x14ee29d82c50f8d) (w 0x1f1e1b1835f09e1 0xfba4f2c46b0959 0x154c27949e7891a 0x18142ef85890c5e))) (q (q (w 0x116419c84548c5f 0x116606d824c88ab 0x27c050801d00f9 0x27a61c984b8803b) (w 0x50c0a082050115 0x32402e800e8117 0x40a4f5c0fd0202 0x27ac4f6c06301ae)) (q (w 0xa8414188dc93d7 0x242e2e0890a91bb 0x18324f7c45b07c9 0x27ce2de89f18a86) (w 0x27d62e7855f121d 0xcf24fbc0430611 0x10a43ee49f98746 0x183a4fec27513f7)))) (q (q (q (w 0x12aa4ffc2b70af2 0x11b449a4a018852 0x280e21084aa926b 0x4fa502c05f0205) (w 0x3bc080413f810a 0x282615082b0940f 0x3cc0804a0b9206 0x1d5c286875c941b)) (q (w 0x284606480fc941f 0x40a509c0f301fd 0x3f250ac0fd0082 0xb544884a1781e2) (w 0x27162f089c49223 0x286631886b90595 0x932407c80f02e9 0x238c3df4a1b8b8e))) (q (q (w 0x287613487dc91c7 0x5be2a3816f09b9 0xab250fc5cb0bad 0x34400745d98bb2) (w 0x130c26e4a21818e 0x175e29485d69447 0x160a512c3b907e9 0x113c3f44a278706)) (q (w 0x15e41574a29851a 0xdbe1b783708af3 0x12e21b8c3a70b0d 0x10041e64a2b874e) (w 0x994411440187fa 0x1652516c2b70562 0xb41ed4a2f8bc2 0x2672518c5b907ae))))) (q (q (q (q (w 0x28ce124824d0462 0x12da51ac467115d 0x5ac1244a378756 0x245e2e789169473) (w 0xfd23ecc3b90fb1 0x7740b94a3b8ba6 0x28fe1468612947b 0x3f2520c225107d)) (q (w 0x29161f48a4381c6 0x18423fac5d30fe9 0x29262de8a47851a 0xf72516ca2d0491) (w 0x12643154a4b85a6 0x275c4ec44998aca 0x17b4145860e93b3 0xfd2526c54f0b7a))) (q (q (w 0x205a527c3f306f6 0xd541ee48178b6a 0x1840814a5187b6 0x295618087cc94a7) (w 0x175a2ddc5bb0499 0x14142ed45b78b6e 0xfbc02483f28baf 0xc0e18183f094af)) (q (w 0x402023c04707e9 0x1745034a5980b6 0x297602d81ae94b7 0x256a525c5c31495) (w 0x22aa4adc3b90b7e 0xee4455c5bf01aa 0x298602e810094bf 0x2972531c29f0559)))) (q (q (q (w 0x36c4854a65844a 0x29a6112858694cf 0xf62535c2871015 0x2c2536c0db05a6) (w 0x3b406482310782 0x6a410082b494df 0x150c0674215842a 0x7ee0fd8582819f)) (q (w 0x292a181c0f30605 0x130c2704a4b877a 0x29ce11182b694e3 0x241253ac04d0201) (w 0x16fc51449058b7a 0xdd41bb862a9453 0x29e629985da94ef 0x1fd253dc3bf14ad))) (q (q (w 0x34c07e4a7d8782 0xe9403c80a294ff 0xe961ca858480f3 0xc92540c18d0a6d) (w 0x3cc1f8805d06ea 0x2a1618483ee9507 0x49a53bca770b05 0x10841e54a8781a6)) (q (w 0x2a2e11380a29513 0xfca40ec0db1039 0x28f426d4a8d877e 0x28f62ce85af09c2) (w 0x292a547c3a70659 0x22b41e74a4b8196 0x16f42f689f09523 0x2a4e035810093e3)))))) (q (q (q (q (q (w 0x2a5606d85c7049d 0xb8a19cc3390939 0x2a5e19189d706ae 0xfc41f9830513b9) (w 0x8bc12549dd8ba6 0x84c403424b82d6 0x2a661d783e8900f 0xb601683d505c5)) (q (w 0xcd254dc5cf09f1 0x269254ec34d07fa 0xbc0b949a58ba6 0x6c40fc81ac953f) (w 0x13d40f9817e835b 0x304320417f89e2 0x10844484aa18172 0x44e13281129123))) (q (q (w 0x9961c9839d0679 0x784551c2630381 0x279a552c6110c1a 0x5024f3c5d1077e) (w 0x9cc30241138226 0x2aa60a684ac954f 0xa343074aab8716 0x1ff22cdc59b0b52)) (q (w 0xd7c17a47fd887e 0x2abe22d862a955b 0x22ba558c423115d 0x2ace21188af88da) (w 0x93a3fcc7f907cd 0xbac3f64ab58b66 0x2ade2e7889a8fdb 0x130c4ca4ab98abe)))) (q (q (q (w 0x2aee1a48316932b 0xb7a557c553155d 0x119430d4abd86ae 0x10843eb4abf8bc2) (w 0xafc28989d09583 0x2b1606d85dc9587 0x15fa489c3bd1225 0x9f41254ac78ac6)) (q (w 0xc3c253424b8b8a 0x240c473888c9593 0x15941d248e79416 0x209e1348826874b) (w 0x9ec16586bd0d55 0x22de05988b69417 0x12aa565c3750975 0x179c2ca4acd88ca))) (q (q (w 0x25561348954959f 0xb7a53ec0ed14f9 0xeac25c4ad1805e 0x209614688248757) (w 0x258a569c3a30975 0xf6c09583d90b86 0xb61aa802c92c7 0x14c240ec5c71039)) (q (w 0x16f406745318a0e 0x2a1e1428a86819f 0x260235bc4390d6d 0x171c0054ad58a0e) (w 0x14ee215853a8017 0x27e24dec5cf1379 0x165c45f4ad7872e 0x250e2e08942917f))))) (q (q (q (q (w 0x140242bc1c510ad 0x2a27ec4fd0b46 0x10ac321400b877a 0x1406215896c877b) (w 0x190e28785150f5d 0x25b6209841f0669 0x283a42dc4bf10b5 0x141c42d4a0f9202)) (q (w 0x21d44aa86f095b3 0x2b6e28982530de6 0x157256ec97f0329 0xebc43a4adf8dfa) (w 0x2b8e1ab861295c3 0x13c2568c35515a1 0x2b9e25f8ae585d6 0x2ba61d384430975))) (q (q (w 0x3823b0c5150ec1 0x11e2070c00d0012 0x2bb63508aeb8dc6 0x2bbe2e883bf07f1) (w 0x2bc619a84190795 0xf2a579c6411432 0x30a57ac42b1106 0x59257bc6310caa)) (q (w 0x35c5024af9838a 0x28460768a10940b 0x36c2e3880f1529 0x2bee06d8a52901f) (w 0x10a41c5814f095d 0x11b423387a695fb 0x1d1c23287508f4f 0x269c15647a78f4e)))) (q (q (q (w 0x2bfe2f08465134f 0x69a580c7a70955 0x177417041838306 0x9342d98a5107ba) (w 0x69e06d85c71472 0x2c0e06d81a30205 0x297657d8a5d001d 0x2a582c1a10205)) (q (w 0x5ac0d78a5d00d6 0x40a005c0db160a 0x36c581800b033e 0x201c0c181c08017) (w 0x93c118800f00b6 0x69c141827d0016 0x2e57d80db0b8e 0x60e38a814f0e4d))) (q (q (w 0x60c0a5814d0e25 0x67e56584b48307 0x69e1d18447096d 0xe4e1c98489096d) (w 0x49c10281df1545 0x5060a18141024a 0x50e020804307e1 0x29762e982fb11b5)) (q (w 0x2a8e2f3846f0c35 0x12aa565c6cb05e9 0x204a57dc4ad0686 0x141c3bf4b03870a) (w 0x101c24e4b058efa 0x265628e8994960f 0x216c26983490a81 0x1602584c15f097e))))))) (q (q (q (q (q (q (w 0x19120e9c1dd03a6 0x11cc3104b0b8c62 0x1bac2328620961b 0xd7c42846eb8b2a) (w 0x2c4613f82b6961f 0x2c4e1d385430b0d 0x226a571c35515c5 0x840d44b15902a)) (q (w 0x221c27e4b17835e 0x85c039809a9633 0xb9c1f2409b80be 0x2a843674b1b88e6) (w 0x200258ec2eb05da 0x29457b48018c6a 0x118c22e86d0963f 0x10bc05f88a69643))) (q (q (w 0x2c8e15d8850914f 0x2c9616a80d907b1 0xf32281c1890a05 0x11942cf4b278842) (w 0x2cae02183069653 0x2432596c51b09f5 0x28541268a330b66 0x402486c5c701b6)) (q (w 0x1b1417a40498092 0x14a40ba4b2f8da2 0x2cce54f84dc9663 0x2cd606580ed01f9) (w 0x203a59bc26d0d21 0x364081480f81be 0x2cee2e786269673 0x26ca565c6411595)))) (q (q (q (w 0x2a7c26d49b38d26 0x34407c4b3d89ba 0x2d0607b8754967f 0x2d0e07680cb01fd) (w 0x134a47ec8fd07bd 0x3e25a2c1cb03a2 0xafc42d4b4781e2 0x2d2e0ae819c9693)) (q (w 0x152471c2eb11c5 0x10643004b0b9616 0x27dc07d4b4d8bc6 0x12c02349f787ea) (w 0x2d3e2f08602808f 0x9125a8c41511c1 0x163c5724b5382ae 0x23dc4ee4b558f7e))) (q (q (w 0x57c11e48f781e2 0x116022830896af 0x2b0a5acc02b02e5 0x8a411e4b5b8842) (w 0x11a42aa861a96bb 0xafc20c89b896bf 0x1b5e36b839096c3 0x13560b082c709a9)) (q (w 0x2d8e0be82f30a61 0x180230ac28d0c29 0x180a5b2c5e307fa 0x9825b3c5e504da) (w 0x107c2574107820e 0x2da61d78af484c3 0x12d25b5c02307b1 0xa40954b6d8822))))) (q (q (q (q (w 0x2dc62c484f296df 0x13ca5b9c061167d 0x18125bac1ef03ea 0xafc3f84b778842) (w 0x2de606086368fe3 0xbd401a803f0335 0x2df601e8b1e96f7 0x2dfe1d787c507ca)) (q (w 0x58600981610339 0x15725c0c36507d1 0x63c2d8853106ce 0x1bec381897915aa) (w 0xb2c578418f92fe 0xd9c4ef45318d82 0x1c0e23983e50abb 0x25fe2af85cf109d))) (q (q (w 0x2bc620c85e30c09 0x1b2c19a8b6105e9 0x2e0e16283ca96c3 0x170414387e90f09) (w 0x6740f38180970b 0xfc0cc4b878332 0x250e14389429713 0x5940cd81b30301)) (q (w 0xada5c5cb8715f2 0x1bbc2ca4b8d850e 0x1a0433d8b8a8ddf 0x1e0a5c7c6350c7a) (w 0x2be40cd4b91970a 0xc4c50c4b938332 0xd9c4094b95802a 0x18f43464b9793be)))) (q (q (q (w 0x26b414489148d1b 0x17845b48334922b 0x2e1a5ccc46f08e6 0x6e41b5868109e2) (w 0x6640ce81e71026 0x167c0fa8b969737 0x267c17a4b9793be 0x1b4432086c50156)) (q (w 0x277c2f08367066a 0x27ac3164b9d807a 0x13143e280e31286 0x1da4406887e93d7) (w 0x9a4f5c4c513d6 0x1cb4013c0d3050a 0x2e860138732973f 0x12d41ce847f0679))) (q (q (w 0x21fc3b983930976 0x10645ce8b9f0ed2 0xf943e289eb1182 0x13141e683470822) (w 0xebc1e782bf058e 0x19cc3418b8a8727 0x2e2a4f5c69f0da2 0x130436786730d12)) (q (w 0x16541ff89ea973b 0x27ae5c780ab173a 0xbd42ca86c90da9 0x2142364c33307fe) (w 0x2e4a5d1c2c105ce 0x1b042ca867d09da 0x215416580ab07fe 0x2e9601e83471432)))))) (q (q (q (q (q (w 0x2e9e15b82870f05 0x1d925d4c2871021 0x82c5d38769101a 0x2e945d3c01b033a) (w 0xbc417587c50822 0x2a8a5d2c3af07ca 0x2ac1ff859509d6 0x2e9400a8b9510aa)) (q (w 0xf41a382eb05e2 0x13ae3e283af07ca 0x1b0433f867d1715 0x2e965d382cb0d72) (w 0x2e9416082e713d5 0xf41a38411075e 0xf9407184eb14ea 0x1d8a275c7c5075e))) (q (q (w 0x13ae27584111722 0x34c54382851459 0x230420887630e5a 0xf341e784eb145b) (w 0x204a1c9c393075e 0x1652275c2f102f6 0xc4c4f54a7584b6 0xebc3df82c105ce)) (q (w 0x2e7a4f5c03d068e 0x2a1e26284230822 0x1fbc39e4b9f8ec6 0x2c325d2c0270e76) (w 0xf9442a836706ba 0xd9c2778b2e86bb 0x82c15682930c42 0x5400d819d0332)))) (q (q (q (w 0xf9401e898506ba 0x10445c8435d8ec6 0x17b45244b0d8842 0x29263b9876b0e56) (w 0x27ac1ae8b0d0ee2 0xebc1f287c5173e 0x108420983470822 0xf341e783930846)) (q (w 0x2a1c496435d875e 0xd7407b877b0baa 0x27ae5d2892c8727 0x1cb21c9c3930fad) (w 0x108c3e280e314fe 0x29fe1ae80f70ef6 0x2a1e308885d0561 0x16f414687e90ee6))) (q (q (w 0x29fc3b8876b0e56 0x1dec20884210846 0x1f5c1c9835d01ee 0x106c216885086bb) (w 0x4c4d14393817a 0x4c00b819c885b 0x268e52187c48e57 0x2c361ae8a7f8166)) (q (w 0x8343474b918466 0x5640e38244973f 0x257e2f4895e974b 0x2e9e5d2896b0d1d) (w 0x187c1b385e70669 0x2d145ca4bab8c42 0x904122819d0b22 0x2eac14b868f02b2))))) (q (q (q (q (w 0x6725d3c95f174e 0x2c745674bad8392 0xebc15f82bb1746 0xafc5c74acf8172) (w 0x2cc5214baf8032 0xe9c29583229763 0x2ece0e885408647 0x2ed60af86e7048a)) (q (w 0xf341e78347174d 0xf9401e86410c6e 0xf440087c5075e 0x2e9e3e283af07ca) (w 0x9a45dbc8110ef9 0x90411f815f1773 0xf342088ba70456 0x2ee41224bbb875e))) (q (q (w 0xf3c5dd815d058e 0x2ee61d783cd0822 0xbc42778aa30669 0x3e40268b870332) (w 0x25543794aa3858a 0x2a8c4aac3cb0de2 0x1cba551c3af02be 0x11245db4bbb8646)) (q (w 0x2eee3be8bbb051a 0x2fc17282b9159e 0x2ef6146872c959f 0xf2c2088bb7976e) (w 0x2fc11c8acf177f 0x30431a86811546 0xf40598aa10172 0x1f1407183af07ca)))) (q (q (q (w 0xc4c1758b86959f 0xb9415c8bbb1783 0x18d43408aa3017e 0x2cc55080b90182) (w 0x38c1d783e5007a 0x2a8c5678bbf0f8a 0x2a8405f80b301c6 0xf406086350d02)) (q (w 0x2e43e283af07ca 0xafc56d4aa39772 0x2a8e5518b0c959f 0xb1c120822b174d) (w 0x2b6e1d783cf02be 0xd72551caa30ef5 0x9b45cb4bb9915a 0x8ac11f87830832))) (q (q (w 0xf341e7834707ca 0x106c13d4b97875e 0x2e1c27784eb13be 0x1a3c31d86830d4a) (w 0x67411481e7174a 0x5412082450332 0x1f141f2803d02ba 0xebc1e683cf068e)) (q (w 0x9040ac8b969777 0x2ec45dd8ba70456 0x2a8e5518b0d0f8a 0x2a8c07b82530ed1) (w 0x52c4004aa39722 0x2c360528633017a 0x1a8434287c1170d 0x2e1a32fc65f0cc2))))))))) (q (q (q (q (q (q (q (q (w 0x66434784eb0d06 0x2e4609884ac8d0b 0x1efc27789750c42 0xd7c5c844ef8f82) (w 0x1a2435086219756 0x83c2778b870d02 0x197c074895f0d0a 0xf2c4a5896b083e)) (q (w 0x6400b872b0332 0xf45868b7f0026 0x1f1405283af07ca 0x2152277caa306ba) (w 0x187a32fc7c10f7e 0x9ea2f4c5e904ae 0x17a4210896d0d5e 0x1cac1738a0a8e57))) (q (q (w 0x2e9c115823f0bd2 0x218c1f2815d02b2 0x108456d841f079e 0x2e9a395c3af079a) (w 0x1cac120822b1776 0x107c310896c8e57 0x4c41a08baa8c43 0x18841e584ab094e)) (q (w 0x30405c8aa11002 0xebc1f2803d0e56 0x13be55184ef0f8a 0x38c27782531771) (w 0x27c444044ef8f8a 0x130c54d46218f0a 0x1e0a395c51b0abe 0xc345d184190c42)))) (q (q (q (w 0x10440ae815f1432 0x17fc2a04621868e 0x2f0450c86e7168a 0x190431a86fb0d02) (w 0xf41e683cf068e 0x9143e283af07ca 0x150612982410b22 0x1a9420d841904f5)) (q (w 0x2e940f3863b0d0a 0x150400a8199033a 0x188412082450452 0xf41e683cf068e) (w 0x94c3e283af07ca 0x1af417382ca8a83 0x10c436f86e10d3e 0xbac1654431868e))) (q (q (w 0x1a9435584c10d7a 0xffc20c859504f6 0x1b52310c347075e 0xb9c17586a58d46) (w 0x1ae417884c08d57 0x165435582cb10aa 0x10c61a384310bfa 0x60404a82110335)) (q (w 0x1a24037808302a6 0x192c328866f0d2e 0xc3c36a86cd0d9e 0x262325c2eb0626) (w 0xe360cd8055071a 0x1fa42a7891f0ea1 0x1e0c3be85bd09c6 0x1bc0a9838d0416))))) (q (q (q (q (w 0x193433886db0106 0x1b0435d864f0c8e 0x1b2416584ed0d72 0x16540db84bd0c96) (w 0xccc1ff84190c42 0xae420883af0862 0x1bba1c6c269068e 0xffe17386ab0d46)) (q (w 0xbc42f586d50b29 0xb2c42a86b90d7e 0x234420d826b07fe 0x55c0af8159071a) (w 0x8ac0728241047e 0xf3c1a385410006 0xebc1f2803d079a 0x13bc1ae82530f8a))) (q (q (w 0x10ac20c86d084d7 0x83e1078b9e871b 0x15063d484490e69 0x11263c484490e5d) (w 0x83c0f38b0b0331 0x2d722a7c6370d1e 0x267c0c045eb84da 0x2e1a310c1b704b6)) (q (w 0xc4c5d746479616 0x9bc303464b85d6 0x7c409d464d8bca 0x7a409d464f83de) (w 0x7ae327819503d6 0x65204ac0950421 0x652327c93f0a9e 0x1bb40e3859509da)))) (q (q (q (w 0x1aa4327827304f6 0x64c04a41c78c6e 0xcd4344818089db 0x9aa328c2e705d6) (w 0xd24304426b94fe 0xe3457983cb0d7b 0x178c4db46c98c6e 0x1b6e21783af15e2)) (q (w 0x8fa36fcac90795 0x2e8c11583ff14ea 0x2a841e783af0d56 0xebc209841f12da) (w 0xf9401e86df05ce 0xffe1d782530f8a 0xf941ff84210dbd 0x2e545a543ff875e))) (q (q (w 0x197c36a46df9432 0x1abc13d825b0b2a 0x90436086bf02b2 0xc11582cb047e) (w 0x8a40f3868484b7 0x5745d282410332 0x96c50c8b950dbe 0xf9401e88630792)) (q (w 0xffc12987c5075e 0x60212dc41f0826 0x8e4084819503d6 0x97409d41eb8452) (w 0x7ac2ca86ed04be 0x8e40db86ea83d7 0x2c2c0cd819d0302 0x20040f58131029a)))))) (q (q (q (q (q (w 0x1a0431b8667000e 0xda436a80a50c6a 0x18f412987c106ce 0x7ae1f2803d014a) (w 0x8a411c820f0c8d 0x191e31a86810c6e 0x6dc09d814d0421 0x1bb412f825d036a)) (q (w 0x1a5c40086470b2a 0x29431e86d50c6e 0x25b43e0836903d6 0x96c1e780c11542) (w 0xf9401e88630826 0xffc12987c5075e 0x28641a084a68277 0xf341e580a50182))) (q (q (w 0xebc1f2803d0276 0x13bc13583ff0f8a 0xd7c1a085308277 0xf2c25380c11542) (w 0xffc09d8421079a 0xebc3e283e5007a 0x1dc209dc26b09de 0x7ae3b9876b13e2)) (q (w 0x108c3c18b851491 0x9ac27784110842 0x645be425b8276 0xebc3e283cb07ca) (w 0xf9401e8b0c84bb 0x97412fc3af0f8a 0x4ec1ae825b06d3 0x1aa413d413b84d6)))) (q (q (q (w 0x74411582290c6e 0x9041228421058e 0x94c1e683cf0dce 0x1bca12dc15f10c6) (w 0x107c1e486f11766 0xf412d8aa10df6 0x94c1d783e50f8a 0x6740c78b8684f7)) (q (w 0xa842b28626831f 0x20943078597067a 0x1e0c2f6872d177a 0xfec29c81c30f0a) (w 0x2ab419a8ad51612 0x2c2c0a684a906be 0x57c1298801031e 0x18d434086fb0d96))) (q (q (w 0x2a8443184ef007a 0xf412d80c10172 0xb1443a83e50f8a 0xebc135827b0796) (w 0x9b4578418f8276 0xd7c556864f066a 0x24dc43a84a70a7a 0x1b2c0c784210a76)) (q (w 0x96c0608aa10172 0x57c3e283e5007a 0x4ec13583af04a6 0x1bd433f8180831f) (w 0x12fc0f3803d12f2 0x58426a89730332 0x108c5bf8013002e 0xd7409d826b083e))))) (q (q (q (q (w 0xebc1f287c5031e 0xb1c12f8b7e8387 0x4ec13581c30796 0x70e1d7818f06ba) (w 0x129c16386db161d 0x108429d83cb04ba 0x2941f2803d0386 0x4ec13583af0f8a)) (q (w 0x27aa0e1c18f06ba 0x17541b484110846 0x4ec262826b09de 0x4ee0e1818f06ba) (w 0xd7409d842106d1 0x1df209dc26b031e 0x2d4c498418f93e2 0x70e2a1881104d2))) (q (q (w 0x96e15d82ed1745 0xcd41f480e71541 0x2e41d782bb04b6 0x1dea12ec47508e2) (w 0x2e2212fc7751456 0x39c1f4826b806a 0x11d423883351542 0xafc12f427b875e)) (q (w 0xd761d7895508b6 0x18dc5b1897f0efd 0xebc4aa82c51642 0x94c1ae825308b6) (w 0x6621aec0b90182 0x9ac1f4803b0066 0xda61cb833c84d7 0x11244f984b70bde)))) (q (q (q (w 0xaec3bd8a2b0f16 0x26345c1433f867e 0x70c3be43ff866a 0x70c0c787b48827) (w 0xf3c20882b90f06 0x1ffa0c7c3af079a 0x1e142de8543177a 0x63c3c180bf0efa)) (q (w 0xae42098782831f 0x104e1e683cf0822 0x130c2cd897d0e6d 0x9ac0ab84e3097a) (w 0x215412d8aa107d2 0x15042de8543066a 0x30405f83af176e 0xf2c19f82b90172))) (q (q (w 0x2fc1d78bb70822 0x11bc23984130f06 0x116c1d7818f08ca 0x2ed431b86f6831f) (w 0x9044c682c70456 0xcfe0af83cd079e 0xcfc3c2835d0f05 0x4ec0c7815f04d6)) (q (w 0xffa1aec3af04a6 0x2a841ae846f08e6 0x63c0af826b067e 0x63e129813b075e) (w 0x9c60ac82710489 0xb1c54e822b0c81 0xf341e786e70482 0x20041f4433f82be))))))) (q (q (q (q (q (q (w 0x8ac1b2835d88ea 0xf3c120833f058e 0x193a19fc15f075e 0x157c59d43ff8452) (w 0x2e8c1ae83348827 0xebc1158a190c82 0x11e447084f686bb 0x1b3437180e502f6)) (q (w 0x1b4435088130c82 0x64418d441f866a 0x1b0436782cb09ee 0x64c0c881f68893) (w 0x13040bd84f68323 0x64418d82cb0d72 0x112435a86930536 0xdb41b5847308ea))) (q (q (w 0x16541f4841f06c2 0x56413685fd0862 0x23441ae8241047e 0x10041e6842b0842) (w 0x6461d78253079e 0xc6c0cd820d0721 0xbb402786d902f2 0x64e42a86a11026)) (q (w 0x1be41aec53f0c05 0xcc18d82cb0d7e 0x64c1b2836107d2 0x5642c68229046a) (w 0x1b5211ac25304d6 0xc6c27b82cb0d7e 0xd841b580330076 0x10c40c9859507d2)))) (q (q (q (w 0x8d411f826d0bfa 0x23440c8826b02b2 0x10041e6842b0842 0x6461d78253079e) (w 0x9cc0f386851735 0x6640ce85910452 0x57400a8241048a 0x100421581910002)) (q (w 0xebc12983cd079e 0x20045e083e88323 0x181c1a4827b1432 0x1a0411b858d0792) (w 0xebc11c826b0c6a 0x2e020c9c0b90182 0x18dc13d838d1002 0x2e406083af04d6))) (q (q (w 0x64c1e582358856 0x6441d782530472 0x2c7420185948327 0x97440083e904b6) (w 0x8e61d780b90182 0x173c261855f1659 0xe4611d86088483 0xfa40f881330131)) (q (w 0x2e1c17a819500aa 0x9cc348864f0a9e 0x11e41c8823d04da 0x18c4322863d04a6) (w 0x2b2a02ac6350d02 0xfa411d826d038e 0x15423388010d92 0xcc41a083490696))))) (q (q (q (q (w 0x2e6411c82cb065e 0x2a8436086cb0dd2 0x64c05c80c111a2 0x6441e483af04a6) (w 0x1a8412e8aea80ab 0x18220e3c0c110aa 0xb2c35f86f90a7e 0xd841f480330636)) (q (w 0xf2406081c706ca 0xebc135823b02b2 0x8ec3ee8af10d7a 0xebc1e4805504d6) (w 0x4ec129818f0322 0x18241a489ae838f 0x8ec0e3846308ba 0xf2402a826b02b2))) (q (q (w 0x94c09d818f0322 0x3a41f44055875e 0x19841b2847501d3 0xebc5508007066a) (w 0x4e2003c0b90182 0x42410681e902aa 0x1b342ca85e51026 0xfc17980390336)) (q (w 0x19a407383e9006a 0xd72084c3350ce2 0x1b8c08484790bc2 0xe3435186a10df2) (w 0x10ac1fe8421075e 0x41e14d81068213 0x4240e3c3651489 0x8d40ac823b000e)))) (q (q (q (w 0x1541e583fd0856 0x64405980b90326 0x94c0c788d10276 0x14f41ff4055875e) (w 0x2b2c25f8ad50b2a 0x21d4199840307d2 0x9ec11a80071002 0x9ac19f80c10172)) (q (w 0xebc02a815f077a 0x1e0c782530276 0xfa447a83131715 0xb2c35f867a80ab) (w 0xcc01d831b1726 0x41b2836107d2 0x2e4c01d83e88213 0x215433d82ed009e))) (q (q (w 0x13e00081090d46 0x10443b18ba90ef9 0x1c3c183af079a 0x11d40278850831f) (w 0x1a1c02a419188e2 0x215402ac0a50cf6 0x640c8870f009e 0xfa20c8c47108ea)) (q (w 0x641d788010c96 0x1d8a11aca190327 0x2cc3c182399216 0x1a8c02a819284bb) (w 0xebc00c82bb009e 0xe4a027c01910aa 0x1c12e4055816e 0x146c26d418f831e)))))) (q (q (q (q (q (w 0x6412d8aca84f7 0xcfe46e82b08667 0x63a13dc4c304f5 0x25421aec18d0bee) (w 0x9e40d9897b0396 0x1b0c36586a70d12 0x72e58f83e905ea 0x1194233829d0561)) (q (w 0x4ec1a4860904d2 0x25a1c8c3c9031a 0x6cc4bd81cf0106 0x7340b2408384f2) (w 0x5964bd853e812f 0x65c0c081b30a7d 0x20c304809702ca 0xc4c2f284af02a2))) (q (q (w 0x2a41f48595061e 0xebc32080a5016e 0x6442a8467000e 0x1abc344867d0ca6) (w 0x2c8436683350ce2 0x63c1c886a30df2 0x4ec231845d0792 0xbb45224083831a)) (q (w 0x63c1c888550106 0x118c05983af0032 0x20e0c6813b08ba 0xf2c21189851359) (w 0x1edc3a787bd0b9e 0x11940418a890ee2 0x116c00383af08ce 0x20e1ae818d0276)))) (q (q (q (w 0x1a2a07bc0f70ef5 0x19e4260859504b2 0x2d9457880970ce6 0x640c7804f0806) (w 0x1c084826b000a 0x25e1d7818d0276 0xfa42ca83131739 0xebc0c980a50152)) (q (w 0x59600c818d000e 0x2a435c84c10b29 0x100c0b28af30596 0x1c09d83af009e) (w 0x25c00c818d031e 0x606052880082cb 0x4ec04b81651702 0x25e1d7818d0032))) (q (q (w 0xec0b2c0331725 0x2be45bd819387d2 0xbd41f441b384d6 0x19d436381b30302) (w 0x218423c86e30dca 0xcbc19882bb0692 0x1c09d83af012e 0x641e4818d031e)) (q (w 0x46408d8138812f 0x18ec0f486090233 0x71432d80c30c9a 0x2e4c0cd86730cf6) (w 0xfa401a8039007e 0x3dc002826b01ce 0x2c2c10780988073 0x2c7c5c786370c9a))))) (q (q (q (q (w 0xfe0528133026e 0x16542f281cb0c11 0x2dc05486c30da6 0xfc1f4833305ea) (w 0xaec1a4834b0072 0x11d423881910682 0xebc1e48019012e 0x20c07b818f0276)) (q (w 0x64a01cc18d000e 0x196434f867906ca 0x1400080c30caa 0x1aac5178aec807f) (w 0xfa40548365165e 0x3a204bc18115ee 0x1a1c350863f06ca 0x4c00b8b870d02))) (q (q (w 0x3dc01f80970006 0x2664738784812f 0x2643b48a370e2d 0x2e2c1f48b2f00a6) (w 0x3a620880f7163e 0x3a40098017170d 0x11d41c686770d06 0x10ac01f809708ee)) (q (w 0xe41e5842f07fa 0x1c1d7818f01ee 0x20c0c6813b08b6 0xfe075800e8073) (w 0xcfc15a81ff1119 0x82c0ca40838c56 0x25e12482ad02ae 0x119400380990ec5)))) (q (q (q (w 0x3dc04cc18d0276 0x25c1348af081d3 0x5f411a4097853a 0x1c09d8aed012e) (w 0x2f405b80b3031a 0x25e1d7842f0796 0xbcc0be816507d1 0x25a09bc6750c6a)) (q (w 0x1b8c09d84790662 0x1c05b80bd026e 0xfa204bc3af031a 0xcbc1b281090302) (w 0x26404b80388213 0x2f421783cb0212 0x63409d800701d2 0x6340038763075e))) (q (q (w 0x64415d825e8073 0x4ec22d80070072 0x10bc1e58099031a 0x13a01cc3af01d2) (w 0x11bc23985e116d2 0x10bc1e5803908ee 0x634003813b075e 0x2374041403981d2)) (q (w 0x952027c7630f0a 0x1d8c3a0872d050a 0x1c01c804f08ee 0x2cc0c6813b08b6) (w 0xf3201cc18d031e 0x63400383af145a 0xe60c6818f0072 0x2c7a027c5c50c2d)))))))) (q (q (q (q (q (q (q (w 0x8344ba408381ce 0x2661248762812f 0xfa401a819702ae 0x12bc0bc80971486) (w 0x9a413b811b1026 0xa7415a40978166 0xa6c01b81f70416 0x1c042ac83350d6a)) (q (w 0xab201bc1790d46 0x82c3b1829d111a 0xdc1f48035032e 0x14f440981e502f2) (w 0x259c04b8609099e 0x1174590863716c6 0x2dea01bc46708c6 0x39c08c83e903d2))) (q (q (w 0x1b1431b807f16c6 0x1fe3688aed1026 0x131c135868d0b29 0x25e2018b65099e) (w 0x56c267807f0c11 0x259c368863704d6 0xdc07b8097038e 0x2cc0c6813b000e)) (q (w 0x21d41de80bd016e 0x259c1d783cb0072 0x21841168956806f 0x259c01b85e11732) (w 0x1c09d83af0796 0xde05b8039031a 0x9e203fca2b10fd 0x18ac3c24097968a)))) (q (q (q (w 0x16c42a9845b053a 0x25c304853d09d6 0x2cbc25f85950bca 0x1405280a907d2) (w 0xcd432b86af0186 0xb1c15f82c51642 0x118c232845d1512 0x4ec00383af08ce)) (q (w 0x2de01b8039031a 0x2cbc40984eb15b9 0x9ac58f83e906ca 0x18242f284cf0a7a) (w 0x1c09d8af10c0a 0xb1c43a83bd031a 0x2f601c83af0796 0x165404bc5e5012d))) (q (q (w 0x140548b2f097e 0x195c35783e90186 0x2bb436883350106 0x16540548af681d3) (w 0x2d9426784c704d6 0x25c30041098806 0x196c26584cf0d5a 0x2940c080c304d6)) (q (w 0x3a41b2847507d2 0x1c07b80bd0212 0x2dc01b818d0276 0xf2c1638875077a) (w 0x165204bc039075e 0x197426380c30152 0x25c2f08b9910c2 0x4ec1d783cb058e))))) (q (q (q (q (w 0xdc01c818d000e 0x2e843b440378fae 0x7c40f78138812f 0x254205bc9a1032a) (w 0x55405b80bd8422 0x12fc5c38b2f00a6 0x2a405385950992 0x1a6c1f480c3000a)) (q (w 0x20c32b86830ce2 0xff457686d1066a 0x131420880971682 0x20e29e85f9031a) (w 0x1bc0a981b70129 0x192434c866d0d3a 0x195432c86570992 0xcc061826b0336))) (q (q (w 0xfa405281810076 0xd941b0836d08ea 0x104404b8b410106 0x20e29e818d098a) (w 0x6e438786b3020d 0x1a0434386830cca 0x164425f81e7170e 0x5c0b084d5085a)) (q (w 0x20c00180010026 0xebc44585f90a7a 0x2d04215813b07fa 0x1044210842f012e) (w 0x6340038039098a 0x4e2001c0370792 0x4e2040c1550102 0x14c0cd80910126)))) (q (q (q (w 0x95c31080811242 0x1abc3388279036e 0x2cbc57686530d12 0x29c1f4836516c2) (w 0xff41d78005014a 0x12fc2c8842b0276 0x17fc26b815b09a2 0x10bc04b8b410792)) (q (w 0x131401b84110842 0x20601c818d000e 0x13b401d80330335 0x9e40a983e9036e) (w 0xd841b6847500de 0x1a64356866d06ca 0x196c32b869f0c92 0x30c57b86550cb2))) (q (q (w 0x25cc26b815b0102 0xff41d780030bfe 0x25c5a0842b0276 0x13142088421085e) (w 0xf240c680070072 0x7bc0824003806e 0x25a40ca803383e6 0x2e1c02980bd0bc2)) (q (w 0xee445853d0992 0x6dc12b855b0c39 0x17fc26b815b04f2 0x165425f8b2f0076) (w 0x1405280a907d2 0x1635187010bc2 0x5c26a84bf170d 0x1406180010026)))))) (q (q (q (q (q (w 0x1a2432e86af0d36 0xebc00184731732 0x2d04215813b07fa 0x1044210842f012e) (w 0x6340038039098a 0x2582001c0370792 0x9c39740058c76 0x131404b807f1456)) (q (w 0x1c09d845b057e 0xc1e78039031a 0x1044210842f075e 0x9741e64003806e) (w 0xc0c68007075e 0x1d8c4a18782806f 0xe4262818d000e 0xe01b84110006))) (q (q (w 0x202a003c055079d 0x240c48f4037850a 0xa0c1504039844a 0x282201dc2b5056e) (w 0xec109821b111a 0x15600187548077 0xad415b82890541 0x2a3a03fc22500df)) (q (w 0xa82040c06b0a6a 0x20e15882b70436 0x14b40b4854709bd 0xb7c03081b08123) (w 0x20c14088068127 0x1fea04ac73f1036 0x201c15a4097851e 0x20c14582810542)))) (q (q (q (w 0x25e14380968107 0x3bc0448113028d 0x29e4be817e8113 0x29c205bc58d0479) (w 0x2dc30240bd8a3e 0x30e035870a816f 0x2f2074c2ed07d1 0x1d5205ec5c502d6)) (q (w 0x3be00187830106 0x1fe3aa807f0e59 0x602074c0e701d1 0x22b41e640f78182) (w 0xe0424d4107875e 0x41a084c9411136 0x1d8a083c7c501c6 0x44e02a803b8076))) (q (q (w 0x101208cc10b0281 0x21d43a541378bc6 0x14d42c241398e86 0x96c003413b874e) (w 0x1e20d83af05ce 0x2fc03fc00300fd 0x230403f41138226 0x1fe3c280ef0226)) (q (w 0x1c9a077c807035d 0xe409c842f006e 0xde1d78a390bba 0xa1445d80390e4d) (w 0x1fc23b803704d2 0x29ac01c87a4806f 0xe603f861907c6 0x1652089c0b3006e))))) (q (q (q (q (w 0x16c50341398d56 0x32406b800f0e4e 0x11dc460803701a6 0x15401c811300fe) (w 0xe60758118806f 0xa7a01bc0370ec5 0x44e15882b70436 0xa2c1408807123d)) (q (w 0xdc4d141138226 0x38c52c800e8233 0x46406480d70f8a 0xde3b1803700aa) (w 0x4e202ac2c11645 0x4661d785e10832 0xcf209cca930ee9 0x44c3c141418916))) (q (q (w 0x54e0e6823c828f 0xafc12d822b0231 0x1d0411288728233 0x1fc468872d08ee) (w 0x1d040a383af006e 0xc3aa807f08ee 0x30431b838c828f 0x5561e783cb0172)) (q (w 0x38c20c81190271 0xd9c0aa85e116d2 0xebc1f2803d13be 0x2e406088528233) (w 0x1f741e68aa70bd2 0x277c01e81f50232 0x17842cf87c507ca 0x51c01b807f075e)))) (q (q (q (w 0x1f140718a90806f 0x1cba08cc147075e 0x2ef209cc7911482 0x2a1c07280e7000e) (w 0x1f14089874107ca 0x10440a3807f075e 0x46418688810b7a 0x1b42003c0370f06)) (q (w 0xae4040407f8d06 0x1e00387750232 0x108c3968a410f05 0x1e01b80070ef6) (w 0x1d540038147020d 0xd0c18b40038006 0xde47d82b2800f 0x160fa81d10009))) (q (q (w 0x1e02083cb2b035d 0x158c27d41198006 0x556223833c828f 0x160a0adc5350359) (w 0xa7c15841618ad2 0x5e621089d082cb 0xc2a0bfcabd09b9 0xe9c41c418f8092)) (q (w 0x137a040c0810186 0xcf2061c54505a2 0x6c4184191886e 0x65e13489448327) (w 0x161a0d6c98f0a7d 0xe0c18b41b3873e 0x7162e587f6836f 0x71e30985390de1))))))) (q (q (q (q (q (q (w 0x1dfa0e5ca1f0efd 0x72e2da81cb0a42 0x176a0e6c8f10bb5 0x7343aa8b490242) (w 0xa820e5ca790396 0x15d448741cf949a 0x7a65268a0883cb 0x1e120f7c2a11235)) (q (w 0x25020f8c7f70b92 0x7de2f686270702 0xa1c0ffc8030ec9 0x241445f81fe841b) (w 0x29e410687f70b42 0x2b843b541ff8396 0x83426287e4841b 0x1f8430786110822))) (q (q (w 0x1fdc2d085b50bee 0xebc52188f4841f 0x1f9459986388423 0x1db2116c529098a) (w 0x172c10782870422 0x22fc106420f8fee 0x16d43088411120a 0x1f42106c7f70b42)) (q (w 0x8341458287045a 0x83c05987f70b46 0x29e42da85f703fe 0x9c438241cb8396) (w 0x91441386e683ff 0x29ac26c81d6841b 0xb8c193420f850e 0x8b62a582a08423)))) (q (q (q (w 0x1ffa0e5c5d70395 0x2b8a11acab9045a 0xbc54f82df0516 0x150c28d84db09ba) (w 0x462017c4c30b7a 0x18c59f41198396 0x72e0e5878084b3 0x157c55c822d0afd)) (q (w 0x2b8c16f422d93ea 0xe542c3425b82e2 0x17bc47d82d1067a 0xbc37f425d89b6) (w 0x158c417425f8eae 0x1ca428a89230e6a 0x1ea213cc28d0a0a 0xe9c2a187590a2a))) (q (q (w 0xa2628285850afe 0x1d5214dc2530ea9 0x23ec067877d0a2a 0xb1608c81cb056e) (w 0x158c13c88630511 0xb14140892311f6 0x4641d783c304be 0x5da12fc1cb0466)) (q (w 0x6a458b857f0a86 0xa0449188870ac6 0x8cc112880b0516 0x97e08c850504be) (w 0x241406785a904b9 0x1dfa12ec5430b7a 0x1d843da425f84be 0xa262b68ab684f3))))) (q (q (q (q (w 0x1d4a162c56d09f5 0x75c163c76b0a2a 0x136c12d87648597 0x130c2a1825d09ba) (w 0x14141e182cb0b7a 0xb2e12f81cb0232 0x248c2a188fb158d 0xb2c1408287058e)) (q (w 0x97c0e581190a0a 0x3ba165c80b058f 0xa1c443876500d6 0xb1c165828b0502) (w 0xb1e12f81190a0a 0xb2e282825d0c85 0xa1c1658a6b0eb9 0x464163878d0eda))) (q (q (w 0x96a12fc25f0396 0xbc26e84db050e 0x1d6c2de84c30a86 0x202c017c505141e) (w 0xf0c18685190a26 0x2c641b9810684b7 0x89449185630b0a 0xf8c140828b110e)) (q (w 0xb1e10382b4820f 0x89449185430afe 0xbc12d81070f5e 0x97c18685190a26) (w 0x72c08c85050786 0x1d5c12e875a805f 0x141c00185051016 0xbc0e580030a1e)))) (q (q (q (w 0x3bc101857e820f 0x1ac49185430233 0x1ca409c8735100e 0x4e614682810bee) (w 0x1d5c3ad8b130eb1 0x15fc2a187a884b7 0x1ac07782030276 0x23ec454825b0eea)) (q (w 0xa0449180030a0a 0x143c28281070272 0xbc0e580030a0e 0x248c403811881df) (w 0x1d943a987e500d6 0xa1c14085f701de 0x141c2878505020e 0x3be01781cb0006))) (q (q (w 0x3bc0e5850d0005 0xa84144402f805e 0x972077c9230516 0xa7c01b41078a56) (w 0x15fc2b18922806f 0x33e06788fa8233 0x173c0e088870589 0x4ee2a581c08273)) (q (w 0x13720e5c50b1301 0x168c4828b3d03b2 0x14a42a185bd0b42 0x96e28d8a228407) (w 0x97630685a91679 0x8f20c0c03d0301 0xac270425f82b2 0xae03182d701f6)))))) (q (q (q (q (q (w 0x2652144c48d15dd 0x14ac06142c58ba6 0xb2e285885a8187 0x23da179c1c91321) (w 0x3404442f5890e 0xc2e15389148113 0x2b9a187c2ed0ca1 0xd45ca43138a12)) (q (w 0xc9e13a88a6806b 0xe2044c33b0111 0x17c409d4039818e 0xc9209dc6110c26) (w 0x902016c103005a 0x2fc396432f8402 0x1d9219fc7630667 0x1d5a1a0c72f017e))) (q (q (w 0x141c3ae43438dfe 0x1d6a1a5c6430eb6 0xd0e37f83430a26 0xc7e18f834f05bd) (w 0x130c12d81d91679 0x201c434813886bb 0x1dac283876c8273 0xe4627483e486db)) (q (w 0xe4e28985070f19 0xe4c3c5850d0f5d 0x8360af820c8727 0xef621c844b0679) (w 0x2e1a1e4c44f147d 0x179c20243cf82ba 0x8fa1f4c46f076a 0x334451423f8452)))) (q (q (q (w 0xb6616c833c87fb 0x1fe41db83671355 0x7d43e443ff87d6 0xffe1ff87f907ce) (w 0xed41ff818107c9 0x1954062418188de 0x39c1db40c58c62 0x25344c540e78c6e)) (q (w 0x204a1ffcafb095a 0x9a43794401884e 0x67c35b89f88807 0x1016220880d0976) (w 0x60458d826b10a1 0x164c1158019057a 0x57c5ab86f3048a 0x22dc12241818a32))) (q (q (w 0x152c01b441b8de6 0xde30886130be2 0x1dda20fc4050ef5 0x16f412d4427805e) (w 0xbc20f8776885b 0x16942d3880e883f 0x91411582c88863 0x10e41dd83d6886f)) (q (w 0x3bc11a44418b7e 0x1fa440a862a81df 0x16fc19e83bd0922 0x8d615384990a92) (w 0x10443058a270951 0x14e415c8988888f 0xf841eb877d0893 0x11762df844713e2))))) (q (q (w 0x10e43058a770935 0x169422e44638c56 0xa8447d8567162a 0x117614582811246) (w 0x1df429c815f15a9 0x143c22e89050ffe 0x119c0a580830eaa 0x17b42df87410e5a)) (q (w 0x20e11a877f1452 0x117604185bf01dd 0xd762a1851b06b9 0x11c62df844f006d) (w 0xdd41b980890a05 0x183c2c185a10b52 0xacc14f82a30a96 0x898ac2))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,66527433515093),(2,33551713168274343802077212),(3,3837341644433029382212),(5,14295670953),(14,62871669684270893469147278),(19,1026941673467609245),(21,73753035317191153860919429),(22,8412710707491904209032),(23,16979255381),(25,69827377356839),(26,3689691127350883926025),(27,1139544860908814495),(28,999920074226901139),(29,17114144820),(31,87421308944516),(34,1035941177416278159),(35,1108003719927357575),(36,13355778183),(39,125906229543069),(42,27203967239142594794635270),(44,1044945627757289607),(55,17114202269),(60,923334691171475592),(63,162184005533772),(64,15101141161),(65,631425893080096172647840931893),(68,5132053814286147764397654186123420),(69,67102983763327300746215558),(72,125907236135081),(73,574468258824028433212132106404),(74,9408978987264984383518),(75,140204712566953),(76,103365100077108),(77,837764648178663557),(83,88859885128367218314510359),(91,4612100382582213353508),(94,1040457421158785193),(97,125907840344228),(98,3099179116718851145732),(103,139103590383793),(111,959382182841196677),(112,954862087519248519),(115,119989355976491104821460996),(116,391858252457172999),(119,140204713083111),(123,3136185199805092503558),(130,69827377872958),(131,139103590490300),(132,631425893670441575936614187166),(134,8117414171977157157012),(135,1139531116677685405),(137,16979927199),(140,9335115478367945072816),(144,16712015972),(155,4612109407376003186714),(156,5172603778516096750461322916217001),(157,1139544860908814510),(159,7010550965365929853073),(160,1013432526336262303),(161,122060220211335),(162,67103426624814251014062222),(163,9076843046387410395302),(169,4021660454836207239213),(170,1013431426824650909),(173,905319743711641736),(176,1062963875161702575),(178,12617875615),(183,9003056068993060610221),(188,54708505492010290637348932),(191,4949482416688578056022604863799428),(192,172883549038328856049208072214987915206686),(193,711654512695975969),(199,1035945575865442440),(200,1013431426019328157),(201,25691887528330433782775813),(203,11811676221),(207,15101296847),(211,123709957972125),(214,4021840609816753848364),(217,1062977069167222960),(219,941309501624598596),(220,216057927548972),(223,1135011022027219100),(225,76473007690310728194367508),(226,16980582631),(227,626464157734925425309504675881),(229,486445391383175204),(230,2039880),(231,140204712960191),(233,1071984268623061157),(235,139103523217576),(242,140204243230897),(244,140204712960188),(245,8117378109642684268596),(247,1148555360443162796),(248,16980582526),(251,1148557009710866622),(253,1071986467646464175),(255,148569731631282297734346997766),(257,9335174033409303806120),(260,12148007057),(262,626464154635858885387399536660),(263,16980582581),(264,4706083592785844875715963922743428),(266,127555094257828),(267,12483698833),(278,140204712984807),(282,140204712829087),(284,16979755060),(287,270248416993779732),(288,140203236565158),(292,103366241058964),(293,125906632220841),(296,454914145604149268),(298,1540255),(300,110511455912069),(301,1099008066954502308),(302,5132053815798227560791400915501224),(303,2213861519564692889641),(304,436895898468458528),(306,123709689569481),(307,4058752127208035786790),(309,31435281412775142526058503),(312,2066274051777483743252),(316,9371972902526926135401),(317,1099008066954502340),(319,12685000861),(324,1148538315932745878),(327,140204712648885),(333,92367097372725),(334,12818825246),(335,12819202207),(336,17114325164),(354,1071983720276877513),(355,16040460463),(356,25390246441303524251942918),(357,463926291520200745),(364,1031444175731146949),(377,4575283464424686755886),(378,127008694263967),(383,127008694149255),(385,122060220784775),(389,1148553159809163421),(391,27204041017111690512547879),(393,495452590638293065),(399,954878033323925636),(401,1031448023216472260),(403,562996686424023069),(407,1148544913941979311),(409,85767611654165),(410,224306412503116),(412,9371954918370355814558),(415,98966516178965),(416,7379508363184359145493),(417,1026930677478531177),(421,1035953269896061033),(430,76473561142190686250369192),(436,123709689569484),(438,8486529193585601749044),(439,38387453479846891496267846),(440,1062977070509400240),(454,1783494178157273166),(456,4095650118955552137298),(457,1035953272043544681),(466,1148545462221480112),(469,15101313169),(475,14647138180724011745284),(478,139103053717710),(484,139104060350621),(487,5963285945831437137960291096641541),(492,120960574849172),(496,1148557009039884501),(500,572007736318550042),(504,122060220711062),(507,1013428127551529110),(510,8117526762517597233299),(511,119688342051743856322674717),(512,240188478467435059386320781341),(513,57125582354459509609898025),(514,16980386005),(521,140204511649982),(525,4462657506695900887795517706543140),(527,16979329111),(531,16980279383),(534,1139540463600836772),(536,9113718510239037694120),(539,13958435597155716033786825627538849798),(544,139102919499972),(547,626469599118981647207580287008),(548,1067461420562309221),(554,1135030266232471708),(556,1098995419684708530),(558,77078356012267154514305077),(561,347130055922492080304867793284282065485982),(568,1139527816330862749),(573,38084668604606074516504606),(586,968387732626989206),(588,140201625632927),(623,1062977070777794724),(626,140203706269907),(638,1071984270166769830),(639,74357498236005668642955430),(640,68725181653069),(676,140204712829133),(680,1135037413527888044),(686,572025878461669447),(700,130307765813436),(719,69827377741886),(731,16712122597),(733,1121499673456427156),(748,846773495492747358),(749,2040040),(750,13490266260),(756,69825297096763),(757,562982392772861988),(777,139104060407996),(778,9335178535360133824669),(789,140203706269886),(790,9298185943824139460677),(791,42374132388109497791028127430919815206),(792,213856219611140),(793,436900846605959197),(795,218254266122244),(797,213858904293420),(798,222652312633348),(801,1035953266741813289),(817,1143996227424780340),(823,3318049),(833,3252519),(839,217707194990636),(840,222105241501740),(841,224854020571180),(842,261235719509737488),(848,216060075294796),(849,222657145061452),(850,3763586205431351590988),(861,3252549),(862,563000536124137532),(863,3318085),(872,217709342736460),(875,3542180230654153293840),(878,3318097),(883,32644834507256671550906388),(888,3984965149812410720297),(889,31435797858561011640344617),(895,1026930674324283433),(897,572025877991931983),(898,148569731631282299384419745798),(899,140202833862860),(900,14295408774),(902,8486403092793753395252),(904,125357748330601),(917,140203236565190),(947,81919253839900),(951,1116974629257904180),(979,1144031963700273247),(991,463922444504809545),(993,80274080735366),(994,51682885672982),(995,468430992672694351),(997,13490077833),(998,1148536116574019782),(999,463922444504735766),(1001,140202833838287),(1002,123710025072799),(1003,50583374045204),(1004,140202162692255),(1005,12147925126),(1006,69827377725500),(1007,10671546500),(1008,135802303979668),(1009,9002970490153102114949),(1011,495453140528439366),(1012,1148557009576755388),(1013,120960574963893),(1014,463922444504834121),(1015,140204712886453),(1016,3837377677628765970468),(1017,73753182891143743537709225),(1018,1040449725517078678),(1019,16980582646),(1022,9003024534998502449353),(1023,1148557009576886460),(1025,2040009),(1026,70126110207819738898301060),(1028,990909029768831124),(1029,1540265),(1030,15101296841),(1032,139103590645948),(1033,3320765255823988736044),(1035,16980582615),(1036,968384434159108228),(1037,17114202271),(1038,120960709206197),(1039,140200350449836),(1040,117112149426308),(1041,105015844151461),(1042,16980222109),(1044,47834460618772),(1045,1013428126947205270),(1046,69825498669118),(1049,17114800372),(1050,1144019321397502110),(1051,9002993009801110864020),(1052,123709018398917),(1053,14429642884),(1054,12147990664),(1055,16979984541),(1056,563017030140657693),(1057,959379434061930644),(1058,1212425),(1059,13490110609),(1060,121504424476732),(1061,10537205893),(1062,373831758179115028),(1063,1148557009711120606),(1066,30226466255621554296102916),(1067,563007134804353069),(1068,572010484829143110),(1070,138001528119390),(1071,31435797804513967284232230),(1072,69827377856604),(1073,436895898602479645),(1074,2040039),(1075,12752126013),(1077,130857454665901),(1078,9298230997419579539660),(1079,140204578291884),(1080,105016045330589),(1081,11812462749),(1083,136905708339381),(1084,3394583746320766631956),(1085,9298230997419579277484),(1086,138001393885276),(1088,125357748035653),(1089,563017029805252677),(1090,117658348609669),(1091,1040433780048076967),(1092,563009333223923732),(1094,12685058222),(1095,68725651431484),(1096,563003285440069692),(1097,3136252768095167610900),(1098,463926292795432998),(1099,436895898602676292),(1100,122602056810528),(1102,572010484829167686),(1103,85768417288277),(1104,1013430327111630998),(1106,68725651243059),(1109,139102516822173),(1111,572010485164269597),(1112,1108007568553975958),(1113,563003286043729937),(1114,1071984268556165296),(1116,1098996520874180756),(1118,563017029335293981),(1119,9335165015761937146024),(1120,562997787881611284),(1121,562997787881807901),(1122,130857454641328),(1123,1026918033095172228),(1124,105015978442917),(1125,4058752127208035762198),(1126,12752167057),(1127,123709488234655),(1129,16712122581),(1130,16712122420),(1131,16711868597),(1132,9076811512392852299974),(1133,1108009218089869510),(1134,140200551817364),(1135,9003038032051945513128),(1136,38387490413869084560539692),(1137,3837386689776091471910),(1138,134152566751365),(1139,2089141),(1140,103915996938399),(1141,3800484189480675614761),(1142,123709823754441),(1143,15101255887),(1145,15101173917),(1146,463918595878494230),(1148,12685025437),(1149,1523889),(1150,4949452701291341344343972727504932),(1151,103366240837765),(1152,1035937873579024425),(1153,1482925),(1154,139105000005820),(1155,4685936913317500280854),(1156,69521056619354309393874973),(1158,14295728309),(1159,140204243271857),(1160,7859218307238809895077),(1161,959377233696587923),(1163,140204511650014),(1164,118211795779765),(1166,15839396015),(1169,16980091054),(1170,9076870068535266418886),(1171,9002970490149545255045),(1172,1098995421160833157),(1173,16577634437),(1174,136351521906729),(1175,9261364533069014925476),(1177,7896021713497137275014),(1178,572025878662602781),(1179,4612172464368527310884),(1180,56826191711672146827321412),(1181,9076766473646993752159),(1182,16711868629),(1183,31131979875570177766735876),(1187,1130538760830238870),(1188,436899197338517535),(1191,572010485097603104),(1193,1148557008100319422),(1196,1139532216055480524),(1197,1139528917520589001),(1198,140200350449823),(1199,69825297080351),(1201,66498779337645890406162580),(1202,68725651243067),(1204,69827176046639),(1207,118209647722620),(1208,4575283472122610548780),(1211,1040453574143418569),(1213,68725651152941),(1217,3837386691975651647561),(1219,1148545463832150192),(1222,468429892825489444),(1225,140203236507838),(1227,122609975935006),(1228,1067478469435760772),(1229,3837359659931050491912),(1230,108312969494662),(1234,1040449725718405270),(1235,846773495492722782),(1236,1450000),(1239,4021840617514677665836),(1240,4021840617514677665853),(1241,4095636594410358423596),(1242,127557308907629),(1244,50583642480708),(1245,140204243140780),(1246,140203236368585),(1247,1040449725382860936),(1248,14631444681),(1249,73752887671172173986431108),(1250,38388006931716396070641746),(1251,1824027674583752780),(1252,1783495277937418316),(1253,1130537659036631188),(1254,9076798001593969721415),(1255,138544975421525),(1257,954862632442249232),(1258,981902929958609095),(1259,1044949476249747589),(1260,70126110207823587592184006),(1261,7674750867053080666247),(1262,1040453574142902404),(1263,69827377872990),(1264,32946918275626545650696196),(1265,2211030262614319319231187575676989),(1266,436893149621911583),(1267,140202431144134),(1268,123709957988553),(1270,13490364549),(1271,122601385640006),(1272,140204712960220),(1273,139105000005852),(1274,17114652849),(1275,609136020496080757307890385044),(1276,123709689569486),(1277,572025878662840349),(1278,572025878662783005),(1279,1139548161054679228),(1280,563003286043754525),(1281,563003286044188704),(1282,12147892357),(1286,14429520007),(1287,1035937876733272169),(1288,14429888659),(1289,118207433212039),(1290,1212551),(1291,14429708436),(1293,959370086871089300),(1294,103912372674652),(1296,10537312390),(1298,1108003720128938134),(1301,15101313225),(1304,1121517267790217349),(1305,9002898420463094104198),(1306,436899747228540957),(1309,1040449725517054102),(1310,70126147096801536703266948),(1311,139104060407965),(1313,1212439),(1315,1139548161054572701),(1317,125908377215123),(1319,1108003719927685270),(1320,1098995421161300116),(1321,11342610565),(1322,1148544913002610895),(1323,1108007568553951367),(1325,13490184327),(1326,1040455223679312073),(1327,139102651064477),(1328,13490110599),(1329,103365905580191),(1330,127554691580039),(1331,16980287669),(1332,129757943038121),(1333,16980025513),(1334,1031445275242733749),(1335,118209647952019),(1337,12617851025),(1340,2039977),(1341,1108007568822427783),(1342,127008023060627),(1344,9150634525732254580777),(1345,7933032307332180639879),(1346,609136020754357694537387278470),(1349,114358941221000),(1350,1108007568822427798),(1351,1044958822098567304),(1354,117110136520868),(1355,71637415128354257066598598),(1356,47834460635158),(1357,9408911461862038323398),(1360,1842018980395655174),(1362,9335178535359059845294),(1363,563017029805056045),(1364,436900846270406673),(1365,436900845800644625),(1367,140200484135007),(1368,436900846605951005),(1369,572010484694507549),(1370,1098994319703179412),(1373,4021858626415561875526),(1375,572025879535558743),(1376,563003285574426644),(1377,54708505568571483967103049),(1378,117111478722729),(1382,572010485164728352),(1383,626434233611070915574023757865),(1384,995412079304810661),(1385,15101296845),(1386,544994935452770340),(1387,15101280465),(1388,4464575992129231691817),(1391,1783494729120989230),(1394,4058752127208774099017),(1396,123709353959581),(1400,68725584339004),(1402,563017029335531597),(1403,1918587496001439842308),(1405,53332622811168),(1406,563003284634443793),(1407,6936768475076586381399),(1408,9371909846632638414880),(1409,240187571441019956135555612716),(1410,126459139006569),(1411,9371954918371362455710),(1416,11812585629),(1418,1148557009710727357),(1421,572004986935435337),(1424,1783478785128718412),(1426,120960574890117),(1427,563003285440184340),(1428,572025878663061566),(1429,963883583378350217),(1431,30830929165428868883472390),(1432,9187527981989809660036),(1434,14430150803),(1435,14905532195049400811564),(1436,14295302277),(1438,604186074354943536044875022504),(1440,15100870713),(1441,118211795378312),(1442,468429893160902701),(1443,118208171507848),(1446,68726725238869),(1447,69827377856572),(1448,2576175538225075449395465706487852),(1450,4058752127208505663561),(1451,3726512549656854413353),(1452,810742502202318997),(1453,54708505568571484302647369),(1455,572024229798355023),(1457,4464575992130506661895),(1458,68726725271643),(1459,68726724976693),(1460,563017029469773901),(1461,990909025943101573),(1462,15101313117),(1463,8117454704923425013893),(1464,554003234286264358),(1465,92919269867653),(1466,468430992672546863),(1467,563017030140862524),(1468,14647097629632178044934),(1478,16980025520),(1494,32947065759492297493610504),(1502,16980090908)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570404,get4 s2570404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23f2151c8fb0569 0xa8a23ac3ad0b1e 0xa2c1408479853e 0xf5c1b684488917) (w 0x16944f881eb07c2 0xa842b38b1508c6 0xa043b688fb0382 0x3bc2fb82870516)) (q (w 0x25c45f41eb8b7e 0x25e2f689050ec6 0x152c04b82a10211 0x7ac3f487ff0872) (w 0x25e25085bf07c6 0x2c52084c8bf03ed 0xf5a0f5c28b0542 0x16fc3068a311332))) (q (q (w 0xdb62bc860e83ef 0x16841b682810545 0x248c10384468547 0x200c2d081f70556) (w 0x1694455872d0296 0xa8c3a089ff0fee 0x176c2df83e30f4e 0x27fa0fbc7f70b42)) (q (w 0x168410181f70916 0x7de2df87f70bb6 0x183a101c1e70d29 0x113c52342a384d2) (w 0xae437842ab8b7e 0xf8606782b686db 0x16fc1ef80b30385 0x138c5ac83de8387)))) (q (q (q (w 0x248c47d816087bf 0x11fc48b41618502 0x10e4084833c8503 0x152414387ef051e) (w 0x4ee491813a8213 0x232a147c2a70931 0x2d144b842a7955e 0xb2c5ab8ad5057a)) (q (w 0xaf625f851302be 0x1d62223c2191245 0x11262df80ef0106 0x16fc07780830f55) (w 0x7cc4c18ade88c7 0x18dc18988950f7e 0x164c05480190592 0x1ffc1348b57048a))) (q (q (w 0xb2c26983490a72 0xbc25f815f16c6 0x20c3d440a98c32 0xa6c22484630152) (w 0x2a62df80ef141e 0x25a077c1090ed1 0x2a40778097846a 0xa3423840a98c32)) (q (w 0xed42aa82bc81df 0x1dd43df83130b26 0x1d542fb878508ca 0x2ec07341098536) (w 0xffc208820d016a 0xaaa05ac14b0956 0x2ef439682b310ba 0x2aac05a80bb9352))))) (q (q (q (q (w 0x1e141f187a70e82 0xa6c3aa87750a2a 0xe2c4d48088816b 0x10e422584a7067a) (w 0x60413480370822 0x4b42df80ef0efe 0x1e14232829b0eaa 0x107c05a81090eea)) (q (w 0x1d8a01bc77d0152 0xde01b808983ae 0x12ac1648411038d 0x100a054c02f15f6) (w 0x9ac05280a90592 0x834059847507ce 0xbc57d84ab0822 0x2a60af85150b7e))) (q (q (w 0x1e1205ac45d0f09 0xf9a05ac0b5012e 0x83405984751486 0x4260af85150b7e) (w 0x23c05d814b0e81 0x2a4084844f0306 0x4ea047c30d08ca 0x2840438085077a)) (q (w 0x26a438c83a900d2 0x3bc2df872d029e 0x23c18684650152 0x2d43aa80890536) (w 0xde3bd877d006e 0x16fc3ff835d0105 0x1dca041c7850a86 0x25a041c083012e)))) (q (q (q (w 0x20e04187850466 0xdd425681450305 0x5841c183790736 0x150c0e182d90792) (w 0x20442f785f10b56 0x27cc2ef861f0526 0x6da042c08308ca 0xae42c187650e1a)) (q (w 0x9741ef88fb0a56 0x16fc143828b06ba 0x16ac2d488110a86 0x154c04289f30be2) (w 0x11944f985df0c36 0x247449140858106 0x154c06785828113 0x22448285df0c36))) (q (q (w 0x72044c4650a86 0x22200ec09f03be 0x1044044c4a70706 0x2160418465010a) (w 0x16a414582871679 0x23e2a189f31022 0x23c20884650111 0x16fc04180850a0a)) (q (w 0xa1c4964083806e 0x1d52042c7550baa 0x24142d68459125a 0x20c2ea85bf010a) (w 0x2ef201bc77b006e 0x39407340838296 0x128401b4085876e 0x2d5c21b86f2806f)))))) (q (q (q (q (q (w 0xf4597408982be 0xf62047c3e507ce 0x52c3a8409781aa 0x44c3a0409f8e7a) (w 0xad410289228153 0x19c05ac0a1056e 0x20c05440bb8446 0x20c53981828107)) (q (w 0x32c00740838226 0x14b42a18a688153 0x20fc04140e58706 0x2ec38c4083844a) (w 0x12b401b838b0706 0x2ec04180368177 0x2c940bb815a8177 0x4ec0dd877500d6))) (q (q (w 0x12ac208800b0b7e 0x12b407280370176 0x20e01b8083006e 0x25600580950ee5) (w 0xc6c18b80150599 0x2ec35d8b208177 0x1174232809481cb 0x25601b808308ce)) (q (w 0xf8c3d38113006d 0x1e4a01bc083012a 0x28f2041c7b90a1a 0xdc3bd409581b2) (w 0x2940624037880a 0xdc2ed8780814b 0x7c430c81f681cf 0x101407385370ef6)))) (q (q (q (w 0xdc3c040e794ce 0x114a073c0e7038a 0xee41f740ef8812 0x44e28784f08213) (w 0xfba09dc5611249 0x21341e641458b3a 0xe7c2b781d2829f 0x3120adc1bb066e)) (q (w 0x18dc368838d083a 0xf6404a83d682c3 0x6061a4853e812b 0x1f1c1b0858f07c9) (w 0x13e40258188836f 0x23a412a41c389f6 0xa2c30941c59206 0xbdc1f741c78a96))) (q (q (w 0x75e1be858283a7 0x1ea0e9c48303a5 0x960948127004a 0xcf203dc48313d1) (w 0x49e21a844511de 0x12ea0efc3730679 0x12d423e819f13f2 0xcf2093c12703e3)) (q (w 0x165c0a241f79142 0x8362d08946828b 0xfc41fa840b0939 0x15ac1808a9a846b) (w 0x18c01f871484bb 0x3ac3e1403f80d2 0x285401f87430e36 0xa7a01fc10301fa))))) (q (q (q (q (w 0x12c12040eb8516 0x9cc12f404b8e56 0xa2e213877884bf 0xa6e1da846f0f7d) (w 0x1a14fc5430859 0xd944094007868e 0xaf605c8b788557 0xb2605c83b30799)) (q (w 0x4d62538135095d 0xc22189c5d1109d 0x10fc476435d86e6 0xe3644783cc86fb) (w 0x129a1cdc4851455 0x121425c43b788d6 0xf5e22183d88793 0x12d21efc3510969))) (q (q (w 0x3c441543e78866 0xffe46482b087eb 0x100e1da8b6507c9 0x295a202c48314ad) (w 0x4e454d440b88fa 0x14942d485f30bea 0xf7209cc9170abe 0x36c50d441d81b2)) (q (w 0x90e4528242883f 0xf2a213c8a516ad 0x10a439e442d8fe2 0x10de2478a8c886b) (w 0x12e4219843f03bd 0x10ec19e4439896a 0xc0446c4445889a 0x10fc56944498ba6)))) (q (q (q (w 0x113e46f88fa8897 0x6a222cc4291469 0xb5420e445d844a 0x10ee21d83da883b) (w 0x20821ebc0d507ad 0x285408183db0046 0x12ba011c44307ae 0x6ca1ebc4210a02)) (q (w 0x14b42c341b38a9a 0x10cc19e44438a8a 0x11ae25a839708c7 0x11c622587d50972) (w 0x12d2154c2630551 0x64647781a70322 0x6440f8847d02a9 0x112c231415591de))) (q (q (w 0x69e0f888ef0323 0x161c2be82190add 0x21cc47c825483e3 0x86449180ce88c7) (w 0xb642a2827a819f 0x279c53d830888eb 0xb862e182e08917 0xc1e395804b060d)) (q (w 0x1f32248c3950679 0xdde1bb837309ca 0x40200cc01910a9 0xcdc19c449981e2) (w 0x159424983128673 0x126e15d88968627 0xe1430d8367062d 0xe14253436788d2))))))) (q (q (q (q (q (q (w 0x144ef44a988d2 0x167c3ee82570c02 0x17444dd40058bc2 0xc161828a3a896f) (w 0x2daa25ec0d9124d 0xb9418c44c181b2 0x131e2e983f28633 0x18a45528207109d)) (q (w 0xe144f242078bda 0x81e2df82068993 0xa6014835905bd 0x29a0dbc35f036d) (w 0x29e1f583e50b1e 0x4da0b7c5c502dd 0xcb209bc3b10832 0xd6616782df873e))) (q (q (w 0x150c13d8ad1053d 0x12b420a8b02853f 0x2aea1afcafb0956 0x1e0038861068a) (w 0x167c1cfc1f513bd 0x26e0de809a8997 0x102a09dc51b0275 0x124c1bb41bd877e)) (q (w 0x102e15f842c86ef 0x27da04ac5c30129 0x7f4046442d949e 0x1dfa0fec0a3013a) (w 0x1172267c7750a1a 0x5bc0b5824b110e 0xae4191416f8986 0xf2c00c83cc8497)))) (q (q (q (w 0x2d344f189b88033 0xebc198841915e2 0x13ec0fc81c28647 0x17cc14041c38b02) (w 0x28ac203880c8503 0xe461c889de8663 0xf941e582e50495 0x28ac406845b0822)) (q (w 0x2041a5424b875e 0x26e21a5c24b0006 0x10645a68323099a 0x271400c445d8006) (w 0x116c25984110033 0x17843818b69011e 0xc341d7800308ba 0x11761a584e7074e))) (q (q (w 0x12ce3d985150ebd 0xd6c17289ef0961 0x157c436857d152e 0x204259845d04f2) (w 0x14141d7802f0786 0xd2c12583a70006 0x92e4fa89868103 0x16a443781f909f5)) (q (w 0x2b5c43541f98b9e 0x9e6282855f0502 0x5a42c383a30125 0xe4c10e85470122) (w 0x2462828279141e 0xcf41d182250885 0x2040018a0f0726 0xc1c4fa887a8127))))) (q (q (q (q (w 0x122423f80930abe 0x244282802f07c6 0x24e1e180030102 0x18ac1a1832f10dd) (w 0x133c2af8139122e 0x20404983c30122 0x1a942ca40918006 0x2f40b5817e8127)) (q (w 0x299205ec4c30b8a 0x4e60018505030e 0x5fe3ba85190ea9 0x4e600180810272) (w 0x20410ec7110005 0x18dc0558a9884f3 0x14fa197c6d1165e 0x58437d8861154e))) (q (q (w 0x178406080b91542 0x24c05580548173 0xf3418884191532 0x144c5b483af1052) (w 0x212401c40ab8006 0x2f43b1833f046e 0x2cc07c8061001e 0xe400740bd8786)) (q (w 0x1cb42088b7302c3 0x1d0405e88c1079a 0x4e404080030a0a 0x24c22d8a9901c6) (w 0x2da438183e508de 0x9e426284e70bc2 0xc040817f075e 0xebc17680e90f0a)))) (q (q (q (w 0x2f604087750122 0xebc38185e10155 0x3a604887848157 0x2e40bf816f0ec5) (w 0x131427385050156 0x2da41d787030006 0x9e405e80e90bc2 0x440b040ab8102)) (q (w 0x11dc197872f0e86 0x24c208842f08b6 0x1c0c5b48019011e 0x2ac3c983230bc2) (w 0x2441d78003017a 0x131409c84e70102 0x46017878304f2 0x440018081099d))) (q (q (w 0x6629988768023 0x294a040c38904c1 0xd8c4d9408f81ae 0x277c25388e103ea) (w 0x147427f40918b3e 0x922049c5d30986 0x24bc48240ab81ae 0x295a05cc5bd0a86)) (q (w 0x70a05ec5d1090a 0x13e40b8816b063e 0x9ec12d84c30ba6 0x1572074c5c50a36) (w 0xd844ef413986ca 0x1194501416186c6 0x5c624083e682df 0x23920bfc839151d)))))) (q (q (q (q (q (w 0x1faa0e1c4bd0b66 0x70a0fac3bb0866 0x16644e541c38b8e 0x9862ce8ab48493) (w 0xf341d883b300a9 0x3cc530405587a2 0x106421586d684f3 0xb6295802c85db)) (q (w 0x40a125c5230495 0x45c002431181aa 0x10541f484ab0fba 0x1194265400588ca) (w 0xc7e0a584ae822f 0xf62173c2e71335 0x166431242db85b6 0xcdc19d84528647))) (q (q (w 0x96e2e1825a865f 0xcd219fc58f09a5 0x7b427b41b7836e 0xd14300433583ce) (w 0x6721a1c425094e 0xf6200ac0150036 0xdfc022401b869e 0x29ac067844e808b)) (q (w 0xd162e08287171a 0x1d8a163c2c710f5 0x11fc25a434b91ce 0xd864468762869f) (w 0x92a1a2c3450ec5 0xa1c3b1424b874e 0xd1e1a38882850f 0xd8e0de84050679)))) (q (q (q (w 0x47608e813f04fd 0x259209fc0f30609 0xd244f0430584da 0x17fc1b683d886cb) (w 0x10fc404436d8822 0x171c51988b886ff 0x148c17d89d68727 0x6ce11081b28747)) (q (w 0xec625c84070975 0x4da1f2c2750719 0x12ac1a18091025e 0x1784236859f0bd2) (w 0x4be210886103a2 0x86447d827f0219 0x141a18090821b 0x17843ee827704de))) (q (q (w 0x5b405540058852 0x167c0cb87dc8123 0x108421487308157 0x5b651a8750826f) (w 0x2d4200fc01f001d 0x1ac414c4197884a 0x2cc1b642198372 0x9be0af89370dce)) (q (w 0x270a14cc8d70ec5 0x57c20d436d9252 0xf9c208842687cf 0x9d405f824487cf) (w 0xe9c0bf43e982be 0xf601e80f682ff 0x3de0178ac10f05 0xb6a077c0ef0245))))) (q (q (q (q (w 0x1d8a091c33d088a 0x3c424a42db8726 0x145c210840a8727 0xeec21d440582be) (w 0x10662dd8762880f 0x1f2132c26513ad 0x1f6050809d03aa 0x27613981530c05)) (q (w 0x54e01788c10f05 0x1d8a0eac5cd11b5 0x11dc3f64285850a 0x10ae48687628837) (w 0x64221dc0d51085 0x110e25c84bb0912 0xe5c0c8834f0679 0x3f20c8c44b0886))) (q (q (w 0x4bc3ee434f8e12 0xbdc1c9412f8842 0x43e087833c872f 0x110e15a84470561) (w 0x2a0a087c825021d 0x2974132444785ee 0x2ddc4d8886084cb 0x117c2f08421000e)) (q (w 0xb4c04a444f88d2 0x285407687c2812b 0x7ec31344538206 0x34c3b141fb8ace) (w 0xcec246848a81a7 0x8c6118876288bb 0x11d204ec5930139 0xddc1e4446f8b86)))) (q (q (q (w 0x11de07989a488eb 0x1d8a127c24f0ec5 0x9f43b1424d849a 0xa0e141876284fb) (w 0x1d8a06dc0db0ec5 0x35c3b140c98192 0x11fe2e3876281af 0xa42240c5c50ec5)) (q (w 0x8bc3b142918466 0x5ae0b58762845f 0x5da0b9c23302e5 0x91c3b141778466) (w 0x122641e8762848f 0x1d8a245c8ff0ec5 0x23343b144959232 0x6fe11981be8963))) (q (q (w 0x1d8a259c9390ec5 0x25bc3b144bd9266 0x13464898762899b 0x1d8a06fc0df0ec5) (w 0x23743b144d593a6 0x826104876289af 0x1d8a26cc9ed0ec5 0x28cc3b144e394da)) (q (w 0x13a6537876289cb 0x1d8a275c7db0ec5 0x20743b144ed952a 0x2e005876289df) (w 0x1d8a278ca110ec5 0x2b0c3b144f7940a 0x38611980e089f3 0x1d8a27dcac50ec5)))))))) (q (q (q (q (q (q (q (w 0x9c3b144ff96b6 0x13e0278762804f 0x1d8a280c7e10ec5 0x8cc1a0420f841e) (w 0x107e20f87628683 0x1d8a218c4310ec5 0x643b141c5838a 0x7d60fa87628033)) (q (w 0x1d8a074c0e90ec5 0x9243b1408f811e 0x98613087628493 0x1d8a0e1c1c30ec5) (w 0x5e43b140918122 0x256119809482f3 0xe9c406802d0655 0x8ce21783e4805b))) (q (q (w 0x64e06081930489 0x4421f2c1590489 0x276c51241118812 0x2c94054440985fa) (w 0xdfc3fe85970812 0xdfe1dc839d059e 0x3cc17e83f703ed 0xdfc59280cb001e)) (q (w 0xf6416a800e83ef 0x7dc1ed859706c6 0x103a1b1c37f0772 0xcf423e8a8d015a) (w 0x165c2cc81d306c6 0xee41bf81f707b6 0xcf407683f6815b 0x74e056843f0866)))) (q (q (q (w 0xf541928143003d 0x7c3f1800e803f 0xc0c17b81450772 0xe9c0e980ad0906) (w 0x2b4219843f067a 0x2b61d388ce803f 0x18920a2c7bf0f0d 0x74e2e885f3091a)) (q (w 0x9cc0ca81c9169d 0xa2a0e4c25302b2 0xbc3c141f7806e 0x165c2d3824e8607) (w 0x9e0138738849f 0x67a1b1c1591759 0x67e19b833b08ae 0xdfe24283df0791))) (q (q (w 0x14fa1cec05d1425 0x3ac12a434d869a 0x93c46a40eb8886 0x90e0ab82428793) (w 0xd321eac2310499 0x6d42f58b6702be 0xf7e3848102869b 0x292c3e5832505f2)) (q (w 0x9d43c142f985a6 0xbe40c743f78e5a 0xb4c19683250a3a 0x63e52587cb0772) (w 0x40a04ac52b0129 0xbe652583d30f96 0x252196c4170801 0xd4c0ef409585f2))))) (q (q (q (q (w 0x170c29787f30652 0x1f2c1dd85af05a6 0x25604a818f1496 0x25427183510921) (w 0x3a04ac3bb031e 0x170c04a841d1496 0x1740248328812b 0x126169852b012a)) (q (w 0x256243843907e9 0x18ec4e3839f1059 0x12a437a86f9135e 0x257a0c7c5ff0a7e) (w 0x7440c741df88da 0x1084430834304ae 0x63e2f0859f16ee 0x174c22d83bf07dd))) (q (q (w 0x6f4184425785f6 0x2bda0dec5cd03aa 0x46c009863d166e 0x2bd4040831d0766) (w 0x1544d782bb0712 0x113c43082ef03a2 0x117c234842116ee 0x2dc2009c5e10a1a)) (q (w 0x6f208dc96903ce 0x1520dec8650676 0xd5407741d18062 0x152077c4550052) (w 0x1aec05d4055857a 0xdba0eac6d10dae 0xaee0b0855508e6 0x1dda15ec4211111)))) (q (q (q (w 0x227c3bb42d3939e 0x1e0c430878485df 0x3be077812a85f3 0x1ddc095c0110ef1) (w 0x181219dc77b063b 0x28921a8c41104ea 0x37c007883b05fa 0x13ec024843109a2)) (q (w 0x11fc1b640df8772 0x1de406f83b901b6 0x9f408884e881bf 0x11fc272800f050a) (w 0x36c50b849509de 0xd5606d8a148223 0xd5408882dd01bd 0x1d5206fc779092a))) (q (q (w 0x35c08141b18362 0x1f740f787ac86db 0xd843c18733085e 0x9a414382850506) (w 0x842458249049e 0x37c3cb80d706da 0x121426b862883df 0xdbe3ee878486db)) (q (w 0xdbc1cfc42f0e59 0xdb4245828504d2 0x1ddc0108249049e 0x7bc11c81030f06) (w 0x37e06f877901ae 0x1b42088a1d1015 0x167c22d83ab096a 0x8e6278800e83df)))))) (q (q (q (q (q (w 0x8e2124c2850131 0xc9206fc77901be 0x1d52127c35706a6 0xd6c48e4353844a) (w 0xdb61b08ad70976 0xac4149859f0f09 0x1214241833d06da 0x4040a1845b08fa)) (q (w 0x1dec093878301e6 0x1cf206fc77901be 0x50e3c9872515fa 0x932124c0d30491) (w 0x1f743be82690902 0x324118878509fe 0x3c16987770696 0x8c63ba85f70222))) (q (q (w 0x92438c8afd0e59 0x1dd4118802100be 0x1dd427c877c8463 0x14042d9893a849b) (w 0x1cb4069804f094e 0x1cb21b6c38b15fa 0x9341b68afd050a 0x1dd416987770e32)) (q (w 0x3cc1aa80570086 0x8e2021c5f70462 0x1de4021805d00c6 0x22641f8404381be) (w 0x246141809080af 0x8c63bc84d91075 0x32409b881900ad 0x3fc0c180d701b6)))) (q (q (q (w 0x122424c8231108e 0x15e02180df0ef2 0x18c430086f50301 0x944160858b0766) (w 0xe3413b83d1079a 0x4dc05980310e5a 0x1dd406f80d301b6 0x22bc26a40d789d6)) (q (w 0x1e1c57e834b0cc6 0x34c06d81370ece 0x40c02b80df01ae 0xd143c140438086) (w 0xb6a021c04300af 0x1cba06bc0db06aa 0x620c0c7870846 0x10c3bc87810b9a))) (q (q (w 0xac411788228033 0x9240278231856e 0x954559874c8493 0x35c3cd82490e72) (w 0x8e613c82388493 0x1de2064c0c907a9 0x1ec43dd80df0492 0xd5408842498086)) (q (w 0xa144fd87388223 0x1eec13482870f06 0x95626c878e849b 0x10c06f824d0491) (w 0xa1442087388493 0x5e2126c5e104d2 0x1e6c12a8517057e 0x37c3bc824d01ae))))) (q (q (q (q (w 0x35e3aa80570086 0x9e2088423004d 0x9a414387dd0f05 0x9c3aa85170966) (w 0x8e43c782bf098a 0x35c088879b01be 0x1de400c87bb0492 0xd2c3bc82990086)) (q (w 0x20423d84aa8033 0x10e3ef80fc804f 0x10e021809102c9 0x2463cb84670e89) (w 0x35e25083e30675 0x107c00c80df8f02 0x8743bb41118832 0x3c06484810f02))) (q (q (w 0x8400c842b142a 0x8c420c40c98132 0x594064810282cb 0x8942ec40c98132) (w 0x1dec00c83e30f4e 0x9620b2c34b0086 0x60c02788c7110a 0xf8c47d8227045e)) (q (w 0x640b789a70032 0x10ac3bb404f8bc2 0x1e9c04c8165009e 0xd2c06480430ef6) (w 0xd2c3c2801907c6 0x8bc088404380ae 0x10e04c804307fe 0x13441a5819f093d)))) (q (q (q (w 0xa1c00c83e301ea 0x7141988a2b050a 0x177450a804301fa 0xf240108b30809f) (w 0x10c14185db0206 0xb641cc801c8043 0x91c0ba83dd14a2 0x7627b81f509da)) (q (w 0x37a04cc0110f01 0x85c2588205003a 0x3d425e80af06c2 0xa0c142801907c6) (w 0x2854010804304fa 0x4f415a401d81fa 0x3f400e83ab044e 0x70c50a806c803b))) (q (q (w 0x8406f40af8206 0x13c00e80af0032 0x6841638360803b 0xa0c143816b0346) (w 0x2be10a83608043 0xa1c3c181ef0f09 0x69415a8293011e 0x28540818021015e)) (q (w 0xec021804f003a 0x2444130401d803a 0x8623f83d907b6 0x1d2439981490e3d) (w 0x5b439e403b8306 0x1cf404f8a00809f 0x1dec14987a70b3e 0x641f182090962))))))) (q (q (q (q (q (q (w 0x10c1438783050a 0x11e2047c34b003a 0x27e021827d0506 0xc343bd8b290285) (w 0x641438783050a 0x2ca421a84aa815f 0x82064c3e30f4e 0x1e243ee800b0822)) (q (w 0x2bc06487ad0f2e 0x1e0c14182690032 0x27c01d834b050e 0x10c142801d011e) (w 0x9f447d82b50526 0x2b34027400b8086 0xa1400c877b0842 0xd2c00582870f06))) (q (q (w 0x74047809f0076 0x1d02005c043050a 0x6200ec72d126a 0x8600580db01ae) (w 0x1e0c3bb839f0fad 0x34c0598019041e 0x1dba01dc00b01b6 0x2c00c803b0132)) (q (w 0x1402b40218042 0x1d9c1a5879f08ca 0x8400580db0f2e 0x4dc3eb40058032) (w 0x54c399403b8606 0x36c06980b30076 0x6401080050016 0x1eec0418002800b)))) (q (q (q (w 0x6602d87548017 0x176a010c8c30009 0x1cb201dc5c903ca 0x8401d804380de) (w 0x219420d877e8077 0x13c2318740809f 0x1cb401d87750f0a 0x232010c0211006)) (q (w 0x87c04d80a306f2 0x1cb201dc05f0376 0x23bc1f4833d11e6 0x143bd8b41037a) (w 0x29e43aa81cd061a 0x176c09080210ef2 0x48420287548043 0x1453c85db0042))) (q (q (w 0xb2c3d94021839a 0x29e42db862d0eaa 0x205c3db81cd061a 0x8418187790b9a) (w 0x1e72010c865000a 0x13e0108817127a 0x1de453c852901cd 0x200c3c185db009e)) (q (w 0x1dda027c0210eee 0x1243ba40218042 0x24ac4e140578efa 0x234c2d285b901aa) (w 0x16e01085db0a52 0x16c02fc9fd0e59 0x734186804f000a 0x4840af82448107))))) (q (q (q (q (w 0x2d0449589c30166 0x16e404180050ef6 0x169453c8755061a 0x842ed852911a6) (w 0x1402d83f7039a 0x734186804f0bee 0x8e06a8022809f 0x16e4419804f0f09)) (q (w 0x283400740218042 0x29f4007404f9686 0xc1c4fa88b480b7 0x20e28d872b0abe) (w 0x124c12e85a9122d 0x8840f1408d867a 0x2661b589b2811f 0x1de200bc0170149))) (q (q (w 0x10f419e409b83ee 0x14d43aa409f88a2 0x2be06e8122814b 0x1172064c33708dd) (w 0x16f414f40d38ba2 0xee004803a81af 0x46a06ec8710239 0xfec19e40df83da)) (q (w 0x3d621082ec81cf 0xf9a081c2f10575 0x86c3aa411184de 0x4760b387548237) (w 0x1d52090c2130ea9 0x14b43aa41238446 0x4f62928754826f 0x1d520a1c5270ea9)))) (q (q (q (w 0x1ac3aa406780ce 0x186030875480d7 0x1d520a4c1850ea9 0x5a43aa4153830e) (w 0x196032875482cb 0x1d520b3c1a90ea9 0x6ac3aa4169835e 0x5b60c6818882d7)) (q (w 0x1b20b7c18d02e5 0xd8c5a7406d831a 0x7740b7417384e6 0xca20bac4e109b6) (w 0x2dd430e417980d6 0xd4c03741858aae 0xad41318290830f 0x8040b64189856e))) (q (q (w 0x224411d825082db 0x63615f84210816 0x6740cc88570405 0x2242c9826a833f) (w 0xcfc1e64089847a 0xf141e388788343 0x7020d1c15f15b2 0x1dd208dc11b0242)) (q (w 0x6963bc877f0f9e 0x4020d4c0611671 0x1441e741ab8032 0x634180850002) (w 0x2832028cb35001d 0x6402840858032 0xc92028c1a9009e 0x11c0c541af872a)))))) (q (q (q (q (q (w 0x6f616e88b8808f 0xf6c1ec84c105c1 0x5ba0e0c339160e 0x14ac16f415b82b6) (w 0x145442f416f85a2 0xee039803a8387 0xaaa039c26d047d 0x18743f389df16ea)) (q (w 0x7162f084bf11c2 0x58e29e816309a5 0x20fa0e6c37303ad 0x17440f541d786a6) (w 0x21e20f2c1e903c7 0x57c12980bf0846 0xd4c08e816a83d3 0x19603280a5096e))) (q (q (w 0x12dc02085470421 0x206419e848d0512 0x15cc2b8800d0012 0x1060ec8176801b) (w 0x4762b283770b09 0x464408810701ad 0x1fc456740d78a86 0x146c06b411982be)) (q (w 0x5240a340cf819e 0x2f454240d7827a 0xc8a05ec5d1090a 0x21ac0fc41478b2e) (w 0xcf20b5c55f130e 0xdfc069c47501a6 0x7662f9833c82ef 0xd4c4c388c506d1)))) (q (q (q (w 0x7ae2af8281027a 0x11aa0f7c54d0b05 0x5020fac4b90896 0x20d415a414182e2) (w 0x4f41a982b702ce 0x5060fa844b0282 0x5c60b2854704b5 0x7de1be87071455)) (q (w 0xec425d835b0679 0x62c0b3407b80f6 0x12dc0d981dd001a 0xe941b8824b090a) (w 0xe9c1a985850ace 0x184007400d814a 0x16744e640198032 0x1ddc001877882cf))) (q (q (w 0x9a405980ee8317 0xae4014889107a2 0xe141db40ef8842 0x2fe05f82328367) (w 0xccc0e782510ef9 0x1bc00282af0f06 0x73c0f18782839f 0x1dd41a9806f05de)) (q (w 0x2fc39641cf8ef6 0x73c1a9806f000a 0xa0bbc77702ee 0x73e0bb8779099e) (w 0x29c57d83b500fd 0x2440a584c9028a 0x1bc40d87310e8a 0x1e1c28682eb0f2e))))) (q (q (q (q (w 0x73c3cc879506a6 0x1fe0bb831d02ee 0x59419e848d1375 0x2941a983a502de) (w 0x26d40d040918ba2 0x2c143be84af0706 0x1d040ab814b0122 0x6c4199872d05de)) (q (w 0x1dec035806f1036 0x2461a9807f014a 0x6c419983f70485 0x1dec169806b00de) (w 0x2443bc8303005e 0xbe1a9807f014a 0x1fc017800d0255 0x5fc016400d8eee))) (q (q (w 0x12016c0a500d6 0xb5c02d400d801a 0x54c17d814302f2 0x9744fc402f8126) (w 0x121448b85a902d6 0x74c046406f8502 0x116c48b407f8abe 0x108430084a70bbe)) (q (w 0x8b41c185390f06 0x4f43bd89870afe 0x7ac00683530abe 0x5240b4408d801a) (w 0x1fa048c13d0242 0xd4c2af813d118a 0x23604687768127 0x48613685e516ed)))) (q (q (q (w 0x16ac2f984490679 0x30400a88928257 0x2094396401582ba 0x116c2468ab1067a) (w 0xc0c3bc89530626 0x1de2060c77b0f06 0x51630c8303099a 0x27d4209887d0565)) (q (w 0xd940d989ae82a7 0x182405b834902b2 0x10840c9889115e2 0x265c185872c82d3) (w 0x5ae2e886190e82 0xc540298151095d 0xaf41b283d082ef 0x3044cb417f8842))) (q (q (w 0x3063c189530c32 0x163c1a3803509e9 0x8ec1e683d10b16 0x70c0ca819b0c5e) (w 0xb2400a8121127e 0x2343bf842104a6 0x17443bd80051326 0xc540bf41938182)) (q (w 0x66c0b4823b07a2 0x48449f81c3032a 0x108412982c9002a 0x1084253877f132e) (w 0x54c046861908b6 0x64c3bd80050842 0x27c0e340158182 0x1df40f484b70e5a))))))))) (q (q (q (q (q (q (q (q (w 0x514046831303ca 0x2094558872c8243 0x116c246833d053a 0x1e0c18986190242) (w 0x540a2c77b0243 0x1cb41108b1082a7 0x94c19384b7054a 0x7ba0bfc005011a)) (q (w 0x129c1c182a1121e 0xcf4311845b0ba2 0x10840bf848d0926 0x5600a81530ef6) (w 0x12e120804b02d9 0x5600180150ef1 0xc3bc81210181 0x108413980b68243))) (q (q (w 0x23412981590242 0x5600a877b000a 0x34e1bf839b01a5 0x121448b837f0255) (w 0xc069c77901a6 0x143c3bf4015802a 0x762095c08d0243 0x26f4395841306f6)) (q (w 0x12c3ba877d1326 0x145428c812b0efa 0x56046801502a7 0x1fe074854500fd) (w 0x82c0b5886702d1 0x3a60468253002a 0xf2c11d80350331 0xcd42c78b2715ea)))) (q (q (q (w 0x94c16484f316e2 0xd60f681e70842 0x12bc4a483870d45 0x1a4434a814d07ae) (w 0x1dfc0b58169006a 0xc1400a897b017e 0xd6210808d04a6 0x1652060c1450181)) (q (w 0x94c3bf84bf0346 0x2dc43c85fb046e 0x94c01a815f126e 0x1dec0028421011a) (w 0x4ac00187790182 0xc0608778806b 0x12c26280e8816f 0x23405b8779017e))) (q (q (w 0x146c03f80350006 0xc3bc80350abe 0x15fc29187748097 0x6340af89370a72) (w 0xd42af820b0efa 0x23400a80b70842 0x54c3bd80050096 0x440694015811a)) (q (w 0x57c0444015802a 0x5600a8776806b 0x15241898959040d 0x214184404b8ba2) (w 0x2ce4007407f8212 0x19c01d807c8113 0x1c64022835d066e 0x2bf4084808500fe))))) (q (q (q (q (w 0x17444dd87750e5a 0x5402581870f06 0x206201dc0150fb2 0xfbc023806501da) (w 0x1dec0dd803b1162 0x541dc85d11376 0x26bc5b3403b8126 0x78415b4045836a)) (q (w 0x4740e681370aa2 0x1f4c31285f50236 0x12c1dc80bd0aca 0x7e2e88109003e) (w 0xec00f813d00dd 0x170c0de401f802a 0xc24540811c8077 0x51c0e98836808f))) (q (q (w 0x884023855f14aa 0x3c06c803b1376 0x4241f98a5701da 0x541dc85d10baa) (w 0x1f9c3be403b803e 0x10740a385530efe 0x190c17280ed001e 0x1244588a5707de)) (q (w 0xee42e8803b12ee 0x22200fc015003e 0xee0c180671686 0x11fc1dc80db14a1) (w 0xcf42a48782808f 0x5400f8493091a 0x16640fd827e8097 0xf64528896306ae)))) (q (q (q (w 0x1744396806581aa 0x123419e80150772 0xe0c500830d0926 0x116c2558411095a) (w 0x192037c04b003e 0x6e22680d50036 0x6c4cb814b0e59 0x541dc85d10c32)) (q (w 0x7c249848d067a 0x1dec037830d00cb 0xd62037c01f090a 0x543ba80a500d6) (w 0x7c249848d067a 0x32437f407d80de 0x2804397407f9202 0x116c1dc85d10036))) (q (q (w 0x7c249848d067a 0x1df200dc01500de 0x10ec1fb825307ce 0x1f4025801b0092) (w 0x124c246833d0a92 0x190a00dc015003e 0x6c03f8049137a 0x124c246833d002a)) (q (w 0x2a200dc07d003e 0xfb40fe80fb00ea 0x1a41d0832505fa 0x194167843b0306) (w 0x123419e8497002a 0x11c00d801f0926 0x124c246833d002a 0x7c242877b003e)))))) (q (q (q (q (q (w 0x218455389ae8037 0x11e0eb87bc803f 0x12e00d84af0842 0x1540188a2101f1) (w 0x39a032c4610da2 0x1943a88027010e 0x28c05080711076 0x1c94033812300f2)) (q (w 0xe0c1c583850946 0x20400d83e30096 0xe1407a8046804f 0x9c25684ab0716) (w 0x1e0a013c01b0f3e 0x12bc210804783ae 0x162c00f80468097 0x11e2348251079a))) (q (q (w 0x1c5441d80711515 0x22a032cb4701f2 0x20ec01c810b065e 0x19c03080190e2a) (w 0x75c02380b300ca 0x12844e480550062 0x11a422d8081129e 0x12c1c584a30706)) (q (w 0xada013c02708da 0x1c441d80f9023e 0x75c39180671516 0x12b41c1803986a6) (w 0x12ac1c5838501ea 0x1dd43bb8027095a 0x11e00d8784804f 0x1d02025c89f095d)))) (q (q (q (w 0x63400f405581d6 0x7e22f84690bc2 0x11b402ac0550f05 0x20402584a3003e) (w 0x2d2025c027008e 0x1cec030c0670246 0xe2c1c280f50e26 0x12b431984ab0706)) (q (w 0x1d12025c0270096 0x27f43ce846d01d6 0x196398801b0f3e 0xe0c1c580610e39) (w 0x27f43ce8065095a 0x12c398801b0f3e 0x3ac3a1404b804e 0x2fc319879108da))) (q (q (w 0x12c3c387930e5e 0x2882013c01b004e 0xb4a025c0b303a2 0x169c1fc406183ae) (w 0xf0408582e50162 0x3c402680190636 0x12942368741168e 0x2ac01c406588b6)) (q (w 0x129c1c1838b06a6 0x11c254804b00ca 0x1ddc3ba802700c2 0x12e07587828073) (w 0x1cb405f814b00a9 0x1e7202ac0270072 0x52c3a289fd01d6 0xe402a879f0e62))))) (q (q (q (q (w 0x137a013c01b004e 0x151c0b2808f0052 0x167c236874114c6 0x35c13f82ad0526) (w 0x75c2e984c30f06 0x141438884cf06a6 0x1e0a014c047004e 0x1cb44fe8039819e)) (q (w 0xa40238711099e 0x220456c4027804e 0xf82014c77f0efa 0x61202ac783051a) (w 0x7c009849b0b1e 0x1542f08421031e 0x4e3bf802911d6 0x1e0c01c81190ef9))) (q (q (w 0x3c40b3827a803f 0x1df429c845b089e 0x21840c780ef0e82 0x17dc210812f031a) (w 0x128400985d3003e 0x102a009c047004e 0x1624089401f82be 0xa65af855505d2)) (q (w 0xbbc009c0130ee9 0x55c13480b88073 0x53c3c180558572 0x1df405f83d110f2) (w 0x94c00f872d0666 0x7e01380130072 0x53c3c580550f21 0x7a405f83d110f2)))) (q (q (q (w 0x7c39781810682 0x4e01382530026 0x26bc35f82cd06cd 0x17ac5ab86f902ba) (w 0x8a45b3826d069a 0x105421285e1036a 0xe613983e4803f 0x42c1fe80dd0249)) (q (w 0x843c04055819a 0x18621b833c8043 0x62032c2fb04c9 0x3c40808a170196) (w 0x30c031815a80cf 0x62037c52b02de 0x1c608080fd018e 0x3b441d80191095))) (q (q (w 0xe544ec407180e2 0x1d629183370276 0x1e60bd80df0335 0x238a03ec3491025) (w 0x1114086407f8a22 0xd3a040c95d051e 0x6a43ef80878356 0x22e25180e48113)) (q (w 0x23617582a70f9d 0x412047c5d30efd 0x24e10c859f0132 0x26609881330b3d) (w 0x1e8a023c0470ef1 0x2d3a050c7b90036 0x1dda051c2730a7a 0x6c3a840138026))))))) (q (q (q (q (q (q (w 0x57c0cf40a58e8e 0x155c14b81048153 0x26e04d87828157 0xc5a058c4bf02c5) (w 0x2d61c484250d7a 0x2762f0809d10b1 0x94c4b480330385 0xc12019c5e10042)) (q (w 0x8428c8253003e 0x14c04c8150803f 0x4e4173866b07d6 0x7c1af89b30372) (w 0x45c4fe8465157e 0x26601085190006 0xc08b801f0d21 0x204a00fc0210a32))) (q (q (w 0x754022805300f2 0x8428c800704a6 0x57c2f581c4808b 0x1c351801f008a) (w 0xc129829b0206 0x7e17580210a32 0x6b405d8403036d 0x1b0417580210006)) (q (w 0x119c0bb40458d26 0xc5c18d84a704ea 0x1141c48425016a 0x8428c86910cde) (w 0x5f4471404585d6 0x1094214808b002e 0x94c03983050bd6 0xbac01085190006)))) (q (q (q (w 0x99c557807e802f 0x27402981d480f3 0x1c00f80b102e6 0xc129829b0206) (w 0xe17580210a32 0x7e3da801b0f41 0x155c0bd8b710c35 0x22e00a879e80a7)) (q (w 0xb2c0e5882d00f9 0x17ac049821916be 0x17840af80330146 0x109c4c680348067) (w 0xd6010851502be 0x622016c02d0ef5 0x8e0b883530046 0xd4c15a82a9056d))) (q (q (w 0x1040a0407d85ea 0x1061a981a9056e 0xd4c03e81bf056d 0x1f6010801b02aa) (w 0x1f2049c1270f05 0x242203ec779024e 0x1edc39b81a704ea 0x1f4050812702aa)) (q (w 0x1f63bd87790042 0x1dea050c0710e59 0xf8c19d86190082 0x1d02058c02100fa) (w 0x7ac02040898112 0x2c401080110116 0x8a008c07d0ef6 0x442e18021006e))))) (q (q (q (q (w 0x82008c07d0ef6 0x1f41f180110676 0xee426340118efe 0x1060c387848047) (w 0x206c1c1831f0e81 0x4f41a98785130e 0x1cb421484e70022 0x1e0c27380110082)) (q (w 0x840238021006e 0x1f652d83de8083 0x139c0088aff0081 0x22d4595408b86a6) (w 0x2442b1814909fa 0xf8c396808b04fe 0x1044fe8353027a 0xfa045c4e70022))) (q (q (w 0x22cc3a08a5b0e12 0x1ac188872d126a 0x104232808b061a 0xdc3c184e70022) (w 0x28201fc7790042 0xfc0338741126a 0x10602084e70022 0xd4c00c899d0361)) (q (w 0xef452780ed027a 0x1e0c2df83dd07b6 0xee4042808f0e12 0x662738041007e) (w 0x8400c80150f09 0x3dc01e87c4807f 0x22743c18465025e 0x4401ec28b0eee)))) (q (q (q (w 0x1de401f801909ce 0x3c41cb8060807f 0xbbc19983d08083 0x1ddc0bc82b91096) (w 0x1ac0a182fb100a 0x6401f8027005e 0x6601084e70022 0x206c39684590e81)) (q (w 0x223a017c353030e 0x1f3c47a845b16da 0x61c04383f701c6 0x1e143ba802f0ef6) (w 0x8401b80190efe 0x1dea017c0210136 0x1cb40fb803f88b2 0x1f418887850e82))) (q (q (w 0x8404d802f00d6 0xa6c350402f8ef2 0x155400380a70d02 0x133c3ba89df05d6) (w 0x6401084650efe 0x1dd44838088800f 0x1c008808701c6 0x8401b8783005e)) (q (w 0xc4400e802c8023 0x44035802f00fa 0x463bc80210136 0x82005c00b0f3d) (w 0x1c19d401d8136 0x342ea800b003a 0x1e01080190022 0x64008800d0f09)))))) (q (q (q (q (q (w 0x643bf400b8042 0x62c1d78390801b 0x84232800d0eee 0x1c016800b0022) (w 0x1e3bc80210136 0x1074027400b80e2 0x18cc3bb83b90b7e 0x1cb43a0814b08da)) (q (w 0x1e14035800b0932 0x3601080070036 0xf6c23684110955 0x297c384803b0e82) (w 0xee404280670b7e 0x6c3c2800d004e 0x17a006c021000e 0x1c00d87850016))) (q (q (w 0x3600687830042 0xbbc008c8af0e81 0x14400340198e5a 0x7445e8776803b) (w 0x24c00585e10e5a 0x6c3c2800d0ef6 0x2c1a003c021000e 0xb54592832506ea)) (q (w 0x16a005c2fb12ee 0x19402d400d80c6 0x14e40ed84dc803b 0x9a44308129004a) (w 0x1cc01c8705032e 0x84003825313be 0x1e0c1468106804b 0xc41ce80b3004a)))) (q (q (q (w 0x1c029852b00b2 0xbf407983f108b6 0x9e07080fe804b 0xf8c0528aa90e49) (w 0x943bf402d8036 0x116c19c8027005a 0x2c1c1c180590092 0x103411a85a30b2e)) (q (w 0x14ac1958375093a 0xfc4010801b00ba 0x963bd82fd01e6 0xe414988670e09) (w 0x2c1c51f87830b3e 0xc94223857b0aee 0x2cc06a880505c6 0x1740188009073a))) (q (q (w 0x3cc1f8845b0672 0x6c003825305fa 0x1df2017c0250042 0x1c45c82b90596) (w 0x14e41518782806f 0x57c0e589fd03fe 0x1c129877d0e5a 0x165c01b80b30042)) (q (w 0x834018877b144a 0x116c0038053004a 0x9c17e80f307e2 0x1740038053005e) (w 0xbf407983f108b6 0x1dfc01083e3008e 0x1e0c5de8106804b 0x1243a08777025e))))) (q (q (q (q (w 0x660248019022a 0x293c19280631075 0x11142cb82f7072a 0xee438480971172) (w 0x1344ea81ae804f 0x28fc0ce843d013e 0x4bc3c182f3104a 0x1d040ef80270eee)) (q (w 0x14e4010800704a6 0x16fc38488b8804f 0x27f40f487830eee 0xae41a480270e5a) (w 0x57c16581cb00a6 0x643a0877d08da 0xf8c0238021000e 0x1dec012877f0042))) (q (q (w 0x111c16282e28033 0x277411a83390702 0x174c00480f308ee 0x27c5b7400985f6) (w 0x34429180750652 0x2ac43c1872d177a 0x1dec3bb846d025e 0x2c17d85d30e82)) (q (w 0x240068a7d001e 0x2e010801b0032 0xea44e082570059 0x2c3d689bf0706) (w 0x6c00c8009001a 0xd44396400b8042 0x17840058155101a 0x11c00581270f06)))) (q (q (q (w 0x484005c02107c6 0x12b200cc021000e 0x1ea43a5814d08da 0xea416b8721003e) (w 0x341d183290706 0x29f417d8009001e 0x141400d83e30032 0x84003800b0a2a)) (q (w 0x7c417f801c8013 0x28ac1d3848300f6 0x6c00585050012 0xe5c08740098042) (w 0xc8424c400b8012 0x123c01583f102ea 0x10419e85970b46 0x6c003806f0a56))) (q (q (w 0x241cb80f10042 0x11044ad833c801b 0x2c39681e90eee 0x241cb80070042) (w 0x2c01987828017 0x1df43bf82cb0572 0x94c0068009025a 0x11c3bd80070042)) (q (w 0xb4a005c02107c6 0xf3439684110c2a 0x2cc3bd877710c6 0xeb43e580fb049e) (w 0x2694020820d0b3a 0x174c53e82fb0fea 0x2b400480f10016 0x2cc13840098012)))))))) (q (q (q (q (q (w 0x22bc208832d07b6 0xee452f85bf0e5a 0x6c3c2800704a6 0x4c010400b8042) (w 0x14c005800d8012 0x1dec014846d03be 0x1e1400380930f06 0x243ba80210036)) (q (w 0xbe2005c7410efe 0x5cc0548197035a 0x1dfc05581df0bee 0x11b41a18aab13be) (w 0x178400382530e82 0x8400d87850016 0x35442280090eea 0x1e1400589fd0e5a))) (q (q (w 0x1dea009c0210036 0x1cb2009c013034e 0x34193877b02aa 0x8400382530eee) (w 0x2e00580130033 0xc641c940138096 0x294445c833d0572 0x10b40268597080e)) (q (w 0x27f439680d501f6 0x1dd4010801b0f0a 0x4c00580f10012 0x2543bd401d8772) (w 0x4c00c800b003a 0x8c0e080fa8017 0x4fc38485d3149e 0x15403640138772)))) (q (q (q (w 0x3e0578445001e 0xcf400ec3010725 0x7e07885d3086e 0xf6c00f84110021) (w 0x4fc396870914a2 0x341dc8a5f0b7e 0x2c04987830ef6 0x46010801b0f0a)) (q (w 0x1c6406a84530025 0x27f42368aab0e5a 0x1e1400584a1001a 0x243ba80210036) (w 0x62009c7410022 0x4c3bd8011034e 0x35400780fa8027 0x1cb421b801d027e))) (q (q (w 0x2400689fd0772 0x1e1400585d3000e 0x3c400880210036 0xbd43bd400d8026) (w 0x2e0058013001a 0x2400585190ee9 0x26c004c021000e 0x9ac062400b8042)) (q (w 0x9142c9822b0586 0x94c0af8b570de6 0xc3a006c021000e 0x2740e48aa7082a) (w 0x1c12980030132 0x3e01081170bc2 0x1b740b0814d071d 0x4b434881351602))))) (q (q (q (q (w 0x44401985eb0bfe 0x15c0af80350146 0x2ca42328343001e 0x1c129877b022e) (w 0x243bc83c30042 0x3e00585e10c32 0x156c12f85931635 0xc00086fd0d1e)) (q (w 0x167c14a89df0996 0x6010800704a6 0x15c57483f707cd 0x116c3a080010eea) (w 0x94c00781f508e2 0x2c2fb8021000e 0x112000c0090ef2 0x7cc00b859304be))) (q (q (w 0x2d540d287bf00fe 0x1de4005800704a6 0x1dfc02b80210ef6 0x43c280090106) (w 0x97a001c77d0092 0x154c0228ae50b22 0x234315817b002e 0x116c233829d00f2)) (q (w 0x124041877f0006 0x1c129877d00ae 0x43c287790016 0xe00480210ef6) (w 0x1a440f80771515 0xe0c0a687191352 0x1d0423384a70956 0xfdc2ff80d50102)))) (q (q (q (w 0x1dd401a811104d2 0x17dc1e1800704a6 0x43c287790016 0xc00480210ef6) (w 0x40218784801f 0x119c555803f1352 0x243bd87790016 0x3540404011801e)) (q (w 0x109a009c26907ee 0x1d04009800d0852 0x1dec001800f0022 0xf0c010800704a6) (w 0x243bc800b0bee 0x1e140c880010f0a 0x84004818b0002 0x145428c80568003))) (q (q (w 0x600380210002 0xf2001c0090ef1 0x1e1400180090002 0xcec0108001002a) (w 0x1401080010012 0x0 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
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
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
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
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h44 h58 h59 h64 h76 h80 h81 h91 h92 h96 h108 h120 h128 h188
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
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
  have u17 := (R (R Z3985 u27 27) u91 91)
  have u33 := (R (R Z4051 u27 27) u91 91)
  have u97 := (R (R Z4052 u27 27) u91 91)
  have u53 := (R (R Z4059 u27 27) u91 91)
  have u117 := (R (R Z4060 u27 27) u91 91)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1166 85),(R u37 Z2287 37),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R Z323 u5 5),(R u96 Z1530 96),Z2412,Z3500⟩,⟨(R (R (R (R u76 Z616 76) u80 80) u92 92) u108 108),Z1808,Z2645,Z3824⟩,⟨(R (R Z962 u17 17) u27 27),(R u101 Z1998 101),(R u120 Z2908 120),(R (R Z4062 u27 27) u91 91)⟩⟩,⟨⟨(R u65 Z64 65),(R u120 (R u96 Z1223 96) 120),Z2341,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R Z404 u80 80),(R u96 Z1583 96),Z2435,Z3560⟩,⟨Z716,Z1848,(R u120 Z2678 120),Z3910⟩,⟨Z1027,Z2050,(R u121 Z2935 121),Z4125⟩⟩,⟨⟨(R u65 Z116 65),(R (R Z1312 u58 58) u154 154),Z2367,Z3327⟩,⟨Z479,Z1727,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3641⟩,⟨(R Z772 u80 80),(R u37 Z1906 37),(R (R Z2777 u53 53) u56 56),(R (R Z3965 u27 27) u91 91)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u121 Z2106 121),(R u121 Z2979 121),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R u76 Z181 76),(R Z1470 u157 157),Z2386,Z3427⟩,⟨Z510,(R Z1761 u97 97),Z2591,Z3746⟩,⟨Z899,(R u37 Z1960 37),(R u120 Z2838 120),Z4033⟩,⟨(R u85 Z1111 85),(R Z2169 u108 108),(R u57 Z3106 57),(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1180,(R u101 Z2311 101),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z344,(R u96 Z1540 96),Z2416,Z3506⟩,⟨(R Z643 u5 5),(R Z1814 u97 97),Z2650,Z3866⟩,⟨(R (R Z983 u81 81) u91 91),Z2022,(R u57 Z2923 57),Z4105⟩⟩,⟨⟨(R u65 Z68 65),(R u57 Z1242 57),Z2345,(R Z3260 u128 128)⟩,⟨(R u1 Z414 1),(R Z1605 u91 91),(R (R Z2457 u44 44) u176 176),Z3601⟩,⟨(R Z721 u80 80),(R Z1868 u108 108),(R u120 Z2684 120),Z3943⟩,⟨(R Z1037 u92 92),(R u120 Z2056 120),(R u121 Z2939 121),Z4133⟩⟩,⟨⟨(R u65 Z129 65),(R Z1335 u92 92),Z2371,Z3376⟩,⟨(R u76 Z488 76),(R Z1734 u33 33),Z2548,Z3649⟩,⟨Z779,(R u37 Z1911 37),(R u120 Z2793 120),Z3972⟩,⟨(R u21 Z1080 21),Z2135,(R u121 Z3026 121),(R u21 Z1080 21)⟩⟩,⟨⟨(R u76 Z185 76),Z1500,Z2390,Z3449⟩,⟨(R (R Z533 u12 12) u27 27),Z1771,Z2600,Z3757⟩,⟨Z922,(R u37 Z1971 37),(R u120 Z2842 120),Z4041⟩,⟨(R u21 Z1131 21),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u57 Z3118 57),(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨Z35,(R (R Z1206 u32 32) u56 56),Z2329,(R Z3207 u128 128)⟩,⟨Z363,Z1551,Z2424,Z3524⟩,⟨(R Z668 u69 69),Z1821,Z2657,Z3872⟩,⟨Z992,(R Z2035 u56 56),(R u57 Z2927 57),Z4112⟩⟩,⟨⟨Z88,(R u121 Z1271 121),Z2353,Z3317⟩,⟨Z455,(R (R u96 (R (R Z1655 u80 80) u92 92) 96) u128 128),(R (R Z2482 u108 108) u128 128),Z3608⟩,⟨Z730,(R u37 Z1875 37),(R u120 Z2690 120),Z3950⟩,⟨(R Z1041 u92 92),(R u57 Z2070 57),(R u121 Z2943 121),Z4145⟩⟩,⟨⟨Z157,(R Z1340 u92 92),Z2375,Z3388⟩,⟨(R u76 Z496 76),Z1750,(R (R Z2562 u58 58) u178 178),Z3665⟩,⟨(R (R Z798 u12 12) u32 32),(R u101 Z1933 101),(R Z2804 u117 117),Z3980⟩,⟨(R u21 Z1085 21),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z3037 121),(R u21 Z1085 21)⟩⟩,⟨⟨Z284,Z1517,Z2395,Z3475⟩,⟨(R u76 Z545 76),Z1782,(R (R Z2615 u59 59) u179 179),Z3773⟩,⟨Z929,(R Z1983 u167 167),(R u120 Z2886 120),Z4048⟩,⟨(R u21 Z1141 21),(R Z2218 u108 108),(R u121 Z3138 121),(R u21 Z1141 21)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u120 (R u96 Z1217 96) 120),Z2335,Z3211⟩,⟨(R Z377 u136 136),(R (R Z1574 u27 27) u32 32),Z2428,Z3548⟩,⟨Z677,(R (R Z1842 u44 44) u164 164),Z2667,(R (R Z3902 u27 27) u91 91)⟩,⟨(R Z1013 u148 148),Z2046,(R u121 Z2931 121),Z4117⟩⟩,⟨⟨(R u1 Z101 1),Z1296,Z2361,Z3322⟩,⟨Z469,Z1712,(R (R (R Z2486 u80 80) u108 108) u128 128),Z3632⟩,⟨(R Z745 u143 143),(R u101 Z1891 101),Z2753,Z3958⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u121 Z2093 121),(R u121 Z2975 121),Z4153⟩⟩,⟨⟨Z174,(R u21 Z1452 21),Z2381,Z3417⟩,⟨(R u76 Z500 76),Z1755,Z2580,Z3690⟩,⟨Z894,(R u101 Z1938 101),(R (R Z2827 u53 53) u56 56),Z4025⟩,⟨(R u85 Z1107 85),(R Z2165 u108 108),(R (R (R Z3101 u92 92) u108 108) u128 128),(R u85 Z1107 85)⟩⟩,⟨⟨Z288,(R Z1521 u32 32),Z2406,Z3493⟩,⟨(R (R (R u76 Z612 76) u80 80) u92 92),Z1798,Z2641,Z3816⟩,⟨Z942,(R u101 Z1988 101),(R u120 Z2898 120),(R (R Z4055 u27 27) u91 91)⟩,⟨(R u85 Z1156 85),Z2222,Z3166,(R u85 Z1156 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1168 85),(R u37 Z2290 37),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R Z326 u5 5),(R u96 Z1537 96),Z2413,Z3501⟩,⟨(R (R (R (R u76 Z617 76) u80 80) u92 92) u108 108),Z1809,Z2646,Z3825⟩,⟨Z968,Z2011,(R (R u120 Z2909 120) u128 128),(R (R Z4063 u27 27) u91 91)⟩⟩,⟨⟨(R u65 Z65 65),(R u96 Z1225 96),Z2342,Z3257⟩,⟨(R Z405 u80 80),(R u96 Z1587 96),Z2437,Z3561⟩,⟨(R Z718 u80 80),(R Z1865 u108 108),(R u120 Z2679 120),Z3916⟩,⟨Z1031,(R u120 Z2051 120),(R u121 Z2936 121),Z4126⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1313 u58 58) u154 154),Z2368,Z3328⟩,⟨(R Z480 u12 12),Z1728,(R u121 Z2516 121),Z3644⟩,⟨(R Z773 u80 80),(R u37 Z1907 37),(R u120 Z2790 120),Z3969⟩,⟨Z1076,Z2117,(R u121 Z2980 121),Z1076⟩⟩,⟨⟨(R u76 Z182 76),(R u85 Z1475 85),Z2387,Z3428⟩,⟨Z512,(R Z1763 u97 97),Z2592,Z3752⟩,⟨Z901,(R u37 Z1961 37),(R u120 Z2839 120),(R (R Z4034 u27 27) u91 91)⟩,⟨Z1128,Z2170,(R u57 Z3111 57),Z1128⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1182,(R u101 Z2313 101),Z3204⟩,⟨(R Z349 u69 69),(R u96 Z1541 96),Z2417,Z3517⟩,⟨Z645,(R Z1817 u97 97),Z2651,Z3868⟩,⟨(R (R Z988 u81 81) u91 91),Z2029,(R u57 Z2924 57),Z4106⟩⟩,⟨⟨(R u65 Z69 65),(R u57 Z1245 57),Z2346,(R Z3261 u128 128)⟩,⟨(R u1 Z420 1),(R u96 Z1634 96),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3602⟩,⟨(R Z723 u80 80),(R Z1869 u108 108),(R u120 Z2685 120),Z3944⟩,⟨Z1038,(R u120 Z2057 120),(R u121 Z2940 121),Z4134⟩⟩,⟨⟨(R u65 Z130 65),(R Z1336 u92 92),Z2372,Z3378⟩,⟨(R u76 Z489 76),(R Z1735 u33 33),Z2551,Z3651⟩,⟨Z781,(R u37 Z1912 37),(R u120 Z2794 120),Z3973⟩,⟨(R u21 Z1081 21),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z3027 121),(R u21 Z1081 21)⟩⟩,⟨⟨(R u76 Z187 76),Z1506,Z2391,Z3470⟩,⟨(R u76 Z539 76),Z1773,Z2606,Z3765⟩,⟨Z924,(R u37 Z1972 37),Z2849,Z4042⟩,⟨(R u21 Z1132 21),(R (R (R Z2195 u44 44) u59 59) u171 171),(R Z3129 u53 53),(R u21 Z1132 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u96 Z1213 96),Z2330,(R Z3208 u128 128)⟩,⟨Z373,Z1553,Z2425,Z3525⟩,⟨(R Z669 u69 69),Z1822,Z2661,Z3896⟩,⟨Z1001,Z2042,(R u57 Z2928 57),Z4113⟩⟩,⟨⟨(R u1 Z90 1),Z1288,Z2356,Z3318⟩,⟨Z459,(R (R u96 (R Z1656 u80 80) 96) u128 128),(R (R Z2483 u80 80) u108 108),Z3609⟩,⟨Z731,(R u37 Z1879 37),(R u120 Z2691 120),Z3952⟩,⟨(R u21 Z1044 21),(R u57 Z2074 57),(R u121 Z2944 121),Z4146⟩⟩,⟨⟨Z160,Z1409,Z2376,Z3390⟩,⟨(R u76 Z497 76),Z1752,(R (R Z2563 u58 58) u178 178),Z3668⟩,⟨(R (R Z800 u12 12) u32 32),(R u101 Z1934 101),Z2806,Z4017⟩,⟨(R u85 Z1103 85),Z2150,(R u121 Z3039 121),(R u85 Z1103 85)⟩⟩,⟨⟨Z285,Z1518,Z2399,Z3488⟩,⟨(R u76 Z547 76),Z1785,(R (R Z2616 u59 59) u179 179),Z3774⟩,⟨(R Z930 u81 81),(R u101 Z1985 101),(R u120 Z2888 120),Z4049⟩,⟨(R u21 Z1142 21),(R Z2219 u108 108),(R u121 Z3143 121),(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u96 Z1219 96),Z2336,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R Z400 u80 80),(R (R Z1576 u27 27) u32 32),Z2430,Z3551⟩,⟨Z683,(R (R Z1843 u44 44) u164 164),(R u120 Z2674 120),Z3906⟩,⟨(R Z1014 u148 148),(R u120 Z2047 120),(R u121 Z2932 121),Z4121⟩⟩,⟨⟨(R u1 Z102 1),Z1305,Z2362,Z3323⟩,⟨Z476,Z1723,(R (R (R Z2487 u80 80) u108 108) u128 128),Z3635⟩,⟨(R Z748 u143 143),(R u101 Z1895 101),Z2770,Z3959⟩,⟨(R u85 Z1060 85),(R u121 Z2096 121),(R u121 Z2976 121),Z4166⟩⟩,⟨⟨(R u76 Z175 76),(R u21 Z1456 21),Z2382,Z3418⟩,⟨(R u76 Z501 76),Z1756,Z2588,Z3691⟩,⟨Z896,(R u101 Z1939 101),(R (R Z2829 u53 53) u56 56),Z4026⟩,⟨(R u85 Z1108 85),(R Z2166 u108 108),(R (R (R Z3103 u92 92) u108 108) u128 128),(R u85 Z1108 85)⟩⟩,⟨⟨(R Z296 u69 69),(R Z1524 u32 32),Z2408,Z3495⟩,⟨(R (R (R u76 Z613 76) u80 80) u108 108),Z1799,Z2642,Z3817⟩,⟨Z943,(R u101 Z1995 101),(R u120 Z2904 120),(R (R Z4056 u27 27) u91 91)⟩,⟨(R u85 Z1157 85),Z2276,Z3167,(R u85 Z1157 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1169 85),(R Z2299 u173 173),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z334,(R u96 Z1538 96),Z2414,Z3503⟩,⟨Z622,Z1811,Z2647,Z3854⟩,⟨Z969,Z2016,(R (R u120 Z2910 120) u128 128),(R (R Z4064 u27 27) u91 91)⟩⟩,⟨⟨(R u65 Z66 65),(R u120 (R u96 Z1226 96) 120),Z2343,(R Z3258 u128 128)⟩,⟨(R u1 Z408 1),(R u96 Z1588 96),Z2444,Z3598⟩,⟨(R Z719 u80 80),(R Z1866 u108 108),(R u120 Z2680 120),Z3917⟩,⟨Z1034,(R u120 Z2053 120),(R u121 Z2937 121),Z4131⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1314 u58 58) u154 154),Z2369,Z3351⟩,⟨(R Z481 u12 12),Z1729,Z2541,Z3645⟩,⟨(R Z774 u80 80),(R u37 Z1908 37),(R u120 Z2791 120),Z3970⟩,⟨(R u21 Z1077 21),Z2122,(R u121 Z2981 121),(R u21 Z1077 21)⟩⟩,⟨⟨Z183,(R u85 Z1487 85),Z2388,Z3443⟩,⟨Z525,Z1765,Z2593,Z3754⟩,⟨(R Z908 u17 17),(R u37 Z1969 37),(R u120 Z2840 120),Z4038⟩,⟨Z1129,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u57 Z3112 57),Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1188,(R u101 Z2317 101),(R Z3205 u128 128)⟩,⟨(R Z352 u69 69),(R u96 Z1542 96),Z2420,Z3519⟩,⟨Z647,Z1818,Z2655,Z3870⟩,⟨Z989,(R Z2032 u56 56),(R u57 Z2925 57),Z4107⟩⟩,⟨⟨(R u65 Z70 65),(R (R Z1256 u17 17) u27 27),Z2347,(R Z3262 u128 128)⟩,⟨(R u65 Z443 65),(R u96 (R (R Z1653 u80 80) u92 92) 96),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3603⟩,⟨Z724,(R Z1870 u108 108),(R u120 Z2686 120),(R (R Z3945 u27 27) u91 91)⟩,⟨(R Z1039 u92 92),Z2064,(R u121 Z2941 121),Z4140⟩⟩,⟨⟨Z141,(R Z1337 u92 92),Z2373,Z3380⟩,⟨Z492,(R Z1737 u33 33),Z2553,Z3661⟩,⟨Z786,(R u37 Z1913 37),(R u120 Z2795 120),Z3978⟩,⟨(R u21 Z1083 21),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z3028 121),(R u21 Z1083 21)⟩⟩,⟨⟨Z190,Z1507,Z2392,Z3471⟩,⟨(R u76 Z542 76),Z1774,Z2610,Z3767⟩,⟨Z926,(R u37 Z1973 37),Z2850,Z4043⟩,⟨(R u21 Z1133 21),Z2214,(R u121 Z3132 121),(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u120 Z1215 120),Z2332,Z3209⟩,⟨(R Z375 u136 136),Z1569,Z2426,Z3545⟩,⟨Z671,Z1831,Z2662,Z3897⟩,⟨(R Z1011 u148 148),(R u120 Z2043 120),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4114⟩⟩,⟨⟨(R u1 Z92 1),Z1293,Z2358,Z3319⟩,⟨Z465,(R (R u96 (R (R Z1657 u80 80) u92 92) 96) u128 128),(R (R (R Z2484 u80 80) u108 108) u128 128),Z3612⟩,⟨Z734,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u120 Z2692 120),Z3953⟩,⟨(R u21 Z1046 21),(R u57 Z2076 57),(R u121 Z2973 121),Z4147⟩⟩,⟨⟨(R Z163 u12 12),Z1447,Z2378,Z3412⟩,⟨(R u76 Z498 76),Z1753,(R (R Z2565 u58 58) u178 178),Z3670⟩,⟨(R (R Z803 u12 12) u32 32),(R u101 Z1936 101),Z2823,(R (R Z4018 u27 27) u91 91)⟩,⟨(R u85 Z1105 85),Z2161,Z3052,(R u85 Z1105 85)⟩⟩,⟨⟨Z286,Z1519,Z2400,Z3489⟩,⟨(R Z564 u91 91),(R Z1788 u33 33),(R (R Z2618 u59 59) u179 179),Z3810⟩,⟨(R Z932 u81 81),(R u101 Z1986 101),(R u120 Z2892 120),(R (R Z4053 u27 27) u91 91)⟩,⟨(R u21 Z1144 21),(R Z2220 u108 108),(R u121 Z3144 121),(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u120 Z1221 120),Z2339,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R Z401 u80 80),(R (R Z1578 u27 27) u32 32),Z2432,Z3553⟩,⟨Z705,(R (R Z1844 u44 44) u164 164),Z2676,Z3907⟩,⟨(R Z1015 u148 148),Z2048,(R u121 Z2933 121),Z4122⟩⟩,⟨⟨(R u1 Z103 1),(R (R Z1310 u58 58) u154 154),Z2365,Z3325⟩,⟨Z477,Z1724,Z2488,Z3637⟩,⟨Z769,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2771,Z3960⟩,⟨(R u85 Z1062 85),(R u121 Z2100 121),(R u121 Z2977 121),Z4167⟩⟩,⟨⟨(R u76 Z176 76),(R u21 Z1462 21),Z2383,Z3420⟩,⟨Z503,Z1758,Z2589,Z3694⟩,⟨Z897,(R u101 Z1941 101),(R (R Z2830 u53 53) u56 56),Z4027⟩,⟨(R u85 Z1109 85),(R Z2167 u108 108),(R (R (R Z3104 u92 92) u108 108) u128 128),(R u85 Z1109 85)⟩⟩,⟨⟨(R Z298 u69 69),(R u96 Z1527 96),Z2409,Z3496⟩,⟨(R (R (R (R u76 Z614 76) u80 80) u92 92) u108 108),Z1800,Z2643,Z3821⟩,⟨Z946,(R u101 Z1996 101),(R (R u120 Z2906 120) u128 128),(R (R Z4057 u27 27) u91 91)⟩,⟨(R u85 Z1158 85),(R u37 Z2278 37),Z3168,(R u85 Z1158 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u85 Z1170 85),(R u101 Z2304 101),(R (R Z3183 u58 58) u190 190)⟩,⟨Z335,(R u96 Z1539 96),Z2415,Z3505⟩,⟨(R Z640 u5 5),(R Z1813 u97 97),Z2649,Z3865⟩,⟨Z972,Z2020,(R (R u120 Z2911 120) u128 128),Z4103⟩⟩,⟨⟨(R u65 Z67 65),(R u120 (R u96 Z1228 96) 120),Z2344,(R Z3259 u128 128)⟩,⟨(R u1 Z411 1),(R u96 Z1589 96),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3599⟩,⟨(R Z720 u80 80),Z1867,Z2683,Z3940⟩,⟨(R Z1036 u92 92),(R u120 Z2054 120),(R u121 Z2938 121),Z4132⟩⟩,⟨⟨(R u65 Z128 65),Z1332,Z2370,Z3359⟩,⟨(R u76 Z486 76),Z1732,Z2547,Z3647⟩,⟨(R Z775 u80 80),(R u37 Z1910 37),(R u120 Z2792 120),Z3971⟩,⟨(R u21 Z1078 21),Z2126,(R u121 Z2982 121),(R u21 Z1078 21)⟩⟩,⟨⟨(R u76 Z184 76),(R u85 Z1488 85),Z2389,Z3445⟩,⟨Z530,Z1770,Z2594,Z3756⟩,⟨Z921,(R u37 Z1970 37),(R u120 Z2841 120),Z4039⟩,⟨(R u21 Z1130 21),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u57 Z3117 57),(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1194,Z2325,(R Z3206 u128 128)⟩,⟨Z353,Z1544,Z2421,Z3521⟩,⟨Z648,Z1819,Z2656,Z3871⟩,⟨Z990,(R Z2034 u56 56),(R u57 Z2926 57),Z4111⟩⟩,⟨⟨(R u65 Z71 65),(R u121 Z1268 121),Z2348,Z3263⟩,⟨(R u65 Z447 65),(R (R u96 (R Z1654 u92 92) 96) u128 128),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3604⟩,⟨Z727,(R u37 Z1873 37),Z2689,Z3949⟩,⟨(R Z1040 u92 92),(R u57 Z2067 57),(R u121 Z2942 121),Z4141⟩⟩,⟨⟨Z151,(R Z1338 u92 92),Z2374,Z3382⟩,⟨Z495,Z1749,Z2560,Z3663⟩,⟨Z792,(R u101 Z1932 101),Z2797,Z3979⟩,⟨(R u21 Z1084 21),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z3036 121),(R u21 Z1084 21)⟩⟩,⟨⟨(R Z272 u5 5),Z1510,Z2394,Z3473⟩,⟨(R u76 Z543 76),Z1775,Z2613,Z3769⟩,⟨Z927,(R u37 Z1974 37),(R Z2858 u117 117),Z4047⟩,⟨(R u21 Z1140 21),(R Z2217 u108 108),(R u121 Z3137 121),(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u96 Z1216 96),Z2333,(R Z3210 u128 128)⟩,⟨(R Z376 u136 136),Z1573,Z2427,Z3547⟩,⟨Z674,(R (R Z1839 u44 44) u164 164),Z2663,Z3901⟩,⟨(R Z1012 u148 148),(R u120 Z2045 120),(R u121 Z2930 121),Z4115⟩⟩,⟨⟨(R u1 Z99 1),Z1294,Z2359,Z3321⟩,⟨Z466,(R (R u96 (R (R Z1658 u80 80) u92 92) 96) u128 128),(R (R Z2485 u80 80) u128 128),Z3613⟩,⟨Z742,(R u101 Z1889 101),Z2697,Z3954⟩,⟨(R u21 Z1050 21),(R u57 Z2080 57),(R u121 Z2974 121),Z4152⟩⟩,⟨⟨(R u76 Z172 76),(R u21 Z1449 21),Z2380,Z3415⟩,⟨(R u76 Z499 76),Z1754,(R (R Z2567 u58 58) u178 178),Z3689⟩,⟨Z883,(R u101 Z1937 101),Z2824,Z4022⟩,⟨(R u85 Z1106 85),(R Z2164 u108 108),(R (R Z3100 u92 92) u128 128),(R u85 Z1106 85)⟩⟩,⟨⟨Z287,Z1520,Z2401,Z3491⟩,⟨(R u76 Z593 76),Z1796,(R (R Z2619 u59 59) u179 179),Z3813⟩,⟨(R Z934 u81 81),(R u101 Z1987 101),(R u120 Z2897 120),(R (R Z4054 u27 27) u91 91)⟩,⟨(R Z1154 u151 151),(R Z2221 u108 108),Z3158,(R Z1154 u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u96 Z1222 96),Z2340,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R Z403 u80 80),(R u96 Z1582 96),Z2434,Z3559⟩,⟨Z714,Z1845,Z2677,Z3909⟩,⟨Z1018,(R u120 Z2049 120),(R u121 Z2934 121),Z4123⟩⟩,⟨⟨(R u1 Z104 1),(R (R Z1311 u58 58) u154 154),Z2366,Z3326⟩,⟨Z478,Z1726,(R u57 Z2490 57),Z3639⟩,⟨(R Z771 u80 80),Z1905,(R (R Z2776 u53 53) u56 56),Z3964⟩,⟨(R u85 Z1066 85),(R u121 Z2102 121),(R u121 Z2978 121),(R u85 Z1066 85)⟩⟩,⟨⟨(R u76 Z178 76),(R u21 Z1467 21),Z2385,Z3424⟩,⟨Z505,(R Z1760 u97 97),Z2590,Z3742⟩,⟨Z898,(R u37 Z1959 37),(R u120 Z2837 120),Z4032⟩,⟨(R u85 Z1110 85),Z2168,Z3105,(R u85 Z1110 85)⟩⟩,⟨⟨Z317,(R u96 Z1529 96),Z2411,Z3498⟩,⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z1801,Z2644,Z3823⟩,⟨(R (R Z957 u17 17) u27 27),(R u101 Z1997 101),(R (R u120 Z2907 120) u128 128),(R (R Z4058 u27 27) u91 91)⟩,⟨(R u85 Z1159 85),(R u37 Z2284 37),Z3178,(R u85 Z1159 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
