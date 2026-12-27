import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2612791 : Store4 := (node (node (node (node (node (lf 57349) (lf 3288703013) (lf 15906513101) (lf 811059)) (node (lf 9887797121270329483268) (lf 132503030833297) (lf 121510599237781) (lf 3449251)) (node (lf 14429642887) (lf 4362575931) (lf 69825498701903) (lf 3440955)) (node (lf 1315079681447600132) (lf 106115557171377) (lf 15638257833) (lf 3539303))) (node (node (lf 13221568645) (lf 15906349229) (lf 7449862223) (lf 1711436586065690684)) (node (lf 44531361882121) (lf 169328817643556) (lf 14564384919) (lf 3375385)) (node (lf 7969822190145161576596) (lf 139101174472891) (lf 17114587343) (lf 3293511)) (node (lf 56628540203047) (lf 14295867589) (lf 16980484269) (lf 3506547))) (node (node (lf 13355786375) (lf 12819226791) (lf 62128917192783) (lf 1720444884832075838)) (node (lf 117108257235091) (lf 1396149973036613654) (lf 14832853147) (lf 3309861)) (node (lf 14966513807) (lf 69823350956079) (lf 141302345441489) (lf 3375445)) (node (lf 22542605918217) (lf 126458200178887) (lf 132507192058063) (lf 3473791))) (node (node (lf 2751602697) (lf 62126769446953) (lf 132506252353681) (lf 141303419248833)) (node (lf 47832446984199) (lf 864792845495894168) (lf 6241820749) (lf 3326251)) (node (lf 53330676293649) (lf 12819292335) (lf 15570862244) (lf 3318163)) (node (lf 128105521225897) (lf 1695949) (lf 13577312605488510795824) (lf 1753174)))) (node (node (node (lf 1204357) (lf 3020201997) (lf 13758931085) (lf 2089175)) (node (lf 94567664820356) (lf 132504104607889) (lf 118761551593620) (lf 3383707)) (node (lf 153933775577110) (lf 8389107771) (lf 12913288357932669026382) (lf 3375425)) (node (lf 99517145063557) (lf 141300197695665) (lf 1941613) (lf 3211631))) (node (node (lf 11074183301) (lf 3288719399) (lf 14966989007) (lf 141304224653501)) (node (lf 6493974569610265067656) (lf 846777897163456660) (lf 119311441764505) (lf 3490073)) (node (lf 1270064576834265106) (lf 139101174472877) (lf 1585320401457348688) (lf 3424585)) (node (lf 10847144912193109417990) (lf 116561924366468) (lf 69826572574823) (lf 3219847))) (node (node (lf 13355901063) (lf 16040583343) (lf 62128917192781) (lf 17249067199)) (node (lf 117110136316053) (lf 106115288719541) (lf 53332555817045) (lf 3309863)) (node (lf 999903581619568782) (lf 11732696719620923932718) (lf 8302034753247350751392) (lf 3490133)) (node (lf 10920940888539839889416) (lf 5436399685) (lf 132507191861423) (lf 1179664))) (node (node (lf 92918464454791) (lf 91882494649641645491191824) (lf 6107603027) (lf 1157563658807279808)) (node (lf 10268893331) (lf 4094124059) (lf 123709890978005) (lf 3375413)) (node (lf 12953329809) (lf 1581121) (lf 13208364209916567371846) (lf 3473761)) (node (lf 8560081976655523119240) (lf 1679437) (lf 141303419314385) (lf 1966192)))) (node (node (node (lf 872488965) (lf 11879686309) (lf 8707854109071898083468) (lf 1761463)) (node (lf 9731956871) (lf 3959873587) (lf 52232641470535) (lf 3326223)) (node (lf 101715094462601) (lf 4362575917) (lf 123710025162959) (lf 3506497)) (node (lf 12148056197) (lf 9445602264933595480224) (lf 1639371844329504812) (lf 3408241))) (node (node (lf 1105927) (lf 3154436111) (lf 16040714439) (lf 140754468700348)) (node (lf 7674638256168252833928) (lf 103366241058964) (lf 119311374647448) (lf 3293467)) (node (lf 119859250946194) (lf 1135012671898730668) (lf 1585320401457250336) (lf 3162443)) (node (lf 100616656707719) (lf 6912925767) (lf 69826572574767) (lf 3441021))) (node (node (lf 22541666164743) (lf 35737416622121) (lf 62128917192721) (lf 141304359002337)) (node (lf 954862087049461892) (lf 106115288719513) (lf 6241869909) (lf 3457321)) (node (lf 4362346521) (lf 140200686117051) (lf 9445746396616225063072) (lf 3424599)) (node (lf 92919941079177) (lf 1477237857751449668) (lf 1144046262788145326) (lf 131952670539816))) (node (node (lf 92919001325701) (lf 106114751783057) (lf 1744981) (lf 3227907)) (node (lf 12282175639) (lf 8254873627) (lf 139103322218709) (lf 3506485)) (node (lf 123705863905425) (lf 11806208975238779502624) (lf 13208364209366475784230) (lf 3195235)) (node (lf 385069) (lf 5436448781) (lf 8892402629997261095088) (lf 385069)))) (node (node (node (lf 4630814725) (lf 12684992677) (lf 7449747535) (lf 8523833435)) (node (lf 11745222791) (lf 1387141674136125476) (lf 1540282755446358038) (lf 3522835)) (node (lf 101715094446217) (lf 68723570810925) (lf 17114603743) (lf 3227973)) (node (lf 56628003282983) (lf 5704884293) (lf 16175177901) (lf 3506545))) (node (node (lf 4764917767) (lf 91277957943850287122137102) (lf 8781650092566125265038) (lf 69827243663455)) (node (lf 10134659219) (lf 34638307581975) (lf 6376087635) (lf 3490077)) (node (lf 1279072875734892570) (lf 35738356244535) (lf 141302345490649) (lf 3293515)) (node (lf 1035923583082487942) (lf 56630687883271) (lf 13503521126143398363182) (lf 3359103))) (node (node (lf 1677795333) (lf 62125695672361) (lf 132505178595473) (lf 141304358772929)) (node (lf 30238247673863) (lf 101716973658265) (lf 68725987057741) (lf 3195179)) (node (lf 6510092321) (lf 140200686117039) (lf 15637979301) (lf 3178845)) (node (lf 128104984289445) (lf 1477237857751433224) (lf 62129856946225) (lf 116561118134336))) (node (node (lf 756688309476966532) (lf 97318390276241) (lf 186922681647172) (lf 3318163)) (node (lf 118209782161559) (lf 12819325083) (lf 53332690034775) (lf 3424567)) (node (lf 29140078370853) (lf 141300197744829) (lf 62129454243881) (lf 3408231)) (node (lf 1532077) (lf 7315628109) (lf 1007715) (lf 1532077))))) (node (node (node (node (lf 155655) (lf 4094042157) (lf 14027432077) (lf 679987)) (node (lf 95117487743109) (lf 106114751733905) (lf 121510330671253) (lf 3482023)) (node (lf 14429905047) (lf 68723839311931) (lf 69825364451415) (lf 3277119)) (node (lf 99517413531813) (lf 106115557171361) (lf 132506789404841) (lf 3178861))) (node (node (lf 10000375941) (lf 15906218125) (lf 7449731087) (lf 1711436586065559612)) (node (lf 82209907429036952849072136) (lf 103916265447573) (lf 14967038151) (lf 3408153)) (node (lf 7969822190145161576584) (lf 139100906021045) (lf 9371954918371161194702) (lf 3342663)) (node (lf 56628540137479) (lf 117111747289221) (lf 15906480301) (lf 3252619))) (node (node (lf 11208351879) (lf 11745419407) (lf 53331750412305) (lf 1720444884831944766)) (node (lf 117110136283283) (lf 11437260579116744491030) (lf 14967070875) (lf 3326245)) (node (lf 855771900466610318) (lf 69823216705591) (lf 123709622460577) (lf 3391829)) (node (lf 26940786647049) (lf 117661570228358) (lf 132507192058031) (lf 3506559))) (node (node (lf 2751668233) (lf 62125695639569) (lf 1080987069898670284) (lf 1157564759124345056)) (node (lf 10256632912558071889926) (lf 864792845361676440) (lf 8389369941) (lf 3457327)) (node (lf 10805780625) (lf 17114325175) (lf 15839297700) (lf 3375457)) (node (lf 128105521160329) (lf 1794253) (lf 13577312605488242360368) (lf 1835104)))) (node (node (node (lf 1204359) (lf 7315234853) (lf 15906611405) (lf 2089143)) (node (lf 112161729912964) (lf 3691421747) (lf 120960574849172) (lf 3211529)) (node (lf 153933305790472) (lf 35738221977645) (lf 123710025195735) (lf 3408193)) (node (lf 12148088997) (lf 7121298999747529801888) (lf 68727060930637) (lf 3285391))) (node (node (lf 13221666949) (lf 4228259887) (lf 16040730831) (lf 139104127525053)) (node (lf 7674566190327676371080) (lf 103366442524836) (lf 123709622509721) (lf 3522841)) (node (lf 12550627475) (lf 139100905971885) (lf 12986944728738600452128) (lf 3457353)) (node (lf 100617059377319) (lf 1630279) (lf 62129856897103) (lf 3375485))) (node (node (lf 13356032135) (lf 16040452239) (lf 7584096337) (lf 141304358887615)) (node (lf 117110136283269) (lf 101717107974313) (lf 68725987057755) (lf 3375401)) (node (lf 999903581619536014) (lf 11732696719070832541742) (lf 9445746397716005191840) (lf 3539285)) (node (lf 10920940892388331929608) (lf 4765294601) (lf 131407143362735) (lf 1245208))) (node (node (lf 92919001325703) (lf 106114751783081) (lf 5704933395) (lf 3162371)) (node (lf 100615582834835) (lf 8254890043) (lf 139103322218715) (lf 3391797)) (node (lf 15100813457) (lf 11806208975238779502624) (lf 13208364209916567371814) (lf 3490145)) (node (lf 8560118005452542083208) (lf 5436448837) (lf 141303419314353) (lf 2064508)))) (node (node (node (lf 2483101701) (lf 12685025453) (lf 1695823) (lf 8523849851)) (node (lf 96216999387271) (lf 3691405331) (lf 52232641470487) (lf 3457297)) (node (lf 119307280507017) (lf 68723839311917) (lf 15101321431) (lf 3522881)) (node (lf 810742502202318980) (lf 9445602264933327044768) (lf 1639378441399271468) (lf 3441009))) (node (node (lf 1543577607) (lf 7449468967) (lf 13893165199) (lf 139104060407996)) (node (lf 1204243) (lf 1499191) (lf 123159866687640) (lf 3375389)) (node (lf 6241624097) (lf 1135011022429913260) (lf 1585320401323032608) (lf 3195211)) (node (lf 127005875314855) (lf 5839052807) (lf 69826438291535) (lf 3473789))) (node (node (lf 1677795335) (lf 62125695688745) (lf 101553901350691461298487312) (lf 141304359002305)) (node (lf 1237015) (lf 101717107875993) (lf 8389369947) (lf 3506473)) (node (lf 6509830169) (lf 106115691372719) (lf 23757373539) (lf 3473751)) (node (lf 101716705222823) (lf 1477224662940811272) (lf 1144045712428351662) (lf 1376296))) (node (node (lf 92919001391241) (lf 132504104607919) (lf 1531274456545771588) (lf 3252619)) (node (lf 14429659287) (lf 94905178124558541550665754) (lf 139103322218701) (lf 3522869)) (node (lf 123708011454617) (lf 1441187619047604256) (lf 1071984270166769830) (lf 3309923)) (node (lf 483373) (lf 6241755205) (lf 9445818464107209818288) (lf 483373)))) (node (node (node (lf 9463472261) (lf 11611185293) (lf 6375989319) (lf 8523833403)) (node (lf 13892706439) (lf 169328817643570) (lf 1540278906820018198) (lf 3211543)) (node (lf 119309428007049) (lf 8389107765) (lf 14967070935) (lf 3293509)) (node (lf 30239321546759) (lf 5167947781) (lf 139104396091597) (lf 3539313))) (node (node (lf 9597689991) (lf 11879702695) (lf 1712209) (lf 69827243532351)) (node (lf 10403094675) (lf 1396149973036711974) (lf 8255168603) (lf 3522845)) (node (lf 10478164998020239933452) (lf 69823350956091) (lf 123709890961617) (lf 3342667)) (node (lf 1035927981531652230) (lf 12027736550504854511622) (lf 13503584177088541343790) (lf 3383707))) (node (node (lf 2751537157) (lf 62126769446957) (lf 132506252353741) (lf 141304224686305)) (node (lf 47830433718279) (lf 106115288604825) (lf 6510321741) (lf 3244331)) (node (lf 35736342700049) (lf 17114341567) (lf 15839592644) (lf 3277149)) (node (lf 101716168319113) (lf 745549) (lf 13577312605488510992464) (lf 123158187999296))) (node (node (lf 1155085) (lf 132503030833321) (lf 1531274456545771588) (lf 3326211)) (node (lf 12282159251) (lf 104466222637210) (lf 69825498701915) (lf 3473719)) (node (lf 24741763391493) (lf 106115691389105) (lf 7047274537) (lf 3424615)) (node (lf 1532079) (lf 7315496973) (lf 1007699) (lf 1532079))))) (node (node (node (node (lf 141838207991812) (lf 7315267629) (lf 14832738501) (lf 1666398938913718322)) (node (lf 112709673787525) (lf 132504104607913) (lf 120960776315076) (lf 3514795)) (node (lf 1253401) (lf 4094124085) (lf 69825364418639) (lf 3309887)) (node (lf 95119098552453) (lf 141300197728433) (lf 16175145129) (lf 3309933))) (node (node (lf 11074117765) (lf 8707709976289488437388) (lf 100949364644900102929432590) (lf 14020088513050138345532)) (node (lf 82209907429036952849055752) (lf 101716973625493) (lf 999917878962077846) (lf 3424537)) (node (lf 7969822190145161560200) (lf 106115557138605) (lf 1843297) (lf 3375433)) (node (lf 10846928735012546469894) (lf 13758931077) (lf 1135039063399170220) (lf 3449251))) (node (node (lf 13355835527) (lf 16040452263) (lf 6510223437) (lf 1720444884026638398)) (node (lf 99516071190661) (lf 105015777091751) (lf 122060556427418) (lf 3211559)) (node (lf 999887088542466190) (lf 69823216672815) (lf 141302345441441) (lf 3424597)) (node (lf 10920940892388331929636) (lf 126457663250566) (lf 140203907735759) (lf 3539327))) (node (node (lf 79790579942186610048679940) (lf 62126769446929) (lf 1080978823360118928) (lf 1157564759124345024)) (node (lf 10256777027746147745798) (lf 1531963) (lf 8389369933) (lf 3178801)) (node (lf 12953329817) (lf 17114325167) (lf 1892455) (lf 3408225)) (node (lf 6789194545579406164104) (lf 1794255) (lf 13577312604388730732592) (lf 131956831289446)))) (node (node (node (lf 9798992004) (lf 7315365933) (lf 14832738445) (lf 1892567)) (node (lf 1171471) (lf 3959857203) (lf 990910679573102740) (lf 3178765)) (node (lf 1261025489527685128) (lf 4362575925) (lf 140202833862875) (lf 3440961)) (node (lf 11342749829) (lf 9445602264933595545776) (lf 68727060930605) (lf 3342703))) (node (node (lf 13221798021) (lf 7449485359) (lf 14027448463) (lf 140754468831452)) (node (lf 7674638256168252850316) (lf 103366442524820) (lf 123709622493337) (lf 3244315)) (node (lf 14698111123) (lf 864795044787683500) (lf 1585320401457348640) (lf 3490121)) (node (lf 96218610196615) (lf 5839118407) (lf 62129856897071) (lf 3391869))) (node (node (lf 7305658333200028598407) (lf 8781505959783715618958) (lf 6510223377) (lf 1153061708313116862)) (node (lf 810731505810817156) (lf 101717107974297) (lf 6510321755) (lf 3408169)) (node (lf 1318945) (lf 106115691405495) (lf 9445746397716005126304) (lf 3359063)) (node (lf 10920940892388331913224) (lf 7047094341) (lf 1144046262788341966) (lf 123156577386536))) (node (node (lf 84122371432581) (lf 97318524493969) (lf 6107619411) (lf 3187075)) (node (lf 118207768879251) (lf 4228341811) (lf 139103053766869) (lf 3424565)) (node (lf 15101075617) (lf 1441187619047702576) (lf 13208337187768711561254) (lf 3514795)) (node (lf 8560118009301034123400) (lf 6241787981) (lf 9445818464107210014928) (lf 2080894)))) (node (node (node (lf 4630585349) (lf 11879686285) (lf 5436465223) (lf 8389615707)) (node (lf 11745239183) (lf 1482805) (lf 52232641372183) (lf 3522833)) (node (lf 119309428007063) (lf 8389140541) (lf 140202833862863) (lf 3547567)) (node (lf 1368103) (lf 9445602263833815416992) (lf 16980517101) (lf 3457393))) (node (node (lf 4764803079) (lf 4228243471) (lf 16040845519) (lf 1153060608667254972)) (node (lf 1812127763) (lf 34638307680279) (lf 6376104027) (lf 3391773)) (node (lf 1279055281669750796) (lf 1135012671898681516) (lf 123710025212121) (lf 3244363)) (node (lf 127004935774343) (lf 6912794631) (lf 69826438291503) (lf 3506557))) (node (node (lf 2751537159) (lf 62126769446959) (lf 132506252353743) (lf 141304358904033)) (node (lf 30238247673875) (lf 106115288703145) (lf 68725987057749) (lf 3522857)) (node (lf 4362346513) (lf 12953575607) (lf 15906709701) (lf 3490135)) (node (lf 128104984289447) (lf 1477237857080344584) (lf 1974385) (lf 1474612))) (node (node (lf 684626317392527492) (lf 132503030849681) (lf 1531274456545771588) (lf 3260675)) (node (lf 100615582834823) (lf 12819341499) (lf 139103053717709) (lf 3359031)) (node (lf 123708011454609) (lf 1441187618913386528) (lf 1908841) (lf 3342691)) (node (lf 163831125229612) (lf 7315497029) (lf 9445818464106941382832) (lf 163831125229612)))) (node (node (node (lf 10000343173) (lf 15906218149) (lf 7449731143) (lf 2072701)) (node (lf 927837190414786694) (lf 169328347856932) (lf 1540282755446259734) (lf 3277079)) (node (lf 6789122479188201341064) (lf 8389107757) (lf 17114587355) (lf 3342661)) (node (lf 56628540153895) (lf 5704818693) (lf 139104396091565) (lf 3359091))) (node (node (lf 10134560903) (lf 12819243183) (lf 6510223439) (lf 69826438225983)) (node (lf 84672462880915) (lf 1396149973036711958) (lf 6376087579) (lf 3178789)) (node (lf 1279072875734892556) (lf 35738356211759) (lf 141302345474265) (lf 3359055)) (node (lf 1384489) (lf 118211393151111) (lf 13503584176538181550126) (lf 3408255))) (node (node (lf 22541666230281) (lf 62125695672337) (lf 123709085556881) (lf 141304224686273)) (node (lf 47832447000599) (lf 864792845495992488) (lf 8389402717) (lf 3260715)) (node (lf 53328528744465) (lf 12819325111) (lf 15839592612) (lf 3211615)) (node (lf 128105521160357) (lf 745551) (lf 13577312605488510992432) (lf 1572928))) (node (node (lf 3020038157) (lf 106114751766673) (lf 186923151433796) (lf 3350935)) (node (lf 14429642899) (lf 1548349) (lf 53332690001999) (lf 3506487)) (node (lf 29139809902597) (lf 141300197744825) (lf 7584161833) (lf 3457383)) (node (lf 12483674284) (lf 14027432133) (lf 1007667) (lf 12483674284))))) (node (node (node (node (lf 1106053) (lf 4094009381) (lf 15906480325) (lf 2089191)) (node (lf 112711552868493) (lf 132503030800529) (lf 120960776315028) (lf 3547567)) (node (lf 1261025489527685128) (lf 68723570860085) (lf 12913153249393756520526) (lf 3350935)) (node (lf 11611218085) (lf 141300197728417) (lf 131957033582760) (lf 3342701))) (node (node (lf 13221601413) (lf 1433647) (lf 14027448519) (lf 1711436585126035516)) (node (lf 114908697059465) (lf 103915996881045) (lf 123709622509781) (lf 3473689)) (node (lf 1269787) (lf 139101174472885) (lf 53332690051105) (lf 3408201)) (node (lf 10847144907794660253702) (lf 14295801989) (lf 1957999) (lf 3187075))) (node (node (lf 11208417415) (lf 12819226767) (lf 7583965261) (lf 14093884496544365527102)) (node (lf 117108257235077) (lf 855785096552431766) (lf 1810525) (lf 3227943)) (node (lf 999903581619568790) (lf 11732417495893935570990) (lf 9445746397716005191888) (lf 3473749)) (node (lf 89464347790445215167578120) (lf 126458200121478) (lf 140203907735727) (lf 83572547584016))) (node (node (lf 84122371432583) (lf 91880723694654925561987088) (lf 5839167571) (lf 1157564758318907584)) (node (lf 10256777044238822162438) (lf 4228358203) (lf 105181121531399715726983244) (lf 3309873)) (node (lf 15100813465) (lf 9371810785588751548590) (lf 61029808136231) (lf 3440993)) (node (lf 8560118009301034123428) (lf 14631420108) (lf 141303419347121) (lf 1884262)))) (node (node (node (lf 1089541) (lf 7315234829) (lf 15906480269) (lf 1892535)) (node (lf 1216014783430647814) (lf 3557187603) (lf 1761367) (lf 3244301)) (node (lf 153933775577096) (lf 68723839311925) (lf 15101321435) (lf 3473729)) (node (lf 12148121765) (lf 9445602264933595545760) (lf 62129722466349) (lf 3375473))) (node (node (lf 7231862348606289805445) (lf 4228243495) (lf 14966972615) (lf 140754468831420)) (node (lf 7674638256168252850312) (lf 101167217803412) (lf 123159866687700) (lf 3277083)) (node (lf 14698373275) (lf 1135012671898730676) (lf 12986944728738600452128) (lf 3539273)) (node (lf 127005338443943) (lf 6912860231) (lf 69826572574799) (lf 3416479))) (node (node (lf 1122313) (lf 1450033) (lf 7583965201) (lf 141304359002353)) (node (lf 954846693886673028) (lf 106115288719529) (lf 68725718605909) (lf 3424553)) (node (lf 2214797329) (lf 12953575611) (lf 9445746397715736690848) (lf 3408215)) (node (lf 97318121824421) (lf 5436383241) (lf 1080995317645164718) (lf 126455112319016))) (node (node (lf 92918464454789) (lf 132503030849705) (lf 5839151123) (lf 3195139)) (node (lf 10268893319) (lf 4228341787) (lf 123709890928845) (lf 3473717)) (node (lf 106113677861009) (lf 1441187619047702560) (lf 13208364209916567142438) (lf 3539297)) (node (lf 8560118009301034107016) (lf 7315529805) (lf 9445818464107210014896) (lf 8560118009301034107016)))) (node (node (node (lf 2483134469) (lf 15906250925) (lf 6376005711) (lf 8389615675)) (node (lf 13892722831) (lf 1387141674136125476) (lf 1540282755446358086) (lf 3490067)) (node (lf 101715631349909) (lf 4094074925) (lf 15101321423) (lf 3178821)) (node (lf 30239724216359) (lf 1613893) (lf 16175177933) (lf 3482023))) (node (node (lf 2617434119) (lf 7449600047) (lf 16040714383) (lf 2089087)) (node (lf 10109185075051814371347) (lf 30239992635415) (lf 6241869851) (lf 3440925)) (node (lf 1279072873855795212) (lf 1564735) (lf 123710025179345) (lf 3260747)) (node (lf 127005338427527) (lf 56630687948871) (lf 69826438094895) (lf 3539325))) (node (node (lf 22541666164741) (lf 35737416605737) (lf 123709085573265) (lf 141304358904001)) (node (lf 47830433718291) (lf 106115288703129) (lf 6510321749) (lf 3162411)) (node (lf 6509830161) (lf 12953575599) (lf 15906709669) (lf 3539287)) (node (lf 97318121808009) (lf 1477237857751449608) (lf 62129856946257) (lf 1490998))) (node (node (lf 756683911430455428) (lf 106114751766697) (lf 186923151433810) (lf 3293443)) (node (lf 118207768879239) (lf 12685107355) (lf 1826911) (lf 3408183)) (node (lf 1351717) (lf 106115691421881) (lf 7584161895) (lf 3359079)) (node (lf 1433773) (lf 5167947789) (lf 9445818463007429755056) (lf 1433773)))) (node (node (node (lf 11074084997) (lf 12684992653) (lf 5302181903) (lf 1711436586065690716)) (node (lf 1187857) (lf 1387141674136125476) (lf 14967054551) (lf 3293463)) (node (lf 7969714099905612644488) (lf 106115557187765) (lf 14967038159) (lf 3227975)) (node (lf 56627600613383) (lf 1459212463857246212) (lf 16980484301) (lf 3391859))) (node (node (lf 11208302727) (lf 16040468655) (lf 7583965263) (lf 1720444884832075870)) (node (lf 99516071190675) (lf 1396146124410372118) (lf 8255135771) (lf 3227941)) (node (lf 10403111055) (lf 69823350956087) (lf 123709890961569) (lf 3178833)) (node (lf 26940786663461) (lf 127007486173319) (lf 140203907735783) (lf 3441023))) (node (node (lf 1677860873) (lf 35737416572945) (lf 132505178579089) (lf 141304224555201)) (node (lf 47832446984211) (lf 833265998702641304) (lf 68725718556749) (lf 3309867)) (node (lf 53330676293657) (lf 17114325179) (lf 129757942939812) (lf 3277151)) (node (lf 128104447385737) (lf 181425459019852) (lf 111225344864161882050265136) (lf 1736788))) (node (node (lf 3020005381) (lf 132504104607917) (lf 121510599237829) (lf 3416479)) (node (lf 12282159239) (lf 35738222026805) (lf 69825498701911) (lf 3522871)) (node (lf 1315075283132653572) (lf 141300197744817) (lf 16175145191) (lf 3506535)) (node (lf 1417261) (lf 14832771277) (lf 811091) (lf 1417261))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d9a3f7c3b1092d 0x14b43f8c6a50f4a 0x1fd630986428fe7 0x7f23fbc4670931) (w 0x190a1a8c35106b2 0x1d3424e43598bf6 0x4343fcc6a10d12 0x1ff6145829a8ff7)) (q (w 0x1d323ffc2d70559 0x180415f48018f76 0x1a143be86fd0ada 0x12743a987550d06) (w 0x1a0e1d8857b033a 0x1a84401c7bb0de9 0x201e3d787ac900b 0x65c15d48098eca))) (q (q (w 0x1b6c0bf81f5068a 0x19c433686730d7a 0x422405c0050cd6 0x16a4320480d81ba) (w 0x20462ca862c901f 0x1264409c8010d41 0x190c2fe82bc902b 0x1a143df86fd102f)) (q (w 0x20663a887550d02 0x1ac3e4825f0fa5 0x180c24c481b80ce 0x207e14582bc903b) (w 0x1ee2410c46708ed 0x3bc00648238f76 0x1e42413c0e9104b 0x176c30f8829900e)))) (q (q (q (w 0x20b6186829a9057 0x59c091482f8c06 0xd3c1ab81fc9063 0x20d60b281229067) (w 0x1ebc35a483785b6 0x18c241dc7651073 0x324243483d8ca6 0x1d343dd8740907f)) (q (w 0x210e0b687dc9083 0x1e9435b48458fc6 0xa5c09e88478dda 0x1c2a425c3171093) (w 0x1ad635a884d8f5e 0x1f4a427c7a90e65 0x214e3ee885185b6 0x1d8a42ac3271079))) (q (q (w 0x21663dc88578f76 0x1e74302485b8a62 0xb643e9479d8d12 0x217e3d286ec90bb) (w 0x59c3e688370fb5 0x194c3ee47cd8246 0x1d4a3edc7eb0fda 0x1cda41bc77d0f2e)) (q (w 0x21861ef86af0f16 0x1d0a431c8030dd1 0x219e3b288658f5e 0x125c42bc8570e99) (w 0x21ae3b6876a90d3 0x21be298886d8e22 0x4a2438c84d0dd5 0x1f2a178c4bf05e2))))) (q (q (q (q (w 0x1e943a244bf90a6 0x4f423d86b710e7 0x21d62fd863e88f7 0x219c2954877892e) (w 0x21ee42e87d490f3 0x190a23ac46708e9 0x1eec384487d867e 0x2206328863090ff)) (q (w 0x1c2234dc69b01c5 0xdcc15d88839006 0x12f425b852a910b 0x221e13b81fc896f) (w 0x8c611a82310575 0x18ca11ac28b0539 0xa5a444c4c70b12 0x1eec3c742978516))) (q (q (w 0x3243ef488b8eee 0x165431a488d8faa 0x19e633c869e911f 0xaaa34fc6850d71) (w 0x1d8c29846b98316 0x1b7c3b087389123 0x21da449c1f507be 0xe3220fc41f0846)) (q (w 0xc9c3184423850a 0x5941ad839290ef 0x225e17e8630912b 0x1b860fa867d0dc1) (w 0xb1a44cc359092d 0x21b41b9489b8362 0x8440fe489d8a62 0x22863d786ea913f)))) (q (q (q (w 0x18d2451c2d30fad 0x1db437848a58b36 0xa74454c749114f 0x22b614588ab88f2) (w 0xb1a457c8670a65 0x21fc3dc48b18356 0x21fe43883748f73 0x1d22459c8af08f9)) (q (w 0x144c25248b58eda 0x1dde3dd8776916f 0x151a45cc6190c85 0x16542f748bb89e6) (w 0x22fe3018478917b 0x220236fc6df03e9 0x14642a748c189e2 0x13042a548c382ce))) (q (q (w 0x231e33085f4918b 0x23262ce827b0bed 0x4f2465c3590931 0x220c1b748cd89ba) (w 0x234642f87b0919f 0xc6c469c6230536 0x234431148d589ba 0x236626e862291af)) (q (w 0x157246dc8710535 0x55c29748dd8b12 0x237e1d384888a5f 0x188c15d88030f55) (w 0x156a470c613067e 0x1212471c3fd0802 0xcfc15d48e58742 0x23a6384836e91cf)))))) (q (q (q (q (q (w 0x23ae19f88cf0575 0xdbc476c84d0f59 0x1bac3d786cc91df 0x1b3c3d2870c91e3) (w 0x23d6261852291e7 0x23de0a58143085e 0x239247cc6030535 0x213c3c448e589ea)) (q (w 0x226247dc5b907be 0x1a0434287bf0eaa 0x13fc15d86f90dfa 0x1e943a84899867e) (w 0x125c47fc7bf11fb 0x17f4301887d1203 0x1ca244cc4ff1132 0x24163b389038f4a))) (q (q (w 0x2426298890787ae 0x1efc37cc7a50df1 0x1f1a485c6430576 0x1e8c33847c780c2) (w 0x243e00286db121b 0x1cc43368717073d 0x8742d2491187be 0x7f2489c55b0ac2)) (q (w 0x1e9436749158656 0x245619189148d9f 0xf7c002890d0e69 0x19fc3d68622921b) (w 0x24664048622922f 0x1bd415f491b8a66 0x1eb431046898d12 0x247e27f8496923b)))) (q (q (q (w 0x24863a187af0e4d 0x1572442c33f1109 0xa2c15d49238b3e 0x249e42c8642924b) (w 0x52c0a282f906cd 0x19ee33e867a86cf 0x1bf433ec76d0ea9 0x24ae19f89249253)) (q (w 0x188a496c4d708ed 0x2024299492f8c26 0x14b4436836e9263 0x21a6434852c9267) (w 0x187a49ac8670a59 0x11dc3a286810f62 0x24e617e8390926f 0x188a49dc467092d))) (q (q (w 0x21c41b748ef91de 0x14ca49fc29b127b 0x246429649418896 0x251647686209287) (w 0xafa4a3c30f06ea 0x19fc48e49499252 0x252e3b6872c923b 0x25360e583d70da6)) (q (w 0x43c355c6870d55 0x254614588ea929f 0x1ec24a9c4510a61 0x187c23e895590e6) (w 0x15742b08589072e 0x188c2fd847692af 0x1a0434287b10e92 0x12342c6ed0de2))))) (q (q (q (q (w 0x11da338c6730ce2 0x1ec430186810e8a 0x19ce34286230536 0x119c23b8841123d) (w 0x1bb63f9810e8d03 0x1e323a2c30f0ce5 0x73c2af47498dc2 0x19b43c18590839f)) (q (w 0x1b523c6c3df0e62 0x1fce0e586d58d0e 0x7f237fc6870dfd 0xcdc3204959835e) (w 0x256e12785d90716 0x2576225857d07ad 0x1a1c379495f80c6 0x243e48781f48de7))) (q (q (w 0x17f44b0c6850535 0x1d163a2830f12c7 0xaea36dc6db03e9 0x18c1ea49658c02) (w 0x1cd639a83de92cf 0x189a4b4c31f03f9 0x17ec311496b91da 0x1d0c3d6847312db)) (q (w 0x1e5c3ca496f8cfe 0x17944b8c7690f2b 0x1a8a4bac53312e7 0xa724bbc6eb0f5e) (w 0x19fc3758743117e 0x1794343879a92f3 0x25e439346878e26 0x25ee10c82ac92f3)))) (q (q (q (w 0x1a9c395c7970e55 0x11e24bfc10f12fb 0x1d0c23e49819242 0x168431949838cfe) (w 0x261e3868372930b 0x25fe031897f12b9 0x262608787f10a65 0x190a4c5c5a10ab9)) (q (w 0x2014086498d8bfa 0x219435148058582 0x19b43358004931f 0x19b63cb86d08cd7) (w 0x204c24d46d18d4e 0x264623380dd101a 0x126a4c9c4d70a59 0x263c08449959292))) (q (q (w 0x263c23b499788ee 0x266e1cb84729333 0x1c34352c7a50d49 0xdcc4cfc109133b) (w 0x268e233891e9343 0x1d0e1ba884d0e85 0x43a426c9770539 0x1d8c29649a580b2)) (q (w 0x26a61d38560934f 0x4324d5c6030935 0xcfc47749ad933a 0x233c49249af8c26) (w 0xa6c2fe8622919f 0x19fc37587ad1363 0x1bae18788ce8cff 0x1eb635488a70535))))))) (q (q (q (q (q (q (w 0x229e24e88570a61 0x122a467c97d0219 0xe9c24649b3874e 0x26de069814a936b) (w 0x26c24a7c94f0edd 0x14ca4d8c7b50de2 0x112c453486d90da 0x26ee26b86809373)) (q (w 0x118a4dec06d0155 0x26fe05780a90806 0x1bd637a87bb0d95 0x24b24e0c073015d) (w 0x22be23384d7115e 0x2582217c42f0295 0x24f414c49618636 0x270e3a485b8927b))) (q (q (w 0x175c1838419046e 0x14a431f87f5041a 0x1d8c3df861f0c46 0x1d443dd87a50f56) (w 0x135430989a30e9a 0xc64310474d89fe 0x111429447518b1a 0x271642b85289347)) (q (w 0x213e1ef884f0eb9 0x1dac3b6871106e9 0x97c1ba476b8a66 0xb0c494849a938f) (w 0x24a619289688587 0x27024b4c191055d 0x7e419a49c1850e 0x218c14d432f865e)))) (q (q (q (w 0xdcc44182c0866b 0x220e213854890c7 0x26424e4c5890bb9 0x255423949cb82a2) (w 0x267e4cf8374939b 0x273e18a815106e9 0x188a4b0c4e312c1 0x138c41089d192aa)) (q (w 0x1b4408749d38636 0x18c2be81cb13ab 0x276603181ca93af 0x17e432349db8afa) (w 0x17fc2b449dd8ad2 0x9c449449df8936 0x20824f0c393071e 0x13c424249e389c6))) (q (q (w 0xe5413e835093cb 0x85c31749e7871e 0x27ae22783d693d3 0x138c4e8c9d108ed) (w 0x2ba4f7c61313db 0x16a431f49f1812a 0x27d6271847693e7 0x71a4fbc92107b1)) (q (w 0x184c3f641c78daa 0x11da4fcc6590c46 0x1dfa4fdc7f71082 0x266408349fd8eda) (w 0x15bc41b849a93ff 0x1cb64fe872c9403 0x224a467c8cf07ad 0x15b24fec5b30b6a))))) (q (q (q (q (w 0x1e943c94a038bfe 0x281e3c785e2940b 0xec441088410935 0x9cc1c9484188ce) (w 0x1db43bf856c9413 0x15a23aac7550c02 0x138c3114a0b8bf2 0x126c3aa82c2941b)) (q (w 0x18964aa86248587 0xe3c1ca827f1065 0x1df63cb877c8eab 0x153a4aac5130a9d) (w 0x1222507c4550a22 0x740904a118ab2 0x28143944a138246 0x281611d83928e53))) (q (q (w 0x285619289291066 0xe3c1ca827d1065 0x9c404a824c942f 0xc944948a151066) (w 0x9fc0fe4a15942e 0xe3c1ca834d06a6 0x286e501849a9433 0x158a50ec34d03f9)) (q (w 0x16543174a1f8b12 0x227e11e889e9443 0x1222511c4f70295 0x20a42f24a258192) (w 0xe144f84a278c3e 0x28a622783d8870b 0x12515c40f0115 0x1841ec467b8cf6)))) (q (q (q (w 0x28be1d8856e945b 0x16a42f1872907ad 0x25ec1574a31889e 0x28ce4c083d492f7) (w 0x28d60ca8337058d 0x25a251bc5a90bb9 0x1c543894a39818a 0xb1c121814a8e27)) (q (w 0x8ec1634a3b86c2 0x16a41d88a00947b 0x28fe23389ee9403 0x29060b688330725) (w 0x121a3bdc7a50ef5 0xc840fe47a589e2 0x7ec1994a438652 0x28f41c94a4583ee))) (q (q (w 0x119c4fd4a4786a6 0x2926010848893f7 0xb1a525c0c7024a 0x184c3204a4d86aa) (w 0xc9413f8394949f 0x28962548a2494a3 0x285a4f4c32b13d1 0x141420f4a1782d2)) (q (w 0x28062bb8a00883f 0x28c250ac1691429 0x19dc0024a318aee 0x19be33780048cef) (w 0x2da002c6750009 0x1a6405b46758d2e 0x1a5e36b81f4816f 0x7d234cc6d903e9)))))) (q (q (q (q (q (w 0x1b8c11c41f58dba 0xbce38082f28473 0xf7a36bc73107bd 0x1cdc1ef46d98e66) (w 0x1b8e39c83de8dbb 0x10921efc73b07bd 0x1dd42a944258e7a 0x1cc63b885528e03)) (q (w 0x18122a9c7730aa5 0x1e8430247338f3e 0x10963dd84248c0b 0x1a4a399c7af0e65) (w 0x1e5c11c46938f2e 0x1aa63b686a88473 0x1aea33ac76d0ce9 0x1c5434a46bb8e2a))) (q (q (w 0x2de38a80b68d2b 0x1b5a34bc7a70d2d 0x1ea433746d78f4e 0x1a663d486988cdf) (w 0x1cc236cc7a90db1 0x1e8c35f47158f52 0x1b1e3d186c68d7f 0x1c7a38cc7a30e31)) (q (w 0x1e2c002471f8f46 0x7d63c581f4800b 0x1ac236ec78b0db9 0x1d8438d46b18ec2) (w 0x1c863b087208e37 0x1b8a33bc7610ced 0x1c1c34846e38ec2 0x1b0e38386c28d23)))) (q (q (q (w 0x5f4147828d121d 0x1c2a383c2a10536 0x3ac00647318cfe 0x1bfc15e473781ea) (w 0x62c15747398f8a 0x143428a83e68e77 0x11bc1d986708e7b 0x151a3b0c499093a)) (q (w 0x20643fb476d88aa 0x1dce43f82988ee3 0xe3c138827d1439 0xd4c1c94775872a) (w 0x1dd452182710f17 0x1e7e0af89408f2f 0xaaa047c691011d 0x11a448646918052))) (q (q (w 0x112c1ec47a188d6 0x1e9e26b88b28f47 0x1ea6087898f08f9 0x22fc14d47af89ae) (w 0x19ca3ddc8a110ca 0x67c487467392c6 0x9c40fe487f8332 0x354338427d84fa)) (q (w 0x22e627d88b8917f 0x243e220844907bd 0x222629988890bc9 0x2f24b1c26106e9) (w 0x9f43e44a5381fa 0x39c002869c94ab 0x1b8c3c2859281cf 0x22e442c852c8d3b))))) (q (q (q (q (w 0xaf23c2c4c909f6 0x295e06a88b98526 0x14b252cc6110fad 0x29762648a5b89f6) (w 0xaf252fc2c90555 0x133452d4a618c06 0x298e204808a94b7 0xf9a532c19d0ad9)) (q (w 0x18bc318840b09da 0x147c28d83e694cf 0x29ae2fe82ba94d3 0x22fa536c19b057d) (w 0x208c40b48bf81b2 0x205e3b787630dfe 0xb9c1a481f50e05 0x29be28f84a48693))) (q (q (w 0xc24538c6170c45 0x3f4080800c94e7 0x8ac116864081fb 0x8ac1148a6b14eb) (w 0x1b9634b86e494d7 0x1b5c39f4a7784d2 0x29e616482ac8e7f 0x189a53dc6010ad9)) (q (w 0xc0c5384a7d8406 0x29fe01c856c94e3 0x15a2540c057021d 0xc9c53c4a838842) (w 0xde01b8a7e94f3 0xaaa53fc43d0e69 0x2a1e1648a85864e 0xcec544c61b0c85)))) (q (q (q (w 0x16fe2df864c9517 0x18fa546c06307ad 0x2a3e28085310832 0xf5a548c33b06dd) (w 0xb40064a93887a 0x2a5e031810e952b 0x73253ec20514f9 0x2a6e0878a998da2)) (q (w 0x2a761d584f70949 0x18ba54fc61b0c81 0x2a8e1958aa18b3a 0x2a9604b84590159) (w 0x2a42553c64f0c61 0x95c36f4a918606 0x24141ec4aa984a2 0xd2e381834a920b))) (q (q (w 0xdcc381c8f30395 0x2ab6389836e9557 0x722483c9070a65 0x2a2c4494aaf832a) (w 0x1a94386836e9517 0x26764ce810e9563 0x1292559c8230c89 0xf6255ac0fd14d2)) (q (w 0x190a55bc6a70e56 0x6740e44ab99046 0xa240b483909577 0x2afe3098942957b) (w 0x23ba560c6ff0f01 0xdba477c4dd062a 0x13ec3714945928a 0x13ec39a4ac38a02)))))))) (q (q (q (q (q (q (q (w 0x23cc1b54ac58a02 0x23ce559876286d7 0x72c368c6d10219 0x278412489289567) (w 0x28560b48a17142a 0x14b2563c4d50a59 0x9cc0fe4ac989ba 0x2a8c1a8427f84fe)) (q (w 0x2b2e3f885309547 0x24142944acd821e 0x1c2440182bc920b 0x2b46061800c959f) (w 0xc4c2c6896b06e9 0x261e352898695a7 0x2aaa56ac86708f9 0x219c23b4ad7833a))) (q (q (w 0xab256dc52d15b3 0x216431f46918d22 0x184c31f48598a5a 0x166c27a862c95bb) (w 0x2b8604a80ac95bf 0x2a0a571c0910151 0x68c15f4a83875e 0x1b6c33b88bf15cb)) (q (w 0x10542b44ae78dbe 0x6c0564ae98832 0xff41f34aeb815e 0x2bbe187862095db) (w 0x14c2578c44b0a51 0x6c0454af3889a 0x264a57ac0ad015e 0x34c163499382b2)))) (q (q (q (w 0x16a4309882a95ef 0x514123809c9057 0xf94287809d828e 0x8c206808a848f) (w 0x2be605580af042a 0xc84521827f0f15 0xec45184a199432 0x2bee2fd84989463)) (q (w 0x215e29688570931 0x18d257ec5a10c5d 0x197450c4aff8b42 0x2c0603681249433) (w 0x25d2581c4510bc9 0x287a582c26508a2 0x3bc0914a1f872e 0x15a2583c06702c6))) (q (q (w 0x1912584c5ab075e 0x25c42994b0b8b52 0xd441c74b0d8bc6 0x492588ca51161f) (w 0x215a589c121007a 0x225258ac9430bf6 0x24c43134b178cae 0x90c30781b89263)) (q (w 0x2c6e432892c9633 0x10742d8861b1125 0x208c24b86450c86 0x222c2b74b1d9002) (w 0x280e50187ee9117 0x2c7e2cc818f0ab9 0x25a2457c159115d 0xec424e4b218196))))) (q (q (q (q (w 0x2c960ca82c69647 0x18fa493c9270a59 0x36c33d4b278b5e 0xf7c3b08b2981ae) (w 0x107c2124b2b8e6a 0x208c40085af075a 0x109641b8568883f 0x28c2596c8370ad9)) (q (w 0x17c5144b2f80be 0x20043bb89de9453 0x2cc611f864c93bf 0x52a599c72507ad) (w 0x1e5a59ac2c70086 0x119c500479782ea 0x2cde23688569403 0xdd259cc4cb09f2))) (q (q (w 0x2cee1898a7d94fa 0x12e625a84b908ed 0x121a59ec0dd0935 0x1eba59fc4850056) (w 0x54c29947af82a6 0x2d0e0af81089683 0x20625a2c4d708f9 0x24ba5a3c4ff067e)) (q (w 0x27362718315139a 0xa6a4c9c4ff1325 0x171c3264b499152 0x1934125814a9697) (w 0x2d3e400891e969b 0x15225a8c4ad107d 0x11842a64b5382d6 0x220a5abc65b16ab)))) (q (q (q (w 0x145432648838a22 0x195446145158b8a 0x153c216814a96b3 0x2d760b2812096b7) (w 0xb541544b5f85b6 0x14643264b618316 0x1714290864c96c7 0x1684194862e8b8b)) (q (w 0x2d9e35f817e96cb 0x153a5b4c4f1167d 0x204c0844b6b88ae 0x2dbe0b2838e96db) (w 0x4e25b6cb6d0935 0xa6a5b8c29b108e 0x2dd63ce8b738dd2 0x2dde0b180730239))) (q (q (w 0x2de624384050911 0x21f2567cacf06dd 0x13bc2464b7b8c26 0x2dfe0b5854e96fb) (w 0x40608083bd0949 0x20c21dec5950ab9 0x17c0864b8180d6 0x1e0437f88e69707)) (q (w 0x22660ce8898970b 0x52a5c3c4ff16f5 0xe2a5c4c337011a 0xc6c14d4b8b9066) (w 0x2e3e2608486971b 0x2e4632f81730a95 0x2e325c9c0ef0239 0x130c4624b958516)))))) (q (q (q (q (q (w 0x2e5e28c854c918b 0x2e662ca84c70c59 0x2e6e2ca82850bed 0x13125cec2230b49) (w 0x2d2423c4b9f8a1e 0x2e8e28684c49743 0x2e96214842b0c99 0xec21680a70139)) (q (w 0x121201dc145023e 0xc3449f409d87fa 0xff60b9854e814f 0xa2c5d3c33f0579) (w 0x2dfa5d5c0dd1753 0x113c2f14b7f8a32 0x8842d24bad84ca 0x2ec6481870c975f))) (q (q (w 0x17825d9c2610bc5 0x216c3224bb58f2a 0x17dc21585ee976f 0x2eee0ac836e9773) (w 0x2ef606484a9090d 0x2efe2ca864f0c59 0x13c45e0c6510c59 0x2f160b381209787)) (q (w 0x2f1e0c580bf055d 0xab25e4c12b05f5 0xb2c39d4bcb8596 0x2f3e40e82be979b) (w 0x221a2e8c23f0ba1 0x18341e1488784d6 0xd144494bd18ae6 0xb40c94bd38686)))) (q (q (q (w 0x15b411981a497ab 0x15dc5844bd78ad2 0xbe617c81309613 0x200c06e881d0579) (w 0xbd40fe4bd99002 0x2f6e318862d0442 0x7925eec0f1058d 0x79200dc0250036)) (q (w 0x5125efc029003a 0xc6c46c4be185f2 0xc6431148d98c26 0x2f96257812097c7) (w 0x5fa5f3c5a30ac5 0x19dc35f80e114da 0x173a5f4c6df0db6 0x250a5f5c24b086e))) (q (q (w 0x4225f6c4dd062a 0x84c0f24ab19562 0x2fc61cb855e97df 0x2fce2308171015d) (w 0x43a43ac8750931 0x13c45de4bf580ba 0x25264a4849897ef 0x254a5fcc18f1315)) (q (w 0x101c1d4495382ae 0x2ff60b9839297f7 0x2ffe30984ff0c7d 0x2082600c4dd0a65) (w 0x11342994c0389aa 0x15cc2138bd0980b 0x2e2e0b28b8a97a3 0x301e16a831f0d71))))) (q (q (q (q (w 0x2822604c14f021d 0x2c44528892906a2 0x2c4632d88109413 0x2dba605c64f1441) (w 0x4ac05e4b6f85b6 0x303e2148550981b 0x247a399c6190e65 0x2a3e54784150bf6)) (q (w 0x19ca608c8a908ed 0x1c40924c1389aa 0x116c2fb4c1585b6 0x129c3d24c178b36) (w 0x2e762078b9c9833 0x2725b2c65316c9 0xb645e3409d87fe 0x2f1e276881085b3))) (q (q (w 0x2822477c15911dd 0x195c5514a098cae 0x1e5e32f87969547 0x2b4a3d3c1530f4d) (w 0x141420f4ad384b6 0x18c3e3441f887e 0x306e380879c8f8f 0xec406f82b50cf6)) (q (w 0x125c24c87f50766 0x11da60ec8011046 0x119c1ce8c1d0e82 0x18143708700983b) (w 0xad41738345041a 0x1fd430f86230762 0x208c3da84970932 0x11cc3a088b51002)))) (q (q (q (w 0x11ca15ac467183a 0x19545aa460593ee 0x11dc45482a093ef 0x18b431784c705fa) (w 0x307606e89fa96ab 0x2f3a60fc4070c69 0x1cea5e7c8031002 0x35c24d4c218186)) (q (w 0x152a611c3b108de 0x204c3fb4c258962 0x3744204c278212 0x17f430189d09853) (w 0x25964b2856a93a3 0x15a2615c22d0456 0x3740854c2d8762 0x30c606b8498985f))) (q (q (w 0x30ce005800701a1 0x30d636c875d0a11 0x2b4261bc3b10935 0xa4c15f4ad18196) (w 0x8cc2de4c3981be 0x30f610081809877 0x2c0261fc6bd0301 0x2fc0904b01818a)) (q (w 0x5cc0924c4181da 0x32439d4c43895a 0x55c3e44c4585ae 0x31260d681e4988f) (w 0x2c9a607cc0f0a95 0x129c4f24b278bf6 0x178c102869c9897 0x216c4f94c4d8bb6))))))) (q (q (q (q (q (q (w 0x11c02584a490b7 0xf402084a4808f 0x1864281863e8097 0x140c2828892989f) (w 0x314e146829a98a3 0x315622e845707cd 0x14b262bc5a10c59 0x1f8262cc53107da)) (q (w 0x69a62dc7cb0952 0x1d6a62ec6770d92 0x112c3f4475b8dba 0x2ab43e24c5f8b0a) (w 0x5fc33b86c0955b 0x1b6c36381a498c3 0x319622585e298c7 0x132627c84c915b5))) (q (q (w 0x2aa2633c0dd184d 0x31a61b783750672 0x15aa564c1591591 0x31ae3bb82bf0c02) (w 0x307a636c5950bed 0x17f44b04405880a 0xf142524c1f93a6 0x19bc34d4c6f8c1a)) (q (w 0xd2e0fa834a8d37 0x1cd2638c2cb0555 0x25a2639c4fd09f2 0x152263ac0c5059a) (w 0x243263bc40b0802 0x32c2454c798732 0xa2c06e82bc98f7 0x31fe183889298fb)))) (q (q (q (w 0xab2640c5810ab9 0x13fc15a4c838192 0x6744924c858c26 0x3226309880e990f) (w 0x224a645c6ab0215 0x18046164c8d8b1a 0x32460638c42991f 0x732649c3b107a1)) (q (w 0x5d42a84c9591e2 0x326606e849c992f 0x326e2ae8bd50ab5 0x48264ec0df0931) (w 0x2ec0064c9f8182 0x13fc5a3849c9943 0x29865308b3c9947 0x4725eec2d317b9))) (q (q (w 0xc2c3704ca581e6 0xcdc5ee4ca785fe 0x208c1ac87ee9953 0x32b63848cab9002) (w 0x1d12657c87106d9 0xec45014cb189aa 0xee40708a1a9407 0x32ce0af83729437)) (q (w 0x1ddc53dca7b0575 0x3cc2524cb58dfe 0x32e603181cc996f 0x280a57bc33715ed) (w 0x73a501c8010eee 0x16b444941cf83aa 0x272e1d889ca83ab 0x2d1c40e87390c89))))) (q (q (q (q (w 0x32ee27f80dd067e 0x1bcc65ec30f0ff9 0x33064008c36997f 0x328c40e85671215) (w 0xcfc65d84ff168e 0x112c4484ca381ba 0x112c27f85289123 0x330e4ef86a09977)) (q (w 0x1ce2662c99d06e9 0x2dec39cc819103a 0x27ca40cc33f01ba 0x1dec61649019202) (w 0x27cc48087bf0bfe 0x2b5a663c3b10b52 0x253c4a04cc9867e 0x333602283c49997))) (q (q (w 0xa6a667c8bf0db5 0x13fc64c4cd185fa 0x334e14682989933 0x18fa66ac2910575) (w 0x1e0a66bc5010b66 0x21fc2b647838d2e 0x114e39f845290ff 0x224a39fc33b153d)) (q (w 0x18c1ec4cd9863a 0x1b6c0cd867099b7 0x337e130836c99bb 0x338630b83070c41) (w 0x16c436d4ce39126 0x339e30989f299cb 0xdba674c3550725 0x19643264ceb866e)))) (q (q (q (w 0xd0419d86de99db 0x282e505880e99df 0x5e43834cf18b52 0x17e42b547078542) (w 0x33d62d489f319e7 0x189a67bc19d1405 0x3843384cf987de 0x286e0d18a1a99f7)) (q (w 0x179267ec0210751 0x107456e4cff841a 0x27da680c505092e 0x8a40d449f78a32) (w 0x33a0d4c1c9039a 0xa653c8a870052 0x42a681c05d0399 0xcfc3204d0580a2))) (q (q (w 0x72461e81ca9a0f 0x126c1e5810a987b 0x342e23384791a13 0x18c2686c2650bc9) (w 0xa4436f4d0f8cbe 0xe741d6890c9a23 0xc9c32f83949a27 0xbae175879c9a2b)) (q (w 0x28d667a8a351615 0x345e16b81731a29 0x34660bc830b0541 0x190c20e861907bd) (w 0x8140e64d1b8c8a 0x2a261a18a889a3b 0x347e14581791015 0x132690c67b0e01)))))) (q (q (q (q (q (w 0xb9c3214d238122 0x154c3ce42e78c36 0x349616881208aa7 0x349e12c82530db5) (w 0x34a626f84cf0e69 0x189a669c30719a5 0x17f430f4d2b87ea 0x34be16b82a89a5b)) (q (w 0x344e1cc83b31a25 0x243c1ef83f50bc9 0x5e418b82a09a63 0x19d606f86749a67) (w 0x15ba69ac0df0935 0x34de0ce8c870c7a 0xaf40ce863b1835 0x1541ea463b857e))) (q (q (w 0x6742b74c1b8766 0x18e42d485529a73 0x10e0218b188aa7 0x156a31cc2fd1111) (w 0x37c45c48898afe 0x2c6613085e49173 0x1e7269dc20114ed 0x55c299479d8522)) (q (w 0xbae14882ea9a7b 0x7223cec6170f39 0x93c1c54b25964a 0xb1c021814a9a7f) (w 0xb1a021c0f106aa 0x6640e24d4181fe 0x351619e86de9a87 0x30d26a3cbd31869)))) (q (q (q (w 0x7d43af4d4989c2 0x171e2e3892883eb 0xe4c1c7831f110d 0xe326a5c35b0cb2) (w 0xc941a845c78b8e 0x353e1c983951a9b 0x9ac13b8929161d 0x6ac4944b0f9a9e)) (q (w 0x12ec5418c349a9f 0x1e542ee44bb8bf2 0x108e55184229507 0x108a551c8870725) (w 0x176a211c3270ca6 0x301c4434d5187ea 0x221a6aacd151aa7 0xd361ca838f069a))) (q (q (w 0xc8452188870f15 0xd945a5434d869a 0x7f25a5c9150f17 0x2f840a54d5786ca) (w 0x2f5a04dc0ef0136 0xd424d4bd7806e 0x35662fe829897c3 0x1b7a6adc5810ac1)) (q (w 0x188a6aec2ff0616 0xecc24d4d599ab2 0x19345f5814a9abf 0x35860fe860706be) (w 0x35825a6c3651699 0x59c5a6891515fa 0x2d2c5104d638ca2 0x35962d3864c9697))))) (q (q (q (q (w 0x357a6b0cb4d1ac1 0x62c6384d5f81c2 0x356e0c58d5a9acf 0x7f244dc0f51135) (w 0x5fa6b4c26f04f6 0xd740fe4d6b84b6 0x264026435d86c2 0xb640064361835a)) (q (w 0x24926b6c06b00e2 0x30ee2de8c3b067a 0x35be00c830b18c1 0x30e445c822f034d) (w 0x35c61ce83d49873 0x22c26b9c2fb03f9 0x35d6195891506ba 0x35de32f816d0699))) (q (q (w 0x2e4a6bcc3c91899 0x9dc4194b9380d6 0x29025b7cb6f072a 0xca41908d7b910e) (w 0x35fe32f8b6f1afb 0x69a50ec3531439 0xe7463c4d818466 0x360e2d8864098f3)) (q (w 0x203a5eec35d17b9 0x7926c2cc2d0bf2 0x7aa6c3c915047a 0x1cca6c4c1b50b02) (w 0x59c6bf47018e02 0x196c22a854c8e67 0x362e53a836c9aff 0x5fa6c6c5b10bb9)))) (q (q (q (w 0xfb41e84d8f840e 0x24946c086449b23 0x31e433d87009b03 0xc6c3124701873a) (w 0x2f12312c9f509c6 0x3ec0064d9381e2 0x20dc61b40fb81fe 0x157c5ce802e81ff)) (q (w 0x25c64b885e2906f 0x2b626cac60b0fd9 0x264e233899309ae 0x2b660c18bef0555) (w 0xd725f7c2a71b0d 0x1ac44d81b115b2 0x2b6606280bf001a 0x27b6309831513d9))) (q (q (w 0x9b43f48b2f0f91 0x2f7c3f3824f1ad2 0x245419181ab0c1e 0x2b643e580fb0d22) (w 0x2f7e23389ed0fd6 0x2ec1ae88b11ae5 0x1a4463880cf0306 0x2b642388bdf1aea)) (q (w 0x2f3423389ed0fd6 0x3d40674ad99b2a 0x365207ac0b9000e 0x2f3617e86230c26) (w 0x27d445a87b51796 0x29e653c87eb09c6 0x22d43da8bcd1acd 0xa43f584e313ea))))))))) (q (q (q (q (q (q (q (q (w 0x2e407a800d018a 0x119c3ee8a7908e2 0x24a450e88b08053 0x328417d40f5864a) (w 0x22c416381fd0362 0x1a446388183143a 0x1f7453c802901ea 0x522014cad908ce)) (q (w 0xa43ea40f597d6 0x22c60c3898a8053 0xa4165c2cb0fa9 0x13fc26a89fa8053) (w 0x2b664ef878e94f3 0x11e45e5c98f1019 0x5846024bcd88ce 0x2cb65968b3c97bf))) (q (q (w 0x1f2c4fa81511795 0x171c3264bcb88ce 0x15422e3c657050a 0x24544524c0588c2) (w 0x145c287809507ce 0x2d5c32d84611382 0x6c22e808a9383 0x9b40d780af0152)) (q (w 0x6e48a832b012a 0x35fa638c51707cd 0x31240064ca18a2e 0x47405f80c5054e) (w 0x91e09682469893 0xabc1f381df182d 0x1ac00680bf048e 0x24541378c4900e2)))) (q (q (q (w 0x18c43f5865b02ce 0x59c3f5865b1942 0x91e0b387eb1382 0x9bc4e0c5c90be5) (w 0x265a60bc9150c56 0x326b4c7cb02a2 0x2fc0628d7580d6 0xf9a5f2cbe51892)) (q (w 0xbf4558451d8a3a 0xfc0064ab18f96 0x35b413681e49893 0x342a6b6c18b0f92) (w 0x21943548d7f8cfa 0x36226c3c6f70dfa 0x210400687e700d6 0xb640c5873b018a))) (q (q (w 0x365e3eb84e31796 0x2e4c08e80710019 0x31e41f783d09b33 0x185461684210976) (w 0xec431186270bf2 0x1f9c1d88497062a 0x1ddc39587b51b12 0x138c4f6806b1002)) (q (w 0x343a08747116a 0xb646cc80c513ea 0x37c07087cb02ce 0x1f8c6cb80d301ba) (w 0x12ee0c587d708ce 0x7bc19e824f06e1 0xfec1078c5f1126 0x23342998a730c4e))))) (q (q (q (q (w 0x1c4c35d87650f6a 0x1d2c43288b500d6 0x1cec06289f5001a 0x56459c885709fa) (w 0x13540c582d9062a 0x2182107cbcb08ce 0x189c1fd82f109fa 0x233409c8ac90c46)) (q (w 0x22d435d87650f6a 0x27d4264874b10ca 0x83c06f831502b2 0x1f5c23384bb09aa) (w 0x32043f3420f8052 0x138c49b88410b12 0x5cc6a587ed0c26 0x209a1fdc18b08ce))) (q (q (w 0xe2c4948be51472 0x29e43f6816506b6 0x123c23883fb0fc6 0x2cca1fdcc07110e) (w 0xaaa25dc41f075a 0x1f22264c62305fa 0x5d44ff886180be 0x184c3f68d4b029a)) (q (w 0x27d445a87b50992 0x1f2c0c5846709c6 0x21943b289408993 0x171c0a989f50fd2) (w 0x27ec3f684f706b6 0x13243f184d514f2 0x1f7423383fb0f96 0x16a43f643fb841e)))) (q (q (q (w 0xec46a587e90ade 0x1f9c25781950b0a 0x1ddc41a81e503de 0x343a0806b1b12) (w 0xb646cc80c513ea 0x34c06e87cb02ca 0x1f74603888707f6 0x1f5c2338471041e)) (q (w 0x83e0c58029091e 0x6c0ca8a010fcd 0x59c48a87c91ada 0x1df43e18cf08037) (w 0x91c3a9867d0fd2 0x1f9c4138c370762 0x314006806b1b12 0x62c23384c70e76))) (q (q (w 0x1572123c33f05b2 0x11da1fdc5950b0a 0x9941b8870b10ca 0x209c038801b02aa) (w 0xb6423381671b32 0x1fa415482fd067e 0x1f9a00dc18b07f6 0x1ac4008d89186e)) (q (w 0x31423b800d0e82 0x62c23382470036 0x2cc200dc2d90fd6 0x6b439e81e517de) (w 0x220431689150b3e 0x2102123c6510316 0x36243f38247098e 0x1cec062800d00d6)))))) (q (q (q (q (q (w 0x62c3eb801b0fda 0x345a00dc2d90fd6 0x6c3ee8c07110e 0x2ac4155401b8fd6) (w 0x91c19f8508848f 0x138426886dd0ebe 0x26446b48c670836 0x91e3e5846702a2)) (q (w 0x91c264ca850fb9 0x62c3eb85250036 0x245435c401b8fd6 0x126c1d58361048f) (w 0x209c3a0806b1002 0x119c0628477001a 0x171e26b873b05b2 0x132423384d71ad1))) (q (q (w 0x62c00d87e30b8e 0x10bc1e0401b8fd6 0x6b404c836117de 0x8f40a54361922a) (w 0x36241b082aa885f 0x3664062800d00d6 0xd860c582d902ce 0x1d942b188651335)) (q (w 0x114458285330b12 0x2ddc1fd87c90fd2 0x171e0c5815909ae 0x317c0f581ad048d) (w 0x219403587650a66 0x171c0628477001a 0x135c16c846702b2 0x123c06983610fc6)))) (q (q (q (w 0x3743e584c90316 0x62c10787eb0036 0x91a00dc0290fae 0x83e0f581ef0476) (w 0x91e03580ef1061 0x1e6a1b0c4d51909 0x219c65d44c98e26 0x83e0c5820e8b8f)) (q (w 0x1ae661b88ff101d 0x190402c85b118b9 0x2004411810b1abe 0x3743a587410d56) (w 0x1cee64587568dbb 0xaf416085fd0db9 0x1bfc06e833f14ae 0xac5fd46dd8e96))) (q (q (w 0xabc015c5610aba 0xee40d182c28ebf 0x266e2c58c8c919b 0x177200dc01b0fa9) (w 0x264220cc5e50832 0x1f9a4c8cbcd1a26 0x261c08649ed8ae6 0x2ba4ffc05f04ca)) (q (w 0x26420f0c1e303c2 0x3746c38a5702a2 0x319a0f1c4b50f96 0x26463e581e302a2) (w 0x1f2c06e84671ad1 0x272c3f349919322 0x264419f87ed0c0e 0x9541b949918f96))))) (q (q (q (q (w 0x1f744c887d69397 0x6c43d802905aa 0x2adc086401b837a 0x28e639583d68053) (w 0x1f524ffc15b13fd 0x1f0c4ee401b8036 0x125c3a9867d0efa 0x27761db85050b66)) (q (w 0x1fa253cc455182d 0x62c1fd4a85850a 0x1476290851c87f7 0x1bfc3be8c8f0579) (w 0x2ac661b87570ea6 0x18bc1c785a11065 0x24ea55bc16d1afa 0x14141d68b7b11fe))) (q (q (w 0x2c161a08d8a91ff 0xf7a598c5a70ae5 0x361c63e4b7b9652 0x184c4e94bcb81ba) (w 0x36543f5801b179b 0x2fbe40e829a97cb 0x1f9a5fdc50518f1 0x22d46854c178c0e)) (q (w 0x1ba437888010d52 0x2582642c7fd1903 0x2f943eb8c8d8516 0x42a5f2c01b0fd6) (w 0x6400987bb0d46 0x3746424c8f921a 0xcdc2fc86b8990b 0x6543be82c7185a)))) (q (q (q (w 0x119c61b8a010ea6 0xd0463146b98b52 0x3a6074800c99e3 0xa2c49688a91059) (w 0x8ee11d81ba9153 0x16a41d889df1665 0x137c26788929a17 0x35b630787e69a97)) (q (w 0xd226c4c31b0fd5 0x362e15f8349845e 0x1e0c2c84d9798fa 0x112c4e287ee8b23) (w 0x2ffc2eb89368f07 0x14a426a84670c26 0x1d0443288230eca 0x175e26a846708ee))) (q (q (w 0xec43f785f90849 0x16a427f8425998e 0x175e27f85d6938b 0x19f43be87c31469) (w 0x54c49a4bff8ea6 0x1f9a49ac92d09ae 0x1f24132860f1462 0xf9a6cdc04f00e6)) (q (w 0x22a43eb4d9d88aa 0x1fa422588ae9b3f 0x17c1328cc4915f 0x1fa43e48da182b6) (w 0x143c1f3845b08ba 0x12c42a8854b181e 0x32143eb4da3820a 0x24b42268878990b))))))) (q (q (q (q (q (q (w 0x21e60a6816f0f92 0x14a207ac60701e9 0x1542433c47710ce 0x182c3eb4da588b6) (w 0xf9c46280f49b4f 0x152c2a783ff174a 0xd6c28c864d02da 0x36a607887d681eb)) (q (w 0x1ff24cec99d06dd 0x3744cb4dab92ee 0x36be450882c9b5b 0x31ca1a4c3190691) (w 0x5dc14f4db18d8e 0xeac5984db38aba 0x2c6e58d874e9663 0x36d623380d30fee))) (q (q (w 0x20d402789810f45 0x203a4c0c4671b6a 0x15bc2fc81951952 0xec43bb8823185a) (w 0x9e40f24ca98b52 0x2f760398bdd030e 0xd742d0821f0c65 0x8c06880bb028e)) (q (w 0x93c4e481ce8047 0x2ddc5ee80230162 0x2eb41cb87c900e6 0x32a43a0878f08f2) (w 0x14e430787e70b52 0x119c23885410a7a 0x197c3ee86510fda 0x59c078865b0fd2)))) (q (q (q (w 0x8c6cd88308047 0x19443f6829501e2 0x196c3f4865f0fba 0xec45ff84968047) (w 0x3463f487ed1ada 0x34432e89930fb9 0x13fc31b846701e2 0x73e3e580230fc6)) (q (w 0x1fb43ed864f115d 0x187401187e3039e 0x4c1ea40238f96 0xbfc37f872b1016) (w 0x2e843a587470616 0x73e14588ad08f2 0x31e42818619198d 0x2ac407080df039e))) (q (q (w 0x119c1d885a913ba 0x357c33d41cf867e 0x200c40083df1172 0x2e84374839d0732) (w 0x1414281830d105a 0x14f619f828b08ce 0x200c41186c51b01 0xa741ce86e90cde)) (q (w 0x22b619f828b115a 0xac1d480091b31 0x22b40bb85611246 0x14f43b880e101be) (w 0x11c40e787e70b02 0x196c3f481bd08ce 0x197c3ee8167067e 0x1bda29ec01b17ca))))) (q (q (q (q (w 0x34c457c2bd1b5e 0x197c3ee833f0a7a 0x14f600d828b17ca 0x1f5c29e89930fc5) (w 0x1f2c00d8be50046 0x16840eb8b8a9393 0xe5c2ad85610c52 0x1fa46da8981106a)) (q (w 0x27143f385810cba 0x27243ee865d0fd2 0x14f43f184af09fe 0x123c3e5846708e2) (w 0x6c5f280230fae 0x14f645487e283af 0x75c3f687db0ca2 0x6c23380230fae))) (q (q (w 0x22ba011cbe50c3a 0x1f5c0ebc28b067e 0x260623388a8915f 0x2ba4e4c68706d9) (w 0x1ca42ed4b77812e 0x31e4268847697bb 0x22d445c8d5f17ff 0x1bc44018801083e)) (q (w 0xc344168ba10dd2 0x196c3f687e9067e 0x2f9423387e30ca2 0x228c14581bd097e) (w 0x360600d87cb0046 0xa6c14e830b02fd 0x119c4548d809b33 0x8c45181bd097e)))) (q (q (q (w 0x2e82011c01b0f96 0x13fc3f14d81861a 0x18743ee87db0cbe 0x1d3c5f0810a9b37) (w 0x35b25f0c0db0d46 0x13846474daf986e 0x20b46b482a1051e 0x119c6408105061a)) (q (w 0x141400d80231b36 0x1f8c32887ed0a06 0x35bc14e4c8f97ca 0x1645bd4d6f8536) (w 0x1cac1e883d5088e 0x119c63c84790e8e 0x323c24a8b7b81ae 0x141432d87e90046))) (q (q (w 0x1f8c32887ed0a06 0x35ac4cf4c8f97ca 0xc340a886c30542 0x11e423b83f307be) (w 0x36c5f08c8110ca 0x14142818c8f0002 0x194432d87ed0fd2 0x366c0de84670fc6)) (q (w 0x1b0e00d802317ca 0x6c30589810fad 0x1b0c27f87ed1b36 0x54461346c397ca) (w 0x2c2c6788cf49303 0x1ddc411860f0fce 0x11e418582ff0e82 0x6f42338d6f0536)))))) (q (q (q (q (q (w 0x1f7432d87e90036 0x1f8c32887ed0cbe 0x36c06b86c317ca 0x267e01180dd0fae) (w 0x11e41e58151021d 0x200435488b5092e 0x2f8623386e90de2 0x17f43078cc70fcd)) (q (w 0x3743eb8be1133e 0x1f7432d87e91302 0x1f8c32887ed0cbe 0x260601186c317ca) (w 0x1f9c4cfc60f0fad 0x323e233893497c3 0x8c36189351301 0x13cc1f3402388ce))) (q (q (w 0x10ac1f346c389d6 0x1f7425f87328857 0x68c1dc89948e67 0x33c61328b029303) (w 0x2a8a6a2c3391a89 0x2dbc19483211066 0x106c6a44aa382ca 0x22d424d84b908ee)) (q (w 0x20b437486f11002 0x36a414584671a93 0x1f9a6b5cda903ae 0x20443f4860f0d72) (w 0x1d3c4328477098e 0x182c23387ed1b5e 0x1f2c01188a30fae 0x75c6a446b997ca)))) (q (q (q (w 0x119c6b586b90516 0x313235cc7cb0036 0x1c943c783d10732 0x1fa46b68ca90b52) (w 0x18742a6843b1622 0x10dc0a54d498fda 0x115446485ed06ba 0x1f9a464c5850b2a)) (q (w 0x23243f4860f1952 0x13cc23b83e70e82 0x140c6a484c709d6 0x13dc23387ed0a0a) (w 0x34c3eb860b02ce 0x315c6b04ca9892a 0x131c28288110fda 0x22d425c847718f2))) (q (q (w 0x19dc3608d990de2 0x37c0b38d81073a 0x34c654828b01c2 0x6f423384f70d72) (w 0x2f943e580230036 0x36a43e546b98fc6 0x131c40880d09953 0x1f5c233860b13f6)) (q (w 0x32a63e58ca91146 0x18b443284c708ed 0x1f9c1d884970e9e 0x182c06885950c1e) (w 0x228c65480d308ce 0x20b2068c7cb0fae 0x32a63fb87570de6 0x32a26a4c28b01a6))))) (q (q (q (q (w 0xe5c5d04ca98516 0x16040bb830d0ac2 0x1fa40e787e7115a 0xa2c0de84671622) (w 0x1f8c65480df01c2 0x8c00d86b901a2 0x304441641cf97ca 0x8846b048ad898e)) (q (w 0x1fb428c88810c5a 0x59c4568b11039e 0x1ae4068828b1a92 0x1f2c011801b08ce) (w 0x1f8c39987e317ca 0x3463e58be5037a 0x22a43eb8d951326 0x346068801b08ce))) (q (q (w 0x317c2288b9b0fd1 0x73e3b2852b0876 0x3443ee84bf1545 0x8c5f281bd0f96) (w 0x1ae617b84c481a3 0x42435088011b5d 0x1fa2399c15108ce 0x125406d8b1116f6)) (q (w 0x1fb428285030e66 0x1f5c3f18be50c16 0x19c4356488181a2 0x4f409c80110252) (w 0x1d2c35586bb021e 0x131c4568477051a 0x1ccc06b80db1102 0x6c18684670a06)))) (q (q (q (w 0x182c3f680d102a2 0x5ac3e447338fae 0x18b2440cda31b42 0x4c15048a98b3e) (w 0x2c4444087e896f7 0x1f8c186848f08e2 0x4c1048c609103 0x1aec08782a1027a)) (q (w 0x11dc3a586ab0de6 0x35c06d8881098e 0x6f42338733184e 0x6c186802317ca) (w 0x3652399c0d102a2 0x1ccc49a888189fe 0x1cce06884670fae 0x54441689771019))) (q (q (w 0x34439989358516 0xb3c6bb47338036 0x2f9439987dd1737 0x123c2388c249823) (w 0x1f8c0b684f7020a 0x24e619b8938984f 0x1f2463e87fd0506 0x1d2c0a786ff0de6)) (q (w 0x309c263899708ee 0x3743f1846702da 0x1bcc09987fc984f 0x319c3fb89fb0eae) (w 0x30443eb80dd184e 0x6c06880230fc6 0x73a608c7330fba 0x1f2449684d710ca)))))))) (q (q (q (q (q (q (q (w 0xd340a6846702d2 0x265a0e7c881059e 0x37462fc4d702a6 0x1f7460881cf0fae) (w 0x119c01180d10e66 0x994518402397ca 0x10962d4842481a3 0x2e845ba839d1a41)) (q (w 0x2f96419838e96eb 0x1ff2608c4ff191d 0x131c3ab86f3112e 0x318623389fb0932) (w 0x347a647c4c70c61 0x3844c04ca982fa 0x1ddc69b84969303 0x32a268fc8031002))) (q (q (w 0x1d2c3a086ff05d6 0x34de45a892c85d7 0xa740be8d2105d5 0xa2c3a586f30536) (w 0x66c1d9899485d7 0xba41a286e09a43 0xaf431d829b1a66 0x1d0437f86f3016e)) (q (w 0x119c23b89fb0e96 0x1141e140b78516 0x12640698a3485d3 0xf0e40087771046) (w 0x158c51ac3970c09 0x119c2e384769a93 0x35ae5b283508b8f 0x20ca6b7c06112b9)))) (q (q (q (w 0xe3c1ca8d7793d2 0x34546bb838e9b03 0x171e26b85c69a2b 0x2fd26bbc79518c9) (w 0x704085415d82ba 0x25243ab82350d56 0x37414587f71902 0x1cec3fb494988ce)) (q (w 0x42c31d86a097eb 0x8d40bc81c10dc2 0x32041a18345057e 0x3741458bcb1b0e) (w 0x15820e0c94908ce 0x1cec61b463b82ee 0x14142818c788e77 0xe4c190827c9293))) (q (q (w 0x1dd61aa81690eea 0xafa54cca990215 0x320606e828b1b0e 0xa725f2c16d17c9) (w 0x25dc0854d879952 0xe406f82ea9b33 0x24b426b89bb13f6 0xca4202403988ce)) (q (w 0x15740168bd50752 0xb62ca857f0ab6 0xbaa5eacc8f13f5 0xa2c6908821016e) (w 0x2de32f8c8f08ce 0x37c1758c8f08ed 0x197c23380b701c2 0xb5c3ea82d10fae))))) (q (q (q (q (w 0x18f42828d78816f 0x119c15e87f70936 0x141449d42eb8732 0xbac06f8d1318f2) (w 0x22d46af847709a2 0x1bc440188010f2a 0x2e8414d86e90dde 0xb43f480b705fa)) (q (w 0x25ce4b98cba816f 0x8c3e984ff0071 0x34863f386070fda 0xb443eb82d70faa) (w 0x2dc3f14d5f8f96 0x187423384711abe 0x181c3f680230fa6 0xb5c3ea828b0fce))) (q (q (w 0x2de3e582d10fae 0x1f4c6cd80390fd9 0x2dc32f87e30046 0xb443ea87d70c0e) (w 0xe63f387cb05ae 0x267a05bc4d710f1 0x360243cc7e71a42 0x1f54690c165064e)) (q (w 0x21e601c87cb10f2 0x18422784c71469 0x8443e486310ac6 0xe545f28a170b42) (w 0xbac06f8d12946b 0x22d41eb882109a2 0x200c400872b0f2a 0x2e8437486ef0de2)))) (q (q (q (w 0x2954030844f0536 0xbf419483211482 0x1874233828b146a 0x3522175c0230fa6) (w 0x18c42d08211098e 0x28d61c78395143a 0x290c6a4c0f1148d 0x1f24030844f146a)) (q (w 0x1fa417587d70f2e 0x119c2388295005a 0x8c3e986070fda 0x27a45f242eb82e6) (w 0xbac3ea83271a2e 0x1f9c3e588790fc6 0x16c444940398072 0x1fa42e387e285d7))) (q (q (w 0x197432f87db0b8f 0x1f4a01cc61d0072 0x181c3f648799546 0x15f401687e893d3) (w 0x28d63e582db097e 0xa5451a8aa30059 0x21e2551c7cb08e2 0x28d455187e90afa)) (q (w 0x21e614a87cb08e2 0x171e32e865f0b8d 0x1f9c01c89e910f2 0x28d616b8d2090f3) (w 0x156c0c884050751 0x15f43f485950aba 0x62c0154aa38aea 0x15f43e98b6196c2)))))) (q (q (q (q (q (w 0x197451a4be58aea 0x1f541938be50fd2 0xe423887cb10f2 0x21e652183908073) (w 0x7b268bc3291065 0x33d20f6c959110e 0x352267ac7771046 0xd0c6c34d2182ca)) (q (w 0x15bc3c086ff190e 0x265406f89810b52 0x347c374828b033a 0x119c1d882d10fae) (w 0x131c41047818af6 0x1d043c087e9111e 0x119c16887d71a3e 0x2da3c0c57b0762))) (q (q (w 0x119c0b987e309fe 0x131c5f88604816f 0x295431a8061089e 0x20cc0fc8211042e) (w 0xe543aa87e90b0e 0x119c3c080b7071e 0x2de2bd81bd0aca 0x20f46b0840b0a39)) (q (w 0x5945108b650c5e 0x674145899501a6 0xec423382d10fae 0x7e46b5838e83f3) (w 0x2de0b280b70fda 0x8c1ca85771509 0x59405b87d3097e 0x1f5205bc7cb0072)))) (q (q (q (w 0x2de3e580b7146a 0x125c3f684f71699 0x34c37488011a3e 0x67414589950536) (w 0x1f5a0fcc2d10fae 0x34c3928a471a3e 0x1842278d0b07ae 0xe4c1398a550fd2)) (q (w 0x15ec1d884671066 0x72c478829a8423 0x29540ce828b00c2 0x182c1c987d7049e) (w 0x7e410887ed1ad6 0x5941d884670af6 0x92445e41f98faa 0x15d42bb83930fd2))) (q (q (w 0x1f4c25f8023110e 0xc9c521816503f2 0x2dc17e83290642 0x271205bc7cb0072) (w 0x1f6c3f487e30aee 0x119c05b865d0cbe 0x57201cc0390c3a 0x24b43e4874b0d56)) (q (w 0x2de233884502d2 0xcdc5e583550fad 0x309a0aec0b7071e 0x21141a641f989fe) (w 0x92662f8c268423 0x102e27b84c71849 0x53463384ff1089 0x1e061678c84897f))))) (q (q (q (q (w 0x25c3e4805d1811 0x1d2c28b86ab0296 0x13ac279847707ce 0x34c1aa8d0f098e) (w 0x119c60887e317aa 0x1f540ae82df016e 0x57601c8105037a 0x182c3eb819d1901)) (q (w 0x22f66478c1c911f 0x1f5c0e782cf0421 0x1f5a108c039117a 0x13fc0fc87e31736) (w 0x31820fcc0390422 0x374233824901ba 0x73c25f87d68423 0x35f441987e30726))) (q (q (w 0xe419482fd0f02 0xc8444383270faa 0x8461088da6839f 0x1f5401c81cf0fda) (w 0x363c3fe41cf864e 0x25dc1504249846a 0x1bcc1138706897f 0x5743ab82fd1486)) (q (w 0x1cec06d815d892e 0x6f401687e70762 0x11c43ea806308ce 0x36c06b89490072) (w 0xec439d857b1466 0x6f4238802d0fce 0xb6233803900c6 0x2f823c0c51716b5)))) (q (q (q (w 0x22f601c87d50382 0x1aac40080d31a11 0x18143a587410f02 0x13cc21d882107ce) (w 0x152c2a784c709d6 0x119c27b84ff0fc6 0x41424784710962 0x36c1d8815c9293)) (q (w 0x15f44a48bf5117a 0x1f5c1aa802d0fd2 0x119c03180b70382 0x7e2016c0390faa) (w 0x1f5401687d3039e 0x18c5fa402d8b8e 0x131c4cc40b781ba 0x1f8c422854b0216))) (q (q (w 0x119c05b84f709fe 0x41424784710962 0x57601c80dd00c6 0xe3c127814d1535) (w 0xc9c0c78a1d071a 0x2a1c0bb82c900c6 0x11c4551815d0fae 0x57601683270072)) (q (w 0x1f4c011857516c1 0xb4193847102ba 0x1f9c05b899e82bb 0x2de233857d084a) (w 0x8a0e0c5770fcd 0x1fa405b87d317ca 0x11c40ae865d1b36 0xb601683270072))))))) (q (q (q (q (q (q (w 0x1f54303888f0fcd 0x2dc10887d2816f 0x1cec3f340b78faa 0x18c23380dd0c0e) (w 0x2f9421187e882bb 0x5743e9802305aa 0x2dc193860b0fae 0x187423887db0fda)) (q (w 0xb63ee802d0072 0x27c201cc35f03f9 0xeac5a740b784ea 0xdbc3dc898c839f) (w 0x15720fcc33f11d6 0x8465108c9b0432 0x2cc2211c9930fd9 0xa3443f45c7832a))) (q (q (w 0x223e30087b9851e 0x190c31f833b13f9 0xd7e1af8d56917b 0x2fea44cc3b11131) (w 0x119c24d849701b6 0xd740a549499a26 0x16542bf82109303 0x220458d87ee8423)) (q (w 0x8443f387e308ce 0x1f5401684671b3e 0x193c21142118fc6 0x84601687e30422) (w 0x21fa211c57f0ab9 0x108c3f3857b0762 0x5dc0bc817d0eee 0xa3c1468b550e82)))) (q (q (q (w 0x131c45684770c02 0x196c2ca802d08ce 0x8443ea865b1022 0x3c409142118fa6) (w 0x17741f7869c90ff 0x14408648819766 0x26363798d1880a3 0x1c1a4bfc15f12fd)) (q (w 0x36c0cc86a31142 0x54439d89d7021e 0x1cee186826100c6 0x3464416839d111d) (w 0x1d4c37987bb0efa 0x1eee18687570e9e 0x2c62196c2f50659 0x3464440488f8b12))) (q (q (w 0x1d2c3a386f30f2a 0x544662488184c2 0x32bc416499980c6 0xdb24e2c28b067e) (w 0x1d2c44087130c7a 0xa2c416488184c2 0x28d602a895c93e3 0x1b8c34e8cef1391)) (q (w 0x27244c6879a9393 0x281a3cdc2610bc6 0x263621f841f0b5e 0x35724e4c44707a1) (w 0x5643a14a0784aa 0x7523a1c92d061a 0x21bc1ba41d58b56 0x291e0bc829890df))))) (q (q (q (q (w 0xa82542c9930059 0xc340164aa3995e 0x119c3a14b1b8faa 0x1d0e3f4802d04c2) (w 0x18b40b385a11ac1 0x182c3eb828b115a 0x30dc3f780d309ee 0x194439d87bb0f96)) (q (w 0x1f9c1d887430fc6 0x1fa42be87ed13d2 0xb43ea87d30422 0x1a74541473b88ce) (w 0x2a8c1b681790e1e 0x325468c474384c2 0xf3c3a18cef02f2 0x11e41cc86e30f36))) (q (q (w 0x16a421285031102 0x27143eb860f0fce 0x119c39d898d1636 0xb413087d50c3a) (w 0x8443f487d30afa 0x1cee033800c8423 0x2da23a1c02714c5 0xb4c44d479b894e)) (q (w 0x22060b589f68f77 0x2c3a33ac2930ce9 0xb546aa489b85aa 0xd36167834c93ef) (w 0x10a04dc00b0135 0x5945b7404385a2 0x3d632c80f494c7 0xad2466c0e11199)))) (q (q (q (w 0x68461542b58c26 0x2a8e2bb8cc69507 0x1092001c0031871 0x10fc25d44258aee) (w 0x29e632d8a788977 0x19d2587c5191ac5 0xf9404d467588de 0x10e0b280428137)) (q (w 0x2ada531c2db14c5 0x18c6174ab78cbe 0x111c02d890c9637 0x15f42bd87e4921b) (w 0x56c02f810e8fcb 0x2a1654287ec9663 0x36525a6c50f18e1 0x264e01687e31326))) (q (q (w 0x1aac0b58b310f91 0xf9c069874b1192 0x13cc6b48821169a 0x196c58884c709d6) (w 0x183c3f385770fd2 0x84439984671326 0xb2598c7cb005a 0x2cc43eb4935926a)) (q (w 0x24d63ea87cb126a 0x13cc5a688c907cd 0x1fa4588865b09d6 0x59c30787e70aee) (w 0x1ccc49a80f11326 0x14f2464c02d0422 0x1f5c01687d508ce 0x107c449453d9192)))))) (q (q (q (q (q (w 0x96c12a86190c36 0x27145ba86e90732 0x15dc186882d1742 0x1fb40eb80df01c2) (w 0x22b458887e90e66 0x23243eb828b005a 0x84429e84670faa 0x20b62bb8c1683af)) (q (w 0x22b458887e903ae 0x23243eb828b0a7a 0x84439987d508ce 0x2a143f141d7805a) (w 0x14f60a887ca8423 0x14f4456ca970fa5 0x1fbc6b648c98f96 0xf524c9c467126b))) (q (q (w 0xec42bd8c231292 0x264c2818d6d00c6 0x1a8435388010e56 0x1fb401687d31192) (w 0x1b0a464c7cb0fae 0x25266b38b1114f2 0x17242f9889f1479 0xea41f3856308aa)) (q (w 0xc8c40884f309d6 0x31d439b8a21122a 0x16544a488c9059a 0x1f5c0eb84710cb6) (w 0x10946b645c98422 0x23263f6889f88ce 0x81c5d9844718a1 0xdd419d83410c7a)))) (q (q (q (w 0x2a6c3ca871106e6 0x18c2be86a70d52 0x22b63e988ad04c2 0x22b439985771ad9) (w 0x1f5c3f6802d1192 0x5443e585c90fd2 0x1fa2456c02d0f96 0x1f5c3f685c9113e)) (q (w 0x63c1ae8b348b93 0xab434880bf001a 0x59c51d89150556 0xb342e484f701e2) (w 0x75c3eb8211115a 0x37419f87708b93 0x172401687cb0fda 0x17b42e189148d23))) (q (q (w 0x6441d4845b080a 0x196c2bf84230ab6 0x32d43a044058b2a 0x2ffc23c489f8e96) (w 0x2774161889f01be 0xec42bd819d119a 0xfec20287d30fce 0xcfc0eb846708e2)) (q (w 0x8443f6802d0b92 0x2b042b642118fd2 0x24ec1e581ca87f7 0x1b5438088fd056e) (w 0x21f43e287bd0f7e 0x37c2338c790c32 0xade19f877101c2 0x111c338805b0c09))))) (q (q (q (q (w 0xc4458e86db0797 0xb9c30c85b10266 0xdcc1b6887d0c8a 0x1d2c3a087131046) (w 0x37c07082b708f2 0x263419f84670ee2 0x1724108857d04c2 0xf7a15bc02d0fda)) (q (w 0x1d1c33d872b1392 0x31e4519847900b6 0x119c06f80e1092a 0x4cc1b644058afa) (w 0x2194384847706e6 0x3142302c6f71006 0x4cc18886db0796 0x1d2c389837306da))) (q (q (w 0x66c0cb8c7908f2 0x22e415e82c10522 0xadc28184050c0a 0x26342e4833f08ce) (w 0x8442be802d04c2 0x101416142b78fda 0xec4212819d0a06 0x172419f8467056e)) (q (w 0x15f40168261131a 0xf5215bc7ed0422 0xf2e2be83d1121a 0x1a440f186dd08f9) (w 0x84107885d0f96 0x356c49183970752 0x62c2ba85770fce 0x84415b87d30e66)))) (q (q (q (w 0xcfc0eb846708e2 0x78e3f6802d0b92 0x219423b84c7177d 0x181c3f387ef0e9e) (w 0x2d2a107c1e308ce 0x1fa4327820f09ee 0x78a107c1d703c6 0x4bc17d42119b4e)) (q (w 0x101630581e2856f 0x42223cc5790389 0x1a2435045c982a2 0xeb43a485bc8c0b) (w 0x2c641068339067a 0xdcc3f7893b18ca 0x1c4c400879506ea 0x14c43b787630ed2))) (q (q (w 0x112c130857d08ce 0x1da431c83748b7b 0x252c39587130f32 0x13e463c83cb0e5e) (w 0x5642de849509fa 0x9842be86370896 0xf2e07080df005a 0x1f2c1e58b0f0fc5)) (q (w 0x34c20287d701ba 0x83c2ea81e303ae 0xb40ac85bc8797 0xce419e86e0880b) (w 0xdcc23a8d31041a 0x1c4c432879506ea 0x25d43b787650ed2 0x13e426b81590a66)))))))))) (q (q (q (q (q (w 0x18dc225840509fa 0xb4130857d03c6 0x101610887d3041e 0x1f4c1e58683182d) (w 0x1f4a1e5c1e30422 0x5760f1821102ba 0xac42ae862b0a95 0x3144b48191022a)) (q (w 0x2c3c30388270b0e 0x5743e5865102ce 0x10143f183cb09ee 0x83c2ea81e303ae) (w 0x4544168732822b 0xb60f1802d041e 0x286208ac17d0539 0x2bf450e415d85a2))) (q (q (w 0x26520ebc2d1071e 0x78e06e8b2d0c02 0xd9a107c4570a99 0x1df453d4211885e) (w 0xf2e3ab87530dfe 0x203a202c7950df5 0x954370442f99e6 0xbdc0a445bd84b6)) (q (w 0x18e60698ba88c57 0x11bc06b88150211 0x1a263fc81088c8b 0x422348c9710a61) (w 0x112c56646dd8fe2 0x1624316470180c6 0x15f4131844f0bca 0x1d3e0a787c88e67)))) (q (q (q (w 0x290a3a9c063129d 0x9cc1c84771812a 0x1fe654785308fe3 0x33bc1b78a0706e5) (w 0x20b604b814a902b 0x10a4057485d8a2e 0x158a43ec0970296 0xf9a456c59f0742)) (q (w 0x7f227ac4ed09ea 0x13c4588423d847a 0x243651c86a69193 0x1b7a491c25b19dd) (w 0xdd249dc3010622 0x1b7a491c36f1246 0x35724a4c305062e 0x7c640a892303e2))) (q (q (w 0x317240ac0691a45 0x171c43a497188de 0x264e64c8bcf0b8f 0x267c4e4c0dd0b91) (w 0x2ea43ee49dd8fba 0x3744ee86a11006 0xd144b849dd933e 0x20045ec8bcf0932)) (q (w 0x27744f4497181ba 0xa84100837493bb 0x208c4c94a078616 0x264e27f80dd1002) (w 0x7a2519c4f11a1d 0xa844ac81770b02 0x28e617e83290642 0x28ce0168a330fbd))))) (q (q (w 0x31740a481270ce9 0xafc27b8833012a 0x1ba4378880312e2 0xca45218a39044e) (w 0x15943e482831466 0x42c027828b037a 0x17c06e8109029a 0x374085805300b2)) (w 0xceb 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,93702598165064096694992915),(2,220453289377796),(13,761165517469425716),(17,92915712581717),(20,31435023095294520595759112),(21,127557577244821),(22,16979255381),(27,13208337187768711176199),(28,140200551760044),(29,549710667148427715454281367700),(33,999905232430629017),(35,999917878961823879),(37,999917878961578119),(40,10330361346455935041543),(71,1842015131635146758),(77,999912927468396679),(78,118761551700173),(83,292768064196722720),(91,8892267488468502978696),(104,38387564200843729392771080),(115,3173083187703512612868),(116,84122774061188),(122,1148549861476073665),(125,12282159236),(126,14429642884),(127,1616848896913981462),(128,999917878962151559),(138,1387137825644027909),(174,9335137974922383720601),(212,6004321182859828938078344638955526),(224,15435964521),(227,130870057112246264401264648),(231,15237906891035434999890),(234,34156250045217882449068076),(235,77380587377135658672062617),(240,70427603671345663134802062),(241,257522661221316976361771155481),(246,574474000815780175537224622216),(248,122113314269304000203890720),(250,192968183365676),(252,38386863053417298511839264),(263,77379554490089513927573649),(264,628940642424331268322118254734),(280,1396146124410445839),(282,169328482099236),(284,128452426897000134244352014),(285,1035927981732978822),(286,105015844151468),(291,8302007711855222661255),(292,11364509430736402841604),(318,106115355779217),(319,132504104681649),(331,1387141674270367780),(346,38388006882171852031696951),(347,120409275465915),(353,2109625640725028670359478737354774),(357,101717107875892),(364,99517144965267),(371,1720444882952626235),(372,117661570228367),(373,314470926228473254314601037868),(376,155039394127890),(377,126941712344346214680379418),(380,119859586490514),(406,864796144500637868),(407,138551351550132),(410,170978085085234),(420,38085775292144261253210151),(421,4648863265240792809516),(422,9445872482560169549984),(424,140200686117036),(428,1720444882952806462),(430,12819292332),(431,17114325164),(432,4686035998007800537143),(435,628940642424331266672850813070),(437,10957658747848140128288),(450,636364051456599911014700556424),(478,139104396050596),(481,68625127698887795788671582521348776018),(485,103669226418631032005124134),(495,224306412503116),(509,11474343244840013709350),(510,77379554490087314971697305),(514,3023159),(517,633893310087629338279251009629),(524,13577312604388730724400),(527,1860056472676393039),(529,132506990731428),(530,4685981958111276752978),(533,131406270963916),(535,7748766872050630666602952947908646),(553,33853465129440271045066768),(570,1531274456680013892),(572,89464680079540369936924708),(573,27808430166961558508535820),(603,12986944727088527310875),(604,186923352809557),(605,4685981958660562739208),(607,154485410668580),(612,3023169),(634,139103053717710),(650,9445881516150522241214),(654,17114587340),(663,12986944728738600452113),(670,10201079841),(681,1022660578643487147122712264754),(712,4132561606655657492524),(734,1842034374364053553),(735,9445881516150925017278),(738,1153061708514320574),(739,63477573957288180182837350397078986774),(740,153935990169622),(744,1144046262788145329),(747,4686036006804564664405),(770,1265541735216627734),(786,4612235516961259929653),(789,8191210156572640805006),(796,11437661439067005837365),(797,15570862117),(802,423386195876323347),(821,213856219611140),(822,3481897),(823,216055242866692),(824,218254266122244),(825,563000536660934709),(826,381158292472611526841580800185138047000601),(827,222652312633348),(828,3318039),(829,224851335888900),(830,3514711),(831,1878069770264739893),(832,4685909894469455093830),(833,3800452665381587591190),(834,1391681010508931132),(835,11843318661460032880688),(836,3468379737510031597590),(840,279807698175895012607363776544),(841,3481873),(842,3547409),(843,213858904293420),(844,216057927548972),(845,1992356458997280194564),(846,4575283472122610548780),(847,3514653),(850,3449113),(852,3514649),(853,3547417),(856,3318043),(858,2629917),(860,999920078253695163),(861,3547421),(863,3252517),(865,139103322218702),(867,3252519),(871,3449129),(872,1337586683192983560),(874,3547433),(875,213861052039244),(876,216060075294796),(877,217707194990636),(878,194065949990934),(879,222105241501740),(880,224854020571180),(881,222657145061452),(882,167679415926828),(885,37781330218940160975093792),(886,3579091739244308406280),(889,3547445),(890,2548009),(892,3449143),(895,3547447),(896,4169401061502011834393),(897,11843278096073809510408),(899,11363464594522871504902),(905,3547457),(906,26374619235),(908,3252549),(909,3318085),(911,3252551),(912,3318087),(916,3023177),(917,3481929),(918,2941257),(920,1445724206037172277),(921,111230621277043282950823953),(922,217709342736460),(923,100615582834820),(924,115759333124481663594061846),(925,689131017068421252),(926,140202833862860),(927,1720444884026400827),(929,13221855373),(930,563000536660975669),(932,201764276387884),(934,314474552673922235021151223861),(935,9663946777),(936,14020088513050473570349),(937,194066554028057),(938,9445818439364976771232),(941,191870819483724),(943,1044951674132013220),(944,14648255077280829849604),(949,29319845686888028388589600),(950,77380144799411771899838671),(952,1139516821281579151),(953,19647258416744840498020384),(954,9445872482560236773521),(955,3383655),(957,3449191),(958,3481959),(960,77379554463060768196919446),(961,34155954870293305429254226),(962,4685909893919564873760),(965,1153061708514443439),(966,4132561614353581309996),(970,3481969),(971,9335065917328413089937),(973,1139534415213011077),(974,15237573608719084118071),(975,12987016787981905698841),(976,3136320334185749331972),(977,12101573076292473487368),(978,1139534415280119956),(979,436895898468384793),(980,3394583752916427022344),(982,154485410668594),(983,436895897662726152),(988,59485062437019034444321240645766553604),(989,855784545856987271),(995,83572547723273),(998,534845713204365852970920181800),(1005,141295700901952),(1010,131956831232041),(1015,1540287703718486098),(1016,77380144655278989490118816),(1017,15975348768584749072392),(1018,1720444885033271358),(1019,1540282755446382614),(1020,7748752081750438496607742378762272),(1021,28412966809682178847457288),(1022,169328817659957),(1023,869298094323474580),(1024,3383639),(1025,3383607),(1026,18740379517029239962648584),(1027,3416445),(1028,3121505),(1029,51510160846302822969162764022959882244),(1030,1261055728110796825),(1031,14093884496544566927422),(1032,140754468872412),(1033,2810137),(1034,7305671852795540676743),(1035,13023973324872827199510),(1036,38388006882169101775986713),(1037,689126068594417713),(1038,1540282755446104086),(1039,1396149973036736534),(1040,186923151450197),(1041,3383679),(1042,84122774159492),(1043,10268893316),(1044,3121521),(1045,314474553079800153585719410768),(1046,8191286718314249896081),(1047,169330361245749),(1048,8302007711854148894856),(1049,12953575596),(1050,7969862735735947444360),(1051,623994323909180582197724250245),(1052,3416349),(1053,2892061),(1054,1148557007965921468),(1055,990910679572979865),(1056,463921344993206294),(1057,15100813376),(1058,10805313600),(1059,2531613),(1060,27807507699143586621947916),(1061,27807249431213007027044364),(1062,154484940881956),(1063,192970331111500),(1064,106115288473640),(1065,101715093749800),(1066,1148557007965921461),(1067,29319919527919614859411478),(1068,38387896273767753061204000),(1069,314473646385412920766806753312),(1070,8301967182756507205777),(1071,3449141),(1072,9663881225),(1073,19647332212727234408218646),(1074,3416405),(1075,3579091739247865643088),(1076,29319919527919614859722784),(1077,3514721),(1078,1445708812874547232),(1079,29319919473864323226796064),(1080,2629941),(1081,3449173),(1082,115465033918161135642271766),(1083,1153060607593291957),(1084,77380587377136757714043040),(1085,101715093651496),(1086,62568921720526574835605640),(1087,7969822202790015082632),(1088,1148550411231920273),(1089,68010194893611054185111712),(1090,38385793097219529056239648),(1091,106115355779241),(1092,132506990731460),(1093,13614192579538177277990),(1094,84122639433780),(1095,111229919670200760267186217),(1096,1855545175393943584),(1097,3320765255823988736044),(1098,9445881489759491457177),(1099,140754468700221),(1100,38387195238940657437827113),(1101,9445881489759290073248),(1102,29319919473864323361013792),(1103,103064763508823717417771046),(1104,3416373),(1105,101716168220726),(1106,9445872508950931939516),(1107,29319919505397767626555414),(1108,140754468700365),(1109,3136315825087020679204),(1110,139102516781220),(1111,819724955532304406),(1112,139103791587497),(1113,3579082728199984545824),(1114,3514709),(1115,1013428677844189334),(1116,1396163717401862163),(1117,77380587521269540660576461),(1118,7748194942240954539450896461865004),(1119,1787959290313760772),(1120,1148557008301629628),(1121,9445881507353825247385),(1122,9445746396066468855963),(1123,72846562326919316090921136),(1124,139104395993301),(1125,115465033918152339079282710),(1126,31435871731117794429165575),(1127,31435023104301719850500104),(1128,3121461),(1129,4612235508163488948274),(1130,563017030140600370),(1131,1391681012522254396),(1132,1711437685778554933),(1133,176475643224114),(1134,15570600045),(1135,118761551200389),(1136,314474552304843223513463930918),(1137,15570968781),(1138,139102718173389),(1139,11437553318590417354790),(1140,1855518784765788192),(1141,38385793119740276106379296),(1142,3121473),(1143,563017030140698686),(1144,2531625),(1145,1589840494832894014),(1146,9371954918370892693659),(1147,628941247698974383220416757902),(1148,169330361204789),(1149,33854018585810625662386222),(1150,3449175),(1151,38388006850642805812371511),(1152,314473646385412919117069566022),(1153,3449161),(1154,31435650401719606072344584),(1155,31435650392705809076453384),(1156,31435650401713008331194376),(1157,38387896201690914952200230),(1158,1265568675265036296),(1159,1837530776884428881),(1160,3320792278522472734724),(1161,1135039063063625924),(1162,139100905971886),(1163,1878069772278267964),(1164,1589839396126556220),(1165,37783433305410893599178784),(1166,1878069772278399036),(1167,12618144956902162448454),(1168,2793801),(1169,122113314269304000203948064),(1170,1396149973036736550),(1171,38387896215219308503482400),(1172,106115557138606),(1173,11437553318590417379366),(1174,186923486978130),(1175,1711437685778513980),(1176,37782916796576829731733536),(1177,29319919527907518889558048),(1178,1540331684183597138),(1179,4612235516961729716306),(1180,9445602257235134111805),(1181,222105711386670),(1182,19647332235247982129479712),(1183,2398355985748044693536),(1184,1585329197751697440),(1185,37783433305411993916112928),(1186,37783433354935644885319712),(1187,37783433354935644281241632),(1188,222105442885678),(1189,3514697),(1190,31435023104310517017395208),(1191,194065949990920),(1192,38385793119740276307705888),(1193,1585329197751713809),(1194,9445746394417134698656),(1195,8560027909267785482325),(1196,1040433780048076967),(1197,63474551769304308966083993069517905969),(1198,12101573072442370629640),(1199,12101573072442370629657),(1200,68725181423666),(1201,11806425149670160670752),(1202,886458763938104537795170590758),(1203,12101532525202183102489),(1204,101167217672325),(1205,1445724207111176252),(1206,1711436584052219964),(1207,15385147558010427047996),(1209,2576145826757475129045494648143920),(1210,279807093712985204193264795680),(1211,2531609),(1212,1481731011212910628),(1213,101167217877140),(1214,2695449),(1215,4169401048309482987545),(1216,8191178622027588354190),(1217,229254349103172),(1218,139102986404013),(1219,1265547233580154912),(1220,3579082725447983898632),(1221,139103791587492),(1222,4685981958660562739248),(1223,2793753),(1224,684594977820909623),(1225,1022608598670229528097451335705),(1226,26297162157928486757777430),(1227,3394583760613008416790),(1228,292766964349476889),(1229,37783101318059662709833774),(1230,2398355985746635202568),(1231,1892406),(1232,2398355979149565435926),(1233,1585320401457348685),(1234,153933775577093),(1235,1855536379099578400),(1236,127557644353669),(1237,1540278906014556182),(1238,1445673074249875464),(1239,38388006873149807557795872),(1240,1927609366165815349),(1241,120960574455941),(1242,990910679572709509),(1243,999903581619470359),(1244,34155733495849772264980502),(1245,572010484829167686),(1246,62870046267194771252543621),(1247,594278926303732231058777817224),(1248,77380144848943670346776751),(1249,33854018585804027250196524),(1250,4685765761687045447728),(1251,11806208974137992675345),(1252,1261055728782073881),(1253,11806425149670294937632),(1254,4686035991410395086913),(1255,1441220604597764121),(1256,563000536660934707),(1257,563017029469773877),(1258,163279624413192),(1259,4169180355983011217433),(1260,10920940892388331929625),(1261,10920981424784978264089),(1262,1040437072877756441),(1263,124825649627337670324174870),(1264,77378373754333815486283921),(1265,186925366042709),(1266,1139534415280120004),(1267,77380661164111953577377937),(1268,1892478),(1269,12101573076290661130248),(1270,1071984267951915110),(1271,572025877857714236),(1272,169329153204277),(1273,14093884496544566927454),(1274,186925366026322),(1275,9335065917328211648672),(1276,114857435503259685726421052),(1277,423388948346871830),(1278,38387490413869084560539692),(1279,4169256928720676110353),(1280,38387564200843730735120406),(1281,15237479035876493942822),(1282,77378373754333815083688096),(1283,11807303351597028188192),(1284,9408924951217289207968),(1285,7748766872050630666602952947974206),(1286,1711436586065502268),(1287,77380144799408473029337248),(1288,1049457474728665236),(1289,7969822190145161576581),(1290,1153027619828441233),(1291,1153027620096901265),(1292,9335137974922451017888),(1293,108211478896886720403791879),(1294,106115691372716),(1295,11006746693),(1296,140754468872380),(1297,855771900198109279),(1298,968391031027835033),(1299,309521886228293921513503588400),(1300,12101573076290526978065),(1301,130303671771268),(1302,12101532530699741241361),(1303,13208364209916567281702),(1304,38387564200843728251920392),(1306,12101573072442370629639),(1307,111225861386506744800010288),(1309,8191183131675536392342),(1311,572025877991956540),(1312,9445746381770670342316),(1313,139101174472878),(1314,138551150149807),(1315,11363464594523139973161),(1316,972894627433619589),(1317,7969952807728964640901),(1318,869295895434543254),(1319,1720444885033402430),(1320,77380144655275690485457056),(1321,118207835963539),(1322,106115355779088),(1323,1396149973036507155),(1324,1761334),(1325,1585336894333083680),(1326,12987079838376621940768),(1327,869298094457921700),(1328,846844681832268996679970267158),(1329,1153027620096778393),(1330,108202698242201285109932073),(1331,1153060607123636412),(1332,14967038156),(1333,14094708658021262041135),(1334,11437229051169969717255),(1335,972895730905170070),(1336,1711436584052072507),(1337,208915598639163),(1338,1720444884831576111),(1339,33852284393686771224117264),(1342,940931148534558564588571697184),(1343,1783478784793124940),(1344,1261030437799796741),(1345,108210298305266000844955695),(1347,1139516820879220900),(1348,1720444882952609847),(1349,7748194933777994114737284432904236),(1350,12101532530699875459097),(1352,11806488233050628382752),(1353,12101532540046328512520),(1354,108312969494662),(1355,153934379614233),(1356,31433842382078812268707848),(1357,31433842382078812738494472),(1358,972895727079120967),(1359,1720444884026376251),(1360,1153060609002537133),(1361,4686022496006085263447),(1362,8892262985418631422092),(1363,1148557009375428796),(1364,1819489987478298665),(1365,257511175503540295367743766536),(1366,1724914395572043808),(1367,10921224649951181832200),(1368,272378244514514778272236494870),(1369,257506036793998641153001570312),(1370,972895730703843460),(1371,1139534413736378537),(1372,1860056473280430142),(1373,89464348038150891455676424),(1374,9445818439365111021713),(1375,38388006895683750760775712),(1376,2941239),(1377,1824027674583752780),(1378,1783495277937418316),(1379,12987070831177568526368),(1380,1585335794821480513),(1381,1265564827913945120),(1382,3579091732647238639624),(1383,19647332235249081641074710),(1384,117110136283270),(1385,4612194975767178092576),(1386,194069977014340),(1387,2109625634075198725154377962881032),(1388,111527465611576749402406934),(1389,3579091739247865643040),(1390,1720444885033402462),(1391,1153060609002741965),(1392,7674638264415596716172),(1393,6493974569610130817159),(1394,11437445226701466550279),(1395,51509674068472335329081600336944316420),(1396,13208337187768711651407),(1397,7674638256168252850309),(1398,119860794867909),(1399,14020088513050138124341),(1400,1585329197751713884),(1401,1585320401456857105),(1402,62871669684270893737582734),(1403,828762947890700311),(1404,66800826099900788803485832),(1405,1540298698834763798),(1407,1153060607593250989),(1408,65288783476248604302254213),(1409,111225344855152483302244369),(1410,115464222261428487545389103),(1411,972878684850626695),(1412,1612350795918622799),(1413,14093884491596093440062),(1414,279807698175895011507852148768),(1416,139104395993308),(1417,7969822190145161560199),(1418,309514329740872988338164072470),(1419,9408924951217289167001),(1421,1261055728110870553),(1423,132506721886381),(1424,117110337872005),(1425,1540287703718486038),(1426,6004063715513162776193889242218504),(1427,14093884491595489370191),(1428,1842020078028251140),(1429,846779399948766841137961050116),(1431,38387564200843728251985937),(1433,1855540226450571272),(1435,29319919527921814218211350),(1436,4612122917624860639254),(1437,114859759342597481028755488),(1438,12617964804669589348377),(1439,120960776315013),(1440,1585320401323032601),(1441,1261061226339966998),(1442,186923486978116),(1443,103670074941846170930438166),(1444,187470759501874),(1446,15101321420),(1448,1013430876733087897),(1449,8302034753247350751377),(1451,76473450434700800018350225),(1452,9408924968811622957209),(1454,7969862735735947444372),(1455,7969862727489610236052),(1457,1153061708313141438),(1458,140204712665261),(1459,1787953244006555652),(1461,77379554490087314904318097),(1462,3210102802479961022486),(1464,3394471154680613568538),(1465,226503422287922),(1467,7674777876553801015432),(1468,118761551667348),(1469,1387141674135789573),(1470,8302007727800557535380),(1471,9445881507353825247377),(1472,68010047175517984041123975),(1473,1261025489527685137),(1474,13245334237813953413158),(1475,115457101809195093984813111),(1476,999887088273317903),(1477,7121289990348714901657),(1478,169333179719730),(1479,986407079945396372),(1480,76472860125378542650794137),(1481,6789163015433339699335),(1482,169333179736117),(1483,9445881507354093682848),(1484,140754468872285),(1486,138554573168781),(1487,123709823869082),(1489,1148541614803345562),(1490,1153061706366836926),(1491,11437553318590417354774),(1492,11437553318590417379350),(1493,93696436884977388666396697),(1494,13577312605488242237457),(1495,1135039063399170237),(1496,2695489),(1497,111225344864159681416273961),(1498,15680241429891399680048),(1499,38387453493361538668937248),(1500,9445818463007429746864),(1501,1441205211435089980),(1502,990910129817165977),(1503,140204713058524),(1504,1148557009039925468),(1505,1148557009039925461),(1506,8302007711854148894868),(1507,1153060609002791125),(1508,104466222637203),(1510,572025877991956533),(1511,15237433991081509568534),(1512,8781695141206916644998),(1513,38386715538020300621275180),(1515,7261830578286269596025549368918039),(1517,1153060607593275566),(1518,12138466567739165966416),(1519,1585320401322909713),(1521,14020088513049064284205),(1523,112713096601764),(1524,51509349549918676902354817181729046532),(1525,131957436235919),(1526,4612235510914549817376),(1527,103374521194786397276774422),(1529,72846082459332233862955144),(1531,9335065929424987136153),(1532,139103791653037),(1534,77379554359468630516039833),(1536,1585335794821365792),(1537,1531292599292977237),(1538,77380144799410672119316625),(1539,106115422920873),(1540,153933305749512),(1541,140204713058492),(1542,102814404739219),(1543,9445746396616225054880),(1544,572010484829167641),(1545,563003285440004149),(1546,65289115463598735545761925),(1547,2089062),(1548,1139534415213011092),(1549,12101532534548031938567),(1551,68725315903541),(1552,959367887847760019),(1553,1540287703248216083),(1556,3800443658184346230809),(1558,13208364209916567371863),(1560,12617996332616565071891),(1561,116560313360519),(1562,4649011904371877331020),(1563,1540287703248683030),(1565,7424129475846127265390361259204661),(1566,732948758678933967724783665156),(1567,1747425245675167748),(1568,65289927187903518518485139),(1569,68009936535594184767340680),(1570,959372835650085017),(1571,9664471073),(1572,91819019935876),(1573,1139534415213011140),(1574,7464233777429770646554098381996108),(1575,1720444884026613847),(1576,38386900045993434027507756),(1577,169328817692725),(1578,123709689569425),(1579,140754468700333),(1580,1585320401457225760),(1581,119311306506264),(1585,17531416839961858464342022),(1586,13577312605488242499632),(1588,122113313990051685577596960),(1589,1022632168259496368033604354070),(1590,9445872508951737270448),(1591,8191327264457878585478),(1593,1783478785128718412),(1594,100617461899397),(1595,8744770122914773704864),(1596,3320796782121629925382),(1597,990909029164687493),(1598,11437373172956055117849),(1599,309512213530320780490243948588),(1601,959370087072440473),(1603,11437445230550093045801),(1604,14093884498193834369086),(1605,238045945315336),(1606,68725181440053),(1608,68009936535594184767242373),(1609,12101532543345400348740),(1610,11400556238304780255240),(1611,77379554481080115716956305),(1614,12617996332616565317651),(1615,65289853400915678338400403),(1616,9335137992517053178016),(1617,314473646016451012195346997273),(1618,7932928701997742456968),(1619,1842007985816510510),(1620,6287861431433450082987026082316294),(1621,15237582618667923464254),(1622,11843381709105365966910),(1624,563003285440045109),(1625,11806353092076257017881),(1627,999917878962077849),(1628,10920940892388331913241),(1629,12987079847173117673559),(1630,1387177409069375541),(1631,1950127362490687541),(1632,1860043276791988246),(1633,84931097580054907558871062),(1634,2398346971950310694920),(1636,2576123542324171682469133957726216),(1637,4169401060401896169480),(1638,126457663250575),(1639,17531453733450004876681220),(1640,169337474687026),(1641,1387177408666705956),(1642,1396149973305188390),(1643,14093884496543895789647),(1644,37782252628212985899728942),(1645,12101532530699741241369),(1646,143617668984422448746939432964),(1647,11806425149670295044137),(1648,1711436585125765173),(1649,7707625167041774001019491640000556),(1650,14610393325660497461292),(1651,14093884498193834369118),(1652,9445602261634725052576),(1653,1441256888481579040),(1654,9408911458013143376062),(1655,1819524072808636460),(1656,111225344855152483302383633),(1657,13208422760010325221414),(1658,124826276857169123925016614),(1659,124825428261900238379737129),(1660,14020088496555651866684),(1661,14647106637931078631428),(1662,116561924366473),(1663,111225344837124888237309997),(1664,115465033918169381509677135),(1665,89464347790445215033270289),(1666,1261030437330010119),(1667,14093884496544365289527),(1669,314470925970277389025893597192),(1670,111225344855152482161532945),(1671,1139534415548391612),(1672,1819484489450373164),(1674,633901772974109457307475026080),(1675,139101174489277),(1677,123324527485173324740878398),(1678,89464532510089730620424200),(1680,9445602261634725044377),(1682,65289115526649130328965268),(1683,1783487578738401321),(1684,1783494178157273166),(1685,14020088496555383365692),(1686,1711436585126035507),(1687,7121289988698641997972),(1689,169328347815977),(1690,12617964804669589348371),(1691,235851754414162),(1692,108202919607636518030991401),(1693,33852284393686771224059920),(1694,1585320401323032593),(1695,7121298999747529670705),(1696,855785096552431751),(1697,89464348038147043567673380),(1698,1819489987813892140),(1699,237713202851774116047855476780),(1701,37782363340203724858834988),(1702,1148524020670898357),(1703,7121294493398921978023),(1704,111225344864159681416372293),(1705,106115020234921),(1708,114859316620739711664037924),(1710,1819489987679658030),(1712,77380661375799826956157078),(1714,1153061707239112815),(1715,103366375415977),(1718,1499238),(1719,12101573072442370629649),(1720,12101532533448654258181),(1721,855787294971756698),(1722,761192459464155268),(1723,15680241429891131383856),(1725,77379554359466431492751529),(1727,129669839200694831606341654),(1729,14093884496544566591535),(1730,7748766872050630666602952948113470),(1731,51513832133277716221764667665513857030),(1732,16911933493),(1733,6287858957367055425590093871939606),(1734,111225861386506744799559727),(1736,12101532537847171039300),(1737,8302007711856162185364),(1738,1499262),(1739,421971072087625417400454733424663906689046),(1740,169876224393224),(1742,1085491219885859020),(1746,77380144799410672119685280),(1747,2089014),(1749,154485410684981),(1750,27808503967456348474703897),(1752,1328615222764298316),(1753,11364257326464519020594)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2612791,get4 s2612791 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2612791 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a8c4508cd10c61 0x1f7c278828b0cea 0x42233ac02d0cbe 0x28ce06e897182a6) (w 0x264a51cc6750fc6 0x1f8c51c86a10b02 0x267c4ee89e90cea 0x1aa458d46758faa)) (q (w 0x27a24eec7d30dfa 0x1f7406e89dd1752 0x1cca51cc675133e 0x1fa408586a70f2a) (w 0xc8452a827f00ba 0xcdc42286310726 0xda406e89dd18fa 0x13c432f85250fa6))) (q (q (w 0x361a02ec02d0fbe 0x13fc1a1849908de 0x27a414582bf0336 0x2284401880118fa) (w 0x25c406e86a30d42 0x1f4c16f805d0fc6 0x267c33a80dd0566 0x1763e587d51472)) (q (w 0xf9a33ac16b16ad 0x36c02847338742 0x25c60bc8be880a3 0x336a4d3c4ff134d) (w 0xa2c4b849dd8afa 0x28e6565810c92e3 0x8601380210155 0x140c51ec46d0931)))) (q (q (q (w 0x178c2c78ce494f3 0x1cd469384470bca 0x29ee2378c9c8b1f 0x31642988a5b14fd) (w 0xd140cb892494ff 0x2a3e26d8892950b 0x21be225826110dd 0x2b2e27884ad090d)) (q (w 0x2aa57eca430c61 0x1ff43eb4b0f8122 0x31540938b9e9633 0x244057861b05e6) (w 0x96c36287c90d32 0x8a40d3824f04ca 0x200c385892b06da 0x2c6437488a110be))) (q (q (w 0x1fa40de84f10aca 0x1f5c19f828b0062 0x45c006830d0fda 0x17406080c70232) (w 0x17208bc36905ba 0x1c46ba42f39596 0x183c08b82f28d33 0x1f4c13089c4822f)) (q (w 0x1f5c006830d1702 0x30406387ed0fd2 0x183c08b8bc5095a 0x2a208bc05d095a) (w 0x2745a642f38126 0x5cc32f8b910aa2 0x17425684f10fba 0x209208bc7d5022e))))) (q (q (q (q (w 0x1e94412c0c1018e 0x45e08b805d095a 0x154a495c0e114d9 0x2a7c15e86430926) (w 0x32a433b83430c36 0x124e145892b1046 0x1f8a16dc2db1725 0x116c1f34117822e)) (q (w 0x13c42a88c0f178e 0x59c2a9c65b095a 0x45e02e81171257 0x1f8a0aec16502b9) (w 0x23c41504117822e 0x29b6091804f039a 0x45e01681170fbd 0x22a2276c4ed0909))) (q (q (w 0x22a6290851d09ea 0x4220bfc01702fd 0x1eb40844b1d9b56 0x1eb614580dd02a6) (w 0x2284596c80117dd 0x2cc608486a30d42 0x52a59ac5ff092d 0x23d643e814311ea)) (q (w 0x167c1f34b4b812a 0x2436486810e969f 0xfea25fc4bf021d 0xfee4ca82bf0bfe) (w 0x154a0f1c1e30c06 0x9fc4e0499582e6 0x1ffa4e0c3211486 0x14843c547ff8192)))) (q (q (q (w 0x2d5e1ad85c496ab 0x78a5adc14f1705 0x6741d881e381ba 0x3403382f296c3) (w 0x12b40b98c0e85e7 0x277c19b8d6496d3 0x2dd605c80cc96df 0xbca19ac33518f9)) (q (w 0x290c3a180c104e2 0x18c462b8487167e 0x27423283e709da 0x12b40b98b690aa2) (w 0x213458d44ed89e2 0x279639989e4909b 0x1f943e885770f9d 0x20041d58a608f9f))) (q (q (w 0x65435085731006 0x1f4606e8805021a 0x290a3f2c57b16c1 0x2d5401c4a6184e6) (w 0x111436c40398b8a 0x7dc13a8af496c3 0x2e0649d8c6883ef 0x11145c1c4db0a65)) (q (w 0x2e4e12883729723 0x2bd25c0cb81067a 0xd045c94b9b812e 0x2b410f8af49727) (w 0x9d613a81fc973f 0x29325d0c2d11a41 0x17ec1e14a4d81e2 0x17ec21243c393e6)))))) (q (q (q (q (q (w 0x67467a44259546 0xdbc12d8d449547 0x11245c14ba986ea 0x2e0e033811c8893) (w 0x1fe202bc0571651 0x7da3fcc8231002 0x95c1ba41f7812a 0x8dc2dc4bc58622)) (q (w 0x9645e9463f8c7e 0x16240bb85629797 0x28b42f281cd072e 0x1c5a516c26300c2) (w 0x133448747178cd6 0x272a5eac5310a5a 0x272e5d4893b067a 0x37c67d4bd98dc6))) (q (q (w 0x2f9649d8ba897c3 0xf5c1e88015073d 0x2fa438c8c7297d3 0x19bc2378d3497df) (w 0xf5c00a80650d16 0x1961d88a1b07a2 0x15a2224c44917b1 0xf0a248c5ff0922)) (q (w 0xec44b343c39046 0x259e27b84248d17 0x1c725f8c16b0a99 0x2a04086839f1652) (w 0x11bc618471d82a2 0x36c1dc89de97eb 0x277c15c856e8773 0x208c6c24bfb8eee)))) (q (q (q (w 0xf525ffc5a90eee 0x1d74337839b00b2 0x11b42108509186a 0x286c59e89df093a) (w 0x308c1d8877701ba 0x269433745099002 0x98c681475d8d8a 0x26964d286769437)) (q (w 0xe9c2b14c1d8dbe 0x1cc0f64c258322 0x343c04e84650642 0x19743ee41ed8aa2) (w 0x30ae39283d4984f 0x180c2488ac10579 0x30be3888bd88923 0x3746518b4715f5))) (q (q (w 0xcfc4cf4b4789fe 0x1dc455e4c318fda 0x12123b8c3550296 0x23e423b4c398e66) (w 0x137418d894298bb 0x3372630c15318bf 0x31a615d8c67832e 0x1edc32085d915dd)) (q (w 0x271437486f31046 0x1766309828b0536 0x1bfc37989710531 0x13a42a44aef8516) (w 0x15f46324c718a1e 0x2ba420b8b3498cb 0x2ba60b08530882f 0x1d54520831f04fd))))) (q (q (q (q (w 0x22d46bf4a5194a2 0x2d244fa4b358d52 0x5f41ce88aa9693 0x28161208a049157) (w 0xf8c1f28b1108c9 0x13ac2a5816b0a8e 0x167419486349903 0x25413e88788b3b)) (q (w 0x321630887e090f3 0x28c2647c02d0fbd 0xe4c3e487e9049e 0x18c50e87971432) (w 0x1e5e32f87e70fda 0x21e44dbc9b71a15 0x13dc2a6843b08ca 0x18c2bd87e9084a))) (q (q (w 0xddc3f387ed1022 0x182c1f183e50f2e 0x18c4194832102da 0x13ac43b810500ba) (w 0x1f4a3cbcc850cbe 0x1e5c43cc65f069a 0x2654276479782da 0x13b632f87cb0fbe)) (q (w 0x1e5e642802d0f2e 0xc9c0c78a1d071d 0x26da4caca870592 0x13dc2a6843b085a) (w 0x1fa43f6842500c6 0x182c27687cf0fce 0x18b41948b4f143a 0x13c443c88110c62)))) (q (q (q (w 0x1e5c4ca805d191e 0x32140b6865f069a 0x13b601687e0869b 0x290a1a6c611069a) (w 0x5cc32f81d71742 0x109c1f341d7869a 0x197c2a78cb7069b 0x12ac27984eb02e6)) (q (w 0x1e5c28883e68f2f 0x152a3cbc4eb09e6 0x12ac0b987970a26 0x14445b547978cbe) (w 0x21e62858c808f9f 0x1aac087801508f9 0x26563b288650ede 0x2ba4dbc5771925))) (q (q (w 0xc845e44a1982ea 0x1ccc27784849463 0x291e18c8a46950f 0x26a217cc8c505f1) (w 0x543d048c58322 0x43c23e84770066 0x113c5164b4f8212 0x1b843c3859296d7)) (q (w 0x1e1e27f84248b27 0x47255ccab90e11 0xdac0e64ba180ee 0x266a1b5c25f00c2) (w 0x137453986230c2a 0x323e187836c9793 0x222e2bc888b18c9 0x31fa4dcc3b11371))))))) (q (q (q (q (q (q (w 0x56c4e34c7f8632 0x11b428187ee9927 0xcd614583349933 0x2284400882f186d) (w 0x326e2e486a30d42 0x32762718467132d 0x328e16a8d5303c9 0x3642657c5950845)) (q (w 0x213c2834cb587e6 0x32de2ca8562909f 0x331e0d183b50add 0x2bca668c46b08ed) (w 0x112c6004af382ae 0x33764cd85da9803 0x277a672c4270789 0x208c2d48c8915ee))) (q (q (w 0x33d65618cee95ef 0x14a2133c6e504cd 0xd0c54f46e595aa 0x2b561a2899a953f) (w 0x152a67dc16d12a9 0x13a42a54d0387fe 0x9940ad83749a13 0x19640b68b969a27)) (q (w 0x12ac07988b6972f 0x2a8e2bc8aa2916f 0x121268cc0630215 0x13542944d1f894e) (w 0x30b62d48c2c9a43 0x348e28b81670135 0x1fa2698c5fb0935 0x24844db4d358afa)))) (q (q (q (w 0x32026a4c46708e6 0x118464b4c818ca2 0x274414f4c978cc2 0x5844e346858d0a) (w 0x22844038d58938f 0x354e2fc862293a3 0x29ea5a4c31b1691 0x224a001c0031b62)) (q (w 0x26945f24d5589ca 0x1b440e64be581aa 0x111426c85328da3 0x28e60318a389aaf) (w 0x21326acc1531311 0x10b4054484d8516 0x27443b2442d8162 0x11e6130847893a3))) (q (q (w 0x271a49ec30f1279 0xfea436c44d10da 0x323a6adc19d0762 0x34c430f4c8f84c2) (w 0x13f421e88a69abf 0x68c302810c9ac7 0x20cc69f460580a6 0x10c421a84a49acb)) (q (w 0x2aee0318aba8863 0xa826b4c4ef1b49 0x13a42454d6b8636 0xc742c686269af3) (w 0x35fe1f5839e9afb 0x360618a815506e9 0x18926c2c51b0e65 0x2eba312c5fd0c06))))) (q (q (q (q (w 0xa2c49f4d87864e 0x364618a8d8f867e 0x157a6cdc51318dd 0x1d0e0458743081e) (w 0x2df255fc4ff157d 0x169c5b14b7d8742 0x25ae4b58d809b3f 0x1772602c1711809)) (q (w 0x1c0664da18992 0x1bfc3bd8964800f 0x25961328b2e819b 0x15ba6d1c0b90915) (w 0x1cb62bd895f0e5a 0x14a24fdc4ff13f5 0x319a48cc4d51232 0x1d4c4a04da58522))) (q (q (w 0x72415c86428ea7 0x361628f8d849b53 0x19043e280cd0f7d 0x1ce639c87f4819b) (w 0x36be2be82590bc9 0x36c64f1898f1635 0x208658d898f1041 0x263e1398a431441)) (q (w 0x36d639985971111 0x19c236ec6dd0a65 0x2fa26dbc05900a6 0x208c5054db98e32) (w 0x14ba505c5a90eee 0xdc572452f88a2 0x263e32e898e806f 0x9c40b48095173d)))) (q (q (q (w 0x350a6ddca4315cb 0x13ec5e94d4382ee 0x18fe31f86429b7b 0xeea6dfc067161d) (w 0xd61e883d9006a 0x3706280843d0a51 0x11ca10fc21f0115 0x31c5244dc398f2)) (q (w 0x294e0958a529493 0xb9c4498313068d 0x184c3218add046e 0x35a21a3c6e30e0a) (w 0x2c00346438cc2 0x1c165628a7e800f 0x35fe1eb8d7f07a9 0x16fa6e2c0910159))) (q (q (w 0x193c56f45bf8cae 0x100c206854895bf 0x317e3098c5e881b 0x1bcc6e3c8f91259) (w 0x37263b288650ede 0xdca6e5cc5b090d 0x16044584dcd867e 0x9c20483a89163)) (q (w 0x33bc1fc86e2804f 0x190431086230a0a 0x208c3db8c4f15ba 0xea630986e90de6) (w 0x2e400e803d0019 0x374607988349b9f 0x1fe220ac415082d 0x84c11e441789fe)))))) (q (q (q (q (q (w 0x8dc3a4421385ea 0x313c3fa863f05ce 0x2fb211ec6130a06 0x17fc5eb42e782b2) (w 0x1ddc400849d092e 0xe8c04284108c7f 0x157411082b08e93 0x26a400647f9831e)) (q (w 0x2f5c0c8800c97af 0x18c4d6896297af 0x63c19582b0935b 0x2f9e0c78be697db) (w 0x2874494818f14bd 0x374e0138562989f 0x1f4a6eac7330ab5 0x25843f54d359a6a))) (q (q (w 0x1f7a4b0c7df0faa 0x31c0064dd789da 0x97c6c04dd98182 0x8ac1f788929bb7) (w 0x29c41ba836f0c4e 0x5d43e7422b9676 0xc9c32f8d148f9f 0xf8c2914b3b82da)) (q (w 0x144338452387c2 0x3bc5c140519502 0x1fd411b8adc81df 0x13a427783e69503) (w 0xdb4476892e9707 0x2d5a476c33f062a 0x14346404b578cae 0x21760b5885c8a1b)))) (q (q (q (w 0x2a8216dc16505b5 0xd3c5184c818c9e 0xd4e1a98c4e869f 0x2bf2518c65d1441) (w 0x15ec3454afd8cba 0x30b62bb8c2c8d17 0x2ffa4e0c65d1381 0x19845284bff8aee)) (q (w 0x313e1d68d6294a3 0x342a55dc57b1575 0x15ec6ad4d0b8aee 0x25ae18a896a9a2b) (w 0x21b2302c0d90c09 0x15f42c7486d82c2 0x11260ac84488b1f 0x2d22516c57d1459))) (q (q (w 0x115421c46258c4a 0x30560628c149ab7 0x54419f8aad1a0d 0x126420d8d46955b) (w 0x200c4008b3d18fa 0x340c4aa4b3d81ba 0x1046cd4d038a26 0x22dc25581670246)) (q (w 0x12e44274d6381e6 0x8bc11b856e8973 0x34262878d08845f 0xffe2a583ff0a9d) (w 0x124619f84911561 0x3326cdca0b0e11 0x377e0ce8ddd8b52 0x1bd64ed86f50581))))) (q (q (q (q (w 0x119c61b88131a31 0x1c5e38b8d7e9027 0x79a51bc579146d 0xb540c58c07110e) (w 0x1aac3b784169aff 0x5f433d44178d42 0x15cc022824c9bc3 0x2d42022c57f036e)) (q (w 0x11ac63c41b789d2 0x378e23e847708d2 0x12ac09185130095 0x1bb603186ec9bcb) (w 0x15e0848057021d 0x36026f3c4ff1501 0xeb45494d8184ca 0x206627f88189527))) (q (q (w 0xc0e1818291159d 0x200c40089ab0579 0x37a61d1848c9357 0x23b213ac28104e9) (w 0x138c4d748ed89c6 0x1dbc3558b429bd7 0x13743b54ded9282 0x29923b5c159062a)) (q (w 0x3454300860301fe 0x11d626a847481ff 0x245e3b285fb122d 0x370a6f7c33f1775) (w 0xcf46594dc390ca 0x37b445f86db04aa 0x1dbc3898ad3132a 0x25043b2880714e2)))) (q (q (q (w 0xeb44844a7182be 0x11b44344ad3887a 0x16c44cd4ded89f2 0x2d0626e8b409be3) (w 0x14ca6f9c43d0a61 0x8ae26e83150456 0x136429483ef0c3d 0x158c0c6858687df)) (q (w 0xcf434b4df58ab6 0x36be2c68dae9bef 0x19ec2378c370005 0x564115400397c2) (w 0x28ae1118a2a8457 0xf626fcc03f0375 0x2f4c6c143d980b2 0x80c2ee4d839126))) (q (q (w 0x8141334dfb8c42 0x52a133c5db0bc6 0x33326fec09106fa 0xe144944ccd8866) (w 0x118c214809a870b 0x19c05780a90806 0x2704317409b8122 0x1f5416b8a088853)) (q (w 0x24a649487d49413 0x1f52603cc070fa9 0x15fc58f4dff864e 0x22ee32d88ba9c03) (w 0x47c090807305b9 0x224c12a878c9c07 0xd645938bd29c0b 0x17240a8898686b3)))))))) (q (q (q (q (q (q (q (w 0x2c9e060800c930f 0x37a2703c7a50f36 0xa4c6d24de989de 0x24b42fd891a9b4b) (w 0x14cc3b288650636 0x263c1ca4e0989aa 0x135423b4327864e 0xc644fd8d8a9c17)) (q (w 0xa2c3fe80dd18fa 0x1d2c37986ff09aa 0x25dc6044d8b9806 0x23445f14977971a) (w 0x9040dd4be3948e 0x215c2fd89268377 0x2a0c11c424189fe 0xd1411885b50342))) (q (q (w 0xc6c27188d68463 0x215e6a78d7e8473 0xb1a164c2c90fa9 0x17da493c03f007a) (w 0x19742bf8595131e 0x215e42b8d669a9f 0x14b2024c0490295 0x53c46749d193a2)) (q (w 0x383e5fa80509c1b 0x317a6a0c3551a81 0x32c46c54e1182ae 0x137c2678b3c9963) (w 0x213441086a102f2 0xb43f584671a32 0x300c3f5482181ba 0x30c158484d805a)))) (q (q (q (w 0x28f627c8a3c967b 0x26b2211c5890845 0xa6a4d6c151062a 0x1bc463e82bf0692) (w 0xd2614580dd0dfa 0x1aa4403871114f9 0xc0a189c3130d46 0x3a409043038672)) (q (w 0x3841d9849c94fb 0xe2c12785e09807 0x338e3a88ce29b17 0x52a709c8231a0d) (w 0x36941604e1582d2 0xab43ea4da5857a 0x29be0798a6e855b 0x279e4f38d4d13c1))) (q (q (w 0x29f26a6c1631b7d 0x29f60b18b071602 0x52604a83650291 0x28fa1b2c4e3126d) (w 0xcfc1204dbf862a 0x269e4c989a68483 0x2bc05582150115 0x8566d08dcc8157)) (q (w 0x2eda538c4d514e1 0x2b1439a8da18b5e 0x386635185c89c2f 0x2cda0d3c0d9034d) (w 0x266a59bc4f9099a 0x1c4c6754e1b8b5e 0x187c56a864099d7 0x2a7c30987b50f86))))) (q (q (q (q (w 0x2b563a08823116a 0x378a479c8f30a59 0x16bc5e94e1d90ca 0x1ff270fc58b09a6) (w 0x2e32468c62111a2 0xc6c4684e219b32 0x251e309894691a3 0x11e2711c58b17a5)) (q (w 0xce46fb4479833a 0xb44f187ea9bef 0x9d613a8aea93c7 0x2162641cc830fa9) (w 0x13f429448598bf6 0x3cc5ae4e258882 0x1486290882c96bb 0x29861c98a61071d))) (q (q (w 0xd1e3fa8bd3068d 0x22ea31fc3b10c7d 0x132c6f648bb88b6 0x38a627e8df29c4f) (w 0x132e30a84cb1285 0x185625680c71bd1 0x1f522cec65d0b39 0x54450342d785ae)) (q (w 0x60e0c187d49287 0x1f52155c2ab0fa9 0xc7c3ea42af855e 0xc9619287d4863f) (w 0x1f52064c0c90fa9 0xaa43ea42b18562 0x2fe05f87d48553 0x1f52061c0c30fa9)))) (q (q (q (w 0xa8c3ea40c5818a 0x32e06587d48547 0x1f52152c2a50fa9 0x6243ea42d585aa) (w 0xb3616687d48313 0x1f52199c2950665 0x62c3ea43238646 0x63e0c787d48317)) (q (w 0xb8a0c8c1910fa9 0xa5416f42e3852a 0xb7614a82dc85bf 0xcba0c9c2950325) (w 0xa9c3ea432f852a 0xcae19587d4854f 0x1f5241fc83f0fa9 0x25ec3ea4a25944a))) (q (q (w 0x245648a87d492f7 0x1f524b4c9690fa9 0xa5452249e193c2 0x297e52f87d4948b) (w 0x1f5242ac8550fa9 0x21dc3ea4a15942a 0x2d465a887d490ef 0x1f525fbcbf70fa9)) (q (w 0xb643ea4bbd977a 0x311662287d485b3 0x1f52620cc410fa9 0x30843ea4b019602) (w 0x2b4656887d49843 0x1f52619c2951865 0x31d43ea4c7b98f6 0x359e6b387d498eb)))))) (q (q (q (q (q (w 0x1f5244dc89b0fa9 0x1d7c3ea49f793ee 0x2fe65fc87d48ebf 0x1723ffc7ff0fa9) (w 0xa54196405d852a 0x45e14a8116865b 0x1f52612cc250fa9 0x328c3ea48c5918a)) (q (w 0x294652887d49947 0x1f525bac29516e9 0x361c3ea4d2f9a5e 0x258614a89609b0f) (w 0x1f521a9c3530fa9 0x2f5c3ea4b3b9676 0x2f9e5f387d497af 0x1f523fcc7f90fa9))) (q (q (w 0x2fb43ea4b1f963e 0x1e14a800697db 0x1f52590cb210fa9 0x30543ea41b7836e) (w 0x35fe6bf87d4982b 0x1f5242bc8570fa9 0xe143ea4327864e 0xa5614a8e02870b)) (q (w 0x1f5259ecb3d0fa9 0x279c3ea4de99c02 0x1f5653e87d493cf 0x341253ec45f0161) (w 0x86c1584d0581b2 0x25c1bd8833015a 0x301c4434e0190ba 0x38ae02f8c089c07)))) (q (q (q (w 0xa2c15f8a85199d 0x38b61a18ca8999f 0x5e44928343199d 0x184c46a4ccf82fa) (w 0x68412a888491ab 0x38be4b187d2910b 0x24a261cc4a71871 0x1ddc5324ae595ca)) (q (w 0x5945528ba09c63 0x22c19883e704e6 0x2f417b812d03fa 0xdca045c00d104e) (w 0x2352139c0a31712 0x2a8c3b14aa58516 0x2e2618a86229547 0x1e7c3b786ab0b91))) (q (q (w 0x33c40324ba181ba 0x26dc2ff8a6507ea 0x1f9c61b85770762 0x1fa42258bd90c0e) (w 0x313c59b87771002 0x1c4c3b187e302b2 0x1e543b389030ede 0x2e8422585330ed2)) (q (w 0x56412087ed0fd2 0x2e92032c7e3098e 0x315c2cf83e7065a 0x23045e1850d0a8e) (w 0x31c4da42418ca2 0x20043528e0e865b 0x2a2a286c7090e1a 0x208c3b78a5b18b2))))) (q (q (q (q (w 0x2f1435086ab082e 0x2efc3f444179726 0x17742bc8d6c8a8f 0x18cc3708589046e) (w 0x32cc17e83010fae 0x258c5ea844117b2 0x131c266854704c2 0x2f14296853118b2)) (q (w 0x1dbc3f68ac90fd6 0x1a9c35584170f2a 0x146322850d00a2 0x213a11bc5fb05cd) (w 0x127220bc4e5096a 0x208c4008bcf0b8e 0xaec3008a648883 0x37fc518450d8eee))) (q (q (w 0x171e01687ea8a8f 0x28324dac1711601 0xb5c4f34a0d8636 0x8c2ba885693cf) (w 0x22844328c5c8047 0x2a2e0bc8d1c90af 0xcfc56785fd1559 0x298468b87549603)) (q (w 0x2e146794a618cba 0x1df46794b378bfa 0x3323bec6fb019a 0x3822066c19d067e) (w 0x5dc1554b8582ae 0x6743be8c869743 0x29460b68a508efb 0x2c624a8c19d12a1)))) (q (q (q (w 0x137433f4b1985a2 0x13345474bd58636 0x2f662288d3c951f 0x30de0a98abf13d1) (w 0x27b262cc0dd1639 0x31824f6c195033a 0x1fb43098c5d89fe 0x32ce129894898c3)) (q (w 0xd4e1a982c9058d 0x1c1a5facbf50cf5 0x18243f047078332 0x345e26e87ea99e3) (w 0xa8268ec83b0271 0x20e44508135002e 0x200427f8874802f 0x1eb43eb48759046))) (q (q (w 0x1eb641e860b05fa 0x20f604b801d15f1 0x2ba228ac6550a29 0x2d9c5624ae9889a) (w 0xea43db875095f3 0x17721d4c6130de6 0xc2c12d82990416 0x1774106836c8417)) (q (w 0x11845f84b6784b6 0x2e262718b8897e3 0x176a690c44b1a41 0x108439f4d3d887e) (w 0x33ca707c78d0b22 0x171a114ca750452 0xc346c74a75983e 0x33ce1cc847c983f))))))) (q (q (q (q (q (q (w 0x138c23381511b59 0x104c1f34dad8b8e 0x131c27984eb1bc6 0x229627988a489d7) (w 0x38ce278865f10ed 0x197c278816d181d 0x1f244308e0c9c6b 0x1fa421d8c550aee)) (q (w 0xec45a68ca10a9a 0x1f8406e805d0fce 0x13c45b483e507c2 0x5b471a84a70cbe) (w 0x83e28b820e9943 0x1f2a591cb230fc1 0x197c2788b691942 0x32863cb8dd696d3))) (q (q (w 0x375a706cb690f96 0x13ac44b4e3596d2 0x1a8c45088650ffa 0x1f244308c090346) (w 0x38345b487df0cbe 0x76c515855e89d7 0x28640f08aeb004e 0x115c04b8283015a)) (q (w 0x149442284eb004f 0x41416f8b6906d2 0x2f4a0edc2b31c1a 0x28a410383f309a2) (w 0x1ff411a8de30576 0x228443288030e56 0x181435186a10d4e 0x15dc145814f1c56)))) (q (q (q (w 0x104c3f481db03c3 0x149442280270f92 0x41416f87df06d2 0x9e5b482b31c1a) (w 0x9c22a85950851 0x9e32f86090fda 0x1f2422b8dbb142d 0x1f4c3f4819d03c2)) (q (w 0x1fb44228ab714c2 0x38d401387df0c12 0xf8432f83690a4a 0x9e7068b690826) (w 0x375c0edc60d0fcd 0x2792013cb69004e 0x18b20f0c4a710f2 0x81e32f85950d86))) (q (q (w 0x15dc0ed4235804e 0x8d4275c7e90853 0x12b442981ec912f 0x1f9c02e88b102e6) (w 0x34d43f085770afa 0xda46eb86c30fd2 0x225c2ba80270cbe 0xf9a0f6c027040e)) (q (w 0x36ac71542078a16 0x3154430489785fa 0x13dc350854d0216 0x16a41d8842513be) (w 0x17427887e90fce 0xda429280dd108a 0xf8c11a81ed0cbe 0x1fb42cf8bc29163))))) (q (q (q (q (w 0x22c63e587e11162 0x10ec2d38ad90bb5 0x279639e854d0c9a 0x13dc04a84650a99) (w 0x17343f6824d084a 0x1fa41c1837713ca 0xec40f1819501ba 0x1f4c4438ab70fce)) (q (w 0x7b43e587e70fca 0x18b42c487e100ba 0x22c43188a430642 0x8d432f84f1004e) (w 0x786013865f03c2 0x52a0f6c3691085 0x290c41980950942 0x11942a5863118ae))) (q (q (w 0x197c0f686c30a9a 0x93611a80270a26 0x10043e488970c69 0x1b0c2a6824d08ba) (w 0x9c32f81ed0a26 0x7843ef41ed8f96 0x7840f684ec83c3 0x9c3618d0e83c3)) (q (w 0x93665081e083db 0x9f43d280c105e5 0xcb404e8465043e 0x290c12684ad0aa2) (w 0x5cc36181ed0642 0x197c013823503c2 0x9c16b8b3a804f 0x1f7c0138e3283c3)))) (q (q (q (w 0x197c013887683db 0x5b450786c2846b 0x76a126c2350cbe 0x53c1318ab3033a) (w 0x34c3e587e90f92 0x1f4c69a84a50f8e 0x5b467d89f7084e 0x1f3c28881e1004e)) (q (w 0x13cc43c824d07ce 0x21da126c65f046a 0x9c32f89f70a7e 0x169c21c42f3849a) (w 0x98c05185df011a 0x18bc3f48589089e 0x1f2c0a780631442 0x28c43f4408d8f92))) (q (q (w 0x2341d583d7089e 0x8d429a853b0d86 0x1a9c349872b0f2a 0x37fc32f814f021e) (w 0x1f4c3e58063049a 0x9c0f082f30f92 0x1f4c2bd81da811b 0x9366ff862e846b)) (q (w 0x33e05d883d019d 0xac40c880fd1c01 0xe3c13e82fb019e 0x9342d088330722) (w 0x197c28884570a9a 0x7840f684711bfe 0xbcc11a808d02ea 0x1b0c43b408d804e)))))) (q (q (q (q (q (w 0x9e013865f011a 0x9e01384ed03d9 0x1092046c59b0be5 0x33e06e85a90922) (w 0x167c39e824116a1 0x18ca0f0c4f11786 0x2a422e821f1456 0xf0440a41ed815e)) (q (w 0xb740f6811703a6 0x19c583809103c2 0x1f2427884ad1a46 0x5340ac81550fc6) (w 0xacc060800d06d2 0x31c016888d104e 0x1fb20e9c48f1bae 0xb4446830d1b1e))) (q (q (w 0x12b40f0421f83a6 0xa2c05342359bae 0xa2c18688da814f 0x2efc263884a8483) (w 0x2e04001807f0402 0x1b8c1ef88930fd2 0x21ac5c8844918e6 0x13f427c829b0de2)) (q (w 0x29c19c833d0516 0x200c186824106ea 0x193c2f740039002 0x15dc2d387e90b2a) (w 0x17fc50185710aea 0xc59187ef0572 0xec424788010eee 0x9041ba824f014e)))) (q (q (q (w 0x13346f64003861a 0x281c5c88e291126 0x90400186e90ec6 0xec4053833d0672) (w 0x1fe0b1809a8007 0x340188003182d 0xb444680c70182 0x8d43f181d31bae)) (q (w 0xe2478369043e 0x182c0b1809111e9 0x1eec3e989c70f92 0xdd419b824f1036) (w 0x29e3f1848f06de 0x2ac04385231301 0x19c0b180911a9a 0x2ba429887c90876))) (q (q (w 0x1cdc24787ed09fe 0x1c44435860b0fc6 0xc3eb80c1001a 0x29c2478dd7018e) (w 0x223418680c1001a 0xc3eb8737005a 0x29e2478dd7018e 0x29c247892b1bad)) (q (w 0x87e451824683a7 0x1f4c71784c91765 0x59c2a4843b043e 0x10942d4857709ee) (w 0x45c3f381d30fd2 0x31c060800d0fda 0xc016888d061a 0x29c25684f10a4a))))) (q (q (q (q (w 0x12b40f0848f1bae 0x123c6eb8369014e 0xb145118424814f 0x45c1e0804d0fce) (w 0x24458387e90fda 0x154c3058d2300ce 0x5543f187c9095a 0x1cdc053814d02b2)) (q (w 0x30400680030fae 0x375c016888d018e 0x375c5658003891e 0x9465b404d891e) (w 0x25c22c8021137a 0x123c6eb84f500ca 0x375a010c163009a 0xc010848f1366))) (q (q (w 0x3c43eb882701a6 0x861b085c68007 0x1f4c03780690019 0x93c13080a9009b) (w 0x3cc00187e080cb 0xf941f184648007 0x74e70788bc814f 0x78639a84531b71)) (q (w 0x16a43bb8823085d 0x8d66b387d2843f 0x25646bf424185fa 0x19aa123c581180e) (w 0x1f9a126c0d501b2 0xb163f087ed084a 0x265a179c3a318f5 0x5dc1de43218c06)))) (q (q (q (w 0x18c4ea8aba86c3 0x16445f87048707 0x21ac08781091722 0x62c3e943c18d52) (w 0x109e42c8ada87cb 0x43c2b38d770d4d 0x15e4031897f13ae 0x3432217c15f04c2)) (q (w 0x58c4164449889e 0x12460f787d288af 0x128606281911a5d 0x3143f184ab16b9) (w 0x32264c7e105ae 0x12ac16b81731882 0x13ce6ff82ac89db 0x1f8a29ac0bf0559))) (q (q (w 0x13263f084c909da 0x3dc3f181731bc9 0x13263f082d70992 0x52a276c0bf055d) (w 0x26e048809b06fe 0xc9a29dc1651949 0xc9a29fc65d02ca 0x5bc04d43278cba)) (q (w 0xb5c05f84f28137 0x48c24f809a89e7 0x128400680f700ce 0x5bc19384f31bfe) (w 0x374c112416f85ae 0x2e2c0c185a1064f 0x159e7018dff05ae 0x5945318a051251))))))))) (q (q (q (q (q (q (q (q (w 0x62c33186991946 0x149416b861d05b2 0x31142b345718992 0x7ba2b3c5710fd6) (w 0xb640c585850d32 0xb5c2b382850317 0xb665608a6483df 0x164a29fc2d70a7d)) (q (w 0x1a4405285b100fa 0x98c0ab80611606 0x5bc50a407d8896 0x1e54544807d0f92) (w 0x1d8c3b486951046 0x29a429483e90ede 0x187429282d709ee 0x285203ec44b14b2))) (q (q (w 0x1c8a04dc2d70136 0x1a541dd80a3011e 0x1dbc2d785a90b62 0x1842998b0d120e) (w 0x26c3e4826302ae 0xc429284d700fa 0x1f843f4844b01ee 0x3429f8d350992)) (q (w 0x1fb40f787d309e6 0x1f63ff87df0942 0x55c45983970ac5 0x285441987c9031e) (w 0x93c2258a270b12 0xb5c1ca838f1a6a 0x184c3ff87df09aa 0x149433181650fd2)))) (q (q (q (w 0x1d52047c7eb0fda 0xc9a051c2d702ca 0xdfc419818f0b32 0x1dba051c7ff0146) (w 0x5dc2bd819d038e 0x55c15587e70a66 0x1f243068061089a 0xb5c1c5824f0512)) (q (w 0x13540b286110fae 0x23c05187ff0fbe 0x13243f0807d0fd6 0x52a03ec1ef0fa6) (w 0x47403b8095093e 0x24a400680bf1882 0x23e192883305ae 0x52c0a1851b0261))) (q (q (w 0x20cc047800b0132 0x24a418f832501e6 0x113448d400b82ca 0x14ec03687c902ae) (w 0x31430982d709ba 0xbf46ff87eb0016 0x7bc26487e100fa 0x3dc006400b8fda)) (q (w 0x1824005407d81da 0x26c3e4400b8fc2 0x348429984f702ae 0x23e3f4844b0a4a) (w 0x247204cc1651411 0xdbc567870b0bfa 0x247c1e484748137 0x1eac3d8880110e6))))) (q (q (q (q (w 0x13fc23386231232 0x209c0a540a38c26 0x123c57282750a46 0x24a404a831f0016) (w 0x59416b89e10cc6 0x231404540a59bfe 0x3bc052845f0bd2 0x62c05187df111a)) (q (w 0x1f2452a89e10cc6 0x2c0b287ed0a4a 0xc7c17e883305ae 0x22e6ff87eb09ba) (w 0x55c26e82fd157d 0x1fb46ff87eb0016 0xab2045c3250116 0x15d42ad40a385ae))) (q (q (w 0xb5c50a40a5839a 0x2924589807681df 0x5cc16b8c43095a 0x240c3ca8a2c8263) (w 0x1edc3d887b30daa 0x1fb4309862302df 0x1fa411f844f16c6 0x24a452888331482)) (q (w 0xc9417e84e30f92 0x3bc09887df0fa6 0x28c6ff87eb05ae 0x27e4227816e81df) (w 0x1f7c27187c90fd2 0x37fc3f582fd0262 0x3bc33087d30146 0x52c08983848263)))) (q (q (q (w 0x1f5404a85410a72 0x24a41bc817305ae 0x3be07781310146 0x12b46108a491ae9) (w 0x1f9a089c2d71886 0x1fa400d8577048e 0x2c33081130fbe 0x6e07780a3064a)) (q (w 0xc7c19282d71af5 0x6e05180ef0036 0x9fc077c2d71129 0x2f22089c0a3063e) (w 0x4c626e86271c4a 0x2c346b7841d1791 0x201c48186271a6a 0x55c29787650ece))) (q (q (w 0x1f243f484dd08a2 0x37fc3f582fd0fc6 0x1f4c12782270036 0xc7c443827d0226) (w 0x3bc11f864d09ee 0x28c19283511252 0x22e04587e281df 0x3be05180ef0036)) (q (w 0xe1c5af8c1501d1 0x12bc16d80a301de 0x6c005848f188a 0x201c3b4813081d3) (w 0xec44ae87270e56 0x47402786070fce 0xbf41138969104e 0x1fac16b800b0fa6)))))) (q (q (q (q (q (w 0x24a407483871bfe 0x6c04586570fd2 0x6c3f180ef0146 0x10e27b80428037) (w 0x1d2c0ce82630fe5 0x27d43eb87c900c2 0x226c4f387d30af2 0x171c0b986590c16)) (q (w 0x22343f6800b08ce 0x28243f4408b8036 0x22e0b9808b0fda 0x28e16b8a510fd1) (w 0x27d4281850515a9 0x119c2d487d7084a 0x375c3f5888d09c6 0x2c247801b0192))) (q (q (w 0x10a074c08b0146 0x223407484250046 0x6c051808b0016 0x10e6eb87ea8047) (w 0x26ea045c88d0035 0x26404740a38762 0x1fb442080d3001a 0x137443287650146)) (q (w 0x6c05f80c5109a 0x1f8c005808b0b8e 0x1ac3e940238046 0x209c504808e80d7) (w 0x2fc062800d02ca 0x278c432876509c6 0x22e005801b0b8e 0xfbc539831d0b21)))) (q (q (q (w 0x379c65d89370c46 0x22c3f6861309fe 0x1d0441184e308ce 0x22d43da88650eca) (w 0x22e00585c713c6 0xad42818df115a9 0x119c5398d01126e 0x1d04411880109c6)) (q (w 0x184c4f188b50f6a 0x1fb452887e90b8e 0x8c3f3860f0fae 0x2c04587e305ae) (w 0x1f7c01187e70c0e 0x2532005c01b0192 0x2a1c1f3401b833a 0x22e6138bc68047))) (q (q (w 0x1b82047c1eb0fa5 0xdbc1ba833b04ae 0x20aa04ccb93194e 0x1f22051c58b09b2) (w 0x19e03380e982aa 0x375c3f08dbf0fd5 0x474064888d0fda 0x5346918d6300ce)) (q (w 0x19e07882cd0c16 0x3be06280bf0019 0x44e07882cd023a 0x4ac29a897b0661) (w 0xda40068dd7017a 0x2f603684ab095a 0x25ec0bb835d1649 0x2f43e4416f855e))))) (q (q (q (q (w 0x44c0778d9302aa 0xb340a680f100ce 0x19e29e81590fc6 0x17205ec65b1149) (w 0x147c08040ef820a 0x44e1f08db48203 0x171a0c5c16b041d 0x1d342e341c793a6)) (q (w 0x7be51f85c683d7 0x381a022c5c30089 0x36fc2e3420f895a 0x91e2bd8cf6847f) (w 0x171a13ac4fd15a5 0x8b411442ad91fe 0xad62d88e1a8453 0x171a16bc9f51119))) (q (q (w 0xc3c2ec42db993a 0xc9e3098b04864b 0x25c21a8cdb10b8d 0x814702437982fa) (w 0x8f61ee823c840b 0x28343da84671a6d 0x1f4a1bfc5c70c26 0x9e43e9427784ee)) (q (w 0x9ee13d87d284f3 0x1f4a0c2c1850fa5 0x9ac3e941838306 0xa0e14187d284d7) (w 0x1f4a142c2850fa5 0x16043e943858b0a 0xeee2c187d2870f 0x1f4a167c2cf0fa5)))) (q (q (q (w 0xa1c3e942d585aa 0x9be13787d2850f 0x1f4a136c26d0fa5 0x1cc3e941d983b2) (w 0x1c603887d280e7 0x1f4a037c06f0fa5 0x6243e9406980d2 0xb4e16987d28313)) (q (w 0x1f4a165c2cb0fa5 0x6ac3e941dd83ba 0x6b60d687d28357 0x1f4a0d7c1af0fa5) (w 0x6cc3e941b5836a 0x61e0c387d28367 0x1f4a0c6c18d0fa5 0x7443e941df83be))) (q (q (w 0x6c60d887d283a3 0x1f4a0f3c1e70fa5 0x7a43e941e583ca 0x6e60de81b883d3) (w 0xb820c9c1bd0325 0x6f42c342e1837a 0x1de0de807688a3 0xb8a03cc1bd00f1)) (q (w 0x6f416f42e3837a 0x6f60de82dc85bf 0x1582028c15f00a1 0x8740c942dd87ca) (w 0x320a10ec55b0ac2 0xe1416e445f859a 0x127e16782c688eb 0xb3c1c944a18366))))))) (q (q (q (q (q (q (w 0x1bc05844af850a 0x29f2264c08304f2 0x14f458e44f3850e 0x19da28dc30f0f96) (w 0xe142f8451f99a2 0x4a41e784b68a47 0x2d401980050d5e 0x14ac2218080800b)) (q (w 0x1e840028ac503e6 0x22d45a2892d07ee 0x19c43fe868d0de2 0x43c01980e70cd6) (w 0x2d46e488570d46 0x4f442387fc800b 0x43c019800501ce 0x1605a88570d46))) (q (q (w 0x44424860308f5 0x371a008c013002a 0x4e435b887310be 0x1a8c0878011000a) (w 0x2a14124400590ae 0x1acc35b880310be 0xc1437c880a8023 0x16dc3234013862e)) (q (w 0x2d141fb8b4f158a 0x7a41dd87e68273 0x249414281950342 0x4e43a586ff150a) (w 0x13c0bb80130f7e 0x25241a28671021e 0x4e18687dd0cee 0x1bc441188b50271)))) (q (q (q (w 0xfdc70b41398dd2 0x4c3f4890f0f4e 0xd1409c829d0cf6 0x1e1433886771292) (w 0xc5c36d83450516 0x8cc3234013860a 0x1d0437f8823124a 0xf6c25e8b4f0e96)) (q (w 0x4c09b812907ba 0x1b6c1a286ad0022 0x14aa008c305062e 0x1a3c56280810142) (w 0x4c1f885328027 0x219435d8765026e 0x17ec17884770e96 0x1ab418b810f0022))) (q (q (w 0x200c405829c8023 0x4435186a11142 0xa2c45f824d0d7a 0xc5c18280d501b2) (w 0x7f2002c153000a 0x223a008c27b04de 0x1f8c3f486330896 0x20628882068027)) (q (w 0x1f84050c6090fd9 0x165c1d0855e8273 0x218414180b083e7 0x424085814d009e) (w 0x37414e86f10d52 0x183c3eb82078516 0x13bc68f87e10467 0x2e7447184ad0f96))))) (q (q (q (q (w 0x15f42b083e502ee 0x167c1f181130fd2 0x9261d085750ab6 0x1f2c126c0dd0a35) (w 0x1f7413dc99f0fd6 0x15f42cf83e50492 0x44c3f4855b0ac2 0x347c3f0857507c6)) (q (w 0x92625684ef0742 0x7043f485971ba9 0xf8c1f085750492 0x19841c285f68493) (w 0x21844f542f1850a 0xf846ea43cf8f92 0x29021edc40f07c6 0x158c0ee81d9030e))) (q (q (w 0xf761ed840f0742 0xbdc0068da3028d 0x13bc50c83330122 0xe2c04484030742) (w 0x7640ef81871066 0xf6c2b18df503ba 0xbc42a285390cbe 0xf741d0840f0806)) (q (w 0x77622787c883b3 0x20cc3f68967028d 0x122c05d80b9172e 0x165c2d1800d0fd2) (w 0x2c4208806f00d2 0x1f840ba828308ba 0x1be27783a11a3e 0x12ec64c822919c5)))) (q (q (q (w 0x2e5c3f68613165e 0x1624200859f0fd6 0x127c3eb40b987d2 0x15bc06980dd032a) (w 0x1f9c1d885a91a16 0x169c06989de8177 0x2ec3f68b631ac2 0x2e420885410a6e)) (q (w 0xec429288451066 0x113c2ea83690fce 0x2e641187771002 0x2e42d181870ac5) (w 0xf3c3938725100e 0x21843e487e70762 0x116c2cb82f08173 0xf6e1f2856285e3))) (q (q (w 0xe84277841103b2 0x100c05c83da83b3 0x9241f181d918aa 0x347c3f084ad0f96) (w 0xbc43f484ef0742 0x2e5c05d87ec8173 0x113c39287771066 0xec43e48861079e)) (q (w 0x2e742d1806f0fce 0x1fa405c84010b3e 0x347c3f0824905e2 0x12b43e584ef0742) (w 0x2440dc406f8fce 0x3ec51d814b06a6 0xb244f08b210a72 0x12b43e587e50fae)))))) (q (q (q (q (q (w 0x158205cc1750fce 0x20a4310401f803e 0x16a4309831b0bba 0x2c45cb824f0fda) (w 0x5d405c821d003e 0x1f5c50e81d70fd6 0x1f9c25687cb0fca 0x286a00fcd1f0fc2)) (q (w 0xf3c39786d50c76 0x1fa4228801f0f92 0x165c2008b9d0b46 0x75c1d882490b12) (w 0x1f2c03787e50fae 0x347c3f087e7095a 0x286a00fc4ef0742 0x1cbc2af86d502ee))) (q (q (w 0x1f242ea83cf08a2 0x158c01280888177 0x9410d8562804b 0x2ec3f4845b0822) (w 0x1f2c03783b10492 0x347c3f087e7095a 0x9600f84ef0742 0x28742b181930171)) (q (w 0x11743a48411010e 0x1f943eb801f004a 0xe8468f87e100de 0x1f9c25687cb09de) (w 0xf842288dd4803f 0x10540f0402587c6 0xc5409e83d709a6 0x20e440087770e56)))) (q (q (q (w 0x1a8c35086a70fd6 0xfa4153810f017a 0x175403183b10a4a 0x11c40c980250916) (w 0x1f2c00f87dd0492 0x347c3f087e7095a 0x14f42b184ef0742 0x1d24208807b010e)) (q (w 0x7c3ee84ef0742 0x9622e809f095a 0x240c352871d0d15 0x1be03189cf0e1a) (w 0x7340cf80190e2d 0x23f43678c2313b2 0x240c34580630762 0x1fac130806e8113))) (q (q (w 0x942cb859f0fd2 0x7c3ee847107d2 0x1f843f384ad0f96 0x9627783a11a3e) (w 0xec405d85890891 0x1f243ee87e10fce 0x2f46ed87ea80df 0x1bc3f48c9305fa)) (q (w 0x97c044870d0f26 0x92423880250f92 0x1f843f384ad0f96 0x1f7427783a11a3e) (w 0xe146ea4025803e 0x941f183e10b2e 0x9541778c1c80df 0xdd41b780db04b6))))) (q (q (q (q (w 0x14f46118109026a 0x2004354869f0e16 0xa8437486f11142 0x344a04fc07b0f96) (w 0x2e63e483cf1762 0x5dc1f2830f013d 0x1f843f384ad0ac6 0x1bc3f480250fba)) (q (w 0x7c27783a11a3e 0x1a54139409f8fd6 0x233c39780d30e26 0x21841e7815b04ca) (w 0x150c29b8c550f92 0x20e409b40bb8876 0x49c29e810f0d46 0x21c0b5835d028e))) (q (q (w 0x35c6db80d10f92 0x1cd427b807b01a6 0x10941f485050a06 0x7c412040bd8f96) (w 0x277c384853d1246 0x1b5c3ac84e7017a 0x141428187d70dc6 0x1fb406785a9084a)) (q (w 0x104404f861d1782 0x94238852507d2 0x1f7403787e90176 0x1f2c3f383b1003e) (w 0xe8468f87e1095a 0x27e1f1824909de 0x2ee2128a9118a1 0xbb41988b8d0469)))) (q (q (q (w 0x14243eb834b05ca 0xdbc12d82550176 0x1c4c3798903139e 0xc543db87ab0f62) (w 0x1f5a05dc7eb0fba 0xce46708331046a 0x2f63f587dd05ca 0x1c6c2ed872917d1)) (q (w 0x224c36f81d5087e 0xdbc12d8255017a 0x1fac3ee8315139e 0x3462d58d3c817b) (w 0x34439a8db7021d 0x200435287951846 0x2f4384870d0e1e 0x2ec31384d30762))) (q (q (w 0x14943f587dd062a 0x1f8425687cb08e2 0x9b457040bb9a3e 0x168c29e80ba817b) (w 0xfa404f85890b3e 0x1f743f384ad0492 0xe8403787e9004a 0xb1a00fc01f09de)) (q (w 0x1be0d8802581f6 0x375416e859f04f5 0x347c3f083e1070e 0x12b400f83e309de) (w 0x26b43f5409f8742 0x3743688177115a 0x18c130860f0fae 0x347c3f08249013e)))))))) (q (q (q (q (q (q (q (w 0x12b43e584ef0742 0xf8c00f81130fd2 0x5dc6b286d0813f 0x2ee0ba80dd0556) (w 0x1e209ac2a70915 0x2c4056809305e6 0x9f409a8563173a 0x2f9c05d831f1252)) (q (w 0x27c3ee8175004e 0x1e545b587c908ba 0x19b41f181130fd2 0x434353872b0492) (w 0x7c30787d701ba 0x13bc1d08d1f0fc2 0x1e625687cb00c6 0x2b82049c2a30915))) (q (q (w 0x336431040bb84e2 0x13dc24c85fb08da 0x2acc20c854d032e 0x346e2824f0712) (w 0x7f417282b10196 0x1a8c40380270fd6 0x1a9c3ca86a11002 0x2cf40ba80dd021a)) (q (w 0x16245ce80930176 0x9c5f383e90ac6 0x117404f87dd02ea 0x1fa43ca8b6b0f92) (w 0x92433683e30226 0x37408686a70e56 0x1f8400f860f0fae 0x18c27783a11a3e)))) (q (q (q (w 0x24e03c84ad0f96 0x1e404982a50915 0x388203cc4ef0742 0x1f84049c28b01ba) (w 0x1fac4cf87cb00c6 0x1e43f087cb01de 0x13bc1d08d1f095a 0x5dc1194079803e)) (q (w 0xb742b0859f173a 0x1e41c38dd511c6 0x1f841f0809f0fba 0x1f2c27783a11a3e) (w 0x7c1f18113095a 0x81c0a887dc80f3 0x2e740bb899f0fc2 0x238c16e85610b3e))) (q (q (w 0xe841f083871baa 0x7a04fc3e30226 0x31543a740bb8c1e 0x2ec04987d6826b) (w 0x18c3f080ef0fd6 0x347c00f8079013e 0x12b43e584ef0742 0x13dc0bd8bf48127)) (q (w 0x52c0cb889307be 0x32e417284bb14f2 0x29543f6803d13b6 0x2e5c5878833049e) (w 0x19b43e48dc50122 0xc43ee814f1002 0x3429e86a10d4e 0x18c0a680c31636))))) (q (q (q (q (w 0x122c06587cb01ba 0x1f841f4859f173a 0x27c1f181130fd2 0x92425687cb00f2) (w 0x24c30787d717ce 0x13bc1d08d1f003e 0x93c3368cb88177 0xa9c58d838b0d4e)) (q (w 0x1f74419848b054a 0x27c0a687e10a7a 0x12b43e5824900f2 0x347c30787d717ce) (w 0x158c0bb84ef0126 0x4d41d0801f0176 0x12b41f187cb00f2 0x24e0608d2480f3))) (q (q (w 0x24a04fc0711921 0x249c006409381d6 0x1ac6e840bb90fe 0x3be039812281d7) (w 0x15dc031826115ad 0x1edc6a98a64826b 0x4de37486f30eee 0x26a20bdc3a71449)) (q (w 0x2dd20dcc387031a 0x21443e641d5967e 0x115c03b41d980d6 0x33340a542079492) (w 0x3aa119c4a50437 0xb6464340eb90a2 0x2c2c54e8a0a8483 0xc546f542499046)))) (q (q (q (w 0x9c6062896884ab 0x62606281890551 0x1c22139c3e5055d 0x21ec139427b8492) (w 0x124411d808e84fb 0xa8e5e685c68477 0x28dc2f184470d39 0x314a152c5a90af6)) (q (w 0x106c24c42a7860e 0x37841ef42d98936 0xb964cd858b19a6 0x1c40ef84ed0019) (w 0x351466a41df80d6 0x2b8a176c2571552 0x16d452742ef80d2 0x366415042f38682))) (q (q (w 0x7f40c18490863f 0x16fa0c1c1ad007e 0x14443b6433186b6 0xe141f283bc8697) (w 0x21440b9839486bb 0xf6e4288bfc872b 0x79a1eec1ad00e9 0x12b41fe43f18306)) (q (w 0x17cc52285d287ef 0x13a41f343fd8722 0xfdc6b4854b08aa 0xf9a1fbc4ad02e6) (w 0x10066818d09141e 0x2992201c4a702da 0x129c200440f875e 0x11b408a8b2a8803)))))) (q (q (q (q (q (w 0x157208ac7ef0c06 0x3220cc5a1030e 0x792221c06b00e2 0xf7a034c1b100d2) (w 0x80c67f44498b7a 0x116e584899a8407 0x2fea23dc195145d 0x382a24dc3371b3e)) (q (w 0x1354432880712da 0x101c5d782a8893f 0xf942ae85610056 0x361c15444b7870e) (w 0x15742b0802b080e 0x12f616a838707ca 0x2eba274c39f0069 0xed451a44ef880e))) (q (q (w 0x146e2cf8bc08a13 0xdca05dca130175 0x30fa295cc8f00ce 0x2a4c08a452f9bee) (w 0x1241e2411580c6 0x36dc1ea4049999a 0x14d65f285c8878b 0x14de25480c916f1)) (q (w 0x14e6428816514c1 0xcdc31e8d3f0bc5 0x14fe0d58a428a77 0x31922a0ca470b21) (w 0x36822a1c5b104a6 0xbae5db82eb0a02 0x151638986f3140d 0x140421e85b3176d)))) (q (q (q (w 0x8b611689c2887b 0x5646f783c10e21 0xd822b8ca590acf 0x1c2c4508297070a) (w 0xc3430887d71bde 0x33121b0c6090fda 0xa3c1468db70892 0x5c385428d8e6a)) (q (w 0x123c2b88c5a8b03 0x366a2b8c7df061a 0x1f5c1d58def067e 0x36141868611094a) (w 0x121407e860d0fce 0x1fa40508571167e 0x13aa2b8c7df06c2 0x131c26b857106c2))) (q (q (w 0x13ae1c3855c86c3 0x1f7a1b0c3611a2d 0x25443eb457189ae 0x56430487ed0c22) (w 0xd8430687e7061a 0x1da43ca801286c3 0x1494437853105fa 0x4e3f4844b0afa)) (q (w 0xcfc40186390491 0x161655c836e8b07 0x22ec43c834b07cd 0x754243434b8cb6) (w 0x184460f87d683ab 0x2842c8c53d0b0f 0x34c07c88ae8b27 0x12ac289834a81f3))))) (q (q (q (q (w 0x3be0b880ee8b2f 0x53412781ed0f91 0x1e3c1b7836d175a 0x160c66685a90e12) (w 0x12943f381c1067e 0x3dc025860d0fae 0x1f7c10786110f36 0x144c3f484ab061a)) (q (w 0x30cc67241718b2e 0x1f24308860d052a 0x161c0a681550a92 0x5c423880f9094a) (w 0x12ac1b484c70a26 0x3e61b087e30b26 0x5c61b085130fc5 0x5542a484610f91))) (q (q (w 0x18443eb8d91029a 0x164c25584c702e2 0x3e43f583610fc6 0x1f5c0a68d9082e3) (w 0x199428986110a96 0x18dc07c87eb02e2 0x164c2558369098e 0x3e605083610fc6)) (q (w 0x5c62d483370ef9 0x7b61eb805f04cd 0x179415d81bf097d 0x2b0c34e8bd31292) (w 0x112c4af87010836 0x2a1440887e90afa 0x200c39587951a66 0x1a8c35086a71142)))) (q (q (q (w 0xa2c30e8063021e 0x1f5c26d84cd02a6 0x1f2c3f184c70c22 0x12fc5618cb2841f) (w 0x54c03187011536 0x67439584e886c3 0x333c35387190e3e 0x1bf42808ac502fa)) (q (w 0xf043808361021e 0x11c4031857d0896 0x136c30887d702a6 0x123c1078c270fd2) (w 0x83e3e587e301f2 0xe7a1b0cc271021 0x69c40f439f8032 0x1b242d4863d124a))) (q (q (w 0x69e2808ac3189a 0x14040d385b11899 0xd142d78266834f 0x42445f8e170e6a) (w 0x1dbc02c805f0d56 0x69c2988acd1512 0x1e643e184290896 0x54c30e83c10dfa)) (q (w 0x18443eb87e30fd2 0xd843f184cd09b6 0x1f2c10784c701f2 0x345c3f185710142) (w 0x75c3eb405f8fc6 0x211444141a7804e 0x75400384a518de 0x129c29284c7090e))))))) (q (q (q (q (q (w 0x69c3f584e30fbe 0x1e02f80f90fba 0x75628585111871 0x1fac27187df098e) (w 0x1c07c87dd034e 0xe741ec400780be 0x75e1d7850680bf 0x2c9a107c4e30fbd)) (q (w 0x316c6e58b3f01d6 0x135c082848f0fbe 0x131c00380f90fba 0x5c402443d98fc6) (w 0x4046c28ab50fda 0x7043f3860902ca 0x316c30887d70fd2 0x341d0848f020a))) (q (q (w 0x2cfc24280c10c1a 0x123c3ef8c5b1b96 0x1f740038105098e 0x1f8c1ec84d701f2) (w 0x1246138b988093 0x110a024c0f90fd6 0x214c092812101da 0x122076c00701f2)) (q (w 0x2c9a024c7e309ba 0x83c25580eb013e 0x5cc255885301da 0x1c02487970fd6) (w 0x34e2076c0f90fba 0xd0c31087e9056a 0x129464386610756 0x200c3bb87b70a96)))) (q (q (q (w 0x1ff437486f303aa 0x1fb42bd87d70c26 0x1f430487e70c22 0x12ac26380c70c1a) (w 0x134c18d80ed02e6 0x1e5c3f584e30fbe 0x12407c87dd000e 0x123c27187df1b96)) (q (w 0x1e5c3f58105098e 0x12407c87dd000e 0x1aac0028108800f 0x160a9876f132a) (w 0x1aac54f8e2b04cd 0x1e643e1877f1506 0xf04586876f0dfa 0x1c2d4844b1282))) (q (q (w 0xda40e080a102a6 0x32024c7e70fd2 0x2962076c1fd069e 0x18343f187cb0092) (w 0x16545dc84f48093 0x309c1428361070a 0xe1463640f986d2 0x140a985330876)) (q (w 0x1eba002c48f000e 0x1f7a0b8c39d00b2 0x309c14280f9000a 0x282002c0a106d2) (w 0xa2c00287eb11aa 0xb1c29f838c800b 0x1452c420f859e 0x1602487cb0fc6))))) (q (q (q (q (w 0x2622024c8d70ff9 0x99e3e48861089a 0x1f7418685670141 0x2e4467a42b58f96) (w 0x1dbc4a18bbb0a5a 0x1aa435588a10e22 0xd3e186815f0d46 0x39c14780b516e1)) (q (w 0x1724087803300b2 0x284186815f069e 0x1f7415a8007091e 0x163f187cb000a) (w 0x1f2c00381530ea5 0x2d63f480050fc6 0x298416f81030ee1 0xd3c61387dd02d2))) (q (q (w 0x18245ea87ed0fd6 0x1bb408784f70d46 0x14003826700c6 0x1f2c3f18153016a) (w 0x2d66ab878c800b 0x29741f585010f19 0x11f430f8ac70a66 0x1aac43288070ede)) (q (w 0x2962073c6130d46 0x1c3f686130092 0x140d387eb0636 0x33a2002c7dd0c12) (w 0x1242081c66102ea 0x100a0b4c55f19fa 0x164400242678cc2 0x7541a540058142)))) (q (q (w 0x1a8a15ac4a709e2 0xb7e3ef8a9710ae 0x316c0758dd916b9 0x41424787df01d7) (w 0xd2e00288530fba 0x4f41048af906b1 0x360a104c28b053e 0xc5c18283590a02)) (q (w 0x11dc2fd84690412 0x1bcc35d88651046 0xe643b787650ec6 0x112c4598533073a) (w 0x413 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1139494828498886721),(2,14429650997),(3,14429167669),(5,12953264180),(8,132503634845736),(9,626470203544583590126905794592),(11,15384854802590614110213),(13,257522660963008507887502041096),(15,1035951623917707469),(16,572010484829167671),(17,1013429777423048910),(18,855785096552431748),(19,139103321989175),(20,31435023095294520595759112),(21,127557577244821),(22,16979255381),(26,812187197062890234389511913540),(27,886458763716739102561779728391),(28,1153061708514320556),(29,549710667148427715454281367700),(33,14363033724),(34,8892371079507343696007),(35,999917878961823879),(36,4612235508163488964661),(37,999917878961578119),(38,80274080735272),(40,119989466688488443333648409),(43,15090697708021584494617),(46,1139537709519003701),(47,12101532533449325486085),(50,396184943713932991428850884657),(51,100609676443681),(52,55617340003327623834951720),(53,84121834545192),(55,7010591510955440504872),(56,84121834528808),(57,84122371432488),(59,648593671881523241),(60,123709622493389),(62,118207768879236),(63,8855446058464407855239),(64,123710025162956),(68,1042376948950021310358063751193),(69,1139543211574468672),(70,77380587593335930254631088),(71,8560118003803140194344),(73,65289853441460719838240915),(76,123624471543795897587802144),(77,309517653216830649460676886550),(78,118761551700173),(79,68009936535594184767217704),(80,1761406),(81,314474553079782138637051363405),(82,89469218397417267832061960),(83,131956093886608),(85,62871669612198455084646532),(90,7139717699349154110614489920798752),(91,8892267488468502978696),(92,43525498938700157164159001),(93,534847527736942039470343110802),(94,7674633752568625463336),(95,84122639949876),(97,117107988783156),(98,84122639835188),(100,117108257234996),(101,117107988668468),(102,314473646274736963220765335593),(103,314470925970277389024887234585),(104,13577312604388730921039),(115,5699671573179162246248421732483104),(116,9664208929),(117,532378599313879956111910830104),(118,9334921791694171062404),(119,68010047175509187746734120),(122,1148549861476073665),(124,1139543211171651624),(125,12282159236),(126,14429642884),(127,31435871731111196889522198),(128,118761685901447),(129,72846082535910472508899473),(137,1085494518420775117),(138,3813873930591524291829680664922214829025206297),(139,9372085527150213128245),(152,940940819941210074808142233646),(154,279805581116707001826910928921),(155,6267574083974059259697620790468649),(156,1032278),(164,9408839372927153684625),(174,1139543209829392537),(180,584377824062575460988235317288),(183,6004048859929242402610869812142088),(184,53332018405381),(189,968391028141760564),(191,1315075283132653581),(193,574460400068223072287630721064),(194,95118829854760),(195,11611185192),(196,6936804518167793008680),(197,1153045214430617745),(198,11074052136),(199,11611185204),(200,11074052148),(201,774709854475821097),(211,16980385985),(212,6004321182859828938078344638955526),(213,100617059360808),(214,96218475716648),(215,127005338427432),(216,100616522227752),(217,127005875298344),(218,127004801294376),(219,1013430326977044532),(220,127007888285736),(221,1035932929870848134),(222,864792845494951977),(224,15435964521),(227,67076048461877),(231,15237906891035434999890),(232,91820295004200),(233,519972560624358360872851484139547284324396),(234,1013432526470570197),(235,105784809677957034024812615),(236,534848433287459985336807456808),(237,1761382),(238,9664602193),(239,8597011484801921089576),(240,54500619714577705487965698365321691152),(241,31435871731111196889497625),(242,6789194543930004275240),(243,8560118009300832780328),(244,8560081975006121230376),(245,38387158345452511361024053),(246,4103783585772611692340683768748980268020596761),(247,69824827531324),(248,122113314269304000203890720),(249,1085495067840979108),(250,192968183365676),(251,8892267504412428337297),(252,38386863053417298511839264),(257,13577312602188096708653),(258,32946549349754469469339697),(259,36890458410930829891081153921059700777),(260,2576145823432486349183956612874272),(261,7464689339364227666481515552194605),(263,633901771793504323041865416744),(264,628940642424331268322118254734),(265,12819341489),(266,2576145827362085644315750748782624),(269,8486502182437828952214),(270,1044942874548281385),(271,124826276857169123924754470),(276,115465624213968196416708655),(277,940940827135494306750597283905),(278,33854018585804027250221100),(279,13208337187766832455727),(280,8620910540316525224013882622099503),(281,69521425955105634350530710),(282,103366374359080),(283,563003286044172353),(284,1391681012522197045),(285,574473698252265853157117050920),(286,7748194943147980981584542627766316),(287,69824827531329),(288,257522661627091298389806456873),(291,15237474527328594223145),(292,8377170021390408568896684271919166),(294,45943793223223241427296281),(298,4686035991409254129696),(307,1085491219684565185),(309,106114751782952),(310,97318524297256),(311,132503030849576),(312,101165338501172),(313,101165002293288),(314,3837359664329499344904),(315,106114751766568),(316,97318390079528),(317,6511188337854454889893537153605694),(318,84122572062760),(319,132504104681649),(321,106114751537192),(322,132504104607784),(323,132503030603816),(326,18777171050467883472543405518023295001),(330,4381475898375874837300598340198453),(331,1387141674270367780),(337,69824827531317),(338,61147063979169079613332033557783478313),(339,169333179768885),(340,846777896022474804),(341,103366442385460),(342,4685864854624353656887),(343,101166076821556),(344,103365100077108),(346,1139543211977138389),(347,120409275465915),(353,2109625640725028670359478737354774),(354,1144040763551522910),(356,106115288719412),(357,101717106917416),(358,101717107744820),(359,106115288719400),(361,101717107744808),(362,106115287646248),(363,12544475102787488333876),(364,1540278906820091926),(365,391859898973102102),(366,127556502585384),(367,64076462910730026269016089),(368,864792845495762985),(369,864792843481686057),(370,419248647526212509642303481267949611925510),(371,563017030140936257),(372,117661570228367),(373,172882219708903692861479512153239513825312),(374,122112945055167462204842022),(375,6493974569610130808872),(376,1085491219013312552),(377,14093884498193162969135),(380,77379554463051970090590354),(385,4611978784842451255318),(393,10367633169960086642720),(399,2213847999418284032008),(400,3394583743570578186262),(401,139100906020916),(402,38388006967725399866794037),(403,115464222261430136812830767),(405,139100905906228),(406,990910679572750469),(407,138551351550005),(408,1148550411634589889),(409,1135011022429847605),(410,3210012724991399206937),(419,7748194943147316844747545991684140),(420,1059714759403681242915686227993),(421,968320103668424744),(422,119860794851527),(424,391859900516737049),(425,869295344537747508),(428,7748194939520539385906407246585900),(430,139104394575912),(431,17114325164),(434,563017030879060050),(435,628940642424331266672850813070),(437,257511175503594338563137994769),(444,6287762396230307252567783200038930),(447,572010484829167669),(449,3800276999706077560857),(450,16175145000),(451,15638257704),(458,77379554359467530467352616),(463,1459212463857246245),(468,6267579042081445970151137222295605),(476,124825649627337670323806215),(477,132506789404712),(478,139104396050596),(480,15827878425725476536345),(481,8377090783555639134359324038250583),(482,119997989129277147772559378),(485,103669226418631032005124134),(487,12101712692829194076185),(493,77379554359468629978980392),(494,52896666505286962776145960),(495,224306412503116),(498,11073388584),(503,114860939934234693262360653),(504,574460400068223070638363279400),(507,77380144799411771429888153),(509,257522661221262924919569956886),(510,23386858734979333717295105873043028931603302973493),(511,9445746397715736666272),(512,9445818456958974992544),(514,3023159),(517,633893310087629338279251009629),(518,8302034751047588905101),(519,108202698242201285713911849),(522,108211478896886720404004943),(523,4612118416224659619918),(524,139103791587368),(527,1860056472676393039),(529,132506654638189),(530,572019281996005463),(531,38387453493361539474432032),(533,131406270963916),(534,7637744768020833730696),(535,4169428084750654185497),(536,1076479072627450006),(542,4685936918815461326880),(544,1022608598670229526448183894038),(545,84122438541352),(548,34155475169369098644045873),(552,131957033582633),(553,33853465129440271045066768),(555,8191286718313780134033),(557,7261412157273295615087827338346542),(559,959370087005102132),(570,132504304910376),(572,89464680079549716725309476),(573,13208620918393929523287),(584,8560118009300698333224),(585,562197980314372827540376470963910386794500),(589,68626588210672242716571518999592427575),(591,1878069770600489020),(592,8523265061247782141992),(599,77380144655278989154451496),(603,76171182113325093094850600),(604,102762236869994881389019212),(605,4685981958660562739208),(606,8855477603455692341288),(607,2213847999418753818632),(612,7674624745369370665000),(613,4612122919274396745760),(629,129757875568680),(630,828752501658509364),(631,1135039063399112893),(633,72845344517507293060857896),(634,139103053717710),(644,12101573075742717452295),(646,8377402720568368475406257415856166),(650,1148550411231813822),(653,1148557008301686989),(654,17114587340),(655,14943393974161281957892),(656,9408771827179080302737),(657,8892402629995650220072),(661,792336938111085706143752126505),(663,19647369106217581253271556),(666,6491064353745087077183190768754694),(667,968391031631585332),(668,1139543209829146664),(669,500927715546568345096211052671966277926975),(670,10201079841),(672,51177813416251232398275582572271878185),(673,13577375657531822956585),(674,1950094376336465952),(675,139104395730996),(681,9335137992516583030937),(691,4685909879624235933721),(704,11843079940438380199941),(705,68625776815223275156389486424987459637),(706,38387896201692564689485856),(711,980559736975407674567556546601),(715,9335137992517053243545),(718,1139543211641413805),(738,1153061708514320574),(739,8322211925),(740,153935990169622),(744,1144046262788145329),(747,4686036006804564664405),(770,3800277004653611393031),(778,1013427027905290373),(786,563009332754137141),(789,8191210156572640805006),(799,1022627332334852472087108829224),(801,72846082639509208333557920),(802,423386195876323347),(822,3481897),(823,216055242866692),(824,218254266122244),(825,563000536660934709),(826,9335137992517187502225),(827,222652312633348),(828,3318039),(830,3514711),(831,1878069770264739893),(832,4685909894469455093830),(833,3800452665381587591190),(834,4612100396326377136164),(835,11843318661460032880688),(836,3468379737510031597590),(837,12101528030948404568089),(843,213858904293420),(845,1992356458997280194564),(846,4575283472122610548780),(847,3514653),(852,3514649),(853,3547417),(856,3318043),(858,2629917),(860,999920078253695163),(861,3547421),(863,3252517),(865,139103322218702),(867,3252519),(871,3449129),(872,257506036793989633953746829320),(874,3547433),(876,216060075294796),(877,217707194990636),(878,3579082725447983898646),(879,222105241501740),(880,224854020571180),(881,222657145061452),(882,3579091739247865626692),(885,37781330218940160975093792),(886,3579091739244912443417),(889,3547445),(890,279793189258058012312113192982),(895,3547447),(896,4169401061502011834393),(897,11843278096073809510408),(899,93091088409850748072157190),(905,3547457),(906,26374619235),(908,3252549),(912,3318087),(917,3481929),(918,279807698139001511263187812377),(920,1445724206037172277),(921,119861063303365),(922,217709342736460),(923,100615582834820),(924,38388006882169101574660118),(925,689131017068421252),(926,140202833862860),(927,1720444884026400827),(929,1044929682556952708),(930,563000536660975669),(936,14020088513050473570349),(938,9445818439364976771232),(941,191870819483724),(942,10884840028978163105798),(943,1044951674131873844),(944,14648255077280829849604),(949,563003285104500784),(953,19647258416744840498020384),(954,9445872482560236773521),(955,3383655),(957,3449191),(958,314470019275912664308439752745),(960,77379554463060768196919446),(961,34155954870293305429254226),(962,4685909893919564873760),(963,572019281996030039),(965,1153061708514443439),(966,4132561614353581309996),(970,3481969),(971,1139534415212847257),(973,1139534415213011077),(974,15237573608719084118071),(975,12987016787981905698841),(976,3136320334185749331972),(977,12101573076292473487368),(980,3394583752916427022344),(982,631425892711071205986291589145),(988,59485062437019034444321240645766553604),(1000,4827787959666002072814074915397640),(1002,7969822186296535294004),(1005,141295700901952),(1010,463918594066292761),(1015,1540287703718486098),(1016,77380144655278989490118816),(1018,1720444885033271358),(1019,1540282755446382614),(1020,127554959867956),(1021,28412966809682178847457288),(1022,169328817659957),(1024,3383639),(1025,3383607),(1026,18740379517029239962648584),(1027,3416445),(1028,3121505),(1030,1261055728110796825),(1031,14093884496544566927422),(1032,140754468872412),(1033,3800421139083744714774),(1035,13023973324872827199510),(1036,38388006895679900658098201),(1037,689126068594417713),(1038,1540282755446104086),(1040,29017429787056134108291097),(1041,3383679),(1042,117108257251477),(1043,10268893316),(1044,3121521),(1047,169330361245749),(1048,8302007711854148894856),(1049,12953575596),(1050,7969862735735947444360),(1051,623994323909180582197724250245),(1053,2892061),(1055,990910679572750388),(1056,463921344993206294),(1058,10805313600),(1062,186923486994517),(1063,3542202753600629358668),(1065,101715093749800),(1066,1148557007965921332),(1067,1878051627853119541),(1069,314473646385412920766806753312),(1070,1013423728363749521),(1072,9663881225),(1073,19647332212727234408218646),(1074,3416405),(1075,3579091739247865643088),(1076,29319919527919614859722784),(1077,3514721),(1078,3579082717203525869585),(1079,34155733495837676966060064),(1080,2629941),(1081,3449173),(1082,15237582622516415488022),(1084,9445872500154771898583),(1085,101715093651496),(1086,62568921720526574835605640),(1087,7969822202790015082632),(1088,1148550411231920273),(1090,314470925933212746498435309600),(1092,132506990731460),(1093,279807698139001511263657599014),(1096,1855545175393943584),(1097,3320765255823988736044),(1098,9445881489759491457177),(1100,38387195238940657437827113),(1102,29319919473864323361013792),(1103,103064763508823717417771046),(1104,3416373),(1107,29319919505397767626555414),(1108,1153061709319758037),(1109,3136315816840482070533),(1113,3579082728199984545824),(1114,3514709),(1115,123709488152729),(1116,1396163717401862163),(1119,1787959290313760772),(1120,1148557008301629628),(1121,9445881507353825247385),(1122,127557644099636),(1123,72846562326919316090921136),(1124,139104395993301),(1125,115465033918152339079282710),(1126,31435871731117794429165575),(1127,31435023104301719850500104),(1128,563017030878814261),(1129,4612235508163488948274),(1132,1711437685778554933),(1133,176475643224114),(1134,15570600045),(1135,118761551200389),(1136,314474552304843223513463930918),(1138,139102718173389),(1139,11437553318590417354790),(1140,1855518784765788192),(1141,38385793119740276106379296),(1142,4686035991409254129712),(1143,563017030140698686),(1144,2531625),(1145,38387453493361539474243616),(1147,628941247698974383220416757902),(1148,169330361204789),(1149,33854018585810625662386222),(1150,3449175),(1152,314473646385412919117069566022),(1153,3449161),(1154,31435650401719606072344584),(1155,31435650392705809076453384),(1156,31435650401713008331194376),(1157,38387896201690914952200230),(1158,3837283093786831036424),(1160,3320792278522472734724),(1161,1135039063063625924),(1162,139100905914420),(1163,1589839394113216572),(1165,37783433305410893599178784),(1168,2793801),(1170,1396149973036736550),(1171,855785096552194183),(1172,106115557081140),(1173,1139543211977121945),(1174,186923486978130),(1175,1711437685778513980),(1176,37782916796576829731733536),(1177,29319919527907518889558048),(1178,1540331684183597138),(1180,9445602257235134111805),(1181,222105711386670),(1182,37781330218939061262123040),(1183,2398355985748044693536),(1184,1585329197751697440),(1185,11807303351597028188185),(1186,37783433354935644885319712),(1187,38388006945207401125904416),(1188,222105442885678),(1189,3514697),(1191,194065949990920),(1193,1585329197751713809),(1194,9445746394417134698656),(1195,8560027909267785482325),(1197,63474551769304308966083993069517905969),(1198,12101573072442370629640),(1200,138552692613170),(1201,11806425149670160670752),(1202,38387564200843729392836625),(1204,101165002956852),(1205,4612172457769041264657),(1207,15385147558010427047996),(1209,2576145826757475129045494648143920),(1210,279807093712985204193264795680),(1211,4611924736697107095560),(1212,1481731011212910628),(1214,2695449),(1217,229254349103172),(1218,139102986404013),(1219,292768063860973590),(1220,3579082725447983898632),(1221,139103791587492),(1222,4685981958660562739248),(1223,139104395731121),(1224,684594977820909623),(1225,1022608598670229528097451335705),(1228,292766964349476889),(1229,37783101318059662709833774),(1230,2398355985746635202568),(1231,1892406),(1232,2398355979149565435926),(1233,1585320401457348685),(1234,14943123725194264461318),(1235,4706090994732311239536539808825369),(1236,127557644353669),(1237,15237402456538739040278),(1238,4612194960922160341014),(1239,38388006873149807557795872),(1240,1927609366165815349),(1242,68010047175509187411091508),(1243,12101573075742046683204),(1244,34155954870293305093259286),(1247,594278926303732231058777817224),(1248,76473450484232698465886397),(1249,33854018585804027250196524),(1250,4685765761687045447728),(1252,1261055728782073881),(1253,14906410425564845760544),(1254,4686035991410395086913),(1255,1441220604597764121),(1256,309514329740872973494287368224),(1261,10920981424784978264089),(1262,12101573063096387575833),(1263,124825649627337670324174870),(1265,22817726549),(1268,1892478),(1270,8781695123054638997543),(1271,572025877857714236),(1272,169329153204277),(1273,14093884496544566927454),(1274,186925366026322),(1277,4685909894469455093782),(1278,38387490413869084560539692),(1279,4169256928720676110353),(1280,38387564200843730735120406),(1281,15237479035876493942822),(1285,124826276857169123924820030),(1287,77380144799408473029337248),(1288,1049457474728665236),(1290,1153027619828146228),(1294,106115691372716),(1295,11006746693),(1296,140754468872380),(1301,15905955972),(1303,13208364209916567281702),(1305,1261061227816607769),(1307,111225861386506744732450857),(1308,29319919473851127208026134),(1309,8191183131675536392342),(1310,1540284404982276118),(1313,139101174472878),(1314,138551150108725),(1316,972894627769163909),(1317,7969952807728964640901),(1318,869295895434543257),(1319,1720444885033402430),(1320,1085491218207932468),(1321,118210050556051),(1323,1396149973036507155),(1324,1761334),(1325,1585336894333083680),(1327,869298094457782324),(1328,1139543209829400736),(1330,108202698242201285109932073),(1331,1153060607123636412),(1332,14967038156),(1333,14094708658021262041135),(1334,294034540509158277072276471140157080543268),(1335,972895730905170073),(1336,37783101264013717529878553),(1337,208915598639163),(1338,5839167541),(1339,33852284393686771224117264),(1340,1540300897656692758),(1341,1540282755446136851),(1343,14611406643272297988128),(1344,1720444885033271343),(1345,108210298305266000844955695),(1346,11437553313092724973609),(1348,1720444882952609847),(1349,89464532510094128935411720),(1350,12101532530699875459097),(1351,3579087227949844643884),(1354,108312969494662),(1355,153934379614233),(1356,31433842382078812268707848),(1359,1720444884026351671),(1360,1153060609002537133),(1361,106692389562949135944310825),(1362,572025878662799413),(1363,1148557009375428796),(1364,1819489987478298665),(1365,257511175503540295367743766536),(1366,38387896273750158593155097),(1367,10921224649951181832200),(1368,272378244514514778272236494870),(1370,972895730703843460),(1373,10920936392636995239961),(1374,9445818439365111021713),(1375,38388006895682650913603616),(1377,1824027674583752780),(1380,1585335794821480513),(1383,19647332235249081641074710),(1384,117107988676660),(1390,1720444885033402462),(1391,1148557009375371469),(1394,7674764375102713897012),(1395,51509674068472335329081600336944316420),(1396,1585320401457127441),(1397,7674638256168252850309),(1398,119860794867909),(1399,71946229990064425484256049839284043780),(1400,1585329197751713884),(1401,193520556818449),(1402,62871669684270893737582734),(1403,562177046109385386655877040620124123095110),(1405,1540298698834763798),(1406,1139543211641413806),(1407,1153060607593250989),(1408,314470017836872967925283364886),(1412,1612350795918622799),(1413,14093884491596093440062),(1414,279807698175895011507852148768),(1416,139104395993308),(1418,309514329740872988338164072470),(1419,9408924951217289167001),(1420,11364063645848260018229),(1421,1261055728110870553),(1423,132506721820724),(1424,117110337478708),(1425,1540348727217864726),(1428,1842020078028251140),(1430,124832954492946065127809046),(1432,28412966764657727915630614),(1433,1855540226450571272),(1434,1932092074602209302),(1435,314473948506191866878059012134),(1436,4612122917624860639254),(1438,959370085729984564),(1440,1585335794821365785),(1441,1261061226339966998),(1443,38387195238940657437827097),(1444,562996688168853554),(1445,42207532655818064223487422742362464392),(1446,15101321420),(1449,8302034753247350751377),(1450,1153061708514320559),(1451,140203907473601),(1452,9408924968811622957209),(1453,153933305790481),(1456,1769967985911013454),(1457,1153061708313141438),(1458,140204712665261),(1459,911220587149068666456068571181),(1461,111233277801785856627122193),(1462,3210102802479961022486),(1463,68626588210671336022206808027711397910),(1465,226503422287922),(1467,7674777876553801015432),(1469,1387141674135789573),(1470,1013428677710028948),(1471,9445881507353825247377),(1472,14906410399175895490592),(1473,123709890928846),(1474,4612122914325856165905),(1475,115457101809195093984813111),(1476,1711436586065502273),(1477,7121289990348714901657),(1478,169333179719730),(1479,986407079945396372),(1480,193520556679200),(1481,11806488200064071442464),(1482,169333179736117),(1483,1148541614803255489),(1485,62871780490838325389951121),(1486,138554573168781),(1487,62871669742819887916654734),(1488,103366441467941),(1489,1148541614803345562),(1490,1153061706366836926),(1491,11437553318590417354774),(1492,122113314206227216806109216),(1493,93696436884977388666396697),(1494,13577312605488242237457),(1495,1135039063399170237),(1497,111225344864159681416273961),(1498,15680241429891399680048),(1501,1441205211435089980),(1502,990910129816936500),(1503,140204713058524),(1506,1441187617906696224),(1507,1153060609002791125),(1509,2576145821316349615496293224161321),(1510,572025877991956533),(1511,15237433991081509568534),(1512,8781695141206916644998),(1513,38386715538020300621275180),(1515,1044952221337305140),(1516,1585329197751697425),(1517,1153060607593275566),(1518,12138466567739165966416),(1519,1585320401322909713),(1520,1787976884513071108),(1521,37783433282871452972195881),(1525,131957436235919),(1526,139099831959604),(1527,6652887870845875657039992180015174),(1528,9445818456959444811921),(1529,72846082459332233862955144),(1531,9335065929424986906676),(1532,139103791587380),(1533,1022571721747150195295640870967),(1535,15237582624166085582910),(1536,1585335795895246880),(1537,1540282755446136839),(1538,77380144799410672119259281),(1541,140204713058492),(1542,102814404739219),(1543,9445746396616225054880),(1544,572010484829167641),(1545,563003285440004149),(1547,2089062),(1548,1139534415213011092),(1549,12101532534548031938567),(1551,571992890495377440),(1553,1540287703248216083),(1554,129756667355188),(1555,141304224686144),(1556,3800443658184346230809),(1557,1855540225779466248),(1558,13208440776058034995287),(1559,1059710829103454884412294357024),(1560,139653479407679),(1562,4649011904371877331020),(1563,69820078205663009455964185),(1565,7424129475846127265390361259204661),(1566,732948758678933967724783665156),(1571,9664471073),(1572,91819019935876),(1573,1139534415213011140),(1574,7464233777429770646554098381996108),(1575,436896997912608790),(1576,38386900045993434027507756),(1578,123709689569425),(1579,140754468700333),(1580,3210003715043231006745),(1581,119311306506264),(1582,38388007008275390376878105),(1583,4686035998008270037024),(1584,9371508992730026385433),(1585,17531416839961858464342022),(1586,13577312605487772336169),(1587,17531453724441157293981700),(1588,6287700499228342970042139849932804),(1589,1022632168259496368033604354070),(1592,8302021240249244057760),(1593,1783478785128718412),(1594,100615582687284),(1595,8744770122914773704864),(1596,3320796782121629925382),(1598,11437373172956055117849),(1599,37782252628212985899687982),(1600,1148557009375166637),(1602,1499222),(1604,14093884498193834369086),(1605,238045945315336),(1606,68725181440053),(1610,11400556238304780255240),(1611,8892344074404938391697),(1612,1540300898462031959),(1613,3800421128089433743382),(1615,65289853400915678338400403),(1620,6287861431433450082987026082316294),(1621,15237582618667923464254),(1622,11843381709105365966910),(1623,139104396042404),(1624,37782510923167361879416857),(1626,1477237858623922246),(1629,12987079847173117673559),(1630,1387177409069375541),(1631,1950127362490687541),(1632,1860043276791988246),(1633,84931097580054907558871062),(1635,13208364209916567019527),(1636,2576123542324171682469133957726216),(1637,4169401060401896169480),(1638,15436669071),(1643,14093884496543895789647),(1645,12101532530699741241369),(1646,61147023387114284788241597892563255342),(1647,11806425149670295044137),(1650,126457864577158),(1651,14093884498193834369118),(1653,1950163646374445088),(1654,9408911458013143376062),(1655,1819524072808636460),(1656,2089046),(1657,186923151433805),(1660,14020088496555651866684),(1665,9445746394417134674080),(1666,1261038134985170951),(1667,14093884496544365289527),(1668,9445746396066469290144),(1672,1819484489450373164),(1674,3800421122591674408982),(1675,16912228445),(1676,153934379556886),(1677,123324527485173324740878398),(1678,1589821250023456794),(1681,123708950913159),(1683,1783487578738401321),(1684,1783494178157273166),(1685,14020088496555383365692),(1686,1711436585126035507),(1688,1540298698364862486),(1689,169328347815977),(1693,33852284393686771224059920),(1696,869295895434543239),(1697,89466598545457872397262889),(1698,1819489987813892140),(1699,237713202851774116047855476780),(1700,34155954847771458531885124),(1701,37782363340203724858834988),(1702,936832844864520327),(1703,1139543212379734209),(1704,111225344864159681416372293),(1706,37782363362721722995687468),(1707,1585335794821341216),(1708,436899746758729736),(1709,72846562295392469364818062),(1710,1819489987679658030),(1711,940937797626638517488289628182),(1712,77380661375799826956157078),(1716,77380144799408472895103136),(1717,169333179719716),(1718,1499238),(1719,12101573072442370629649),(1720,12101532533448654258181),(1721,855787294971756698),(1724,1013430326977396884),(1726,1711436585461579821),(1728,1441220607819128849),(1730,122609976647877),(1731,8855504620655411175476),(1732,16911933493),(1733,61148402781633676157055795820556550224),(1734,111225861386506744799559727),(1735,4685765761687045447712),(1736,4686035980413466746912),(1737,8302007711856162185364),(1738,1499262),(1739,421971072087625417400454733424663906689046),(1742,1085491219885859020),(1746,93694038664121072536961028),(1747,2089014),(1748,520000640667206122528221163232086347407368),(1750,391859901187940377),(1751,13577366650331427348521),(1753,11364257326464519020594),(1755,218254735982601),(1758,314466089934844941143284047916),(1760,1585336894333091919),(1761,1032469801378655070058145005574),(1764,1589824000480477237),(1766,11806488200064608370720),(1767,10134659209),(1770,1062977070039736526),(1771,16980295892),(1772,117108257235078),(1773,1441220604597706769),(1774,314473646385417427662821318694),(1775,314473646385417427662821318697),(1777,1531274456545738758),(1780,132506654711860),(1783,11806488217657465602103),(1785,1585320401457242144),(1786,1080993668377641093),(1788,1035927981531652233),(1789,7708226811039982178460666365280301),(1790,636368282696950539571294249095),(1791,139101174472756),(1796,4612122914325856165920),(1800,4686035998008270037009),(1801,15237582629114357489719),(1802,8191223667918795579534),(1804,228702780858390),(1806,1878051627853266950),(1807,2576175538829833561151154302672940),(1808,4611924736697107136520),(1809,2576175538829759688598220207218732),(1811,4612122917624860950560),(1812,1585320400987480096),(1813,18790686737),(1814,6287861432944607357505312550699014),(1816,124825428261902436262141993)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2612791 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12440ddc3870375 0xe2c5c5818703ca 0x25443e89be830f 0x1fc0c38a4306ae) (w 0x1f24039828301e6 0x1f5c104814d02ae 0x1f8c3f48005000e 0x214c1a586110142)) (q (w 0x12120c3c7dd000a 0x29bc25284f51b0a 0x128c10d420981e6 0x16a43be83370412) (w 0x3cc0b2860d0fce 0x1f7c62d87e90afa 0x29642478005020a 0x14041cc8bca8413))) (q (q (w 0x109c4598b0d09f6 0x378a14fc57d0896 0x370439388b50a12 0x1ff46e488570de2) (w 0xd3e55185288697 0x1304097898503f9 0x115c1f4809507ce 0x13dc56181470296)) (q (w 0xd2c17e8949069e 0xd1414f81570f92 0x1f9c2d4877d066e 0x3cc2be844b000e) (w 0x18f4492429f800a 0x33cc6f18c4d0336 0x1bdc3c888b509f6 0x215c37885291b82)))) (q (q (q (w 0x15f422587fd1b92 0x11f449080348337 0x252444987210732 0x150a01ac305062e) (w 0xd21a5ca85080a 0xd6201ac4fb0a02 0xe643b184691046 0xd4372852910ce)) (q (w 0x15f4225819b062e 0x59414f40358696 0x1c24780350aca 0x82452c861d000a) (w 0x61c05087e90fc6 0x30422140358fba 0x41424780ea830f 0x18440dd40eb800a))) (q (q (w 0x53431b86630726 0x5dc0f284911c12 0x1cc003831b0d0a 0x2e143e48283000a) (w 0x1f8c3f587e90896 0x1f24141807f0142 0x214c07587df170a 0x1fac22587dd000a)) (q (w 0x3ae3f487e3006a 0x322466b8dbd0fad 0x1f9c30880a313e6 0x208c30686130896) (w 0x1f8c3f588d90f56 0x1ecc3ca8daf0afa 0x1f8c22587eb11b2 0x1fa401a80eb0142))))) (q (q (q (q (w 0x5646c780a0806b 0xd452c80a3861a 0x3cc10d40358fc6 0x339c19b84f7116e) (w 0x188c3d588231912 0x1f9c30487ed0c26 0x1e5c3f58173000e 0xa0c0f240eb800a)) (q (w 0xc6c30680ea8337 0x1fa43ee87970fd6 0x1ba44f840eb800a 0xd425587e90b06) (w 0xd407580a1000a 0x29643f481c10fce 0x2e543eb40358c1a 0x52c1bb8a2081d7))) (q (q (w 0x41462d84a5199a 0x59453080f3091e 0x239401a8a69000a 0x316c3ee8035184e) (w 0x123c00281050fbe 0x3cc55287ea81e7 0xd2079c7d70fc6 0x6ee00287dd0a72)) (q (w 0xf340398b850f91 0xed41c2856d0922 0x24b46f185ff0346 0x5dc4398dc108fa) (w 0x1a143d887650ef2 0x1fac18d88d9093e 0x1c42982850376 0x1f8c3ee8035000a)))) (q (q (q (w 0x15b41d787a08347 0xe741cc85ff006e 0x1bc445a847d125a 0x215c3fe86f70ef2) (w 0x309c51040378516 0x15ec01b82fd1b12 0x1c07981a3033a 0x1f9c3eb87e3006a)) (q (w 0x167201bc60d0142 0x184401b40f389ea 0x1f5c11c87fc806f 0x198420087df0636) (w 0x1fb43098173006a 0xdc3cb87eb0c12 0xde30887dd000a 0xda0d1c159183d))) (q (q (w 0x32fc3db40a38146 0x1fac050830d125e 0x1b0c0b38a0e8377 0x12ac01a865b0b2e) (w 0xdc00381bb000a 0x1652c80a30fc6 0x1b54481879516d5 0x1e3b787670ed2)) (q (w 0x290c419826b0725 0x332a01ac6310652 0x8a40e5403782a6 0x19fc3b240a38332) (w 0x6ee18785330333 0x22dc4aa8d030699 0x9ec1b9420982ce 0x79c6fc84908437)))))) (q (q (q (q (q (w 0x8e61ce87a88453 0x90612085f91215 0x1e1c3f3805d1a2d 0x143f087ed0fd2) (w 0x163420f8bd284f7 0x2e3446883350dd2 0xa2c30984d309ca 0x69c3f5829f8636)) (q (w 0x1fa43f6827b0fc6 0x1f7400287e10f96 0xf3c4be8e2a8653 0x1f9c1d881c10f92) (w 0x2bda1a7c0050fc2 0xec42d4877708f6 0xa3c1cf83c486b3 0x1cd438c8b8d1ad6))) (q (q (w 0xd64374872509ca 0xec421284b50a0a 0x143f087e70382 0x6cc01243618fda) (w 0x1fac1aa83610372 0x11c416787e3034e 0x944f187de804b 0x1f9c0e083590e82)) (q (w 0x1f2c00287e10c1e 0x9ec3f181a70fd6 0x9616787e90fda 0x1f24430814f020d) (w 0xca401287d6820f 0x1e1c3f140258fba 0x1f8402e81a70fce 0x4b4006427b800a)))) (q (q (q (w 0x51c007809107ce 0x34c594814b10ba 0xca4661810a8653 0xec4272834f07be) (w 0xca600287e10fce 0xfe41f68bdd1969 0x103463b841086c3 0xca400f83a108ba)) (q (w 0x7e3f184c7069e 0x31e40be897900bd 0x36c06b8b290876 0x1f7c25888130a92) (w 0xd541b083df003e 0x1f8c27b84b5108a 0x16a41d884250fae 0x131c3f387e50f0e))) (q (q (w 0x1f7413d87eb0976 0x18c002857d0fc2 0x1cac60d401f8f96 0x1a9c0be839f0ce2) (w 0x3884085831f051e 0x17e38c831b00c6 0x5f46b588f10351 0x1b1c02f80db1652)) (q (w 0x134c272873507be 0x159414f847100c6 0x15f403187ed0976 0x17e00287e10fd2) (w 0x7c02f81c70fbd 0x1f7413d87eb0c26 0x143f487e10fda 0x240200fc7cb004a))))) (q (q (q (q (w 0x139a012c3b70a0a 0xd8425a85050eb6 0x171c3c383b1084a 0x1f9c0e085a90fc2) (w 0x143f087eb00ba 0xa345c6405f8fda 0x7c20d4c30f02a2 0x1b8c0a881a910e2)) (q (w 0x8c03c83e68353 0x139426981a88047 0x1fb400f805f0f96 0x23e424b41a98fd2) (w 0x23f400287e1075a 0x14141d48add0f7e 0x17c18781a90b5e 0x1f843f687e9003e))) (q (q (w 0x9ec3ee401f800a 0x17e3f687e90fd6 0x5440f8828d11b5 0x1094282805f0dc6) (w 0x1743f387e90f96 0x1fb400287e10fd6 0x36345ff878e8353 0x357434e8cef0892)) (q (w 0x1b8c0d4830b05fe 0x1094282805f0382 0x1fac02e87e70fd2 0x6a63f680050fc2) (w 0x252c3c78d51136d 0x71e223877f0eee 0x1bc40d286a90eb9 0x326c14d80db01ae)))) (q (q (q (w 0x1f2c00287e10a7a 0x6941a0893e834b 0x1f9c0e080cf0a7a 0x1f843e587e900ba) (w 0x2243c941a5800a 0x6920f8c2611766 0x15a430081f1061a 0x6a422381c70ade)) (q (w 0x7041d885a90b8e 0x1fac02e87e700be 0x1f843e587e90fda 0x2d345a9405f800a) (w 0x17c2818424834b 0x1fa43f5805d0fce 0x17e00287e10fda 0x1bcc3f3860f01d5))) (q (q (w 0x17c30986230f6e 0x1bd2075c01f0fda 0x94c06e8345032e 0x3ac18d805e8353) (w 0xa640df8a3681d7 0x1f5c16382cf05ca 0x18040ca8337045e 0x28bc64480d301ba)) (q (w 0x277c3ca8c23185a 0x20043bb88230772 0x1edc3d587b30de6 0x7042d486130c46) (w 0x141428183b10aca 0xc6c00287e1084a 0x17c07587dd0f96 0x3ae3f487ed003e))))))) (q (q (q (q (q (q (w 0x1edc37f8bab133d 0x143f0830f125e 0x82c63141bf8fda 0xee4517860105c6) (w 0x16a461683590e7e 0x1fa40df81c10fce 0x1e543bb86f306d2 0x1eac41183270f66)) (q (w 0x1bfc5d587d70e26 0xc3c00f892f0f6e 0x3ac3f687cb00be 0x1eb200fc0050fc2) (w 0x1f8c00287e1098e 0xb3c3ba405f834e 0x18c355880d0fae 0x2504483876f10c2))) (q (q (w 0xec40a9844b00be 0x69c3f381c10fc6 0x1f843f587db00ba 0x1f7400f86370fd2) (w 0x316202fc7cb000a 0x181c00f40eb8a4e 0x71e0318e20837f 0x365a0dfc1bf0fcd)) (q (w 0x2df20f8c0dd0516 0x182c00f420b80f2 0x136463f80ea845f 0x34c2075c4fd09f2) (w 0x37402483490cfa 0x94e00287e10762 0x1bf4403867d1abd 0xc640f8899b0dee)))) (q (q (q (w 0x13f40758253060e 0x78c0d080dd09f2 0x15dc00287e10762 0x9ac522839081d7) (w 0x2e5c5b18ba50b9e 0x17c30e884506b6 0x1f2c3eb87e50aca 0x196400287e1037e)) (q (w 0x131c3ee801f0fc6 0x17c0df87d701d6 0x1f2c3f4801f0c6e 0x6fc12987d681d7) (w 0x1f2c00f863700be 0x3ae02f831b01d6 0x2c8c3ab86f31719 0x374145805f01d6))) (q (q (w 0x1f2c3eb80050fc2 0x2d2202fc22f037e 0x32343ef40eb88ce 0x17412687ea837f) (w 0x17c3eb87cb0fce 0x326a0f8c0050fc2 0x7c400287e101ba 0x182c02f87d70f96)) (q (w 0x180c660401f803e 0x1a1c1ba405f8d42 0x1434487e083e3 0x2d5c56f83e6845f) (w 0x54c11784ff0fda 0x1f840d387e30116 0x1f7400f87cb000a 0x184c62e87ca8117))))) (q (q (q (q (w 0x1f9c1d8808b0fd6 0xff2117c0050fc2 0xcdc26384610316 0xcd4024858910c2) (w 0x184c18d88d11c42 0xa2c33087eb0fda 0x1f9c3e587e5050a 0x93600f80050fc2)) (q (w 0x2184083805f1c41 0x42a083c0050fc2 0xb3c0318e2100be 0x1f8408382890206) (w 0x1f5c3e58005003e 0x8bc3f18845049a 0xec404587eb0fba 0x1fb400287e10fce))) (q (q (w 0x1f8c5c1888080bf 0xc6c0838c5902a6 0x1f2c002801f0fc2 0x17c6d3801f16ae) (w 0x1f9c1d8808b0fd6 0x17e00287dd0fc2 0x1743f58c610f95 0x181c02f80050fc2)) (q (w 0x11842fb408b80be 0x234443085890207 0x1f2c145801f1c42 0xa1430987d70cc2) (w 0x1743f583bb003e 0x41e002801f0fc2 0x1f2c3eb828b038d 0x181c08387ec838f)))) (q (q (q (w 0x1f8402e87eb038e 0x22c3f1860f000a 0x24e202fc7dd00be 0x31f43fe8661050a) (w 0x1bc43f188451042 0x1f5c59a8cb10dfa 0x171c3e587dd003e 0x3652045c0050fc2)) (q (w 0x1f842e384d513f6 0x102c3fb4107800a 0x1a84432880108ee 0x19842578d190d46) (w 0xd5408387e3108a 0x17c3ef84670116 0x143ee801f0fc2 0x309c107405f8f96))) (q (q (w 0x2afc6ca408b850a 0x1fac18d84dd02a6 0xd54069801f0116 0x1f2c02f80dd0fae) (w 0x22e00287e10fba 0x2af44e084f51021 0x10ec22685950f92 0x7c6138153121a)) (q (w 0x17c06e87d706aa 0x143f083b10fba 0x22c2bd87cb00c6 0x31cc08a41078fce) (w 0x19c445088010e56 0x111435186a10d4e 0x12fc486810f02fa 0x18c1d8831b02a6)))))) (q (q (q (q (q (w 0x1f2c00287e10af6 0x22c08387eb0fce 0x1f2c02f80d701b6 0x30da045c0050fc2) (w 0x1743f5831b09ba 0x41e3e580050fc2 0x1ddc3dc408b8116 0x1a84300817d02f2)) (q (w 0x53c7158977097e 0x45618d857b00c6 0x2fc464b80791699 0x4543e4885d1706) (w 0x1fac00f86610f96 0x1f843f383b1034e 0x1e43214115800a 0x12bc307811480f3))) (q (q (w 0x22c3f188450cc2 0x1f5c1aa80d3003e 0x1f843e5805f01ba 0x3652045c7dd000a) (w 0x3743eb84d50d02 0x1f841d885c70f96 0x1c1c2b64115800a 0x1d2c30087790de6)) (q (w 0x138c4f18b4910ae 0x15ec2e384670636 0x1f8c4228661095e 0x7c3f383b1022a) (w 0x3743eb835501b6 0x1f743f087cb00be 0x456002808b0fbe 0xc6411e8445068d)))) (q (q (q (w 0xeb460988671046 0x21340f584ff0e82 0x71e2e3846709aa 0x53c3e482890205) (w 0x138c31282df0b12 0x171c23387cb0636 0x198400287e10fbe 0x1fb40e387e3003e)) (q (w 0x159425086070afe 0xd5404587df022a 0x17c06980dd0fae 0x17543e580050fc2) (w 0x10aa02fc7dd003e 0x2f1c2f785f7013a 0x200441787ee8117 0x40e35186a11142))) (q (q (w 0x1d8c2a28cef1955 0x26946db8a7f0ede 0x57c27f8103021e 0x365464d80d701b6) (w 0x17c64d80dd0fae 0x1f8c00287e10f96 0x40e3f181070fce 0x1ac433b8129002d)) (q (w 0x1fb467785030676 0x2284388860b1286 0x35c35186a90fae 0x38ac4ce80dd01b6) (w 0x1743f3830d1936 0x1f240ad88610fc2 0x375c27884f70cea 0x1f2c00f8103000a))))) (q (q (q (q (w 0x125a083c7eb00be 0x1a844508801105e 0x2345a641158d46 0xa1c33a80b70ba6) (w 0x13c0b584610316 0x454715810f0f92 0x326c06e87d70c16 0x13c43e5805f0a7a)) (q (w 0x7c081865b1bae 0x1fac02e87e70762 0x23608380050fc2 0x1f8429e8115021d) (w 0x18c3e5805f000a 0x1f9c1d88107011a 0x143f087eb00ba 0x250c6aa405d8f96))) (q (q (w 0x140c282892f064e 0x1a844118807061e 0x228415386a90e22 0x1f5c6ca808d8d46) (w 0x1429e87e118b2 0x17c02e830f0f96 0x26c434f813c816f 0x140c282873509ca)) (q (w 0x2c403d8d95061e 0x5ac23082871b6e 0x43c3e480d7009e 0x7c05b8e2b0212) (w 0x1f8462c87d70206 0xc3c3e580050a7a 0x43a058c05f00ba 0x17c3f0853d011a)))) (q (q (q (w 0x2c4031805d000a 0x31646d3408d8f96 0xc3c00287e10a7a 0x1fb43e5805f00ba) (w 0x20bc49a408d811a 0x1a8c35088a11002 0x14f462c810f0fae 0xc3c3e580050fc2)) (q (w 0x2c6046805f00ba 0x2b742c485a70a45 0x15143db87c50c42 0x19142c2867719de) (w 0x14c046830f0a7a 0xa1c081846100b2 0x2c4031801f10c2 0x184c00287e10f96))) (q (q (w 0x12c202cc05d00be 0x2dfc1b185211706 0x1f5c069816b1102 0x1f8429e8c591662) (w 0x17c02e830f000a 0x2c44308461011a 0x1643f686550f96 0x2cb200fc103003e)) (q (w 0x14c43b787630de6 0x143f087ed09fe 0x290c1c740598896 0x22540b2835b04d6) (w 0x214c02c805d8ca6 0x1663f587dd003e 0xa642378e2d133d 0x208c40e84991196)))))))) (q (q (q (q (q (q (q (w 0x1d8c37f86f31002 0x229c29883b30ede 0x1fb43c384ff0fce 0x17e22580050fc2) (w 0xa2c046cd15182d 0x143f0860b0fae 0x16602c805f0163 0x262c0d781b501d9)) (q (w 0x17e1c381b90ae6 0x15cc41381d10239 0x5941c381b900be 0x16602c87e880bf) (w 0x2de3eb81b31499 0x15cc06081b50019 0x17e0dc838700be 0x36cc2c486291b15))) (q (q (w 0x1e3c65d84c7006a 0x169c43a86e90ec6 0xe1c20c883300be 0x7c3f5844b1bae) (w 0x143f087870fce 0x10cc17440358fd2 0x20cc01a80ed91ee 0xe1c0dc88270832)) (q (w 0x1e1c3f3814d0a4a 0x1fac6eb805d0fda 0x1fa400287e1003e 0x1f7402c88530516) (w 0x1e1c3f380b7003e 0x1fac429805d0fda 0x143f0801f0fba 0x2a2463340358fd2)))) (q (q (q (w 0x20044118bcf14f6 0xa2c0bc817d16e6 0xfcc5e9405989fe 0x16c0e687a304b2) (w 0x2a2465d858f0ec2 0x1e5443582bd14f2 0x2004411866d0e56 0x1ba437786f11006)) (q (w 0x15f41d680590542 0xa8205bc4ff0516 0x12743ab86f300b2 0x143f084ff016e) (w 0x34543f389e90fd2 0xd400287e10516 0x1663c38d6c806b 0x1f5c30580b78fda))) (q (q (w 0x1fa400287e1006a 0x20d44128124806b 0x3e43ee410382ca 0x2bf2083c0051bae) (w 0x17bc04585c308fe 0x263c2ca88890afe 0x1a0c08ac7e70213 0x49600287e11bae)) (q (w 0x7c092815d0fad 0x49600287e109fe 0x56e145819d07f5 0x41c09280b10fd9) (w 0x1f743f58035184e 0x23644048af0806b 0x1f84058c4ff09ba 0xcca092c7e9000a))))) (q (q (q (q (w 0xe3c5f582770c56 0xd6c0b2864d112a 0xbc5ce8df48317 0x7c063818d074e) (w 0x34745ec40c78c3a 0x3404887c902ae 0x51c0a580c1024e 0x13740638827023a)) (q (w 0x13dc063c7e9003e 0x1da42d68130831b 0x1c94395880713be 0x112c02783d70e4e) (w 0x63400287e10762 0x181c3f487e70382 0x4943f6835b02ca 0x1f7401a801f10a6))) (q (q (w 0x1f8442087e68263 0x181c3ef84d5000a 0xd409287ed0262 0x200457d8622824b) (w 0x2bc43b28763100e 0x143f087e909ba 0x23ea092c035024a 0x29e4540841d1346)) (q (w 0x21d44358b23093a 0x1eac3da88011046 0x1fb427f84dd11b2 0x2c5c098c0050fc2) (w 0x49414285d5003e 0xd43ee801f10a6 0x1d444148dae824b 0x1f8405887ec831b)))) (q (q (q (w 0x1f5a0d9c7e9000a 0x182c1d8815b82b6 0x15f400287e10fce 0x6cc30381c78fd2) (w 0x1fb20e6c035024a 0x74627b84ff0662 0x1d8c31083ef0a81 0x2f8a0f5c7ab0dd2)) (q (w 0x107447d89c309b2 0x200443a8a3d093a 0x1ce41a2834303d6 0x17544f4828b0c26) (w 0xa2c68a87e703a2 0x1f8400f82d10fae 0x182c0ad41eb800a 0x1fb43f383b10af6))) (q (q (w 0x143f084ff03a2 0x13740ab8b1482b7 0x4c458b82890f92 0x7ac0ad801f0baa) (w 0x4940e680050fc2 0x1faa01ac7dd006a 0x9ac521405d80ba 0x3752092c38f0726)) (q (w 0x172c0a581430986 0x4c652186290496 0x174421b84350295 0x17c09281310716) (w 0xe1c20c883301da 0x472076c1651bae 0x3b43f341259bb2 0x1743f487ed0f0e)))))) (q (q (q (q (q (w 0x149406987eb0fc2 0x1fac29c8005003e 0x7c42980350fba 0x50e63c8d488263) (w 0x13c0398c47120d 0x13740a187df018e 0xd6c225801f02ca 0xec43f481c10366)) (q (w 0x13f427c84f70fce 0x1e0a063c0050fc2 0x50e2258529122e 0x1fa426e87e7018e) (w 0x6cc30380050fc2 0x1f7400f88530262 0x1f8401a80e101be 0x1bcc14d40c7800a))) (q (q (w 0x1fb430988d282af 0xa2c0638285162e 0x7c429813109ba 0x182c0d940c78fba) (w 0x496039812482b7 0xdfc70887df0f92 0xa1458b87ed09fe 0xd5416381b102b6)) (q (w 0x1f740b280c70fae 0x7c429803501a6 0x31e09880050fc2 0x13fc2be800712a5) (w 0xf9a003c0050fc2 0x26142cf81fd056e 0x21f452184f50c66 0x5943f58dd71696)))) (q (q (q (w 0x162426389728263 0xe041c4862f0c62 0x1fac2928131049e 0x1f843f6857d0896) (w 0x88c31741318fd2 0xdec57f84f5085a 0x4c41be883306ee 0x31c06980070f92)) (q (w 0x7c3ee803502ca 0x143f687eb1bae 0xe5c48240078fd2 0x4642438489098e) (w 0x13fc003804f0236 0x1fac6eb801f0fda 0x15f422580050fc2 0x3582003c0c70fd2))) (q (q (w 0x4c63298b651152 0xd40b280d3000e 0x1fac6eb801f0fba 0x91c08a4007800a) (w 0x1f843f58dd70ec6 0x2d2c52141cd800a 0x9020e8c289157a 0xa2c1d8857b033a)) (q (w 0x3cc22c8b7683d7 0xa246eb81d11066 0x91c1cb8c2a81e7 0x1f9c24485750762) (w 0x4642ca81090116 0xa24079804f0236 0x13fc0e68af30f92 0x59416887d70fda))))) (q (q (q (q (w 0x375c29287e1003e 0x2bf2079c0050fd6 0x2d5c28e84f50f16 0x1c61380f315be) (w 0xd43ee80c701a6 0x1e00287eb1bae 0x12546b781570e5d 0x4b439940f38516)) (q (w 0x26a42b0800d0213 0x114409b829702ee 0x46e3f4857d0fce 0xec42bd82471665) (w 0x32a20e6c44d00c2 0x1bcc41182971512 0x188c3db87ab0dfe 0x13fc30984dd03a3))) (q (q (w 0x1f5c07080df0fda 0x143f0801f05a2 0x15ec09b8b18841f 0x137430387e70762) (w 0x7c16887d7041e 0xd406380050fc2 0xde2003c0070fba 0x36a209bc2971512)) (q (w 0x1ba437788230cda 0x2f8402d817d0542 0x13fc26d84cd0e6a 0x1ba40e18296841f) (w 0x15f420f84bb131a 0x96464a8d328387 0x2f8436f805b02fa 0x83c39a86e30c36)))) (q (q (q (w 0xd426d84cd0386 0xd2c002857d0fc2 0x208c09b41c3818e 0x1dbc3b186ff0de6) (w 0x13fc1a581c315e2 0x1f8401a80df018e 0x4c43f64137800a 0x1f7400f8165026e)) (q (w 0x375c3f4803501a6 0x1f8209bc0050fd6 0x1405bc7e9016e 0x4dc3eb860b0387) (w 0x244290811a826f 0x3cc0a3814b0f92 0x1f9c1d8814309ee 0x143f087e901a6))) (q (q (w 0xd6c00f81650c0e 0x19cc3ef40f389ba 0x2c43f684dd01e6 0x1fa406380350fba) (w 0x2c609b80050fc2 0x4dc058815b0fad 0x5945308d168163 0x13fc30981d1003e)) (q (w 0x1fac07080df0fda 0x1f8400f816514c2 0x13dc0e640f3800a 0x1f2417b87e7028e) (w 0x1d54144827f0c0e 0x3cc32b8b1706b6 0x1f84069801f02ca 0x15ec48440f3800a))))))) (q (q (q (q (q (q (w 0x5743f5411b8762 0x1f5c26e81378fba 0x1c05887dd01e6 0x50e00f8035018e) (w 0x6546b6857b1405 0x208c3fa8337058e 0x184c0a186230f56 0x7c3f684ff026e)) (q (w 0x1f5c00287e101a6 0x31c00380b101e6 0x1f5c30587dd006a 0xd43ee80b101e6) (w 0x1b8a003c007018e 0x252426d84cd189e 0x214c1a580070266 0x1f7416887d70fd2))) (q (q (w 0x1fb400287e1003e 0x29ec1bc829c806b 0x1bfc37988010686 0x13fc3b78763102e) (w 0xd465d40b18516 0xd2c00287e10162 0x1f5c42987ed0fd2 0xd600f87dd05a2)) (q (w 0x14c4371841f0ec5 0x4cc4a484db099a 0x1c063c44b09fe 0x214c3f687e90696) (w 0x7c3ee82d10fae 0x346a079c0050fc2 0x7244ae839b0572 0xde433b805b120a)))) (q (q (q (w 0x2a2410186e10dbe 0x1b5441189030f2a 0x1d8c3b387690dfe 0x112c27f8cbb0ede) (w 0x38406f834b0afa 0x1fa401a80f30287 0x143f087ed000e 0x1f7416887d710a6)) (q (w 0x20cc3f84035803e 0x1f9a079c59d15fa 0x116419b8d4f03d6 0x1fb400287e1157a) (w 0x1f240e6811482b7 0x309c07984f502b6 0x1f7c27f800705fa 0xb443eb81650042))) (q (q (w 0x143f087ed10a6 0x362401a801f0fba 0xd141754035800e 0x31c09984db099a) (w 0x112c27f8305062e 0x1f843f480c7800e 0x17a079c7ed000a 0x21d424e85a70756)) (q (w 0x1f9c01087df003e 0x1f8427f87e90f0e 0x3b2010c801000a 0xd43b1802101a6) (w 0x14943ee87870fce 0x1fa40798cbb003e 0x8600287e10fda 0x8601081b30fd5))))) (q (q (q (q (w 0x41c3f5831b000d 0x1643f440218042 0xe345508a1c80b3 0x1f7414287eb184e) (w 0x843eb80b70636 0xd4002800705fa 0x1406387e08043 0x50c058405f8fda)) (q (w 0x1f84003805f1976 0x843f6834b000a 0x29846c440218fd2 0x1f7400f81650042) (w 0x1f5a010c035000e 0x4da01ac0210386 0x843eb80350636 0x71a010c007003e))) (q (q (w 0x594303813101a6 0xd60028dd7003e 0x1f743f5801f10a6 0xd402e405f8042) (w 0x1f743f5801f00be 0x375c5338b570042 0x1f7400287eb0fb6 0x8431b800705fa)) (q (w 0x68c003c0070636 0x1643f640218fda 0x143f080210fae 0x13fc6568bba806b) (w 0x1760488dd880b3 0x58c03980af023a 0x14c412787c90876 0x1c243b1837115d2)))) (q (q (q (w 0x17e3f684ff1956 0x7f454a80c11819 0x165420c83bd0ab6 0x6c40ca8a030aea) (w 0x3c416982c70356 0x1f240b181248163 0x6c4058876315d2 0x1f9c02f8337058e)) (q (w 0x1f7c3f580f10c1e 0x564186837f18be 0x1f843f684ff000e 0x1f5c1698035000a) (w 0x46a01ac01f0042 0x1dca02fc061089a 0x1a6c33c817d1552 0x67c301846f01c6))) (q (q (w 0x20045018b230fde 0x8427f801f020a 0x16419d857b02b2 0x143f08035061a) (w 0xf7a058c7ed000e 0x2645c88a5b1c52 0x2660ac87090ec6 0x35b205bc1090915)) (q (w 0x1f5c3f680990162 0xd400287e10042 0x1b439d4021800e 0x17e0b0805e806b) (w 0x30ec1c388dd0bc1 0x1e241cf89b70fce 0x5dc63986d90e32 0x1e5443582a11722)))))) (q (q (q (q (q (w 0x1c4440188a11206 0x1c24385870d0e1e 0x8431b826506ea 0x1c3eb830d02b2) (w 0x143f084fd09f2 0x1ae41f3406d889a 0x2f6c62b85c503fa 0x193c3c58adf154e)) (q (w 0x1714675876e8133 0x26426384f517be 0x1b43f440b18c9e 0xc340ac80210162) (w 0x1b627b8471000e 0x1fac26e819917bd 0x1b6003830d00da 0x1fc0a5827906bd))) (q (q (w 0x7f203fc1630122 0xf9c231812f0992 0x51c04a848b0746 0x31e0b184570296) (w 0x10b401783a308c5 0x9e42648083030a 0x115c27a80c6805f 0x1cc0b1802f06be)) (q (w 0x1f24001807f1bb2 0x149401084f700da 0x1f840038a750fbe 0x2da017c01f000a) (w 0x58c22b814709ea 0xe5c5bd83d2816f 0x131c639848b0ce2 0x240c43585331722)))) (q (q (q (w 0x1c2c38687111142 0x2b3c1b780e1092a 0x3405980b7066e 0x112c03f8dd9005e) (w 0x56429280210fd2 0xc27b828b061a 0x1f7c03687c9003e 0x1f8400387d714ea)) (q (w 0x2e7c6404003800a 0xe422c8097005f 0x193c56f809909ea 0x13dc0108003050e) (w 0x1f7c03687c902c6 0x7c00287e114ea 0x56422581ba8007 0x214279407f89ba))) (q (q (w 0x8942c48930810b 0x132404181850876 0x25409781fc8107 0x115c0a5814707ce) (w 0x11645cd40b782c6 0x14cc41d813a818f 0x2bac054843b00f6 0x35ca054c127027e)) (q (w 0xd7c05b80a90292 0x1cc0b180850106 0x20e14387eb09ba 0x49c09d86b506dd) (w 0x52c0a2807b066e 0x13ca03dc09105de 0x4b40fe83e7010e 0x52c0a380950256))))) (q (q (q (q (w 0x216039816308ae 0x214054c337127d 0x20c413807b001a 0x137403f87e9050e) (w 0x58c00187eb065e 0x7c27b806d0f92 0xc340ac802106d2 0x1f5c53a87df0516)) (q (w 0xe00287e1000e 0x5fc09484cd0279 0x1b6c00b86bf0542 0xcf419c825b0cee) (w 0xdd453d8c030d62 0x1aec4008ba91776 0x1d943b187130de6 0x56422585310ede))) (q (q (w 0xcdc2e24017861a 0x26426384f51266 0x1b63278adf0a3a 0x1fac56481570edd) (w 0xc00b87e900da 0xa2c18681590042 0x1c3eb8a750fbe 0x30ea001c0050fc2)) (q (w 0x1a743c4817908f2 0x21ac6328b910db2 0x7c440186cf0f2a 0x1c3438787110ed6) (w 0x258c130857d0e12 0x5e18681590896 0x116404b8281005d 0x1f2427a81630072)))) (q (q (q (w 0x193c56f80b10132 0x234010402f8fbe 0xe614580050fc2 0x1b8c5f085811701) (w 0x4b41f383e918e6 0x49c6ec811d006a 0x115c0a581470122 0x13dc003830d02b2)) (q (w 0x143f084fd09f2 0x1ee069801f02c6 0x7fc30b817d18cd 0xd7c477893d0dd6) (w 0xe406f807b066e 0x1fac26e886d0f92 0x13f400b87e9005e 0x18dc00f84f709f2))) (q (q (w 0xa2c18681590042 0x1f843eb8a750fbe 0xda400181bd000a 0x5f45774017800e) (w 0x185c3b780df067a 0x2b2458a893313a2 0x1b43f584dd05ce 0xc00b886f0fd2)) (q (w 0x843eb8a750fbe 0xc340ac80050fc2 0xe010860b000e 0x56426e823710d1) (w 0x47c02e80ae800f 0x1f7a00bc0f102c6 0x3764090402194ea 0x12b40b9882703b2))))))))) (q (q (q (q (q (q (q (w 0x1f7442987e3013e 0xe600f8003005f 0x1fac0028bcd0fc1 0xc3f187dd034e) (w 0x181c28c818a80db 0x1f7c03687ed0cb2 0x69c00f88530072 0xe600187e30fba)) (q (w 0xbc178838502d1 0xccc10c822110a6 0xe540d383db05ea 0x7c01c8661050a) (w 0xbe3ee80030fc6 0x303c04e8c5508c9 0x1faa01cc4f10aa2 0x1fa46848039064a))) (q (q (w 0x1f8c256833f02ce 0x313201cc01f0006 0x10ec4db85db07ea 0x1414392878f0a92) (w 0x16a45ff84f70a06 0x45c3f382c50382 0xe4332861d09e2 0x1fa415187df095a)) (q (w 0x141b487e102ce 0xcfc00187e3003e 0x1f5c01780398fda 0x2e940aa80a880db) (w 0x230c62a83e70f92 0xc341458d0907fe 0x1f7c256851902ce 0x1f8c00287e114ea)))) (q (q (q (w 0x52a03dc01f0006 0x36043e480910c92 0x376465e88a10e16 0x1fac3eb802f023e) (w 0x209c0b385190ca2 0xc3f184ad065a 0x464243407f803e 0xc3f184ad00fe)) (q (w 0x237c4134083803e 0x1cc46c04085823e 0x376404280730f92 0x20c2638b831a46) (w 0x12b40b3830d0fd2 0x7c3f08a750fbe 0xbc03d86510fd6 0x1f8c03687d7000a))) (q (q (w 0x327c22140838006 0x59c196807f104e 0x7c00187e3095a 0x484038882680ff) (w 0x2e0c6918dd9010a 0x12b403d808300fe 0x59c3f48a750fbe 0x1401787e10fae)) (q (w 0x1b400187e3003e 0x15446078aec80db 0x30d43b0407f9a12 0x137c2678d291002) (w 0x171c65e87450dd2 0x1ba440082d88107 0x171c2338cbd0106 0x2fcc02e82948107))))) (q (q (q (q (w 0x59c256828700e6 0x35a46848d9c80bb 0x59c256865516b2 0x25c5c18548810b) (w 0x1cc5f9805d0282 0x5543e48461050e 0x1fac04287ed1b22 0xda43eb81671256)) (q (w 0x1f8c256806d005e 0x171a017c01f0006 0xbc02ec7df01d6 0x1f5c14580050fc2) (w 0x364c0c3887e805f 0x1f8c25682d302ce 0x1b600f802f0006 0x1f8403682a30fbd))) (q (q (w 0xbe0178d95000a 0x2d346388dfd014d 0x2e0c1d0807f0e66 0x348c5c1848500db) (w 0x1f7c25681731bb2 0x1f8c00287e114ea 0xf9a046c01f0006 0x47c0a38b8f040e)) (q (w 0x1dc00482f88133 0x34242a78c550076 0x5cc08f809906fa 0x261058b4d095a) (w 0x348c5c1806d0919 0x1f7c256808d0012 0x1f8c00f817314ea 0x143f0802f0006)))) (q (q (q (w 0x188c70f88b88013 0x5f424985e30bca 0x63440187950f6e 0x1ba437786f314da) (w 0x1f243fe8263089e 0x48406080350636 0x143f084ad0206 0x7c0b9802f0afa)) (q (w 0x1f8c0d387eb0c26 0x69c00489610006 0x1f5c14580030fc6 0xe43ee40098fd2) (w 0x263eb87ed0012 0x2401780f50379 0x7c00187e3095a 0x1f8c25680f48077))) (q (q (w 0x3602036c01f0006 0xd445087c90e16 0x1fac09080c1197a 0x1ec32881671062) (w 0xc3f184ad0fd2 0xec03687dd003e 0x6a004c7d70012 0x2402e401b8762)) (q (w 0x1f5c14580050fc2 0xcb426380488013 0x1f8c25686130636 0x69c3f5801f0006) (w 0x209c4b080030fc6 0x69c00f87d70516 0x6fa01dc0030fc6 0x69c3f587d700da)))))) (q (q (q (q (q (w 0x1f8c004803b0fda 0xe43eb403b8006 0x209a01cc03b0fba 0x6f400481671496) (w 0x1f8c256802f0076 0x20a024c01f0006 0x1243ef84671156 0xec3ee80390c6e)) (q (w 0xbc3f0800901a6 0x1f5c14580050006 0x190c5a683f68013 0x12b40b980398cc2) (w 0xee00f80030fc6 0xc3f18167003d 0x376440d89c48093 0xc3402481230242))) (q (q (w 0xbc01d87dd037a 0xc3f184ad0fae 0x228465e406d803e 0x2e9c2a986f70fd6) (w 0x7c01d87dd0092 0x34c14580030fc6 0xee00487d700da 0x7c00180850fc5)) (q (w 0x26004803b0fda 0xf2c2398c9918f1 0xee1d88467113e 0x17200dc57b0035) (w 0x1f843eb828b0012 0xd5405d4009800a 0x1f8c00482d102e6 0x1cda02ec01f0006)))) (q (q (q (w 0x24c43f805d1492 0x12b4004817305a2 0x17600f80030fc6 0x26dc19683970439) (w 0x10ec5d987931206 0xb142d484f70a92 0x1f8408b87e708a2 0x1f8c256802f0afa)) (q (w 0x14024801f0006 0x1f7c3f6805d0fba 0x1fc242406d8fd2 0x1f8c256806d0cca) (w 0x174024801f0006 0x1c4c295406d8fbe 0x24bc3c087b7066e 0x2e0c27887eb0cca))) (q (q (w 0x12b4004806d098e 0x98400f80030fc6 0x1f741868049005e 0x1fa43ef87ed00ba) (w 0x182c004801f01e2 0x143f08a750012 0x1b60c9855e80bb 0x143f084ad0041)) (q (w 0x8600187e3003e 0x1f8453a87df0072 0x1f8c024805d000a 0x74a01cc01f0006) (w 0x24bc54584d309ca 0x208c40386cf05e6 0x251c384870b0e1a 0x1f7412f81551bb6))))) (q (q (q (q (w 0x1fac18d86130072 0x7c53a87df0aa6 0x1742ea80030fc6 0x1242bd80050fc2) (w 0xbc03087ed0fce 0x17ac03640398f92 0x5c51580870812 0x3046ec80351a9a)) (q (w 0x1854602802f0012 0x7c02e8461034a 0x69410580030fc6 0x17401c84610042) (w 0x293a00bc0030fc6 0xcdc41184390b4e 0x217404b87ab078e 0x2e0c4978d230a2e))) (q (q (w 0xc6c0788017098e 0x29d43ef85530fd6 0x1fb402480050fc2 0x2402e803908c2) (w 0xe00f80030fc6 0xe001860f0011 0xe001860b0011 0x16a44118bfb1911)) (q (w 0x11bc00a866e800b 0x240c3f786c5136e 0x1d8c3b388010c7e 0xec448485310066) (w 0x3502004c44b0aee 0x244dc40158362 0x241a004c9b901ba 0x1c3200bc4d9088a)))) (q (q (q (w 0x13e4265401f8112 0xbe5b789aa8043 0x75a019c1530781 0xcfc6838a0b0c32) (w 0x2d8a01ac5a91046 0xf9a01cc65906b6 0xe141de40498226 0x2b0c6f986e280bb)) (q (w 0x564036cb9114b6 0x136469583d080ef 0x244006407b888a 0x20e14288c680ff) (w 0xd72043c8790411 0x7dc1b3408d8006 0xc064827c8127 0x332402a80e48133))) (q (q (w 0x28442f8824f10c6 0xbf449d82b10cf2 0xc19f857b033a 0x1804718870880ab) (w 0x89c02a88eb1bde 0x340598a5303fa 0x2ad408083ab19ca 0x15ec0ce848f02b2)) (q (w 0x10c45f687dd0fce 0x18243f6807d0fae 0x2c06481050b2a 0x13d430680990a6e) (w 0xc254817b177a 0x98419f821a80ab 0x5643eb80550fd2 0x2fdc3f1800b0fba))))))) (q (q (q (q (q (q (w 0x18343f380990af6 0x5ec03e86090fda 0x1fac30880030952 0x24545aa84f480ab) (w 0x2763278c0b177e 0x1dbc4e187131725 0x14b420983110602 0x131c27a893311e6)) (q (w 0x17ec0e7409f82b2 0x16142e1870913da 0xbf448a8def03f2 0xc0ac833f09fe) (w 0x1f9c2bf809f0c66 0xcfc2ca85d509fe 0x5ba04fc0991132 0x280c08e86cb009e))) (q (q (w 0xcdc163819502c6 0x31d439b82cd00b2 0x1f9c02f87c90af6 0x16600184ff0c1e) (w 0x27c3eb845f05fa 0x17e00180990192 0x1f9c61881591139 0x1fa4130844b0f0e)) (q (w 0x17c27f86370132 0x17c04e87ec80bf 0xc04547409d8006 0x5640f889750622) (w 0x29e6128826813f 0x24541af80950296 0x4c27b86330656 0x4e001815902c6)))) (q (q (q (w 0xdcc5e2852f08f1 0x14cc3b787130daa 0x27c2c48013098e 0x16ac2d687c902b2) (w 0x6c445805b00c2 0x9842be83b1033a 0x2743f480990896 0x17c3f6860b0fae)) (q (w 0x17c3f68c170006 0x13c441f40138fc2 0xc00987e3095a 0x2c3f580550fba) (w 0x34c12440138006 0x18cc24182b080ab 0x1204080405f8006 0x30c065800d09ea))) (q (q (w 0x4c3e5409d8006 0xf9402e87e8813f 0x274318405d8006 0x159a04ec0030562) (w 0x27604e80a985fa 0x272057c0cb11bd 0x1f5c1f286370cce 0x1f742ea85250c22)) (q (w 0xc3f5809f00ba 0xb54155405d8142 0x1fac02e809d9bfe 0x85202ec00307ca) (w 0x16242aa81e9049e 0x1c22058c00307ca 0xbf41b78b0100aa 0x7042d480b100be))))) (q (q (q (q (w 0x54419f860d0fce 0x11c3f487dd0fda 0x30c00681d50096 0x312c15a80270c12) (w 0x30643cd84f1094e 0x27c3eb805d0fc6 0xc3f583e50c22 0x57c5d0838280ab)) (q (w 0xacc17080a90006 0x1fb404f87dd0026 0x15430687e70c12 0x4d43f3405d94b2) (w 0x1fa43f6833f0c1a 0xad4304853d0fae 0x1f7402e87e30c22 0x27c02a87eb0026))) (q (q (w 0x17e001854680bb 0x13ec26d87991899 0xebc3808ccb0066 0x112c2d4819d0e5a) (w 0x1fa43f380630afa 0x1f2c0d387e300be 0x1fac02a805d0026 0x1f5c0d387e302a6)) (q (w 0x17400987cb0c22 0xce050860d0fd6 0x30c13783f10019 0xe1459089150646) (w 0x1fa4165823504e6 0xf945a387870fae 0x264c44840558006 0x32bc1c387d70fd2)))) (q (q (q (w 0x57c02a87e70c1e 0x15600183e509fe 0x2c8448a80fb1475 0x1f5c165823502d6) (w 0x109406787c909ee 0x1fa43f381c112ca 0x17600184f11622 0x27e00183e50561)) (q (w 0x2f42d382ef17a1 0x245458081af04da 0xf943a1809f05fa 0x2fe430787d70372) (w 0x27e001816b070e 0x1d0c006809100c9 0xf9404f80c31342 0x5ac1c38bf90372))) (q (q (w 0x1f5c19f89ff0f92 0x13c458887e90c1e 0x1f5c06e853d0006 0x1543f1805d0c1e) (w 0xcc3f080130f96 0xc8c00840558fd6 0xe143278c0b0116 0x30ba008c0030b2a)) (q (w 0x28cc36e86a909b6 0x13e46d3815f01ba 0x112c0af800909fa 0x12cc60b80110fd2) (w 0x1f8400987cb0a4a 0x1543f687eb0066 0x1a842e440098fba 0x1f9c0e083b1005e)))))) (q (q (q (q (q (w 0x1cf43eb860701ba 0x2efc28d860b0fd2 0x243f184f10ca2 0x4c3e580550fda) (w 0x1f743f580330fc2 0x1444a78a7e8013 0x460af806309fe 0x1f5c028c7e5182d)) (q (w 0x4402ac7ed0c16 0xcc3f080130f96 0x1f8a008c0090fba 0x1763f580111192) (w 0x1774152820d12c5 0x16a4281870d0f26 0x19c3f384250112 0x18c25d82610c1e))) (q (q (w 0x261a032c0030afa 0x1943eb80dd067e 0x1f2c01987e108e2 0x1743f482610026) (w 0x1f9a032c7dd0012 0x258c303870d0112 0x1fb446082fd0a7a 0x1fa4130857d00ca)) (q (w 0x2400887e300ba 0x4c3e584710fba 0x263f580330fc2 0x215429884ff0fd9) (w 0x1b7435584c70ede 0x112c06e81531466 0x3e411a87e90fae 0xc0d387e31bfe)))) (q (q (q (w 0x1f9c06e899e8023 0x112c27f87871472 0x1fa40a9805500bb 0x69c3f1801100be) (w 0x1f2c3f587e10012 0xf72004c0330026 0x79c114849102ea 0xa143308401118a)) (q (w 0x2641f2860d070a 0x1f2a008c00305aa 0xc52840138132 0x15600587ca8067) (w 0x19618a8159135d 0x332045c00909ba 0x22c3ee409f8b52 0x55404987c88153))) (q (q (w 0x1fa418a89af029a 0x15ec04f834d199a 0x1f43f381b7094a 0x131c30687e30102) (w 0x12a45de853702f6 0x2430986370566 0x2a400987e10006 0x21ac56440818fba)) (q (w 0x2427f8b870f86 0x25c07440938fba 0xf1c2638d5b135e 0x59c5a68d230a92) (w 0x1f9c06685a7062a 0x1154256848f0c26 0x2a600181b707ce 0xdac4b581770845))))) (q (q (q (q (w 0x2c618a815504be 0x7dc1b385e7014d 0x2c43e48097018e 0x2d342a78549098e) (w 0xacc0548de902ce 0x115419f80090c6e 0x3245be81b707ce 0xc04987e3095a)) (q (w 0xc540aa89ae8153 0x29c10840b18012 0x1f2404b80c70bce 0x153c2a484c70162) (w 0x1f9c6f48167169a 0xacc22a80a90af6 0x2df40db83e70c6e 0x24c3f184ad0192))) (q (q (w 0x2c43e440a78006 0x303c2a784c718aa 0x29c3328167169a 0xf9c00486370c3a) (w 0x12b40648b7d036e 0x1f7400180930fc6 0x4e3e580130102 0x12628b850f0091)) (q (w 0x4e00180550025 0xe1c27584ef0ac1 0xc1f280090c3a 0x794135892880ab) (w 0xc02580470556 0x12e1d38836808f 0x1c24040c8030a19 0x246a049c19d1776)))) (q (q (w 0x16ec2fc878916c2 0x15ec3bb8bfb14ca 0x224a053c3b11c4e 0x1eac3928bc500f6) (w 0xcf419c80a70e12 0x1c71384fd0126 0xec418a815909ba 0x175400587dd0af6)) (w 0x78006 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,53),(2,8376949640861219667228851161317431),(3,4888439562217849366338746855120937),(4,1745020),(5,12953264180),(8,72846082635005607900790824),(9,117106511634456),(10,869295895434289192),(11,37782769222615993046794248),(13,31133049948863736691630088),(15,794788941092945255378238906393),(16,4612122917624860868640),(17,123709689602254),(18,38387896287281850008354895),(19,139103321989175),(20,31435023095294520595759112),(21,127557577244821),(22,16979255381),(23,68626588210671336022206808027711332374),(25,132506252222648),(26,562204626454351757259446804476935977574455),(27,508960090381033480),(28,140203706294465),(29,1416238894687010322729906078759689236550664198),(33,14363033724),(34,8892371079507343696007),(35,549710667369937279619911704616),(36,1085494518890619093),(37,623994323909257143391389548677),(38,80274080735272),(40,1148465737426608153),(42,1080990918457663528),(43,15090697708021584494617),(44,3712059811855218249579464780906537),(46,38387564173822130018058265),(47,16980517057),(50,4686035998008135917623),(51,100609676443681),(52,55617340003327623834951720),(53,84121834545192),(54,1824151371655159840),(55,7010591510955440504872),(56,84121834528808),(57,84122371432488),(59,1824151371655159873),(60,8892344070555909496992),(62,118207768879236),(63,80274080784516),(64,1022569908321378652671854321702),(65,72846562326919316090921000),(66,1148550411231862937),(67,9445872500154570563737),(68,1042376948950021310358063751193),(69,959336546128371767),(70,16980516904),(71,8560118003803140194344),(73,2109625643746900475020284843712553),(76,14295441448),(77,309517653216830649460676886550),(78,1139516819603095592),(79,314473646385417427663022645289),(80,1761406),(81,7748766923128263027132948168384520),(82,89469218397417267832061960),(85,62871669612198455084646532),(87,118761551077428),(90,7139717699349154110614489920798752),(92,43525498938700157164159001),(95,84122639949876),(97,117107988783156),(98,84122639835188),(100,117108257234996),(101,117107988668468),(102,314473646274736963220765335593),(104,13577312604388730921039),(115,5699671573179162246248421732483104),(119,68010047175509187746734120),(122,1148549861476073665),(125,12282159236),(126,14429642884),(127,31435871731111196889522198),(156,1032278),(184,53332018405381),(193,574460400068223072287630721064),(196,6936804518167793008680),(199,11611185204),(200,11074052148),(205,58337459945912690623447080),(212,38387564128768541961035801),(213,100617059360808),(214,96218475716648),(215,127005338427432),(216,100616522227752),(218,127004801294376),(219,1013430326977044532),(224,15435964521),(237,1761382),(238,9664602193),(239,8597011484801921089576),(240,54500619714577705487965698365321691152),(241,31435871731111196889497625),(242,6789194543930004275240),(243,8560118009300832780328),(244,8560081975006121230376),(246,4103783585772611692340683768748980268020596761),(247,69824827531324),(249,1085495067840979108),(250,192968183365676),(252,38386863053417298511839264),(258,32946549349754469469339697),(261,123709353992340),(265,12819341489),(271,124826276857169123924754470),(276,574473698252265859756737200168),(277,940940827135494306750597283905),(278,33854018585804027250221100),(280,8620910540316525224013882622099503),(281,69521425955105634350530710),(282,103366374359080),(284,3394583733124747821061),(285,574473698252265853157117050920),(287,69824827531329),(298,4686035991409254129696),(307,1085491219684565185),(309,106114751782952),(312,101165338501172),(313,101165002293288),(314,3837359664329499344904),(319,132504104681649),(321,106114751537192),(322,132504104607784),(340,846777896022474804),(341,103366442385460),(342,4685864854624353656887),(343,101166076821556),(344,103365100077108),(353,2109625640725028670359478737354774),(356,106115288719412),(357,101717106917416),(358,101717107744820),(362,106115287646248),(363,12544475102787488333876),(365,391859898973102102),(366,127556502585384),(374,122112945055167462204842022),(385,4611978784842451255318),(393,10367633169960086642720),(400,3394583743570578186262),(424,391859900516737049),(425,869295344537747508),(428,8377090783555639188407467436204119),(434,563017030879060050),(450,16175145000),(451,15638257704),(480,15827878425725476536345),(481,8377090783555639134359324038250583),(487,12101712692829194076185),(495,224306412503116),(498,11073388584),(519,108202698242201285713911849),(522,108211478896886720404004943),(523,4612118416224659619918),(530,572019281996005463),(535,4169428084750654185497),(542,4685936918815461326880),(544,1022608598670229526448183894038),(552,131957033582633),(553,33853465129440271045066768),(557,7261412157273295615087827338346542),(559,959370087005102132),(570,132504304910376),(584,8560118009300698333224),(589,68626588210672242716571518999592427575),(591,1878069770600489020),(603,76171182113325093094850600),(604,102762236869994881389019212),(605,4685981958660562739208),(606,8855477603455692341288),(629,129757875568680),(630,828752501658509364),(650,1148550411231813822),(655,14943393974161281957892),(666,6491064353745087077183190768754694),(669,500927715546568345096211052671966277926975),(670,10201079841),(691,4685909879624235933721),(706,38387896201692564689485856),(711,980559736975407674567556546601),(739,8322211925),(747,4686036006804564664405),(770,3800277004653611393031),(822,3481897),(827,222652312633348),(837,12101528030948404568089),(843,213858904293420),(852,3514649),(853,3547417),(863,3252517),(871,3449129),(872,257506036793989633953746829320),(874,3547433),(877,217707194990636),(878,3579082725447983898646),(879,222105241501740),(881,222657145061452),(886,3579091739244912443417),(895,3547447),(897,11843278096073809510408),(905,3547457),(906,26374619235),(917,3481929),(926,140202833862860),(943,1044951674131873844),(944,14648255077280829849604),(949,563003285104500784),(955,3383655),(957,3449191),(962,4685909893919564873760),(965,1153061708514443439),(966,4132561614353581309996),(970,3481969),(974,15237573608719084118071),(975,12987016787981905698841),(1000,4827787959666002072814074915397640),(1002,7969822186296535294004),(1010,463918594066292761),(1018,1720444885033271358),(1020,127554959867956),(1021,28412966809682178847457288),(1024,3383639),(1025,3383607),(1026,18740379517029239962648584),(1027,3416445),(1031,14093884496544566927422),(1036,38388006895679900658098201),(1041,3383679),(1043,10268893316),(1049,12953575596),(1058,10805313600),(1062,186923486994517),(1063,3542202753600629358668),(1069,314473646385412920766806753312),(1070,1013423728363749521),(1074,3416405),(1077,3514721),(1085,101715093651496),(1090,314470925933212746498435309600),(1103,103064763508823717417771046),(1114,3514709),(1115,123709488152729),(1116,1396163717401862163),(1119,1787959290313760772),(1121,9445881507353825247385),(1122,127557644099636),(1125,115465033918152339079282710),(1126,31435871731117794429165575),(1127,31435023104301719850500104),(1136,314474552304843223513463930918),(1139,11437553318590417354790),(1140,1855518784765788192),(1141,38385793119740276106379296),(1142,4686035991409254129712),(1153,3449161),(1158,3837283093786831036424),(1160,3320792278522472734724),(1161,1135039063063625924),(1162,139100905914420),(1165,37783433305410893599178784),(1171,855785096552194183),(1172,106115557081140),(1175,1711437685778513980),(1186,37783433354935644885319712),(1189,3514697),(1195,8560027909267785482325),(1197,63474551769304308966083993069517905969),(1204,101165002956852),(1207,15385147558010427047996),(1217,229254349103172),(1220,3579082725447983898632),(1224,684594977820909623),(1228,292766964349476889),(1229,37783101318059662709833774),(1230,2398355985746635202568),(1234,14943123725194264461318),(1235,4706090994732311239536539808825369),(1237,15237402456538739040278),(1238,4612194960922160341014),(1239,38388006873149807557795872),(1242,68010047175509187411091508),(1244,34155954870293305093259286),(1252,1261055728782073881),(1253,14906410425564845760544),(1254,4686035991410395086913),(1255,1441220604597764121),(1261,10920981424784978264089),(1262,12101573063096387575833),(1263,124825649627337670324174870),(1265,22817726549),(1268,1892478),(1270,8781695123054638997543),(1271,572025877857714236),(1274,186925366026322),(1278,38387490413869084560539692),(1280,38387564200843730735120406),(1285,124826276857169123924820030),(1290,1153027619828146228),(1295,11006746693),(1319,1720444885033402430),(1320,1085491218207932468),(1323,1396149973036507155),(1327,869298094457782324),(1330,108202698242201285109932073),(1332,14967038156),(1333,14094708658021262041135),(1336,37783101264013717529878553),(1337,208915598639163),(1339,33852284393686771224117264),(1340,1540300897656692758),(1345,108210298305266000844955695),(1350,12101532530699875459097),(1355,153934379614233),(1356,31433842382078812268707848),(1359,1720444884026351671),(1364,1819489987478298665),(1365,257511175503540295367743766536),(1366,38387896273750158593155097),(1367,10921224649951181832200),(1368,272378244514514778272236494870),(1373,10920936392636995239961),(1374,9445818439365111021713),(1380,1585335794821480513),(1384,117107988676660),(1394,7674764375102713897012),(1395,51509674068472335329081600336944316420),(1402,62871669684270893737582734),(1412,1612350795918622799),(1413,14093884491596093440062),(1414,279807698175895011507852148768),(1421,1261055728110870553),(1423,132506721820724),(1424,117110337478708),(1425,1540348727217864726),(1435,314473948506191866878059012134),(1436,4612122917624860639254),(1438,959370085729984564),(1440,1585335794821365785),(1441,1261061226339966998),(1446,15101321420),(1453,153933305790481),(1459,911220587149068666456068571181),(1461,111233277801785856627122193),(1462,3210102802479961022486),(1472,14906410399175895490592),(1473,123709890928846),(1476,1711436586065502273),(1486,138554573168781),(1489,1148541614803345562),(1491,11437553318590417354774),(1494,13577312605488242237457),(1495,1135039063399170237),(1498,15680241429891399680048),(1513,38386715538020300621275180),(1515,1044952221337305140),(1520,1787976884513071108),(1527,6652887870845875657039992180015174),(1535,15237582624166085582910),(1536,1585335795895246880),(1544,572010484829167641),(1547,2089062),(1556,3800443658184346230809),(1566,732948758678933967724783665156),(1572,91819019935876),(1575,436896997912608790),(1576,38386900045993434027507756),(1578,123709689569425),(1588,6287700499228342970042139849932804),(1589,1022632168259496368033604354070),(1602,1499222),(1604,14093884498193834369086),(1605,238045945315336),(1612,1540300898462031959),(1635,13208364209916567019527),(1637,4169401060401896169480),(1643,14093884496543895789647),(1645,12101532530699741241369),(1646,61147023387114284788241597892563255342),(1647,11806425149670295044137),(1651,14093884498193834369118),(1654,9408911458013143376062),(1656,2089046),(1660,14020088496555651866684),(1666,1261038134985170951),(1672,1819484489450373164),(1681,123708950913159),(1683,1783487578738401321),(1686,1711436585126035507),(1693,33852284393686771224059920),(1697,89466598545457872397262889),(1698,1819489987813892140),(1699,237713202851774116047855476780),(1701,37782363340203724858834988),(1707,1585335794821341216),(1708,436899746758729736),(1720,12101532533448654258181),(1724,1013430326977396884),(1726,1711436585461579821),(1728,1441220607819128849),(1731,8855504620655411175476),(1737,8302007711856162185364),(1738,1499262),(1746,93694038664121072536961028),(1750,391859901187940377),(1751,13577366650331427348521),(1755,218254735982601),(1761,1032469801378655070058145005574),(1766,11806488200064608370720),(1767,10134659209),(1771,16980295892),(1773,1441220604597706769),(1774,314473646385417427662821318694),(1775,314473646385417427662821318697),(1777,1531274456545738758),(1780,132506654711860),(1783,11806488217657465602103),(1789,7708226811039982178460666365280301),(1801,15237582629114357489719),(1802,8191223667918795579534),(1804,228702780858390),(1806,1878051627853266950),(1809,2576175538829759688598220207218732),(1811,4612122917624860950560)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2612791 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x305a03dc0031189 0x1f8c3f68009000e 0x984225876a800f 0x243f180070fd2) (w 0x1e001800b0fba 0x15f46c080610e05 0x64402540a784c2 0x192c42e88270222)) (q (w 0x1f5404b88c30872 0xf1c05387c918aa 0x18742b2819d08a2 0x12b400587dd0012) (w 0x348c04287e9169a 0x6dc064820b07ce 0x123c0038c170006 0x4c04c87ed19e2))) (q (q (w 0xaf40cb8d10800f 0x1c3e540138582 0x12e06182ae800f 0x2160018ad1055d) (w 0x1f8a04cc003015d 0x385403a408b8116 0x60c12180fd14d2 0x231424881fb06ae)) (q (w 0xb54142822903ce 0x414159808b0fba 0xf941c281f3000e 0x1fa405080030c1a) (w 0x176c27d8e228117 0x16a442d8cd71912 0x35f405080a78c26 0x1da440388230f2a)))) (q (q (q (w 0x13745a087650ec6 0x18340e087e702a6 0x243f1808b0896 0x105c313408b800e) (w 0x1494004855d0b12 0x16142d9870b100e 0x184c19f8aad06de 0x41429e83e5070a)) (q (w 0x443ee8315000e 0x1f9c04580090566 0xc3f087e90c1a 0x76a008c7e10142) (w 0x1c3098aad0b52 0x1f840508009062a 0x11c04240118022 0xc16a84a70a26))) (q (q (w 0x144c07e8232808f 0x2162928337108a 0x22c00880470fb9 0x4600183e50fc2) (w 0x189a023c0dd1685 0xc4c403876f016a 0xc5402386a30d56 0x246278b3909ba)) (q (w 0x1c00880dd02be 0x355c5f740478fc6 0x13dc01787250ec6 0x7043f383b11372) (w 0x175433486070896 0x20640af87ed008e 0x2430e847106d2 0x1f8c003801101ba))))) (q (q (q (q (w 0x11e001804a805f 0x23142488c4903cd 0xb540238385050a 0x1b72025c00307ca) (w 0x137402587e90896 0x1f8c01787dd02a6 0x1c00880dd0012 0x22e4d588e8805f)) (q (w 0x2e8c0978b1f03f9 0x14543c58b8307ce 0xcfc3f686550e7a 0x22a054c003066e) (w 0x41429e80dd062a 0x1c00880090762 0xe141f281f30152 0x26a045c003005e))) (q (q (w 0x162429e80dd062a 0x2a404587e709d6 0x414004838503e6 0xbc003801107ca) (w 0x116c310408b8006 0x17ec2ff846d0eee 0xc0c4e48b6d0d42 0x201c18a83b101ba)) (q (w 0xec40f181a11c32 0x22c3f481c10fce 0x1c00880dd0012 0x9942d38bb48137) (w 0x1f242b986a7089e 0x13c0268041021a 0x85c5eb81b503d2 0x162420385a5167a)))) (q (q (q (w 0xe1c275805505ba 0xf94004861d0136 0x1fa4008800701ba 0x41429e80030116) (w 0x13c0cd4041800e 0x1a84392810d079e 0x33b2027c00305aa 0xcdc2d387ed09ee)) (q (w 0x26ac4ef80051646 0x78c0ca804f1002 0x123c0e087e70762 0x154155404f81ba) (w 0x15600183e505aa 0x654141804d03c9 0xec40a781e30f92 0x1540e087e7009e))) (q (q (w 0xb5402580470fd2 0x4401780410fba 0xc003800907ca 0x137403280a08023) (w 0x1060a98a96805f 0x80422686e704d1 0x2aec0e5853300da 0x208c336876f0146)) (q (w 0x1a8435386ab0eee 0x15ec0ce815300c6 0xbc05084dd0082 0x332c00880070012) (w 0x1c0a9801100c6 0x1f840ed800909ba 0x12d41028944805f 0x2aac148842109ca)))))) (q (q (q (q (q (w 0x23ac06689af03f2 0x67418a8151067e 0x37743f440418c26 0x1043ee808504ce) (w 0x159425380630c26 0x24050857b033a 0x129c04c8011000e 0x76c3f0802f0fc6)) (q (w 0x169c709402f8fc2 0x37408687d10d42 0x1063098151067e 0x12e0a984dd134d) (w 0x340fe827f0089 0xf9c262812d025e 0x1242bf807b1706 0x1160018de91066))) (q (q (w 0xafc00683bf13d9 0x9fc69682fb0256 0x17d426385890702 0x11542e0854d0bda) (w 0x198403d80dd008a 0x1f8c0248a51108a 0x1f746f488330096 0x1f943f3857f0082)) (q (w 0x1c0088063005e 0x200c35188070012 0x2af2022c0030d42 0x2d6c3e4846115ca) (w 0x1f8c33080dd008a 0x1f746f488330096 0x1f943f3857f0082 0x1c0088063005e)))) (q (q (q (w 0x211403c80030012 0x1f8c03180410fba 0x1f943f3857f0096 0x24003802f0022) (w 0xbc3f287e713d2 0x172020c011000e 0x351c009404582a6 0x336c22380498dc6)) (q (w 0x2004220872b14f2 0x1a8435382591006 0x12ec06e8b1b1532 0xac2025c57d00c6) (w 0x12c0bb855d175e 0x1f9c30e8913072e 0x1143f1820b0fca 0xbc02087e90012))) (q (q (w 0x12e00180070022 0x2b9402585590561 0x3744d687dd0876 0x15f43ca8b6b0f92) (w 0x82c353866d0e56 0x1fa400480450fc6 0x1c008802f0082 0x93c57a404d8006)) (q (w 0x5dc0c786d1009f 0x35e41f380970562 0xa421d8ae5009a 0x82c4d688450fba) (w 0x2dac3e480450fc6 0x1fa42be80090f2a 0x1a9c336872b0082 0x3740088063021a))))) (q (q (q (q (w 0xa60018007005e 0x169c3208e230bb5 0x233c6d783ab0872 0x1a8441186130afa) (w 0x18c08686a70f2a 0x12412c8a9880ab 0xf24488849d0032 0xf9c04b8055088e)) (q (w 0xa41cb8d7918aa 0x1e5453c8b6b0f92 0x200c400866d0e56 0x11c408686a10d4e) (w 0x2d342be84bb01ba 0x1143f180630416 0xbc02087e90012 0x1cba014c0070022))) (q (q (w 0x15603180dd1916 0x1e5453c8a9f19b9 0x1a8435388011046 0x25c21c85a71636) (w 0xeac6bc8c5507ce 0x3744ee8a8d072e 0x15f403184bb0352 0x1760a787c9169a)) (q (w 0x63c2ab804f0149 0x2b2027c00302ee 0x158c5ce85a5042e 0x35e41f38097009e) (w 0x2c6c353804d0cda 0x1f2402a805d0876 0x82c0258029029e 0x11442287e30c3a)))) (q (q (q (w 0x1043f489ad00c6 0xbc06e80110012 0xe6c0244029800e 0x12653c88cb1b4a) (w 0x8e1f083e30045 0xe6c2ed863d0ec1 0xd0c5e9899b0b1e 0x6a44ee8daf0092)) (q (w 0x29e42be80630976 0x7fc009404981ba 0xf40a583371066 0x10ec22380ab0dc6) (w 0x2440118b4d0092 0x1e5453c8b6b0f92 0x2004411866d0e56 0x3435086a71006))) (q (q (w 0xa406180cb1636 0x12ec02287e3108a 0x26b43ee857d00c6 0x4400480410fd2) (w 0xc003802f01ba 0xbc02880108027 0x1e00987ed000e 0x9744118795014d)) (q (w 0x2c343b187690f92 0x13742258c01142a 0x18743f1866302a6 0xc3f485a90c6e) (w 0x4e13089ce8023 0x79c0478213124d 0x8e00181b10596 0xa600182c914a1))))))) (q (q (q (q (q (q (w 0x1fb4166805904e5 0x18443f0845f05fa 0x2c3ee80c90c16 0xbe00180070fae) (w 0xbc3f184ad1b25 0x1c3eb80c9059a 0x1a2017c0030f96 0x1fa405c806f0426)) (q (w 0x542ba83850fba 0xbf400683b10046 0x8d40238b210fc2 0x1f9c1f282cb0c22) (w 0xbc00387d70c1e 0x32143eb40158006 0x1e343134023800e 0x15c3518313100e))) (q (q (w 0xf7c2ea831509ba 0x9d41d880171c4e 0x183c3f3857b0012 0x8c017801500c6) (w 0xc00387d700ce 0x5c21787e8802f 0x183c3f3802f002a 0x376a00bc0070fae)) (q (w 0x7e2bd825f003e 0x114c40384e519f1 0x233c35185050a06 0x1a2a01ec10d0ff6) (w 0x326420a81e10736 0x20043bb872b0cee 0x1a84353833b1552 0x43c4ce8999121a)))) (q (q (q (w 0x7c01e80d701b6 0x18c0048471062a 0xec401780150af6 0x19c30787e70046) (w 0x175400b80070fae 0x1c3eb8d950006 0x2243868012802f 0x11c400b87e904c2)) (q (w 0x1f9c00a857b0012 0x8c00387d70c1e 0x13fc3764013805e 0xd4a00bc15309ba) (w 0xfac4888019155e 0x1c943458a8d01f6 0x12ec1ac85030d96 0x1f8c01487e9084a))) (q (q (w 0x18c0048471002e 0xec401780150af6 0x2c8430787e70046 0x1f5c00987dd0592) (w 0x1f5c6ca8003000e 0xeac5324007800e 0x4e1d880fe8013 0xf5200ac80318d5)) (q (w 0x1b2c02d81c90032 0x21ec3e540178e4a 0x1c411d40198006 0x1c3af401f801a) (w 0x64001838507ca 0x6b448a82aa8047 0xa6001806b011e 0x62404781af1229))))) (q (q (q (q (w 0xa4006801f00e2 0x87a014c00309da 0x93c3b181e5032a 0x135c0ac8b0d0a66) (w 0x1fa42d4833f0896 0x1f9c3ef87d70fda 0xa42ba838703be 0x641f280070fd6)) (q (w 0x246a00cc0030046 0x184c225831502b2 0x6426e87ed0fd2 0xe1c01440198046) (w 0x1f8430480188053 0x1dc5c040198f96 0xe644c1402f82b2 0x2e0401786e30eca))) (q (q (w 0xcfc0ac878509ae 0xbc70e870a805f 0x31405f800d0062 0xac2018c00309ae) (w 0xed46e1403d8006 0x24c38586030526 0xf417e8def11d6 0x5643c2843d0062)) (q (w 0x1c3ef833f09ae 0xbb2018c57b033a 0x1b3c43581c500ee 0x1c2438687111006) (w 0x5dc0ac843d005e 0x1f9c0ce857b0062 0x1f5c3f6833f0c1a 0x182400c80070fbe)))) (q (q (q (w 0x27a00cc7cb0fc2 0x15e459b402f8af2 0x1f9c2d4802f033a 0x6b4047402f8c1a) (w 0x1f2c00587dc8063 0x6600180190083 0x2b24022c49f0ec9 0x1ed41154047862a)) (q (w 0x21343a588b50e26 0x5642e383150042 0xc5402384fd008a 0x6400387df0b8e) (w 0x2e9a00cc0030082 0x29ac36d88bf0642 0x1f0c18883011b9a 0xf042b387110dfa))) (q (q (w 0x1c3ef84d702e2 0x36b4678402182a6 0x843f680070fbe 0x39c18e849e8043) (w 0x1060a984d70d46 0xc1f2838512ad 0x1fac3098041152e 0x54c26b87e900be)) (q (w 0x1c3ef80210fba 0xb6a010c0190fae 0x54c30487e101ba 0x843f680190fae) (w 0x272a010c0070fbe 0x3543b786770e26 0x262436e879f00a6 0x1f740af84d702e2)))))) (q (q (q (q (q (w 0x1f5c00387df0032 0x1fac04e80210896 0xda020c00307ca 0x64020806309ae) (w 0xde01080070fbe 0x7040088c290271 0x175416a84bd0fce 0x29c43ee84d50a4a)) (q (w 0x4600180070fbe 0x112c00880631ab1 0xdc00387df09aa 0x4600c87d70042) (w 0xc003802b0551 0x8600387de8033 0x2fa01bc0030591 0xc06240418006))) (q (q (w 0x11e0018180808b 0x24a2024c0030321 0xc48a404b8006 0x13e00182d6809b) (w 0x297a028c00312d1 0xc61e40538006 0x15e0018d8680ab 0x26d202cc0030ff1)) (q (w 0xc1a9405b8006 0x17e00183e480bb 0x21ea005c0030015 0xc16a40658006) (w 0x1a600182ca80cf 0x8d2036c00309d9 0xc139406f8006 0x1de001847480e3)))) (q (q (q (w 0x12da03cc00304e1 0xc25e407b8006 0x13403580308007 0x1940368019003e) (w 0x12ac043401980be 0x171c3f087e30cb6 0x1f2c3f580110042 0x443f1401f8fd2)) (q (w 0x1ddc00488b68063 0x238449786010f56 0x1f740ce84e3062a 0x26050857b0016) (w 0x4c46680df0075 0xcfc2bd82ad09c6 0xee3f08467033a 0x278a026c19d0101))) (q (q (w 0x15ec1d8819d113e 0x5dc17b803c80d7 0x2aa40ff81c503fa 0x5c02786771a8a) (w 0x126c0a386cb0e82 0x1e2c03583370672 0x38406f81670a32 0xec432a801301a6)) (q (w 0x67401d87ed0af6 0xc400487e108ce 0x1f74010801f0046 0x263f487cb0016) (w 0x5e2e381db0fc1 0x119c03b83971399 0x1e7200fc6070fda 0x16e411687890e2a))))) (q (q (q (q (w 0x208c3fa8a4f0a0a 0x24bc12882570f56 0x7c271831511da 0x76c3f08467067e) (w 0x181c3f68021002e 0x2c3ee80090fce 0x19401440098f96 0x19403d401780be)) (q (w 0x243f4401f800e 0x8e04687ea8013 0x1f7c014c53d04a9 0x2401dc105000e) (w 0x36dc6b840238046 0x1b7c36d83af0cee 0x8c050406b9a96 0x134427089fc8047))) (q (q (w 0xa446f182570ad6 0x239c1d781cb0c02 0x1ddc026866d01b2 0x1a9c40288651006) (w 0x18c2bd86a30d42 0x6743ef853d152e 0x76c19f8105000e 0x8e05080090046)) (q (w 0x1f82014c1050051 0x8c00387df1b5a 0x9140f340238012 0x19c14280830452) (w 0x1de0338032809b 0x118403a801d00a1 0x79c248804d007e 0x76c03382850aca)))) (q (q (q (w 0x41402f83850fba 0x7601880230012 0x72c0a78a831a75 0x1b543bb8a971576) (w 0x27d43a587410d56 0x18c15d86030522 0x15201fc57b033a 0x34141ce851f0d82)) (q (w 0x219433686a908fa 0x18c37b86fb0dfa 0x53c11c8054809b 0x80434b8a770d7a) (w 0x6740318abb0396 0x103c6f140518af6 0x1aa44fa8d050bfe 0x1b2c36988650eee))) (q (q (w 0xd0c1a280510d9a 0x15ec271804d007e 0x1f7401387eb033a 0x1f7c004801d0046) (w 0x2840ed8031000e 0x1f7c1a887e0803b 0x743ee8077000e 0x1fa400480310046)) (q (w 0xe7457340098fae 0x11f46be860308d6 0x138c432880713ea 0x3dc03c800c803b) (w 0x17e42b483ab094a 0x16a4585864109ee 0x3ba011c7771046 0x2eb43e4805b00fa)))))))) (q (q (q (q (q (q (w 0x1b42ba80230f1e 0x17c25580650032 0x1f2c3f380090b52 0x1f2c3ee833f002e) (w 0x5e01887eb004e 0x8c00cc7ab1711 0x1f743f3833f0382 0x12ac032806d0fbe)) (q (w 0x184c02f80070016 0x5c01880090f96 0x1a8429a40178c1a 0x213c1d78a0b0e12) (w 0x11dc442860509c2 0x17f4585848f02a2 0xcfc40786190bf6 0x7043f580270fba))) (q (q (w 0x5c00387df0fce 0x8e00880090062 0x1e541188b6703e9 0x1c4c37f8777006a) (w 0x8c3a587410e8e 0x2a7c4078b0b0bfa 0x1f9c2d4848f0022 0x1f7419f80090382)) (q (w 0x8e01887eb004e 0x331c29e89a51395 0x1bfc355877b14ae 0x8c3e287bf0e26) (w 0x1fac01387dd067e 0x1f9c2d48017020a 0x8e01880090382 0xebc0688a1f07a1)))) (q (q (q (w 0x1e543df8903087e 0xa0c0ee40358f82 0x188c17e838b0a76 0x1d1c45a87950f6a) (w 0xfe19b80670c26 0x1ddc4a5878f03d9 0x10fc1d78b090efe 0x11f42ff83990972)) (q (w 0x2114271803f13ea 0x2a7c3208ce7068a 0x184c2d4848f0022 0x704011803b0fba) (w 0x1f9c00387df0012 0x266c6fd4017802e 0x138c6f1403b9a96 0xd4432877b198e))) (q (q (w 0x8c00b87bd0f7e 0x1f7c3f385a90382 0x183402f8009000e 0x5c0178008802f) (w 0x1fac01387dd0047 0x35408540278062 0x1f2c00587dc805f 0x2aec00e86cc8063)) (q (w 0x763e5800902ee 0xac20380570079 0x200c00e85610aba 0x2c00485d5000e) (w 0xe74035847c803b 0x349c35f80470002 0xbc55d89db04b2 0x1a8436587250e82))))) (q (q (q (q (w 0x2c3e58063003a 0x1f7c2ea87dd08a2 0xd141a1819d000e 0x15f401187e71bbe) (w 0x2400b80270c26 0x98447640018c1a 0x543a089e2802f 0xcfc5ff8018802b)) (q (w 0x7c30987dd0fce 0x1f7c3e587eb0016 0x175400387e11bae 0x1faa00cc0010012) (w 0x763ef8dd70052 0x1e3c4cd803b0c3d 0x140d083430f56 0xec45008ab10a06))) (q (q (w 0x7042d48025084a 0x743ee80030fce 0x3743f584670c26 0x643f08dd70fbe) (w 0x400485d5000e 0x1600087e08007 0x1fac00580170fb9 0x1c6eb87df0f96)) (q (w 0x600480030002 0x400283510fbd 0x284000c0070006 0x1607a87dc8007) (w 0x1f7200bc0030fc1 0x287c31340199b5a 0x138c385880712de 0x34c027811c803b)))) (q (q (q (w 0x7940ca82c3113e 0x8e032836d049e 0x4740a5804500fd 0x9403c8826804b) (w 0x1f240398023066e 0x14640b3801d1b02 0x7043f383b1062a 0x194036801f0fba)) (q (w 0x17c00485d50016 0x1f8c01685c708ce 0x443ef80170fda 0x264400ec001000e) (w 0x1400b80070fbe 0x1f8c3f6801d0962 0x17540088017091e 0x1600380010012))) (q (q (w 0x6e030844f0035 0x35f41ce85fd18d1 0x25bc45c8b8914e6 0x1c243858803100e) (w 0x171c18a84e319be 0x4ac02c81fc803b 0xe940ff85a4803f 0x2f842b0855d0db6)) (q (w 0x242ea800f0092 0x34020801e801f 0x52c0488095001e 0x114406987c9028e) (w 0xb42b280130036 0x1fb428c857d04c2 0xce419e833702ce 0x143ef85d5003a)))))) (q (q (q (q (w 0x2c00b87dd0012 0x4400087e30f96 0x43f68c17000e 0x1f7c00c87e08017) (w 0x36001800b000e 0x3401c85a70029 0x1f7c3f3819d0af2 0x2c3f080dd000a)) (q (w 0x43f180030fda 0x181c00380110012 0x63eb80010fda 0x182c00040038c22) (w 0x1f8411f8020800b 0x260008d950006 0x6ac0f28dcf00b9 0x1c3ec804b04d6))) (q (q (w 0x1a4038806f00be 0x1fb2005c0090002 0x1fb2006c7e30bae 0xbf400287e103de) (w 0x2c001800100de 0xe00187e0800b 0x1f72005c0090061 0x30443f140098012)) (q (w 0xdc001800b0066 0x1c3ef80010012 0x31444ad8d428017 0x1b5441183c300a6) (w 0xbf4184831d0b16 0x27bc1b2874b0e82 0x15e4006816d13c6 0x18dc309800b0fd2)))) (q (w 0x1f9c0048037000a 0x123c02180010c1e 0xc00387df08ce 0x11b2a) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h10 h15 h28 h36 h44 h58 h59 h64 h78 h79 h114 h123 h124 h188
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u14 := (R (R (R Z3958 u60 60) u78 78) u124 124)
  have u17 := (R (R Z4011 u60 60) u124 124)
  have u81 := (R (R Z4012 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u53 := (R (R Z4156 u60 60) u124 124)
  have u117 := (R (R Z4157 u60 60) u124 124)
  have good : Claims4 f s2612791 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1077 21),(R u101 Z1934 101),(R u57 Z2927 57)⟩,⟨(R Z270 u5 5),Z1224,Z2156,Z3333⟩,⟨(R u79 Z556 79),(R u14 Z1503 14),Z2390,Z3593⟩,⟨(R (R Z908 u17 17) u50 50),Z1643,(R u114 Z2677 114),Z3792⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1111 85),(R u37 Z1972 37),(R (R Z3180 u58 58) u64 64)⟩,⟨Z366,(R (R (R Z1314 u10 10) u28 28) u58 58),(R u123 Z2206 123),Z3432⟩,⟨Z614,Z1530,(R u79 Z2428 79),Z3649⟩,⟨Z954,(R u114 Z1755 114),(R u114 Z2797 114),Z3840⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1166 85),Z2019,(R (R Z3233 u59 59) u64 64)⟩,⟨Z489,(R (R Z1366 u28 28) u59 59),(R u101 Z2311 101),Z3495⟩,⟨(R u79 Z768 79),Z1562,Z2478,Z3707⟩,⟨Z992,(R (R Z1812 u97 97) u100 100),Z2838,Z3884⟩⟩,⟨⟨(R u36 Z160 36),Z1200,Z2057,Z3310⟩,⟨Z532,(R Z1445 u124 124),(R u14 Z2347 14),Z3525⟩,⟨Z797,(R u79 Z1596 79),(R (R u114 (R Z2591 u113 113) 114) u122 122),Z3756⟩,⟨Z1033,(R u101 Z1889 101),(R Z2883 u64 64),(R (R Z4130 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u21 Z1082 21),(R u101 Z1938 101),(R u123 (R u121 Z3037 121) 123)⟩,⟨(R (R Z294 u69 69) u78 78),Z1228,(R (R Z2167 u105 105) u122 122),Z3341⟩,⟨(R (R (R Z588 u10 10) u28 28) u44 44),(R u14 Z1510 14),(R Z2406 u15 15),Z3614⟩,⟨Z923,Z1650,Z2753,Z3820⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1130 21),(R u101 Z1986 101),Z3199⟩,⟨Z400,(R Z1335 u89 89),Z2253,Z3437⟩,⟨(R (R Z644 u5 5) u15 15),Z1541,(R (R Z2456 u44 44) u64 64),Z3654⟩,⟨(R Z962 u17 17),(R (R Z1760 u97 97) u100 100),Z2811,Z3868⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1170 85),Z2025,(R u123 Z3244 123)⟩,⟨Z501,Z1421,Z2330,Z3505⟩,⟨(R u79 Z774 79),(R Z1577 u15 15),Z2483,Z3713⟩,⟨(R Z1013 u28 28),(R u36 Z1819 36),Z2842,(R (R Z3915 u60 60) u124 124)⟩⟩,⟨⟨Z173,Z1206,(R u57 Z2070 57),(R Z3316 u124 124)⟩,⟨(R u79 Z539 79),(R u21 Z1455 21),Z2356,Z3563⟩,⟨(R u79 Z811 79),Z1606,(R Z2615 u59 59),Z3761⟩,⟨Z1038,Z1905,Z2902,(R (R Z4162 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u85 Z1103 85),Z1957,(R u123 (R u121 Z3041 121) 123)⟩,⟨(R u79 Z331 79),(R u57 Z1248 57),Z2181,Z3390⟩,⟨Z599,(R u14 Z1514 14),Z2413,Z3618⟩,⟨(R u114 Z929 114),Z1656,(R (R Z2776 u50 50) u53 53),Z3827⟩⟩,⟨⟨Z88,(R u21 Z1141 21),(R u101 Z1996 101),(R (R Z3207 u122 122) u125 125)⟩,⟨Z405,(R (R Z1339 u89 89) u122 122),(R (R Z2273 u100 100) u124 124),Z3447⟩,⟨(R (R Z669 u69 69) u78 78),(R Z1550 u78 78),(R (R Z2460 u44 44) u64 64),Z3661⟩,⟨Z970,(R u36 Z1773 36),Z2815,Z3876⟩⟩,⟨⟨Z149,Z1187,Z2031,Z3293⟩,⟨(R Z510 u78 78),Z1426,(R u14 Z2336 14),Z3512⟩,⟨(R u14 Z789 14),Z1583,Z2487,Z3719⟩,⟨Z1018,(R (R u36 Z1839 36) u44 44),(R Z2856 u117 117),Z4030⟩⟩,⟨⟨Z181,Z1216,Z2117,Z3321⟩,⟨(R u79 Z544 79),(R u21 Z1467 21),Z2367,Z3569⟩,⟨Z821,(R Z1630 u64 64),(R Z2620 u59 59),Z3767⟩,⟨(R u21 Z1044 21),(R u37 Z1909 37),Z2908,(R u21 Z1044 21)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u85 Z1107 85),(R u37 Z1961 37),(R u57 Z3117 57)⟩,⟨(R u79 Z343 79),(R (R Z1310 u28 28) u58 58),(R (R Z2193 u44 44) u59 59),Z3410⟩,⟨Z605,Z1518,(R u79 Z2418 79),Z3635⟩,⟨Z943,(R u36 Z1723 36),(R u114 Z2792 114),Z3831⟩⟩,⟨⟨(R u1 Z103 1),Z1154,Z2009,Z3225⟩,⟨(R u65 Z434 65),Z1358,(R u37 Z2287 37),Z3456⟩,⟨(R u14 (R Z694 u10 10) 14),Z1554,Z2467,Z3668⟩,⟨(R Z985 u81 81),Z1785,(R Z2829 u53 53),Z3880⟩⟩,⟨⟨(R u36 Z156 36),Z1195,Z2047,Z3300⟩,⟨Z520,Z1434,Z2343,Z3519⟩,⟨(R u14 Z793 14),Z1588,(R u114 Z2583 114),Z3742⟩,⟨Z1028,(R (R u36 Z1844 36) u44 44),Z2863,Z4068⟩⟩,⟨⟨(R Z191 u100 100),Z1220,(R (R (R Z2141 u10 10) u44 44) u58 58),Z3326⟩,⟨Z548,(R u85 Z1487 85),Z2383,Z3575⟩,⟨Z894,Z1636,Z2654,Z3786⟩,⟨(R u85 Z1062 85),(R u37 Z1913 37),(R u57 Z2923 57),(R u85 Z1062 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u21 Z1078 21),(R u101 Z1935 101),(R u57 Z2928 57)⟩,⟨Z285,Z1225,Z2161,Z3335⟩,⟨(R u79 Z557 79),Z1504,Z2394,Z3610⟩,⟨Z920,Z1644,Z2680,Z3810⟩⟩,⟨⟨(R u65 Z66 65),(R u85 Z1112 85),(R u37 Z1974 37),(R (R Z3181 u58 58) u64 64)⟩,⟨Z378,Z1326,(R u123 Z2213 123),Z3433⟩,⟨Z616,Z1533,Z2429,Z3651⟩,⟨Z956,Z1756,(R u114 Z2798 114),Z3854⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1167 85),Z2020,(R (R Z3234 u59 59) u64 64)⟩,⟨Z495,(R Z1367 u59 59),(R u101 Z2317 101),Z3496⟩,⟨(R u79 Z771 79),Z1566,Z2479,Z3708⟩,⟨Z1001,(R (R Z1813 u97 97) u100 100),Z2839,Z3885⟩⟩,⟨⟨(R u36 Z161 36),Z1201,(R Z2058 u100 100),(R Z3311 u124 124)⟩,⟨(R Z533 u15 15),(R Z1446 u124 124),(R u14 Z2348 14),Z3540⟩,⟨(R u79 Z808 79),(R u79 Z1598 79),(R (R u114 (R Z2592 u113 113) 114) u122 122),Z3758⟩,⟨Z1035,(R u101 Z1891 101),(R Z2884 u64 64),(R (R Z4138 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1083 21),(R u101 Z1939 101),(R u123 (R u121 Z3038 121) 123)⟩,⟨(R (R Z298 u69 69) u78 78),(R u57 Z1239 57),(R (R Z2168 u105 105) u122 122),Z3352⟩,⟨(R (R (R Z589 u10 10) u28 28) u44 44),Z1511,Z2409,Z3615⟩,⟨(R u114 Z924 114),Z1653,Z2767,Z3823⟩⟩,⟨⟨(R u65 Z70 65),(R u21 Z1131 21),(R u101 Z1987 101),Z3204⟩,⟨Z401,(R (R Z1336 u89 89) u122 122),Z2256,Z3439⟩,⟨(R u79 Z656 79),Z1544,(R Z2457 u44 44),Z3656⟩,⟨Z967,Z1765,Z2812,Z3873⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1171 85),(R u36 Z2028 36),Z3246⟩,⟨Z505,Z1422,Z2332,Z3508⟩,⟨(R u79 Z775 79),(R Z1579 u15 15),Z2484,Z3715⟩,⟨(R Z1014 u28 28),(R u36 Z1822 36),Z2851,(R (R Z3937 u60 60) u124 124)⟩⟩,⟨⟨Z175,Z1213,(R u57 Z2074 57),Z3317⟩,⟨Z541,(R u21 Z1456 21),Z2358,Z3564⟩,⟨(R u79 Z812 79),(R Z1627 u28 28),(R Z2616 u59 59),Z3762⟩,⟨Z1039,(R u37 Z1906 37),Z2903,(R (R Z4165 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1104 85),Z1958,(R u57 Z3106 57)⟩,⟨Z332,(R u57 Z1251 57),Z2183,Z3395⟩,⟨Z600,Z1515,(R u79 Z2415 79),Z3619⟩,⟨(R Z930 u81 81),Z1657,(R (R Z2778 u50 50) u53 53),Z3828⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1142 21),(R u101 Z1997 101),(R (R Z3209 u122 122) u125 125)⟩,⟨Z406,Z1341,(R (R Z2274 u100 100) u124 124),Z3451⟩,⟨(R u14 Z687 14),(R Z1551 u78 78),(R (R Z2461 u44 44) u64 64),Z3663⟩,⟨Z971,(R u36 Z1774 36),Z2823,Z3877⟩⟩,⟨⟨(R u36 Z150 36),Z1189,Z2035,Z3294⟩,⟨Z512,Z1428,(R u14 Z2339 14),Z3514⟩,⟨(R u14 Z790 14),Z1584,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3721⟩,⟨Z1020,(R (R u36 Z1840 36) u44 44),(R Z2858 u117 117),(R (R Z4031 u60 60) u124 124)⟩⟩,⟨⟨Z184,Z1217,(R (R Z2138 u44 44) u58 58),Z3322⟩,⟨(R u79 Z545 79),Z1470,Z2369,Z3570⟩,⟨Z822,(R (R Z1631 u28 28) u64 64),(R Z2643 u113 113),Z3773⟩,⟨(R u21 Z1046 21),(R u37 Z1910 37),Z2909,(R u21 Z1046 21)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u85 Z1108 85),(R u37 Z1969 37),(R u57 Z3118 57)⟩,⟨(R u79 Z344 79),(R (R (R Z1311 u10 10) u28 28) u58 58),(R (R Z2194 u44 44) u59 59),Z3424⟩,⟨Z611,(R u14 Z1519 14),(R u79 Z2421 79),Z3639⟩,⟨Z944,(R u36 Z1725 36),Z2793,Z3832⟩⟩,⟨⟨(R u65 Z115 65),(R u85 Z1156 85),Z2011,Z3227⟩,⟨(R u65 Z437 65),(R (R Z1363 u28 28) u59 59),(R u37 Z2290 37),Z3458⟩,⟨(R u14 Z695 14),Z1557,Z2472,Z3670⟩,⟨(R Z988 u81 81),(R Z1791 u33 33),(R Z2830 u53 53),Z3881⟩⟩,⟨⟨(R u36 Z157 36),Z1197,Z2051,Z3304⟩,⟨Z521,Z1437,(R u14 Z2344 14),Z3521⟩,⟨Z794,(R u79 Z1589 79),(R (R u114 (R Z2588 u113 113) 114) u122 122),Z3746⟩,⟨Z1029,(R u37 Z1875 37),(R Z2880 u64 64),Z4070⟩⟩,⟨⟨Z247,Z1221,(R (R Z2142 u10 10) u58 58),Z3327⟩,⟨(R u79 Z550 79),(R (R Z1496 u89 89) u125 125),Z2385,Z3577⟩,⟨Z895,Z1637,(R u36 Z2657 36),Z3787⟩,⟨(R u85 Z1066 85),(R u37 Z1915 37),(R u57 Z2924 57),(R u85 Z1066 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u21 Z1080 21),(R u101 Z1936 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨Z286,Z1226,(R (R Z2164 u105 105) u122 122),Z3337⟩,⟨Z565,(R u14 Z1506 14),Z2399,Z3611⟩,⟨Z921,Z1647,(R u114 Z2686 114),Z3816⟩⟩,⟨⟨(R u65 Z67 65),Z1128,Z1983,(R Z3183 u58 58)⟩,⟨Z379,Z1328,(R Z2218 u105 105),Z3434⟩,⟨Z617,Z1537,Z2435,Z3652⟩,⟨(R Z957 u17 17),(R u114 Z1757 114),(R Z2803 u117 117),Z3861⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1168 85),(R u36 Z2022 36),(R (R Z3236 u59 59) u64 64)⟩,⟨Z499,Z1372,(R (R Z2325 u105 105) u125 125),Z3500⟩,⟨(R u79 Z772 79),Z1571,Z2480,Z3710⟩,⟨(R Z1011 u28 28),(R (R Z1814 u97 97) u100 100),Z2840,Z3886⟩⟩,⟨⟨Z162,Z1202,(R Z2060 u100 100),(R Z3312 u124 124)⟩,⟨(R Z534 u15 15),Z1447,(R u14 Z2349 14),Z3545⟩,⟨(R u79 Z809 79),(R u79 Z1599 79),Z2594,Z3759⟩,⟨Z1036,(R u101 Z1895 101),(R Z2885 u64 64),Z4150⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u21 Z1085 21),(R u101 Z1940 101),(R u123 (R u121 Z3039 121) 123)⟩,⟨Z300,(R u57 Z1242 57),(R Z2169 u122 122),Z3372⟩,⟨(R (R Z590 u28 28) u44 44),(R u14 Z1512 14),Z2411,Z3616⟩,⟨(R u114 Z925 114),Z1654,Z2768,Z3825⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1133 21),(R u101 Z1988 101),(R (R Z3205 u122 122) u125 125)⟩,⟨Z403,(R (R Z1337 u89 89) u122 122),Z2262,Z3445⟩,⟨(R u79 Z657 79),(R Z1547 u78 78),(R (R Z2458 u44 44) u64 64),Z3658⟩,⟨Z968,(R u36 Z1770 36),Z2813,Z3874⟩⟩,⟨⟨Z139,Z1180,(R u36 Z2029 36),(R Z3261 u125 125)⟩,⟨(R Z506 u78 78),Z1423,(R u14 Z2333 14),Z3509⟩,⟨Z777,Z1580,Z2485,Z3716⟩,⟨(R Z1015 u28 28),(R u36 Z1830 36),(R Z2853 u117 117),Z4025⟩⟩,⟨⟨Z178,Z1214,(R u57 Z2076 57),Z3318⟩,⟨Z542,(R u21 Z1458 21),Z2361,Z3566⟩,⟨(R u79 Z813 79),(R (R Z1628 u28 28) u64 64),(R Z2618 u59 59),Z3763⟩,⟨Z1040,(R u37 Z1907 37),Z2906,(R (R Z4166 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1105 85),(R u37 Z1959 37),(R u57 Z3111 57)⟩,⟨(R u79 Z334 79),Z1288,Z2188,Z3399⟩,⟨Z601,(R u14 Z1516 14),Z2416,Z3620⟩,⟨Z936,Z1658,(R u114 Z2790 114),Z3829⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1143 21),(R u101 Z1998 101),(R Z3210 u122 122)⟩,⟨(R u1 Z417 1),Z1353,(R u37 Z2278 37),Z3452⟩,⟨(R u14 (R Z692 u10 10) 14),(R Z1552 u78 78),Z2462,Z3665⟩,⟨Z972,(R u36 Z1775 36),Z2824,Z3878⟩⟩,⟨⟨(R u36 Z151 36),Z1191,Z2045,Z3298⟩,⟨Z515,Z1431,Z2341,Z3515⟩,⟨(R u14 Z791 14),(R u79 Z1585 79),(R u114 Z2579 114),Z3722⟩,⟨Z1022,(R (R u36 Z1842 36) u44 44),Z2859,(R (R Z4047 u60 60) u124 124)⟩⟩,⟨⟨(R Z189 u100 100),Z1218,(R (R Z2139 u10 10) u44 44),Z3323⟩,⟨Z546,(R u85 Z1475 85),Z2372,Z3572⟩,⟨Z823,(R (R Z1632 u28 28) u64 64),Z2647,Z3774⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1911 37),Z2910,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u85 Z1109 85),(R u37 Z1970 37),Z3158⟩,⟨(R Z349 u69 69),(R (R (R Z1312 u10 10) u28 28) u58 58),(R (R Z2195 u44 44) u59 59),Z3427⟩,⟨Z612,(R u14 Z1520 14),(R u79 Z2424 79),Z3641⟩,⟨Z945,(R u36 Z1727 36),Z2794,Z3833⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1157 85),(R u36 Z2016 36),Z3231⟩,⟨(R (R Z455 u89 89) u105 105),(R (R Z1364 u28 28) u59 59),(R u37 Z2291 37),Z3488⟩,⟨(R u14 (R Z697 u10 10) 14),Z1558,Z2473,Z3680⟩,⟨Z989,Z1809,(R Z2832 u53 53),Z3882⟩⟩,⟨⟨Z158,Z1198,Z2052,Z3305⟩,⟨Z522,(R Z1442 u124 124),(R u14 Z2345 14),Z3522⟩,⟨Z795,(R u79 Z1591 79),(R (R u114 (R Z2589 u113 113) 114) u122 122),Z3752⟩,⟨Z1030,(R u37 Z1879 37),(R Z2881 u64 64),(R (R Z4076 u60 60) u124 124)⟩⟩,⟨⟨(R u14 Z261 14),Z1222,(R (R (R Z2143 u10 10) u44 44) u58 58),Z3328⟩,⟨(R u79 Z551 79),Z1500,Z2387,Z3578⟩,⟨Z897,Z1639,(R u36 Z2666 36),Z3789⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1932 101),(R u57 Z2925 57),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u21 Z1081 21),(R u101 Z1937 101),(R u123 (R u121 Z3036 121) 123)⟩,⟨Z289,Z1227,(R (R Z2166 u105 105) u122 122),Z3339⟩,⟨(R (R Z587 u10 10) u44 44),Z1507,(R Z2404 u15 15),Z3613⟩,⟨(R u114 Z922 114),Z1648,(R (R Z2698 u100 100) u124 124),Z3817⟩⟩,⟨⟨(R u65 Z68 65),Z1129,(R u101 Z1985 101),(R (R Z3184 u58 58) u64 64)⟩,⟨Z386,Z1331,Z2250,Z3436⟩,⟨Z618,Z1539,Z2439,Z3653⟩,⟨(R Z959 u17 17),(R u114 Z1758 114),Z2806,Z3866⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1169 85),(R u36 Z2023 36),(R Z3237 u59 59)⟩,⟨Z500,(R Z1388 u89 89),Z2329,Z3501⟩,⟨(R u79 Z773 79),(R Z1574 u15 15),Z2482,Z3712⟩,⟨Z1012,(R (R Z1815 u97 97) u100 100),Z2841,Z3895⟩⟩,⟨⟨Z172,Z1203,(R u57 Z2067 57),(R Z3315 u124 124)⟩,⟨(R Z538 u15 15),(R u21 Z1449 21),Z2350,Z3550⟩,⟨(R u79 Z810 79),Z1601,Z2613,Z3760⟩,⟨Z1037,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2900,(R (R Z4151 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1086 21),(R u101 Z1941 101),(R u123 (R u121 Z3040 121) 123)⟩,⟨(R (R Z326 u5 5) u15 15),(R u57 Z1245 57),Z2170,Z3375⟩,⟨(R (R (R Z591 u10 10) u28 28) u44 44),Z1513,(R u79 Z2412 79),Z3617⟩,⟨(R u114 Z927 114),Z1655,Z2769,Z3826⟩⟩,⟨⟨Z87,(R u21 Z1140 21),(R u101 Z1995 101),(R (R Z3206 u122 122) u125 125)⟩,⟨Z404,(R (R Z1338 u89 89) u122 122),(R (R Z2270 u100 100) u124 124),Z3446⟩,⟨(R u79 Z660 79),(R Z1549 u78 78),(R Z2459 u64 64),Z3660⟩,⟨Z969,(R u36 Z1771 36),Z2814,Z3875⟩⟩,⟨⟨Z141,Z1182,(R u36 Z2030 36),Z3292⟩,⟨(R Z507 u78 78),Z1425,Z2335,Z3510⟩,⟨(R u14 Z788 14),(R u79 Z1582 79),Z2486,Z3718⟩,⟨Z1016,(R u36 Z1831 36),(R Z2855 u117 117),Z4027⟩⟩,⟨⟨Z179,Z1215,(R u57 Z2080 57),Z3319⟩,⟨(R u79 Z543 79),(R u21 Z1461 21),Z2366,Z3568⟩,⟨Z820,(R (R Z1629 u28 28) u64 64),(R Z2619 u59 59),Z3764⟩,⟨Z1041,(R u37 Z1908 37),Z2907,Z1041⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u85 Z1106 85),(R u37 Z1960 37),(R u57 Z3112 57)⟩,⟨(R u79 Z335 79),(R (R Z1309 u10 10) u28 28),(R (R Z2191 u44 44) u59 59),Z3408⟩,⟨Z603,(R u14 Z1517 14),(R u79 Z2417 79),Z3632⟩,⟨Z941,Z1712,(R u114 Z2791 114),Z3830⟩⟩,⟨⟨(R u1 Z102 1),(R u21 Z1144 21),(R u101 Z2000 101),Z3211⟩,⟨(R Z429 u10 10),Z1355,(R u37 Z2285 37),Z3454⟩,⟨(R u14 (R Z693 u10 10) 14),Z1553,Z2466,Z3666⟩,⟨Z981,Z1782,Z2826,Z3879⟩⟩,⟨⟨Z155,Z1193,Z2046,Z3299⟩,⟨Z516,Z1432,(R u14 Z2342 14),Z3517⟩,⟨(R u14 Z792 14),(R u79 Z1587 79),(R u114 Z2580 114),Z3724⟩,⟨Z1027,(R (R u36 Z1843 36) u44 44),Z2862,(R (R Z4062 u60 60) u124 124)⟩⟩,⟨⟨(R Z190 u100 100),Z1219,(R (R (R Z2140 u10 10) u44 44) u58 58),Z3325⟩,⟨Z547,(R u85 Z1481 85),Z2382,Z3574⟩,⟨Z883,Z1633,(R u36 Z2653 36),Z3784⟩,⟨(R u85 Z1060 85),(R u37 Z1912 37),Z2911,(R u85 Z1060 85)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u85 Z1110 85),(R u37 Z1971 37),(R (R Z3179 u58 58) u64 64)⟩,⟨Z353,(R (R Z1313 u10 10) u58 58),(R u123 Z2202 123),Z3428⟩,⟨Z613,Z1527,(R u79 Z2426 79),Z3645⟩,⟨Z946,(R (R Z1737 u33 33) u50 50),(R u114 Z2796 114),Z3835⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1159 85),(R u36 Z2017 36),(R (R Z3232 u59 59) u64 64)⟩,⟨Z488,(R (R Z1365 u28 28) u59 59),(R u37 Z2296 37),Z3491⟩,⟨(R u79 Z761 79),Z1560,Z2474,Z3689⟩,⟨Z990,Z1810,Z2837,Z3883⟩⟩,⟨⟨(R u36 Z159 36),Z1199,Z2053,Z3306⟩,⟨Z528,(R Z1444 u124 124),Z2346,Z3524⟩,⟨Z796,(R u79 Z1595 79),(R u114 (R Z2590 u113 113) 114),Z3754⟩,⟨Z1031,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2882,(R (R Z4121 u60 60) u124 124)⟩⟩,⟨⟨(R u14 Z264 14),Z1223,Z2154,Z3331⟩,⟨(R u79 Z555 79),Z1501,Z2388,Z3579⟩,⟨(R (R Z906 u17 17) u50 50),Z1641,(R u114 Z2674 114),Z3791⟩,⟨Z1076,(R u101 Z1933 101),(R u57 Z2926 57),Z1076⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
