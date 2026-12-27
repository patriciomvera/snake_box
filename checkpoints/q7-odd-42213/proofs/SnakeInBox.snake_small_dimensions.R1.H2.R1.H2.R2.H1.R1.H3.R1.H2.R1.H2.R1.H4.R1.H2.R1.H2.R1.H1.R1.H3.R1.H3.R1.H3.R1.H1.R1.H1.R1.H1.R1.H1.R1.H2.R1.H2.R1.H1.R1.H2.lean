import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2599041 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 132505178579145) (lf 3359063) (lf 9518817198302440767492)) (node (lf 2080563219) (lf 53332690001999) (lf 1490974) (lf 2080563219)) (node (lf 35737416605713) (lf 139104127590605) (lf 14362173526) (lf 35737416605713)) (node (lf 8412670172895966150788) (lf 141303956250849) (lf 8412670172895966150788) (lf 8412670172895966150788))) (node (node (lf 13221568645) (lf 120960776315028) (lf 3391845) (lf 13221568645)) (node (lf 10551960982613777399830) (lf 1585320401457348688) (lf 1597608) (lf 10551960982613777399830)) (node (lf 12282405033) (lf 13577312605488510992464) (lf 139654083887216) (lf 12282405033)) (node (lf 114912455614601) (lf 3211535) (lf 114912455614601) (lf 114912455614601))) (node (node (lf 4899020807) (lf 6376104027) (lf 3457393) (lf 4899020807)) (node (lf 96218610196615) (lf 127558718357668) (lf 14228570196) (lf 96218610196615)) (node (lf 68723570810925) (lf 2040039) (lf 68723570810925) (lf 68723570810925)) (node (lf 7315529805) (lf 3309867) (lf 7315529805) (lf 7315529805))) (node (node (lf 10134659219) (lf 139103322218715) (lf 3383707) (lf 10134659219)) (node (lf 11611185293) (lf 132506789159081) (lf 16644571200) (lf 11611185293)) (node (lf 175926223011888) (lf 1711436586065690684) (lf 175926223011888) (lf 175926223011888)) (node (lf 14966972615) (lf 3227973) (lf 14966972615) (lf 14966972615)))) (node (node (node (lf 1204359) (lf 132506252353737) (lf 3539287) (lf 1204359)) (node (lf 5838659591) (lf 53332689936415) (lf 15033171998) (lf 5838659591)) (node (lf 132503030849705) (lf 1957999) (lf 131956428636256) (lf 132503030849705)) (node (lf 56630687899719) (lf 3195139) (lf 56630687899719) (lf 56630687899719))) (node (node (lf 1105927) (lf 1540282755446358086) (lf 3539301) (lf 1105927)) (node (lf 123708011454609) (lf 9445746397716005191888) (lf 1376363) (lf 123708011454609)) (node (lf 16711590057) (lf 9445818464107210014928) (lf 16711590057) (lf 16711590057)) (node (lf 8560262138234951729288) (lf 3473689) (lf 8560262138234951729288) (lf 8560262138234951729288))) (node (node (lf 9740205138888510980100) (lf 122060556427418) (lf 3252619) (lf 9740205138888510980100)) (node (lf 11879653513) (lf 13208337187768711561254) (lf 15436529766) (lf 11879653513)) (node (lf 139100905906333) (lf 2089175) (lf 139100905906333) (lf 139100905906333)) (node (lf 15906513101) (lf 3424565) (lf 15906513101) (lf 15906513101))) (node (node (lf 3556941843) (lf 139103322218709) (lf 3506559) (lf 3556941843)) (node (lf 1433647) (lf 1007723) (lf 15435874371) (lf 1433647)) (node (lf 811075) (lf 140754468700348) (lf 811075) (lf 811075)) (node (lf 53331750412361) (lf 3490121) (lf 53331750412361) (lf 53331750412361)))) (node (node (node (lf 1597587) (lf 8855378520966094717072) (lf 3375457) (lf 1597587)) (node (lf 10404369013426366930962) (lf 69825364418639) (lf 1376291) (lf 10404369013426366930962)) (node (lf 3557187603) (lf 69826572574767) (lf 15435915366) (lf 3557187603)) (node (lf 118211393167559) (lf 3326211) (lf 118211393167559) (lf 118211393167559))) (node (node (lf 2617434119) (lf 999917878962077846) (lf 3457383) (lf 2617434119)) (node (lf 1351717) (lf 9445746397715736690848) (lf 17047027838) (lf 1351717)) (node (lf 35738222026805) (lf 1007715) (lf 35738222026805) (lf 35738222026805)) (node (lf 1695949) (lf 3490077) (lf 1695949) (lf 1695949))) (node (node (lf 92918464454789) (lf 68725987057741) (lf 3375485) (lf 92918464454789)) (node (lf 1433773) (lf 62129454243913) (lf 2031798) (lf 1433773)) (node (lf 69823350956079) (lf 2040025) (lf 69823350956079) (lf 69823350956079)) (node (lf 15906480269) (lf 3350935) (lf 15906480269) (lf 15906480269))) (node (node (lf 3557007381) (lf 121510330736797) (lf 16644177936) (lf 3557007381)) (node (lf 4228243495) (lf 68727060930661) (lf 117661166649416) (lf 4228243495)) (node (lf 97926681115943859833552900) (lf 1720444884832075838) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 62128917192777) (lf 3260747) (lf 62128917192777) (lf 62128917192777)))) (node (node (node (lf 1409359877) (lf 1744981) (lf 3490145) (lf 1409359877)) (node (lf 10478164998020038557708) (lf 140202833862863) (lf 2031651) (lf 10478164998020038557708)) (node (lf 1387141674136125460) (lf 9372022478413690945710) (lf 16107044971) (lf 1387141674136125460)) (node (lf 8486466157489704943750) (lf 3514795) (lf 8486466157489704943750) (lf 8486466157489704943750))) (node (node (lf 13355835527) (lf 136904298930389) (lf 3342703) (lf 13355835527)) (node (lf 6641602578041397330052) (lf 13134568226422340206628) (lf 12886392896) (lf 6641602578041397330052)) (node (lf 35738221977629) (lf 811059) (lf 35738221977629) (lf 35738221977629)) (node (lf 1794243) (lf 3227943) (lf 1794243) (lf 1794243))) (node (node (lf 112710479126669) (lf 105181121531399715726983244) (lf 3473789) (lf 112710479126669)) (node (lf 7315267629) (lf 136904835899593) (lf 116561118134336) (lf 7315267629)) (node (lf 35738356260913) (lf 8523833435) (lf 35738356260913) (lf 35738356260913)) (node (lf 6376005711) (lf 3506497) (lf 6376005711) (lf 6376005711))) (node (node (lf 46732801122309) (lf 1826911) (lf 126454307012636) (lf 46732801122309)) (node (lf 16040468655) (lf 68727060930605) (lf 16644636744) (lf 16040468655)) (node (lf 117111478853765) (lf 141304358969585) (lf 117111478853765) (lf 117111478853765)) (node (lf 101553901283135817486237712) (lf 3211601) (lf 101553901283135817486237712) (lf 101553901283135817486237712))))) (node (node (node (node (lf 1106053) (lf 114912724066449) (lf 3424599) (lf 1106053)) (node (lf 5838659603) (lf 69825498701911) (lf 548894) (lf 5838659603)) (node (lf 62126769446957) (lf 8855504637150434525356) (lf 16644751446) (lf 62126769446957)) (node (lf 1630279) (lf 141303419248833) (lf 1630279) (lf 1630279))) (node (node (lf 11074183301) (lf 118761551593620) (lf 3424613) (lf 11074183301)) (node (lf 10551960982613777399822) (lf 193520556818512) (lf 13423149128) (lf 10551960982613777399822)) (node (lf 12953510057) (lf 13577312605488510992432) (lf 16913465468) (lf 12953510057)) (node (lf 8560262142083443769540) (lf 3375385) (lf 8560262142083443769540) (lf 8560262142083443769540))) (node (node (lf 1140924421) (lf 6241869907) (lf 3482023) (lf 1140924421)) (node (lf 11879653541) (lf 1062977070777794724) (lf 14362787926) (lf 11879653541)) (node (lf 68723570810909) (lf 2040023) (lf 68723570810909) (lf 68723570810909)) (node (lf 6241755205) (lf 3326251) (lf 6241755205) (lf 6241755205))) (node (node (lf 10403094675) (lf 139103053766869) (lf 3408255) (lf 10403094675)) (node (lf 15906218149) (lf 136904835670185) (lf 13422362691) (lf 15906218149)) (node (lf 565315) (lf 1711436586065559612) (lf 565315) (lf 565315)) (node (lf 16040714439) (lf 3375433) (lf 16040714439) (lf 16040714439)))) (node (node (node (lf 1335431) (lf 123709085524113) (lf 3178845) (lf 1335431)) (node (lf 18790662164) (lf 69825498701855) (lf 15435874334) (lf 18790662164)) (node (lf 132504104607913) (lf 69826572574823) (lf 16644833376) (lf 132504104607913)) (node (lf 47833655336967) (lf 3227907) (lf 47833655336967) (lf 47833655336967))) (node (node (lf 1006706695) (lf 1540282755446358038) (lf 3359079) (lf 1006706695)) (node (lf 105563922071696) (lf 8302034753247350751392) (lf 1925288) (lf 105563922071696)) (node (lf 16711688361) (lf 8892402629997261095088) (lf 16711688361) (lf 16711688361)) (node (lf 8560262142083443769480) (lf 3490073) (lf 8560262142083443769480) (lf 8560262142083443769480))) (node (node (lf 92918464454791) (lf 1810525) (lf 3449251) (lf 92918464454791)) (node (lf 8560081976655523119240) (lf 13208364209916567142438) (lf 1491051) (lf 8560081976655523119240)) (node (lf 35738356244511) (lf 2089143) (lf 35738356244511) (lf 35738356244511)) (node (lf 14832738501) (lf 3506485) (lf 14832738501) (lf 14832738501))) (node (node (lf 29139004465171) (lf 123709890928797) (lf 3539327) (lf 29139004465171)) (node (lf 3288719399) (lf 1941739) (lf 16107044931) (lf 3288719399)) (node (lf 1614019) (lf 139104060407996) (lf 1614019) (lf 1614019)) (node (lf 62127843434569) (lf 3162443) (lf 62127843434569) (lf 62127843434569)))) (node (node (node (lf 873787397950718084) (lf 5839167571) (lf 3408225) (lf 873787397950718084)) (node (lf 102265051635858) (lf 52232641437727) (lf 1376419) (lf 102265051635858)) (node (lf 1482805) (lf 69826438291535) (lf 131956831289446) (lf 1482805)) (node (lf 127007486189767) (lf 3350935) (lf 127007486189767) (lf 127007486189767))) (node (node (lf 4764917767) (lf 119311441764553) (lf 3506535) (lf 4764917767)) (node (lf 55528894341157) (lf 9445746396616225063072) (lf 12215287860) (lf 55528894341157)) (node (lf 68723839311931) (lf 1007699) (lf 68723839311931) (lf 68723839311931)) (node (lf 1679555) (lf 3359007) (lf 1679555) (lf 1679555))) (node (node (lf 110512261111941) (lf 53332555702301) (lf 3391869) (lf 110512261111941)) (node (lf 1053944579064430754) (lf 128108608659657) (lf 16912924796) (lf 1053944579064430754)) (node (lf 69823350956063) (lf 8523849851) (lf 69823350956063) (lf 69823350956063)) (node (lf 8707854109071898083468) (lf 3375425) (lf 8707854109071898083468) (lf 8707854109071898083468))) (node (node (lf 3556941829) (lf 139103053717661) (lf 98966515908636) (lf 3556941829)) (node (lf 7449468967) (lf 62129722662989) (lf 123158724870216) (lf 7449468967)) (node (lf 117111747322053) (lf 1720444884831944766) (lf 117111747322053) (lf 117111747322053)) (node (lf 62127843385361) (lf 3293515) (lf 62127843385361) (lf 62127843385361)))) (node (node (node (lf 4630585349) (lf 1531274456545771540) (lf 3514795) (lf 4630585349)) (node (lf 88521223397525) (lf 1843297) (lf 2031779) (lf 88521223397525)) (node (lf 1387137825643986964) (lf 1974385) (lf 2031723) (lf 1387137825643986964)) (node (lf 1646665) (lf 3547567) (lf 1646665) (lf 1646665))) (node (node (lf 13356032135) (lf 136903762026697) (lf 3375473) (lf 13356032135)) (node (lf 8412526040113556504708) (lf 130307497435301) (lf 1491011) (lf 8412526040113556504708)) (node (lf 68723839311925) (lf 679987) (lf 68723839311925) (lf 68723839311925)) (node (lf 1053962173398220994) (lf 3162411) (lf 1053962173398220994) (lf 1053962173398220994))) (node (node (lf 9961593105863934074886) (lf 105180088500219139439820828) (lf 3506557) (lf 9961593105863934074886)) (node (lf 7315234853) (lf 136904835899561) (lf 126456722931776) (lf 7315234853)) (node (lf 1441187619047702576) (lf 8523833403) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7449747535) (lf 3522881) (lf 7449747535) (lf 7449747535))) (node (node (lf 117108525670547) (lf 53332690034775) (lf 131951865233436) (lf 117108525670547)) (node (lf 1450033) (lf 110016382146554406048989228) (lf 139651399532616) (lf 1450033)) (node (lf 125907571875973) (lf 141304224751857) (lf 125907571875973) (lf 125907571875973)) (node (lf 123709085573321) (lf 3391829) (lf 123709085573321) (lf 123709085573321))))) (node (node (node (node (lf 1335429) (lf 132506252353741) (lf 3473751) (lf 1335429)) (node (lf 2080563207) (lf 53332690001951) (lf 13422362654) (lf 2080563207)) (node (lf 62126769446929) (lf 9298240007368015970476) (lf 139652339056726) (lf 62126769446929)) (node (lf 47834058006599) (lf 3162371) (lf 47834058006599) (lf 47834058006599))) (node (node (lf 13221666949) (lf 120960574849172) (lf 3457381) (lf 13221666949)) (node (lf 10551960982613777367054) (lf 193520556802128) (lf 15033761888) (lf 10551960982613777367054)) (node (lf 16711688375) (lf 13577312605488242360368) (lf 17047683198) (lf 16711688375)) (node (lf 7969930299079227113608) (lf 3408153) (lf 7969930299079227113608) (lf 7969930299079227113608))) (node (node (lf 4899020805) (lf 6241869851) (lf 3539313) (lf 4899020805)) (node (lf 97318121808009) (lf 13208364209916567371846) (lf 15033876576) (lf 97318121808009)) (node (lf 139100906021021) (lf 2039991) (lf 139100906021021) (lf 139100906021021)) (node (lf 7315497029) (lf 3375413) (lf 7315497029) (lf 7315497029))) (node (node (lf 1220629) (lf 121510733455517) (lf 3441023) (lf 1220629)) (node (lf 15906349229) (lf 893035) (lf 14227767363) (lf 15906349229)) (node (lf 581699) (lf 1711436585126035516) (lf 581699) (lf 581699)) (node (lf 16040845519) (lf 3424585) (lf 16040845519) (lf 16040845519)))) (node (node (node (lf 1597575) (lf 132505178546321) (lf 3277149) (lf 1597575)) (node (lf 18790662152) (lf 69825364451415) (lf 2031646) (lf 18790662152)) (node (lf 132503030800529) (lf 62129856897103) (lf 139653010145376) (lf 132503030800529)) (node (lf 56630687948871) (lf 3252619) (lf 56630687948871) (lf 56630687948871))) (node (node (lf 1543577607) (lf 1540278906820018198) (lf 3408231) (lf 1543577607)) (node (lf 319523) (lf 9445746397716005191840) (lf 2031784) (lf 319523)) (node (lf 12685107355) (lf 9445818464106941382832) (lf 12685107355) (lf 12685107355)) (node (lf 8560262142083443753096) (lf 3522841) (lf 8560262142083443753096) (lf 8560262142083443753096))) (node (node (lf 110510650499207) (lf 68725987057755) (lf 3187075) (lf 110510650499207)) (node (lf 876591) (lf 62129454243941) (lf 1925302) (lf 876591)) (node (lf 69823350956091) (lf 1892535) (lf 69823350956091) (lf 69823350956091)) (node (lf 15906480325) (lf 3522869) (lf 15906480325) (lf 15906480325))) (node (node (lf 46732801122323) (lf 139103322218653) (lf 9663922192) (lf 46732801122323)) (node (lf 4228259887) (lf 1958123) (lf 2031683) (lf 4228259887)) (node (lf 1630403) (lf 2089087) (lf 1630403) (lf 1630403)) (node (lf 62128917192783) (lf 3195211) (lf 62128917192783) (lf 62128917192783)))) (node (node (node (lf 1089541) (lf 6107619411) (lf 3440993) (lf 1089541)) (node (lf 1286173) (lf 69825364418591) (lf 1490979) (lf 1286173)) (node (lf 33538661834789) (lf 69826438291503) (lf 16644882534) (lf 33538661834789)) (node (lf 113812943986823) (lf 3416479) (lf 113812943986823) (lf 113812943986823))) (node (node (lf 4765048839) (lf 136903762043093) (lf 3178861) (lf 4765048839)) (node (lf 55528894275589) (lf 6913040483) (lf 12080472116) (lf 55528894275589)) (node (lf 68723570860085) (lf 1007667) (lf 68723570860085) (lf 68723570860085)) (node (lf 1695939) (lf 3522847) (lf 1695939) (lf 1695939))) (node (node (lf 110512261177481) (lf 68725987057693) (lf 3416479) (lf 110512261177481)) (node (lf 3288703013) (lf 132506789388489) (lf 17047142526) (lf 3288703013)) (node (lf 11732696719070832476190) (lf 8389615707) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 1695823) (lf 3408193) (lf 1695823) (lf 1695823))) (node (node (lf 5704687637) (lf 139103053652125) (lf 12215091228) (lf 5704687637)) (node (lf 4228243471) (lf 62129722662957) (lf 126457259802696) (lf 4228243471)) (node (lf 125907840344261) (lf 1720444884026638398) (lf 125907840344261) (lf 125907840344261)) (node (lf 62128917192721) (lf 3342667) (lf 62128917192721) (lf 62128917192721)))) (node (node (node (lf 4630683653) (lf 1531270608053633044) (lf 3539297) (lf 4630683653)) (node (lf 103914654638229) (lf 53332690051153) (lf 12080971828) (lf 103914654638229)) (node (lf 1387141674136010772) (lf 62129722695729) (lf 2031851) (lf 1387141674136010772)) (node (lf 12101532530700077023300) (lf 3383707) (lf 12101532530700077023300) (lf 12101532530700077023300))) (node (node (lf 1122313) (lf 136904298930377) (lf 3408241) (lf 1122313)) (node (lf 1368103) (lf 129757943210180) (lf 1597622) (lf 1368103)) (node (lf 68723839311917) (lf 1666398938913718322) (lf 68723839311917) (lf 68723839311917)) (node (lf 5436448837) (lf 3244331) (lf 5436448837) (lf 5436448837))) (node (node (lf 7674638247921714299016) (lf 105181121517887267174711324) (lf 3539325) (lf 7674638247921714299016)) (node (lf 11879686309) (lf 128108474212521) (lf 12885778496) (lf 11879686309)) (node (lf 175926223028284) (lf 2072701) (lf 175926223028284) (lf 175926223028284)) (node (lf 14027448519) (lf 3547567) (lf 14027448519) (lf 14027448519))) (node (node (lf 117108525670533) (lf 69825498701915) (lf 16644276252) (lf 117108525670533)) (node (lf 35737416622097) (lf 139104396091621) (lf 16644735060) (lf 35737416622097)) (node (lf 125908377182341) (lf 141304224751841) (lf 125908377182341) (lf 125908377182341)) (node (lf 132505178595529) (lf 3424597) (lf 132505178595529) (lf 132505178595529))))) (node (node (node (node (lf 1597573) (lf 132505178579089) (lf 3490135) (lf 1597573)) (node (lf 5838725143) (lf 69825498701903) (lf 14362001438) (lf 5838725143)) (node (lf 97318524493969) (lf 9298226494919463764140) (lf 126458870415456) (lf 97318524493969)) (node (lf 56630151028807) (lf 3187075) (lf 56630151028807) (lf 56630151028807))) (node (node (lf 7231862348606289805445) (lf 990910679573102740) (lf 3506533) (lf 7231862348606289805445)) (node (lf 123705863938193) (lf 123710025212065) (lf 15436415078) (lf 123705863938193)) (node (lf 16711606441) (lf 13577312604388730732592) (lf 16711606441) (lf 16711606441)) (node (lf 8560226109437932765320) (lf 3424537) (lf 8560226109437932765320) (lf 8560226109437932765320))) (node (node (lf 4899086345) (lf 14967087323) (lf 3391859) (lf 4899086345)) (node (lf 11342749833) (lf 13208364209916567371814) (lf 15302312036) (lf 11342749833)) (node (lf 139101174472861) (lf 2089191) (lf 139101174472861) (lf 139101174472861)) (node (lf 7315628109) (lf 3391797) (lf 7315628109) (lf 7315628109))) (node (node (lf 1946329107) (lf 123709890928845) (lf 3473791) (lf 1946329107)) (node (lf 15906218125) (lf 909419) (lf 14362001475) (lf 15906218125)) (node (lf 680003) (lf 140754468831452) (lf 680003) (lf 680003)) (node (lf 1712209) (lf 3457353) (lf 1712209) (lf 1712209)))) (node (node (node (lf 1335443) (lf 132506252353681) (lf 3318163) (lf 1335443)) (node (lf 18790645768) (lf 52232909938719) (lf 17046683678) (lf 18790645768)) (node (lf 3959857203) (lf 62129856897071) (lf 16644866148) (lf 3959857203)) (node (lf 56630687883271) (lf 3293443) (lf 56630687883271) (lf 56630687883271))) (node (node (lf 1543626759) (lf 1540282755446259734) (lf 3424615) (lf 1543626759)) (node (lf 1351843) (lf 9445746397716005126304) (lf 16912810108) (lf 1351843)) (node (lf 1548349) (lf 9445818463007429755056) (lf 1548349) (lf 1548349)) (node (lf 12175328519692063703106) (lf 3326235) (lf 12175328519692063703106) (lf 12175328519692063703106))) (node (node (lf 110512261111943) (lf 53332555816989) (lf 3219847) (lf 110512261111943)) (node (lf 10994736881380318609442) (lf 57731273498697) (lf 16107618416) (lf 10994736881380318609442)) (node (lf 35738356146207) (lf 1761463) (lf 35738356146207) (lf 35738356146207)) (node (lf 15906611405) (lf 3277119) (lf 15906611405) (lf 15906611405))) (node (node (lf 1946329093) (lf 139103053717709) (lf 12214992912) (lf 1946329093)) (node (lf 7449485359) (lf 1941613) (lf 2031811) (lf 7449485359)) (node (lf 97926090784102505085681668) (lf 1720444884832075870) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 62128917192781) (lf 3244363) (lf 62128917192781) (lf 62128917192781)))) (node (node (node (lf 872488965) (lf 5839151123) (lf 3473761) (lf 872488965)) (node (lf 51129237069845) (lf 140202833862875) (lf 1491107) (lf 51129237069845)) (node (lf 1387141674136125476) (lf 110620845065368920025317422) (lf 139653412798566) (lf 1387141674136125476)) (node (lf 127007083520135) (lf 3449251) (lf 127007083520135) (lf 127007083520135))) (node (node (lf 13355786375) (lf 123709622493385) (lf 3285391) (lf 13355786375)) (node (lf 125905424130181) (lf 13134568226422340206660) (lf 16644472884) (lf 125905424130181)) (node (lf 35738221977645) (lf 811091) (lf 35738221977645) (lf 35738221977645)) (node (lf 1794255) (lf 3211559) (lf 1794255) (lf 1794255))) (node (node (lf 756683911430455428) (lf 68725718556749) (lf 3441021) (lf 756683911430455428)) (node (lf 4094042157) (lf 132506789388457) (lf 109964048269376) (lf 4094042157)) (node (lf 1581121) (lf 8389615675) (lf 1581121) (lf 1581121)) (node (lf 5436465223) (lf 3440961) (lf 5436465223) (lf 5436465223))) (node (node (lf 29139004465157) (lf 9298167940976811278492) (lf 109961632350236) (lf 29139004465157)) (node (lf 7449600047) (lf 68727060930637) (lf 13422649416) (lf 7449600047)) (node (lf 125908377215173) (lf 141304359002305) (lf 125908377215173) (lf 125908377215173)) (node (lf 101553310987325458780586000) (lf 3178833) (lf 101553310987325458780586000) (lf 101553310987325458780586000)))) (node (node (node (lf 10000343173) (lf 120960776315076) (lf 3375461) (lf 10000343173)) (node (lf 10551960965571011592206) (lf 193520556818524) (lf 1491112) (lf 10551960965571011592206)) (node (lf 12148056213) (lf 62129722499121) (lf 16644964464) (lf 12148056213)) (node (lf 12101532530700077023240) (lf 3178761) (lf 12101532530700077023240) (lf 12101532530700077023240))) (node (node (lf 1140924423) (lf 1794139) (lf 3441009) (lf 1140924423)) (node (lf 1324083581831888902) (lf 129757943210148) (lf 13423263816) (lf 1324083581831888902)) (node (lf 68723839311901) (lf 2089209) (lf 68723839311901) (lf 68723839311901)) (node (lf 6241787981) (lf 3260715) (lf 6241787981) (lf 6241787981))) (node (node (lf 7674638256168252833928) (lf 123709890978005) (lf 3359103) (lf 7674638256168252833928)) (node (lf 15906250925) (lf 136905372803241) (lf 131954281152576) (lf 15906250925)) (node (lf 175926223028272) (lf 1711436586065690716) (lf 175926223028272) (lf 175926223028272)) (node (lf 14966989007) (lf 3178821) (lf 14966989007) (lf 14966989007))) (node (node (lf 810733704834072708) (lf 53332690034719) (lf 139648446742556) (lf 810733704834072708)) (node (lf 62126769446959) (lf 139104396091597) (lf 126458199326806) (lf 62126769446959)) (node (lf 8412634141899923931268) (lf 141304224686305) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 123709085556937) (lf 3490133) (lf 123709085556937) (lf 123709085556937))))))
set_option maxRecDepth 65536 in
private def p2599041 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8a2293c1890451 0x1052294c18d0502 0xdca295c3a70896 0x84c115452d86a6) (w 0x14be19983728427 0x10f4210c4550841 0xe74200822e8a63 0x14d604685338746)) (q (w 0xa141174537850a 0x14ee23084008a73 0x1154229453d87c6 0xd7c2a0c4130a7f) (w 0xc2c1b84543853e 0x26c03180928a8b 0x8ac29d83a280c7 0x26e19d822a8127))) (q (q (w 0x11442a3c46108bd 0xa541b183730a93 0x14fc21e454b86a6 0x4e40388118887b) (w 0x21c29c454d8676 0x135c11d84d88a73 0xddc1b444d989c2 0x153e22a83d486ef)) (q (w 0x117c2a8c4610821 0xa8a2aac2a30aa7 0x110c20245578822 0x11541fd44058862) (w 0x15462a8840087f7 0xf6420cc41b0831 0x156e2a783c68ab3 0xdba2aec35306dd)))) (q (q (q (w 0x1154209455f8666 0x5ce0b9821e8ac3 0xf4a2b1c35306e1 0xf4c0af456588c2) (w 0xdc42b3c45f073a 0x15ae23084508ad3 0xfca1d8c3990761 0x33c0d783c1081e)) (q (w 0x15be09783688adb 0xf0e06783930785 0x8822b8c30b06e9 0x11541e3457384e6) (w 0x126c27780128aeb 0x13be20d83ca8937 0xdd222fc56508bd 0x118421545658ace))) (q (q (w 0x15de1ac83728acf 0xc621e0c3c1019d 0x734194457983c6 0x91c0e581ba8af7) (w 0x72e15882b303c2 0x115a04cc2550131 0x49c25142478896 0x9541b1457d897e)) (q (w 0x16061e9815c8aff 0x5742a7c54f08a5 0x16160bb82c08b07 0x1194201c44b0805) (w 0x112c1f245878452 0xa8c0cf84150b13 0xef4224838a8b17 0x38c182458d8002))))) (q (q (q (q (w 0xd8a2c7c2bd0582 0x11241f745918a82 0x165614182288b27 0x34e0a2814901a5) (w 0xe420a2c55306e5 0x106c20341498726 0xe74208829e8723 0xe7611483938802)) (q (w 0xf1a200c35306c5 0x150415244078ac2 0x12e4095849e8ac3 0x101e20381188b2f) (w 0x166626382f1099d 0x156e08c855b02b9 0xa7a2cdc1f10549 0x37c19445918b22))) (q (q (w 0x37e1948307065a 0x5842cec54f06c1 0x49424f459f8276 0x14de04385368b43) (w 0xeb21f4c41b07d1 0x7d415143ad8736 0xd8c199821a83eb 0xe5c1cc845707fe)) (q (w 0x21ccc3c90796 0x86a1c5c38d0716 0x115c19d839707fa 0x86e1cc83630232) (w 0xd7a1c6c2ef0655 0xe6c1e641c5838a 0xf262c680ce872f 0x4621e6c12b0945)))) (q (q (q (w 0x33a1ccc3350732 0xccc1af43bd877a 0xfbe1f781ae87fb 0x11021ffc54f06c9) (w 0x115e20b84418886 0xf6c193839b0889 0xea422183e6864f 0xea619a83728737)) (q (w 0xe161c383850001 0xf5c1c3c44b074d 0x21c24043a78116 0x1116022808e87cf) (w 0x1202251c12b0b41 0x16360ae854f82a6 0x23a0bec17d0581 0xcd41b145a180e6))) (q (q (w 0xf1c22985a38232 0x13bc08c4395872a 0xa8a1e3c08b0756 0x232229c22f0aa2) (w 0x49c257439b8736 0x49c24e44af89a6 0xf2c2d1449d8966 0x7c422944ef88b6)) (q (w 0xbe40a083608b47 0xe9e1d381608b4b 0x169e14a815306e5 0xb1219cc3390571) (w 0x16ae11685a9866e 0x11922d6c30b06dd 0x91c21145af8896 0xd842b5842a848f)))))) (q (q (q (q (q (w 0x108e15a82f1058e 0x10fa215c3370591 0xc2c211443f8896 0x14c4191442386a6) (w 0x16c619882c48ad7 0x10c22d7c5af085d 0xbc41b044318886 0x109622184248b67)) (q (w 0x21f2c43f07c9 0x54c2a541498292 0xc941f2819e887f 0xb1a0f9c1f30616) (w 0xf741ed4443856a 0x152e2d7837487b7 0x882217c44b085d 0xf741da444b84d2))) (q (q (w 0xf761a985a6876b 0x169e269813f08e9 0x164e0d7859307c1 0x66218cc2ed0631) (w 0x5ac0c0419982da 0x5fe0b5817e8303 0xc12181c2eb0605 0xbac183430585d6)) (q (w 0x2e605780b885d7 0x15e2057c0af0175 0xb9417d40bb85da 0x2b605680be85db) (w 0x5ba05fc16302e1 0xb9c18b416f82c6 0x5ae0b581ca82e3 0x7ca0e5c2cd0845)))) (q (q (q (w 0xe3c00041f385a2 0x61c4800085f7 0x33a183c3bb019d 0xfac0d740cf877e) (w 0xe261f681ae862f 0x6ba1c7c3f1035d 0xfd40d743bb87e6 0xcf6223833c835f)) (q (w 0xcf21d9c4610765 0x106c1d5433d88aa 0xc1e22683068757 0x218bc44d062d) (w 0x113c1c44001889e 0xee622483b88713 0x33a1dfc44907c1 0x10dc1c740cf886e))) (q (q (w 0xbee20782fa871f 0xeba1ddc40f0775 0x6d400943af87a2 0x5b60b68012836b) (w 0x4a0d9c1b30025 0x128400941b98372 0x4e25e801287a3 0x6ea008c0110375)) (q (w 0x340dd4007800e 0x6ee24983d0801b 0xf22009c4970025 0x6b21e4c111021e) (w 0xf4610482d502ee 0x1c00680110935 0x3941b443e18a3a 0xb840d540e58606))))) (q (q (q (q (w 0x4fc23943038412 0x3941b3413f8276 0xf7e1ef816e81cb 0x15da10dc3990435) (w 0x7bc0d7439984fa 0xbcc19043eb83da 0x93c13e829e85e7 0xfb6137817284fb)) (q (w 0xb12033c06705f5 0x12321f8c2b50616 0xba41af43f38516 0xfd61ab836286bf) (w 0x7e60fc831707ed 0xd921afc2e506bd 0x4cc1fa40d781ae 0xce01982c887eb))) (q (q (w 0x3be07780eb0885 0x5ba018c0310065 0xad415b4033837a 0xfde0f483ee837b) (w 0xa1c15181db06dd 0x4cc0a5815c881f 0x35e06c80d68267 0xdc220dc3ab0115)) (q (w 0x10e40b8442386b6 0x5561e7815482e3 0xf3e1c383d702b9 0xf82123c247056d) (w 0x100221bc1fd0402 0xd4c2c844398b06 0x11262ce815c888f 0xa7a11ac2350441)))) (q (q (q (w 0x95414f444d8ab2 0xa8622b82a0889f 0x4f417c83ff02c1 0x13410681aa87ff) (w 0x6ac01081a2809b 0xa7c2a9836e8043 0x3be077815e88ab 0x138a0bfc1cd02fd)) (q (w 0x115e0b28163033a 0xa8a230c10102c1 0x4ec1b044738512 0x118c29f85b28927) (w 0x12860f08198892f 0xd9a25ec37f06cd 0x6240f9455385fa 0x104429d822a83e7))) (q (q (w 0xbc412383648ab3 0x156414f42478276 0x84e29d82128ab3 0xd922bbc2850ab1) (w 0x10ac29345618ac2 0x15e614282a28857 0x51e0a3827306ed 0xb120a2c145053d)) (q (w 0x5dc10f4377880a 0x7ca2c1c237080b 0x159c2d541f3808e 0x84c1d1459d8a76) (w 0x16ae104832e8427 0x16d615a82cd0571 0x93413d82150ab1 0x166c2a083648b6f))))))) (q (q (q (q (q (q (w 0x5822a0c25105ee 0xf2a06bc13d01ae 0x94110441b8836 0x1c40454025843e) (w 0x1f40bc82268b37 0xdfc10782ae82f3 0x89e0bb8222841f 0x32a157c2390895)) (q (w 0x2f605e80b101f6 0xc8210ec0750439 0x87215bc2b70a62 0xc1210ec16302ce) (w 0xfa422b40e781ce 0xc1616882c50866 0x149c168853d08ad 0xfa60b384e303e2))) (q (q (w 0x5a40b2830b0609 0x16402f416989c6 0x5dc0d1405f840e 0x6960ef81a4840f) (w 0x6b2182c285053d 0xa1411444578412 0x5720b3c16702ca 0xdc0cc44e38276)) (q (w 0x14c60d181ad03c6 0xb1416480f30159 0x1b403c81488593 0x7ec0ff800c80f3) (w 0xf261e481188a7b 0x15fe1a981430afd 0x22a0b9c26702e5 0x157c11543cf879e)))) (q (q (q (w 0x16e611982268abf 0x8922a5c54b058d 0x49c24845bb82ee 0xaca248c4950932) (w 0x54c0ae41df83be 0x12660df825c892b 0x16f610482370565 0x103c0eb83330b29)) (q (w 0xbfc102832e83af 0x103e2d785ac840b 0x1012073c1d101cd 0x8dc1e841d18466) (w 0x165611b844a87a3 0xffa1f8c2cd07e1 0x1bc03343ff8206 0x2d408d40678922))) (q (q (w 0x84e109808a80df 0xaa2162c1890589 0x8aa2d7c209046e 0x62411645bf8106) (w 0xa2c1428504845b 0x121c141848e8a0b 0x95423e45058a0a 0x15462a8822e8b83)) (q (w 0xc920efc1df0559 0xdba075c0eb01e6 0x157a079c359051a 0xa7a2e1c087052a) (w 0xe122e2c2a3037e 0x124400043858922 0x52624881488003 0xbea1c5c4910715))))) (q (q (q (q (w 0x12441e042fb8922 0xf0e24883c28783 0xc1a1dec4910779 0x124406743078922) (w 0x15b6248856c819f 0x1e21e4c4910791 0xd0426440798922 0xa2c1d4855a8923)) (q (w 0x17140d745c782a6 0xe3e1c7840c8b93 0xbc0a4440d8932 0x25c03580a10146) (w 0xbc051406b80ee 0x1b403c80910142 0xebc205806b0932 0x17140ed81af062e))) (q (q (w 0xecc173829f0546 0xbe1ec841907a6 0x14b41ba815d09da 0xa2c1b9835b0732) (w 0x15b2035c5c702a6 0x8d2036c1f90202 0xa7c27384e50496 0xfec20c8167043a)) (q (w 0xf541ec802f0a76 0x194035815d07a6 0xe641b9835b0b8e 0xa2c0a983750a5a) (w 0x11ac1ed815c805f 0xcaa017c153005e 0x152a035c0e301ba 0x1de15a830b059a)))) (q (q (q (w 0x1260248385073d 0x1e61de83b90159 0x96a048c149035d 0x84a04bc3170816) (w 0x9ec1f740a3810e 0xd4c2a241678502 0x87617c856c83b7 0xafa11ac1890339)) (q (w 0x1d405140c38186 0x151c29785268147 0x4f42b6425b8a76 0x159c0c4842a8517) (w 0x8dc18142f98a76 0xdce187856c86b7 0xdd626681270955 0xdc21c2c1030ad9))) (q (q (w 0xe661858353092e 0x16cc19181590a89 0x10c429f843b08ce 0xc2c178842d0ace) (w 0x11340b0415986a6 0xebe2c385ac873f 0x119419b842f0589 0x62418585ad075e)) (q (w 0xa1c189836e858b 0xc1e1838434850f 0xfaa189c14d0845 0xebe14f82a3049a) (w 0xece04180890291 0xee61ab813506c1 0xc821fdc3530b59 0xf02192c32501b2)))))) (q (q (q (q (q (w 0xb1a205c151029a 0x1472078c0f101ee 0xc8428c42c786ea 0x4dc059811c86eb) (w 0x52c0a783bc8847 0x5ae163816a8857 0x163a069c2c701a5 0xb1c06f4431858e)) (q (w 0x1e163800681bf 0x42006c2c70019 0xb1c29e4011858e 0xc601882c8858f) (w 0x45a164c13b06c9 0x4dc1e04435866a 0x10d41b1444d8262 0x125e17085aa886b))) (q (q (w 0x166a24cc0870115 0x7240d344ab810e 0x824170832c899b 0x14761c8822889cb) (w 0x13920adc0ff02b5 0x14be08582e10a62 0x672244c2950911 0x39c0134531837e)) (q (w 0x39e142848c804f 0xbea29ec2950919 0x48425b4545802a 0x10f42d94121824e) (w 0x161e18585b08a97 0xafe17e82d7057d 0xa040f6818d08a5 0x87617b821c85af)))) (q (q (q (w 0x12cc090812909a1 0x21c24644b38242 0xa5c14c83e08b1f 0xa6603a84b2852f) (w 0x6a40d681dd0331 0x166e1d981ae83bb 0xb7405b817b0585 0x26e04d81188587)) (q (w 0x2dc0bd80270585 0x5ee18382ec804f 0x624293833106ed 0xd2c26842c3858a) (w 0x21c14a821285db 0x48e09184d08427 0x242183c1270971 0xc82048c18f031a))) (q (q (w 0x3f42b2433187ca 0x84c1a5852486ef 0x13442598075091a 0x12ce240812707cb) (w 0x602161c30b0585 0x31c06482bf040a 0x82418180210346 0x81609384ce8043)) (q (w 0x84e14c82130965 0x5340a8810300f1 0xafe19f84d48533 0x34c1b444b3824e) (w 0x84c25983e481a7 0xc1e09583068427 0xea21f2c1230959 0xd1424f43a988be))))) (q (q (q (q (w 0x15ac2da45b1895a 0xc0413a83668ad7 0xd9c0e480e48b8f 0x172e07f844c8393) (w 0xdca2e6c26d01a5 0x1640e94373861a 0xc040ba82750406 0x74e1d4855a80b3)) (q (w 0x9a0acc2cd02b1 0xb9410e402780a6 0x2460b280908407 0xb120b2c2e706e5) (w 0xb44161421d85a2 0xb0e166856a84eb 0x15da010c37f0041 0xb8401042c5810e))) (q (q (w 0xb8625985b08043 0x572180c195034d 0xc442b241d383a6 0x84e10985b08623) (w 0xdce08180ff0785 0x24a055c0550155 0x22a1d4c499010e 0x106c08d40938126)) (q (w 0xf02088c1110106 0x24a08dc40b0622 0x46a049c2170106 0x22a08dc131026e) (w 0x2d41e443118a66 0x46a20dc423023a 0x102c0e9411b8b96 0x14ce205815c8847)))) (q (q (q (w 0x22a2b5c07b0ae5 0x15de151852b8a56 0xfaa2e5c285010e 0x75c15145cf8292) (w 0x33e067815483af 0x556131826f07c1 0x9be1a6834109a1 0x74a1a6c4950a49)) (q (w 0x4ac26845d182a6 0x5f605b817c8ba7 0x6b22eac44d0835 0x3540b0420b8416) (w 0x34a2ebc137023a 0x29c10745d984e6 0x1040c58534841f 0x494267418b8112))) (q (q (w 0x176e1768524824b 0xa342eec2150455 0xa8c13e83f68bbf 0xf0c0b843f78b8a) (w 0x98e131821e82e3 0xea41d285750a99 0x15ca1d4c0710956 0x14ec04d43c380ca)) (q (w 0x22c1d283a30aea 0x13e2255c0710137 0x87a2b9c471008e 0x961b3802502fe) (w 0x920bfc3450921 0xe6c0cf402586a2 0xe6e043809a86a3 0x178611b81fb0551)))))))) (q (q (q (q (q (q (q (w 0xaa2030c06100fd 0x722154c23703fe 0x9a41b441c984d2 0x94e12982a48bc7) (w 0x87610e833304e9 0x972129c1ef04a5 0x14ec0eb425d871e 0x93c1f541d78a8e)) (q (w 0x3ca127c2a3053e 0xb9c1ba42758616 0x6c05f437585ca 0x52205fc19f033a) (w 0x69a0cec07300d2 0x1e20cfc2dd02ee 0xb742c241a781fe 0x179e11b83ec8bcb))) (q (q (w 0x1a2f4c0690125 0x8ba100c1fd0402 0x16fa2f5c089031e 0x63c2ce45bf842e) (w 0x122410e459d8112 0x19c22282fa8913 0x135c10e84de80cf 0xdd2222c28309b6)) (q (w 0x12a21bac51903e2 0x1372254c4cb024e 0x124a25ac4b50926 0x50c2c844d78a92) (w 0xd1426144db84aa 0x12522a4c34309bb 0xd3c26845ed87b6 0x152610985490a06)))) (q (q (q (w 0x112c124812d00c5 0xd14260406384c2 0xda403184fd025b 0x18e2a48261055a) (w 0x8d2124c5d3093d 0x64045423585a2 0x3fc0fc4261811a 0x84c26040fd81fa)) (q (w 0xbca156c4c303f3 0xa0c10e42f383de 0x112e09c802e868b 0x8b224fc1890b45) (w 0xe8c2ba853b0a9a 0x8b6038808b074a 0x2fa298c1c30a61 0x25a18fc2f1063e))) (q (q (w 0x49c0094097838e 0x3c00580050027 0x3c002849a8a93 0xce403745a38016) (w 0x1be05a85750842 0x3c0dd85490b45 0xc8a002c00b000a 0xb3418583530a96)) (q (w 0x4140b0400b85e2 0x6ec00983e0801f 0x140dc81b3036a 0x6ce16c84308027) (w 0x1220dcc26b043d 0x8ec10f41bb8106 0xce603480008647 0x3be15a80f101dd))))) (q (q (q (q (w 0xb1c00880070025 0x1d41cd40f183fe 0x15d429f843483ff 0xe6e12882a4858f) (w 0x114a163c2c70825 0x16ca21ac28103d2 0xe5c22c8117066a 0xbc42da8429084a)) (q (w 0x10a609384d4822f 0x12c22a4c4b10a4a 0x69411844298852 0x1c40a1811c834b) (w 0x6c40db82768463 0x6de16c82068363 0x6ca103c283088d 0xfc20d9c17302ee))) (q (q (w 0xc03f415982b2 0x7ce08281f280ff 0x9de17882cd0379 0xe2a16cc52b0549) (w 0x1792223c0450082 0x127425b40b7816e 0x12de294856c8963 0x89201ac03500f1)) (q (w 0x15b2112c17700f6 0x2403f452986ae 0x5840a7828a8013 0x11ca03fc13302be) (w 0xd4c26d413383d2 0x102c0e383ba82bf 0xdc41b083630522 0x151c22e80f30aba)))) (q (q (q (w 0xa2e1a983c5072e 0x75a19cc0730671 0x6c0b741d78506 0x8a419b803082df) (w 0xc62b3853b045e 0x21604080850715 0x33e07f8103019d 0x140a19bc2950ac9)) (q (w 0x15b21b8c4fd0426 0x5741b280ed0382 0x35e06b83f502c2 0x57612f826707c1) (w 0x83a0e0c2670551 0xdf42f1420f84da 0x5ce11b81728553 0x6da0dcc2390371))) (q (q (w 0xb9c0b841b78476 0x6ce11d81b282e3 0x4420c2c1850869 0x6fc206411180d2) (w 0x1b406680fc85cf 0x33618e831e80db 0x12d206bc35f01ad 0x4f423040fd85ca)) (q (w 0xc762bd80de827b 0xc7e1aa824106c5 0xd7e1ee845f0929 0x88206ac0d50571) (w 0x56426342b980f6 0x56626984d50972 0xd8e2648127094d 0xc6219bc153066d)))))) (q (q (q (q (q (w 0x125c0f282eb01a2 0xd6c0db80c901be 0xb7c0b982090682 0x6de135817881bf) (w 0x75a0f2c25f0b05 0xd961d183ad083a 0xaf21eec1290939 0x93a1fac175099a)) (q (w 0xfac1cd440d82ce 0xebc140827b035e 0xc5e18b83de8737 0xebe14285510609) (w 0xf7e13d82150739 0x73e15e81cf0861 0x14ba1f5c087045d 0x70c0e244358412))) (q (q (w 0x7600e8316838b 0x4a230c5870b59 0x115a239c07d00f6 0x8240b584a1006e) (w 0x15641998144806f 0x6540d1416b8506 0xee61dc856c892f 0xa7a06dc0db0239)) (q (w 0xcd424942c7858e 0x8be1c9822e8927 0x4a1c9c3e70985 0x46224ec1790572) (w 0x19411044938926 0x5260a4839a894f 0xe6e26281270949 0x1202252c13b06bd)))) (q (q (q (w 0x14b225ac13b06be 0x1772266c4e308be 0x16941dc452b84f6 0x9a40e482b28773) (w 0x3400880128393 0x1a42234007800e 0x49c25f4011811a 0x14be09d83dc8a5b)) (q (w 0xfec23583db0b19 0xd0409384c909aa 0x12bc19f820504f2 0x81618384af0a5e) (w 0x9a42c183ed01c9 0xc1e26182130982 0x14b411e81270686 0xd6a102c20506fa))) (q (q (w 0x27400484a10156 0x9a411083690b7a 0x115c17f81808157 0xc02784bd0aa6) (w 0x78401b8199054e 0xd041a180ab0042 0xe0411e812905be 0xde1a9859e8043)) (q (w 0x32c07d84b909aa 0x8425782ef0576 0xb7c22b81290962 0x49c02783030076) (w 0x814251833f047a 0x2ac061832e8157 0xc1c082090302 0xb7c11e804f08ae))))) (q (q (q (q (w 0x3e405d40ab840a 0x5d40e6831d065e 0x13c22b83030156 0x8f41c082df0682) (w 0x81425180210412 0x135c1b740ab867e 0x12c413c84b306a6 0x128c01084af0252)) (q (w 0xc2417784b9040a 0xc0c06484e50b56 0x128c1a080ab0942 0xb7c1c08343024e) (w 0x16aa055c23d040a 0x2ee07c80d105d6 0xcb418e80c908ad 0x2ec18c40c38412))) (q (q (w 0x5cc02783d10186 0xd0c06f84a103c2 0xd0411e80210156 0x128c1c082df067e) (w 0x18a010c52d040a 0x117c0ed406386fa 0xab2055c153092a 0x133a05dc1270686)) (q (w 0x60c0d9817f02b2 0x4ac1ae8127067e 0x11ba061c0bb0a5a 0xf6c064c4cf001e) (w 0x12e409d840108ba 0xb8c0d5805507ba 0x7ec061824b024e 0x4ac133825f000e)))) (q (q (q (w 0x14b405d84b3047a 0x11240c782988187 0x16640ac81cb0016 0x133c1a9835d098e) (w 0x132426185a70996 0x12e4095834106ba 0x4ac1a181270b06 0x2c05e811681bf)) (q (w 0x131c26784c90396 0x4a425884b90276 0xae4009804f0b06 0xd0406180df036e) (w 0x49c259812b067e 0x14b417180bb047a 0x4fc2a784388017 0x4a4125826b0972))) (q (q (w 0x4ac00583810b5e 0x14b405d81270966 0x1784003400b8042 0xdf413480630382) (w 0x8405d800b095e 0x122a005c52d047a 0x2cc16140218682 0x101a031c10305ea)) (q (w 0x9cc0bc40bb866a 0xbc417b80be817b 0x30e20280e4817f 0x35a06fc3090719) (w 0x62401840d7863e 0x39612683de8063 0xe2a07cc4470b41 0x2240418167002e))))))) (q (q (q (q (q (q (w 0x22c047844f0132 0x13bc1d284130762 0x3ee12a8071072a 0xcec08780ed096d) (w 0x175c12684e302c2 0xe5429d83d90232 0xe941d183ab0aea 0x4ec10d40ed8276)) (q (w 0x3b412883948233 0xbdc2b04129874a 0x3b4047412b83de 0xd54126859081db) (w 0x5ce12d8580827f 0x12c20bac2dd0959 0x44c05c411f823e 0x2be08980ae8173))) (q (q (w 0x3f2030c11300c1 0x44c00440fd8226 0x99413880068013 0x6060ba84308227) (w 0x45a078c1fb01e1 0x4aa059c1410166 0x14fc24941ab84a2 0xd0c26841b38aea)) (q (w 0x36406a41b7869e 0x8c07180b881ab 0x36616082bd0446 0x38e16a82010359) (w 0x7060a182550729 0x15c16a80c70b09 0x68c1068227003e 0x73616a81770352)))) (q (q (q (w 0x15a0edc3830869 0xac40548227003e 0x8240bb84a103b6 0x89a054c38307a2) (w 0x31405c401f803e 0x117417782c883b7 0x8c406283970656 0x2a403584e10172)) (q (w 0x68400f81b103c6 0xb540bb81dd0332 0x11f40db81cd0496 0x1522054c5230162) (w 0x5742858207068e 0x148c0a180a90326 0x140c23e81cd0496 0x76c19540a9836e))) (q (q (w 0x8c0f181dd00d6 0xbf40aa826f086e 0x5dc0548263044e 0xb040db81cd05aa) (w 0x362011c2d502ee 0xb540bb819b0016 0xbf41bd83288017 0x6840f1800b0362)) (q (w 0x8c1a081dd0332 0xb540bb81cd036e 0x2c00482268017 0x125a004c177043e) (w 0x15a005c00d03fa 0x68c2c2820d018e 0x89c03d816d0352 0x9c4132800b000a))))) (q (q (q (q (w 0x5dc16a8009080a 0x2c00f80e28017 0x5dc004840504ca 0x89c08f85848013) (w 0xc02004c2d50012 0x150a005c1b5009e 0x361a9845501be 0x7e26881210959)) (q (w 0xaf2011c0090476 0xb540bb805785fa 0x2a616a858480d7 0x14ec2f581110a89) (w 0x3dc0b883c10172 0x4d40a0810b0822 0x3414f814508aa 0x146c276831b040e))) (q (q (w 0x10dc14183530162 0x3205cc3e103aa 0x9c421b80b901ba 0xa0c26d847d04ca) (w 0xbb4125852506a6 0x140c11b850b05aa 0x1ac29180230466 0x3605480090476)) (q (w 0x136409d80e7058d 0x148c05480b1001a 0x8640cd824b00d6 0x8ec28182370a16) (w 0x3601180090466 0x142c11980e70a05 0x1ae00482370476 0x26a036c06d02c1)))) (q (q (q (w 0x16ec03280a98b1e 0x34119850300d6 0x1364011813b0476 0x360cd80090432) (w 0x5dc00680570a45 0x36004823b05aa 0x34004823b0245 0x26004823b095a)) (q (w 0x12b2006c07b044d 0x151c2af4023833e 0x31c2f240578a76 0xb4c0e7406b895a) (w 0x5d40d4407b8a2a 0x3c40ba81ac8163 0x5dc285823703ca 0x4ac07d40b980d6))) (q (q (w 0x3141a48502818b 0x146c27680090a3e 0x92c29180b9003e 0x4fc07f8528818b) (w 0xffc073839f0b22 0x146c276812309c2 0x2428f85230256 0xd2428184ad0172)) (q (w 0x31423e811303aa 0x5dc0c040c58496 0x11f4063c2710012 0x7c29180c50286) (w 0x1ec1f983fa818b 0x11f42bf84510a8e 0x5dc0628525018e 0x2e400f80090a3e)))))) (q (q (q (q (q (w 0xccc1ce407b8a46 0x60c29180e70a86 0x4c0be84ac818b 0x31412a847d044a) (w 0xaf41fa82ef032e 0x1ac0bb82d30862 0x74428185230012 0x8a2062c0b900f6)) (q (w 0x63429d85670b52 0x522063c281061a 0x3661d5841904c2 0x126c03e80270959) (w 0x1ec11280090052 0x114c00c85ce804f 0xa1404385370622 0xbdc1fe82c48033))) (q (q (w 0x17ac06c407d84a2 0x170411740d98722 0x1454291818f004e 0x12341428087018a) (w 0x1ec0e885030172 0x12b40f3819e804f 0xe2c0c180730b96 0x1f41f780270032)) (q (w 0x146c27680d908b6 0x16dc142801f00d6 0x148c246808705ae 0x74428180090a3e) (w 0x31428a80b900f6 0x1234142801f0bd2 0x1ec0e885030172 0x9e03983108033)))) (q (q (q (w 0x60c0cf81e70aed 0x2e4039806b004e 0x39c256858f003e 0x1840d240278172) (w 0x8cc0aa82730322 0x9c28185b903a2 0x7c0358177002a 0x64405840158032)) (q (w 0x5dc0e8823302aa 0x8ba013c01900d6 0x8a030c18301ce 0x140c125806100d6) (w 0xb62011c0b9004e 0x11f4038802303ce 0x7c05c824b04e6 0x3cc12e40238032))) (q (q (w 0x10441c885c508d2 0xc2c02b822b0ab2 0x2a030c2d70506 0x5dc00282dd016e) (w 0x79c02c8007095a 0x2e40fa82a308e2 0x104400c80090a3e 0x15e416b82e7047e)) (q (w 0x12340438285060a 0x86404a8273044a 0x2e41ae851b09da 0x9bc28a80090a3e) (w 0x104401385030032 0x3c04481ba800f 0x1c409c808b011e 0x66c270800708fa))))) (q (q (q (q (w 0x140c00a801f09da 0xf4c004851f004e 0xecc04540078746 0xd2c2928283049e) (w 0x146c276807109a2 0x9c2818015003e 0xe8c004851f0172 0x163c030400b8822)) (q (w 0xa8c0f682e7042a 0x51c2928283053e 0x1044003800b08fa 0xd7428d84ed0432) (w 0x1454004851f0172 0x9c281801904de 0xa0c1858056800f 0x16ec03285ca8017))) (q (q (w 0x14e42df809103de 0x8c295848d050a 0x147c05c80150a36 0x140c13785150012) (w 0x163c003853b004e 0x1692003c0270a06 0xd4c1cb828b08ba 0x660f58320802b)) (q (w 0x7e0ec813b01ad 0x16c2011c40f07e1 0x49c2d840278242 0x1661ee85b080af) (w 0x16c2030c075078d 0x1c287406b85b6 0x1f6244850680f7 0x1452048c2e30b61)))) (q (q (q (w 0x32c2d840b185a2 0x2e616f85b0816f 0x5ea062c2e901f9 0x58c18b40cb85ca) (w 0x760b1801c81af 0x33206ec13b0365 0x4342d840cd85ee 0x38e08485b081bf)) (q (w 0x16c2073c1070b61 0x1442d8405580aa 0x12e02585b080a3 0x16c2027c04f0b61) (w 0x14c2d840c18182 0x3c609d812880a7 0x170a079c13d0a65 0x118207bc40908d6))) (q (q (w 0xfaa07dc4690866 0x3f627c85030312 0x6207fc53d0439 0xf942704019861a) (w 0x14c0278012820f 0x17407080ae809f 0x37c01c803b016e 0xe001820d009a)) (q (w 0x32a00ac30b0029 0x53c1c24039838e 0x43c1e783a704ae 0x1d408c8293051e) (w 0x4ec04381ff00c2 0x54418a85628077 0x14e14185ea809b 0x6ba02ec37509ed))))))))) (q (q (q (q (q (q (q (w 0x29c236406186e6 0x12c02880128197 0xf6c1cb85d68097 0x38602b84ce80a3) (w 0x2c4166807b09f1 0x15c23a407b8a2a 0x4600883ce8163 0x4404080f90109)) (q (w 0xe1c20c813307de 0x4ec27183d707b2 0x641df80cc8023 0x40c030842b030e) (w 0xf6c2c4844102c2 0x52c20e8415082e 0x7c409d80110546 0xc9c03f401985a2))) (q (q (w 0x53c0a580610406 0x7c400c80110512 0x1554143401185a2 0x7c152401983d2) (w 0x14fc1ec841d053e 0x7e1d283ab075a 0x34a030c0050b99 0x142ec407f800a)) (q (w 0x15602a820a800b 0x71c0df83310a61 0x71c0e182b68103 0xada042c25d05ce) (w 0x962066c1c3037e 0x90414880d3871e 0xd140c4821d0102 0x84c28d84ed09f2)))) (q (q (q (w 0x332040c30b0a06 0xa0c06940cd838e 0x108a069c2130482 0x2141dd813900e2) (w 0x3bc03c4085819a 0xcf4217810f0886 0x118c232818f07b6 0x90c13a802308d6)) (q (w 0x84c069808506b2 0xc2c15a80cd00c6 0x3ec199851c810b 0x3360c682910046) (w 0x204003850f010a 0x9bc1b8851500f6 0x6dc281851b09da 0xd7c24640818a4a))) (q (q (w 0x6dc28185250276 0x20628f81070102 0x6741c580b50239 0xe5c20180530b7e) (w 0x14e141846b08ca 0x34e0f782a105e5 0x9bc28a80ff09f1 0x6dc281851f0a4a)) (q (w 0x16740ce855a81f3 0x3c2b483d3066a 0x1752007c30b020a 0x7dc2f580eb033a) (w 0x14c1cb84030882 0x1dc235846508ce 0x102c007853d0ae2 0xe241dd81af07f2))))) (q (q (q (q (w 0x66c28d84ed07de 0xdc4003850f00c6 0x6dc28185250616 0x3c29e811a801f) (w 0x33428d84ed0776 0x14941b880070a1e 0x3da007c1b70a06 0x1da029c48d0bda)) (q (w 0x12340a98337034e 0x142c11b849d0052 0x11f4139853d01a6 0x3c02981310272) (w 0x143c031807b0a36 0x14941858371000e 0x6dc281826f0a2a 0x147c291808101f2))) (q (q (w 0x5440ad400f820e 0xbbc1b5405380f2 0x45423e85b504e6 0x43c029812f0272) (w 0x8c221833d031e 0x1c28782b500c6 0x13e41ed8421085e 0x874235846308ca)) (q (w 0xd64146821504ea 0x1ec1858107001e 0x148c13783710a2a 0x140c292851f0a36) (w 0x10fc2464007836e 0x20400381070276 0x1e0db85030a4a 0x108403780d704ed)))) (q (q (q (w 0x3e178808b074a 0x59422c83570771 0x6f415b8425061e 0x1682011c2b505e2) (w 0x35c0b7806f074a 0xbc40598023003a 0x3e16b800e8047 0x7406c84270379)) (q (w 0xb5c178800f00d2 0x6bc0ce809a801f 0x22a00ec18b030a 0x6bc020819d01e2) (w 0x624072818506a2 0x111c0ce80ec8083 0x3941408167035e 0x4e425540538312))) (q (q (w 0x31c0f6855680c7 0x1e176800680df 0xf3c1d3810f019d 0x15342934077878e) (w 0xe941d185750a76 0x144205825a80f7 0x111c1fb841d0822 0xa0c03d808f00ce)) (q (w 0x8b4041808900e2 0x11407885a080a3 0x6bc00e83b3033a 0x81c00c818b04a2) (w 0x6609d83530506 0x27c05080f500b5 0xebc2e2825d048a 0xa1428d84ed030a)))))) (q (q (q (q (q (w 0x16dc2e2801c80b7 0x10441d0805b0276 0x14ec0238339076a 0x62c05183110812) (w 0xa141d485390a6e 0x14540c4848d010e 0x13e4281851b09da 0x9bc083850b036e)) (q (w 0x95400f808e808f 0xa542ed405b80e2 0x19e0db8503091a 0x3a414b844d0699) (w 0x29c06f805f05f6 0x1a403f83db041e 0x102401e8573008a 0x62c29a831108fa))) (q (q (w 0x123404383a901fa 0x9a4083851b09da 0x1c023837f06e2 0x148c13785150312) (w 0x19c27c81b70a06 0x4ec1af85da807b 0xf40db8503020e 0x25c1b0403d891a)) (q (w 0xe2022c3530802 0x3741ec85d70836 0xe941d58575072a 0x16ba01cc13b011e) (w 0x11e1b8826906fe 0x17140eb827d00d9 0x15d420c83d50546 0x53420d83c50796)))) (q (q (q (w 0x17e09c81d302a2 0x11f4033858f00c5 0x1b60db8503020e 0xd94173853b0bbd) (w 0x54c24c816b0746 0x1ee10980870b96 0xef4205831506ed 0x206021838b05f6)) (q (w 0x146c04a807b0919 0x6dc281806d09da 0x174203dc5db020e 0xa5c292848d0ade) (w 0x142c023837f0bce 0x148c1b8827300f6 0xf40838007036e 0x36a003c06d00ce))) (q (q (w 0x4041ea80370aea 0xe2c17d83bd01e6 0x140a01bc13b0086 0x4ec03381b70152) (w 0x1722003c107000e 0x14ec20e819d0a56 0xe8c1d68365031e 0x202021c08d0a6a)) (q (w 0xed4052403f807e 0x1242f5802b0812 0x10c09b8131007e 0x12340438153005e) (w 0x146c276826f0a2a 0x1a403980670336 0x140c292803d000e 0x13f2015c107036e))))) (q (q (q (q (w 0x1294291402f8b2a 0xac285848d005e 0x41c0db85030a4a 0x1c03a8065007a) (w 0xd1423b400785da 0xae23d847908fe 0xbe2478087093d 0x1424279807d0a19)) (q (w 0xd041a28362807b 0xfe00381b709ba 0x1464028812509bd 0xd0401f851309d6) (w 0xac00381b709ba 0x1c1a081b709ba 0x11142258484807f 0x1374015803f079a))) (q (q (w 0xae0038341036e 0x148427d8505005d 0x13741a0802b0a2e 0x137401e8007036e) (w 0xae0038341036e 0x1a017c057000d 0xae015803d867e 0xbc01fc1b70985)) (q (w 0x11e14184d48087 0x2e045800b0745 0x30a024c2490971 0x2ec22a406787da) (w 0x5dc191406d853e 0x21403dc4c700eb 0x132426584bb00de 0x92c10984c10682)))) (q (q (q (w 0x1f4166807a80fb 0x12409c806d0496 0x135426484c10616 0x1c1a0821300e2) (w 0x133c0158043008e 0x11e2cb80068057 0x1032015c03d0055 0x22404183b30716)) (q (w 0xbc015403d84a6 0x50c10384d48057 0x5c01e404984aa 0x132c26780770132) (w 0x16c24c84130762 0x1c40e084ef003e 0xdb425d82550286 0x10c0158049008e))) (q (q (w 0x2c40034017805e 0x1a00bc017003f 0x11a00bc0170736 0x8b2015c00700ae) (w 0x132425f81b70726 0xac0038341007e 0x8f4183402f805e 0x12bc003837d036e)) (q (w 0x15c0178007002e 0xf54064403d800e 0x5dc1258055072a 0x63c1e440478b06) (w 0x132c26a8159002a 0x2d41ea842d01de 0xbc408b80b301ba 0x132402384c7059a))))))) (q (q (q (q (q (q (w 0x55c0a1835d00e2 0xd0419f803f0976 0x1c0488017047a 0x56015803d005e) (w 0x133c00a81f9007d 0x5600f800700ae 0x5fc1cd83450af9 0x1fc07380b6802f)) (q (w 0x5c15f401f80d6 0x15c0db800709ba 0xf0c0054017800e 0xcfc02b842907ce) (w 0x6dc26e84c50476 0x5c257800700ae 0x2e003801502fe 0x8d410b801b0001))) (q (q (w 0xc42c48527076e 0xb420884150a76 0xb440c4858b0546 0x15c156400183e2) (w 0x38400581b7000e 0x2740e4400b800e 0x12c00f40178bc6 0x171c0dc82110576)) (q (w 0x3041b381df0566 0x5c1548061013a 0x15ac1be826d00ce 0x5415784730472) (w 0x4b40058007095e 0x6dc00384dd0426 0x2fc0e285928017 0xc2c1a982350642)))) (q (q (q (w 0xa4414682d10312 0x10ec1f18451043a 0x6000849e802f 0x6a40ee81950225) (w 0x5dc006804f00ea 0x3611d80910682 0x4200dc1b7090d 0x139c10c801b04fe)) (q (w 0x1c1a084ff0a02 0x4ec0db84f10a82 0x121a00dc02b0016 0x150400d813f0022) (w 0x139c28084ff09e2 0x4ec10c80070682 0x460db802b0016 0x441428021000d))) (q (q (w 0x20c04480528037 0x10f402e401f8082 0x120c00f4021818a 0xb440f885410042) (w 0xa14005813b02ae 0x4400d8285090a 0x21c245401b8056 0x13a428884f5003a)) (q (w 0x6ac00880070682 0xac09d801b027e 0x42be401d8016 0x4400d801d07d2) (w 0xcc1234001800e 0x45c01180b5053a 0xefc26382b5059a 0x4ec0d584bb02ce))))) (q (q (q (q (w 0x166a008c28104f6 0x45c037800f016a 0x4409f84c7059a 0xfc0d584c90996) (w 0x66c02b800d0976 0x1c1a081b70002 0xac09d8219002a 0x384003839b0016)) (q (w 0x53401a4001800e 0xc9403c400f82a2 0x1104165804d0626 0x11642b385470b3a) (w 0xb440c48045002e 0x874148828d0616 0xaac0f381690952 0x87405580cb04f2))) (q (q (w 0xb8414d809503e6 0xac09d804302fe 0x8e400a821904d6 0x15f400580070002) (w 0x2cc0074001800e 0x13540ac83990396 0x4ec26484cb098e 0x34251833f0972)) (q (w 0x541a081b700ae 0x4003800b06ba 0x1a000c00701c2 0x1202000c001025a) (w 0x15c25d84cb0076 0x2c01580070002 0x600380e10086 0xa0c0db83930621)))) (q (q (q (w 0x1c1a084c90312 0x582005c043098a 0xbe41e9841f01aa 0x131a006c2b5059e) (w 0x5cc205800d0aa6 0xbec1db844d015a 0x2c03980690672 0x11d4139807f01d2)) (q (w 0x12ec000818b00a2 0xac26583410992 0x10c2628283000e 0x30405780b68017) (w 0x13c00980d101c6 0x2405e856b000a 0x18c044805e800b 0x131c002847500e2))) (q (q (w 0x2c25f823b0012 0x405c831b0506 0x131426580430976 0x134c15f80070056) (w 0xda002c0070982 0x11bc01c800b8126 0x884014800300ca 0x5e415c804f0026)) (q (w 0x6425f823b0012 0x11d41258151029a 0x57c10384cd027e 0x405c831b0506) (w 0xd0426480430976 0xac09d80070996 0x13142608005057e 0x17442404005800e)))))) (q (q (q (w 0x9409785af04f2 0xabc2a9836900ca 0xcfc26a802b04d2 0x12ba006c001000e) (w 0xcfc26a800d096a 0x1c02180050982 0x1600380570056 0x14006c2130085)) (q (w 0x3e2488006800b 0x460c480e50031 0x81c128800b01d9 0x13340a681510276) (w 0xc23784a70506 0xae402780130052 0x12fc11d800902f2 0x81c00884750496))) (q (w 0x130426584c50092 0x3425d83790172 0xdec1c084d30276 0x1c0218001000a) (w 0xde426a800f0056 0x15c0008007000a 0xe0138001800e 0xc268800100b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2599041 : (runProg 5 (evenMask 217) (s2599041,get4 s2599041 0) p2599041).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h12 h16 h20 h27 h28 h44 h58 h59 h64 h79 h92 h122 h123 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2599041 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2049,Z3716,(R (R u1 Z18 1) u5 5)⟩,⟨(R u12 Z513 12),Z2387,(R (R Z3965 u27 27) u79 79),(R u12 Z513 12)⟩,⟨Z1196,Z2796,Z4127,Z1196⟩,⟨Z1763,Z3307,Z1763,Z1763⟩⟩,⟨⟨(R u65 Z65 65),(R (R Z2166 u105 105) u122 122),Z3776,(R u65 Z65 65)⟩,⟨(R Z747 u16 16),(R (R Z2459 u16 16) u64 64),(R Z4021 u20 20),(R Z747 u16 16)⟩,⟨(R u92 Z1422 92),(R Z2880 u64 64),Z4164,(R u92 Z1422 92)⟩,⟨Z1851,Z3384,Z1851,Z1851⟩⟩,⟨⟨(R u12 Z150 12),(R u37 Z2278 37),Z3829,(R u12 Z150 12)⟩,⟨Z968,(R (R Z2591 u113 113) u122 122),(R Z4054 u27 27),Z968⟩,⟨Z1518,(R u123 (R u121 Z3027 121) 123),Z1518,Z1518⟩,⟨(R u37 Z1908 37),Z3524,(R u37 Z1908 37),(R u37 Z1908 37)⟩⟩,⟨⟨(R u65 Z434 65),Z2358,Z3881,(R u65 Z434 65)⟩,⟨(R u85 Z1108 85),Z2692,(R Z4076 u60 60),(R u85 Z1108 85)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R Z3180 u58 58) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u101 Z1995 101),Z3635,(R u101 Z1995 101),(R u101 Z1995 101)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z2054,Z3724,(R u65 Z25 65)⟩,⟨(R u12 Z521 12),Z2391,(R Z3972 u79 79),(R u12 Z521 12)⟩,⟨Z1215,Z2806,Z4137,Z1215⟩,⟨Z1773,Z3319,Z1773,Z1773⟩⟩,⟨⟨Z88,(R (R Z2191 u44 44) u59 59),Z3783,Z88⟩,⟨Z823,Z2482,(R Z4028 u20 20),Z823⟩,⟨(R u92 Z1435 92),Z2906,(R u92 Z1435 92),(R u92 Z1435 92)⟩,⟨Z1868,Z3436,Z1868,Z1868⟩⟩,⟨⟨(R Z164 u20 20),(R (R Z2325 u105 105) u125 125),Z3854,(R Z164 u20 20)⟩,⟨(R u92 Z1032 92),(R Z2618 u59 59),(R Z4058 u27 27),(R u92 Z1032 92)⟩,⟨Z1546,(R u123 (R u121 Z3037 121) 123),Z1546,Z1546⟩,⟨(R u101 Z1934 101),Z3566,(R u101 Z1934 101),(R u101 Z1934 101)⟩⟩,⟨⟨(R u12 Z462 12),Z2367,Z3885,(R u12 Z462 12)⟩,⟨Z1129,(R u37 (R u21 Z2720 21) 37),Z4089,Z1129⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z3207 u122 122) u125 125),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2016,Z3658,Z2016,Z2016⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2060,Z3758,(R u65 Z32 65)⟩,⟨(R Z643 u5 5),Z2399,(R Z3981 u20 20),(R Z643 u5 5)⟩,⟨(R u57 Z1245 57),Z2815,Z4148,(R u57 Z1245 57)⟩,⟨Z1796,Z3327,Z1796,Z1796⟩⟩,⟨⟨(R u1 Z102 1),(R Z2218 u105 105),Z3789,(R u1 Z102 1)⟩,⟨Z883,Z2486,(R Z4033 u20 20),Z883⟩,⟨Z1501,(R u57 Z2923 57),Z1501,Z1501⟩,⟨(R u101 Z1889 101),Z3456,(R u101 Z1889 101),(R u101 Z1889 101)⟩⟩,⟨⟨Z179,Z2343,Z3873,Z179⟩,⟨(R u85 Z1060 85),Z2653,(R (R Z4062 u27 27) u60 60),(R u85 Z1060 85)⟩,⟨Z1562,(R u123 (R u92 Z3088 92) 123),Z1562,Z1562⟩,⟨(R u101 Z1941 101),Z3613,(R u101 Z1941 101),(R u101 Z1941 101)⟩⟩,⟨⟨(R u12 Z471 12),Z2373,(R Z3915 u60 60),(R u12 Z471 12)⟩,⟨(R u21 Z1140 21),Z2764,Z4104,(R u21 Z1140 21)⟩,⟨Z1737,(R (R Z3233 u59 59) u64 64),Z1737,Z1737⟩,⟨Z2028,Z3666,Z2028,Z2028⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z2117,Z3762,(R u1 Z37 1)⟩,⟨(R Z697 u16 16),Z2416,(R Z4011 u60 60),(R Z697 u16 16)⟩,⟨(R (R Z1311 u28 28) u58 58),Z2858,Z4154,(R (R Z1311 u28 28) u58 58)⟩,⟨Z1817,Z3337,Z1817,Z1817⟩⟩,⟨⟨(R u65 Z127 65),Z2261,Z3825,(R u65 Z127 65)⟩,⟨Z930,(R Z2563 u58 58),(R Z4050 u27 27),Z930⟩,⟨Z1512,(R u57 Z2927 57),Z1512,Z1512⟩,⟨(R u101 Z1898 101),Z3501,(R u101 Z1898 101),(R u101 Z1898 101)⟩⟩,⟨⟨Z288,Z2350,Z3877,Z288⟩,⟨(R u21 Z1080 21),Z2687,Z4068,(R u21 Z1080 21)⟩,⟨Z1608,(R u57 Z3117 57),Z1608,Z1608⟩,⟨(R u37 Z1960 37),Z3618,(R u37 Z1960 37),(R u37 Z1960 37)⟩⟩,⟨⟨Z479,Z2382,Z3954,Z479⟩,⟨(R u85 Z1159 85),Z2768,(R Z4111 u60 60),(R u85 Z1159 85)⟩,⟨Z1753,Z3295,Z1753,Z1753⟩,⟨Z2034,Z3690,Z2034,Z2034⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2050,Z3719,(R u65 Z19 65)⟩,⟨(R u12 Z516 12),Z2388,(R Z3967 u79 79),(R u12 Z516 12)⟩,⟨Z1197,Z2802,(R Z4130 u60 60),Z1197⟩,⟨Z1765,Z3310,Z1765,Z1765⟩⟩,⟨⟨(R u65 Z69 65),(R (R Z2167 u105 105) u122 122),Z3778,(R u65 Z69 65)⟩,⟨(R Z748 u16 16),(R (R (R Z2460 u16 16) u44 44) u64 64),(R Z4022 u20 20),(R Z748 u16 16)⟩,⟨(R u92 Z1425 92),(R Z2881 u64 64),(R Z4165 u60 60),(R u92 Z1425 92)⟩,⟨Z1865,Z3432,Z1865,Z1865⟩⟩,⟨⟨(R u12 Z152 12),(R u37 Z2281 37),Z3830,(R u12 Z152 12)⟩,⟨(R u92 Z1026 92),(R Z2593 u122 122),(R Z4055 u27 27),(R u92 Z1026 92)⟩,⟨Z1519,(R u123 (R u121 Z3028 121) 123),Z1519,Z1519⟩,⟨(R u37 Z1910 37),Z3525,(R u37 Z1910 37),(R u37 Z1910 37)⟩⟩,⟨⟨(R u65 Z437 65),Z2361,Z3882,(R u65 Z437 65)⟩,⟨(R u85 Z1109 85),Z2693,Z4079,(R u85 Z1109 85)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z3181 u58 58) u64 64),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u101 Z1996 101),Z3652,(R u101 Z1996 101),(R u101 Z1996 101)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z2055,Z3742,(R u65 Z26 65)⟩,⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),Z2392,(R Z3974 u79 79),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,⟨Z1226,Z2811,(R Z4138 u60 60),Z1226⟩,⟨Z1774,Z3321,Z1774,Z1774⟩⟩,⟨⟨(R u1 Z89 1),(R (R Z2193 u44 44) u59 59),Z3784,(R u1 Z89 1)⟩,⟨(R (R Z824 u76 76) u79 79),Z2483,(R Z4029 u20 20),(R (R Z824 u76 76) u79 79)⟩,⟨(R u92 Z1438 92),Z2908,(R u92 Z1438 92),(R u92 Z1438 92)⟩,⟨Z1869,Z3437,Z1869,Z1869⟩⟩,⟨⟨Z173,Z2329,Z3861,Z173⟩,⟨Z1038,(R Z2619 u59 59),(R Z4059 u27 27),Z1038⟩,⟨Z1556,(R u123 (R u121 Z3038 121) 123),Z1556,Z1556⟩,⟨(R u101 Z1936 101),Z3569,(R u101 Z1936 101),(R u101 Z1936 101)⟩⟩,⟨⟨Z465,Z2368,Z3886,Z465⟩,⟨(R u21 Z1130 21),(R u101 (R u85 Z2736 85) 101),Z4095,(R u21 Z1130 21)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z3209 u122 122) u125 125),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2017,Z3661,Z2017,Z2017⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u57 Z2067 57),Z3759,(R (R u65 Z34 65) u69 69)⟩,⟨(R (R Z665 u69 69) u79 79),Z2400,(R Z3982 u20 20),(R (R Z665 u69 69) u79 79)⟩,⟨Z1288,Z2823,Z4150,Z1288⟩,⟨Z1797,Z3328,Z1797,Z1797⟩⟩,⟨⟨(R u1 Z103 1),Z2251,Z3791,(R u1 Z103 1)⟩,⟨Z901,Z2487,(R Z4034 u27 27),Z901⟩,⟨Z1504,(R u57 Z2924 57),Z1504,Z1504⟩,⟨(R u101 Z1890 101),Z3460,(R u101 Z1890 101),(R u101 Z1890 101)⟩⟩,⟨⟨Z183,Z2344,Z3874,Z183⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2676,(R Z4063 u27 27),(R u85 (R Z1075 u69 69) 85)⟩,⟨Z1563,(R u57 Z3106 57),Z1563,Z1563⟩,⟨Z1957,Z3614,Z1957,Z1957⟩⟩,⟨⟨(R u12 Z473 12),Z2374,Z3944,(R u12 Z473 12)⟩,⟨(R u21 Z1142 21),Z2765,Z4105,(R u21 Z1142 21)⟩,⟨Z1749,(R (R Z3234 u59 59) u64 64),Z1749,Z1749⟩,⟨Z2030,Z3668,Z2030,Z2030⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z2140 u44 44) u58 58),Z3763,(R u1 Z39 1)⟩,⟨Z698,Z2435,(R Z4012 u60 60),Z698⟩,⟨(R (R Z1312 u28 28) u58 58),Z2859,(R Z4156 u60 60),(R (R Z1312 u28 28) u58 58)⟩,⟨Z1818,Z3339,Z1818,Z1818⟩⟩,⟨⟨(R u65 Z130 65),Z2263,Z3826,(R u65 Z130 65)⟩,⟨Z934,Z2586,(R Z4051 u27 27),Z934⟩,⟨Z1513,(R u57 Z2928 57),Z1513,Z1513⟩,⟨(R u101 (R Z1904 u69 69) 101),Z3517,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩⟩,⟨⟨(R Z323 u5 5),Z2351,Z3878,(R Z323 u5 5)⟩,⟨(R u21 Z1083 21),Z2688,Z4072,(R u21 Z1083 21)⟩,⟨(R (R Z1628 u28 28) u64 64),(R u57 Z3118 57),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u37 Z1961 37),Z3619,(R u37 Z1961 37),(R u37 Z1961 37)⟩⟩,⟨⟨Z492,Z2383,Z3957,Z492⟩,⟨Z1182,Z2776,Z4113,Z1182⟩,⟨Z1754,Z3301,Z1754,Z1754⟩,⟨Z2042,Z3708,Z2042,Z2042⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2051,Z3721,(R u65 Z22 65)⟩,⟨(R u12 Z517 12),Z2389,(R Z3969 u79 79),(R u12 Z517 12)⟩,⟨Z1202,Z2803,Z4132,Z1202⟩,⟨Z1770,Z3317,Z1770,Z1770⟩⟩,⟨⟨(R u65 Z70 65),(R (R Z2168 u105 105) u122 122),Z3780,(R u65 Z70 65)⟩,⟨(R Z749 u16 16),(R (R (R Z2461 u16 16) u44 44) u64 64),(R Z4025 u20 20),(R Z749 u16 16)⟩,⟨(R u92 Z1427 92),(R Z2884 u64 64),(R Z4166 u60 60),(R u92 Z1427 92)⟩,⟨Z1866,Z3433,Z1866,Z1866⟩⟩,⟨⟨(R u12 Z156 12),(R u37 Z2285 37),Z3832,(R u12 Z156 12)⟩,⟨Z1027,(R Z2615 u59 59),(R Z4056 u27 27),Z1027⟩,⟨Z1536,(R u123 (R u121 Z3029 121) 123),Z1536,Z1536⟩,⟨(R u37 Z1911 37),Z3563,(R u37 Z1911 37),(R u37 Z1911 37)⟩⟩,⟨⟨Z459,Z2362,Z3883,Z459⟩,⟨(R u85 Z1111 85),(R u37 (R u21 Z2710 21) 37),Z4081,(R u85 Z1111 85)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z3184 u58 58) u64 64),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u101 Z1998 101),Z3654,(R u101 Z1998 101),(R u101 Z1998 101)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z2056,Z3746,(R u65 Z27 65)⟩,⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z2394,(R (R Z3978 u60 60) u79 79),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,⟨Z1227,Z2812,Z4140,Z1227⟩,⟨Z1782,Z3322,Z1782,Z1782⟩⟩,⟨⟨(R u1 Z90 1),(R (R Z2194 u44 44) u59 59),Z3786,(R u1 Z90 1)⟩,⟨(R u21 (R u1 Z842 1) 21),Z2484,(R (R Z4031 u20 20) u60 60),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1481 85),Z2910,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z1870,Z3439,Z1870,Z1870⟩⟩,⟨⟨Z174,Z2332,Z3866,Z174⟩,⟨(R u21 Z1052 21),Z2648,(R Z4060 u27 27),(R u21 Z1052 21)⟩,⟨Z1557,(R u123 (R u121 Z3040 121) 123),Z1557,Z1557⟩,⟨(R u101 Z1937 101),Z3570,(R u101 Z1937 101),(R u101 Z1937 101)⟩⟩,⟨⟨Z469,Z2371,(R Z3897 u79 79),Z469⟩,⟨(R u21 Z1131 21),(R u101 (R u85 Z2742 85) 101),(R Z4097 u60 60),(R u21 Z1131 21)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z3211,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2019,Z3663,Z2019,Z2019⟩⟩⟩,⟨⟨⟨Z35,(R u57 Z2076 57),Z3760,Z35⟩,⟨Z671,Z2401,(R Z3985 u27 27),Z671⟩,⟨Z1293,Z2824,(R Z4151 u60 60),Z1293⟩,⟨Z1798,Z3331,Z1798,Z1798⟩⟩,⟨⟨(R u1 Z104 1),Z2252,Z3810,(R u1 Z104 1)⟩,⟨Z903,(R u57 Z2490 57),Z4044,Z903⟩,⟨Z1507,(R u57 Z2925 57),Z1507,Z1507⟩,⟨(R u101 Z1894 101),Z3467,(R u101 Z1894 101),(R u101 Z1894 101)⟩⟩,⟨⟨Z186,Z2345,Z3875,Z186⟩,⟨(R u21 Z1077 21),Z2685,(R Z4064 u27 27),(R u21 Z1077 21)⟩,⟨(R Z1579 u27 27),(R u57 Z3111 57),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z1958,Z3615,Z1958,Z1958⟩⟩,⟨⟨(R u12 Z475 12),Z2375,(R Z3945 u27 27),(R u12 Z475 12)⟩,⟨(R u21 Z1143 21),Z2766,Z4107,(R u21 Z1143 21)⟩,⟨Z1750,(R (R Z3236 u59 59) u64 64),Z1750,Z1750⟩,⟨Z2031,Z3670,Z2031,Z2031⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z2141 u44 44) u58 58),Z3764,(R u1 Z44 1)⟩,⟨Z709,Z2437,(R Z4017 u20 20),Z709⟩,⟨(R (R Z1314 u28 28) u58 58),Z2872,(R Z4157 u60 60),(R (R Z1314 u28 28) u58 58)⟩,⟨(R Z1839 u44 44),Z3341,(R Z1839 u44 44),(R Z1839 u44 44)⟩⟩,⟨⟨Z141,Z2266,Z3827,Z141⟩,⟨Z936,(R (R Z2588 u113 113) u122 122),(R Z4052 u27 27),Z936⟩,⟨Z1515,(R (R (R u57 Z2929 57) u58 58) u59 59),Z1515,Z1515⟩,⟨(R u37 Z1906 37),Z3521,(R u37 Z1906 37),(R u37 Z1906 37)⟩⟩,⟨⟨Z402,Z2354,Z3879,Z402⟩,⟨(R u85 Z1103 85),Z2689,Z4073,(R u85 Z1103 85)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z3158,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u101 Z1985 101),Z3620,(R u101 Z1985 101),(R u101 Z1985 101)⟩⟩,⟨⟨Z503,Z2385,(R Z3958 u60 60),Z503⟩,⟨Z1190,Z2790,(R Z4121 u60 60),Z1190⟩,⟨Z1758,Z3302,Z1758,Z1758⟩,⟨Z2043,Z3710,Z2043,Z2043⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2053,Z3722,(R u65 Z23 65)⟩,⟨(R u12 Z519 12),Z2390,(R Z3971 u79 79),(R u12 Z519 12)⟩,⟨Z1214,Z2804,Z4134,Z1214⟩,⟨Z1771,Z3318,Z1771,Z1771⟩⟩,⟨⟨Z87,(R Z2169 u122 122),Z3782,Z87⟩,⟨Z818,Z2465,(R Z4027 u20 20),Z818⟩,⟨(R u92 Z1429 92),(R Z2885 u64 64),(R u92 Z1429 92),(R u92 Z1429 92)⟩,⟨Z1867,Z3434,Z1867,Z1867⟩⟩,⟨⟨(R u12 Z159 12),(R u101 Z2304 101),Z3835,(R u12 Z159 12)⟩,⟨(R u92 Z1029 92),(R Z2616 u59 59),(R Z4057 u27 27),(R u92 Z1029 92)⟩,⟨Z1542,(R u123 (R u121 Z3036 121) 123),Z1542,Z1542⟩,⟨(R u37 Z1913 37),Z3564,(R u37 Z1913 37),(R u37 Z1913 37)⟩⟩,⟨⟨(R u12 Z460 12),Z2366,Z3884,(R u12 Z460 12)⟩,⟨(R u85 Z1112 85),(R u37 (R u21 Z2716 21) 37),Z4083,(R u85 Z1112 85)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z3205 u122 122) u125 125),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2011,Z3656,Z2011,Z2011⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2057,Z3756,(R u65 Z31 65)⟩,⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),Z2395,(R Z3980 u79 79),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,⟨(R u57 Z1242 57),Z2813,(R Z4145 u60 60),(R u57 Z1242 57)⟩,⟨Z1785,Z3325,Z1785,Z1785⟩⟩,⟨⟨(R u1 Z99 1),(R (R Z2195 u44 44) u59 59),Z3787,(R u1 Z99 1)⟩,⟨(R u85 (R u65 Z862 65) 85),Z2485,(R Z4032 u20 20),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1500,Z2911,Z1500,Z1500⟩,⟨(R u37 (R Z1888 u5 5) 37),Z3449,(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩⟩,⟨⟨Z177,Z2333,Z3868,Z177⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2650,(R Z4061 u27 27),(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1561,(R u123 (R u121 Z3041 121) 123),Z1561,Z1561⟩,⟨(R u101 Z1939 101),Z3610,(R u101 Z1939 101),(R u101 Z1939 101)⟩⟩,⟨⟨(R u12 Z470 12),Z2372,(R Z3902 u27 27),(R u12 Z470 12)⟩,⟨(R u21 Z1133 21),Z2753,(R Z4098 u60 60),(R u21 Z1133 21)⟩,⟨Z1734,(R (R Z3232 u59 59) u64 64),Z1734,Z1734⟩,⟨Z2025,Z3665,Z2025,Z2025⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u57 Z2080 57),Z3761,(R u1 Z36 1)⟩,⟨Z678,Z2411,(R Z3986 u27 27),Z678⟩,⟨(R (R Z1310 u28 28) u58 58),Z2829,Z4153,(R (R Z1310 u28 28) u58 58)⟩,⟨Z1801,Z3333,Z1801,Z1801⟩⟩,⟨⟨(R u65 Z118 65),Z2260,Z3823,(R u65 Z118 65)⟩,⟨Z925,(R Z2562 u58 58),(R Z4047 u60 60),Z925⟩,⟨Z1511,(R u57 Z2926 57),Z1511,Z1511⟩,⟨(R u101 Z1895 101),Z3500,(R u101 Z1895 101),(R u101 Z1895 101)⟩⟩,⟨⟨(R Z188 u76 76),Z2346,Z3876,(R Z188 u76 76)⟩,⟨(R u21 Z1078 21),Z2686,Z4067,(R u21 Z1078 21)⟩,⟨Z1606,(R u57 Z3112 57),Z1606,Z1606⟩,⟨(R u37 Z1959 37),Z3616,(R u37 Z1959 37),(R u37 Z1959 37)⟩⟩,⟨⟨Z476,Z2379,Z3949,Z476⟩,⟨(R u21 Z1144 21),Z2767,Z4108,(R u21 Z1144 21)⟩,⟨Z1752,Z3294,Z1752,Z1752⟩,⟨Z2033,Z3689,Z2033,Z2033⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z2164 u105 105) u122 122),Z3775,(R u65 Z63 65)⟩,⟨(R Z746 u16 16),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R Z4018 u20 20) u27 27),(R Z746 u16 16)⟩,⟨(R u92 Z1328 92),Z2875,(R Z4162 u60 60),(R u92 Z1328 92)⟩,⟨(R Z1843 u44 44),Z3351,(R Z1843 u44 44),(R Z1843 u44 44)⟩⟩,⟨⟨(R u12 Z146 12),Z2276,Z3828,(R u12 Z146 12)⟩,⟨(R (R Z957 u20 20) u27 27),(R (R Z2589 u113 113) u122 122),(R Z4053 u27 27),(R (R Z957 u20 20) u27 27)⟩,⟨Z1516,(R u123 (R u121 Z3026 121) 123),Z1516,Z1516⟩,⟨(R u37 Z1907 37),Z3522,(R u37 Z1907 37),(R u37 Z1907 37)⟩⟩,⟨⟨Z405,Z2356,Z3880,Z405⟩,⟨(R u85 Z1106 85),Z2691,Z4075,(R u85 Z1106 85)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R Z3179 u58 58) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u101 Z1986 101),Z3632,(R u101 Z1986 101),(R u101 Z1986 101)⟩⟩,⟨⟨(R Z506 u76 76),Z2386,Z3960,(R Z506 u76 76)⟩,⟨Z1191,Z2793,Z4126,Z1191⟩,⟨Z1761,Z3304,Z1761,Z1761⟩,⟨Z2048,Z3713,Z2048,Z2048⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2599041 ok2599041)
