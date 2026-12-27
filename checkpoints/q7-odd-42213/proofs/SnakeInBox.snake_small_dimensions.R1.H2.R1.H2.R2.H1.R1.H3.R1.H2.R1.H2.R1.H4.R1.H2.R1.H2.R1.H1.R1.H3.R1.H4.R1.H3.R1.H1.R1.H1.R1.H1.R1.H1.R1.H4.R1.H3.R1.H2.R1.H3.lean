import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s2749552 : Store4 := (node (node (node (node (node (lf 155653) (lf 57727649128487) (lf 52232641372183) (lf 3358983)) (node (lf 11342585993) (lf 3959857203) (lf 9298167940976811344076) (lf 3440961)) (node (lf 47832446984211) (lf 12819325111) (lf 13208364209916567371846) (lf 3309935)) (node (lf 2214830105) (lf 7315529805) (lf 2040037) (lf 100067638165556))) (node (node (lf 2483200005) (lf 385069) (lf 15101272279) (lf 3375385)) (node (lf 927837190414786694) (lf 1396149973036711958) (lf 140202833862871) (lf 3342667)) (node (lf 12282159239) (lf 1613893) (lf 1958123) (lf 3441021)) (node (lf 123705863938193) (lf 1695823) (lf 8523833435) (lf 123157516910646))) (node (node (lf 2617434119) (lf 1433647) (lf 8255152219) (lf 3326247)) (node (lf 84672462880915) (lf 101717107875993) (lf 1585320401457348640) (lf 3539287)) (node (lf 7969822190145161576596) (lf 12027736546106338197510) (lf 69826438094895) (lf 16644177936)) (node (lf 95119098552453) (lf 53331750395921) (lf 141304358756543) (lf 123159664394326))) (node (node (lf 22541666164741) (lf 3288719401) (lf 68725987057693) (lf 3227955)) (node (lf 86321931657349) (lf 1024059) (lf 59930430971973) (lf 3506533)) (node (lf 990879889489084556) (lf 118761216065672) (lf 16040730801) (lf 117658213859356)) (node (lf 56628540137479) (lf 1712273) (lf 1157564759124410592) (lf 17047683198)))) (node (node (node (lf 1335429) (lf 10920940888539839889416) (lf 1540282755446259734) (lf 3326217)) (node (lf 112710479126669) (lf 92484965266054652776169490) (lf 53332690034775) (lf 3547567)) (node (lf 10268893331) (lf 140200551833775) (lf 131407143297191) (lf 3391859)) (node (lf 2214797329) (lf 5167947789) (lf 2072789) (lf 117659824472116))) (node (node (lf 9463472261) (lf 1925295) (lf 14564384921) (lf 3490073)) (node (lf 114909770817679) (lf 105015777091751) (lf 17114603743) (lf 3342673)) (node (lf 7896026202252887867526) (lf 11953940561512599404548) (lf 13429720636300764741676) (lf 3359103)) (node (lf 1351843) (lf 6375989319) (lf 2072701) (lf 138550679928886))) (node (node (lf 10134560903) (lf 4228243495) (lf 14967087323) (lf 3457321)) (node (lf 46731190542357) (lf 136901614280873) (lf 141302345490653) (lf 3318163)) (node (lf 1270046982634954770) (lf 14430036103) (lf 17114718439) (lf 100065759117336)) (node (lf 99517413499013) (lf 14027448465) (lf 1153061708313116862) (lf 138553498501216))) (node (node (lf 84122371432583) (lf 26941055115281) (lf 123709890978005) (lf 3506485)) (node (lf 117108257235077) (lf 368669) (lf 13134568226422340206660) (lf 3424615)) (node (lf 10805764239) (lf 745551) (lf 140753462198448) (lf 12080021539)) (node (lf 96218610196615) (lf 5704933395) (lf 3227907) (lf 96218610196615)))) (node (node (node (lf 1597575) (lf 101716705222823) (lf 999917878962077846) (lf 3391763)) (node (lf 918828892453732493) (lf 3557072917) (lf 69825498701903) (lf 3211591)) (node (lf 12282175639) (lf 516145) (lf 15503769766) (lf 3187075)) (node (lf 10805813401) (lf 15906513101) (lf 17249018073) (lf 12080472116))) (node (node (lf 13221601413) (lf 7315267629) (lf 14564368537) (lf 3244315)) (node (lf 7674638256168252833928) (lf 855785096552431766) (lf 140202699579599) (lf 3473749)) (node (lf 1261021641035644936) (lf 14295801989) (lf 15906676909) (lf 3473791)) (node (lf 55528894308389) (lf 14966989007) (lf 16980484317) (lf 2031811))) (node (node (lf 11208417415) (lf 91277957943850287122137102) (lf 1810525) (lf 3195179)) (node (lf 46731190509573) (lf 1116994424628740264) (lf 9445746397716005191840) (lf 3440993)) (node (lf 14698127515) (lf 8486466157489704943750) (lf 17114718383) (lf 125354526933016)) (node (lf 30239724216359) (lf 15101206733) (lf 141304359002337) (lf 16644882534))) (node (node (lf 11342520455) (lf 97318524493969) (lf 139103053766813) (lf 3424567)) (node (lf 6641530511650192507012) (lf 4228341815) (lf 13134568226422339960868) (lf 3211625)) (node (lf 14966841487) (lf 1794253) (lf 1007715) (lf 15033720928)) (node (lf 127004935774343) (lf 1744981) (lf 3318163) (lf 127004935774343)))) (node (node (node (lf 1089541) (lf 792726454291169416) (lf 122060220711062) (lf 3227927)) (node (lf 9731956871) (lf 101167217803412) (lf 12913288357382577635406) (lf 3195211)) (node (lf 118209782161559) (lf 581699) (lf 893035) (lf 3342715)) (node (lf 15100813465) (lf 15906611405) (lf 140754200232120) (lf 139650057355316))) (node (node (lf 1105927) (lf 15906250925) (lf 16711884953) (lf 3227941)) (node (lf 5570224147) (lf 104465886920854) (lf 9371954918371161194702) (lf 3408215)) (node (lf 101715094446217) (lf 56630687948871) (lf 9298226494919463764140) (lf 10939924496)) (node (lf 55528894275589) (lf 13893165199) (lf 1720444884832075838) (lf 126458065109076))) (node (node (lf 13745036271623) (lf 11745419407) (lf 53332555767885) (lf 3326251)) (node (lf 86321931657363) (lf 12819325083) (lf 6913040483) (lf 3375461)) (node (lf 121506572230797) (lf 118761216065732) (lf 17248936173) (lf 10940022812)) (node (lf 56628540153895) (lf 123709085556881) (lf 17249050873) (lf 16912449643))) (node (node (lf 10268778629) (lf 11879686313) (lf 139103322218701) (lf 3277119)) (node (lf 47830433718291) (lf 8523341871) (lf 61029942616135) (lf 3178861)) (node (lf 999903581619568782) (lf 1794243) (lf 811059) (lf 16912769148)) (node (lf 8486285992611741450374) (lf 1531270608053633044) (lf 3449251) (lf 8486285992611741450374))))) (node (node (node (node (lf 9518817198302440767492) (lf 57727649128457) (lf 1540282755446358086) (lf 3383707)) (node (lf 11342651529) (lf 3557187603) (lf 9298167940976811344028) (lf 3473729)) (node (lf 47832446984199) (lf 140200551866551) (lf 13208364209916567371814) (lf 3342703)) (node (lf 53328528777241) (lf 5436448781) (lf 2040021) (lf 12080144436))) (node (node (lf 4630683653) (lf 876591) (lf 136904298930391) (lf 3408153)) (node (lf 44533509398537) (lf 1396146124410372118) (lf 15101321431) (lf 3178833)) (node (lf 14429642887) (lf 55531042086981) (lf 1941613) (lf 3473789)) (node (lf 303139) (lf 5436465223) (lf 8523833403) (lf 125356540198966))) (node (node (lf 4764917767) (lf 3288719399) (lf 6376087635) (lf 3375401)) (node (lf 1220629) (lf 136901614297257) (lf 12986944728738600452128) (lf 3391835)) (node (lf 7969822186296669536392) (lf 14430101703) (lf 13503584176538450182222) (lf 138548129792016)) (node (lf 125905692598437) (lf 1513254010252525584) (lf 140754603065566) (lf 16644751446))) (node (node (lf 22541666230281) (lf 26941189333009) (lf 68725718556749) (lf 3375413)) (node (lf 99516339658901) (lf 434221) (lf 59930430971941) (lf 3539301)) (node (lf 990878240020267148) (lf 118761216049288) (lf 17248919729) (lf 123155772080156)) (node (lf 88858040197222780681601030) (lf 15101206673) (lf 3162371) (lf 139654889193596)))) (node (node (node (lf 1597573) (lf 10920940892388331929608) (lf 122610110881991) (lf 3293455)) (node (lf 112710479093893) (lf 1482805) (lf 69825498701915) (lf 3178821)) (node (lf 100615582834835) (lf 17114325175) (lf 15973802182) (lf 3539315)) (node (lf 53328528744465) (lf 7315628109) (lf 2072757) (lf 123157382692916))) (node (node (lf 10000343173) (lf 1053944579064430754) (lf 136903762043033) (lf 3522841)) (node (lf 7674566190327676371080) (lf 105015777091735) (lf 140202699612375) (lf 3375445)) (node (lf 1253401) (lf 14295867589) (lf 13429788191944845393964) (lf 3383707)) (node (lf 1368227) (lf 7449731143) (lf 8389501021) (lf 139650191573046))) (node (node (lf 11208302727) (lf 7449468967) (lf 14832853147) (lf 3506473)) (node (lf 29138736029701) (lf 136901614280857) (lf 123709890896033) (lf 3342687)) (node (lf 1270064576834273307) (lf 15503777927) (lf 16040911055) (lf 116558433779736)) (node (lf 6641602578041397330052) (lf 15101206735) (lf 1153061708313116862) (lf 139653010145376))) (node (node (lf 9731907719) (lf 3288702993) (lf 139103322218715) (lf 3522869)) (node (lf 117110136316053) (lf 1024045) (lf 13134568226422340206628) (lf 3457383)) (node (lf 10403111055) (lf 12175328519692063703106) (lf 130857723101360) (lf 12080930868)) (node (lf 127005338443943) (lf 6107619411) (lf 3252619) (lf 127005338443943)))) (node (node (node (lf 1335443) (lf 101716168335497) (lf 122060287959190) (lf 3522835)) (node (lf 25839664226311) (lf 1387137825643986964) (lf 69825364451415) (lf 3227975)) (node (lf 14429659287) (lf 516129) (lf 130857387475110) (lf 3219847)) (node (lf 10805813393) (lf 14832738501) (lf 17249018041) (lf 15772057652))) (node (node (lf 11074183301) (lf 368677) (lf 16711950553) (lf 3277083)) (node (lf 1204243) (lf 104465954168998) (lf 14967038159) (lf 3490133)) (node (lf 1261025489527685128) (lf 15369543813) (lf 16980484301) (lf 3506559)) (node (lf 55528088969221) (lf 16040730831) (lf 140754468831452) (lf 16912449603))) (node (node (lf 13355901063) (lf 11879702695) (lf 53332555817045) (lf 3244331)) (node (lf 46732801187861) (lf 1116994424628641944) (lf 9445746397716005126304) (lf 3490145)) (node (lf 120407060603027) (lf 14564253893) (lf 140203773452495) (lf 16644243480)) (node (lf 25841275035655) (lf 1712333) (lf 17249067257) (lf 138553901154406))) (node (node (lf 84122371432581) (lf 11879702697) (lf 123709890928845) (lf 3473719)) (node (lf 7822230218758660702340) (lf 8523341883) (lf 129757741613220) (lf 3228009)) (node (lf 855771900466610318) (lf 1695939) (lf 1007699) (lf 2031651)) (node (lf 127005875364007) (lf 51132995510293) (lf 3326211) (lf 127005875364007)))) (node (node (node (lf 1409359877) (lf 828755251310133384) (lf 123709622509781) (lf 3277079)) (node (lf 11745239183) (lf 1499191) (lf 123710025195735) (lf 3244363)) (node (lf 12282159251) (lf 680003) (lf 909419) (lf 3375485)) (node (lf 15100813457) (lf 14832738445) (lf 8523849851) (lf 13087719478))) (node (node (lf 1543577607) (lf 11611185293) (lf 9150593986187843240088) (lf 3326245)) (node (lf 82814444134824463330082835) (lf 101717107974313) (lf 1843297) (lf 3424599)) (node (lf 119309428007061) (lf 56630151012359) (lf 1957999) (lf 98965710602256)) (node (lf 88253503491431971867082756) (lf 8781650092566125265038) (lf 1720444884831944766) (lf 15772319828))) (node (node (lf 22541666164743) (lf 16040452263) (lf 68725987057749) (lf 3359023)) (node (lf 99516071190675) (lf 12752216218) (lf 1876069) (lf 3391845)) (node (lf 720662262378037388) (lf 972891882010476680) (lf 16040960209) (lf 98966515908636)) (node (lf 56627600613383) (lf 14027432081) (lf 141304224751841) (lf 16913358972))) (node (node (lf 11342520453) (lf 11879686289) (lf 123709890863261) (lf 3350935)) (node (lf 30238247673863) (lf 69823216705591) (lf 61029942616103) (lf 3342701)) (node (lf 999903581619536014) (lf 1053962173398220994) (lf 679987) (lf 98967321215016)) (node (lf 8486322024707295297670) (lf 1531274456545656852) (lf 3457285) (lf 8486322024707295297670))))) (node (node (node (node (lf 1106053) (lf 10920688686960707141640) (lf 1540282755446358038) (lf 3178761)) (node (lf 86321394720901) (lf 3959873587) (lf 9298167940976408625308) (lf 3506497)) (node (lf 10256632912558071889926) (lf 17114325179) (lf 13208337187768711561254) (lf 3482023)) (node (lf 2214830097) (lf 6241755205) (lf 2039989) (lf 13087703092))) (node (node (lf 4630814725) (lf 10994736881380318609442) (lf 123709622509721) (lf 3424537)) (node (lf 82209907429036952849072140) (lf 1396149973036613654) (lf 140202833862863) (lf 3211601)) (node (lf 14429905047) (lf 55531042021381) (lf 68726792429645) (lf 3506557)) (node (lf 319523) (lf 6376005711) (lf 8255135803) (lf 12214689846))) (node (node (lf 4765048839) (lf 4228259887) (lf 8255168603) (lf 3408169)) (node (lf 46730922074131) (lf 136901614297241) (lf 1585320401457250336) (lf 3277149)) (node (lf 7969822190145161576584) (lf 15503843527) (lf 13503516619794991923246) (lf 85772107743256)) (node (lf 99517145063557) (lf 15101206735) (lf 140754603065534) (lf 138552827412566))) (node (node (lf 9739988966106397196292) (lf 3288719377) (lf 68725718556701) (lf 3391797)) (node (lf 117108525703317) (lf 434205) (lf 57731139018789) (lf 3359079)) (node (lf 990879889489035404) (lf 647245) (lf 17248690353) (lf 16644276252)) (node (lf 88859811084653856798556166) (lf 5839167571) (lf 3187075) (lf 88859811084653856798556166)))) (node (node (node (lf 1204359) (lf 10920940892388331913224) (lf 122609976533143) (lf 3326223)) (node (lf 112711552966797) (lf 3557187621) (lf 53332690001999) (lf 3227973)) (node (lf 118207768879251) (lf 17114325167) (lf 15973802150) (lf 3252619)) (node (lf 6509830169) (lf 14027432133) (lf 1876149) (lf 125356405981236))) (node (node (lf 11074084997) (lf 1417261) (lf 15101272277) (lf 3162395)) (node (lf 7674638256168252850316) (lf 101717107859607) (lf 14967070935) (lf 3391829)) (node (lf 18143619751945) (lf 15369609413) (lf 16980484325) (lf 3408255)) (node (lf 1351717) (lf 7449862223) (lf 1711436586065690716) (lf 15033983072))) (node (node (lf 13355786375) (lf 4228243471) (lf 14967070875) (lf 3522857)) (node (lf 46730922074117) (lf 136901614182553) (lf 9445746397716005191888) (lf 3375457)) (node (lf 10537361555) (lf 127008023109831) (lf 16040911023) (lf 117657945423896)) (node (lf 8412526040113556504708) (lf 123709085573265) (lf 140203706269886) (lf 16644866148))) (node (node (lf 92919001325703) (lf 3288670225) (lf 123709890977949) (lf 3359031)) (node (lf 99516339626117) (lf 1024029) (lf 13134550210374361710628) (lf 3506535)) (node (lf 12819062927) (lf 1695949) (lf 140753461969072) (lf 12215148598)) (node (lf 100616656707719) (lf 5839151123) (lf 3260675) (lf 100616656707719)))) (node (node (node (lf 1597587) (lf 101716705222793) (lf 118761685827734) (lf 3178773)) (node (lf 1216014781417381894) (lf 12416622757) (lf 69825364418639) (lf 3342663)) (node (lf 100615582834823) (lf 175926021586976) (lf 57731273498665) (lf 3277179)) (node (lf 15100813469) (lf 15906480325) (lf 16711884985) (lf 16644472884))) (node (node (lf 13221666949) (lf 892973) (lf 15101272217) (lf 3293467)) (node (lf 1543675923) (lf 104465954168982) (lf 17114587351) (lf 3539285)) (node (lf 1261025489527668744) (lf 8412670172895966150788) (lf 16980484269) (lf 3539327)) (node (lf 55528894341157) (lf 14966972615) (lf 2089087) (lf 16913031292))) (node (node (lf 13356032135) (lf 12819243183) (lf 68725987057755) (lf 3260715)) (node (lf 46732801122309) (lf 516155) (lf 9445746397715736690848) (lf 3514795)) (node (lf 120409073885339) (lf 14564335815) (lf 140203773452463) (lf 138548666662936)) (node (lf 56628003282983) (lf 14027432081) (lf 141304358969569) (lf 2031723))) (node (node (lf 9731907717) (lf 11879702673) (lf 139103322218709) (lf 3506487)) (node (lf 1237015) (lf 4228309039) (lf 1892455) (lf 3309929)) (node (lf 999887088542466190) (lf 1794255) (lf 1007667) (lf 2031779)) (node (lf 127005875298439) (lf 1531274456545771588) (lf 3350935) (lf 127005875298439)))) (node (node (node (lf 2483101701) (lf 828759099802173576) (lf 14564384981) (lf 3293463)) (node (lf 13892722831) (lf 34638307581975) (lf 15101321435) (lf 3260747)) (node (lf 14429642899) (lf 1614019) (lf 1007723) (lf 3391869)) (node (lf 88521223381137) (lf 15906480269) (lf 8389615707) (lf 116560447045686))) (node (node (lf 2617319431) (lf 15906218149) (lf 1794139) (lf 3211559)) (node (lf 10134659219) (lf 101717107974297) (lf 53332690051105) (lf 3473751)) (node (lf 6789122479188201341064) (lf 56630687883271) (lf 69826438291535) (lf 13087408144)) (node (lf 88255274378863047984037892) (lf 1712209) (lf 1720444884026638398) (lf 16644735060))) (node (node (lf 13745036271621) (lf 8781505959783715618958) (lf 53332555767837) (lf 3178801)) (node (lf 117108257235091) (lf 483381) (lf 59930162520133) (lf 3424613)) (node (lf 8117288054694580748428) (lf 114362498449544) (lf 17248936145) (lf 13087506460)) (node (lf 30239724199943) (lf 1843409) (lf 17249050849) (lf 17047576702))) (node (node (lf 92919001391241) (lf 11879653521) (lf 139103322218653) (lf 3375425)) (node (lf 47830433718279) (lf 69823216672815) (lf 57731273252903) (lf 3211631)) (node (lf 999903581216882830) (lf 1679437) (lf 1666398938913718322) (lf 16644374568)) (node (lf 1384489) (lf 990910679573102740) (lf 3514795) (lf 1384489))))) (node (node (node (node (lf 1204357) (lf 10920940892388331929636) (lf 1540278906820018198) (lf 3227913)) (node (lf 95118293082253) (lf 3691405331) (lf 1826911) (lf 3522881)) (node (lf 10256777044238822162438) (lf 12819292335) (lf 13208364209366475784230) (lf 3359091)) (node (lf 6509830173) (lf 7315497029) (lf 2072805) (lf 116560312827956))) (node (node (lf 78582687194285503361908741) (lf 1433773) (lf 16711885015) (lf 3473689)) (node (lf 82209907429036952849055752) (lf 11437260579116744491030) (lf 15101321423) (lf 3244369)) (node (lf 118209782145159) (lf 11953868503918561476612) (lf 68726792429613) (lf 3539325)) (node (lf 417827) (lf 7449747535) (lf 114248139091603012690067514) (lf 16644489270))) (node (node (lf 79187223900077411688054791) (lf 7449485359) (lf 104576584825608357357961242) (lf 3424553)) (node (lf 46732801122323) (lf 101716973658265) (lf 1585320401323032608) (lf 3211615)) (node (lf 7969822190145161560200) (lf 15503909063) (lf 13503584176538449985582) (lf 98966247473176)) (node (lf 125905424130181) (lf 1712335) (lf 140754602934462) (lf 16644833376))) (node (node (lf 9740061023700435124228) (lf 3288703017) (lf 105181121531399715726917660) (lf 3473717)) (node (lf 99516071190661) (lf 1024053) (lf 59930162274341) (lf 3408231)) (node (lf 10805797015) (lf 745549) (lf 140753462198480) (lf 138548935098396)) (node (lf 100617059377319) (lf 6107603027) (lf 3195139) (lf 100617059377319)))) (node (node (node (lf 1335431) (lf 92919941079177) (lf 122060287959238) (lf 3522833)) (node (lf 918828891648401540) (lf 3557187605) (lf 69825498701911) (lf 3293509)) (node (lf 10268893319) (lf 1144019321196298414) (lf 130857387475110) (lf 3449251)) (node (lf 6509830161) (lf 14832771277) (lf 1745077) (lf 126455917625396))) (node (node (lf 13221568645) (lf 401453) (lf 16711885013) (lf 3195163)) (node (lf 7674638256168252850312) (lf 105015642742935) (lf 17114587355) (lf 3424597)) (node (lf 1261025489527685140) (lf 13758931077) (lf 15906676941) (lf 3441023)) (node (lf 55528357437477) (lf 14027448519) (lf 17249050845) (lf 2031683))) (node (node (lf 11208351879) (lf 7449600047) (lf 122060556427418) (lf 3162411)) (node (lf 46732801155093) (lf 833265998702641304) (lf 8302034753247350751392) (lf 3408225)) (node (lf 12550643867) (lf 127008023044231) (lf 17114718415) (lf 123155503644696)) (node (lf 1368103) (lf 14027448465) (lf 17249067261) (lf 138553766936676))) (node (node (lf 10268778631) (lf 11215841098488869093392) (lf 121510733455517) (lf 3408183)) (node (lf 117110136348821) (lf 1564735) (lf 13134568224772871192612) (lf 3539303)) (node (lf 14966546575) (lf 1679555) (lf 140753327751344) (lf 14362632278)) (node (lf 127005875314855) (lf 6107586579) (lf 3293443) (lf 127005875314855)))) (node (node (node (lf 873787397950718084) (lf 828759099802173604) (lf 999917878962077846) (lf 3211543)) (node (lf 1216014783430647814) (lf 12148056213) (lf 12913288357932669026382) (lf 3162443)) (node (lf 118207768879239) (lf 565315) (lf 197919140266024) (lf 3309947)) (node (lf 10805780625) (lf 13758931085) (lf 141303956054201) (lf 138550545711156))) (node (node (lf 7231862348606289805445) (lf 11879686309) (lf 136904298930329) (lf 3178789)) (node (lf 1812111379) (lf 101167352037526) (lf 17114587343) (lf 3359063)) (node (lf 84122774184073) (lf 1630279) (lf 15906480301) (lf 85771570872336)) (node (lf 55528357404677) (lf 16040714439) (lf 1720444884832075870) (lf 123159530176596))) (node (node (lf 1122313) (lf 12819226791) (lf 68725718605909) (lf 3309867)) (node (lf 83417800140907063963435012) (lf 1007675) (lf 9445746396616225063072) (lf 3539297)) (node (lf 1286173) (lf 14564253833) (lf 9372022478413690945710) (lf 139648178307096)) (node (lf 30239321546759) (lf 15101206733) (lf 17249067233) (lf 2031851))) (node (node (lf 92919001325701) (lf 97318390276241) (lf 123709890928797) (lf 3522871)) (node (lf 30238247673875) (lf 8523341879) (lf 57731273482279) (lf 3342697)) (node (lf 999903581619568790) (lf 1925327) (lf 811091) (lf 16912449571)) (node (lf 6715398561535624495238) (lf 1531274456545771540) (lf 3416479) (lf 6715398561535624495238)))) (node (node (node (lf 4630585349) (lf 828759099802157192) (lf 136903762043093) (lf 3326231)) (node (lf 13892706439) (lf 1396149973036711974) (lf 123710025162959) (lf 3293515)) (node (lf 118209782145171) (lf 1630403) (lf 1941739) (lf 3416479)) (node (lf 123705863938201) (lf 8707854109071898083468) (lf 8389615675) (lf 117659958689846))) (node (node (lf 4764803079) (lf 15906218125) (lf 6376104027) (lf 3309863)) (node (lf 10403111059) (lf 136901614297269) (lf 1585320401457348688) (lf 3490135)) (node (lf 7969714099905612644488) (lf 12027664488512300269574) (lf 69826438291503) (lf 123154966773776)) (node (lf 99517413531813) (lf 53331750412305) (lf 14093884496544365527102) (lf 138552693194836))) (node (node (lf 22541129293829) (lf 1450033) (lf 68725987057741) (lf 3211569)) (node (lf 99516339626131) (lf 483357) (lf 55531981545509) (lf 3457381)) (node (lf 990879889489084564) (lf 118760544960648) (lf 17248936113) (lf 116558702215196)) (node (lf 56628540203047) (lf 15101206673) (lf 17249018081) (lf 16913465468))) (node (node (lf 10268844169) (lf 3691421747) (lf 139103053652125) (lf 3408193)) (node (lf 47832447000599) (lf 11732696719070832541742) (lf 61029808136231) (lf 3285391)) (node (lf 1318945) (lf 5436448837) (lf 2072825) (lf 138549740404776)) (node (lf 22542605918217) (lf 1761367) (lf 3547567) (lf 22542605918217))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x100a2d3c51d0b4d 0x1b423f2c339091a 0xa62368c6250e1e 0xa620e4c0ed0392) (w 0x16ea3f3c0ed038a 0xf9420247e98b36 0x16b42b983f48fd7 0x1fbe2b985ba8fdb)) (q (w 0x1fc60378079002d 0x103a3f9c71f0db5 0x1cac35b47f58962 0x1fe6395866c8fef) (w 0x4bc15087fb8c42 0x1ffe06787fd84fe 0x1b3c400c71f0e39 0x4ba401c4c10b5a))) (q (q (w 0x1fdc310480581fe 0xa82404c405100f 0x19d4405c5bb0aea 0x1afc2fc85fd0e5e) (w 0x12741bd480d8d76 0x15ec202480f894e 0x204e13f82a09023 0x104a40ac3e507ed)) (q (w 0x1cac39448178226 0x53406f815a9033 0x127c1a184109037 0x95c15481fa903b) (w 0x20862c587de903f 0x6640a248238b0a 0x209e26c8500904b 0x20a63ca842f0f0d)))) (q (q (q (w 0x20ae21c84350f8d 0x20ac3a984330e9d 0x20be39586aa905b 0x20ce20188318d6e) (w 0x1b3241ac7130d31 0x20e639488378e56 0x1c1c2be483b898a 0xb2c3be47078c06)) (q (w 0x10a43e0483d858e 0x1c1435e483f886a 0xc2c15a48418dd6 0x211638f86ac9087) (w 0x20dc35b48478d9e 0x1442424c403106f 0x21361a3884b83de 0x1b4a427c3470a21))) (q (q (w 0x214634286d38daa 0x1aba429c3470829 0x128c20948558e1e 0x1dec166879490af) (w 0xd2420b483d907a 0x16ea42cc4b5082f 0x1cac33e485b85ee 0x217e1ee836090bb)) (q (w 0x412317c7130c5d 0x1fe433e41058c2e 0x21860c881728c2f 0xff2431c4390f29) (w 0x19b414f48658656 0x21a61ee84d690cf 0x1e5a435c27f0525 0x21be2c2886d8afe))))) (q (q (q (q (w 0x1ef22f8c5f10c39 0x1a7a30ec57f0b12 0x8941b586570d92 0x162c2bf879490e3) (w 0x21d61a4801690e7 0x196243bc1bf0531 0x105232cc2250bea 0x1fbc20148798692)) (q (w 0x21f625a881690f7 0xd8230cc70d0c31 0x187a1c6c35f071a 0x8dc115461f8bea) (w 0x220638f866490ff 0x1ec63ba87b1002d 0x220e16082cd0f4d 0x221623f85330b65))) (q (q (w 0x221e35986d50cd1 0x222e1fc88898526 0x10e43e1488d84fe 0x1c14358488f8852) (w 0x13b41fc88918dbe 0x2256181822a9127 0xc5442ec85d0e51 0x1ace36a86b2912f)) (q (w 0x16ca43ac31f10e9 0x1cac37248998a46 0x22762d085ba9137 0xfe244fc4790999) (w 0x195c11248a18af6 0x228e22884d68caf 0x22960cc84a909a9 0x155a453c1f10439)))) (q (q (q (w 0xe542b348a9876e 0x22b60f782b69157 0x15ba0a9c153089d 0x1012457c53504f2) (w 0x8f42b448b18fde 0x42c00b423d843e 0x1fc09f48b3822a 0x1d1c15f8748916b)) (q (w 0xb141658780916f 0xbdc14f48b7916e 0x22ee07081469173 0x22ce08588b30fe2) (w 0x5140a080d90fe1 0x1c3c34047f19166 0xf4c1b148b38c8e 0x20d437e48bd8656))) (q (q (w 0x21ea45fc54506d6 0x17e42fe872f0d7e 0x123c14f86710cea 0x1c3c35d487b85ee) (w 0x216c201872f1183 0x123c43d85750af6 0x1cbc387867090f7 0x230e2dd829f0ce3)) (q (w 0x194c462c70d0bd1 0x1c3c32348c78006 0xc462869a8c8f 0x1c3434d48c586d6) (w 0x232e24784029193 0x113a433c60310cd 0xc52466c15108e2 0x9fc14f48cf85ee)))))) (q (q (q (q (q (w 0x234e0d884ec91a3 0xc3a46ac8390b75 0xb660bd817505b2 0xa7a187c5f50be5) (w 0x13a22f9c3f50af6 0x1b6c2fac3f50aee 0x12fa36dc5f70d5a 0x236639988d78da6)) (q (w 0x19d446dc6d50d7d 0x237e0d8820691bb 0x1cbc26083130fd1 0x1aec30185f90d9a) (w 0x116c470c4030d6e 0x17643ab8755091e 0xd1c3a683e50ba6 0x238e2c1874b066e))) (q (q (w 0x238622d83e511c1 0x1d3205bc0b70291 0xbdc46848e5868e 0x117406983f691cf) (w 0xa3c26e857c91d3 0x166c2d683f707ea 0x16043aa875108b6 0x180c38d86ab0afe)) (q (w 0x1ae42fb87090d6e 0xf9419b848f0806 0x1d1a147c5830e96 0x1d5c472828f0b0a) (w 0x137625a85c2851f 0x1d5e1f2874d8e9a 0x1afc2fe867511a1 0x1d243a682ef0806)))) (q (q (q (w 0x1d5c0e7833703de 0x16143a385830e96 0xa3c2e185c5090e 0x7da3a5c50911c6) (w 0x171412b874b0616 0x238c28480550356 0x2124260428f851e 0x17f433a82a48e97)) (q (w 0xf9407f84030d7e 0xbbc24383370f12 0x73c2c28781096a 0x1d3642384c08bfb) (w 0x100a2fec2e70bf9 0x17f42e2475787ca 0x23422fec28f0a12 0x212638d86030cda))) (q (q (w 0x212642483470f11 0x15a41d7853706f5 0x170a471c31f0ada 0x159a2fec5090bfa) (w 0xaa42e248e58a6e 0x15b411c856691d7 0x23b641b84c08473 0x17f4477c30b0b89)) (q (w 0x102c2e145fd8a12 0x8e429c440b8b32 0x238c11548f18ace 0xdea471c5830f76) (w 0xd543dd822b11ca 0x238c10885990b06 0xc142e183b5095e 0x6ac18f825703ee))))) (q (q (q (q (w 0x8440fb48e380aa 0x238c2e248e584a6 0x23ce1aa856691c7 0x1eec11583550471) (w 0xaa418185990b06 0x6ac47181f30b8a 0x1e22181c5fd0a12 0x7dc16485fd85ce)) (q (w 0x237415147bb8356 0x3fc13f840911c7 0x23de173878691eb 0x104a315c5ff0c55) (w 0x160c47b48f9895a 0x161447b48fb8b0a 0x19fc0c688ce91ef 0x1c7612f871d0bee))) (q (q (w 0x1c742d6852311e5 0x15a238ec59b08b6 0xbdc42448f38a46 0x1c7447985ad10f6) (w 0x14240e783370b32 0x16140f7878108b6 0xd1c3dd471d8b36 0x73c19b871d10f6)) (q (w 0x16143c081eb00aa 0x3243ad471d83de 0x161438e87988f77 0x17a4001471d85ce) (w 0x188c09a45e98bd6 0xfdc41888ca8bd7 0x15ec1fb484987ca 0x1994356829311e7)))) (q (q (q (w 0x23fe1de856691fb 0x15a42b683910a71 0x24060a781768723 0x4b427084e70411) (w 0x1c6c1fa84c10b5a 0x180c32186ab0d9a 0x123c42488cb0d6e 0xd1c2cd878907ca)) (q (w 0x16043bd87990f1a 0x116c0e783370b0a 0x212624788e0825b 0x17ca470c0630265) (w 0xb9c09645f38d5e 0xa3c18188fb0e3a 0x17e433685f2825b 0xc0e38d87210c06))) (q (q (w 0x16b22f9c6590e05 0x17fc32646af870e 0x19de2ff86768c9b 0x21aa38ec14f02c1) (w 0x53c115486b819e 0x17fe2ff866a91f7 0x892335c8c70449 0x1a6c1b546538ca6)) (q (w 0x174c2ec87e28d37 0x12bc0a8844e918f 0x1ab445082929207 0x1fcc32246658cca) (w 0x241606782929143 0x216a3ddc0cf0f75 0x19b439488b90aea 0x1a0418a466d8c06))))))) (q (q (q (q (q (q (w 0x24260a782da920f 0x16ea485c2bf0569 0x1fec099490d8aea 0x211431147fb854a) (w 0xa488c3f9121f 0x1f3a489c5e50bc6 0x24562c0886f0362 0x21ac20387f70cc5)) (q (w 0x192248bc3e501fe 0x246631386498e0a 0x121c3f188c70b95 0x142419b84031196) (w 0x14e41ce871c8b97 0x165c11c85670456 0xca426d83e106c6 0x64c2f185e50d16))) (q (q (w 0x3e43b380030e86 0x7c02b805b00c6 0x23a422884590642 0x23f43328135025e) (w 0x180c2fb86210d56 0x6342e586b70d72 0x7bc0f982a90efe 0x6ac19b89170f52)) (q (w 0x1ecc3bb87db0a12 0x101a11cc0cf07ca 0xf9407f8805100e 0x1f8c18585ca8553) (w 0xaa43d483e51196 0x165e19b80cf031a 0x101a2e5c45d0981 0x3fc13f85e391c6)))) (q (q (q (w 0x1f8c24785ba8bcb 0x3d415a82ef0616 0x24142ba818d025e 0x17e431086630e5e) (w 0x33c35b86bb0c06 0x1dfc48a82390b2e 0x21bc2f287a903de 0x73c19b87c507ca)) (q (w 0x102211cc347051e 0x210c35b859781ea 0x179626086cd0c06 0x121c2fbc30b0b99) (w 0x63442487990bca 0x116c284833705ce 0x16142fe85930b0a 0x17e62c285fc8bcb))) (q (q (w 0x21ec2fec5d30f31 0x17942fc82e70f02 0x17960e783370b0a 0x17e61fb890f025d) (w 0x4ca301c4af0b99 0x1794147466581f6 0x4b611c812d068e 0x1a0411cc70f0c49)) (q (w 0x123c47688ca851f 0x18961f285f88bcb 0x232a35dc1ab11c9 0x15fc096471d87ca) (w 0x151417985f2825b 0x17ce2db85bb049e 0xad243dc57b080d 0x32c09a45938b26))))) (q (q (q (q (w 0x4b447b87be91cb 0x18b2096c5830afe 0x20dc262462d8e22 0x9ec05648ed8812) (w 0x23f60a680c091ef 0x131a48bc3050b99 0x246e18a885190a2 0x1fc248ec1110279)) (q (w 0x1aac47487670322 0x231c38e86b70e56 0xf9421c82c50356 0x1fc60c887668d6f) (w 0x1adc3e2491f88ba 0x10e42cc857f0f7e 0x21bc18f8337068e 0x1ade09682c50b06))) (q (q (w 0x57a490c72b0c85 0x19d4473492382a2 0x249638e86bf0daa 0xb342cc49278fc6) (w 0x24ae0fb89298872 0x24943f185c504ae 0xcdc0d581cf0f8a 0x21bc096850900aa)) (q (w 0x160c3df86b70f52 0x249a492c3470afe 0x24941a387c50ba6 0x15fc2c187a90f7e) (w 0xcdc0e7886f0d6e 0x1b1a492c2e70d6f 0x20d624c836b106a 0x51a050c2590141)))) (q (q (q (w 0x10e416689278106 0x24be46e8406925b 0x21242fe42a7854e 0x160c3c386b7066e) (w 0x161449283470f12 0x24c621c8598924b 0x4b402a81ab1255 0x44415a492b924a)) (q (w 0x4b416289309267 0x166c42d412d924a 0xe4249bc48f126b 0xc0c2d649398b02) (w 0x94c2d489388607 0x4b449582270452 0x4b628486b7124a 0x16040fb82270721))) (q (q (w 0xb1416686bb0afe 0x1f2c3ee84370b32 0xb340fb42278356 0x171412b8931058a) (w 0x89e02a81ab044e 0x8a618a86170549 0xe4628484a90b85 0x1e843e088f50f15)) (q (w 0x170c24383910e9e 0x4b42c28337039e 0x23ac28484dd0a12 0x23d43d043918a12) (w 0x20b43e0878b0616 0x17142e184870866 0xe442cc840b0b0a 0x4b42848337039e)))))) (q (q (q (q (q (w 0x102e21985988723 0x1e642bf82e70fc5 0x142411383910b0a 0x128c2674227825a) (w 0x4b42ef87ca8723 0x193410344dd844e 0x89c2e984dc8c2f 0x13760c8892c844f)) (q (w 0x13aa35bc2c51265 0x16fa35dc2930af2 0x2ba2dfc5010ae2 0x11941fb474f8136) (w 0x10841ee835a8f43 0x1f76387872e8f97 0xfda475c11f0829 0x171a418c7eb1062))) (q (q (w 0x210420348f58952 0x24ae38f86e6924b 0x24ce0298055056d 0x24e629e853f10e1) (w 0x141249dc5770a09 0x1afc2bc86d50dda 0x135a35fc407054e 0x1b7249ec47907a2)) (q (w 0x224427446dd8e1e 0x1f763ee86e89123 0x203a394c82f0e51 0x1baa407c7850f26) (w 0x24ac35646eb8e0a 0x20be1e584d48d5b 0x1b92495c47b09ad 0x1e445d46e59242)))) (q (q (q (w 0x1b7e38286de9243 0x24fe0a2802b0281 0x14424a0c5df0b31 0x24ec2034943866e) (w 0x251619b85049277 0x104a4a3c32106b5 0xb414c49498836 0x95443f494b8056)) (q (w 0x21fe026851084ab 0xada187c30f0005 0x26c0bd494d83ea 0x254604c80ae929f) (w 0x16f2184c3091129 0x1364281489590ba 0x1a1e344868692a7 0x2c24aac3090569))) (q (q (w 0x2741dd495787c6 0x1ba638786e892b3 0x16e2387c3e51061 0xd2c42f48318b36) (w 0xa8417785c692b7 0x1a324afc57512bb 0x2326194836b1192 0x171a4b0c1111085)) (q (w 0x2824b1c22b060a 0x14842ab404f809e 0xd4618f83508143 0x207219ac31d0669) (w 0x6ac0fb45578842 0x7ee0d581fa83ef 0x14e20fcc1ab03f1 0x6a40e5451f8a3e))))) (q (q (q (q (w 0x7360d481cc8397 0x22a229cc1ab103d 0x15fc48a45218a42 0x207e15e8960903b) (w 0x102a0d4c1a904a9 0x146429542558bbe 0x14a628c85288a57 0x7920f1c1a503c5)) (q (w 0x69c14441e5834a 0xa2618b8328834f 0xd02194c319067d 0x68c0dd433f8632) (w 0xd0628d85468377 0x150a193c317064d 0x146c2a245438a36 0x6f60d181bc8a8b))) (q (q (w 0x229a2a3c12310b1 0x109c43c485980e2 0x8f613c823c90f3 0xa453c51b1271) (w 0x179c00145ef8bde 0xe2f680028bcf 0x11a013c5fb004d 0x184405d40478c02)) (q (w 0x2ee30980ba8bdb 0x8922fdc64f0449 0x195411246018ca2 0x94632d8250844b) (w 0xdaa0d3c661034d 0x1a641b546118d2e 0x193e34e836a8c27 0xdaa328c69f06d5)))) (q (q (q (w 0x1b0c223436b8d42 0x1956384857c888f 0x169a2bec70b0af9 0x1c642d3465b8e2a) (w 0x169e38b85a68cc3 0x942023c72b008d 0x1c7c2f642518e56 0x111e38f84468bdb)) (q (w 0x9a32ac71f0ca9 0x1b5431440278e0a 0x183e344860e8c53 0x17ea05dc6890175) (w 0x1c4430845fb8e22 0x179e38985e68c23 0x184a300c7130c01 0x1c3430346138e26))) (q (q (w 0x18e638686388c0f 0x1a4a344c70d0d19 0x1c34379468d8e1a 0x69e38681a68d27) (w 0x892001c6ff0005 0x1bfc32742258dfe 0x182e364860a8c9f 0x1a3a31ac6c90c69)) (q (w 0x1b242f7468f8d92 0x194636486508bdf 0x18ea306c67b0c19 0x19ec320463b8cf6) (w 0x182633d86088c83 0x5a1b9c373002d 0xc7c00b431d863a 0xdbe1b78016863f)))))))) (q (q (q (q (q (q (q (w 0x5a1bcc379002d 0x1e6c00b467b8f6a 0x1a663d680168d2f 0x5a34ec785002d) (w 0x1d7400b469f8e7a 0x5600a837a802f 0xdea005c00b06f5 0x1de433d40118022)) (q (w 0x19ee3b6869686f7 0x1a7234bc7710d31 0x1ce434f46998ed6 0x5e3ac80168d3b) (w 0x13c234fc1b10d75 0x1bc4ad46a18362 0xb9417387668d77 0x4400a87b08d87))) (q (q (w 0x1ec2364c7d70016 0xa8236ac1150216 0x1bfe39a86f38cee 0x216410d82370399) (w 0xe1c438423783e2 0x13ac27685190462 0xb9c176875a8e0b 0x1c2e1e584cc8e13)) (q (w 0x1a62386c80d0fd5 0x1432085c1150216 0xc9a388c54903de 0x15c42d647138d16) (w 0x1c563f9880109d6 0x1c5e1f483e71189 0x21c238cc90f07f5 0xf9c0d7824905aa)))) (q (q (q (w 0xfdc106820b062a 0x8e442286490d02 0x1c7e09a86230c4e 0x76e0ea81db0cd5) (w 0x2272395c0f70bd1 0x7644a947398916 0xc30d81068e7b 0x4cc14e820a8007)) (q (w 0x1d66142866a8c37 0x68e0d281a3040d 0x3020d2c4ad1199 0x1d7606f814d023a) (w 0x186e326862b0c35 0x33406280fb061d 0x4ba3b6c1350266 0xc3a3b8c0f7018a))) (q (q (w 0x1db43c2c06100b6 0x20e4260476d8ee2 0x114c24587390f37 0xa1407b82a08f5b) (w 0x75c0e88659061e 0x83410581b3035e 0x3dc14382a0835f 0x1ed43c281ae8f6b)) (q (w 0x1e1622983f4835f 0x2276229848b0981 0x195244cc4511131 0x1fbc1fb44df89be) (w 0x1b3c36688451032 0x37c3d848a98982 0x24560ec8504919b 0x1b2249cc3430fe9))))) (q (q (q (q (w 0xa7a4adc4b3095a 0x1d405849658aea 0x1ac4a84967810a 0x1cae07d872a92a3) (w 0x202a4b4c123082d 0x1b3433b880b9032 0x116c263496b8dae 0x25be28e85ac92db)) (q (w 0x1ec24b8c4b30821 0x1ec24a8c96712a2 0x1ef24b9c11d0246 0x16e24bac45b0b1e) (w 0xfd24bbc245048e 0x10524bcc31b062e 0x1be4295497b824a 0x25da4bec5190c22))) (q (q (w 0x25fe122824312ca 0x1a8a4c0c02309e1 0x14aa308c3c30c22 0x107420946a38462) (w 0x26162e785c29307 0xa924c3c30b0b8d 0x25ba4c4c2450486 0x69c32a496f8a32)) (q (w 0x149419186da834f 0x262e02185048db7 0x2636123824312a5 0x1844c7c0cd0269) (w 0xfec19187169323 0x18824c9c97907ee 0xeb42804047808e 0x1044c543ad8752)))) (q (q (q (w 0x26562bc82a09317 0xf0a4c0c1b31301 0x1bea4cbc36906ce 0x146628c86a30cb2) (w 0x147628e851b0b6d 0x1efa1c5c38b09d1 0xd1c28549998b1e 0x16da4cec5491337)) (q (w 0x267e24884c5074e 0xfda332c05b0cc9 0x173205cc0c50172 0x18410649a18a92) (w 0x162c4cc49a38366 0x189c324820a9333 0x269648c820c8c4f 0x152428949a7826a))) (q (q (w 0x26a62b8899e8a27 0x1a9a4d5c1250571 0x264c1e180c50bd2 0x1a9e4bc805b00c6) (w 0xfd422284e70b59 0x1042f487170d36 0x4cc106820b0172 0x25e44c8896f0d4e)) (q (w 0x18640834445874a 0xb8430d82490ca6 0x25bc0d18687062a 0x2d4326820b0082) (w 0x68e3158133026a 0x170a273c5a30b71 0xf3c05646198a9e 0xd341dd461b813a)))))) (q (q (q (q (q (w 0x12cc04e83cf0a96 0x1a9e00a831e869b 0x19aa4b7c3bd06c1 0x1b44099497985d6) (w 0x105424380f50982 0x195a20ec41d081e 0x14324d6c26104ce 0x25424d7c54d03e6)) (q (w 0xf843ae89b18326 0x26ce136874104be 0x26cc4dac2ed0ec9 0x26d44d987c2936f) (w 0x9ec13a88fa9367 0xf840c9895102ee 0x1d7409280630e82 0x1f0c3eb87750346))) (q (q (w 0xbbc17586cf1002 0x1a1c1768765062a 0x131c24389b98dae 0x1a9417086009377) (w 0xbfa4dec0630786 0x89418a82ff8cf2 0x82c32482e10d06 0x9ec47d4679937a)) (q (w 0x1dd40c9895102ee 0xd1c20c46838fae 0x18a4001813291f7 0x1c7c32580cd018a) (w 0x1d0401c80630416 0x1dcc0fe868303f2 0x1f0c09287af0faa 0x19e24a8c1cf0f4e)))) (q (q (q (w 0x23ec4a8824105d6 0x49418582b9039e 0x121c3ea87730eba 0x1e9c4dd83a5077a) (w 0x1f0c3f0858f0f7a 0x1a0c12086008cf3 0x12643ae81250d8e 0x121c3e187d50ee6)) (q (w 0xbac17783a5077a 0x1d0433f831505c2 0x19e41b383c10db6 0x1e9c4dd858f0f7a) (w 0x19e63e689b3136a 0x13043e184b51371 0x1e9c3f086791366 0x1b6c17088708cf3))) (q (q (w 0x1b742fa48fb8d9e 0xdfc2d6872110aa 0x23ec26386110a4a 0x1f543b989830f7a) (w 0x99c2fac59b0f5e 0x1244243826d04c2 0x22cc10548558916 0xbe40e988b3862a)) (q (w 0x3342f482eb10e2 0x1844031871f018a 0x17d20e9c2e10d36 0x19fc18a82eb05f2) (w 0x1ef40e983c10db6 0x1dcc4dc8983098e 0x124424387af0faa 0x1e9c09288550916))))) (q (q (q (q (w 0xc443f441d38f86 0x1ec4076815a8beb 0x224055809902de 0x26e41f0819312b6) (w 0x1d7402b80630e82 0x20643b285f50346 0x1b3417682eb1002 0x74c26086d70d9e)) (q (w 0x1f0c3d389750cf2 0x1dc42f7416f8f9a 0xbac2c786570f7a 0x19944d182e105ea) (w 0x1a1c315864d062a 0x1ebc3ea87730dae 0x1db436584988347 0xe9441a86db0c46))) (q (q (w 0x269433241d3898e 0x33414c85e9035a 0x26f438f80c3018a 0x191c22244998ca6) (w 0x1a0442288010472 0x126417a83150cfe 0x163c3de81d306ce 0x131c1d282e105d6)) (q (w 0x1ebc3ea87730346 0xb4c3e689b312ea 0x4ac0fe816f0536 0x13044db81a283a7) (w 0x1f0c3e681d312ea 0x260401341a382de 0xdfc1c181b300c2 0x1ed433284c70bd2)))) (q (q (q (w 0x19dc31586dd0da6 0x1c9c39087230e4a 0x194c43885250b5a 0xdaa013c26104ce) (w 0x191c2d681af0a4a 0x19fc34087f91002 0x122c01383150cfa 0xb8417b859b0922)) (q (w 0x6be3cd885a804f 0x68c2cd8975004e 0x1ebc3ea877302de 0x152428540278f9a) (w 0x121c092841882df 0x26743f041a3868e 0x15bc1f0874083a7 0x592169c25f04da))) (q (q (w 0x64c1ae895b0726 0x1d041f080850d06 0x1ec402b806301da 0x73c0f981f5040a) (w 0xbbc092875d0572 0x138c3b282d3062a 0x17842d682ed0a46 0x20040e985b50b36)) (q (w 0x1b5c36786870c9a 0x12ec3d381a30982 0x14543e883470b52 0xc0a0d1c7cd12ea) (w 0x21c429187bd0646 0x98413382d3083a 0x1f543b982030402 0xbdc2cd83470f5e))))))) (q (q (q (q (q (q (w 0x1f84245849105c2 0x74e28a87d1133a 0x131c29d852311fd 0x200436985b90b5a) (w 0x19f433f86851032 0x74c0d741f58b36 0x166c17b81f5062a 0x68c4ce87e10bc2)) (q (w 0x9c28a87d112ea 0x1f342d487c30976 0xd240938414804f 0x74e1f383f48347) (w 0x16f20fac28f0269 0x225418a42019032 0x11fc23886c88407 0xa3e315899084cf))) (q (q (w 0x1042013c0271045 0x202a169c97312b6 0x1b9410543038ff2 0x13b4450820886cf) (w 0x14121c1c4d903b2 0x136428a873d0756 0xd1c1b0441d83b2 0xf1c1e986c8888b)) (q (w 0x9e0c680268933 0x1302271c79b0fd1 0x7d418a43a5874a 0x17d62a485c283eb) (w 0x122c32846798ba6 0x122c34d46838922 0x324454448b8922 0xf9c3c246cb88ba)))) (q (q (q (w 0x1c7e43386428dbb 0x16f2100c2010d99 0xd9c28247218e6a 0x1c8e28a84d903b2) (w 0x4ca393c1251085 0x13023b6c20b1232 0x116c454477188b6 0x1e6e1e084c68f0b)) (q (w 0x1b44262480b88b2 0x116c3d44855826a 0xd0c1a486a690cf 0x225619783628d4f) (w 0xcd41af48a187aa 0xbdc18148fb871a 0x142c12d81f68607 0x8e448348ff8a22))) (q (q (w 0x2466256840e920f 0x254607a896b0989 0xd62450c0751141 0xd62017c361005e) (w 0x211c1fb4975866a 0xd6a4c1c4c11303 0x161401349a38092 0x130441c85b6804f)) (q (w 0x26ce2cd85b6934b 0x5924dbc54f11e1 0x26c05649b98112 0xc342e249bb84ea) (w 0x13841fa49bd8aa2 0x27064c68314937f 0x245c13c82730455 0xeb426249c38ad6))))) (q (q (q (q (w 0x270e2a489c2875b 0xfd2194c0450651 0x1fb24e2c6e10d66 0x200442285250646) (w 0xe961d284c68fdb 0xa7a4c7c05d131d 0x14024e3c2f503be 0xeb44e4c3a70746)) (q (w 0x2bc01480ac875b 0xcec0f085048053 0xcee255840e815b 0x272e19280cd07f5) (w 0x16d428582270a19 0x12141b88482844f 0x12160c385ca8907 0x1cb22e5c4a7105d))) (q (q (w 0x39c0a3482f8caa 0x1ccc2de49cd80f2 0x236c39985b8939f 0x21fe025887e93a3) (w 0x20de26088370809 0x15412d850903f1 0x142608c841484b7 0x5124e9c5d30b31)) (q (w 0x1a40cb89d5821e 0x244c345828893af 0x1a2e04380b08513 0x2766285812d0a19) (w 0x1c724edc3070d6d 0x235426049dd866e 0x1024420850091ab 0x277e42085048813)))) (q (q (q (w 0x16e24f0c3dd0add 0x22441fc47dd8fba 0x12241f5883693c7 0x77c3ac49e588aa) (w 0x1d6615282a10f6a 0xfda4f3c3dd09a9 0x101a221c43f0886 0x1c6409749e981fe)) (q (w 0x1c66064818308ba 0x4ba45dc0771175 0xbdc40649eb831a 0x123c24249ed891e) (w 0x27be3fb88ca890b 0x27c61ee84210999 0x142a4f9c3e309a5 0x154e2a989f5868a))) (q (q (w 0x27de2a784a50b91 0x1722452c5d71149 0x12dc2e449f98952 0xbc4ba49fb8a9e) (w 0x27f61ee84ce92eb 0x1b024ffc4a3032a 0x185c37146f38de6 0x280603c813e8c2f)) (q (w 0x1052501c5ff0dc5 0x65c45a4a058686 0x215e2118856916b 0xe32503c26d0629) (w 0x1ccc49a4a09868e 0xbdc2dc4a0b91b6 0x283e13e8218941b 0x284602884270829)))))) (q (q (q (q (q (w 0x1442509c1230831 0x14420a4a119422 0x285e0ca84d0942b 0x286613f82f70541) (w 0x286e251842112d1 0x134a50ec3d7099d 0x129c2674a1f87ba 0x11ec0ca84ce9443)) (q (w 0x289607f8a189447 0x1ebc2bf82e70f65 0x289e3d785850f06 0x23fa390c6770e41) (w 0x16f2508c3471422 0x224058483b9076 0x243c0984a2987b6 0x28b61e3856c9457))) (q (q (w 0x86a517c3dd06c5 0x1bc0a24a3183de 0x10dc4a04a33822a 0x28de0cc8140946b) (w 0x51251cc04d0a11 0x129430c4a3b8106 0x186603d821a894b 0xd6401783950669)) (q (w 0xdb41e589b6872b 0xc1448449b78bae 0x9ec13a822b147b 0x11ec044815c947f) (w 0xbc405a866a82bb 0x290614f89c70546 0x21c2521c3390e39 0x200a522c2fb05fa)))) (q (q (q (w 0x86a401c45b0b36 0x78a523c21f04a6 0x78e28085050496 0x2562524c2c30b31) (w 0x166c4d243c98792 0x354187495988b6 0xf4400849a5818e 0x20441504a4b878a)) (q (w 0x29363fb87f901fe 0xcfa527c07f0279 0x19442d34a518746 0x29560f782b294a7) (w 0x7d2492c9250a09 0x1ada0fac06304da 0x45415b4a5785de 0x18c09a411583da))) (q (q (w 0x296e2a485c494b3 0x205252ec6710b71 0x16143b9481588b6 0x28b62a78a2c94bf) (w 0x23d2113c549044d 0x10d44344a6185de 0x249e21a892690d3 0x4f248ec0831239)) (q (w 0xef41ac4a638106 0x20c09f4a65866e 0xe8c2b988ca94cf 0x221c1fb4a69933e) (w 0x15fc1738776910f 0x214a3b4ca5f0ed2 0x14d42d94777821a 0x1da63b4877294bf))))) (q (q (q (q (w 0x1dda3b9c5cf14b5 0x10d435d47778852 0x28262138a088d77 0x1fb20aec1a102b9) (w 0xddc4db47ed88c6 0x8de002823686ef 0xe0a0fac18903e9 0x60c36543838a2a)) (q (w 0x1cf628a873c8d97 0x1b6a11bc071046d 0xd447d46db88c6 0x2043a049b786be) (w 0x1c43d84a5b8efa 0xe5c0b04a6b8efa 0x11641b543978726 0x13644694a6d88a6))) (q (q (w 0x2d44c5866a91a7 0x81c149824505aa 0x19342ff88d10546 0x1da40ec827f0cee) (w 0x9141178206848b 0x81a117c1d90c9a 0x14544c6824f0e3e 0x17ba122c73d03b2)) (q (w 0xa8c011898b016a 0x1fcc3fc829309da 0x9fc32286431102 0x14540d884d9144e) (w 0xa4a321c76903b2 0x9fc2ff822f0036 0xfa42be422f944e 0x1a8c2f783270b3a)))) (q (q (q (w 0x13ac382801f070e 0xfc11786e309da 0x1be43218209040e 0x289c32b85fb0d1e) (w 0x76428a8505083a 0x6c413f824509b2 0x9163b4873d0a36 0xfbe2d283ef0af9)) (q (w 0x167c19387170af9 0xe1c34d897d0d12 0xf9c38943278ed2 0x16941f7857d1226) (w 0xe1c1188245064e 0x8bc37184ed09d6 0x1cf428d841d144e 0x1414104803f040e))) (q (q (w 0x1da426c81d90a2a 0x9160dc8292845f 0x135a144c7690511 0x280c276432787be) (w 0x201c3f543878526 0x101220ec12f07df 0xce4462464381f2 0x1da43f5840301f2)) (q (w 0x184c36384968cd7 0x40414382a2892f 0x118c35783f48c27 0x25e2344c801108a) (w 0x21141fb83f50046 0x185406b468f8ed2 0x298a06bc7691226 0x15542e642c7858e))))))))) (q (q (q (q (q (q (q (q (w 0x40408180d68aab 0x11ec269461581fe 0x1fcc34f46a387ae 0x1b1e08e84128d5f) (w 0x21c2382c695067d 0x1c4e3b48493092a 0xf361ec83cd0015 0x229a1ecc7690be5)) (q (w 0x1da40ed45f38ed2 0x1c7e3b4891283b7 0x1c5a2f3c7690bcd 0x1da418747178ed2) (w 0x17a63b485e8861f 0x195a2f7c7690bdd 0x1da432c46578ed2 0x194e3b486528cb3))) (q (q (w 0x18022fdc7690bf5 0x1da411246018ed2 0x201e3b48992844b 0x21c2001c7690005) (w 0x1da44d648718ed2 0x14663b48518914f 0x1d62395c7690e55 0x1da452047598ed2)) (q (w 0x244e3b48a44918b 0x1ec23b4c7691349 0x7924bcc0d901c2 0x13ec4c6c5ef0c7e) (w 0x26962f786569327 0x9ae308826b10e1 0x19c302c71f0c09 0x280e24788a8935b)))) (q (q (q (w 0x1954403844114a5 0x114c4c14a41908a 0x123c2de4a458912 0x29be07f841c94a7) (w 0x29c629983d30acd 0xe8c539c30f06d5 0x8c19180b50086 0xfd420187eb097e)) (q (w 0x211446086d307ee 0xf94396872f0e66 0x29744684a75891e 0x29760ef853f05fa) (w 0xa4a53bc11f0825 0xa442784a798362 0x4162f381048523 0x35a112c22505fd))) (q (q (w 0x122434d42ff816a 0xb0c15a4a7b891a 0x3a421883fc94fb 0x3fc15040e98662) (w 0x1a3419f4a7f84fe 0xd3c5094a818d36 0x51405e8146869f 0x2a0e0ec88d09427)) (q (w 0x13aa542c5f30b71 0xc3c38246178c2e 0xae419b85968e0b 0xa8c2bd89e88b2f) (w 0x2a26070813c950f 0x1852545c1010809 0xc7a546c3f50046 0x67409f80e101b2))))) (q (q (q (q (w 0x10d40888824951f 0x840dd4a918106 0x8cc11a84ea9527 0x16141738792952b) (w 0x1e4e3eb857f0fb6 0xb743ebc2e30cb1 0x2a5e03f83608fb7 0xa06140828303b5)) (q (w 0x2a5a54cc2eb10e1 0x18140324a9b8852 0xcf4081893a80cb 0x24ee0c683148c0b) (w 0x254a50ac0551429 0x19aa372c8df0dca 0x2a761fc88df864a 0x12fa54fc1cf11cd))) (q (q (w 0xf941fa4aa1891e 0x203440886fe9547 0x1bfe17b80ff126a 0x2036248853d0b6d) (w 0x11dc251841b099d 0x74e22b81d28837 0x13b2408c5ef114d 0x1962552c1b3064a)) (q (w 0x10841c84aa78496 0x2aa605c80028723 0x17a2555c4630b59 0x16b2556c65303ae) (w 0xc3a21fc59d087e 0xad2557c0f901fa 0x6343b84ab18576 0xfc01e8a869567)))) (q (q (q (w 0x6ec2784a8781fe 0xbe4179865689e3 0x2ade1f28688956b 0x140a55cc0e3058d) (w 0x1dc5444abb8ae2 0x1e6e22f879a9513 0x181255ec1030bd1 0x93c281460583c2)) (q (w 0xefc4384abf8492 0xd6e1de835a9583 0x299a503c18f140d 0xc0416d4a678852) (w 0x2b1601f89ac9587 0x2abc187833d080d 0xc8c1c583f4958f 0x100c1d589b28717))) (q (q (w 0x62403349b3892a 0x193c362846680cf 0xee404c835088cf 0x10ea1dcc35d015e) (w 0x1b161af835d07ba 0x29b2528ca510805 0x1141044ac9955e 0xc5e18b82889597)) (q (w 0xe141444acd81f2 0xa2600f8288959f 0x4c41d4801f1191 0xe143f58443080e) (w 0x23261f283f707f2 0xdaa568c8430f31 0x124c24a859b156e 0x19e01f806695a7)))))) (q (q (q (q (q (w 0x2b560cc85dd10d1 0x195a56bc5d7143d 0x841064ad9850a 0x98c32940218036) (w 0x98e2d0836a841b 0x2b6e2de85bb0756 0x2b7634f82350a55 0x16ea082ca270209)) (q (w 0x131216ac5a305aa 0x67c4344adf8746 0x2b8e21a814095c3 0x2b9623184570d35) (w 0x822106c2690419 0x194c106824300ca 0x76c1038a270bd2 0x2d4082420d944e))) (q (q (w 0x1c1a134c043020b 0xfe22d2c6530b4a 0x1982567c3f7159e 0x25a16bc44105ae) (w 0x15d42d64097849a 0x198637d8adc8883 0x2b2a570c47d15c1 0xec1044acb807e)) (q (w 0x2ba62ee8ae095cf 0x2b2c203804115cd 0x2b2e0ca8a1e8083 0x2b8a573c28d0e0d) (w 0x8aa571c1110332 0x1e4c478422b8f26 0x6a63c981a891e3 0x258a184c7930611)))) (q (q (q (w 0x1e4c4aa49638f26 0x2e3c9800a92ab 0x52008c7930021 0x1e4c4e140158f26) (w 0x1a9e3c986a69387 0x292a51fc793147d 0x1e4c1e64a4b8f26 0x1e4e1428706879b)) (q (w 0x1e4a575c10906f5 0x2c34c459f8b3e 0x2bb609082b08f27 0x1332577c2f50cad) (w 0x5433d4af187ba 0x541bd4af38016 0xf14525800b15eb 0x443c94a4b87a2))) (q (q (w 0x14c42794793802a 0x26f44b141c38386 0x258e26c84ea8a63 0x2bd257bc30d0455) (w 0x195a57ac00b0022 0x249a57cc2dd05c6 0x34c3a34afb833e 0x134a3a2c7bb0e8a)) (q (w 0x33c3a847bb832a 0xc342aa47518f1a 0x6440cc87628aab 0x2bfe0c88a6295fb) (w 0x872412c4351049 0x21dc1844b0184fa 0x2c0e07a884290ef 0x2c1604184350285))))) (q (q (q (q (w 0x8aa583c0590265 0x864584c27304f2 0xc1c180822a9617 0x131402b835a961b) (w 0xedc2e1435b826a 0x16ca1dac351076a 0x64455c43b78ab6 0x2ae61f0873a8ab7)) (q (w 0x2554587c5cf14bd 0x2c4e0a6815e9623 0x111a565c4a91595 0xc942f4459d8b3a) (w 0x152413c8568962b 0x2bce0088af28ad3 0x79258bc1ed15d9 0x10d451941e58496))) (q (q (w 0x314066830e9633 0x209604188249637 0x1fcc42284d90715 0x2c160888b04963b) (w 0x259c058823b0399 0x17741e584d28477 0x2c34480822a92cf 0x2a461608a909203)) (q (w 0x16f20d4c3010351 0x2b6a0f2c8d103ca 0xc3c2f4865305fa 0xe1416a80250466) (w 0x289c13f83f90526 0x2bee0718afa8467 0x20ac51bc111146d 0x1dac2c287749057)))) (q (q (q (w 0x1f1c2c2878a963f 0x1ec2415c82b1643 0xad2591c1210236 0x2c8c14c81bf161a) (w 0x1e52592c7e70b0a 0x2c7c5928b2784aa 0x3243a94b298186 0x1d142c28b2b8eca)) (q (w 0x30c247882b1652 0x261a415c48f1642 0x2c943ca87990baa 0x2fc16d4b29963e) (w 0x1f9c0df87b10456 0xacc0f381ed0532 0x79e3f088771562 0x79a16dc5d50815))) (q (q (w 0x174c2e341e78b0a 0x1e64185879510ef 0x2ac62438b1f03ce 0x16143f0881f1655) (w 0x1e644b08744965b 0x20ac5588b2d12c3 0x2c7c592482b8186 0x2d4170868e964b)) (q (w 0x1dc441b853f0d9e 0xcf422d83e512b2 0x30c59240b59092 0x20dc134874a8d1f) (w 0xb1c3e3817f08ba 0x3240688111160a 0xf9434787651656 0x1614061882b0536))))))) (q (q (q (q (q (q (w 0x1d1a134cb2701a3 0x2d40bf818d125a 0x212c3c180c30f1e 0x1e2c4368849066e) (w 0x3443ca882b04d2 0x30c0f38b2c816b 0x30c2548b2881a3 0x44456841e78f32)) (q (w 0x1fac07a8ad084d3 0x21bc3b886cd0fee 0x1e2c1348747031a 0x2d4068879503ce) (w 0x3444b08b1f1056 0x119a05acb1f016a 0x2c8c15b40d1870a 0x37c07687b103da))) (q (q (w 0x11744c041e7964a 0x208a134c3e5090a 0x79e0f3876505da 0xb1e0c6845b1405) (w 0x1c3a0f3c58503cd 0x9543c5848f08b6 0x116c16d878a88cf 0x119c55887990e1e)) (q (w 0x2d407a879510de 0xcc30c42db83ce 0xfc405e811101e6 0x2c22079c1e705b6) (w 0xcc10f876b1212 0x7b415786990056 0x79c16d80bd01e6 0xabe21c8a3a81e7)))) (q (q (q (w 0xb1c3c2874702fe 0xbbc12a878b091e 0x2d43ca886f056a 0x3cc56881e701e6) (w 0xbb443740b583ce 0xb1e243898681e7 0x1e54079c0f30eb5 0x1e5205ac1e7016a)) (q (w 0x2d40f3c2c30576 0x2f40248128816b 0x87215dc2990436 0x2fc16dcb0914d6) (w 0x119e3ba81fd029e 0xe6c04780811601 0x23e233815b02be 0x1f9c15d81bf052e))) (q (q (w 0x5e215dcafb032a 0x142c0fd825904ae 0x101c2dc83370a76 0x19dc05f88db0e6a) (w 0x14415281290cea 0x1bfc24382bb039e 0xf9457d81950ea6 0xbdc07a859b07fe)) (q (w 0x1ec2028c9b50f4e 0x1faa15dc109021e 0xcd2233c48f1416 0x1443e34397872e) (w 0x2d43d380f508ce 0x12162a6850c80a3 0xb6a2a6c46d0d91 0x1dd40fe814f029a))))) (q (q (q (q (w 0x86c06f8a6a85b7 0x1a3e3f381fd0532 0xe6c236809f0d91 0x3040ad815f0f62) (w 0x5d404fc195052e 0x1a3c3f3819505b6 0x2bec3a986ff090e 0x2c541fc40c18f4e)) (q (w 0xcf432a8b1b050e 0x5d642283e509b2 0x37c0a6809f0531 0x7ac0f882d90f62) (w 0x1a6c20381750fa2 0x19d436d8ad311b6 0x3040e782a50cde 0x121c24984950fce))) (q (q (w 0x2bec3a980ff0dfe 0x16d451383e5032a 0x27e3d382f70b36 0x3fc3a980e315fd) (w 0x1e9c04f87c708ce 0x1464da8051016a 0x2b5c35183770a99 0x28f4115409f8bae)) (q (w 0x654254809e8183 0x1f842d484db02eb 0x243c402429780a2 0xb6e1f283f905b3) (w 0x29ac02a83210d89 0x30c06f81fb05b6 0xffc1f882990d1e 0x1f9c3a987a703fa)))) (q (q (q (w 0x1a3e3f382ba86ef 0x188c17886db1531 0x15c0e781330ff6 0x9cc1208a47042e) (w 0xcdc4ef89e8842f 0x90610e88fb039e 0xa6410f80bd14d5 0x1a8e0fe81bf04f2)) (q (w 0x2f412e8169011d 0x13641208a6b041e 0x154413982170fa2 0x1a8c060830d0aaa) (w 0x1dd40fe83e507e2 0x12343f380f509b6 0x63441b89e5090e 0xfc434787530876))) (q (q (w 0x1f1c22d83e507fe 0x23e3d38a2701ea 0xa641bb88591199 0x1dd406081bf04f2) (w 0x37c47e41698fce 0x9cc0f4821c841f 0x83c3d88a6b02d2 0x156c3a9818d0fce)) (q (w 0xa5c04787c703fa 0x14602887e1016a 0x1d4c3d0818105b1 0x23e3b283e51656) (w 0x1b22028c0511369 0x129c4b34169894e 0x85e0c085f883d3 0x9063a987651656)))))) (q (q (q (q (q (w 0x1faa12ec4af0d91 0x208a14bc48f13da 0x236c464405180a2 0x19bc33a88450c52) (w 0x1442c687cc85b3 0x1d9422e824080a3 0xdde2c387cc8483 0x1f941b58605061d)) (q (w 0x1dc036837a8ab7 0x1a3e071829880db 0x142351c5e914f5 0x271427640518b0a) (w 0x1b1653082a089db 0x27a43c2c0450e09 0x1b6433b87f7054a 0xa823d0c0ff0dc6))) (q (q (w 0x19c4f447e78cde 0x18a446d812f0262 0x78435f406781fe 0x20bc27346bf867a) (w 0x16e2273c5a3050a 0x1fa2415c2a10aea 0x19d43da482f85f2 0x156a42cc30f00ce)) (q (w 0x277a2adc7f71136 0x2326563833d03c2 0x17e2466c33911d9 0x3fc14b48ed88b6) (w 0x190419b81e2921f 0xc841de8a6d06ba 0x1b341fc84c5075a 0x1af43fb88450dd6)))) (q (q (q (w 0x6dc4be41e38d72 0x19ac192889313c6 0x123c22c81e31486 0x13640c683e5148a) (w 0xbb4070875a836f 0x24b4509810f0d32 0x78e0418199104a 0x3d40a281910e11)) (q (w 0x22441fa464188ce 0x22462fe85988cd7 0x78c3c586410f2a 0x1e043ca88630106) (w 0x78e0288797016a 0x1d62320c051164d 0x171c175860505de 0x19dc3fb889b0f1e))) (q (q (w 0x1ad435582270ba6 0x119c3cc8a2707ea 0x116c41b84870f2a 0x3fc0c688ed019a) (w 0x1e2c3cb80b50f02 0x78c3a383e50c82 0x1364464496180a2 0x259e113878e9193)) (q (w 0x29ec1b585e91192 0x31406689610646 0x279441b88ed091a 0x1e5451383e5031a) (w 0x1e2c233879908b6 0x78c3a380ff0c82 0x1443cb80b50f02 0x119e2c0878c83c7))))) (q (q (q (q (w 0x15fc028879503c6 0x28aa028c0510f2a 0xc9444983f9003a 0xdac3038b1b10b2) (w 0x1afc26c846315ca 0x2a120f1c3e501fe 0x149c29288190b3e 0x13641fa866b0d56)) (q (w 0x2c6c42c459f8b36 0xc8c192836b0c12 0x124c24a81e30b3e 0xbdc07f86bf0e1a) (w 0x289c41183e50ea6 0x2d43d381fd107a 0x13c22cfc0510592 0x27a2278c2eb0b56))) (q (q (w 0x19dc46082a5008a 0x13c22d5c7350e5e 0xf9406280cd0f42 0x3fc17b870d092a) (w 0x27a4543833e89e3 0x19dc31587f70262 0x13c41fc86b50d56 0xbdc386849507ca)) (q (w 0x92c2a244f181fe 0x19d439982a50b72 0x13c419283f300ce 0x181c31c868d0e02) (w 0x166c2318ae50ca2 0x1c34249849507ca 0x208c033c0ff05ee 0xb243d3859f0ea6)))) (q (q (q (w 0x289c02881fd107a 0x149438944f1816a 0x16b417082eb0496 0x206439282a50b72) (w 0x1ad435586b30cee 0x143a303c59b05ee 0x27a42b583370422 0x19d438a88db0a46)) (q (w 0x7740dd82a50cde 0x16e429d854505d6 0x166c17b80ff03fa 0x18ec58d87010b56) (w 0x272c191836b0ca2 0xf9430383f507ee 0x1c342498495144e 0x2d43d380ff05ee))) (q (q (w 0x1f440fe883d0ea6 0x13c441180510592 0x1f1c3e6859f07ba 0x1d62108c0510592) (w 0xfe427480cd0a4e 0x1ae433b88450fe6 0x78c19c89e90d82 0x115c07f83e50d7e)) (q (w 0x5d404744f189b2 0xb243f087c70b52 0x7f441e82111046 0x14416480b50f4e) (w 0x9940ee8250811f 0x1d0436688710126 0xef41f084c705c2 0x24e3ba85231386)))))))) (q (q (q (q (q (q (q (w 0x1c54275866f1329 0x30411681bb0126 0x150c3e887a10aaa 0x18e42f487011192) (w 0x289c53d836b0ca2 0x1f843e682410eea 0x33406289e5052e 0x20dc246848711da)) (q (w 0x1e9c07f83e508b6 0x7f441e8753031a 0x23c05a80510592 0x19bc4ca866a8127) (w 0x24c36d85250646 0x20f43a980ff07ca 0x1f3405a87a703fa 0x23c22d80510592))) (q (q (w 0x12344f28a988127 0x3fc1f2845b106e 0x1c942d64175831a 0xfd433586b30ae2) (w 0x5d20ddc5250646 0x289c04982f105ea 0x116c0dd80b50f4e 0xb243a987cd011e)) (q (w 0xf940fe8051107a 0x23e02882c91042 0x7f43a08a5b141d 0x5d628787d08127) (w 0x846098801f07f1 0x23a120c9070265 0x1bfc3cc408f8b1a 0xf7c26784870952)))) (q (q (q (w 0x150e0bf81890e76 0x11943ad8451142d 0x121c3ca878b0866 0x23c3ca878b0bbe) (w 0x262401e898c8aab 0x19dc18a8133054a 0x2934360867d0c42 0x10cc2a185550fd6)) (q (w 0x31406683f309e2 0x20f43a380ff144e 0x1e5405a878103fa 0x1144047878b00a2) (w 0x78c033849689e3 0x150c1548a6f0752 0x118c22b84f10866 0x20f43a38a2708a2))) (q (q (w 0x1e5405a878103fa 0x23c3c6878b00a2 0xf7c2ef84d480cf 0x10cc0bf81890e76) (w 0x177c4f341e38f2a 0x1e541efc433032a 0x14441e8745090e 0x13c6047878b03fa)) (q (w 0xd8c02682270769 0xfd41ee832106b2 0x29343cc86ab0baa 0xf9421984f10dfe) (w 0x7f441e874707fe 0x1443ca80b50f02 0x78a026c08f0f16 0x1342fc870f090e))))) (q (q (q (q (w 0x1d1c07f83e500ce 0x2d43c081fd107a 0x21bc047878b00a2 0x23d2026c08f0f2a) (w 0xbbc17b87990baa 0x1e5405a8781009a 0x285a026c08f0f16 0x1604026406788fa)) (q (w 0x21ba026c08f0f2a 0x1e5402681e388b6 0x19e43c743b5811e 0xdac2f488c909e3) (w 0x1e643ca81bb14f6 0x12242468487052e 0x23b406680c5106e 0x6ee1f2818d01fe))) (q (q (w 0x1ad433b82eb0eb1 0xc840e185308a87 0x1e3c35f854307ea 0x6ec3c685d30cf2) (w 0x1dac51388ed019a 0x20dc24382970f32 0x63407f83e5076a 0x14441e87470f2a)) (q (w 0x2d4047878103fa 0x23c3ca886d009a 0x20dc24388768377 0x1e640dd82ef03c6) (w 0x3fc0268297031a 0x23c3ca87810e8e 0xf9405a8051107a 0x1ccc2df404d83fa)))) (q (q (q (w 0x100c35e88db0dd6 0x14619c84950a7a 0x1532047c0db0f61 0xcb427940b588f6) (w 0x12dc12e41bb8a5e 0x78e1828b088387 0x13212ec1b91119 0x12de3ef83b585ce)) (q (w 0x2baa297c3370805 0xebc1a84543821e 0x143a1a8c35f06c6 0x2b9c355454d8a76) (w 0x10222aac3f91126 0x12da204c4950672 0x14c1bd459f8bbe 0x87c2b184f28b57))) (q (q (w 0x71e03d81c70666 0x1f7a2b1c14d0f61 0x2c3453e45bf85ce 0xa8c1d487848bab) (w 0x9fc1f284070fd6 0x18263ee89528c0f 0xb3431cc191055d 0x190606982688c77)) (q (w 0x2f44db80e10b55 0xfc4041843909ba 0x18e402682e50ece 0xed402682e50ece) (w 0x231a2d5c4b7059a 0x33c07a841d091e 0x16ac3aa818d009a 0x12dc2cf83b50f92)))))) (q (q (q (q (q (w 0x21143fb8a9c8c73 0x15c09a86230c42 0x29140fe8459036e 0x123c20e80fd07ca) (w 0x6de0c6804d019e 0x123c3e986bf9306 0x1ecc1f287e3115a 0x63402680cf0f9e)) (q (w 0xed43e485ab0eaa 0x12dc161829b0b3e 0xb0c31c88430c72 0xb8c4384639896e) (w 0xea436dc2f105ea 0x29bc3ff85f9070a 0x1ea407f82db0552 0x33c52287b30c72))) (q (q (w 0x1d540c6804d07ca 0x167c1da87c90b56 0x2a222cfc4b70b02 0x94c0fd45ab8322) (w 0x1c0610f821b0c73 0x1c5608d812106f5 0x118e231845710e1 0x23a422e81830e99)) (q (w 0x1d3652884be8e4b 0x102a3acc3d30add 0xb3451a47858586 0x208621989e68f43) (w 0xcdc1ae48598952 0x27a41f1832100ae 0x236c3a183f90262 0x19d40c488450c52)))) (q (q (q (w 0xbdc53f87ff0cde 0x1f8c3c287a901fe 0x1d54067859f07ca 0x1e8602684b70f42) (w 0x20840ca82e50ecd 0x1341da87a10952 0x13423d0c4b70b3e 0x21044a9486d905a)) (q (w 0x121c29d81cf0fd6 0x171c2e282b301ea 0x1d522e2c30b1086 0xed425b859f1252) (w 0xf9424786be9193 0x1afe0c6804d019e 0x1e843e485c50fc6 0xb0c14d88c90f66))) (q (q (w 0x171625b83b50b3e 0xd5c51881a90439 0x1f4c0f7884b0566 0x167c1618a490b8a) (w 0x1b6a0d4c4b7076a 0x1ffc19183a90912 0x3fc16d82a914de 0x33c3d981a90f52)) (q (w 0x1f24464818d009a 0x1f3a0d4c7a1076a 0xed40d483578b02 0xce453941a9896e) (w 0x65442c43b5867a 0x153619b854c896f 0x3842cfc2e50ec9 0x66441289270576))))) (q (q (q (q (w 0x1ec236dc04d0b8b 0x298c54480d9022a 0x1d9408ac1110322 0x1343d0c7c70c82) (w 0x53c1cb48258db6 0x1594584805506ba 0x2a7a02ac21f0436 0x9e4331821d0ff2)) (q (w 0x1540d681cd0526 0x2a2406180d90f62 0xa5c07a819114c6 0x1d9441287a704fe) (w 0x13414583f10c82 0x1f1c26d80830eea 0xa5c3d340558db6 0x3d43e381c70daa))) (q (q (w 0x941fc41c78b8a 0x22044228293159e 0x14ec27f8174839b 0x1c742de81cf066e) (w 0x1ae4396829f02eb 0x298c06181cd0cde 0xa5c08181010322 0x1e843d3827f05ee)) (q (w 0x1ebc1f286410eca 0x71c2e287c7091e 0x15602680550f9a 0x195432782dd0cb5) (w 0x6a42d483e5163a 0x1f9c26c804d04fe 0xa9a0e3c04d04fe 0xce408082f503be)))) (q (q (q (w 0xb5c520830f0cb2 0xb8c12283f705ba 0x22044228655163a 0x9fc0d485a907ca) (w 0x18da153c4d9009a 0x6f4229814b0c5a 0x4042f682e305ba 0x73414983f70002)) (q (w 0xb9413f8881108a 0x173c3f0400187ca 0x1d4c0d48055037b 0x6a42ee87c680ab) (w 0x976192825c872f 0x6f22b2c769061e 0x6f61cb81a9091e 0x79435584ff13dd))) (q (q (w 0xf9453a83f50b7a 0x1fcc29582908b8b 0x7944c6872d0442 0x171422c8a6d00a2) (w 0x16a40fe83e511ce 0x1da437d82f70352 0xa5c08185e70c7a 0x88602680c701aa)) (q (w 0xfd438e845915b5 0x19dc42288db0e6a 0xa461f2866f0cea 0x88439c87290db9) (w 0x40c3b482f70522 0x232a110c04d052e 0x14456d81e511ba 0x7f41f2836b14ea))))))) (q (q (q (q (q (q (w 0x9f411d4291809a 0x63c0e787410126 0x16843d684991186 0xc8c1f98291087a) (w 0x1da42f3863d0442 0x1f8414b82f70206 0x1ebc0d4828b0b9e 0x1d9413f81910106)) (q (w 0x1d4c441839705ca 0x35406381bd00aa 0x1faa11dc4db009a 0x77c2d245c58de6) (w 0xa7c171874d09b2 0x211433b87f70d9e 0x169613f86b50d56 0x1c742de84ff03c9))) (q (q (w 0xdda0f2c7f71032 0x79211dc1a90476 0x19dc2f388e70c7a 0x223435a86ab0372) (w 0x40c17b83e507f2 0x24a2f6c2970202 0xa4c10181ad031e 0x263433185410486)) (q (w 0x7f447381cf03ca 0x179c31e82f704fe 0x8cc38e41e58f5e 0x220442288db0e6a) (w 0x79433786750cee 0xf941b5829100a2 0x18f4187832305ee 0x1342f683250bce)))) (q (q (q (w 0x4043d7810303fa 0x16941fb4051852e 0x1a54028845303cb 0x17b4192830f0bd2) (w 0x1ebc02681fd07ca 0xa5c080810305ee 0x1cb40ba88e680a3 0x144000866f0d72)) (q (w 0x1f8414b82f70206 0xe5c3d781a90b9e 0x1543a98883009a 0x611d81bd03fa) (w 0x1562bc85750aa9 0xfe41fb83251591 0x2b24260417587ca 0x21142ff86cf048a))) (q (q (w 0x63406781750d6a 0x150413282028467 0xb740d686570126 0x24e1718905156a) (w 0x1b4c38e833706b5 0x198c33487f70c52 0x6dc3e881ef0126 0xfdc19083250bde)) (q (w 0x10ec2d483e507f2 0xfc409583ff0976 0x3e43f08a6f0f4e 0x173c20e823301fa) (w 0xe5c067818d0352 0x1343d78001037a 0x6de56f871c8127 0x1aac42287f70d9e))))) (q (q (q (q (w 0x1f843d782330126 0x6f40d485cf083a 0x40678397031a 0xa342754093809a) (w 0x8b4396852b0fe6 0xae41778b0d121a 0x1bec35f87d103de 0x1541918325155e)) (q (w 0x107407a80930af2 0x16a41f285cf0fc2 0x1e9c3ba87af0352 0x6f41cb818d14de) (w 0x1560268001019e 0x24e067818d0839 0x131402b833712dd 0x1fdc36781350e3a))) (q (q (w 0x1ad435588450c56 0x4ac1ff84bb0876 0x14bc1b0423387e2 0x4d42628057077a) (w 0x211431587f70d9e 0x12ec21d86b50d56 0xf941f8812b07fe 0x3e4144423b819e)) (q (w 0x2994262428d81fa 0x18ac3fb86d70806 0xf9414681350c42 0xffc25d843b0f5e) (w 0xe1419083f10256 0x63411d83f907ee 0x15404983e5019e 0x13400081bd072e)))) (q (q (q (w 0x11f40cf886c8003 0x40d4804d0b3e 0x1563e384870ea6 0x13442e5846b0d91) (w 0x24e0cc882d127a 0x6f60f0833d0bc5 0x6f411dc5f50fa1 0xf945368769051b)) (q (w 0x261c3d3827f0f5e 0xbc417a89a486b7 0xa8417186070c0a 0x1aac33b87f71136) (w 0x1ebc1ad83f50d6a 0x44c387a704fe 0x13406a80c707ca 0x29ec14685e886b7))) (q (q (w 0x31c06a835b0646 0x1e9c13f848d0f5e 0x424787e1130e 0xa361f2804d090e) (w 0xfe435a867712b9 0x261c3d3827f07ca 0x424787e1090e 0x2ec2be435b809a)) (q (w 0xbc42f485a70296 0xf9426c81c7037a 0x13413f81a90b52 0x194432786330476) (w 0xd6c191832514f6 0x12343d782e5051a 0x1f844c387a70912 0x1342438001091e)))))) (q (q (q (q (q (w 0x209c4e383408177 0x226c3f085f50fa2 0xfd435a86ab0cee 0x1c0c536836b0646) (w 0x4042b2827f0f5e 0x1e9c05d84010206 0x123424487e1130e 0xf942438055091e)) (q (w 0x15600087af009a 0x2ee3e3882d1279 0x52e2e5849d0d91 0x66441680bb00ce) (w 0x1342cf87c70ea6 0x1d92033c0010352 0x1f8432081c78322 0x1e9c44181148477))) (q (q (w 0x1b043b286771432 0x1343f087eb0c82 0x30c160891c851b 0x13406981c686b7) (w 0x44458841c786b6 0xb043ba870f08a2 0x71e0e381a9051a 0x17bc0de87730fa1)) (q (w 0x1ebc1f280c701aa 0xb5c26f435b84fe 0xd6c387829307f2 0x211417186570cb2) (w 0xbbc17882f50bfe 0x1fac2e286c10d72 0x16d40e387a704fe 0x16a402683e5051a)))) (q (q (q (w 0x19c02a87530352 0x1ccc4cb88d6838f 0xa443d68739031e 0xbdc110832307e6) (w 0x17bc31f87690d52 0x40c02680c701aa 0x30c11d8a631106 0x1343f080f50f5e)) (q (w 0x45402887a68443 0x1343f086410eca 0x1f840288882851b 0x146110828d0442) (w 0x1b64171852b09d1 0x70a110c4d90ab6 0xa362fa854914e2 0x116422983f30441))) (q (q (w 0x31c0d485a907ca 0x12fa110c04d01aa 0x6d4367852b0702 0xfd433584ed108a) (w 0x12fc37589c8836b 0x156c3f286cd0d7a 0x265c25f429186d6 0x1d2c3fb818f0d9a)) (q (w 0x12641ae83370eae 0xc841918291087a 0x1f4426c8221036a 0x6a42d483e5051a) (w 0x35406380010f5e 0x6d637d86a9009a 0x6d2110c2f115dd 0x40c3b480510106))))) (w 0x30c07a8a631106 0x1d940c8804d0f5e 0xdac04d01a6 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,77682634256467102534393941),(1,25994340335139282386731012),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(16,10920940892388331790341),(19,8412530502476195242009),(20,7674638256168252850309),(23,118761216065669),(32,846840451219166216171825692679),(35,84929621543246900267909127),(38,6235476935654773530676),(39,113260906021007),(40,2832532228404419592031222535394504676421050391),(42,5030456037479264321142633945276440),(50,19948161548430509430849540),(51,614069340512605505202665725976),(54,9297920205609078169724),(71,9150400296215131504772),(73,633901773822803818575806857240),(75,1216014784571498502),(79,631425591512791666821495521437),(80,1144045712428351662),(86,108202698242201285713911815),(90,1117016417478754461),(91,1270046982634954773),(92,12544200348019135275027),(93,77380587624842982482247704),(96,1148513574035144861),(104,2515281263158786803703399991230492),(107,163423802254450952530827460612),(116,120960574496901),(121,136901278531636),(130,1992356458997481521156),(133,6752319063033396625460),(138,9150413823508030398617),(150,1121523314164293729),(165,77380403053829353320841376),(169,999920078253432979),(174,8301958157414907936913),(180,1117016417613070540),(183,17114652870),(186,462801633332184017079218392570527962292244),(209,118761685704839),(210,139102919516317),(211,8458747765989792588135969497448466),(212,9297920179767735935061),(215,38387896215219308503425056),(218,2765522460921471436278290580789372203315683349),(219,7140254969859233053838438837116960),(221,15369609380),(222,31133049957870936080433159),(225,140204377366732),(227,5030456037479264321138235764047894),(228,828761848849604741),(229,810742502202318980),(230,69288037731723697135179020372218626054),(233,1531292598890307652),(237,2150190453584585897409895756611588),(241,1148522920219582626),(242,19887856751218137450925598265332196665541274809666216579465222),(243,101717107875892),(244,1139534415548506272),(250,279245718563225617),(251,819750800968704134),(252,1035923583082487942),(253,1035927981531652230),(256,1589840494832894014),(257,4685968442362444513312),(262,3300654586388159879863221498903696558469988356),(263,99516339634323),(264,841883854657747412419073966085),(267,27808430166940115682902036),(272,1819512527802261548),(274,38085074311363111413989420),(275,17114800359),(276,2287643989510319243286),(277,102266259734690),(279,59488956659663841706005026728650768388),(281,56663373672379834594781905201001603092),(283,8523422683936004055175),(284,3449113),(285,628948499298329982467203309621),(286,9445804923617285578888),(288,2287612455515962130440),(290,11363649242107861958661),(296,124825649438156246720233486),(298,16711950520),(301,131404995559591),(302,30528513261087326856183813),(305,123315119627687931564097602),(307,1139547059999326365),(308,4685909891720541347860),(309,2150158271677774314969489413120046),(320,2150190453584401461496005454520324),(324,30225949706249592599814150),(326,1153061709319962855),(327,15975263196342934249477),(331,4685909891720541560854),(339,38092271007425860452061776398172516583101268393990),(340,26297272838392927807021076),(343,9187307303958264094870),(349,136349710737540),(355,140754602614879),(361,9150557956290641444996),(362,210015244501051),(364,6308091860250353609142682482032660),(365,26297272829385728552280084),(383,163423802254450953630540414980),(385,1860056471401062422),(388,1148522920622260386),(391,1842008532686258180),(395,3689691126247949647876),(398,887298196832829572),(399,896305396087570564),(403,9445746396616224669841),(404,1468220762757849127),(410,1026937276964839556),(413,1148538315999994054),(415,1468229558850871302),(416,1648386740299874350),(422,127008023109777),(423,127008492937351),(424,8486475169086804394118),(427,138555176222820),(435,13245230645675735433224),(437,15053020595190753755202),(439,923326993851793540),(441,932334193106534532),(443,16980574308),(444,986377388634980484),(445,1134987379439861884),(449,31133566403654604560826376),(451,257522057164172478927826354196),(453,881516070503235683983752314957),(454,118761014739080),(456,1013430876867526816),(458,8744783630414852522182),(466,1585320401323024416),(470,886471457437845056170932953120),(474,2150190460839210870385628521054212),(475,1153060608868581585),(476,569517103277352646072343863432),(484,1071978770998018193),(486,1013429776952729733),(492,945824577910286286126261583916),(495,136904298971293),(503,1265563178176782358),(516,314470019275912684101796749334),(517,140754200305848),(523,999917878961684615),(525,8302003224201131196573),(526,28412966877236173258014740),(543,1711436585126060123),(544,1711436585126035507),(545,1531276106215890964),(546,1040450275608494216),(547,126035018123768025208995866),(561,2535563671855448907461402672087084),(563,136901278072884),(577,1135030266232471708),(578,15503581350),(581,119688342092277903713206338),(587,311992929976338370547801489474),(588,16644784337),(594,140754602959055),(603,1153061709051338909),(622,1121489226485145748),(625,38388006895683750760792096),(627,38387453497858540018556983),(632,9408960995956957691956),(644,972895730301067417),(649,140203236311206),(652,37480722140567033904218156),(654,210015244607582),(655,1135037413527748780),(656,1144045712428294318),(660,1639370194458083372),(664,1153061707238965410),(668,1035932930072174726),(673,1134991228871409788),(674,1648378493358686254),(675,140202229817479),(678,127004733988935),(681,17114652879),(683,123709488226454),(685,37726193094674034116331834788630563544042649567236),(689,1116979029653635204),(692,9445881513402145546409),(713,1157562006184059030),(715,103370500236976676494098519),(718,126035128804232467466305562),(719,16644276277),(725,6789163013784072274053),(735,16913465397),(738,28412966877252667945926678),(741,1153045214162182304),(746,9187302802008508219542),(754,38386973855493775927328800),(755,1769950938648330244),(756,1787965337157812228),(757,1873515038850056200),(758,1416234810301726839448864548010525579949703188),(759,1823994134176776196),(760,3318039),(761,314470321470415540720478142508),(762,140754603008222),(763,140203706269879),(764,27808430166941764950343700),(765,1751958533056086060),(766,1157562005512503348),(767,3547445),(768,1769972931565568044),(769,140203706245310),(770,108211478896886720403791879),(772,314473646274736963223181312038),(773,3318031),(774,3350799),(775,3547409),(776,32039854998555396720312336),(777,1396163716931960851),(778,215421516141055859897210675204),(779,267426484283635801780595769380),(780,828755251310133381),(781,932341890627543180),(782,2072660),(783,3350807),(786,27808503967428858670661652),(787,10367538570177045381128),(788,3514649),(789,3547417),(791,3219739),(794,3318043),(796,1035927981732978822),(797,1121489226485145750),(800,4685909891720541544477),(801,12617996332616565071891),(803,3449129),(804,3481897),(806,3547433),(808,14942340130748496445506),(809,1783483730447679532),(810,1878068121400131634),(811,1819512527466643500),(812,1842030525603495980),(816,67797849085458154250345060816981925908),(818,10330424401798990340103),(822,1860056471401062438),(824,3137847),(827,3547447),(828,140204444541150),(829,819735405523927094),(833,122408425186410819356295234),(835,3547457),(836,15385147574503101579341),(837,62870636653085369849487496),(838,3252551),(839,828761848245624985),(841,3252585),(843,1008886589873487968),(844,810728206269186100),(845,14610298737421724516418),(846,657604719426961424),(847,881506399244266231986032812052),(848,107598382910851808959569961),(849,2150175607069896720337864199553028),(851,8043748802220791185540),(854,2941269),(855,1032535084037082625523725967380),(857,3514709),(859,136901949841561),(861,127008693756039),(863,15438527310425437141451181533648351202508087410713),(865,16912711733),(866,93701196901641104059154454),(867,122060287959187),(868,136354073264332),(869,38386973864499874327928857),(872,2892057),(873,3514721),(879,3481957),(882,272378244514577812723161440294),(884,3449191),(885,3481959),(895,4686035996358532849689),(896,69520023849408354581545094),(898,30830486412040401280090116),(899,1860053722890649650),(900,12080873597),(901,9445746397716005191887),(902,38386863152510234679238678),(903,3468402264857574031380),(904,140203236188329),(905,2576128491667288936085707345477676),(906,1135007721545826428),(907,262468981064678267941168398340),(908,3579051193653321211926),(910,12618144956902162473030),(911,1751936540138848260),(912,1400689310483333182),(913,31133566412661804285370376),(914,29319919496391666742566937),(915,140202162454711),(917,14647012062339038109700),(924,1720444883154198590),(926,13208364209366676987945),(930,810733705034899477),(933,29319919527919614859722784),(935,7674638264415596716168),(936,8412526029114077519893),(939,1540282755446382662),(940,140753327726768),(942,118209647976595),(948,15089819494550180372486),(950,257506036793998641153001570312),(952,12987070831177568526368),(955,127008022667411),(962,1153058408905498793),(969,981897982156111924),(973,12987070831176427241489),(982,4685909893919564873760),(984,136349240836228),(986,1396149973036507155),(989,9445746397716005126301),(997,1013428126947508360),(1003,1842030525603553326),(1005,224857241853998),(1006,1616862093402554430),(1010,12618036870511105556559),(1012,1720444885033271358),(1013,1540282755446382614),(1014,1878069770868924493),(1015,1720444882952806462),(1016,1134995627052072988),(1017,3416421),(1018,1148536666665377990),(1019,3383639),(1020,3383607),(1021,18740379517029239962648584),(1022,18740379584583234373206036),(1023,25691961310803128658108438),(1024,3416445),(1025,38388006945224996063715360),(1026,10330568524683647590420),(1027,6896281739058667973788143892611076),(1028,1265563178176757782),(1029,12986944723789791100945),(1030,14093884496543895789647),(1031,1013432525396541492),(1032,262463237744567271133242507268),(1033,1396149973036736534),(1034,12544348973408069525524),(1035,122060287959193),(1036,3383679),(1037,815239504021577868),(1038,136897519493157),(1039,140200014946457),(1040,1153058408905818272),(1041,1482876),(1043,13208364209916567396422),(1044,119309091897396),(1045,115463853326540416083222550),(1046,14563409944),(1047,1720444885033271343),(1048,1720444885033402430),(1049,1535779155818987590),(1050,311992929939422362203222278210),(1051,29319919527919614859411478),(1052,3137889),(1053,38387453493361538668937248),(1054,101715093651496),(1055,119307280056406),(1056,2941271),(1057,140200082071702),(1058,3416405),(1059,2892117),(1060,4686035998007800537158),(1061,127006882062505),(1062,127008022913193),(1063,15503909030),(1064,1445708812874547232),(1065,127008090284182),(1066,29319919473846178935898120),(1067,136904298913942),(1069,1720444884831944759),(1070,3137857),(1071,123709555261576),(1072,7010469897823791005838),(1073,119309092462644),(1074,990910679573176468),(1075,9297978721614351212598),(1076,1153045214430232729),(1077,11363577185613537116185),(1079,16711122996),(1080,262470492037476332793191841836),(1081,2072628),(1082,968383332164452484),(1083,140204444467390),(1084,136903627292807),(1085,1540278906014556182),(1086,140202229817497),(1087,15503270023),(1088,3416373),(1089,101716168220726),(1090,140754468577437),(1091,1391662868097286164),(1092,1535756613347213332),(1093,25692699239112873404039188),(1094,25692699239113973116993556),(1095,14563876950),(1096,9187451427394019115060),(1097,257522057164249056065618214932),(1098,972891882479747205),(1099,210560637861920),(1100,140754467790941),(1101,3383655),(1102,12987079838376621940768),(1103,77380587521269540660576461),(1104,118761014304901),(1105,9445746394416664543325),(1106,1148541614534819993),(1107,1819512527466668073),(1108,314466089898014508338383159316),(1109,1153052360450875589),(1110,1040432681274646678),(1111,1153060606787821737),(1112,115465033918152339079282710),(1113,31434358922440823179313160),(1114,972861642219094161),(1115,1121498015665127448),(1116,1396185707164614694),(1117,65288783422205409042309253),(1118,118761551667336),(1119,274854729019115366590001463342),(1120,3449175),(1122,421967749342159458715783104809592705564676),(1123,141303955308668),(1125,12618144956902162448454),(1126,255044968012293734397450125334),(1127,1441221703438303264),(1128,1396149973036736550),(1129,107598235332395619655786537),(1130,38387896215219308503482400),(1132,1724931989905834064),(1133,3514711),(1135,255924466300163609241788862052647153520837195420868614),(1136,10330361346455935041553),(1137,1544764912113598486),(1138,10330415389651463372805),(1139,1396185707164639270),(1141,972895730301067411),(1142,309514329408786528776199782420),(1143,140754603065527),(1144,9445868003702574022860),(1145,1531274456545517588),(1147,7674624745369370738828),(1148,120411020517526),(1149,8412688191692588777604),(1150,86321730322579),(1151,1040440377788924038),(1152,549700692219197857197966205078),(1153,140202498285725),(1154,11363577184513824161817),(1156,12752216221),(1157,1121500773102297238),(1158,1720444882952634419),(1159,4685909891720541560857),(1160,1265558230038773780),(1161,2576128490155799620174094440783916),(1162,108202698242201285109932073),(1163,140203706269883),(1164,120411020517574),(1165,3579082725449997352992),(1167,76168267176432291701039189),(1168,7969822190145430036613),(1169,990912325283455124),(1170,257522661627167870579594543126),(1173,77379554463061318959366301),(1174,1121489226686472340),(1175,1400667318371532822),(1176,140754199969945),(1177,109413756493959),(1178,1720444885033271351),(1179,14093884498192760496183),(1180,140202229817551),(1181,1441205211233648665),(1183,7969822190145161576581),(1184,136904298922168),(1185,15503507527),(1186,13208765030283403345958),(1187,972891882009985093),(1188,1013431976379195542),(1189,101167217582213),(1190,1040432681274491015),(1191,8191210148874247389329),(1192,373896278838049340145084588064),(1193,13208364209916567396390),(1194,9408668240540165488790),(1195,8301827554674377588872),(1196,38388006954232195318456352),(1197,136354408882380),(1199,93701196901639459355156502),(1201,13134568226422474448932),(1202,1396183508611162150),(1203,1148554806257565748),(1204,122060287959175),(1205,13023973324872827199510),(1206,12987070831176964505632),(1208,972895730905170070),(1209,136353871487108),(1210,8412688191693260423366),(1211,1720444884831576111),(1212,1116979029519540358),(1213,118761685827767),(1214,37480722203628425615786028),(1215,14094708658021262041135),(1217,29319919527918515347783700),(1218,140204713033950),(1219,140754602934455),(1220,1396146124343336982),(1221,13208337187768711176199),(1222,252559716987521837668862312452),(1223,10330559504839539302405),(1224,10330559509787811454981),(1225,2251607453362558651177463149805572),(1228,12147720276),(1229,15973802199),(1230,17114652887),(1231,115465402853049207104331808),(1232,140203236507838),(1233,7969930297429825085575),(1234,262463237744553761983627837444),(1235,257506036793989633953746812936),(1236,115465402853036562720612384),(1237,118210252169382),(1238,19948751844240868136501252),(1239,15503646895),(1240,9150521906049991196817),(1241,115465033918169381509677135),(1242,16644276349),(1243,8412688191692588884104),(1244,8117490718327281189009),(1245,936844940499099788),(1246,17181958319),(1247,102762716530385040918093906),(1248,886461786031288140784453672992),(1251,1396172513025081391),(1252,13208337187768711651407),(1253,12544240884268098854917),(1254,7969822201690503454853),(1255,1927610466885681214),(1256,1544804499364626494),(1257,140204444418232),(1258,7969822190145161461895),(1259,972878684850626695),(1260,136905171460193),(1261,136901480013977),(1262,12618469232568678670421),(1264,140753327890608),(1266,4612122917624860639254),(1268,12617964804669589348377),(1269,1261061223655587860),(1270,12655038445049581330454),(1272,1153045214564942039),(1273,9445746397716004733073),(1274,15973802191),(1275,1153061707440578750),(1276,1153061708313141438),(1277,140754602811582),(1278,1013431976714764448),(1279,1013430876934693021),(1280,7969714099905612644485),(1282,118761685901462),(1283,1441205211233591313),(1284,1121523315238346888),(1286,1720444884832075831),(1288,1121523315238158504),(1289,7969822190145161552008),(1290,118761685573767),(1292,1396185707164639254),(1293,15101255815),(1294,8302034753247350726816),(1295,1153045214564941984),(1296,8302025743848535875744),(1297,8302034751047790600349),(1298,11437553330685045284889),(1299,67),(1300,7563957791726800871560),(1302,140754602811568),(1303,123709555245192),(1304,8523224525001905701000),(1305,7969822202790015082631),(1307,8302007711856162185364),(1308,7969961814377993674887),(1311,1148515222631456913),(1314,29319808824936074953621524),(1316,1153058408301519017),(1317,1135030815786934396),(1318,15237433991081979469849),(1319,6789122479188201341073),(1321,14093884489946423287870),(1322,1040435979876753577),(1323,136901479833663),(1324,10330361346455935025169),(1325,136348636086288),(1326,4686022490505305563183),(1327,140754468700333),(1329,6789163015433339715732),(1331,7932861148003331915924),(1332,7748752081750438496603893685411872),(1334,123314344747336099095494722),(1335,28412966877248818111520788),(1337,262470492037476332790507159556),(1338,63639366426696328461942222926344003650),(1339,999917878961954963),(1340,11363649242107862130708),(1341,119687567288493311217205314),(1343,11437373172956055117849),(1344,262474119257666047147430658054),(1345,11437445230550093045801),(1349,12617996332616565317651),(1350,462799306899207946952516221462738133770261),(1351,4381493223491685054086858595696774),(1352,123707340431513),(1353,10773132750418941878293),(1354,1603338648727339053),(1355,972891882010124433),(1357,968388282382753937),(1360,12987079838376689066064),(1361,1531274456680013892),(1362,107598235323386772274356229),(1363,15089936610131060293671),(1364,56494056015493839418056447216622551044),(1365,14020088513050138288205),(1366,17613609726801645310645872814238875652),(1367,15089828501747556081668),(1369,12987070831177568526361),(1370,1819524075560099884),(1371,15385147574503235821645),(1372,114911045124112),(1373,13208422760010325221414),(1374,119989097627488584571437060),(1375,13208337187768711503919),(1376,17614238560735380151424580822902341649),(1377,12550856858),(1378,21460868448531279285133316),(1379,8296352310013454361379438493581316),(1380,17614238568164834107961725334996574212),(1381,1153061707440685213),(1382,247614304797868534487954014212),(1384,6789226076823037657140),(1386,139103322210457),(1388,14905446623357811671084),(1389,8276168942867201469388755357417534),(1390,60487095108641116949374121985440030740),(1392,1153060607928541337),(1393,1013411083510292628),(1396,139103321694361),(1398,855785096552431751),(1400,1153045214564942040),(1401,981897982156128310),(1402,1135026966690889852),(1403,1148522920823586978),(1404,222108462784558),(1406,88520954478620),(1409,140200082071575),(1411,10330320810210796642311),(1413,6862949995027451101320),(1414,105015642783906),(1415,140204712886445),(1417,990879889489035411),(1419,855785096552456327),(1420,8301863596116787011719),(1421,15089819494548301324294),(1424,15033172020),(1425,136351724003460),(1429,1116978479696093205)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749552,get4 s2749552 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749552 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x73c1fb86ad12a5 0x8f410e84510a76 0x15a43e88083161e 0x220c4aa853504f2) (w 0x8f63ba83e50f4e 0xa9c33789c715f1 0x9742f7828d0fa2 0x8f413f81030202)) (q (w 0x1ebc0d4804d07ca 0x1442da80f50002 0x15403381c7036a 0x24c3a940518ea6) (w 0x2ec0a540558f8e 0x1d4c0cc882d00aa 0x11f42cf40558f8e 0x6a4028837680cf))) (q (q (w 0x1f342c381a880a3 0x2ee11d8a628127 0x12740a5c8850d91 0x65423e81e9143e) (w 0x1f1c00081a9036b 0x1d94172804c838f 0x2c3415c41c7838e 0x7a42288a5e83d3)) (q (w 0x1afc1fb87d103de 0x123c20e80f50466 0x1ebc0d485a907ca 0x13406780010eea) (w 0x1443d381c7031a 0x261c44281c28477 0x6a411d87e1047b 0x1c9211dc7a70002)))) (q (q (q (w 0x19043f08987090e 0x41f2823b0eca 0x1443d381c7009a 0xea406840938126) (w 0xb6c15485f9087a 0xf441e281890d92 0x121c4f984d30e82 0x3fc3d785a907ca)) (q (w 0x3463e3819502ae 0x33c53783130b89 0x3420e3c0ff04fe 0x71c06787c700ce) (w 0x1f5a068c2e50eca 0x17e453682f105ea 0x63411dc48d0ffe 0x3fc0e380d10523))) (q (q (w 0x1ebc0d483e50126 0x13402880cf0002 0x42ec81a88003 0x24e16188ac80a3) (w 0x6a2068c43709a9 0xdaa0d4c0010afe 0xc8c3488a6d03ca 0x17b42f3830f0bd2)) (q (w 0xbdc24783e504ba 0x79614b81010206 0xa42153ca7515b5 0x71c0678a2707ca) (w 0x238c20241c781fe 0x6f608181bc8523 0x1a8216bc88907ed 0x11441f985b30a46))))) (q (q (q (q (w 0xd6e0c588e085b7 0xe0644087f315b9 0x224a1cbc18b14b1 0x6c443544d38af2) (w 0xb6633782d91102 0x137e06780ff14fe 0x3fc13f82d90545 0x1fcc291869e85b3)) (q (w 0x1b0435c85b30bfe 0xf94387840508a2 0x13b6249836a89d7 0x143a16cc0cf05b1) (w 0x2424115452b8a96 0x155627283f88a5f 0x159a2b2c2550f15 0x16c436484990a96))) (q (q (w 0xd2c3d8456988e2 0x38409d80d9136e 0x221c122413b8272 0x75c148424581aa) (w 0xda4153457d8206 0x3543b4870506ca 0xda6037813c854f 0x8ba2d2c06f0f61)) (q (w 0x1fcc32486eb154a 0x6c426c866f0ce6 0x226434f45a784fe 0x220442287f307ee) (w 0xae40f9852e8b63 0xb660ec82d883e7 0x232a295c3450a55 0x2c340f9452f95b6)))) (q (q (q (w 0x74416a865683e7 0x19dc39988e705c6 0xa9c46586c111b6 0x6c412285ef05ae) (w 0x9fc247857d05ee 0x91614b810107ca 0x80a153c2750e9d 0x229c55a86570a82)) (q (w 0x5d41fc83250bde 0xb7411980fd01f2 0x33c0c6841d05c6 0x123c3d787d507ca) (w 0x54404686c885ab 0x99c2e2c15f02ca 0x1fdc40c852e8bc7 0x974149830f0cc6))) (q (q (w 0x1c34080827f07ca 0x1692297c48f05ee 0x4f40a685a580f2 0x64429780c302be) (w 0x173c146460788b2 0x18b60aa844e851b 0x2b0a319c54b13e9 0x16cc29a822b02aa)) (q (w 0x1d9444285690d92 0x1f843ba88730c82 0x5564d786330afe 0x14d4115849d0c59) (w 0x11f444285b30d92 0x1f1c2cf857f0eea 0x18cc43989af02aa 0x30c49141558afe)))))) (q (q (q (q (q (w 0x22140c8852f0d92 0x15f43b2845108b2 0x1542478641048a 0x9fc17b84df0ea6) (w 0x13d41f281550f4e 0x21cc0d887af0faa 0x5562bf86330fc2 0x171409d894d12f1)) (q (w 0x1dd4088819103e6 0x19043b2863307e2 0x1f843e382d50ea6 0x3d4303413b8f9a) (w 0x9fc14b82450afa 0x1d4c09d87a705a2 0x123c32082d50eca 0x5542ee85af0f8e))) (q (q (w 0x1f340d8828d0fc2 0x15fc43987d50f5e 0x260a09dc3e509ea 0xfda0aac0cf031a) (w 0x1acc02087eb020a 0x1b64370864d0fee 0xf9424781550dc6 0x1b7c563866083e7)) (q (w 0x1ad435882830bfe 0xc8c19283f705ae 0xf940d884d91126 0x2a0a122c515019e) (w 0xb5617b85150b4e 0x258a23ec3c70f25 0xed446544df8a2a 0x7cc3fb845908a6)))) (q (q (q (w 0x31c06a83e50db2 0xb9411e876483e7 0x1f842bf87950b9e 0x1ae446f45358afe) (w 0x224c52280fd08b2 0x63420e81550b62 0x14540d883e5019e 0x25f426f415589b2)) (q (w 0xb5c33384530dbe 0xb7410682830526 0x224c191832505c6 0x83628a84d90362) (w 0x1ae4373898b0fca 0xf942d884eb0c8a 0x55426c85150b52 0x210446544eb891e))) (q (q (w 0x41608280431316 0x21c0ac8b0d10c1 0x1d0403f809d0156 0x1b240828837031e) (w 0x6442d984710932 0xb6c26f85230222 0x1d4c27580d503e6 0x19043b2888502aa)) (q (w 0x1ebc3ea83e5091e 0x136428a81b10eea 0x229c30b41558536 0xb7414185ef03b6) (w 0x1b8c2ff82e3120a 0x11442d9852309be 0x224c19285a9048a 0x6c435c804109b2))))) (q (q (q (q (w 0x14541f285b10c8a 0x1063d787d500aa 0x34c3a98ae10ec9 0x5543e38041019e) (w 0x17bc45386e48083 0x3f407c85f303b6 0x107452282e305ba 0xc8c192848f031a)) (q (w 0x13641f281b11126 0x114c4be41558a2a 0x21143f9869f07ee 0x10c10686451102) (w 0xc8c2d488cb0fca 0x13641f281b11126 0x1c7a0acc2e30a2a 0xa4c37c898b0506))) (q (q (w 0x1af42ff83810dd6 0x14540d886c10d72 0xc942d4815909b2 0xf940d888930646) (w 0x5560aa851509b2 0xb742f9840912f9 0x17fc3f982e30d3e 0x1c3c36086b908a6)) (q (w 0x224c19181550fd6 0x14540d885a907ca 0x5220aac48f09b2 0x1ce435282f30c5e) (w 0x18441e185a1088e 0x1b3439984bf1392 0x1fdc46d818f0dd6 0x1fac41b86b90d7a)))) (q (q (q (w 0x234c082832307e6 0x33c06a80c703e6 0x1f1c247864102aa 0x1ebc3ea83e50bba) (w 0x10426c85150362 0x1f343ca829b0a6a 0x10609d857f0fa2 0xc8c33184530ab5)) (q (w 0x974446829305ae 0x2312082c27f07ca 0x15408280d505c6 0x184c47387e10b9e) (w 0x9fc0ec85a7037a 0x145402087a705b2 0x1e543e687d10362 0x4ec2bf87d50f5e))) (q (q (w 0x1532020c58707ca 0x15fc3be4055839e 0xc1457b40418082 0x4ee586817a820b) (w 0x269a0aac3bf0989 0x4ca0acc0630312 0x42c0a241f380b6 0x82085c19d1242)) (q (w 0x11e4407420d8c9a 0x10dc2ed84d701a2 0x206448642458332 0xa0e2e884a484bb) (w 0x106a16bc51511a5 0xb3415742d9832a 0xb6e2ef8820855f 0x146218dc31b0e2d))))))) (q (q (q (q (q (q (w 0x289c06b42318462 0x196513806481af 0x1c1217fca2705fd 0xc6414443818632) (w 0xf0e2ef84b68513 0xeda1f9c3191501 0xc641da43b78b9e 0xfae1f58a44876b)) (q (w 0x139a204c5150dc9 0x6c411742fb85f6 0xc6618c8ada845f 0xa221ecc51d07b1) (w 0x3645894289807e 0x111e28a85a68837 0x85a18cc51d0631 0xf944c1421781fe))) (q (q (w 0x13941b2852e894b 0x123c51381e50bda 0xa4a0f2c2970206 0x17fc42281cd0aaa) (w 0x8ba0e6c6c10d72 0x28ba1b2c89b0c92 0x243225bc0570642 0x236c0e68ab50e66)) (q (w 0x236c17c89ce839b 0x14ec247871d0c02 0x14343f083370de2 0x7bc388884b0a2e) (w 0x137e0fe87d509ea 0xc943f285ef0399 0xfe407c80fd02ea 0xf942478233083a)))) (q (q (q (w 0x6343ea80010f5e 0x1f842e7823c82eb 0x1d9426f87d102ea 0x417282e305ba) (w 0x15fc3ea81c70f4e 0x1f1c2bf85870f9a 0x167a0bac57f0ea6 0x15fc3ca85dd036a)) (q (w 0x15fc3ca804102ea 0x5a624e816882eb 0x1d9432088430fc1 0x15fc3ca87c7022a) (w 0x5d408880410582 0x6d602081751522 0x153c51681e30b91 0x99c1db88ae838f))) (q (q (w 0x70c0e385310b86 0x7943f085cf110a 0x10400081fd0eea 0x1f1c17287650faa) (w 0x15fc3ca81b50f4e 0x5d20dac57f06ee 0x1e540da806715aa 0x208a033c58b0afe)) (q (w 0x253c48041758b52 0x28cc04741b5961a 0x4440cc8a37127e 0xd72047c435057a) (w 0x62412041cd8096 0x162c02041e380c6 0x14fc39089c68083 0x40c14b41e585ee))))) (q (q (q (q (w 0xa3437887e10bce 0x1ebc0fe87d10a2e 0x35406387d50002 0x33c3a980411106) (w 0x14c2000c57f00ce 0x22140e181c70bc6 0x2be20e1c7750b9e 0x70c3f0848f03ca)) (q (w 0xf9400081bd0bde 0x31c3ea87af0186 0x220c13f819101aa 0x1d4c06987650082) (w 0x1f1c2bf8067019e 0x70a000c57f0f2a 0x1d9402080c30322 0x19c067875301a6))) (q (q (w 0x3d405d41c38afe 0x1f1c06787530186 0x19dc50c87a68177 0x2ec20286c1022a) (w 0xf940e187e1091e 0x34c3b287c70082 0x19c3ca80cf0ea6 0x62c580010afe)) (q (w 0x40698ae90ec9 0x15fc03380cf0ea6 0x60ba857f0f2a 0x232a020c3c51441) (w 0xaca033c7f71286 0x187205dc1ef0612 0x202409741158002 0x1aba0bac3ed01f2)))) (q (q (q (w 0x1b4409741c39102 0x8ce16e88a6838f 0xeac1c0423d8bde 0x5ac1e680aa8483) (w 0x2740bd416b82a2 0x1a1449d428d894e 0x1e721dbc12f0c52 0x165c28743c58b06)) (q (w 0x1fbc2db82ef0a76 0x1fdc24780670ae6 0xc7c42540679032 0x2c340e08a30879b) (w 0x48408d83cd0556 0xfe01f8380879b 0x5ae042819502d5 0xe0616f82e90cad))) (q (q (w 0x24ea253c2651275 0x3f40f944df956a 0x139e33888b083e7 0x123c17b8a1913da) (w 0x54e0a9801489d7 0x1014203848d007d 0xfe31587f70266 0x2342286c3ed1515)) (q (w 0x2aa28cc2fd03a2 0x11d443440ab8132 0xd6a23ac1990bba 0x2f4078451d81fe) (w 0x14be130831481e3 0xbe4297453585ea 0x9d613a822a8a5f 0xe0e0d9805f0705)))))) (q (q (q (q (q (w 0x13122a6c06111c9 0x155640c87f714d2 0x93e2db824f0a89 0x100c202804307e5) (w 0x39607283fc880b 0x17a22a2c1011579 0x10c4072455b807a 0xf1c1e9800a81cb)) (q (w 0xfb61f686428ad3 0x15ce13785fb0cb9 0x162e0c3818f0e6d 0x206435b82ef1219) (w 0x161417387908b2f 0x16863ea857f0fb2 0x2ab22d3c0cf025d 0x177c3e445af83a2))) (q (q (w 0x16ce08c82b88b63 0xbf617e81df0c11 0x1e222e2c46b15e1 0x1f0a2e4c7870002) (w 0xd0c20745d1822a 0x178e24f870a8bb7 0x176e24f84210bb5 0xfea2f3c49b0b89)) (q (w 0x18ac0668135003e 0x17b636788450dae 0x181e093811f0639 0x6e099801b025d) (w 0x182617582e10e25 0x1b3409980a30989 0x185e07f8a4d0c42 0xa9400d855b0265)))) (q (q (q (w 0x1b5c33b862b0f6a 0x185c246836b0f36 0xb8413286530cb2 0x3fc4f2831505d6) (w 0x1e6c01e8a728ab7 0xa94246801b0266 0x293411c86d30f6a 0x19f434086850ff2)) (q (w 0x6e07f89e50ab6 0x4bc09a803b100d 0x1fc39d455b9396 0x115622a836a8c2f) (w 0xfdc01d801f0635 0x18be097813507f6 0x2692308c2650c21 0x15fc3df403d807a))) (q (q (w 0x18f621189408c67 0x1f8a312c4650c49 0x6ac288463f8cf2 0x1de2320c76f068e) (w 0x16142bf869905ce 0x3e00780090026 0x1dd2321c5d31261 0x11ec50e400f801e)) (q (w 0x50453382d08c8b 0x196e1f483f68c9f 0xca628183290a01 0x9fc33183650ccd) (w 0x14060c48a5886cb 0x17ba281c2eb0441 0x56a330c0c5019a 0x127c4b4466b810e))))) (q (q (q (q (w 0x1a7e24d89688d2b 0x27022fac5d70be9 0x2aa350c4d9157e 0xd144ba46a580d6) (w 0x1f9435088708d53 0x1abe26c83868d5b 0x1aba20dc1910835 0x126c20946af8362)) (q (w 0xdde2bf83768d6f 0x24ea35fc4a30f89 0xaac20946d184c2 0x89c3cc42ab8b8e) (w 0x1f9418a82f90f1e 0xdac34387f70ca6 0x167436b86cd05d6 0x2c6c0c68a7b0ee2))) (q (q (w 0xb843c88661114e 0xf941fb80c50bd2 0x1b563c1884508b6 0x52436a87ed08cd) (w 0x32406285e90c62 0x10ec1f281f307ee 0xfc409587830f12 0x21140c689910976)) (q (w 0x18ac213845b05c2 0x1d6236ac7950dae 0x185c3a346db8a6e 0x2a36ec18f031a) (w 0x1e4a353c6a70686 0xec622483b1071e 0x216c2dd8a570f01 0xf5c40744498b36)))) (q (q (q (w 0x1c22370c4d109ae 0x3443cb880f08f6 0x10dc37083dd048a 0x14ec4fc40d18332) (w 0x3462ef80d0848b 0x1cf2370c0e11401 0x128c3c446e38fba 0x1bc618587808dcb)) (q (w 0x19dc0ec89650dc5 0x1e1a371c73d0dde 0x49416746f38b06 0x3344d346fb8226) (w 0x116c25247058366 0x1c2e14285ae894b 0x1e1c1f287450bf1 0x1bca388c7470f12))) (q (q (w 0x244a38bc86f08b6 0x1fb415285ad0a4e 0x1bbc37386771002 0x3d428a84d90a0a) (w 0x104c3c68787066e 0x1e0c2c08583081e 0x1c5c437859b0f22 0xefc25f471f83b2)) (q (w 0x71e0e384c68e43 0xbfa392c11d0d31 0x1fac01180438086 0x1fdc1fb83f50806) (w 0x12fc36786cd108a 0xb6a17fc3e5091e 0x1e2c3ca83b10996 0x12fe07f86f08807)))))))) (q (q (q (q (q (q (q (w 0x16b4413857b137d 0x200444d895f0542 0x1b3c3668677108a 0x1e340c784c70dae) (w 0x1e1c2c087810e76 0x1e3c2c1812507c2 0x100c22883bd068e 0x14ec2e382ef10de)) (q (w 0xec420980f50b86 0xcee19d83370f2a 0x1962265c2270f29 0xc5417082eb04ca) (w 0x170e34387ed06d6 0x1d2c36b86cf091a 0x2ae40c783e5098e 0x11441de87910f06))) (q (q (w 0xbbc21e840310de 0x1e241d887950b8e 0x170c36746f18676 0x1cec0c784c70dae) (w 0x132c3c7833907c2 0xef43c887830de2 0xbbc21e840308a2 0xcec3c483b10b8e)) (q (w 0x1e54379879510de 0xce63ca85810f1a 0x1e2200dc18d0035 0x3fc4af433b884e) (w 0x13842d6830b0f02 0x1e441f2804d07ea 0x200436a877b0676 0x1b5c3678677108a)))) (q (q (q (w 0x218c3a3818d12da 0x16042c1878d0f0e 0x11441de85c70672 0x1e5443784030762) (w 0xcee21387948673 0x4cc2dc82470079 0x206418a87b5054a 0x1b3434386770c56)) (q (w 0x11bc3c3896d0dae 0x6438482eb05c2 0x4743c0837905ee 0x25a420980f5024a) (w 0x1dac3c887830676 0x1e642cd83b1077a 0x6343ca886f0672 0x11bc38440198806))) (q (q (w 0xf624787eb0f0e 0x5f4054804f0571 0xbbc01e80f502ee 0x1e043fb88190fd2) (w 0x123c26186ff0d9a 0xef40c680190f12 0xdd420183b108a2 0x21bc19c87990896)) (q (w 0x123c22440198f2a 0x1b3440c874710de 0x2a62158816807b 0x1d1c263803d0f12) (w 0x2a417f8788807b 0x61c3ad846f0f0e 0x1e6400c8747007a 0xec422883bd0672))))) (q (q (q (q (w 0x103a00cc7950806 0x6423e403d883e 0x166c2fe4019871e 0x1e341fa84e10b5a) (w 0x1e1c2c083e500a2 0x21bc22887910b06 0x1fb428a86ac80a3 0xbac3c683e5087a)) (q (w 0x16043c3848105c2 0x16a43c887830b06 0x1b5c343886f0976 0x1dec366889b0fee) (w 0x1b3c422880100a2 0x1144263838f0032 0x1e54201818d077a 0xbbc027817c848f))) (q (q (w 0x281c225806701ea 0x1cec3c9879906b6 0xec41f083c70cf2 0x1b5c3158687071e) (w 0xef422884c70d9a 0x1e3c3ca8403031a 0x64028877b048e 0x1b3c40088450f02)) (q (w 0x6341de8451098e 0x42a027c7950806 0x55c17f405180fe 0x1e642c187870906) (w 0x11441de804f0ba6 0x21bc20184bb0b52 0x24da027c0190f2a 0x17f4228848f11b2)))) (q (q (q (w 0x1e544378403077a 0x1202027c04f0032 0xe3c1ba83af007a 0x6340548746807b) (w 0x17cc2bd868880cf 0x166c17b8a0d0542 0xbac17085fd0153 0x19dc40c85830f0e)) (q (w 0x131c36b86cf0d9a 0x6422883bd0f06 0xd1c3c780f5087a 0x104c0928781081e) (w 0xf43c98067084e 0x100c25d804f0f12 0xec43ca886f0b52 0x12cc3c94019871e))) (q (q (w 0x44c45a403d895a 0xcbc045839e809f 0x5f609284128217 0x91e2a784b11309) (w 0x2aa127c24f0b75 0x64268406980d2 0x47c15b42ff89aa 0x48e09187248673)) (q (w 0x1e5219dc1930e11 0x127c3c9435b8b06 0xbdc50343758936 0x1dfc1668754871f) (w 0x100e24785548763 0xc5a20fc3d50d49 0xc5e1fc83f7070a 0xda1c2c577070d)))))) (q (q (q (q (q (w 0x43e1438781da 0x115c2ce444b8f7a 0xc741af445787ce 0x11cc364446f863e) (w 0x24bc152446988d2 0x5e223ec3e501fe 0x15fc2e84481829e 0xa360cd828c8907)) (q (w 0x6d2117c27f045d 0xdb435441b58326 0x127e28a86ae86db 0x78a0acc26d02b1) (w 0x88c30841e384da 0x12c606486248447 0x1c12261c4290c9d 0x88c13544cb80c2))) (q (q (w 0x1d5406787968447 0x10d457e84ce84d7 0x12743dd44cf8976 0xc242e344d188da) (w 0x135625485f48613 0xeea2a7c8ab11e1 0x124c12743bb8796 0x93e131870306d6)) (q (w 0xe7a131c5df064d 0x20da046c08d0a6e 0x1852193c18d01fe 0x21141fa802305ce) (w 0x1dc44c188370d9e 0x107a2aac45b07ca 0x110c24b441f8112 0x13ec4e889e88887)))) (q (q (q (w 0x140c18a449789fa 0x7cc4028661114e 0x4c2281c62b0d0e 0x16ba2bbc061019a) (w 0xa94143828505d6 0x16be51382f70542 0xc2c2e388c70fbd 0x289435f45c38fc6)) (q (w 0x236c24384e68beb 0x17d407f82f70cea 0x17d63aa879709cf 0xf7e25183df0d85) (w 0x1b22fec19f0d85 0x10dc0cf81470212 0x33c13587670762 0x21bc41180c301a6))) (q (q (w 0x1b63bf85830f7e 0x12ec21985b10b31 0x51e1ef886e81a7 0xf0c16d84e70fc5) (w 0x1ea41728767032a 0x21bc25d85b11492 0x24b2273c7c50866 0x51c27387550332)) (q (w 0x46438041478efe 0xdec01a803306a2 0x4dc05e89b700a6 0x16043aa83b1086e) (w 0x51c27a877f0b06 0xcc1ef84e68067 0x2952019c77f10de 0x1c09483cd0586))))) (q (q (q (q (w 0x10cc2ef8a48800f 0xc4c33b881280a7 0x1ea44f482a90d82 0x160447d833700a6) (w 0x1efc1f2886f0866 0x1400340538b06 0x1f14095877900a6 0x21ac08d87a8800f)) (q (w 0x220442283f909ca 0x1ec098837b0c46 0x6a4003805700e2 0x1f3c3ec87c507ca) (w 0x21bc2c187bf0b02 0xdea003c86f07be 0x22ec04182371426 0x21bc41185fd0d86))) (q (q (w 0x1d541d884370b02 0x1b401987d3000e 0x1f8a003c8570efe 0x6541e182db0bea) (w 0xb0c3d482e50ece 0x21bc411877f059a 0x1e00387c501a6 0x1ea407f88570f89)) (q (w 0x3d43bf83b10586 0x20aa003c0d3000e 0x1bbc37586770e62 0x44c0a2403385ee) (w 0x135c23d86c280a7 0x1e5c21b8a4b15ea 0x127416d406d8596 0x66421b85cb00da)))) (q (q (q (w 0xcdc54b406d8816 0x16c403640bd8e86 0xe4c4ba406d8976 0x6243b640d386b2) (w 0xea4221412980c6 0x28643f584070646 0x1fe43fb86b3111a 0x198c33483e501fe)) (q (w 0x1f3c1ef886b0f8a 0x1604437881d04d6 0x12ec3d987d91046 0x1efc0368755000e) (w 0x32c11741478b06 0x1924337888114f2 0xfe2065c6730dd6 0x18ac4228131096e))) (q (q (w 0xcdc20386c10d72 0x1c543e2802f07ca 0xf743aa80f5024a 0x1efc036858504d6) (w 0x51c3d484330b06 0x65445183f6828f 0xb943118767108a 0x1e5c1ee80070a02)) (q (w 0x1f141f2858504d6 0x1efc219814710ae 0x1d5425d85b10b06 0xcdc419400780da) (w 0x1144069848707ee 0x1d0c0cd826305b6 0x215c3e283e5000e 0x161413583dd028e))))))) (q (q (q (q (q (q (w 0x16042c187bf00da 0x134c44540078866 0x544236844e80db 0x13e214804e828f) (w 0x6341638b030839 0x109c3aa826b0f8a 0x16142c187bf0c86 0x1c3e485d313a6)) (q (w 0x23043f2419b8586 0x20ec52982230e5e 0x24c3e985f30406 0x1f8c24787b30fb2) (w 0x6a61f280070f92 0x184192891111c9 0x18ac36b840280c3 0x1b5c0db42638c42))) (q (q (w 0x1e5a0dbc48f0d82 0xc5c4d6890b14f2 0xbbc1fc801f0fbe 0x1ccc4cf8a530aea) (w 0xefc355871d11b6 0x131420183a3074e 0x17fc24783e50f66 0x29e43bf42a9836e)) (q (w 0x1f7c48580930f2e 0xbbc2ba83f90512 0xeac3e9883b0b6e 0x206438e87e50746) (w 0x1b3c36688450fee 0xf940db85ff0552 0x1c3ef41b7891e 0x7cc4c88acc8513)))) (q (q (q (w 0x211411c83f90b4e 0xaa61f2867f0d02 0x1f7a163c54913b1 0x16043ef42cb844e) (w 0xc4e28a835685b7 0x1dfc3ef82cb0fa6 0x26441da871c8597 0x26421a8c6230d72)) (q (w 0xc5c16e887104c6 0x14bc1a8884505c6 0x5d422c80fd0552 0x6344c183eb083a) (w 0x1dfa154c48f07ca 0x1ad2189c7df0626 0x1aaa1a8caaf051e 0xe8e1fc888b0b2e))) (q (q (w 0x5d413181b70269 0x123c20e80fd01ea 0x1b020bac2890f92 0xdac2028aaf051e) (w 0xfac20e845902ea 0x1ecc3ec818d1306 0xa243e4848f07ca 0xd6446089dc836f)) (q (w 0xe8c2de83210e5e 0x20742ae853b14ae 0xb142cc89d910de 0xf940db87550872) (w 0x1f243e9848f0fbe 0x2f438e41b78512 0x1cbc34388c1140e 0x14ec52b85bd0e6a))))) (q (q (q (q (w 0xb142cc89d90aba 0x1f2424787df0872 0x208c13540bd8512 0x1f8c3bf81b7017a) (w 0x1ea418987d30596 0xc3c18c871c84c7 0xc9419187f71032 0xf9453c888b0cc6)) (q (w 0x1462147c1b1091e 0xe3c33e8af90ff2 0x35445a85ef0e86 0x1e5c13f828f0186) (w 0x3d408181010b0a 0xbdc3aa870d0872 0x1f7c3d987d9121e 0xb2c3f1848f0efe))) (q (q (w 0x98e13182890f92 0x98e13182db0f9d 0x17fc09881ff10d5 0x1fac14886c10c56) (w 0x9fc1f280ff019e 0xa3e19283648263 0x184c104801f062d 0x19a43fc86490d66)) (q (w 0x222c14986630cce 0xf9413f81bd03b2 0x1dfc40e87de8523 0x81c06a823c8597) (w 0x19cc44086490526 0x98c3d987d90cde 0x9fc0de877f03b2 0x8f616583e50f2e)))) (q (q (q (w 0x17bc3ec82e30441 0x8ba16dc7b301aa 0x19241048291003e 0xa4c33186671136) (w 0x8f454182db1116 0x6f43bf81d904c6 0xb2c1f2879704fe 0x31c2238290837b)) (q (w 0x76416581bd0c26 0x6f63cb82630efe 0x123c19b85130fc5 0x184c2868407039e) (w 0xa4c33187f90fee 0x1f241f28101018e 0x18fa063c27f0512 0xa243e48487091e))) (q (q (w 0x250c3ab41018fbe 0x9fc14986630fee 0x2be211ec7d30202 0x74411e80d50bde) (w 0x1ecc3ec81cf03ae 0x75e3cb87d3018e 0x19cc3248233040d 0x35416d85ef053e)) (q (w 0x35613f87b30fb2 0x82402b843906bd 0xc84333812d0c92 0x3544458293047a) (w 0x1f7c13180c703ae 0x1d5413f83e50afa 0x6f43e981010262 0xa243e4877f0f2e)))))) (q (q (q (q (q (w 0x16143bf87df103a 0x40c49240c78fbe 0x9b445940d5867a 0x5043a1805702fe) (w 0x1f7a080c8b50286 0x12bc2e3410390de 0x96c0e681f88263 0x6c403683210572)) (q (w 0x2bd41ab83d30efe 0xb1c47785510262 0x6f62e9830b13f6 0x116403081751591) (w 0x1f8c0db89830552 0x63420e80f5037a 0x1ecc3ec875504d6 0x98c14487c907ca))) (q (q (w 0x40c14580c70f52 0x26da030c7df0efe 0x7e408089330096 0x4444ed82b7039e) (w 0x10e42c082c50efe 0x24c446380bd14ae 0x98c1f88061058a 0x1f7c3bf80c70f52)) (q (w 0x121c24785c280c3 0x1ea414487c900c2 0x3d41574061818e 0x1f7c14487c909d6) (w 0xabc3ef40bd80c2 0x2f43d4811100c2 0x24c43ef8755118e 0x1840fe83b10eaa)))) (q (q (q (w 0x190c3aa40bd8fbe 0x1f7c03081fd0762 0x30c13487f0818f 0xa243e480f50286) (w 0x1840fe83b10eaa 0x247c41b41018fbe 0x123c04184390202 0xf9405e80c70fc6)) (q (w 0x1843ef82890f92 0x24842a140bd8eaa 0x61c3b340c782fe 0x5fc21c82af018e) (w 0x1843aa81fd0762 0x2f414487c90fbe 0x3fc11d8a6e817b 0x31e0c680cf07ca))) (q (q (w 0x194455a82dd0351 0x11642ea8175045a 0xfac20e898301ea 0x1ea40cd87e3091e) (w 0x1ecc3ec818d018e 0xa243e483e50ef2 0x2f406780610fbe 0xdea030c7df10de)) (q (w 0x1f2205ec117021a 0x15844cd40c78512 0x16c02381f28203 0x11e0668b1b155e) (w 0x11c1fb835111d9 0x229c49d8249049a 0x6341b5865110e2 0x11e244848d07ca))))) (q (q (q (q (w 0x1e642e989870f01 0x121c24787950a06 0x2114367877105c2 0x6343c187910d6a) (w 0x1d442c0879482eb 0x5d41fb83f50646 0x172403083e50256 0x259a0bac7870f12)) (q (w 0x167434d87950fca 0x1b3c36681490fee 0x29ec29784c10f32 0x19842f486570c62) (w 0x1a1c31582eb03e6 0x5d40c687830f22 0xfdc06680c50192 0x1e1c03082e107ca))) (q (q (w 0x13c20a4c7890b92 0x1e543cc836b158e 0x121c247848d0912 0x52436086d70ee2) (w 0x5d40c687830f22 0x1841fb80cd018a 0x1e1c3c483e50b92 0xdac58d812e8293)) (q (w 0x11c24684890802 0xbac0f9877105c2 0x2114343862b0d9e 0x1840ba81490d6a) (w 0x1e0c3c887870b92 0x1e1a023c789031a 0xf74452412f86b6 0x8fc1ce851e8293)))) (q (q (q (w 0xfc422d804682eb 0x66e07e8660808f 0x1e1a0d4c18d12d9 0x396228845b01ca) (w 0x10cc41480470f15 0x166c50641b7884e 0x144c28787990a76 0x1ae43968407066e)) (q (w 0x123c37f41bd90de 0x1fec562847c839b 0xbbc43b41d781fe 0x155424381cd0f32) (w 0x21bc07f818d0962 0xa82103c7830f02 0x8263fc87f710f6 0x19dc27c87351419))) (q (q (w 0xf9424b82a508fa 0x145a116c2f701fe 0x2adc119c6510dea 0xfca11dc59b0cde) (w 0x73c02281bd156e 0x7f43c1823b054a 0x125417b80ff07ca 0x8b43c786ff0926)) (q (w 0x1343c0886f0b36 0xa1455340458f22 0xbac150824f141a 0x236c33b8ab70e66) (w 0x101c23e86c10d72 0xbdc24a822d008a 0x21bc3c1859b0dfe 0x160c3c3804d07ca))))))))) (q (q (q (q (q (q (q (q (w 0x3443a380ff0f22 0x13543cc40458f02 0x198410841bd808a 0xbac32986570bd2) (w 0x13dc32a8287050a 0x84642281e103be 0xbbc2bc82450a0d 0x1b12116c2a50546)) (q (w 0x1e3c11682110aea 0x19dc31586eb037a 0x27a436086b90d7a 0xf942ef886f0f06) (w 0x1e442c18787009a 0x1e04068874701fe 0x2782022c0450f32 0x217c1ca81bd842a))) (q (q (w 0x1594219858107ba 0xcdc2c185df0976 0x1162ef8785008a 0x24aa10ac27b04e9) (w 0x172c3c9422d832a 0x3cc0ca84d1045a 0x1143bd81b707ba 0x3443a3886f0bbe)) (q (w 0xdd40ca82fe808b 0x1143c484230bbe 0x28ba068c86f0e12 0x6de1c98399037a) (w 0x108c0db84a30999 0x1e2431e80d10bbe 0x11437240d1808a 0x6dc37d8412836f)))) (q (q (q (w 0x1e2421180d104aa 0x195a022c3dd008a 0x48c20940d18cc2 0xccc03d8362836f) (w 0x8ee03d8894837b 0x1b4c31d8ab30e8d 0x121c2dd87090e66 0xbdc09187870826)) (q (w 0x1e2c3cc859b06b6 0x6da091c86f008a 0x103a091c123096a 0x23520dbc38d007a) (w 0xbdc2cd823d890e 0x21bc1ad878708b6 0x205c11fc0450f16 0x19dc40c80a8848b))) (q (q (w 0x2a636b86cf0d9a 0x21c401981df0a0d 0xcec39d83c10be6 0xd426c815102b6) (w 0xd8c3c686a70062 0x6a41de81bd0476 0x1d6c17584910152 0xbb417088d50f5a)) (q (w 0x104c07a82450e8e 0x166c3c187910ed6 0xd6c3c3845b05ee 0xcdc022878b10de) (w 0x6dc11f83470f1e 0x8ea019c12300f6 0x19a01ac00b0ad2 0xd0c01a8033095a))))) (q (q (q (q (w 0x1ec022878b036e 0x70458540338246 0x171c1828539020a 0x274c49c80350956) (w 0xcc3cc85d3044e 0x1dac091800500f6 0xb3408985aa8067 0x6340c387470eb6)) (q (w 0x1e2a01ac0450f16 0x8f2033c0450e2e 0x1e2c2c9841305de 0x21bc2cd8067008a) (w 0xd45248891024a 0xd601987810586 0x17cc32983e7034d 0xbac28385250a7e))) (q (q (w 0x200437482e10b5a 0x166c2dd872d0e5e 0x121c17785c10f32 0x29dc19b8593039e) (w 0x2cc475811f0672 0x68c3c7869909b2 0x160c3c68787109a 0x1e0416185811492)) (q (w 0x21bc3c187910066 0x1052019c03500ce 0x13040c687470226 0x1e6449a87330da6) (w 0x21bc022878b096a 0x1e0201ac48700ce 0x76a01ac03512f6 0x14142ad80a9818a)))) (q (q (q (w 0x1e3c26c8515101a 0xf41be8529068e 0xb8429785fb0df2 0x18ac422889b1032) (w 0x1b342f682350d0e 0x1dc440186d70d9e 0x1e0c3c88747031a 0x1dec03380450f16)) (q (w 0xd419b84870066 0x1e641ad87870b36 0x260a082c86f096a 0x18d41f38457016e) (w 0xb841758ab50be6 0xbb446a89590d9e 0x1e0c3c8859b0982 0x1e1c24380670f16))) (q (q (w 0xdf4437879906b6 0x1e3c01e84b5008a 0x2a3a01ec035068e 0x1d6c033c34900fe) (w 0xf40c781870e76 0x1034022878b0ed6 0x205c01ac105006a 0x1eb429e871e807b)) (q (w 0x174c3cc82f70dc6 0xb3c2c085990f1a 0x63401a877b0536 0x1143c58033025e) (w 0x1e02019c03d0e8e 0x1e3c01a803302fa 0xce01a840f068e 0xcc01ac0470de5)))))) (q (q (q (q (q (w 0xf6022878b10de 0x1e64270848f1005 0xb0c2c089d30f1a 0x1143c5818d10de) (w 0x1e242c18787009a 0x1e4401e877b0066 0xf840c983b8816f 0x1cec113808104fa)) (q (w 0x73400d87110f32 0x2dc3c0820701fe 0x1e442c1878708b6 0x634095886f0f06) (w 0xcc3c480450f16 0xf601e877b0642 0x824099833d1359 0x1aac103862b0036))) (q (q (w 0x3141fa80cd0d6a 0x1e1c22d83e511da 0x1e6411385830f1e 0x1e443c080ff039a) (w 0x1143c5818d0f06 0x7f401e80330f12 0x211c3b8408190de 0x116c1f2848f07ea)) (q (w 0x160c4e987870f32 0x63443780810586 0xcc3c480450f16 0x2174297403d807a) (w 0xf401a877a8103 0x1143c5886f0066 0x1d6c4db84dc806b 0x1d1c42482ed066e)))) (q (q (q (w 0x1e243c3886f006a 0xf6022878b0066 0x136c01e86430f31 0x119c01a8747059a) (w 0x17bc1108a06807b 0x2a94309852700ca 0x14540ec84e90c0a 0x1e64113878f09b2)) (q (w 0x226c40c86df126e 0x1ac434386770fee 0x1e441fa86b50d56 0x21bc22d80350f06) (w 0x1e1c1f280450f16 0x1dec23380330f12 0xf602b8583007a 0x21243c989030f31))) (q (q (w 0xcdc00c83af07a6 0xc841af836300cb 0x1143c5886f007a 0x1e1c07980330f12) (w 0x1dc201ec0570b06 0x63c24784491072 0x144321873b0f32 0x3cc01e8781116e)) (q (w 0x1143c585830f0e 0x1d1c019878910de 0x116c551403d806a 0xd8c032878680a3) (w 0x1e2c437835b06be 0x1960198789008a 0x6ba00cc01902bd 0x89c3cc859b091e))))) (q (q (q (q (w 0xd6419b87230f1e 0x1a64136814d0032 0x1bc09c861700f2 0x3940c880650dba) (w 0xf443780450f16 0x20f40198789116e 0x16043c680350e8e 0x2a94408820a8033)) (q (w 0x136428a86050c26 0x1e64113878f03b2 0x206436f893705c2 0x19dc32687f71136) (w 0xfd435a86ab0d62 0xd6c3c3845b07ca 0x16043c680190642 0x1143c587830f22))) (q (q (w 0xf4019878910de 0xd445b8747107a 0x190c3a340198eb6 0xc94021403d806a) (w 0x23041fa83f70fd6 0x116c1f28849108a 0x11243c3872d0e5e 0x123c01a87470b06)) (q (w 0xcc3c480450f16 0x6401e879910de 0x6643782ed08ce 0x123c42484f912b1) (w 0x3d41618ad08067 0x116c19388370f02 0x1340c6803307ca 0x10e43a380470ef6)))) (q (q (q (w 0x20a4022878b10de 0x1e4400c84270f12 0x33406281d6806b 0xc2c3c085f90036) (w 0x121c200887705de 0x116c3c184fd006a 0x134019879907ca 0x6343c880470ef6)) (q (w 0x109c3c484390e8e 0x1143c580191052 0x257c108403590de 0x1ae423e86770c56) (w 0xc2c20387810d82 0x174c43b82ef097e 0x13401987990f06 0x121c3c880470ef6))) (q (q (w 0x6341f280350e96 0x109c3c484390e8e 0x21bc00c882908b6 0x1862019c0450f16) (w 0x2c5c08d86990382 0xc2c0f780930176 0x11c3bd876b0586 0x17943cc80330f1e)) (q (w 0x10e43a3818d07ca 0x109c3c4882908b6 0x1143c5886f0032 0xf62438678806b) (w 0x1e6401a8781064e 0xf94437845b0bca 0x63421387891052 0x1e2c00c84390e8e))))))) (q (q (q (q (q (q (w 0xd6019878f008a 0x734193803d0f31 0x116c21c87470f02 0xf94022878b10de) (w 0x6421387891052 0xcdc42580330f1e 0x1dec019878f006a 0x10e44148747008e)) (q (w 0x1143c58019084e 0x23da00cc79510de 0xbac1ec4033810e 0xf617a85fa806b) (w 0x10e34f86950021 0x227a022c45d0f7d 0x64c20f40478bba 0x196143870a809b))) (q (q (w 0x2752049c9b30809 0x1843df40b780de 0xa3c24f40bb8f8a 0x2a0a072c27f14f2) (w 0x1292065c27f0196 0x12740a340f3891e 0x48e2398864820b 0xba097c3a50ab5)) (q (w 0x1e4517402f868e 0xac203cc32f086a 0xd620a3c04b0092 0x49c08f8607063e) (w 0x48e2168122823f 0x5f622d84610ebd 0x10520d1c4270175 0x1c3e441a7855a)))) (q (q (q (w 0x6be00087c0800f 0x19620dbc28b059d 0x9c00c41bd85d6 0x1e1738006804f) (w 0x161400c41cd8afe 0x2a0edc1cd03af 0x62103c47b08da 0x19ea108c58505ce)) (q (w 0xf4c5794235823a 0x12411a423b878e 0x8ec222802f082a 0x1e7c2138347095a) (w 0x1e7c2138347081e 0x20644d980348093 0xf941fa86ab0fee 0xd6247859b08b6))) (q (q (w 0x13d41ac8321078a 0x12433c87ab0476 0x21241e2423583b6 0x19e43d58235066e) (w 0x90211ac1db0092 0xc944ac80f901fa 0x212401a818d106e 0x1e743a4845b07ca)) (q (w 0x8f6247842f0872 0x1b343fb88190125 0xc8c4ba83bd1542 0xf944248035066e) (w 0x1e8c3d2879d08b6 0xdc42c18035891e 0x1eac11e8235087a 0x16043d184f50cf2))))) (q (q (q (q (w 0x12e2049c04903b6 0x12ec2c0822706da 0xb1c3d5423583b6 0x13d411d8235047a) (w 0xffc0ed85810f46 0x8d62c180930092 0x13d411e84af0f55 0x1240ed85810f46)) (q (w 0x1eaa049c2350126 0xdc40498227006a 0x1242c18235087a 0xd60ed858109ea) (w 0xd601a857f0f51 0x160c024c2110175 0x109c2cc40938afe 0x4b40d342278126))) (q (q (w 0x1654427803503b6 0x2ea049c093044e 0x190408f412d85ce 0x4b41ff8853005e) (w 0x16444ec80190aba 0xd40ed85850b06 0x182017c0930bb2 0x18201ac00105ce)) (q (w 0x1942049c001102a 0x160c319411f86fa 0x1262bf8048825b 0x211414b8a8d1029) (w 0x289c49b872d05ce 0x1eda0d3c45b07ca 0x19415241af835e 0x25c2032ca270542)))) (q (q (q (w 0x65c03441db8226 0x16042bf87ce80d3 0x26c1868178844f 0x5e433580c082f3) (w 0x8d606f814d02f3 0x188433b85770b5d 0x3fc4f482090d82 0x19211dc3e505ee)) (q (w 0x21fc1af423d8aee 0xbb43b0423f8696 0x195c17a86d08483 0x93607b89ea848b) (w 0x68a100c2010981 0x117409741a3885e 0xe1444541838306 0x15744ba41b98372))) (q (q (w 0xcd411f424f8a16 0x93c2cc423f800a 0x8fc47f85110426 0xbc14d85810b06) (w 0x2c48c8048847f 0x25d41d9823f11f6 0x8fe2c085830a16 0x160c11f83470091)) (q (w 0x1ec08e836e847f 0x213c4298a090356 0xa2c2c182370092 0x47611f858103ae) (w 0x12442782131411 0x47608e823f0b06 0xa6c2c18a110091 0x68a017c11d005e)))))) (q (q (q (q (q (w 0x75c2bf802f05ce 0x1261648018805f 0x251a01ec2f10079 0x854014411d866e) (w 0x6ae33b88d08053 0x34211bc1df0549 0x76a068c1df03c2 0x3bc00c41db8686)) (q (w 0x11e1eb804681df 0x1dfa11fc4b50a61 0x62127c1d705ce 0x6fc00c40e381c6) (w 0x7260e48018837f 0x6212dc2bf0031 0xa6400c40eb81d6 0x9a640d801884c7))) (q (q (w 0x62076c0ed0031 0x36c00c40df81be 0x39e073801881b7 0x6213ac58f0031) (w 0xa5400c42858b1a 0x7160e280188513 0xb42147c2bd0031 0xa2c0e542918516)) (q (w 0xa5641180188397 0x6214bc94b0031 0x1d7400c4299903e 0xaa64cc80188547) (w 0x62156c9cd0031 0x1a3c00c420f841e 0x23e0478018855f 0x130a078c28b01e1)))) (q (q (q (w 0xa2c13542b18516 0xa2e1c3801884d7 0x241200cc2350031 0x7c00e83f90af6) (w 0x1ef401787b8803b 0x8d63f68870803f 0x1f7a0dec2e10379 0x268c20a4115822a)) (q (w 0x3c18f42bd8692 0xdba15fc0e901ba 0xb1e07480dd001e 0x2524078802b06c5) (w 0xaf416382750946 0x48c21083d10656 0x2a015c3d105b2 0x25240788167089e))) (q (q (w 0x3c64fe802b0bb6 0x9d20b3c5830f61 0x3c621084a301e2 0xc7420a81370f95) (w 0xac2108043057e 0x37600780dd01d2 0x37407883dd05b1 0xff4198816681bb)) (q (w 0x108401580dd0086 0x104c05f844e8087 0x176c02180150936 0x11a2015c4210056) (w 0xae01585830bb6 0x10e23584790d4d 0x226c14f85791229 0x60008060817f))))) (q (q (q (q (w 0x1bc2148117027d 0x38406c836e80c3 0x3863758aba81bb 0x8ba074c57f0f89) (w 0x9fc53c82d70046 0x120c17387c48047 0x386070867281e3 0x4c609885590c05)) (q (w 0x4de0ff82810525 0x59e25485d70b8d 0x5920ffc5d713ed 0x27c20b2c08501da) (w 0xdfc317422f8bba 0x15fc127428187f6 0x69c000424f8efa 0x1bf41a08328834f))) (q (q (w 0x1a9c3fa42938d22 0xf940648216853f 0x112a10bc00108ca 0x223c20b42bd88ea) (w 0xae215fc11707fe 0x219c3ce42c78236 0x5f402287668593 0x5f62bf87c2808b)) (q (w 0x1c820a4c4350291 0x87c12742cb8922 0xb3e320846e843f 0xb4608681170f61) (w 0x302028c0510001 0xa9e1538a3f0d16 0x93a16bc10f06d1 0x1ddc167421b8436)))) (q (q (q (w 0x1f6a167c42907fe 0x2642b142d98a5e 0x1d4a0bbc17b02ee 0xc2c0b3417b83ae) (w 0x1a5c0c3801682cf 0xa3c0bf8b18802f 0xde40eb86c885b7 0x39c06d836f06e6)) (q (w 0xa3c16d8ae3001e 0xbc602582b685b7 0x162c39f81850ec5 0x4f4039802d055e) (w 0xb6c147817f01ce 0x23f434b402d8222 0xa3c071813d05e2 0xbfe1478a4e80e7))) (q (q (w 0x1cc3b181850e7e 0xb6c0bf8111005a 0x6bc1768102860b 0x6bc1ff883e835f) (w 0x3ac06d801713ae 0x1d8c0c2873f060a 0xb6c147817f00e6 0x1d92039c02d0222)) (q (w 0x162c00b89d70872 0xb6c14780e301b6 0x162a00bc187005a 0x5c0bf813d00fe) (w 0x616147811100e6 0xbfc17888fd0d39 0x63c00b813d030a 0x444147817f00e6)))))))) (q (q (q (q (q (q (w 0x5ac0ad4017805a 0x2aa016c085052e 0x6340bd404b8096 0xb2039c0171642) (w 0x75c591402d81da 0xb6039817f005a 0x1cc00b82550ea5 0x62412a8740810b)) (q (w 0x1cc0168085810a 0x2160428072805b 0x51c0b480890155 0x2640198b0d036a) (w 0x1ec2055c3e30eea 0xad458681c9041e 0x2140eb87750156 0xb60bf8073005a))) (q (q (w 0x1ce3b281810ea5 0xb600b802d03ae 0x1ca042c3ed0bd1 0x1ce016825b002e) (w 0xb412d80170ea5 0x2ae0b28176802f 0x2240b2804b0f61 0xa3405a80ab02d2)) (q (w 0x582025c3e30572 0xcc30d816d016a 0xf8c586808704f6 0x594591804a8157) (w 0x1204014404b8156 0x5a4146809d1646 0x51e1f1847b016a 0x56e0a680df02bd)))) (q (q (q (w 0x1d0405581470096 0x96c03980170312 0x96c3ba817f005a 0x5c0c687c7005a) (w 0x1ec200bc02d04b6 0x8441bd402d8afe 0xb41bd404b8afe 0x1ce21481da805b)) (q (w 0x2055c11b11f9 0x1dc400040f381e6 0x57e55b8000828f 0xa20b5c4a50001) (w 0x14fc17e40098012 0x3560f080d48053 0x19a0b6c51b117d 0x4c00c40678852))) (q (q (w 0x660c981788027 0x720bbc18d076d 0xb34127401d819a 0x5ee13b824e82f3) (w 0x93a0c0c279049d 0x6fc12741858382 0x6fe161824e835f 0x93a0e0c27d049d)) (q (w 0x9c412741db84e6 0x1f603e824e83c3 0x93a041c083049d 0x1c4127407780ee) (w 0x7160e2824e80e3 0x93a107c2c1049d 0x7ac12741e783ce 0x7c60f8824e83d7))))) (q (q (q (q (w 0x93a0f7c1ef049d 0x84c127407b80f6 0x7b60f6824e8423 0x93a024c049049d) (w 0x8641274213843a 0x7de0fe81f68433 0x72a0fcc1fd03f1 0x7f40db41cb83fa)) (q (w 0x7f60fe8290836f 0xd7a064c0c90305 0x87621481838106 0x69a016c2e70059) (w 0x12c3d841a785da 0x7040d089568097 0x198432d85ee849f 0x10641a9841284ab))) (q (q (w 0xccc4b9895b04b7 0x1042138c4f3065a 0x8aa139c113111e 0x1422115c18103b6) (w 0x50c13bc9790692 0x83c04184290232 0x4fc0fe8082841f 0x173c44242798282)) (q (w 0x28e406c804a84fb 0xa3608c81450282 0xbdc0654291927e 0x43c084804a8197) (w 0xa5e115856a821f 0x1c603d80710095 0x39a0fdca1503f5 0x51609f814503fa)))) (q (q (q (w 0x7e215cc8970b71 0x5c4019425784ae 0x18e410d4171961a 0x60410f421b843e) (w 0xb0e0f682b68583 0x22520c2c1850431 0x7ac24242198ad2 0x4400a804a859b)) (q (w 0x76c050400b8016 0x5652f83088023 0x79c0f68127056d 0x49e0d782ae8143) (w 0x2a157c0470015 0x49c06042db813a 0x22140054127907a 0xbc62e78247034a))) (q (q (w 0x2c25584710029 0x562e7824704fa 0xb0213ec3dd0721 0xa7c00542c1835e) (w 0x1084007847b08da 0xa7e25085d713e2 0xb3a17ec6db0015 0xd1c041821d0666)) (q (w 0x2c20f8c84f03e2 0x21e0c9808702f6 0x2c60ed81eb0425 0x5ee0f7830b0565) (w 0x26e204dc09b03f1 0xfa438341db833a 0x26c0b941eb850e 0x12bc0a880188137)))))) (q (q (q (q (q (w 0xa0c2e282ae82a3 0x9320b9c4a10bae 0x84e51385ef0cc2 0x72a0aac48d02a9) (w 0x20c45e41cb8216 0x28a416d80ae843b 0xa0e0e0824d8326 0x934143c3cf0015)) (q (w 0x4ea157c1c11452 0xf3c04e80330966 0x4ee0078193024a 0x124425e82d914d9) (w 0x76c03480dc8567 0x4ec005808907b6 0x2a034c00f034a 0x69409d806908fe))) (q (q (w 0x15fc107875280d3 0x14e0c8805281bb 0x79410183bf0ae5 0x76e17b84911076) (w 0x6e61bb83250371 0x1ebc3ea8af90bde 0x90c0d541e584fe 0x15042de82030e6a)) (q (w 0xc3a0d5c2f70922 0x7940d58a6d0372 0x6343ff80f701f6 0x15fc3d787d5019e) (w 0x29720dcc2f704fe 0x17cc4e381df01c2 0x69415740e184fe 0x5fc0c7874100fa)))) (q (q (q (w 0x76e2f981da80fb 0x111442983bd12a1 0x21c434181db0fa2 0x9fc3d787d515f2) (w 0x77e171808305ee 0xc40b1844d081d 0x60c47d89b70932 0x20c1a381f1088a)) (q (w 0x77c07087d08063 0x223c17182dd0062 0xffc0dc875300fa 0x11642bf87af07e2) (w 0x52a018c45108a6 0x1f842e78247034a 0xc62bf87a70062 0x1f60c6807d0ea5))) (q (q (w 0x38652d824d0e81 0x1f540a5c7db14d9 0x26a41d641638f5e 0x60e36b86ef0e6a) (w 0x296c3a0808703d1 0x13143e883bf03de 0x3c24886d70306 0x7b4059804a8373)) (q (w 0x26ac2f8810703bf 0x4d42d38ab50076 0x42c0dc862b05c6 0x58c1d086c90a66) (w 0xbe409281a50932 0xa6c3ea83ff05de 0x37406780150fc2 0xc4228857f00fa))))) (q (q (q (w 0x14ec41d41e5801e 0x97c137856b077e 0x6e42998687062a 0x4940d284990d92) (w 0x1f8424883a100fa 0x180432f800f002a 0x1ebc3ea814b05c6 0xc42bf81e505ba)) (q (w 0x97c13280e08373 0x14cc08540e18932 0xc841ae86a710ea 0x41c18d80b307f2) (w 0x4d402b803b003a 0x1a0444088450472 0x38449d81770cfe 0x1f541ff81a50932))) (w 0x187c00780cf00fa 0x1f5422c845114da 0xee06e829b0f5e 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8322211925),(1,25994340335139282386731012),(3,138555175993397),(4,7674683292164526555269),(5,14631420108),(7,163),(8,9372022476213056839720),(9,77077212075463598836686900),(10,9408979006507378294941),(11,12281348129),(12,77077212084470798561214609),(13,2535563673064448460006931931799569),(14,102770058244427991996243973),(15,14227914836),(16,10920940892388331790341),(17,7261984144513478249273217291558953),(19,8412152194057900466201),(20,38387896246749454301323311),(21,15101255893),(22,80273342496821),(23,2040039),(24,42041196535420378065382008827217879080),(25,7674624745370176069774),(26,5839167541),(29,23112760225372765018354471627082094803527919853608),(30,1751958533391704108),(31,589437682971393781237757212902465940373508),(32,1013430876934627488),(33,9335065932723656384674),(34,1135023664799686749),(35,1139534415682797773),(36,136901613223976),(37,9798992004),(38,112710479126663),(39,118207768854673),(40,1531277205459083332),(41,7969961814928018055304),(42,127001042673703),(48,968361891083747463),(50,767554863178799545422083964932),(51,64987105338097116107686033),(52,9335020875832769061009),(54,257522056684620191652699734036),(56,9799016488),(57,14430101657),(59,84121834528808),(60,123708816695429),(61,9195003944),(62,76473708644046093295091745),(64,1724948479425716256),(65,10268778536),(66,983027757818548724374880436228),(67,7674624743720103247912),(70,8117504253867792375965),(71,1117016414928183348),(73,1531277205459083284),(75,1216014784571498502),(77,4665424676533369262663500282511401),(79,631425591512791666821495521437),(80,968374534258720808),(84,144296839109091881226960008858410225410052),(85,100615851245715),(86,108202698242201285713911815),(88,1040432680737505320),(90,1117016417478754461),(91,972878685320454279),(92,12544200348019135275027),(93,138552828133500),(94,9298127371192272715900),(95,8377402720568368475406257415856166),(96,1148513574035144861),(99,16912449632),(100,7140250064340820585500926894383129),(101,38387195256937462955843609),(104,17614360242809067532637432951517421589),(105,8412710711890688999622),(106,31435871780660140451487751),(107,15717068780756244143063044),(109,84122639949876),(110,9335020875832768135192),(111,86321663205428),(112,9150566931593655869480),(113,86321931657268),(114,31133566480215799031472148),(115,84122639835188),(116,136903559970902),(117,117108257234996),(118,86321663090740),(119,117108525670452),(120,14362001461),(121,4685909891720541372436),(128,127008023126193),(129,16912449588),(130,15101288605),(133,8707854109071897763973),(135,10268893316),(138,16644014167),(142,972891877848703045),(143,14942785995908504469570),(145,123709353992340),(147,77075441197039722376364072),(148,31433842382079911780335633),(150,16711123028),(151,479174070493839378320782106385083955093524),(152,140203639136446),(155,419245490406791950403391823703690264518660),(157,968387731620339857),(162,5030572426814613989120104733909033),(163,12986944728738264948768),(164,17114603673),(165,262472608211103519599787155502),(168,9408825854981244616849),(169,8191345273908451582099),(170,12986944724889436946449),(172,3837107434709196111889),(173,990879889489027124),(174,8301958157414907936913),(175,1878068120661958733),(177,74956979903338808309358638),(178,8117288054693976645684),(179,17114603703),(180,136354543165644),(181,3579091736499086163988),(182,33551455035463848864268334),(183,17114652870),(184,552184128711380047282132197521),(185,1148557008301654231),(186,138554371768461),(188,136901614051368),(189,1148544910922014760),(190,16980295766),(192,11879686184),(193,130568674459805665699946528),(194,6494033127949890265128),(205,122406949352292283289100309),(209,138555176984700),(210,139102919516317),(211,4686035998007800537143),(212,12987070831176964505625),(213,38386973796929386639122464),(215,95118829191208),(218,67102135271651103778979985),(219,833265996822650921),(220,42041196473507357575730665415059554344),(221,15369609380),(222,224858517356590),(223,136901614297128),(224,11879456808),(225,126034501659974902867107860),(226,90718635196456),(227,29319845686869884097708052),(228,828757449729155124),(229,4787193422950786347113301072584745),(230,16710893621),(233,1531292598890307652),(235,2039860),(237,95042366062772370823219369013301052436989169463787552),(239,824250549888417811),(240,97318524297256),(241,279245718563242001),(242,42041196473507357575730665415730700328),(243,101717106917416),(245,15237560097920403300371),(246,100616522227752),(249,10330568516987066195975),(250,279245718563225617),(251,819750800901324841),(252,1035923583015108649),(253,8486475169635620995239),(254,1116994424627699753),(255,140202833731774),(256,38387453493361539474243616),(257,4685968442362444513312),(259,1013431426018943109),(260,15237402456538739040278),(262,15975348768584748933125),(263,9150553435095673544744),(264,101716033871912),(265,1002816060207582233216747094020),(266,102266460979345),(267,391859900516638745),(268,981903479780999301),(269,69520023849405603923410984),(270,972894631258955816),(271,828759099466383400),(272,1819512527802261548),(273,262470492148165809932799000625),(274,38085074311363111413989420),(275,16711123044),(276,2287643989510319243286),(277,102266460979240),(278,9445746394416664912029),(279,1139534415682830551),(280,4575283464424686755886),(281,262475026394806660183716544552),(282,567611759361745005446402918074190282473516),(283,11437445230550092996630),(284,3449113),(285,2576175536713327825010979210862617),(286,51513264173823492832552645276297535510),(287,1153061706769203362),(288,117658214178902),(290,8194885793540530644027615652159513),(295,8301741978034784763944),(296,124825649438156246720233486),(298,1002834193910409017964586123268),(299,1035932928863944745),(301,122060220702870),(302,1860056471401119795),(305,101166076821556),(307,1139547059999326365),(308,720662261908209716),(309,9297843628468399939605),(312,1117022465329651876),(313,999917328065044566),(314,1744948),(315,74961370777921387094024341),(316,614083548195143309218762883125),(318,123709823836320),(320,56497869158019043824793587025449263124),(321,8043717251181252247592),(322,1876020),(323,119860794851473),(324,12416491572),(325,59243416400315122732539956),(326,534855083523314630902953484420),(327,101717107744820),(328,534855083523314630902953484438),(329,7951590967784583843016944327966766),(330,1015860),(331,8781713142959498870824),(332,140200014716980),(335,140202833797277),(337,118208037281844),(339,77076695575638384162513032),(340,8322187316),(341,77380661294731738014490807),(342,7969822190145161437236),(344,614083245963688405561469206581),(345,53171695959888906963222652252062130217),(348,4686022494354065981472),(349,136349710737540),(350,1139547060267827353),(351,122060220342407),(352,828757448319205416),(353,828762946817548328),(355,104465886920851),(356,9298113876332685008950),(357,12987079838376689000465),(358,15503581224),(360,1117010915356762244),(361,9150557956290641444996),(362,38387195256953955764576297),(363,828750302635262087),(376,140204712845469),(381,4685968444562810036279),(382,1153041365200142509),(385,1860056471401062422),(391,1842008532686258180),(397,32039670540121858879045636),(403,29319919527919614859599897),(410,1026937276964839556),(415,1468229558850871302),(416,1648386740299874350),(422,127008023109777),(423,127008492937351),(435,13245230645675735433224),(443,2072676),(448,222108462727197),(449,31133566403654604560670725),(453,881516070503235683983752314957),(454,118761014739080),(455,11806488217656794357777),(458,8744783630414852522182),(459,10330613552982870097937),(470,886471457437845056170932953120),(472,9298280511169976664088),(477,8781663611061588770958),(484,1071978770998018193),(503,1265563178176782358),(516,33249260523574189116170278),(525,120956816400531),(526,28412966877236173258014740),(543,1711436585126060123),(544,1711436585126035507),(546,1040450275608494216),(549,139104865665236),(554,1010196854899879905402200621122),(561,2535563671855448907461402672087084),(574,26297272838396777641328665),(576,8191210155471317213326),(581,119688342092277903713206338),(588,16644784337),(591,31133566403653505653219348),(595,11806353090425982754833),(613,257522056684467054420552785925),(615,8302034753246813429788),(616,1153045214363517085),(618,17114652897),(623,1000352270494106862064731783193),(625,38388006895683750760792096),(630,1010197459362780702218998349890),(640,1261030437329993745),(641,589389830844650403275100561430997838856217),(654,84628386433217748785111057),(656,1144045712428294318),(661,15503843494),(663,1441221702901375008),(666,1441182120482775072),(674,14647106643980540108804),(675,140202229817479),(678,10330415394599735599109),(679,9445868003702574022853),(681,17114652879),(683,123709488226454),(697,32038674262801896899411984),(713,1157562006184059030),(719,16644276277),(720,107),(722,136349710696585),(723,10330559516384881221654),(729,968378385771577497),(735,16913465397),(741,1153045214162182304),(744,16980574422),(753,9445746396616225120463),(755,9445872500154771898583),(756,1787965337157812228),(757,1873515038850056200),(758,13023815693936053395461),(759,1823994134176776196),(761,314470321470415540720478142508),(763,140203706269879),(764,27808430166941764950343700),(765,1751958533056086060),(767,3547445),(768,1769972931565568044),(769,140203706245310),(772,314474552821487180410968883246),(773,3318031),(774,3350799),(775,3547409),(777,1396163716931960851),(778,215421516141055859897210675204),(782,2072660),(787,10367538570177045381128),(788,3514649),(789,3547417),(790,999920078253678749),(793,136903425753172),(802,8302034751047588905117),(803,3449129),(804,3481897),(806,3547433),(808,14942340130748496445506),(809,1783483730447679532),(811,1819512527466643500),(816,14942245541958624911366),(818,10330424401798990340103),(822,1860056471401062438),(824,3137847),(827,3547447),(833,122408425186410819356295234),(835,3547457),(838,3252551),(841,3252585),(845,14610298737421724516418),(848,108210667240147478122979360),(849,2150175607069896720337864199553028),(851,981902929958592674),(859,1013430327178879126),(861,127008693756039),(865,16912711733),(867,122060287959187),(868,136354073264332),(869,38386973864499874327928857),(873,3514721),(880,7969714102104837243013),(885,3481959),(895,4686035996358532849689),(903,3468402264857574031380),(905,2576128491667288936085707345477676),(908,3579051193653321211926),(915,140202162454711),(917,14647012062339038109700),(926,13208364209366676987945),(933,29319919527919614859722784),(973,12987070831176427241489),(982,4685909893919564873760),(984,136349240836228),(986,1396149973036507155),(1005,224857241853998),(1012,1720444885033271358),(1014,1878069770868924493),(1017,3416421),(1019,3383639),(1020,3383607),(1022,18740379584583234373206036),(1023,25691961310803128658108438),(1024,3416445),(1029,12986944723789791100945),(1036,3383679),(1046,14563409944),(1047,1720444885033271343),(1048,1720444885033402430),(1050,311992929939422362203222278210),(1051,29319919527919614859411478),(1053,38387453493361538668937248),(1054,101715093651496),(1057,140200082071702),(1058,3416405),(1064,1445708812874547232),(1065,127008090284182),(1066,29319919473846178935898120),(1077,11363577185613537116185),(1080,262470492037476332793191841836),(1081,2072628),(1082,968383332164452484),(1084,136903627292807),(1086,140202229817497),(1088,3416373),(1095,14563876950),(1102,12987079838376621940768),(1104,118761014304901),(1107,1819512527466668073),(1108,314466089898014508338383159316),(1116,1396185707164614694),(1120,3449175),(1123,141303955308668),(1126,255044968012293734397450125334),(1127,1441221703438303264),(1130,38387896215219308503482400),(1138,10330415389651463372805),(1139,1396185707164639270),(1142,309514329408786528776199782420),(1145,1531274456545517588),(1148,120411020517526),(1150,86321730322579),(1153,140202498285725),(1154,11363577184513824161817),(1160,1265558230038773780),(1163,140203706269883),(1165,3579082725449997352992),(1168,7969822190145430036613),(1176,140754199969945),(1180,140202229817551),(1181,1441205211233648665),(1186,13208765030283403345958),(1204,122060287959175),(1205,13023973324872827199510),(1206,12987070831176964505632),(1210,8412688191693260423366),(1211,1720444884831576111),(1215,14094708658021262041135),(1220,1396146124343336982),(1222,252559716987521837668862312452),(1223,10330559504839539302405),(1224,10330559509787811454981),(1225,2251607453362558651177463149805572),(1230,17114652887),(1232,140203236507838),(1235,257506036793989633953746812936),(1237,118210252169382),(1240,9150521906049991196817),(1241,115465033918169381509677135),(1242,16644276349),(1243,8412688191692588884104),(1245,936844940499099788),(1246,17181958319),(1251,1396172513025081391),(1253,12544240884268098854917),(1266,4612122917624860639254),(1268,12617964804669589348377),(1279,1013430876934693021),(1282,118761685901462),(1283,1441205211233591313),(1286,1720444884832075831),(1289,7969822190145161552008),(1293,15101255815),(1297,8302034751047790600349),(1299,67),(1325,136348636086288),(1334,123314344747336099095494722),(1339,999917878961954963),(1340,11363649242107862130708),(1341,119687567288493311217205314),(1353,10773132750418941878293),(1354,1603338648727339053),(1357,968388282382753937),(1362,107598235323386772274356229),(1364,56494056015493839418056447216622551044),(1365,14020088513050138288205),(1370,1819524075560099884),(1376,17614238560735380151424580822902341649),(1381,1153061707440685213),(1388,14905446623357811671084),(1398,855785096552431751),(1411,10330320810210796642311),(1414,105015642783906),(1425,136351724003460),(1429,1116978479696093205)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749552 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x80c059c1a501c1 0xee01d84910a82 0x1f8403e81e50372 0x3c2bf8031002a) (w 0x1bdc0ed85168063 0x116422987db10e2 0xb8c13f87af0faa 0x2cc18a410785ba)) (q (w 0x145c4e387f90cfa 0x41c0d586510dea 0xbc413f87e105ee 0x1f5422c84530f4e) (w 0x2ce018807d0f5e 0x80c1df82e30ae5 0x52c248853d1076 0xa0c3a0410785ba))) (q (q (w 0x26aa0a5c49914b6 0x18ac2d3800303be 0x215436b805900ba 0x42c0a583bf098a) (w 0xe8424886c90a66 0xbbc0d2849902c6 0x114403e87af07fe 0x33c00a87e10536)) (q (w 0x37600780b301ba 0x41c28b87db0ded 0x1f43d787d501ba 0x2cc00a87e10062) (w 0xbe401d4031801e 0x2cc00a87e10062 0x239200ac00f00fa 0x22044228629003a)))) (q (q (q (w 0x29b43378675061e 0x3dc07d81ab138e 0x9fc17b87ff020e 0x18742bf8014803b) (w 0x1d9422e861c802b 0x16fc00ac57f002a 0x240c0c082fc8063 0x231c3f18939047e)) (q (w 0x11442c18045084e 0x148414b403b801e 0xc0458683d30a6e 0x23e415a800b060e) (w 0x6fc0928415140a 0x1f60078427005e 0x16d403e801d0591 0x6342c187bf0076))) (q (q (w 0xbc3e987d90f66 0x20c0298044803b 0x741d887550b06 0x5401882e7084e) (w 0x761558598802b 0x1f7a018c08d0395 0x12a01dc2e70b12 0x1340858161029a)) (q (w 0x64c36485330112 0x2b02046c3e1034a 0xb74171885505f2 0x33c0c6806303ea) (w 0x3761a6808c8167 0x1f5406e80b30e81 0x1f4417887e10f5e 0x374280874081ef))))) (q (q (q (q (w 0x3dc15986810472 0x1ebc3ea82f10fc2 0x1d94067845908a6 0xec3de87d108ba) (w 0x114400a82e70fbe 0x1d0409d808c81bb 0x1f8406580b30f4e 0x2ce3ea87af05e2)) (q (w 0xc619680310375 0x116422880b306ed 0x37422e876508a6 0xb9c3ef803b0f7a) (w 0x25412840b3802a 0x21c455a805b026e 0x4d428085f3114e 0x183416e82e30a9a))) (q (q (w 0x1a0453688810472 0x1244341867d0cfe 0xbc43f080b30566 0x1f7c3d787d5002a) (w 0x1164229818d05ce 0x1ef422e8765019e 0x1f7a04ac0dd0076 0x12a059c2e70c3a)) (q (w 0x214a065c0610dc2 0x1d4c06ec4290226 0x12a07bc7d1012a 0x18437082790156) (w 0x30c44781910226 0x1d9404a875307fe 0x16ca030c0b308ba 0x80c20482ef039e)))) (q (q (q (w 0x114c17185f2820f 0xafc025410b88b2 0x42c08384870836 0x1d040c7826d05ba) (w 0x1f3407287a700d2 0x2c37085330062 0x64408980730932 0x223c17887e1034a)) (q (w 0x5422883ff00c2 0x1d4c17387df0f5e 0x2cc22e8765012a 0xb14148403181ee) (w 0x15fc3e940618856 0x1a6018802f05ce 0x1860c8811900c1 0x7542ff818310e1))) (q (q (w 0x132c4d38409026e 0x1ce2f985150362 0x1a0c0e1872d0b79 0x98445382310622) (w 0xb8c16e85f300e6 0xc2039c515031a 0x1b204ac2e7025a 0x14540d8849f0af6)) (q (w 0x15c0e185ea80db 0xc841cf83630a46 0x12ac005808900da 0x1d0c1f0801d1272) (w 0x68c3d488c70fc6 0x3940c6807302b2 0x1ecc3ec826b0eaa 0x89c0d885150afe)))))) (q (q (q (q (q (w 0x1b622c845308a2 0x18616a80610f51 0x1f3c030887d0fc5 0x1b4215857f0b02) (w 0x1842bf804480c3 0xc4034809507e2 0x26aa00ac01505ce 0x7e40258a7702e2)) (q (w 0x224450804d1376 0xf8409d81930016 0xbc09288f9001e 0x11600a81cc8063) (w 0x1f1a026c02b0f79 0x114228801513fe 0x11400a87c70842 0x1a6044800a80c3))) (q (q (w 0x11400a84210f8d 0x179c2f1800a80db 0x132023c5dd008e 0x1b402387df08ca) (w 0x1f1c03084a30eca 0x562288045002a 0x2aa2022c07b0309 0x11e36785ed108a)) (q (w 0x131c012837f0635 0x1b5c43583f707f6 0x188c3158881108a 0x214449d4025819e) (w 0x194c34d80e10782 0x9409a805d0e56 0x69407d84910296 0x1ffc16e88a905c6)))) (q (q (q (w 0x1f5400a82f70f5a 0x1f7c067818d0f5e 0x88c26f404d85ce 0x2274165837f0d06) (w 0xb741fd84c1098e 0x211434286d705c6 0x63431186290c56 0x1a0c26f4061819e)) (q (w 0xf04051868705c6 0x2e426084c70d6a 0x16402e8003008e 0x52c03085a7026a) (w 0x1f5400a83ff034a 0x1f7c067818d0f5e 0xbc43f0804d05ce 0xec3de82e70fbe))) (q (q (w 0x1f1c3a982e50eca 0x21144798a788007 0x99c04640479102 0x24140d68270809b) (w 0x220442283f70af6 0x1e9a02ec0cf002a 0x1d04395804d0276 0x26442d383970ca6)) (q (w 0x1f5433f86230a5e 0xb8c17887e10f5e 0x63417387df05ba 0x14b402e404d819e) (w 0x33c02680470f9a 0x1d9400a82e70fbe 0x1d4c01d87bd05ca 0x1b22001c0030f8e))))) (q (q (q (q (w 0xee21085570d6e 0x2c32023c00f0d4d 0x3c060404d801e 0x1b600781b480bb) (w 0x19a039c00f0429 0x3c11f4067801e 0x6600780188113 0x21d2021c00f0085)) (q (w 0x3c153408d801e 0x2ce0078126812b 0x54205cc00f0455 0x414005400f801e) (w 0x8bc02180d28183 0xac1ee85870946 0x16fc00180438842 0xffc24382728007))) (q (q (w 0xc214887c819f 0x4e405587b081a7 0xe34169406f80de 0xac437080d9011a) (w 0x10a42cf81910226 0xc041820f0006 0x248404640d98b3e 0xf840ce8a1306c2)) (q (w 0x19f41c7874100fe 0x7640fe88b90ff2 0x10a42cf829b04fe 0x9dc09f40e18006) (w 0x644370828d00de 0xc08c84290b3e 0x3643f080e10f4e 0x1be06987d10f8e)))) (q (q (q (w 0x44c25186450075 0x167c037819f084a 0xe00180dd0006 0x9542f481eb0d55) (w 0x9ec036403b944e 0x34e17387a880df 0xb402380570431 0x25a43638411026a)) (q (w 0x121c24888f9004a 0x1ff445480f501f6 0x1f8c3ec826b05ee 0x15fc0c684270f7e) (w 0x1f4069402585ce 0x1c2bf8583004a 0x1841cb40578afe 0xb943b380310e86))) (q (q (w 0x1ecc3df87e304d6 0x34c2d08057084e 0xb9c2c1857f004a 0xc2bf8015000e) (w 0x15fc1738754802b 0x11200ac003002a 0x7ec0db802d0302 0x151c4de801d0d8e)) (q (w 0x16640178089096a 0xc00a84270ba6 0x5e402986c2802b 0x762bf842b0106) (w 0x21e42c98257056d 0xbc08c82c51262 0x19c19980bc804b 0x1fc1f08a9b06c6))))))) (q (q (q (q (q (q (w 0xb943e787430ece 0x1bac33e8023071e 0x1fe444087f30c92 0x764473866f0ce6) (w 0xbc17387d30fc6 0x34c00e857f0856 0x1c2bf801d004a 0x54215887d0afe)) (q (w 0x62c58340038006 0xb9c08a87c2800f 0x7044d840158006 0x29ec0a3401d87c2) (w 0x9605585a48047 0x484421811b0095 0x160c00a402d9086 0xe00180f0805f))) (q (q (w 0xb9c00a802f0c65 0x5401a8002802b 0x562e5800a8007 0xd72017c3d5050d) (w 0x26402540318a9e 0x11622f8454806b 0x10b409180410181 0x75a020c19508ee)) (q (w 0xc43940538006 0x1863fc80be80af 0xa9415081d115b1 0x1f6001827480cf) (w 0x226001883d0ea5 0x1de02580770435 0x204cc0030509 0x64c04a40ab834e)))) (q (q (q (w 0xb841758244812b 0x1a1c31586650426 0x2f60c686d70bda 0x12a05fc00101d1) (w 0x15b2035c06b00ea 0x96412983bb0992 0x1aec1a2852b03ee 0x72203ac54b0796)) (q (w 0xc13140c18006 0x366001826881a7 0x36a070c00301dd 0xc07340db8006) (w 0x39e001828881cb 0xa62074c0030529 0xc15140ef8006 0x3de00182a881e3))) (q (q (w 0xab2013c003004d 0xc06b41058006 0x41e001861481af 0xa2a047c003011d) (w 0xc081410b8006 0x37e00180de8207 0x38a08ac003051d 0xc07540e38006)) (q (w 0x4e001801281d7 0x592076c00301d9 0xc02441218006 0x48e001883c8093) (w 0x56a093c0030389 0xc00b412d8006 0x4d600181e6802f 0x2ca09bc003035d))))) (q (q (q (q (w 0xc16040b38006 0x4ee0018a928273 0x1f1a001c0030141 0x76403040a180a6) (w 0x12c06d814080c3 0x2de05b8105021e 0x12a082c0570fbd 0x2d4565414181da)) (q (w 0x5462eb82ef03fe 0x560ca84d10029 0x112a0acc2e110e1 0x5205dc0bb017e) (w 0xa042634015845a 0x2fe31086ab0d9a 0x56e03186270a01 0x1f820b1c0e31369))) (q (q (w 0xcc401b416581de 0x65c0878091024e 0x2dc0a181390322 0x3ac2188083043a) (w 0x24603e87bc806f 0x44c07880e30195 0x2344db40cb8852 0x20c0a180db01ca)) (q (w 0x25a072c0990852 0x16605380a500b2 0x1dc10f81010889 0x45c08682d1024e) (w 0x10a4091808301ca 0x51406d8034812f 0x1fc02783e1015e 0xe3c12f8741032e)))) (q (q (q (w 0x10a43d382f7062a 0x33c12e40358226 0x1fe403088b9066e 0x1f440ec80350cfa) (w 0x1f1c3d382f701ba 0xd61f88753012e 0x5fc0c380cb0ec9 0x145406e87d0809f)) (q (w 0x1f341f88097006a 0x2643e38753009e 0x28c09940358122 0x19f431084c5062a) (w 0x63417b830312d6 0x28e22d80e8809f 0x25fc54a80d11319 0x1fcc40c866d062a))) (q (q (w 0x31407d86870cee 0x1b5c36786cd0bda 0x22a402785710b46 0x63417b88d50982) (w 0x195c2f6803a814b 0x136401481a90ca6 0xd3c1ae87d1077a 0x1f541f88371066a)) (q (w 0x63417082eb0b36 0xe604c80390f9a 0x5d42b380110add 0xd541a1808d0216) (w 0x106412d8413068e 0x4604c807101ce 0x283424c853b0061 0x23402588190072)))))) (q (q (q (q (q (w 0x1f5406180ed017e 0x1f7c2cd80f1031a 0x99415c40318132 0x153c1be853b10e2) (w 0xe424c835d066a 0x289c1f8808d0096 0x166c17b87ad0faa 0x1e9c0c682e105d6)) (q (w 0x4201cc0990fbe 0x8d2008c0f10b6a 0x6a448d86cf04ca 0x92c114403b831a) (w 0xf0411188710572 0x34c00880f50076 0xb840188039024e 0x17843ef859b05d6))) (q (q (w 0x1c417b818d0f5a 0x1d040528491090e 0x16d405180f1003a 0x289c3d387d50f9a) (w 0x4602b80990f8e 0x19b418a897f1325 0x3ec34386771032 0x1b5c36685ed018a)) (q (w 0x130410088a9009e 0x145a018c18d05ee 0x88c34982b90be6 0xb8401d83c10916) (w 0x6343d6859b05d6 0x3a4018849105ee 0x28c078801d0e82 0x1f343ea8a270022)))) (q (q (q (w 0x4604c87a70f8e 0x21c42f785ed1015 0x11740c682df0702 0x3ec19187188063) (w 0xba416f803110e2 0x8e436980c88063 0x19fc3408685108a 0xc432e826e8073)) (q (w 0xe418a897f0bf6 0x20643da82df05d2 0x1b2c24880bf0ff2 0x443b28b2b08ba) (w 0x4ac013818d0f5a 0x1f343e382f7006a 0x289c04887a70faa 0x30402640118132))) (q (q (w 0x49407882b50096 0x50a001c003026a 0x38c47e888f0b4a 0xc63a98119022a) (w 0xd63b282ed01d1 0xc01a40318062 0x443e38031004e 0x502001c7c30132)) (q (w 0x14c001401181be 0xc604c87cc8007 0xd63a98089006d 0xde09a81ed15d9) (w 0xe6001800101ed 0x4f201dc081105d 0x4540c88111004a 0x58c17687a70eca))))) (q (q (q (q (w 0xc3de87530156 0x138c0cd8ab4804b 0x116c17580f3106e 0x1f543de818d07ca) (w 0xe403e80250f5e 0x2840298003091e 0x25d41a182068007 0x3c4511827d0096)) (q (w 0x286c1ee8421032a 0x14c3e640258132 0x38402040398132 0x9625180248083) (w 0xc25d8043018d 0xc25d80c702fa 0xac01289b48087 0xbac11e40258006))) (q (q (w 0xae39a86770c56 0x9602980250085 0x52025c5251555 0x1f0c2ef843307ba) (w 0x10c1208003004a 0x20b405b4015804a 0xc25d81990ea6 0x26d2012c7530246)) (q (w 0x20c2021c0030082 0x206410482a500aa 0x10c3ef404f8ff2 0x10e00a83ff0ba2) (w 0x82415284ff1061 0x182202ac7f91032 0x15435586d90716 0x3fc01c84d90052)))) (q (q (q (w 0x1bfc1f2859b05ee 0x5d41274029802a 0xf8c0e082110ad6 0x62419b87410a1e) (w 0x25dc12588cf08fa 0x26d4418853b02da 0x19f437f8493092a 0x1f44027871b0096)) (q (w 0xbdc3ea87af0052 0x1ef409a87a701fe 0x17443ef859b0086 0xc00a83ff004a) (w 0xcfa02bc0990072 0xa940ac89e903ba 0x1cd439786771182 0x12c34d868d00ae))) (q (q (w 0x1f44027871b05d6 0x1bfc24a84930052 0x1f5402187bd07ca 0x166c17b80ff0f5e) (w 0xffc2e887df0072 0x9409a87a7002a 0x13ec27c847c80af 0x1c4c33b82368103)) (q (w 0x20450682fb0e6a 0x15438d82eb0096 0x166c17b80ff09b2 0x5437f83e50072) (w 0x1c6c02582328103 0x124c04087d1009e 0x10c3de86ff092a 0x17443ef859b00ae)))))))) (q (q (q (q (q (q (q (w 0x4d43d380ff05ee 0x9400a83ff0072 0xa2021c7af0faa 0x19c44c440298102) (w 0x11b4096405792ee 0x6541ee814b1362 0x233c0c487410382 0x26d4001860900ae)) (q (w 0x1c6c025867d0dfe 0x1ebc01487d1009e 0x1ef407f82f70faa 0x94074859b00fa) (w 0x2c8a012c039002a 0x4406982b5024e 0xb0c0084029806e 0x4dc06080d31646))) (q (q (w 0x943d38029009a 0x9602180e9136a 0xa61ff82bd0005 0xaec09f812d0b49) (w 0x664267816900f2 0xde1ee876501c6 0x12c17582e10be5 0x100402a40438b36)) (q (w 0x1454021871b00c2 0x133c05a80750fa2 0x16ec50684870926 0x40c2cd87af0072) (w 0x1ef43a982f70052 0x5401287a700fa 0x10e00183dd0eca 0xfdc192810700c9)))) (q (q (q (w 0xbac01b845107ea 0x1cd43968677108a 0xc25d882d0086 0x40c01c87af0faa) (w 0xf943a982f70052 0x943d3807d0f7a 0xa408182ed002a 0x1d4c0478753002a)) (q (w 0x5740a940298006 0x2d44d880df029a 0x5843168068806f 0x2d401b8073029e) (w 0x1d04243853b0792 0x78c37f8337141a 0x1ef411d83dd0056 0x166c4da81950082))) (q (q (w 0xc17b85d10fbe 0x3fc3ea802507fe 0xae00a80290f4e 0x57c3f489b309d9) (w 0x19fc18787f71032 0x33406280fd0cfa 0x9b40fa81e3062a 0xde000859b07ca)) (q (w 0x194c4c881f30109 0x1cbc170862b1182 0x401d87e90e6a 0x2c8c03789b08077) (w 0x2c8a020c121025a 0x13403684810012 0x10405a809d0066 0xdc3a0803b090e))))) (q (q (q (q (w 0x65400b87af0faa 0xc1ee8001136a 0x261f781328007 0x17bc19289111321) (w 0xf9407e80f90cc2 0x107402d86608067 0x7cc33040098012 0x118c0af85f90c46)) (q (w 0xcc00484950e26 0xf9417c82f3156a 0x54000859b05d6 0x417580030072) (w 0xac00b807d0f7a 0x943ea87af0052 0x222001c053002a 0xc14940098092))) (q (q (w 0x21c0f0805c802b 0x1d4c03e8096804b 0x2b400a40298f86 0xb8432b860104aa) (w 0x136442289cb108a 0x1b3c1d680148057 0x1364350802b0c02 0x560c682e108b6)) (q (w 0x11c093808b0215 0x74c190835d011a 0xef41df8835087a 0x1fb436984c10352) (w 0x63437386ed108a 0xae001807108b6 0xd7200ac2eb0029 0xbac19080d1128a)))) (q (q (q (w 0xeb41de883503a6 0x4bc17084c10352 0x21143f682390da6 0x5433f86810d0a) (w 0xc22d818d09b2 0x74c270843e802b 0x1fb44008845106a 0xbd425340338006)) (q (w 0x6a41df8032806f 0x18ac36b80338982 0x272c12a872b000e 0x194c32b845b108a) (w 0xbac0c682e1006e 0x84c39580068073 0x194c01c8623131e 0xbac17080370cae))) (q (q (w 0x1b4c0194007831a 0x54003867f0d0a 0x7403887410056 0x1f0c3ea8a2701e2) (w 0x1f43de845b031a 0xc408280290f4e 0x5601289b0800f 0x1f84003829f0f8d)) (q (w 0x4144da80030f86 0x4240938076800f 0x64416b813d0576 0x1d4c041800901c6) (w 0x7627a8105136a 0x9624683bf1199 0x4ec02c838909dd 0x1b3c0e3860f0fe6)))))) (q (q (q (q (q (w 0x14943cd83c10dae 0x21c4022860b0c6e 0xc440de8221007a 0x6c17a818d05d6) (w 0x3fc17089e509b2 0x116c193848d031a 0xbc00a402987ca 0x296c0c9800f0026)) (q (w 0x30c24380290e82 0x63422d88ed064e 0x3fc3f087d5144e 0x1ef410b876507ca) (w 0x4143d3800700fa 0x56001801d0062 0xc04c809f0fc1 0x543e384a9032a))) (q (q (w 0x1f43de82170eca 0x743f081050b52 0x1e00180070f4e 0x1f0a008c01101a5) (w 0x1c3f081350e4e 0xc0b240158006 0xb200ec0070ea6 0xc00387e1026a)) (q (w 0x171c2af821e8053 0x1f8418581350bee 0x3d438784870006 0x4ac595807b1086) (w 0x443b2800108ca 0x4d40148005024e 0x1c3f0807d0f7a 0x16001801d002a)))) (q (q (q (w 0x1f0c002899d0fa1 0x26d2003c0030fc2 0x2404180b10166 0x7c1ff80bb0ea6) (w 0x143e88007006a 0x1b32004c0030fc2 0x6a008c6d7007e 0x3c098874105de)) (q (w 0x14dc1ca83450016 0x444b683bd0ad6 0x12ec095843b0faa 0x33406182170eca) (w 0xffc05d88ed018a 0x7c0c683e501fe 0x2643f087d10a92 0x245c02e80b90006))) (q (q (w 0x1d943f08549059a 0x116c1938487042e 0x7c1ff80bb07ca 0x1e9c003800900fa) (w 0xc00287d1144e 0x1426a87d0800f 0xc00387c70fc2 0x1f840bd87d0800f)) (q (w 0xc0028007026a 0x1ac04a400580a6 0x9b4094400787c2 0x5544384009800a) (w 0xb843cd803705d6 0x1a1407f818d13ca 0x3e31586d70c52 0x4603e80530f79))))) (q (q (q (q (w 0x147200ac5350009 0x2640028027001e 0x26401387c6801f 0xc3f0401b800a) (w 0x7443e8752803b 0x6c3e18753111e 0x1cf43f686e68037 0x2794012834110e2)) (q (w 0xc00280110002 0x15141928382803f 0x6f43298703003e 0x63c175801505c2) (w 0x7e00880050002 0x9603f83e10129 0x184c0498aa501ad 0x19fc3fc88450fe6))) (q (q (w 0x76406a801f0cfa 0x4400283e509b2 0x3641cd812c803f 0x1b5c1068106804f) (w 0xf940a3816b106e 0x44002800108b6 0x154c08f800a8053 0xae17782210c06)) (q (w 0x19c04980210a89 0x29ec3fc88450c8e 0x19f433f86810ca2 0xac48d83150782) (w 0x15240148489091a 0x63c175801f0fa2 0x55c012874104da 0x116c3d787cd0faa)))) (q (q (q (w 0x4400287530002 0x4400089b50132 0x743d387c70036 0x6cc02f8204803f) (w 0x1b5c2a2829d0c9a 0x17342438147106e 0x5417082ef0ca6 0x15243d787d5140e)) (q (w 0x1d040c782eb04da 0x422d83e5004a 0x26400880050f9a 0x151401582a0802b) (w 0x12242468a7b0882 0x1440a384e1064a 0x211440087ed0da6 0x19f433f86850ff2))) (q (q (w 0x1d040c782eb002a 0x116c3d787d5004a 0x14543e885490002 0x26400280110f9a) (w 0x43a9801f136a 0x743d387c70036 0x1ac08e40158022 0x1b040a6805113d2)) (q (w 0x140c00c83bd0d6a 0x121c061874112da 0x3c05e843b05c2 0x3fc4da832711da) (w 0x116c00a812b031a 0x6c1ff800107ca 0x1e9c3e387af0faa 0x1f40028011003a))))))) (q (q (q (q (w 0x9241b386a0801f 0x9b450382e1044a 0xc00282eb00c6 0x53408d809a802b) (w 0x1c0c9800d058e 0x82a006c0050616 0x24c4e582e10152 0x19fc34088450c8e)) (q (w 0x1d04031826d002a 0x1ebc3ea87d1001a 0x3bc3a982eb0536 0x43e6845b002e) (w 0x3604c8011000a 0x192c2f486d30045 0x82c07c80fd019a 0x894124800902b6))) (q (q (w 0x18c1368a0705c2 0xc00280110002 0x1c0c980268007 0x51c06286a28013) (w 0x1b4c04989cb03e6 0x1a0434288450472 0x243a080030cfe 0x180c2a9800b06fa)) (q (w 0x1ebc3ea800d0a92 0x3bc3a982eb0536 0x43e6845b002e 0x26400280110616) (w 0x121c19b874a8007 0x116c1f289a102de 0xc2c00185150fa2 0x1f1c00789b5002e)))) (q (q (w 0x7400d80010f9a 0x604c8011000a 0x5cc3b282ed018d 0x421084bb053e) (w 0x4c0034003803a 0x78c3a081a10952 0x3fc10b876502a2 0x1e9c3e181490ea6)) (w 0xc0b38011000a 0x29801d0002 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h32 h44 h58 h59 h64 h79 h100 h116 h120 h122 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u94 := (R u30 Z1500 30)
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2749552 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z996,Z2188,Z3340⟩,⟨(R u100 Z186 100),(R u57 Z1242 57),Z2376,Z3616⟩,⟨Z528,(R u79 Z1591 79),(R Z2615 u59 59),Z3824⟩,⟨(R u32 Z789 32),(R u37 Z1908 37),(R u122 (R u121 Z2974 121) 122),Z4034⟩⟩,⟨⟨(R u1 Z43 1),(R u21 Z1044 21),(R u100 Z2254 100),Z3432⟩,⟨(R Z349 u69 69),(R (R Z1364 u28 28) u59 59),Z2414,Z3670⟩,⟨(R u79 Z555 79),Z1712,(R u101 (R u85 Z2742 85) 101),Z3876⟩,⟨Z818,Z1958,(R u57 Z3117 57),Z4056⟩⟩,⟨⟨(R u1 Z102 1),Z1129,(R u37 Z2284 37),Z3506⟩,⟨(R (R Z455 u89 89) u105 105),Z1428,(R (R Z2458 u44 44) u64 64),Z3724⟩,⟨Z614,(R Z1788 u36 36),Z2826,(R Z3915 u60 60)⟩,⟨Z921,Z2026,Z3247,Z4124⟩⟩,⟨⟨Z155,(R u32 Z1187 32),Z2345,Z3557⟩,⟨Z496,(R u32 (R u30 Z1504 30) 32),Z2553,Z3782⟩,⟨(R Z721 u94 94),(R (R u100 Z1869 100) u116 116),(R u120 Z2895 120),Z3951⟩,⟨Z956,(R u120 (R u100 Z2056 100) 120),(R Z3313 u96 96),(R Z4166 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z1013 u28 28),(R (R Z2195 u44 44) u59 59),Z3359⟩,⟨Z288,Z1256,Z2383,Z3620⟩,⟨(R u79 Z539 79),Z1597,Z2639,Z3835⟩,⟨(R u32 Z794 32),(R u37 Z1912 37),(R u122 (R u121 Z2978 121) 122),Z4040⟩⟩,⟨⟨(R u65 Z62 65),(R u85 Z1068 85),(R u100 Z2258 100),Z3437⟩,⟨Z388,Z1372,(R u79 Z2418 79),Z3696⟩,⟨Z562,(R Z1735 u36 36),(R Z2776 u56 56),Z3880⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1969 37),Z3158,Z4063⟩⟩,⟨⟨(R u65 Z116 65),(R u21 Z1140 21),(R u101 Z2304 101),Z3512⟩,⟨Z472,Z1435,Z2464,Z3756⟩,⟨(R (R Z639 u5 5) u15 15),(R u100 Z1800 100),(R u120 Z2837 120),Z3924⟩,⟨Z926,(R u100 Z2044 100),(R Z3261 u125 125),Z4139⟩⟩,⟨⟨Z172,Z1194,Z2356,Z3569⟩,⟨Z500,(R u32 (R u30 Z1514 30) 32),(R Z2562 u58 58),Z3787⟩,⟨(R u79 Z755 79),(R u37 Z1879 37),(R u120 (R Z2907 u116 116) 120),Z3983⟩,⟨Z968,(R u57 Z2074 57),Z3321,Z968⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1020,(R Z2218 u105 105),Z3403⟩,⟨(R Z297 u69 69),(R u30 Z1305 30),Z2390,Z3644⟩,⟨(R u79 Z544 79),(R u32 (R u30 Z1608 30) 32),(R (R (R Z2644 u113 113) u116 116) u123 123),Z3866⟩,⟨(R u79 Z804 79),(R u101 Z1934 101),(R u122 Z3090 122),Z4044⟩⟩,⟨⟨(R u65 Z68 65),(R u21 Z1080 21),(R u100 Z2264 100),Z3445⟩,⟨Z405,(R Z1388 u89 89),Z2425,Z3712⟩,⟨(R (R Z589 u28 28) u44 44),(R u100 Z1753 100),(R u120 Z2792 120),Z3884⟩,⟨Z898,(R u101 Z1986 101),(R u122 Z3201 122),(R Z4098 u60 60)⟩⟩,⟨⟨(R u65 Z128 65),Z1154,Z2329,Z3519⟩,⟨Z477,(R Z1442 u96 96),Z2484,Z3760⟩,⟨(R u79 Z648 79),Z1817,(R u120 Z2841 120),Z3932⟩,⟨Z941,(R u100 Z2048 100),Z3293,(R Z4151 u60 60)⟩⟩,⟨⟨(R u100 Z177 100),Z1214,Z2365,Z3575⟩,⟨Z506,(R u32 Z1554 32),(R Z2567 u58 58),Z3794⟩,⟨(R u79 Z770 79),(R u101 Z1891 101),(R u57 Z2923 57),Z4000⟩,⟨Z972,Z2117,Z3326,Z972⟩⟩⟩,⟨⟨⟨Z35,(R Z1038 u116 116),(R (R Z2222 u105 105) u123 123),Z3425⟩,⟨(R u79 Z331 79),(R (R Z1335 u89 89) u94 94),(R Z2408 u15 15),Z3663⟩,⟨Z548,(R u37 (R u1 Z1672 1) 37),(R u37 (R u21 Z2710 21) 37),Z3872⟩,⟨(R u79 Z810 79),(R u101 Z1939 101),(R (R Z3103 u116 116) u123 123),Z4049⟩⟩,⟨⟨Z88,(R u85 Z1106 85),(R u100 Z2269 100),Z3491⟩,⟨(R u1 Z421 1),(R (R Z1393 u89 89) u123 123),Z2429,Z3718⟩,⟨Z605,Z1782,Z2804,Z3899⟩,⟨Z903,(R u101 Z1997 101),(R (R Z3233 u59 59) u64 64),Z4117⟩⟩,⟨⟨Z146,(R u85 Z1167 85),Z2340,Z3525⟩,⟨Z486,(R u85 Z1487 85),(R u57 Z2490 57),Z3775⟩,⟨Z706,(R (R u100 Z1865 100) u116 116),(R u120 Z2887 120),Z3942⟩,⟨Z945,Z2052,(R u120 Z3301 120),Z4158⟩⟩,⟨⟨(R u100 Z182 100),(R u120 Z1221 120),Z2369,Z3610⟩,⟨Z516,(R u32 Z1562 32),Z2600,Z3810⟩,⟨(R u79 Z774 79),(R u101 Z1898 101),(R u57 Z2927 57),Z4014⟩,⟨Z985,(R (R Z2141 u44 44) u58 58),Z3333,Z985⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1008,(R (R Z2191 u44 44) u59 59),Z3341⟩,⟨(R u100 Z187 100),(R u57 Z1245 57),Z2378,Z3617⟩,⟨Z532,Z1592,(R Z2616 u59 59),Z3825⟩,⟨Z790,(R u37 Z1909 37),(R u122 (R u121 Z2975 121) 122),Z4036⟩⟩,⟨⟨(R u1 Z44 1),(R u21 Z1052 21),Z2255,Z3433⟩,⟨Z372,(R (R Z1365 u28 28) u59 59),(R u79 Z2415 79),Z3689⟩,⟨(R u79 Z556 79),Z1729,Z2753,Z3877⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1959 37),(R u57 Z3118 57),Z4057⟩⟩,⟨⟨(R u1 Z103 1),(R u21 Z1130 21),(R u37 Z2287 37),Z3508⟩,⟨Z459,Z1429,(R Z2459 u64 64),Z3735⟩,⟨Z615,(R u100 Z1796 100),(R Z2827 u56 56),Z3916⟩,⟨Z922,(R (R Z2034 u36 36) u56 56),(R (R Z3258 u123 123) u125 125),(R Z4130 u60 60)⟩⟩,⟨⟨Z158,Z1188,Z2346,Z3563⟩,⟨Z497,(R u32 (R u30 Z1511 30) 32),Z2554,Z3783⟩,⟨(R Z722 u94 94),(R (R u100 Z1870 100) u116 116),(R u120 Z2900 120),Z3952⟩,⟨Z957,(R u120 Z2057 120),Z3317,Z4167⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1014 u28 28),Z2201,Z3388⟩,⟨Z291,Z1288,Z2385,Z3632⟩,⟨Z541,(R u79 Z1598 79),(R (R (R Z2641 u113 113) u116 116) u123 123),Z3841⟩,⟨Z795,(R u37 Z1913 37),(R u122 (R u121 Z2979 121) 122),Z4041⟩⟩,⟨⟨(R u65 Z63 65),(R u85 (R Z1075 u69 69) 85),Z2259,Z3439⟩,⟨Z401,Z1373,Z2420,Z3707⟩,⟨Z565,(R u100 Z1749 100),(R Z2777 u56 56),Z3881⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1970 37),(R u30 Z3178 30),Z4064⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1142 21),(R u101 Z2311 101),Z3514⟩,⟨Z473,Z1436,Z2476,Z3757⟩,⟨(R (R Z642 u5 5) u15 15),(R u100 Z1801 100),(R u120 Z2838 120),Z3929⟩,⟨Z930,(R u120 Z2045 120),(R Z3262 u123 123),Z4140⟩⟩,⟨⟨(R u100 Z174 100),(R u32 Z1196 32),Z2358,Z3570⟩,⟨Z501,(R u32 (R u30 Z1515 30) 32),(R Z2563 u58 58),Z3789⟩,⟨(R u79 Z761 79),(R u37 (R Z1888 u5 5) 37),(R u120 (R Z2908 u116 116) 120),Z3984⟩,⟨Z969,(R u57 Z2076 57),Z3322,Z969⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1023,(R (R Z2219 u105 105) u123 123),Z3410⟩,⟨Z306,(R (R Z1312 u28 28) u58 58),Z2394,Z3645⟩,⟨(R u79 Z545 79),(R u32 (R u30 Z1609 30) 32),(R (R Z2645 u116 116) u123 123),Z3868⟩,⟨(R u79 Z805 79),(R u101 Z1936 101),(R u122 Z3091 122),Z4045⟩⟩,⟨⟨(R u65 Z69 65),(R u30 (R u21 Z1081 21) 30),(R u100 Z2266 100),Z3446⟩,⟨Z406,(R (R Z1389 u89 89) u123 123),(R u79 Z2426 79),Z3713⟩,⟨(R (R Z590 u28 28) u44 44),(R u100 Z1754 100),(R u120 Z2793 120),Z3885⟩,⟨Z899,(R u101 Z1987 101),(R (R Z3208 u94 94) u125 125),Z4099⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1156 85),Z2330,Z3521⟩,⟨Z478,(R Z1445 u96 96),Z2485,Z3762⟩,⟨Z651,(R u100 Z1846 100),Z2849,(R Z3937 u60 60)⟩,⟨Z942,(R u120 (R u100 Z2049 100) 120),(R u120 Z3295 120),Z4152⟩⟩,⟨⟨Z178,(R u120 Z1215 120),Z2366,Z3577⟩,⟨Z509,(R u32 Z1557 32),(R (R Z2590 u113 113) u116 116),Z3795⟩,⟨(R u79 Z771 79),(R u101 Z1894 101),(R u57 Z2924 57),(R Z4011 u60 60)⟩,⟨Z980,Z2135,Z3327,Z980⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z1039 u116 116),Z2250,Z3427⟩,⟨(R u79 Z334 79),Z1341,Z2409,Z3665⟩,⟨(R u79 Z550 79),(R u37 (R u1 Z1677 1) 37),(R u37 (R u21 Z2716 21) 37),Z3873⟩,⟨(R u79 Z812 79),(R u101 Z1940 101),(R u57 Z3106 57),Z4052⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1108 85),Z2272,Z3496⟩,⟨Z429,Z1422,Z2435,Z3719⟩,⟨Z607,Z1784,Z2806,Z3901⟩,⟨Z904,Z2009,(R (R Z3234 u59 59) u64 64),Z4119⟩⟩,⟨⟨Z149,(R u85 Z1168 85),Z2341,Z3536⟩,⟨Z488,(R (R (R Z1496 u89 89) u94 94) u125 125),Z2541,Z3776⟩,⟨(R Z718 u94 94),(R u100 Z1866 100),(R u120 Z2888 120),Z3944⟩,⟨Z946,(R u120 Z2053 120),Z3302,Z4159⟩⟩,⟨⟨(R u100 Z183 100),(R u120 Z1224 120),Z2370,Z3613⟩,⟨Z520,Z1566,Z2601,Z3817⟩,⟨(R u79 Z775 79),(R u101 (R Z1904 u69 69) 101),(R u57 Z2928 57),Z4017⟩,⟨Z988,(R (R Z2143 u44 44) u58 58),Z3334,Z988⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1010 u28 28),(R (R Z2193 u44 44) u59 59),Z3351⟩,⟨Z284,(R u57 Z1248 57),Z2381,Z3618⟩,⟨(R Z533 u15 15),(R u79 Z1595 79),(R Z2618 u59 59),Z3830⟩,⟨(R u32 Z791 32),(R u37 Z1910 37),(R u122 (R u121 Z2976 121) 122),Z4037⟩⟩,⟨⟨(R u1 Z45 1),(R u21 (R Z1059 u5 5) 21),Z2256,Z3434⟩,⟨Z377,(R (R Z1366 u28 28) u59 59),Z2416,Z3690⟩,⟨(R u79 Z557 79),Z1732,Z2770,Z3878⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1960 37),(R u57 Z3124 57),Z4059⟩⟩,⟨⟨(R u1 Z104 1),(R u21 Z1131 21),(R u37 Z2290 37),Z3509⟩,⟨Z463,Z1430,(R (R Z2460 u44 44) u64 64),Z3746⟩,⟨Z616,(R u100 Z1797 100),(R Z2829 u56 56),Z3918⟩,⟨Z923,(R u100 Z2042 100),(R (R Z3259 u123 123) u125 125),Z4131⟩⟩,⟨⟨(R Z163 u36 36),(R u32 Z1190 32),Z2348,Z3564⟩,⟨Z498,(R u32 (R u30 Z1512 30) 32),Z2557,Z3784⟩,⟨(R Z723 u94 94),(R u37 Z1873 37),(R u120 Z2905 120),(R Z3958 u60 60)⟩,⟨Z959,(R u57 Z2067 57),Z3318,Z959⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1015 u28 28),Z2214,Z3390⟩,⟨Z293,(R u30 Z1293 30),Z2387,Z3635⟩,⟨Z542,(R u79 Z1599 79),(R (R (R Z2642 u113 113) u116 116) u123 123),Z3854⟩,⟨(R u32 Z796 32),(R u101 Z1932 101),(R u122 (R u121 Z2981 121) 122),Z4042⟩⟩,⟨⟨(R u65 Z64 65),Z1076,(R u100 Z2260 100),Z3441⟩,⟨Z403,Z1375,(R u79 Z2421 79),Z3708⟩,⟨Z576,(R u100 Z1750 100),(R u120 Z2790 120),Z3882⟩,⟨Z883,(R u37 Z1972 37),(R (R Z3179 u58 58) u64 64),Z4086⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1143 21),(R u101 Z2317 101),Z3515⟩,⟨Z474,Z1440,Z2482,Z3758⟩,⟨(R u79 Z645 79),Z1808,(R u120 Z2839 120),Z3930⟩,⟨Z934,Z2046,(R (R Z3263 u123 123) u125 125),(R Z4145 u60 60)⟩⟩,⟨⟨Z175,(R u32 Z1199 32),Z2359,Z3572⟩,⟨Z502,(R u32 (R u30 Z1516 30) 32),(R Z2565 u58 58),Z3791⟩,⟨(R u79 Z764 79),(R u101 Z1889 101),(R u120 (R Z2910 u116 116) 120),Z3986⟩,⟨Z970,(R u57 Z2080 57),Z3323,Z970⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1032,(R (R Z2220 u105 105) u123 123),Z3412⟩,⟨(R (R Z322 u5 5) u15 15),(R u122 Z1329 122),Z2399,Z3651⟩,⟨Z546,(R (R u32 (R Z1631 u28 28) 32) u64 64),Z2651,Z3870⟩,⟨(R u79 Z807 79),(R u101 Z1937 101),(R u122 Z3094 122),(R Z4047 u60 60)⟩⟩,⟨⟨(R u65 Z70 65),(R u30 (R u21 Z1085 21) 30),(R u100 Z2267 100),Z3447⟩,⟨(R u1 Z408 1),(R (R Z1390 u89 89) u123 123),(R u79 Z2427 79),Z3715⟩,⟨(R (R Z591 u28 28) u44 44),Z1763,(R u120 Z2794 120),Z3886⟩,⟨Z901,(R u101 Z1995 101),Z3211,Z4100⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1157 85),Z2332,Z3522⟩,⟨Z479,(R u30 (R u21 Z1449 21) 30),Z2486,Z3763⟩,⟨Z654,(R u100 Z1849 100),Z2850,Z3938⟩,⟨Z943,(R u100 Z2050 100),Z3296,(R Z4156 u60 60)⟩⟩,⟨⟨(R u100 Z180 100),(R u120 Z1218 120),Z2367,Z3578⟩,⟨Z512,(R u32 Z1558 32),Z2594,Z3799⟩,⟨(R u79 Z772 79),(R u101 Z1895 101),(R u57 Z2925 57),(R Z4012 u60 60)⟩,⟨Z982,(R (R Z2138 u44 44) u58 58),Z3328,Z982⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z1040 u116 116),(R u100 Z2251 100),Z3428⟩,⟨(R u79 Z335 79),Z1358,(R u79 Z2412 79),Z3666⟩,⟨(R u79 Z551 79),(R u101 (R u65 Z1692 65) 101),(R u37 (R u21 Z2720 21) 37),Z3874⟩,⟨Z814,(R u101 Z1941 101),(R u57 Z3111 57),Z4054⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1109 85),Z2276,Z3500⟩,⟨(R u65 Z434 65),Z1423,Z2439,Z3721⟩,⟨Z612,Z1785,Z2823,Z3905⟩,⟨Z906,Z2011,(R (R Z3236 u59 59) u64 64),(R Z4121 u60 60)⟩⟩,⟨⟨Z152,Z1180,Z2342,Z3545⟩,⟨Z489,(R u32 (R u30 Z1501 30) 32),Z2547,Z3778⟩,⟨Z719,(R (R u100 Z1867 100) u116 116),(R u120 Z2893 120),Z3948⟩,⟨Z953,(R u120 (R u100 Z2054 100) 120),(R u120 Z3304 120),Z4161⟩⟩,⟨⟨Z184,(R u120 Z1227 120),Z2371,Z3614⟩,⟨Z521,Z1571,Z2604,Z3820⟩,⟨(R u79 Z776 79),Z1905,(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z4031 u60 60)⟩,⟨Z989,(R Z2165 u105 105),Z3337,Z989⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1011 u28 28),(R (R Z2194 u44 44) u59 59),Z3353⟩,⟨Z287,(R u57 Z1251 57),Z2382,Z3619⟩,⟨(R Z538 u15 15),(R u79 Z1596 79),(R Z2620 u59 59),Z3833⟩,⟨(R u32 Z793 32),(R u37 Z1911 37),(R u122 (R u121 Z2977 121) 122),Z4039⟩⟩,⟨⟨Z61,(R u85 Z1060 85),(R u100 Z2257 100),Z3436⟩,⟨Z379,(R Z1367 u59 59),(R u79 Z2417 79),Z3691⟩,⟨Z558,(R Z1734 u36 36),Z2771,Z3879⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1961 37),Z3129,(R Z4062 u60 60)⟩⟩,⟨⟨Z113,(R u21 Z1133 21),Z2299,Z3510⟩,⟨Z469,Z1434,(R (R Z2461 u44 44) u64 64),Z3752⟩,⟨Z617,(R u100 Z1799 100),(R Z2830 u56 56),Z3923⟩,⟨Z925,(R u120 (R u100 Z2043 100) 120),(R (R Z3260 u123 123) u125 125),(R Z4138 u60 60)⟩⟩,⟨⟨(R Z164 u36 36),(R u32 Z1193 32),Z2353,Z3568⟩,⟨Z499,(R u32 (R u30 Z1513 30) 32),Z2560,Z3786⟩,⟨(R u79 Z751 79),(R u37 Z1875 37),(R u120 (R Z2906 u116 116) 120),Z3959⟩,⟨Z967,(R u57 Z2070 57),Z3319,Z967⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1018,(R (R Z2217 u105 105) u123 123),Z3399⟩,⟨(R Z296 u69 69),(R u30 Z1294 30),Z2388,Z3639⟩,⟨(R u79 Z543 79),(R Z1601 u96 96),(R (R Z2643 u113 113) u116 116),Z3861⟩,⟨(R u32 Z797 32),(R u101 Z1933 101),(R u122 (R u121 Z2982 121) 122),Z4043⟩⟩,⟨⟨(R u65 Z65 65),(R u30 (R u21 Z1078 21) 30),(R u100 Z2263 100),Z3443⟩,⟨Z404,Z1384,(R u79 Z2424 79),Z3710⟩,⟨(R (R Z588 u28 28) u44 44),(R u100 Z1751 100),(R u120 Z2791 120),Z3883⟩,⟨Z896,(R u101 Z1985 101),(R u122 Z3196 122),(R Z4097 u60 60)⟩⟩,⟨⟨(R u65 Z126 65),(R u21 Z1144 21),(R (R Z2325 u105 105) u125 125),Z3517⟩,⟨Z475,(R Z1441 u96 96),Z2483,Z3759⟩,⟨(R u79 Z647 79),Z1811,(R u120 Z2840 120),Z3931⟩,⟨Z936,(R u120 Z2047 120),(R u120 Z3292 120),Z4146⟩⟩,⟨⟨(R u100 Z176 100),(R Z1205 u56 56),Z2362,Z3574⟩,⟨Z504,Z1553,(R Z2566 u58 58),Z3792⟩,⟨(R u79 Z765 79),(R u101 Z1890 101),(R u120 (R Z2911 u116 116) 120),Z3998⟩,⟨Z971,(R u57 Z2083 57),Z3325,Z971⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1037 u116 116),(R Z2221 u123 123),Z3424⟩,⟨(R (R Z326 u5 5) u15 15),(R u122 Z1334 122),(R Z2406 u15 15),Z3661⟩,⟨Z547,(R u37 (R u1 Z1666 1) 37),(R (R (R Z2672 u36 36) u56 56) u60 60),Z3871⟩,⟨(R u79 Z808 79),(R u101 Z1938 101),Z3097,Z4048⟩⟩,⟨⟨Z87,(R u85 Z1103 85),Z2268,Z3488⟩,⟨(R u1 Z411 1),(R (R Z1391 u89 89) u123 123),(R u79 Z2428 79),Z3716⟩,⟨Z593,Z1765,(R u120 Z2795 120),Z3896⟩,⟨Z902,(R u101 Z1996 101),(R (R Z3232 u59 59) u64 64),Z4115⟩⟩,⟨⟨Z141,(R u85 Z1166 85),Z2335,Z3524⟩,⟨Z480,(R u30 (R u21 Z1456 21) 30),Z2487,Z3764⟩,⟨Z671,(R u100 Z1853 100),Z2858,Z3939⟩,⟨Z944,(R u120 Z2051 120),(R u120 Z3298 120),(R Z4157 u60 60)⟩⟩,⟨⟨Z181,Z1220,Z2368,Z3579⟩,⟨Z515,(R u32 Z1560 32),Z2598,Z3800⟩,⟨(R u79 Z773 79),(R u101 Z1896 101),(R u57 Z2926 57),Z4013⟩,⟨Z983,(R (R Z2140 u44 44) u58 58),Z3331,Z983⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1041 u116 116),Z2252,Z3430⟩,⟨(R u79 Z344 79),(R (R Z1363 u28 28) u59 59),Z2413,Z3668⟩,⟨Z554,(R u101 (R u65 Z1698 65) 101),(R u101 (R u85 Z2736 85) 101),Z3875⟩,⟨Z816,Z1957,(R u57 Z3112 57),Z4055⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1112 85),(R u37 Z2278 37),Z3505⟩,⟨(R u65 Z443 65),Z1424,(R (R Z2456 u44 44) u64 64),Z3722⟩,⟨Z613,(R Z1787 u36 36),Z2824,Z3909⟩,⟨Z920,Z2020,(R Z3237 u59 59),Z4122⟩⟩,⟨⟨Z153,Z1182,Z2343,Z3546⟩,⟨Z491,(R u32 (R u30 Z1503 30) 32),Z2551,Z3780⟩,⟨(R Z720 u94 94),(R (R u100 Z1868 100) u116 116),(R u120 Z2894 120),Z3950⟩,⟨Z954,(R u100 Z2055 100),(R u120 Z3307 120),(R Z4165 u60 60)⟩⟩,⟨⟨(R u100 Z185 100),(R u57 Z1239 57),Z2375,Z3615⟩,⟨Z522,(R Z1579 u15 15),Z2613,Z3823⟩,⟨Z777,(R u37 Z1906 37),(R u122 (R u121 Z2973 121) 122),Z4032⟩,⟨Z992,Z2170,Z3339,Z992⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
