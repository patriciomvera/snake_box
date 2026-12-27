import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1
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
private def s2730338 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15302156388) (lf 57349) (lf 57349)) (lf 29139809902597) (lf 8707854109071898083468) (lf 1666398938913718322)) (node (node (lf 92918464454789) (lf 125358687682646) (lf 92918464454789) (lf 92918464454789)) (lf 7315267629) (lf 122060287959238) (lf 3375385)) (node (lf 99516339658901) (lf 1499191) (lf 140202699579599) (lf 3424597)) (node (lf 1286173) (lf 1597507) (lf 8120999977) (lf 85771570872336))) (node (node (node (lf 1089541) (lf 123156577386536) (lf 1089541) (lf 1089541)) (lf 30239724216359) (lf 14966972559) (lf 208915397443676)) (node (node (lf 918828891648401540) (lf 15772450916) (lf 918828891648401540) (lf 918828891648401540)) (lf 4228243495) (lf 6376087579) (lf 3211559)) (node (lf 10268893331) (lf 104465886920854) (lf 141302345474265) (lf 3490145)) (node (lf 10805797015) (lf 125357547602052) (lf 7584194605) (lf 85772107743256))) (node (node (node (lf 1105927) (lf 15772057652) (lf 1105927) (lf 1105927)) (lf 8486322024707362447522) (lf 132506252353741) (lf 1153061708313116862)) (node (node (lf 114910844559501) (lf 139654083887216) (lf 114910844559501) (lf 114910844559501)) (lf 3288719401) (lf 761933) (lf 3391797)) (node (lf 7896026202252887867526) (lf 11585104751532957909018) (lf 7315693605) (lf 3211631)) (node (lf 999903581619568782) (lf 663623) (lf 69826438291503) (lf 139648178307096))) (node (node (node (lf 13356032135) (lf 14362894422) (lf 13356032135) (lf 13356032135)) (lf 828759099802173576) (lf 6241689621) (lf 3260675)) (node (lf 1677893651) (lf 797232803100295312) (lf 69825364418639) (lf 3440961)) (node (lf 7969714099905612644488) (lf 69823216705591) (lf 15503769766) (lf 3539321)) (node (lf 10805780625) (lf 5436448837) (lf 7584194641) (lf 139648446742556)))) (node (node (node (node (lf 286739) (lf 1925283) (lf 286739) (lf 286739)) (lf 88255274378863047984037892) (lf 7449747535) (lf 2039929)) (node (node (lf 756688309946753158) (lf 131955757547606) (lf 756688309946753158) (lf 756688309946753158)) (lf 12685025453) (lf 122060220711062) (lf 3522841)) (node (lf 810733704834072708) (lf 1396149973036711958) (lf 9371954918371161194702) (lf 3408215)) (node (lf 88521223397525) (lf 811075) (lf 925737) (lf 98965710602256))) (node (node (node (lf 2483200005) (lf 15771959336) (lf 2483200005) (lf 2483200005)) (lf 56628540203047) (lf 6510223439) (lf 25502253148)) (node (node (lf 11745239183) (lf 15435915366) (lf 11745239183) (lf 11745239183)) (lf 11879702695) (lf 14967070875) (lf 3457321)) (node (lf 12282175639) (lf 101717107875993) (lf 9445746397716005191888) (lf 3228003)) (node (lf 14966841505) (lf 5839052807) (lf 110016382146554406048989228) (lf 98966247473176))) (node (node (node (lf 2617434119) (lf 12214362166) (lf 2617434119) (lf 2617434119)) (lf 26940786663461) (lf 1080987069898670284) (lf 141304358904033)) (node (lf 7674638256168252850316) (lf 3288702993) (lf 123709890863261) (lf 3522869)) (node (lf 18143619751945) (lf 104466222637210) (lf 129757741613220) (lf 3457393)) (node (lf 2214830105) (lf 565257) (lf 132507192058031) (lf 98966515908636))) (node (node (node (lf 1677795335) (lf 15302418532) (lf 1677795335) (lf 1677795335)) (lf 10994736881380318609442) (lf 1531274456344330260) (lf 3416479)) (node (lf 1946361877) (lf 3959857203) (lf 123710025195735) (lf 3375433)) (node (lf 7969822190145161560200) (lf 17114325179) (lf 8121016421) (lf 3391869)) (node (lf 123705863938201) (lf 7315628109) (lf 141303419363537) (lf 12080930868)))) (node (node (node (node (lf 1335429) (lf 16644333688) (lf 1335429) (lf 1335429)) (lf 125905692598437) (lf 14027448519) (lf 16711884985)) (node (node (lf 86321394720901) (lf 126458870415456) (lf 86321394720901) (lf 86321394720901)) (lf 11611185293) (lf 136904298930329) (lf 3490077)) (node (lf 30238247673863) (lf 105015777091751) (lf 1585320401457348688) (lf 3539287)) (node (lf 88521223348365) (lf 630853) (lf 909419) (lf 117657408552976))) (node (node (node (lf 10000343173) (lf 100067638165556) (lf 10000343173) (lf 10000343173)) (lf 100617059377319) (lf 62128917192781) (lf 1720444884831944766)) (node (node (lf 13892968591) (lf 139653412798566) (lf 13892968591) (lf 13892968591)) (lf 12819226791) (lf 6510321755) (lf 3244331)) (node (lf 118209782161559) (lf 136901614280873) (lf 9445746397715736690848) (lf 3457383)) (node (lf 12819062927) (lf 118211393151111) (lf 130307497500845) (lf 117657945423896))) (node (node (node (lf 9597689991) (lf 125356540198966) (lf 9597689991) (lf 9597689991)) (lf 97318121824421) (lf 1080987069898653840) (lf 141304291786976)) (node (lf 1812111379) (lf 7583703057) (lf 123160135041180) (lf 3473719)) (node (lf 1261025489527668744) (lf 103916332548252) (lf 7449927719) (lf 3506547)) (node (lf 2214797329) (lf 1679555) (lf 140203773452463) (lf 117658213859356))) (node (node (node (lf 1677860873) (lf 1925187) (lf 1677860873) (lf 1677860873)) (lf 1925293) (lf 1540282755446358086) (lf 3358983)) (node (lf 1946329093) (lf 1482805) (lf 140202833862871) (lf 3162443)) (node (lf 1270064576834265106) (lf 17114325167) (lf 7584145449) (lf 3539325)) (node (lf 303139) (lf 15906513101) (lf 1085498367919390896) (lf 1597475)))) (node (node (node (node (lf 1597575) (lf 100066832859176) (lf 1597575) (lf 1597575)) (lf 99517413499013) (lf 14966972615) (lf 1007707)) (node (node (lf 112711552868493) (lf 136354475212896) (lf 112711552868493) (lf 112711552868493)) (lf 8707709976289488437388) (lf 136354476007576) (lf 3326241)) (node (lf 47832446984199) (lf 855785096552431766) (lf 1585320401323032608) (lf 3318163)) (node (lf 8117288054694580748428) (lf 6778560517) (lf 1958123) (lf 15771762704))) (node (node (node (lf 13221601413) (lf 123157382692916) (lf 13221601413) (lf 13221601413)) (lf 127004935774343) (lf 101553901350691461298487312) (lf 141304358756543)) (node (node (lf 26940249612297) (lf 16644923512) (lf 26940249612297) (lf 26940249612297)) (lf 16040583343) (lf 794717) (lf 3211569)) (node (lf 12282159239) (lf 1116994424628740248) (lf 1876069) (lf 3178861)) (node (lf 14966841487) (lf 963883583311200390) (lf 69826572574823) (lf 10201423896))) (node (node (node (lf 11208351879) (lf 131953610063926) (lf 11208351879) (lf 11208351879)) (lf 6789194545579406164104) (lf 6107619411) (lf 3195139)) (node (lf 84672462880915) (lf 97318390276241) (lf 53332690001999) (lf 3391803)) (node (lf 119309428007063) (lf 8523341883) (lf 131407143297191) (lf 3408249)) (node (lf 10625756950164750401552) (lf 1925327) (lf 9372022478413690945710) (lf 10469859356))) (node (node (node (lf 84122371432583) (lf 16644595832) (lf 84122371432583) (lf 84122371432583)) (lf 1053944579064430754) (lf 12617996332616565440534) (lf 3522833)) (node (lf 86321931657363) (lf 1387137825643986964) (lf 17114603743) (lf 3342667)) (node (lf 102814874558611) (lf 21475344416) (lf 8121098341) (lf 3441023)) (node (lf 1351843) (lf 13758931085) (lf 1007667) (lf 14362632278))))) (node (node (node (node (node (lf 286725) (lf 15435874339) (lf 286725) (lf 286725)) (lf 55528894308389) (lf 1695823) (lf 2040037)) (node (node (lf 92919001325701) (lf 126458199326806) (lf 92919001325701) (lf 92919001325701)) (lf 7315234853) (lf 999917878962077846) (lf 3408153)) (node (lf 99516071190661) (lf 34638307680295) (lf 14967038159) (lf 3490133)) (node (lf 51129505521685) (lf 565315) (lf 827433) (lf 9663963152))) (node (node (node (lf 1409359877) (lf 125355600674856) (lf 1409359877) (lf 1409359877)) (lf 30239321546759) (lf 16040714383) (lf 25502367852)) (node (node (lf 1171471) (lf 131956697071716) (lf 1171471) (lf 1171471)) (lf 7449468967) (lf 104576584825608357357961242) (lf 3309863)) (node (lf 100615582834835) (lf 101717107974313) (lf 141302345474257) (lf 3514795)) (node (lf 12819112091) (lf 1630279) (lf 7315693645) (lf 10200834072))) (node (node (node (lf 1543577607) (lf 131953475846196) (lf 1543577607) (lf 1543577607)) (lf 8486285992611741450374) (lf 123709085556881) (lf 140203706269886)) (node (node (lf 6493974569610265067656) (lf 139654620758136) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3288719377) (lf 761885) (lf 3424565)) (node (lf 1253401) (lf 12819341499) (lf 6778560549) (lf 3244399)) (node (lf 999903581619536014) (lf 581641) (lf 110620845065368920025317422) (lf 10469269532))) (node (node (node (lf 7305658333200028598407) (lf 15033172035) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 828759099802157192) (lf 186923151409220) (lf 3293443)) (node (lf 3556941843) (lf 1080961229026328744) (lf 12913153249393756520526) (lf 3506497)) (node (lf 7969822190145161576596) (lf 69823216672815) (lf 130857387475110) (lf 3187075)) (node (lf 15100813465) (lf 7315529805) (lf 7584194609) (lf 11274616867)))) (node (node (node (node (lf 9518817198302440767492) (lf 16107044899) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 88255274414894044026257412) (lf 6375989319) (lf 3080313)) (node (node (lf 756688309946753156) (lf 136353804124246) (lf 756688309946753156) (lf 756688309946753156)) (lf 11879686285) (lf 136904298930391) (lf 3195163)) (node (lf 1237015) (lf 1396146124410372118) (lf 1843297) (lf 3424599)) (node (lf 86322065875085) (lf 1614019) (lf 991273) (lf 100065222246416))) (node (node (node (lf 4630683653) (lf 131952670539816) (lf 4630683653) (lf 4630683653)) (lf 56628540137479) (lf 62128917192783) (lf 2089087)) (node (node (lf 13892722831) (lf 15772467302) (lf 13892722831) (lf 13892722831)) (lf 12819243183) (lf 122060556427418) (lf 3522857)) (node (lf 14429659287) (lf 136901614297257) (lf 8302034753247350751392) (lf 3309923)) (node (lf 10403111055) (lf 56630687948871) (lf 132507057823949) (lf 100065759117336))) (node (node (node (lf 4764917767) (lf 13087719478) (lf 4764917767) (lf 4764917767)) (lf 2751766537) (lf 1008921229322190992) (lf 141303956250849)) (node (lf 7674638256168252850312) (lf 7583703085) (lf 123160135155916) (lf 3359031)) (node (lf 1261025489527685140) (lf 103916399665309) (lf 1892455) (lf 3482023)) (node (lf 53328528777241) (lf 1477224662940811272) (lf 140203907735759) (lf 100066027552796))) (node (node (node (lf 22541666164741) (lf 15435874371) (lf 22541666164741) (lf 22541666164741)) (lf 1433773) (lf 186923151294484) (lf 3449251)) (node (lf 29138736029701) (lf 3557187603) (lf 140202833862875) (lf 3408201)) (node (lf 1269787) (lf 12819292335) (lf 843877) (lf 3416479)) (node (lf 123705863938193) (lf 7315496973) (lf 141303419363505) (lf 12214255651)))) (node (node (node (node (lf 1597573) (lf 17046683683) (lf 1597573) (lf 1597573)) (lf 99517145063557) (lf 14966989007) (lf 141303956054201)) (node (node (lf 95117487743109) (lf 15033262176) (lf 95117487743109) (lf 95117487743109)) (lf 12684992653) (lf 136354476007638) (lf 3522845)) (node (lf 47830433718279) (lf 105015777091735) (lf 1585320401457348640) (lf 3359067)) (node (lf 121506572181645) (lf 827461) (lf 876643) (lf 123154966773776))) (node (node (node (lf 11074084997) (lf 12080144436) (lf 11074084997) (lf 11074084997)) (lf 127005338443943) (lf 7584096337) (lf 1720444884026638398)) (node (node (lf 927837190414786694) (lf 16107044971) (lf 927837190414786694) (lf 927837190414786694)) (lf 11745419407) (lf 761947) (lf 3309867)) (node (lf 12282159251) (lf 136901614280857) (lf 9445746396616225063072) (lf 3211625)) (node (lf 14966546575) (lf 127007486173319) (lf 1080994218401956012) (lf 123155503644696))) (node (node (node (lf 10134560903) (lf 126456051843126) (lf 10134560903) (lf 10134560903)) (lf 101716168335525) (lf 712787) (lf 141303889133792)) (node (lf 3422740499) (lf 91882494582086001678942224) (lf 1826911) (lf 3506487)) (node (lf 119307280507029) (lf 103915929829532) (lf 6912794663) (lf 3539315)) (node (lf 53328528744465) (lf 1794253) (lf 140203773255855) (lf 123155772080156))) (node (node (node (lf 2751602697) (lf 16107044931) (lf 2751602697) (lf 2751602697)) (lf 1433763) (lf 1540282755446358038) (lf 3383707)) (node (lf 3557007381) (lf 169328347856932) (lf 15101321431) (lf 3195211)) (node (lf 10537361555) (lf 1144019321196298414) (lf 991335) (lf 3359103)) (node (lf 319523) (lf 14027432077) (lf 1153054011731607728) (lf 1335363)))) (node (node (node (node (lf 1335443) (lf 11274838056) (lf 1335443) (lf 1335443)) (lf 125905692565637) (lf 16040714439) (lf 1007675)) (node (node (lf 95118293049477) (lf 139653010145376) (lf 95118293049477) (lf 95118293049477)) (lf 3288719399) (lf 1794139) (lf 3178789)) (node (lf 10256632912558071889926) (lf 104465954168998) (lf 141302345490649) (lf 3375457)) (node (lf 8117414157133615939732) (lf 125907840311429) (lf 1941613) (lf 131951059927056))) (node (node (node (lf 11074183301) (lf 125356405981236) (lf 11074183301) (lf 11074183301)) (lf 127005875364007) (lf 132506252353743) (lf 140754603065566)) (node (node (lf 82209907429036952849072136) (lf 17046683755) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 16040452239) (lf 6510321693) (lf 3244337)) (node (lf 14429642887) (lf 1116994424628641944) (lf 7315693667) (lf 3244397)) (node (lf 855771900466610318) (lf 1035941177349128326) (lf 69826572574799) (lf 15771828248))) (node (node (node (lf 13355835527) (lf 136351656640566) (lf 13355835527) (lf 13355835527)) (lf 828759099802173604) (lf 5839151123) (lf 3219847)) (node (lf 1220629) (lf 132503030833321) (lf 69825498701911) (lf 3350935)) (node (lf 119307280490633) (lf 4228309039) (lf 15973802182) (lf 3424633)) (node (lf 10805813401) (lf 1794243) (lf 1974385) (lf 15771861020))) (node (node (node (lf 92918464454791) (lf 17046683715) (lf 92918464454791) (lf 92918464454791)) (lf 1417261) (lf 122610110881991) (lf 3178773)) (node (lf 99516071190675) (lf 169328347742228) (lf 140202699612375) (lf 3178833)) (node (lf 120407060603027) (lf 175926021586976) (lf 925797) (lf 3506559)) (node (lf 1368227) (lf 15906611405) (lf 811091) (lf 15033172003))))) (node (node (node (node (node (lf 155655) (lf 15436374118) (lf 155655) (lf 155655)) (lf 55528894341157) (lf 5436465223) (lf 2039989)) (node (node (lf 92919001391241) (lf 14362173526) (lf 92919001391241) (lf 92919001391241)) (lf 7315234829) (lf 122060287959190) (lf 3424537)) (node (lf 99516339626117) (lf 34638307680279) (lf 17114587351) (lf 3539285)) (node (lf 10478164982626875818004) (lf 581699) (lf 991345) (lf 10939924496))) (node (node (node (lf 2483101701) (lf 126455112319016) (lf 2483101701) (lf 2483101701)) (lf 56628540153895) (lf 8781650092566125265038) (lf 25502367836)) (node (node (lf 9731956871) (lf 136354743648356) (lf 9731956871) (lf 9731956871)) (lf 4228243471) (lf 14967087323) (lf 3326247)) (node (lf 118207768879251) (lf 101717107974297) (lf 141302345441489) (lf 3539297)) (node (lf 12819112087) (lf 5839118407) (lf 7315693613) (lf 10939990040))) (node (node (node (lf 2617319431) (lf 136351522422836) (lf 2617319431) (lf 2617319431)) (lf 8486322024707295297670) (lf 132505178579089) (lf 141304358969585)) (node (lf 7674566190327676371080) (lf 7583703087) (lf 6241755165) (lf 3473717)) (node (lf 18143619768341) (lf 12685107355) (lf 59930162274341) (lf 3285391)) (node (lf 999903581216882830) (lf 663621) (lf 140203907735783) (lf 10940022812))) (node (node (node (lf 1122313) (lf 15033983072) (lf 1122313) (lf 1122313)) (lf 385069) (lf 186923151409172) (lf 3326211)) (node (lf 15944596496389) (lf 1080961229026328720) (lf 12913288357932669026382) (lf 3522881)) (node (lf 7969822186296669536392) (lf 12819325111) (lf 130857387475110) (lf 3219847)) (node (lf 15100813457) (lf 5436448781) (lf 13577312605488510795824) (lf 11275624488)))) (node (node (node (node (lf 1106053) (lf 16107462768) (lf 1106053) (lf 1106053)) (lf 99517413531813) (lf 7449731143) (lf 17249018073)) (node (node (lf 1155085) (lf 139652339056726) (lf 1155085) (lf 1155085)) (lf 15906250925) (lf 123709622509721) (lf 3244315)) (node (lf 30238247673875) (lf 1396149973036613654) (lf 53332690051105) (lf 3473751)) (node (lf 121506572230805) (lf 1630403) (lf 13282196226605658701864) (lf 9664225296))) (node (node (node (lf 4630814725) (lf 136350717116456) (lf 4630814725) (lf 4630814725)) (lf 88859811084653856798556166) (lf 6510223437) (lf 1720444884832075870)) (node (node (lf 11745222791) (lf 131956831289446) (lf 11745222791) (lf 11745222791)) (lf 11879702671) (lf 1810525) (lf 3162411)) (node (lf 100615582834823) (lf 136901614297241) (lf 9445746397716005191840) (lf 3342691)) (node (lf 12819062935) (lf 56630687883271) (lf 132507057823917) (lf 10201096216))) (node (node (node (lf 4765048839) (lf 117659958689846) (lf 4765048839) (lf 4765048839)) (lf 3288670217) (lf 1080978823360118928) (lf 141304291852528)) (node (lf 7674638256168252833928) (lf 3288670225) (lf 123160135155868) (lf 3408183)) (node (lf 1261021641035644936) (lf 103915996946589) (lf 6913024039) (lf 3359091)) (node (lf 2214830097) (lf 12175328519692063703106) (lf 140203907735727) (lf 10469531676))) (node (node (node (lf 1677795333) (lf 15436636262) (lf 1677795333) (lf 1677795333)) (lf 1417379) (lf 1761367) (lf 3514795)) (node (lf 1677893637) (lf 3959873587) (lf 15101321435) (lf 3424585)) (node (lf 1270046982634954770) (lf 140200551833775) (lf 6913040425) (lf 3441021)) (node (lf 123705863905425) (lf 14027432133) (lf 1153054011731837136) (lf 12215148598)))) (node (node (node (node (lf 1204359) (lf 17046986878) (lf 1204359) (lf 1204359)) (lf 125906229469349) (lf 16040730831) (lf 140754200232120)) (node (node (lf 95118293082253) (lf 15772418144) (lf 95118293082253) (lf 95118293082253)) (lf 15906349229) (lf 123159866687640) (lf 3211553)) (node (lf 47832447000599) (lf 101717107859607) (lf 12986944728738600452128) (lf 3440987)) (node (lf 121508719730829) (lf 565253) (lf 1007723) (lf 125353990062096))) (node (node (node (lf 13221568645) (lf 13087703092) (lf 13221568645) (lf 13221568645)) (lf 100616656707719) (lf 6510223377) (lf 141304358887647)) (node (node (lf 1187857) (lf 16108052592) (lf 1187857) (lf 1187857)) (lf 16040452263) (lf 6241869853) (lf 3326251)) (node (lf 14429642899) (lf 136901614182553) (lf 6913040483) (lf 3228009)) (node (lf 12819030159) (lf 127008023044231) (lf 1067481769849749676) (lf 125354526933016))) (node (node (node (lf 11208302727) (lf 12214689846) (lf 11208302727) (lf 11208302727)) (lf 101716705222823) (lf 745555) (lf 3162371)) (node (lf 10134659219) (lf 132503030849705) (lf 53332690034775) (lf 3522871)) (node (lf 101715631349911) (lf 1564735) (lf 61029808136231) (lf 3252619)) (node (lf 6509830169) (lf 1695939) (lf 8855513644349823500462) (lf 125354795368476))) (node (node (node (lf 2751668233) (lf 16107724912) (lf 2751668233) (lf 2751668233)) (lf 1532079) (lf 1540278906820018198) (lf 3211529)) (node (lf 3556941829) (lf 169328347856916) (lf 140202833862863) (lf 3244363)) (node (lf 12550643867) (lf 175926021586976) (lf 8121016361) (lf 3383707)) (node (lf 417827) (lf 14832738501) (lf 1153054011597390000) (lf 1597603)))) (node (node (node (node (lf 1597587) (lf 13087604776) (lf 1597587) (lf 1597587)) (lf 8412526040113556504708) (lf 13893165199) (lf 8523833435)) (node (node (lf 112710479093893) (lf 126459138850916) (lf 112710479093893) (lf 112710479093893)) (lf 4228259887) (lf 6376104027) (lf 3227941)) (node (lf 10256777027746147745798) (lf 104465954168982) (lf 141302345490641) (lf 3408225)) (node (lf 8117414157133615939724) (lf 125358017388738) (lf 7584194661) (lf 136349106503696))) (node (node (node (lf 13221666949) (lf 126455917625396) (lf 13221666949) (lf 13221666949)) (lf 127005875298439) (lf 123709085573265) (lf 140754603065534)) (node (node (lf 97316510998665) (lf 17047576702) (lf 97316510998665) (lf 97316510998665)) (lf 8781505959783715618958) (lf 6510321741) (lf 3309873)) (node (lf 14429905047) (lf 1116994424494424216) (lf 6778806309) (lf 3309933)) (node (lf 999887088542466190) (lf 581701) (lf 69826572574767) (lf 131951596797976))) (node (node (node (lf 11208417415) (lf 139650191573046) (lf 11208417415) (lf 11208417415)) (lf 792726454291169416) (lf 6241804357) (lf 3227907)) (node (lf 15944596496403) (lf 132503030833297) (lf 69825498701903) (lf 3375425)) (node (lf 119309428007061) (lf 8523341879) (lf 15973802150) (lf 3449251)) (node (lf 10805813393) (lf 1053962173398220994) (lf 7584211053) (lf 131951865233436))) (node (node (node (lf 92919001325703) (lf 17047249022) (lf 92919001325703) (lf 92919001325703)) (lf 3288703013) (lf 119311441649815) (lf 3211543)) (node (lf 99516339626131) (lf 103916265447589) (lf 14967070935) (lf 3375445)) (node (lf 14698111123) (lf 175926021586976) (lf 7584129065) (lf 3539327)) (node (lf 1351717) (lf 14832738445) (lf 811059) (lf 15033720928))))) (node (node (node (node (node (lf 548871) (lf 876579) (lf 548871) (lf 548871)) (lf 55528894275589) (lf 6376005711) (lf 1876149)) (node (node (lf 756688309476966532) (lf 15772336214) (lf 756688309476966532) (lf 756688309476966532)) (lf 11879686309) (lf 118761685827734) (lf 3490073)) (node (lf 810731505810817156) (lf 1396149973036711974) (lf 17114587343) (lf 3359063)) (node (lf 10478164982626875768844) (lf 680003) (lf 8121098281) (lf 92368640737296))) (node (node (node (lf 4630585349) (lf 11275165736) (lf 4630585349) (lf 4630585349)) (lf 30239724199943) (lf 1712209) (lf 208915397443676)) (node (node (lf 113809185431687) (lf 139653278580836) (lf 113809185431687) (lf 113809185431687)) (lf 7449600047) (lf 14832853147) (lf 3408169)) (node (lf 10268893319) (lf 136901614297269) (lf 141302345375905) (lf 3195235)) (node (lf 14966595735) (lf 6912925767) (lf 7315497005) (lf 92369177608216))) (node (node (node (lf 4764803079) (lf 139650057355316) (lf 4764803079) (lf 4764803079)) (lf 1384489) (lf 132506252353681) (lf 141304358969569)) (node (lf 7674638247921714299016) (lf 3288703017) (lf 123709890977949) (lf 3506485)) (node (lf 18143619768329) (lf 12819325083) (lf 13134568224772871192612) (lf 3342703)) (node (lf 1318945) (lf 5436383241) (lf 132507192058063) (lf 92369446043676))) (node (node (node (lf 22541666164743) (lf 15301640259) (lf 22541666164743) (lf 22541666164743)) (lf 483375) (lf 186922480205844) (lf 3350935)) (node (lf 29139004497941) (lf 3691421747) (lf 12913288357382577635406) (lf 3547567)) (node (lf 7969822190145161576584) (lf 140200551866551) (lf 7584145509) (lf 3375485)) (node (lf 88521223381137) (lf 7315497029) (lf 132507192107185) (lf 12080021539)))) (node (node (node (node (lf 1204357) (lf 16643981347) (lf 1204357) (lf 1204357)) (lf 95119098552453) (lf 7449862223) (lf 17249018041)) (node (node (lf 9887797121270329483268) (lf 125359358771296) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12684992677) (lf 136903762043033) (lf 3293467)) (node (lf 47830433718291) (lf 11437260579116744491030) (lf 53332689952801) (lf 3490135)) (node (lf 103914386186381) (lf 1613893) (lf 893035) (lf 13087408144))) (node (node (node (lf 9463472261) (lf 139649252048936) (lf 9463472261) (lf 9463472261)) (lf 88859811120685952352403462) (lf 5436448785) (lf 1720444884832075838)) (node (node (lf 13892706439) (lf 136354877866086) (lf 13892706439) (lf 13892706439)) (lf 16040468655) (lf 6510321755) (lf 3195179)) (node (lf 118207768879239) (lf 101716973658265) (lf 9445746397716005126304) (lf 3457381)) (node (lf 14966546583) (lf 127008023109831) (lf 132507057627309) (lf 13087473688))) (node (node (node (lf 79187223900077411688054791) (lf 123157516910646) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 10920688686960707141640) (lf 1080987069898670224) (lf 141304291852512)) (node (lf 1543675923) (lf 7583703081) (lf 121510666272924) (lf 3424567)) (node (lf 1261025489527685128) (lf 103916332548268) (lf 7449927751) (lf 3391859)) (node (lf 6509830173) (lf 1695949) (lf 140203773452495) (lf 13087506460))) (node (node (node (lf 22541666230281) (lf 876611) (lf 22541666230281) (lf 22541666230281)) (lf 1532077) (lf 52232641372183) (lf 3547567)) (node (lf 3556974613) (lf 3691405331) (lf 123710025162959) (lf 3490121)) (node (lf 1270064574820999186) (lf 17114325175) (lf 925799) (lf 3506557)) (node (lf 1335331) (lf 14832771277) (lf 1153054011731837104) (lf 548899)))) (node (node (node (node (lf 1335431) (lf 98967321215016) (lf 1335431) (lf 1335431)) (lf 125905424130181) (lf 14027448463) (lf 1040507)) (node (node (lf 112710479126669) (lf 131956428636256) (lf 112710479126669) (lf 112710479126669)) (lf 15906218125) (lf 136354006220952) (lf 3244321)) (node (lf 47832446984211) (lf 105015642742935) (lf 1585320401457250336) (lf 3211615)) (node (lf 6936696433977169445004) (lf 6778626117) (lf 1941739) (lf 126453501706256))) (node (node (node (lf 10000375941) (lf 117659824472116) (lf 10000375941) (lf 10000375941)) (lf 127005875314855) (lf 62128917192721) (lf 141304358887615)) (node (node (lf 44533509398541) (lf 16643981419) (lf 44533509398541) (lf 44533509398541)) (lf 12819226767) (lf 6510321741) (lf 3178801)) (node (lf 118209782145171) (lf 1116994424628740264) (lf 106993846205060452603936802) (lf 3342697)) (node (lf 14966513807) (lf 1035945575865442498) (lf 1957999) (lf 126454038577176))) (node (node (node (lf 13355786375) (lf 15772074038) (lf 13355786375) (lf 13355786375)) (lf 101716168319113) (lf 679955) (lf 3187075)) (node (lf 10403094675) (lf 132503030849681) (lf 69825498701915) (lf 3359035)) (node (lf 119307280507017) (lf 4228341815) (lf 13208364209366475784230) (lf 3375481)) (node (lf 6509830161) (lf 1794255) (lf 9372026984762365821102) (lf 126454307012636))) (node (node (node (lf 79790579942186610048679940) (lf 16643981379) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1925295) (lf 1540282755446259734) (lf 3244301)) (node (lf 83417800140907063963435012) (lf 1387137825643986964) (lf 15101321423) (lf 3293515)) (node (lf 14698127515) (lf 21475344432) (lf 843817) (lf 3408255)) (node (lf 811043) (lf 15906480325) (lf 1007699) (lf 14362001443)))) (node (node (node (node (lf 873787397950718084) (lf 117659019165736) (lf 873787397950718084) (lf 873787397950718084)) (lf 1368103) (lf 16040845519) (lf 8523833403)) (node (node (lf 112711552966797) (lf 15301697636) (lf 112711552966797) (lf 112711552966797)) (lf 7449485359) (lf 6376087635) (lf 3309861)) (node (lf 10256777044238822162438) (lf 101167352037526) (lf 123709890961617) (lf 3440993)) (node (lf 8117414157133615890572) (lf 112163408068740) (lf 7584194637) (lf 139647641436176))) (node (node (node (lf 7231862348606289805445) (lf 12080472116) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 6715398561535624495238) (lf 132505178595473) (lf 140754602934462)) (node (node (lf 114908697043081) (lf 136355548954736) (lf 114908697043081) (lf 114908697043081)) (lf 1450033) (lf 6510321693) (lf 3375413)) (node (lf 118209782145159) (lf 4228341787) (lf 59930162520101) (lf 3342701)) (node (lf 999903581619568790) (lf 4765294601) (lf 69826438291535) (lf 136349643374616))) (node (node (node (lf 13355901063) (lf 14362001475) (lf 13355901063) (lf 13355901063)) (lf 828755251310133384) (lf 6241804309) (lf 3252619)) (node (lf 29138736029715) (lf 132503030800529) (lf 69825364451415) (lf 3408193)) (node (lf 6789122479188201341064) (lf 8523341871) (lf 130857387475110) (lf 3506553)) (node (lf 15100813469) (lf 1679437) (lf 62129856946225) (lf 136349911810076))) (node (node (node (lf 84122371432581) (lf 123159664394326) (lf 84122371432581) (lf 84122371432581)) (lf 3288702989) (lf 122609976533143) (lf 3277079)) (node (lf 86321931657349) (lf 846777897163456660) (lf 17114587355) (lf 3391829)) (node (lf 981886983818403986) (lf 21475229728) (lf 991333) (lf 83572547584016)) (node (lf 29140078370853) (lf 15906480269) (lf 679987) (lf 15301640227))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x11c2462c3a708e1 0x1c7a463c3ab09b2 0xbfa464c6850eba 0x8660828219069a) (w 0x232e082821305fd 0x11ca466c6170c61 0xa440cb48cf88a6 0x17dc23148d1851e)) (q (w 0x17dc31848d38c42 0x70c02f842491ab 0x235e15582af09ee 0x1a04339870708ed) (w 0x28246dc14f11b3 0x3bc17a48dd87f2 0x1202470c2e711bf 0x1dd438348e38a02))) (q (q (w 0x239e3ba86ca91cb 0x1c74474c76b0ed1 0x23b6289862111d7 0x52a477c2bb0165) (w 0x16e431748f1822a 0x23d6472868091e7 0x17e418448f788e6 0x19b43bc86d30c62)) (q (w 0x23e6385870f0cd6 0x23ee27b84ed07b9 0x119247ec5ff08e5 0x4ac24248ff88a6) (w 0x240e3ba87729203 0x49c00f49058ece 0x242604889078242 0x17fc485c0e705e9)))) (q (q (q (w 0xac41888244921b 0x24460f18166921f 0x182c3b987750ead 0x1c1c3ba86fc9227) (w 0x245e3b586de922b 0x1c6a48cc7650de5 0x24763b9891b8eea 0x2454233491f8a2e)) (q (w 0x19cc3a686009243 0xcbc199882c8e9b 0x24961b882789247 0x1afa493c75d0d85) (w 0xdbc18c492991ce 0x24b61b7831c9257 0x1c74497c76b0dfd 0x246e48d87069263))) (q (q (w 0x19cc35f493388e2 0x24de3918720926b 0x245c36049398dc6 0x24f63ae87009277) (w 0x18b249fc4f30909 0xcd442249418bee 0x18c2491c923102e 0x8e4031494386ba)) (q (w 0x251e3ba86dc928b 0x1a2a4a4c569111d 0x19f408d494b8eca 0x19f647386dc8237) (w 0x1f1a4a6c1db0375 0x6f24a7c7df066a 0x19f41be495183b6 0x1a46336869092a7))))) (q (q (q (q (w 0x1c84305866d0ebd 0x1acc38c86f692ab 0xc7a4abc269079a 0x199c35a4959846a) (w 0x1dac3ac46b584d2 0x11c24adc60b0d82 0x8d4031495d91aa 0x25861aa837c92bf)) (q (w 0x5824b1c5051201 0xca4418496583b6 0xc9440c4967902e 0x1b024b3c967065e) (w 0x21e400f49698ed6 0xca442a48799022 0x1c8c363496b904e 0xbdc4b7c70312db))) (q (q (w 0x24c428c497188ce 0x1ef42bc87b492e7 0x25de1b3827892eb 0xdfa4a3c9470ee5) (w 0x25cc23549799276 0x25ee391870292e7 0x1d6a4bec96f08cd 0x2606370897f8eba)) (q (w 0x182c233892f0eb1 0x120a4c2c4531307 0x1874318498789e6 0x262e2ff84669313) (w 0x14c2359c6b304d1 0x6f24c6c1e309f2 0x5ec255498f82ee 0x4bc092801e82f7)))) (q (q (q (w 0x1fe443089069323 0xc7c3f649938256 0x48c00f499583f6 0x265e43e885d025a) (w 0xc2a4ccc67d06f1 0x1db24cdc6730d96 0x1d743b64927924e 0x267e4938624933b)) (q (w 0x18924d0c93b05e9 0x223433586170eda 0xac4179863d0d86 0x213411f820305ce) (w 0xcd4196860f103e 0x2204302883703f6 0x70a4d1c4b90c06 0x241431149a58256))) (q (q (w 0xc1c4738766934f 0x26a630b835d0c4a 0x26ae3e086450f79 0x26b63d483270f55) (w 0x26b419683331061 0x26be1ae8306935b 0x7a4d8c6dd06f1 0xc1a4d9c0ff01f2)) (q (w 0x1da24dac35d1332 0x26de1bc8917922e 0x1a9e360876b0d4d 0x14224dcc0ff02d1) (w 0x6ec20c85098952 0x267c17949bb8386 0x24643a0499f897e 0x1ef24dec5c3079a)))))) (q (q (q (q (q (w 0x1c3c4ae49bf8b12 0x1b4c335866d0ef2 0xd7426d83070d9e 0x27063ae870a92bb) (w 0x271623889c38ef2 0x25742fc85ff1286 0x1d74367495d89b6 0xc1c4e3c7790d9f)) (q (w 0x1cc3bf49c98c62 0x27363aa865c9397 0x1e9a4e7c00b0d62 0x273437a49d18b12) (w 0x170a4e6c3cd0016 0x185c466862d06be 0x19a43b4862493a7 0x275e475862493ab))) (q (q (w 0xb9c17949d98a32 0x27762bd87b493b7 0x18a430b859d1355 0x136c23849ab8c4a) (w 0x19ac3b689aa93bf 0x12e41c984630e02 0x26ae22986030f6a 0xc1a4f0c35d06f9)) (q (w 0x247431849e385ce 0x6f41a3837293cb 0x199c33249e78386 0x19144d487c08ccb) (w 0x17fc183466785ce 0x4f43d549e988c6 0x1ed42bd87bd0cce 0x181430184850f52)))) (q (q (q (w 0x26ac3d884b90c1a 0x23943b34667843e 0x27ae391870e9357 0x1d9c31249ed8da6) (w 0x1c1e383867313df 0x12e430b845308e2 0x1194068816c93e3 0x1c041e684550946)) (q (w 0x196c335868b0de6 0x274c31287410eda 0x14442898429039e 0x23341ac84b90c2e) (w 0x13f41ee83df13ae 0x134c3d687b90f76 0x1c4c3b984b90c2e 0x27c43d889ef0ce6))) (q (q (w 0x19143e086170972 0x152c1d1838d0bb6 0x346333841909a6 0x196e3de860313b9) (w 0xd744f140d181a2 0x1a2e1ae89c88ccf 0x1c4e25d80f308c9 0x1e9a3a0c8eb0a31)) (q (w 0x26a410187ab046e 0x19ac361821f05e6 0x17fc30b86250eda 0x1db4335870108c6) (w 0x12e41c986170c4a 0x181430187a90f6a 0x141431d49d38f82 0x114c4f9c7b113bb))))) (q (q (q (q (w 0x19b436989e293eb 0x27cc1aa84710e1e 0x87c1d182370f56 0x134c30287a913ea) (w 0x3444e9863b0c7a 0x24e41bc49f38ab2 0x8fa4fbc51313eb 0x18f415889f306de)) (q (w 0x3442ac806103f6 0x24cc28940d193a6 0x19b4369830c9267 0x114c08a84710e1e) (w 0xd5426983a3106e 0x87c30288310a0a 0x19cc35f88e08e1f 0x144a4e9c3070d96))) (q (q (w 0x1bfc334871d03aa 0x274c42649f38972 0x27cc23285ff08a6 0x3bc1aa84d30972) (w 0x1c3e10f870f0a0a 0x18f24e9c45308e1 0x1c3e06885590e1e 0xde24f9c9b70c49)) (q (w 0x27ee17a89f99276 0x7544fec4330a31 0x1da4334871d13ff 0x1564387863a9403) (w 0x275e4eb85128e1f 0x17b2188c3110c79 0x144a146c5f3051a 0xdbc31e4a039236)))) (q (q (q (w 0x18ea387c5590e1e 0x16d223dc61508f6 0xee2502c5ed051a 0x282631d8a078832) (w 0x282e1548255047d 0x188a24ac4950c29 0x9541714a0d922e 0xb9c0ea89b4941f)) (q (w 0x207c2c488889423 0x28564f6830a9427 0x285e08a82e708ee 0x188a50cc95d10b1) (w 0x1c8c3774a1b8b42 0x28762ef86228ddf 0x26d2344c66f0d11 0xe4c2354a1f85ce))) (q (q (w 0x288e0ea89e09443 0xafc3b486690dbe 0x1c41c983ca944b 0x17b416f84270f12) (w 0x18842cd859d1086 0x185c25c83a3144a 0x16742f78842944b 0x17cc4214a278b36)) (q (w 0x75428c8a01084e 0x18843b486690e3a 0x12e42ac8a25144e 0x185c30282371062) (w 0x28961c984629403 0x288a376c6ed1401 0x1db43108a27057e 0x1f22500c6170dc2))))))) (q (q (q (q (q (q (w 0x19ac3764a2381d2 0x181441888471402 0x1bb611b84b90ab2 0x1bb4500c6031075) (w 0x289e49e876c8ddb 0x28a631285f708c9 0x19ac336876d0e06 0x2384515c6c30d8e)) (q (w 0x1dbc4bd8a20945b 0x12e4508862510a2 0x2a508c61701de 0x284232ec65f0cba) (w 0x217232fc237043e 0x3bc301865f145a 0x12e411b86050dda 0x1bb630188a68cbf))) (q (q (w 0x12e451582fb0406 0x19ac38084649423 0x189417a876d0bfe 0x28444174a219456) (w 0x344077870f0cbe 0x119448a89de945b 0x17fc2324a2f88a6 0x12e45104a3185ee)) (q (w 0x28b430b80d101de 0x205c2c1883a945b 0x17cc1f885b49467 0x16244514a358bde) (w 0x6fa51cc823146f 0x180c5194a3b82ea 0x1c3c32f8605147b 0x27c232fca2d01a2)))) (q (q (q (w 0x1c044f4470f89b6 0x1db4339866b0d96 0xe4c41d49e98ece 0x28b60778a2093e3) (w 0x17c251fc6b50e8d 0x146431084270b36 0x19ac38e876d1483 0x12e437f87010cd2)) (q (w 0x1c6c3b38a409487 0xe4c4284a418972 0x291e1f38620948b 0xdf2524c60513e1) (w 0x1b745208a4b857e 0x28b43018a489483 0x1aaa524c6170972 0x19bc36a46ab8cde))) (q (q (w 0x12e45168a3c8dab 0x1b7c1be4a4d8c2e 0x1bfc5218669057e 0x1b2c18385ff08c6) (w 0x20c41ae8a410ce6 0x156410f8a4d046e 0x142c315865103aa 0x185c25c8a2d1492)) (q (w 0x8cc13c46738c0a 0x197c33980d09483 0x19be33786c88ce7 0x210a364c9cf04d1) (w 0x28ac17a49cf8b12 0x3bc524c5f91487 0x293640b8a2d945a 0x229a527c4b91459))))) (q (q (q (q (w 0x342528c8c10af6 0x9a2068c4b9145a 0x289c23246b18d62 0x16242c188a294a7) (w 0x1bd637a83cc94ab 0xd2e1a6834b04f1 0x189248bc9170c51 0x1da42318a578bee)) (q (w 0x20ba52cc6690dfe 0x1d2252dc8a70b06 0x15ec41147498e96 0x297e2bd884294bb) (w 0x1814423883b0c8a 0x197c30180d10ce6 0x13fc0bb84aa81a3 0x1b043b586828cbf))) (q (q (w 0x29862bd882a8ce7 0x28e2531ca551055 0x3bc17b4a398af6 0x299e2bd885094cb) (w 0x20ea511c0ef1445 0x1b841be4a698af6 0xd260ba834894d7 0x29b603a80710f0d)) (q (w 0xc72537c8c90a31 0xe3c2334a71864e 0x29d62fc863094e7 0x24bc3414a77935e) (w 0x29ee25b846294f3 0x195632b86550015 0x1afa32bc173037d 0x1d2c3544a7d91ca)))) (q (q (q (w 0x29fe03a81508d53 0xb9c50aca1508e9 0x11da541c1151503 0xdbc3214a858216) (w 0x2a26193892c950f 0x2a2e22984b91265 0x52a546c589102d 0x2992547c46514f2)) (q (w 0x118a548c1f103ea 0x180c4404a93871e 0x2a5e2c4882e952b 0x1a1254cc17707b9) (w 0x2a6e37086858eba 0x2a763e5895d0fc1 0x280e26d8a0313bd 0x277a505c1fb1415))) (q (q (w 0xe341dc4a9f88a6 0x170c1ac8a3e9543 0x28fe3168631054e 0x250a551c2e70615) (w 0x19ae385866b0ef2 0x27ca385c5ff08e9 0x1dba552c61706ba 0x1da4310466d8cda)) (q (w 0x183c18e4aa78cd2 0x2aae07581509553 0x66a4ccc99913c5 0x1845504aad82e6) (w 0x2ac604a80c8955f 0x2ace17a85f90c49 0x19a633486c10ed2 0x52c343896d05e9)))))) (q (q (q (q (q (w 0x2ad648d851692db 0xb740644ab788ee 0x2aee2c187d49573 0x20ba55ec5831101) (w 0x229a55fc81f09b6 0x5cc06c4ac18b06 0x2b161b486429587 0x1b1c5594ac784f2)) (q (w 0x10cc55a4ab38ede 0x2ad626d8859153e 0x2202564c07f0189 0x1a2a565c8890af6) (w 0x15ec42c4acd85ce 0x287c42c4acf959a 0x254a50fc1c70af6 0x228c1ae8667059e))) (q (q (w 0x254e0e38a1f10a2 0x31250cca191111 0x24264f380851212 0x73c0eb8a9d0f16) (w 0x87c4ae8ab5038e 0x18ac1c683a303f6 0x1f444848790943f 0x32a484c1cf03ae)) (q (w 0xb443c88a9d810a 0x2426484837d057e 0x1b7448481c71369 0xd7433386cb0eea) (w 0x7ec50f884d05ce 0xee420e84110832 0x28643158061071a 0x58a365c21f0746)))) (q (q (q (w 0x28664d9890983b6 0x1f8250fc0f31485 0x71c0b14ab59432 0x2ad45178a0301b6) (w 0x87c50a810b143e 0x1841c683a303f6 0x183c22984b905ce 0x160c40f4a038c1a)) (q (w 0x5a44c98083145f 0x1f444d981db1432 0x12e45018881143e 0x344030838d03f6) (w 0xb9c306860f0c06 0x35e06b81bc9327 0x2b34501ca1f0fc1 0x286425c82e7043e))) (q (q (w 0xe34030860f0c1a 0x185c5014acd83f6 0x121450c84d3159a 0x1841c681fb0256) (w 0x12e4173860d0c1e 0x11aa4c9c0d11326 0x286438087cb01e6 0x1db4095875d148a)) (q (w 0x185c3878625109a 0x7ec4c9885d0972 0x344030838d0746 0x264e306860f0c06) (w 0x23540b180db08c9 0x6a61aa84d30352 0x12143e880f31441 0x1d743bb87010352))))) (q (q (q (q (w 0x18943b4876d0ed6 0x27ca0d4c4b90e1e 0x2842380c4bf039e 0x6a455a882f01e6) (w 0x183c30683a31432 0x12e450f41a9871a 0x6a42fc8617156a 0x183c1c681291552)) (q (w 0x27e417941a98c1a 0xbe651582f88ed3 0x7ec4c982370351 0x26a20d4c0d100c2) (w 0x73c4eb499385ce 0xe3423f8a0693e7 0x10d439085189407 0xb341bf86e30e46))) (q (q (w 0x284648d8510940f 0x3cc38187231565 0x246438b4a2b8e26 0x139e2738919879a) (w 0x2a52554c0911591 0xd3a564c8890af6 0x6641448acd868a 0x5a2568c0c9033e)) (q (w 0xaa405e8a0f0c1a 0xd9c32140bd8c8a 0x283e0fd8275047e 0x214507834f1559) (w 0x2b4404a80bd0196 0x7ec4d98aa9003e 0x16243e340bd85e2 0xa2c563434f810a)))) (q (q (q (w 0xd3c06580c50552 0x71c0fd80bd069f 0x20c00f40bd839e 0x6f4507c15f02e6) (w 0xcd41738a150216 0xac41b7823f0f16 0x1844d983a3043e 0x1e2a556c1fb071a)) (q (w 0x70c08581291502 0x132c05e8781155a 0xf5c20c8411083a 0x87c1dc83d9079e) (w 0x142c030838d0746 0x71c3228ac908a6 0x2ca05ec1d7039e 0x5cc0de4a818566))) (q (q (w 0x1074554801f120e 0x2f2483c4190822 0x2f606881a90ab2 0xee4483c38d120d) (w 0x2f43ee879b155b 0x7ec0e381cf03ae 0x19140688061071a 0x12e451540bd8352)) (q (w 0x241c3ee4a2b88a6 0x1840fd8906958f 0x7845158ac7069e 0xf6420c8411083a) (w 0x1841c681fb0772 0x6a43228ac90ab2 0xb441bd434f81a2 0x190c30183550f2a)))))))) (q (q (q (q (q (q (q (w 0x146439087230dc6 0x241e25c84330af6 0x1c8439186e306fd 0x15644834a2b8a32) (w 0x2b1e30188a2920f 0x1dac37f84630726 0x1e6c21a85190e3a 0xe341dc8419120e)) (q (w 0xdfa37fc4b900c2 0xd3c37f4907859a 0x19145648453017a 0x27b423a40bd8352) (w 0x283a187c30f069f 0x10741dc46ff9366 0x24b24d9c061071a 0x123c4b149ed8252))) (q (q (w 0x3440d480bd141f 0x134c4f987c8817b 0x183c09584851432 0x12e4030838d03f6) (w 0x123c30288470c2e 0x6a605e80d1141e 0x25744238645139d 0x26b41998923106e)) (q (w 0x50c1d18609043e 0x25760d480bd01a2 0x191442182331519 0x6a441b870f108e) (w 0x1e224e7c0bd0746 0x73c0eb87c9155a 0x1841c681fb038e 0x1c3c321884693e7)))) (q (q (q (w 0xe8c4f98a8b09a6 0x76c37f4a19906e 0x1b8c1bd46ff92a2 0x10dc28c87210e46) (w 0xa44061443785a2 0x78416c808504c6 0x8fc4d984370f12 0x2b141aa836f04f2)) (q (w 0x27cc54584d31432 0x211c3228843139e 0x1841d181fb0e1e 0x257425c88410ab2) (w 0x2f40d4883701a2 0x6a616f8a9c817b 0xd4a05ec6050179 0x20da137c35104de))) (q (q (w 0x8fc1d1870f0d96 0x2814528806103f6 0xf3c20c84110c76 0x180c24783b907b2) (w 0x8fc19a86050c2a 0x1564030838d03f6 0x2b2a148c0bd01a2 0x294424783a30e1e)) (q (w 0xd4e094831c86a3 0x104431d8a0506a1 0xee41ec83cf0832 0xcb430a8603091e) (w 0x3442ac8061071a 0x185c4a14351817a 0x284a390c4db0d97 0x10442f9848f0e1e))))) (q (q (q (q (w 0xe341d1848f0772 0x2b3c26989a492bb 0x18824a9c953146e 0x27c41ae859d13d2) (w 0x254c41888431076 0x20624a9c6170972 0x268c4a988171326 0x18143018a350e1e)) (q (w 0xe8c10f895d0c2a 0x18415884b90566 0x9ac13b82a90466 0x34405e83510522) (w 0x15f446040d18ab2 0x20bc3018a35114e 0xac4119863d01a2 0xa4413582770552))) (q (q (w 0x2f62ac80bd06a2 0x9ac2be8a351181 0x180c11f882f114e 0x185419683351416) (w 0x7ec44d88bd0922 0xa4623d8a0881a3 0xcd411f4351871a 0x18f41588351065a)) (q (w 0x34603081fb01a2 0xbd21a8c4531505 0x19f4186447b9252 0x13e431d495386fa) (w 0x20e24c9c55912bb 0x1ecc427887f142e 0x87c31d84d31326 0x156405e86050746)))) (q (q (q (w 0x1564188855913ba 0x1564030838d0522 0x2234085893e8523 0x1c0c23384530616) (w 0x1b1c3b587230d9a 0xe4c07788e10d82 0xc461738603114e 0xc4424583511119)) (q (w 0x181442343118746 0x226c42e831106a3 0x344148821f0f82 0x2b02188c559017a) (w 0x268e41789938c06 0x3441488311046e 0x2a62068c0bd0ab2 0x23ec0e181bf083a))) (q (q (w 0x2a5c4604291871a 0x34405e889b0c96 0x188c2fb84668623 0x1d74391876d0e06) (w 0x23841c986c30d8e 0x180c453859d01de 0x2304188823710ba 0x34405e889b0c96)) (q (w 0xc2c0858ab48623 0x1b343b686290986 0x1b04361876b0eba 0x1841c681fb043e) (w 0x114c50a46c385ce 0x20c0858991111a 0x1f840f4816902c6 0x1b0c17a80db01e6)))))) (q (q (q (q (q (w 0x20bc11b885d05ce 0x183c453857d0b3a 0xc443e084910c06 0xe341d181fb043e) (w 0x2f444d864b1182 0x118a188c35101a2 0xd461c98629144e 0x1914361c589112d)) (q (w 0x3441888647017a 0x26462618a1e8ebb 0x285408586ff0fa6 0x114c0fd821f05ce) (w 0x21fc1dc8419083a 0x1841c683a312c6 0x1d744108237109e 0x181441c860d0c1e))) (q (q (w 0x2f406883110c8e 0x190c282887e8773 0x278c1858355022a 0x2384360876b0d9a) (w 0x20e417383b90f66 0x208411b884f0c0a 0x34418886470eba 0x34605e8559043e)) (q (w 0x2882188c32d06a5 0x289c31243538986 0x130c360c8ff0773 0xfc42f746ff81e6) (w 0x120441b43f18be6 0x269626188fe8ebb 0x2a406549b381d2 0x27762dc862c939f)))) (q (q (q (w 0x12024f4c4c308c9 0x4dc24349f389d2 0x282e27c863e9413 0x185c2618a530c49) (w 0x17c030831e9427 0x286620d85d6942f 0x23ea3b9c9350ee5 0x1cc247dc8351082)) (q (w 0x13cc29847318e96 0x10ec2778530926b 0x29462648532943f 0x11a2529c59d0c45) (w 0x1d2c3974a8392de 0x59c01881628e5f 0x2a2e32586148e97 0x2a5e1aa810b0639))) (q (q (w 0x1d6a54cc3a30ac1 0x1d5a3adc625133a 0xcc17f499d91ca 0x15c2b04a9d8062) (w 0x2ad605681c2955b 0xc7a332c6650015 0x8f418f4acb80aa 0x2b4605481c2959f)) (q (w 0x18a21b6c36d12ed 0xad418d49778986 0xc74158831e95a7 0x2b5e278848495ab) (w 0x2b6616782cd0f35 0x70a372c6e70dc9 0x2b6e1b583190566 0x189256ec4470199))))) (q (q (q (q (w 0x3cc4f44adf8c2e 0x1c0c336862895c3 0x1c0e4d388cc8cdb 0x18ba571c12902c5) (w 0x26041be4ae58c2e 0xd5431f4ae78c16 0x2bae2fc830915d3 0x171456289250c7d)) (q (w 0x9e41b4863e924b 0x23be21188ee95db 0x2a0246ec03911b9 0x7ec1204a8180b2) (w 0x17662cc85d88483 0xeda2eac5990ba9 0xe341dd43b7871a 0xe761c5839c8777))) (q (q (w 0xe821cfc38b073d 0x7ec11f43a18716 0x9160fd8244847f 0x175a121c1fb0485) (w 0x165c2d945d78b32 0x16d62cb85b48b67 0x243a10ec1f90439 0xc944f6490f83f6)) (q (w 0x28662cc8a1895df 0x8ba2d4c58f0b51 0x7cc116422f83e6 0x170e2c885c2845b) (w 0x82229bc5930a6d 0x7c4105420983e2 0x265e40a89968417 0xd4a554c1e71551)))) (q (q (q (w 0x77c148435381e6 0xab615688d68523 0x2a331c6630015 0x198400546598cb2) (w 0x13e338804e8017 0x9a2330c6ad04d1 0x1b5c1a042698d5e 0xd0636c83408ce3)) (q (w 0xf32356c6f10799 0x1bdc1e646af8de6 0xf3637c83cc8daf 0x14da251c7150945) (w 0x1cb429b46d98e52 0x1bce39385368de3 0x180229bc72b0a6d 0x1d4c30046f78e9e))) (q (q (w 0x18063a886008df3 0x19c2027c775009d 0x1dac1a046718eea 0x1bde3b586f68683) (w 0x1a4a343c7230d0d 0x1b9c33c46938dce 0x19863b186608cf3 0x1962356c7630d59)) (q (w 0x1d9413446598eca 0x1abe3b286ae84d3 0x1a72373c7650de5 0x1d5439a469d8eaa) (w 0x1b663aa86d88de7 0x1a3a005c7450015 0x1c64331468f8e32 0x1b5e38c86d68cc7))))))) (q (q (q (q (q (q (w 0x1a62352c6db0d49 0xf5400f46998db6 0xe2e1c5801e87ab 0x7a36dc7f1003d) (w 0xe3400f43818702 0xf461e8801e871b 0x7a1edc3db003d 0x21a400f4715903a)) (q (w 0x1c8e43e801e8e33 0x7a393c875003d 0x212c00f472990c2 0x1cb6436801e8e57) (w 0x7a39ac7af003d 0x20d400f474590ca 0x1d463c7801e8e9f 0xf7200fc7cf003d))) (q (q (w 0x1fd41ee401d803a 0x4e00983dc8ea7 0x1d4a00cc01907b9 0x7bc36d43dd9012) (w 0xe063f9838083df 0x14da36dc1f70de1 0x7dc373453783ee 0x1b660fb86d88dcf)) (q (w 0x1c62378c7e50e29 0x205439147159002 0x1c8e40687268e33 0x1caa393c7f90e51) (w 0x201439647298fda 0x1cb63d287348e57 0x1d3a39ac7fd0e89 0x1e143a847458fd2)))) (q (q (q (w 0x7e3e2801e8e9f 0x1b2617582e90d91 0x4c00c801d10f1 0x48c43c47519172) (w 0x8dc2b04753825a 0x1df436a83088eab 0x16ac22085ec8ec7 0x1dae1b6831c8ecb)) (q (w 0x19723bac3a71079 0x11cc23b845b0752 0x1e3e1c988a68f0b 0x21423d7c57f114d) (w 0x15fc41d47cf8afe 0x1fd64c0860a8fe3 0x1714404c2370ab9 0x20d64bc82f2903b))) (q (q (w 0x2732425c61f1285 0x11aa430c45708aa 0x21a60a8886594f2 0x1222436c4bb01d2) (w 0x262c17a487589a6 0x288243ec969125e 0x4f418e48d79492 0x262e086865c9303)) (q (w 0xf324c4c4d71311 0x47a4e6c42b0862 0x36208fc00b0cfe 0x3f40b98a21826a) (w 0x262448e85129493 0xc224c4c4af09ae 0x2bc60868a7985de 0x2bce2c3857d1149))))) (q (q (q (q (w 0x2bd625784d70a25 0x119257bc5050c7d 0x1c6c497890311aa 0xc2257cc5130e3a) (w 0x14143214afb8bfe 0x140c27e875095fb 0x2c0604880cc95ff 0x1c62581c5f9060d)) (q (w 0x2c1645e80130032 0x2c1e05280950185 0x262a218c4310a31 0x12e428c498b8222) (w 0x163c2ca86229613 0x2c3630b8a529617 0x1892587c5950c41 0xa7c3174b118c36))) (q (q (w 0xe0c2314b13853a 0x2c0c5894b15870e 0x1ada581c29d0536 0x1ab437d4b178cc2) (w 0x2c661b7863e8df7 0x2c6e14e829b0619 0x542587c58f161d 0x218258ec06b01da)) (q (w 0x2c54232846b072e 0x13e027868090c3 0x2bda58fc6890ec1 0x197435d4af786de) (w 0x2c862e285f28d77 0x2c8e2ca85910c59 0x2c961ac861f0c61 0x137428b84090c59)))) (q (q (q (w 0x2c9e1ac83788813 0x4c00e80190e29 0x2cae14086289653 0x18fc32185c50ca5) (w 0x2cbe09e8320965b 0x18ba3a1c7430b85 0x10fc0644b318c3e 0xf8c4694b338156)) (q (w 0x1cf42d443e187c2 0x1d1c2e14b358dae 0x2ce6464814e966f 0x2cee16082c70d65) (w 0x2cf62e4823b0ab9 0x7400980190e4d 0x240c3184b3f910e 0x160c4524b418dba))) (q (q (w 0xde25a2c58b1687 0x2d041bc4b478dca 0x2d2659289569683 0x5425a5c45508c5) (w 0x1a2458e4b4d9536 0x26de4db8ade963b 0x21425a7c4070a25 0x18145a24b518b06)) (q (w 0x2d4e30b89d6968b 0x19145aac5c50c75 0x2d661b8863e96af 0x1b5a5adca0d06f1) (w 0x2be25aec4dd09ae 0x2c1257cc4bb01d2 0x158a582c8bd003a 0x29da2b1c5c7075e)))))) (q (q (q (q (q (w 0x24e42894a779206 0x2d7e282887a9273 0x144a5b0c13d1259 0x12fc2894b638972) (w 0x2d9e16b80c896cb 0x22d400e80190e45 0x1b74473830896d3 0x168448b837e96d7)) (q (w 0x156c15a823e922f 0x1a145354b6d8ac2 0x144c498846494d7 0x2dc6481862e96df) (w 0x18fc31d82b90ba9 0x2dd649b851296e7 0x2dde289891d0c59 0x18f25bcc6170c59))) (q (q (w 0xb7416b827906d2 0x2df62e58a0496f7 0x2dfe16b80a90191 0x2e062e683710c79) (w 0x17ca5c1c0a50185 0xc8c4284b7b96f6 0x3a44f44b859046 0x2e264aa8512970f)) (q (w 0x109c4aac9550a31 0xb6c16a82789717 0x2e362e285f1158a 0x24bc2d1839711a5) (w 0x2d3c28c48d391d2 0x2c5e58b82d2969f 0x2e3e1ad8229060d 0x5425c8c57f1045)))) (q (q (q (w 0xbc06443c7878e 0x17142f8402f8196 0x2e56164837e9727 0x182a5cbc4fb0901) (w 0x2e6e4978b998eb2 0x3b42354b9d962a 0x3442ae4b9f8732 0x280a5d0c62b0ab6)) (q (w 0xf4c2664a0380be 0xadc05944cd89a2 0x1dda268c1bf037a 0x23a45294ba38dee) (w 0x48409386f0974b 0x2ea63bd8632974f 0x18ba234c97b08d1 0x24fa5d5c9eb0ef6))) (q (q (w 0x11325d6c48d0256 0x1545564baf80fe 0x2ec62d58548955b 0x11ca5d9c5f708e5) (w 0x121248dc5131236 0x27543bb4bb58262 0x156412149d58c2e 0x5a25dbc061056a)) (q (w 0x4c42434bb980fe 0x2ef632286149777 0x121c24284190775 0x2f0603f86f0977f) (w 0x1e40f0812702cd 0x2f162b988249787 0x2f1e0b1805302d1 0x18a25e4c12b02c5))))) (q (q (q (q (w 0x25406647418e82 0x2f362c2882a9797 0x2f3e2ad80bd0ab9 0x23142dc89eb1751) (w 0x20bc1d3870e8b73 0x3fc03f815e9753 0x2b4e15c8ad297a3 0x2f4e09981390de1)) (q (w 0x15825eac0fd0de1 0x1741214bd7847a 0x27964f2851297b3 0x1e1408781130cc9) (w 0x2f525edc6f5079a 0x6bc0cc4bd5820a 0x116448d41a7834e 0x18a20d7c4b109aa))) (q (q (w 0x167c475c9fd11d6 0x2cae595837e97bb 0x185c5efc9130c5d 0x127424f846497c3) (w 0x7cc0fa8306893f 0x2f9608a847497c7 0x2f945f3c99d0c15 0x260a5f4c387070a)) (q (w 0x2fae1c1838701de 0x2fb630588e70ead 0xb9c17a4bef8612 0x39c0e4896c97e3) (w 0xb9c3d681770f9a 0x12a4242810b1092 0x2fd630b86f697e7 0x12a4242812b17e5)))) (q (q (q (w 0x18144194bf38c22 0x1f325f9cbf317ef 0x7544368bf982ee 0x72c4364bfb80ea) (w 0x218c5fd87ac90db 0x2fee1c1848b091e 0x12ec432c8650295 0x2a925fec0e90396)) (q (w 0x191c43d84c30392 0x1f345fe88630a5a 0x21241c181a102ee 0x129c25484850216) (w 0x2ffc09587ac97ff 0x2fee2548bfb090a 0x24024dcc0831371 0x30062548901891e))) (q (q (w 0xe0c0858bfd17f1 0x1b945254bfd8f5a 0x11ac032870504c2 0x75407484bb10da) (w 0x12241dd80bd17f2 0xe0c60087ad17fa 0x206c5f984a907ae 0x21b6424835d17f6)) (q (w 0x21b4431848b17fd 0x292c5d687ac9497 0x219a436c86d10c6 0x180c4398a4b8af6) (w 0x123c30a864517f7 0x2fce436887b17e6 0x2ffe5f98bff0f59 0x292a600c6890295))))))))) (q (q (q (q (q (q (q (q (w 0x2d5c5fd4c038c06 0x21ec25483d70776 0x2ff4244486d90da 0x2ffc245886310da) (w 0x2c52436c4a917e6 0x1c244978bf38972 0x2ffe0ea814a97fb 0x20cc602c0ef08cd)) (q (w 0x2f94384892f0c0a 0x217c1c18387070a 0x3a425d846a980f 0x136c1ae88f89813) (w 0x73c07981849817 0x1c1434981770f9a 0x18144198bf30972 0x11a4559416b82d6))) (q (q (w 0x1f341c183870986 0x287431744699066 0x1ddc3b38377143b 0xb9c37b874d0dbe) (w 0xd7430b8389070e 0x14ac5d78168981b 0x3034419833303c6 0x191c325887b10e6)) (q (w 0x303e2db8bce975f 0x5ac4314c118c66 0x21b460387ad0922 0x3cc2344c139092) (w 0x14b2234c8330f9a 0x11a40f480ff175e 0x218c302817d0702 0x301c3d68c1302d6)))) (q (q (q (w 0x12a41e983d71092 0x2f920b5c86d094e 0x2c520bec387070a 0x173432044698986) (w 0x190415d81c28953 0x21b65cd8bf28b9b 0x2ebe3a687570c15 0x217a609c57f10cd)) (q (w 0x16144394c1597ca 0x3066223852e982f 0x185c1ae874d1361 0x14a40e3864910f6) (w 0xb9c1c483870a56 0x24bc2348bf89363 0x2fe643b860b0eb2 0x2f9c23a416b82d6))) (q (q (w 0x30765f384709837 0xbfa058c0b10385 0x206a60fc32f042a 0x21b44314c218b16) (w 0x30963a689ee9847 0x309e1c4838705ce 0x11d2614c0db1305 0x3082615c387070a)) (q (w 0xb9c5fa4c2d8106 0xcbc324883310f6 0x162c2c2881b10e6 0x1d645fac389070e) (w 0x4a617c8490c16 0x161443984410876 0x30b40af8c2f0a5e 0x261406d84d310e2))))) (q (q (q (q (w 0xe0c1c3838508e2 0x217c0f18c2b0216 0x30be0b58c23175a 0x182c3ac892f08d1) (w 0x30bc1c081730f9a 0x12b45ce4be797ce 0x30be27a8640973b 0x4c1c04c318b96)) (q (w 0x30d621d8c33803a 0x2f9a541ca8305e9 0x3cc17a4be7973a 0x30d62208c34986f) (w 0x1902058c4f70161 0x141c3204c3989f2 0x181c4194c3b8b96 0x18a42cd8548987b))) (q (q (w 0x181c5f58832987f 0x2f9e5f38c130f5a 0xe0c1c380e91305 0x1bf44728a9e9307) (w 0xe14247846310be 0x52a620c383070e 0x106424348f591ea 0x23d423a4c43890a)) (q (w 0x311622285f491eb 0x57a49fc48b127d 0x2a0a623c1e1010a 0x31261c1838701e6) (w 0x2fda625c1ad0c7d 0xe1c30b874d05ce 0x2dac1bc4c4d8712 0x313662686fc989f)))) (q (q (q (w 0x3146301856b10cd 0x21cc5ab8c5390d6 0x313443d8c039806 0x2d7a62ac86317e6) (w 0x218c5f98c55189a 0xb341be4c4d90be 0x21dc626884898ab 0x180c4334c4d97ce)) (q (w 0x274c2698c0298af 0x21dc1c28a9f10f6 0x2fcc37e88e517ce 0x30d254fcc4d10c6) (w 0x30d64c68c0390e2 0x26c2626c3470c7d 0x309c43984ad1806 0x2fdc4d8c617181a))) (q (q (w 0x15f440d4c598922 0x180c439833510ce 0x21ec3238c350c2a 0x1b2a61ac49118b2) (w 0x13e443d86171746 0xb9c1c4838709a6 0x21dc61a8a9e98b3 0x30d6424816b17ce)) (q (w 0x30d43028c591065 0x2f9c43b8a9f1092 0x316e1ae862e986b 0x305223cc11508f1) (w 0x30561c383850916 0x11e61c3838508f1 0x27ac23c84f310bd 0xe241c382e70c02)))))) (q (q (q (q (q (w 0x11e65fb84d30c2e 0xe241c382e70c01 0x27ac5fb86018c2e 0x317e2c4887298bb) (w 0x31865f3860510ed 0x305463089b11065 0x5ac424847918ba 0x1eb454f8be710ee)) (q (w 0x13c4625416b986a 0x24840be447995ae 0xe1c077847910be 0x30d43d688490706) (w 0x2a7c0b5887b0c8e 0x24820b5cbe710ee 0x122c42f817d01de 0x5ac0bec383070e))) (q (q (w 0x30d43d688491066 0x18145f38877153e 0x14c20b5cbe710ee 0x17c242447983ca) (w 0x10ec00c49218902 0xec424149b18882 0x2a7e11c85608763 0x2f9e40d858318ad)) (q (w 0x30561da85610472 0x158402e848b090d 0x30544354c35876a 0x14b260ac16b18a2) (w 0x173c31d4c4b83d2 0x77c29684c90032 0x313400a887102fe 0x68c2964c4d8c8e)))) (q (q (q (w 0x191c62684a70c7e 0x19b20d1c4f902d6 0x315c2ce8bf30972 0x218c5ab88730cdb) (w 0x2ff44e94bf38346 0x2fcc2698bfd870a 0x305442f81a310c6 0x2fce26d8bfc8347)) (q (w 0x192c4398c0d17ed 0x2fce43d8bf310c6 0x134c626c1df0a59 0x118c4e987cd095a) (w 0x218c4bd89eb08d2 0x1814419870f0c02 0xe140d1887b17e6 0x217c4248383070e))) (q (q (w 0x5f43d641a3982a 0x20cc38788630922 0xc220bec3850c0a 0x1806173846986ba) (w 0x30120bec17d10bd 0x21ca5f9c383070e 0x219c2e28c058af6 0x21ec628c6031742)) (q (w 0x30420bec17d18af 0x5f40d14c1186ba 0x2fda0bec849182a 0x1c40a741a397e6) (w 0x5f60be8c5297e7 0x28e1aa80a30385 0x5825f7c5f917dd 0x30561c183871852))))) (q (q (q (q (w 0xe241c382e7175d 0x5f44368876975f 0x134c3658b5e90db 0xab615680ca96bf) (w 0x2a7a62ec2e70ded 0x15cc4358a9f876a 0x2fa442f858b1036 0x182c4ce8c2a98c3)) (q (w 0x30ae085812f10be 0x3054610c07d1841 0x31843d681e31856 0x14bc4d88872982b) (w 0x57c4388bf50b0a 0x36c5ce8c2b03c6 0x134c3ac8383130a 0x182c3ab88e508e2))) (q (q (w 0x3054246885f070a 0x21dc5fc8c610f5a 0x218c424816b02fa 0x1eb4610838710da) (w 0x21dc424816b18c2 0x12b458a416b82fa 0xd5408581be82fb 0x7440388379029e)) (q (w 0x31841c080910f1a 0x77c0cc8b5f1492 0x1d5c37286891206 0x2fa4305885f0ec2) (w 0x119a1c0c84902d6 0xe0c1c3838101b6 0x2fac3ac8833125e 0x24bc0be43818c16)))) (q (q (q (w 0x5f630583810eb2 0x5f60be89830f99 0x21ec30b8baf1879 0x219c2c288730c92) (w 0xa4c49243818afe 0x185c0cd819910f6 0x31644c88baf0f9a 0x2e740b588710fe6)) (q (w 0x15cc435858510e6 0xe0642482e70702 0xe0c1c080db1309 0x5f43d6848d10be) (w 0x78c2bf8867187a 0x250a0bec17d0f5a 0x21ec1c0c6171226 0x14ac29984d30c92))) (q (q (w 0x21b600c8c028f1b 0x362492c75f0c15 0x304a4c1c12501f6 0x6461949b18c0e) (w 0x1fd63fa837e96bf 0x21b621d887110d9 0xec2438c87116bd 0xa5c2d943b1825e)) (q (w 0x2d7e0e4814a8b67 0x2e761c183871851 0x2ebe22084c90f19 0x5a45fa8c590a59) (w 0xa4c22380a1185a 0x6645d7878d0336 0x12b407987cd03d2 0x1d644978b1508ce))))))) (q (q (q (q (q (q (w 0xe1c5f5860b0f5a 0x2e74419816b0706 0x286424817d1362 0x305a0bec35d06ed) (w 0x105432040a18142 0x13b4438478d8826 0x1b324d8c4f710e3 0x185c6134b158dee)) (q (w 0x2ebe62487cc973b 0x21ca5f4c4ad0992 0x191c325887b181a 0x2fa462c852897eb) (w 0x28443b82e717ea 0x77c2954be99092 0x2fa45fb4bf98992 0x18025f4c0a110ee))) (q (q (w 0x131c5d74c03822a 0x13e423c4c13895a 0x2e765ce887a88f3 0xe1c3d680ef1505) (w 0x20cc17384ad0706 0x7a45d74a839092 0x20cc17384ad1506 0x14a429886051092)) (q (w 0x28443b8be91362 0x2a0e5fa8bf69363 0x28443b89b11092 0x2ebe4368c5e9363) (w 0x12ac41982e71825 0x21245d7860517d3 0x26c4050887702d6 0x2ebc2098870975f)))) (q (q (q (w 0xcc45f448719362 0x28443b84ed02d6 0x1854438881b1092 0x212454180a110ee) (w 0x2fea0b5c0a110ee 0x28443b816b10da 0x2fec43b416b9362 0x26c40b584410142)) (q (w 0x21242458c0682d7 0x21dc0b584910f5a 0x19b443140a18142 0x19145ce416b8142) (w 0x212430288330972 0x5ac43980a110c6 0x185419a8be682d7 0x3144629416b82d6))) (q (q (w 0x217c5fe84db10f6 0x5ac0508863091e 0x111404b80cc82d7 0x181447088328cdb) (w 0x1eb40d187050cde 0x308a0b5c84902d6 0x2860b588770142 0x5ae43787ef162d)) (q (w 0xde20d1c1fd0a91 0xca418f4849839e 0x21ac40d886d846e 0x21be05085730b16) (w 0x97a438c237063d 0x7a40b149b1846e 0x2c5e1b783209507 0x21be43781290141))))) (q (q (q (q (w 0x2ebe3018b9d90ee 0x292a5f3c70f10f5 0x27b443d4a4b975e 0xe1460e80a109b6) (w 0x19145f34be9870e 0x315a5f3c3850c2a 0x21ac5f384b91882 0x21cc5f488770ad6)) (q (w 0x21ce5d788671496 0xca443b85811035 0x2844398a4b865a 0x282439cbaf10ce) (w 0x4c418e4a4b9496 0x285c05e83ba97cf 0x4c424284870832 0x21bc43b80a1091e))) (q (q (w 0x217c5d788671496 0x284098831f10e6 0x217c5d788671496 0x192c602485f90e6) (w 0x28419684910c2a 0x217c4318baf10ce 0x78c0b1485f973a 0x21ce02b8bba90df)) (q (w 0x23c2525c1e902bd 0x10ec5be4b9d81de 0xd225bec649079e 0x9e41a58baf86d2) (w 0x25125f4c2dd05ae 0x6624a2c3b5014a 0x27225fac4c9012e 0x185c4da89a90a1a)))) (q (q (q (w 0xabc2eb4bf786ba 0x2fee2298c1a855f 0x2ff61f4849d0799 0x23b625c861711d9) (w 0x301625c861716ed 0x301e07180f50cc9 0x35a609c4b914b1 0xd1c0bf40d581aa)) (q (w 0x15cc2c288ac81af 0x30561a1827882ff 0x2da645a801316d1 0x188c014866517f9) (w 0x305e179862505ea 0x2592364c6c905e9 0x35c0de4965824e 0x306e249816281af))) (q (q (w 0x20410782d904b9 0x308e14186289843 0xaee15d84230ba9 0x23a44b48c2305e5) (w 0xc2c02684748bab 0x1d843ab86d511ca 0x1df4608404d8232 0x136c46288030daa)) (q (w 0x304636989eb08a6 0x1ab433d82f301ed 0x18641c884d9039e 0x119423185110a32) (w 0x202c25c84330df2 0x24dc60888130c8a 0x1b4c36a8969125e 0x2400181f50d9a)))))) (q (q (q (q (q (w 0x201c3f781f703e2 0x7d4179400388a6 0x12e4288400983e2 0x171440587ef8866) (w 0x18f426988c51006 0x114c33388130c7e 0x201e5f1835503e6 0x27e63f389f90011)) (q (w 0x76c3f3899f0f85 0x7d419681630c0a 0x12143fb499f83e2 0xd744e484d309b6) (w 0x7d40f9899f0fd6 0x114c612499f8c2e 0x267c24787f70972 0x267e0fb81f50c2e))) (q (q (w 0xdf403281c702c1 0x239c35486dd049e 0xb3c4d7835d0da2 0xcd419687e30fd6) (w 0x2f8e0f881f503e6 0xb3c3c180850fc5 0x36c4cf4c1185a2 0x1f9c4bc8008933f)) (q (w 0x58c0e3860512f3 0x22611cc1101b6 0x1f9c3f1824f0d4e 0x7c40f98333066a) (w 0x1a9c3068c228d4f 0x191440580651822 0x28aa353c99f1026 0x57c0e384330972)))) (q (q (q (w 0xccc4bc46138c26 0x184c0b08165038e 0x1f9c10a87fe8c27 0x98c3e180f30af6) (w 0x1f8c19a815f03ce 0xafc16882cf0f06 0x191440586a70c26 0x85606d899f1026)) (q (w 0x202c4098be310dd 0x1fec248864b0c8e 0x1faa10ac0db042a 0x93a309c1290d16) (w 0x20c36887e30d52 0x4843f581ef0616 0x7c40fa81f30252 0x7be02980650216))) (q (q (w 0x4ac3fb84db0c25 0x19143fd88130c2e 0x7bc608880b0c96 0xa0f7c1f503e6) (w 0x7d40f9830b0286 0x2419987e68007 0x1fec24881e302d2 0xc2c36689690006)) (q (w 0x4a409587eb0fee 0x7bc08581f503e6 0x12e45ba86c68007 0xc10a41ef8012) (w 0x12fc4eb400381b6 0x32c0c880c6842b 0x6461aa8310818f 0x2b9a199c13f12b1))))) (q (q (q (q (w 0x2c7c0a8461386aa 0x1a1c492468b8c16 0xc62354c14b0d4f 0x1ffa3c1c23106d6) (w 0x181440786070afe 0x24964a084728f87 0x25124a0c5c50c79 0x271c317494580f6)) (q (w 0x136c316495986ba 0x12e447f49798c2e 0x2c7e324863e933f 0x2a825bac4350a31) (w 0x30462ae8be38836 0x308e096807d02bd 0x1f0c3f389690011 0x1f0c00487e6984b))) (q (q (w 0x30a66088754984f 0x1ffa615c5c5179d 0x30945cc4c2d8c06 0x30f633388129867) (w 0x12e4314859d1859 0x1fec3238a0a9883 0xd5433787711882 0x199c4f180091026)) (q (w 0x31063e187e703e6 0xc4728937100d 0x2452186bf0d8e 0x12e43e187e703ea) (w 0x290e2e28ba0900f 0x15ac30b88031026 0x1ffc51286fd0e9a 0x114c0fb81f50c06)))) (q (q (q (w 0x191461e48038972 0x30f63e187e703e6 0x204c624c3551415 0x201c3fd866713c6) (w 0x7cc620880b187a 0x309a403c7c30fce 0x30cc4074c278cde 0x1b32403c807187b)) (q (w 0xbe2403c807184a 0x1f0c3f381f103ea 0x3096248861485f3 0x31066198603101d) (w 0x1ffc2bd88031015 0x185424887fb1882 0x1fac619880f065a 0x1d9c5294803900e))) (q (q (w 0x204c40586170e9a 0x7dc0fa86470c96 0x12e400182f8900f 0x203c22988070ff6) (w 0x203c61688031866 0x7d44b840039866 0xe4c3e187e703e2 0x3bc22986030ffe)) (q (w 0xc3d187c30fce 0x203c4ad8a9083eb 0x1f9c00187a303ea 0x8dc61440038f86) (w 0xbe625b843083eb 0x14ca218c95b05e5 0x187437b48038826 0x2a466138770901f)))))))) (q (q (q (q (q (q (q (w 0x1fea4fcc7c313f1 0x18fc26984f103de 0xc3fb89f906aa 0x1faa0f7c7c30fce) (w 0x42c1898355061a 0x13c456b86150c7e 0xc3fb81f30916 0x75450787a293f3)) (q (w 0x239c4fc87fb03de 0x1f0c3f380090d7e 0x7be32280030fee 0x185419585830fc5) (w 0x1fac25c87fb0916 0x239c3b8866715be 0x7cc00486bf0cde 0x180c3ff80030fee))) (q (q (w 0x7bc40987c30fce 0x12e454886248007 0x185c001864b0ff6 0x1892001c1ef1026) (w 0x27e20f7c6170ee2 0x185c3fd8813100e 0x151c31184b908ba 0x180c3ff859d0c52)) (q (w 0xc40581f703e2 0x1b1439786bf11ce 0x1f9c004866f0ee2 0x111c49a40038f86) (w 0xe0018c3c8013 0x14da0f8c85f0f59 0xe2436c41f38712 0x11761c486da83ef)))) (q (q (q (w 0x16ca1c4c3890dcd 0x2fac0f8453787fe 0x16ce09d89448a8f 0x2ff236cc1eb17e9) (w 0xca461146db8b1e 0x1cbe26088d28dcf 0x2df23d1c015177d 0xb2c48b47ad87b2)) (q (w 0x1f8e0e58af88f87 0x226044800d0115 0x22e22883cf089d 0x16e21f0c4c107c1) (w 0x160444e444f89b6 0x162c5e244518aea 0x1f9e03a89ca8b73 0xc14332845d0e99))) (q (q (w 0x23341d483a7022e 0x2394481847108e6 0x27bc00183010142 0xc162298393072a) (w 0x114c18283b908c5 0xee610382f6860b 0xbea3f5c6491831 0x43c23a47f792de)) (q (w 0x14b23fdc3a708b6 0x289c4f447ff892e 0x201e2fc85ff0c4a 0xc169816b0d75) (w 0x10cc2ce874082d7 0x202e4508b288d77 0x97a409c10f08e5 0x42242fc07d046a))))) (q (q (q (q (w 0x1392084c015001a 0x11d2272c6af0e2e 0xbbc18546af874e 0x291c2314717822e) (w 0x234e474892f0982 0xc32a867b01ed 0x19560818bb881ef 0x19ee09280fb02c5)) (q (w 0x245e2c2857f1145 0x1cd24a2c5d10c85 0x2fda4e5c1270242 0x200c29649e985ce) (w 0x45c08c80f69007 0x132429749ef822a 0x1d6c30549f98882 0x291e0e88b948eb7))) (q (q (w 0xb9c548cb6b06ed 0xa4c60a4af986ba 0x25440cc819b056e 0x12408e4293837e) (w 0x120a08ec309060e 0x121215bc05300ae 0x2fbc3174b29826a 0x137c270895696d7)) (q (w 0xba446f4b7d8006 0x110c21e801291bf 0x28fe0018a3e972b 0x1962005c0030015) (w 0xc33246598006 0x1976001865c8ccb 0x1aca331c0030cc5 0xc35a46b38006)))) (q (q (q (w 0x1ac600186b08d6b 0x9a2330c0030cc1 0xc3c242698006 0x218600188608f0b) (w 0x2d2208fc003023d 0xc4ab4b498006 0x2cee0018b3a92af 0x2f6a4c5c0031315)) (q (w 0xc3644bb98006 0x2f6e0018c168d93 0x21e2001c003180d 0x8b25f5c0f901fe) (w 0x1aca5f7c6630d46 0x3bc4fd4bf58cc6 0x2ff62ec85f097ef 0x1a7a5a3cb470ef9))) (q (q (w 0x59a603c2090cc6 0x12bc5b74c15810a 0x6439a44af89aa 0x305e44a801d0026) (w 0x2cea60cc6650799 0x308e1bc837f06ae 0x12125b2c1cf16c9 0xcc12d4c27826e)) (q (w 0x17e44c84c2984c2 0xa540cf4c2d8dfe 0x7ec5204c33852e 0x30f61928ad49483) (w 0xbcc17a8029180d 0x86e10d8548980f 0x310627083a508e1 0x3da08dc6590235)))))) (q (q (q (q (q (w 0x135437a40f7819e 0xa7c2e14c5189b2 0x315e195831c98a7 0xc2262cc3911831) (w 0x28c262fc2e7022a 0x1d843ac866f125e 0x21b6098886c9463 0x31862ae80610ab5)) (q (w 0x4c418f4c638b32 0x185c26d830498cb 0x319e11289e2860b 0x255a479c61711e5) (w 0x18f445e4c698b42 0xc6c5ec831c98d7 0x31b61d1855e97b3 0x2a1619083a31509))) (q (q (w 0x31be18585ff17c9 0x1b32638c0ff02bd 0x185c42089e3174a 0x2e964508605116a) (w 0x225432584470bd9 0x31ce2cb8599179e 0x22e463ac58b1051 0x9c417082e318e6)) (q (w 0x16c4f3427184ee 0xd7457342e180be 0xafc2ae823710ae 0x16645e788b904e2) (w 0x22f4309864285c7 0x2f3c45c82bf05c6 0x161445a42e38b32 0xb8c0eb879905be)))) (q (q (q (w 0x9c42cc8bcf1172 0x166440442e3912a 0x1d5c36a8a768c27 0xdda53bc60b0ec2) (w 0xafc2cc864306aa 0x31cc0be88bc98e7 0x31ce3b086e5057e 0x1b5408a8afb17c9)) (q (w 0x2bee3ab88e50ec2 0xd541ae86431179 0x31cc3054c778b32 0x31e62458aa098e7) (w 0x31e454586031749 0x156c45e821f04aa 0x22e45d0855d18c6 0xf642cc8c7718e6))) (q (q (w 0x215a171c2e304e2 0x9c41718ba58c26 0x1664030855c85c7 0x31ce28282e298c7) (w 0x31cc45e835d14ed 0x157410f82e309a6 0xb9c4e44a778b32 0xd7430288410c2e)) (q (w 0x87c53b88b901a2 0xb8c26985990aba 0xf646318aa1174a 0x16642ad427184e2) (w 0x15cc455427184e2 0x22f253bc27105c7 0x228257ec35d15fa 0xd5457e4ba58c0e))))) (q (q (q (q (w 0x15bc4554afd8b32 0x1664323895c98c7 0x9c42b588aa92bb 0x31ce30188a084e3) (w 0xdda138c8b904e2 0xc36d493b9276 0x188c56f822b0b7e 0x278c317894305ea)) (q (w 0x239c481896911d2 0xb9c1bb86dd0dbe 0xc7a63dc61706ba 0x42c1904c7d8252) (w 0x7541be4c7f86aa 0x6ec31c89509903 0x49c062815f0316 0x1a743584639814a))) (q (q (w 0x186425986209907 0x282e1b78a0a990b 0x46a643c13d0911 0x1ad43a34c8981c6) (w 0x9c653b82709917 0x20a4301857d1141 0x9c42f788b50656 0x31aa53bc5970b32)) (q (w 0x31ae2cc835506ba 0x210419a8a4f0f75 0x185c3114c8d8662 0x19bc45e8771191f) (w 0x1eec44a88e112ba 0x15f44148335191a 0x180c42088a10b3a 0x22d453b88570c0a)))) (q (q (q (w 0x165c2cc82710bde 0x134c50889d292bb 0xe9c22788bd0c76 0x12e422984331156) (w 0x123c44a8887179e 0x9c42f788b50922 0x257430a85970b32 0x18145278840889f)) (q (w 0x2846635844f0f76 0x317c1c9887d0d99 0x180c42088a101de 0x225424588870c0a) (w 0x185422787bb1422 0x22aa227cc6b12ba 0x20a4309895d8ace 0x22d430188a10afa))) (q (q (w 0x165c2cc82710bde 0x318a227c44f10ae 0x191445a8599179e 0x2f244434a11889e) (w 0x146426d80db038e 0x24dc25c851111ae 0x183425c8adf0ede 0x142c32885f1084e)) (q (w 0x165c2cc8271089e 0x18144208a11117a 0x301a307c44f0c1e 0x319c17a8309019e) (w 0x286c529822b05ce 0x19bc36a86170cce 0x23cc3bb88e90efa 0x87c3334a1186ba))))))) (q (q (q (q (q (q (w 0x1664309855d10ae 0x1dc436a895d1437 0x22f430b8a5312bb 0x22d430288410c8e) (w 0x113c30788950c96 0x29dc2be882894ef 0x2254227864b116a 0x20a2307cc730c1e)) (q (w 0x15f430b862312ba 0x191c45a88bd0b3a 0x228452788950c96 0x113c30286031082) (w 0x118a227c60f0f76 0x3bc43e460f88a6 0x24e649c837e9143 0x1d8a4aecb4d06fd))) (q (q (w 0x45436588f911fa 0x289c512476386ba 0x289e10182f291f3 0x119a53bc05b0775) (w 0x4340a54b4d8726 0x13742df862c9793 0x113c2b988b898c7 0x1d7c49b8b0898cf)) (q (w 0x165c5c984270c16 0x75422788b904e2 0x142c3278c671156 0x2e4e3dd844f116a) (w 0x221c54f80b313cd 0x22ac3098857022a 0x7440a7810b18ce 0x149c223879900e2)))) (q (q (q (w 0x9dc2cc85f10a3a 0x1924138859707b2 0x3bc1c9887c84ef 0x149e2598b4a8a3b) (w 0x1a2413b47998726 0x22d444a860b0ec2 0x1ce213bc44f1172 0x198c59d48878cc2)) (q (w 0x10e637d84389697 0x1eec5c9827718e9 0x16642f7844f1172 0x9de45a82710b2e) (w 0x1bee227858b1171 0xa8c35a47bb9052 0x31ae26086209727 0x1972639c4330a21))) (q (q (w 0x273263ac6b10446 0x323628985170962 0x324608781130cc9 0x2a82649c3230639) (w 0x21c41dd4c9580be 0x32661658376992f 0xde264dc38f1309 0x12dc28c4c9d83aa)) (q (w 0x11c0228c6e896f 0xd643594045822a 0x161413b404786be 0x234a13bc44f1172) (w 0x87c1864c9f88a6 0x22e42bf8ba49943 0x2fb450d4ca3889e 0x1bec4148c671156))))) (q (q (q (q (w 0x328c420844f1172 0x13e463b89e29437 0x225430587610daa 0x184c42b8ca31082) (w 0x113c45c86fb1052 0x286c45e855d043e 0x1bee2cc8c671156 0x1462414c08318e1)) (q (w 0x197244ac4bd085a 0x9244f148bd8232 0x2c33f4a1b86ee 0x75c62a400b823a) (w 0x30dc2ff8712823b 0x22e430982e28cff 0x2102171c7bb089e 0x9dc06d810117e2))) (q (q (w 0x22e430587610cde 0x156c4554613889e 0xf642cc8aa10ae6 0x25921ecc44f1172) (w 0x184c1ec807d0926 0x215c3dd850b04ee 0x9de37d844f05c6 0x2e942f885791169)) (q (w 0x19fc28c8841084e 0x165c2cc81cf0976 0x1bec22788b904e2 0xf6607a865c84e3) (w 0x87c2b9855d1155 0x2bf4651884113c6 0x24dc13887db04ee 0x1d7c36a866f125e)))) (q (q (q (w 0x215c30587610eb2 0x113c45c859905c6 0x19941d6847484e3 0xacc12142779922) (w 0x2c5c1b781c300b2 0x2c5c3f042b383be 0x13e415942e38f96 0x11c42068b788567)) (q (w 0x114c5a6444f89c2 0x166627c87ea8b2f 0x184e1b786490c81 0x1d6a320c5c509f2) (w 0x188a37dc4b30c32 0xe5c23145a58b4a 0x1c4e30d8622872f 0x119c23a83bf0299))) (q (q (w 0x155418643bf88a6 0x5423edcb6b0f77 0xe941e648418392 0xbea42bc3851922) (w 0xe9460c48ab840a 0x164c3a648b5872a 0x3d464448b98b2a 0x18741e6496583e2)) (q (w 0x46e0f8811a95fb 0x156a5d2c0a500c5 0x1b5c0f94bed8b8a 0x130425986f49833) (w 0x46e067811a98ab 0x22d202cc0590485 0x190a45ac3910752 0xc6a633c1c30846)))))) (q (q (q (q (q (w 0x17142ae4c7183f6 0x29e608b8a7898ef 0x28d213cc27104f1 0x9c41a54a3584e2) (w 0xa4613882908697 0xdb2502c2711409 0x9c4576436d84e2 0x1dae138876a95db)) (q (w 0x62009c2710025 0x9c400e401984e2 0x2e361388b8c803b 0x2fa25bdc27116f5) (w 0x9c45ca4be984e2 0xa4e1388292972b 0x1d32138c2711481 0x31dc4024a4185da))) (q (q (w 0x32260fd8815101a 0x1d12520c61b1481 0x4e418c4ca38026 0x329e1ad86b2994b) (w 0x132654c92f1449 0x32b60018cab85ce 0x328a48ac9150d5d 0x1522651c01d0032)) (q (w 0x1daa657c2110b5a 0x743784cb18252 0x2e045764cb38026 0x12a61b884a89703) (w 0x70a65ac37104f1 0x35e09380af01ae 0x32de41880ef0f55 0xfa656c4531959)))) (q (q (q (w 0x17e41794cb98122 0x32f635a845c9977 0xbcc603827d06ed 0x1ecc0778838997f) (w 0x330e65d86249983 0x8b2662c1d10f01 0x198c1ad86a30d5e 0x11d2351c3090616)) (q (w 0x70a663c1190752 0xdc42e64cc98576 0x1ef407788428b9b 0x1e8407987a89997) (w 0x77c2974ccd9446 0x334607787b4999f 0xdc44a24cd39076 0x17362e68aec928b))) (q (q (w 0x33560ed81e30fa5 0x335e0ed81e10f01 0x2ad266cc1db0f8d 0x1cd255ac27906e2) (w 0x9e266dc0f901fe 0xefa66ec2d505b6 0x1a6c1044cdf822a 0x33860718c068d37)) (q (w 0x338e1b5836504f1 0x2d52672c1730525 0xafc4b04ce78c92 0x81610282f292c3) (w 0x118a4b2c0ef12c9 0x646594ce998aa 0x8b6150822c9967 0x337a675c71714f2))))) (q (q (q (q (w 0x1d5c344892f11ca 0x57a66fc7610eb2 0x3392676c07d024e 0xe5462c4ce58242) (w 0x384076866498b3 0x33c61c18c5899df 0x16f43174cf388ce 0x339600d8ce48b7b)) (q (w 0x2022407c45d101d 0x57a67ac7551432 0x33de06d80f319aa 0x14ba67cc28305e5) (w 0x28ec13c4cfb8876 0x2c4c1bb4cfd99c6 0x215e42b847099ff 0x3406614821d04b5))) (q (q (w 0xe4c62c8665101d 0x4a4437480f872a 0x1fa4302881090df 0x4e4099887898b3) (w 0x304660885609a07 0x34163ef80e90f7d 0x341e0f4849102c5 0x34262a48537007d)) (q (w 0x342e41e8a431085 0x65a15dc2bb0381 0x7543d44d0d8136 0x1b9e0ed86e69a1f) (w 0x27743168c0f1079 0x3446038879c93bb 0x344e090812710f1 0x1d4268ac5c90ab9)))) (q (q (q (w 0x110c3a84d17898e 0x2ebc13c4d19887a 0x2dd60eb8b74975f 0x14ca68dc0fd1585) (w 0x13dc3a84d1d888e 0x34862b588ae9a3f 0x302e26d8c0b119d 0x245622989151449)) (q (w 0x1a1c691c9eb077d 0x349636686d3125e 0x70a583c07b160d 0x4843944d278556) (w 0x23e647c86249a53 0x244603e81271221 0x2eba695c4b90609 0x48438a4baf8696))) (q (q (w 0x4041a582fe9a5b 0x34c632e8c509a5f 0x2452624cc490611 0x2e8c5984d338972) (w 0x233230fc61f05da 0xb645834b3186be 0x116022814e960f 0x702547c4b9151d)) (q (w 0x4546054ba382e6 0x31a62cf8c689a6b 0xa1c608800d0439 0x7210ec25f04c2) (w 0x18ba143c4c70992 0x9c2334d378546 0x29ac0a74d39829a 0x190a535c07105a2)))))))))) (q (q (q (q (q (w 0x7445354d3b8ba6 0x2d665ac8aec94d7 0x345a69ec4911515 0x13d43a84d178992) (w 0x9c468a4d3f89d6 0x270c4e94d4184f2 0x270e27083a50d96 0x59a67fc35f19fd)) (q (w 0x1a40a64d439a26 0x24a462f4d458226 0x157a494c35d11c2 0x8438a4d478b6e) (w 0x7443ce4d498cba 0x35362e78aa09a97 0xbd26a7c17310f1 0x19bc65f48fd91fa))) (q (q (w 0x25ec1df4d518dca 0x1afc36388e50d0e 0x17c0fa43bf91c2 0x338c62b4d538eaa) (w 0xefe08a83be98af 0x233a694c1271a51 0x26ae26d8adf1356 0x30da6aaca170719)) (q (w 0x19467b496f92de 0x35660ed88289aaf 0x98c12f82a90489 0x357610f830a9ab7) (w 0x357e26084b312ad 0x2b82443c8870b51 0x2b86173896f92de 0x257251dc3691475)))) (q (q (q (w 0x35860e8807105a2 0x33d46b1c36b0641 0x6e40644cf5846e 0x359619a8d3c8373) (w 0x8721dfc0ef077d 0xcac11b81f5155a 0x2ab627c8c4c843b 0xc4210ec6030439)) (q (w 0x290c42e4d6786de 0x96a6b5c8531ad3 0x351a6b6c1f903f6 0x320c1044d478746) (w 0x8ac1d68a149907 0xca40948cf6875b 0x329e1ab8ca69adf 0x2e726b8cce30641))) (q (q (w 0x7245cecc370ce6 0xcac4384c3785ce 0x35d624885309ae7 0xe7a6bbc0f30fc1) (w 0x4641d64d79801a 0x355e0858d56875b 0x285611183a91429 0x35ee20c84110a5d)) (q (w 0x2db26bec05b1541 0x19bc17d4be397c6 0x3606339814c9aff 0x1f7a056c0ad04f1) (w 0x15ec45f4d838976 0x1742b04d85914a 0x20842c0888e9b0f 0x1f1c2c387dc9b13))))) (q (q (q (q (w 0x17462e8855c8b0f 0x22926c5c5810f69 0x26744674d8d8a92 0x20fa4cec1150c16) (w 0x19cc17d4d8f98ba 0x9e413885d09b23 0x17461b4827884e3 0x1f4a4e7c2d7139d)) (q (w 0x87c6a34d938392 0xda61b48cb49b2b 0x70a65ac9031285 0x15dc41e4d9799c6) (w 0x366e2bb88ae9b33 0xc726cec4ed1965 0x4a40b34d9f99c6 0xcb45714da1865a))) (q (q (w 0x368e36f837695c7 0x32ca6d2cae3109d 0x19c0a74da789fe 0x36ae2bb88ac9b53) (w 0x223a6d6c56f1049 0x7a42994daf8b06 0x16246d54db18922 0x8ee11d8d629b57)) (q (w 0x257603a81c912b9 0xc426b1c57d0fa9 0x33245434db399c6 0xbca664c36f0252) (w 0x24ec17a4db583fe 0x20b26dbc2e706ba 0x21e26dcc8bf0b12 0x46450a4dbb80f2)))) (q (q (q (w 0x36f62c488be942b 0x21c26dfc4fb0911 0x4a46944dc18646 0x217e194885e9a53) (w 0x3da2ccc1e50b31 0x130c40340f783e2 0x22d61c288b4900f 0x31a206bc01501ad)) (q (w 0x76c1494c698b1e 0x12be22c84ae8527 0x187a002c00519d5 0x77431c461f86c2) (w 0x28fe5918a3e8c73 0x2c1a407c383101d 0xf5c06b4b0783ba 0x2c8e07c8ce481af))) (w 0x31cc0790c71 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1842008535035191302),(2,93702598165064096694992915),(4,77380144799408473028952209),(5,51509329287318229683920247373133037572),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(23,7674638256168252850309),(34,6937351691901245574968838457573383),(35,1819524075560099884),(38,13909236889828251287559),(39,84929621543246900267909127),(44,1035923583082487951),(68,92369178460297),(69,131956429430928),(80,1491011),(81,999887088273317903),(86,837764099563708551),(88,8301967182757513920662),(94,1121523314164293729),(99,62870636581021727692275848),(104,1121523314164293758),(106,999887088206897294),(107,8191286701821307068551),(123,15717068780757343856017412),(132,98966516703367),(141,1992356458997481521156),(142,1441205211233591313),(143,25994340335139282386731012),(181,18610368442077862137924355328336510980),(189,999920078253432979),(190,175930383720496),(191,16108011641),(200,136901479833663),(209,129757741613093),(211,8228238735114278961292),(212,72845455238512379174199438),(215,436899197472735254),(220,67405289149334536252956812),(247,28992069724),(248,548888),(249,222108194734179),(250,1040449173949063302),(251,218259904036963),(258,1387164214124494893),(260,10773348923201055662084),(261,10773348927599370608644),(266,549492487161643037),(268,828761848849604741),(269,1062975419295572101),(270,9187518997881305858217),(278,10847144917140509089798),(279,10847144912193109417990),(285,127005875363990),(287,819750800968704134),(288,1035927981531660455),(289,1035923583082487942),(290,1035927981531652230),(308,1769972931565568044),(311,12685050012),(312,9408879911371919401122),(315,8296352310013454361379438493581316),(316,102266259734690),(323,1013431426018943123),(326,1153054011731607725),(328,8301953676907440742550),(329,549711874340239876355876110484),(342,4564057206446336809721012212007047),(343,1144046262788145329),(345,77077507516117049029140630),(347,999917878961578119),(349,72544367756494956485935258),(368,76774980796214072717869191),(369,6125021676485269176348),(380,1585329197751574560),(386,572010485164728375),(391,215426352397781691466688806934),(392,136901949841561),(409,968375087236718727),(416,15385134030717125541914),(420,104466222637213),(421,851279847053607069),(423,1400667318371532822),(424,59380406648914),(425,8187715613),(436,140200551743650),(438,1148522920622260386),(448,69827109306423),(452,216060880781411),(453,887298196832829572),(454,896305396087570564),(459,1531279404817858637),(462,15302492357),(463,13691822212),(464,15302434948),(470,3800421137435417001991),(472,8191327264457945718919),(475,126458200178887),(476,11363649242107861958661),(477,126457663250566),(479,47832447229977),(483,10330541510782464761876),(486,15053020595190753755202),(488,923326993851793540),(490,932334193106534532),(492,14647012061239258005510),(493,986377388634980484),(494,119860593524899),(496,208930026954829),(504,1153054011731583152),(516,115465402853049207104331808),(536,66524010659876),(539,4169401060403909492753),(540,2271892347914856037619194541916176),(551,14094852773211485651023),(552,126459139006505),(558,224307217989731),(564,1396185707164614678),(572,9445881507353825247377),(573,170977615298580),(586,9445854485206170796184),(591,186923352809492),(593,126941712488478997090025498),(596,1153061708514443439),(599,436899197472735252),(603,1585320400517701664),(614,15034196124),(616,67102983767830900373586054),(626,311992929976338370547801489474),(627,311992929939422362203222278210),(644,9371954918370892693659),(654,229254952820761),(659,22817759300),(667,16108069005),(675,8120721461),(689,1085494518219399334),(707,1080956280015626268),(715,186923755429908),(716,1148550411231920273),(722,208915397386285),(724,13429734148748914294828),(729,1040449722765156487),(730,130307430383788),(732,15436415097),(734,14093884496544566591535),(737,13503521126143398363182),(742,77380661294707545201705110),(744,1148522920018280610),(746,1878051625705553965),(747,1144046262788145326),(748,1144045712428351662),(768,1396185707164639254),(775,186923151450180),(777,9408924975959052632247),(783,4685968444562810036279),(796,636378256888360177224578637959),(800,1148550411634614455),(810,65288783476248604302254213),(811,8191210140627708854419),(812,1769950938648330244),(813,136905305030680),(814,1787965337157812228),(815,140202498285725),(816,1751958533056086060),(817,1823994134176776196),(818,1842008532686258180),(819,1396185707164639270),(820,229254348840980),(821,1544804499364495415),(822,72845344589573134576918664),(823,3547445),(824,15237560078127449128986),(825,2531609),(828,3547409),(829,65289927187903518518485139),(830,2629943),(831,1531393204606640157),(834,3449113),(835,3514649),(836,3547417),(837,544953148775759880),(839,3318043),(840,3514653),(841,3547421),(844,3350817),(845,14315123785353289572356),(846,3252517),(849,3813849393540736296070471724484211554981560324),(850,3350823),(851,2302073),(852,544953148775776276),(853,3547433),(854,14352044320389790793794),(855,1540287703248683030),(856,1783483730447679532),(857,1819512527466643500),(858,1842030525603495980),(861,508962289740382240),(864,67076384022548),(865,131956428505129),(868,6247244621162274576897000062631940),(869,210015244501047),(871,3449143),(874,3547447),(875,14942340130748496445506),(876,8301958157414907936913),(877,15053034108739421585474),(882,3547457),(883,6752269525636653154439),(886,139654687866980),(887,3514697),(888,756685010740740136),(889,3252585),(890,14610298737421724516418),(891,1878068121400131634),(892,1945622115810689074),(893,991323),(895,67076048199709),(896,67076719362077),(897,572024230133874750),(899,23019339868),(901,1540278906014556182),(903,69825498636358),(905,25502253115),(906,1026900988382969956),(907,1396163716931960851),(908,1143994578694602878),(912,1720444883154165815),(913,1080944183911415920),(915,963850593599782998),(916,819735405523927094),(917,1035908187637710950),(918,684627416702812184),(919,27985223757),(920,3481959),(922,1008886589873487968),(928,486442092244631584),(929,14610325770565971460142),(930,810728206269186100),(932,3481969),(933,7969822190145161576581),(934,1860053722890649650),(935,657604719426961424),(936,1117012568181407864),(937,9150409303414520447096),(938,127006882062505),(941,8188272732),(942,8191327255110284394548),(945,572008835561480217),(946,9445818464106740195533),(948,279252317310844960),(949,9408668240540165488790),(953,3137845),(954,1035926876180766772),(961,828762948495548566),(962,119998505593084561080893444),(966,1153061706366836926),(967,139653278580805),(972,22817841243),(977,1035946675980648595),(982,1148550411433287887),(983,139653278580857),(989,93695846661227923003334678),(993,62128581353504),(999,125356540370998),(1005,7748648029807154386458399899836438),(1009,4685909895567288541209),(1011,83572547723273),(1013,77077913344508114605703313),(1015,193521630584926),(1016,125356406153268),(1018,8120565792),(1019,187470289600532),(1021,1540287703248216083),(1023,633900261816965561004399526040),(1025,9445746396616225054880),(1027,3422789652),(1028,130857387352233),(1029,1026940575633997924),(1031,69288585408782522599772922436403740678),(1033,12617996332616565071891),(1038,1148550411634270377),(1044,55616823422432118175875205),(1050,238718271262851104),(1056,1261023840260227080),(1060,175928370511901),(1061,1720444882952609847),(1067,56826646987983072070398316851113418756),(1071,824251651548455047),(1072,841831266974935051541877407748),(1074,3394507171931082637332),(1076,3394507171931082620936),(1078,1040449723704877209),(1079,8302007711856162185364),(1080,1040432681274646678),(1081,7969961814377993674887),(1082,118210788769887),(1084,1116972980930379896),(1086,229252738228244),(1091,277331515939669825596911108140),(1098,193520556679200),(1104,229252738228249),(1109,1387164214124453908),(1114,3911115115426409390098),(1116,227056332455986),(1118,119989097627488584571437060),(1122,1540287703718486098),(1123,12618036870511105556559),(1124,2892057),(1125,6936804533563372576901),(1126,210015244501054),(1127,188022797295638),(1128,6383316631413488566420),(1129,229256362344525),(1130,1720444882952806462),(1131,6174449684),(1132,1265563178176659478),(1133,28412966809682178847457288),(1134,108313439240333),(1135,169328750534681),(1136,169328482099225),(1137,1148536666665377990),(1138,3383639),(1139,3383607),(1140,3416445),(1141,508966138031079456),(1142,572016532814282784),(1143,131401304367238),(1144,10330568524683647590420),(1145,1720444884228038718),(1146,26297162157915840696205332),(1147,1265563178176757782),(1148,67076988043346),(1149,1013432525396541492),(1150,103374521194786396806758420),(1151,186923151450132),(1152,136904097587353),(1153,3383679),(1154,3137917),(1155,175924612169745),(1156,7969822188495894134932),(1157,1387137825643929625),(1158,1387154318519672857),(1159,1035932930072174726),(1160,8302007711855222661255),(1161,3137657),(1162,463926293131091990),(1163,16107995257),(1164,12950091770787864870978),(1165,29319919527919614859411478),(1166,3137889),(1167,1724931989905735712),(1168,122060287959175),(1169,833250051756556328),(1170,115465033918161135642271766),(1171,3121461),(1172,572004985123282969),(1173,1148519072331514006),(1174,140200082071702),(1175,3416405),(1176,2892117),(1177,29319919527919614859722784),(1178,9445746394417134698656),(1179,3514721),(1180,436900847075852320),(1181,20737146928),(1182,3449173),(1183,136904298913942),(1184,1153061708514517182),(1185,1720444884831944759),(1186,140203236507823),(1187,3137857),(1188,1026943868463800416),(1189,3219739),(1190,7010469897823791005838),(1191,6825997952935096811548),(1192,8191061518541202309262),(1193,2287643989510319243286),(1194,544988887400448032),(1195,262470492037476332793191841836),(1196,1400689311288770615),(1197,2531449),(1198,216195324048515092),(1199,59848580340445931772117127),(1200,175934679687200),(1201,140202229817497),(1202,243223518479818758),(1203,833250047327371304),(1204,3416373),(1205,833250050884157480),(1206,1955580069388444942356),(1207,45083533918237),(1208,3025572302003441532948),(1209,3579082725450399875092),(1210,1080989265096024088),(1211,25502253085),(1212,1720444884026662999),(1213,3514709),(1214,169880049975316),(1215,3449209),(1216,118210252177591),(1217,968373436022988947),(1218,66526292508692),(1219,1013428677844189334),(1220,572010485097414688),(1221,14647012062339038109700),(1222,9445881507353825247385),(1223,8191340745016902598798),(1224,3557179421),(1225,139654687866921),(1226,101166009729078),(1227,9371635123209427206198),(1228,279253417023815712),(1229,1860016886029533206),(1230,544987237797257241),(1231,186923486994452),(1232,176475173437460),(1233,139654688211070),(1234,186922815430676),(1235,25703694444),(1236,572007733902327846),(1237,572010485164728342),(1238,1121498015665127448),(1239,1396185707164614694),(1240,8523224525001905701000),(1241,186922815430681),(1242,571987392601571360),(1243,69825162887200),(1244,65288783422205409042309253),(1245,628941247698974383220416757902),(1246,2271904730338006202848682145497134),(1247,131951596216344),(1248,3449175),(1249,69824827482167),(1250,1724930340168548422),(1251,3137847),(1252,38387896201690914952200230),(1253,1008890439305035872),(1254,123314603042287727034376258),(1255,8892267488468502978696),(1256,92369178206232),(1257,188022797295686),(1258,25703735388),(1259,549492487162134560),(1260,549492487027818528),(1261,169328482099236),(1262,7748497017140850126479068299509812),(1263,12618144956902162448454),(1264,1441221703438303264),(1265,1396149973036736550),(1266,38387896215219308503482400),(1267,76774980719648480066453646),(1268,572010482681421862),(1269,3514711),(1270,140200082071705),(1271,215421516141055859897210675204),(1272,125356405727284),(1273,1013430327178879174),(1274,23689936928),(1275,436900847075967008),(1276,77380144799411770892746909),(1277,279252317310812180),(1278,1585329197751697440),(1279,1585329197751697433),(1280,136901278072884),(1281,14966907031),(1282,9445818464106672947404),(1283,436899744141541393),(1284,972895730301067411),(1285,140754602959031),(1286,21542944876),(1287,140204444410009),(1288,4685981958109397442613),(1289,69824491528212),(1290,3210102794234831904775),(1291,109413756493959),(1292,1144046262788087982),(1293,96725502829749450922336293),(1294,115466435870717335912824881),(1295,77380144799408473029337248),(1296,118207835963539),(1297,98966515687445),(1298,186923755470930),(1299,1387164214124494889),(1300,208930027044884),(1301,436899746758918176),(1302,6174449689),(1303,117659019288662),(1304,1697907640610619412),(1305,125356406538292),(1306,9445818464106672685228),(1307,131956696973353),(1308,131956697530481),(1309,9408839379524223475862),(1310,136901278629940),(1311,945824577910313307724025806892),(1312,1860040527677186103),(1313,140204444623079),(1314,125356539945014),(1315,175924880547857),(1316,118209647976595),(1317,68008866462291280396451976),(1318,810740298077765657),(1319,6509994009),(1320,77379554463061318959366301),(1321,208915397484645),(1322,16107995177),(1323,25502122067),(1324,27985150020),(1325,139653278924926),(1326,125355600781352),(1327,131953475756084),(1328,131952670449704),(1329,131956697530480),(1330,1387137825643986969),(1331,125356540305462),(1332,125356406087732),(1333,508940844431228945),(1334,92368640614409),(1335,1265564827779727392),(1336,1121500773102297238),(1337,186930197839892),(1338,1720444882952634419),(1339,126457663250575),(1340,1396163717401862163),(1341,1531277205123473476),(1342,2810165),(1343,1261030437799796756),(1344,113260906021007),(1345,68010047175511386971357332),(1346,103370500236976676494098519),(1347,140203706269879),(1348,1148554806459539606),(1349,1121528813467664568),(1350,98967321714740),(1351,3579037663062961340436),(1352,279253416822571030),(1353,186930197921874),(1354,136903559774294),(1355,101167351193623),(1356,15503507527),(1357,2629913),(1358,846777897163235461),(1359,127008022798471),(1360,117661570228358),(1361,1396146124611698710),(1362,69825162829856),(1363,229256362557532),(1364,7674552683927042113669),(1365,10330415389651463372805),(1366,9445881507354093748381),(1367,117661570228391),(1368,62870636653085369849487502),(1369,235301662793748),(1370,631416522281496055744790970503),(1371,29319919505397767626555414),(1372,72845455256526777146785932),(1373,125354794885148),(1374,125358687567913),(1375,9371909852130196578344),(1376,139653278580777),(1377,86321730322579),(1378,140203706269883),(1379,136905304703076),(1380,136905305538646),(1381,828762946817564807),(1382,103915929829531),(1383,1040432681274491015),(1384,8191210148874247389329),(1385,131403989049519),(1386,101167352111254),(1387,1148541614534877334),(1388,131951059410985),(1389,8191183131675536392342),(1390,72846082459336082153635976),(1391,25502408796),(1392,45083668160541),(1393,9187451426842921345172),(1394,210015244632126),(1395,66524614623264),(1396,140754602934335),(1397,93701196901639459355156502),(1398,9445881505701738938530),(1399,140200014946457),(1400,1396149973036507155),(1401,136354743590953),(1402,1585336894333083680),(1403,140754602877111),(1404,571987392802979862),(1405,13909236883231651323929),(1406,123315119627687931564097602),(1407,1117015317564457080),(1408,62870636594536924620849285),(1409,14094708658021262041135),(1410,1144034165945630846),(1411,779215654804922503),(1412,193520556703776),(1413,3113067),(1414,208915733028965),(1415,25502244956),(1416,25502122043),(1417,1720444884831576111),(1418,1400686560898859058),(1419,140200014823574),(1420,140754602934455),(1421,1396146124343336982),(1422,1950081180787482629),(1423,1148550411231936702),(1424,9445881516150924902576),(1425,8191345248616529993875),(1426,210015244501051),(1427,175930383753248),(1428,122060287959187),(1429,1711543786435616800),(1430,9408956497308086419646),(1431,118210252169382),(1432,210015244501039),(1433,8892262985418631422092),(1434,2271899778577775274351287710793772),(1435,15053047628335000698926),(1436,1589788262325731336),(1437,1819512527466668073),(1438,132506654793903),(1439,981902380337037398),(1440,572024229194088480),(1441,136354743648297),(1442,15302303785),(1443,25703202848),(1444,63473212927221098099327446318045315116),(1445,262463237744567271133242507268),(1446,186923755388948),(1447,1585320401323024416),(1448,125356539822121),(1449,572010485298987040),(1450,1153061708514517214),(1451,1148554810352263390),(1452,1153061707238965410),(1453,67077457559584),(1454,122408425186410819356295234),(1455,1261023840260243476),(1456,140202162454711),(1457,193520556818464),(1458,193520556818461),(1459,72845455265533976401526924),(1460,1080983771162443888),(1461,115457101791187840623108118),(1462,1040440377788924038),(1463,3579091739247663906836),(1464,1860056473280561214),(1465,9445881515601102094542),(1466,193520556802065),(1467,38387896273767753061204000),(1468,210015244632158),(1469,77380661380312225092485265),(1470,2576128491667288936085707345477676),(1471,8892267488468502978700),(1472,9445881516150320627874),(1473,6493974569610130817159),(1474,8412548563055132721192),(1475,186922479886361),(1476,544988887534764064),(1477,941318849084227616),(1478,631422266524079377970911060130),(1479,1396172513025081391),(1480,125355600846888),(1481,15089936610131060293671),(1482,1013429776952729733),(1483,1148538315999994054),(1484,3407993),(1485,2793593),(1486,26296165957184562789589017),(1487,1531279404817391621),(1488,140204444598503),(1489,8191210140627708829838),(1490,7305658333200229924999),(1491,756688860172288040),(1492,9371702650813209567272),(1493,1544804499364626494),(1494,15101255833),(1495,9408654724793481052317),(1496,1085493418036592804),(1497,1540298698834763798),(1498,999917878961954969),(1499,131404995559591),(1500,56826646987983072070380302455355416580),(1501,972895730301067417),(1502,1148554810352140472),(1503,1035946675980648582),(1504,50780529785106249844572200),(1505,972878684850626695),(1506,126455112474664),(1507,7969822190145161560199),(1508,10330424396850718212115),(1509,62870636653085369849487496),(1510,131952670613544),(1511,136905171460193),(1512,55616491367525793297211525),(1513,824251100920053800),(1514,6678478045741919027240),(1515,127006882062471),(1516,8486358059002946240680),(1517,517280375472380627374134697397609155411974),(1518,508960090381459488),(1519,572024231006421054),(1520,69827109437502),(1521,8818584116407047618694),(1522,12617964804669589348377),(1523,968378385838825625),(1524,77077913146324988097437841),(1525,9150292209824074612856),(1526,140203907670214),(1527,252559716987521837668862312452),(1528,169328482099220),(1529,1261025489527685137),(1530,262463237744553761983627837444),(1531,279252317310812185),(1532,8302034751047790600349),(1533,66526292525078),(1534,628946386445504106124769886382),(1535,1261061223655587860),(1536,1950076232515371028),(1537,11437553330685045284889),(1538,572017632325910560),(1539,6247229765881803170348101124898822),(1540,1531277204183556121),(1541,572010484828921878),(1542,572019279579766837),(1543,136904700715105),(1544,127007955665030),(1545,27985190980),(1546,65288783422205408773849233),(1547,1008926177124515936),(1548,262474119626695511910847709250),(1549,614085967227482249434072531092),(1550,544987237797478470),(1551,8449455562006065258644),(1552,779215655408902277),(1553,14906410421715883860000),(1554,1153058408905506969),(1555,999917878961954963),(1556,828759099802173573),(1557,1148554810352263265),(1558,5838905373),(1559,9445881514501254799550),(1560,9445881516150522241214),(1561,8744747577974843482260),(1562,1121523315909517447),(1563,391843407708004377),(1564,1153061708313141438),(1565,1153061708514320574),(1566,824258249356419222),(1567,1711493765636849756),(1568,1540300897388216399),(1569,118761685901462),(1570,9445818463005617553553),(1571,6789163011584847675537),(1572,93701196901641104059154454),(1573,77379554490089514531528857),(1574,9445746397716005191837),(1575,279253416822439958),(1576,119687567288493311217205314),(1577,13503521126143398363185),(1578,1783483732796751938),(1579,9187302802008508219542),(1580,10939727924),(1581,1720444884832075831),(1582,15385134050509878386741),(1583,11437373172956055117849),(1584,15973802119),(1585,14093884496543895789647),(1586,968375087236694169),(1587,9408839390521353044118),(1588,34156176199688194714189870),(1589,208915397443661),(1590,130857387212871),(1591,846844681832268992830538719254),(1592,104465954168995),(1593,1585329197751713884),(1594,17613609726801645310645872814238875652),(1595,140203907670182),(1596,9187491977934352736390),(1597,4685936901771420409904),(1598,101167352037529),(1599,100616454529047),(1600,1441205211233648665),(1601,262473513614020486333089488900),(1602,25502253147),(1603,122060220711095),(1604,89618654298214),(1605,1652879341253935148),(1606,1010265461698437987236542169120),(1607,25502408812),(1608,15089828501747556081668),(1609,855784546662424726),(1610,117661570228375),(1611,62267022343057686991650950),(1612,175929444253741),(1613,108310016221204),(1614,175928370511897),(1615,229256362385485),(1616,1396207697866973206),(1617,981897982156111924),(1618,855785096552431751),(1619,1819512527802261548),(1620,229254953140306),(1621,13909236889828251312135),(1622,123626574292476865271996437),(1623,1085493417432424617),(1624,9408668240540165488793),(1625,981897982156013608),(1626,1860056473280430135),(1627,819754098428919829),(1628,59243416400319521383055493),(1629,169333045501988),(1630,32040297805993102333558828),(1631,53175367061162517051377537936527605766),(1632,1008905282778824725),(1633,1711537189365915684),(1634,702640708921819161),(1635,1540278906819895303),(1636,77077876473537962840424601),(1637,1080962876816883733),(1638,98966516727829),(1639,9445746397716005126301),(1640,1026904284635504661),(1641,1026919681288339477),(1642,88520954478620),(1643,88520953921552),(1644,756693258352263196),(1645,8264848494286016135264),(1646,1085469776657326242),(1647,1697904891965677588),(1648,6247229765881803170348101124923398),(1649,105015642783906),(1651,1148550411634614494),(1652,119696200405245056504070210),(1654,6789163015433339699335),(1655,1842008533156143110),(1656,3911115110478472429574),(1657,841831266569061645923993665542),(1658,9372026980360896454806),(1659,55616233081574214498426901),(1660,1387168612171005997),(1661,77380144799411771899764896),(1662,549700692219197857197966205078),(1663,1720550988039798831),(1664,68915560930597689567289510),(1665,1116993323036344440),(1666,1116978479696379925),(1667,75263934134592488791523476),(1668,72543998668459206308331653),(1669,9408960972862650105908),(1670,56825896815999337094086789),(1671,810731502320386081),(1672,1116971880478351369),(1673,1116976830361927800),(1674,132506654728358),(1675,9150598491985956544632),(1676,9150598490336890331256),(1677,99516339634323),(1678,77380144799410672119316625),(1679,9150598493086273863800),(1680,136354877866085),(1681,129669839200694827579785236),(1682,1400667314545934356),(1683,8191151602079091572878),(1684,84122774044726),(1685,69825498636343),(1686,8412404431376664789092),(1687,55617266207344130883035289),(1688,2150175607069896720337864199553028),(1689,463926293466636310),(1690,572010484828921881),(1691,14093884496541143916583),(1692,102769025213233672015216645),(1693,1148539964663251119),(1694,1121528813467402393),(1695,9408956494009484279928),(1696,8892371077308051955874),(1697,614083548268930285512661434488),(1698,1261055726097432583),(1699,127004733988935),(1700,982993305351362778986130325510),(1701,1116971880478416921),(1702,9408915964910768808070),(1703,9150292210922579591288),(1704,8782530966338594028248931724574726),(1705,1040449173949063319),(1706,7342632904284024488068),(1707,55616232838334199988658185),(1708,6789163013784072274053),(1709,69520023849408354581545094),(1710,1396207697397170198),(1711,32039965665502441817620524),(1712,62124084854801),(1713,1026906484531077148),(1714,1121528813467279513),(1715,140204444147865),(1716,9187564043223360847926),(1717,9187564016281567674422),(1718,101166882300067),(1719,55314591935991714792513557),(1720,824253300950188182),(1721,1121523313090568342),(1722,77380439947316950446899353),(1723,1144000075715223573),(1724,13691822215),(1725,9445746396615621009568),(1726,117661570228367),(1727,238047824478228),(1728,1391626030229389320),(1729,1116978477548707933),(1730,136355549839480),(1731,127006881800327),(1732,1026943871618064480),(1733,1026904286044692504),(1734,9150648017835143397476),(1735,126037158072189611890327607),(1736,154484940767252),(1737,1008892084880678937),(1738,127001042673703),(1739,67102135271651103980306574),(1740,126455917215785),(1741,136354877866025),(1742,8302039249149591093288),(1743,828762948294164630),(1744,9187451426842921345160),(1745,27917795376),(1746,616561847379731896039025410102),(1747,9408843893572164190248),(1748,10330361346455935041543),(1749,16108011561),(1750,126455112409128),(1751,125359358738473),(1752,77380439947315850935247001),(1753,1121496924073246873),(1754,1387137825644060713),(1755,571987392802979860),(1756,136355549347960),(1757,74959046177398833338679416),(1758,136355548954665),(1759,1148538315932745878),(1760,1040432131384615062)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2730338,get4 s2730338 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2730338 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x214a672c5830f69 0x79c0b44ceb8aee 0x37162b587b49b87 0x1eaa6e3c39f0a91) (w 0x5426e4c3350656 0x119a6e5c1d100e2 0xcd461243c98792 0x347e2768d1e984b)) (q (w 0x1d54438841b1929 0x2b4467e4dcd9012 0x15ac4524ad199c6 0x266e4cd86809b9f) (w 0x1e826e8c177037d 0x22c26e9c1cf03aa 0x22426eac8a70ad6 0x15dc4584dd78ad6))) (q (q (w 0x376e2c1889c9bb3 0x10da6eecb3b049d 0xdc469d443783ae 0x1fc0b04d3b8a0e) (w 0x1e9c07487c69bbf 0x378e4e3830c9bc3 0x379641880f30f95 0x279a6bbcd77108d)) (q (w 0x110468f4d279a4e 0x1126f3c5330a5a 0x11647388e50d0a 0x223a6f4c56b1075) (w 0x15ac4514deb8ad6 0x37be2bd888e9bdb 0x114441185691049 0x20842ba889088a3)))) (q (q (q (w 0x362e6c587a69be3 0x2f325c8c58b1721 0x162c4174bcd8b16 0x37d62b9889c9be7) (w 0x22423b5c3290ed5 0x2a644ef49499292 0x36c1494a9991ca 0x37e62b988909bef)) (q (w 0x20f26fdc54f08e1 0x15cc4294dfd8ae6 0x1ed42b487b69bff 0x38062bf888e8ad3) (w 0x20526fac57f1be9 0x1ed2701c1fb18ee 0x161444b4e058afe 0x38262c288589c0f))) (q (q (w 0x2002705c5851085 0x1e9a706c7e50b06 0x23dc0a54e0f99ca 0x52a47bc45b021e) (w 0x81c36448d991b2 0xde2364c8ab05f6 0x23240a548ab808e 0x38460fd831e9193)) (q (w 0x205a709c4d3037d 0x38446cf4e158b16 0x6ac5ca80c49c2f 0x2ac0e141ab82ee) (w 0x32a70dc4f71c33 0x387605581c30826 0x157a70fc2ab04f1 0x18b41aa85b7150a))))) (q (q (q (q (w 0x136c54c85f711aa 0x1d52542c90311ca 0x83c4d84a99871a 0x4cc54c831319c6) (w 0x77c0d5420f8272 0x187425141ab8122 0x1ef2189c4df08b2 0xba417a44a38b0a)) (q (w 0x11dc6a389248c3b 0x2bea4d8c8e51206 0x2dac30585b718da 0x239c65081151206) (w 0x9f41bf4c6d822a 0x161c3ef4ca185f6 0x1f1c2c587de8b0f 0x388e2c287dc9c43))) (q (q (w 0x38961c2838708e1 0x24943c2840d0e85 0xea446d440d88ee 0x382c422447780d2) (w 0x236e0898da88e87 0x235223bc11308ed 0x10344928473054e 0xe141c389de881b)) (q (w 0x2394481840c870b 0x10360e88bf2870f 0x304246ac5851181 0x1e9a4efc01703f6) (w 0x48c43849bf937e 0x2940624bf38652 0x2cde35a8b369823 0x289a49dc93b144d)))) (q (q (q (w 0x19cc5f84da985ce 0x239447e46738296 0x52c341868112d2 0x6ec28481c291fb) (w 0x542284c0a91c3a 0x38760738d919b22 0x2d526aecd5d0ac1 0x362444c4e2789d6)) (q (w 0x38ae28384a89c53 0x372a339c1150ce5 0xbb45fa4e2d81ce 0x11ee23d8c5e97eb) (w 0x317e6d58dad1055 0x17426d6c2df04c1 0xdf22e8cc3b1c56 0x9e2715c35f0582))) (q (q (w 0xb2c65342d785ae 0x57a717c37f06f2 0x1ac6484e3180f2 0x38ce2db85f080d7) (w 0xa9e31682a70b85 0xf322e1c36f1031 0x4a46234e35885a 0x22f271bc7cb0f02)) (q (w 0x15ac45448bd822e 0x3ac06f86649c73 0x38f62a58df49c77 0x38fe2bf860710a1) (w 0x1eda720c5731161 0x7942974e438ae6 0x391e09c83209c8b 0x204a3edc7db15f5)))))) (q (q (q (q (q (w 0x2abc2ae445b88b6 0xd7463648138ab6 0x2bee11e8e46955f 0x31b600b81f50fd9) (w 0x391e11b83230635 0x1ada724c56f1055 0x20b235bc2d30cc2 0x1e02725c8a50ada)) (q (w 0x20623c0c1cf03ae 0xbca726c82f06ba 0xc2408c8bef040e 0x1b5433789e314f2) (w 0x129c2654e4f85ce 0x67c0cb83ef0a3e 0x161445944a7819a 0x20742c588269ca3))) (q (q (w 0x7ac2974e519ca2 0x395624784869ca7 0x209c52185891165 0x4f445d88551ae6) (w 0x22da72bc88510aa 0x22ec4548e571ca2 0x4f442a4e5190aa 0x396625c875a9caf)) (q (w 0x22ec4428b6110a9 0x3976527883e9cb7 0x15cc45b4e5f864e 0x215472d8e5f1cc3) (w 0x398272dc7b91ca2 0x224c56b88930916 0x22ec4428e5b1cae 0x14145da4e579ca2)))) (q (q (q (w 0x396c2478e609cb7 0x215445d8e511cae 0xd545ef4e51910a 0x2f7e2c8859517ce) (w 0x21545ef858b12d5 0x2f7e1968be692d7 0x16542c789a70c65 0x269e5ef83550b22)) (q (w 0x4c44d384d30909 0x25ac45b49a7891e 0x156a4b5c855134e 0x4f449f49a78b8e) (w 0x1d644748b0a97bf 0x22145ef88b70c16 0xeec2444be790aa 0x26061aa89809caf))) (q (q (w 0xc8c09e88711c71 0x221444f8b45104e 0x115c08f4e398c0e 0x224c71c8e5c9cb7) (w 0x39444b587b917ce 0x31d2442c855110a 0x166c31142218442 0x7c432e8c5492d7)) (q (w 0x240c3b88a1c97cf 0xbd46db86bf0cde 0x2fba63ac61705ce 0xa46414e398092) (w 0x23e1f5808e9907 0x16a21f5c1310641 0x12fc35d4e5187ce 0x11f450b8aa09cbb))))) (q (q (q (q (w 0x15742b0831f0b8e 0x108402880b29cbf 0x1460ab81bf129a 0x130c17a89270c4d) (w 0x25ec691462781e6 0xe544b84d238d0e 0x15ac4404e618402 0x15fc4404e639106)) (q (w 0x1ffe0f287fe9ccb 0xeea1b9c2b906e5 0x2ce2733c4110032 0x17a42244b3980ea) (w 0x1056321863f082a 0x3b40a8802708d5 0x1c7449787250d12 0x173c1d7855a9cd3))) (q (q (w 0x2de46a384709cd7 0x53c011814a9cdb 0x1a1457886650047 0x39be36e86e111ce) (w 0x39c65958b110d61 0x2182548cca71521 0x2e7c0a581510086 0x2fb40308c7690c3)) (q (w 0x244e4898b0280c3 0x1c625cfc38d0901 0x1c662db85c50c5e 0x372c3a781e50011) (w 0x26077851d0d06 0x80c17987730c5d 0x1ca437882e706ba 0x24396832d066a)))) (q (q (q (w 0x1c542db86170e8a 0x2a2c301855d0c0a 0x872004c48b0c96 0x303c5bc421d8c0a) (w 0x395405e831e8ee7 0x39563238a0a981f 0x2a2a483c1d1120d 0x25ac2a44e738916)) (q (w 0xbec17a81fd0bf2 0xf3c1f68bfc92d7 0x11ee173847a97fb 0x39d628084fb1945) (w 0x14b41eec4c707b9 0x1c5250fc9f9143e 0x214172456d8ada 0x5c136825b1ab6))) (q (q (w 0x7e613981fb03f2 0x15ec172c6031001 0x180c2b686f09ab7 0x1fcc50887231aca) (w 0x4400b86050e8a 0xa45f7456d8036 0x92414d8049019e 0xddc30089db05ea)) (q (w 0x1df437286d50cde 0xd7417389e90e32 0x1fcc00b80110036 0x2652124c8050c2e) (w 0x4400d8729065a 0x9243fe4719802e 0x15842ae8a190012 0x5c008801b100a))))))) (q (q (q (q (q (q (w 0x2640a827303f6 0xcd46b682bf18f5 0x1ff44f482250fca 0x4ac38c80090ada) (w 0x6c3f986050e8a 0x283c40a80170022 0xcb46948e108013 0x5c008801b0e52)) (q (w 0x15742e38aa08493 0x7ec2b588050ac2 0xb9400b88110012 0xcd40fc42739022) (w 0x204412483010a96 0x15c437841f984e6 0x6c008801703f2 0x7e63d28273101a))) (q (q (w 0x240fc89df1009 0x2032004c7a51022 0xd740fcce030b0a 0x6c1aa83eb0e52) (w 0x9260fd80170022 0x7e2172c4c907b9 0x7ec2ae85b717c2 0x20144ef88050492)) (q (w 0x92648c84e283f3 0xd745b543dd8f32 0x7e62b981f887d7 0x2a004c0090f4a) (w 0x2e17380e301ea 0x6f21ecc0e307b1 0x120e24184d1083a 0x21e2271c4110775)))) (q (q (q (w 0x19f4640456d8b0a 0x29f45f245718612 0x1c661f7852c8cfb 0x6c0088d5b0ad9) (w 0x4f458b47f3802e 0xb440e8837e900b 0xd7450e817c902b 0x35ec55049198c2e)) (q (w 0x277e09e8ad0932b 0x261e246812b130d 0x313a50ec4b30c49 0x12b43ad4a7d85ce) (w 0xc240348bf496d7 0x1b3c0a7802315e2 0x3b433140238d0a 0x31a431046cf81c2))) (q (q (w 0x156c15a85d697eb 0x2b6c12142b58ac2 0x31ee3238aac95b7 0xf542bd86031015) (w 0x34a63f983db07a2 0x15b26adc1fd0861 0x78c06b456d9a52 0x13a449040d789ee)) (q (w 0x3ec08187269a53 0x292e0808a4a9adb 0x35ee03e80830e4d 0x19f6229867d11c1) (w 0x19bc701c8e91985 0x380a73bc7250e3a 0x110c5824e0392d2 0x114c4b74e79887a))))) (q (q (q (q (w 0x39f626289569cf7 0x387273fc3af134d 0x105c0614e1d8392 0xb3c1bb4417819a) (w 0x13642148ab69d03 0x8ac4cd814e9d07 0xa7c2ab499b80d2 0x1b442b885fb0e62)) (q (w 0x8a45c7835b061e 0x107c240430f822a 0x361c5b6441f8ab6 0x17ee14087f48ae3) (w 0x11c2218c2e70861 0x2c8a202c405080e 0x2b340cf46d183b6 0x7341bf4acd8332))) (q (q (w 0x361e27484849647 0x3a1621d864b0a51 0xbec4b58543114d 0x1d641c7866f11d2) (w 0x230c30589850ec2 0x23a44b5454381de 0x3a1e3b087590cde 0x2e92744c0f901b1)) (q (w 0x2944dd85090552 0x26ee3248b208a13 0xf8625c83e112a9 0x25fc4aac60b1089) (w 0x160c5004b218e3e 0x136c5a94b219642 0x104c1f78ca29d17 0x6444184413894a)))) (q (q (q (w 0x64630b89430c62 0x14b4299844111f5 0x211c5aa8d98894b 0x34f44d681cd154a) (w 0x328c3c484c70f92 0x1104209843b088e 0x12b46b288170286 0x23ee24881e3094a)) (q (w 0x50c4d689d50d95 0x263426988471a7a 0x129425688fb1aea 0x328a252c1e30922) (w 0x30e247dc443087a 0x180c53449d58b6e 0x210c32584a494d3 0x2a845b644a594d2))) (q (q (w 0x3a36279883696db 0x3a3e09781250e89 0x20f2748c0f91a0d 0x15ac41e4e938ade) (w 0x3a5e1b788309d2b 0x372a74cc5ff1449 0x21c2537c43514de 0x4d45cf4e9b827a)) (q (w 0x328a74ec4850276 0x14c274fc43b0882 0x13a474f4ea189c6 0x210a751c52d0a66) (w 0x3a9e5218ea594d2 0x27725b8cb710df9 0x12e4288871b1206 0x31424eec4330c2e)))))) (q (q (q (q (q (w 0x15ac6854ea9917a 0x342e301883b14d2 0x1d7626984db0eb9 0x328a135c26b1a01) (w 0x1a9c0a74d01888a 0x3aae09a87448d4f 0x3ab603680690cb9 0x343c41c84ad1715)) (q (w 0x207440b4b8b9072 0xfbc2248dfd0b16 0x12e02580f6903b 0x118c23888cf0056) (w 0x1c6c49788e508ca 0x114c26d85110e3a 0x20a45f98a989a1f 0x162c0f3881712ce))) (q (q (w 0x12242258dfd076a 0x211c68788370262 0x109c3f48301103a 0x60441c8413095a) (w 0x1d6a40ec3ef0286 0x3abe2568bf38c2e 0x1b5418385f90eb5 0xd5410f860b0ec2)) (q (w 0x11246fe841518ee 0x20744188413095a 0xfbc26583d71716 0x10567578847099a) (w 0x13365f680611541 0x210c6738bf3108d 0x37f420984ad0b0a 0xaec3214415882a)))) (q (q (q (w 0x211474f8ea48577 0x3334360481d882a 0x1294256881d098e 0x1b0620a88450c2e) (w 0x7243128c010ee1 0x12143e48ccd0216 0x12943d484ad098e 0x1044240481d8c2e)) (q (w 0x1b0441b881d1946 0x105442283ef0826 0x2f9474b46c18a3e 0x239441c84a50f52) (w 0x207622984650dfa 0x20743bacea70ee9 0x12b4263863f199a 0x211c29184a50826))) (q (q (w 0x105442288390d82 0x29ac08a8e96903b 0x1e34421878906aa 0x20746518e9f11f6) (w 0x12943d4852307de 0x211441c86c1108e 0x10444714523882a 0x2e5c75384e2903b)) (q (w 0x20dc40e8ca31242 0x147c36088470a46 0x21141f784131072 0x290c2244523882a) (w 0x148c28583ef1d2a 0x20ec20a884507ae 0x1b0620a88450c06 0x176447dc2371cbd))))) (q (q (q (q (w 0x316c418832b15a6 0x185c16f85ef0b6e 0x2c8440b45d9908e 0x240c310859b0bb2) (w 0x112c38e871b11d2 0x12b421385190892 0x185c1eb850b07de 0x148c0ea86c1108e)) (q (w 0x20c2225c415108a 0x112c242813d154a 0x1b044238413095a 0x2b7a225c52303aa) (w 0x145438e88e9095a 0x754225883709b6 0x211c29184ad084e 0x136c0c8444b8d82))) (q (q (w 0x145638d89030f52 0x146428a8901106d 0x343c41b45158f52 0x1ea428a81cf1202) (w 0x109c36088470896 0x21142918413095a 0x142c1f784cb082a 0x231c4ab44138a46)) (q (w 0x14566f4883c8897 0x17a45e785d98c06 0x105442284130a46 0x10561eb84ca8827) (w 0x142c1f784130892 0x24043d444138a46 0x2ac65144cb83aa 0x17be04e84008a47)))) (q (q (q (w 0x82c1ca802908cd 0x1b061c88a7a8417 0x3042153c2a70c61 0x7744ef4a6b80f2) (w 0x1374214851093bf 0x2c060408b0094f7 0x2c8629884130a59 0x24825c5c137063d)) (q (w 0x4ec7554c019cea 0x13a42778ca2999b 0x8dc6108d7089d3 0x343e05280c89843) (w 0x14aa6f4cead0de9 0x4721fec3f307fa 0xae42eb411d86ba 0xe41fc839e8573))) (q (q (w 0xd0c1448e1e8073 0xc8454081ba87f3 0x29b40a645d782ea 0x8560e7821494db) (w 0x36b604283351b59 0x1c8a70fc58b10f1 0xed45eb456d8ada 0x20363f9880c8e47)) (q (w 0x15b25ebc13f159d 0x201a73ac0fd020a 0x1f42403c99101e6 0x39ec4444e979322) (w 0x2f346dc4ea78fba 0x1dac108885e9b73 0x8f402f8b168ed7 0x19ac4e9485f8ada)))))))) (q (q (q (q (q (q (q (w 0x1a6426181d88cd7 0x255c1e685fb0c4a 0x12744de4eab83e2 0x18bc14f85df081e) (w 0x1d8437283770c62 0xfa458587571206 0x23a456f86170c46 0xf8c4ab46318eb2)) (q (w 0xdfc1bc8629053a 0x38c2757cb2b1622 0x15cc6444e31824e 0x111c72947f38fe6) (w 0x1fae0f587ea9913 0x8b6184822d0615 0xccc09b8c971411 0x2e566c38b94992f))) (q (q (w 0x314e62989131915 0x322e1bb82810c45 0x36860f184911b41 0xc32729c7f708cd) (w 0xd3e2298115069e 0x2032758c1750381 0xa14047427384e6 0x7e60fc8272811f)) (q (w 0x386a139c4fd1201 0x3034508428583ca 0x28462838c669203 0x2cda20fc3af083d) (w 0x20342e64b378b22 0x2b460ee8ad08b9b 0x2ff250fca1f1019 0xe9474143f787ee)))) (q (q (q (w 0x30360088c2097fb 0x29ba3c2ce250f09 0x3d473041d383a6 0x266e088899a94df) (w 0x39c2503c1d7140d 0x7c40054c21961e 0x319e5878eae8017 0x1d5441e86071be9)) (q (w 0x38fc4184e1b8ae6 0x215270dce1b1c4b 0x164e2ca85931b1e 0x16563058c9b1d0d) (w 0x18a4701859b0345 0x68e474838f08c2 0x118629b8c331599 0x2fea29bc8dd1599))) (q (q (w 0x2fb246ecbe118fe 0x7400c8013071a 0x1fdc2324b05960a 0x389a3fbc8471aee) (w 0x150c3e04c7f8c92 0x131c2768cce8a87 0x333e32e8ce89937 0x2de2674ca590eb1)) (q (w 0xdb431f4d779bf6 0x363e58583cc86db 0x2c12673c4f919cd 0x31fc146843b0882) (w 0x9b4324862b0b8a 0x98c487863e84db 0x4c01a84eb04ba 0x10ec220839f001a))))) (q (q (q (q (w 0x16b465782110bea 0x9b42dc8df505b6 0x15cc3eb426d8c92 0x18ac3f98368873f) (w 0x13e4324863f04da 0x7f4518860a921f 0xfec711854901e6 0x181c70584ad0992)) (q (w 0x3442f4a31922e 0x217e3aa81f5002a 0x1522582c5851d4d 0x7a42304d5b9ab6) (w 0x356c2ca80db1996 0x38241738b051462 0x5fc3038e0b10be 0x243c3048db9122e))) (q (q (w 0x125a518c58508da 0x2c16297852903d2 0x382c1738cab19c1 0xd14138827b069a) (w 0x388c0ef8199033e 0x19bc49784630986 0x26143b0875901b6 0x18ac3f984530c16)) (q (w 0x14e42c586091b72 0x3824050817f122e 0xe3c01c83f5121e 0x36e40bf885f1462) (w 0x9c6236890f0c12 0x201c1a2c6071c15 0xe8c60e43f5922e 0x37dc4c2485f8eaa)))) (q (q (q (w 0x2da41de8177098e 0x9c431587f30f7a 0x173c1fa8e2309f2 0x243c0bf83a30ab6) (w 0x11c4467810b0b0a 0x182c4ce875711ca 0x36e40bf885f1c12 0x217e487860908a6)) (q (w 0x14b458281eb0899 0x125c26383210c6e 0x17c20d876b0032 0x1d5411b880903ea) (w 0x6402d898e8ed7 0x278c1a2405b9542 0x173c2ae821f131f 0x77c148835500b6))) (q (q (w 0x1b541d18bfb0216 0x1dac704860b0ec2 0x217c26983f51c46 0x36e448b817f04e2) (w 0x1824236862b0fe6 0x4c2b6499d921e 0x2c160bb81731463 0x2c140df8355131d)) (q (w 0xb9c1a2498f922e 0x42c4c74345922e 0x173c1a2830b03be 0x15842ad821f0472) (w 0x1b543b58e09133a 0x182c1fa87611c46 0x5fc138885f09a6 0x1fcc4878db9122e)))))) (q (q (q (q (q (w 0x9c6304846d0c56 0x1b5c62a816d0625 0xd840f981f70d1e 0xd1445c83070dee) (w 0x14e4229821f0e2e 0x1d5c3ac86170a96 0x182c3b086d512fe 0x11b40fa8e090142)) (q (w 0x5fc48b86091b72 0x22e460c86f682db 0x39b426f83450627 0x7d40508e0902da) (w 0x245c29c8db908da 0x18241fa817f0a96 0x113c30b8759193e 0x182c3ab88e51206))) (q (q (w 0x4e467a416d88a6 0x151c18982e71c12 0x39b426f86071c16 0x240c227816d0472) (w 0x1d643ab8c9f11ca 0x14e42a586170c16 0x36e448b817f11aa 0x23720b6c4530c12)) (q (w 0x1d5440483a30b6e 0x33c40018984868b 0x137c1a28593079a 0x114c7368c9f089e) (w 0x1d642a382eb0bf2 0x182c3ab890311ca 0xbae30382390082 0x21746e683290a85)))) (q (q (q (w 0x137c36b43f588da 0x240c0f98c411cda 0x327c0f9c6f711ca 0x185c30587590eae) (w 0xbac1a280a110aa 0x152c229860907ea 0x7ca175c2390a72 0x1d643ab8c9f0b26)) (q (w 0x152c22986170c16 0x203c4c241f38142 0xb9c3528cad000a 0x1b543ac83010142) (w 0x1d5c4728c410ec2 0x7ca002c4530c16 0xb9c30382390a72 0x7ce13882eb0602))) (q (q (w 0x337423881751c25 0x2f9c1aa825d074a 0x68c52c8cbf03fa 0x1a84116810b0862) (w 0x1f040ef865900fa 0x165407780f501c6 0x1b9436a866f11ca 0x182c3b087590eae)) (q (w 0x7cc45d8e7b0fc2 0xbac18082e70142 0x152c138816d08a6 0x91c29c8041002e) (w 0xecc02d41f38472 0x33742f8855f0b56 0x5dc0ba85b71d3e 0x1ea4093829318b6))))) (q (q (q (q (w 0x33bc25687c903be 0x261423180db01e2 0x20c4177866519e2 0x137c18983cd068a) (w 0x240c7368c4109a6 0x1d5c4978c9f11ca 0x20cc30b860b0eb2 0x181c0f9883f108e)) (q (w 0x5b4229846d0472 0x10400b854b04e2 0x181c40b405b8a72 0xbae2ca81f38b16) (w 0x1d1c15384df1b1d 0x7cc17585470006 0x327c4728903089e 0x182c3ac875711d2))) (q (q (w 0x5b42ed84530c2e 0x16c020854b04e2 0x16e138805b1be6 0x152c57d83550c61) (w 0xcbc67642eb90ce 0x36c3ea87b503be 0x19744c280f101da 0x1417787f119e2)) (q (w 0xf3418982eb0f9e 0x15fc44f88670dea 0x327c2c580410a96 0x137c22786170eb2) (w 0x1d5c48188e51cda 0x2e4411c84530c16 0x16e02d82710f5e 0x1c5423184ad0da1)))) (q (q (q (w 0x33c26f882919e2 0x114c5fd84710216 0x3522078c57f113e 0x12b462a8a790da2) (w 0xef470d846306ba 0x1fc419780f10746 0x24bc3b086d51722 0x2394481844f0eb2)) (q (w 0x9c43d7860b0eae 0x15fc433889f08a6 0x38c5f3862481e3 0x1d6a175c61701ea) (w 0x1f3a1a2c6170986 0x2e4473686cb046e 0x335426980f08767 0xbac1a287d50766))) (q (q (w 0x1d64474805b0a16 0x1d5c4728903089e 0x114c13887af0c16 0x3c62bf87b5113e) (w 0x2fec18980d319e1 0x261423283bd0966 0x15fc64f892f08a6 0xf3426f82a681a7)) (q (w 0x33bc07842a78e8e 0x227c43382a701a6 0x114c472844f0afe 0x1d6464f87571206) (w 0x152c3d786170c16 0x3c6138816d0bb6 0x44c43883290f69 0x331c5fd87cf0216))))))) (q (q (q (q (q (q (w 0x23942bf80f10752 0x114c5c8860b0eae 0x5d466e85f081e3 0x6fc21380b511de) (w 0xd541e581d90386 0x37942cd85a90bf6 0x18c41a985950346 0x14e44b3832f0c46)) (q (w 0x162c3af86ef11d2 0x1eac2698bfb0216 0x1ce42ed82a70d32 0x185c64f88550d5a) (w 0x113c23884df0eb2 0x182c3ab890311ca 0x2dac368431388a6 0x20c39486071bca))) (q (q (w 0x1ca21d9c0db02be 0x1f2c25688290da2 0xc4c1d989a508ca 0x7d463687ab03c6) (w 0x9c40b6846d0a16 0x2fec085892f00b6 0x1d5c472847109a6 0x152c30b860b0eb2)) (q (w 0x188a189c45301e2 0x1f1c67e827b0b52 0x1ab41a98b3d0e72 0x209c0f9881903c6) (w 0x327c18987a70fca 0x176c30b844f09be 0x3c429c827102da 0x162c481875911d2)))) (q (q (q (w 0x11c42698bfb0216 0x182c3ab88e508a6 0x20bc0fa885c8627 0x331c5fd80430626) (w 0x114c236858b0752 0x2394003805b04e2 0x2fea003c60b0eae 0x1e00381130752)) (q (w 0xc4e41381f510a9 0x1d644c2838301a5 0x240c472844f0c2e 0x34e229860b0eae) (w 0x7d40508cef054d 0xc4c06980ef03e6 0x113c2c5854b08da 0x114c3ab890311ca))) (q (q (w 0x182c3ac8617193e 0x9c40b685db155e 0x1d5c00380f100b6 0x38466743838c16) (w 0x337c1d283bd01da 0x20bc0fa885d17ca 0x162c1c188bb10f6 0x1d643ab892f11ca)) (q (w 0x9c4229846d0c16 0x32fa1c1c00700b6 0x355c1e543b385ce 0x1a841d28405045a) (w 0x118c32e865918aa 0x16540d180f501c6 0x114c303884705ce 0x24bc3b086d50a96))))) (q (q (q (q (w 0x1bbc3ab88e50eb2 0x162c45d860b0ebe 0x1016540856087eb 0x134c5508cd50386) (w 0x764238810b016a 0x1fd420183a5045a 0x1a5c62a86a106aa 0x197432c83b304fa)) (q (w 0x3d40718c0708c6 0xb9c2ca84310346 0xfd41978847100e 0x1f0441781f510ba) (w 0x152c229850b1176 0x7c4003853900b6 0x1d8433786d50dca 0x1d5c4728759125e))) (q (q (w 0x9c407883830c16 0x18c21d9c58b08da 0x7c42a583f586ba 0x181c41845438c16) (w 0x34c17581f303ea 0x152c23685430626 0x2394227858b11d2 0x1d6422987571206)) (q (w 0x1c02d83b30c16 0xa9a003c0f10706 0x181c6fe405b95fa 0x37d42c58cc7000a) (w 0x1d6464f886b00b6 0x240c22788a90c2e 0x114c305875711ca 0x176c2b980071c82)))) (q (q (q (w 0x1caa002c27102da 0x2d4041805102e6 0x4a43c186e710de 0xd7c1ac8eab1ade) (w 0x188c06d86fb06aa 0x77c19485950c62 0x185c64f850b0f6e 0x1d5c4728903089e)) (q (w 0x201c3eb886b1152 0x146ff86071bfa 0x182c3ac88e90b72 0x9c472084531bea) (w 0x34a002c0070ae6 0x140778d230226 0x15cc45486071bfa 0x3904305875f1bea))) (q (q (w 0x276a002c271000e 0x1d843378c8f0506 0x1ca2003c75911d2 0x1892028c38d1776) (w 0x202a069c619093a 0x3472078c4410876 0x44467741138c96 0x2f220b6c151029e)) (q (w 0x1b4034866519de 0x16bc200416d82da 0x45448d4271813e 0x329c4fb42a783aa) (w 0x27bc33182e70baa 0x45c49784630056 0x2dbc48d871d0232 0xbae25c845316c6)))))) (q (q (q (q (q (w 0x2b340cf828f007d 0x395a189c3ef07da 0x317a00ac015026e 0x122420d83af140a) (w 0x4bc39a43838c0e 0x131c62543b3824a 0x157e1968d3c8a87 0x7241ae8b4718b5)) (q (w 0x15445d58be48b2b 0x1b3c61145538aa6 0x1a2437288db11e2 0x13cc38c89348b5f) (w 0x1a662238b668d1f 0x182a373c49f0491 0xfe40e04007800e 0x35606a8173032e))) (q (q (w 0x1bbe0ea8b3913fd 0x13fc37dc1db1ba1 0x1d6e2d685f08e8f 0x316a3b5c12b02cd) (w 0x12aa3c1c55d0b6e 0x286a3f9c177098e 0x1582407c6d50dca 0x2c743824829843e)) (q (w 0x5dc15d485f9922 0x21ee27f863e8577 0x38c2284c5070a11 0x115c67848d583c2) (w 0x2376235846508aa 0x243e25984c10871 0x3244033804f11b5 0x2a3a027c0ed19de)))) (q (q (q (w 0xa94027846510be 0x255c59d8c810542 0x114c0ea83cd0dae 0x20c2027c4d509b2) (w 0x16bc42386451632 0x134c26d8843108a 0x1d645b182f90c16 0x20fc382892f0e3a)) (q (w 0x114c36081d51066 0x82c1274067906e 0x32041508075144a 0x1b3c34f86b31676) (w 0x1a243558b2b11b6 0x754419883f0dca 0x20dc588845308ca 0x2d5c37788428417))) (q (q (w 0xf3413b8c91107a 0x136426a8845108e 0x2d8c30584d309b6 0x82c38887250ec2) (w 0x19c0ea8833107e 0x114c23280ed01c2 0x34c45b1420b906e 0x1dbc344893711b6)) (q (w 0x384076820b0ee2 0x754419883f08ca 0x82e033883708a6 0x11bc1e68cef0295) (w 0x2c4402784d909aa 0x1dbc59588db16c6 0x25ec37286890e3a 0x19c1058705125e))))) (q (q (q (q (w 0x20dc0ea8833107e 0x52c0358150809f 0xf344e684b680cf 0x1ae64684d909aa) (w 0x82e14b83ff0b69 0x13a127c4db1661 0x754584404f8972 0xa5e1768c4e84ef)) (q (w 0xa8649b8e6f00d5 0x32044a986e3044e 0x89e0ea8115058a 0xa8608a82a10dc5) (w 0x1ad403580230e3d 0x4540ea82971932 0x20fc4198831044e 0x1b8402282a08047))) (q (q (w 0x20fc0ea80230dba 0x8e41881151066 0x239c472870b0611 0x1ae6858846808b) (w 0x162440b821d1d25 0xa865698bd8844f 0x316a152cd5f17e9 0xd3c36a854f0efa)) (q (w 0x4542298553061a 0x33bc69142f986ba 0x1df402d83a907ff 0x1b3436986d5193e) (w 0x20a418644b78c2e 0x45441983a3096e 0x20f43b184e106ba 0x20fc418861705f2)))) (q (q (q (w 0x316c1768b92896f 0x1dec645830900b6 0x1b743b386d5193e 0xd3c388870913d6) (w 0xbe425b8475008a 0x185c3b1835d09c2 0x20fc2298a691066 0x20c425287a9022a)) (q (w 0x29a4673884280b7 0x34e225bc05b108e 0x1ac4359865d0d9e 0xbbc17683031916) (w 0x8ac114854d0dee 0x155a115c8e9125e 0xc2c1aa85fd13aa 0x17e462442ef861a))) (q (q (w 0x12dc41e82ef0456 0x1b9436a86890e62 0x2f9438887090e1a 0x29a4421864b1066) (w 0x1ea408a883f08a6 0x16c4238831094a 0x16e02d88470eea 0x180c41d821d1d29)) (q (w 0xb5a02dc46d00b6 0x16c51e422b85ba 0xb5e0ef8a5080b7 0x2a92177c05b1d19) (w 0x2c8429481c7095a 0x20f4521884705de 0xcac41d88310ad6 0x20dc2458e730c06))))))))) (q (q (q (q (q (q (q (q (w 0xbbe51e864b00b6 0x3a8c6c381a10955 0x11042098e9f09d2 0x20dc245864b05de) (w 0x2a9202dcea500b6 0x333424241a18986 0xc0e26989e485df 0x2e5a252c4fd0995)) (q (w 0x12de1eb8a430776 0x132e1ae84b9136d 0x129400684b7108e 0xc0a2a6c05b1072) (w 0xd7466684850972 0x16c41c84a50c2e 0x211c60084b68607 0x3a941e9854d0606))) (q (q (w 0x20e41d7875c8607 0x1a240b643d380b6 0x296434144a58e0a 0x121409587a902da) (w 0x16c41c84b913e2 0x180c419883f079a 0x13741e9801307be 0xc0c4c489e509a6)) (q (w 0x20e430b835d0972 0x3562181c5d900b6 0x1ea43e483350256 0xc0c1e9c1d5039e) (w 0x20e2181c05b1072 0x38ba1e9c05b07a6 0x53c07080690cc6 0x1c94372868917fe)))) (q (q (q (w 0x172c50240e193fa 0xeec2718603079e 0x290c322800d0902 0x121408580e11086) (w 0x20fc28289630f52 0x8402d88391066 0xc0e1e98303108e 0x16c1e9c4b91071)) (q (w 0x3a6c09e8bbe896f 0xc0c418800d0656 0x106464b4303896e 0xccc3a28a09184e) (w 0xbba20cc3030656 0x153628282ef8606 0x1ea43c483351829 0x27940e381d503ae))) (q (q (w 0x1534423861706ba 0x16c41c84b708fe 0xbbc26984191062 0xbbc666848685df) (w 0x472177ca3d0606 0x105208ec77d0dca 0x180c4f84303879e 0x106610e8816882b)) (q (w 0x89e42182ef044d 0xd6c1ab8c6911d5 0x2ff441984b903aa 0x20e40ea8115035e) (w 0x20c4011c02300b6 0x20dc02d8839044e 0x20f2113c84305de 0x34d44238a431a66))))) (q (q (q (q (w 0x16c41c8831022a 0x20ec11382ef106e 0x24c45b1447f8c06 0x12e422984db08c6) (w 0x11fc1958bbd108e 0x20dc02d883903aa 0x89e113841505de 0x10567158947049d)) (q (w 0x20e4113804f102d 0x248a027c2ef00b6 0x3972113ca431b32 0x12fc515447f839e) (w 0x1624491454d839e 0x154e02787a90c12 0x1c822abc4b90c1d 0x290c6cc411d823a))) (q (q (w 0x13c11387a88b5f 0x89e2a988430c12 0x20e41138d2b108d 0x26b4177883700b6) (w 0x16bc4234227809e 0x233c1cc804a8b5f 0x24bc4e0846308ca 0x1de425c84530e1e)) (q (w 0x13c3d481910eee 0x20dc02d883909b6 0x2ef452f404b85de 0x89c41d804b108e) (w 0x2ef4423404b8c06 0x12c25f81cf1d16 0x16c41c82ef106e 0x210c23f8a008323)))) (q (q (q (w 0x12c02d88390322 0x210c74585ae8323 0x12fc0c889230aa6 0x13c3d4804b039e) (w 0x16c41c82ef106e 0xac07b404b8c12 0x270447f846308e6 0x28fc3bb8779125e)) (q (w 0xe9c0948e1704f6 0x20c44d683a9074a 0x34ac387821513ba 0x12e40a1861709b6) (w 0x20dc229805b1072 0x20c2027c04b091e 0xef44e940f7843a 0x1c6c49788e508c6))) (q (q (w 0x64622985110e3a 0x8a027c04f00d5 0x8e02d88390602 0x210c01180f71519) (w 0x8e41b87a91486 0x2c9c014822f1bb9 0x34d40ea8067082a 0x3ab420c80010d4a)) (q (w 0xf3436b86f51772 0x24dc22d85170852 0x1b9434486ab1382 0x1de43bd84b1097a) (w 0x16dc4bc8b770efa 0x34d426d8831179e 0x20dc01188470c2e 0x1ea40ea8833107e)))))) (q (q (q (q (q (w 0x62a5805b1072 0x2d8c38d89030ee5 0x8e02d883903aa 0x1d12033c71d1129) (w 0x315c5c582db1852 0x1fa409e832b046e 0x3de0b683cc80d7 0x1df43bb86890e5e)) (q (w 0x20cc41f883118b6 0x185c02d883903aa 0x1c8c0358a32842b 0x210c5e785b7042a) (w 0x135c26e85390af6 0x16c41c87a90046 0x8e00088471402 0x1ae6b9847d0ea9))) (q (q (w 0x1ac4162835b1901 0x1f0c73480e11316 0x23a458887250dca 0x20c40ea89fd0e3a) (w 0x290c4218a8d00d6 0x20fc00084b70046 0x20e43d4804b1066 0x19a000c04f00b6)) (q (w 0x116449940238e5e 0x428a404b89aa 0x385442240018c06 0x44aa404f8002) (w 0xd5457d81f480b7 0x11b42ae85b70c5e 0x1d5c4818617046e 0x25455c405b80b6)))) (q (q (q (w 0x211402d8e1480cf 0x1d0a02dc8470002 0xd54597406b8002 0x8dc40485b717c2) (w 0x2114423805b106e 0x7cc422405b8002 0x160402d883b0002 0x4422805b102e)) (q (w 0x38601a821a80b7 0x44228c771c15 0x13c02d823703e7 0x7d601c829880b7) (w 0x211210ac0ff1bbd 0x16c10dc0011bfa 0x89e633851880b7 0xf8c310422f897e))) (q (q (w 0x27ba14cc4bd0a22 0x1982177cbfb039e 0x136c1c0439986b6 0x45f988448703) (w 0x105621f8d0087c7 0xf8e41c84b907c5 0x33406580970a45 0x10540ed82df010a)) (q (w 0x141c5628d40882b 0xe3c26685c5195e 0x114c23187f11bfa 0x1fa43058759125e) (w 0x11b41f18847009e 0x1ac1e98001108a 0x109c3ad827887a7 0x141409582df1476))))) (q (q (q (q (w 0x24dc3c487c90a22 0x1d7c0e381d7039e 0x8cc25c860b1712 0x1fc46fe81f30b8a) (w 0x211441c87e91c16 0xf8c423804f0002 0x2d8a0f9c3d3106e 0x2114305875f126e)) (q (w 0x7cc3d481d50002 0x2e346fe41f39072 0x32142cd85851086 0x9dc213840709ce) (w 0x20cc41f87e907c2 0xf4c1f18847009e 0x1ea40ea81f309a6 0x24dc3ac88e9125e))) (q (q (w 0x211441c860b0ebe 0x107424444198002 0x20dc74781f309a6 0x139a22cc41907a6) (w 0x25c22c8ca30936 0xb7c0d48b01019a 0x10d43c4808503ce 0xf8428c8427080e)) (q (w 0x23a449b806b0972 0x182c3ac875f125e 0x20e4419883f0f92 0x10640f983e3009e) (w 0x6a6000884507a6 0x34c28c8407045d 0x1d7c37288e9126e 0x20cc30587610eb2)))) (q (q (q (w 0x12ec000884503e6 0x2f2a0d4c8390352 0x1d1c32f83690826 0x21416f84150256) (w 0x75c0e787890f92 0x10640d481c700d6 0xf8c42383d3106e 0x1ae3f48839009e)) (q (w 0x20dc278848d1641 0x19240008845000a 0x6a603581e300d6 0x211a0f9c1e300d5) (w 0x442281a9068a 0x20c0b041a98f92 0x120c0b9818d0e8a 0x328c1d8812b082a))) (q (q (w 0x1ac26484e9098e 0x1fcc74f418d8352 0x63403584f30a56 0x1441b418d8352) (w 0x2114035818d0353 0x6a20c6c1f30002 0x1ac0008845091a 0x6a40c6804e8353)) (q (w 0x44424f8cf2809f 0x26bc18681450bfe 0x2cdc62982a313c2 0x636207835d15e2) (w 0x2c4426084b31379 0x2334207818d04ce 0x24bc47489031916 0x1d643ab86e50daa))))))) (q (q (q (q (q (q (w 0x185c3058be10ec2 0x20c4419883f06ba 0x4422805b0bb6 0x86c2a5804f0f52) (w 0x13c6738846809f 0x2114705806b0436 0x107453b40018002 0x16e27a8cfa809f)) (q (w 0x7740e0818f16fd 0x1714309406b8152 0x58c0428336831b 0x256c470418f82c2) (w 0x7ce0938d2c8353 0x9e440585090e29 0x70c0ba817702e6 0x7cc0ee8801129a))) (q (q (w 0x229a10dc097012a 0x338c1b488510e42 0x182c45243459002 0x13b427b880a87a7) (w 0x140c27e880a87c7 0x2fe05f84248827 0x1092156c43d0559 0x229c2e982bd0182)) (q (w 0x2fe02b80be8183 0xaf625c8453054d 0x246c0858a7107a5 0x2d8c000871f12fe) (w 0x214467181d5149e 0x134c04a8801057a 0x104c44084b908a6 0xaf604b83e3111e)))) (q (q (q (w 0x86c0b980790e29 0x104c1f181dd0376 0xaf43da81f3012e 0x3a2438a421b8122) (w 0x1ed40f980a50366 0x229a15ec091057a 0x23a4400836915be 0xaf410d83450eee)) (q (w 0xf8c44784b9012a 0x86e04b84131102 0x1c540bd81950691 0x2a4052880b04f2) (w 0x25c04a88010156 0x3020bdc21b0122 0x2204156888f1816 0x14c02f805d10a2))) (q (q (w 0x202c38a81390276 0x5dc0b982790216 0x5ec0e08eb10386 0x25c04a81dd1002) (w 0x220202ec21b0122 0x7cc09d87b51a6a 0x104421e8063111e 0xac415580bf0196)) (q (w 0x338c428827906e6 0x18e4008369114e 0x1dec46983ff0799 0x10942db862f0eee) (w 0x185c3b1843d09be 0x22042298d35111e 0x42c0f9813b0f6a 0x18c13a82e113ce))))) (q (q (q (q (w 0xd54433889f0806 0xda44538ce310a2 0x12aa031c0411002 0x223c26381770436) (w 0x229c67188511a6a 0x200404a805d06d2 0xa9205fc0971016 0x1b8c3b782ed1916)) (q (w 0x3066928d230612 0x4ec3da80bf1101 0x202c0bb81bd03e6 0x24404b81dd00c6) (w 0x18e04a805d0436 0x334a05fc61705f1 0x223c00288a50c0a 0x229c42887b51a6a))) (q (q (w 0x30459b417b9102 0x1dec645862f0546 0x2fc69186e30ede 0x3494184830d05da) (w 0x1d8c26f84e102f6 0x4d43da88810c2e 0x5cc0de810b03e6 0x219c44f80630e2a)) (q (w 0xd5410d809103ba 0xda44538ce310a2 0x18e400809500ba 0x1c5406c81930955) (w 0x2ac05281b11016 0x86c02e8063036a 0x357a02ec0970122 0x23343178b13081e)))) (q (q (q (w 0x1d9c372890306ee 0x16f459a40638ee2 0x2334317840f12ae 0x255c1628b34817f) (w 0x138442b88ce8183 0x229449f88810182 0x27041bb802d0c16 0x1de4372887d12fe)) (q (w 0x188c05f877d0eee 0x237c17a85ff00c6 0x293c4478867113e 0x2cd2016ca2d0982) (w 0xddc311840f0bbe 0x1b7c3b888cd0c5e 0x1afc4b4866f1206 0x18c01682fa80c7))) (q (q (w 0x219c44f8a2d0982 0x19bc40789da805b 0xadc2908382817f 0x1814452417b80a6) (w 0x40bd8881000a 0x29ac03d87b5145a 0x10f406283e3095a 0x131c264880b0156)) (q (w 0x28b4000417b83be 0x12b400288a50c0a 0x35438a807f0f6a 0x31440083e30192) (w 0x202c05581df087a 0x64e02e84c70992 0x208c758822b146d 0x32406a87150102)))))) (q (q (q (q (q (w 0x10f4062880107c6 0x132440580ab03be 0x19320cac05d098e 0x24fc19d838306de) (w 0x2a740ba81ad0456 0x40ca83f9032e 0x1ed40c98881145a 0x1c5403f80310102)) (q (w 0x32406a80c5095a 0x202c055805d087a 0x77c26483e3098e 0x1e5402e817b1002) (w 0x3560e481d10faa 0x1c0a0bdc4b908c9 0x13b43f941938c2e 0x7ce27d8484832b))) (q (q (w 0x6ea10dcb4f10c1 0x16d20ddc1bf0842 0x80c6bf427587f6 0xaae002888c854b) (w 0x2cfa156c0050fa1 0x14c18c42b7800a 0x14441405380aa 0xb165068376857b)) (q (w 0x121a170ce770a25 0x13fc6e842f9862a 0xd161cd80128677 0x31e21a4c5f90c45) (w 0x3455043738836 0xf4e275863e8707 0x2b321fdc9270c45 0x18dc30a43ff83be)))) (q (q (q (w 0x106c6a982b908fa 0xc6c3aa855d10e2 0x96a15cc2370656 0x299a209c289051e) (w 0xae615c88590c06 0x105665b8a4508cd 0x238a20ccd450d91 0x110c299441b875e)) (q (w 0x10863018b50883b 0x2c343b6893d0b2d 0xae43018a38884b 0xd261a482f488b3) (w 0x1c144bd866f0ede 0x4f45ca852a88b7 0x1624411446589e6 0x180c22c8a6288ff))) (q (q (w 0x2d1400042b98572 0xb3c219854c88b3 0x127e3018dae8907 0x16cc09e8c0d1531) (w 0x14743418dcb0f26 0xbc43fe87b31982 0xcac11b8b8b10da 0x2084301888f043a)) (q (w 0x2255c84f093e 0x12ae25584b78c0a 0x31e41e7843b1409 0x192c301855b099b) (w 0x2aea26bc2b91516 0x2740d344e986a6 0x77c00989f90992 0x185c27441a7832a))))) (q (q (q (q (w 0x24943d844f58002 0x1a244728903029a 0x188c3f387710ece 0x6dc2cd85e7018e) (w 0x27e4264840109a6 0xdc01e80310882 0x77c0d3801301b6 0x16dc2e384f5032a)) (q (w 0x34f4545848b09ae 0x185c006810b0c06 0xde15c864b0c0a 0xf632583730999) (w 0x265423a84ad0e0d 0x2af422985610746 0x185c006810b03be 0xae43258037062a))) (q (q (w 0x4a01bc13d0c06 0x13a2063c4c9098e 0x181400086170c06 0xde3018b51006e) (w 0x15842e3813d0705 0x69e15c83150aba 0x14bc06381c90f8d 0x233c0e3844709a6)) (q (w 0x1a24472814b14da 0x3bc2cb87050dfa 0x87441187a7103e 0x2a2c26b848b0b8e) (w 0x181400081a71a7a 0x34085864b0c06 0x1f2a0d3c2b9006e 0x235c1a984ad189a)))) (q (q (q (w 0x50465b848b09e6 0x20643028d650002 0x192c01b8617034e 0x3e006800f0572) (w 0xde0078d690571 0xcac11b8e5f1515 0x3c15c8a43105e 0x290c5604037806e)) (q (w 0xae4301800f006e 0xde02f803c801f 0x105422d85411ca5 0x114c4288001196e) (w 0x180c302803d948a 0x4d43944141909a 0x12ac0078141186a 0x280c21d8d74826b))) (q (q (w 0x17c1c6812516da 0x359469e81550ae2 0xae432587ed026a 0x1bc209ac4ab001e) (w 0x325409b87150b06 0x15842ae805f0b8e 0xcac15c800f0c06 0x160c38a4137862a)) (q (w 0x158411e813317a6 0x2a2c01b848b1aa6 0x180c0078135026e 0xb2007c4ab0572) (w 0x18bc259877d054a 0xd5470b827b145a 0x16dc0778617063a 0x35cc52d8acf09ae)))))))) (q (q (q (q (q (q (w 0x1814000800f1486 0x339430182b90956 0x12ac15c86030abe 0x3bc5b88596806f) (w 0xdc40f87a71046 0x135c1aa86170b6e 0x35cc567831d14b6 0x180c5458a430916)) (q (w 0x1814000800f0abe 0x296a01bc2b90956 0xbd42fc8cff0c82 0x1a0c3bb866f0832) (w 0x165c28e87050dbe 0x207c413881b1046 0x290c52d413581de 0xb209bc2b90c06))) (q (q (w 0x3bc1aa8ce304f6 0xb651684b30c2e 0x110407883e31ba1 0x184429940f183be) (w 0x13a40ef802d01e2 0x4dc51684ad0c2e 0xdc1958001026a 0xae43258605001e)) (q (w 0x4d42c184ab0c06 0x12ac30280010c06 0x24fc01b832b0572 0x3392016c4ab001e) (w 0x12ac2af87a70c06 0xb401b832b0572 0x180c01b832b1c1a 0x24fc01e884c805b)))) (q (q (q (w 0x180c255800f0286 0x160c40c400f805a 0x3e302800e806f 0x3c3d58d65006d) (w 0x180c255802d10a2 0x123c426400f8572 0x78422980db02d2 0x1e2c512846b010a)) (q (w 0x1c743b68b75127a 0x12e430b8c130c4a 0x1eac6e48d6b0726 0x214400782b90a96) (w 0xb621088190c06 0x3c0168a4f096d 0xcac47d8614805b 0x289a01bc2b9005a))) (q (q (w 0x25e440f88811d32 0x1db43378903127a 0x12e456f87710ece 0x1814000860314b6) (w 0x2f3c2db8a43006e 0x383a01ec2b9001e 0x180c30a848f149e 0xdc3028001001e)) (q (w 0x2f417c40f1807a 0x18ca05ec02d001e 0x12e452d8adf120a 0x121419084d306aa) (w 0x3c430880bd027a 0x290c01b802d0c06 0xae40078bcf0b6e 0x8740164037807a))))) (q (q (q (q (w 0x3c0988c0e807b 0x28ba05ec02d065a 0x31f405e802d046e 0x2f4440802d065a) (w 0xf451740f18c06 0x116201ec6031102 0x4f45384135949e 0x293209bc9b706aa)) (q (w 0x160c0a0c7a70c0a 0x3a6a0aac00f0972 0x1ed20d3c02d0656 0x69c0aa8823026a) (w 0x180c00780f1007a 0x3c6527800e807b 0x1d9c07a811b070d 0x1c3c31288d70752))) (q (q (w 0x152c07881f10972 0xf426d82b90bb6 0xf625b800f0c2e 0x3c630280f10001) (w 0x1fdc06d81291211 0x12e4000820311ae 0x30a44cb411b88a6 0x46c41782371ae6)) (q (w 0x2f45e7888d0bd6 0x181407887c1065a 0x180c453800f005a 0xae401b8645007a) (w 0x1f02007c0370c1a 0x1504179402d949e 0x25ec337876f0c52 0x1e3a01bca250e0a)))) (q (q (q (w 0x8b201ecc130346 0x1e7c3508c470216 0x1c746638b750cb2 0x3d401e86cd0e12) (w 0x28446b80db01c6 0xb9c12384530602 0x152c01683350972 0xf0c0a6402d801e)) (q (w 0x454077867d0d06 0x309445387c10a3a 0xb444d800f0c06 0x2f62bd86ec807b) (w 0x226c01e864b1182 0x18144468001005a 0x2146e1402d9346 0x36c38e8b750f3e))) (q (q (w 0x264446b8c130fc2 0x123c301878f0972 0xb452787c1066a 0x264c417800f05ce) (w 0x44c0f587e0807b 0x11ac3cf84ad0986 0x1b1c341897b1b96 0x1f0407788e10a3a)) (q (w 0x359424588a70f1e 0x230401e889b0c06 0x3c4c9882f017a 0x8ba016c4b7005a) (w 0xb9c5ce403d81a6 0x23a43718b2a817b 0xa5a078c6830d0e 0xdc451411386ae)))))) (q (q (q (q (q (w 0xb9c25c84531486 0x180c00786050002 0x16742cf80c0806f 0x30616586291622) (w 0x313c4fd80291179 0xb9c18080a10ed2 0xddc14d8e4e8237 0x5562828e9c826b)) (q (w 0x1d9c10f89030f05 0x69e30b8adf1352 0x198a0dbc21f13d1 0x81465381190052) (w 0xc2c38b82f305ea 0x28436a866f13c6 0x3a10ec2e70602 0x3594444422d95c2))) (q (q (w 0x484748423d8f62 0x7a44dc89110ada 0xcd42488d3d0fba 0x1ddc67f8e4e8243) (w 0x28462e86f90dbe 0x185c22982e70602 0xfec4ed429786ba 0x185c14b853d0a76)) (q (w 0x13843bb86ca852f 0x69c1c48c5518ba 0xa5c2c687330de6 0x339c0168617052f) (w 0x8b409087b90f7a 0xc04050854b0c12 0x181400082e7048e 0x48611e8453001e)))) (q (q (q (w 0x152c30482e7052d 0x224c12383010142 0xb430b8453001e 0x21fc25b88971486) (w 0x180c6f741218242 0xb211ec121045b 0x18543238297834e 0x482152c00f05ce)) (q (w 0x180c3ea42b98af6 0x26e45e38d2c8597 0xcd40f48d070c06 0x180c3da42f981b6) (w 0x3cc16582f90617 0x124418542cb8002 0xd7463a42cb8596 0x3c01682cb05f3))) (q (q (w 0x309418542cb8002 0x8f415c82cb0c8e 0x642090c6050242 0x380c104869d18a2) (w 0x235c07a83010142 0x1364634423d8972 0x1c741bb851106b6 0x178c2f0823d0dbe)) (q (w 0x18642d0859d0b3e 0x2c3c3128b110c52 0x12e412383010142 0xae61ec8c50847b) (w 0x10cc3608cc70322 0x1db447288b9127a 0xb401b823d0ece 0x28417388d7060a))))) (q (q (w 0x114c00784b90602 0x6460908037896e 0x290c1bf82d11111 0x2a94392802d0dca) (w 0x8f600781d716ea 0x290c6d681b70059 0x8f43c88ac9001e 0x64430284b90002)) (w 0x12400541918242 0x180433382f70017 0xb9c1ae86d50cde 0x36f))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1474612),(1,1842008535035191302),(2,15100485719),(3,572023676820955181),(4,1335320),(5,6287759921559154501418013144834069),(7,16711999542),(9,119860593524869),(10,8486502191234995904659),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(17,55531847393312),(22,139654688727166),(23,7674638256168252850309),(27,1121523312150454359),(28,1613965),(30,7708187255892936334218968084774941),(34,15237402456538739040278),(35,1819524075560099884),(37,3579082731498989207584),(38,13909236889828251287559),(39,15436669071),(40,534855082711522775972787028022),(41,855785096552194183),(44,1035923583082487951),(45,77380661380305079072579744),(46,1026907036435193956),(48,140203907670151),(49,51344007505301449162660144247002873900),(51,72845455256526777952116878),(53,596754201993243226928542097553),(68,92369178460297),(69,131956429430928),(71,1207024624592855044),(80,1491011),(81,999887088273317903),(86,837764099563708551),(88,8301967182757513920662),(94,3209981195944173215769),(95,1950092727203307561),(96,940868585922417246472921169969),(99,1013431426018943109),(104,1121523314164293758),(105,25502146651),(106,8412728729030459924505),(107,1013423726082072711),(112,1062975417751773317),(120,154487558086688),(123,5679337159514505195038023350485017),(132,98966516703367),(137,32439284269078),(141,14647106641781517099040),(142,4685909891718528180241),(143,25994340335139282386731012),(144,9187518997880365645848),(154,589422230695952685110458828501714244796455),(155,75263565195220607367348256),(160,1121488676393287720),(170,1148536666665009284),(181,18610368442077862137924355328336510980),(182,15090697696477651927065),(189,186923486953492),(190,175930383720496),(191,16108011641),(198,9408924972110761935031),(199,5030572426815351890409900714655889),(200,9187518997880366112792),(201,69826236891198),(202,15101288605),(208,69822679613469),(209,1878126943325822997),(211,1040401339085414450),(212,66524144902169),(213,68007870329103000978653317),(215,436899197472735254),(219,130870905833618138468745240),(220,67405289149334536252956812),(221,932349587209011350),(233,436899743067701265),(247,28992069724),(248,548888),(249,1148538315999994006),(250,8707750515283405938852),(251,218259904036963),(252,1335449),(258,1387164214124494893),(260,10773348923201055662084),(261,15906668685),(263,69822513563232643302219912),(266,65287897924442826694860933),(268,828761848849604741),(269,58492928527080002236423596967278616596),(270,130870131137938629398536230),(272,2150098843603716459575852614696964),(275,7708187255892936320714767078015008),(277,1085469776657268881),(278,136904230969440),(279,7708187255892936311700969947922461),(285,127005875363990),(287,819750800968704134),(288,1035927981531660455),(289,1035923583082487942),(290,1035927981531652230),(292,262472306053458114634320543810),(295,1720444883154165807),(308,1769972931565568044),(309,68915560930597689768616102),(310,1148550411231535225),(311,12685050012),(312,72845898136035275568423069),(313,136903896260761),(314,130307430523052),(315,193520556703769),(316,102266259734690),(322,1013423728363749521),(323,1013431426018943123),(326,1153054011731607725),(328,8301953676907440742550),(329,549711874340239876355876110484),(331,9372067512751434948658),(332,14021110830164813267021),(336,8818579599613415055528),(338,75264155680201395701252149),(339,29319919527919614859599897),(341,1144038014772559993),(342,1013427574372507676),(343,1144046262788145329),(345,77077507516117049029140630),(346,1144046262251274438),(347,8302016735549635264633),(348,2150175607069896720337866548486150),(349,631421964071223011381980954781),(350,1035951623715627110),(354,67077457559600),(363,9445746394416664912029),(368,3579091739245717782560),(369,6125021676485269176348),(370,1013431426018992285),(373,262472608248006008348652863516),(375,20106541045401132262418572811803205636),(380,572019278774444052),(385,15034196175),(389,136899399024664),(391,255044967753962742426009722905),(392,136901949841561),(393,4239531216986871672426098831982725),(409,968375087236718727),(413,9408825870374608806038),(416,15385134030717125541914),(418,1031444175261311109),(420,1711537190439657492),(421,851279847053607069),(423,3210048754887929675801),(424,59380406648914),(436,140200551743650),(438,9445881505702342918306),(448,572023679639806007),(450,1540300898059345987),(453,887298196832829572),(454,896305396087570564),(459,1531279404817858637),(460,14352044305545041469484),(462,15302492357),(463,126454307168284),(464,15302434948),(470,3800421137435417001991),(472,8191327264457945718919),(473,8265109703064537825376),(475,126458200178887),(476,11363649242107861958661),(477,126457663250566),(479,47832447229977),(483,10330541510782464761876),(484,186922479812617),(486,15053020595190753755202),(488,923326993851793540),(489,1153061707440677054),(490,932334193106534532),(492,1787965339506745350),(493,986377388634980484),(494,6896281739058815592781131782127682),(496,14021056786419528867872),(501,14093884495994609393686),(504,1153054011731583152),(506,1697926885352685623),(507,76775681912113108056670382),(508,105016045478050),(510,8302034751047588905101),(511,68010194731457824743915660),(514,1040444776908980367),(516,115465402853049207104331808),(518,153933305790481),(521,851281496253997222),(523,7637744768020833730696),(525,1148544913069760719),(526,77379554481080115515359377),(527,127008090284239),(530,572019281861730324),(536,66524144902180),(539,508960090381336593),(540,2271892347914856037619194541916176),(549,3813571725788089097428966604677465285943738412),(551,14094852773211485651023),(552,126459139391609),(556,15301247017),(558,224307217989731),(560,72544293924459573616550036),(562,557139516568461742687678242949),(564,1396185707164614678),(571,423386195876323335),(572,9445881507353825247377),(573,3210012722242485690388),(575,125355600781412),(577,62128916865053),(586,9445854485206170796184),(591,136904230830121),(593,131951596871704),(594,15090972416054921527321),(595,4401748402645823513273701432918152),(596,1153061708514443439),(599,436899197472735252),(603,2039860),(613,69825498374176),(616,67102983767830900373586054),(625,126457864577158),(626,311992929976338370547801489474),(627,311992929939422362203222278210),(654,229254952820761),(659,22817759300),(667,544753163523785915085282771088),(673,77379554490088964775714969),(675,8120721461),(678,53331683049501),(683,186923486994500),(687,1121528813467394201),(689,1085494518219399334),(692,1035953268822319128),(694,131951194325124),(707,1117024660258783260),(713,1878101112252096594),(714,4686022494353596063769),(715,186923755429908),(716,1148550411231920273),(722,208915397386285),(724,13429734148748914294828),(732,15436415097),(737,1148522919614660648),(742,77380661375799826956157078),(744,9445881516149313994914),(746,1878051625705553965),(747,510088727061914898414886371472),(759,71334740861516989099909253),(765,66527768715296),(768,1396185707164639254),(782,169328750534676),(783,4685968444562810036279),(787,549498531724279837),(792,1697926885352685630),(796,636378256888360177224578637959),(800,1148550411634614455),(810,65288783476248604302254213),(811,8191210140627708854419),(812,1769950938648330244),(813,136905305030680),(814,1787965337157812228),(815,140202498285725),(817,1823994134176776196),(818,1842008532686258180),(819,1396185707164639270),(820,229254348840980),(821,4686022485559650861111),(822,72845344589573134576918664),(823,3547445),(824,15237560078127449128986),(825,3209981195944173182996),(828,3547409),(829,65289927187903518518485139),(830,391851654179627033),(831,1531393204606640157),(834,3449113),(835,3514649),(836,3547417),(837,544953148775759880),(839,9445746394417134674080),(840,3514653),(841,3547421),(844,72846082454832482526281868),(845,14315123785353289572356),(846,3252517),(849,3813849393540736296070471724484211554981560324),(851,544953148775776264),(852,544953148775776276),(854,14352044320389790793794),(855,1540287703248683030),(856,1783483730447679532),(858,1842030525603495980),(859,277330607474187983474303238160),(861,508962289740382240),(864,186923486953549),(865,131956428505129),(868,762603104460553606615871422470),(869,210015244501047),(872,999920074092650643),(874,3547447),(875,14942340130748496445506),(876,8301958157414907936913),(877,15053034108739421585474),(882,3547457),(883,6896281737547621384237903067496468),(888,756685010740740136),(890,14610298737421724516418),(893,8191340761509577040022),(895,67076048199709),(896,67076719362077),(903,69825498636358),(905,25502253115),(906,1026900988382969956),(907,1396163716931960851),(908,77379554490087315038904480),(912,1720444883154165815),(913,127008022913159),(915,963850593599782998),(916,819735405523927094),(917,1035908187637710950),(918,684627416702812184),(919,27985223757),(922,1008886589873487968),(928,486442092244631584),(931,9408825870374407446678),(932,3481969),(933,7969822190145161576581),(934,1860053722890649650),(935,657604719426961424),(936,1117012568181407864),(937,9150409303414520447096),(938,127006882062505),(941,8892402626147359522989),(945,572008835561480217),(946,9445818464106740195533),(948,279252317310844960),(949,7969961814928219381896),(960,85771571437601),(962,14648255077280829849604),(966,1153061706366836926),(972,22817841243),(977,1035946675980648595),(982,1148550411433287887),(983,139653278580857),(989,93695846661227923003334678),(999,125356540370998),(1005,520014102812356786808349774545902649942038),(1009,4685909895567288541209),(1013,77077913344508114605678737),(1015,193521630584926),(1018,8120565792),(1021,1540287703248216083),(1023,633900261816965561004399460497),(1025,9445746396616225054880),(1026,140202162446502),(1027,434205),(1029,1026940575633997924),(1030,1966243),(1033,130857387606222),(1034,175929443950609),(1038,1148536666665394383),(1050,238718271262851104),(1056,1261023840260227080),(1060,175928370511901),(1061,1720444882952609847),(1074,3394507171931082637332),(1076,3394507171931082620936),(1079,8302007711856162185364),(1081,7969961814377993674887),(1082,118210788769887),(1084,1116972980930379896),(1085,140754602909886),(1086,229252738228244),(1090,7181353014),(1091,277331515939669825596911108140),(1098,193520556679200),(1104,229252738228249),(1109,14906410433264178528288),(1114,3911115115426409390098),(1116,227056332455986),(1118,14647106643980540108804),(1122,1540287703718486098),(1123,12618036870511105556559),(1124,1589788262325731348),(1125,6936804533563372576901),(1126,210015244501054),(1127,188022797295638),(1128,6383316631413488566420),(1129,229256362344525),(1130,828746454008995975),(1131,6174449684),(1132,28412966809682178847457300),(1134,12544263402265765904390),(1136,169328482099225),(1138,3383639),(1139,3383607),(1140,3416445),(1142,572016532814282784),(1143,131401304367238),(1144,10330568524683647590420),(1145,1720444884228038718),(1146,26297162157915840696205332),(1147,3468379716618840866835),(1148,67076988043346),(1150,28412966733120985182158868),(1152,572019281995685941),(1153,3383679),(1155,175924612112401),(1157,1387137825643929625),(1158,1387154318519672857),(1159,277330608876338710703568863248),(1161,11437553349376742924335),(1162,463926293131091990),(1163,16107995257),(1164,14095024016102882418743),(1165,29319919527919614859411478),(1166,3137889),(1167,1724931989905735712),(1168,122060287959175),(1169,833250051756556328),(1172,572004985123282969),(1173,1148519072331514006),(1174,140200082071702),(1175,3416405),(1177,29319919527919614859722784),(1178,9445746394417134698656),(1179,3514721),(1180,436900847075852320),(1181,3726521555206640369705),(1182,3449173),(1183,136904298913942),(1184,1153061708514517182),(1185,1720444884831944759),(1186,140203236507823),(1187,3137857),(1188,1035953273654157408),(1189,3219739),(1190,7010469897823791005838),(1191,6825997952935096811548),(1192,8191061518541202309262),(1196,1400689311288770615),(1198,216195324048515092),(1199,59848580340445931772117127),(1200,175934679687200),(1201,140202229817497),(1202,243223518479818758),(1204,3416373),(1205,14020912730611724492820),(1206,1955580069388444942356),(1207,45083533918237),(1208,3025572302003441532948),(1209,3579082725450399875092),(1210,1080989265096024088),(1211,25502253085),(1212,1720444884026662999),(1213,3514709),(1214,169880049975316),(1216,118209849516095),(1217,968373436022988947),(1219,123709488152729),(1221,14647012062339038109700),(1222,9445881507353825247385),(1224,3557179421),(1225,139654687866921),(1226,77379554481079015601078406),(1228,279253417023815712),(1229,3800277004653611393031),(1231,186923486994452),(1232,176475173437460),(1234,186922815430676),(1235,132506654990534),(1237,572010485164728342),(1239,1396185707164614694),(1240,124830114018639879542071318),(1241,186922815430681),(1242,571987392601571360),(1243,69825162887200),(1244,65288783422205409042309253),(1245,9408924972110761820336),(1246,2271904730338006202848682145497134),(1247,131952670867480),(1249,69824827482167),(1250,1724930340168548422),(1251,3137847),(1252,38387896201690914952200230),(1253,1008890439305035872),(1255,8892267488468502978696),(1256,92369178206232),(1257,188022797295686),(1259,549492487162134560),(1260,549492487027818528),(1261,169328482099236),(1263,67103315912816914985099409),(1264,1441221703438303264),(1265,1396149973036736550),(1266,38387896215219308503482400),(1268,572010482681421862),(1269,3514711),(1270,140200082071705),(1273,1013430327178879174),(1274,23689936928),(1275,436900847075967008),(1276,77380144799411770892746909),(1277,279252317310812180),(1278,1585329197751697440),(1283,53332488298513),(1285,140754602959031),(1287,140204444410009),(1288,1148531717184946326),(1289,69824491528212),(1290,3210102794234831904775),(1291,109413756493959),(1292,1144046262788087982),(1294,25502367835),(1295,633893310382795288094421811357),(1296,118207835963539),(1297,98966515687445),(1298,186923755470930),(1300,208930027044884),(1302,6174449689),(1304,8855419053362740609158),(1306,9445818464106672685228),(1309,9408839379524223475862),(1311,945824577910313307724025806892),(1312,1860040527677186103),(1313,140204444623079),(1315,175924880547857),(1316,118209647976595),(1317,68008866570379870677942408),(1318,810740298077765657),(1319,6509994009),(1321,208915397484645),(1322,16107995177),(1323,25502122067),(1324,27985150020),(1326,125355600781352),(1328,131952670449704),(1330,1387137825643986969),(1333,7674566194725924208775),(1335,369324309858295813),(1336,1121500773102297238),(1337,186930197839892),(1338,1720444882952634419),(1340,1396163717401862163),(1341,1585336894333091919),(1342,279253417023766550),(1343,1261030437799796756),(1344,113260906021007),(1345,68010047175511386971357332),(1346,124830114095222515898785879),(1347,140203706269879),(1348,1148554806459539606),(1351,3579037663062961340436),(1352,122105418738546643587923990),(1353,186930197921874),(1354,136903559774294),(1355,101167351193623),(1356,69822218352273219801628804),(1357,2629913),(1358,846777897163235461),(1359,127008022798471),(1361,1396146124611698710),(1362,69825162829856),(1363,229256362557532),(1364,7674552683927042113669),(1365,10330415389651463372805),(1366,9445881507354093748381),(1368,62870636653085369849487502),(1369,235301662793748),(1370,631416522281496055744790970503),(1371,29319919505397767626555414),(1373,125354794885148),(1374,125358687567913),(1375,9371909852130196578344),(1377,86321730322579),(1378,140203706269883),(1379,136905304703076),(1380,136905305538646),(1381,828762946817564807),(1382,66497561681378247422673036),(1383,1040432681274491015),(1384,67102135271651103778979985),(1386,101167352111254),(1387,1148541614534877334),(1388,131951059410985),(1389,4665503909834666873650400097124486),(1390,72846082459336082153635976),(1391,25502408796),(1393,9187451426842921345172),(1394,210015244632126),(1395,66524614623264),(1396,140754602934335),(1397,93701196901639459355156502),(1398,9445881505701738938530),(1399,140200014946457),(1400,1396149973036507155),(1401,136354743590953),(1402,1585336894333083680),(1403,140754602877111),(1404,571987392802979862),(1405,127006345191559),(1407,1117015317564457080),(1409,14094708658021262041135),(1410,8855365009064546492550),(1411,779215654804922503),(1412,193520556703776),(1413,3113067),(1414,208915733028965),(1415,25502244956),(1416,25502122043),(1417,1720444884831576111),(1418,1400686560898859058),(1419,140200014823574),(1421,1396146124343336982),(1423,1148550411231936702),(1425,175925081907217),(1426,210015244501051),(1427,175930383753248),(1428,122060287959187),(1430,9408956497308086419646),(1431,118210252169382),(1432,210015244501039),(1433,8892262985418631422092),(1434,2271899778577775274351287710793772),(1435,33854018585804027250196524),(1438,132506654793903),(1440,572024229194088480),(1441,136354743648297),(1444,63473212927221098099327446318045315116),(1445,262463237744567271133242507268),(1446,186923755388948),(1449,572010485298987040),(1450,1153061708514517214),(1451,1148554810352263390),(1452,1153061707238965410),(1453,67077457559584),(1454,122408425186410819356295234),(1455,1261023840260243476),(1456,140202162454711),(1457,193520556818464),(1458,193520556818461),(1460,1080983771162443888),(1463,3579091739247663906836),(1465,9445881515601102094542),(1466,193520556802065),(1468,210015244632158),(1469,77380661380312225092485265),(1470,2576128491667288936085707345477676),(1471,8892267488468502978700),(1472,9445881516150320627874),(1473,6493974569610130817159),(1474,8412548563055132721192),(1475,186922479886361),(1476,544988887534764064),(1477,968375087236694163),(1479,1396172513025081391),(1480,15302197369),(1484,3407993),(1485,2793593),(1487,67103352950414751847989380),(1488,140204444598503),(1489,8191210140627708829838),(1490,7305658333200229924999),(1491,756688860172288040),(1492,9371702650813209567272),(1494,15101255833),(1495,9408654724793481052317),(1496,1085493418036592804),(1497,1540298698834763798),(1498,999917878961954969),(1499,131404995559591),(1503,1035946675980648582),(1504,50780529785106249844572200),(1505,972878684850626695),(1506,126455112474664),(1509,62870636653085369849487496),(1510,16107503737),(1511,136905171460193),(1512,55616491367525793297211525),(1514,6678478045741919027240),(1515,1040449723772100743),(1517,517280375472380627374134697397609155411974),(1518,508960090381459488),(1519,136904298913975),(1520,69827109437502),(1521,8818584116407047618694),(1522,12617964804669589348377),(1523,32039965665479349388754948),(1524,77077913146324988097437841),(1525,9150292209824074612856),(1526,140203907670214),(1527,252559716987521837668862312452),(1528,169328482099220),(1529,8523817052),(1531,279252317310812185),(1532,8302034751047790600349),(1533,66526292525078),(1534,436896997912608790),(1537,11437553330685045284889),(1538,572017632325910560),(1539,6247229765881803170348101124898822),(1540,1531277204183556121),(1544,7674566190327542120583),(1545,27985190980),(1547,1008926177124515936),(1549,614085967227482249434072531092),(1551,8449455562006065258644),(1552,14611532850164400504864),(1553,14906410421715883860000),(1556,828759099802173573),(1557,1148554810352263265),(1558,5838905373),(1559,9445881514501254799550),(1560,9445881516150522241214),(1561,8744747577974843482260),(1563,391843407708004377),(1564,1153061708313141438),(1565,1153061708514320574),(1566,824258249356419222),(1567,1711493765636849756),(1569,118761685901462),(1570,9445818463005617553553),(1575,279253416822439958),(1576,119687567288493311217205314),(1578,1783483732796751938),(1580,10939727924),(1581,1720444884832075831),(1582,15385134050509878386741),(1583,16108011688),(1584,15973802119),(1585,14093884496543895789647),(1586,968375087236694169),(1589,208915397443661),(1591,846844681832268992830538719254),(1592,104465954168995),(1593,1585329197751713884),(1594,4685981935568670859284),(1595,140203907670182),(1597,9408960997608910422173),(1598,101167352037529),(1599,1148550411634614491),(1600,1441205211233648665),(1601,262473513614020486333089488917),(1602,25502253147),(1603,122060220711095),(1604,77380144799411771899355281),(1605,1711543788449021997),(1607,25502408812),(1608,15089828501747556081668),(1609,855784546662424726),(1613,1153045214363517085),(1614,175928370511897),(1615,229256362385485),(1616,11807303344999421444116),(1618,855785096552431751),(1619,1819512527802261548),(1620,229254953140306),(1621,13909236889828251312135),(1624,9408668240540165488793),(1625,981897982156013608),(1626,1860056473280430135),(1628,59243416400319521383055493),(1629,169333045501988),(1630,32040297805993102333558828),(1631,53175367061162517051377537936527605766),(1632,1008905282778824725),(1633,1711537189365915684),(1634,702640708921819161),(1635,1540278906819895303),(1636,77077876473537962840424601),(1640,1026904284635504661),(1642,88520954478620),(1643,88520953921552),(1644,756693258352263196),(1645,8264848494286016135264),(1649,105015642783906),(1651,140203907670241),(1652,25300795460),(1653,126456051449897),(1655,1842008533156143110),(1656,3911115110478472429574),(1659,55616233081574214498426901),(1660,1387168612171005997),(1662,549700692219197857197966205078),(1663,1720550988039798831),(1665,1116993323036344440),(1666,1116978479696379925),(1667,75263934134592488791523476),(1668,72543998668459206308331653),(1670,56825896815999337094086789),(1671,7674638256168252833927),(1672,1116971880478351369),(1673,1116976830361927800),(1674,132506654728358),(1675,9150598491985956544632),(1676,9150598490336890331256),(1677,99516339634323),(1679,1117016417612955768),(1680,136354877866085),(1683,76774980719650129333895310),(1684,1013430327178879111),(1685,69825498636343),(1687,55617266207344130883035289),(1691,14093884496541143916583),(1693,17114456239),(1694,1121528813467402393),(1695,9408956494009484279928),(1697,614083548268930285512661434488),(1699,127004733988935),(1701,1116971880478416921),(1702,9408915964910768808070),(1703,9150292210922579591288),(1704,8782530966338594028248931724574726),(1706,7342632904284024488068),(1710,11438021766069187133462),(1711,32039965665502441817620524),(1712,62124084854801),(1713,1026906484531077148),(1715,140204444147865),(1718,7896021699202881994838),(1720,824253300950188182),(1722,77380439947316950446899353),(1723,115465033918157287351574610),(1724,13691822215),(1725,7895967656007152246870),(1726,117661570228367),(1728,1391626030229389320),(1729,1116978477548707933),(1730,136355549839480),(1731,1013430327178879126),(1732,1026943871618064480),(1733,1026913084218744856),(1734,9150648017835143397476),(1736,1955517018993661739016),(1737,1008892084880678937),(1738,127001042673703),(1739,67102135271651103980306574),(1741,136354877866025),(1742,8302039249149591093288),(1743,828762948294164630),(1744,1121520014555553928),(1745,27917795376),(1746,616561847379731896039025410102),(1747,9408843893572164190248),(1748,1387164214258737193),(1749,16108011561),(1752,77380439947315850935247001),(1753,1121496924073246873),(1754,1387137825644060713),(1755,571987392802979860),(1756,16644964520),(1757,74959046177398833338679416),(1758,136355548954665),(1759,1148538315932745878),(1760,1040432131384615062),(1762,125354526957592),(1763,1062975419832369284),(1765,153933305774097),(1767,136354743648359),(1769,85772108308513),(1770,139653413634174),(1771,126458870407264),(1772,139653412798505),(1773,126459138850857),(1776,756690509506084885),(1777,1724912745834659862),(1779,633900262407274882162121506936),(1780,262470492037476332790977019913),(1781,125359358795872),(1782,131956697071719),(1783,125359358877792),(1784,1035951070872805472),(1786,15436906617),(1788,126458870571104),(1792,125359358943328),(1793,229254348840996),(1794,125354527105048),(1795,131956428709984),(1799,125355601100824),(1800,101167352012950),(1803,101167352086678),(1804,8191286718314249896081),(1806,238710573406298120),(1807,1116972980930379817),(1808,136350717411356),(1809,131951865307164),(1810,100063678742580),(1812,1117018066947211360),(1814,1261037034668236817),(1815,14906410425567597223968),(1816,6789122479188067098759),(1817,1085497266528452719),(1818,123314344747334449559617602),(1819,455613017328971942353361403920),(1820,252559716987521837669197955076),(1821,15089733919008555704326),(1822,15301812327),(1824,139653412798585),(1825,126454038732824),(1826,9445746397716005126289),(1827,1040435979809628329),(1828,131952670466088),(1829,1117018063188721767),(1830,1144014372185038888),(1832,13429734148748914237484),(1834,140204444491959),(1836,8188272737),(1837,25994967578498026805706756),(1841,126459139768406),(1842,125358687854678),(1843,1035947775090065607),(1844,1589821248144351237),(1845,140203236450511),(1850,1080963426908545158),(1852,9371959419221404950654),(1853,47832312987677),(1854,2150165702038093076343659325390877),(1855,132506655056079),(1856,175929444253737),(1858,75264524615086170844102863),(1859,1697982966753828884),(1861,572010485164728352),(1867,963856087936049202),(1870,999917878961782916),(1872,633894821650777292973083459718),(1875,8855401011470265655346),(1876,2150175607069896720337866682720260),(1878,1787965337627672585),(1880,8191210155471317213326)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2730338 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4840c880370f61 0x18cc4e38600806f 0x120424384d30216 0x6dc3be412186ba) (w 0x3d414d8e388323 0xddc300866701c6 0x1ddc37286d510fa 0x16dc62d83930efa)) (q (w 0xc04050854b0aba 0x1ef20dbc35d048e 0x23a42968b0d0c96 0x272436681c709a6) (w 0x6dc10f8667136a 0x185c1ae86030f6a 0x1ecc01b848b095a 0x181400082e70972))) (q (q (w 0x31ec01641b7801e 0x122c4c887a1036e 0xb9c01b84b90f66 0x12b400786050002) (w 0xa5c521865a836f 0x3c302800105ce 0x2c30041b7836e 0x27a456f87710daa)) (q (w 0x2c183423d86ba 0x1b54005c2e70612 0xa6e0858488852f 0xec0b481c71069) (w 0x30a412f82bf03fa 0x344092856d0106 0x2e8431a8481090a 0x3c173802d1486)))) (q (q (q (w 0x2a7c24783350c2a 0xabc2ac826a8077 0x103c4de40d19432 0xddc67f8c5b0bbe) (w 0x1b743be8b0b0c46 0x1b3447386d511d2 0x157410f86671392 0x185c26084b301a2)) (q (w 0x152c15a8651054a 0x417383010142 0xd7431586150c06 0xecc24240d1801e) (w 0x1f4c0e384d31372 0x264430b89b51392 0xb9c5e7855d043e 0xec1ae848f066a))) (q (q (w 0x644319426b801e 0xe34092848509a6 0x156412d8c2903fa 0x9ac2db85eb0242) (w 0xec1ae80d10c96 0x123c30a8a9f083e 0x181400081b7066a 0x2401b846d001e)) (q (w 0xee097856c806f 0x34630180371c1d 0x486007835d0059 0x64624887191ae9) (w 0x202a0dbc5cf185d 0x6445b48cb30afa 0x180c0db84f903c6 0xd5432383d31486))))) (q (q (q (q (w 0x208452186c284d7 0xdc068812104d6 0xdc24f88208243 0xb0449d85a884d7) (w 0x1b5c4de873d04ca 0x18bc24e83e9081e 0xdd2132c6230d96 0x7b60e381ed15b2)) (q (w 0x1df456f8b0b04c9 0x28430b80bf0ee2 0x19c2132c2e70602 0x103c59b89bd0942) (w 0x173c2088564854b 0x150c6c38ea6855f 0x35d40c882af16d2 0xc2410f810b09f2))) (q (q (w 0x239c36f81ed13c6 0x228c6d486bf12d2 0xb4521864705ce 0x152c007812104ca) (w 0x180c068826b0922 0x14b42208d9c83db 0x253c0f48db11006 0xb40d384c3095a)) (q (w 0x20ac69e864b1486 0x3c30482e703da 0xdc068826b0922 0xee01d848483db) (w 0x2f6a0f6c1ed096d 0x316c33385bb0446 0x163c47389690d96 0x1b7c3b8877d019e)))) (q (q (q (w 0x2fc57c82c50dba 0xc0405082cf1d02 0x9ae63a82e70c2e 0x2972157c6031045) (w 0x33c11042b58c06 0x28430d89e30612 0x2902160c2e70602 0x1994110845d08be)) (q (w 0x278c1848223019e 0xbcc10083010142 0xb9c4b48db505ea 0x804160862511ce) (w 0x23a46da82f305ea 0x1b7c44f88e712d2 0xad4740857d0dba 0x180c302800105ce))) (q (q (w 0x484007854b03da 0x49424240cf806e 0x784535403b8076 0xc045f18bce8243) (w 0x4840678037001e 0xd7413240d181a2 0x290c24188a283db 0x73c25f8aa5005a)) (q (w 0x180c411805d0faa 0x33c01b800f01a2 0xb45218a5480bb 0x180c4118795023a) (w 0x33c007803700ba 0x346521802c80bb 0x3c01b8823023a 0x142c05a808b019e)))))) (q (q (q (q (q (w 0xdc23f408b819e 0x88627f8b56823b 0x202c1108d2b0059 0x474451843f088a) (w 0x33c007808b0f2a 0x17654a860300ba 0x3c1ae8c2b0059 0x14e455e408b819e)) (q (w 0x47601b881f00ba 0x172110c53914a9 0x88402e42238af6 0x88602e803714c2) (w 0x9943be86e50269 0xc04050872113d2 0x33c007854b01a2 0x22c111811d00ba))) (q (q (w 0x208a02ec221096e 0x180c135811d8b3a 0x134c016835d0326 0xdc004803b02aa) (w 0xee02e848f001e 0x8543e386031ac5 0x33c0e781c7006e 0x1e5209ac05d091e)) (q (w 0x4d43c3857d0c06 0x17401b812b0076 0x44e880cf03ae 0x201dc605006e) (w 0xb41ae860504ca 0x123c095821502aa 0x1ef441587dd0f36 0x71c0e781d70076)))) (q (q (q (w 0x33c01b800f0a96 0xb201dc05d0012 0x152c00081ed12c6 0x20ac02e848f001e) (w 0x283c02e4135806e 0x9ac08e8b5a8327 0xb41ae86170c06 0x181400081350326)) (q (w 0x26fc01d800f006e 0x3e4510403b806e 0x48406483d10366 0x8542228097090a) (w 0x123c139812b1966 0x1e9c3c387c70ac6 0x152c4f48265043e 0x21242ed805d0012))) (q (q (w 0xafc1bc81d7038e 0x181400080cf06ee 0x3c01b803b0116 0x4d6521803a823b) (w 0x8141ef82a30549 0x25a465988cd0c5e 0x1b7c2b182731206 0x87c41387a70dba)) (q (w 0x185c4f48265023a 0x41738135005a 0xc04050854b0c0a 0x174067800f006e) (w 0x17601d808b0bb6 0x18140008265055d 0x176c00780370a96 0x34402e803b0116))))) (q (q (q (q (w 0xdc40e040378076 0x2545d7403b8152 0x28c201dc03b032e 0xa1c263805d8032) (w 0x7402e408b8992 0x33e0f5841c80bb 0x113208ec39116f9 0x3458281990122)) (q (w 0x64e2078248826b 0x342102c57b112d 0x86a068c00f06ba 0x1ac210dc1cb0976) (w 0x4445f742218586 0x2d3422b830913c6 0x238436686c712f6 0xc0405083570a3a))) (q (q (w 0x88e2c180ef05ce 0x434075820317dd 0xd7462789fb0ed2 0x43617383010142) (w 0x1afc26985f71969 0x81c1dc8e9d12e2 0x305a103c2e70042 0x2564300426b89fa)) (q (w 0x19f440f42c18c2e 0x1a1c0738840858b 0x12dc173890b0d8e 0x278a165c037001e) (w 0x99c19f806f17de 0x19dc3468171011e 0x51c4c58185030e 0x39c18080a10222)))) (q (q (q (w 0x1b1c34886bf11ce 0x189c5af82e71216 0x17dc22a8457004e 0x152c261896f08d6) (w 0x1b1c4bd868701ce 0x3c25b82e71216 0x2c22037c2cb006e 0x293c01b408f9192)) (q (w 0xa9462d4171896e 0x1b2c2608cff0b4a 0xb42358617030b 0x290c4bd877101a2) (w 0x1b1c33786df0eee 0x238428e87dd0d7e 0x1f54511857b0726 0xc04050854b0fb2))) (q (q (w 0xdc00782e705e2 0x71c29642a5896e 0xd740d38a7d095a 0x13cc242810b05ce) (w 0x122c25b800f0c96 0x444111816a834f 0x2bc458185a5040e 0x240c3b883930c02)) (q (w 0x744451826511ce 0x36dc63a86bf0cde 0x152c07788e117ee 0xd74406861705ce) (w 0x12dc01b800f034e 0x71c5fb41a78916 0x22c31f852d06aa 0x191c278841b1486))))))) (q (q (q (q (q (q (w 0x12dc17381a7005a 0xa942458037001e 0x1ddc3b88184834f 0x1afc33788d70dbe) (w 0x176c07788e10a3a 0xb430b835d040a 0xb9c18080a10a96 0x223c4498037001e)) (q (w 0x290c44b4185896e 0x69c0c2888f0af6 0x1b7c3b88c8a830b 0x12cc4b4866f00c6) (w 0xc0405088e10982 0x612031c35d0c2e 0x1be03781710c06 0x26ec2db862f0059))) (q (q (w 0xb7c22380d10be6 0x207c44485f70c96 0x220455e857b169a 0x25ec6e587910c06) (w 0x1afc36389030d0e 0xdc00780ef11c2 0x3272068c06f096e 0x185c1ae8c5b128e)) (q (w 0xa8c088810c82e3 0x5c44f4835d189e 0x290c01682e703aa 0x21fc00784b70a96) (w 0x180c440803701a2 0xb60378ac900de 0xb425b83bf001d 0x33e4311400f806e)))) (q (q (q (w 0xde1988000805b 0x133a037c38f12d5 0xf3c294853103d2 0xd7453e40d187ae) (w 0x4460e48cc4821b 0x5c647289031aed 0x150a0c2c3570731 0x10ec62f41a789da)) (q (w 0x13e44c681911966 0x124400781a703d2 0x35d421d8cb2840b 0x19ac41584d30322) (w 0x81441786171202 0x20941d38491034e 0x18520c8c1e9001e 0x12440c88819065a))) (q (q (w 0x6443258e488323 0x317a0c8c00f104a 0x185400781a78c96 0x124430481911246) (w 0x8160078c5e8323 0x25bc173855f1031 0x64430287c70002 0x42c159420788a6)) (q (w 0x165c1574223801e 0x88c23a8709125e 0x3c41283a708a6 0x88c07784b68447) (w 0x132406742238f4e 0x99615a882a819f 0xb12152c22b005d 0x1442162c81f074e))))) (q (q (q (q (w 0x369a165c42b09b2 0x141c70c42cf8a0e 0xbde114830c85e7 0xc16065802f010d) (w 0x2ac4061805709c5 0x146202bc04f012a 0x12ec6f08c09078e 0x20b2183c7c70286)) (q (w 0x1f1a18ac825001e 0x13bc74241a18342 0xcfe5998cb28663 0x2fa464d89f9012a) (w 0x7ac27c84a9175e 0x2e1c3c387c7088e 0x1c24344892f081a 0x4545f280010e22))) (q (q (w 0x20941d387e5058a 0xb1640f8453001e 0x1e9a1a9cb8f0d61 0x12e43028a4d141e) (w 0xdd62828b5886e7 0x25c09087a30de1 0x1f1c3c38215088a 0x3c0e381cf03ae)) (q (w 0x39321c1c12b091e 0xe0c4db83550622 0x20bc25c8a4f0f4e 0xc4613284b706e6) (w 0x20640858a89157d 0xe0e3fd8de886e7 0x112a025c4b10095 0xdfc2ff82e9053a)))) (q (q (q (w 0xbd465084b1193a 0x25a433488e50dc6 0x75434186810d0e 0xe1e0d18c1285d3) (w 0x304c51281a31045 0x12e446b8453125e 0x6fc45e85c28347 0x231435784d318a2)) (q (w 0x1bc40b981a30e12 0x114c1ef88271036 0x3d40e787c7038e 0x1c3c41784b911ae) (w 0x207c0078825074e 0xaa412043898622 0x2945d2832d0186 0x2e9c1c480791c62))) (q (q (w 0x75c3c38097038e 0xf3c1db81cf0f8e 0x1aba1c4c311001e 0x1c2440c88c51d52) (w 0x206c5e881a3065a 0x114c0078825104e 0x1e1c0e787c7038e 0x12e446b80f503ae)) (q (w 0x42c48a82ae8347 0x3c41283890346 0x12e4188881f07be 0xeb41ec41a3896e) (w 0x246c40c8c5105ce 0x209c40d810b0252 0xeb415c42af88a6 0xae622982e705d6)))))) (q (q (q (q (q (w 0x1041968adb1255 0xae415783d91032 0x206c40388d719b2 0x12e40078825104e) (w 0x206c62884b7055f 0x20bc1ef84d3104e 0x20941d389330e1e 0x114c0d184b9001e)) (q (w 0x12e40a08311103e 0x23c41b98b628347 0x1a240ea8a4d0296 0x267c497871d0e0a) (w 0x215cc81f0972 0x1f1c15783738202 0x8bc37a84d3157e 0x209c40d84af16de))) (q (q (w 0x25ec3b787050dca 0x114c37e88e5118e 0x24bc38e800f104a 0x1e9c40f84b9133e) (w 0x2117c0db0572 0x73c3e3810111ae 0x36c15c87a7045e 0xf7c18884b90346)) (q (w 0x73c01e8b648347 0x235c00081010f8e 0x239438e876f118e 0x1bf4497897b0dca) (w 0x114c25c899f0e0a 0x36c00788251036 0x4dc0d08818807b 0x4de3e381cf0972)))) (q (q (q (w 0x7cc65985010761 0x1bc40978137105e 0x4081810101f6 0x207c24784b911ae) (w 0xf606d81a3007a 0x2080cc431965 0x6240e1413794e2 0x12f43344189838a)) (q (w 0xae20e2c68305d2 0x39a472d41f381b6 0x12e40ea8b6316de 0x90c0208a1710ea) (w 0xc04193831f15aa 0x11b406d800f1036 0x1e9c25c8a4d03e6 0x62c19f422f8216))) (q (q (w 0x77405281bd02ee 0x191431f418b97aa 0x684424882f06aa 0x8bc40c81d50f8e) (w 0x349a0d0c03d0f4e 0x7740c580a517d2 0xc1a0c5c7e517aa 0x1b8c4978685126e)) (q (w 0x62c0d086df0dc2 0x8bc0858a4d03aa 0x36c25c81d30f0e 0x62e0d1803d0f4e) (w 0x134c2828b53105d 0x99425c81d50316 0x62e01e87a703e6 0x1a0c0788b35154d))))) (q (q (q (q (w 0x17dc22a83930852 0x2a3c432808f0296 0x206c13285db0316 0x12e40ea80db104e) (w 0x25ca047c03d0f4e 0x12e40478391085a 0x36c01e87a703aa 0x9cc0958100807b)) (q (w 0x32ca047c48f0346 0x502078cc3b10f6 0x20ba047c4b9011e 0xba40a841019d16) (w 0x12c44eb418b83aa 0xb3c5d441a18c32 0x207c0d1800f104a 0x104409041f3811e))) (q (q (w 0xda41208095174a 0x2064695882f06e2 0x235403c81c3065a 0x3c3f286f1174e) (w 0x1e9c0e787c7038e 0x75c3c380ab03aa 0x2aa421f8e48845f 0x2ac18186d1045e)) (q (w 0x7cc285800f104a 0x1f1c01e808f103e 0x1e9c0eb8787039e 0xfe4061422f83aa) (w 0x191415d41c18382 0xd0c695882f10f6 0x1f946d982791032 0xaea120c7c7001e)))) (q (q (q (w 0x90e321887b0bd2 0x3041d68b8f02d5 0xd541b783771032 0x189455f85f90486) (w 0x1dbc46385111622 0x1b7c36687090e3a 0x109c2ab8a5912f6 0xa2401f80cd071e)) (q (w 0x38c120827b051e 0x2a41a5800111ae 0x1fc04881970382 0x1f94413881b0042) (w 0x126c3c3800f104a 0x207c22987c702ee 0x29406c86f08183 0x71c0608ba7037a))) (q (q (w 0x7543d381d70f0e 0x73c3e38cb302ee 0x23c01e81a3045e 0x3aa2060c4b903e6) (w 0x267c36086af0056 0x1c6c49788e50aae 0xea015c4530e3a 0x19140008b81069a)) (q (w 0x1e1c628882b055e 0x14645ba88950866 0x33643f288271036 0x20bc22989330302) (w 0x3c41283a70e1e 0xdbc09486fa8077 0x20bc01d802b1032 0x206c1d3870f1266)))))))) (q (q (q (q (q (q (q (w 0x5dc0078825104e 0x32cc0a0881f08a6 0x172c322863a8077 0x10cc015851882d7) (w 0x206c577881905d6 0xae0078825104e 0xabc62881a10de9 0x20ac015800117ba)) (q (w 0x604413881b02d6 0x2afc5a9402b8806 0x207c0a0802b105e 0x7cc25c80c10076) (w 0xae0d1803d011e 0x186c08d88e706a5 0x206413d86dd0bf2 0xdbc1b488490e02))) (q (q (w 0x209c32280f106aa 0x40400788250fca 0x1f1c40f882b096e 0xdfc2f186288077) (w 0x1c9438e86e511d2 0x304015803b13fa 0xae0d1808f0972 0xee0e480e71941)) (q (w 0xdfc311827d1975 0x1dc4514403d8bf6 0x1a4c0c3408f8e0a 0x2047c4c3011e) (w 0x83400040c1869a 0x40610c800081e3 0x208dc3270001 0x232c000414185fe)))) (q (q (q (w 0x41e178810682d7 0x2082c1050001 0x3ec00040fd81fa 0x40e081800081f7) (w 0x20d0c6070001 0x84c00041a3865e 0x7ce19180008383 0xcf2106c3250001)) (q (w 0xbc419c421385e2 0x8be17883368433 0x2120c2f104dd 0xd2c000424385fa) (w 0x9be54e800084cb 0x2144caef0001 0x2e1400042af9492 0xb3e60f80008573))) (q (q (w 0x2174c9830001 0x19ec00042eb97d2 0xbfe32a800085fb 0x2084c2f10211) (w 0x324c0004303987a 0xc461788cc0860f 0x2191cdc10001 0x346c0004325975e)) (q (w 0xcbe6978000864f 0x219bce470001 0xbc456643399496 0xcfe1788536867b) (w 0xc4a1a5c2f10b25 0x39d4000431385e2 0xd4e1788460869b 0x63a000cd6d0001))))) (q (q (q (q (w 0xbc41ff418f85e2 0x119c2ff8a6485e3 0x332012c027004a 0x64c4664027888a) (w 0x32e21b8c6170c5e 0x7fc17d438981fe 0x4e409987268723 0x17d41f685488733)) (q (w 0x77c5d143b18b56 0x2ec051837c8767 0x13ac26387ea8147 0xdf606e88f68177) (w 0xd264b488e90691 0x14600480510e59 0x9ba1dcc1df13f1 0x338c1078a990826))) (q (q (w 0xc8c19b81330272 0x182a107c23703e6 0xab43ef43c38c62 0xc162238304878f) (w 0x189431183e90b51 0x222c0078e6287a7 0x3c2b5888287c7 0x8f611e88d687f7)) (q (w 0x8f21ffc6031115 0xfec445423d8972 0xf8e1ff83e287f7 0x276c0c2c1850d35) (w 0xffe07a866f052e 0xe1e25c838711ad 0x5a2208c5731105 0x23a461f441386e6)))) (q (q (q (w 0x2f60e580bc882b 0x20b20e5c90d08e1 0x13e458f42b5856a 0x106e2dc882c8833) (w 0x30c220ecbcd1059 0x1fc189441f8c92 0x180c4164313812e 0x10ae2238e448843)) (q (w 0x152c20dc6030835 0x112e30b8e588867 0x11360908bc10199 0x24404a8ab50de1) (w 0x1b4451d822b089a 0x11363f285050256 0x228222ac0ef1b95 0x1be47480ef00de))) (q (q (w 0x1441682070409 0x81e007841c840b 0x10760488105033d 0x116e00284f3103d) (w 0x1d64337806f0341 0x20b4230c60b0ec2 0x1d94659446b801e 0x39fc2e28c7f0c92)) (q (w 0x3c4168005103e 0x209423587a688ff 0x1194059446b8866 0x1c8c0f18e9d0386) (w 0xd547268b3d0262 0x18ac3f288cd08b6 0x39fc30587571206 0x20b4002881f091a)))))) (q (q (q (q (q (w 0x11ac2198825001e 0x2cc22588208167 0x10cc412800f105a 0x20b40eb8b888167) (w 0x113222dc4b9001e 0x274c288881f084e 0x1d7c3e388e5126e 0x182c0e381cf0eae)) (q (w 0x2e62226c4b91712 0x11343c34465870e 0x11fc1d1882108b6 0x20b4059882f17da) (w 0x11ac2198825001e 0x9f613e89da8167 0x209400780b31b71 0x39345f040b38866))) (q (q (w 0x11940d04433905e 0x116e007882d089b 0x1ba23fc48d1769 0x182c3b087590cde) (w 0x134c23f87a70907 0x20b422d88210166 0x20ba22dc1a1001e 0x1d8432186d50cce)) (q (w 0x206411f860b0562 0x157410f81a108b6 0x20b405984d318c2 0x18ac219445b801e) (w 0x3c416845b0b6e 0x321c5db8b2e8867 0x134c5f083550866 0x16dc007882d0166)))) (q (q (q (w 0x1714103443388b6 0x81e22d8433105e 0x1e603c812f02bd 0xeea005c0ef0015) (w 0xeee24589f31a52 0x2082103c2070835 0x81c40f8005089a 0x88c61687c68837)) (q (w 0x317c1628819096e 0x191c10287a7001e 0x20b40158821103e 0x207a102c2070836) (w 0x20b401588210322 0xad2111c2070836 0x25a403742b58836 0x12dc3c384550d06))) (q (q (w 0xad4415864b1912 0x208426982230f4e 0x2cc20d882d0056 0x78c0d3852c80df) (w 0x24f44d987a70922 0x1f1c26186250eda 0x814417861700de 0x20b4007802b1042)) (q (w 0x134c103881f0836 0xf5c1dd406f8166 0x201c0d040b3801e 0xebc5e241a78f8e) (w 0x131c6598421130e 0x1be0d3806f0992 0x64600281911059 0x69c0c8806f103d))))) (q (q (q (q (w 0x64602088dc80df 0xffa037c06f08d5 0xb9c3b087590baa 0x20b20d3c8d70c16) (w 0x1bc410802b08ca 0x1514701402b8342 0x23a425c86291826 0x2e442b5831480df)) (q (w 0x2362015c02b1046 0x162c0154205822a 0x88e3688878840f 0x160c15aca9f0055) (w 0x240c69b89e2858b 0x21e218ac36311ce 0xd8e015808100f6 0x1e940d0820f1b15))) (q (q (w 0x152c1e1420f9c86 0xebe1aa8e4303e2 0x380a1ddc6191439 0x23a458886691906) (w 0xebc1b787c08787 0xf5e1fa860a875f 0xf0a1ffc5851111 0x1b542ea89e306b6)) (q (w 0xf0e17387610eb2 0x360a20dc0030e6d 0x35342b04421801e 0xd145d844338aba) (w 0xeb40fb445b8026 0xeec37a853f17ce 0x31744ed862315be 0x185c4b488e9193e)))) (q (q (q (w 0x38c07a82e708a6 0x10bc05c83ca83ef 0x1a5c37a8cf103b2 0x250c45e84df08de) (w 0xde41bb8601198e 0x1b3437587090eee 0x3d407181f70dbe 0x34ac30b86ff08a6)) (q (w 0x322c72840b99386 0x1ce45a684670c46 0x1ab44bd86df0ee2 0x130436389690cde) (w 0x235c5f88c750966 0x114c30b89c30172 0x6ec540894c8173 0x1a2453f41bb83b6))) (q (q (w 0x10be077896c83ef 0x89a235cce90c15 0x1d6447487610dca 0xaa113c75f126e) (w 0x684447426384c6 0x21e2243c57f08ff 0x22ba24dc125025e 0x1e72162c56b058a)) (q (w 0xf8a24ec1e1140e 0xb1445244a192c6 0x1846cd42c5859e 0x1cc05142cf9246) (w 0xb14015849d059a 0x2dd439286e50cf2 0x23543ce81d7086a 0x141409784b9059e))))))) (q (q (q (q (q (q (w 0xf8c250848d1132 0x1cc1628db880e7 0x2f2c192407387c6 0x230a051c9cf05d6) (w 0x1f401542c59c82 0x3c09287a280fb 0x97c0154125891e 0xe8c10f8c6e84bf)) (q (w 0x171408a855b0aba 0x1d5c47287610daa 0x18f44b083f0859f 0x9ae281826a85d7) (w 0xdcc157807910f1 0x353a03cc12b17a2 0x70c0df849d814a 0x316c2078b368943))) (q (q (w 0x22ba255c5f914ea 0x992257c56f0b0a 0x7cc638831b0462 0x133648183708963) (w 0x12dc3df81a10ad1 0x12dc3df44cf8512 0xc1c054805889af 0xb8c27c836f0386)) (q (w 0x18ac0e383010222 0x16615984cf0392 0x16602c81f31259 0x4dc1838df11131) (w 0x133c0ea805906de 0x22440d08dea80b3 0x5ac20c856c826f 0x5ae1b781f30962)))) (q (q (q (w 0x111c17280870145 0x1d3c2b6841f0b32 0x4a051c16b06de 0x192420f83b910f6) (w 0x160c06a42b389f2 0x26c0cf81a10056 0x4469d832504ca 0x2fe206ac1c7020a)) (q (w 0x22401f42e3892e 0x414171844307da 0x2740cf8243013a 0x46c06a8013018e) (w 0xacc15d810502d6 0x4f409c81330146 0x75402c813709f2 0x71c267814303a2))) (q (q (w 0xa84543408986de 0x4e4099816b0112 0x16409b84f906de 0xf1a044c4cf03aa) (w 0x4dc044813d096e 0x133c0ea81c900b2 0x6340e4858680b3 0xdbc19b800f09f2)) (q (w 0x25d43df408980b2 0x13e40c681a10112 0x22fa044c059001e 0x2bcc007809d800a) (w 0xcdc01581a1001e 0x2af427c818d06de 0xdbc09e83370056 0x38a2051c0590342))))) (q (q (q (q (w 0x68400780d583aa 0x164051836f066e 0x4de6c587be8147 0x3c1b783370146) (w 0x28e14480590342 0x7a0b5c3ed007d 0x1eca121c735039e 0x224150cdd31b26)) (q (w 0x67c50880c68113 0xd340b9856d0136 0x6340df8cfd04ca 0x8ec58b84f903f6) (w 0x28c0e3836f15f6 0x4da044c08900b2 0x3c04480d5001e 0x16405183230342))) (q (q (w 0x143ce40598512 0x4a456540898f22 0x114c50940a3841a 0x257c2dc88c31116) (w 0xf1c0e68089014a 0x28c0af8da101b6 0x35c5678bad076e 0x4a41068059038e)) (q (w 0x21e400280008147 0x368408180fb091a 0x4a4106815f02ce 0x40028750818f) (w 0xf5402883db096e 0x40c07d815b07a2 0x60a180090602 0x123400281a11cc9)))) (q (q (q (w 0x23e40d088a480a3 0x222c22986170986 0x12341e380511186 0x31c000886f0922) (w 0x83402c81c70146 0x1460d08b908003 0xce402880051af5 0x2b0c106886f091a)) (q (w 0x28e000812906e6 0x2b2c43c81011b3d 0x341c19c8ac30146 0x50c004820d0252) (w 0x1f4a000c00106e6 0xcbc3c08793039a 0x57c03f80330606 0x2410681c70206))) (q (q (w 0x28e09480010286 0x121c063c4b71131 0x16e206bc00101ab 0x4de1068acf0666) (w 0x136c4cf81710df9 0x4dc0b8c7d108a6 0x83456787d701b6 0x123c0b8413786e6)) (q (w 0x2f0c3eb81370fbe 0x1e043f08243159e 0x16406d837301f6 0x28c0948001041a) (w 0x38dc7104137839e 0x12dc0eb81cf0602 0x5c610680d7026e 0x1e63ce80791835)))))) (q (q (q (q (q (w 0x8340af808500a1 0x2b2c561874e80a3 0x12dc0b8807900a2 0x35c0eb813702be) (w 0x4a4000820d038e 0x6ac0cb40018146 0x2222028c09104de 0x1441328a5316fe)) (q (w 0x22046718617063a 0x4140d081010122 0x15460840798ff2 0x254193872700ab) (w 0xe6418e831f19c6 0x1fe43ac88e900f2 0x14b203cc0050c16 0x22c24b84ed0c9a))) (q (q (w 0x10f4221844700ba 0x71c155808900f2 0x410781d10c12 0x3554643407980b2) (w 0x384418e8ce30202 0x1e409e84f3055e 0x1dfc0ea879280f3 0x7440eb87b28113)) (q (w 0x2f5c19984508147 0x6841d781d50e6a 0x384418e8ce30202 0x403c813d055e) (w 0x2c1c5678df081af 0x338c08083270e6a 0x1d5209bc7fd063a 0x2fec4a48d890746)))) (q (q (q (w 0x21fc09b810b0342 0x22406b820f03aa 0x1e600080790146 0x1e406381d509ad) (w 0x22c09a40c78002 0xbc34c843d0886 0xbe05481050122 0xaa401783050ad9)) (q (w 0x2a409981390462 0x142017c36b0636 0x12dc6814051820a 0xbc62c826500a2) (w 0x31c03c8001038e 0x1e400084d6805f 0x6842b5879480a3 0x7443ce800f0f2e))) (q (q (w 0x1e4017805180a2 0x14603c8050805f 0x14c68f80971821 0x2940338ce315a2) (w 0x21e2029c4471022 0x20446718101064e 0x2c1c72540c7863a 0x22bc18e8ce30342)) (q (w 0x12dc40880c7159e 0xbe03c802f00a2 0x1463ef81c90f7d 0x14203cc4471c45) (w 0x4f415640c7896e 0x16043ea40d7863a 0x35c15041378342 0x35e01781c90002))))) (q (q (q (q (w 0xf7209bc1370055 0x1f743ad87d50e5e 0xb643eb807911e6 0x16dc20781370646) (w 0x24bc4818be1119a 0x11b430587590eae 0x338c1aa87d90f9a 0x35c156813d0f8a)) (q (w 0x1640e481110fc2 0x401782a11ba6 0xbc0638001041e 0x7cc09b402f8002) (w 0xbc08d80510392 0x83c02840598002 0x164000802f0236 0x46c10787be80b3))) (q (q (w 0x81a000c001005e 0x31e017807983e6 0x128456880c10839 0x107402a887881af) (w 0x347c04b8b7f04ca 0xc841428d1701ae 0x345c0ce4055888e 0xb740338b330362)) (q (w 0xdac6718265012a 0x340c02a40d7888e 0x347a02ac0d7083a 0x1ac0548699012e) (w 0xa92035c44704ca 0xa140558d031d62 0x111c2648d171a3e 0x5cc07e819a8223)))) (q (q (q (w 0x35c035811100aa 0x46c0e380c70f3a 0x40e88059005e 0x46c03c881080ab) (w 0x36e202ac02f00aa 0x15401781f30236 0x22640d08d8880ab 0x7cc00081d500aa)) (q (w 0xe82000c02f0236 0x3c70f402f8c06 0x180c230887880ab 0x21e2004c38b0012) (w 0x2438a802f0afe 0x102457a8b488013 0x1662bf8714805f 0x222035c4f304d5))) (q (q (w 0x79c10a40798146 0x28e0f38bd08113 0x2b0a02dc64900b5 0x1fc1c440c78266) (w 0x4460078b7281af 0x2cb208dc58f110d 0x16444de4137801e 0x5c61b285d68273)) (q (w 0x33fa0c6c4b9121d 0x3b401241978c2e 0x66e1738a90804b 0x18540d5c3350055) (w 0x73616c802a8363 0xaa0f3c2db0055 0xcac01540f181e2 0x81e16f802a83f7))))))))) (q (q (q (q (q (q (q (q (w 0xaa106c2510055 0x954015420f85aa 0x216042802a842b 0xaa041c0830055) (w 0x1ec01540818102 0x7060e0802a80f7 0xaa11dc3290055 0x8c401541f383e6)) (q (w 0x8ce119802a8463 0xaa11cc2390055 0x8440154237846e 0x85e10b802a8423) (w 0xaa121c2530055 0x8d4015425184ae 0x68e0d1802a846b 0xaa01bc0370055))) (q (q (w 0x964015425384b6 0x95e130802a84ab 0x8fa015c25d0055 0x91c043423f848e) (w 0x84e1238212810f 0x86a117c247045d 0x6a40d040e981d2 0x261c643872d0e52)) (q (w 0xf441c6873500d6 0x180c43c406b889a 0x15ac38a406b80d6 0x1ae03580588437) (w 0x1c52123c1a10e29 0xac411f425988ca 0x91e2bf8246847f 0x96e39a8987056d)))) (q (q (q (w 0x96c123857f04b1 0xe341e883db07aa 0x6ac69e41f983f2 0x1cac301821a84b3) (w 0x7e410dc879001e 0x180c2ba887883f3 0x1caa12dc5830e2a 0x3a1a02ac25b00aa)) (q (w 0x240fc872d01de 0x16430188790c16 0x7e4527872c8013 0x71c50f801e80b3) (w 0x42c5cf842f16be 0x1b1c49f84f30d0e 0x7ec39482e711c2 0x1cd4325848b0c2a))) (q (q (w 0x7e439680ef00b2 0x2443c856d00aa 0x74452388aa803f 0x12f42d3874080ab) (w 0x2410d4059885a 0x7e610d82470013 0x12aa123cb130d6d 0xc2418682ed0546)) (q (w 0x23a4069822684b7 0x24dc28c84070eb2 0x169412d40d38ebe 0x89e30b835d18b6) (w 0x81c12dc1eb15b9 0x844015425d8122 0x2e2c0fc426183ce 0x3192019c03304a2))))) (q (q (q (q (w 0x20406642518476 0x9a049c093039a 0x3046864027840e 0x4140d28369035a) (w 0x79c1078278834b 0x9ae25c8628835b 0x330a137c9a11c5d 0x1c144bd866f0ede)) (q (w 0x4340e38ea0850b 0x248424284810216 0x3c25b86cb09a6 0xcc2144c48b0c96) (w 0xc404342a18916 0x26c4085831e8063 0x1f40fc42a5846e 0x21cc07c81f88553))) (q (q (w 0x1d2c098816702c6 0x4b409181f88557 0x5e60bc80d8825b 0x375a128c23704a1) (w 0xd5409b42ad801e 0x6c632281b08563 0x89a159c2bf04a9 0x1d5c36a88e91206)) (q (w 0x502113c7610eb2 0x223a081c1030382 0x336a156c603055a 0xade0b1816700fa) (w 0x2fc215dc1e704c5 0xd7405c42d592fa 0xb661088dea8173 0x5cc0ba80ad0435)))) (q (q (q (w 0x2262056c1bf0386 0x97a16dc2ad0ae6 0x8ec63e42df842e 0xb6c44882e3846e) (w 0x7e4091831e85cb 0xb92181c07d0106 0xb9615688990b16 0x212c1b08a7917b5)) (q (w 0x317465e82e70c2e 0x68400383151956 0x218c29c8453089e 0x1b5416d86171126) (w 0x1d6447487610cde 0x182c3ab890311ca 0xab444c82e5109e 0x24642d18138800f))) (q (q (w 0x185c62d82670e26 0x24640cb8b3684cf 0xd7430b8c8b18b6 0x250c26f84e104ce) (w 0x23a44818007111e 0x1d843ac87570dca 0xb6c172884f0c16 0xab444c88630c2e)) (q (w 0x1f4c5cd89a4800f 0xab444c80db06e6 0xb6e11b825684cf 0xb9623a840b08e5) (w 0x37e2182c2370ab9 0xc0c12b4307846e 0xab444c823b060e 0x15cc63b88908607)))))) (q (q (q (q (q (w 0x226c183c2ad1132 0x11b42494315800e 0x7044e58165055a 0x98c0fe843104ce) (w 0x6ea133c2ad1132 0xb2459187d302e6 0x8741aa8119180e 0x1e4c17389e31546)) (q (w 0x21406a81f91396 0x218c133807d0106 0x1c5c33786e51126 0x182c3b086d5043e) (w 0x305a06ac2ad1132 0x31542a484030b56 0x1f4c05a833f0676 0x1a540e3818303b2))) (q (q (w 0x22f413d803d095a 0x223c60383c30cb2 0xa41aa810b0232 0x278c551821d01b6) (w 0x90c173843117e2 0x87c38b80d50346 0x1b5433788e9062a 0x182c3b087590dca)) (q (w 0x224c4318303109e 0x2264003889b0286 0x42c0dd4029855a 0xcbc0ba83691546) (w 0x1b9436a8b230fa6 0x226c3fe860b0ec2 0x1e4c1568899000e 0x32c4427403d843e)))) (q (q (q (w 0x1ff410a820d007a 0xc1c15f80071136 0x1ff40d68207041e 0x1c44d802903ce) (w 0x1e15688990b16 0x381a014c3e90235 0x1e1568899000e 0x2b9201ec07b1705)) (q (w 0xbea06ac35f0b82 0x8cc68a41759b02 0x6400e81f88307 0x79c2fa40138026) (w 0x10ec06840198b5a 0x1f40418008803b 0x8d409f831e81a3 0x1c43f413f83e6))) (q (q (w 0x69e25c81a68377 0x3c4197420d80de 0x82434e873a842b 0x8762268df48413) (w 0x90e508833b0025 0x31a133c38f1825 0x37e20adc0d102b6 0x13e4664421d843a)) (q (w 0x25c053805c855b 0x172053cd0f0196 0x1760538443087a 0xf4a053c1e30559) (w 0x15cc15e42098412 0x107c43d8012855b 0x2ac00942bd8c92 0x186c17683408593))))) (q (q (q (q (w 0x1ae44a5826902de 0x5c0fc416f85a6 0xdd2008c01b0022 0x5fc324801104da) (w 0x5e10e82ad043a 0x6e0d182150649 0x21420bfc5ad1b8d 0x2bda10ac06f070e)) (q (w 0x46c1a4421d8ca6 0xbcc00942698c3a 0xaea136c1e10e8e 0x167c31442ad81e2) (w 0xaee62a83bb0dea 0xbce3048977078d 0x5ea181c1e90825 0x12e449788e914ae))) (q (q (w 0x1d641c7841482f7 0x952183c60b08d6 0xaca18ac31707f2 0x119448b42b3843e) (w 0x6ec3d943179c0e 0x12340958ad68643 0xc8e18b85850f7a 0xc8c192c483122d)) (q (w 0xc5e18b800507fe 0xf42191c465109d 0x90c28286d108b6 0x42c1aa8cd50e8e) (w 0xc1c55189e3095a 0x1d840fe87d30daa 0xc8c305843108ca 0x39fc0308011100e)))) (q (q (q (w 0xc5c63b8237043e 0x69c3d54243802e 0x8dc12187b30f72 0xc5c00b853918ee) (w 0x83470041a788da 0x182c3ac88e91616 0x90c18287ce8487 0x5c18b85c5034e)) (q (w 0x6a442741a788da 0x5c63b8237149e 0xc8e11b88048353 0x69e18b81a9034d) (w 0xd9c06881ad05b5 0x8ec18f831b0246 0x15fc6684329846e 0x235c23287cf0652))) (q (q (w 0xca600b80110972 0x6120d4c1a90641 0x15fc1a58d510baa 0x114c02687610eb2) (w 0x182c21880e301ea 0x235c121830105ce 0x12e4232832903e2 0x69c18b81a9149e)) (q (w 0x69e2208012809b 0x6a632484f116a9 0x2652121c5c50609 0x1845f68307095a) (w 0x1ec40f48e650c92 0x19bc21888e103fa 0x1430587611d2e 0x90c42682e70352))))))) (q (q (q (q (q (q (w 0xc5c02681a9000a 0x68448b404d802e 0xc147124243809a 0x13400b82430b8a) (w 0x2540e680cc860b 0x34c5c4430783ba 0xab4042878101a7 0x2b140c1801b04f2)) (q (w 0xc0405081a30a0a 0x6e2e284b90c16 0x17c415f82b11901 0x101c2738c850b36) (w 0x2e241f0842709a6 0x28431581d504ee 0x1d8437285c50602 0x2c3c3af8937125e))) (q (q (w 0x12e4305875911d2 0x68400d8e0484ef 0x134008846d04ee 0x6e00b8243060a) (w 0x95a13bc04d0341 0x3802119c20f0466 0xc6a00dc01b04ee 0x7cc13bc23706de)) (q (w 0xef417785188563 0xe5418080a1078a 0x24dc4978557133e 0x12e430587590ebe) (w 0x13418281a11cca 0xb3c42742ef8036 0x21fc190860b0562 0x5c00d824305de)))) (q (q (q (w 0x4ec5d2401b809a 0xac61da823900f6 0xbac0e3819d05e5 0x1d843ac86e511d2) (w 0x192422085ed0b36 0x82c1a383430c16 0x17b40d682751282 0x4c22083f1051a)) (q (w 0x19240d481a10f5a 0x4412185c518fe 0x6e00d804d002e 0x1584219805f063d) (w 0x162c00d404d846e 0x17e2c0847e8037 0x18a2105c3e70235 0x12e44748c131ca2))) (q (q (w 0x9d601486228487 0x18411f42cf8c4a 0xe1c6d1406198ee 0x304c588820a847f) (w 0x82e47484b904d6 0x22135c2c70fe9 0x2940b980cd00fe 0x6fc04f84450456)) (q (w 0x9b451d81c315a2 0x9b2004c1dd0252 0x2042b6422b8252 0x25c01342eb80f6) (w 0xbbe02b8c86804f 0x57a035c0ff00d5 0x32a179c23b0262 0x32e0ee866d0592))))) (q (q (q (q (w 0x19b4065843f0025 0x8ec18e40cb840e 0x4407c806a8593 0x6fc0b980d080d7) (w 0xbcc11a806a860b 0x2b0a18bc23b063e 0xc5c03e80d100d6 0x12e4069860a80d7)) (q (w 0x119470240d383e2 0x4ac0358214862f 0x34c0e3860b0eb2 0x115c1e4406b862e) (w 0x19bc4978025023e 0x1a2c3b087590086 0x75430585470d52 0x9603580ef08da))) (q (q (w 0xe7c3e582510f41 0x1d64337892f0cfe 0x94527860b0ec2 0x11b445d820c804b) (w 0x9430587590036 0x2384012846d047a 0x9430587610cde 0x19c2818d96804b)) (q (w 0x77409e843f0156 0x8dc495406b8022 0x2541b480ac81a7 0x1daa08fc0110122) (w 0x19bc650420d83b6 0x77406542158dca 0x5443c58065062f 0xd5416443299b96)))) (q (q (q (w 0x180c44e42c98262 0x15bc197c57b0657 0x159c3ea4331801e 0xcd60fd8b608667) (w 0x16b410881f50a91 0x14144a241f583ce 0x235405181f8866f 0x123c19682aa8677)) (q (w 0x3c6d541318262 0x4c22082d68557 0xa86150864b0166 0x2cc0d342d78916) (w 0x14a440e8110834f 0xcf2088c64709e2 0xfdc1cd82dd020e 0x111404b8b7f0802))) (q (q (w 0x1ac0ee80130b56 0x115454d8906820f 0x25c0dc831c865b 0x41c0098015088a) (w 0x1ac0ee813d001e 0x13f417789de820f 0x385a0dcc01103ba 0x111404083a104e2)) (q (w 0x6e400980cb020e 0x3c10381dd00d6 0x822083c13d03f6 0x1b8c65081b9872a) (w 0x23a42b5887d0413 0x3644341868712d2 0x1e4c03c807108aa 0xc440078891020e)))))) (q (q (q (q (q (w 0x185c31588970f66 0x41e26686be80f3 0x1e44278bf106ba 0xc44431889308da) (w 0x127c26084b3095a 0x19414d814c80f3 0x224402b82d90056 0x1b1c34387b3001e)) (q (w 0xf4122831117e2 0x79c00781dd012a 0x11543c9402b909e 0x2fc436386870056) (w 0xdd42548335109e 0x19143d983110a0a 0x127c03c889b0022 0x2a40c4402b912e))) (q (q (w 0x28ec19e827906d2 0xaa02bc01103ba 0xdc2015c4b9045a 0x224c1ae8667138e) (w 0x258c44d407990c6 0x4c4427822500f2 0x3c448846d03b6 0x4ac15b4079891e)) (q (w 0x123c03c81ab03b6 0x12e426084b30056 0x122c25682a08057 0x238203cc02b0556) (w 0x1ef442c835d020e 0x11b42b780a11166 0xbe2054cbdf05ae 0x1edc456885301de)))) (q (q (q (w 0xb5c0078bdf0152 0x1e7c0598e788153 0x23844b486df102a 0x1f045ef852b10ba) (w 0x31ec27981df1182 0x442059c2d70916 0x2a405941078916 0x317422f8bf08153)) (q (w 0x2ce3be87770cde 0x5a409780ff003d 0x6ac09280d102ce 0x122c03c80a903d2) (w 0x12b425984c10056 0x130c3e9401f8972 0x130c3018aba8057 0x14a474281a680f3))) (q (q (w 0x122c32384f1020e 0x1f2c05982888153 0x18543ea81fb0a6a 0x1f5c24586030c96) (w 0x130c3f08617001e 0xcca054c4ad0152 0x1f5c05487dd0c06 0x12e401580790986)) (q (w 0x86a00fc01f001e 0x7ac20b805d0122 0x25c009402b85d6 0x7ac68c802b019a) (w 0x12bc45f402b85d6 0x96c070808680bb 0xb7404a85ad014a 0x216c22389df00ce))))) (q (q (q (q (w 0xcb445280630f3a 0x226427981df0b06 0x7c3df88b70972 0x65468c40798022) (w 0x14bc19680918f3a 0x1e432684f303be 0x1efc25c8899095a 0x7e203cc01f0c56)) (q (w 0x54183809300f6 0x56008806b13be 0xd7429a80b306e1 0x185c26084b300c6) (w 0x13cc223801480d7 0x1474104401583be 0x1a1c4b488e91142 0x74422a8d910d06))) (q (q (w 0x2a6077879d1a22 0x22bc00a806b10b5 0x2a443b88b708da 0x1e42ed84b91132) (w 0x5600f87bf0c2e 0xf2c31984070319 0x1ae45086eb0eee 0x1ac1c783931b19)) (q (w 0xd5414a85f10b6e 0xe8c0b98b2f033a 0x1224019806503f2 0x8dc1838093012a) (w 0x21dc45b813d13be 0x81c22380b509e6 0x77c05480150562 0x176c25684b91132)))) (q (q (q (w 0x1e400f87bf0c2e 0x1ddc1b840158022 0x216c031835d0a3a 0x22dc25c846d002a) (w 0x130425987bf10ee 0x35840484015803e 0x12b427981df0a5e 0x1efc07784b91132)) (q (w 0x7c00a864d117e 0xee400940158c56 0xce0ef805b0c92 0x13c425681951b7a) (w 0x5446184b91132 0xcc02e4063803e 0x3572035c4f1032a 0x278a03cc10b08fa))) (q (q (w 0x5cc10f81bf06aa 0x734108802b04a6 0x1afc473807900ae 0x216c10c82e711c2) (w 0x14ac00980970646 0x35843ce8d191cd6 0x15ec45280ef00d6 0x65401988bf03be)) (q (w 0x12b403187bf09e2 0x7c44c80151186 0x21401340158972 0x22645d68014804f) (w 0x1f7a00ac4b9003e 0x5600f80150986 0x7e02784e30189 0x15e214891f18c5)))))))) (q (q (q (q (q (q (w 0x18e756898b029d 0x1efa035c235063d 0x24644c8079949e 0x992049c01104f1) (w 0x4457640a98022 0x2d60088b7a8167 0x338a062c0110525 0x4467e40e18022)) (q (w 0x4460088d70820f 0x277a097c01115a1 0x441b441318022 0x67600883f8829f) (w 0x5520d3c01106d9 0x442e841558022 0x2b600880ac8413 0x6b210cc0110629))) (q (q (w 0x440d241ad8022 0x260088008834b 0x463df80151459 0x4210dc25110b5) (w 0x201c3ef4225975a 0x12240278950845b 0x2faa027c12b02e6 0x64645b80db0322)) (q (w 0x59c0b180f901a1 0x318c48e8a7a81f3 0x2bfc37d875082c7 0xbcc02780d084a7) (w 0x24f4466819109a6 0x1d9c3b682c91206 0x8f456f816310b6 0x5423681db0c2e)))) (q (q (q (w 0x22bc461822d0286 0x58e45785770022 0x1754701806f0309 0xb9c392871d052e) (w 0x7a0c8c8d701ea 0x32c08f8dbf007a 0x7e2828a3b035a 0x64406d82f310b5)) (q (w 0x1e745ba871d02f6 0x141402780d1003e 0x5423681db0256 0x58c1168143116e) (w 0x28c43c401f8022 0x366c00f404f91aa 0x380c0ff8242803f 0x58406d88d68147))) (q (q (w 0x4ac2828b2901a2 0x8b4008801503b6 0x226400f805c82c7 0x8f410d401f844a) (w 0x7c008814308da 0x420ffc8c31132 0x88a10dc22d03b6 0x105c224831307de)) (q (w 0x2fac0e6811f060e 0x1aec0c288348447 0xb9c0eb82d1086e 0x1e74042822284cb) (w 0x9ec46b80f504ca 0x141410e80b310b6 0x8b445b8015066e 0xad4329821b03fe))))) (q (q (q (q (w 0x7c44c88bf0022 0x230a0ffc0110256 0x216c0a1846d047a 0x86e008801f04a2) (w 0x106a0c8c19116e9 0xc341e5858d0086 0x99c29c86cd0dd6 0x2a021c38f073a)) (q (w 0x2e46b806f0d9a 0x15241d1821f0085 0xa54147842718ee 0x129c18388a51b7e) (w 0xd5400580850196 0x1e74013811f04da 0x24c46b80db0322 0x141451d8183035a))) (q (q (w 0x5423681db0436 0x8b40a188b710ee 0x216c44c85db0a96 0x4400f81ff04a2) (w 0x1bc1c388a48017 0x2c0b1821a804f 0x2e008812b1132 0x4ac12940439b7a)) (q (w 0x47e2c1800a8197 0x13c28280610cad 0xc040f6822f1186 0x76c2ed801f0a96) (w 0x13e008812b045a 0xe3c213824d0795 0x12242a485f50746 0x4bc0bb85ad11a2)))) (q (q (q (w 0x18615f8aff0ea2 0xafc03085ab1889 0x4c4269862c80c3 0x17d42f682dd0b6e) (w 0xd5406585ab088a 0x185c3278061047e 0x39fc09581db0c56 0x216c1c387770dd6)) (q (w 0x36c503879d009e 0x8b400a889911ae 0x2200fc01f0022 0x230c282800986de) (w 0x1e74027885b003e 0x235c50388a501b6 0x8b40088015023e 0x894021800b1132))) (q (q (w 0x4647482ba8017 0x2b1a00fc57b1139 0x15bc00f40438ad6 0x22b2027c00f003f) (w 0x180c007801f1bda 0x1a3c733401f8016 0x7ba030c987126a 0x18205fc35d017e)) (q (w 0x1a0c194406183c6 0x47e2b588508197 0x1ed4007856b0f6d 0x2c00a8603145a) (w 0x2efc08481648263 0x6ac068812b041a 0x426092848f001e 0x33ac092c57703d9)))))) (q (q (q (q (q (w 0x4242ed800f1bb2 0x36c66b8ae282c7 0x58c46b8807140e 0x1820b1c109091e) (w 0x9cc247800f0c96 0x36c66a8da480c3 0x42446b8807017e 0x58c24780611136)) (q (w 0x180c0078dda80c3 0x123c03081b1017f 0x1842bb81b08213 0x7c0988109091e) (w 0x347a005c0150016 0x1f7c3ce87ff019e 0x1bfc24b8d611132 0x185c25680ef149e))) (q (q (w 0x2c44588c30c9a 0x1efc51688bf0f7e 0x27c2d88400802b 0xf3471d88fc803f) (w 0x62a030c47717fa 0x31441e68ead1c76 0xe9c0ea804b09b2 0xb44015879c813f)) (q (w 0x3462015c8bf057e 0x3584295879d0cbe 0x12b407788bf092e 0x1f7c0ef801509f2) (w 0x2c3df8a2d0986 0x233a00ac0791132 0x1afc1d588e509ca 0x2aaa03cc8e10cfa)))) (q (q (q (w 0x324471d806d038a 0x11dc25e83cd00c2 0x185c26d8e8b00ae 0x23940e5405783aa) (w 0x544341868112d2 0x222c3ef805101ce 0x39f2030c7bf0016 0x138456f81970076)) (q (w 0x1a0448188e909be 0x39c30e86870dc6 0x373a01dc68312d2 0x22bc15e84410032) (w 0x339c32481a706de 0x22dc43b803b1186 0x216c2698091002a 0x222c3ef80e70ce6))) (q (q (w 0x663df800b00a2 0x13145598691030d 0x33e26f84e10dea 0x69c1b780990579) (w 0x23406788c30c92 0x111c1038ead019a 0x1e74087806503ca 0x64716814b02a2)) (q (w 0x24400a88b710ee 0x39c339885b09a6 0x2c028888b0fbe 0x45421740198f7e) (w 0x2c445885b05ce 0xa0435a408d8f7e 0x2c204cc37f0db6 0x3bc0a840cd86d6))))) (w 0xcf8f7e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,12281348129),(1,1842008535035191302),(2,15100485719),(3,123155570753623),(4,631422266007354335387110744117),(5,14429388853),(7,2040039),(8,15386368045055725912130),(9,14631420108),(10,1117024659184746549),(11,17114644601),(12,74959156884871126645645352),(13,2089081),(14,77380144799411771631329433),(15,69219120677191388044304541),(17,55531847393312),(18,968340446848131112),(19,1878137392109199413),(20,33853944789828779494457388),(21,5030631860934592088555312239747112),(22,14020912671778255814701),(23,4259921471595942850919671855619228376039260192),(24,684629066171596841),(25,77077913344508114606178461),(27,136901613223976),(28,1613965),(29,5699671567436137368730134955401241),(30,6493974569610130808872),(33,136905304703079),(34,15237402456538739040278),(35,1819524075560099884),(37,436899197473046560),(38,9408879926765887610920),(39,16711975025),(40,1116978479696379937),(41,337600155542941754416681615709785828679800),(42,14906410433264178372625),(43,2576128494085509573258380078129177),(44,53331481698336),(45,9408924968811891384480),(46,136355549855864),(47,1008872843427348521),(48,614065413200864268932511866888),(49,983009018435182895615164170244),(51,72845455256526777952116878),(53,828762946817548328),(55,229254953181237),(57,5172628524015820398903995317010484),(60,1405091244346761515733505158155047367608573974),(61,79723788034088),(62,84121834545192),(64,79723788017704),(65,84121834528808),(66,84122371432488),(67,684622468900487209),(68,7969700589106730508421),(69,1080987620459790493),(70,9150404799263056240672),(71,17594132365324),(72,1117015863091724341),(73,12483674284),(76,53171330876515436696390673151805472800),(78,1117024664083628119),(79,144296839352552605758951502426187583602694),(80,1491011),(81,1032552009146113166326932873257),(83,9408920467961378431129),(84,103915527053364),(86,549702807765541160559204925560),(88,8301967182757513920662),(89,1153061707238981804),(90,9445881516151394664593),(92,38387305874357557878235160),(93,9408924968811823866001),(94,3579060193707361017881),(95,16710942761),(96,103915459944500),(98,67103500263154165560295572),(99,100615851245715),(101,69124744381326974489309259422662598676),(102,8301967178909223223446),(103,84633957642697719782047752),(104,689131016530862120),(105,9408879910273145815080),(106,210015244574767),(107,7231862353554964619397),(112,12819292332),(116,871612556682229075378530656281),(120,95118829191208),(123,5679337159514505195038023350485017),(124,534845713462651804549718122536),(125,84122639949876),(126,86321663205428),(128,828757449729155124),(129,6936804518167793008680),(130,86321663090740),(131,67102135280663800793243798),(134,571987392802848790),(136,100616858026134),(137,32439284269078),(141,33853944789819433645621292),(142,2576128491667288904560509953884204),(143,125356540223542),(144,936832844864520327),(146,572018729018630185),(150,100615582834820),(151,8191178622027387027601),(154,4868323061667661521313334088073349),(155,1148544913606688958),(156,277332120254960645426268094510),(159,968374534258720808),(160,846777896022474804),(167,17114325164),(170,140202229817476),(173,65590977929573873754742824),(181,63173937978606307440132229),(182,15090697696477651927065),(183,38091635408962453667655534406695942917857820688400),(184,62266579616683673146015888),(186,1955517015145169715208),(188,842259452048605331),(189,27985190932),(190,175930383720496),(191,8892362080004468932740),(193,132506654728232),(194,262473513798528459466831339524),(196,8191210138977971642510),(198,33853834077832544118128656),(199,5030572426814613989120105539313717),(201,274854728797776962301364633666),(202,15101288605),(203,210028196782127),(205,122105418738548292855365654),(206,12819341489),(208,1876020),(209,101715093651496),(210,9408699751442496397364),(212,1148550411634614487),(214,132503634845736),(215,436899197472735254),(219,9445881510652964102334),(220,940871306226908325522943836197),(221,123159664861280),(224,90718635196456),(230,97318390079528),(233,436899743067701265),(243,132503030833192),(248,548888),(249,101717106917416),(250,1085493416895553576),(251,1950081180787482644),(252,9798992004),(253,136901614297128),(258,28412966809694823700963348),(259,132503030603816),(260,1153061708514320556),(261,15385089015614122868780),(263,132503030849576),(264,125905692565544),(265,1116994422614433833),(266,1950087778729721876),(267,125905155432488),(268,472950223541218124266982146088),(272,14610298719827592052753),(273,12806807955375152413734704155871307415658083868781158909517864),(275,113945944476132762079125526),(277,77076548127799228436258961),(278,136349911810101),(279,1116994424627699753),(280,100617059360808),(281,8892371076208741384232),(282,100616522227752),(283,127005875298344),(284,127004801294376),(285,101717107744808),(288,12684853301),(289,15386223929317491744812),(290,1035927981531652230),(291,63473212966840620112853604467378290704),(292,262472306053458114634320543810),(295,1720444883154165807),(296,1040449723704746024),(298,6789194543930004275240),(299,828759099600601128),(300,1121528813467148328),(301,72846082459334432886194312),(302,72846082373759442292351016),(303,828753601908244520),(304,8892362062961568710696),(305,828759099466383400),(307,27986010209),(308,8458527409640559001362412274548756),(309,66523473715232),(311,1000289707807948846139021983764),(314,940871306226908338718022942764),(315,1148544910922014760),(318,1387138925357047853),(322,187472906985508),(323,1013431426018943123),(326,1153054011731607725),(328,8301953676907440742550),(332,14021110830164813267021),(338,1022608294705032899583736995880),(339,29319919527919614859599897),(340,689131016531509288),(342,8892159400976323084328),(343,118208037281844),(344,1040449721154461736),(345,6789140484234083106855),(348,8412548518521824772136),(349,14611532736365886816322),(350,1148550411231789246),(352,572017629507002390),(354,139654621610110),(357,12987016787981905879119),(359,114852454373401894467256364),(362,369332556531146772),(365,8523224525002375233576),(367,8449437539359003811880),(368,3579091739245717782560),(369,127005875183656),(370,1540278906820091926),(372,968358592548855860),(376,68010194695420780783697973),(379,11437445230550092996630),(382,65289927187891973176582196),(383,65288783381669163299807284),(385,68010047175511386971242548),(386,4503165397588425029978278794272808),(387,7674624743720103247912),(389,136899399024664),(391,255044967753962742426009722905),(395,8892312514568165326888),(400,123159664394264),(402,131949515939865),(403,86321730314292),(405,136904633532516),(407,136904633622630),(408,2039921),(412,68008866462291280396353588),(413,55616380669045303128768657),(414,66497266479428222669914165),(418,1031444175261311109),(420,229255422582804),(423,3210048754887929675801),(424,59380406648914),(425,72544293924448578298871861),(433,9150242665829321605160),(440,7748194937404992988558750296588350),(441,86321931657268),(446,3468379716619109343251),(448,572023679639806007),(449,56826647010265992777517147403539652617),(450,1540300898059345987),(456,1387137825308483604),(459,1531279404817858637),(470,3800421137435417001991),(471,860288144343244824),(472,9445818459157326856356),(473,8302034736750716412046),(476,9445818456959444689053),(479,47832447229977),(486,15053020595190753755202),(491,572023679975178295),(492,1787965339506745350),(497,14362280022),(501,14093884495994609393686),(506,1697926885352685623),(509,117655798063190),(510,8302034751047588905101),(514,1040444776908980367),(518,153933305790481),(520,126458199482454),(528,1040417283883409501),(530,572019281861730324),(533,9445818456959444811921),(540,2271892347914856037619194541916176),(549,8523817057),(551,14094852773211485651023),(556,15301247017),(558,224307217989731),(562,125902202347573),(564,1396185707164614678),(571,423386195876323335),(572,9445881507353825247377),(573,3210012722242485690388),(577,125902201987097),(586,9445854485206170796184),(589,9150553418602596302968),(590,74959193791883820064079992),(593,131951596871704),(594,15090972416054921527321),(596,1153061708514443439),(599,16644882545),(603,2039860),(613,69825498374176),(614,8376949635118194771701115086454846),(616,67102983767830900373586054),(626,311992929976338370547801489474),(654,229254952820761),(659,22817759300),(678,53331683049501),(683,186923486994500),(714,4686022494353596063769),(715,186923755429908),(716,1148550411231920273),(722,208915397386285),(742,77380661375799826956157078),(746,1878051625705553965),(759,71334740861516989099909253),(782,169328750534676),(783,4685968444562810036279),(792,1697926885352685630),(796,636378256888360177224578637959),(800,1148550411634614455),(812,1769950938648330244),(814,1787965337157812228),(817,1823994134176776196),(820,229254348840980),(822,72845344589573134576918664),(823,3547445),(825,3209981195944173182996),(834,3449113),(835,3514649),(836,3547417),(849,3813849393540736296070471724484211554981560324),(851,544953148775776264),(855,1540287703248683030),(856,1783483730447679532),(858,1842030525603495980),(859,277330607474187983474303238160),(864,186923486953549),(868,762603104460553606615871422470),(869,210015244501047),(872,999920074092650643),(874,3547447),(875,14942340130748496445506),(876,8301958157414907936913),(877,15053034108739421585474),(882,3547457),(883,6896281737547621384237903067496468),(895,67076048199709),(903,69825498636358),(919,27985223757),(931,9408825870374407446678),(932,3481969),(933,7969822190145161576581),(934,1860053722890649650),(936,1117012568181407864),(937,9150409303414520447096),(945,572008835561480217),(962,14648255077280829849604),(966,1153061706366836926),(972,22817841243),(983,139653278580857),(989,93695846661227923003334678),(999,125356540370998),(1005,520014102812356786808349774545902649942038),(1009,4685909895567288541209),(1015,193521630584926),(1033,130857387606222),(1060,175928370511901),(1076,3394507171931082620936),(1084,1116972980930379896),(1086,229252738228244),(1090,7181353014),(1098,193520556679200),(1114,3911115115426409390098),(1116,227056332455986),(1118,14647106643980540108804),(1122,1540287703718486098),(1123,12618036870511105556559),(1129,229256362344525),(1131,6174449684),(1136,169328482099225),(1138,3383639),(1139,3383607),(1140,3416445),(1142,572016532814282784),(1143,131401304367238),(1146,26297162157915840696205332),(1148,67076988043346),(1150,28412966733120985182158868),(1153,3383679),(1157,1387137825643929625),(1158,1387154318519672857),(1161,11437553349376742924335),(1172,572004985123282969),(1174,140200082071702),(1175,3416405),(1179,3514721),(1180,436900847075852320),(1182,3449173),(1187,3137857),(1188,1035953273654157408),(1198,216195324048515092),(1202,243223518479818758),(1204,3416373),(1212,1720444884026662999),(1213,3514709),(1216,118209849516095),(1225,139654687866921),(1228,279253417023815712),(1229,3800277004653611393031),(1235,132506654990534),(1237,572010485164728342),(1239,1396185707164614694),(1243,69825162887200),(1250,1724930340168548422),(1251,3137847),(1255,8892267488468502978696),(1257,188022797295686),(1260,549492487027818528),(1264,1441221703438303264),(1265,1396149973036736550),(1266,38387896215219308503482400),(1269,3514711),(1270,140200082071705),(1274,23689936928),(1275,436900847075967008),(1276,77380144799411770892746909),(1283,53332488298513),(1285,140754602959031),(1289,69824491528212),(1290,3210102794234831904775),(1298,186923755470930),(1302,6174449689),(1306,9445818464106672685228),(1309,9408839379524223475862),(1311,945824577910313307724025806892),(1315,175924880547857),(1319,6509994009),(1324,27985150020),(1335,369324309858295813),(1337,186930197839892),(1340,1396163717401862163),(1342,279253417023766550),(1345,68010047175511386971357332),(1346,124830114095222515898785879),(1353,186930197921874),(1355,101167351193623),(1362,69825162829856),(1366,9445881507354093748381),(1368,62870636653085369849487502),(1371,29319919505397767626555414),(1383,1040432681274491015),(1391,25502408796),(1394,210015244632126),(1395,66524614623264),(1396,140754602934335),(1397,93701196901639459355156502),(1400,1396149973036507155),(1402,1585336894333083680),(1404,571987392802979862),(1410,8855365009064546492550),(1416,25502122043),(1417,1720444884831576111),(1418,1400686560898859058),(1421,1396146124343336982),(1426,210015244501051),(1427,175930383753248),(1432,210015244501039),(1435,33854018585804027250196524),(1438,132506654793903),(1440,572024229194088480),(1441,136354743648297),(1445,262463237744567271133242507268),(1454,122408425186410819356295234),(1457,193520556818464),(1466,193520556802065),(1468,210015244632158),(1470,2576128491667288936085707345477676),(1494,15101255833),(1497,1540298698834763798),(1520,69827109437502),(1525,9150292209824074612856),(1528,169328482099220),(1529,8523817052),(1533,66526292525078),(1534,436896997912608790),(1537,11437553330685045284889),(1538,572017632325910560),(1539,6247229765881803170348101124898822),(1545,27985190980),(1549,614085967227482249434072531092),(1552,14611532850164400504864),(1553,14906410421715883860000),(1558,5838905373),(1561,8744747577974843482260),(1563,391843407708004377),(1564,1153061708313141438),(1576,119687567288493311217205314),(1578,1783483732796751938),(1581,1720444884832075831),(1589,208915397443661),(1593,1585329197751713884),(1599,1148550411634614491),(1604,77380144799411771899355281),(1605,1711543788449021997),(1607,25502408812),(1616,11807303344999421444116),(1618,855785096552431751),(1619,1819512527802261548),(1620,229254953140306),(1631,53175367061162517051377537936527605766),(1635,1540278906819895303),(1642,88520954478620),(1651,140203907670241),(1655,1842008533156143110),(1656,3911115110478472429574),(1659,55616233081574214498426901),(1665,1116993323036344440),(1666,1116978479696379925),(1668,72543998668459206308331653),(1672,1116971880478351369),(1673,1116976830361927800),(1675,9150598491985956544632),(1679,1117016417612955768),(1680,136354877866085),(1685,69825498636343),(1695,9408956494009484279928),(1697,614083548268930285512661434488),(1699,127004733988935),(1701,1116971880478416921),(1704,8782530966338594028248931724574726),(1711,32039965665502441817620524),(1715,140204444147865),(1724,13691822215),(1726,117661570228367),(1730,136355549839480),(1736,1955517018993661739016),(1738,127001042673703),(1741,136354877866025),(1757,74959046177398833338679416),(1758,136355548954665),(1762,125354526957592),(1767,136354743648359),(1770,139653413634174),(1777,1724912745834659862),(1779,633900262407274882162121506936),(1783,125359358877792),(1786,15436906617),(1792,125359358943328),(1794,125354527105048),(1803,101167352086678),(1806,238710573406298120),(1817,1085497266528452719),(1818,123314344747334449559617602),(1821,15089733919008555704326),(1822,15301812327),(1834,140204444491959),(1842,125358687854678),(1853,47832312987677),(1861,572010485164728352),(1880,8191210155471317213326)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2730338 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x188c59381970131 0x23a448186e315be 0x33c34186810d0e 0x22dc43b861709c2) (w 0xaf204cc00b1116 0x33e324836f0772 0xc1c4e78d03020d 0x344412e84470213)) (q (w 0x33c461809900ca 0x134c00a87bf011a 0x43e048801903be 0x23a406f802d02dd) (w 0x1b3423d829f12d2 0x300c1ae8af90582 0xb630b82e7022a 0x1ad2098c0ef0f7d))) (q (q (w 0x187436d8283032e 0x19a41a489030dc6 0x1a0c340868712d2 0x14aa0b1c14d02ea) (w 0xd8c0558287092e 0x59609783071562 0x216c09881630216 0x21dc26f84e1005a)) (q (w 0x2c2ed888b116e 0x640ef818109a6 0x1e741038091088e 0x543df810f03a2) (w 0x192424b847882df 0x9740844175888e 0x5bc016806510b6 0x111c0ba88c309be)))) (q (q (q (w 0x77c08781d10f3a 0x1efc005888b116e 0x134c04880150bb6 0x14c200cc0190302) (w 0xec0a84109892e 0x21dc3ef805101ce 0x1d4005888b116e 0x1d4201dc7bf0032)) (q (w 0x66401a81770bde 0x345c01880871866 0x2ac404a80ab04b6 0x4bc029803185ba) (w 0x216c09881630216 0x7443ce8447024a 0x138401d81df0132 0x176c44588b710ee))) (q (q (w 0x134c048800b002a 0x6410987bf00ea 0x216c3208d9a806b 0x1f7c02880e70ce6) (w 0x1efc00c800b1116 0x24400a80351186 0x5d46a5808c8033 0x230c00c803b819e)) (q (w 0x543df800b006a 0x28fa00cc4d30122 0xe9408888c304f6 0x22bc03082370c82) (w 0x243448588c50bf2 0x1a044b488e51206 0x54442d810b0d06 0x144073867311fa))))) (q (q (q (q (w 0x542ed888b0fbe 0x6404887bf0016 0x32843648028806b 0x25a433483490dc6) (w 0x3bc0a886830d0e 0x11dc5a0835f06b2 0x176c45b88770053 0x1efc00c8617002a)) (q (w 0x972030c00b1116 0x21e0998d0306c6 0x6e2046c1df02c9 0x21f428e82fb0506) (w 0x2664b488e90692 0x113c087c13916f1 0x1c243bb8197118a 0x36c04c41258dbe))) (q (q (w 0x28b422984b3024a 0x25c06481b30332 0x13dc68f8d1707be 0x111c1038087011a) (w 0x216c03081d10f3a 0x222c43b86170ec6 0x1efc00580150bb6 0x24401a81df0032)) (q (w 0xee27c803a80c3 0x1efc00580611186 0xd601a8091002a 0x257410083591695) (w 0x38741be84771682 0x21dc3ef805101ce 0xd400c87bf116e 0x18630b800b1116)))) (q (q (q (w 0x9a2014c6170051 0xbec1f48b310406 0x19a41a489030722 0x236341868112d2) (w 0x385c22381df0061 0x532018c1df00a6 0xc408580ef011a 0x18401481d10f3a)) (q (w 0x22dc43b876310b6 0x2c00a85db1116 0x84c00c80910f7e 0x282c42d4029806a) (w 0x1f7c02880e70ce6 0x19243df800b1116 0x5401480319186 0x2c01d40358122))) (q (q (w 0x230c04880150f7e 0x38ca014c0350052 0x1df43118b790b36 0x198c02382150ee2) (w 0x144073837d1682 0x6445b88770fbe 0x244223806d00d2 0x1d400a8d11040e)) (q (w 0x2c44587bf0052 0x13b409740358c2e 0xd418b8307010e 0x2c445876310b6) (w 0x111c03a80650032 0x2443df80291a22 0x540188019802a 0x34fc08440318122)))))) (q (q (q (q (q (w 0x192401881eb0cda 0x111c10380191186 0xa40328d1100ea 0x543df800b0122) (w 0x6611b8110802b 0x23a44728bb30c49 0xa6639871d0e36 0xc625c89ab1185)) (q (w 0x1c743b782cb0575 0x12e42ab8c1312f6 0xee4e2862c806b 0x70c0df80890939) (w 0x222c69588c2808f 0x8ec15240538016 0x8ec11b831e80c3 0x1b603f8dba80d3))) (q (q (w 0x12e41d4896511ad 0x222c02980310e1e 0x222a018c8c30016 0x24b2029c00b185a) (w 0x12ba03ac1290476 0x172026c8bf009a 0x142c2698031026e 0x25a42bd8c0680bb)) (q (w 0x9ec36f8049022e 0x53c1bc899914fa 0xc443b805d06aa 0x222c45f885b05ce) (w 0x331c1ec40498016 0xe3c13380350e12 0x2294689821701ae 0x114c2bd88d7008e)))) (q (q (q (w 0x76c45b88770926 0x14c3ef888b117e 0xd600580150a16 0xf406181b50445) (w 0xd40a78095039a 0x75c286879d010a 0xc428584d30092 0x14c3ef885b03b6)) (q (w 0x4646034035802a 0xa42ea80e30cde 0x12e446b87250e3a 0xb9c01a87ef0af6) (w 0x2c445887710b6 0xc400a8075117e 0x5a403f8d128053 0x12e446b80db1836))) (q (q (w 0x22fc2c48028806b 0xf646288b628053 0x1c2438e8cc7112a 0x114c25c88d7004e) (w 0x2c44588b710ee 0x42c351403d90b6 0x1b34384818f198e 0x3d401380db01c6)) (q (w 0x124c22984b911ae 0x142c445801510ee 0x71c42d82e70016 0x9e01e81d70f3a) (w 0x9c11784930069 0xf40e381d70f3a 0x9e285800b002a 0x9c01880750029))))) (q (q (q (q (w 0xb1c101820a806b 0x24e4170871d053a 0xf625c8b6313ee 0x1e7401e84d30011) (w 0x5425c8035140e 0x176c02987df0062 0xa12004c0270052 0x1b201aca250406)) (q (w 0x2fac2498161018e 0x8ac04b84450242 0x75c3ce836f0252 0xa40138009038e) (w 0x142c00a80530fbe 0x344a004c00b0062 0x22f417240278106 0xd6c1ab8d5f0d62))) (q (q (w 0xacc1bb402988a6 0x119c1ca802913c6 0x239c472897b0dbe 0x1b1c4b4827b0422) (w 0x2fc446b85cd0d7e 0x114c06d815302ba 0x29e46638c068053 0x1b7c47388e512d2)) (q (w 0xc617383770dba 0x9ec0bb802b15d2 0x1b4422985cd018a 0x50c05c88c309f2) (w 0x2c44588b710ee 0x226411681e910b6 0xf629c80150012 0xbd466380e3197d)))) (q (q (q (w 0x239c4b489eb0dba 0xb9c18486cd0da6 0xfcc0b5404788a6 0x11c1aa878d026a) (w 0xf40858d13042e 0x7a429785390052 0x230c27c86d101a2 0x226443b81430172)) (q (w 0x2c44588b70012 0x361400a822d10b6 0x35443b882ba8053 0xb9c0238119117a) (w 0x198c13d819a807b 0xeb4049810b0056 0x22bc75881c30766 0x30e40db85d30846))) (q (q (w 0x38c07a803d06aa 0x131c46b857b0806 0xb9c01484ad0116 0x114c11681e9117e) (w 0x50c05c88c309f2 0x2444c8877002a 0x216c005888b116e 0x1b7c16883768053)) (q (w 0x2fc431c89690f3a 0x5406d8beb02ba 0x12600488990a4a 0x2c42f7800d1609) (w 0x53c0498039015a 0xac018827b05e2 0x1241a980c502ee 0x22fc023810b1476))))))) (q (q (q (q (q (q (w 0x1b44292845303d2 0x230c27c80290a42 0x21dc00a81430172 0x222c45b80091132) (w 0xae116885b0016 0x1d444bd8a73003d 0x2b43a380af0d8e 0x2fac0a9818917e2)) (q (w 0x540f480db01fe 0x13e4005888b08a6 0x2a4a018c0091132 0x61401f8d5f050a) (w 0x8410b809b04f6 0x2bc05881f90126 0xd6c1aa85390806 0x7c056403f86ae))) (q (q (w 0xf6416a401f8bde 0x21e413d80410d62 0xe3c01c8345067a 0x70c01f8751003e) (w 0x3442298a3b0e8e 0xd5c1ad84f90da2 0xac1aa803106a6 0x2e446185250a72)) (q (w 0x222c45b88770286 0x148400a81e910b6 0x8b400488990052 0x13943c2401f8016) (w 0x13042598c5511ca 0xe65f888d70d7e 0x1abc1ec80110e11 0x4622982e7075a)))) (q (q (q (w 0x4445785cf0c85 0x13e445f84030072 0x540a180b91186 0x22dc004889910ee) (w 0x4642d800b1116 0xe435f88e505c9 0xd1201cc45317e2 0x4410b8d09032a)) (q (w 0x7c0858d130042 0x14e401583550062 0x148436880d10a4a 0x2e446184f90052) (w 0x2444c88770286 0x216c005888b116e 0x329a00fc015045a 0xb442f283770b42))) (q (q (w 0x9bc23881d9081e 0x198c67888b50d2e 0xe5401c8117117a 0x1d244bd86df08ce) (w 0x1b1c4b484b311ca 0x235c02086bf0d8a 0x2406d8beb17e2 0x2e4229818105ce)) (q (w 0x2c44580150286 0x5aa014c877116e 0xd54008813507fa 0x344c0238021042e) (w 0x109c01481610216 0x22fc368852b01a2 0x230c27c822d03d2 0x21dc00a81430172))))) (q (q (q (q (w 0x222c45b80091132 0x2c6c2801f0a72 0xc140b0402190b6 0xa408580108053) (w 0x38c07a803d06aa 0x22c46b840301b6 0x14e400f8021095a 0x2e446184f91b0a)) (q (w 0x50c44588b710ee 0x7a400588bf10b6 0x540048899045a 0x9146bc85488023) (w 0x373c13082110b5a 0x22bc66a8a3b0126 0x13e41dc84a919ce 0x50c05c88c30c92))) (q (q (w 0x4445b8877002a 0x39ec3ef80091132 0x2c445885b05ce 0x91416f88a4803f) (w 0x344c09381590ad6 0x12a467388af003e 0x2e4461864909f2 0x226443b80150286)) (q (w 0x2c44588b70012 0x17ca00fc01110b6 0x6f428f81ad11de 0x55c0b986d11476) (w 0x7c068807d010a 0xb9c73d87df19aa 0x2e4461864909f2 0x22dc43b80150286)))) (q (q (q (w 0x44004889910b6 0x345a00fc00b1116 0x13e400f8aad003a 0x39ec46187df0c92) (w 0x222c45b88770172 0x2444c80150286 0x4442d82e70016 0x284c02688c28023)) (q (w 0x54008823b01e6 0x7e005888b08a6 0x2292010c21104bd 0xc640708021084a) (w 0x57c67b8beb046a 0x7a4005888b0476 0x5409480091132 0x4a407c815b0022))) (q (q (w 0x22640f480110476 0x8646180150012 0x8ec09480d3014d 0x226400f87df0042) (w 0x22fc00a80110012 0x9541088dce803f 0x8d418c80e103ce 0x33543ef815f17d6)) (q (w 0x8ec00486170dfe 0x4400f8069115e 0x7e005888b002a 0x7c010c9ed1185) (w 0x4a400a80110476 0x36200fc0150022 0x1bfc3ef817317d6 0x344091807d0c2e)))))) (q (q (q (q (q (w 0x222c00a8011003e 0xec40bf401f8016 0x8ec00f80208053 0x36f4008c0150022) (w 0x345c68f801c803f 0x760f48de70992 0x22dc43b80b91185 0x222c42d80150286)) (q (w 0x31fc6cd40218016 0x822015c4f90066 0x345c28f85cb051a 0x84324801d0056) (w 0xb9c00f8e7b0fbe 0x54005888b10b6 0x7600488990022 0x545f5815d159d))) (q (q (w 0x366c0084021915e 0x25416e825a8057 0x4a4368812f00da 0x2ac033812e8063) (w 0x132468b81291a3e 0xa2c0ce819e8073 0x16b401085f10522 0x152c11681e9134e)) (q (w 0xf3c00e80150252 0x171c00488990876 0x10ec295802b003e 0xac00f8b3d020e) (w 0x2444c822d03d2 0x8600e80150252 0xf61bb894715c9 0xd540e18d7d0809)))) (q (q (q (w 0x8440985b7007a 0xb340158583114a 0x2c0f4879d0252 0x2444c8011045a) (w 0x8600e80151186 0xd643bb88e9059d 0x9ec01e8b7906be 0x2cf440980930b6e)) (q (w 0x134c27b81710b06 0xb3401586170bb6 0x2c0f4879d0252 0x2264008801f045a) (w 0x7400a88c30012 0x118c1ac811c807b 0x9ec0cb8377147e 0x41c3728903127a))) (q (q (w 0x1dc43b3876d08a6 0x345c56f8403019a 0x4a401e8021095a 0x22dc43b879d059a) (w 0x185c44585db0022 0x8b4461800b03d2 0x740048899003e 0x46015854b002a)) (q (w 0x1b6419e81b300cd 0x347c04b812117d6 0x8b40f4801d0062 0x22640088447002a) (w 0x111c01c801f0012 0x7c11681e90022 0x5400e80091132 0x4427c80ce8023))))) (q (q (q (q (w 0x226400e801f045a 0x2c1f140098012 0x5605e87b68023 0x15bc004800f065d) (w 0x2adc71d8e34803b 0x454102899b17fa 0x164358401f85ce 0x3ac06f865d013e)) (q (w 0x19cc4cd830f0226 0x860ea82e7022a 0x43426f81d10059 0x2242015c1150ec6) (w 0x10b41e5402d949e 0x13546288cf100ee 0x1c7446288c716ea 0x19d422986eb0e12))) (q (q (w 0x175412140318cb2 0xf6439f803100de 0x114c17383ad0006 0xc607a80e3149e) (w 0x28435f88b900f1 0xc0417388e1022a 0x28b425984c108a6 0x3c02188ac8073)) (q (w 0x125200ec009003a 0x6bc00f403d83f6 0x226c1d3802103aa 0x45405088b11176) (w 0x4e2e58012803f 0x224c61b802b0071 0x742ed884f005a 0x240078011149e)))) (q (q (q (w 0x54422783828043 0x26434187090eee 0x130430b80ef08a6 0x1e2a016ca2d0966) (w 0x4940e884d30856 0x214c42a8099005a 0x12b426084b31252 0x240078617145a)) (q (w 0x3bc229801d0bb6 0xb601080a10022 0x60412081f5023d 0x21440fe80288073) (w 0x13442b58d91001a 0x16c3c5817700e2 0x13e407785990066 0x19a4065400d83be))) (q (q (w 0x1f2c00684ad098e 0x12a405981e70072 0x23d408580ef09f2 0x3bc229801d074e) (w 0xefc42e88530042 0x240168011001e 0x2d44fc8012801b 0x1e2c27c84470176)) (q (w 0x71c0e481d10f96 0xb41df885d001a 0x3600e80110042 0x340a1800b0079) (w 0x2a5c0a540138012 0x26436f868306f2 0x3bc2ed86170043 0x24006801d03f6)))))))) (q (q (q (q (q (q (q (w 0x3c72a8dd48053 0x180c0148013005b 0x3222009c009001a 0x1f5c3cb812509a6) (w 0x1e52014c5db10d6 0x2314269856b0856 0x3c04c87090052 0x180c07784530bb6)) (q (w 0x12b430b81d10392 0x4451684b30982 0x50c0068013007a 0x4e0058009003a) (w 0x180c009802d0079 0x240a1800b001a 0x214c00a802a801b 0x50c2ed88a91122))) (q (q (w 0x74006864b001e 0x432009c0090022 0x12c02b4015822a 0x5442a884f074e) (w 0x74006864b0142 0x4e00980090022 0x724449802b109d 0x192c2ed801303aa)) (q (w 0x24008801d001a 0x4c00f885c8027 0x343258645001e 0x4e008801d0012) (w 0x742ed80ef0041 0x185c004801303f6 0x51c0c683ca8027 0x223c357844f0726)))) (q (q (q (w 0x180c37587090eee 0xe9c22980ef0132 0x74430b80110bb6 0x224c431800f1122) (w 0x192c00981d5145a 0x4600e8009001a 0x192c0088a4f1135 0x74004800d0c8a)) (q (w 0x3405f8008801b 0xea006c00d0aee 0x4627085bf0756 0x227444f83a70061) (w 0x742ed8009001e 0x341f184b903e2 0x150414240138016 0x235c0098a2506a2))) (q (q (w 0x12e422980090c06 0x22009c00b07c6 0x2c1f18d2b1326 0x1bf4575874c802b) (w 0x14442ab84d308de 0x12e422983c1077a 0xf2c1258284803f 0x31442878cf10d82)) (q (w 0x7c4e984d509b2 0x1bac384871d1846 0x28c22e86df0d9a 0x5400e86450bb6) (w 0x29bc07186630006 0x12e446b83d90e76 0xb9c0098a1503e2 0x2c00683e308a6))))) (q (q (q (q (w 0x15dc004800f1152 0x12e42298013006a 0x22001c00b07c6 0x359c45840138c06) (w 0x4c44e88f90c2e 0x114c00787b710a6 0xf8c00480030972 0x229a00ac00b001a)) (q (w 0x541d3870f0026 0x214200fc00b07c6 0xc2c00f86031ace 0x15ac00680090006) (w 0x3c1954003802a 0x4c6e240158012 0xc8400782590f6e 0x24005800d0006))) (q (q (w 0x542bb8003803a 0x162c001c0030b06 0x2e118831a8013 0xa006c3250005) (w 0x3bc04c4013800a 0x342518002802b 0x7600d88b0801b 0x5200fc57f0235)) (q (w 0x1d6430b800d0bb6 0xc2c580030c16 0x16444bc8892802b 0xa61c288628043) (w 0x293c015c01b1135 0x120c001402d8006 0x740168ce70f5e 0x15cc00a800d0006)))) (q (q (q (w 0x9f40be40158006 0x1eac09e8018805b 0x9d200cc27b005a 0x2fcc318835f06b2) (w 0x15fc0f885db0c2e 0x34305875911d2 0x54001801b0f82 0x1d84372866f0032)) (q (w 0x1ec400d87c10c16 0x3600a87b70006 0x8dc54280050f65 0x1edc0f883f50f56) (w 0x343058757002a 0x6c3e0400d8006 0x15cc0018015001a 0x36001858b0006))) (q (q (w 0x2b7a00ac01b114d 0xb8c00640198972 0x22445d68882805b 0x2232016c00d005a) (w 0xf5c427403187ae 0x6c01840338056 0x50c0f88003109a 0x32018c02d001a)) (q (w 0x50c0f88033175a 0xb40018031001a 0x340098006805b 0x11943d74007805a) (w 0x62009c0030036 0x152c003875911d2 0x1c00980030c16 0x140dd40078a96)))))) (q (q (q (q (q (w 0x5c162800d0032 0x182c3ac88e90c12 0x1042006c003000e 0x1e0068003000e) (w 0xb2006c55518b5 0x9400140138ae6 0x11b40018013000e 0x12dc001c009000e)) (q (w 0x2600181a0800f 0x3da009c6bd05a5 0x754745401795ea 0x24dc44a80168033) (w 0x75437086e30d0a 0x6e00180c0802f 0x502012c0030201 0xc07d402d8006))) (q (q (w 0xce00180a88063 0x116201ac003055d 0xc15c40398006 0xf600182e88077) (w 0xbfa01fc00305f9 0xc19340418006 0x11e00183388087 0xdca024c00301f9)) (q (w 0xc082404b8006 0xde0018036809b 0x702029c0030345 0xc03940578006) (w 0x6001800080b3 0x3c202dc00303e5 0xc081405d8006 0x1a6001830280cf)))) (q (q (q (w 0x4fa036c0030559 0xc0d2406f8006 0xe001805e80e3 0x1b9a026c04d03f1) (w 0xc342ff814511a6 0x924087405f935e 0x972039c4c10966 0xac44c40758102)) (q (w 0x1de01881f88057 0x1e66828a130fbd 0x1ec0de8177062d 0x1ee0ee813b014a) (w 0x380203fc0091cc9 0x1cbc1b840818012 0x202043c92f0f32 0x17dc65440818896))) (q (q (w 0x2264f285130e3a 0x1e7409580350675 0x14c02584cb03ae 0x2445287bf0b06) (w 0x73c4fa8b748117 0x57c02b8076811b 0x21415881e104c6 0x4ac046879d040e)) (q (w 0x22bc04587df0842 0x22fc2c1856b00a6 0x1efc452885b06ba 0x2264452857b0012) (w 0xde203bc0090102 0x13740ea835d002e 0x22dc05084b90112 0x229442d835d03aa))))) (q (q (q (q (w 0x3a200bc8990012 0x1b8c4978685126e 0x1da044c6df0dc2 0x24a00bc081002e) (w 0xf4016834700ba 0xc603381f90062 0xc740fc802501c1 0x1bc02d813d006a)) (q (w 0xc741aa8378807b 0x16c3b086e5027a 0x5c00080390c16 0x944690406f8012) (w 0x2d0c00487bf114a 0x2dc00940778012 0xf941bd80d516ba 0x23c4ec86df0eee))) (q (q (w 0x22bc2b7861702f6 0xc7c070823704f6 0x26043f1813d063a 0xf43ef8d050976) (w 0x1dc0a1803900b6 0x1bc43b88990002 0x2400b8301110a 0x4c03f888a8027)) (q (w 0x5e024804c8027 0x34ac009c0070025 0x438d8b628073 0x136c44e885100c2) (w 0xc6a024c57f0012 0x1eac11b805b075e 0x1262b980490f6e 0x97a026c0091b9d)))) (q (q (q (w 0xc7c3a980570106 0x14c02688af046e 0x4c02487bf10b6 0x8d465240398072) (w 0x12e400c404980b6 0x6600380130072 0x240c127826b005d 0x1d7c49b82990eae)) (q (w 0x182c3ac88e90c2e 0x169400f402f89b6 0xbc0008851191e 0x841278b250532) (w 0x1d7c4748903126e 0xe0430587590eae 0x7c430b801309b6 0x245a1401f8012))) (q (q (w 0xba00fc019003e 0x239448180290042 0x2d0c009860b0eae 0x6400f800903aa) (w 0x44764019800e 0x1774476401f90b6 0x136c4288001180a 0x7a010c0091a56)) (q (w 0x34ac010859d0af2 0xcc400c801309b6 0x1eec11340198032 0x4541ae83eb008a) (w 0x1b542368321111e 0x182c3ab89030ec2 0x7e00480130032 0x240c022800d0619))))))) (q (q (q (q (q (q (w 0x64190811511ce 0x361ae801308da 0x218c6af839716f9 0x223c00984531126) (w 0x11a2010c0090032 0x45430b8453162a 0x4c00c846d0642 0x3541148de28053)) (q (w 0x322c01482ed0042 0x4436e87670dfa 0x14d4006876306ba 0x7c44c800f1122) (w 0x114c2368321022a 0x4c00c8617111e 0x351c5f0400d8012 0xc7c1aa810b17f6))) (q (q (w 0x252402d82370636 0x3442780130006 0x2262001c0090032 0xe00c8003000e) (w 0x2400180191bdd 0x360048e3c8007 0xa008ce3d1149 0x2444087b5175a)) (q (w 0xa8c02f8ae68027 0x1b54001850b1226 0xd743ac892f0ec2 0x240c62d86cb081e) (w 0x6630b860b0eae 0x640398b11166d 0x227c433800d0a16 0x1b943ac88e91916)))) (q (q (q (w 0x1b2c207835d0ec2 0x182c3ab890318b6 0x2430b80130006 0x7e00388a48033) (w 0x91a00cc0090032 0xd542068ae71916 0x8dc18f831b0216 0x227430b889f0076)) (q (w 0x1d644748689001a 0x1b9459387571206 0x4009860b0ec2 0x162c004801910a2) (w 0xa006c009003e 0x2400f800d000a 0x59c3a582a8800b 0x14c0f1812b007e))) (q (q (w 0x3994006c003091a 0x381400285810012 0x160c00240138012 0x2a0a006c00d0033) (w 0x1c3df401f8096 0x3600983e3001a 0x4e03a807b03f1 0xb6a010c57f0009)) (q (w 0x1a9c5738065057e 0xd5418f810b0002 0x602d82370636 0x12cc26084cd0d01) (w 0xc285886902a2 0xa61ae83010142 0x4e01a84f30025 0x1b3436a877d010d))))) (q (q (q (q (w 0xc0405080030a16 0x1dc40fb805a805f 0x18c11040359302 0x1a2459389e1148e) (w 0x31aa01cc1d10dca 0x149c1b8803b8b46 0xe438287710efa 0x7440148af101da)) (q (w 0x1e74688835d005e 0xe4c01e801310b6 0x34001850b0b06 0x21dc45b80050c2e) (w 0x12d40c940138042 0x2a942ca8b41098a 0xc285805106ba 0x21dc45b86170286))) (q (q (w 0x1892014c85b0fbe 0x341426189b7006a 0x4c3ef80510052 0x185c010800d0286) (w 0x8400283fb000e 0x3400388be801b 0x9c00f400d8042 0xaa2009c05300d2)) (q (w 0x19c68980470086 0x1b440fc401f80a6 0x28d4041807d0a36 0x83c02985c90466) (w 0x6c47c84ad0012 0x4e009801f0066 0x4c3ef84c311f1 0x114c30b856b115e)))) (q (q (q (w 0x1400180210f7e 0x1f6c1134013801a 0x1d8436a811506ba 0x3430587571206) (w 0x7e00487cf000a 0x2400f80011be9 0x3654572401f8026 0x239c4818045061a)) (q (w 0xc342aa8ae48043 0x9e4738903008a 0xd3a014c56b0009 0xbda017c5510a9e) (w 0x187c3be8b7d0daa 0x169401d802f18b6 0x45429a80270ece 0x114c002861706ba))) (q (q (w 0xf2a013c00d0ec6 0x52467784390752 0xe4c0b68597081a 0x1ba437e803b079a) (w 0x22bc01087670d02 0x1d8c27084df004e 0x216c08a835d0c2e 0x14001850b00b6)) (q (w 0x21dc45b8013001a 0x271c58d402f803e 0xddc02a82d31626 0xd7400681150c2e) (w 0xec2d286d70d7a 0x22bc01086dd0ece 0x1d8c27084df004e 0x22dc002811506ba)))))) (q (q (q (q (q (w 0x3400f861710ee 0x15c68140058026 0x12400b802d063a 0x8400580328043) (w 0x340c03580168017 0x17400d8025005a 0x1442d800b01c2 0xbc0a1845300f2)) (q (w 0x640068013003e 0x2740014005800e 0x22b2001c005001a 0x14001800f0052) (w 0x176c6c285850007 0x862002c0090006 0x14c3df400b80ae 0x13c002400d806e))) (q (q (w 0x42001c0090006 0xde2002c56b0012 0x15fc00a400f86ae 0x24a008c0090006) (w 0x7e402e818302f2 0x164033802d0936 0x12c006888b1186 0x1e72009c0030f7e)) (q (w 0x8cc38e808516ea 0xe4c009803314b2 0x1efc00688a50972 0x230c44581a90056) (w 0x240018005115e 0x8e41a180308027 0x1b412b8093026e 0x134c04282070466)))) (q (q (q (w 0x1c745ba85130f3a 0x73c25f839314b2 0x6a401580130fbe 0x230c00288af114a) (w 0xc3df800d1116 0x240088d850012 0x23a40318c208027 0x1c7416186e50d12)) (q (w 0x153407280dd0e4a 0x75421a81d316ea 0xd6c35b4015897e 0x3e424800f06fe) (w 0x55409b80710909 0x4c0a184990a0a 0x222c00288af0352 0x5e00180111186))) (q (q (w 0x23c1bf827f001d 0x1f7c6828089002a 0x6a401581d5002e 0x229445b80a10bb6) (w 0x230c00288af10b6 0x4c0a180111116 0x446c280090006 0x1046a1400f8012)) (q (w 0x2dd43ce808503c2 0x124c512892f0e3a 0x12e43df800d114a 0x3c229850b08da) (w 0xf32006c0090022 0x7540118a25094a 0x12e415384d90972 0x114c08a81d5035e))))) (q (q (w 0x229442d800f001a 0x2400880a1116e 0x1467388ae801b 0x4400688991186) (w 0x240088d850006 0x3e001801c801b 0x4b4041800b00cd 0x8dc18f831b075e)) (q (w 0x3a005c05b001e 0x34002800b0002 0x230c13b88ae8003 0x14006805b0002) (w 0x245a180070006 0x11000e 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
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
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h30 h32 h36 h42 h44 h52 h58 h59 h62 h64 h79 h100 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2730338 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4002,(R u1 Z3 1),(R u1 Z3 1)⟩,Z897,Z1957,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z179,Z4125,Z179,Z179⟩,(R u21 Z1080 21),(R (R Z2217 u105 105) u123 123),Z3432⟩,⟨Z497,Z1341,Z2425,Z3710⟩,⟨Z671,Z1659,(R u52 Z2662 52),Z3896⟩⟩,⟨⟨⟨Z35,Z4025,Z35,Z35⟩,Z941,(R u101 Z1999 101),(R (R u62 (R Z3179 u58 58) 62) u64 64)⟩,⟨⟨(R Z296 u69 69),Z4143,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1140 21),(R u37 Z2291 37),Z3500⟩,⟨(R u79 Z539 79),(R (R Z1393 u89 89) u123 123),Z2473,Z3762⟩,⟨(R u79 Z751 79),(R (R Z1762 u100 100) u106 106),(R u62 Z2768 62),Z3918⟩⟩,⟨⟨⟨Z88,Z4045,Z88,Z88⟩,Z984,Z2051,(R Z3261 u125 125)⟩,⟨⟨Z395,Z4164,Z395,Z395⟩,(R u32 Z1187 32),(R u62 (R u42 Z2346 42) 62),Z3564⟩,⟨Z562,(R Z1470 u30 30),(R u52 Z2554 52),Z3820⟩,⟨(R u79 Z774 79),(R u52 (R u36 Z1824 36) 52),Z2824,Z3939⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4084,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1040 u116 116),(R u42 Z2135 42),Z3323⟩,⟨(R u42 Z463 42),(R Z1229 u96 96),Z2399,Z3616⟩,⟨Z613,Z1566,(R (R (R Z2644 u113 113) u116 116) u123 123),Z3864⟩,⟨(R u79 Z808 79),(R u37 Z1906 37),(R u52 Z2871 52),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4008,(R u1 Z15 1),(R u1 Z15 1)⟩,Z906,(R u37 Z1961 37),Z3052⟩,⟨⟨(R Z192 u100 100),Z4129,(R Z192 u100 100),(R Z192 u100 100)⟩,(R u85 Z1104 85),(R (R Z2222 u105 105) u123 123),Z3439⟩,⟨(R Z510 u106 106),(R (R Z1364 u28 28) u59 59),Z2429,Z3718⟩,⟨Z698,(R u37 (R u1 Z1678 1) 37),(R u52 (R u36 Z2666 36) 52),Z3901⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4029,(R u1 Z43 1),(R u1 Z43 1)⟩,Z954,(R u36 Z2016 36),(R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64)⟩,⟨⟨(R u79 Z334 79),Z4148,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u85 Z1156 85),(R u101 Z2317 101),Z3512⟩,⟨(R u79 Z544 79),Z1428,Z2482,Z3769⟩,⟨(R u79 Z760 79),(R u36 Z1774 36),Z2776,Z3923⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4051,(R u1 Z102 1),(R u1 Z102 1)⟩,Z990,(R Z2058 u100 100),Z3298⟩,⟨Z403,(R u32 Z1196 32),Z2370,Z3570⟩,⟨Z576,(R (R Z1496 u89 89) u125 125),(R (R Z2590 u113 113) u116 116),Z3829⟩,⟨(R u32 Z789 32),(R u52 (R u36 Z1834 36) 52),Z2839,Z3944⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4088,(R u36 Z150 36),(R u36 Z150 36)⟩,(R u21 (R Z1059 u5 5) 21),(R (R u42 Z2142 42) u58 58),Z3331⟩,⟨(R u42 Z472 42),(R u57 Z1242 57),Z2409,Z3652⟩,⟨Z617,(R u79 Z1595 79),(R u52 Z2649 52),Z3874⟩,⟨Z816,(R u37 Z1913 37),Z2893,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4012,(R u65 Z22 65),(R u65 Z22 65)⟩,Z922,(R u101 Z1985 101),(R u122 Z3094 122)⟩,⟨⟨Z284,Z4134,Z284,Z284⟩,(R u85 Z1108 85),Z2268,Z3456⟩,⟨Z520,Z1372,(R (R Z2456 u44 44) u64 64),Z3724⟩,⟨Z708,(R u42 (R u36 Z1723 36) 42),(R u37 (R u21 Z2716 21) 37),Z3908⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4034,(R u65 Z63 65),(R u65 Z63 65)⟩,Z967,Z2025,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u79 Z346 79),Z4153,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u85 Z1166 85),(R u62 Z2332 62),Z3521⟩,⟨Z548,Z1435,Z2486,Z3789⟩,⟨(R u79 Z764 79),Z1809,Z2798,Z3930⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4057,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1016,(R Z2063 u100 100),(R (R Z3314 u96 96) u126 126)⟩,⟨(R u1 Z411 1),(R u32 Z1202 32),(R (R Z2381 u106 106) u126 126),Z3577⟩,⟨(R (R Z591 u28 28) u44 44),(R (R Z1549 u96 96) u126 126),(R u52 Z2601 52),Z3840⟩,⟨(R u32 Z794 32),(R u101 Z1890 101),Z2850,Z3951⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4092,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u85 Z1064 85),(R (R Z2191 u44 44) u59 59),Z3340⟩,⟨(R u42 Z477 42),Z1288,Z2414,Z3661⟩,⟨(R (R Z644 u5 5) u15 15),(R u79 Z1599 79),(R u52 Z2654 52),Z3879⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1934 101),(R Z2908 u116 116),Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4018,(R u65 Z27 65),(R u65 Z27 65)⟩,Z926,(R u101 Z1995 101),(R u62 (R u57 Z3111 57) 62)⟩,⟨⟨Z289,Z4138,Z289,Z289⟩,Z1128,(R (R Z2275 u100 100) u106 106),Z3475⟩,⟨Z532,(R Z1388 u89 89),(R (R Z2461 u44 44) u64 64),Z3756⟩,⟨Z719,(R u42 Z1732 42),(R u101 (R u85 Z2742 85) 101),Z3913⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4041,(R u65 Z68 65),(R u65 Z68 65)⟩,Z972,Z2035,Z3247⟩,⟨⟨Z370,Z4157,Z370,Z370⟩,(R u85 Z1170 85),(R u62 (R u42 Z2341 42) 62),Z3546⟩,⟨(R u79 Z555 79),(R Z1443 u96 96),Z2541,Z3810⟩,⟨(R u79 Z770 79),(R Z1813 u100 100),Z2811,Z3934⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4061,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1036,(R u57 Z2076 57),Z3319⟩,⟨(R (R Z455 u89 89) u105 105),Z1220,Z2387,Z3591⟩,⟨Z601,(R u32 Z1557 32),Z2639,Z3859⟩,⟨(R Z799 u15 15),(R u101 Z1896 101),Z2858,Z3955⟩⟩,⟨⟨⟨Z172,Z4098,Z172,Z172⟩,(R u85 (R Z1075 u69 69) 85),(R Z2196 u59 59),Z3399⟩,⟨Z486,(R (R Z1313 u30 30) u58 58),(R u79 Z2418 79),Z3670⟩,⟨Z650,(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64),(R u52 Z2658 52),Z3883⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1938 101),(R u57 Z2925 57),Z3998⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4003,(R u1 Z6 1),(R u1 Z6 1)⟩,Z898,Z1958,(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨Z181,Z4126,Z181,Z181⟩,(R u21 Z1083 21),(R Z2218 u105 105),Z3433⟩,⟨Z499,Z1352,(R u79 Z2426 79),Z3713⟩,⟨Z684,(R u37 (R u1 Z1666 1) 37),(R u52 (R u36 Z2663 36) 52),Z3898⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4026,(R u1 Z37 1),(R u1 Z37 1)⟩,Z944,(R u101 Z2000 101),(R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64)⟩,⟨⟨Z300,Z4144,Z300,Z300⟩,(R u21 Z1142 21),Z2299,Z3505⟩,⟨Z541,Z1422,Z2475,Z3763⟩,⟨(R u79 Z753 79),Z1765,(R u62 Z2770 62),Z3920⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4046,(R u1 Z90 1),(R u1 Z90 1)⟩,Z985,Z2052,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z400,Z4166,Z400,Z400⟩,(R u32 Z1190 32),(R u62 (R u42 Z2348 42) 62),Z3566⟩,⟨Z565,(R u85 Z1475 85),(R u52 Z2557 52),Z3821⟩,⟨(R u79 Z775 79),(R u52 (R u36 Z1828 36) 52),Z2829,Z3941⟩⟩,⟨⟨⟨Z139,Z4085,Z139,Z139⟩,(R Z1041 u116 116),(R (R (R u42 Z2138 42) u44 44) u58 58),Z3325⟩,⟨(R u42 Z469 42),(R Z1230 u96 96),(R Z2404 u15 15),Z3618⟩,⟨Z614,Z1571,(R (R Z2645 u116 116) u123 123),Z3866⟩,⟨(R u79 Z810 79),(R u37 Z1908 37),(R u52 Z2872 52),Z3981⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4009,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z908,(R u37 Z1969 37),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z193 u100 100),Z4130,(R Z193 u100 100),(R Z193 u100 100)⟩,(R u85 Z1105 85),Z2255,Z3443⟩,⟨Z512,(R (R Z1365 u28 28) u59 59),Z2435,Z3719⟩,⟨Z702,(R u101 (R u65 Z1692 65) 101),(R u52 (R u36 Z2667 36) 52),Z3902⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4030,(R u1 Z44 1),(R u1 Z44 1)⟩,Z956,Z2019,Z3211⟩,⟨⟨(R u79 Z335 79),Z4149,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u85 Z1157 85),(R (R Z2325 u105 105) u125 125),Z3515⟩,⟨(R u79 Z545 79),Z1429,Z2483,Z3773⟩,⟨(R u79 Z761 79),Z1782,Z2791,Z3924⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4052,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u52 Z1005 52),(R Z2059 u100 100),Z3307⟩,⟨Z404,(R u32 Z1197 32),(R (R Z2376 u106 106) u126 126),Z3572⟩,⟨(R (R Z588 u28 28) u44 44),Z1532,Z2594,Z3830⟩,⟨Z790,(R (R u36 Z1840 36) u44 44),Z2840,Z3945⟩⟩,⟨⟨⟨Z155,Z4089,Z155,Z155⟩,(R u85 Z1060 85),(R (R (R u42 Z2143 42) u44 44) u58 58),Z3333⟩,⟨Z473,(R u57 Z1245 57),Z2411,Z3653⟩,⟨Z618,(R u79 Z1596 79),(R u52 (R u36 Z2650 36) 52),Z3875⟩,⟨Z818,(R u37 Z1915 37),Z2894,Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4015,(R u65 Z23 65),(R u65 Z23 65)⟩,Z923,(R u101 Z1986 101),Z3097⟩,⟨⟨Z285,Z4135,Z285,Z285⟩,(R u85 Z1110 85),(R (R Z2270 u100 100) u106 106),Z3458⟩,⟨Z521,Z1373,(R (R Z2458 u44 44) u64 64),Z3733⟩,⟨Z715,(R u42 (R u36 Z1726 36) 42),(R u37 (R u21 Z2719 21) 37),Z3909⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4036,(R u65 Z64 65),(R u65 Z64 65)⟩,Z969,(R u36 Z2028 36),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R Z349 u69 69),Z4154,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1167 85),(R u62 (R u42 Z2335 42) 62),Z3524⟩,⟨(R u79 Z550 79),Z1436,Z2487,Z3794⟩,⟨(R u79 Z765 79),Z1810,(R Z2803 u126 126),Z3931⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4058,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1017,(R u57 (R u42 Z2067 42) 57),(R (R Z3316 u96 96) u126 126)⟩,⟨(R u1 Z420 1),Z1205,Z2382,Z3578⟩,⟨Z595,(R (R Z1552 u96 96) u126 126),(R u52 Z2604 52),Z3841⟩,⟨Z795,(R u101 Z1891 101),Z2852,Z3952⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4095,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u85 Z1065 85),(R (R Z2193 u44 44) u59 59),Z3341⟩,⟨(R u42 Z478 42),(R (R (R Z1310 u28 28) u30 30) u58 58),(R u79 Z2415 79),Z3663⟩,⟨(R u79 Z645 79),(R Z1601 u96 96),(R u52 (R u36 Z2655 36) 52),Z3880⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1935 101),(R Z2910 u116 116),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4020,(R u65 Z31 65),(R u65 Z31 65)⟩,Z928,(R u101 Z1996 101),(R u62 (R u57 Z3112 57) 62)⟩,⟨⟨Z290,Z4140,Z290,Z290⟩,(R u21 Z1130 21),Z2276,Z3488⟩,⟨(R Z533 u15 15),(R (R Z1389 u89 89) u123 123),Z2467,Z3758⟩,⟨Z720,Z1757,Z2753,Z3914⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4042,(R u65 Z69 65),(R u65 Z69 65)⟩,Z980,Z2045,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z378,Z4160,Z378,Z378⟩,(R u85 Z1171 85),(R u42 Z2342 42),Z3547⟩,⟨(R u79 Z556 79),(R Z1445 u96 96),(R u52 Z2542 52),Z3813⟩,⟨(R u79 Z771 79),(R Z1814 u100 100),Z2814,Z3935⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4062,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1037 u116 116),(R u57 Z2080 57),Z3320⟩,⟨Z459,Z1221,Z2388,Z3613⟩,⟨Z606,(R u32 Z1558 32),(R (R (R Z2641 u113 113) u116 116) u123 123),Z3860⟩,⟨(R u79 Z804 79),(R u101 Z1898 101),Z2859,Z3956⟩⟩,⟨⟨⟨Z173,Z4101,Z173,Z173⟩,Z1076,Z2201,Z3412⟩,⟨Z488,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2420,Z3689⟩,⟨Z651,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R u52 (R u36 Z2659 36) 52),Z3885⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1939 101),(R u57 Z2926 57),Z3999⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4004,(R u1 Z9 1),(R u1 Z9 1)⟩,Z901,(R u37 Z1959 37),(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z184,Z4127,Z184,Z184⟩,(R u21 Z1086 21),(R (R Z2219 u105 105) u123 123),Z3434⟩,⟨Z502,Z1353,(R u79 Z2427 79),Z3715⟩,⟨(R Z694 u30 30),(R u37 (R u1 Z1672 1) 37),(R u52 (R u36 Z2664 36) 52),Z3899⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4027,(R u1 Z38 1),(R u1 Z38 1)⟩,Z945,Z2009,(R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64)⟩,⟨⟨(R u79 Z331 79),Z4145,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u21 Z1143 21),(R u101 Z2304 101),Z3506⟩,⟨Z542,Z1423,Z2478,Z3764⟩,⟨(R u79 Z756 79),(R u36 Z1770 36),(R u62 Z2771 62),Z3921⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4047,(R u1 Z91 1),(R u1 Z91 1)⟩,Z988,Z2053,Z3295⟩,⟨Z401,(R u32 Z1191 32),(R u62 Z2349 62),Z3568⟩,⟨Z566,(R u85 Z1481 85),Z2560,Z3823⟩,⟨(R u79 Z776 79),(R u52 (R u36 Z1830 36) 52),Z2837,Z3942⟩⟩,⟨⟨⟨Z141,Z4086,Z141,Z141⟩,(R u21 Z1044 21),(R (R (R u42 Z2140 42) u44 44) u58 58),Z3327⟩,⟨Z470,(R Z1232 u96 96),(R Z2406 u15 15),Z3619⟩,⟨Z615,(R u79 Z1591 79),(R (R Z2646 u113 113) u123 123),Z3868⟩,⟨(R u79 Z812 79),(R u37 Z1909 37),(R Z2883 u64 64),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4010,(R u65 Z19 65),(R u65 Z19 65)⟩,Z920,(R u37 Z1970 37),(R u122 Z3090 122)⟩,⟨⟨Z247,Z4132,Z247,Z247⟩,(R u85 Z1106 85),Z2256,Z3445⟩,⟨Z515,(R (R Z1366 u28 28) u59 59),Z2439,Z3721⟩,⟨Z704,(R u101 (R u65 Z1698 65) 101),(R u52 Z2669 52),Z3904⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4031,(R u1 Z45 1),(R u1 Z45 1)⟩,Z959,(R u36 Z2022 36),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u79 Z343 79),Z4150,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u85 Z1158 85),Z2329,Z3517⟩,⟨Z546,Z1430,Z2484,Z3774⟩,⟨(R u79 Z762 79),Z1785,Z2792,Z3926⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4055,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u52 Z1008 52),(R Z2060 u100 100),(R (R Z3312 u96 96) u126 126)⟩,⟨Z405,(R u32 Z1199 32),(R (R Z2378 u106 106) u126 126),Z3574⟩,⟨(R (R Z589 u28 28) u44 44),Z1543,(R u52 Z2598 52),Z3833⟩,⟨(R u32 Z791 32),(R u37 (R Z1888 u5 5) 37),Z2841,Z3947⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4090,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u85 Z1061 85),Z2170,Z3337⟩,⟨(R u42 Z474 42),(R u57 Z1248 57),(R u79 Z2412 79),Z3654⟩,⟨(R (R Z639 u5 5) u15 15),Z1597,(R u52 Z2651 52),Z3876⟩,⟨Z821,(R u101 Z1932 101),(R Z2906 u116 116),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4016,(R u65 Z25 65),(R u65 Z25 65)⟩,Z924,(R u101 Z1987 101),(R (R Z3103 u116 116) u123 123)⟩,⟨⟨Z287,Z4136,Z287,Z287⟩,(R u85 Z1111 85),(R (R Z2271 u100 100) u106 106),Z3470⟩,⟨Z522,Z1375,(R Z2459 u64 64),Z3737⟩,⟨Z717,(R u42 (R u36 Z1727 36) 42),(R u37 (R u21 Z2720 21) 37),Z3910⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4037,(R u65 Z65 65),(R u65 Z65 65)⟩,Z970,(R u36 Z2029 36),Z3245⟩,⟨⟨Z353,Z4155,Z353,Z353⟩,(R u85 Z1168 85),(R u62 Z2339 62),Z3525⟩,⟨(R u79 Z551 79),Z1440,(R u57 Z2490 57),Z3795⟩,⟨(R u79 Z767 79),Z1811,(R Z2804 u126 126),Z3932⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4059,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1020,(R u57 (R u42 Z2070 42) 57),Z3317⟩,⟨(R u65 Z434 65),Z1215,Z2383,Z3579⟩,⟨Z597,Z1553,Z2613,Z3854⟩,⟨(R u32 Z796 32),(R u101 Z1894 101),Z2855,Z3953⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4096,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u85 Z1066 85),(R (R Z2194 u44 44) u59 59),Z3352⟩,⟨(R u42 Z479 42),(R (R (R Z1311 u28 28) u30 30) u58 58),Z2416,Z3665⟩,⟨(R u79 Z647 79),(R u32 (R (R Z1627 u28 28) u30 30) 32),(R u52 Z2656 52),Z3881⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1936 101),(R Z2911 u116 116),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4021,(R u65 Z32 65),(R u65 Z32 65)⟩,Z934,(R u101 Z1997 101),(R u57 Z3117 57)⟩,⟨⟨Z291,Z4141,Z291,Z291⟩,(R u21 Z1131 21),(R u37 Z2278 37),Z3491⟩,⟨(R Z534 u15 15),(R (R Z1390 u89 89) u123 123),Z2469,Z3759⟩,⟨Z721,(R (R Z1759 u100 100) u106 106),(R u62 Z2764 62),Z3915⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4043,(R u65 Z70 65),(R u65 Z70 65)⟩,Z982,Z2046,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z391,Z4161,Z391,Z391⟩,Z1180,(R u62 Z2343 62),Z3550⟩,⟨(R u79 Z557 79),(R Z1446 u96 96),(R u52 Z2545 52),Z3816⟩,⟨(R u79 Z772 79),(R u52 (R u36 Z1821 36) 52),Z2815,Z3936⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4064,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1038 u116 116),(R u42 Z2122 42),Z3321⟩,⟨Z460,Z1224,Z2390,Z3614⟩,⟨Z607,(R u32 Z1560 32),(R (R (R Z2642 u113 113) u116 116) u123 123),Z3861⟩,⟨(R u79 Z805 79),(R u101 (R Z1904 u69 69) 101),(R u52 Z2860 52),Z3957⟩⟩,⟨⟨⟨Z175,Z4102,Z175,Z175⟩,(R u21 Z1077 21),Z2205,Z3424⟩,⟨Z491,Z1325,(R u79 Z2421 79),Z3707⟩,⟨(R u79 Z657 79),(R (R u32 (R Z1631 u28 28) 32) u64 64),(R u52 Z2660 52),Z3886⟩,⟨Z883,(R u101 Z1940 101),(R u57 Z2927 57),Z4000⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4005,(R u1 Z11 1),(R u1 Z11 1)⟩,Z903,(R u37 Z1960 37),(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨(R Z191 u100 100),Z4128,(R Z191 u100 100),(R Z191 u100 100)⟩,(R u85 Z1103 85),(R (R Z2220 u105 105) u123 123),Z3437⟩,⟨(R Z509 u106 106),(R (R Z1363 u28 28) u59 59),(R u79 Z2428 79),Z3716⟩,⟨(R Z697 u30 30),(R u37 (R u1 Z1677 1) 37),(R u52 Z2665 52),Z3900⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4028,(R u1 Z39 1),(R u1 Z39 1)⟩,Z953,Z2011,(R u62 (R (R Z3183 u30 30) u58 58) 62)⟩,⟨⟨Z333,Z4147,Z333,Z333⟩,(R u21 Z1144 21),(R u101 Z2311 101),Z3509⟩,⟨(R u79 Z543 79),Z1424,Z2481,Z3767⟩,⟨(R u79 Z757 79),(R u36 Z1773 36),(R u62 Z2773 62),Z3922⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4049,(R u1 Z92 1),(R u1 Z92 1)⟩,Z989,Z2057,Z3296⟩,⟨Z402,(R u32 Z1193 32),Z2359,Z3569⟩,⟨Z570,(R u85 Z1487 85),(R Z2566 u58 58),Z3825⟩,⟨Z777,(R u36 Z1831 36),Z2838,Z3943⟩⟩,⟨⟨⟨Z149,Z4087,Z149,Z149⟩,(R u21 Z1050 21),(R (R (R u42 Z2141 42) u44 44) u58 58),Z3328⟩,⟨Z471,(R u57 Z1239 57),(R Z2408 u15 15),Z3620⟩,⟨Z616,Z1592,(R u52 Z2648 52),Z3873⟩,⟨Z814,(R u37 Z1911 37),Z2889,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4011,(R u65 Z21 65),(R u65 Z21 65)⟩,Z921,(R u37 Z1972 37),(R u122 Z3091 122)⟩,⟨⟨(R Z270 u5 5),Z4133,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1107 85),Z2259,Z3447⟩,⟨Z516,(R Z1367 u59 59),Z2444,Z3722⟩,⟨Z705,Z1712,(R u37 (R u21 Z2710 21) 37),Z3905⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4033,(R u65 Z62 65),(R u65 Z62 65)⟩,Z962,(R u36 Z2024 36),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u79 Z344 79),Z4151,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u85 Z1159 85),(R u42 Z2330 42),Z3519⟩,⟨Z547,Z1434,Z2485,Z3780⟩,⟨(R u79 Z763 79),Z1808,Z2795,Z3927⟩⟩,⟨⟨⟨Z113,Z4056,Z113,Z113⟩,(R Z1010 u28 28),(R Z2062 u100 100),(R (R Z3313 u96 96) u126 126)⟩,⟨(R u1 Z408 1),(R u32 Z1200 32),(R (R Z2380 u106 106) u126 126),Z3575⟩,⟨(R (R Z590 u28 28) u44 44),(R (R Z1548 u96 96) u126 126),(R u52 Z2600 52),Z3835⟩,⟨(R u32 Z793 32),(R u101 Z1889 101),Z2849,Z3948⟩⟩,⟨⟨⟨Z158,Z4091,Z158,Z158⟩,(R u85 Z1062 85),Z2188,Z3339⟩,⟨(R u42 Z475 42),(R u57 Z1251 57),Z2413,Z3658⟩,⟨(R (R Z640 u5 5) u15 15),(R u79 Z1598 79),(R u52 (R u36 Z2653 36) 52),Z3878⟩,⟨Z830,(R u101 Z1933 101),(R Z2907 u116 116),Z3989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4017,(R u65 Z26 65),(R u65 Z26 65)⟩,Z925,(R u101 Z1988 101),(R u62 (R u57 Z3106 57) 62)⟩,⟨⟨Z288,Z4137,Z288,Z288⟩,(R u85 Z1112 85),(R (R Z2273 u100 100) u106 106),Z3471⟩,⟨Z528,Z1384,(R (R Z2460 u44 44) u64 64),Z3752⟩,⟨Z718,(R u42 Z1729 42),(R u101 (R u85 Z2736 85) 101),Z3911⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4040,(R u65 Z66 65),(R u65 Z66 65)⟩,Z971,Z2031,Z3246⟩,⟨⟨Z369,Z4156,Z369,Z369⟩,(R u85 Z1169 85),(R u42 Z2340 42),Z3545⟩,⟨Z554,(R Z1442 u96 96),Z2511,Z3800⟩,⟨(R u79 Z768 79),(R Z1812 u100 100),Z2806,Z3933⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4060,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1029,(R u57 (R u42 Z2074 42) 57),Z3318⟩,⟨(R u65 Z437 65),Z1218,Z2385,Z3589⟩,⟨Z600,(R u32 Z1554 32),(R Z2620 u59 59),Z3858⟩,⟨(R u32 Z797 32),(R u101 Z1895 101),Z2856,Z3954⟩⟩,⟨⟨⟨Z162,Z4097,Z162,Z162⟩,(R u85 Z1068 85),(R (R Z2195 u44 44) u59 59),Z3375⟩,⟨Z480,(R (R Z1312 u28 28) u58 58),(R u79 Z2417 79),Z3668⟩,⟨(R u79 Z648 79),(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),(R u52 (R u36 Z2657 36) 52),Z3882⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1937 101),(R u57 Z2924 57),Z3997⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4024,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z936,(R u101 Z1998 101),(R u57 Z3118 57)⟩,⟨⟨Z293,Z4142,Z293,Z293⟩,(R u21 Z1133 21),(R u37 Z2287 37),Z3495⟩,⟨(R Z538 u15 15),(R (R Z1391 u89 89) u123 123),Z2472,Z3760⟩,⟨Z723,(R (R Z1760 u100 100) u106 106),(R u62 Z2767 62),Z3917⟩⟩,⟨⟨⟨Z87,Z4044,Z87,Z87⟩,Z983,Z2047,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z392,Z4162,Z392,Z392⟩,Z1182,(R u62 Z2345 62),Z3563⟩,⟨Z558,(R u21 Z1461 21),Z2548,Z3817⟩,⟨(R u79 Z773 79),(R u36 Z1822 36),Z2823,Z3937⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4083,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1039 u116 116),(R u42 Z2124 42),Z3322⟩,⟨Z462,Z1227,Z2394,Z3615⟩,⟨Z612,(R u32 Z1562 32),(R (R Z2643 u113 113) u116 116),Z3863⟩,⟨(R u79 Z807 79),Z1905,Z2863,Z3958⟩⟩,⟨⟨⟨Z178,Z4124,Z178,Z178⟩,(R u21 Z1079 21),Z2214,Z3427⟩,⟨Z496,(R Z1335 u89 89),(R u79 Z2424 79),Z3708⟩,⟨(R Z669 u69 69),(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),(R u52 (R u36 Z2661 36) 52),Z3895⟩,⟨Z894,(R u101 Z1941 101),(R u57 Z2928 57),Z4001⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
