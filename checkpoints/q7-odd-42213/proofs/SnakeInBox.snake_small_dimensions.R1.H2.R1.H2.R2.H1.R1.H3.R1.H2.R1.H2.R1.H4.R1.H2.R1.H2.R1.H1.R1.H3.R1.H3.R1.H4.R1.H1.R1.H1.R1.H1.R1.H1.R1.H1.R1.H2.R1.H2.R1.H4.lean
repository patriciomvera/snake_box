import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2739457 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3187075) (lf 57349) (lf 57349)) (lf 127005875314855) (lf 7896134315035445444742) (lf 128108474212521)) (node (node (lf 84122371432583) (lf 14362001438) (lf 84122371432583) (lf 84122371432583)) (lf 11879702695) (lf 14027448463) (lf 62129856716849)) (node (node (lf 12147957909) (lf 13087719478) (lf 12147957909) (lf 12147957909)) (lf 34638307680295) (lf 15101255881) (lf 139105067180253)) (node (node (lf 6509813789) (lf 15435915366) (lf 6509813789) (lf 6509813789)) (lf 139100905971885) (lf 1843297) (lf 3178789))) (node (node (node (lf 1597587) (lf 131951059927056) (lf 1597587) (lf 1597587)) (lf 128104447402149) (lf 14027399365) (lf 62129722662989)) (node (node (lf 112710479126669) (lf 548899) (lf 112710479126669) (lf 112710479126669)) (lf 3288703017) (lf 62128917192781) (lf 1007667)) (node (node (lf 47830836371463) (lf 15033983072) (lf 47830836371463) (lf 47830836371463)) (lf 9076653868811560468630) (lf 16846119067) (lf 69826371108926)) (node (lf 319523) (lf 69823216705567) (lf 15504023779) (lf 3309875))) (node (node (node (lf 7231862348606289805445) (lf 10201423896) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1433773) (lf 1925327) (lf 139104127590605)) (node (node (lf 936845489248239752) (lf 1335403) (lf 936845489248239752) (lf 936845489248239752)) (lf 1080961229026328744) (lf 123709085524113) (lf 16712130791)) (node (node (lf 13745371906056) (lf 123158724870216) (lf 13745371906056) (lf 13745371906056)) (lf 4228341811) (lf 15101305037) (lf 141304224751841)) (node (lf 55528357404677) (lf 680003) (lf 1062977070778040484) (lf 3244363))) (node (node (node (lf 13355901063) (lf 123155772080156) (lf 13355901063) (lf 13355901063)) (lf 12685025453) (lf 15906611405) (lf 110621361574202983892762670)) (node (node (lf 29139004497941) (lf 125355600674856) (lf 29139004497941) (lf 29139004497941)) (lf 33538661720085) (lf 1810581) (lf 17114833147)) (node (node (lf 6241361941) (lf 139652339056726) (lf 6241361941) (lf 6241361941)) (lf 68723570860061) (lf 69825498701855) (lf 3211529)) (node (lf 1368103) (lf 125907840311429) (lf 9076870068535266394310) (lf 3228003)))) (node (node (node (node (lf 286727) (lf 9663922192) (lf 286727) (lf 286727)) (lf 127005875298439) (lf 44535120453701) (lf 9150666052579047833768)) (node (node (lf 92918464454789) (lf 876574) (lf 92918464454789) (lf 92918464454789)) (lf 12819226791) (lf 16040845519) (lf 508967238280806448)) (node (node (lf 12147925125) (lf 125356540198966) (lf 12147925125) (lf 12147925125)) (lf 30239925518358) (lf 1646745) (lf 139104127525053)) (node (node (lf 6509813777) (lf 139653412798566) (lf 6509813777) (lf 6509813777)) (lf 1135011022429847708) (lf 6510321745) (lf 3162407))) (node (node (node (lf 2483101701) (lf 10200834072) (lf 2483101701) (lf 2483101701)) (lf 128105521160329) (lf 647245) (lf 62129722466349)) (node (node (lf 918828892453707908) (lf 13422362659) (lf 918828892453707908) (lf 918828892453707908)) (lf 3288670225) (lf 101553310987325458780586000) (lf 67076786634802)) (node (node (lf 100615582834835) (lf 15436636262) (lf 100615582834835) (lf 100615582834835)) (lf 101717107875993) (lf 68725718605853) (lf 140204578824383)) (node (lf 1368227) (lf 140200551866551) (lf 59930162274341) (lf 3326271))) (node (node (node (lf 4764803079) (lf 138548666662936) (lf 4764803079) (lf 4764803079)) (lf 1532079) (lf 5436448837) (lf 9298240007368015970476)) (node (node (lf 5570207763) (lf 16644333688) (lf 5570207763) (lf 5570207763)) (lf 3557187603) (lf 8855378520966094717072) (lf 17114783927)) (node (node (lf 10404224882845128286226) (lf 131954818023496) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12685107355) (lf 123709890863261) (lf 1157564758855909600)) (node (lf 88255274414894044026257412) (lf 1728707) (lf 1892455) (lf 3178833))) (node (node (node (lf 22541666164743) (lf 131951865233436) (lf 22541666164743) (lf 22541666164743)) (lf 15906218149) (lf 5436465223) (lf 140203907735759)) (node (node (lf 10182836929063844724740) (lf 138549740404776) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 32988905898004) (lf 47834326425623) (lf 17114816699)) (node (node (lf 121508719730843) (lf 15772418144) (lf 121508719730843) (lf 121508719730843)) (lf 4094009373) (lf 69825364418639) (lf 3293461)) (node (lf 56628540153895) (lf 47834058006599) (lf 9076870068535266164902) (lf 3195245)))) (node (node (node (node (lf 1106053) (lf 98965710602256) (lf 1106053) (lf 1106053)) (lf 26940786663461) (lf 43985364631620) (lf 876643)) (node (node (lf 110511187435657) (lf 16912449566) (lf 110511187435657) (lf 110511187435657)) (lf 16040583343) (lf 1712209) (lf 9445818464107210014928)) (node (node (lf 47830433718291) (lf 136351656640566) (lf 47830433718291) (lf 47830433718291)) (lf 105015777091735) (lf 8255152219) (lf 1139548160517701820)) (node (node (lf 6509797393) (lf 16912449643) (lf 6509797393) (lf 6509797393)) (lf 8523341883) (lf 15101305041) (lf 3326247))) (node (node (node (lf 4630814725) (lf 100065759117336) (lf 4630814725) (lf 4630814725)) (lf 8560118005452542083208) (lf 745551) (lf 110016824881924623630434348)) (node (node (lf 113261375774854) (lf 15033172003) (lf 113261375774854) (lf 113261375774854)) (lf 91882494582086001678942224) (lf 114912858284177) (lf 2023603)) (node (node (lf 118209782145159) (lf 16107724912) (lf 118209782145159) (lf 118209782145159)) (lf 136901614280857) (lf 12839492374438441861196) (lf 9445881521099733975230)) (node (lf 29140078370853) (lf 4228358193) (lf 55531914428452) (lf 3293509))) (node (node (node (lf 9597689991) (lf 10940022812) (lf 9597689991) (lf 9597689991)) (lf 3288703013) (lf 7315497029) (lf 62129856897103)) (node (node (lf 10134659219) (lf 17046986878) (lf 10134659219) (lf 10134659219)) (lf 12282405043) (lf 6107619411) (lf 2039929)) (node (node (lf 102265051635858) (lf 123159664394326) (lf 102265051635858) (lf 102265051635858)) (lf 12550824091) (lf 16980353181) (lf 3195139)) (node (lf 125906229469349) (lf 42336097181701) (lf 60480052543526) (lf 3244381))) (node (node (node (lf 22541666164741) (lf 286750) (lf 22541666164741) (lf 22541666164741)) (lf 1433647) (lf 7449731143) (lf 140203773452463)) (node (node (lf 99516339626131) (lf 109963242962996) (lf 99516339626131) (lf 99516339626131)) (lf 101716973625493) (lf 47834259308566) (lf 68727732019293)) (node (node (lf 990895282651873420) (lf 139653010145376) (lf 990895282651873420) (lf 990895282651873420)) (lf 68723570810925) (lf 105785658228184424664121374) (lf 3277079)) (node (lf 88858040197222780681601030) (lf 56630687948871) (lf 128108608659657) (lf 3342701)))) (node (node (node (node (lf 1204359) (lf 117657408552976) (lf 1204359) (lf 1204359)) (lf 26391030841380) (lf 13490512069) (lf 1925347)) (node (node (lf 7379454317793767399556) (lf 12080021539) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 3288719401) (lf 62128917192783) (lf 9445818464106941382832)) (node (node (lf 47830433718279) (lf 13423370312) (lf 47830433718279) (lf 47830433718279)) (lf 9076653869361651925158) (lf 16846135515) (lf 69826438225983)) (node (node (lf 794641) (lf 139654083887216) (lf 794641) (lf 794641)) (lf 4228243487) (lf 1153045214564942032) (lf 3260715))) (node (node (node (lf 11074117765) (lf 117657945423896) (lf 11074117765) (lf 11074117765)) (lf 483373) (lf 1679555) (lf 132507057823917)) (node (node (lf 936828446616682632) (lf 15435874339) (lf 936828446616682632) (lf 936828446616682632)) (lf 97318390276241) (lf 132506252353741) (lf 1859795)) (node (node (lf 1677910037) (lf 16913031292) (lf 1677910037) (lf 1677910037)) (lf 1116994424494424216) (lf 123709890977949) (lf 141304359002361)) (node (lf 55528894308389) (lf 4161241136) (lf 130307766132901) (lf 3293511))) (node (node (node (lf 10134610055) (lf 10469531676) (lf 10134610055) (lf 10134610055)) (lf 7315234853) (lf 15906513101) (lf 69826438291535)) (node (node (lf 7748434236364146507923) (lf 13087604776) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12282388627) (lf 1728659) (lf 8389615707)) (node (node (lf 1286173) (lf 15772336214) (lf 1286173) (lf 1286173)) (lf 4094124085) (lf 53332690001999) (lf 3293443)) (node (lf 125906229436549) (lf 125907840344261) (lf 131407277777095) (lf 3211615))) (node (node (node (lf 40133852274697) (lf 12214255646) (lf 40133852274697) (lf 40133852274697)) (lf 4228243495) (lf 4058707078566841466894) (lf 9372026984762365821102)) (node (node (lf 99516339658901) (lf 12080472116) (lf 99516339658901) (lf 99516339658901)) (lf 828761849185206420) (lf 1843415) (lf 68727664902204)) (node (node (lf 6375596055) (lf 131956697071716) (lf 6375596055) (lf 6375596055)) (lf 103916399665309) (lf 140202699612375) (lf 3293467)) (node (lf 100617059377319) (lf 127007486189767) (lf 136904835915945) (lf 3285391))))) (node (node (node (node (node (lf 155653) (lf 3219847) (lf 155653) (lf 155653)) (lf 127004935774343) (lf 8486430125394151096454) (lf 132506789159081)) (node (node (lf 92918464454791) (lf 15033171998) (lf 92918464454791) (lf 92918464454791)) (lf 12819243183) (lf 14966972615) (lf 62129722499121)) (node (node (lf 99516339626117) (lf 109963377180726) (lf 99516339626117) (lf 99516339626117)) (lf 34638307581975) (lf 1843401) (lf 139105067180221)) (node (node (lf 253977) (lf 131956831289446) (lf 253977) (lf 253977)) (lf 139100905971869) (lf 53332690051153) (lf 3195173))) (node (node (node (lf 873787397950718084) (lf 138548129792016) (lf 873787397950718084) (lf 873787397950718084)) (lf 101716705222821) (lf 15638012101) (lf 62129722662957)) (node (node (lf 112710479093893) (lf 1597475) (lf 112710479093893) (lf 112710479093893)) (lf 26941055115281) (lf 62128917192777) (lf 811091)) (node (node (lf 47832447049751) (lf 15301640259) (lf 47832447049751) (lf 47832447049751)) (lf 101717107974313) (lf 9224371956933029675162) (lf 141304358985919)) (node (lf 417827) (lf 69823216672815) (lf 8634112179769926238370) (lf 3277117))) (node (node (node (lf 1105927) (lf 15771828248) (lf 1105927) (lf 1105927)) (lf 1417379) (lf 1794243) (lf 139104127590573)) (node (node (lf 1204243) (lf 1925283) (lf 1204243) (lf 1204243)) (lf 1466419) (lf 132505178546321) (lf 16712130743)) (node (node (lf 10268893321) (lf 125357748158536) (lf 10268893321) (lf 10268893321)) (lf 4501284810151336230938) (lf 16980386013) (lf 141304224686305)) (node (lf 55528894275589) (lf 811075) (lf 1044961022799544484) (lf 3260747))) (node (node (node (lf 13356032135) (lf 125354795368476) (lf 13356032135) (lf 13356032135)) (lf 15906250925) (lf 15906480269) (lf 140203907735783)) (node (node (lf 29138736029701) (lf 126455112319016) (lf 29138736029701) (lf 29138736029701)) (lf 32988906012708) (lf 120960373522580) (lf 16980599003)) (node (node (lf 6241624093) (lf 125359358771296) (lf 6241624093) (lf 6241624093)) (lf 4094074925) (lf 69825364451415) (lf 3244303)) (node (lf 30239724216359) (lf 15369543813) (lf 9076870068535266394278) (lf 3309923)))) (node (node (node (node (lf 548871) (lf 9663963152) (lf 548871) (lf 548871)) (lf 6715398561535624495238) (lf 40136939708425) (lf 9150666052578913616040)) (node (node (lf 92919001325701) (lf 1925150) (lf 92919001325701) (lf 92919001325701)) (lf 11745419407) (lf 14966972559) (lf 62129789599792)) (node (node (lf 6641530511650192507012) (lf 126456051843126) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 34088551759894) (lf 2039961) (lf 1153060609606910172)) (node (node (lf 794655) (lf 16107044971) (lf 794655) (lf 794655)) (lf 1564735) (lf 53332622934096) (lf 3211559))) (node (node (node (lf 4630585349) (lf 10939990040) (lf 4630585349) (lf 4630585349)) (lf 6789194545579406164104) (lf 630851) (lf 68726792429645)) (node (node (lf 9961593097067841052678) (lf 13423108168) (lf 9961593097067841052678) (lf 9961593097067841052678)) (lf 7583703081) (lf 101553901283135817486237712) (lf 2056439)) (node (node (lf 100615582834823) (lf 1925187) (lf 100615582834823) (lf 100615582834823)) (lf 136901614297257) (lf 68725987057741) (lf 140203773386943)) (node (lf 1466531) (lf 140200551833775) (lf 59380406698052) (lf 3350935))) (node (node (node (lf 2617434119) (lf 139648178307096) (lf 2617434119) (lf 2617434119)) (lf 1532067) (lf 6241787981) (lf 9298226494919463764140)) (node (node (lf 1812127763) (lf 16912449571) (lf 1812127763) (lf 1812127763)) (lf 3959873587) (lf 8855446076609906933904) (lf 16577781975)) (node (node (lf 10404369013426501156891) (lf 136352864600136) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 16845873339) (lf 139103322218653) (lf 1157563659344281824)) (node (lf 99517413531813) (lf 1859779) (lf 56631493189671) (lf 3211601))) (node (node (node (lf 40133852209159) (lf 136349911810076) (lf 40133852209159) (lf 40133852209159)) (lf 12684992653) (lf 6376005711) (lf 140203907735727)) (node (node (lf 10182836931262867980292) (lf 139649252048936) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 101716973740197) (lf 52232641372183) (lf 16846119099)) (node (node (lf 846763051944411276) (lf 131956428636256) (lf 846763051944411276) (lf 846763051944411276)) (lf 8389107757) (lf 52232641437727) (lf 3326229)) (node (lf 56627600613383) (lf 56630151028807) (lf 9076870067985174806694) (lf 3244397)))) (node (node (node (node (lf 1204357) (lf 9664225296) (lf 1204357) (lf 1204357)) (lf 22542605918217) (lf 40136872591368) (lf 1007723)) (node (node (lf 110512261243017) (lf 17046683678) (lf 110512261243017) (lf 110512261243017)) (lf 16040452239) (lf 53331750412361) (lf 9445818464107210014896)) (node (node (lf 30238650343447) (lf 138550679928886) (lf 30238650343447) (lf 30238650343447)) (lf 101717107859607) (lf 6376087635) (lf 1153060608667254972)) (node (node (lf 794653) (lf 17046683755) (lf 794653) (lf 794653)) (lf 4228309039) (lf 17248821469) (lf 3162411))) (node (node (node (lf 9463472261) (lf 10201096216) (lf 9463472261) (lf 9463472261)) (lf 8560118009301034123400) (lf 876635) (lf 110016824868412175078228012)) (node (node (lf 5435957257) (lf 15033720928) (lf 5435957257) (lf 5435957257)) (lf 97318524493969) (lf 132506252353743) (lf 2056419)) (node (node (lf 963853893275631750) (lf 16643981379) (lf 963853893275631750) (lf 963853893275631750)) (lf 1116994424628740264) (lf 12839366271999406604316) (lf 9445881521099197104318)) (node (lf 24741763391493) (lf 516157) (lf 59380406452260) (lf 3342661))) (node (node (node (lf 10134560903) (lf 92369446043676) (lf 10134560903) (lf 10134560903)) (lf 4094042157) (lf 7315628109) (lf 62129856897071)) (node (node (lf 14161191059) (lf 98967321215016) (lf 14161191059) (lf 14161191059)) (lf 12550840499) (lf 5839151123) (lf 1153058410315186360)) (node (node (lf 119857237680274) (lf 125358687682646) (lf 119857237680274) (lf 119857237680274)) (lf 16845856923) (lf 1826911) (lf 3227907)) (node (lf 125905424130181) (lf 55530236715013) (lf 56631426072614) (lf 3277149))) (node (node (node (lf 40133852209157) (lf 1335326) (lf 40133852209157) (lf 40133852209157)) (lf 3288719399) (lf 5302181903) (lf 131407143362735)) (node (node (lf 10537312403) (lf 123157382692916) (lf 10537312403) (lf 10537312403)) (lf 103915996881045) (lf 51682885550102) (lf 68727731888189)) (node (node (lf 8117414155484147122316) (lf 126459138850916) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 68723570810909) (lf 140202833862875) (lf 3293463)) (node (lf 88859811084653856798556166) (lf 56630687883271) (lf 128108608659625) (lf 3162479)))) (node (node (node (node (lf 1335431) (lf 123154966773776) (lf 1335431) (lf 1335431)) (lf 22542538801160) (lf 14027399367) (lf 2056427)) (node (node (lf 1155085) (lf 12080930868) (lf 1155085) (lf 1155085)) (lf 62125695688745) (lf 53331750395977) (lf 9445818463007429755056)) (node (node (lf 47832447000599) (lf 14362001475) (lf 47832447000599) (lf 47832447000599)) (lf 9076653869361651925142) (lf 14832853147) (lf 69827176546398)) (node (node (lf 10625756948515482959888) (lf 138555109113976) (lf 10625756948515482959888) (lf 10625756948515482959888)) (lf 8523341871) (lf 1859683) (lf 3309867))) (node (node (node (lf 13221601413) (lf 123155503644696) (lf 13221601413) (lf 13221601413)) (lf 385059) (lf 1794253) (lf 139104396091597)) (node (node (lf 7674638247921714299016) (lf 15436374118) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132503030833321) (lf 123709085556881) (lf 1859763)) (node (node (lf 13745439023113) (lf 17046683715) (lf 13745439023113) (lf 13745439023113)) (lf 4228358203) (lf 16980353243) (lf 141304359002353)) (node (lf 55528088969221) (lf 1597507) (lf 128108474179749) (lf 3342663))) (node (node (node (lf 11208351879) (lf 13087506460) (lf 11208351879) (lf 11208351879)) (lf 7315365933) (lf 14832738501) (lf 69826438291503)) (node (node (lf 1220629) (lf 109962437656616) (lf 1220629) (lf 1220629)) (lf 1482805) (lf 1810643) (lf 8389615675)) (node (node (lf 4093878299) (lf 131955757547606) (lf 4093878299) (lf 4093878299)) (lf 4094124061) (lf 69825498701911) (lf 3318163)) (node (lf 6641602578041397330052) (lf 15369576645) (lf 131407277777063) (lf 3244383))) (node (node (node (lf 40134926016521) (lf 548894) (lf 40134926016521) (lf 40134926016521)) (lf 7449468967) (lf 14027448519) (lf 1974385)) (node (node (lf 10537345173) (lf 131953475846196) (lf 10537345173) (lf 10537345173)) (lf 846776247694688404) (lf 1761481) (lf 68727664771132)) (node (node (lf 6375858207) (lf 136354743648356) (lf 6375858207) (lf 6375858207)) (lf 139100906021045) (lf 140202699579599) (lf 3178785)) (node (lf 96218610196615) (lf 127007083520135) (lf 128108608430249) (lf 3309935))))) (node (node (node (node (node (lf 286725) (lf 83572547584016) (lf 286725) (lf 286725)) (lf 100617059360903) (lf 8486466154191170060422) (lf 9150666052579048063176)) (node (node (lf 92919001325703) (lf 15301640222) (lf 92919001325703) (lf 92919001325703)) (lf 11879702671) (lf 16040714439) (lf 62129789829200)) (node (node (lf 10537312389) (lf 117659958689846) (lf 10537312389) (lf 10537312389)) (lf 34088551858214) (lf 2040033) (lf 141304224653533)) (node (node (lf 6509813785) (lf 136354877866086) (lf 6509813785) (lf 6509813785)) (lf 139100905906333) (lf 6510338141) (lf 3227941))) (node (node (node (lf 1089541) (lf 85772107743256) (lf 1089541) (lf 1089541)) (lf 128105521160357) (lf 13490495625) (lf 68727060930637)) (node (node (lf 112711552966797) (lf 1335363) (lf 112711552966797) (lf 112711552966797)) (lf 62125695672361) (lf 53331750363153) (lf 811059)) (node (node (lf 47832446984199) (lf 15302418532) (lf 47832446984199) (lf 47832446984199)) (lf 101717107974297) (lf 1810525) (lf 141304358887615)) (node (lf 811043) (lf 69823216672799) (lf 1876069) (lf 3211583))) (node (node (node (lf 1543577607) (lf 131951596797976) (lf 1543577607) (lf 1543577607)) (lf 1532077) (lf 1053962173398220994) (lf 130307497500845)) (node (node (lf 1543675923) (lf 16107044899) (lf 1543675923) (lf 1543675923)) (lf 3691421747) (lf 132506252353681) (lf 17114783975)) (node (node (lf 12416393353) (lf 126457259802696) (lf 12416393353) (lf 12416393353)) (lf 12819341499) (lf 15101304989) (lf 1157564759124410608)) (node (lf 88253503491431971867082756) (lf 1614019) (lf 1062975421309026468) (lf 3293515))) (node (node (node (lf 7305658333200028598407) (lf 126454307012636) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12684992677) (lf 8707854109071898083468) (lf 132507192058063)) (node (node (lf 29139004465157) (lf 11275165736) (lf 29139004465157) (lf 29139004465157)) (lf 32988906012692) (lf 1761367) (lf 16980598971)) (node (node (lf 3394471141484863324172) (lf 126458870415456) (lf 3394471141484863324172) (lf 3394471141484863324172)) (lf 4094074909) (lf 52232909938719) (lf 3178773)) (node (lf 56628003282983) (lf 8412634141899923931268) (lf 8781695141208057757862) (lf 3342691)))) (node (node (node (node (lf 286739) (lf 10939924496) (lf 286739) (lf 286739)) (lf 8486285992611741450374) (lf 44535120453641) (lf 893035)) (node (node (lf 110512261111941) (lf 16107044894) (lf 110512261111941) (lf 110512261111941)) (lf 16040452263) (lf 16040714383) (lf 62129655382064)) (node (node (lf 1237015) (lf 12214689846) (lf 1237015) (lf 1237015)) (lf 105015777091763) (lf 1117015867253129368) (lf 1153060609606910140)) (node (node (lf 237593) (lf 16108052592) (lf 237593) (lf 237593)) (lf 4228341815) (lf 15101321437) (lf 3227943))) (node (node (node (lf 2483200005) (lf 92369177608216) (lf 2483200005) (lf 2483200005)) (lf 8560118009301034123428) (lf 876621) (lf 68726792429613)) (node (node (lf 113811198713999) (lf 14362001443) (lf 113811198713999) (lf 113811198713999)) (lf 62125695639569) (lf 101553901350691461298487312) (lf 2023651)) (node (node (lf 118209782161559) (lf 1597547) (lf 118209782161559) (lf 118209782161559)) (lf 136901614297241) (lf 68725987057693) (lf 9445881521099734106334)) (node (lf 1859747) (lf 105015844192430) (lf 59380406698020) (lf 3178821))) (node (node (node (lf 4764917767) (lf 10469228572) (lf 4764917767) (lf 4764917767)) (lf 1053944579064430754) (lf 7315529805) (lf 1957999)) (node (node (lf 3422740499) (lf 16912769148) (lf 3422740499) (lf 3422740499)) (lf 3691405331) (lf 8855446076609772716176) (lf 16577781943)) (node (node (lf 102814874558611) (lf 138551887888456) (lf 102814874558611) (lf 102814874558611)) (lf 12819325083) (lf 16980353229) (lf 3162371)) (node (lf 125905692598437) (lf 1613893) (lf 61029808136231) (lf 3293521))) (node (node (node (lf 40134925950983) (lf 138548935098396) (lf 40134925950983) (lf 40134925950983)) (lf 15906349229) (lf 7449747535) (lf 132507191861423)) (node (node (lf 99516071190675) (lf 100067638165556) (lf 99516071190675) (lf 99516071190675)) (lf 103916265447589) (lf 51682885648454) (lf 9372081034554964132026)) (node (node (lf 990878240020267148) (lf 136354475212896) (lf 990878240020267148) (lf 990878240020267148)) (lf 8389107741) (lf 69825364418591) (lf 3162391)) (node (lf 56628540203047) (lf 56630687899719) (lf 132506789404901) (lf 3260781)))) (node (node (node (node (lf 1335429) (lf 13087408144) (lf 1335429) (lf 1335429)) (lf 26940786663433) (lf 43985364631560) (lf 1941739)) (node (node (lf 7379454317793297612932) (lf 11274616867) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 8781505959783715618958) (lf 62127843434569) (lf 8892402629997261095088)) (node (node (lf 47830836387863) (lf 139650191573046) (lf 47830836387863) (lf 47830836387863)) (lf 135801968320663) (lf 8255168603) (lf 2089087)) (node (node (lf 204817) (lf 136355548954736) (lf 204817) (lf 204817)) (lf 4228309023) (lf 141302345474257) (lf 3195179))) (node (node (node (lf 10000343173) (lf 13087473688) (lf 10000343173) (lf 10000343173)) (lf 8560118009301034107016) (lf 12175328519692063703106) (lf 139104396091621)) (node (node (lf 114910844559501) (lf 15301640227) (lf 114910844559501) (lf 114910844559501)) (lf 132503030849705) (lf 123709085573265) (lf 2056403)) (node (node (lf 963870385950048390) (lf 16644595832) (lf 963870385950048390) (lf 963870385950048390)) (lf 1116994424628740248) (lf 12839492372788972978204) (lf 9445881518900173848766)) (node (lf 55528357437477) (lf 516145) (lf 128108474425509) (lf 3162439))) (node (node (node (lf 11208302727) (lf 98966515908636) (lf 11208302727) (lf 11208302727)) (lf 7315267629) (lf 3984911095072614285324) (lf 69826572574799)) (node (node (lf 10403111059) (lf 100066832859176) (lf 10403111059) (lf 10403111059)) (lf 12148170899) (lf 1761491) (lf 2056315)) (node (node (lf 119859250954395) (lf 126458199326806) (lf 119859250954395) (lf 119859250954395)) (lf 9224227824150620029082) (lf 53332690034775) (lf 3252619)) (node (lf 99517413499013) (lf 11953832472922519257092) (lf 60480052314150) (lf 3293533))) (node (node (node (lf 40134925950981) (lf 11274616862) (lf 40134925950981) (lf 40134925950981)) (lf 4228259887) (lf 7449862223) (lf 140203773255855)) (node (node (lf 12147925139) (lf 125356405981236) (lf 12147925139) (lf 12147925139)) (lf 846777897163571364) (lf 14430036119) (lf 68726792364093)) (node (node (lf 990895282651824268) (lf 15301697636) (lf 990895282651824268) (lf 990895282651824268)) (lf 68723570745373) (lf 140202833862871) (lf 3326231)) (node (lf 88859811120682653817520134) (lf 98530627489893313900199942) (lf 132506789404873) (lf 3211631)))) (node (node (node (node (lf 1597575) (lf 125353990062096) (lf 1597575) (lf 1597575)) (lf 26391030841352) (lf 15638012103) (lf 1941613)) (node (node (lf 86321394720901) (lf 12214255651) (lf 86321394720901) (lf 86321394720901)) (lf 3288719377) (lf 62127843418185) (lf 1007715)) (node (node (lf 47830836371475) (lf 14362894422) (lf 47830836371475) (lf 47830836371475)) (lf 9076626847213796245654) (lf 16846151899) (lf 69827176546366)) (node (node (lf 1335331) (lf 139654620758136) (lf 1335331) (lf 1335331)) (lf 8523341855) (lf 6913040483) (lf 3326251))) (node (node (node (lf 11074183301) (lf 125354526933016) (lf 11074183301) (lf 11074183301)) (lf 876591) (lf 1695939) (lf 139104396091565)) (node (node (lf 936845489248256140) (lf 876579) (lf 936845489248256140) (lf 936845489248256140)) (lf 132503030833297) (lf 132505178579089) (lf 1728691)) (node (node (lf 1677910025) (lf 17047249022) (lf 1677910025) (lf 1677910025)) (lf 4094124083) (lf 14832853149) (lf 141304359002337)) (node (lf 29140078338053) (lf 565315) (lf 130307497435301) (lf 3162443))) (node (node (node (lf 13355835527) (lf 109961632350236) (lf 13355835527) (lf 13355835527)) (lf 7315234829) (lf 15906480325) (lf 110620845065368920025317422)) (node (node (lf 29138736029715) (lf 117659019165736) (lf 29138736029715) (lf 29138736029715)) (lf 33538661834789) (lf 14161584277) (lf 8523833435)) (node (node (lf 6241361947) (lf 136353804124246) (lf 6241361947) (lf 6241361947)) (lf 8389107771) (lf 53332690001951) (lf 3326211)) (node (lf 8412490009117514285188) (lf 125907571875973) (lf 128108608413863) (lf 3293535))) (node (node (node (lf 40134926082057) (lf 1597470) (lf 40134926082057) (lf 40134926082057)) (lf 7449600047) (lf 14966989007) (lf 62129856946257)) (node (node (lf 99516071190661) (lf 139650057355316) (lf 99516071190661) (lf 99516071190661)) (lf 846777897163456660) (lf 2040023) (lf 68726725247036)) (node (node (lf 52231030431767) (lf 138553766936676) (lf 52231030431767) (lf 52231030431767)) (lf 139100906021021) (lf 1008928926708973774) (lf 3211553)) (node (lf 127005338443943) (lf 127008023109831) (lf 132506789388489) (lf 3342703))))) (node (node (node (node (node (lf 155655) (lf 85771570872336) (lf 155655) (lf 155655)) (lf 127005875364007) (lf 1646665) (lf 9150634525732254580904)) (node (node (lf 84122371432581) (lf 15435874334) (lf 84122371432581) (lf 84122371432581)) (lf 16040468655) (lf 13893165199) (lf 62129789829168)) (node (node (lf 12147990677) (lf 123157516910646) (lf 12147990677) (lf 12147990677)) (lf 34088551858198) (lf 1843353) (lf 141304224653501)) (node (node (lf 253969) (lf 138553901154406) (lf 253969) (lf 253969)) (lf 851282596235411612) (lf 6510338129) (lf 3309861))) (node (node (node (lf 1409359877) (lf 10200793112) (lf 1409359877) (lf 1409359877)) (lf 128105521225897) (lf 8560226109437932765320) (lf 68727060930605)) (node (node (lf 918828891648401540) (lf 1597603) (lf 918828891648401540) (lf 918828891648401540)) (lf 7583703085) (lf 62127843385361) (lf 679987)) (node (node (lf 84022336846697872777953286) (lf 15435874371) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 136901614297269) (lf 68725987057755) (lf 140204578824415)) (node (lf 1351843) (lf 96114251522628260181950494) (lf 59930162520101) (lf 3277119))) (node (node (node (lf 2617319431) (lf 136349643374616) (lf 2617319431) (lf 2617319431)) (lf 1433763) (lf 1679437) (lf 8855504637150434525356)) (node (node (lf 3422724115) (lf 16107462768) (lf 3422724115) (lf 3422724115)) (lf 3959857203) (lf 8855446076609906966728) (lf 17114783959)) (node (node (lf 828746454143238280) (lf 13422649416) (lf 828746454143238280) (lf 828746454143238280)) (lf 12685107379) (lf 139103322218701) (lf 1157564759124410592)) (node (lf 88255274378863047984037892) (lf 1630403) (lf 1062977070777794724) (lf 3342667))) (node (node (node (lf 1122313) (lf 10469859356) (lf 1122313) (lf 1122313)) (lf 11611185293) (lf 1695823) (lf 132507192058031)) (node (node (lf 10182728842672787832836) (lf 131952670539816) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 29140413874196) (lf 52232641470535) (lf 17114816731)) (node (node (lf 86322065875085) (lf 15033262176) (lf 86322065875085) (lf 86322065875085)) (lf 8389107765) (lf 69825364451359) (lf 3277077)) (node (lf 30239321546759) (lf 1630279) (lf 9076843046387410583718) (lf 3178861)))) (node (node (node (node (lf 9518817198302440767492) (lf 92368640737296) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1384489) (lf 44535120437257) (lf 909419)) (node (node (lf 92919001391241) (lf 16643981342) (lf 92919001391241) (lf 92919001391241)) (lf 12819226767) (lf 8781650092566125265038) (lf 132507191877809)) (node (node (lf 30238247673875) (lf 131953610063926) (lf 30238247673875) (lf 30238247673875)) (lf 105015777091751) (lf 6376104027) (lf 1153060609606779068)) (node (node (lf 237585) (lf 16644923512) (lf 237585) (lf 237585)) (lf 4228341791) (lf 17248821471) (lf 3309863))) (node (node (node (lf 4630683653) (lf 98966247473176) (lf 4630683653) (lf 4630683653)) (lf 8560081976655523119240) (lf 647235) (lf 110016382146554406048989228)) (node (node (lf 113261375783055) (lf 14362632278) (lf 113261375783055) (lf 113261375783055)) (lf 7583703057) (lf 132505178595529) (lf 2023635)) (node (node (lf 118209782145171) (lf 16107044931) (lf 118209782145171) (lf 118209782145171)) (lf 101716973658265) (lf 68725718491165) (lf 9445881521099734106302)) (node (lf 1351717) (lf 139650796044462) (lf 486444291670442020) (lf 3227973))) (node (node (node (lf 4765048839) (lf 10469269532) (lf 4765048839) (lf 4765048839)) (lf 1417261) (lf 6241755205) (lf 69826572574823)) (node (node (lf 3025491222364862709779) (lf 17046683683) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 92484965266054652776169490) (lf 1728595) (lf 16577650871)) (node (node (lf 120409073885339) (lf 139651399532616) (lf 120409073885339) (lf 120409073885339)) (lf 16845889723) (lf 14832738461) (lf 3187075)) (node (lf 99517145063557) (lf 55530505183301) (lf 60480052543558) (lf 3178845))) (node (node (node (lf 40133315338245) (lf 139648446742556) (lf 40133315338245) (lf 40133315338245)) (lf 15906218125) (lf 6375989319) (lf 140203773452495)) (node (node (lf 10268876947) (lf 13087703092) (lf 10268876947) (lf 10268876947)) (lf 103916265447573) (lf 51682885648406) (lf 2072701)) (node (node (lf 990895282651873428) (lf 138553498501216) (lf 990895282651873428) (lf 990895282651873428)) (lf 33538661785629) (lf 105784551419033653416149022) (lf 3211543)) (node (lf 56628540137479) (lf 47833655336967) (lf 136904835916005) (lf 3309933)))) (node (node (node (node (lf 1597573) (lf 109960827043856) (lf 1597573) (lf 1597573)) (lf 26940786647049) (lf 43985364615176) (lf 1958123)) (node (node (lf 7379454317793767399558) (lf 11275624488) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 1450033) (lf 44535523123217) (lf 9445818464107209818288)) (node (node (lf 30238247673863) (lf 13422362691) (lf 30238247673863) (lf 30238247673863)) (lf 7010591510958326464662) (lf 4501428942933745877018) (lf 69827243532351)) (node (node (lf 794649) (lf 138554572243056) (lf 794649) (lf 794649)) (lf 8523341879) (lf 17248821457) (lf 3244331))) (node (node (node (lf 11074084997) (lf 109961363914776) (lf 11074084997) (lf 11074084997)) (lf 385069) (lf 1695949) (lf 132507057823949)) (node (node (lf 792713258540826760) (lf 15302156388) (lf 792713258540826760) (lf 792713258540826760)) (lf 132503030849681) (lf 132505178595473) (lf 2056371)) (node (node (lf 1253401) (lf 16912449603) (lf 1253401) (lf 1253401)) (lf 1116994424628641944) (lf 139103322218715) (lf 9408965512754617893054)) (node (lf 29139809902597) (lf 499761) (lf 130307766132933) (lf 3227975))) (node (node (node (lf 13355786375) (lf 100066027552796) (lf 13355786375) (lf 13355786375)) (lf 4094009381) (lf 14027432133) (lf 69826572574767)) (node (node (lf 14161207443) (lf 11274838056) (lf 14161207443) (lf 14161207443)) (lf 12550856883) (lf 1794259) (lf 8523849851)) (node (node (lf 119859250946194) (lf 14362173526) (lf 119859250946194) (lf 119859250946194)) (lf 1548349) (lf 69825498701915) (lf 3260675)) (node (lf 125906229502117) (lf 11953940561512599404548) (lf 135805726957799) (lf 3342685))) (node (node (node (lf 22541666230281) (lf 12080021534) (lf 22541666230281) (lf 22541666230281)) (lf 7449485359) (lf 7449731087) (lf 8855513644349823500462)) (node (node (lf 86321931657349) (lf 126455917625396) (lf 86321931657349) (lf 86321931657349)) (lf 846777897163571348) (lf 9076798001593970114710) (lf 68727664902236)) (node (node (lf 4228112407) (lf 15772450916) (lf 4228112407) (lf 4228112407)) (lf 95509714816837451367415836) (lf 140202833862863) (lf 3162395)) (node (lf 88859811120685952352403462) (lf 98531217785703672605851654) (lf 132506789404841) (lf 3244399)))) (node (node (node (node (lf 1335443) (lf 126453501706256) (lf 1335443) (lf 1335443)) (lf 26391030824968) (lf 13490512009) (lf 68727060930661)) (node (node (lf 95118293082253) (lf 12215148598) (lf 95118293082253) (lf 95118293082253)) (lf 7583703087) (lf 44535388905489) (lf 1007699)) (node (node (lf 47832446984211) (lf 15033172035) (lf 47832446984211) (lf 47832446984211)) (lf 9076653869361651826838) (lf 14967070875) (lf 69827176415294)) (node (node (lf 303139) (lf 139654889193596) (lf 303139) (lf 303139)) (lf 69823216705591) (lf 106993846205060452603936802) (lf 3244337))) (node (node (node (lf 13221798021) (lf 126454038577176) (lf 13221798021) (lf 13221798021)) (lf 10994736881380318609442) (lf 1794255) (lf 132507057627309)) (node (node (lf 936845489248256136) (lf 1925155) (lf 936845489248256136) (lf 936845489248256136)) (lf 132503030800529) (lf 132506252353737) (lf 1126035161941164210)) (node (node (lf 1677893641) (lf 117661166649416) (lf 1677893641) (lf 1677893641)) (lf 4094124059) (lf 139103053766813) (lf 141304358904033)) (node (lf 55528894341157) (lf 581699) (lf 1062977070778040516) (lf 3195211))) (node (node (node (lf 11208417415) (lf 117658213859356) (lf 11208417415) (lf 11208417415)) (lf 11879686309) (lf 13758931085) (lf 110621361578709332567638062)) (node (node (lf 29139004465171) (lf 123156577386536) (lf 29139004465171) (lf 29139004465171)) (lf 29140480991253) (lf 1810629) (lf 8523833403)) (node (node (lf 4093878293) (lf 138552827412566) (lf 4093878293) (lf 4093878293)) (lf 68723570860085) (lf 69825498701903) (lf 3350935)) (node (lf 8412526040113556504708) (lf 15369609413) (lf 131407143297191) (lf 3318163))) (node (node (node (lf 79790579942186610048679940) (lf 13422362654) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 4058562945784431820814) (lf 16040730831) (lf 62129856946225)) (node (node (lf 10268876933) (lf 12214362166) (lf 10268876933) (lf 10268876933)) (lf 1499191) (lf 1761433) (lf 141304224768189)) (node (node (lf 253981) (lf 139653278580836) (lf 253981) (lf 253981)) (lf 103915996946589) (lf 1144036915530088654) (lf 3326241)) (node (lf 100616656707719) (lf 127008023044231) (lf 132506789388457) (lf 3252619))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xc7a4d0c3ed09d9 0xbf218bc3170d62 0x75608181d506fe 0xbf218fc2d10635) (w 0x1c7a4d1c103039e 0x269e1d289a58dae 0x26a6132826702d5 0x13ca4d5c69f0e3d)) (q (w 0x78c18249ad87da 0x1e5c0e3823f0746 0x1d4c3a787550f02 0x178a4d7c00f0e9a) (w 0x1c724d8c6b10d76 0x72c32349b38c9e 0x137422e82fb03a2 0x1b241d649b58d7a))) (q (q (w 0x1cb24dbc72d0e66 0x55a4dcc6af0d6a 0x26ee0b681750692 0x1c7c4dec6a1060d) (w 0x270635384ee937f 0x48c4e1c2c5060d 0x271e370870a938b 0x173a4e4c6d70df5)) (q (w 0x18d44e349cb8b3a 0x239c47588e911c2 0x273e40187be939b 0x1c3a3f6c7f90fd9) (w 0xe0438749d18dc2 0x25024e9c73d0dc2 0x275e28389d58a12 0x13b44ecc69f0e35)))) (q (q (q (w 0x2776370870c93b7 0x1c7a4efc5091205 0x1cf44e849e1872e 0x1dbe3b7812693c7) (w 0x21524f2c1cb0499 0x1ac417b49e78202 0x27ae231871093d3 0x1c4a4f6c2c505cd)) (q (w 0x1d6c3b949ef8c6a 0x1dce08088fc8eb7 0x10d43cd87df0f89 0x7fc18e49f1847e) (w 0x3d416a82f693e7 0x27de07a802293eb 0x11ce239847713b5 0x1e7223bc1cb05f9))) (q (q (w 0xc6a3cec23f0ebe 0x7fc18b49f98d92 0x27f635285b093f7 0x279a4ffc3830e1d) (w 0xca442b49e781f6 0x1d7c3ba4a0190a6 0x932501c1270eeb 0x24d40114a0584be)) (q (w 0xe0c17b49359192 0x932504c107140f 0x1af42714a0b8752 0x6a41184a0d85f6) (w 0x18743894a0f834e 0x284e36e871e9423 0x285635786bd0639 0x8fa50bc6c90639))))) (q (q (q (q (w 0x150c4f1479b8f36 0x286e32787209433 0x13ba50ec54b13fd 0x21f40114a1f9356) (w 0xb44503487d90e6 0x4ac0948022940f 0xb92510c93d122a 0x1bea511c2c506ca)) (q (w 0xb92512c52d06e6 0x4244fb4a27858a 0x28a60c5888093ef 0x20c2515c17f104d) (w 0x23b2516c82f064e 0xcb6516832d0662 0xc12198c6d50df5 0x6e41714a2d872e))) (q (q (w 0x28c61ed85c2945f 0x13b2519c6a10df5 0xe544134a358ab6 0x28e60c58826946f) (w 0x28ee21a89cf0fe9 0x6bc10c4a3d8cba 0x29061e68410947f 0x1cb2521c2c50609)) (q (w 0x1ec4024a458dc2 0x1e5c3ff8752948f 0x9a43244a49801e 0x932525c5bf0b86) (w 0x6e410c4a4d8702 0x294630e868c949f 0x2932529c52509c5 0xc410d4a4d86f6)))) (q (q (q (w 0x27964f282f894ab 0x104252bc61f0d19 0xb141714a598946 0x297634e85ac94b7) (w 0x1a3252fc2d105f1 0x19042df4a618556 0x299605080b894c7 0x299e1be83850499)) (q (w 0x1d72534c1b90b61 0xb5406c475d8ebe 0x29ae16b86be8ebf 0xb5c1264a6d8dd6) (w 0x29c61cb8a4294df 0x20c4417832d063d 0x1a641318690865b 0x192e348864b14e7))) (q (q (w 0x87253ac6e90499 0x1f420a4a778556 0x29ee08d84f294f3 0x29ea53ec2c50611) (w 0x189c37c4a7b8ab6 0x2a060cb8a3894ff 0x1d4e3aa8753001d 0x1ff23aac07d0825)) (q (w 0x114437b4a838f3a 0x81c537831a950b 0xb4417a4a878352 0xb5c1a786be9513) (w 0x81c0d4824d150e 0x2a2e0fe824c950f 0x1bda524ca49047d 0x1e5c11f4a8d8c3a)))))) (q (q (q (q (q (w 0x2a3e34e85aa8f2f 0x9323e0c7c10869 0x2792548c37f06f2 0x279630d86b70696) (w 0x293a549c6b705f5 0xdc04a4a958556 0x2a6613282f6952f 0xbea54dc09d02e9)) (q (w 0xc9c5444a9d8586 0x2a8632185c0953f 0x28b4551c6a10e3d 0x1d3c3a6800e954b) (w 0x1d3e08d84f08e9b 0x29d2553c10d09e5 0xe541854a758c36 0x2aae370872e9553))) (q (q (w 0x2a0a556c11510f1 0x1c7c13e865d0722 0x1a9c1844a838e36 0x2ac608d8aaf89e2) (w 0x13c2559c3e30b85 0xd2c1c44ab58d4e 0x6e410d4ab784da 0x2aee04f80bc9573)) (q (w 0xb9255eca3305c9 0x1dda55fc0e106ce 0xa2c05847779002 0x2b0e15e80bc9583) (w 0x23aa55cc07d1571 0x1afa562c8dd0ab6 0x2a02563c4d905b2 0x2842634ac98a16)))) (q (q (q (w 0x2e2263c0b7017e 0x187c37b4acb810e 0xd4c1a886be959b 0x2b3e1ce871e86a3) (w 0x2b4631383710df1 0x273e21a89cf0fb1 0x2b2a569c28b016d 0xea439b4acb813a)) (q (w 0x6a412486e90416 0x2b5e34f84ec95ab 0x87256cc1831125 0x60c4414adb80fa) (w 0x2b7e1ca888295bb 0x2b3a570c17f1105 0x1a942d64acf8ada 0x1a4a572c2e715c7))) (q (q (w 0x4ca573c69908b2 0x13ca574c01f0036 0x173a575c3ed0ada 0x2bbe2788aed8d46) (w 0xeba578c64f0e35 0x179a579c241048a 0x1b0636085ef0b42 0x2bd600980110265)) (q (w 0x205a57bc6710499 0x174257cc07d00ee 0x77417a4afb8b3a 0xc7257ec24505a6) (w 0xbf257fc06100c6 0x121433c4b01835e 0x196432d89f09607 0x2c1e35185d2960b))))) (q (q (q (q (w 0x178a4fbc3c713ed 0x193c2e84b098b42 0x269e2b689a69617 0x1c6a586c10105f1) (w 0x4ac1064b0f8dae 0xc6418d81a90502 0x2c4e30f86f89623 0xbda58ac3e70bd5)) (q (w 0x81c18c4b178202 0x2c6e26784f09633 0x1c4a58ecb0709e1 0xf342d84b1f8a86) (w 0xd401b82fc9643 0x2c8e31a870c806b 0x2522592c56d1349 0x2812593c95b07da))) (q (q (w 0x15c2f34a058506 0x2cae3278b0e9653 0x1b142f586b30e5d 0x2cbe35d82f4965b) (w 0x3a598c6bb05f1 0x1b142f1475d8eba 0x2cd636b86f69667 0x16842f686cb0bcd)) (q (w 0x2ce603d8416966f 0x13c259dc2090639 0x130405f4b3d87da 0x243c091888c967f) (w 0x2d0e1f685d49683 0x8325a2c345075d 0x1cbc18c866b0cc6 0xeac5054b478d92)))) (q (q (q (w 0x2d260ec82f89417 0x1cbc5a5c28d0631 0x2d3636486e10756 0xb4418f82890639) (w 0x2c663668b18969f 0x2d1618f8b4f1689 0x4d254cca9905f1 0xc5a09ac0130022)) (q (w 0x2d4e0f08b518716 0x2c025aac64f0d0d 0xaa44104b0186ae 0x129c34648218556) (w 0x2d66505831e96af 0x174a5adc03902e9 0x2d7e1f68b5d8b3a 0xbda5b0c6d7159d))) (q (q (w 0x2d625a2c2d1168a 0x2d345264b598d92 0x16c05b4b6385a2 0x17c18c4b6580aa) (w 0x18dc1ec85be96cf 0x2dae13185c096d3 0x29d25b6c6d70e39 0x2dbe39a87310cd6)) (q (w 0x2dc64a6836d10b9 0x2dce38586b30b89 0x1cce39986ab0e69 0x1cd601c826703b9) (w 0x1cd2560c05b1581 0x186c3764735834e 0x19de30b86768ddb 0x168a201c3c70805))))))) (q (q (q (q (q (q (w 0xf1c20045a38796 0xf961e283e48803 0x832105c1a90415 0xf1c202420d8352) (w 0x19e630b8678880b 0x1922323c6150c8d 0x69c0ee46498c2a 0x76e0d381da83bb)) (q (w 0x2ada0efc1a703bd 0x69c5024ab78e06 0x2c0e30b8b02940b 0x18c2319c60d0c65) (w 0x183431746318c1a 0x7d60d081f48c5f 0x7da0f8c1a103e1 0x6840f941f78342))) (q (q (w 0xb3e0d182ce83e7 0xfd21ebc3bd07ad 0xefc1fb43f5877e 0x7160cf81c487ef) (w 0xf5232fc60f0cbd 0x183c33043d5877a 0x1976307865c8cc3 0x71a2cfc6110b3d)) (q (w 0x67c0e441c7833e 0x28864688a208393 0x2aa2575c11515d5 0x92c57e4aa98246) (w 0x185630a89b495fb 0x2c12239c56908e5 0x1b3454349b58c1e 0x26be0cf89ae950f)))) (q (q (q (w 0x3a3acc759001d 0x1d5c00747518ea2 0x1d5e3c9823e801f 0x8fa3c9c795047d) (w 0x1e84167423f8f32 0x1e563de8434859f 0x10d23ccc7bf0869 0x1f1421a47a18f86)) (q (w 0x10d63e384348f7b 0x167a3dfc7e10b3d 0x1f8c2cf47c38fca 0x1db6400876c8b3f) (w 0x1ed23c4c8010f11 0x20043f947b59002 0x1d5e40087568f8b 0x1e0a3cac8010f29))) (q (q (w 0x200c3f447839006 0x1d4640187508f8f 0x1e623c9c8030f25 0x1ffc3c247999006) (w 0x1e363ff878c8f0b 0x1eda3d7c7ff0f5d 0x1ffc3df47b78ffe 0x3e3fc800e8f7f)) (q (w 0x1e8211fc7f9047d 0x1f7c3b447a18ff2 0x1de63ef87788ed3 0x1ee23d8c7df0f61) (w 0x1f7c3e647b98fbe 0x1f563ef87d48f9b 0x1d623eec7df0fb9 0x1f7c3de47598fbe))))) (q (q (q (q (w 0x1ea63d587a88f7b 0x1daa3c8c7ab0f21 0x1eac3bf476b8f56 0x10f621e80228eff) (w 0x8a1e4c3c90045 0x228c01143c5878a 0x1f7e49680228f57 0x8a1ddc3bb0045)) (q (w 0xf2c01143c7878e 0x10e621c80228797 0x8a221c4430045 0x249401147e191b2) (w 0x1f9648c80228fc7 0x8a3f4c9390045 0x24c401147f3927a 0x1ffe48e80228ff3))) (q (q (w 0x8a400c9010045 0x20d401148039252 0x228e4908022906b 0x8a46cc8ef0045) (w 0x216c0114815902a 0x8601084448047 0x111242dc8a70889 0x742224017802e)) (q (w 0x1116461885a803b 0x1eaa2d1c1ad0b45 0x23043ef47ab833a 0xeee45283ba8fbf) (w 0x1f0a1e5c1ad0795 0x6942cf47c3834a 0x1efe0d287be8b3f 0x1f8a3f0c8970fc1)))) (q (q (q (w 0x22ac3f247e3916e 0x1fa646687e88fcb 0x1fe23f9c8d10fe5 0x22bc3ff47f9918e) (w 0x200644f88008fff 0x20d2401c8bb1005 0x22cc45148359056 0x228e44d88d890b7)) (q (w 0x8a406c80d1029 0x6e4572402390a2 0x229e1ca89c4902b 0xb8a461c1b90b65) (w 0x21b246cc1b913fa 0x2922477c36506ce 0x6dc480c2c9058e 0x24d248cc2e905ca))) (q (q (w 0x263c00b801d0042 0x4ac0948934923b 0x249657182e29243 0x24a61ca8123060d) (w 0x804496c6cd0bcd 0x1b9415d83869263 0x18d4389870b0d36 0x12e434849398bfe)) (q (w 0x15dc00e493d8c6e 0x9b4387498f8ae6 0x2712582c64715cb 0xe2417b4b75874a) (w 0x2dde35b86e91532 0x2d5a5bcca0b13f1 0x23da5bdc2af0c3e 0xeb25bec8f107da)))))) (q (q (q (q (q (w 0x1b8452287310522 0x134c1f7875296ff 0x1ef25c0c4ef09e6 0xbe25c1c56b0aca) (w 0x2e1e1688b85839e 0x240a582cb050e15 0x178a5c4c87f072a 0x87a5c5c6630402)) (q (w 0x1c3a5c6c2ad00ee 0xf342714b8f8aa2 0x2c4c3508a2e9723 0x2e565b2831c9727) (w 0x1b542f5864d0e39 0xa3c05b4b978d66 0xf417a4b998506 0x2bf657e82d31737))) (q (q (w 0xbf45cec73502e9 0x16b434e86f6973f 0x2e8e25184169743 0xbd423082690c8d) (w 0x1aac358870d0e1e 0x7940f58a48974b 0x2ea63708730974f 0x8625d5c64d0d0d)) (q (w 0x2bf417b4bad83c2 0x43c3a94afd85a6 0x284e2ab8a12975f 0x2bea5d8c6210869) (w 0x154c3964bb383d2 0x183c3434bb58c9a 0x67c10c4bb78c1a 0x1fbc3194bb98342)))) (q (q (q (w 0xb341834bbb8f7a 0x191a087c10f177b 0x1a9c1834bbf88c2 0x2f0e372870e9783) (w 0xdde1bb823f0f45 0xf923d1c00f0ecd 0x174a5e2c45d007e 0x193c2e74bc783d2)) (q (w 0x2740604bc98b3a 0x2f3635083049797 0x1c7a5e7c1e70611 0x16b445a43a18742) (w 0x2eba5e8c19f034a 0x3ac0a04117822e 0x2f4e30f85aa975f 0x183430986f91321))) (q (q (w 0x2f5e36b8b1297ab 0x138c22f803b07c9 0x1bda5ecc10702ea 0x1b6c37d4bdb8c26) (w 0x2f7e0c2888e97bb 0x2f8613a82770e39 0xbf417d82d1066d 0x1e543f3863097c7)) (q (w 0x183412a844d17cb 0x2f963068be497cf 0x2f825f4c1af0435 0x2f3613a8273179a) (w 0x12ac3e4c7950f91 0xf543ae87b297d7 0x29125f6c3bd005e 0xef43aa4bef8e76))))) (q (q (q (q (w 0x6bc54e4bf1877e 0x2fce30885ac953b 0xc2a5fac6a50ba5 0x2f6a5fbc27504e6) (w 0x67c10d4bdb8c1a 0xd745ee4bf98342 0x112454786f697f7 0x1e8c0754bfd8c56)) (q (w 0x1e8e02685d281d7 0x2ffe13b827315f5 0x173a600c59d0b59 0x12c3d14c0388ea) (w 0x301633186988f47 0x86a603c59d0b55 0x114c2d94c0980fa 0x1adc3874c0b889e))) (q (q (w 0x183c38d4c0d85f6 0x1b7c38f4c0f8c26 0x1a52609c3911823 0x16743d14c158986) (w 0x306626a84e2982f 0x2fca60dc61d0e15 0x94c37c4bf38c1a 0x2a3c37c4c1d8c5a)) (q (w 0x307e01f83c4951f 0x30763168a5d1839 0x772610c2070641 0xb410d4c238c7a) (w 0x8400e87e2984b 0x198c3a54c27802e 0x87a614c7310e6e 0xc22615c1bb00e2)))) (q (q (q (w 0x6bc10f4c2d8426 0x2e745f14c2f97c6 0x30c61c5871e973b 0x197260fc1a7183d) (w 0x18442d54c338fee 0x1b7c38e4c358c1a 0x30e62a8884c986f 0x277261dc6691489)) (q (w 0x93261ec3810c7a 0x15444114c3f95fa 0x1cec4e84823900e 0x1ef43f7862e9883) (w 0x31163fe865c9887 0x178a623c1370a19 0xa843cd4c498cc6 0xe0c5f14c4b8532))) (q (q (w 0x81c2f14c4d820e 0x1cec61e4c4f8cce 0x5c00e87fe98a3 0xe9a4acc9590042) (w 0x1f420b47a78f4e 0x3156359873698a7 0x27c262bc3cd0825 0x293461f4c599826)) (q (w 0x316e3728710987f 0x16c262ec3d30825 0x153448e4c5f8b3a 0x2ecc23885d298c3) (w 0x1c6a631c1e90b3a 0xa341264c658c9a 0x1acc37285e70bc2 0x319e389870f0c7a)))))))) (q (q (q (q (q (q (q (w 0x307a634c6670bd1 0x5c1f24c6b803a 0x157c2ab87bc98db 0x31be24287368aaf) (w 0x31c60d581a705e9 0x5aa639c6b705f1 0x1fe263ac2fb0e6a 0x31de4c68021003a)) (q (w 0x26fa63cc6d90ded 0x18642d149bf872e 0x18665cd82f68b47 0x1bb25cdc2910ced) (w 0x8443434c7b8a32 0x192a63ec5ad15f6 0x2840ba464b8cd2 0x18ec2a689c698ff))) (q (q (w 0x41c54882f69903 0x1cd435e82fa9907 0x186461182f4990b 0x186635586b10e1a) (w 0x308e2ce864f18f9 0x300a63ec47f0cf1 0x18ac2d54c0387d6 0xe541834c87879e)) (q (w 0x11741f241138226 0x322e0d7822e9913 0x7b61c981ed0609 0x45c646c1ef0611) (w 0x323e3cd87970eb2 0x324623684690b9d 0x324e1de83c30b55 0xc6264ac7f50cbd)))) (q (q (q (w 0xb4464181f90756 0xef42088916992f 0xcc05e4c99877e 0x7e418c4c9b817e) (w 0x198c2fa85e0993b 0x2e2e2fb8b8a993f 0x1bea650c64d0ba1 0xd9c37c4ca38d3e)) (q (w 0x17642428402994b 0x329e06a81568807 0x138a654c12503e5 0xcc0544cab8b7a) (w 0x1a1a656c0bd017e 0x1b245554caf8c3e 0x32ce3a1870a9963 0x2cea65ac6350e15))) (q (q (w 0x14944e44b3b8d9a 0x32e630f8a8e996f 0x32e2594c0551651 0xfac2e74cbb86ce) (w 0x18645d243eb8ca2 0xfc2dd81dc8c33 0x195c36f89f0974b 0x13b4390871f08e2)) (q (w 0x32fe58389a0997b 0xe2c086831703c2 0x33061f689a5135a 0x330e31c81d70b81) (w 0x1702662c61f1669 0x16842df4cc78b42 0xa445a54cc98bde 0x332e24486769697))))) (q (q (q (q (w 0x1c6a666c05f0419 0x4643ae4ccf8caa 0x1f0421a8b810222 0x11ce239847899a3) (w 0x2f4a23cc65507d2 0x2d2c53a4bd38b3a 0x334e50587330e62 0xc1266ac2810419)) (q (w 0x1d3a66bc1a10346 0x2e4a66cc3c1077e 0xb5460f4b9386ce 0x336e27182fd05ee) (w 0x21ea66cccd91235 0x336266ec4f10246 0xefc52c4cd989f2 0x16ac4914a59877a))) (q (q (w 0xf0c1de861d0c6a 0xf041df8cdc99bf 0x3386262859899bb 0xfe42f04ce38e86) (w 0x1b14331872c99cb 0xf041df8a3499cf 0x33ae66e88fe99d3 0x33ae67584ff1235)) (q (w 0x13c2051c0a31375 0x1cca676c3c1077e 0x33c63348cef8aee 0x33ce01080170775) (w 0x104a62fc1b918bd 0x29a267ac3bd077e 0x76a534c3c3077a 0x15443884cf784d2)))) (q (q (q (w 0x33ee3c281c699f3 0x20ca67ec6e11439 0x23fe47f8ceb19b2 0x1cc266cc36705c5) (w 0x27821a9c353069a 0x11743234cff8dae 0x340e1cb89b29a03 0x13b2682c6350b81)) (q (w 0x340a683c3c1077e 0x2e6c3984d038dae 0xafc34c4b9b8e5a 0x128c3268813125e) (w 0x10442e78491094a 0x12961e183bd077e 0xb92684c55b19fd 0x65c4194d0b81b6))) (q (q (w 0xbdc11282fa9a1b 0x33ae6758d0c9a1f 0x23fe67588ff123d 0x33ca675c5450b31) (w 0x1922679c92b003a 0x16842e14d0d84de 0x344e1cb83b89a23 0x148e2b986e70a45)) (q (w 0xdac53f4d1589ae 0x345e1cb830694ff 0x346e08d8d19858a 0x347615784a70d15) (w 0x173a68fc26d0c91 0x348632783c3077e 0x21ea691c2ab0d15 0x2840604d258aba)))))) (q (q (q (q (q (w 0x2fc448b44bd897a 0x349e2ff85fd11ae 0x1c42694c66d0d25 0x141c48f4a5194a2) (w 0x13fc48d84ed1a4a 0x27ba692c3c1077e 0x1b3c1904d2b8e86 0x18d439d870a9a5b)) (q (w 0x9ec32f4d2f8dc2 0x34ce39e89c69a63 0x80418e4d358a86 0x74407682f89a6f) (w 0x30ee2bb8c3a9a73 0x76a69dc78d03ed 0xc8c17b4d3d84ce 0x21ec08a84f09a7f))) (q (q (w 0x20cc1e083bf1236 0x1bac5634d419a4a 0xf7c60f824d19e6 0x22942e085bf039a) (w 0x33ca6a1c8ff1256 0x18e431b824d14da 0xff41ff86671a86 0x22942d08b370bc6)) (q (w 0x17dc26a86cf1256 0x322a495c8ff0402 0x1e440985b1057e 0x24ac4918cf500ce) (w 0xf0c1de85f70402 0x20cc5f888d711fe 0x1bbc3a3492b9a4a 0x187412c86970c62)))) (q (q (q (w 0xf0c1de8c930b62 0xef649786d10856 0x129434a8cdf0e8d 0x1c541de89231a4e) (w 0x1e443e387fd0cbe 0x9ec24881f10f16 0x174c64c82bf0c9a 0x33d403c88130b9e)) (q (w 0x24bc46b892b124e 0x247c48b8a5917e2 0x10bc1df84f909f6 0x23fc17f83c30016) (w 0x350469288330da2 0xc8c0e88a5e877b 0x34945f888328857 0x10dc259864a894b))) (q (q (w 0x2704184464b8e7e 0x1524050816c9027 0xe340628a48924f 0x24ae18281ed0612) (w 0xbd252cc2870cf1 0x1a4a536c1d105a6 0x1c4c5338667056a 0x3266366831897e3)) (q (w 0x100266fc6c50bc1 0x1b2e2f185e50d96 0x17a2535c6cd14d5 0x76a679c6630d8a) (w 0x16fc1328d27807e 0x7c26a1c5c11a83 0x35162e785d304f6 0x10426a3c5a11261))))) (q (q (q (q (w 0x189424e86f7089e 0x6640c588089a93 0x9345338c5a9a97 0x74010883498b7) (w 0x1d7a6a6c843002e 0x18ca6a7c4d901ea 0x32c26a8c1b906ce 0x27041834cb19416)) (q (w 0x9326aac11b1aa7 0x1c3c385826d068a 0x263400b8c769aaf 0xe4019822a931b) (w 0x240648082e48067 0x171263bc3710df5 0x17cc6a34d598c8a 0x4945e781c69a8f))) (q (q (w 0x1e6c3cb87590f0a 0x357612c86fc9ab7 0x357e149848d0ced 0x35761b88d5d05c5) (w 0x494184804f09e1 0xe5c2ad8a1e9ac3 0x35961558bb89ac7 0xfb42e94d67918a)) (q (w 0x67c0d18cd89ad3 0x14244544d6b9132 0x15b41ce8a1e9adb 0x35c61f384f29adf) (w 0x4a43d580fd1691 0x1eaa6b9c2d10256 0x60c4384d758212 0x2fe603e8bf89aef)))) (q (q (q (w 0x22a26bcc1971161 0x6344274d7b97f2 0x35dc28588289afb 0x6940d08d689aff) (w 0x231458588b89ad3 0x6842fe85f11617 0x32dc2714d81834a 0xbdc2dd8d8386ae)) (q (w 0xc941688101161a 0x69436b86a9099e 0x360c17b4d858346 0x16c41e68d838202) (w 0x1aa42678d85116a 0x6940cf81a3064a 0x2c2a6c2c6d705a2 0x2fe444a85f30bfe))) (q (q (w 0x6940d08d811152 0x1e5426883f49617 0x22e42e885d30cb2 0x23143d685f50f6a) (w 0x16c4315861f07aa 0x2c2c35488b517a2 0x2400281a30342 0x22f445081a5033e)) (q (w 0x361441484070dae 0x1ed60848b8487eb 0x3d45a789e505ed 0x1b3c19182d1025e) (w 0x22f609889f29143 0x1afc3da88a10f56 0x168c6b488ad0d9e 0x231419185f71172))))))) (q (q (q (q (q (q (w 0x2f44267861f112a 0x2c2c35488b517f2 0x361441483f51152 0x6940ce81a30dae) (w 0x282c18c43f585a2 0x67417c8a990442 0xc8c36482d1117e 0x213c0bf88708443)) (q (w 0x6741918c971143 0xfd446786c9117e 0x27ce08388a093cb 0x2a645ac8a0b16cd) (w 0xb4445f819d13e6 0xcc435f49f38d92 0x77427185b50a4a 0xbe454c8357174a))) (q (q (w 0x1eac07a84d905ee 0x233c36482d113e6 0x197a198c9e507ea 0xf541f887ad0f8a) (w 0x16c43158b5d15f6 0x17d445a8bd11172 0x22a415588c50bfa 0x140d08bf91772)) (q (w 0x8ee11d81a5033e 0x16d65fc84fb1151 0xc94414823b115a 0xfd44f288950662) (w 0x142411d88288663 0x88444a84fb115a 0xfd446783310212 0x1cfc0c988b08477)))) (q (q (q (w 0x320c53a884f168e 0x182c3038319040e 0x67454c8b491416 0x1b246bf82d1117e) (w 0xcc408482210022 0x17f611d83f5119e 0x17f41928bf91051 0x88444a823b1152)) (q (w 0xfd446783310212 0x28240c9884e8443 0xc9411088cb05a2 0x2c8c61f423b9052) (w 0x1cec5b18b4d187a 0x1b8416888bf033a 0x8ee0cb823a8663 0x187445c8ca10d2d))) (q (q (w 0x22d445485ad0bea 0x67c0d08b0b17f2 0x141c41443f5834a 0x202c26283f50bfb) (w 0x233c5dc82970552 0x88446587430662 0x359c107823b1162 0x30f43268cb08663)) (q (w 0xfd445c88cf0ba2 0x231425f85f50e86 0x2fe414b82ab1152 0xcc419288291772) (w 0x69445f819d0342 0x8ec45882211196 0xb445048d7c8477 0x225419182211196))))) (q (q (q (q (w 0x3f45c343318476 0x40441443f58646 0x2282198c331097f 0x22541918331140e) (w 0x88611088cb0476 0x8ee09581290f55 0x35a44548093028d 0x22e436788ad0646)) (q (w 0x2e12198c1010d9a 0xcc43e2c23b01fa 0x1f12198c32305a2 0x2c323e2c32305a2) (w 0x2d12450c32305a2 0x67445081cb16b2 0xc8c19887c5117e 0x3b407e87aa9143))) (q (q (w 0x1f1418e81ff1142 0xcc619182d10662 0x21c43e2c1151add 0x1b3c46788ad1143) (w 0x2c8427149e58d92 0x28266bb882893e7 0xb443da43318662 0x62c4eb47b58646)) (q (w 0x434438856d135a 0x2c2c45088289617 0x22b436488cf062e 0x2c2e36688b90d9e) (w 0x1a5421385bd0e69 0x231440584c30176 0xaa403388a907ce 0x86c5fc85d30556)))) (q (q (q (w 0x6940cf81a11772 0xcc41108b21912a 0x86c03381469647 0xa0418a8b231052) (w 0x67c0d0828d0516 0xb4417c8331112a 0x213a18ac6cd1172 0x26944658a0702fe)) (q (w 0x2c2c1c588710ada 0x1b3c46788ad062a 0x15b450f43158d92 0x2c2e1c583ab119e) (w 0x22e40d08b5f1ad9 0x22d45858319040e 0x21c409688ad1ae6 0xc541688b4f021a))) (q (q (w 0x154c2774b239052 0x65c28088b0968f 0x2c8c6bd8b23115a 0x2c22280c331112a) (w 0x2d2c5904b09840e 0xc545dc82970442 0xbe419888951646 0x21c2590c28b05a2)) (q (w 0x22e2585c3191616 0xb4458582071642 0x140418a8b4f021a 0x3440308d74862b) (w 0x81c5a58b4f0bd2 0xc5411082d10d9a 0x2c2e60a88a88a03 0x102c30e88c51016)))))) (q (q (q (q (q (w 0x16c42e982ab0552 0xa0c5dc821b17a2 0x16940d2819f0342 0xc641028d749643) (w 0x140445c82211642 0xb445a58331112a 0x140618a8b4f01a2 0x140445a8d731411)) (q (w 0xc5425f89e5169e 0x12fe30e85ac862b 0x130c5848695116a 0x22a4462880b0cce) (w 0x2fe414b82ab0552 0x1b340d2819f1772 0x1edc3fb45019172 0x30041ed88b48f6f))) (q (q (w 0x130c34a84270c3a 0xf9c32688c51016 0xa5c15582a900ce 0x2ee410d85d30ba2) (w 0x27960d2819f0342 0x22541108bf91152 0xc5419288290662 0xc5419288290a02)) (q (w 0xc5619888950442 0x1c6c2ad85031161 0x193433188cf0dae 0x282626280be8a03) (w 0x86c0338101028d 0xcc444a819f0342 0x19345854b21864a 0x6940d085d11ad2)))) (q (q (q (w 0x1cfc0c588b09617 0x2c2c45c86630d26 0x35bc462880b119e 0x187414b82ab0552) (w 0x22d443888ad0b5a 0x2c840868d73025a 0x8840d2819f064a 0x22d619888951772)) (q (w 0x233a585c9d909dd 0x130c34a86631142 0xaac4f288c51172 0x22a45dc82970442) (w 0x20a403b880b17f2 0x67c0d0821b116a 0x1d1a590c331112a 0x133c28186bf14ea))) (q (q (w 0x2b544674747833a 0x1aa427686d70aa6 0x178c1f383fb0e8e 0x232c28086990bc2) (w 0x18e431a85a1049a 0x22e426186cd17a2 0x187415589e5118a 0x22fc0ce81a31642)) (q (w 0xc5411082d1034a 0x2fe44548bb9052e 0x22d441480771016 0x67c0d08d7f0436) (w 0x20a203bc331112a 0xcc444a88b50b6a 0xbe203bc077115a 0x48c438419d8d7a))))) (q (q (q (q (w 0x6860d181a10612 0x69633186c51555 0x227466b839510e1 0xd5c388407780ee) (w 0xc5622884108443 0x1934198c5530e65 0x1b5c2ad871a8987 0x16d60fe8c688a03)) (q (w 0x1b2e2f2847b0d95 0x10023a3ca3b0cbd 0x51a405c5e3090a 0x1eaa438c12b010a) (w 0x51c18e808b05b2 0x1eae366820110e2 0x138a45ac0771ad5 0x202c49848bf87b6))) (q (q (w 0x2b5608d881293cb 0x191a508c3571421 0xb9a590c46304de 0x1dc44c819f0346) (w 0x1c3c2a8884e9647 0x138a5b3c35706ca 0xd5c1714b858d6a 0x1dc5b38898970f)) (q (w 0x156c1d9871e96cf 0x2d9c36a86e1119e 0x68c17188b51196 0x2d9e03b8899033e) (w 0x20a45b385071161 0x8ec04e8d4a96cf 0x22a46b488b90f56 0x213c2a8850902ea)))) (q (q (q (w 0x36c45a88cb06ca 0x22c417183571646 0x67c03b88990bfa 0x227441483290346) (w 0x49c50f423b8342 0x34004818b0766 0x231439d88cf0ab6 0x22543b28d650eda)) (q (w 0xb8c1b2823b01ce 0x2d9c2fe88b11646 0x3400281a30342 0x226445a88cb033e) (w 0x26450800580ee 0x278a006c6cd1611 0x67c0d18543170e 0x1dc44c88b51196))) (q (q (w 0x146bc8009119e 0x18ec25c869a800b 0x1de22884168013 0x22b46bb84ff1051) (w 0x34944194005800a 0x6861e1859e833f 0x1f0a0d1c3c30f7d 0x118c686423b8786)) (q (w 0x69639d81a48b3f 0x22f22fec6c51715 0xcbc69c476d8d9e 0x16d62fb85b48f57) (w 0x2dda3dfc32910e1 0x1a0c5f347c38dc2 0x1106220864a9053 0x3542325c60d1775))))))))) (q (q (q (q (q (q (q (q (w 0x1aac5cb483384ae 0x21c61288c1c909f 0x334a23cc56908f1 0x1b1461448958d92) (w 0x22762fb8bf09133 0x25e04b80110131 0x26626684370995 0x132e2f286ad0bd1)) (q (w 0x2ff2266c2d50f55 0x125423c45e58896 0x17a60dc89ec88f3 0x116e22d845f02e1) (w 0x1c4c60686b51955 0x41c1c185510e1e 0x1eae0108c6a88bf 0x88c21086990cda))) (q (q (w 0x77432383e5044a 0xbdc126803f08ba 0x1b8c0d3826909c6 0x186c35a86b70dca) (w 0xe0c4ff8c0d0e26 0x20da01fc551020e 0x191a111caf9148e 0x2c840ba422588c6)) (q (w 0x292230dc7130843 0x9d419d80c50f46 0xc2410c82e705c6 0x140f482c51486) (w 0x86412982e284eb 0x94e0f482c504ea 0xb14129802705cd 0x7a410d82ff11fe)))) (q (q (q (w 0x183c129c1b90b3a 0x8ec35442759766 0x22a60e182e69143 0x3382456c73d1489) (w 0xcac36948b18e7e 0x4c0ab46d38d86 0x5ce39a81dd02e6 0x14fe371853f13fd)) (q (w 0x13c245ac1e916bd 0xfb445cc4d30222 0x23161f685ce917b 0x133c5c848cb8b3a) (w 0x291e2768411119f 0x31f2524c11b0281 0x25dc6134af9850e 0x2c8636486be9613))) (q (q (w 0xe043894b238dc2 0x151c5844b678c7a 0x355c5b745378a6e 0x15cc522866b04da) (w 0x278c385863b1612 0x22dc4bb8c3b0a6e 0x11c0f845378dc2 0x25de08884ee8a8f)) (q (w 0x2dde04281ff0461 0x2e1e3cc87d90ae1 0x1a8c1e786210b55 0x27dc20c84e29717) (w 0x47c16683088833 0x2e9613d8660972f 0x10425dcc2510391 0xf942714bbb87da))))) (q (q (q (q (w 0x15842ae896097a3 0x22042ad88928ac3 0xe9450f45618ac2 0x216a1d2c1230ada) (w 0x29745894be78252 0x6444264bf18c3e 0x62440341919012 0x2bda0c0c1910302)) (q (w 0x62636285eb0c2e 0x1a2a0c8c54b0e21 0x333a30bc27304f6 0x9543254af78d3e) (w 0x34fa5fcc6850d16 0x188c4f84bfd85a2 0x142d885ad08a2 0x1b742b1871a982b))) (q (q (w 0x4542b68b0a983b 0x30a64de871c984f 0x27c23ddc7bb07ed 0x30f600285630ad2) (w 0x30fe25d84b5002d 0x2a0a35cc6b909c5 0x144da4a83800a 0x24660028918936b)) (q (w 0x1d325d3c005174d 0x14007474d800a 0x1d460028750801f 0x1d4a3aec0050eb9) (w 0x143ac4753800a 0x1e6e002879a8eb3 0x1e5a3cec0050f39 0x143ab4797800a)))) (q (q (q (w 0x1e4e00287928eaf 0x2e0211fc005047d 0x1462c4b81800a 0x27c600289f098b3) (w 0xdda625c0051895 0x145f64377800a 0x3ae00280ea97db 0x323a08bc005022d)) (q (w 0x1465e4c69800a 0x323e0028cd098d7 0x2402495c0051255 0x146ad4901800a) (w 0x211c27f895c800b 0x13f42858838992f 0x1e3c0f94ca1992e 0x1e843e94cbd8eb2))) (q (q (w 0x33463ac879a999f 0x334e3ac878f03e1 0x1fda66bc0c50f46 0x26c418e4ce18ea6) (w 0x8042f985e29a1b 0x1d643c34d258b42 0x7c269fc1c71a73 0x1c826a8c7970f1a)) (q (w 0x128c3454d5b8ad2 0x359e2ad87209acb 0x8400b801d10b5 0x1d7421a4d6992d2) (w 0x124c1f484109ad7 0x35ce2bb8d4c9adb 0xb9a6bac9c5104d 0xdc1164d778372)))))) (q (q (q (q (q (w 0x1adc38540378466 0x9bc13681749af3 0x2a2e0d48a8a84df 0xc945a74d7b8996) (w 0x1e543e785329afb 0xb940168d3e9aff 0x11ac3424d3f85c6 0x13b26c0c6550e36)) (q (w 0x361e2b48d8587d2 0xe1a3b7c7510edd 0xb8a6c4c2410492 0xc8c5444d8b837e) (w 0x15642aa87c09b1b 0x364613b865c9b1f 0xc5c5bc81f914dd 0x3f41928b4894df))) (q (q (w 0x365650587369b27 0x26ca69bc6cd1a6d 0x46c1834d978dae 0x4542774d99858a) (w 0x6e410f4d9b8ada 0x34926cfc07d1b3b 0x15c2004da18d9a 0x36962f685e29b47)) (q (w 0x26d26d3c07d1491 0x159e38e89a50ace 0x29f26d4c62713e1 0x36b608d8dab83d2) (w 0x333618c8ccd0635 0x2c4a6d7c7190615 0x1cba6d8c6d706ae 0xf9c2654db38d8a)))) (q (q (q (w 0x1eee3ae87ba9b6b 0x36de19083e7154d 0x1d3a6dcc6cd0bd6 0x16fa6ddc3090d4e) (w 0x1aa2693c5c11a4e 0xf8c2e24dbd89a6 0x370608f84ee9b7f 0x10026e1c1831115)) (q (w 0x62c4454dc58a06 0x156c08d89be9117 0xb441928b0c9b8f 0x46c5e0874e9b93) (w 0x37361c989f09b97 0xc2a6e7c2d10631 0x96c2d64dd189d6 0xd9c1dc4dd384ae))) (q (q (w 0xb1c1648ba69bab 0x210e28388429baf 0x2fd60f48bf51459 0x87a6ecc36b13e1) (w 0xfb465f4ddb836e 0xfcc0928b1c997f 0x37760f48cbe963b 0x222c4b48dc31085)) (q (w 0x222e03e821e9087 0xee24b4cba70431 0x37445524dc3873a 0x37460f4839717ea) (w 0x27c26efc79d0ff9 0x6e46004de18ca6 0x379636b86f89bc7 0x1e3a553c3ed154d))))) (q (q (q (q (w 0x26d26f3cd450eb2 0x6bc1744de98a4e 0x37b61f68bc89bd7 0x37be4d086a31189) (w 0x16c26f8c6a71341 0x27c26f9c1bb07a6 0xee26fac6230c42 0x1e420a4df78556)) (q (w 0x37e61c58d9880f3 0xb926fdc03d03b5 0x149c2c54dfd86ae 0x33062ad8cc09bff) (w 0xb8a700c0e31151 0xb2c1824e03858e 0x157c32c871a9c0b 0x1d743d983d69c0f))) (q (q (w 0x382e2b18d6a9c13 0xfb4268856309d9 0x383e3ab87e69c1b 0x38460da82a1043d) (w 0x2d723e4c7c90959 0x30da709c1eb07e6 0x2bdc2764e158722 0x19f45b64af788d2)) (q (w 0x27c41b08d7e9c2f 0x1e5c0f3875286c3 0x1b6428786f69c33 0x44408c875c9c37) (w 0x1b6c1af86f89c3b 0x388622686329c3f 0xc7a711c6570f2d 0xa9c1dc4e258646)))) (q (q (q (w 0x1d2c3974e2786d6 0x38ae1f787529c53 0x27c2716c3cf0821 0x11c6dd4e2f853e) (w 0x1e2a718c11b0092 0x112c3424e338f26 0x104271ac6250dee 0x7ca71bc46b08de)) (q (w 0xe443cd4e339c66 0x2d444d94e398736 0x5846bf4b5183c2 0x38f60f0830a9c77) (w 0x2bc471fc69d0ba1 0x35c40c44e418c9e 0x48c4e089289ae3 0x1d4a722c55d1c87))) (q (q (w 0xe343cb4e47824a 0x1d343b280e69c93 0x2c760f78b1c9c97 0x393613c827d0ba1) (w 0xee4521821105c5 0x39460ef822e9c9f 0x1a603481190281 0xfdc024804f0439)) (q (w 0x11d4235868a9ca7 0x395e0af83b89cab 0x13c272cc1250eb9 0x396e70e875d07e6) (w 0x397621a85631825 0x15a42768471161d 0x398631686f89cbf 0x86c10f827303ed))))))) (q (q (q (q (q (q (w 0x3996027821a9cc7 0x1be2733c6d50e35 0x1a144c54e698db6 0xe0c370886e9cd7) (w 0x2aa2736c9ef196a 0x2ee410e4e6f83d2 0x17341854bb98436 0xabc3464e719852)) (q (w 0x1b3436489889ce7 0x1d641674e75863a 0xd8c0df82e8859f 0x39e61048db89cef) (w 0x33f2730c36b1cc1 0x212c41288490e7a 0x353267ec82f1076 0xc945034e7b8ae6))) (q (q (w 0xc9450b4a0781f2 0x39f61ae8e68942f 0x27c273fc2ab176d 0x1e5a740c3f103ca) (w 0x2d4c50d4e839a76 0x8242f34b539c82 0x1b54618831a9d0b 0x9c6124e878d56)) (q (w 0x9c016821e984b 0x215c39e8a1c9d13 0x285a50ec6e1120e 0x18443544e8b85a2) (w 0x17d46794e8d8c26 0x3a4661a89749d1f 0xba2749c78b1cc5 0xe8274ac1b106c6)))) (q (q (q (w 0x1b7421a43a18dbe 0x3a6612a821e9d2f 0x2054174825b0c61 0x195c39046318372) (w 0xb140d889ae9d37 0xcec38f49af8372 0x9ec3444e9d8dbe 0x337a344c29b043a)) (q (w 0x337e2f686630b42 0xfb40d0c7bd0341 0x1b241904e9f87d2 0xa9414d87969d43) (w 0x18ce22986329d47 0x25a61b1835912d1 0x1e5a701c35f1c05 0x1712752c38f0732))) (q (q (w 0x102c10f4ea78e12 0x1b245058ba88817 0x1c2c463890f0c86 0x3aa642186e1196a) (w 0x3aae39e873b12d5 0x27bc1ab8deb16e5 0x1247324deb8c6a 0x12c022821a9ccb)) (q (w 0x34f2732ce6509e2 0x6a418c4d3d8072 0x8841724ead8356 0x6c41b782e88443) (w 0x3abe08f84f086df 0xc1c0f487171141 0x198c6d948a18612 0x16843318da49d63))))) (q (q (q (q (w 0x1b42094da58d8a 0x4ac42d4eb387de 0x3ade35985be9d6b 0x3ae64838743121d) (w 0x3aee36286711159 0x18d475ec5ed0b7d 0x47c5de4ebf8b42 0x3b0632181da977b)) (q (w 0x93275ec5a11d79 0x210c543424d9086 0x299e4218a66950f 0x292a548c8431521) (w 0x210c5024a4b9086 0x282e4218a0a940b 0x2d8a526c8431499 0x210c5ac4b639086))) (q (q (w 0x2de64218b7896b3 0x7200bc843002d 0x210c010401d9086 0x263e421898e8043) (w 0x31b2633c84318cd 0x210c6414c6d9086 0x225642188949907 0x32c26abc8431aad)) (q (w 0x210c44e4cb19086 0x316e4218c5a913b 0x1eaa61fc843187d 0x210c6ca47ab9086) (w 0x35ee4218d7a9b2b 0x29ba545c8431515 0x9640e448439086 0x3b0e0948eb494df)))) (q (q (q (w 0x3b160cf80c50edd 0x23444638da51175 0x228a763c1a9116e 0xc9417b4ec9802e) (w 0x282a765c90705a2 0xc0c10c4ecd83ae 0x3b461c9879a9d9f 0x2c065d08b010df9)) (q (w 0x191a769c681082d 0x9be388846304de 0x200276ac1751882 0x1fa276bc0170042) (w 0x9bc0ba4ed98042 0xe0c3708ed484df 0x8400e88029dab 0x187c5804edb802e))) (q (q (w 0x3b761628d609603 0x3b26010801d1d91 0x1f8276fc0450829 0x3512770c0170042) (w 0x2740204ee38f46 0x3b961b386fc8083 0x3442773c6a105c5 0x7476c4d118be6)) (q (w 0x9441dc4ed9802e 0x1e6a774c2e31a7e 0x1bea775c35906c6 0xfbc2784eed9dce) (w 0x6ac0d382f89ddf 0x60c4e2882e9de3 0x2843234ef3872a 0x3bd60ba8711013e)))))) (q (q (q (q (q (w 0x3bba77bc64d0e65 0x7446884eef824a 0x73c7618b589df3 0x327277dc8b30396) (w 0x2ba418e4c9d9416 0x2a4423b4efd8352 0x201223bc3ab1416 0x7fc50b4eff830e)) (q (w 0x1cf453389d0942f 0x27ee09589fa93a3 0x3c0615a82bb0499 0x3512781c1d11b19) (w 0x74477a4d458b3a 0xe0c17b82fd0d6e 0x35163c58d449deb 0x2ea455584890af9))) (q (q (w 0x210e50588429e0b 0x5c010801d0045 0x3c2613287129e0f 0x209407881031069) (w 0x285e1688a169e17 0x2d6477d838105e9 0xbd619788b305a2 0x265e39e873f132d)) (q (w 0xfd417c80d11d69 0xcbc1688efb05ea 0xfd61b18d8a85eb 0x1b844b58eab1969) (w 0x3ad616c8d369b17 0x17dc33182bb0d25 0x3b8600e8ee09df7 0x34da76bc01d1dad)))) (q (q (q (w 0x1aec4984f0d85a2 0x3c462fd8f0f9a6e 0x27aa789c27903e5 0x3bd40e580a70d6e) (w 0x268c17e817505ee 0x27ae7808232814f 0xbea77ac6cd1af9 0x195c38e4f159522)) (q (w 0x351c5818d249e2f 0xb5c4f54d258d9a 0x8047888d37083e 0x964171441f8c06) (w 0x1c7433f83b893d7 0xd9c37c8ad11c72 0x36441dc4f118dae 0x12cc2cc4d918e3a))) (q (q (w 0x221a78dc7431e33 0x2f841dc4f1d9a8e 0x3c8632b86869e3f 0x3c8e0d58d371175) (w 0x3ada787c5f71e1d 0x3ade65a85ff0c6a 0x179a792c44b0821 0x2c0c2f1480b9016)) (q (w 0x3ca65be84ec9e4f 0x2e8a795c1190eb1 0x2d62796c027005e 0x368c11949219242) (w 0x93415d841f1e5f 0x24c41488b03090a 0x1aec18b85f91362 0x1b0e361831d05ae))))) (q (q (q (q (w 0x178a798c1cd1541 0x7ec1194f338cce 0x1d0c65a4f35856a 0x18d42ff85c09e6f) (w 0x3cee321824c9e73 0x15fa79ecaa10499 0x2cbc79e457f8876 0x8d41408a4d14da)) (q (w 0x2a4417e4a6d8462 0xdec5bf40f981f2 0x2cbe17c86b105fa 0x283e0e88a0f14d9) (w 0x36a2536c2710499 0x15240104b7f8c4a 0x1a7460a4da98a72 0x1a3423686869e7b))) (q (q (w 0x22c04283ca9e7f 0x13342ff8a0f1e72 0x1b144564f4183a2 0x15dc48e48ad8cde) (w 0x168479c4f438ae6 0x124403c88109e8b 0x3cba03cc5991162 0xb5c4d884851e02)) (q (w 0x3c3e1008d371e1e 0x1fe278fc39b1e3d 0xa7c7904f2f810a 0x2eae5d585e29e43) (w 0x10027a3c64d0995 0x2dac1174f498cde 0xfbc6b54b6b839a 0x15c43a987da9e97)))) (q (q (q (w 0x12ae0cc84aa8fb7 0x34dc18b87251361 0x2bfc1e347258402 0x1c962fc87249e9b) (w 0x5d26e6c38d1b99 0x383c317459f8b3e 0x3d3e0c288929c1f 0x368a67dccfb1d49)) (q (w 0xc727a8c6990966 0x7bc6684f538252 0x3d56581893083df 0x24727a3c3e71e8d) (w 0x1e0248ec7110c82 0x71a3bbc14b0eee 0x3d5e17282e706c6 0x3b427acc7591c71))) (q (q (w 0x152c4e84ed1871a 0x3cdc3598f3893a3 0x3d761ce8a1a9eb7 0x1eaa7afc66f1b41) (w 0x3adc37184b30972 0x1eae79b8f5b1272 0x16d62da8a6718cd 0x2bba49cc3b70d19)) (q (w 0x3542633c11907e6 0x299c3874f5b854e 0x69c79c88c69ec3 0x26be0db89ae9e73) (w 0x2d4a7b1c03902d5 0x16b25a9c4ef021a 0x12245d44f658372 0x3a8a7b3c6e10e5e)))))))) (q (q (q (q (q (q (q (w 0x3da6731821f0f1a 0x20521b7c36f1231 0x109a508c2e91422 0x1cd454944b18962) (w 0x3dae33284ca9527 0x3cf27b6c26503b5 0x1c8438f86570caa 0x3b042e14f3d8742)) (q (w 0x7642e14ec18b7e 0x19c42f143dd87ba 0x3d160e88f449edf 0x179a7b8c2870019) (w 0x1a745784f279e4e 0x5c00e87e49ee7 0x46c5564f758042 0xfe61fc8f6a955b))) (q (q (w 0x3dba77dc63d1df5 0x3dae362824d1516 0x9321ecc3d914c5 0x313c3898a638c7a) (w 0x3dbe38786b30dca 0x34327bbc20714cd 0x19946724d0d8d9a 0x1a4e140869299cb)) (q (w 0xe147bcc66b1961 0xa343494f7b94ce 0x3df60c688608d27 0x3d1a7bfc8a7111d) (w 0x17b46634f4783c2 0x32c43388a66998f 0x399e733870e9f03 0xb027c1c6711961)))) (q (q (q (w 0x3e1606080b9050a 0x349a79dc6e51e75 0x24627c3c70b0d66 0x26bc1714f898736) (w 0x3e36226864a9f17 0x2c127c7c04d1d89 0x3cec3894f9188b2 0xe1a79dca670e1e)) (q (w 0x3d9c73d4f93868a 0x3d9e45388d49cf7 0x2a827c8cf910e15 0x1712550c6431e12) (w 0x12742084f0984ca 0x3e5e2a58f3a9f2b 0x3a927ccc6710019 0x34ee1ca83991a76))) (q (q (w 0xb8a6f0c6511bc1 0xb844b44f9b8362 0x3de07b8a9a92d3 0x364a54dc06d0439) (w 0xca44fd4d9385a2 0x3c361918f0c93f7 0x2dda1fcc5f507f1 0x1cf461d4b778652)) (q (w 0x263a180089877 0x313a79cc1ad1e71 0x17d46724c4f8d9a 0x36563648d9499cb) (w 0x1eea3b7c19f0edd 0x6ac77e47bb877e 0x1c9619587249dfb 0x3dea7a0c32f1e81))))) (q (q (q (q (w 0x1cec29b4f7b8e76 0x3a7e1e18e9e8a6f 0x2dfa23bc32308ed 0x18346fa4b7f8c1a) (w 0x37863078de09beb 0x29a743c6b71d0d 0x17dc78740a78706 0xefe1df8e809e1f)) (q (w 0x2a0a57bc46b15ed 0x17dc2da4a83981e 0x30565f98c148b6b 0x191a4b4ce8912d1) (w 0xf9421284231e6a 0x31c4169824d08ba 0x336c008826903ba 0x1c4435e84e30b7a))) (q (q (w 0xbf42a882f70d6e 0xfa211c383020e 0x184474f403f88be 0x127403a8d6a884b) (w 0x31c67c6868a88bf 0x298a66dcd390389 0x299c38787130dca 0x34e62b68f5c94c7)) (q (w 0x3a0635586b70641 0x3a7e32a864f0f75 0x3cd6691849d1879 0x104a3dbc7b70cb9) (w 0x293222fc41108be 0x3d764f189d31f06 0xb9a6efcddf0cc1 0x7443e4f9d836e)))) (q (q (q (w 0x2bf27cfc0170042 0x2a644904afd86f6 0x232419282d11b26 0x1b9413481729243) (w 0x5ce29f8713181a 0x14fe6ab82830d31 0x27fa28fc51f02d9 0x5ce1c1854b02e6)) (q (w 0x10840ba8a930321 0x5cc3a183830a96 0xa9c14f879c82e7 0x2a947a387208323) (w 0xe5c4ffc55b146a 0x30363558f329527 0x35062d08d41198d 0x1cec0d28efb1415))) (q (q (w 0x3bec0d685fc9df7 0x210e19488428bfb 0x1934190838b0e41 0x4342f384cb0d76) (w 0x1b3451a84ef07ce 0x1343b74efb8ab6 0x156c5498a3509de 0x18d42a5889c9e67)) (q (w 0x152e3a1867b1e72 0x22765268bc30499 0x2cca5e1c18d10dd 0x6a40d688d10cc6) (w 0x35ce2b98d729667 0x7401080170795 0x3e8e359870e9f43 0x1cf45a68efd1aad)))))) (q (q (q (q (q (w 0xb5c7b54b4d8dc2 0x8045058c990d76 0x3e9e1488d249f4b 0x3ea611c83591a7d) (w 0x223a4c6c5731319 0x14144474fab8306 0x65c0c188831f5b 0x28460dc8a109f5f)) (q (w 0x24027d8c18310e9 0x3ece73b82e90386 0x3a0a7dac11909dd 0xecc54a87210cae) (w 0x3ede174835906c6 0x7da7dcc18310ed 0x1b47db4fbb808e 0x6e42ad821f0372))) (q (q (w 0xf9c62b4fb78556 0x65c2828adc98af 0x18d46a08d2a9f7b 0x2b2441d4fbf8bda) (w 0x3ebc4238fc18a0a 0x3b0401e8b5a9f5f 0x15442f883db1462 0x18ec222403d8b42)) (q (w 0x1b342fa8f6f19ca 0x1c3c37187131f46 0x1b8457289c69d83 0x6ac0d4831c95cb) (w 0x23ec40a89789f87 0x3da416382e69f8b 0x13cc74f8b0a9f8f 0x2e3c4124fc98ab6)))) (q (q (q (w 0x3f2e103824c971f 0x3f363a1873b12e1 0x3f3e2a189e31125 0x81c5a68f3b10dd) (w 0x6e473a831b110a 0xd5c17282e90586 0x172444185431f9e 0x3f127e7c6cd1f86)) (q (w 0x18f4321849114c2 0xc742a98a870b32 0x187435a86b71d0e 0x1b3458f8fa30e1e) (w 0x21644804e878a86 0xee4533860f0532 0xc741c582070e3a 0xb0c35081b70636))) (q (q (w 0x3a1c1ab82e505d2 0x3a540c68fcf1106 0x1b4419c86cd1f86 0xb5c53681f69203) (w 0xc5c18e878b15e6 0x8740db81e10ea2 0x21ec44682ab043e 0xe6c78b4a6d9f86)) (q (w 0x1cf43a18a6c9f8b 0x1b4419c85c91106 0x6dc7314a6d8d9a 0x139453689009cc7) (w 0x44408a80691502 0x21dc7d7810d027a 0x4140ba4901822a 0x11bc3dd4105813a))))) (q (q (q (q (w 0x1a9c16489c109e2 0x29b6281885c8f77 0x220c7e7c50310fd 0x1f45408fd18306) (w 0x24067d889010282 0x235403e85031205 0x3f560db87589fa7 0x3f1c48c8fd79dd6)) (q (w 0x3efc7cb890f04e2 0x23fc2e48a111212 0x3a542a1890d113e 0x20ca7ecc8d511da) (w 0xee47908617089a 0x1fc43c58e3903ee 0x6dc70e87510eb2 0xaac7e38915043a))) (q (q (w 0x4447ec8eb90e7a 0x63442b8fd30282 0x243448380691d2a 0x240447f88d511da) (w 0x28c2419c5c91502 0x1712480c5a10be2 0x212a75cc64107be 0x150c41689e31d0e)) (q (w 0xeba743c6d10672 0xc745a68345040e 0xd5c17282c30636 0x1b3441784e51d0e) (w 0x2a0441d85431062 0x3ebc36883391066 0x195c7eb431b821a 0xee4350872105ce)))) (q (q (q (w 0x4740bb8acf0ada 0x211441382ab0242 0xc6c39e87431096 0x20bc420882d033e) (w 0xc6e4198a811076 0x1b545a6cacf104d 0xee40bd88269d0f 0x3efc42282ab1382)) (q (w 0xb9417481b9107a 0x20bc540883b0a86 0x3ebe18d8833105a 0x212c7e3cd6f104d) (w 0xc6c7d7835713c6 0x20cc540883b0a86 0x1c9479186c28637 0xcae10085c90656))) (q (q (w 0x8b401b826903bd 0x8fe11f87a6806f 0x8ba361c53b18c1 0xa0c126472594b2) (w 0x20ce0cb8adc8f4f 0x241a630c29f1f65 0x1b344f24f23832e 0x127434249e58402)) (q (w 0x3f4e63e85e29f5f 0x3f5e29d854d1e0d 0xfe676083f90aa2 0x3dbc7d1801b13c9) (w 0x3f660cb88829d83 0x1b847edcc390e1d 0x16840e98ab29fbb 0x132c4d88db69fbf))))))) (q (q (q (q (q (q (w 0x26ac38d838b0c9a 0x1b342ad8efb0d3e 0x150c1fc8ec09b6f 0xa4458182010d9a) (w 0x3e8c74085e31262 0x150c10086cd0e1e 0x6bc242872487f3 0x1aec4d882e71262)) (q (w 0x1662392c2010586 0x13cc4f285530836 0x43449883e700c2 0x150c27283f91f46) (w 0x132c3478af887f3 0x154c1f3822f0b32 0x5044e084f100ce 0x3684442441b8d4e))) (q (q (w 0xee45f082911f66 0x21ec4448893075e 0x464190838b068a 0x1a840d7841b021a) (w 0xd5c17282e90586 0x6342a1818307f2 0x30f21fcc6cd0402 0x3c5c2d885ad08a2)) (q (w 0x1a8435282dd1546 0x356c60e8bb085bb 0x1d4c3cb86571e42 0xd6416e88a91c3a) (w 0x106e08c81111cee 0x46420d8c610771 0x3043598fd28837 0x8bc13482670e22)))) (q (q (q (w 0x9a615c82010d9a 0xf1a347cf550bc5 0x24c459489e5011a 0x6ac35d82d90e4a) (w 0x91c347408d8d9a 0xb6610086cd035a 0x5c2347cfa71b41 0x316c1a6864708c6)) (q (w 0x77c1178283075e 0x322a082caf3020a 0xd5c53382e90506 0x106c0a08067020a) (w 0xb641c5868f110a 0x634426888910f6 0x60c44688930402 0x4cc02c80b8820b))) (q (q (w 0x191c06a816708b2 0x316c37283550842 0xc8416c8269049a 0x39420b3c6cd0402) (w 0x59c12081df8566 0x1b34100832115ea 0x12140308dc482cf 0x299a134cd471b42)) (q (w 0x9a40b3838503be 0x43457a814100ce 0x213440481050642 0xfe43a1808d05b2) (w 0x150c0c184e5032a 0x2363668201031a 0x2134439826d1f01 0x278c370873d0e16))))) (q (q (q (q (w 0x60c0c68543011a 0xb1c16e408d9f72 0x3e0a082c2e905ce 0x150c39e89d115ca) (w 0x20cc046831a82cf 0x60c5408882811b 0x9a67758fb283bf 0x9a414f865704fd)) (q (w 0x1e3c3b181f50156 0x2942055c7590ea6 0xf9c20683b7109e 0x134c16484f105ca) (w 0x7d623c85c90156 0xe6c13fc3b31f65 0x7d41648dfc8507 0x504014806b0156))) (q (q (w 0x60c2e4841b020a 0x2ae23c8e77032a 0xa0a082c3b305c9 0xc84086814100d6) (w 0x2ac1c581050586 0x221442681671126 0x2224439888d10fe 0x83c0c6854310f6)) (q (w 0x17ec2fb82010d9a 0x2ae18d85f30306 0x7d61ad83690f35 0x77c0c180ab10ed) (w 0x1b7428b408d811a 0x3eba055c56309a2 0x77e60e84350c42 0x70c45483d313f9)))) (q (q (q (w 0x13445c587c085b3 0xf9216ec4ef1702 0x60c43c43af88ae 0x106e2a587aa87f3) (w 0x2092046c08d07f1 0x209c0b3842182fe 0x145e41588311096 0x145a392c503106d)) (q (w 0x63c40247639f8e 0x2343b147ab99c6 0x20f416c87588ec7 0x195c1728da11dd6) (w 0x5e43908aa30c9a 0x209c090811d02ee 0x1c944228841033e 0x234417831b1062))) (q (q (w 0xb943508b4c9153 0x1d0c2fb8f6f06ae 0x20c4366882b1152 0x2342a1882f0636) (w 0x282c16b83209153 0x59c572838713fb 0x22a4425873d13c6 0x20ac2a18763021a)) (q (w 0xc6c41882010d9a 0xedc528431b811a 0xb1c172476386ae 0x294651c883a9153) (w 0x3262046c08d0636 0x19341c585eb0d76 0x13cc58589ab07ce 0x15b418dc6cd09de)))))) (q (q (q (q (q (w 0x193458a84ec95f3 0x372a5a6c7211356 0x46c614864d1b6a 0x1e4a5d8c11b1c7a) (w 0x32f43c584d31d1a 0x38c412b833b03e6 0x292451382790052 0xb144f68d990612)) (q (w 0xa608d82ff11fe 0x29ec4098f471615 0x27b461680289027 0x29247dc811b058a) (w 0x204a53dc08d0b92 0x3662409c55b0236 0x24a44414c2d872a 0x3186494882698b7))) (q (q (w 0xd8c5134c8b858a 0x20bc645808c9b6b 0x26ac4ff408d94f6 0x13c27949ff8ab6) (w 0x2e3a53dc1250612 0x29c25c7c35706ca 0x1d4a6e2cd191952 0x15447b04dfd80ea)) (q (w 0xee409f8ed29c63 0x2c7c30e85b305c2 0xf9c2094e3d879a 0x215c100884f027e) (w 0x132461f83e49ca3 0x213c264c45708f6 0x39441c28a8b0b32 0x138c38e83cd1c7a)))) (q (q (q (w 0x1ad436a86e50dc6 0x16942a180e101b6 0x11642cc4c3f880e 0x30fc71ec70b160a) (w 0x77a61fc5a50a86 0x223c1de8c350f3a 0x15b435a84e3079a 0x30f2728c5690a86)) (q (w 0x2c14223888910f6 0xe6c38c83911ca2 0x15b42a980db187e 0xfd444685a50a86) (w 0x298c42b4c3f8ada 0x39460d4820103fa 0x31b400d8f010011 0x179c27186650802))) (q (q (w 0x1ad437286e30bc6 0x17dc2a186ab0d66 0x8bc3338f508013 0x1b342da8f01049a) (w 0x21341be887910e6 0xd5c13682e3035e 0x3944004870f0e16 0x36c2728c3f0bee)) (q (w 0x16942a1856d01c2 0x1ad44f94c3f880e 0x17aa4f9c54301b6 0x13245458c6d08fe) (w 0x186c2cc838508ae 0x154c4f98e3c88af 0x1c2a264c5a50a86 0x13247288009097e))))) (q (q (q (q (w 0x139461f86a505be 0x16942a180e101b6 0x115c27144c9880e 0xdf435986b50dc6) (w 0x150c2cc861b1f22 0x15b42648fce88af 0x27ce00e84008993 0x2a2c1ef85e708f6)) (q (w 0x1ad437286e309c6 0x30fe2f985a10d56 0x349642b8d891a49 0x1b2c19a80570465) (w 0x193414b8da10996 0x2a2c44686850d1a 0x1c2c30e8d2506fa 0x16642488c3f0e1e))) (q (q (w 0x168455084070e2a 0x27ca19ac5f30a86 0xf7c2f385e3090a 0x1b9437184e31516) (w 0x17cc2d086ab0d6a 0xcd619a88848d97 0x139419a841b1109 0x154c04680e101b6)) (q (w 0x13247e785430ada 0x15b4441856d011a 0x1b546328db8866b 0x213220dc6b30d6e) (w 0x1aac22b44c98f8a 0x1aae2a18e3d0a06 0x106e36a8c310835 0x10dc2bf49f390f2)))) (q (q (q (w 0xdf454589f3160a 0x1394355861b070a 0x1f1406d85430e2a 0x3842d284c90aff) (w 0x3842bf88628d57 0xf9c32689da8aff 0x21e44edcd471b42 0x1f1404686ab0afe)) (q (w 0x2628180088aff 0xf9c34c8491148d 0x299c2da8f010cce 0x17dc43c88730d9a) (w 0x24387887f06fa 0x35ea2dac54309ca 0x309c279864d07ce 0xe141be85b5022a))) (q (q (w 0x17dc2a180090e1e 0x13242a584e50a06 0x36c2a1857f1ca2 0x220a004c08d01c2) (w 0xcd4004854b8f8a 0x21d4629887e8013 0x138c1e685990922 0x1a1a19ac5430d6a)) (q (w 0x223415583b90e32 0x1c2c1ab861d10ea 0x150c06d83350e1e 0xcd6281856d0aa6) (w 0x87a2bfc1b91249 0x20240dc82230552 0x140c7df8875110a 0x15b419a854319c6)))))))))) (q (q (q (q (q (q (w 0xc6a19ac08d0aa6 0x2b6c0f085b58272 0x21a41558a6d0ccf 0x1aae070885710a6) (w 0x221443f82ab1b3d 0x1f142818875111a 0x7401083c4924b 0x27ce1f183df088a)) (q (w 0x21cc7cb82070b69 0x1aac49287c510f2 0x841e484e28b6b 0x111400e801718da) (w 0x312c795831a8d57 0x304c531821f040e 0x21cc43d81b900fa 0x21d4442887f10f2))) (q (q (w 0x3efc04680dd01c6 0x298a492cc0f0a86 0x140c4924aa1840e 0xcd42da84c90f8a) (w 0x152c04680e10672 0x8046db40098012 0x260cb8008866b 0x223a2dac2071e75)) (q (w 0x6a455049258f8a 0xcd62fb83349543 0xf341f386b91261 0x1ae2498c417082a) (w 0x27942098c27879a 0x10d43ae804307de 0x30c62728931093a 0x105c20a83cf1e95)))) (q (q (q (w 0x233e4678412987f 0x10d43ae83ef09e2 0x1322632cc3f093a 0x4ec67644c981c2) (w 0x11c46194c6d99ea 0x30ce2798b0b1702 0xf941f78b1b09c5 0x10d404e80a10eba)) (q (w 0x8a4113849d0182 0x30c42cb8c3f1012 0x36c442813f032a 0x21ec09c80dd01c6) (w 0x30c2113c87f1112 0x21fc11385f3027e 0x222406e80e301b6 0x4fc632422790f6))) (q (q (w 0x37407180db110a 0x8a6444887b0272 0x1a3c4f28061062d 0x8a42d085f31a8e) (w 0x2234281887f044e 0x13942b1856d0ad2 0x132410085430e2a 0x276c16e8884844f)) (q (w 0x223443f813908f2 0x341c60780e30f8a 0x21e2113c2270a06 0x1c543a482270f8a) (w 0x223a113c08d0012 0x1c6479a42298ada 0x6c41dc839b0722 0xaac09f821f05c2))))) (q (q (q (q (w 0x2234444887b10fe 0x199a264c56d10ea 0x21d4446887f0556 0x1d2428184c90f8a) (w 0x132619c808d0e2a 0x1c6461e84510d0d 0x1d644818b811d66 0xe4471c85030f2e)) (q (w 0xb840d883b90736 0x4e4155813f043e 0x23fc486890f11aa 0x23406e80e30992) (w 0x89c00487150e92 0x89c3a1854a844f 0x3a4a004c1970012 0x1eb41eb42278ea2))) (q (q (w 0x199e22484128993 0x2600487c510ed 0x2c2c277827d1355 0x2a8420d490d9866) (w 0x16ba4edc5510e1e 0x23d46fa802f005a 0x17cc35282cb197a 0xc2c5de8f170ac6)) (q (w 0x2ec423c83ef060e 0x23fc2e48dcb137e 0x46c1cb89bd05fe 0xe5c4ff45af841e) (w 0x2a8428188f29543 0x16be2d788f10bf6 0x2ef474481e701d5 0x234c1558e570616)))) (q (q (q (w 0x23fc08d88fb0b5e 0x2ec2075c39705fe 0x17ee1cb85af8bee 0x1f43fa8e110f25) (w 0x78c47888f50cba 0x15a42fa85ed0596 0x2ec4183830b1852 0x19ec2fd88d3137e)) (q (w 0x346c47c839701d6 0x2408d808d0b92 0x6e40d880048013 0x17ee6b7888281d7) (w 0xcac36948f98a0a 0x4e4046432b8bf2 0x260cb800911f2 0x1d522fcc3a51105))) (q (q (w 0xf3461a46d3879a 0x2e2c1f484e30f82 0x13cc5c084cf09a2 0x115c67a855309de) (w 0x13942f988850a1a 0x3a4222bc551080e 0xf9c2048c311a8e 0x154c27784f309a2)) (q (w 0x24c4248849519d6 0x220c2a8840719ea 0x224a204c6cd08ae 0x102620488830e7a) (w 0x139477e81671125 0xce442688830d9a 0x4fc0c1884d0812 0x38c070800901b6)))))) (q (q (q (q (w 0x10261fc808d01ba 0x21a44b58167121d 0x59a22bc8c71332 0x220c426889310e6) (w 0x115c204811510f2 0x102604680e10012 0x3aa22bc1831099 0x3ae17f88ff058a)) (q (w 0x32f476e83ef119d 0x4fc1d982e301d6 0x23fc06e80e301b6 0xb1408d830905fe) (w 0x264c6cc8393071a 0x21cc33889d081d7 0x36641c583951556 0x154407586c50e7a))) (q (q (w 0x139422b850d0b92 0x101c04680e10012 0x29b443040eb8812 0x115e281894e8813) (w 0x22ac0b348cf8012 0x59e46785031206 0x15445728f831c61 0x59c56e48cf8dc2)) (q (w 0x23407080eb0812 0x140c5c48d9882cf 0x44c441440985fe 0x1024487c2c511f3) (w 0x3c1a075c0eb02ce 0x339c61d863b0ae6 0x218437086c51a6a 0x2b620b3cfcd10de)))) (q (w 0x15cc35544098012 0x339c61d8d2f0c76 0x102437086c51a6a 0x59c2a88fcd01b6) (w 0x2404680e101d6 0x409880e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1182075622925584638699248678375628351238979588),(4,76473081297118853446950937),(6,8781695141208258961583),(7,1805979735667294212),(11,119860593524869),(14,119860593524871),(16,119860593524883),(17,702641815212294172),(20,30830818381368988665061396),(25,6789194545579405975685),(26,846777897163235461),(27,586853704731351957705168593062),(30,626467483793999276584046231709),(31,140754468380829),(32,59243416400319521383055493),(52,391835709247488007),(59,490936345016475656),(60,348491517758024485381175766847590448398361),(70,9335092931777203462164),(75,900812294652559497),(76,1080987069898621072),(81,66498963782544987180384389),(83,626470203544975451130223108244),(85,572007736318550042),(117,42041865998560711059425780447299674137),(123,8117414155484079988869),(124,55617266207344130883035289),(130,34638173454356),(135,34088551653395),(137,30239925461017),(139,14647012062339038109700),(154,117659959222405),(179,76473450461686107590098972),(185,76472970819332340091953300),(192,10470162529),(196,631419243840446821342454792354),(200,1842034377115516977),(206,950360688592978068),(207,548888),(208,262474119626695511910847709250),(209,218259904036963),(210,1148557009375518910),(226,10773132750418941878276),(227,10773348923201055662084),(228,10773348927599370608644),(234,828761848849604741),(237,810742502202318980),(238,1026915284316102788),(239,67793203930858071529938000827497652290),(246,56628540227631),(247,17614360195764928077432756408097587204),(248,10846928735012546469894),(249,10847144907794660253702),(250,1819512527667970077),(251,10847144912193109417990),(261,819750800968704134),(262,1035923583082487942),(272,76473782525632611971645460),(273,900803498021822473),(274,1080994217999040653),(275,2068969203979667413389927084244996),(276,1116962534630088791),(285,224307217989731),(287,311992928758686608703401328670),(294,102266259734690),(297,3911173669917072728105),(308,1000287592003346619396503273478),(311,626473226597592430476898050196),(314,463926290647785513),(319,262473816140699861311606128646),(321,314468810239245952600416354310),(359,163425616602537183589726994436),(364,454903698095767557),(366,18777495625972224684323762183325532164),(378,631425892858600168764686409824),(394,490936345016475718),(395,855785096552431766),(397,571983915489803958286568579094),(399,9076653869361651949718),(405,9187518997881305768086),(406,616568495512473054213994610712),(408,1153061708312854623),(410,72846303851795110653861975),(424,1108009767241474203),(425,9445881518899099820187),(432,170158797678754987868579696304014959689772),(439,2150098844208105591414070947512326),(443,307041168527758110209454997532),(464,69825297080351),(466,69824827285535),(471,1026935627428962436),(477,80273342496835),(478,991299),(479,17614360255194815450199064448174727207),(482,887298196832829572),(483,896305396087570564),(484,950348591616016516),(485,124804368744580),(490,1459208065542299652),(491,1459221259950268420),(492,9335097462319832735945),(494,8560320698774204096645),(498,1026932878649892996),(501,508963389319012425),(506,55528894382125),(507,12027736546106405347334),(508,12214255641),(512,963883583378350214),(513,1076488417469587590),(514,1035945575462789254),(516,344406966077652803285479535045456221872153),(517,2693544428271510560804),(524,66498668616648501276983430),(525,75868618400830034323161175),(527,596756921818055917915549745302),(528,85772107767832),(529,139100570427549),(530,30226798351064124178899015),(533,1031424932129874068),(538,15053020595190753755202),(540,923326993851793540),(542,932334193106534532),(544,77078319244940828349309135),(545,986377388634980484),(546,119860593524899),(555,139653077254216),(557,923346238124040346),(559,153825243944818340661019213899207897399302),(569,38387453479846891496267846),(571,631407152995754114171500994708),(572,572019280922140745),(594,4899495977),(597,101553901355195060925857864),(600,70125335395027397794472072),(606,8892253978219175354504),(607,130298906689572),(609,1153061705090981983),(611,4868332964281059952613237246247048),(612,1747451636101980164),(613,1071984270166769830),(614,1031423831812808851),(640,572025879535558743),(651,76473081499780836611244056),(655,8228238769199542075532),(657,9408852908469007302810),(667,77078356160951921707589732),(671,42540427933789898010556138600420335778),(675,10846928735012546469897),(677,1008876141962518553),(683,122408425186410819356295234),(688,139652338819167),(691,21104030036374498170841165133007650847),(703,486444289120182313),(719,76171182140351089174880404),(721,15436906723),(727,596756920637207539235638665241),(730,5192923326018621713372723643957405),(754,68726255394893),(756,454893802491289620),(764,1008876141962518583),(765,1008876141962518550),(766,9408979020804250853545),(778,72544293883936524698296489),(779,62127776063527),(780,633901773785923822537653264552),(781,633901773527669423098173825172),(791,13429734148748914294828),(792,901257829432690471489281269780),(793,13429788191944442880044),(803,1080994217999302828),(804,1135039063399170220),(805,307042076661112988414421516332),(814,13503521126143398363182),(815,13503584177088541343790),(816,13503584176538181550126),(819,364833905914200072),(827,1080995317645164718),(828,1144046262788145326),(836,4169450593401734242312),(839,76775645023141754001875113),(841,9445818463007429484711),(853,68916889267324277317238932),(860,124809335308436),(864,1121523316177813670),(865,1139547059999326328),(869,42041926823505998320409206280252891284),(873,887249263464357913),(886,1144052860663316666),(914,123705259261976),(921,1153061708313116862),(922,125355601207437),(931,2555860942180513008015369606545454),(934,1751936540138848260),(935,391858252256043033),(936,1769950938648330244),(937,1787965337157812228),(938,328801260268757017),(939,1751958533056086060),(940,1823994134176776196),(941,3318039),(942,1842008532686258180),(943,7748447747163028619411),(945,9335178522157738754109),(948,3318037),(949,3350805),(950,7932928714643804070023),(951,16321605477540953080250372),(953,1143998427991883828),(954,3350807),(955,10810197383048111292443),(956,3318043),(959,3350817),(961,3219749),(962,3252517),(964,3186983),(966,3252519),(968,3350823),(969,1769972931565568044),(970,14352044320389790793794),(971,1783483730447679532),(972,14499618272979467206722),(973,1819512527466643500),(974,1842030525603495980),(976,14794766178158820032578),(977,56631425687559),(979,860289795288826018),(980,3350847),(981,626470505961068953749787222040),(983,3252549),(984,3318085),(986,100617462030469),(987,12064675088394053337134),(988,3318087),(989,252566064807364059697420222468),(990,14942340130748496445506),(991,824251650810216583),(992,14610298737421724516418),(993,9408969982265559056532),(994,69824827088921),(995,3219821),(996,2271892347914856037619194541916176),(998,3318097),(1002,3318109),(1005,20937288280170186731748571090782306308),(1006,3318111),(1007,80273342496875),(1008,756685010740740136),(1009,1026900988382969956),(1010,900800198816596040),(1012,1134987379439861884),(1014,3285357),(1017,1143994578694602878),(1020,1080944183911415920),(1023,963850593599782998),(1024,819735405523927094),(1025,1035908187637710950),(1029,609136625549358436973267959942),(1030,657604719426961424),(1033,70126220505421030774726681),(1034,486444288650321940),(1040,131951059410985),(1041,995374690807808016),(1044,37480722203630075017445425),(1049,1835033),(1050,684627416702812184),(1057,77075773283475643096572054),(1063,9261305965378909757502),(1069,1008886589873487968),(1080,68726255132717),(1086,80273342496798),(1093,328789163828871193),(1098,633902377326298265033976938658),(1100,631425591586668718407550746814),(1102,77380587498728999716487330),(1104,8275537585286510760625446454632470),(1105,810728206269186100),(1107,47832447229983),(1108,32989308690452),(1110,9408979015306290381007),(1112,9408924968812025708689),(1114,3800484190580187258921),(1116,47833453633555),(1118,463918595274121235),(1119,1031445275041407124),(1121,486444289657053225),(1122,495452590436966473),(1125,495452590638293065),(1127,77380661434351570652512413),(1132,454900949786730537),(1143,138548934582325),(1148,1008859096780521497),(1151,1491011),(1152,127008962584740),(1158,2576143349063638848935083852873732),(1159,1008859096780546073),(1164,2150098844208105591415721020260358),(1166,5132068674705365723200650558799992),(1168,631424381885793091214239760504),(1170,1116962534630023193),(1171,8301958157414907936913),(1172,47832447205407),(1173,17614360195764021198591594200123359236),(1174,8560329705973257527462),(1178,1116972980930379896),(1180,62129655382077),(1182,77380144857964065217847501),(1196,981902380337037398),(1204,2150190453584696618410583085195282),(1211,423386199231766547),(1222,77077876451020516003250288),(1223,1148541615004549255),(1227,1157565307067269232),(1232,463922444504809545),(1233,6936804533563372576901),(1234,69827377741886),(1235,572025877991710751),(1236,779213455781740692),(1237,69825297276990),(1238,463922444504735766),(1239,21103644531929143198848045331077283846),(1240,1071984270166614182),(1241,572024230469492798),(1242,314470321470415540720478142508),(1243,77380661420844622678540462),(1244,1153061708313116883),(1245,8117549263472565567628),(1246,67624126308374),(1247,69825297047574),(1248,51682885394454),(1249,34088551882774),(1250,391847256133115935),(1251,1153061709319864540),(1252,69827377725500),(1253,60480052568134),(1254,633891797232867035849656401960),(1255,12950091770787864870978),(1257,9408979012007419617453),(1258,123155570753608),(1259,10268442696),(1260,69826371108947),(1261,42540427911503953143975138686550130775),(1262,1153061709319864508),(1263,100065826373686),(1264,69827176415287),(1265,1148557008301686972),(1266,574474002033391393988452622470),(1267,84122639171612),(1268,1112492474403037332),(1269,490925348289396781),(1270,30240126828564),(1271,9445872508951536042172),(1272,262470492037476332793191841836),(1273,125908712800453),(1274,103366442524819),(1275,896315842521899142),(1276,9408695262688423854230),(1277,855784545856987271),(1278,631423775873356776761120276630),(1279,70126220505421030774784055),(1280,6825997952930667626524),(1281,123614657439076978249580550),(1282,105015844151461),(1283,1139511323186667673),(1284,8892344050210917433480),(1285,1148522920622260386),(1286,8117450201325408387220),(1287,76473118411300978417803400),(1288,77380587498685011130130452),(1289,69825498669118),(1290,950360688727212182),(1291,77075773324008039138902151),(1292,140204712927420),(1293,572019281996005438),(1294,77078355872688551347273756),(1295,572008835561537558),(1296,9371635123209427206198),(1297,30240126771220),(1298,563017030140600349),(1299,32989040254996),(1300,14362091606),(1301,10200784920),(1302,69822679760934),(1303,454896551270432809),(1304,1044961022799585444),(1305,68725651243059),(1306,572010484829143110),(1307,83567112019992),(1308,10201341976),(1309,13540387581146570522690),(1310,2271904730338006202848682145497134),(1311,90712930852902),(1312,108307264643142),(1313,34088551882790),(1314,9445881522749001547998),(1315,66496380738436621734060102),(1316,391843405828882440),(1317,76171182117838041390874820),(1318,1139514621721690274),(1319,454892702644117542),(1320,15033630744),(1321,115461875466333),(1322,310770916827136005),(1323,563012082606932016),(1324,1144046262788145329),(1325,32989040255012),(1326,67627213692964),(1327,828762948898160788),(1328,62129655382057),(1329,77380587593326032367927453),(1330,7674768858908179153032),(1331,1139514621251829917),(1332,55529833930793),(1333,9224412492627606724791),(1334,123705527697436),(1335,10773389486384832880644),(1336,69822679785510),(1337,9445818464106941382829),(1338,1148555905367113890),(1339,62125158744072),(1340,360328107062009881),(1341,423386197420032007),(1342,30240126844950),(1343,68727664943149),(1344,1245281),(1345,38387896282777701094899756),(1346,563017029805252677),(1347,571996610207115187458072174742),(1348,846777897297813668),(1349,1040433780048076967),(1350,130300517498972),(1351,563009333827764284),(1352,851279847053607069),(1353,70126220505421030774947895),(1354,508962286787174438),(1355,7379454324941129851014),(1356,828761849185280148),(1357,328789163828887559),(1358,846776245680496677),(1359,1121499673590669476),(1361,69825297104947),(1362,572008833883758630),(1363,680100174890721353),(1364,47832447107103),(1365,9445881522749001547966),(1366,100061396803607),(1367,391851654179504150),(1368,391851654179504153),(1369,1044961022799282309),(1370,47833453846550),(1371,138004615635100),(1372,3726571094801937383449),(1373,7674638263315883761806),(1374,563000534983155732),(1375,562979093835128857),(1376,13825794191),(1377,8892267487367984693388),(1378,9371909852130196578344),(1379,1126035161940942995),(1380,2039905),(1381,7674552683927042113669),(1382,563017031214735452),(1383,69827176357919),(1384,563017031214342189),(1385,6494042135699504857224),(1386,423386197419933721),(1387,67626274054214),(1388,17046683673),(1389,328789163828887577),(1390,15033171993),(1391,123151745278007),(1392,15033171997),(1393,59380406312996),(1394,1153061709319733421),(1395,9445818464106941358256),(1396,117658684162199),(1397,4685936913317500280857),(1398,60480052420678),(1399,495452589698629654),(1400,572024230469492830),(1401,17047216301),(1402,117657945956485),(1403,572019280922157135),(1404,571983915489803958286098358294),(1405,60480052568102),(1406,9335079424828760301736),(1407,9076694401758298259591),(1408,55617266090229096805867612),(1409,1144046262788087982),(1410,77380587633869427754893516),(1411,56630419439654),(1412,1026940575633997924),(1413,572017632124526614),(1414,828761849185206425),(1415,69827377872990),(1416,4990042272347147856988088550359193),(1417,563017031214735420),(1418,9076870067985174544455),(1419,846777897163571353),(1420,8523251547150365376687),(1422,56630687752199),(1423,1153060608667295932),(1424,9408965501757622247602),(1425,9408979012556504359090),(1426,572025877991768095),(1427,8855401035659521876039),(1428,9076843046387410083975),(1429,572025879736934494),(1430,77380661366797577248817318),(1431,5192928284427612446227116366004372),(1432,1022418282630906004),(1433,1085495069048594558),(1434,69827377856604),(1435,8892371100950437871782),(1436,360328106927792145),(1437,8523224525002509566087),(1438,463918595878494230),(1439,8301940153461154889864),(1440,1080963973643952151),(1441,495452589698654246),(1442,76775866172376166591283348),(1443,122601385639958),(1444,8449437547608159715461),(1445,9076874545743393079471),(1446,609136323133165828765366542398),(1447,9076626847213997645974),(1448,455617248347862556790955499559),(1449,455617247499249268558897274962),(1450,572019282331623472),(1451,508966136420106257),(1452,77075810226509984157679766),(1453,8117414159882394960005),(1454,56631627399206),(1455,463926292795432998),(1456,69827377684511),(1457,633902378470018916152197423266),(1458,792725353370058887),(1459,9445872508950931742893),(1460,8892375604550803497161),(1461,70126147164342885991891080),(1462,69827377872958),(1463,633902378211998707192077582498),(1464,1135017067729715261),(1465,77380587570812985120686244),(1466,572004985123282975),(1467,8560113501852780404871),(1468,77075810226508334890238102),(1469,563012082606874641),(1470,8486403092793753395252),(1471,309519165997544756919495245870),(1472,119989355976491107170304004),(1473,122407650373614628820762655),(1474,138003474841748),(1475,2555846082366163931527589801771038),(1477,508962288800735305),(1478,508929300297359377),(1479,77380587633821038034722840),(1480,120960373129285),(1481,563012082606710825),(1482,4989928379747692025207719558480007),(1483,47832447107091),(1484,860283745827127432),(1485,633902378359595187678180262094),(1486,5030602148861385268364493787955348),(1487,564567155771016743521914953876),(1488,563009333827960868),(1489,508960089106317320),(1490,13503584176538181550119),(1491,2150190453584585897409895756611588),(1492,9445881522749001416894),(1493,609136625549358410579149946928),(1494,91812442480676),(1495,683358618754315172137842835460),(1496,70126220505415531538866201),(1497,495452590638030889),(1498,9445881521099733065823),(1499,7584178224),(1500,88255274414892394825711620),(1501,463918595744276548),(1502,47832917008403),(1503,1080994217999442092),(1504,45633893752854),(1505,139648446742553),(1506,1067478469435760805),(1507,463924642386993193),(1508,572019281996062790),(1509,7674638254518985359493),(1510,69822679752751),(1511,247725470047715335),(1512,68916889231294380517785732),(1513,563012082741321796),(1514,16912310332),(1515,572025879736918076),(1516,68916889231292180689494173),(1517,8389484636),(1518,68725651243067),(1519,136347495702553),(1520,69827176046639),(1521,74960337607122626161082516),(1522,307042983687519092713074475052),(1523,67706598095883976588689504),(1524,90712461066248),(1525,2271892346101135253292025345753104),(1526,2804229396311583113222),(1527,9408979023553701462238),(1528,563012082606768164),(1529,7181475876),(1530,572013782222954537),(1531,30239858483222),(1532,2515298598550835422096582739853378),(1533,8389361723),(1534,846777347407683732),(1535,56631627227183),(1536,59380540940324),(1537,463924644064911433),(1538,77380661380308928101482672),(1539,59380540940356),(1540,328785315336847385),(1541,55531578957860),(1542,75868987556423631027691686),(1543,8523702366),(1544,69825297104955),(1545,8523595835),(1546,2292162378722577750530310229311524),(1547,56631627014151),(1548,120960709066900),(1549,1153060609606778989),(1550,69826371084375),(1551,108312969494662),(1552,74357461157846294518423702),(1553,4685981960860659916841),(1554,22542538678277),(1555,124809334915141),(1556,572017629976780822),(1557,454889953395154949),(1558,391843407708020761),(1559,5030503101870477696321527396769800),(1561,21103766315529329450476206924352372740),(1563,69826370846779),(1564,139103052218396),(1565,9408979023553701355727),(1566,2576128491667288936085707345477676),(1568,1148557009375428796),(1569,2271899778577775274351287710793772),(1570,15053047628335000698926),(1571,1117015867253129241),(1572,77078097884011944036024486),(1573,1819512527466668073),(1574,76473708490929757775700120),(1575,8892375605650314944687),(1576,1148557009375109293),(1577,360328106927792153),(1578,9408947493957323702462),(1579,109414628007944),(1580,2576128491365168170659189658861612),(1581,1008859098928046130),(1582,454903699236519941),(1583,463926291520200745),(1584,684594975807520792),(1585,463926292258414633),(1587,495452589698260999),(1588,144296838723706290810476723457673614475268),(1589,172882219891445379294602827415091591757868),(1590,391853304252145685),(1591,77078245480477032680317118),(1592,20605326119331164229889256190315462700),(1593,1130504673687797908),(1594,564557484106178380711255556244),(1595,563017029805056045),(1596,68726725247067),(1597,1144052860663341242),(1598,1144046262788169902),(1599,8117490733720443977873),(1600,1153061709319905485),(1601,6789217068525882196125),(1602,68916557090809215412502669),(1603,563005485335814217),(1604,1067478469435760772),(1605,684594975807545368),(1606,463901001544548359),(1607,17614177713508382658974751463701684228),(1608,56631426162767),(1609,7248584771),(1610,14462814868921438027822),(1611,136347495612440),(1612,8523251547150365376678),(1613,936845489248256133),(1614,5172623571047844377542671662915746),(1615,77078097884011393944461510),(1616,8053768216),(1617,68725651431484),(1618,68727664902197),(1619,119859250946199),(1620,727939573918184966781059522583),(1621,8744788136213368578196),(1622,62871669684270893469147278),(1623,563012083211083824),(1624,77380661434355418943291554),(1625,9335178533710866424028),(1626,9445872513900143747292),(1627,121504558719036),(1628,563012082606833724),(1629,563012082606833717),(1630,252559716987521837668862312452),(1631,463922444504735782),(1632,455617247499303311754627047497),(1633,8892375604550803300525),(1634,572025879736918108),(1635,1085497268072390820),(1636,1121526065091354820),(1637,1080995317645303982),(1638,609136019573626447386241253544),(1639,12876304794493026664514),(1640,262463237744553761983627837444),(1641,163424407381515613988601249796),(1642,1035925232349929606),(1643,17115798285296357108853676720672382980),(1644,68723033915428),(1645,163423802844818829279664062468),(1646,5839020087),(1647,1148550411634647238),(1648,1652857348336697348),(1649,9335137992517187502225),(1650,9076883578784056991945),(1651,9445881521099398504670),(1652,69825498636355),(1653,1153045214564843677),(1654,5839020054),(1655,9445881514501254799550),(1656,9445881516150522241214),(1657,9408924972660920205478),(1659,1067452079008948356),(1660,1139548160517439645),(1661,262473513798478917671705632772),(1662,45943830283361617287807000),(1663,69827377741879),(1664,1080994217999245484),(1665,572025879736934455),(1666,9335137996365948010660),(1667,6308945987),(1668,572025878663061559),(1669,81917643235378),(1670,71939646596753318401589398),(1671,8597029514596345782420),(1672,1040457421158686884),(1673,69823015346224),(1674,1148541614803345562),(1675,69822679760918),(1676,69822679785494),(1677,572004985123282969),(1678,62129789542417),(1679,1135039063399170237),(1680,69826572509251),(1681,62129789599785),(1683,71335183677961894102401192),(1684,77380144848956864486310063),(1685,9335137994716412084412),(1686,7932955736241568268438),(1687,1148557009375502556),(1688,13503584177088541343783),(1689,1148557009039925468),(1690,140204713017569),(1691,8523224525002509721750),(1692,572019281995948063),(1693,32040297639329678275895302),(1694,98967322140813),(1695,2028404386586195586886435954900998),(1696,596758434119240263244606505128),(1697,71335183677961894706446504),(1698,118478530806414892184436742),(1699,1040457421293019305),(1700,4612235519709502054470),(1701,1179745),(1702,981897982155882520),(1703,99516138307731),(1704,262460819745340580137078677510),(1705,423386197889835030),(1706,423386197889835033),(1707,77380587633858430155210914),(1708,8449626711987856973988),(1709,572017631654699070),(1710,563000534513369133),(1711,131957436235919),(1712,391858251249369095),(1713,572010484828921878),(1714,508967237542551600),(1715,572017632325853246),(1716,1008926177124515936),(1717,262470492037476332790507159556),(1718,436896997912944708),(1719,69824827088918),(1720,42373828161867756138708394333491093526),(1721,9408852910117267636248),(1722,5608202045663836807192),(1723,454892702778335252),(1724,1153060608667254963),(1726,9076622342514455814294),(1727,262472305979671133941301526556),(1728,572024230469533775),(1729,519994060654237900811665399933),(1730,423386199232208969),(1731,572004986935435337),(1733,77078356084381381655658592),(1734,846777347407683748),(1735,119687567288493311217205314),(1736,906210496653181138926179958844),(1737,1031424932129742981),(1738,77078245444448234050519202),(1739,572025879736934462),(1740,391847256133115929),(1741,572004986935042073),(1742,454892702644117512),(1745,963883583378350217),(1746,1148550411634647206),(1747,3210062261837581459476),(1748,1013431426018943123),(1749,463901001746030614),(1750,3800421122591875735577),(1751,4685972946511357853718),(1752,851250156950921317),(1753,9445881521099197178046),(1754,30240126902292),(1755,70126220757660545743331415),(1756,4827785482278566801817606686490711),(1757,3210048751038498021398),(1758,549493036447842323),(1759,1062975421308764293),(1760,423386199232012307),(1761,69823015288863),(1762,727947130258104000561438638120),(1763,572010484828921881),(1764,100617461989529),(1765,391851654649405465),(1766,262470492037476332793527459884),(1767,9076653869361651949734),(1768,572013783363805225),(1769,55531914371117),(1770,68723637919792),(1771,2150190453584401461496005454520324),(1772,2535563670948496279326199804018734),(1773,238717171281231877),(1774,3800452665382795665449),(1775,311994441502579288907440308268),(1776,279808000370424893023302664236),(1777,486445391383273513),(1778,69827377856572),(1779,2089330846582459044890558647549956),(1780,21104030009139818081447655068085469228),(1781,633901773564567414845756317716),(1782,4685981958111746515017),(1783,495452590168531017),(1784,463922444504735795),(1785,454917443333464069),(1786,279807395833728110513388732462),(1787,62126568210473),(1788,860235361274994713),(1789,810742502202318997),(1790,119988581118646823786979334),(1791,563003286044237904),(1792,454892702778204165),(1793,68723436593188),(1794,34088820334630),(1795,572024229798355023),(1796,30225949706249592599789572),(1797,21103644603738431038246131261432184836),(1798,572013783632502857),(1799,277331515939669825596911108140),(1800,55528357437448),(1801,463926292795170823),(1802,8523726907),(1803,4686036006805369921598),(1804,17613609726801645310645872814238875652),(1805,68726725271643),(1806,15089828501747556081668),(1807,68726724976693),(1808,13429788191944442781740),(1809,119688342123810798424244268),(1810,9076653868811761819798),(1811,68727060545581),(1812,5172638446277990208757447295500478),(1813,119989097659022580941733892),(1814,454907547997511750),(1815,2292174755704676234238832587186220),(1816,9445872513895646904477),(1817,262474118076930293647676858374),(1818,563017031214809165),(1819,52232104517700),(1820,1819524075560099884),(1821,262472305979671133941301526549),(1823,67627347927078),(1824,572019281996005414),(1825,51682885427231),(1826,53332152868895),(1827,119989097627488584571437060),(1828,14610298722576773791788),(1829,19948309149407446254534660),(1830,56631426015279),(1831,2287666511357753573417),(1833,98531217785703672605704233),(1834,62128782958640),(1835,34088081924117),(1836,123615875086332472095555588),(1837,1012666085185398941849200246788),(1838,1010197459362744668474042761275),(1839,572025877991931983),(1840,68727664844845),(1841,727939572700690847966047551493),(1842,391858250309730311),(1843,77380587498732844852559966),(1844,68726724984891),(1845,1080924390957080656),(1846,633901773564567414844750282780),(1847,463918594066292767),(1848,4685936904520669257750),(1849,62129655382033),(1850,55617340012335922936791142),(1851,55528894341140),(1852,4827785482278566801817604606115927),(1853,42540468506038256227227899320390058008),(1854,8389492795),(1855,7584178217),(1856,1130507972356915350),(1857,262474118076966323544475885574),(1858,74357498236005667501957255),(1859,1130487077877243928),(1860,26391030702085),(1861,9408663735840623763606),(1862,7181320242),(1863,9408924972109151125670),(1866,29140078370836),(1867,123315119627687931564097602),(1868,490917101146767368),(1869,572019281391763503),(1870,69825297096763),(1871,314470926228392185669124931588),(1872,9408695262138332397718),(1873,14610330271413866733609),(1874,1783483730783207455),(1875,76473007717346079250292900),(1876,633902378470199081030495633462),(1877,1157565308946219104),(1878,1107989974287311011),(1879,391858252256043027),(1880,9445881521099398504638),(1881,391853304319385607),(1882,8523224525001905586323),(1883,77380587593330983257538729),(1884,1139536614974398628),(1885,9408979015306290380975),(1886,1085497268072390852),(1887,1139543212379906244),(1889,8264965587876461969504),(1890,16321605477540953281576964),(1891,734156016010969188),(1892,981897982156111924),(1893,67706782689426603701436470),(1894,77077470469506515151921314),(1895,2324537477657939705879),(1896,1819512527802261548),(1898,77078356079875580388155540),(1899,981897982156128310),(1900,1135026966690889852),(1901,1035947774888738918),(1902,391858251249393671),(1903,360328107061862407),(1904,981897982156013608),(1905,88859848212345678522023959),(1906,68726725247029),(1907,67623992074276),(1908,2028404387190916764624879892971526),(1909,1819512527668027438),(1910,563000534983155748),(1911,391858252457369607),(1912,101167217795220),(1913,810731501649322015),(1914,8523220020303169265814),(1915,1153061707239112815),(1916,1040457421158785193),(1919,83572547641368),(1920,1085469776657326242),(1921,1031427681043259561),(1922,633902378470275643323539177662),(1923,981897982155915292),(1924,8707894651363545030829),(1925,6678405983748827086872),(1926,1040432131384615062),(1927,4888632707463113293633383715586198),(1928,14905541237437054664757),(1929,10847144917140509089798),(1930,54710461162168716744695956),(1931,572024230469156911),(1932,9445818456959444811983),(1933,9335137992517187502287),(1934,8449500599101850173470),(1935,69827176136751),(1936,69826572550191),(1937,123157516566553),(1938,418877101442646084),(1939,628947897750361596845895303334),(1940,69520614136170277178589236),(1942,508960089105932293),(1943,72541784865505680842326128),(1944,9335097462319832473769),(1945,38552297428847093489793361634232778756),(1947,9335178533710396661980),(1948,1139536611148849264),(1949,77380587539282836839481501),(1950,21103786607844569294944976898525265951),(1951,62129655373872),(1952,9335137994713458876569),(1953,9408956494009484279928),(1954,9335137995816191828137),(1956,77077839584549018143350918),(1958,609126650177158998776142250116),(1959,139646433239065),(1961,74355727132375418844422291),(1963,88255274419400942389723140),(1964,314468808947960346194156240900),(1965,2292174746032384111998074867736582),(1966,5192928284427944672288918715408546),(1967,9408879935013768323241),(1969,6936718951975306297477),(1970,486444291670319145),(1971,6715371495399987937311),(1972,2292174759330715724226834555011078),(1973,631419546256495266526410383522),(1974,851279296895164548),(1976,8560329707621518287023),(1977,572019281996046430),(1978,981897982156275784),(1979,76473081337668295208485021),(1980,633902378470253102782527930530),(1981,77078356138405333248000157),(1982,123155772080153),(1983,1116958684124471349),(1986,72543223797123918272233608),(1987,5192923327529889708908190853595304),(1988,21103644531930654540590006004177076230),(1989,172881056005568493751888534610895322628102),(1990,307042076661112990063823175724),(1991,21460425681640812986933252),(1992,77380587633869427754893521),(1993,860291444757594268),(1994,508949093990056004),(1996,9408884439714383716527),(1997,270245118056177705),(1998,238718270792957957),(1999,119860593524766),(2000,124809201172684),(2002,631419546256306113692793381026),(2004,247607957310054215329660420102),(2005,16643981337),(2006,15100477470),(2008,11274616857),(2009,262473816140686350512724017158),(2010,423386199231766535),(2011,1416251145350882833695918938829147858947874836),(2012,12080021529),(2013,10847144912193109417993),(2014,2039833),(2015,626470506182461410585037144232),(2016,16711352344),(2017,1107986675685154966),(2018,69827176570927),(2020,2576145823432301823178280070594564),(2021,8523233532201361793186),(2022,1157564208629399648),(2023,15100084254),(2024,6443040793),(2026,122406174444912256321994758),(2027,1139532215585308700),(2028,15032631321),(2029,9445872513896585347100),(2030,9445881522745107529756),(2031,1044962122512277637)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2739457,get4 s2739457 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2739457 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25c4467890f120d 0x140c355490f9166 0x30ec697863b0ae6 0x1b843628d3519ce) (w 0x1544487840908ae 0x23407080db02ce 0x3ae00480eb1f9a 0x32620b3c4070a19)) (q (w 0x65c075440983c2 0x243e0c5888e81d7 0x223a498c66f13e5 0x3d3c4b849d18226) (w 0x2607585050012 0x2a8643088b3119d 0x1ce428280e1032e 0x220c61689068e73))) (q (q (w 0x141400487391592 0x267dc80eb011a 0x494155829f1979 0x3ae68c8d1314e2) (w 0x158c39cc4d109dd 0x1e5c3c68dc49593 0x24347c784ec9637 0x2e260cf856309a2)) (q (w 0xb8c5e6821103e5 0x1e2c07383651cae 0x67c3a687510eca 0x30b65388397058a) (w 0x20b2618c19f1c95 0x3cf47b4883d1a8e 0xf9c618802d004e 0x1b74062812109da)))) (q (q (q (w 0x5fc1ce8d6f0d3e 0x21040cf85c9159e 0x2dd4418856d0742 0x18a47114c35905e) (w 0x3a8c24e868d0d16 0x4845c04c3f8f82 0x30d40464c658ea6 0xb8a61ac009108a)) (q (w 0x2e3c67acc31005a 0x2a8c36a80c50242 0x5fc1ce8acf1ade 0x30d43a1856d105e) (w 0x212c046883b104e 0x3b147e4408d8012 0x30d62698dc0971f 0x232692c6a705c5))) (q (q (w 0x12c53b408d9502 0x35ee1f7806d09e6 0x30c476284d309dd 0x156c6bd81931b13) (w 0x367e1558e890316 0x145a6d0c3a5104d 0x1c5400488271de6 0x260048a51011a)) (q (w 0x1c7c4d586dd18d5 0x145e3b183b3093a 0x294674a8f890771 0x4ac5108d6f10f9) (w 0xb941618d37021a 0x3f12510c32905fe 0x237c172836f0d42 0x216c1b280431442))))) (q (q (q (q (w 0x21844b3897112d6 0x3ec2838137033e 0x2406d80ef01fe 0xaac157880e86df) (w 0xca40948eb4901f 0x17ee08685fa9443 0x1a3c2718af31a01 0x34dc18b8a151af2)) (q (w 0x1a3e2a882010652 0xee436a83630a2d 0x220c2b6839d159e 0x154434788df0556) (w 0x259c09b819f10c2 0x2b844b885fb12d6 0xdbc00485070e92 0x216a1b7c00913ae))) (q (q (w 0x23ca28bc0ef01fe 0x241b7868f8a0e 0x2004511802286df 0x2a8c36a82209447) (w 0x141c00442218e3e 0x289c1b2886095e7 0x3aa635c0db01f6 0xb1451382e3005a)) (q (w 0x1e72075cd19023e 0x2ef461a88a104f2 0x26bc269811f172e 0x289c12b82c50bd2) (w 0x4945e748a193da 0x228616288a1179f 0x34064838b751105 0xdbc57988f312e2)))) (q (q (q (w 0xca420f8f0e86df 0x2b8e5718a2e883f 0x1c2c4b1861d0afd 0x36c5c84d37996a) (w 0x35aa5c8ca1111b2 0xf3c5c48d871cca 0xba435382c9005e 0x67c0dc8a2f11b2)) (q (w 0x18d47b289629713 0xd5c67a4d6b8c3a 0x1a746b587110442 0x2a8c08e81210daa) (w 0x15b40bf8d6f159e 0x237c09b8883073a 0x2445985fb083e 0x3afc4b1422189ca))) (q (q (w 0x21841b2817f1712 0x275c110855109be 0x259c33d81370b92 0x17ec20f88df05fe) (w 0x88627280091166 0x30b220fc79d1889 0xb1451382e3005a 0x25c41108d0089bf)) (q (w 0x23ca110c36f15e6 0x220a110c22115e6 0x2714441436f8246 0x2428582208bf7) (w 0x2e2476287ba8443 0xba40178acf1cca 0x6e446c86a10d4e 0x154430d47bb945e)))))) (q (q (q (q (q (w 0x6a42da461b81f6 0x21342a8870f0836 0x6a47bb441b8ab6 0x186c284860b1b6e) (w 0x30c22dac20f109a 0x87c164802f008e 0x2a5451788d905d2 0x64c2da89090372)) (q (w 0x67c2e482ab01d6 0x28ba075c18b026e 0x25e43dd85b5858a 0x303c09b85c901d6) (w 0x11c5c740eb8ab6 0x8641648d9f1d12 0x62c17182e9043e 0xb245f64b898556))) (q (q (w 0xcc465f4b8f85d2 0x17d424184008663 0x6a40d68b330bd6 0x17b46a04b338036) (w 0x1a8c2764c2d8c6a 0x54e0a98354988b 0x2444680ce45111d 0x35ae26b86be9a83)) (q (w 0x35e60d581ad088a 0x168c1c383470d7d 0x14ec26b8d2f15ca 0xd1e37081a51e0a) (w 0x370631e82610d2d 0xd1a6e2c36510ad 0x14ec335870f1c62 0xd1e3708f051556)))) (q (q (q (w 0xeb223ec47d1b81 0x27ca711c241048a 0x38f665a8eb70dc6 0x21fa725c6a71679) (w 0x1ad469b4e519c8a 0xf344614d379722 0x395e35a861d09c6 0xd5c748c70f0e26)) (q (w 0x34de50880db1a6e 0x1ad435284bf1965 0x6e42a18b91145e 0x2c7c72b870e897f) (w 0x284406d84bf06ae 0x395e45b84bf8a86 0x37ae27180db1bd5 0x12cc78d84890d2d))) (q (q (w 0x17146fd84e29d27 0x1b2450583469bf7 0x11f45224eb59166 0x11f633486c91962) (w 0x21d2453c8a71105 0xd241c38f7b1ece 0x135c2a188eb0a46 0x141c6d6883c9d6f)) (q (w 0x1b24362890912e6 0x3adc25f897f0a6e 0x3ade2b98ce68a6f 0x3b8229bc63d0a6d) (w 0x14fa75fcb09097e 0x140c36287330c0e 0x150c61d85770cd2 0x12fc475453f8966))))) (q (q (q (q (w 0x3afc29f8ec192fe 0x14de381863b0a6e 0x18ee2a189c71d81 0x18ec29b8e57112d) (w 0x18ee76088fc8a6f 0x1f472bc5071095 0xfb46f583cd0826 0x23f44758989129e)) (q (w 0x1ad42818fbf1a5e 0x316a75fc543196a 0x138c1e685ab0d4a 0x63441d4ec18202) (w 0x241c01f88611d82 0x22cc628866b1962 0x354a769c9c70c3a 0x154c1c588830246))) (q (q (w 0x1abc4dc8aab1dc3 0x19ac65889071da6 0x3b4e4598c51149a 0x25940d28ee119cd) (w 0x220a770c6e1116a 0x17d44b28e6f9cde 0x3b844a084af0d22 0x3b4c29d87091ad2)) (q (w 0x29343358cb1120e 0x12be6288c811166 0x32c44838ee113a9 0x258c4598c510cd2) (w 0x310429d8d6911be 0x154c6aa46919902 0x18645558a450716 0x241c348883b066e)))) (q (q (q (w 0x14ec6b486691962 0x320462884af1882 0x12be4b188df1166 0x227230cc5071059) (w 0x20ac41886919ef2 0x150c5b385071096 0x138c5e28b2e8e13 0x140c35584d70ae6)) (q (w 0x1b842a18ef10a7e 0x3c1a4eacd351902 0x14fc0a88d15031a 0x32043708543007e) (w 0x21460c688508a7f 0xfc4ea80f50a7e 0x14fe09b833715fa 0x1b2461d8d790d21))) (q (q (w 0x3204370854316ce 0x14fe56c853f0d23 0x39b44eac18d1095 0x2bf62a185071a5e) (w 0x241a597c4d11341 0x23cc75a8bc5914e 0x26e261dcae509ca 0x18747608d530aa6)) (q (w 0x22cc44e866b138e 0x241c091839515ca 0x258c61d82f51106 0x30ee57088609373) (w 0x25c44dc8c418aa2 0xb1447c883a9373 0x2b9475a890711e6 0x23e401f8f7c91f3))))))) (q (q (q (q (q (q (w 0x35a247cc83b09ca 0x932628c53b0a9a 0x1b947988f011a52 0x34562ff86350d66) (w 0x34a641f88cb106d 0x3186162850718c1 0x31866308507105d 0x282c6a685731751)) (q (w 0x20c46408ae50d92 0x318428385431096 0x19ac6fc87329753 0x15cc2918349049a) (w 0x342c3554c6189ae 0x37e61ab82c518c2 0x15cc6738b7d00f1 0x2b946fc88f11d92))) (q (q (w 0x150c3708c8113c6 0xe1c7bd83f880f3 0x278c26b85230692 0x42a6fcc54315ca) (w 0x5c35580211ef6 0x32044f18df91dae 0x2ea456c81370a86 0x4c07a8bd09bf3)) (q (w 0x54626b852302a2 0x2f4643e81831069 0x1aac00e80210202 0xfc6408151002e) (w 0x150c5b3889d0492 0x21bc28389d482a3 0x546281803f02a2 0x35d2355c78d0fed)))) (q (q (q (w 0x15dc39988310716 0x20ac4f1866908fa 0x3c6a4eac82f1096 0x2b642a18d758aee) (w 0x19a42bb89b69d6b 0x91c12588d10dc2 0x141c75a89d4848f 0x144c5c0424b8a86)) (q (w 0x1fdc3cc8e1d1cb6 0xf3c32f87f50ffa 0x16ac45e89cb07a6 0x212c4c4859d07da) (w 0x25fc4c9893b129e 0x1a6430e85f71aea 0x9c415a866d0d2e 0x12cc233867b113a))) (q (q (w 0x92c283824716ce 0x38f2123c5030a86 0x130c577424b9a2a 0x20b46f1883c8987) (w 0x7a41f68ab08a27 0x22763268aee8cdb 0x3bda4dbc18d10d1 0x372c4eacaef0716)) (q (w 0x17cc7b54ab18236 0x345645388f296cf 0x87a6bac5511ef9 0xf22410c8210446) (w 0x374c5f24445888a 0x317c5178c01079e 0x5025f2c59d0372 0x15dc4564de381b6))))) (q (q (q (q (w 0x2d1e5a38730915b 0x38f60918e4b1251 0x13ca725c0e305b1 0x2ac608d8ab10aa6) (w 0x23ca75ac39f0f35 0x62c43a44af895e 0x197a769c8df1d83 0x26843fa81e51806)) (q (w 0x2fb43a88b5f1196 0xba435380c7005e 0x18744ee8357145e 0x317c5348c0108a2) (w 0x167438a81b91c26 0x2212063c67b1da6 0x2fb64b18a698316 0x154443240c7818e))) (q (q (w 0x28bc1ab83650e1e 0xd947ed4ed791c6 0x3b8643a8a2f06ae 0xb1449488850dc2) (w 0x3b6c23e89dc9de7 0x2c8c2d684d70c3a 0x242c0dc82c30d4a 0x168c47188bb1dae)) (q (w 0x3712591cc810dc2 0x1c3c31e85511962 0x18f6370835713ba 0xbc6258e650eb1) (w 0xba435382c70592 0x6e45f98a2f11b2 0x18f41dc8ed317e7 0x2ccc2a9838b1a0e)))) (q (q (q (w 0x1b1467381a50cc6 0x1b8438a84e51646 0x218a0d2c0c71de6 0x25cc48488cf0326) (w 0x3bcc0d28963116e 0x64c42640c7818e 0x18f643b803f034b 0x62c31e48cf9c8a)) (q (w 0x1b4406384af1647 0x268418189aa818f 0x2b14257ccbf135a 0x237c27288db11d6) (w 0x8844b2427584ea 0x134432c8be49667 0x2f964d088cb0d4e 0xd9443785511d21))) (q (q (w 0x17a451780db06ae 0x107a2f4c2c511d6 0x1c8451a847104f6 0xe5c5388c131356) (w 0xfd42f4855b181e 0x224a13ac2c504ea 0x1a7c5674dc58316 0x3a4646d88751342)) (q (w 0x2f9476bc18b10fd 0x3a46674855b1d22 0x1a9c76dc3f51aa1 0x3a446e24ef3982e) (w 0x221a748c67b0dde 0x276c4264ef78316 0x1eec1ab818b10f2 0x19ec77b808d026e)))))) (q (q (q (q (q (w 0x64c2ad8c0f05b6 0x9d47488dc51d82 0xee2046c0c70cf6 0x232c1b2871917e6) (w 0x15444b2886117ca 0x250469b89710442 0x1bbc046891f11be 0x2fb416d80c70cf6)) (q (w 0x31e0c58876811b 0x2c8a13ac18b0349 0x1d470847bb811a 0x19743fa87510f26) (w 0x1c845528d8704f6 0xe5c61a81251356 0x276e60988b5137e 0x78c5168a9d0431))) (q (q (w 0x312c689835703ea 0x105c414821e83eb 0x1d640dd80750b66 0x20a63de83cf1d66) (w 0x2a76479803f1875 0x2b8a046c08d0f76 0x1c3c4e383570c3a 0x20923ddc6e10372)) (q (w 0xfda571c82f020e 0x173413d84710f6e 0x1c845518305146a 0x358c1cb81251356) (w 0x142454043f78ab6 0x2c8e7448d888f6f 0x21da5f2c5091049 0x2325f6cbe5007e)))) (q (q (q (w 0x34dc54e408d8f6e 0x23446f89631882 0x30d41cf8f8a811b 0x26ba69bc2c5179e) (w 0x34dc1718bcf1822 0x26be60782c5186a 0x235408681e11d01 0x27844d68cbf0716)) (q (w 0x2b1447188db0e3e 0x273636a84e5139a 0x32fc4d082131a49 0x253c1f684130ac2) (w 0x20224c4c4e51312 0xadc4044ac5896e 0x30444398f3a9823 0x2b146e08697070e))) (q (q (w 0x62c38d864d0332 0x27cc4e689890ab6 0x30b46f583cd07b6 0x169433d86ef05b6) (w 0x1b5435a86351a5e 0xd5c65a86e30dca 0xbcc271438793de 0x64c73642f396e6)) (q (w 0x21da4c4cd2f11fa 0x262465a86d5159e 0x2b3c0d249cd870e 0xe1c4c489cd007e) (w 0x30e20d2ccb50daa 0x6941c3c18b0326 0x31046c541a5811a 0x26260d2808d0cf6))))) (q (q (q (q (w 0x220a15bc2b70499 0x6944c48971159e 0x31040468cb50daa 0x2e4447e408d834a) (w 0x1dba0d2c97f11d6 0x4e40178e6502ee 0x1a9c55182c91382 0x23640dc8a2f05d2)) (q (w 0x186c4294989935e 0x25e45f988fa935f 0x22324e6c2ab125e 0xaac44649ef8306) (w 0x23ec3dd8998958b 0x3ec42e4b7392f2 0x23f2608c4e30a12 0x1abc555897f0afe))) (q (q (w 0x1174251864d1822 0x9b43238a610d0e 0x191e5b983570c3a 0x271c38586b50349) (w 0x20bc289883e834b 0x69430e86470012 0xd5c4e683b90716 0x144e01f884c834b)) (q (w 0x62c0c98875034a 0x6961c3808d032e 0x21a44c4803f11f5 0x3ac4b9438792f2) (w 0x348c32788771312 0x64c1c3818b0da2 0x3ae1ab855b19d2 0x29a2323cbed11e1)))) (q (q (q (w 0x33a42ad86471312 0x191e0c9818b032e 0x193c4178fb71079 0x35ec6b280eb1646) (w 0x65c60786470946 0xe1c1558d130316 0x3b042ad8ce90326 0x62c0c9851306ae)) (q (w 0x20b2075c08d034a 0x6960cb8193135e 0x21a21c3c18b1119 0x212a4d7c8450c36) (w 0x3f7430dc86f0c36 0x2fb60cb818b0326 0x128c1d985130c8d 0x187436a8a610e3e))) (q (q (w 0x62c2ad87130e1e 0x64c4d78c390326 0x6945f681970316 0x30c2075c08d01d6) (w 0x2f3c6d681e9172e 0x7a45138c25058a 0x191e61a8c30834b 0x27cc01083cb1d4d)) (q (w 0x153429d801d002e 0x26be13082c08a77 0x2d4e578869f16a5 0x2bc45f6c69f1341) (w 0x29ec7ea82e295e3 0x30467688c35058a 0xe1a616c5091291 0xb147cd4ce9811a)))))))) (q (q (q (q (q (q (q (w 0x1b2443c4c119822 0x1874343864d1556 0xaac4498aab938e 0x2edc0cf8c111872) (w 0x21dc15583b90716 0x193439988929823 0x30442a985871a46 0xe2c0c9818b032e)) (q (w 0x144c1ab82ab0772 0x1a2a608c1930316 0x34963278b551c42 0x67c6bd8d9f14a1) (w 0x21fa528c55b0556 0x349452888871202 0x6bc0d8879d0fe2 0x2edc2d286ef1712))) (q (q (w 0xe6c689855b1826 0xaac1dc80eb1822 0x33a40cb818b10ea 0x144c0c5887706ae) (w 0xf2289c18b0326 0x9f411f403d807e 0x1c3c370889294a3 0x144c0c581931872)) (q (w 0x277c20d88869713 0x209401e883e8837 0x2784251841b106e 0x187436a864f14c2) (w 0x62c389870f1cce 0x30e40c981970ab6 0x2e24760818b0326 0xf6075851319d2)))) (q (q (q (w 0x2b82075c10109c5 0x694483441b807a 0x19346d98cb112ca 0x23cc1dc86870716) (w 0x187420d8861007e 0xd5c45989c715ca 0x25ac4b882ab0dc2 0x310401e88df011a)) (q (w 0xf6c6fd41a5807a 0x3e1c35986b50c12 0x17245aa861d0e16 0x1ad460d45138da2) (w 0x2592385cb910afe 0x1c2c4b182210a26 0x218401f838511e6 0x69438a83570836))) (q (q (w 0x237c046896b0556 0x69601e8c41007a 0x25c43708c410e1d 0x30524e3c03d034a) (w 0x193c2ce81e5183a 0x18745aa8b329713 0x25ac15589c70e2a 0x23401e82db11be)) (q (w 0x271e0808eca811b 0x23ca599c54b1075 0x154401f8713011a 0x69401e841b10c2) (w 0x15440838ed4807b 0x2e0408e8c64811b 0x2f646428174834b 0x2e4666785348837))))) (q (q (q (q (w 0x2f660b1816105d1 0x6e45178b8f11b1 0x30461638a2e971f 0x305603a83d31745) (w 0x3962137c55104dd 0x29ea60dcd07186a 0x341c3ae8c1b1382 0xfc44e54c1b986a)) (q (w 0x11c5914c658ca2 0x6e43188a4f043e 0xe0c2a8841a8c63 0x18c44f38877109a) (w 0x224c60989db1896 0x1f9c0cc8beb080e 0x1e543de818b0b16 0x67c76086ef1722))) (q (q (w 0x1cec33d8193026e 0x3712527c581007a 0x1e447dd4beb8e76 0x6d470887fd0432) (w 0x32164f08a830cba 0x86406681bb059d 0x32142ce85cd0d52 0x1341da83b31312)) (q (w 0xe6c4f084ef09da 0x26265f2885c859f 0x30725f2c5090835 0x304c36e8a13059e) (w 0xf452784d117d6 0x4dc0cf8ec10b02 0x303c4c942cf8cf6 0x1a742ce8a829427)))) (q (q (q (w 0x113c2d58a4f836a 0x16ca642c4531816 0x113422485ab149e 0xb3c5f58c850b16) (w 0x1cec509867b1d82 0x279a167c581007a 0xfa44ed8a470c62 0x16ce2148137033e)) (q (w 0x262443b838317c9 0x16cc1fb863113ce 0x1f4c3ea87ed1896 0x1bbc2c585250a6a) (w 0x284c33d81371d82 0x62c60984310852 0x160401e873b1b8a 0x28d22d9c2cf0326))) (q (q (w 0x16cc234846d13b2 0xf439d82cf1b8a 0x102c46c42cf8b02 0x23ec4e689490372) (w 0x9bc046850906ae 0x102e370886901f6 0x7dc35485a70431 0x1e4c3c88c1b0682)) (q (w 0xfb433087f50ffa 0x13b4277804d182a 0x21721a0c62304fa 0x21dc76a85a78a12) (w 0xd045c785b393ce 0x1d8c6918a610772 0x13bc026840b0556 0x2e44268851109da)))))) (q (q (q (q (q (w 0x1c5409b819f0dde 0x162c292818b0dc2 0x144673f898a8683 0x230c434808d11f5) (w 0x114c2278a610c63 0xd06288858b0682 0x20522d3c26f0b4d 0x1c442d3861d01b6)) (q (w 0x87c0238b8f06ae 0x16cc1558a950372 0x62c61c85a78dc2 0x1d241a083870946) (w 0xb3c2c0803d0da2 0x18c22d9cec10326 0x16cc250844d0892 0x1d240c98ec10682))) (q (q (w 0x160401e86d1059e 0x3ec5238c2c8683 0x1d72205c8690816 0x35ec60a84ed09a6) (w 0x102c69185a708e2 0x162c29285350fae 0x4dc0cf86ef0316 0x30b2205c4310852)) (q (w 0xd0420584930932 0x1b440c982cf0e92 0xb3e7608581007a 0xd06272873b0ac1) (w 0x185c6fa8eeb1821 0x21da205ca61152a 0x2234205884d011a 0x156409b819f0f7a)))) (q (q (q (w 0x1b443a4855d0aaa 0xb3c0c983410a22 0x102e7608581007a 0x102c446862114c1) (w 0x3b0416783410aba 0xb3c2c38581007a 0x41c1c18b9c859f 0x313447e440b8aa2)) (q (w 0x2a02250c1af0372 0x9ba167ca69059e 0x9f432e45a781f6 0x1a7c4d585b38e36) (w 0x171c2d086088c63 0xf3430e81af0b8a 0x1ec59c868d043e 0x30ca156c407055a))) (q (q (w 0x291c03a83ed09d2 0x1a7c38d827d082e 0x133c27183cd1356 0x20560d78cc68fdb) (w 0xfb43518ee309e5 0x3ec42648c39342 0x27363e288749313 0xac269806d0e99)) (q (w 0x35b43e784ed082a 0x14d65c8853507d2 0x30c6db82090045 0x16fc799885707c6) (w 0x17b42d084e91526 0x67c4378865121a 0x1fb444944e987da 0x36da3f6c0fb0e76))))) (q (q (q (q (w 0x30c43c8c1f0412 0x331c7998a930b7e 0x224c44385ed0b42 0xfb403a84e90fda) (w 0x14d42278411082e 0x64c0c586ef0b16 0x18d47608197033e 0xf439d8a13059e)) (q (w 0x205410f40c38b02 0x1fb61f6840d10ca 0x18c44f087a3024d 0x13cc34f86a309a6) (w 0x304c62587ed09da 0x18c63fd8a1310de 0x87c0d78cc7110d 0x10344498c131896))) (q (q (w 0x1fb6509863507da 0xf347598dfd0825 0x13b426784d309c6 0x1dc431880fb0fda) (w 0x126c3de87a10f82 0x64c0c580c30926 0x18d47608197033e 0xf439d8a13059e)) (q (w 0x6cc10f40c38b02 0x1c7c5418075076a 0x62c0cb886f09d2 0x268427684310326) (w 0x281c5be41b389a2 0x8640d78cc71216 0x3a543fe879103ee 0xe6c1da8b230cba)))) (q (q (q (w 0x1c7c38d89e11506 0x64c0c581970366 0x1344d084310c6a 0x1b7426884ed09de) (w 0xb3c06188930367 0xf439d8ec10316 0x1dc431840c38b02 0x126c0d987bd0f42)) (q (w 0x3f5c2c5886f08ce 0x62c06185250aa2 0x3b040cb819f0326 0x1cec50982cf0c6a) (w 0x62c43f8581007a 0x30e0c5888d0a12 0x8e412c8ecf074d 0x1ff43e387a90c66))) (q (q (w 0x13bc4d086610fea 0xee421884d104fa 0x149422987630a6a 0x128c6b2858b14c2) (w 0x67c0c9818b0dde 0x21fa0d9c2ab032e 0x14d60c584e98a12 0x1d2438a86e10366)) (q (w 0x160401e86d10cf6 0x169476080c31cfe 0x349a061ca81059e 0x1b141c283830c12) (w 0xe2c39b8cf90d5a 0x1d8c1dc864d0c3a 0x22341558d2314c2 0x101c426855110ea))))))) (q (q (q (q (q (q (w 0xd043a486e10aa6 0x62c0c980c30b0e 0x160401e86d1059e 0x30e540818b09d2) (w 0x289a0d9c01d0791 0xb62167c16302c2 0xcd4443434181ca 0x33d4513460990f2)) (q (w 0x18ce72284e88c63 0x198639d8e451125 0x9c41ab8cf51f65 0x21342a88a630e1e) (w 0x21cc44288890326 0x30d409b86e1033e 0x1cec1628a7b1c8a 0x19844678e451126))) (q (q (w 0x1c8413d8b1a8cc3 0x137c538839706c6 0x197226fcc0f1826 0x26846c381f30d56) (w 0x1c844d5812504f6 0x83c1cb89bf154a 0xfdc330867b0186 0xd1a1fbc67b0cc2)) (q (w 0x21cc44988790d92 0xeac2a88a628cc3 0x21cc43c8661109a 0x62c0c988930e76) (w 0xfdc2c084e505b6 0x224c39d863c8cc3 0x221a31ec6610316 0xcd407d8147154e)))) (q (q (q (w 0x21e4426808f0652 0xcd60c9818b1a96 0x134c3c7875b024d 0x268446184f30096) (w 0x62c30483ed197e 0x4dc061820f0c7a 0x21e21fbc53507ee 0x9416e46098652)) (q (w 0xb761f482dc8c7b 0x186a330cf2d1861 0xd5c3b186e10e92 0x16043688a2709be) (w 0x149461a80c3041e 0x29c426461b8b16 0x198430d8877065e 0x4dc52383ed07de))) (q (q (w 0x128c2c58525186a 0xfdc0c58193111a 0x7b413446ab8186 0x10c16c861b0eb2) (w 0x288c4318867058a 0x3fc07780fb13ce 0x223425186ab01b6 0x67c17f8c350326)) (q (w 0x3be0c583f7026e 0x18f207fc6090185 0x28840a3887d021a 0x2214443808f0f7e) (w 0x67c6a5888910f2 0xfb41f480ff026e 0x162c29280c3148e 0x64c44689890946))))) (q (q (q (q (w 0x14d41fb818b01de 0x30d425784de81df 0x224a07fc2c514f6 0x1cec34c43f79a5e) (w 0x21bc25b8669057e 0xfdc2a88fd71046 0x3ca21fbc5ff0dde 0xe5c07f89ff1356)) (q (w 0x3d040c5819907ee 0x4dc061820f0bfe 0x3fe0c9840701de 0x1b8430e87490e25) (w 0xd5c1db87630d1a 0x19842c58a270a4a 0xb1453d888d0946 0x30d409b85810da2))) (q (q (w 0x12be0c980ff0316 0x1544053c32f014d 0x283a26fc86911f6 0x2194047832f0be6) (w 0x21da304c80710aa 0x291c1f68609014e 0x137c251858b0a4a 0x62c0cc84af13ce)) (q (w 0x3bc061819301fe 0x66419a83f6814f 0x29c07780c30316 0x3c7443c40ff8326) (w 0x3ec52383e707da 0x128c2c58525109a 0x64c07f818b111a 0x14d407780c3014e)))) (q (q (q (w 0x3be2158902814f 0x260207fc11f1c8d 0x39aa19ac60f1196 0x32521fbc60d0c1e) (w 0x2d7c257c79904f6 0xf5a26fc3351196 0x182620a84110056 0x13ac1f68ba50611)) (q (w 0x1ebc3fa8bf90c12 0x15642ad8d8f0f32 0x1e4a30dc4a30aaa 0x1ebc6c7463d871a) (w 0x13942b046618c12 0xfb471684de8d57 0x19ec39d8ce7110e 0x784117475b8dc2))) (q (q (w 0x101c2e48b5f0c0a 0x2ef40928c308ee3 0x19c439b838b060e 0x6bc3b888870d8a) (w 0x289c17182b3005a 0x3ec137876314ce 0x352c426808f0aa2 0x21cc3ad888d0326)) (q (w 0x67c06186d1110a 0x15642ad8553026e 0x29c2c3855d0aaa 0x21323b8c2c50dc2) (w 0x21dc0c9832f0846 0x29c2ae87710f53 0x134c75747718186 0xfb458e8c310f8f)))))) (q (q (q (q (q (w 0xdf404d81748fdb 0xf3430e8f6b08aa 0x17cc68885c11e62 0x6bc3f688870b42) (w 0x1d8c51382e3005a 0x3ec697888d0c36 0x21cc0c9884d0aa2 0x67c06186ef1112)) (q (w 0x16142c3855d026e 0x1dc42d286e1014e 0x1f1c3a8409b858a 0x1054015807f0ec2) (w 0x67c1f68b1d0822 0x30c04d87a880ff 0x29c35580a70aba 0x19d414984c68137))) (q (q (w 0xe145338d950566 0x352c42685a7011e 0x21e444288730eb6 0x101c09b819f0b02) (w 0x156c2a981930dc2 0x161c2ae85550ab2 0xf8c0e980408567 0x51c094887d0083)) (q (w 0x352c19487bf011e 0x64c42680fb10f2 0x29c2ae80c30566 0x29c27285610136) (w 0x26e053855d09d2 0x1d72053c3ed1561 0x209a061c0e301ba 0xb1431842b39c8a)))) (q (q (q (w 0x18041ed842688ab 0xe0464e8a4c884f 0x186e36482d10646 0x18c635184e70b9d) (w 0x2a02355c3230845 0xf34506409b8136 0x187460085ab035e 0x28c23adc59d0e22)) (q (w 0x2441f47618c02 0x13347978a0e8ec7 0x1afa3b8c845065e 0x3dac1bd82d30c2a) (w 0x3e4a30ac6e10d8a 0xd1c23e853b04ca 0x1cec69789dd0aa2 0x19ec79c86350d92))) (q (q (w 0x14240e88008868f 0x94c479447d9202 0x259446f890712c6 0x17a44bf425392ce) (w 0x23d445a88f08a77 0x17a646988ed11ee 0x1d0c41684bf1079 0x236c25f89428f53)) (q (w 0x346429d47c78e86 0x23541f6811b1562 0x36b4484453b91c6 0x1ea429d84bf12e6) (w 0x1d0c2f487c70a0e 0x3f32129c09b04a6 0x241c4a083ed17ea 0x26c4b2803d11be))))) (q (q (q (q (w 0x20fc45a883c8a77 0x17a641b882d1062 0x201e1f683971b95 0x205647188d511b6) (w 0x3744411c18d10c9 0x215e0c6885690ab 0x17a429f881510aa 0x1d0c01f86d10a0e)) (q (w 0x20ba129c2530a76 0x37447e6453b8f52 0x259401e88df120e 0x94c28187a98136) (w 0x12e46f58ec884a7 0x154c749859913e6 0xd5c68989e1052e 0x1b8c36a8743163e))) (q (q (w 0x150c31a8cb30d6a 0x37ac369883090ab 0x240c47683ed0a0e 0x3afc42a88d51216) (w 0x32cc35a85030e86 0x1ea42a182530c6a 0x344c14b8e928da7 0xfb43aa48558e86)) (q (w 0x242c481883110cb 0xf344f9885511aa 0x1b4c57e850705e6 0xd5c35a86e30a06) (w 0x150c3a18b1f1966 0x94e12986350f52 0x1b4e567856d17d9 0x26844d684d30edd)))) (q (q (q (w 0xf5c1548dda8f53 0x1f043e587af095a 0x104c20a84490f32 0x21563698882895b) (w 0x26c01e8fcd1282 0x15a42b184ac90cf 0xf45998fcc916b 0x259443385090136)) (q (w 0x3ec441648678136 0x219c476c507119f 0x134464884ac9313 0x29e445a89a10d46) (w 0x248c4ba83ed00fa 0x1b4425f87c70a6e 0x3ee43a1867b0136 0x219c283853b1312))) (q (q (w 0x23dc25f8972895b 0x12fc44245378e86 0x18ec56788770e86 0x12b44f1870f0daa) (w 0x1d0c2a189890a6e 0x3a1c79b44ad90ce 0x219443f44bf8a86 0x3c246fd4537879a)) (q (w 0x14ec29b88868a77 0x1b545678875097e 0x3cdc75f86b30d6a 0x141c25686351a56) (w 0x12b643387430a86 0x236c47586d310e9 0x12b43a1869111c6 0x1eaa25fc86704a6))))))))) (q (q (q (q (q (q (q (q (w 0x384c6f987a90aa6 0x1c2441286d30b3a 0xbfc41b883f107a 0x141c3a1803f0a86) (w 0x12fc4338253095a 0x2e9c3ae8e5c84a7 0xcd470883d31922 0x11242ce8e1316be)) (q (w 0x18ec0c688628c77 0x1f445e886514f2 0x2172348c4a507da 0x208c3488709831a) (w 0x1b4425f82530a7e 0x219c2568743007e 0x209c29b882284a7 0x1b541798acf10ea))) (q (q (w 0x34ac79b8afd0d6a 0xfc28382530c6a 0x219c3a18543095a 0x26b2129c8670a06) (w 0xbce1dc817702f6 0x378426885651341 0x18745308687093a 0xd5c1ac83630e22)) (q (w 0x220c256c2ab05e6 0x25944b586e1123e 0xbcc44144bf8136 0x12fc2a8886106ca) (w 0x26c4b2896b0556 0x1d2446f894111e6 0x94c368809b007a 0x14de5548882897f)))) (q (q (q (w 0x220c503817f10c1 0x20ec73789070a7f 0x237c25f8c470136 0x1b4404d84e512ca) (w 0xb144948ee0897f 0x1b845728cb111aa 0x37b446588eb0c9a 0x236c46988e711c2)) (q (w 0x12fc1298543112e 0x37b43dd884a8d23 0x141c41e8845105e 0x2e244a747a98a86) (w 0x1c2c3dd8c6506b2 0x23c44a18a950372 0x150c0cf87a91292 0x25e431d8b728f53))) (q (q (w 0xf5c0dc88768c77 0x7ac018875d0f66 0x18ec155821d043e 0x219453c81830892) (w 0x12941f6807d117a 0x1c2c06e89688c77 0x23c44a182ab1422 0x1ea431d89171292)) (q (w 0x150c12986910a22 0x274c658463b897e 0x34a46f6864d1096 0x211441588370bd2) (w 0x63442645e9907a 0x17a4385c1830d23 0x94c31d803f0a0e 0x22322f4c4bf0a86))))) (q (q (q (q (w 0x1ea64cc863b8da6 0x348c60e824f1f19 0x193c23c851316aa 0x209c37084ac8a27) (w 0xaac289819f1096 0x18642838845105e 0x67c2d285430dde 0x12b42838836895b)) (q (w 0x45444e8cb0895b 0x2b94558887511aa 0x2d42289c8970a86 0x2bbc2ea869d021a) (w 0x23ac40a864f118a 0x144e1f688e70a26 0x21dc0f581b71c11 0x22341558adb043e))) (q (q (w 0x219453c81830892 0x22f428984a500fa 0x4dc19c85a507da 0x12fc2f484ad0da2) (w 0x60c43f451384a6 0x94c25685130c33 0x2092256c5e9097e 0x17a628385139456)) (q (w 0xfc38587ab807e 0x23aa256c4bf095a 0x1eee47388e11792 0x1f438584a1043d) (w 0x1b444bf85071096 0xfb43dd87a90556 0x94c25f84ad0e7a 0x964445883c8943)))) (q (q (q (w 0x3074226864b0a0e 0x37b423c8b551a46 0x1ea415584a10c9e 0x1bbc1f687bb094a) (w 0x12fc256873d04a6 0x307470a83be8943 0x188c3108bc90ba2 0x253c2ce864f1846)) (q (w 0x236c4a489471286 0x12b439e82530942 0x11343cc43bf897e 0xa9c3c58b550d16) (w 0xe6c1cb8d5103e2 0x1a7402589b30722 0x231457785d5183a 0x239c47584790c9e))) (q (q (w 0x12861f688d711ca 0x12740f580311c11 0x219453c8adb043e 0x1ea61f688bd00fa) (w 0x16944cc82ab1cae 0x128431d87bb894a 0x5940cd463b8e7a 0x49c29880c50196)) (q (w 0x1dfc3e9825b04ba 0x10d43d0864b0eea 0x3074691844d03d6 0x1ea468e8aef0baa) (w 0xaac23c864f16aa 0x1eec3698dd10c76 0xfb42508511094a 0x169439e809b0dde)))))) (q (q (q (q (q (w 0x12a4059821e8197 0x1e6432587cb04b2 0x2d54691844d15ee 0x253c32782ab183a) (w 0x236c48b8949128e 0x1cf41df85a50196 0x94c04d86ef095a 0x60c44340b3897e)) (q (w 0x2cc283883f0197 0x65425440b3897e 0x1a2c31087990f96 0x142441d41278d0e) (w 0x3df20b2c09b0166 0x26c56e4253820e 0x2cc281816504b7 0x5961c18bc28167))) (q (q (w 0x2ac212ec7731095 0xb243a843bf96fa 0x1c5c0f886a90f16 0x21544eb44a19c9a) (w 0x2cf2256c09b0953 0x12b44dc44bf9782 0x17e47e644ad8136 0x12b42548fcc8a63)) (q (w 0x1a0403f44ad8136 0x18ee04d88a68c43 0x30a2325c09b153a 0xd043a8471789d6) (w 0x21842698c170f16 0x38c44d089ad1186 0x32c439682410aa6 0x1b8445988cb0c9a)))) (q (q (q (w 0x275c04d89070d92 0x241c10782f511e6 0x34e444143418136 0x25ac325834112e2) (w 0x2cc0cf883b095a 0x21821a0c09b12c6 0x2e2c5c3464b84de 0xc0c4d68b3d09a2)) (q (w 0xdbc25f4773872a 0x259c0cf8b5f0ee6 0x258c4b589d718ca 0x20ec25687490e2a) (w 0x26b23bac6d10136 0x1cdc086877f8aa6 0xda3d0c6c9062e 0x1544533871104c6))) (q (q (w 0xeac441817f10c2 0x19340f087a11416 0x18144a088cb16be 0x258c45980b30da2) (w 0xbd4284809b0dc2 0x1d243ba89070652 0x20ec25686d10682 0x323201bc0b30136)) (q (w 0x3b443cb875901fe 0x1dcc5af42f5871a 0x26644a7899318ca 0x1c5c50d4341872e) (w 0x173a256c64f1792 0xda38bc69d09d6 0x91c5d447738a0e 0x91c0a847758e86))))) (q (q (q (q (w 0x20bc6d081518e86 0x336a3d0c82b1916 0x301c1dc82510062 0x278c30e83571802) (w 0x212a3d4c5431a6a 0x28dc5de87a9095a 0x20f43d088451916 0x2cc1078b1d0ee6)) (q (w 0x1dd2256c037033e 0x42441a477582a2 0x32043648d788f43 0x1eee44f88d10dc2) (w 0x1dd63a182470eea 0x141c41386d30e49 0x12b401b80b30eea 0x19342818d288eeb))) (q (q (w 0x212c39e8ae51962 0x1dcc41e882b1062 0x12b625680370a86 0x2d523b9cd39104d) (w 0xfcc6a88df5054e 0x2f246328afb183a 0x1f1e1cd83910c9e 0x141c3b9c7731089)) (q (w 0xde01b8775095a 0x3f344b88d7511f1 0x372a256c09b026e 0x1dd608d83971ce2) (w 0x1c6c1f986a11db5 0xe6c1c88afb1396 0x13cc77984ec8f97 0x38c73b47d38b9a)))) (q (q (q (w 0x18c41f984a11aa2 0x167438c8afb1396 0x3342250c39b0722 0x196c1fa8c170222) (w 0x1c846098aa3143e 0x12b2318caa31c02 0x1e2256c09b0a96 0x1e63a1894f1156)) (q (w 0xcd445e8e4b18d1 0xb6c16283f500f2 0x140c66e8743048e 0x1e601b80b3095a) (w 0x22aa19ac3bf11f9 0xcd40a888d1014e 0x1d0c281838d00f2 0x167472680b3095a))) (q (q (w 0x2ba47504079806e 0x6ac0d4889f11a2 0xefe2818df8814f 0x1c863a1824705b6) (w 0x29c1dfc151077d 0x4dc272838b00f2 0xdc2568743048e 0x22ac0a840798166)) (q (w 0x140c6cc84bf066a 0xdc25687430236 0xefa03cc0790166 0x1d0c12380790f76) (w 0x1e60598037095a 0x23d45848c610e41 0x54464089e315ca 0x91c03c88b712fe))))))) (q (q (q (q (q (q (w 0xdc25687430a86 0xfd47ac40798166 0x54627789c109a6 0x4443ac813904d1) (w 0x1f4c2e983f302a2 0x16743ba8c0f0f96 0x251a0a8c39b0722 0x91e38c84a11196)) (q (w 0x54400080e30505 0xef43ba8247181e 0x303c31841518a06 0x6546718808848f) (w 0x1f142a182470aa6 0x31720a8c3bd02a2 0xfc348424780e6 0x83c0a8874310ee))) (q (q (w 0xdc25680790f8a 0x1e43e288850166 0x38c3ac4079806e 0xfd41728ed101ba) (w 0x54658e82c50766 0x2bec4e583f319a5 0xa0e269897684d3 0x41213fc0e304fd)) (q (w 0x9a2082c2c901ba 0x272c1f9810504fe 0x1d6a082c59d1c9a 0x9a62a88383020e) (w 0x9fe1f688bd1bcd 0x337401b888902a1 0x9a44db4151872a 0x1454354433591f6)))) (q (q (q (w 0x30d41668e8d170e 0xf543d6874d09a6 0x301c1f684470062 0x18745588b051802) (w 0x167404d8d350e7a 0x319458e8cdd0a86 0x634134886e877f 0x9a619a83bf11fa)) (q (w 0x9a437085030681 0x26c66e839502a2 0x54603c803704b6 0x4143268cb107f1) (w 0x4140c18888820b 0x2cc107873d15ca 0x29c56c80370a86 0x4dc12d838b02a2))) (q (q (w 0x34d2082c4e5006e 0x9a649d8c930c3a 0x278c43b861b10f1 0xe2c05381830a86) (w 0x41456c84e5026e 0x2cc12d826902a2 0x357c05e40a7806e 0x21cc43c88091962)) (q (w 0xee414b8183032a 0x2b947c88357044a 0x1b8469a873d13c6 0x366456c81058a86) (w 0x29c01b807904b6 0x2c7413487a882a3 0x46c25f8457021e 0x23f43558bc2844b))))) (q (q (q (q (w 0x5441128105122a 0x2cc107825b014e 0x2212053c079006e 0xdc05381058306) (w 0x546690892e814f 0x83c44688890f8d 0x8960a887750f8a 0x184c0938bff1eb5)) (q (w 0x307457d8c3707e6 0x31945e48ded1366 0x26c112888d0c9e 0x5443ba87c5041e) (w 0x1e405387c5110a 0x2f1201bc0b3006e 0xb6c2728971068e 0x150c1258f3680f3))) (q (q (w 0x1e4053c67b1e72 0x26c56f40799f9a 0x5f444e8736824f 0x3a943c688c30aa6) (w 0xe2c1f682f3054e 0x1a3424e8b8282fb 0x33e43c6861d1186 0xd8c77588611d4a)) (q (w 0x5f41ab83b106ca 0x241c36488830732 0x259c0cf820f024e 0x17ea093c6e10136) (w 0x10442d417d8136 0x206c04781470252 0x218428b8329030e 0x1064fd888302fe)))) (q (q (q (w 0x5fc430838519f1 0x10450586431106 0x2504093817d120e 0x25ac4b886e10a12) (w 0x26c03c88b31076 0x209a020c0b3006e 0x49e1ca80798a0e 0x20c43648e7b0e61)) (q (w 0x34d439e86410a0e 0x49c72b817d8dc2 0x49e02080370716 0x20c2112c9c500f1) (w 0x20ac112817d1416 0x395c69a85070c86 0x10601b8041024e 0x1c74093c69d1189))) (q (q (w 0x15b4413417d8c9e 0x26c254883a844b 0x1d0c053424b8082 0x26cc38b8a1a814f) (w 0x141c12542698c9e 0x1e643148b54866b 0x7c46a8878b054e 0x2bbc2ea804b03e3)) (q (w 0x193c60e83ed08f2 0x1dca1a0c39b0722 0x2cc12580a7066a 0x30ea020c041006e) (w 0x20ec479832f0846 0x92e04d80b30082 0x193c46286110681 0x141c125433582fa)))))) (q (q (q (q (q (w 0x1bbc5158cfc8683 0xe5c0be43478136 0x2bc20bec845068e 0x3c0c30d884b044a) (w 0x140c41b817d1062 0xd044158845105e 0x2cc020824b014e 0xecc5134041806e)) (q (w 0x152c4b8417d9b32 0x59e36881668497 0x38c26884750fb5 0x1d3c4d68aef0226) (w 0xb140be8b1d19ba 0x5f645e83ed0236 0x3aa432085771319 0x150c4cc8d350e7a))) (q (q (w 0xa9c3528d3e8683 0x193455588c518ce 0x21ec4398cb11416 0x278c572835707f2) (w 0x22f42d285430e7a 0xb1c7d443bf8306 0x60c1df889287ab 0x29c04d817d0682)) (q (w 0x3f3a0bec20f04b6 0x96c0be83418306 0x5f601b80b30082 0xefe1e880730825) (w 0x346c3e283351119 0xec469243d182a2 0xf543ab8d3f0fce 0xd8c4f58b548763)))) (q (q (q (w 0x1a744d983b1054e 0xf540f885d10d4a 0xcfc3bb43b18c9e 0x37406782e51eae) (w 0x3c82001c0030592 0x8de11b829f18e2 0x8dc1d88503128d 0x2c2c1f884e70006)) (q (w 0x83c2d2818d15de 0x30746338d1b0f8a 0x303c1d840038c9e 0x30741f884eb046e) (w 0xe6c0f8433f8c9e 0x3dcc4d985690763 0x17542e7869d0c22 0xc08883d5067e))) (q (q (w 0x22343278c67183a 0x1f1468d815107a2 0x169410786ef02fa 0x2cc01b825b014e) (w 0xefc3a840038082 0x11d42b88b870fb2 0x13cc1ca84d10c1e 0x12fc3a788ff15de)) (q (w 0xfb417f811b163a 0x287448a417d917a 0x21dc0c6884d0d56 0xd0404d817d0306) (w 0x3bc478433f84b6 0x130421340ef8a06 0x29b21a0c8f11022 0x19c0ca8341020e))))) (q (q (q (q (w 0x2bbc0c6814107ce 0x304c0f8434181b6 0x13ac11b8e41181e 0x7c63278c1d07e2) (w 0x26cc2b483910761 0x173c34e86111ee6 0x3bc1a081f10baa 0x193c19a8c67183a)) (q (w 0x1f143ba8151111a 0x83c3778003067e 0xdc12d80a70b4a 0x2592001c0410166) (w 0xc41f809b0a0e 0x192a01bc0030196 0x31ac171835706ca 0x26c4b181b9058a))) (q (q (w 0x374c0bf83768083 0x1a9416581e30772 0x220c4948aa9072a 0x3aac15589670dde) (w 0x3f344b886e10082 0x26c46f8963007a 0xee43118d3a8083 0x3ec13783570afe)) (q (w 0x11c4b3817f10c2 0x2a5415581b9043e 0x2ce370888312c6 0x241c059853f11e5) (w 0x3f342e4883b0082 0xf44b88eab006e 0x26c56e809b11be 0x2ce04d85f90083)))) (q (q (q (w 0x104077c7150441 0x241c29f80370136 0x104599809b0166 0x26c57040418136) (w 0x54604d8d148167 0x5dc0bd82dd09e5 0x247c2d383570772 0x7c604d896312ce)) (q (w 0x307c27184d71375 0x7c414b822b0066 0x9404585091282 0x3aac44187bf10b6) (w 0xca41008a210bfa 0x3ec0a889071542 0x1b8405988610aa2 0x2404d804112e2))) (q (q (w 0x26c01b80ef006e 0x28b465483068067 0x2184046897081df 0x23604d80330166) (w 0x1c541cb85af0e91 0x241c197883b011a 0x21843558423007e 0xdc36880330166)) (q (w 0x2ec2019c0410136 0x2bcc01b4041872e 0xca0a8c033011b 0x215c41841f18a0e) (w 0x9be3e2869084b7 0xfc16ec70b0a25 0xcc0f881510e86 0x7d40558828866b)))))))) (q (q (q (q (q (w 0x2ef41ad816302b6 0xaac1cb84791a26 0x20dc4128845068e 0x1bbc416883d1082) (w 0x108c1de833505b6 0x7c436882ff066e 0xaac445415b82a2 0xcfe211870a83eb)) (q (w 0x54417f833702b6 0x1eaa0adc6d103e2 0x144a1a0c84b0e7a 0x7c40a886d10816) (w 0x23ac39e8f5c86cb 0x1c2a1bbc89711aa 0xec60a88365007e 0xaac03e8165185d))) (q (q (w 0xec439e8999129e 0x150c01b86d106ee 0xcd401981f102a2 0x9ba0adc36502b6) (w 0xaac4db41658706 0x5cc384807d043e 0x27340b28be3035e 0x544368836502b6)) (q (w 0x56e19a803303e2 0xd020b9cda70e11 0x634429426f8e16 0x7da1d8c10706cb) (w 0x1d743c781df04f6 0x11e46158adb0eb2 0x44443188690556 0x144403e8141031a)))) (q (q (q (w 0xec40b9870900d2 0x36c083826f0a26 0x17241de833502b6 0xcc0f88151006e) (w 0x227a0adc0330a06 0x5ce00d81ad13ca 0xcc28382db068d 0xe5c07741df82a2)) (q (w 0xe9403c803281df 0x43457c41f183be 0xc8c1008f0d104e 0xcc01b85071062) (w 0x7c40ef815b02a2 0x60c1c1869083bf 0x7c44f18ad883e3 0x77c0a880330a86))) (q (q (w 0x1ff4153865c84df 0x1e2c3c88d130f26 0x9ec68781f306ae 0x13c16182cb0c1e) (w 0xc2c1838c290ad2 0x1041cb89bf1b96 0xdc2e4811b04de 0x77c0ad820f02a2)) (q (w 0xc8c3668dce84df 0x278c5fe8914854f 0x2ff443c41f183e2 0x9bc0f887c502ca) (w 0x56c0a880330a86 0x804153403383be 0x596083870a82b7 0xce0a881df0066))))) (q (q (q (q (w 0xf1a0a8c7071a85 0x178c2f080f70412 0x1a1c5ab864d1036 0x16840a887110c3a) (w 0x5dc6b841519166 0xdf41dc820702f6 0x77e1ab838514ce 0x216a0f8c0c51861)) (q (w 0x1cdc07b85531cf2 0x138c326881b0d7a 0x16dc3438b571416 0x22cc388861d0c86) (w 0xcc2d08ac70136 0x3de37080370d8a 0x54407b81df1105 0x2b1c45980b310c2))) (q (q (w 0x3aac155863b120e 0x237c00488f3007a 0x1b8436280330b42 0x3de01b809b0442) (w 0x3dc07d80b310c1 0x26c01b80091882 0x1af4655871081ef 0x16f417d41518d6e)) (q (w 0x4ac1e441df8e22 0x293435f8ac7169e 0x1b3416883250dfe 0x168448389c71b26) (w 0xcc298826f9166 0x1fea153c09b006e 0x2aa46a98ba51706 0x12544418123072a)))) (q (q (w 0x18743468687093a 0xaac38a86e119f2 0xe0c153896b0e92 0x172436880b310c2) (w 0x9bc46f8967123e 0xcc01e894101ee 0x20ea059c09b006e 0x26c05980f795ba)) (w 0x241c1948fa48167 0x2447982210c76 0x17cc798809b1166 0x88601b80330b42))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1139537157682946135),(2,1182075622925584638699248678375628351238979588),(4,1139537711398584407),(6,8781695141208258961583),(7,1805979735667294212),(11,119860593524869),(14,119860593524871),(16,119860593524883),(17,702641815212294172),(20,30830818381368988665061396),(25,139103522725975),(26,846777897163235461),(27,139103656943703),(30,9445872499601592754263),(31,140754468380829),(32,8560329651539981819929),(52,391835709247488007),(59,490936345016475656),(60,15099740184),(63,255041945181172799619350069264),(70,1139534412863447127),(75,900812294652559497),(76,1080987069898621072),(77,139096341880919),(81,66498963782544987180384389),(83,1139543212245655721),(85,572007736318550042),(89,9335061417576002166871),(97,15089733919008555704326),(99,12080390196),(101,15435874329),(117,990907379897245849),(119,727947130258104000561237311528),(123,15033630816),(124,55617266207344130883035289),(127,14647106643980540108804),(130,15301640217),(135,34088551653395),(137,30239925461017),(139,14647012062339038109700),(147,554003234219024457),(154,117659959222405),(168,76473007690306338403164308),(169,619035913110468662295442718866),(173,1040435979809628329),(178,12147925017),(179,1008923974476701769),(185,70126220897290828708601910),(190,38084963779533401053650969),(192,10470162529),(196,631419243840446821342454792354),(200,1842034377115516977),(206,950360688592978068),(207,548888),(208,262474119626695511910847709250),(209,218259904036963),(210,119989355976491107170377732),(217,65894242622850079749456004),(226,10773132750418941878276),(227,10773348923201055662084),(228,10773348927599370608644),(234,828761848849604741),(237,810742502202318980),(238,1026915284316102788),(239,5132068668962635935038549425275028),(246,56628540227631),(247,17614360195764928077432756408097587204),(248,1033125767164584837124),(249,10847144907794660253702),(250,508946892819038233),(251,10847144912193109417990),(261,819750800968704134),(262,1035923583082487942),(272,9335061406580952997975),(273,900803498021822473),(274,684616968724733976),(275,2068969203979667413389927084244996),(276,1116962534630088791),(283,2576173062949718056368412178268207),(285,224307217989731),(287,311992928758686608703401328670),(291,454903699236659205),(293,1144037457097580569),(294,102266259734690),(297,1008905832333312025),(301,100066028355638),(302,1143996227424518168),(308,4685981958110806786071),(314,1278049),(319,17115798337295581894415631648070615044),(321,51682885181459),(342,5030631862141673035567899817091089),(345,684600475513184280),(347,8892168410377017901201),(359,51130982113309),(364,454903698095767557),(366,1278104),(377,3800421132487950204959),(378,144296839149656701945826493130459018575876),(394,490936345016475718),(395,855785096552431766),(397,571983915489803958286568579094),(399,9076653869361651949718),(405,9187518997881305768086),(406,616568495512473054213994610712),(408,633902377916621053003873984550),(415,139100570427417),(416,9335065910729195372568),(419,76470166468343782344917016),(424,1108009767241474203),(425,9445881518899099820187),(432,170158797678754987868579696304014959689772),(434,92369446043673),(439,1008859098928046103),(443,5132021626032217198904881237639208),(451,16107044961),(464,69825297080351),(466,69824827285535),(471,1026935627428962436),(477,80273342496835),(478,991299),(482,887298196832829572),(483,896305396087570564),(484,950348591616016516),(485,124804368744580),(491,1459221259950268420),(492,9335097462319832735945),(494,8560320698774204096645),(498,1026932878649892996),(501,508963389319012425),(506,55528894382125),(507,16107003984),(508,12214255641),(512,963883583378350214),(513,1076488417469587590),(514,1035945575462789254),(516,8523251547150365376551),(524,66498668616648501276983430),(525,564567156213756615689453674644),(527,277332120402588641210264829996),(528,85772107767832),(529,139100570427549),(530,30226798351064124178899015),(533,1031424932129874068),(538,15053020595190753755202),(540,923326993851793540),(542,932334193106534532),(544,77078319244940828349309135),(545,986377388634980484),(546,65894242622850078675615876),(554,18135916674773720695455750),(557,923346238124040346),(559,153825243944818340661019213899207897399302),(569,38387453479846891496267846),(571,631407152995754114171500994708),(572,572019280922140745),(574,9335092958718527348823),(594,4899495977),(597,101553901355195060925857864),(599,2555860942180513008015369606545447),(600,70125335395027397794472072),(606,8892253978219175354504),(609,633902376145341804362129260566),(611,4868332964281059952613237246247048),(612,1747451636101980164),(613,1071984270166769830),(614,1031423831812808851),(623,313080715180081920597080500675855549800514),(628,10268246046),(640,572025879535558743),(649,10470227992),(651,1008890439170834528),(655,8228238769199542075532),(657,9408852908469007302810),(666,10268450888),(667,1008859098928046118),(669,4787215711312213245700122248380584),(675,10846928735012546469897),(683,122408425186410819356295234),(688,139652338819167),(691,21104030036374498170841165133007650847),(719,76171182140351089174880404),(721,15436906723),(729,906210496653181138927253831743),(730,454896551404675113),(754,68726255394893),(756,15100772376),(772,11953940563712092479558),(778,2843689418449625819368372681184896697096282274),(779,62127776063527),(780,13422362649),(784,18777597042969886963020647366941409296),(791,13429734148748914294828),(793,689104075140694071),(798,14499618258134516482092),(803,232759023551496071958751133700),(804,1135039063399170220),(815,13503584177088541343790),(816,17614299425299583302691257629165535298),(819,364833905914200072),(822,3800421132487614603289),(827,1080995317645164718),(828,1144046262788145326),(836,4169450593401734242312),(839,98966314942516),(841,9445818463007429484711),(860,124809335308436),(864,1121523316177813670),(865,1139547059999326328),(869,42041926823505998320409206280252891284),(873,572013783363952671),(886,1144052860663316666),(900,109961632350233),(901,1277977),(914,123705259261976),(921,1153061708313116862),(922,125355601207437),(924,51683154124822),(931,2555860942180513008015369606545454),(934,1751936540138848260),(935,391858252256043033),(936,1769950938648330244),(937,1787965337157812228),(938,328801260268757017),(939,1751958533056086060),(940,1823994134176776196),(942,1842008532686258180),(943,7748447747163028619411),(944,1031448572972048548),(945,9334863232799689334808),(948,3318037),(949,3350805),(950,7932928714643804070023),(951,16321605477540953080250372),(952,5132043911068876561469307408482328),(956,3318043),(959,1004359347591520278),(961,3219749),(962,3252517),(964,3186983),(966,3252519),(968,3350823),(969,1769972931565568044),(970,14352044320389790793794),(971,1783483730447679532),(972,14499618272979467206722),(973,1819512527466643500),(974,1842030525603495980),(976,6678405983749633261592),(977,56631425687559),(979,860289795288826018),(983,3252549),(984,3318085),(986,100617462030469),(987,1646689),(988,3318087),(990,14942340130748496445506),(992,14610298737421724516418),(993,9408969982265559056532),(994,69824827088921),(996,2271892347914856037619194541916176),(998,3318097),(1002,3318109),(1006,3318111),(1007,80273342496875),(1008,756685010740740136),(1009,1026900988382969956),(1010,900800198816596040),(1012,1134987379439861884),(1014,255041944922837302949642936324),(1017,1143994578694602878),(1020,1080944183911415920),(1023,963850593599782998),(1024,819735405523927094),(1025,1035908187637710950),(1027,4685936913317500477465),(1029,609136625549358436973267959942),(1030,657604719426961424),(1031,92368641335345),(1033,70126220505421030774726681),(1040,8855337958878606598180),(1049,1835033),(1050,684627416702812184),(1057,77075773283475643096572054),(1063,9261305965378909757502),(1064,10940022809),(1069,1008886589873487968),(1074,3800421132488487018521),(1080,68726255132717),(1086,80273342496798),(1093,328789163828871193),(1098,633902377326298265033976938658),(1100,631425591586668718407550746814),(1104,2576128489248662452534512252690452),(1105,810728206269186100),(1107,1008859098928046133),(1108,32989308690452),(1110,1148557008704381135),(1112,9408924968812025708689),(1116,47833453633555),(1118,463918595274121235),(1119,1031445275041407124),(1122,495452590436966473),(1125,495452590638293065),(1127,11275534376),(1132,454900949786730537),(1142,15100870696),(1143,138548934582325),(1151,1491011),(1152,127008962584740),(1158,2576143349063638848935083852873732),(1159,16643981409),(1164,2150098844208105591415721020260358),(1166,5132068674705365723200650558799992),(1168,631424381885793091214239760504),(1170,1116962534630023193),(1171,8301958157414907936913),(1172,47832447205407),(1173,17614360195764021198591594200123359236),(1174,8560329705973257527462),(1176,9408915964911775596741),(1178,1116972980930379896),(1180,62129655382077),(1182,77380144857964065217847501),(1196,981902380337037398),(1223,1148541615004549255),(1227,1157565307067269232),(1232,463922444504809545),(1233,6936804533563372576901),(1234,69827377741886),(1235,572025877991710751),(1236,779213455781740692),(1238,463922444504735766),(1239,1080967826297438376),(1240,1071984270166614182),(1242,314470321470415540720478142508),(1245,8117549263472565567628),(1246,67624126308374),(1248,51682885394454),(1249,34088551882774),(1252,69827377725500),(1253,60480052568134),(1254,756674562225405977),(1255,12950091770787864870978),(1256,1116958681976946713),(1258,633902377325933420680353144854),(1259,10268442696),(1263,100065826373686),(1264,69827176415287),(1265,1148557008301686972),(1267,84122639171612),(1268,1112492474403037332),(1269,490925348289396781),(1270,30240126828564),(1271,16107044889),(1272,262470492037476332793191841836),(1273,125908712800453),(1274,103366442524819),(1275,896315842521899142),(1276,9408695262688423854230),(1278,631423775873356776761120276630),(1280,6825997952930667626524),(1281,123614657439076978249580550),(1282,105015844151461),(1283,1139511323186667673),(1284,8892344050210917433480),(1285,1148522920622260386),(1287,76473118411300978417803400),(1289,17046528094),(1290,950360688727212182),(1291,77075773324008039138902151),(1292,140204712927420),(1298,563017030140600349),(1299,32989040254996),(1300,14362091606),(1301,10200784920),(1302,69822679760934),(1303,454896551270432809),(1305,68725651243059),(1306,572010484829143110),(1308,10201341976),(1309,13540387581146570522690),(1310,2271904730338006202848682145497134),(1311,90712930852902),(1312,108307264643142),(1313,34088551882790),(1314,9445881522749001547998),(1315,66496380738436621734060102),(1316,391843405828882440),(1317,76171182117838041390874820),(1318,1139514621721690274),(1320,311994441502403637526588129310),(1321,115461875466333),(1322,310770916827136005),(1323,563012082606932016),(1324,1144046262788145329),(1325,32989040255012),(1326,67627213692964),(1327,828762948898160788),(1328,62129655382057),(1330,7674768858908179153032),(1332,15301640289),(1333,9224412492627606724791),(1335,10773389486384832880644),(1337,9445818464106941382829),(1338,1148555905367113890),(1339,62125158744072),(1340,360328107062009881),(1341,423386197420032007),(1342,30240126844950),(1343,68727664943149),(1344,1245281),(1345,38387896282777701094899756),(1346,563017029805252677),(1347,571996610207115187458072174742),(1348,846777897297813668),(1349,1040433780048076967),(1350,130300517498972),(1351,563009333827764284),(1352,851279847053607069),(1355,7379454324941129851014),(1356,828761849185280148),(1357,328789163828887559),(1359,1121499673590669476),(1361,69825297104947),(1364,47832447107103),(1366,100061396803607),(1367,391851654179504150),(1369,1044961022799282309),(1370,47833453846550),(1371,138004615635100),(1372,3726571094801937383449),(1373,7674638263315883761806),(1374,563000534983155732),(1375,562979093835128857),(1376,13825794191),(1377,8892267487367984693388),(1378,131944684003358),(1379,1126035161940942995),(1380,69825095983126),(1381,7674552683927042113669),(1382,563017031214735452),(1384,563017031214342189),(1385,6494042135699504857224),(1386,423386197419933721),(1387,67626274054214),(1388,17046683673),(1389,328789163828887577),(1390,15033171993),(1393,684629060466475032),(1395,9445818464106941358256),(1396,117658684162199),(1397,4685936913317500280857),(1398,60480052420678),(1399,495452589698629654),(1400,4685981958111276752969),(1402,117657945956485),(1405,60480052568102),(1407,9076694401758298259591),(1408,55617266090229096805867612),(1409,1144046262788087982),(1411,56630419439654),(1412,1026940575633997924),(1414,828761849185206425),(1415,69827377872990),(1416,4990042272347147856988088550359193),(1417,563017031214735420),(1418,9076870067985174544455),(1419,846777897163571353),(1420,8523251547150365376687),(1422,56630687752199),(1424,9408965501757622247602),(1426,572025877991768095),(1427,8855401035659521876039),(1428,9076843046387410083975),(1429,572025879736934494),(1430,77380661366797577248817318),(1431,463922444773285961),(1432,1022418282630906004),(1434,69827377856604),(1435,8892371100950437871782),(1437,8523224525002509566087),(1438,463918595878494230),(1439,8301940153461154889864),(1440,1080963973643952151),(1441,495452589698654246),(1442,76775866172376166591283348),(1443,633902378359595160180791853078),(1444,8449437547608159715461),(1445,9076874545743393079471),(1446,609136323133165828765366542398),(1449,55617339782623201728381015),(1452,77075810226509984157679766),(1453,8117414159882394960005),(1454,56631627399206),(1455,463926292795432998),(1456,69827377684511),(1457,633902378470018916152197423266),(1458,792725353370058887),(1459,631419243951253386574278500514),(1460,8892375604550803497161),(1461,70126147164342885991891080),(1462,69827377872958),(1463,633902378211998707192077582498),(1464,1135017067729715261),(1466,572004985123282975),(1467,8560113501852780404871),(1468,77075810226508334890238102),(1469,563012082606874641),(1471,309519165997544756919495245870),(1472,119989355976491107170304004),(1473,122407650373614628820762655),(1474,138003474841748),(1475,2555846082366163931527589801771038),(1478,508929300297359377),(1479,30528181174660752589791238),(1481,563012082606710825),(1482,4989928379747692025207719558480007),(1483,47832447107091),(1484,860283745827127432),(1485,633902378359595187678180262094),(1487,564567155771016743521914953876),(1488,563009333827960868),(1489,508960089106317320),(1493,609136625549358410579149946928),(1494,91812442480676),(1495,683358618754315172137842835460),(1497,495452590638030889),(1498,9445881521099733065823),(1499,7584178224),(1500,88255274414892394825711620),(1501,463918595744276548),(1502,47832917008403),(1503,1080994217999442092),(1505,139648446742553),(1507,463924642386993193),(1509,7674638254518985359493),(1510,69822679752751),(1511,391843407506776071),(1512,83572682702980),(1513,563012082741321796),(1514,16912310332),(1515,572025879736918076),(1516,51130847756317),(1517,8389484636),(1518,68725651243067),(1519,136347495702553),(1520,69827176046639),(1521,74960337607122626161082516),(1523,67706598095883976588689504),(1524,90712461066248),(1527,9408979023553701462238),(1528,563012082606768164),(1529,30528586976008776435769385),(1531,30239858483222),(1533,8389361723),(1534,846777347407683732),(1536,59380540940324),(1537,463924644064911433),(1538,77380661380308928101482672),(1539,59380540940356),(1540,328785315336847385),(1541,55531578957860),(1542,75868987556423631027691686),(1543,8523702366),(1545,8523595835),(1548,120960709066900),(1551,108312969494662),(1552,74357461157846294518423702),(1554,22542538678277),(1555,124809334915141),(1556,572017629976780822),(1557,454889953395154949),(1560,1033125766064871882756),(1562,51682885427219),(1565,15033663584),(1566,2576128491667288936085707345477676),(1567,65799361937179488204363274760380432425),(1569,2271899778577775274351287710793772),(1570,54432134520902),(1572,77078097884011944036024486),(1573,1819512527466668073),(1574,76473708490929757775700120),(1575,8892375605650314944687),(1576,1139533865859792992),(1577,360328106927792153),(1578,9408947493957323702462),(1579,109414628007944),(1580,2576128491365168170659189658861612),(1581,1008859098928046130),(1583,463926291520200745),(1585,463926292258414633),(1586,508963389520404559),(1590,391853304252145685),(1591,77078245480477032680317118),(1593,1130504673687797908),(1594,564557484106178380711255556244),(1595,563017029805056045),(1596,68726725247067),(1597,1144052860663341242),(1598,1144046262788169902),(1599,8117490733720443977873),(1600,1153061709319905485),(1601,6789217068525882196125),(1603,563005485335814217),(1604,1067478469435760772),(1605,684594975807545368),(1607,17614177713508382658974751463701684228),(1608,56631426162767),(1610,14462814868921438027822),(1611,136347495612440),(1612,8523251547150365376678),(1613,936845489248256133),(1615,77078097884011393944461510),(1616,8053768216),(1617,68725651431484),(1618,68727664902197),(1619,119859250946199),(1622,62871669684270893469147278),(1623,563012083211083824),(1626,9445872513900143747292),(1627,121504558719036),(1628,563012082606833724),(1629,563012082606833717),(1630,252559716987521837668862312452),(1632,455617247499303311754627047497),(1633,8892375604550803300525),(1634,572025879736918108),(1635,1085497268072390820),(1636,1121526065091354820),(1637,1080995317645303982),(1638,609136019573626447386241253544),(1640,262463237744553761983627837444),(1642,1035925232349929606),(1643,17115798285296357108853676720672382980),(1644,68723033915428),(1646,5839020087),(1647,1148550411634647238),(1648,1652857348336697348),(1650,9076883578784056991945),(1651,9445881521099398504670),(1653,1153045214564843677),(1654,5839020054),(1655,9445881514501254799550),(1656,9445881516150522241214),(1657,9408924972660920205478),(1659,1067452079008948356),(1660,1139548160517439645),(1661,262473513798478917671705632772),(1662,45943830283361617287807000),(1663,69827377741879),(1664,1116958684795822135),(1665,572025879736934455),(1666,9335137996365948010660),(1667,6308945987),(1668,572025878663061559),(1669,81917643235378),(1670,71939646596753318401589398),(1672,1040457421158686884),(1673,69823015346224),(1675,69822679760918),(1678,62129789542417),(1679,1135039063399170237),(1681,62129789599785),(1685,9335137994716412084412),(1686,7932955736241568268438),(1687,1148557009375502556),(1688,13503584177088541343783),(1689,1148557009039925468),(1690,140204713017569),(1694,98967322140813),(1695,2028404386586195586886435954900998),(1696,1116992771199869015),(1698,118478530806414892184436742),(1699,1040457421293019305),(1700,4612235519709502054470),(1701,1179745),(1702,981897982155882520),(1703,99516138307731),(1704,262460819745340580137078677510),(1705,423386197889835030),(1706,423386197889835033),(1707,77380587633858430155210914),(1708,8449626711987856973988),(1709,572017631654699070),(1710,563000534513369133),(1712,391858251249369095),(1714,508967237542551600),(1715,572017632325853246),(1716,1008926177124515936),(1717,1126035161941237938),(1718,436896997912944708),(1719,69824827088918),(1721,9408852910117267636248),(1723,454892702778335252),(1724,1126035160598937763),(1726,9076622342514455814294),(1727,262472305979671133941301526556),(1728,572024230469533775),(1729,519994060654237900811665399933),(1730,423386199232208969),(1731,572004986935435337),(1732,1906761920631698171574775615373316),(1734,846777347407683748),(1735,119687567288493311217205314),(1736,906210496653181138926179958844),(1737,1031424932129742981),(1738,77078245444448234050519202),(1739,572025879736934462),(1740,391847256133115929),(1741,572004986935042073),(1742,454892702644117512),(1744,684616968187600920),(1745,963883583378350217),(1746,1148550411634647206),(1747,3210062261837581459476),(1748,1013431426018943123),(1749,463901001746030614),(1751,4685972946511357853718),(1752,851250156950921317),(1753,9445881521099197178046),(1754,30240126902292),(1755,70126220757660545743331415),(1756,4827785482278566801817606686490711),(1757,3210048751038498021398),(1758,549493036447842323),(1759,1062975421308764293),(1761,69823015288863),(1762,17046683745),(1763,572010484828921881),(1764,100617461989529),(1765,391851654649405465),(1766,262470492037476332793527459884),(1769,55531914371117),(1770,68723637919792),(1771,2150190453584401461496005454520324),(1772,2535563670948496279326199804018734),(1774,3800452665382795665449),(1775,311994441502579288907440308268),(1777,81915294171144),(1778,69827377856572),(1780,21104030009139818081447655068085469228),(1783,495452590168531017),(1784,463922444504735795),(1785,454917443333464069),(1786,279807395833728110513388732462),(1787,62126568210473),(1791,563003286044237904),(1793,68723436593188),(1794,34088820334630),(1795,572024229798355023),(1797,21103644603738431038246131261432184836),(1798,572013783632502857),(1799,277331515939669825596911108140),(1800,55528357437448),(1801,463926292795170823),(1802,8523726907),(1803,4686036006805369921598),(1804,17613609726801645310645872814238875652),(1805,68726725271643),(1806,15089828501747556081668),(1807,68726724976693),(1809,12819284141),(1810,9076653868811761819798),(1811,68727060545581),(1812,5172638446277990208757447295500478),(1813,119989097659022580941733892),(1815,2292174755704676234238832587186220),(1817,262474118076930293647676858374),(1818,563017031214809165),(1819,52232104517700),(1820,1819524075560099884),(1821,262472305979671133941301526549),(1822,463918595274367007),(1823,67627347927078),(1825,51682885427231),(1826,53332152868895),(1828,14610298722576773791788),(1830,56631426015279),(1831,2287666511357753573417),(1832,900773257627107383),(1833,98531217785703672605704233),(1834,62128782958640),(1835,139653077254168),(1837,1012666085185398941849200246788),(1839,572025877991931983),(1840,68727664844845),(1841,727939572700690847966047551493),(1842,391858250309730311),(1844,68726724984891),(1847,8264605268565895340073),(1849,62129655382033),(1850,55617340012335922936791142),(1854,8389492795),(1855,7584178217),(1856,1130507972356915350),(1857,262474118076966323544475885574),(1858,74357498236005667501957255),(1860,26391030702085),(1861,9408663735840623763606),(1862,7181320242),(1863,9408924972109151125670),(1866,29140078370836),(1867,123315119627687931564097602),(1868,490917101146767368),(1869,572019281391763503),(1870,69825297096763),(1871,314470926228392185669124931588),(1872,9408695262138332397718),(1873,14610330271413866733609),(1874,1783483730783207455),(1878,1107989974287311011),(1880,9445881521099398504638),(1881,391853304319385607),(1882,122106193731488467680346156),(1883,77380661420846272550281435),(1884,1139536614974398628),(1885,9408979015306290380975),(1886,1085497268072390852),(1889,8264965587876461969504),(1890,16321605477540953281576964),(1891,734156016010969188),(1894,77077470469506515151921314),(1896,1819512527802261548),(1897,15033761832),(1899,13422567496),(1900,1135026966690889852),(1902,391858251249393671),(1903,360328107061862407),(1905,88859848212345678522023959),(1906,68726725247029),(1907,67623992074276),(1908,2028404387190916764624879892971526),(1909,1819512527668027438),(1910,563000534983155748),(1911,391858252457369607),(1912,101167217795220),(1914,8523220020303169265814),(1915,15435874401),(1916,1040457421158785193),(1919,83572547641368),(1921,1031427681043259561),(1923,981897982155915292),(1925,6678405983748827086872),(1926,1040432131384615062),(1928,14905541237437054664757),(1929,10847144917140509089798),(1930,54710461162168716744695956),(1931,572024230469156911),(1932,9445818456959444811983),(1935,69827176136751),(1936,69826572550191),(1937,123157516566553),(1938,418877101442646084),(1939,628947897750361596845895303334),(1944,9335097462319832473769),(1947,9335178533710396661980),(1951,62129655373872),(1953,9408956494009484279928),(1954,9335137995816191828137),(1956,77077839584549018143350918),(1958,609126650177158998776142250116),(1961,74355727132375418844422291),(1967,9408879935013768323241),(1969,6936718951975306297477),(1974,851279296895164548),(1976,8560329707621518287023),(1978,981897982156275784),(1983,1116958684124471349),(1986,72543223797123918272233608),(1994,508949093990056004),(1996,9408884439714383716527),(1997,270245118056177705),(1998,238718270792957957),(1999,119860593524766),(2000,124809201172684),(2005,16643981337),(2006,15100477470),(2009,262473816140686350512724017158),(2010,423386199231766535),(2012,12080021529),(2013,10847144912193109417993),(2014,2039833),(2016,16711352344),(2017,1107986675685154966),(2021,8523233532201361793186),(2024,6443040793),(2028,15032631321),(2031,1044962122512277637)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2739457 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1334507808510b5 0x1854125426f865e 0x3be42e0826f1076 0x3cc41108f4503a2) (w 0x22cc05985f31fbe 0xdc01985a10136 0x2f8c0a882f68167 0x18d43498c0c82a3)) (q (w 0x8862d08f370bda 0x108c125c3651059 0x141c36882ff066e 0x344a137c0b3011a) (w 0xcfc1a388450556 0xbfc19b82db04de 0x2cc04685070da2 0x9bc3a1822084df))) (q (q (w 0xcc01b8357149a 0x544059808d0a86 0x150c36882ff066e 0xcc059808d0a0e) (w 0x20b44e6837682a3 0x1c2c2f480b28443 0x9be059808d0706 0xda153c1d91b7d)) (q (w 0x35ba110c5430442 0x1e2c3a88827023a 0xcd62e482711f76 0x1c4430e85b91755) (w 0x78419a824d0dca 0x87c10c807500da 0xd0441882ab0d9a 0x34ac01b85a1108a)))) (q (q (q (w 0x88425281af0a86 0xcd6046803303ae 0x1f40c18ac5043d 0x2f8c0d78221066a) (w 0x1b440a8826f1a56 0x2cc04685070a86 0x41c28941518066 0x2cc046850702a2)) (q (w 0x2340a881070e16 0x313442841518166 0x1b440a881a71056 0x546059808d0a0e) (w 0x21fa110c3830e11 0x278c137c94f0f8a 0x141c0a888370442 0x5460598543011a))) (q (q (w 0x8ba046c08d0165 0x93459489b1050e 0x368442542219516 0xcfe0208bc2866b) (w 0x96c2f98383066a 0x8841e243358706 0x88635882d505a6 0x10ac365833503bd)) (q (w 0x1854283854309ca 0x88405980a70b82 0x3cc404681d11df2 0x16840a885f31fbe) (w 0x1afa0efc0370066 0x170438183350d9a 0x3cc40e88ef90442 0x8ba110c5a10be6))))) (q (q (q (q (w 0x63c14b88050106 0x3e5461e43358772 0x7cc551830b09d6 0xd6c3c9878b01de) (w 0xe5c790833506d2 0x21043b8825d104a 0x10c0e882db041e 0xf342f985c9067e)) (q (w 0x23fc12d82031df2 0x13741e282211e06 0x18540ef80f5020e 0x3be47988fdf014e) (w 0x16840e885c10c3a 0x54404685070be6 0x3be01b80330166 0x1b8436288ad1af1))) (q (q (w 0x20ac0b9804111a2 0x3ae42f984e501de 0x23428385a103a2 0xdc01980b302a2) (w 0x20dc30a826e81df 0x170428380ef1156 0x3cc404681d11df2 0x2cc0a885f3014e)) (q (w 0x23601b80330b42 0x23401b85090011 0x2ce284808c814f 0x2ca46b483fb0961) (w 0x1abc26c84d70792 0x3bc12988be81df 0x20ec3828b8d1036 0x26c01e88df12d6)))) (q (q (q (w 0xf6423e81af034e 0x17c41ed85bf0c6a 0x240405381d90b42 0x2cc0198037011a) (w 0x21aa019c08d0a06 0xcc48740378326 0x236487896c807b 0x211a04dc55b15e1)) (q (w 0x2ce28380a78a0a 0x211a077c507108d 0x5ce28381519f56 0x108c0efc18d10d5) (w 0x1b7c1cf871e8443 0x1e4c1ac82e284a7 0x7cc65e878b0386 0x2ef4183812507ea))) (q (q (w 0xfda0e1c2c51486 0x2d220f9c98b0946 0x183c2e7425b8212 0x32944c8425d8c22) (w 0x251a137c6130c1a 0x184c65241f383e6 0x183c2e843358c1a 0x78c70c433f8c22)) (q (w 0x1f042948c308683 0xc821a3c19f0ea6 0x11ac622435b825a 0x45c18443659922) (w 0xb1406e80e30682 0x6ac0d686be822f 0x6540c1880886d3 0xdf6031832086ef)))))) (q (q (q (q (q (w 0x16842f581a91f95 0xec627a8404873f 0x30f20e0c1c10b59 0x262a1dfc36b06ba) (w 0x1b843a443d1976e 0x36921eac7130e22 0x3e6a031ccdf00c6 0x191c6c443f386e2)) (q (w 0x5a41a4838887ef 0x102e2938434880b 0x15a41a1815d1afd 0x269461e8d090ac6) (w 0xab625382ac82bb 0x2dfa1a1c5ef0b85 0x13ca213c6db0db2 0x4ca223caef176a))) (q (q (w 0xe5c38e445781a2 0xda626a836888fb 0x142c46444a18dc2 0x175432683308953) (w 0x12a4415433187da 0x12c627f87fe895b 0x6b40d4801b1015 0x20041d2887c897f)) (q (w 0x12fc36286cd11a2 0x5445d84ff115e 0x21ca25fc01f0036 0xcc46684c196c2) (w 0x226c4f382fa899b 0x6ac1ab836706da 0x5e443944f5834e 0x233465184ed09e2)))) (q (q (q (w 0x1b142f583e70066 0x5400d801f0fe6 0x14460d481ad1176 0x144e268850f09d9) (w 0x38ba28ac44f1e49 0x17dc3f188c710e2 0x7c62588970be6 0x22943de801b002a)) (q (w 0x1a0c30445319182 0x279c523453f8c3e 0x2fcc0c985850b12 0x1a5c39f87e11166) (w 0x14fc3fc8ec70bee 0xa5c2988e690c3a 0x1ebc29284f50772 0x144c45285150f82))) (q (q (w 0x1fcc36285eb07ce 0x23340d481ad1176 0x5400f801b0066 0xe3c439454b9182) (w 0x5ec0bb84f28aff 0x11ec288854b10fa 0x1fcc36285eb07ce 0x13d445d81ad0352)) (q (w 0x7c00d8033119a 0x1f942668467002a 0x6c00a801f097e 0x14c4165815c899b) (w 0x158c5e6825508a6 0xe5c68986f90ad2 0x200436b89c913c2 0x17ac36286cd11a2))))) (q (q (q (q (w 0x233427a84cd0802 0x6b40d488af0066 0x5445d88c1114a 0x57625f801f0036) (w 0x15ba266c4531afd 0x13fc0ae4511939e 0xe5c1ad880082bb 0x7c5b6835b8716)) (q (w 0x6a400d80150356 0x187c2f988b68a97 0x15be6918685112e 0x13e446388b30946) (w 0x7c2a587f30cc6 0x175c326801b002a 0x16261cb8c288a97 0x23440d4884f06d1))) (q (q (w 0x12fc20188bb0bae 0xd6a1b4c01b02ba 0x6c00a81ab003e 0x175c46883690352) (w 0x12840ae84bf1176 0x543f2854b119a 0x5742eb801b003e 0x35e21adc8bb097e)) (q (w 0x17144f983df0dce 0x1f8415586870c3a 0x6c00a801f0be6 0x14c21b4c1ad034e) (w 0x2c4c3438e690db2 0x12541b487e30c3e 0x19bc463856f093a 0x6c00a801f0cc6)))) (q (q (q (w 0x23421b4c5d70c9a 0x233427a83690982 0x5741ad88af0066 0x5400f87e5097e) (w 0x32ba0aec8bb0036 0x14240ae435b8556 0x6b40d385c082bb 0x100e28388b286d3)) (q (w 0x196c32c8c590ab6 0xda43f188cb0c5a 0x1be428984530c3a 0x230445286d71392) (w 0xcc46684f507da 0x128600a801f0036 0x19c10a822f112d 0xa5c34a8491082a))) (q (q (w 0x26b20d4c1a9034e 0x197c1d38c030606 0x1e743c987fd0f4a 0x6a417983b90afe) (w 0x187430f862d0ff2 0x128427a83ed1182 0x2d7c13d864d0b3a 0x6c01988cd1196)) (q (w 0x3b8a0d4c015003e 0x1f043c781b501fe 0x13b423a87bd13e2 0xf4c34f86d9167a) (w 0x301c37c8e690b5a 0x2d7c643827b0352 0x2304452859d1196 0xcc46684f507da))))))) (q (q (q (q (q (q (w 0x231425785d28353 0x1b6428a8c910cf6 0x1bf420886490d3a 0x18741e683df0df2) (w 0x6a445b83690b86 0x6b40d382430942 0x13d41f688c1114a 0x2e1a0d4c033119a)) (q (w 0x1824251868105e6 0x1e543fd87ad0cbe 0x13b413d84750f7a 0x1b6428a88c50ba6) (w 0x1bf434e869f0dae 0xfb446088a50df2 0x21ca121c033119a 0x17fc3f0821505e6))) (q (q (w 0x10440d4867d0ff2 0x18742e283cd0826 0x6b40d384f50486 0x23340ae83ed116e) (w 0x12b428487e50066 0x7c00d80151056 0xbce2c18402842b 0x1a7435186fb09da)) (q (w 0x17141e684110b9e 0x69c27a82430c3a 0xcc46688b7035a 0x160c3e4436987da) (w 0x1bec276807b0a26 0x17fc34e86a30fc2 0x19f410a87f90ba6 0x104c226836506d2)))) (q (q (q (w 0x18742e283cd0822 0x6b40d388b70486 0x13d41f688c1114a 0x1f940d48033119a) (w 0x7c256815d0a12 0x6b6415801b002a 0x233427a82f30df5 0x1b6426f42158066)) (q (w 0x137a121c5c90dae 0x854289862d18b2 0xd9412186fb0df2 0xfb42e488c1114a) (w 0x9ec2ce8c8709ea 0xcc46688cb16be 0x6ac1978b0c842b 0x39a43cd41a7834e))) (q (q (w 0x37c2d481bf0eb2 0x104401587ed14b6 0x181c0d388a31f66 0x19ec10a8415008e) (w 0x172436885a50c0a 0x13d446083ed0352 0x232c5af827b114a 0x57428487e5035a)) (q (w 0x7c01988cd1056 0x6ae256801b002a 0x1e2c27884d30ea1 0x3ecc0d5854719ae) (w 0xac02381a71146 0x19ec10a84150822 0x181c302827b041e 0x16942ce88cb16be))))) (q (q (q (q (w 0xfb427a81a9035a 0xcc46685090fca 0x5400f88c1114a 0x5742e486d10036) (w 0x12c20d3c4ad1056 0x5600d801f002a 0x144200dc6410b89 0x11bc4f841a98cb2)) (q (w 0x6b63cf82b08357 0x5641581a70029 0x2f5a0d3c52718f1 0x60c439421586ce) (w 0x158c7da4243802a 0x374299875909a2 0xbce3ea80e301c2 0x35a40cb84ff1a99))) (q (q (w 0x10e421e844309f2 0x61443e43698486 0x142441a85031ad2 0x10e421e84431eea) (w 0x6fc77341858486 0x20d21d3cad106e2 0xb445904403832e 0x100e28584028943)) (q (w 0x10f420185051ad1 0x100e12184430872 0x12b62688e1b09d9 0x149c257c5071ad1) (w 0x128c2aa858a8963 0x12c42838d69097f 0xda44ac80330fd2 0x90c2218439087a)))) (q (q (q (w 0x2f440c28403126a 0xa6c30b82188963 0x17cc19e87e116fe 0x139c21288030d52) (w 0x1ebc0d7860907da 0x15646c78a4b0b8a 0x162c584861d0c4a 0x19ec56686fb0dee)) (q (w 0xf141dd87df0796 0xda44ac80330fd2 0x90c2218439087a 0x128c2588403126a) (w 0x3ec271429b830a 0xa6c292852d1e0e 0xcc3f483c9078a 0x10e421e836912b2))) (q (q (w 0x100c49a82430886 0x10e421e84af17a2 0xa6e5e882430886 0x128c2c5855d10f9) (w 0x10f41b48959030a 0x12bc12184430872 0x90c2218439087a 0xf24529818597a2)) (q (w 0x228c6858243078a 0x61429286f301d6 0x1fa45e8829b0d42 0x256420189350066) (w 0x10f421c83c906d2 0x6161218443078a 0x8214dc69f09e1 0x16841fe86bf0a42)))))) (q (q (q (q (q (w 0x170c2f68d1e8777 0xf8c0ec82a717c6 0x17121e5c5a10856 0x2472201c2ed156e) (w 0x1b0c27186b509ae 0x2600482f105da 0x10966a784d906a1 0xe7c33989f30011)) (q (w 0x232437286e3049a 0x150c3a444438d9a 0x24388870d0cde 0x179c2f685bb0b72) (w 0x2b1c49a82090bd6 0x75c0ec85a10886 0x74419b86cd05da 0x110e3738d6a8013))) (q (q (w 0x12be19181ff0455 0x12c672a8655161d 0x1e745bf83750df1 0x13060958a1686eb) (w 0x28ba27ac0dd0ea1 0x1ac13f45119466 0x120405b427f80e6 0x18dc2df44818182)) (q (w 0x151e1b38a5a8a63 0x13ca2a5c2ab1ba9 0x1684496456f8ab2 0x34406a816a8aff) (w 0x146e28d81568b4f 0x338432f45af82ea 0x141c6e289708b6f 0xf5a2decad91096)))) (q (q (q (w 0x16841a145cf8892 0x17465ba88908687 0x28a2ebc73f1809 0x35fa051c43b0a92) (w 0xa4c05845e9889e 0x46008810a8527 0xd02085ccb70b31 0xc43ac45f98596)) (q (w 0xa96152868c8bf7 0x279a2fec55b1349 0x1234149460582b2 0x1cc03587528527) (w 0x337c03184008c0f 0x18563d786088c23 0x2db230bcfb9105d 0x2fba30dc64f1c72))) (q (q (w 0x188e334857b0d8e 0x10422d9c5b30e3d 0x157c249871b08e2 0x18a639d8c808abf) (w 0x3762044c0891795 0x1c7c587827d1d3a 0x6400846318dae 0x18de3738b9a8023)) (q (w 0x11921f1c3e31831 0xa4452240998132 0x18ee37087311aae 0x3cc2325c2910cf1) (w 0x13d232ec5a10be6 0x1adc18c44f581c6 0xd92340c6c90e6e 0x9843d3436588d2))))) (q (q (q (q (w 0x117a1a2c22b068a 0xfca22fc4d109a6 0x2112341ca7f0d42 0x1a62348c82d055a) (w 0x78423d821d052e 0x3694331873f0802 0x1a4e2f68cdf00c6 0x12b413982a306c1)) (q (w 0x86c10f8b351bca 0x170c75e81af0c3a 0x104c24f8497079a 0xa8e2f685a1082a) (w 0x15fc41889a7104d 0xf9c154821d03c2 0x17b4349884b0546 0x88c420819f0b02))) (q (q (w 0x20b4402883d0d22 0x20e442380331092 0x1414281883709f2 0x172426f42238a0e) (w 0x10042418c6e8547 0xd8601989368553 0x125e36683fb1d09 0x192428c8ce51db1)) (q (w 0x16fc0eb84e308c2 0x240426c80f5158e 0xf743f486cd07b6 0x127e2f885a1092e) (w 0xb4417b83130ebd 0x1a4e148832089bf 0x363668207001a 0x4bc0108b690801)))) (q (q (q (w 0x178c19084851606 0xd3c3758019125a 0xb4426c86bf14ea 0x92400f86cd0b42) (w 0x3d426f4699848a 0x1afc1a8834b0d32 0xb442d086cd09b2 0x137e07a82fa86a3)) (q (w 0x9340eb85c104da 0x7c16885a1040e 0x18e4325469986a2 0x93417887290b82) (w 0x34190831d0d7e 0x7c16880d101a6 0x178c496848506a2 0x34e36685a10d32))) (q (q (w 0x75c2e0826d05f5 0xf6437180208d57 0xf6463d841887b3 0x4bc06b84010d7e) (w 0x1aac1268f99001a 0x24b42f1848501a6 0x6400f83510d32 0x34e16885a10d9a)) (q (w 0x135c4f985310039 0x184190834f0d7e 0x93416885df0802 0x90c2d08c4f1986) (w 0x20d21a8c6650d9a 0xf2454383251812 0x6bc0ec87e50fc2 0xf6610481e10b42)))))))) (q (q (q (q (q (q (q (w 0x10662e18ab30789 0x360c011818d1069 0xf643f483131906 0x198c2de8c1f0c6a) (w 0x10640ec83c91a8e 0x34c1a885e70412 0x16846278cc305a2 0x307c2df86cd0486)) (q (w 0xd442f382090832 0x1b3412180d30b42 0xf1c0ec841886a3 0x16842f185e10412) (w 0xf66366824301a6 0x7640c2c1850ff1 0x170a2efc4190a63 0x1afc0eb86ab09ba))) (q (q (w 0xc8458187291416 0x8244968061001a 0x34c16885a10bbe 0x361ec86cd0486) (w 0x127c281850110b5 0x16f43ff85bf0c6a 0x198c24b83dd07b6 0xf64326800d06a2)) (q (w 0x13ec006c0d30b42 0x20d40f08c0886a3 0xf1c3f284ff166e 0x6bc0e881d90fc2) (w 0x3406984190bbe 0x34e12183510b42 0x34c36683ff1d09 0x6a006c5a1001a)))) (q (q (q (w 0x6e0ec801707c2 0x2012069c4bb017d 0x13c21a8c8370d22 0x1ecc3ca8e1d09a2) (w 0x173c24e84950f5a 0x1d544458a790062 0x3d4c7a643d98556 0xf6e1688d93064a)) (q (w 0x24fa1eec5ef02a1 0xf8646e88390eaa 0xf6c20cc9ef1089 0x17b436682430bba) (w 0x2c944754497801a 0xee415588e910ea 0xe2c50581510066 0xf6443f449f8482))) (q (q (w 0x5ec1e0882710ea 0xee46dc84f107a2 0x17cc2f885a10b4a 0x90c1ed85d907ce) (w 0xc8408684970bda 0xb44366800d0bba 0x121c14a829709bb 0x127c19080610802)) (q (w 0x17cc2f785f105a2 0x177436683db0bb2 0xd5c24b800d0486 0x203c13580ba852b) (w 0x2b1c1a584dd049a 0x11ec1e583c7012a 0x1842008437090e 0x168418c832105de))))) (q (q (q (q (w 0x125c2f785f105a2 0x1b341ed89af06ae 0xa5452685f30bba 0x127e00685ed0486) (w 0xe2c1dc82ab0495 0xd5c14a8a91093e 0x177436683db0be6 0x92e24b800d0486)) (q (w 0xaac14ac3db119d 0x3412185dd0be6 0x3e1224fc4970d9a 0x138c2a284dd8152) (w 0x75c54b850d1042 0xbec1e581af0b76 0x27dc267843708f6 0x43403084f10802))) (q (q (w 0xcc1f385ef05a2 0x177412583db052a 0x17c42f985ed0486 0x1bb22dfc6cd001a) (w 0x27dc21f82fb1d9a 0x10061a782d10802 0x138c2868591017d 0x16ec1788a051042)) (q (w 0xdb44124635835e 0x2dc41ecc3d91092 0x17431a82fb020e 0x1afc1a7840100ae) (w 0x16842d284cf0782 0xf4401983e70bde 0xee418e824b052a 0xb442df83210716)))) (q (q (q (w 0x17741ed8497093e 0x17c436685ed0486 0xf621a7c00d0be6 0x209a1eccb71094a) (w 0xbec0d7821f027a 0x13b40bc83d9020e 0xe2c1dc834f09e2 0xf4414a85bf0642)) (q (w 0x17c416885a50066 0x17741ed83e70be6 0x1b3400685ed0486 0x4f624f824b092e) (w 0x177436683db07b9 0x4f609e800d0486 0x1c025818d175d 0x1dac343827b03ee))) (q (q (w 0x1eb43d9861d0f12 0x6bc01885cf0b8a 0xf3456d888b14f2 0x24fc1f082ab00fa) (w 0xbfc09e88dd1072 0xb6c2d085c90b4a 0xf6c1f385f30be2 0x3412185dd0d9a)) (q (w 0x118400b413d892e 0x92e1f182a70a32 0xf7c271854f02a9 0x10941dd8521052b) (w 0x92c1e3812f1a9e 0xff426a89f70d7e 0x1684366813d07fe 0xa5209ec24305a2)))))) (q (q (q (q (q (w 0xf52125c52109aa 0x5541c286430aa2 0x12242bd839f0dda 0x148427c824b0042) (w 0x4bc6a7842509ee 0x4f400685ef0bda 0x168416884d50d7e 0x118468f424b8d9a)) (q (w 0x76415382fb0e02 0x1c9c325429587c6 0x13dc2f58d2d0912 0xd3e36681310412) (w 0x92a14ac1090529 0xd3c14a836901ea 0x168436684d50d7e 0x4f400685ed05a2))) (q (q (w 0x75c1c082fa8497 0xe7c1038692852b 0x90c16886cd049a 0xdfc0aa434f827a) (w 0x14841a781d705f6 0x3d41688d4f084a 0x5562d086cd158e 0xda61bb8eff104d)) (q (w 0xd2c1268b4b073d 0xb444fa8a99070b 0x2b1c07a813d0486 0x370a1ddc5a10d9a) (w 0x2114413884b0556 0x314c4a443c7905a 0x143467584911a46 0x1d1428e84e3079a)))) (q (q (q (w 0x13641c486ed18f6 0x821e8c34b01ea 0x23aa1eac6e31d72 0x2374474887516c2) (w 0xf1c1ea83d107b3 0x90c12681890ce6 0x4f418985eb0c9a 0x17cc12581550252)) (q (w 0x342f885ed0bde 0x16843668ac70696 0x2da1e8c3bb05da 0x2541e8826104d6) (w 0xc4c2f582930026 0x4f42d086cd0776 0x55409483690032 0x98600685f10be6))) (q (q (w 0x15042a2859109b9 0x16ec0eb84e30a1a 0xb441b4826105f6 0x136412585ef0bda) (w 0x17cc0aa8129012a 0x4c00685f10032 0xddc1a8426181ea 0x15142c880a91f0a)) (q (w 0x75c271850d0a82 0x9841ab82fb0b76 0x92c2f785ed05a2 0x554094809509b2) (w 0x342f880190be6 0x622054c0f50026 0x10fc33c41558dd2 0x1b9c49842618dda))))) (q (q (q (q (w 0xf1410485eb04c2 0xdfc1368403054e 0x90412281d705f6 0x90c16885a10d9a) (w 0x2a409e800d0bda 0x9ae20b861884c3 0x24fc43f8b61129d 0x1f41ec426d929a)) (q (w 0x33ac248826b04da 0xbec1ab8389078e 0x138c1e685bb0a1a 0x17c43768c7b0a3a) (w 0xb4435f824b0be6 0x17b43a286cd0b42 0x88a135c00d0bde 0x32b41b4422386ee))) (q (q (w 0x16ec271850d0a8a 0x31f417d8437091a 0x9241a582c10cf2 0x17c42f5815504d6) (w 0x17b412185f30bde 0x1afc125813d001a 0x9ae36685a105a2 0xe7c1a5853105f5)) (q (w 0x98413585db0412 0x2a409e800d0bda 0x1b342d082d10d7e 0x15342714261864a) (w 0x93433989f312b2 0x1b9414a8033073e 0x4f412182610dc6 0x168416886bf0496)))) (q (q (q (w 0x3419283dd0d9a 0x2a641c282f684c3 0x168436686bf04c2 0x98609e824305a2) (w 0x329c135c92706d1 0x9b61c48d1f0a1a 0x9b400d8eb90365 0x27cc12182ed0b8a)) (q (w 0x1534388401b89ae 0x257c3e288488367 0x21fa136c39d16da 0x21d4446882703ea) (w 0xf2400e81b304da 0x6bc0ec85b90b7a 0x19cc192801b05f6 0x93432686711696))) (q (q (w 0x1684366839f069e 0x17cc2f785f105a2 0x4f400685ed0486 0x135c35a80a90496) (w 0x3c54426401b84c2 0xaac10f818d035e 0x2234413887f00fa 0x10820fac24310ea)) (q (w 0x6bc17d83790306 0x43420684f0852b 0x282c32683211a46 0x2d840f0884b0bd6) (w 0xaac424821f0432 0x20b441b88450066 0x60c12186cd1072 0x17c416885a1052a))))))) (q (q (q (q (q (q (w 0x4f400685ed0be6 0x6c13084cf0496 0x17b42f882d103ea 0x6c124800d0be6) (w 0x21b214ac00d07ba 0x29dc4ad434b831a 0x75c6ac435191ba 0x3a84095829486d3)) (q (w 0x8242f586791416 0x17b412182d10d9a 0x92421b813d001a 0x16841ef83690036) (w 0xf246c98294870b 0x2a41218261070a 0x9862d083df06d2 0x282c18c82ef02a5))) (q (q (w 0x1b3412486790dd2 0x54e104824305a2 0xddc413826d1095 0x3ae422c84630176) (w 0x1645a582f10b8a 0xd3c1268a5900a6 0x17ac32681530312 0x40408384390412)) (q (w 0xb4436682610212 0x4f400685ed0486 0x10ec21b80a90496 0x2ee2d083df06d2) (w 0x54e00e84430c95 0x6344b88ceb10dd 0xcc69187450946 0x25844758999129e)))) (q (q (q (w 0xd2c675896e8313 0x2db43a2895f1ace 0x7dc1a842618312 0x30fc03e82370f1a) (w 0x237448d893f12b6 0x184c36e82610066 0x6245b68e150e3a 0xbec08381de83ef)) (q (w 0xb441108009149a 0x92c4ae8243027a 0x266a004c00d0bde 0x7dc4ce800916da) (w 0x119c244866f08fe 0xbfc1c5829102a6 0x17cc16885c90b4a 0x193402180bb0bda))) (q (q (w 0x168436682090bd6 0x17c42f7824b027a 0x1f46f14009801a 0xe7443a887f03ea) (w 0x119c244818903ee 0x19347d5867918fa 0x9240b2801a82a7 0x169417f81530482)) (q (w 0x10c2f985ed0b92 0x92c09e85a10bd6 0x43400685f10bde 0x1b3410480090642) (w 0x110c00e400985a2 0x89438d40438cde 0x212c01988490dae 0x17bc00488471072))))) (q (q (q (q (w 0x10c326824b001a 0x2ec09e82090bd6 0x2636685a105a2 0xc94021c12b1675) (w 0x6a004c2d10012 0xf2c17d864306f6 0x4246c981d9054e 0x168405d8009030a)) (q (w 0x342f785ed05a2 0x2de45a240098152 0x612006c2d11532 0x6ca00dc0f10206) (w 0x282c32e8eb91eda 0x242d086cd0642 0x2a632086e10412 0x6ca05dc5a11d71))) (q (q (w 0x9945b3413d8dc2 0x168405d813d1eda 0x2a416b86410012 0x34d428640a9803a) (w 0x4c42f386c10be2 0x190405480610256 0x7410485a10d9a 0x119425d82228153)) (q (w 0x27cc2a085c51a7a 0x169409581310a1a 0x1b046a3801d0012 0x168436685e70be2) (w 0x2bc03240bb8412 0x150423284bb012e 0x1cac19c831680cb 0x19428684d509ee)))) (q (q (q (w 0x19c42f385f10d82 0x34f410486cd0bd6 0x351c00485a10b8a 0x25e47782e280cb) (w 0x2be35f87290641 0x4f640d81871105 0x51c04081538302 0x15f444c4165861a)) (q (w 0x153c05786b702ca 0x17ac00e84e109b6 0x141c27f82090d9a 0x23ec69188d2815f) (w 0x25aa04bc2c3012e 0x21a20b2c8df1a46 0x5940c98a011a46 0x55c0b880971cea))) (q (q (w 0x141c05784650922 0x34f40ed824500ca 0x27cc2e281af1eda 0x1c5400485c905fe) (w 0x19343608d47003a 0x8242d086cd0bd6 0x61412180a90176 0xc64095833880cb)) (q (w 0x93450582d70642 0x17ac33880650c8a 0x16843668d470d82 0x61400e82090012) (w 0x27f412640658486 0x17cc6888f99039a 0x2940b840978d9a 0x55c32280110a76)))))) (q (q (q (q (q (w 0x285416b8a0b09c6 0x25c19c8aff062e 0x168436689f30a82 0x82400e80610012) (w 0x61403282430a0a 0xd0c67b8cc88023 0x44286832b13e6 0x1841fd83ff0012)) (q (w 0x54a008c18500ca 0x26204bc507016e 0x191404b854f098e 0x2469e81db04be) (w 0x17402b83fb003a 0x141c4f9818500ca 0x3a04714405d8022 0x170c32285d91416))) (q (q (w 0x142c283805d0b8a 0x8242d086cd13e6 0x18412180a9003a 0x176008818500ca) (w 0x25e39b858f0e5d 0x17cc42181cd16ed 0x194030801100ba 0x28f2008c1850486)) (q (w 0x9dc33f84750a1e 0x2f541dc871f0e3a 0x1b5c65284530dde 0x281202ec3671392) (w 0x3d43d0406585ae 0x1240238aae8133 0x36442298a3a808f 0x143c36b89c90df2)))) (q (q (q (w 0x269423a86d70df6 0x1a9c77740a996da 0x2d7469889ca815f 0xc1c78983088177) (w 0xee412a86f882a7 0xf4c208415786d6 0x1ef423c846d0c5e 0x113418a41658c1e)) (q (w 0x1d4a0c0c515166a 0x27c40b2846d1dbe 0x13cc27684d109a6 0x1e5c61e87f1161e) (w 0x2c3a0b2c79b0f3a 0x12a20c4c9a504fa 0x150c628415d82ba 0xe2e480028367))) (q (q (w 0x2620ecc0610761 0x4c05140998202 0x55635981548147 0x15ba0edc60f083d) (w 0x3bc400641f587d2 0x7de6838b80801b 0x106a0d2cd070349 0x1f413f4221820e)) (q (w 0x89660786308447 0x2c211bc20f0559 0x92606080b9050a 0x92e39f86e71d6d) (w 0x9863648a0b16dd 0x178a132c2431415 0x1b143598a750502 0x9fe00b818484db))))) (q (q (q (q (w 0x1aa2055c1490155 0x16ca0a4ce8d0342 0x3a5c3fe84350ac6 0x379412c8a5a8343) (w 0x14cc59a428586e2 0x10d436b8b7f06ea 0x1bea148c7950f9e 0x119214ac6d90a1e)) (q (w 0xcec18342a78c7e 0x5844e442ad867a 0x11ac587415f82be 0xc43642ef88da) (w 0x9e413e85d48007 0x10542e7841285e3 0xc565d68318861b 0xbd2195c1831121))) (q (q (w 0x11402342f583da 0xcee283896e808f 0xcec19ec18b1121 0x18b46e98de48677) (w 0xd2e2ad81888687 0x1e6430386670829 0xd3e32f87f50fee 0xd461e785e5082d)) (q (w 0xc1a1b4c1950f91 0xaf415b4375956a 0xe163528bc6856f 0x1a3a1cfc09f1585) (w 0x29aa063c617018e 0x10d21d8c24d14ea 0x113437b43bb86ca 0x2f21e2c52b0b16)))) (q (q (q (w 0xe4c3ab40bd8142 0xac018821e878f 0xa9631382a48057 0xf2624c85590b15) (w 0x127431289390df1 0xf4621f86368797 0xf5608d8daf15a9 0x2a121ecc5771e31)) (q (w 0x1d4c61f43db889e 0x16842f68cc287bb 0x2be0578bce87bf 0x39c5de83931c91) (w 0x71c3c387850ed2 0x29ec1fb43e1805a 0xfee019893e87c7 0x31a1dec3bd1265))) (q (q (w 0xb342fc43ff8f86 0x10061af8bdc859b 0x270c184827903dd 0x1ed406341ef858a) (w 0x106e1648dbc8807 0xba220fc5af02d5 0xdc46f2842184b2 0x10de19d8848884b)) (q (w 0x254221cc03312a9 0xcc4a9443b8066 0x110e2958de8887f 0x116617280dd1a7d) (w 0x209a230c6a11949 0x2d84441446396c2 0x11ae1b5879c88cb 0xb9223fcb611109))))))))) (q (q (q (q (q (q (q (q (w 0x12361b3848988c2 0xeac58c44978c3e 0x152429c80168933 0x198c3598db2893f) (w 0x131e54881748953 0x136e54183e902c9 0x289a26ec2d509bd 0x155439c44df86ce)) (q (w 0x70e13981c289c3 0x3b44092802d0eb1 0x2e5c17182e507ea 0xbfc47f8a430612) (w 0x142c7e04519858a 0xe5c1c98dde8a3b 0xc1c166830a8a63 0x3532166c2ff11fe))) (q (q (w 0x19bc677453b896a 0x15361628e4e8a83 0x15be1cb855186ce 0x31a2bdcd4f018d) (w 0x297465241018202 0x163e2968c308afb 0x9fa222c0170889 0x65c4a8427f803a)) (q (w 0x36a429c827e8b23 0x8413f45af8a92 0x16ce2aa8dfe84ff 0x31a28ecfbd0a39) (w 0x7422245b9820e 0x16ee32a8b7e888b 0x369a2dfc1e119e5 0xbfc47f8797022e)))) (q (q (q (w 0xb1408d830903c6 0x13263ca84c8822f 0x173e1b889eb0df1 0x45e16283f3022d) (w 0x1f021e3c38d078d 0x35843a98d3f0c56 0x1a7c36c80df01ca 0x357437d8a270dfa)) (q (w 0x2b5a06fc2c506e6 0xdcc06f86fb08d2 0x1a5c36a8a8c81cb 0x38c0a044698e5a) (w 0x15a46bf45d580e6 0x2fc64d80948bb3 0x15c614a85708bb7 0x173a16ac2d5018d))) (q (q (w 0x41c26345dd8d4e 0x13cc45c8e0a820f 0x2f8434544c78302 0x2f5c22c45ef8cae) (w 0x1b5c568835f058e 0x33c55f814a88b3 0x158c27382c901ba 0x7dc3a987790ada)) (q (w 0x17bc22c87970f36 0x1b5c56884c7081a 0x33e23c8ced00d6 0xa920a5c0331321) (w 0x7de4f882910946 0x131e1ed849d082d 0x117c0a480cd09e1 0x1034207875305e2))))) (q (q (q (q (w 0x17bc61f8e35195e 0x8f432b8be11e2e 0x1d403684790dae 0x29820a4c07d033e) (w 0x2dfc73f81f7093a 0x1f40cf84790292 0x298430f81a28293 0x1e5c3ac80cd0d52)) (q (w 0x13bc20682a50f36 0x158c2768af10312 0x1b5c0a4843309a2 0x1f40cf807500da) (w 0x5261bf80c6819b 0x31a0d1c1cb018d 0x75406341cb85f2 0x7de18f80c683ab))) (q (q (w 0x31a11ec2f7018d 0xbec06342f7864e 0xbee17e80c685f3 0x31a17ec9a3018d) (w 0x3c406341038206 0x3b607680c681e3 0x31a07ac0f5018d 0x42406340fd81fa)) (q (w 0xc7e19780c68213 0x31a0e7c1cf018d 0xc9406343238646 0xb4616880c6864b) (w 0x31a175c2eb018d 0xde406342d385a6 0xcbe1bd80c6864f 0x31a0e8c1d1018d)))) (q (q (q (w 0xb6c19c41d783ae 0xcce16d83328673 0x31a176c2ed018d 0xe0406343798706) (w 0xdfe54480c686f7 0x31a1c0ca9f018d 0xd406343839522 0x103654c80c6806b)) (q (w 0x31a207ca4d018d 0x2d8c063445f968a 0x17be5ac80c689cf 0x31a2f8cb31018d) (w 0x320c06345f997c6 0x18c65cf80c68c2f 0x31a31acc75018d 0x2c3406346379b06))) (q (q (w 0x10ae21580c68c7f 0x31a321ca5f018d 0xfc063464597fa 0x192e6c680c6807f) (w 0x31a32ecd7d018d 0x389406346659b26 0x19ce50380c68ccf 0x31a33cce8b018d)) (q (w 0x3c2c063468b9602 0x1a4678680c68d1f 0x31a349cef5018d 0x11dc06346979e06) (w 0x1a664f480c688ef 0x31a07cc0f9018d 0x248406344238846 0x56e0ad80c68d57)))))) (q (q (q (q (q (w 0x31a16dc2db0ec5 0x2c5c06342218442 0x128625080c68d5f 0x31a075c0eb018d) (w 0x12bc06344c18982 0x1ad64fa80c6895f 0x31a004c009018d 0x177c063400d801a)) (q (w 0x1af666180c68bbf 0x31a04cc099018d 0x96c063401b8036 0x1b0663980c684b7) (w 0x31a0cec19d018d 0x137406346c39b92 0xf7e1ef80c689bb 0x2202063c107018d))) (q (q (w 0x6c417441078226 0x1b2e0718f9c8227 0x1b762f18ae71f41 0x162a06fc52d01bd) (w 0x184c06f855901ca 0xbfc47f852d0df6 0x32e442240df86e6 0x17944f840e5907a)) (q (w 0xd6c530827d08da 0x11dc0ad43738c3e 0xb4c19382f888db 0xa0414580be864f) (w 0xd74235452d8706 0xd0454d875888d7 0x15cc29c88b08c27 0x1b7e32785888a73)))) (q (q (q (w 0x159e16586d70acd 0x2db44d285290351 0x14bc4e441a99392 0x13320d4c36d0352) (w 0x1b8e4e48de5052a 0x37921c2c3850609 0x6c41b8821904aa 0x1b96019889084ab)) (q (w 0xe12358c6b10395 0x2c455d438583d2 0x13142ed46eb8922 0x1bb60d88e988bb7) (w 0x3294379c4530c5d 0x257237fc3670df6 0x64c42f47018a16 0x141c51489508e07))) (q (q (w 0x1c1e28389508e0b 0x380c70f81b90de5 0xd9c55e46f38472 0x136426b84448e13) (w 0x140c28480f6888b 0xdf6030837c8e23 0x3152389c3c50449 0x60c44046ad8d5a)) (q (w 0x1c4238cc8390e2f 0x34044b6471b8f6e 0x1c9e505872e8e43 0x223a046c5030119) (w 0x1cae4888729874a 0x13b239cc7291339 0x156432883f115da 0x1d5639f8cf08ea3))))) (q (q (q (q (w 0x31fa3adc8ed1da5 0x2ef4774475f8a9e 0xd661ac88a88ec7 0x5d23b8c39b1d35) (w 0x38fa3b9c09d0206 0x270a3bacbe104e6 0x35723bbca430096 0x26b44ae47858d42)) (q (w 0x184c3cd47899296 0x211a309c2ff11fe 0x141428388390066 0xcc01f81de8f1f) (w 0x77c0c6885e83bf 0x77e3c78505007e 0x141c38c80330e71 0x77e0ef87410e7a))) (q (q (w 0x29e05381831f59 0x257239cc5051efd 0x1ce60ef87390a0a 0x18f23a0c5071071) (w 0x54c4e1878b0726 0x1e1628007018a 0x77c16281070e81 0xc0c2698b3c820f)) (q (w 0x54e17f88ff05ea 0x1e7c0c786210561 0xee45de80ff1862 0xfb4465815306ea) (w 0xbfc47f81ed163a 0x1ce4019810683bf 0xe4c1c68612820f 0x1c345df870e8563)))) (q (q (q (w 0x13642d184a085eb 0x26441a842b07fe 0xb440ad831903fe 0x20d20adc4030d92) (w 0xc0e3b6812f0806 0xb4436484770631 0x192c1a2831887ff 0xc7450580530346)) (q (w 0xb4441586c902b6 0x29fc30d415b83fe 0x38d42b185690f7a 0xd1632786d716a6) (w 0x38d470a839b1879 0x29fc3278d971656 0x118c42444a18dae 0x1f043e486148c27))) (q (q (w 0x19642b484728c2b 0x184c42542ef85de 0xc0c34844738066 0x20da181c2d10646) (w 0x13ec1f385570302 0x154c18884f71076 0x8f436784d509f2 0x11cc2dc8839134a)) (q (w 0xdb41b3882505a2 0x2fec37d879b06ae 0x1c541c58841033e 0x13e441d44f78dae) (w 0x11cc221883909f7 0x155e38a819f06ba 0x35fc0bf84730351 0x155c6f284530b0a))))))) (q (q (q (q (q (q (w 0x55c32c84f70a1e 0x67c4d28b6d0cb6 0x1b5c38a838b1082 0x17e451f875a8353) (w 0x16e45f0827b0606 0x11cc41281db1072 0xd5c1b6835d06d6 0x2db4054847500ba)) (q (w 0x1b44420819f134a 0x6a441f86d70e2a 0x14ac41d41a98716 0x39f470d84f913e2) (w 0x20e441e861f198a 0x20fc23980091c4e 0x11d4327865700ba 0x1c540d489a516da))) (q (q (w 0x6a61c58841033e 0x2a0406385451075 0xe0c32285f90e6a 0xc0e368882b0b72) (w 0x113c3ce87d70a65 0x3b9473e829f0db2 0x3945408dd5194a 0xeac420830306ce)) (q (w 0x19ec4158a0b049e 0x20f430f817f104a 0xe2c0d4884b104e 0x155e54084fa89ef) (w 0x1d847af8da316d5 0x8042f98d47039a 0x16842ab854b0eb6 0x282c1c584f70012)))) (q (q (q (w 0x13de41581a91096 0x19c04186eb0829 0xf462cb83d08c37 0x12ec058898f1a9a) (w 0x19ec30d80c1016e 0x165e41f83ed013e 0x104c0798c27158d 0x144033843d0e46)) (q (w 0x2aec06080890b32 0xfb42cb84b50aee 0x27c2a28503106e 0x1d6c0c588051076) (w 0x152c4128297055e 0x1b241c5817f1baa 0x209c4158a0b0756 0x13dc41f81a91096))) (q (q (w 0x5240ad80988113 0x26634b842b0646 0xd5c1b68ae30bf1 0x75c04c875b1bee) (w 0x282c368838b0112 0x22641581a91096 0x3b940c586d90bd1 0x5fc4128303194a)) (q (w 0x20f430f8bd318ca 0xeac420819f0112 0x20fc0d4884b104e 0x1a5c3ad408989ee) (w 0x3ce2ab88388133 0x149423440898112 0xa4c1ec815b8aee 0x2aec06080510162))))) (q (q (q (q (w 0x2014262873f013e 0x2a040c382971076 0x209c0bf88250772 0xa4c0ad817483af) (w 0x304028868f0162 0x20ec262873f1576 0x2014412809f1502 0xd9c1ab882702fe)) (q (w 0x282c044884503ae 0x212c36483ab1056 0x201415b838b0352 0x209c41583a9030e) (w 0x22442281a91096 0x2261cb805c80a3 0x2c61d182851d69 0x3062f18f490bcd))) (q (q (w 0x24120adc4a71ce5 0x141c38c41a9820e 0x8d611a875a83af 0x72a0e8c1d10eb5) (w 0xd52181c0ed05aa 0x1adc11e435585a6 0x216042875a86db 0xe8e2848b431281)) (q (w 0x2282118c2310eb5 0x18746f28e1f05c2 0x259466f8cc712e2 0xbfc47f83e707da) (w 0x6e44b181af12ce 0x85c1588a428857 0x85e3d6830d0426 0x10ac278811f0e9a)))) (q (q (q (w 0xbfc47f81b70372 0xb141f98bcf12ce 0x1d3421582168563 0x6dc0dc82b109a6) (w 0x23fc5e783f30a8e 0x85e162896705fe 0x36ea158ce4312a1 0x17842f183e703c2)) (q (w 0xf9c2df442b8236 0xe2c6e5830b08d3 0x198c08d842b0d5a 0x70c52144a78d8a) (w 0x13de0f085368387 0x76a29bc1b90af9 0x1a84551847d08ea 0x7c601681f083b7))) (q (q (w 0xe0a2bec9c30eee 0xb44756831903f2 0x21c05b45978646 0x4a4145887d013a) (w 0x165c58883190256 0x5241c182650bde 0x1abc19286c905a2 0x2134404832505a2)) (q (w 0x62c0cc8a81002a 0x14ec29645bf8326 0x6bc03385f901a6 0x21141558219043a) (w 0x365439986e70e7e 0x14b60f0875b002a 0x353405ec4bb0179 0xa2c29685730aee)))))) (q (q (q (q (q (w 0x33541068241051a 0xb4417f8321065a 0xbdc18e432d8d92 0xeac028820d108e) (w 0x1b24168868f065a 0x97c5ca432d904a 0x27c423838105ee 0xb4450580510292)) (q (w 0x148439b425f8d92 0x19dc00e898f02e2 0xaf425a84bb0b5e 0x15404f8b650172) (w 0x299400e417180b6 0x7215ec755098a 0xb0406980bf096a 0x9341aa814f057a))) (q (q (w 0x8141c1817114ea 0x16e190805500b6 0x1b24168832d04be 0x720a7c825002a) (w 0x263c25a84c507a2 0x3652069c0d3017e 0x263c12082870a42 0x12ec063816d1376)) (q (w 0x16e42a28019016a 0x3654373801c816b 0x22c41608287091e 0x2e404f80a1131e) (w 0x1b242a280d3016a 0x2d602c806100a6 0x20140a78825002a 0x5fc38a8cfd030e)))) (q (q (q (w 0x34e2df883b104e 0x52404f85a7083d 0x15cc6ca416d848a 0x12d425d8d4d0dce) (w 0x5c605b80b9050e 0x2e40b884c50581 0x123a05bc015016e 0x76425a85770cea)) (q (w 0x148c28183831a9a 0x35406b854502de 0x2dc050809d106a 0x140c04a40b9802a) (w 0x13e457a41719076 0x5b441d80b902e2 0x29d40568d4c8173 0x15d46ca81718dce))) (q (q (w 0x3652102caf50146 0x35449381711ae6 0x2e41498205106a 0x53c069868f02da) (w 0x1c5467e883b002a 0x20140bf88250b7e 0xd5205cc827030e 0xdb4126883501aa)) (q (w 0x165c0fc816d05fa 0x1a3c23b83ff03ee 0x34e19188250d92 0x282c15c81a3095d) (w 0x34c0ff80830632 0x61c40280b90646 0x1b24168882702fe 0x68c31f40b9802a))))) (q (q (q (q (w 0x2822069c32505a2 0x216c21e82bf1582 0x4a4201808f030a 0x34c50585ef0632) (w 0x16fc00a86c905a2 0x34e05c84c1064a 0x53e406818710f9 0x5c636483250019)) (q (w 0x100c0a7812901da 0x34e05c80d30982 0x5fc0a7c5071105 0x2e20fbc0b90b7e) (w 0x2b4c66642058a0e 0x21c5058b110632 0x216c302809d02da 0x4a410288611036))) (q (q (w 0x5436482d10256 0x7dc0a78187064a 0x7de2df80b901a6 0x83402a8101028d) (w 0x34c0fb865d0cf2 0x2e636480b9064a 0x19c59f40d38e16 0xaac56d821d10fe)) (q (w 0x7de399873f111a 0x15cc2bb80bd1f3d 0xeac145828d03ee 0x1d6c0f0820d19aa) (w 0x3e7c2a480c6817b 0x27c1d585730aee 0xddc0c188731416 0x5d4458801a83ef)))) (q (q (q (w 0x52404f81f70a8a 0xddc05e8ea11416 0x60c16880d310e6 0x151406340bd8172) (w 0x31e50583ab013e 0x21cc05e805b10e6 0x60c36482d106ee 0x21f202dc0d30172)) (q (w 0x11dc0ff81d501e2 0x199c7e1831d0bde 0xb44069805b0646 0x220c05c81830d92) (w 0x16e05c8183032e 0x19d4247850303b1 0xe0c2bb84b5015a 0x249c0b785231f3e))) (q (q (w 0x21f422b80d501ae 0x21cc05a8af510e6 0x185c0fc83fe816b 0x151405a83230b72) (w 0xddc27c887305a2 0x65c0c1805b1106 0x63442680b9026e 0x182a02dc0b90306)) (q (w 0xd6c32684cb0a06 0x220444680331122 0x14740c1888f110a 0x17c3ad805b0012) (w 0x263c6ca40b580c2 0x5b40aa80b70142 0x14c030805900be 0x16e41ad864d1dfe)))))))) (q (q (q (q (q (q (w 0x20f44228cfd104e 0x2438a8133016a 0x1d6c0ac858100b6 0x164c1a940538486) (w 0x18c40b5824d0b1a 0x3e41c181d50072 0x10c3028499030a 0xb441218053064a)) (q (w 0xe602d80090d92 0xdb465382450e4d 0x3e41c1873502d6 0xc940ae86050932) (w 0x242e486c905a2 0x29425c82a680a7 0x329c4c7845b0a92 0x282c1d4872d0292))) (q (q (w 0x1842f58b2d0d66 0x14c574813300be 0xe4331824b0e7e 0x185a01cc05b0d92) (w 0xc8c24c80538486 0xe602d82d10072 0x282c1c189a905f5 0xbea02cc3110756)) (q (w 0x12641c185a70e6a 0x344236800905a2 0x107430540a5803e 0x1ccc0aa85e30e7e) (w 0x7c28e87370d5a 0x15dc1358020816b 0xe0c33880b50ae6 0x29418986350292)))) (q (q (q (w 0x4a406a846d00b2 0xb4401c801f01a2 0x7e02d80090d92 0xb7201cc18d1455) (w 0x3e1200fc01f0a0e 0x1cfc31880350b2a 0xb4424c88950706 0xd604e846d0012)) (q (w 0x146c33786e90e6d 0x2743b9816b093e 0x1cfc1fe827e80b3 0x1cdc39986e702aa) (w 0xc4c02c83830ce2 0x1440b68035806a 0x33f434788050146 0x61c00a8847106a))) (q (q (w 0x147436487150306 0x4bc2ba858100b6 0x4b416e80390262 0x282c01a4059803e) (w 0xddc08180a302da 0x164413887310fa 0x15d4097813105ba 0x16c364801f025a)) (q (w 0xd654080f6803f 0x126430b4059803e 0xb4402c832502ba 0x30ea02cc05b0b92) (w 0x7e02c801f04ea 0x9343b9814d10f9 0x15140b78175013e 0x824103801b0706))))) (q (q (q (q (w 0x31c750401b90e6 0x21cc1bb82d10036 0x6e02d8183003e 0x8840fb8c210705) (w 0x13142a2850319d6 0xddc439801b0e7e 0x2436482d10306 0x6e02d801f0d22)) (q (w 0xe0c2a285030441 0x33f40288321040e 0x160400d8015108e 0x1474364871505a2) (w 0x16c00f86910012 0x6e01a82dd02b2 0xc9436486050019 0x7c0b8801a80b3))) (q (q (w 0x8c0bf887c814b 0x16405280fd01da 0x7c00d83250086 0x117a00dc2d100b6) (w 0x25b200fc605064a 0x8e283818b0a16 0x8e011850b111d 0xcea021cd4b0279)) (q (w 0x10ec2b6839d134a 0x6c0c5897112a2 0x1662838023025a 0x133c3618c1f0c6d) (w 0x1584019833b09de 0x16444988831102 0x4b409581290046 0xc9400d82d1021a)))) (q (q (q (w 0x9d40a740238a0e 0x17f41da821e80b3 0x19c04788810eb6 0x205c660881880b7) (w 0x51c0cc805b103e 0x142427f86730676 0x1a4c36181af0b7a 0x4dc00a82d10c2e)) (q (w 0xc9400d802300b2 0x254200ac14f0202 0x1b3c4a089650da6 0x51c00f80910d9a) (w 0x10c43089710c0a 0x8c00a817f0316 0x5600d83250a0e 0x7e23984f91071))) (q (q (w 0x5400d8183006a 0x16621188908047 0x140c1a285db1119 0x17c1458281110e) (w 0x222418c8b190b2e 0x224c02c837710f6 0xb4411e88730c2e 0x220400d85b908be)) (q (w 0x8c00a882709f2 0x26942b185d880b7 0x3794229805b0716 0x8f444083571392) (w 0x56416885b909f2 0x16443d88890b02 0x16e011801b1126 0x114c17785131afd)))))) (q (q (q (q (w 0x21fc4e48de507da 0x16e434c850306ae 0x1b3436788871102 0x222443d805900b6) (w 0x8c0ac801b1126 0x5401a40238b02 0x162011c02300b3 0x8e00a8023014e)) (q (w 0x166435818d108d 0x8e00a802305b9 0x16e31583db180d 0x196c32c83bf0dc5) (w 0x17e36b871d134a 0x1e5c61582830ea5 0xe6c1da8391187a 0x384c730805b00be))) (q (q (w 0x2cd202fc6d7031a 0x42c29283b31c2e 0x7a048c4910b32 0xbdc0a880350036) (w 0x21fa00fc0150046 0x383c38882591116 0x10c429940a59112 0x38e43ce87d50342)) (q (w 0x114c052805f1cc2 0xed41c889c91bca 0x21ec444839b0766 0x17e202fc1830dae) (w 0xd5c1db888b035e 0x15a428186e310fe 0x13e4440805f134a 0x2a04191875b0b72)))) (w 0x222401c82dd006a 0x7c0c1889310f6 0x5401182f70036 0x73)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,5755942663878540451868),(2,1182075622925584638699248678375628351238979588),(3,262474117966281354402810994707),(4,127008962437172),(6,9076626847211917049908),(7,1805979735667294212),(8,5172608729973948614067075218030724),(10,12282175540),(11,119860593524869),(13,17114259508),(14,119860593524871),(15,12281348120),(16,119860593524883),(17,12349530164),(20,30830818381368988665061396),(21,37936372719621),(25,16979533911),(26,1835160),(27,136349911810145),(28,100613703467060),(30,139104864706647),(31,140754468184116),(32,8560329651539981819929),(33,1835152),(35,47832446869511),(40,7047480478460130828312),(41,828760199649271860),(44,136349912072312),(45,563017030543646797),(46,4686036000755170132021),(49,1148550411634647175),(50,860288146155643045),(52,391835709247488007),(59,490936345016475656),(60,15099740184),(63,255041945181172799619350069264),(66,84121834545192),(68,4686036000755170074677),(70,16644644984),(72,77379554490038381133570129),(75,9408965512754617917630),(76,1031427681042202664),(77,4685981958111478079561),(81,1013422626637512837),(84,314474553042897657137050665020),(85,5719953972808401096545890828779538),(87,391853303446970375),(88,122106193817080500637327413),(89,15100477464),(93,110621361578704934185582662),(96,5172623585556725316543522345894022),(97,15089733919008555704326),(101,15435874329),(102,314474553079705560948094083081),(103,1416267480067650630022805266847264333396779012),(111,37782510923150869070675997),(114,72543961576791229438853144),(117,990907379897016372),(119,136354542321688),(121,10201251864),(122,10000425012),(124,55617007907890002828402740),(127,14647106643980540108804),(128,10268876852),(129,86321663090740),(130,15301640217),(131,139103322161207),(132,10000310324),(135,34088551653395),(137,270245117720600596),(139,2535563670041617366103649683841049),(147,554003234219024457),(154,117659959222405),(165,68177841971287),(168,16644243576),(169,17614360247762943494430723688135712772),(171,68727664525357),(173,62129655324689),(175,69827377209365),(178,1416267479403036632131254762764965254745407532),(179,1008923974476701769),(182,6383280597668063223860),(185,16644841592),(190,38084963779533401053650969),(192,572025877320769606),(196,69827377741871),(200,1842034377115516977),(206,950360687451996212),(207,548888),(209,95119098552372),(210,14647138180724011819012),(211,68726725288027),(212,1139534415145648214),(213,2150170653798176453410861072367660),(214,119687788433222472697184272),(217,139103053660256),(224,486444291670253573),(225,17614340000019892293831591029203410984),(226,10773132750418941878276),(227,10773348923201055662084),(228,10773348927599370608644),(229,828760198978109492),(231,92919806599220),(232,125905154768936),(235,15101247574),(237,2576143349062458126700080636739628),(238,1026915284316102788),(239,79328026404319143784193816997221708350167594773422084),(246,56628540227631),(247,17614360195764928077464281604348329988),(248,1365185175439756402694),(249,131954817982561),(250,436896997912944662),(261,819750800968704134),(266,572025879736918069),(267,4888615349400126452207059758129193),(273,255045269985431162929767718921),(274,314474552378742799696000467005),(275,2068969203979667413389927084244996),(276,1116962534630088791),(280,8560118003803140194344),(282,8560118009300698333224),(283,74962256284648831390654481),(285,224307217989731),(287,311992928758686608703401328670),(289,163),(291,454903699236659205),(292,7674773355910401163398),(293,1148550411634614491),(294,102266259734690),(297,69825297080375),(298,4686035973815725793318),(301,1031425481684066356),(302,7181492294),(304,77380661380303427321823394),(306,140200551833772),(308,4685981958110806786071),(310,631425288912419899384035377314),(311,16912310325),(314,1278049),(321,51682885181459),(322,572025875844210733),(328,172884213875445636268416117091897860112430),(330,68725852823612),(333,67625804152854),(337,20937612818534210775861838628795260994),(338,563012081197359145),(340,631424986976031819071848169606),(342,33539064520726),(344,8265105168125003227167),(345,684600475513184280),(347,1085469776657268881),(358,32038821863774984626946052),(359,51130982113309),(360,12282388532),(361,12550823988),(362,12013690932),(364,454903698095767557),(365,9334737104521325355032),(366,1278104),(373,101716839407668),(374,103916265316404),(375,4686036001306335371334),(376,56629546967087),(377,67294743390343628106073905321132367893),(378,77380587633869427754631340),(379,136901614297140),(380,846774597487591476),(381,846777896022474804),(385,828752501658509364),(390,11953940559863398596612),(394,609123930094064865852847890468),(395,855785096552431766),(397,571983915489803958286568579094),(399,101716168220724),(401,101717107875892),(402,101717107744820),(403,842263300809064500),(405,16912449561),(407,139100906020916),(408,77380661150554418940813350),(409,1116994424628641845),(410,8389484597),(412,1116994423688986677),(413,16912687228),(414,16912449633),(415,7181492262),(416,2150098843603716459575852614696964),(417,572025878931587117),(419,20771337599837721755763337266649415684),(421,572025878663061551),(423,1405099412452998438134860474997095350292127762),(424,563005483926495240),(428,3959857172),(429,563012083211083817),(432,68177841807427),(434,56630687965263),(436,2271892347914856037619194541916185),(439,1008859098928046103),(441,20771479608898340179036984503186063401),(442,391851654649405462),(443,1179673),(444,139100905775156),(445,139100905906228),(446,9076694405056833142919),(447,846777897297674292),(449,851275997957562420),(450,463909248687333417),(451,16107044961),(463,8892267487368790024334),(464,69825297080351),(465,67705491097558379209089062),(466,69824827285535),(467,563012082606710829),(471,1026935627428962436),(472,631419243840500862888850063522),(477,1010191112391524742975638306882),(478,2031683),(482,563017030140936269),(483,1751958533391704108),(484,508960090381541455),(485,563017031214538825),(490,4685972942113311342617),(491,1459221259950268420),(492,9445881516150522347727),(493,68727664648261),(494,1416251145350639387828178981908067832138088452),(495,1085494519158644788),(496,17614299400528691672187350071822712853),(497,1906761920934667505250779770560516),(498,1026932878649892996),(501,508963389319012425),(505,562979093835259945),(506,55528894382125),(507,232759022629158868273273552900),(508,12214255641),(509,1139528366891671624),(512,68725651234869),(514,1135028614817218715),(516,8523251547150365376551),(517,1010196854899879905402200621122),(518,828760199582089268),(519,1139514621251829812),(524,16107372656),(525,549493036447866899),(528,490925348289355796),(529,139100570230836),(530,572025875709927444),(531,37783470270965980770877486),(533,609138438975003871652071530521),(538,15053020595190753755202),(539,16912449560),(540,1139537163924217958),(541,1139533865389334624),(543,1139536064412590180),(544,77078319244940828349309135),(545,2576175538225075449395465035399212),(546,14161658060),(547,633902378359595112352035946518),(554,18135916674773720695455750),(556,2576175538828173128982547298197510),(560,68726724927539),(561,684616970737999896),(562,1008876143908749399),(564,9408924972660919164967),(565,1842040974185308206),(572,572019280922140745),(574,69827176546359),(575,1026890542418264151),(576,932341889620869256),(580,563009331076177940),(582,68726724927508),(587,563012082606710804),(592,38388006967747942606889026),(594,4899495977),(595,631422266376505425373113540633),(596,9445881516150925058238),(597,101553901355195060925857864),(598,563009333156831302),(600,572025879736737840),(606,8892253978219175354504),(607,4169401060405856100425),(609,633902376145341804362129260566),(611,4612235519709502054408),(612,262473514794756239832709087236),(613,1071984270166769830),(614,269902968640626434001976442908),(621,778601282009859692592784109332532559220653321422138359852),(622,103365100068916),(623,68723168157716),(624,53332421566486),(627,633902378470018916152197267508),(628,10268246046),(634,14499438108649850052614),(635,1008898132195074103),(637,118207701319704),(640,572025879535558743),(648,4612140932571314167849),(649,51133398310982),(650,51132458672198),(651,1008890439170834528),(652,32040260853936719080628262),(653,121508518387858),(654,249),(655,8228238769199542075532),(664,274854729019061315146927759404),(666,10268450888),(667,563009333827641385),(668,9408924968811823866001),(671,802222928558244470100425490481),(672,9445881510652964102334),(675,68723168157732),(677,563012079989465129),(678,279256165937225769),(680,562984041973194793),(683,14429650968),(687,4686022487208381456452),(688,139652338819167),(691,21104029989324616059761416218450690079),(695,572025875844210729),(696,866596113275202469472042975262),(701,84672462872628),(702,18740379584585983353618453),(703,8560329707622524969126),(708,69826370789398),(711,309514329703673219129381273604),(712,123159664312345),(719,76171182140351089174880404),(721,15436906723),(729,563003285842878544),(730,454896551404675113),(731,2555860942179479882243254735912964),(732,10537312308),(733,2576175538829833561149505236582446),(734,2080894),(743,563017027187785773),(744,9297731038477849911349),(746,328791911534084101),(747,77077913376038260135559344),(750,563017029201076269),(751,594281345004146868788713799732),(754,68726255394893),(760,1022418281489924148),(765,14942173484365392265222),(766,572025878663061566),(770,86321931657268),(771,14647043593583743614985),(772,11953940563712092479558),(776,77077913371533560258347208),(777,1134990677504614424),(778,152464114680003253823326610698850307424272),(780,13422362649),(785,1148557009375387855),(788,140204713058509),(791,13429734148748914294828),(793,689104075140694071),(797,77380661434359819607441570),(799,828760198978150452),(801,828762947757178932),(803,232759023551496071958751133700),(804,1135039063399170220),(815,13503584177088541343790),(816,17614299425299583302691257629165535298),(818,1031424930250530868),(822,3800421132487614603289),(825,1139511321576022068),(828,9408663727593414115380),(832,77077802650515278864507046),(833,563012079385419817),(836,4169450593401734242312),(837,55616048501530842670792756),(853,631424381885793075820741197876),(854,1148548762098712766),(855,846777896962039860),(856,1112490274037334068),(858,103366442246196),(860,124809335308436),(862,8892375604550803234868),(864,1130504672546816052),(869,238718270792998917),(873,572013783363952671),(878,42540285934638844825996181465808109734),(879,572019281995685910),(882,68177841807390),(886,490921499461754888),(889,110016861775403971802210345),(895,110016861820450416187842604),(896,117658012811350),(897,117658213949526),(898,14362550358),(899,117658012614742),(900,68725651185684),(905,2576175541549400078894363407040573),(907,14362001433),(909,201),(912,1117015860943970359),(914,123705259261976),(915,633902378359595186575514108066),(916,1116962534630023223),(917,1116992771669819479),(928,123709420126232),(931,2555860942180513008015369606545454),(934,1751936540138848260),(935,391858252256043033),(936,508963389251969103),(937,1787965337157812228),(938,1148550411231813822),(939,1751958533056086060),(940,1823994134176776196),(941,1376296),(942,1842008532686258180),(943,923341288241266833),(945,16617114680373791856355710668324012038),(948,3318037),(949,3350805),(951,16321605477540953080250372),(952,69826572435503),(954,572017632728195119),(955,34088551882759),(956,3318043),(959,1004359347591520278),(961,3219749),(962,563017579560869933),(964,74961296923356459604623382),(966,3252519),(968,3350823),(969,1769972931565568044),(971,1783483730447679532),(972,14499618272979467206722),(973,1819512527466643500),(974,1842030525603495980),(977,56631425687559),(984,3318085),(988,3318087),(990,14942340130748496445506),(992,14610298737421724516418),(994,69824827088921),(996,2271892347914856037619194541916176),(998,3318097),(1006,3318111),(1027,4685936913317500477465),(1033,70126220505421030774726681),(1049,1835033),(1069,1008886589873487968),(1074,3800421132488487018521),(1086,80273342496798),(1093,328789163828871193),(1100,631425591586668718407550746814),(1107,1008859098928046133),(1108,32989308690452),(1112,9408924968812025708689),(1118,463918595274121235),(1122,495452590436966473),(1125,495452590638293065),(1132,454900949786730537),(1151,1491011),(1158,2576143349063638848935083852873732),(1159,16643981409),(1164,2150098844208105591415721020260358),(1170,1116962534630023193),(1172,47832447205407),(1173,17614360195764021198591594200123359236),(1178,1116972980930379896),(1180,62129655382077),(1182,77380144857964065217847501),(1227,1157565307067269232),(1232,463922444504809545),(1234,69827377741886),(1235,572025877991710751),(1238,463922444504735766),(1240,1071984270166614182),(1242,314470321470415540720478142508),(1245,8117549263472565567628),(1246,67624126308374),(1248,51682885394454),(1252,69827377725500),(1253,60480052568134),(1256,1116958681976946713),(1258,633902377325933420680353144854),(1259,10268442696),(1263,100065826373686),(1270,30240126828564),(1271,16107044889),(1272,262470492037476332793191841836),(1276,9408695262688423854230),(1281,123614657439076978249580550),(1285,1148522920622260386),(1289,17046528094),(1292,140204712927420),(1298,563017030140600349),(1299,32989040254996),(1300,14362091606),(1301,10200784920),(1302,69822679760934),(1303,454896551270432809),(1306,572010484829143110),(1308,10201341976),(1312,108307264643142),(1315,66496380738436621734060102),(1316,391843405828882440),(1320,311994441502403637526588129310),(1322,310770916827136005),(1323,563012082606932016),(1325,32989040255012),(1328,62129655382057),(1332,15301640289),(1335,10773389486384832880644),(1337,9445818464106941382829),(1338,1148555905367113890),(1340,360328107062009881),(1341,423386197420032007),(1342,30240126844950),(1343,68727664943149),(1344,1245281),(1351,563009333827764284),(1364,47832447107103),(1366,100061396803607),(1369,1044961022799282309),(1372,3726571094801937383449),(1374,563000534983155732),(1380,69825095983126),(1381,7674552683927042113669),(1382,563017031214735452),(1384,563017031214342189),(1386,423386197419933721),(1388,17046683673),(1389,328789163828887577),(1390,15033171993),(1397,4685936913317500280857),(1399,495452589698629654),(1400,4685981958111276752969),(1405,60480052568102),(1411,56630419439654),(1415,69827377872990),(1417,563017031214735420),(1418,9076870067985174544455),(1422,56630687752199),(1427,8855401035659521876039),(1431,463922444773285961),(1434,69827377856604),(1438,463918595878494230),(1440,1080963973643952151),(1441,495452589698654246),(1443,633902378359595160180791853078),(1446,609136323133165828765366542398),(1453,8117414159882394960005),(1455,463926292795432998),(1456,69827377684511),(1462,69827377872958),(1466,572004985123282975),(1468,77075810226508334890238102),(1469,563012082606874641),(1471,309519165997544756919495245870),(1473,122407650373614628820762655),(1474,138003474841748),(1475,2555846082366163931527589801771038),(1479,30528181174660752589791238),(1481,563012082606710825),(1483,47832447107091),(1484,860283745827127432),(1488,563009333827960868),(1489,508960089106317320),(1497,495452590638030889),(1500,88255274414892394825711620),(1501,463918595744276548),(1502,47832917008403),(1507,463924642386993193),(1511,391843407506776071),(1512,83572682702980),(1514,16912310332),(1515,572025879736918076),(1516,51130847756317),(1517,8389484636),(1519,136347495702553),(1523,67706598095883976588689504),(1524,90712461066248),(1528,563012082606768164),(1531,30239858483222),(1533,8389361723),(1536,59380540940324),(1537,463924644064911433),(1539,59380540940356),(1541,55531578957860),(1545,8523595835),(1554,22542538678277),(1560,1033125766064871882756),(1562,51682885427219),(1566,2576128491667288936085707345477676),(1569,2271899778577775274351287710793772),(1572,77078097884011944036024486),(1573,1819512527466668073),(1579,109414628007944),(1580,2576128491365168170659189658861612),(1581,1008859098928046130),(1583,463926291520200745),(1585,463926292258414633),(1586,508963389520404559),(1590,391853304252145685),(1595,563017029805056045),(1603,563005485335814217),(1604,1067478469435760772),(1605,684594975807545368),(1607,17614177713508382658974751463701684228),(1608,56631426162767),(1610,14462814868921438027822),(1611,136347495612440),(1612,8523251547150365376678),(1615,77078097884011393944461510),(1616,8053768216),(1617,68725651431484),(1618,68727664902197),(1626,9445872513900143747292),(1628,563012082606833724),(1629,563012082606833717),(1630,252559716987521837668862312452),(1632,455617247499303311754627047497),(1635,1085497268072390820),(1637,1080995317645303982),(1640,262463237744553761983627837444),(1644,68723033915428),(1646,5839020087),(1647,1148550411634647238),(1651,9445881521099398504670),(1653,1153045214564843677),(1654,5839020054),(1657,9408924972660920205478),(1660,1139548160517439645),(1661,262473513798478917671705632772),(1663,69827377741879),(1664,1116958684795822135),(1665,572025879736934455),(1666,9335137996365948010660),(1668,572025878663061559),(1670,71939646596753318401589398),(1673,69823015346224),(1675,69822679760918),(1678,62129789542417),(1679,1135039063399170237),(1681,62129789599785),(1687,1148557009375502556),(1689,1148557009039925468),(1695,2028404386586195586886435954900998),(1696,1116992771199869015),(1698,118478530806414892184436742),(1700,4612235519709502054470),(1701,1179745),(1704,262460819745340580137078677510),(1705,423386197889835030),(1706,423386197889835033),(1709,572017631654699070),(1710,563000534513369133),(1712,391858251249369095),(1714,508967237542551600),(1716,1008926177124515936),(1718,436896997912944708),(1719,69824827088918),(1723,454892702778335252),(1727,262472305979671133941301526556),(1728,572024230469533775),(1730,423386199232208969),(1731,572004986935435337),(1738,77078245444448234050519202),(1740,391847256133115929),(1741,572004986935042073),(1742,454892702644117512),(1744,684616968187600920),(1745,963883583378350217),(1746,1148550411634647206),(1747,3210062261837581459476),(1749,463901001746030614),(1752,851250156950921317),(1754,30240126902292),(1755,70126220757660545743331415),(1763,572010484828921881),(1765,391851654649405465),(1766,262470492037476332793527459884),(1770,68723637919792),(1771,2150190453584401461496005454520324),(1774,3800452665382795665449),(1775,311994441502579288907440308268),(1778,69827377856572),(1783,495452590168531017),(1784,463922444504735795),(1785,454917443333464069),(1786,279807395833728110513388732462),(1787,62126568210473),(1793,68723436593188),(1794,34088820334630),(1795,572024229798355023),(1798,572013783632502857),(1799,277331515939669825596911108140),(1800,55528357437448),(1801,463926292795170823),(1805,68726725271643),(1806,15089828501747556081668),(1807,68726724976693),(1809,12819284141),(1811,68727060545581),(1813,119989097659022580941733892),(1817,262474118076930293647676858374),(1819,52232104517700),(1820,1819524075560099884),(1821,262472305979671133941301526549),(1822,463918595274367007),(1826,53332152868895),(1830,56631426015279),(1832,900773257627107383),(1833,98531217785703672605704233),(1834,62128782958640),(1835,139653077254168),(1837,1012666085185398941849200246788),(1839,572025877991931983),(1840,68727664844845),(1841,727939572700690847966047551493),(1842,391858250309730311),(1847,8264605268565895340073),(1854,8389492795),(1855,7584178217),(1856,1130507972356915350),(1857,262474118076966323544475885574),(1860,26391030702085),(1863,9408924972109151125670),(1866,29140078370836),(1871,314470926228392185669124931588),(1873,14610330271413866733609),(1874,1783483730783207455),(1880,9445881521099398504638),(1881,391853304319385607),(1885,9408979015306290380975),(1889,8264965587876461969504),(1890,16321605477540953281576964),(1896,1819512527802261548),(1899,13422567496),(1902,391858251249393671),(1905,88859848212345678522023959),(1906,68726725247029),(1908,2028404387190916764624879892971526),(1909,1819512527668027438),(1910,563000534983155748),(1915,15435874401),(1928,14905541237437054664757),(1935,69827176136751),(1937,123157516566553),(1939,628947897750361596845895303334),(1951,62129655373872),(1953,9408956494009484279928),(1958,609126650177158998776142250116),(1969,6936718951975306297477),(1976,8560329707621518287023),(1996,9408884439714383716527),(2005,16643981337),(2009,262473816140686350512724017158),(2024,6443040793),(2028,15032631321)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2739457 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2417c8db11109 0x12844458887035e 0x13e4281888110fe 0xb7401a82d10b72) (w 0x60c449887b1112 0x1d6c1558015003e 0x6c01180390646 0xcc27c88808037)) (q (w 0x7c0c1801b1122 0x8c17b803502a2 0x129448b4015802a 0x7e01989048037) (w 0x1d6a011c073019d 0x1cfc1ec40398c06 0x2963078dde80bf 0x383a053c6c90e4d))) (q (q (w 0x147444c40b58c1a 0x2e612185de816f 0x14c205ec60d1885 0x9dc3ba40c78c1e) (w 0x34632b85ba819f 0x3c7a060c6c50181 0xfc417740d38dae 0x35e312853e81ab)) (q (w 0x1d6a076c2b90eb5 0x68c3ad40f18576 0x3f62ff875a81ef 0x1d6a085c5f30eb5) (w 0x17dc3ad412d8c02 0x4c615f875a825f 0x1d6a099c2b50eb5 0x24c3ad408f811e)))) (q (q (q (w 0x22e045875a8127 0x1d6a041c0830eb5 0xca43ad413d839e 0x536191875a8293) (w 0x1d6a0a7c1f90eb5 0x7f43ad415183f6 0x576101875a82ab 0x1d6a0b5c2010eb5)) (q (w 0x74c3ad416f839a 0x6160ff875a82e3 0x1d6a0d0c31f0eb5 0x8ac3ad41a3845a) (w 0x73e119875a839b 0x82a0e9c22f0eb5 0x83c0ee41d5841e 0x776107833683b3))) (q (q (w 0xce204ac20f0129 0x83c19941f7841e 0x7ee33d823683f3 0x37920fec60f069d) (w 0x170a0ffc3710dda 0x118466c420183a2 0x8163628c9e8407 0x328a105c18b10f9)) (q (w 0x216a064c0c90b1e 0x752105c20b0a0e 0xc94357420d8512 0x4bc624420f85a2) (w 0x82c5e8422182d6 0x2e3c3538e648417 0x9ec0ed422b85c6 0x76e183830b0596))))) (q (q (q (q (w 0x2ec2688e5b0ff9 0x2ee45e83ed0546 0xe5c23e8e6103b5 0x175465e41db8dae) (w 0x74a116c04f07da 0x3994113422f82de 0x3c4099824c8467 0x8a61148af0846f)) (q (w 0xc3204ac0950491 0x2e0c3cd423d8f66 0x6742714249847e 0x1d3c2e58a7c833b) (w 0xbe212cc6a30236 0x14bc148425f8586 0x2cf2135c9c90a52 0x171213fc3ed160e))) (q (q (w 0x246422c42818d72 0xa1e1af800101c6 0x131c275807d0045 0x3c42011c6d70302) (w 0x209c2b180230f7a 0xcc448887b1112 0x27c2011c87f08f2 0x1b5c5688c8f050e)) (q (w 0xa1c3128ca4850f 0xa1e0c486d708f2 0xba433e8031082d 0x1d4c1b38ca501c6) (w 0x304c56887970c0e 0xa0c1438ac90232 0x1b5c0118b0f0312 0x2244444887b10fe)))) (q (q (q (w 0x2d84011c033104e 0xa0e01988488313 0x8e01181890f8a 0xc741c586bb1699) (w 0x5ac18d810d062e 0x9ac26641898d9a 0x17465280d30722 0x222436b83671392)) (q (w 0x158c2b080331122 0x1c540a481890ada 0x11e409b819f09ca 0x8741f78e8284d7) (w 0xaac3128165019a 0x329406986830722 0x222436b836700ba 0x872066c0331122))) (q (q (w 0xd8c741875900ea 0x37dc08e81211dd6 0xe746b787710556 0x15b41d08a130ada) (w 0x398a066c715019a 0x1e340d2800100ea 0xbfc066826a823b 0x21e2066c137033e)) (q (w 0x67c01988910112 0x244a0d2c023026e 0x2dd4135c01f16c2 0x8c27280cd034a) (w 0xcc5b0894c819b 0x261a066c0cd10fe 0x221c272843916c2 0xcc4a640cd819a)))))) (q (q (q (q (q (w 0x6963278b0f15e2 0xcc44888890941 0x4dc0cf81a50ada 0x71a011c0cd0046) (w 0xb1c70182e5005a 0x3363c1879306be 0x89a0d2c39d00b9 0x5041648dd70096)) (q (w 0x1f40dc8d7705b2 0x1340a042279572 0x32e44b540498092 0x4a47a6428792c6) (w 0x6bc14b81cc8513 0x16840b88ab28517 0x9ec719428d8216 0xc7403281ce8523))) (q (q (w 0x53c1264065862e 0x2de450582d7062e 0xa4e0788234829f 0x1f22153c44b170d) (w 0x11944b742b58892 0x142c4b682b98876 0x74432142bb89ca 0x6960d28882857b)) (q (w 0xc1215cc4e50571 0xbec0d081e304be 0xa640f1821884bf 0x1aba15fc1af01ee) (w 0xb4c55481e30342 0x97c15f824d1106 0x97e13888b30726 0x4340d0808f028d)))) (q (q (q (w 0x63c5fb82991036 0x97c48342bf8772 0xe4c15f425f841e 0xe0c4308015120e) (w 0x22cc080825f06ae 0x70c774425f84e2 0x1ddc1dc8bbd03da 0x70e1c982c50a9a)) (q (w 0xafe0b5812f039d 0x5c40c28be7029d 0x3f411a81cf02de 0xafc4b28afb12c6) (w 0xa744b5881b011e 0xa5c13b8273053e 0x220a0b8c1491166 0x5c4139c3b90732))) (q (q (w 0xa64139417186ce 0xd9c0e1890702e2 0x25bc4b3891f04be 0x142c4b684e50876) (w 0x22a20b8c2bb12e2 0x11bc277425f86be 0x294342427389e2 0x1dfc3404277854a)) (q (w 0x33423a8c94853b 0x259c1d18b5f1342 0x10ec4b781710576 0xa7e285896d09ca) (w 0xb4414f822112c9 0x25c4364867b0d76 0xaf44b142218576 0x259428b8b5f053e))))) (q (q (q (q (w 0x88418e816b030a 0x53c12786c90cf6 0x22cc15d89710292 0x198c0b58d0c830b) (w 0x4840f84221825e 0xb0c0bf82e305ca 0x19e418e83671106 0xaec4b886c9026e)) (q (w 0x25b4272843b12de 0x612090c10d0a16 0xfb409081e1160e 0x25c4086822112ca) (w 0x25920c2c1490576 0x9fe0f0816b04fe 0x1e643c9851517f5 0x197c13287f5049e))) (q (q (w 0x19342688475053a 0xfb45778b3d135a 0x26c40458288853b 0x198c15f822119e6) (w 0x9fc14e8965025e 0x259c459891f030a 0x142c4b6843b12de 0x1b2433d817109ca)) (q (w 0x275c0a482bb12e2 0x6bc0a281d2830b 0x61448381a10a8e 0x25b4272843b12de) (w 0xfd40ef42218a16 0x25044b189650a32 0x88401c80fd025e 0xb142a384df005a)))) (q (q (q (w 0x4dc4b381a106ce 0x10ec4b78185120e 0x886285896d09ca 0x220a0a9c30102a5) (w 0x4bc4a089651c7a 0xe60c289070072 0x32241d7866b0d29 0x10141a480eb049a)) (q (w 0x74407b814301b2 0x151c26c82d50d6a 0x22c0d785170416 0x73c0d180850126) (w 0x25bc45982210072 0x1394285896d0876 0x61448382bb12e2 0xe60c2890709ee))) (q (q (w 0xe601c81310085 0x10e59e81791341 0x337c31c8a750551 0x36941038209198e) (w 0x22cc441804312ca 0xaec4b886c909ca 0x2592049c5091282 0xc3c4418da50086)) (q (w 0x30c206cc2bb12e2 0x2d41508e8917b2 0x3bb470182c908a6 0x6bc7328cd90406) (w 0x14244a080d90126 0x19ec0b881370b4a 0x25b421d896f06ce 0x142c01c81f909ca))))))) (q (q (q (q (q (q (w 0xf4c3168cd081b3 0x275c7328e030592 0x6e451788d90a6e 0xd9c0b88967123e) (w 0x142c4b6843b12de 0x282c18a413189ca 0x114c05a824f0542 0x33647768e030586)) (q (w 0x220a0c2c6c906ce 0x6bc66389650086 0x25c4459861d030a 0x241c33d81710576) (w 0x258c2848941042e 0x25b421d896f0072 0x25920c2c4e50a16 0x220c31c8043198e))) (q (q (w 0x80c0d7809304ca 0x250410b8907030a 0x4c44b1850901b2 0x25bc01c82bb12e2) (w 0x1394285896d0876 0x32441f886088127 0x1ef43d8894112ca 0x114c3f78509198e)) (q (w 0x1bfc0d789630c3a 0xfcc5178ca50df6 0x1a7c35184d119b2 0x259c48f80930d4e) (w 0x25bc1b380390cf6 0x1394285896d0876 0x3a400787668127 0x2e5c61280af001f)))) (q (q (q (w 0x240f0890701b3 0x25c409b891f1b4a 0x14244a080390576 0x7a406c41318126) (w 0x1994761800c81b3 0x36448386c9064a 0x14244a0813112ca 0xaec4b88137123e)) (q (w 0x3604980db0072 0x16da06cc015120d 0x2ecc6318b97184a 0x247c70980d903d2) (w 0xe433d81710576 0x4c600689630126 0x11c1858e111da1 0x1d943b4874d024a))) (q (q (w 0x2c52074cb9701d2 0x154c278838b0d5a 0x30d4269811f177a 0x3a40f081e7001e) (w 0x104c4a0400f8d8a 0x17ac2f183e70bea 0x9c0f085b10b36 0x9e0dd8c25005e)) (q (w 0x198c013800f01b1 0x258c09889650d8a 0x259c48f8093001a 0xe415d8971026e) (w 0xd046f989d6801b 0xc241838e61071a 0x1a9c34f86a309a6 0x10ec4b78967123e))))) (q (q (q (q (w 0x3e285896d09ca 0x1a947688df30eb1 0x2bc5cb83090616 0x17ac730894103c2) (w 0x247c35986d5040a 0x10ec4b7803912ce 0x1b14285896d09ca 0x9e15d89710cc6)) (q (w 0xd047478df31281 0x1a9416581e11cc2 0x2ef4183830b137a 0x154c01380b70716) (w 0x3c27884ef07ce 0xaec4b88967123e 0x139421d896f0072 0x3e06c850b12da))) (q (q (w 0xa846258ed11c09 0x25941b7800e804f 0x36401c8e6f01b2 0xfa471b84ec801f) (w 0x66c29787c107ae 0x1be437e869f0db2 0x1ec0e48a6f06d6 0x1e040138bb90432)) (q (w 0x1d643a987b30ef6 0x259c48f875d0e9a 0x14244a080af026e 0x10ec4b78aa9172e) (w 0x9e285896d09ca 0xf9c1f68cdf12c9 0x7845f485c2805f 0x24e6d285a10bda)))) (q (q (q (w 0x25940f48a55004d 0xe420983cd0126 0x14244a0802f01b2 0xaec4b8800f12c6) (w 0x7a46d28964805f 0xbc03a802703c2 0x3c4b185091282 0xe415d897101b2)) (q (w 0x6e422980b4801f 0x3a542468abd04be 0x34007836705d2 0x25bc0b8867b0072) (w 0x1394285896d0876 0x66c021823a801b 0x1d640b084d30836 0x1df41eb8eb31232))) (q (q (w 0x1e743c9879b0f66 0x5c409b8967123e 0x275c0fd83670d06 0x344b5862512c6) (w 0x25b421d896f0de2 0x220a007c4e50a16 0x25bc2a5800f071e 0x344b584e50876)) (q (w 0x9e0db850b12da 0x3cfc24e86d91c75 0x9c53086f9091a 0x275c1558967123e) (w 0x25bc1b3800d12d6 0x1394285896d0876 0x109c72a8d84804f 0xd9c6518ee50df6)))))) (q (q (q (q (q (w 0xba4744800e805f 0xbc01382031c06 0x5c448f82ab13ae 0x25bc1b3800d12d6) (w 0x142c4b684e50876 0x8fc0bb89c0801f 0x33642a38dd50492 0x80c31386251c06)) (q (w 0x5ac085857e804f 0x23141f38965005f 0x25bc284894101ae 0x1394285896d0876) (w 0x9c006896b0cfe 0x1a94313879d0f66 0x33641018e03120e 0xaec4b3891f0a8e))) (q (q (w 0x25bc006896b02e2 0x142c4b684e50876 0x19fc34e86f8804f 0x9fc1f683a31dc6) (w 0x42c0f0894112ca 0x52411a81cd025a 0x25b421d896f120e 0x23c14b84e50a16)) (q (w 0x344b582af1036 0xf1c3bb87628073 0x137c01681c70f02 0x3343c58039058a) (w 0x5c44b3891f04a2 0x139421d896f06ce 0x9c0d7850b12da 0x2d1a01cc963001e)))) (q (q (q (w 0x53c36a869f021a 0x24e364824f14fe 0x216c441802519f5 0x964b3812b0252) (w 0x5ac3988ccb0e5d 0x27e418b82410d6e 0x5240498025029e 0xe2c45389070d92)) (q (w 0x3c01380391baa 0x25bc15d89711166 0x10ec006874b12d6 0x258c28584e512da) (w 0x241c1618c5a801f 0x7440d086430396 0x964b1800f0202 0xb2c3cd83cb0f79))) (q (q (w 0x389c4de8e550aca 0xe5415889290246 0x5c44b3891f1106 0x139421d896f0556) (w 0x25ac01285091282 0x241c285896d001a 0xdca007c00f002a 0x6740d08df7036a)) (q (w 0x1b640d783cd0a4a 0x2c4c5f882870dfa 0x39f42d28967123e 0x3002012c96b0c3e) (w 0x29458e8c070bf6 0x1e6c5de86871e7e 0x39f41b583b3076e 0x40401240278c3e))))) (q (q (q (q (w 0x10ec4b7800d001e 0x96285896d09ca 0x14641d381df1c65 0x35840128b931f66) (w 0x1a8434f803113ae 0x247c5898bf1050e 0x16940b8813712ce 0x25ac007861f1cfa)) (q (w 0x139421d896f001a 0x247c013850b12da 0x3c0b882bb12ce 0x10ec4b7800d12d6) (w 0x9e285896d09ca 0x241c0128357041d 0x5ac0904025804e 0x27c4632827312ca))) (q (q (w 0x524227869f0db2 0x32ec7728ca5074e 0x259c48f80251726 0x3c30f8e7d02e2) (w 0x10ec4b7800d12d6 0x241c285896d09ca 0x194118400d804e 0xe6c32d8b6c801f)) (q (w 0x2c3c72681aa804b 0x16744da871d1396 0x6fc2d640278dae 0x15e46b440398c5a) (w 0x22cc31481b30c76 0x25bc21d86c70c46 0x93407b823480cb 0x1a6a02ac15100aa)))) (q (q (q (w 0x24e07e863901e2 0x91c20a83650175 0x16741f68223190e 0x35e2f6893c819b) (w 0x198c2eb8a7304d9 0x15602a81a281b3 0x8400e80170415 0x13443658c8e802f)) (q (w 0x82a00ec9a10d4e 0x3a604280218116 0x5341bd80f706fd 0x49600689508243) (w 0x139c090809905e9 0x4860a682430dc2 0x8d2095c1910869 0xc9c09980550042))) (q (q (w 0xc0c07e860501f2 0x192010c1d10342 0x2dfa032c96f0e76 0x1a8c2688ca507d6) (w 0xbc4021838f0d3e 0x19fc46240f987da 0x1a7c3518dd5194a 0x354207cc04301f2)) (q (w 0x2d4246412d84f6 0x16146ae413184be 0x5463158ee4829f 0xb141f0814f07c5) (w 0x53e26f8547005a 0x20ea07bc0f70525 0x8dc15f4171824a 0x326409483a901d2)))))))) (q (q (q (q (q (q (q (w 0x5ac4d881491a1a 0x73a074c663025e 0x4a6097813302aa 0x1684004842b120d) (w 0x15f41e3876482ef 0x6fc003802d01ce 0x15c030800e830b 0x1684085857f0182)) (q (w 0x38ca007c16b0d8a 0x146470f869f1dba 0xd9c30f83a71626 0x18622e8d1e80af) (w 0x34ca0c8c32b1091 0x2d6c17c419b8c82 0x11c469141038206 0x67603e8495082a))) (q (q (w 0x1a1a0d1c68904ed 0x11bc2b280a516fe 0x354c16581e303d2 0x24a45548e2706ea) (w 0x6ae15583950246 0x3cfc37e82a709dd 0x189c34f86d914c2 0x6ce155836b14fe)) (q (w 0x29220ddce550ae1 0x6ea038c0711d12 0xaac1a08c350766 0x6cc76887dd071a) (w 0x11c3ac41bb8236 0x3b440dd8b97043a 0x1c408d81830366 0x6cc03882cd0556)))) (q (q (q (w 0x11e08d82ab0306 0x6ce0008e891231 0x6ee6d280630419 0x8aa0dfc2c507e5) (w 0x35c00b41c98372 0x35e331873f0496 0xd20e6c57d0a8d 0x73426f41df89fe)) (q (w 0x79e3d88608839b 0x27c20efc4f903bd 0x21e20fccd7f1aba 0x2f470f41fb8316) (w 0x1dac3d942038472 0x8260b58cf2840b 0x8366918a510a95 0x1b603681eb0435))) (q (q (w 0x7ae1f98a2f0169 0x2f43d883d70abd 0x380c51787ef036e 0xb1c70f835f0de6) (w 0x149c29586d70472 0x85e08585c0841f 0x44a10cc4f912d9 0x644dd411386e2)) (q (w 0x153c29e80168437 0x88e5ef896c8443 0x29d2115c2430499 0x90c1c142318486) (w 0x8de121840e846b 0x98211cc2431b29 0x90c136423f8486 0x91e12183b08483))))) (q (q (q (q (w 0x29a124c243056d 0x90c01040a78486 0x3a612180e88043 0x36202ac24300a9) (w 0x33c10e40d98486 0x8c411c40cf83ca 0x2614114894a83cb 0x85e2d082168453)) (q (w 0x16840b5810b0bc5 0xdf435982a88463 0x1be211cc5e31362 0x90e36b89c9099a) (w 0xb320c4c1490311 0x5cc4b640ff81fe 0xf9c0174173921e 0x9463808838849b))) (q (q (w 0x20c20b9c51d02e5 0xb8437e426193be 0x1acc682426d9742 0x2d8443c4277996a) (w 0xa1e70e823c84ff 0x992144c27b0ba5 0x9963aa866914e6 0xa4e44883a51225)) (q (w 0x198214bc6d31121 0x29042e3429d8b06 0x24c0b786390922 0x27541ba409387da) (w 0xc1c2708dcc82df 0x15542ac82a2853f 0xabe38d8836854f 0x8c2158c4ab0b15)))) (q (q (q (w 0x10e44c342b78d9a 0x13440bd8b868577 0x1d3c2798495093a 0x29f413c822d082a) (w 0x46c6cc80dd027e 0x125453c422d8052 0x130c4d642bf87d2 0x149c25f42c187da)) (q (w 0xb5e1f48608859b 0xb6638b84f90069 0x252177c1df0e2d 0x398c3a940958436) (w 0xcc4cf421b8f1a 0x2b6c13c8dd485eb 0x8f213cc7971d46 0x38ac209423d8276))) (q (q (w 0x131c17bc4c90f82 0x5cc203802285fb 0xfa424a84148603 0x68a181c3511afe) (w 0xbdc36d849d0c4a 0x68e15f807d05fa 0x14cc18186070fa1 0x2c4c1e78ee50db2)) (q (w 0xafe1b38cbb0c3e 0xbde16c83010b79 0x321c13684ad1afd 0x9742ce861f18ca) (w 0xcc195426d87da 0xc060b982d905fb 0xc0e48582171211 0x85a182c195103d)))))) (q (q (q (q (q (w 0xba430e881d035e 0x125c1b3848d032a 0x6bc1814305860a 0x1234174861d0c3e) (w 0x3b4117430386ce 0x6400884d7048e 0x3047cc866f1b46 0xa340858231005e)) (q (w 0x460b586c50b42 0xc0c00884970209 0x101c01483050196 0xc0417b82d909ca) (w 0xcd411683f88033 0x2212014c5810e2a 0x32c0088183057e 0x31b419a83770052))) (q (q (w 0x101c00c80e101ba 0xbdc27280350b02 0x14ca00cc30105b2 0x10cc5ed8bd502c6) (w 0x86c3e88279085a 0x369c03481410222 0x101c00d825f0226 0x28c04a402980fa)) (q (w 0x387411d40958142 0x134414a84ef0d52 0xb8416f81a30db2 0x101c00d888b1b3a) (w 0xaac06e80e300fa 0x5cc19a80330052 0x1c5401a85810032 0x6618082d905ee)))) (q (q (q (w 0x144c35283eb1afd 0x123438482e50c4a 0xa61b383ed04ba 0x328c3288d491afd) (w 0x2cf4577829b052a 0x2861f6825d135a 0x8f2051c13b050d 0xafc01480c301c6)) (q (w 0x63442c80a10232 0xfb412e88bd06ce 0x35241af81f88183 0x1a9c26886510ca6) (w 0x2cf4577829b0142 0xa2050c3ed04ba 0x28a014c1590b02 0x28401480e304da))) (q (q (w 0xef40ac83ed0b02 0xd42c086d10182 0x64180817305b2 0x1fc4379401993de) (w 0x2bc08b80c30802 0x86c3f540299b4e 0x89c229862f0222 0x1c2474a848d0282)) (q (w 0x1a6014807d00d2 0x26d44f882f116d9 0x3547068181084a 0x3ca050c25f07da) (w 0x9340b240af8032 0x29fc418883d0c4a 0x2f5c6f280d30722 0x67c02e86d70112))))) (q (q (q (q (w 0xd9c422883f1082 0x6405782db1092 0x93c00380048113 0x187422e8e7d0c92) (w 0x168408582170b86 0x6bc0168057107a 0xb1426f85470386 0x20fc4208845033e)) (q (w 0x1616d884906ce 0x443268d1d1009 0x1b1442284070462 0x1a1c24a812a800f) (w 0x193404b40118d0a 0x39f436a86d90022 0x39430f8b13079e 0x20c40288007107a))) (q (q (w 0x22442586c5000a 0x139416d884906ce 0x67c01a883f015e 0x64420884502e6) (w 0x1e07c8826800b 0x144228283033e 0x1600c80af02e6 0x20c2008c019104d)) (q (w 0x44011819f0356 0x21244228005080e 0x640b980af05b6 0x5ec08e8ea48047) (w 0x8c17f86830a96 0x2bc16d88490022 0x1400c8841108a 0x5cc14180ae800b)))) (q (q (q (w 0x1c05740118032 0x21140cf80050022 0x41c4af40058032 0x460ef8590800f) (w 0x20ca00cc1df1209 0x36da011c1d709f2 0xbf4177403582d6 0x2432044c17300af)) (q (w 0x1a9c11940978baa 0xdc43168de4815f 0x65c48f81a48183 0x83c20040c38112) (w 0x3ecc024841281c3 0x2d416485a90c0e 0x109417282e90f2e 0x1b5c652845301a6))) (q (q (w 0x30a024c3671392 0x15b404b40238046 0x14044b34097822a 0xf0404b40c38c1e) (w 0x315c35c40979b36 0x3f62072c5e30996 0x90a076c67b012e 0x4e43538ac91b0e)) (q (w 0x1241798e390b9e 0xcd402e818d0722 0x32941b389c908a6 0x3b42c0887b0dae) (w 0x14011867b012e 0x77c44040238112 0x1760ef89508093 0x5ca04bc2390411))))))) (q (q (q (q (q (q (w 0x3b617784e502ce 0x12a207cc0231125 0x1b146cc842b0716 0x3c405341118cc6) (w 0x178c22086b30dba 0x44443c816b0462 0x1b14331873f0496 0x3b4443812f01f2)) (q (w 0x22417786ef000a 0x2bc51740a78306 0x17c30840af8372 0x224c42688850a8a) (w 0x221c0cb8883015e 0x1a40c680e301ba 0xd9c0c183350052 0x1394053801b00fa))) (q (q (w 0x101c044802305de 0x25c2011c0050cf6 0x25ba014c17300ca 0x4e44d640658066) (w 0x7c48940698ab6 0x2bac05086e4803f 0x2260b983ed04ba 0x104c20a85690569)) (q (w 0x65409c813f135a 0x19ec706808900d2 0xc32034c3ed04ba 0x1e1c3a687b100d6) (w 0x12c096406b8f02 0x1a9c46285d3167a 0x9740e382e70d4a 0x95c0f7404b87da)))) (q (q (q (w 0x46c4f68a270baa 0x97c1f6825d117a 0x231409685d28113 0xba417383710d4a) (w 0x403984130062 0xc612f83ed04ba 0x1ce1b884210911 0x334018806b0096)) (q (w 0x22f41f6825f0112 0x1a40b9867b05fa 0x134460181fc8063 0x1d3c4d68aef05e2) (w 0xfb408d8d9904b2 0xa240fe404b917a 0x2bbc35184d108ea 0x22f41f689ad167a))) (q (q (w 0x28c27a8d4480d7 0x38c025806b0232 0xfb433d80690062 0x1ff4212865e8063) (w 0x97c13d87911aa2 0x31b446285d31dc6 0xf0c66e836119da 0x974018842f0016)) (q (w 0x1433d82ef07da 0xda2005c1730046 0x7433d8e0d0ab6 0x101c00d88650892) (w 0xfb412e8a7906ca 0xbd44cb8cea8063 0x63438480290006 0x12442c38b870a26))))) (q (q (q (q (w 0x2194224801d0aa6 0xfb412e8a7906ca 0x6c018806b022a 0xe33d840702e6) (w 0xc07180bb0145 0xd94224803100d6 0xbbc1f6886514f2 0x101c011800b0036)) (q (w 0x28e4001c0050cf6 0xc27c883b0017 0x136a00dc0031072 0x184a00ec6d7187a) (w 0x8e00d800305b6 0xa60018c8b0035 0x4bc0b58051012d 0x20c2018c6630d8a))) (q (q (w 0x8c42580310052 0x6c27282db1092 0x142038173107e 0x161462c40238006) (w 0xa636b8e070a4e 0x2682018c59d0071 0x1a7c1a388c508ea 0x173c0de85150d3a)) (q (w 0x36d452d811f1aba 0xdc41f682c5163a 0x1d4c0c781ac8097 0x54c5de83b908aa) (w 0x137c2a3802d1256 0x67c1628b1d03da 0x584121406986ce 0x272401280a10052)))) (q (q (q (w 0xfb406a81811c1a 0x145414e402586ce 0xfb44d68b3d1946 0x1ae14e8df08053) (w 0x2261f68abd05ca 0x7c469f806b1dd9 0xa404480c507da 0x114437e4097833e)) (q (w 0x28e24d852b0822 0x24f2053c5810a19 0x15cc6f780170c9a 0x3f4049823f0aa6) (w 0x3a0439740938e7e 0x232c5af864d03c2 0xb040868093107a 0x2c41d873f0eaa))) (q (q (w 0x144012884b0d92 0x1433d80691062 0xc1418841033e 0x960b980230036) (w 0x1a636b85dd1469 0x3834050815f0485 0x173a050c36701aa 0xfb4162804b0536)) (q (w 0x20f434f8e608097 0x1d542a980931342 0x12c4188051047e 0x20ec050884b0e7e) (w 0xa0c012824f1502 0x140b980230036 0x8e0018841033e 0x34c1c884530039)))))) (q (q (q (q (q (w 0x960548de51392 0x12cc2a082650375 0x12e39f86110bda 0x36c0288b851d61) (w 0xba441883cd0a4a 0x6e42da88d90a22 0x20ec39f804b107a 0x139400284070016)) (q (w 0x8c1418367107e 0x2e00d81730006 0x20c412a82c30811 0x15bc01285cf0716) (w 0x2c42586d70152 0x1b4441f836703ee 0x21040cf80050cf6 0x8c00d80030506))) (q (q (w 0x3843cd400b82e6 0x33c4f840518696 0x60430a820300f6 0x6e470180268127) (w 0x6043de80510126 0x9e1f68e0d01aa 0x2d430484ad0775 0x1463ce87b307da)) (q (w 0x2f43f7836503cd 0x387c28a85130de6 0x1852049c3ed0802 0xc40ff806900f6) (w 0x383406a8181004e 0xbc41dc402787da 0x197c09340318532 0x10a428a87fd0df6)))) (q (q (q (w 0xfb404980510f3a 0xf4c6eb4027804e 0x9c62f8b5f145e 0x2cf4021876e804f) (w 0x1b435382c91d12 0x44c0df83f30542 0xd9c01880270362 0x6c141800b07da)) (q (w 0xc0cf88410046 0xe0b980050cf6 0x102a002c1df12a5 0x1e1463b400b8a56) (w 0x8e0cb8fd08037 0x187414040438006 0x380c70f8525035e 0x1cc09840518802))) (q (q (w 0x144422981c880d3 0xaba036c3670a6e 0xa0a001c0030086 0x141c092404388c6) (w 0x1ee06c8ce680e7 0xa049c4ff0005 0x1cc00140a18a0e 0x15dc03d40a98126)) (q (w 0x524007407b8966 0xc07485bc801f 0x22145bd887e815f 0x3205ac8091122) (w 0x3dc40e740bb8a0e 0xbc79384851b46 0x524366816b056e 0x35a017c5a10216))))) (q (q (q (q (w 0xba03dc73f00f6 0x1424001400f801e 0x2f627f8a28805f 0x62c02440cd8006) (w 0x33606680a8819f 0x3e00180af001d 0x3c069c1fb0151 0x21e2007c0cd09ca)) (q (w 0x42c007818b006a 0x295a007c0cd0152 0x128c5f8808f0516 0x221444680b506ce) (w 0x62c001889110fe 0x34c0a480af02d6 0x33401980a90006 0x9201ac00f02e6))) (q (q (w 0x7c1b380c1042a 0x156c0c489091206 0x4dc0cf800f006a 0x2a413784e50006) (w 0x5cc06680330b92 0x37c0a7400f805e 0x6147228003026e 0x4dc2a380df09be)) (q (w 0x2244012c0a90006 0x2a40198e4504de 0x33400781730b92 0xb8c0f882e4801f) (w 0x191a01ac003026e 0xb4001813714f6 0xb616282e505c6 0x1e743de800b02a1)))) (q (q (q (w 0xe3476885590aaa 0xfd41b381cd005a 0x4dc0cf81ed029e 0x9406f82c50006) (w 0x24a40b9803304de 0x66403f40af858a 0x30600181370b0e 0xd94251849b0e8d)) (q (w 0x37bc0cc84d100fe 0x25340f680c11342 0x67c13780af0576 0xb140078003026e) (w 0x2be05481730066 0x1c1c00140c19452 0x92057c0af0182 0x9600789871302))) (q (q (w 0x2a2017c02f015d 0xa9a057c00f1dee 0x67c4d6829b1626 0x3061f68003026e) (w 0x1e8c01a82c71aa1 0x2d7c643827b0182 0x3b5c2ce80391196 0x39a01cc19306ce)) (q (w 0x4022830d040a 0x1ac00d4045818a 0x2240228097006a 0x67c1f680290146) (w 0x3b5c00dc003026e 0x9bc0c983670072 0xbc05781730066 0xd60508124805f))))))))) (q (q (q (q (q (q (q (q (w 0xcf2017c003005e 0xbc03981730066 0xbe00185090006 0xbc00187071452) (w 0x18b470689f0805f 0x304c481801b01aa 0x34241b380af194a 0x2894137834b078a)) (q (w 0xc09b819f0ab6 0xbc36b81730066 0x158c1678d7e8037 0x269430684530ad2) (w 0x4dc0cf8de51392 0xe61cb83670006 0xbc149801b0151 0x2aa00dc1730066))) (q (q (w 0x381c22182250ef2 0x30d401682530162 0x67c01289a7050a 0x1c7c2808003026e) (w 0xf144ef855b0dae 0xc2ad8a2504de 0xe40b986d70066 0x9fc017801b080e)) (q (w 0x174400f401b805e 0x5cc019802f0036 0x5246608ed68037 0xbc05780350006) (w 0xc28480030036 0xaec14b802e8037 0x5cc00780330036 0x3c284894c801f)))) (q (q (q (w 0xc0b980330036 0x3c3838a29001f 0x2202007c0930006 0x6e04981730dca) (w 0x257c0c585070875 0x5cc04980031252 0x24c00f801b058a 0xe54024402582e6)) (q (w 0x394a017c00f0aa2 0x13c4772844d00ee 0x2c14f82110426 0x15646d58a7d0192) (w 0x7c40db879d0f72 0xe4c1c68ed1005a 0xd9c26f8cd90326 0xc09b819f0aa2))) (q (q (w 0x3c1628bcf037e 0x960128335005e 0x397c0268a030015 0x1a9c16489c1146a) (w 0xe4429380d103d6 0x156c4e48de5078a 0xd2c36b85fd0a02 0xc09b819f0316)) (q (w 0x30c2016c367001e 0x1a9c16483d31cca 0x6e451788d905d2 0xbe0078003026e) (w 0xc039802503f5 0x13a400140258126 0x4940c5801a806b 0x6e05080930006))))) (q (q (q (q (w 0xc0498d4b0249 0x12629a80028073 0xa8474480451d89 0xc4051802700d2) (w 0x9417f83ed0052 0x4dc0cf83670316 0x9e00780cd0006 0x120c243839f03c9)) (q (w 0x369466f84b7040e 0x224c44386630c22 0x223400185090126 0x1694024818b004e) (w 0x24c092801b005a 0xcc137802505fe 0xc01c8173019a 0x1b42848942804f))) (q (q (w 0xa600180cd001e 0x9c014802f14d1 0x24c092801b06ce 0x2132013c0cd0006) (w 0x24c09280270316 0xbc03640278006 0xa61b380cd001e 0x16141e68eb307ed)) (q (w 0xd645fd80510366 0x128c6b2820d04fa 0x4dc0cf80fb006a 0x9bc01282ff005a) (w 0xcc0c586830556 0x24c09280270a96 0x3c0b980cd0006 0x49413a801b06ce)))) (q (q (q (w 0x62c44280030126 0x24c00181250052 0x64c00185070036 0x141c0018093024a) (w 0x38344da40038006 0xcc382400f9196 0x1c0a00dc4ff0676 0x160438a8749007e)) (q (w 0xde467c40258006 0x258437087030006 0x128c530861d004a 0xcc4ad83fb0da2) (w 0x24443398036804b 0x9e001850b0e52 0x142c4ce86ab1a81 0x1c0400180270202))) (q (q (w 0xcec27f801b00e6 0x3a7a013c1910037 0x1954156804f07ba 0x2b246e5810f0616) (w 0x46c1cb85891a26 0x3ca014c2ab00e2 0xb600d80270066 0xbba017c0cf00b9)) (q (w 0x9e01680270066 0x28e200ac0030029 0x65c00d84fb0036 0xb601384fd0432) (w 0x3d409980551269 0x3f412d8237065e 0xb440a68099057a 0x371c04d8911132a)))))) (q (q (q (q (q (w 0xc0e8808d1296 0x42c40989108063 0xc01889850012 0x1d0c07e82768063) (w 0x8a201ac00303a2 0x150c01a8995011a 0xd4004872a806b 0x6c423803112da)) (q (w 0x9c4cd802d12ba 0x23405340098006 0xc6013802d0036 0x46c4c283ed02dd) (w 0x4847a189111d76 0x1cf4697819b046e 0xc44b685431432 0x2344a58009133a))) (q (q (w 0xb44ae801b108e 0x2600180271336 0x540ee842300b1 0x9c004801b1336) (w 0x20e2004c51d0006 0x13fc2ab401b8e0a 0x1af41c4401b8036 0x8600180fd0042)) (q (w 0x9e00d8d090011 0x9c0b885071b41 0x1c1a013c01b09ca 0xe12016c0bd09fe) (w 0x1842e140318716 0x24377810b042e 0x1c1201ac00303a2 0x13fc28381250c66)))) (q (q (q (w 0x2c9c5a08446806f 0x1b0435889991306 0x18fc1698021006a 0x7442f882fb0dde) (w 0x1c1428481a10202 0xe6001800909fe 0x28c20a806f0991 0xfb43a88bbb00fe)) (q (w 0x3bdc25182ff11fe 0x2f5401b8039059a 0xd5c38282ff0b4a 0xd427f8507024a) (w 0x1bbc31f82d30042 0x7442f882fb0012 0x1d2c00181a10202 0x17c417d82d30042))) (q (q (w 0x74428381a10c7e 0x40401380090dde 0x18cc01640218006 0x1e6423580a2806f) (w 0xe4c32f87f50ffa 0x2d0c2ac8555070a 0x7a46ee83ed067e 0x2a01cc2ff11fe)) (q (w 0x187437c86f708d6 0x1b5412082710d2a 0x119c23d82a903aa 0x18c0dd86c50cc6) (w 0x23fc3088cdf1b4a 0x222400185ed07be 0x391401c88871126 0xb4272850905fe))))) (q (q (q (q (w 0x3fa005c67b0012 0x1f043de80751da2 0xbfc47f8d6d1746 0xfa42928a46807f) (w 0xac26485590792 0xa945308625007e 0x223415584a3059a 0xbfc47f85a51c8a)) (q (w 0xdc00581f30202 0x9c010802d0a12 0xb405d80030012 0x139472281248017) (w 0x20e4159883a8043 0x209a016c00b03be 0x1ec41f80459c7a 0x77c41c872501fa))) (q (q (w 0x77c02288388093 0x57404181d2808b 0x56c13180b9100a 0x187422e864909ba) (w 0x42c10b80350402 0x2114022883f0b42 0x1c940e886ef0092 0xb400180091096)) (q (w 0xf6a022c00b004e 0x2eec5e386610d3a 0xbfc47f83ed1bba 0xc419840498946) (w 0x1cfc41f81e907da 0xc620388390096 0x31c31287b105ad 0xa946918a611da2)))) (q (q (q (w 0x6ac413404b871a 0x77c41c82ff11fe 0xb41578031108a 0x2c42581df008a) (w 0x65c005c0270012 0xb5407a81ca804f 0x9c56e800a805b 0xc6177800a804f)) (q (w 0xdd418585cd1289 0x1b5c1cb847d0082 0xfbc14840458236 0x55c185860f0596) (w 0xe5c23e8d1706ea 0x13608d86d7100e 0x146449807b0195 0x8c026858102fa))) (q (q (w 0x27bc0c1800901fa 0x156013800b0062 0x1b7c022810b1289 0x167a022c11b009a) (w 0x1bbc2d08217006a 0xc2dc81d10012 0x60c42685450196 0x140c022861902fa)) (q (w 0x160417780090cf6 0x2c0138055031a 0xb6001802c804f 0x32a01ac029008d) (w 0x198c0bb40458cda 0xc2f689710d8a 0x1142f6804100a2 0x8c3368183032e))))))) (q (q (q (q (q (q (w 0xd2011c1370832 0xc40cb80231cfe 0x2c17f88ff0012 0x2dfc5304009804e) (w 0x13940fd81708017 0x20c4283801b0012 0x275a011c0150012 0xfe2013c7250b02)) (q (w 0x147400a80230012 0x8e00181ca8013 0xbea018c00305f1 0xc2dc40418006) (w 0x11e0018108808b 0x712026c00305a9 0xc17540518006 0x16600182d280ab))) (q (q (w 0x8d2030c00305d9 0xc20640638006 0x14e001805280d3 0x1a2a035c0030af5) (w 0xc075406d8006 0x1c600186b480df 0x402039c0030845 0xc19340758006)) (q (w 0x1ee00181a080ef 0x4f2041c00302d9 0xc07b40898006 0xe0018102811b) (w 0x82a02cc0590455 0x3402e404d809a 0x224020400d9076 0x106038820b008e)))) (q (q (q (w 0xba023c5090f11 0x16402940719a12 0x14e0978129011a 0xac202cc033086d) (w 0x38e4221800f0f9a 0x183c32c8343078a 0x16744d28b0f0722 0x7a007c6d70ab6)) (q (w 0xcc3944089802a 0x54488408d805e 0xbc21b8033011a 0x3424130408d832e) (w 0x398400e8903080e 0xecc4848de5001e 0x269460983c5002a 0x156c68480c30696))) (q (q (w 0x240cf86d7005e 0x762007c197011a 0x1474007401d80d2 0x1a61418846801f) (w 0x25f2049c01f1221 0x25e004897b087e 0x1c4a038c0710119 0x156c6c08bd7034e)) (q (w 0x26630f819f0dae 0x26e00480151211 0xbc03881970132 0x3e28e808d001e) (w 0xae2038cf6303b1 0x25b2017c02f001e 0x3e007802f0a3a 0x244a9802f89f2))))) (q (q (q (q (w 0x13942828096811b 0x11fa04cc00f011a 0x264046c08d0012 0x28627c81a88133) (w 0x159a051c4f90e81 0x5e40ed830700b6 0x33fc1cb86d71cc2 0x6a44af405b8132)) (q (w 0x29e17f802f001e 0x29c48d805b1101 0x54482405b805e 0x3a02dc02f00b6) (w 0x141c00740a98a0a 0x139413588788157 0x16c0558042815f 0x10c05588468087))) (q (q (w 0x76c2e68dca8087 0x2bc2c4839707aa 0x1b9402d8aad0132 0x10c00a805b0f8a) (w 0x10e02d8043124a 0xc018826703b1 0xe004804502ea 0xc600480710061)) (q (w 0x76004801d0045 0x8e00785050085 0xdac4f885e51271 0x143c32b865506ba) (w 0x26945b68b351bca 0x187c1cb89571236 0xbc4a98023014e 0x5401789050012)))) (q (q (q (w 0x1d5c3c08050805f 0x16241cb82688087 0x116011864f005e 0x222028c059005d) (w 0x11601784e5008a 0xbc01186551ab5 0x32f46fa81c080b3 0x195c35282cb1c66)) (q (w 0x162468b830b009e 0x14408d8dcb1592 0x2ef4022814b06c2 0x139404b802300b2) (w 0x1161cb86d1005e 0xd84022802900a1 0x224011802f0296 0x234014c02f09ca))) (q (q (w 0x47198a2c808b 0x302c2d580430d4a 0x183c32b8c3d07b6 0x2db44d2835d06d6) (w 0xbc30f8b351bca 0xa40118d030dae 0x2a000c045072e 0x158c6fb835d0122)) (q (w 0x269425886570aa6 0xe5c00082ab16da 0x19ec3a2802f001e 0x1b4401486ef0046) (w 0xbc47f80af0e2a 0x1f140344001802a 0xbc000888f0156 0x2c5b0802e8017)))))) (q (q (q (q (q (w 0x60548001111e 0x14722850712c5 0x2441e88850012 0x2c00481048017) (w 0x3ca005c0091212 0x28402e400f80f6 0x3e007807304ea 0x48c006855d008d)) (q (w 0xcc049888f0a0e 0x10dc00784e500d2 0x2442011c057001f 0x135435f82c313a2) (w 0x1b8400785c90b46 0x26744ae86c71336 0x3e00480010046 0x3c27281070e41))) (q (q (w 0x3e01189111336 0x209a011c2ef0035 0x32014ce450a12 0x8c014c0290a06) (w 0x141c728800c805f 0xbe011802f106e 0x128c15182a7165d 0x321c0cc807f0926)) (q (w 0x32021c0010b3a 0xbc71e804300f2 0x2c011800f11fe 0x141c0fd800c8017) (w 0x2e005800f9062 0x2b72017c5070019 0x21fc021c1970a06 0x40c1819702fa)))) (q (q (q (w 0x54011800b07f2 0x8e00085bc8017 0x6c203802904c1 0x5a4072887e8053) (w 0x18c0a1806b02aa 0x22c04280410416 0x4bc331805300ce 0x106362807500f6)) (q (w 0x51c095810d03e9 0x39f40478a570a56 0x2d425182cd00da 0x21fc442888d0c3e) (w 0x10400481f300f6 0x10dc47f800b110e 0xcc72280750052 0x391442680230036))) (q (q (w 0x2112017c02f0036 0x61c56688051162 0x15ac2b28c871afe 0x354c4de86a50aa6) (w 0x10dc09183951252 0x1514420883d0066 0x209c020c009104a 0xbc41b82b3001a)) (q (w 0xa4011801b11fe 0x141c515400f801e 0x3e0078193001a 0x10c007402985de) (w 0x2b5423484f2805f 0x46c09784a70aa6 0x127470d8b868087 0xecc3468f3f1aaa))))) (q (q (q (q (w 0x35fa022c001076e 0xf3c34f86d904e6 0x1145478b130dfa 0x221444484190c3e) (w 0x240c1811b026e 0x10c0cb832b0c32 0x2c47f80330196 0x3c014802f0046)) (q (w 0x3a005c00f031a 0x3284005c00b07f2 0x257427c8010801f 0x2444680800b001e) (w 0x3bc4b6400f8016 0x2c7d5800b001e 0x20e2005c51d002a 0x340ef80370566))) (q (q (w 0x3e013801504c2 0x140c0078add032e 0x4430c800e8023 0xec28f80b6801f) (w 0x111403786e707ca 0x2403a8221002e 0x27c056822a8023 0x4425b8481017e)) (q (w 0x82a013c249097a 0x5140438081005a 0x884222806e8053 0x27405f83e5096e) (w 0x9c1d68b99051e 0x1dc1248029097a 0x2b2a014c00900ea 0x2dc008848b096e)))) (q (q (q (w 0x914374875f03b2 0x1d40a3802700c2 0x72008c0090016 0x5140438081009a) (w 0x4c28d401d8016 0xc400181d9069a 0x4402a80611c46 0x240058075028e)) (q (w 0x4d404181d88007 0x2024014801d0006 0x213444380750332 0x77c7228039104e) (w 0xcc21b8193080e 0x24005800d019e 0x3c00681fb0002 0x8465040038046))) (q (q (w 0x462858911111e 0x211c27e8e4504a1 0x4441d8831104e 0xe41980150006) (w 0xe001838712d5 0x4600180011cad 0x67c2c0817f0081 0x28c2838831104e)) (q (w 0xc00780110166 0x456c4011802a 0x25400b40138022 0x151429c84c500be) (w 0x2c09b82dd06ee 0x2c2038da701b6 0x3c177818310f2 0x5400180130022)))))))) (q (q (q (q (w 0x4428384188023 0xd403240038006 0x39fc47f819700ba 0x54008cf230016) (w 0x1600480048027 0x325c00581df0049 0x3401e867b086e 0x10dc00784070006)) (q (w 0x4411140178a3a 0x5400180170a3a 0xaac52b80048023 0x5e005800d0946) (w 0xac37a83c90991 0x1894025803f1bee 0x295c34689090092 0xaac2d98e7f054a))) (q (q (w 0x2c00780030946 0x440cf80170012 0x260078003001a 0x128c1558a570135) (w 0xbfc005800f0006 0x26008800d0012 0x2400180130445 0x41c04940098a3a)) (q (w 0x4621b84f9001b 0x4447f81ab00f1 0x20c2008c0010016 0xc00d80110a0e) (w 0x1c00f40118012 0x13e44ae400783be 0x341954007800e 0xd6a003c00709ca)))) (q (q (w 0x78c73e819d014a 0x87c10e81b503d2 0x187c03e82ab0032 0x1c002800b0002) (w 0x39fc01a88788003 0x2c47f85810306 0xc00880070002 0x147400a8009001e)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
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
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h28 h32 h44 h52 h58 h59 h64 h79 h96 h106 h108 h122 h188
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2739457 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3866,(R u1 Z3 1),(R u1 Z3 1)⟩,Z971,Z1813,Z2689⟩,⟨⟨Z172,(R Z3971 u79 79),Z172,Z172⟩,(R u85 Z1156 85),(R u101 Z1988 101),Z2869⟩,⟨⟨(R u106 Z501 106),Z4052,(R u106 Z501 106),(R u106 Z501 106)⟩,Z1352,(R u108 Z2254 108),Z3192⟩,⟨⟨(R u16 Z781 16),Z4148,(R u16 Z781 16),(R u16 Z781 16)⟩,Z1544,Z2435,Z3488⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3914,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1019,(R u108 Z1855 108),Z2765⟩,⟨⟨Z288,Z3989,Z288,Z288⟩,(R u32 Z1193 32),Z2025,(R u57 Z2925 57)⟩,⟨⟨Z530,Z4086,Z530,Z530⟩,Z1393,(R u101 Z2322 101),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u21 (R u1 Z842 1) 21),Z1569,(R u121 Z2516 121),Z3560⟩⟩,⟨⟨⟨Z87,Z3934,Z87,Z87⟩,(R u85 Z1060 85),(R u101 Z1896 101),Z2796⟩,⟨⟨(R Z405 u80 80),Z4007,(R Z405 u80 80),(R Z405 u80 80)⟩,(R Z1230 u96 96),Z2055,(R u121 Z3027 121)⟩,⟨⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z4105,(R (R (R Z589 u28 28) u44 44) u140 140),(R (R (R Z589 u28 28) u44 44) u140 140)⟩,(R u21 Z1458 21),(R u106 Z2366 106),Z3302⟩,⟨Z902,(R u37 (R u1 Z1677 1) 37),(R Z2589 u122 122),Z3665⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3952,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1104 85),(R u101 Z1939 101),Z2832⟩,⟨⟨Z471,Z4026,Z471,Z471⟩,Z1305,(R u108 (R u106 Z2156 106) 108),(R u121 Z3132 121)⟩,⟨⟨(R u16 Z684 16),Z4132,(R u16 Z684 16),(R u16 Z684 16)⟩,Z1510,Z2392,Z3352⟩,⟨Z936,Z1757,Z2641,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z3897 u79 79),(R u1 Z10 1),(R u1 Z10 1)⟩,Z982,Z1819,Z2698⟩,⟨⟨Z179,(R Z3975 u79 79),Z179,Z179⟩,(R u85 Z1166 85),(R u101 Z1998 101),(R (R Z2882 u52 52) u184 184)⟩,⟨⟨(R u106 Z505 106),Z4057,(R u106 Z505 106),(R u106 Z505 106)⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u108 (R u106 Z2264 106) 108),Z3204⟩,⟨⟨(R u16 Z786 16),Z4153,(R u16 Z786 16),(R u16 Z786 16)⟩,(R Z1550 u96 96),(R u16 Z2450 16),Z3498⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3920,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1035,(R u37 Z1873 37),Z2769⟩,⟨⟨(R Z298 u69 69),Z3993,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u32 Z1199 32),Z2033,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z541,Z4090,Z541,Z541⟩,Z1428,Z2339,Z3252⟩,⟨(R u85 (R u65 Z868 65) 85),Z1592,Z2560,Z3612⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3938,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1066 85),(R u37 Z1906 37),Z2803⟩,⟨⟨(R u1 Z415 1),Z4012,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u57 Z1245 57),Z2060,(R u121 Z3038 121)⟩,⟨⟨(R Z639 u5 5),Z4110,(R Z639 u5 5),(R Z639 u5 5)⟩,(R u85 Z1481 85),Z2370,(R Z3315 u96 96)⟩,⟨Z908,(R u101 (R u65 Z1703 65) 101),Z2594,Z3689⟩⟩,⟨⟨⟨Z149,Z3957,Z149,Z149⟩,(R u85 Z1109 85),(R u37 Z1959 37),Z2840⟩,⟨⟨(R Z483 u42 42),Z4032,(R Z483 u42 42),(R Z483 u42 42)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2185,(R u121 Z3144 121)⟩,⟨⟨Z707,Z4136,Z707,Z707⟩,(R u32 Z1514 32),Z2399,Z3418⟩,⟨Z945,Z1770,Z2645,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3901,(R u65 Z19 65),(R u65 Z19 65)⟩,Z990,(R (R (R Z1839 u44 44) u52 52) u164 164),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z185,(R Z3979 u79 79),Z185,Z185⟩,(R u85 Z1170 85),Z2011,Z2906⟩,⟨⟨Z516,Z4062,Z516,Z516⟩,Z1373,(R u37 Z2284 37),(R Z3209 u122 122)⟩,⟨⟨(R u16 Z792 16),Z4158,(R u16 Z792 16),(R u16 Z792 16)⟩,(R u32 Z1557 32),(R u108 Z2472 108),Z3506⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3924,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1039,(R u37 Z1879 37),Z2777⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z3999,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1205,Z2044,(R u121 Z2938 121)⟩,⟨⟨Z558,Z4096,Z558,Z558⟩,Z1436,(R Z2350 u42 42),Z3260⟩,⟨Z894,(R u32 Z1608 32),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3639⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3942,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1077 21),(R u37 Z1911 37),Z2812⟩,⟨⟨(R u65 Z434 65),Z4016,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u121 Z1265 121),(R u57 Z2076 57),Z3052⟩,⟨⟨(R (R Z665 u69 69) u79 79),Z4124,(R (R Z665 u69 69) u79 79),(R (R Z665 u69 69) u79 79)⟩,(R u85 Z1490 85),(R u106 Z2374 106),Z3319⟩,⟨Z924,Z1725,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3745⟩⟩,⟨⟨⟨Z155,(R Z3961 u79 79),Z155,Z155⟩,Z1129,(R u37 Z1970 37),Z2850⟩,⟨⟨Z491,Z4038,Z491,Z491⟩,Z1328,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3166⟩,⟨⟨(R Z721 u80 80),Z4140,(R Z721 u80 80),(R Z721 u80 80)⟩,Z1518,Z2406,Z3427⟩,⟨Z957,Z1782,Z2676,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3908,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R (R Z1011 u28 28) u52 52) u148 148),(R u108 Z1846 108),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z193,Z3983,Z193,Z193⟩,(R u32 Z1187 32),Z2019,Z2910⟩,⟨⟨Z521,Z4080,Z521,Z521⟩,Z1389,(R u101 Z2310 101),Z3231⟩,⟨⟨(R u32 (R u16 Z797 16) 32),Z4164,(R u32 (R u16 Z797 16) 32),(R u32 (R u16 Z797 16) 32)⟩,(R u32 Z1561 32),(R Z2485 u80 80),Z3522⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3930,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1046 21),(R u101 Z1890 101),Z2792⟩,⟨⟨(R Z401 u80 80),Z4003,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1220,Z2051,(R u121 Z2942 121)⟩,⟨⟨(R u16 Z566 16),Z4100,(R u16 Z566 16),(R u16 Z566 16)⟩,(R Z1446 u96 96),Z2359,Z3291⟩,⟨Z898,(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2580,Z3649⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3947,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1083 21),(R u101 Z1934 101),Z2823⟩,⟨⟨Z455,Z4021,Z455,Z455⟩,(R u121 Z1277 121),(R u121 (R u106 Z2100 106) 121),(R u57 Z3111 57)⟩,⟨⟨Z671,Z4128,Z671,Z671⟩,(R u32 Z1501 32),Z2387,Z3325⟩,⟨Z929,Z1750,Z2626,Z3752⟩⟩,⟨⟨⟨Z159,(R Z3965 u79 79),Z159,Z159⟩,(R u21 Z1140 21),(R Z1983 u167 167),Z2856⟩,⟨⟨Z497,Z4044,Z497,Z497⟩,(R Z1338 u122 122),(R u108 (R u106 Z2250 106) 108),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨⟨(R u16 Z731 16),Z4144,(R u16 Z731 16),(R u16 Z731 16)⟩,Z1532,Z2420,Z3447⟩,⟨Z967,Z1797,Z2682,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3868,(R u1 Z5 1),(R u1 Z5 1)⟩,Z972,Z1814,Z2692⟩,⟨⟨Z173,(R Z3972 u79 79),Z173,Z173⟩,(R u85 Z1157 85),(R u101 Z1995 101),Z2875⟩,⟨⟨Z502,Z4053,Z502,Z502⟩,Z1358,(R u108 (R u106 Z2260 106) 108),Z3193⟩,⟨⟨(R u32 (R u16 Z783 16) 32),Z4150,(R u32 (R u16 Z783 16) 32),(R u32 (R u16 Z783 16) 32)⟩,Z1545,Z2437,Z3489⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3916,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1026,(R u108 Z1858 108),Z2766⟩,⟨⟨Z291,Z3990,Z291,Z291⟩,Z1194,Z2028,(R u57 Z2926 57)⟩,⟨⟨Z531,Z4087,Z531,Z531⟩,Z1422,Z2325,Z3241⟩,⟨(R u21 (R u1 Z847 1) 21),Z1571,Z2537,Z3602⟩⟩,⟨⟨⟨Z88,Z3935,Z88,Z88⟩,(R u85 Z1061 85),(R u101 Z1898 101),Z2797⟩,⟨⟨Z406,Z4008,Z406,Z406⟩,Z1235,Z2056,(R u121 Z3029 121)⟩,⟨⟨(R u108 Z600 108),Z4106,(R u108 Z600 108),(R u108 Z600 108)⟩,(R Z1470 u157 157),(R u106 Z2367 106),Z3304⟩,⟨Z903,(R u37 (R u1 Z1678 1) 37),(R Z2591 u122 122),Z3666⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3953,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1106 85),(R u101 Z1941 101),Z2837⟩,⟨⟨Z473,Z4027,Z473,Z473⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R u106 Z2168 106) u122 122),(R u121 Z3137 121)⟩,⟨⟨(R u16 Z687 16),Z4133,(R u16 Z687 16),(R u16 Z687 16)⟩,(R u32 Z1511 32),Z2394,Z3385⟩,⟨Z941,(R u106 Z1758 106),Z2642,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3898,(R u1 Z11 1),(R u1 Z11 1)⟩,Z983,Z1822,Z2699⟩,⟨⟨Z181,(R Z3976 u79 79),Z181,Z181⟩,(R u85 Z1167 85),(R u101 Z1999 101),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨Z506,Z4058,Z506,Z506⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u108 (R u106 Z2265 106) 108),(R Z3205 u122 122)⟩,⟨⟨(R u32 (R u16 Z787 16) 32),Z4154,(R u32 (R u16 Z787 16) 32),(R u32 (R u16 Z787 16) 32)⟩,Z1553,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3500⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3921,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1036,(R u37 Z1874 37),Z2770⟩,⟨⟨(R Z322 u5 5),Z3994,(R Z322 u5 5),(R Z322 u5 5)⟩,(R u32 Z1200 32),Z2034,(R u121 Z2935 121)⟩,⟨⟨Z546,Z4092,Z546,Z546⟩,Z1429,Z2343,Z3257⟩,⟨(R u85 (R u65 Z873 65) 85),Z1597,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3613⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3939,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1069 85),(R u37 Z1907 37),Z2804⟩,⟨⟨(R u1 Z417 1),Z4013,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u57 Z1248 57),Z2062,(R u121 Z3039 121)⟩,⟨⟨(R Z642 u5 5),Z4111,(R Z642 u5 5),(R Z642 u5 5)⟩,(R u85 Z1482 85),Z2371,(R Z3316 u96 96)⟩,⟨Z920,(R u101 (R u65 Z1704 65) 101),Z2610,Z3690⟩⟩,⟨⟨⟨Z150,Z3958,Z150,Z150⟩,(R u85 Z1110 85),(R u37 Z1960 37),Z2841⟩,⟨⟨(R Z484 u42 42),Z4033,(R Z484 u42 42),(R Z484 u42 42)⟩,Z1316,Z2188,(R u121 Z3150 121)⟩,⟨⟨(R Z718 u80 80),Z4137,(R Z718 u80 80),(R Z718 u80 80)⟩,(R u32 Z1515 32),Z2400,Z3420⟩,⟨Z946,Z1771,Z2646,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3904,(R u65 Z21 65),(R u65 Z21 65)⟩,Z992,(R (R (R Z1842 u44 44) u52 52) u164 164),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z187,(R Z3980 u79 79),Z187,Z187⟩,(R u85 Z1171 85),Z2016,Z2907⟩,⟨⟨Z518,Z4063,Z518,Z518⟩,Z1375,(R u37 Z2287 37),(R Z3210 u122 122)⟩,⟨⟨(R u32 (R u16 Z793 16) 32),Z4160,(R u32 (R u16 Z793 16) 32),(R u32 (R u16 Z793 16) 32)⟩,(R u32 Z1558 32),(R u108 Z2473 108),Z3517⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3926,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1040,(R u37 Z1885 37),Z2778⟩,⟨⟨(R u16 Z371 16),Z4000,(R u16 Z371 16),(R u16 Z371 16)⟩,Z1214,Z2045,(R u121 Z2939 121)⟩,⟨⟨(R Z560 u79 79),Z4097,(R Z560 u79 79),(R Z560 u79 79)⟩,(R Z1442 u96 96),(R Z2351 u42 42),Z3261⟩,⟨Z895,(R u32 (R u16 Z1609 16) 32),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3641⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3943,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1078 21),(R u37 Z1913 37),Z2813⟩,⟨⟨(R u65 Z441 65),Z4017,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u121 Z1268 121),(R u57 Z2080 57),(R Z3100 u122 122)⟩,⟨⟨(R (R Z666 u69 69) u79 79),Z4125,(R (R Z666 u69 69) u79 79),(R (R Z666 u69 69) u79 79)⟩,(R u85 Z1493 85),Z2382,Z3321⟩,⟨Z925,Z1728,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3746⟩⟩,⟨⟨⟨Z156,(R Z3962 u79 79),Z156,Z156⟩,(R u21 Z1130 21),(R u37 Z1971 37),Z2851⟩,⟨⟨(R u106 Z492 106),Z4041,(R u106 Z492 106),(R u106 Z492 106)⟩,Z1331,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3168⟩,⟨⟨Z722,Z4141,Z722,Z722⟩,Z1519,Z2411,Z3428⟩,⟨Z959,Z1785,Z2677,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3909,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),(R u108 Z1849 108),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z247,Z3984,Z247,Z247⟩,Z1189,Z2022,Z2911⟩,⟨⟨Z522,Z4083,Z522,Z522⟩,Z1390,(R u101 Z2311 101),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨⟨(R u16 Z799 16),Z4165,(R u16 Z799 16),(R u16 Z799 16)⟩,(R u32 Z1562 32),Z2488,Z3524⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3931,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1049 21),(R u101 Z1891 101),Z2793⟩,⟨⟨Z402,Z4004,Z402,Z402⟩,Z1221,Z2052,(R u121 Z2943 121)⟩,⟨⟨Z567,Z4101,Z567,Z567⟩,(R u21 Z1449 21),(R u106 Z2361 106),Z3292⟩,⟨Z899,Z1659,Z2583,Z3651⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3948,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1085 21),(R u101 Z1936 101),Z2824⟩,⟨⟨Z459,Z4022,Z459,Z459⟩,Z1288,(R u108 (R u106 Z2144 106) 108),(R u57 Z3112 57)⟩,⟨⟨(R u16 Z674 16),Z4129,(R u16 Z674 16),(R u16 Z674 16)⟩,(R u32 Z1503 32),Z2388,Z3326⟩,⟨Z930,(R u106 Z1752 106),Z2627,Z3753⟩⟩,⟨⟨⟨Z160,(R Z3967 u79 79),Z160,Z160⟩,(R u21 Z1142 21),(R u101 Z1985 101),Z2859⟩,⟨⟨(R u106 Z498 106),Z4046,(R u106 Z498 106),(R u106 Z498 106)⟩,(R Z1339 u122 122),(R u108 (R u106 Z2251 106) 108),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨⟨(R u16 Z734 16),Z4145,(R u16 Z734 16),(R u16 Z734 16)⟩,Z1533,Z2425,Z3469⟩,⟨Z968,Z1801,Z2683,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3895,(R u1 Z6 1),(R u1 Z6 1)⟩,Z979,Z1815,Z2694⟩,⟨⟨Z175,(R Z3973 u79 79),Z175,Z175⟩,(R u85 Z1158 85),(R u101 Z1996 101),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨(R u106 Z503 106),Z4055,(R u106 Z503 106),(R u106 Z503 106)⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u108 (R u106 Z2261 106) 108),Z3198⟩,⟨⟨(R u16 Z784 16),Z4151,(R u16 Z784 16),(R u16 Z784 16)⟩,Z1546,(R u16 Z2439 16),Z3491⟩⟩,⟨⟨⟨Z35,Z3918,Z35,Z35⟩,Z1030,(R u108 Z1859 108),Z2767⟩,⟨⟨Z293,Z3991,Z293,Z293⟩,Z1195,Z2029,(R u57 Z2927 57)⟩,⟨⟨Z532,Z4088,Z532,Z532⟩,Z1423,Z2329,Z3246⟩,⟨(R u21 (R u1 Z849 1) 21),Z1572,Z2541,Z3608⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3936,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1062 85),(R u101 (R Z1904 u69 69) 101),Z2798⟩,⟨⟨(R u1 Z408 1),Z4009,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u57 Z1239 57),Z2057,(R u121 Z3036 121)⟩,⟨⟨(R u108 Z611 108),Z4107,(R u108 Z611 108),(R u108 Z611 108)⟩,(R u85 Z1475 85),(R u106 Z2368 106),(R Z3312 u96 96)⟩,⟨Z904,(R u101 (R u65 Z1692 65) 101),(R Z2592 u122 122),Z3668⟩⟩,⟨⟨⟨Z139,Z3954,Z139,Z139⟩,(R u85 Z1107 85),Z1957,Z2838⟩,⟨⟨Z476,Z4028,Z476,Z476⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2170,(R u121 Z3138 121)⟩,⟨⟨(R Z696 u142 142),Z4134,(R Z696 u142 142),(R Z696 u142 142)⟩,(R u32 Z1512 32),Z2395,Z3412⟩,⟨Z943,Z1761,Z2643,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3899,(R u1 Z15 1),(R u1 Z15 1)⟩,Z985,Z1825,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z183,(R Z3977 u79 79),Z183,Z183⟩,(R u85 Z1168 85),(R u101 Z2000 101),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨Z512,Z4059,Z512,Z512⟩,Z1368,(R u108 Z2274 108),(R Z3206 u122 122)⟩,⟨⟨(R u32 (R u16 Z789 16) 32),Z4155,(R u32 (R u16 Z789 16) 32),(R u32 (R u16 Z789 16) 32)⟩,(R u32 Z1554 32),(R u108 Z2462 108),Z3501⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3922,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1037,(R u37 Z1876 37),Z2771⟩,⟨⟨Z336,Z3997,Z336,Z336⟩,Z1201,Z2035,(R u121 Z2936 121)⟩,⟨⟨Z548,Z4093,Z548,Z548⟩,Z1430,Z2345,Z3258⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R Z1600 u79 79) u96 96),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3632⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3940 u79 79),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1908 37),Z2806⟩,⟨⟨(R u1 Z420 1),Z4014,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u57 Z1251 57),Z2063,(R u121 Z3040 121)⟩,⟨⟨Z650,Z4112,Z650,Z650⟩,(R u85 Z1487 85),(R u106 Z2372 106),Z3317⟩,⟨Z922,Z1712,Z2613,Z3694⟩⟩,⟨⟨⟨Z151,Z3959,Z151,Z151⟩,(R u85 Z1111 85),(R u37 Z1961 37),Z2842⟩,⟨⟨Z488,Z4034,Z488,Z488⟩,Z1325,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3155⟩,⟨⟨(R Z719 u80 80),Z4138,(R Z719 u80 80),(R Z719 u80 80)⟩,(R u32 Z1516 32),Z2401,Z3422⟩,⟨Z954,Z1773,Z2674,Z3814⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3905,(R u65 Z22 65),(R u65 Z22 65)⟩,Z995,(R (R (R Z1843 u44 44) u52 52) u164 164),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z191,Z3981,Z191,Z191⟩,Z1180,Z2017,Z2908⟩,⟨⟨Z519,Z4064,Z519,Z519⟩,Z1387,(R u37 Z2290 37),Z3211⟩,⟨⟨(R u32 (R u16 Z794 16) 32),Z4162,(R u32 (R u16 Z794 16) 32),(R u32 (R u16 Z794 16) 32)⟩,(R u32 Z1559 32),Z2475,Z3519⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3927,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1041,(R u37 (R Z1888 u5 5) 37),Z2790⟩,⟨⟨Z395,Z4001,Z395,Z395⟩,Z1215,Z2046,(R u121 Z2940 121)⟩,⟨⟨(R Z564 u79 79),Z4098,(R Z564 u79 79),(R Z564 u79 79)⟩,(R Z1443 u96 96),(R Z2354 u42 42),Z3262⟩,⟨Z896,(R u32 (R u16 Z1614 16) 32),Z2571,Z3642⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3944,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1080 21),(R Z1931 u166 166),Z2814⟩,⟨⟨(R u65 Z443 65),Z4018,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u121 Z1271 121),(R u121 (R u106 Z2093 106) 121),Z3105⟩,⟨⟨(R (R Z668 u69 69) u79 79),Z4126,(R (R Z668 u69 69) u79 79),(R (R Z668 u69 69) u79 79)⟩,Z1496,Z2383,Z3322⟩,⟨Z926,(R Z1734 u42 42),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3747⟩⟩,⟨⟨⟨Z157,(R Z3963 u79 79),Z157,Z157⟩,(R u21 Z1131 21),(R u37 Z1972 37),Z2852⟩,⟨⟨(R u106 Z495 106),Z4042,(R u106 Z495 106),(R u106 Z495 106)⟩,(R Z1336 u122 122),(R u108 Z2205 108),Z3178⟩,⟨⟨(R Z723 u80 80),Z4142,(R Z723 u80 80),(R Z723 u80 80)⟩,Z1520,Z2414,Z3430⟩,⟨Z960,Z1787,Z2679,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3910,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),(R u108 Z1852 108),Z2753⟩,⟨⟨Z284,Z3985,Z284,Z284⟩,(R u32 Z1190 32),Z2023,(R u57 Z2923 57)⟩,⟨⟨Z525,Z4084,Z525,Z525⟩,Z1391,(R u101 Z2316 101),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨⟨Z830,Z4166,Z830,Z830⟩,(R u32 Z1563 32),(R u57 Z2490 57),Z3525⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3932,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1052 21),(R u101 Z1894 101),Z2794⟩,⟨⟨(R Z403 u80 80),Z4005,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1224,Z2053,(R u121 Z2944 121)⟩,⟨⟨(R u16 Z570 16),Z4102,(R u16 Z570 16),(R u16 Z570 16)⟩,(R u21 Z1452 21),(R u106 Z2362 106),Z3293⟩,⟨Z900,(R u37 (R u1 Z1666 1) 37),Z2586,Z3661⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3949,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1086 21),(R u101 Z1937 101),Z2829⟩,⟨⟨Z462,Z4024,Z462,Z462⟩,Z1293,(R u106 Z2152 106),(R u57 Z3117 57)⟩,⟨⟨(R u16 Z675 16),Z4130,(R u16 Z675 16),(R u16 Z675 16)⟩,(R u32 Z1504 32),Z2389,Z3327⟩,⟨Z932,Z1754,Z2630,Z3755⟩⟩,⟨⟨⟨Z161,(R Z3968 u79 79),Z161,Z161⟩,(R u21 Z1144 21),(R u101 Z1986 101),Z2862⟩,⟨⟨Z499,Z4049,Z499,Z499⟩,(R Z1340 u122 122),(R u108 (R u106 Z2252 106) 108),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨⟨Z743,Z4146,Z743,Z743⟩,Z1536,(R Z2430 u79 79),Z3470⟩,⟨Z969,Z1808,Z2685,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3896,(R u1 Z9 1),(R u1 Z9 1)⟩,Z980,Z1818,Z2697⟩,⟨⟨Z178,(R Z3974 u79 79),Z178,Z178⟩,(R u85 Z1159 85),(R u101 Z1997 101),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨(R u106 Z504 106),Z4056,(R u106 Z504 106),(R u106 Z504 106)⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u108 (R u106 Z2262 106) 108),Z3199⟩,⟨⟨(R u32 (R u16 Z785 16) 32),Z4152,(R u32 (R u16 Z785 16) 32),(R u32 (R u16 Z785 16) 32)⟩,(R Z1547 u96 96),(R u16 Z2444 16),Z3495⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3919 u79 79),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1033,Z1867,Z2768⟩,⟨⟨(R Z296 u69 69),Z3992,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u32 Z1197 32),Z2030,(R u57 Z2928 57)⟩,⟨⟨Z533,Z4089,Z533,Z533⟩,Z1424,Z2332,Z3251⟩,⟨(R u85 (R u65 Z862 65) 85),Z1579,Z2548,Z3610⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3937,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1065 85),Z1905,Z2802⟩,⟨⟨(R u1 Z414 1),Z4010,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u57 Z1242 57),Z2058,(R u121 Z3037 121)⟩,⟨⟨(R Z612 u80 80),Z4108,(R Z612 u80 80),(R Z612 u80 80)⟩,(R u85 Z1478 85),Z2369,(R Z3313 u96 96)⟩,⟨Z906,(R u101 (R u65 Z1698 65) 101),(R Z2593 u122 122),Z3670⟩⟩,⟨⟨⟨Z141,Z3955,Z141,Z141⟩,(R u85 Z1108 85),Z1958,Z2839⟩,⟨⟨(R Z481 u42 42),Z4030,(R Z481 u42 42),(R Z481 u42 42)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2181,(R u121 Z3143 121)⟩,⟨⟨Z702,Z4135,Z702,Z702⟩,(R u32 Z1513 32),Z2398,Z3417⟩,⟨Z944,Z1765,Z2644,Z3810⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3900,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z989,Z1831,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z184,(R Z3978 u79 79),Z184,Z184⟩,(R u85 Z1169 85),Z2009,Z2895⟩,⟨⟨Z515,Z4061,Z515,Z515⟩,Z1372,(R u37 Z2278 37),(R Z3207 u122 122)⟩,⟨⟨(R u32 (R u16 Z791 16) 32),Z4157,(R u32 (R u16 Z791 16) 32),(R u32 (R u16 Z791 16) 32)⟩,(R u32 Z1556 32),(R u108 Z2467 108),Z3505⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3923,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1038,(R u37 Z1878 37),Z2776⟩,⟨⟨(R (R Z350 u69 69) u79 79),Z3998,(R (R Z350 u69 69) u79 79),(R (R Z350 u69 69) u79 79)⟩,(R u32 Z1202 32),Z2043,(R u121 Z2937 121)⟩,⟨⟨Z554,Z4095,Z554,Z554⟩,Z1434,Z2349,Z3259⟩,⟨Z883,(R (R Z1603 u79 79) u96 96),(R (R Z2564 u52 52) u178 178),Z3635⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3941,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1076,(R u37 Z1910 37),Z2811⟩,⟨⟨(R Z429 u137 137),Z4015,(R Z429 u137 137),(R Z429 u137 137)⟩,Z1256,Z2064,(R u121 Z3041 121)⟩,⟨⟨Z654,Z4113,Z654,Z654⟩,(R u85 Z1488 85),(R u106 Z2373 106),Z3318⟩,⟨Z923,Z1724,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3742⟩⟩,⟨⟨⟨Z154,Z3960,Z154,Z154⟩,(R u85 Z1112 85),(R u37 Z1969 37),Z2849⟩,⟨⟨(R u106 Z489 106),Z4037,(R u106 Z489 106),(R u106 Z489 106)⟩,Z1326,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3158⟩,⟨⟨(R Z720 u80 80),Z4139,(R Z720 u80 80),(R Z720 u80 80)⟩,Z1517,Z2404,Z3424⟩,⟨Z956,Z1774,Z2675,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3906,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1001,(R (R (R Z1844 u44 44) u52 52) u164 164),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z192,Z3982,Z192,Z192⟩,Z1182,Z2018,Z2909⟩,⟨⟨Z520,Z4079,Z520,Z520⟩,Z1388,(R Z2299 u173 173),Z3227⟩,⟨⟨(R u32 (R u16 Z796 16) 32),Z4163,(R u32 (R u16 Z796 16) 32),(R u32 (R u16 Z796 16) 32)⟩,(R u32 Z1560 32),(R u108 Z2478 108),Z3521⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3928,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1044 21),(R u101 Z1889 101),Z2791⟩,⟨⟨(R Z400 u80 80),Z4002,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1218,Z2047,(R u121 Z2941 121)⟩,⟨⟨Z565,Z4099,Z565,Z565⟩,(R Z1445 u96 96),Z2358,Z3263⟩,⟨Z897,(R u32 (R u16 Z1620 16) 32),Z2579,Z3645⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3945,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1081 21),(R u101 Z1932 101),Z2815⟩,⟨⟨(R u65 Z447 65),Z4020,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u121 Z1274 121),(R u121 (R u106 Z2096 106) 121),(R u57 Z3106 57)⟩,⟨⟨(R (R Z670 u69 69) u79 79),Z4127,(R (R Z670 u69 69) u79 79),(R (R Z670 u69 69) u79 79)⟩,Z1500,Z2385,Z3323⟩,⟨Z927,(R Z1737 u42 42),Z2625,Z3749⟩⟩,⟨⟨⟨Z158,(R Z3964 u79 79),Z158,Z158⟩,(R u21 Z1133 21),(R u37 Z1974 37),Z2855⟩,⟨⟨Z496,Z4043,Z496,Z496⟩,(R Z1337 u122 122),Z2222,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨⟨(R u16 Z730 16),Z4143,(R u16 Z730 16),(R u16 Z730 16)⟩,Z1525,Z2416,Z3441⟩,⟨Z962,Z1788,Z2680,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3911,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),(R u108 Z1853 108),Z2764⟩,⟨⟨Z287,Z3986,Z287,Z287⟩,(R u32 Z1191 32),Z2024,(R u57 Z2924 57)⟩,⟨⟨Z528,Z4085,Z528,Z528⟩,Z1392,(R u101 Z2317 101),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4167,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1566,Z2511,Z3547⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3933,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1895 101),Z2795⟩,⟨⟨(R Z404 u80 80),Z4006,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1227,Z2054,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u16 Z576 16),Z4104,(R u16 Z576 16),(R u16 Z576 16)⟩,(R u21 Z1455 21),Z2365,Z3298⟩,⟨Z901,(R u37 (R u1 Z1672 1) 37),(R Z2588 u122 122),Z3663⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3951,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1103 85),(R u101 Z1938 101),Z2830⟩,⟨⟨Z465,Z4025,Z465,Z465⟩,Z1296,(R u108 (R u106 Z2154 106) 108),(R u57 Z3118 57)⟩,⟨⟨(R u16 Z683 16),Z4131,(R u16 Z683 16),(R u16 Z683 16)⟩,Z1507,Z2390,Z3328⟩,⟨Z934,(R u106 Z1755 106),Z2639,Z3756⟩⟩,⟨⟨⟨Z162,(R Z3969 u79 79),Z162,Z162⟩,(R Z1154 u151 151),(R u101 Z1987 101),Z2863⟩,⟨⟨(R u106 Z500 106),Z4051,(R u106 Z500 106),(R u106 Z500 106)⟩,Z1341,(R u108 (R u106 Z2253 106) 108),Z3188⟩,⟨⟨(R u32 (R u16 Z780 16) 32),Z4147,(R u32 (R u16 Z780 16) 32),(R u32 (R u16 Z780 16) 32)⟩,Z1543,(R Z2434 u79 79),Z3475⟩,⟨Z970,Z1811,Z2686,Z3854⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
