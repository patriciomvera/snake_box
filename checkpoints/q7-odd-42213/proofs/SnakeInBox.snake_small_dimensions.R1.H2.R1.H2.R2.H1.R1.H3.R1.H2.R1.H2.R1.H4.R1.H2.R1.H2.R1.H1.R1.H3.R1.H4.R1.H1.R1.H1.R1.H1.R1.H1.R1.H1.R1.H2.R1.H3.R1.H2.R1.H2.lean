import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2744487 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309933) (lf 57349) (lf 57349)) (lf 1433773) (lf 1035941177416278150) (lf 128108608659625)) (node (node (lf 112710479126669) (lf 136352327729216) (lf 112710479126669) (lf 112710479126669)) (lf 3959873587) (lf 53331750412361) (lf 2007267)) (node (lf 14429642899) (lf 1531963) (lf 9076798001593970114710) (lf 17114816751)) (node (lf 55528894275589) (lf 140200551866551) (lf 6510338081) (lf 3227943))) (node (node (node (lf 9463472261) (lf 1572928) (lf 9463472261) (lf 9463472261)) (lf 11611185293) (lf 114912455598217) (lf 136904835670185)) (node (node (lf 6493974569610265067656) (lf 139652204838996) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 32988906012692) (lf 123709085556881) (lf 16712114357)) (node (lf 33537319477269) (lf 1548349) (lf 6376087635) (lf 1843393)) (node (lf 1368103) (lf 35738154827808) (lf 486445941139456068) (lf 3309875))) (node (node (node (lf 4764917767) (lf 123155772080156) (lf 4764917767) (lf 4764917767)) (lf 11879702695) (lf 1679437) (lf 1957999)) (node (lf 12013707411) (lf 34638307680279) (lf 14698602707) (lf 16577650871)) (node (lf 12819112087) (lf 106115557187765) (lf 8389402653) (lf 3326217)) (node (lf 127005875314855) (lf 117111478853765) (lf 61029808365607) (lf 3342661))) (node (node (node (lf 40134926016521) (lf 123157382692916) (lf 40134926016521) (lf 40134926016521)) (lf 11215908654132681342992) (lf 6375989319) (lf 16040960209)) (node (lf 99516339626131) (lf 9076653868811560468630) (lf 1098997070629994644) (lf 1144052860663316666)) (node (lf 1297071879269613584) (lf 69823350956091) (lf 12913153249393756520526) (lf 3195163)) (node (lf 468396903785332744) (lf 56630687948871) (lf 9076870067985174806694) (lf 3277139)))) (node (node (node (node (lf 1106053) (lf 3285391) (lf 1106053) (lf 1106053)) (lf 1417261) (lf 40136939708425) (lf 136904835915977)) (node (node (lf 918828892453707908) (lf 117661166649416) (lf 918828892453707908) (lf 918828892453707908)) (lf 12282405043) (lf 12396644407632502292552) (lf 2023651)) (node (lf 14429905047) (lf 4228341811) (lf 123709622509769) (lf 17114833121)) (node (lf 99517413531813) (lf 17114325175) (lf 1859683) (lf 3162411))) (node (node (node (lf 10000375941) (lf 1835104) (lf 10000375941) (lf 10000375941)) (lf 8707709976289488437388) (lf 8560226109437932765320) (lf 68726792429613)) (node (node (lf 7674638256168252850312) (lf 125359358771296) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 103916265447589) (lf 15101206673) (lf 16443547861)) (node (lf 103914386186381) (lf 68723570860085) (lf 1126021967331868826) (lf 3195139)) (node (lf 30239321546759) (lf 55530505183301) (lf 486445941139210276) (lf 3309885))) (node (node (node (lf 13355786375) (lf 139648446742556) (lf 13355786375) (lf 13355786375)) (lf 11745419407) (lf 7315497029) (lf 1648378493358686254)) (node (lf 14161240211) (lf 34088551858198) (lf 1744981) (lf 2056315)) (node (lf 14966546583) (lf 139100906021021) (lf 8389238813) (lf 3244303)) (node (lf 127005338427527) (lf 125907840311429) (lf 495453140528414758) (lf 3342663))) (node (node (node (lf 92918464454791) (lf 109963377180726) (lf 92918464454791) (lf 92918464454791)) (lf 11879702673) (lf 6375989263) (lf 1941713)) (node (lf 117108525670533) (lf 106115288719529) (lf 52232641372183) (lf 8389500989)) (node (lf 12953329821) (lf 69823216705591) (lf 15101321435) (lf 3178785)) (node (lf 92919941079177) (lf 12027736550504854511622) (lf 57731273498665) (lf 3211615)))) (node (node (node (node (lf 1089541) (lf 3187075) (lf 1089541) (lf 1089541)) (lf 4094009381) (lf 468414498119122952) (lf 15638241481)) (node (node (lf 13892722831) (lf 136352864600136) (lf 13892722831) (lf 13892722831)) (lf 12282388627) (lf 14027448521) (lf 2056403)) (node (lf 1270064576834265106) (lf 12819341499) (lf 136903762026697) (lf 2089153)) (node (lf 125906229469349) (lf 35738356260913) (lf 15436906723) (lf 3309867))) (node (node (node (lf 13221666949) (lf 2064508) (lf 13221666949) (lf 13221666949)) (lf 7449485359) (lf 647245) (lf 15906676941)) (node (node (lf 3422724115) (lf 136354743648356) (lf 3422724115) (lf 3422724115)) (lf 6936804533563976614036) (lf 5704933395) (lf 16712130791)) (node (lf 846764701413228692) (lf 35738221912093) (lf 8389353557) (lf 3260675)) (node (lf 56628540137479) (lf 55531042086981) (lf 9003074085041039229092) (lf 3309887))) (node (node (node (lf 13355901063) (lf 117659019165736) (lf 13355901063) (lf 13355901063)) (lf 35737416622121) (lf 15906480325) (lf 16040911023)) (node (lf 46731190509587) (lf 105015777091751) (lf 46734747664404) (lf 8523833403)) (node (lf 999903581619568790) (lf 103915996946589) (lf 1826911) (lf 3293461)) (node (lf 1035927981531652230) (lf 1026937276696404100) (lf 128108608413863) (lf 3260747))) (node (node (node (lf 110510650499205) (lf 126456051843126) (lf 110510650499205) (lf 110510650499205)) (lf 11879686289) (lf 16040730831) (lf 1007699)) (node (lf 954848892909928580) (lf 136902151184565) (lf 51682885550102) (lf 69827243663455)) (node (lf 1008911880453062800) (lf 11732696719620923899950) (lf 15101321423) (lf 3326241)) (node (lf 8560081976655523119240) (lf 127008023060679) (lf 66527500738633) (lf 3228003)))) (node (node (node (node (lf 1409392645) (lf 1277980) (lf 1409392645) (lf 1409392645)) (lf 7315365933) (lf 119310502125765) (lf 128108474212521)) (node (node (lf 26940249612297) (lf 123159530176596) (lf 26940249612297) (lf 26940249612297)) (lf 33538661834773) (lf 14027448465) (lf 1728691)) (node (lf 12550627475) (lf 16845889723) (lf 1794139) (lf 2072769)) (node (lf 125906229436549) (lf 35738289143856) (lf 55531981545509) (lf 3260721))) (node (node (node (lf 1543577607) (lf 105563585773596) (lf 1543577607) (lf 1543577607)) (lf 4228243471) (lf 1695949) (lf 139104127590605)) (node (node (lf 5570224147) (lf 138553901154406) (lf 5570224147) (lf 5570224147)) (lf 9002857884217955877012) (lf 12470404365078758055954) (lf 17114783959)) (node (lf 10805797015) (lf 68723570810909) (lf 8389402709) (lf 3350935)) (node (lf 100617059377319) (lf 11953940565911115702276) (lf 1892455) (lf 3195205))) (node (node (node (lf 22541129293831) (lf 139649252048936) (lf 22541129293831) (lf 22541129293831)) (lf 26941055115281) (lf 1695823) (lf 140203773452463)) (node (lf 46732801187861) (lf 9076653869361651925158) (lf 972894631594852500) (lf 16980598971)) (node (lf 35736342732817) (lf 9298023808194401697964) (lf 69825498701911) (lf 3277079)) (node (lf 26940786663433) (lf 43435608825863) (lf 9076870068535266394278) (lf 3211601))) (node (node (node (lf 900812293645844612) (lf 116561118134336) (lf 900812293645844612) (lf 900812293645844612)) (lf 1466419) (lf 13893165199) (lf 679987)) (node (lf 1252030384766599174) (lf 1116998273120780468) (lf 8191327264458147414166) (lf 69827176546366)) (node (lf 29139809902597) (lf 106115691372719) (lf 17114587351) (lf 3260709)) (node (lf 385069) (lf 118211393151111) (lf 13282128667113555558440) (lf 3211625))))) (node (node (node (node (node (lf 155653) (lf 3342701) (lf 155653) (lf 155653)) (lf 1532077) (lf 1035945575865442438) (lf 16712016103)) (node (node (lf 95118293049477) (lf 138551351017536) (lf 95118293049477) (lf 95118293049477)) (lf 3691405331) (lf 53331750412305) (lf 2007251)) (node (lf 118209782145171) (lf 4228358203) (lf 123709622509781) (lf 17114783983)) (node (lf 10773132750418941878276) (lf 17114325179) (lf 6510223393) (lf 3260711))) (node (node (node (lf 10000343173) (lf 1638472) (lf 10000343173) (lf 10000343173)) (lf 15906218149) (lf 128107668906181) (lf 9150634525732254580904)) (node (node (lf 7674566190327676371080) (lf 126458199326806) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 29140413874196) (lf 14027432081) (lf 16980549861)) (node (lf 2214830101) (lf 35738222026805) (lf 6376087579) (lf 1144052860462039232)) (node (lf 30239724216359) (lf 7121298999747529801888) (lf 486445941139456036) (lf 3178813))) (node (node (node (lf 4765048839) (lf 125354795368476) (lf 4765048839) (lf 4765048839)) (lf 12819243183) (lf 5436448837) (lf 69826438291535)) (node (lf 14161191059) (lf 30239992635415) (lf 14430134419) (lf 2039929)) (node (lf 14966595735) (lf 106115557187741) (lf 8389304397) (lf 3178765)) (node (lf 127004935774343) (lf 125907571875973) (lf 56631493189671) (lf 3211591))) (node (node (node (lf 9740061023700435124228) (lf 126455917625396) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 106114751783081) (lf 7449731143) (lf 1958097)) (node (lf 117108525670547) (lf 106115288719541) (lf 1761367) (lf 2072701)) (node (lf 1297089471455658000) (lf 35738356211759) (lf 12913288357932669026382) (lf 3277083)) (node (lf 468400752277372936) (lf 56630687883271) (lf 1908841) (lf 3178845)))) (node (node (node (node (lf 1204357) (lf 3309935) (lf 1204357) (lf 1204357)) (lf 3288703013) (lf 44535120453641) (lf 136904835915945)) (node (node (lf 1216014783430647814) (lf 123158724870216) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 12550840499) (lf 12396576851988690042896) (lf 2023635)) (node (lf 118209782145159) (lf 4228341787) (lf 136903762043081) (lf 2089209)) (node (lf 95119098552453) (lf 17114325167) (lf 6913040483) (lf 3195179))) (node (node (node (lf 11074117765) (lf 1867876) (lf 11074117765) (lf 11074117765)) (lf 1433647) (lf 8560262138234951729288) (lf 1639370194458083372)) (node (node (lf 7674638256168252833928) (lf 126458870415456) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 103916265447573) (lf 1728595) (lf 16443547829)) (node (lf 103914386137229) (lf 35738221977645) (lf 6510305365) (lf 3219847)) (node (lf 56628540153895) (lf 55531042054213) (lf 128108474179749) (lf 3326269))) (node (node (node (lf 11208351879) (lf 98967321215016) (lf 11208351879) (lf 11208351879)) (lf 16040583343) (lf 893005) (lf 1648386740299874350)) (node (lf 7748434236364146507923) (lf 30239925518358) (lf 5704933445) (lf 8523849851)) (node (lf 14966841499) (lf 106115557138605) (lf 12839366270349736509468) (lf 3178773)) (node (lf 127005875298439) (lf 125908377182341) (lf 468430992672604198) (lf 3162443))) (node (node (node (lf 110510650499207) (lf 117659958689846) (lf 110510650499207) (lf 110510650499207)) (lf 106114751766697) (lf 7449731087) (lf 1941681)) (node (lf 117110136348821) (lf 136902151184567) (lf 51682885648454) (lf 68727664902204)) (node (lf 15100813469) (lf 69823216672815) (lf 123710025162959) (lf 3211553)) (node (lf 101716705222823) (lf 118211393167559) (lf 66527500755017) (lf 3318163)))) (node (node (node (node (lf 1409359877) (lf 3219847) (lf 1409359877) (lf 1409359877)) (lf 3020201997) (lf 468418346611163144) (lf 15638241449)) (node (node (lf 11745222791) (lf 138551887888456) (lf 11745222791) (lf 11745222791)) (lf 12550824083) (lf 114912858284177) (lf 2056371)) (node (lf 10537361555) (lf 12685107355) (lf 1117015867454570708) (lf 17114603713)) (node (lf 125905424130181) (lf 35738356260897) (lf 1876069) (lf 3326251))) (node (node (node (lf 13221798021) (lf 2080894) (lf 13221798021) (lf 13221798021)) (lf 4228243495) (lf 745549) (lf 15906676909)) (node (node (lf 5570207763) (lf 138553766936676) (lf 5570207763) (lf 5570207763)) (lf 9002857885867424759972) (lf 6107619411) (lf 16712130775)) (node (lf 846764701413228684) (lf 68723839311917) (lf 6107602973) (lf 3293443)) (node (lf 10846928735012546469894) (lf 55531042021381) (lf 8707908163813707907236) (lf 3326271))) (node (node (node (lf 13356032135) (lf 123156577386536) (lf 13356032135) (lf 13356032135)) (lf 26941189333009) (lf 13758931085) (lf 17114718415)) (node (lf 46732801122323) (lf 105015777091735) (lf 119311307530389) (lf 13946306041455445753914)) (node (lf 999903581619568782) (lf 139100905971885) (lf 53332690034775) (lf 3326229)) (node (lf 1384489) (lf 1630279) (lf 127008828350631) (lf 3293515))) (node (node (node (lf 110512261111941) (lf 138550679928886) (lf 110512261111941) (lf 110512261111941)) (lf 12953460905) (lf 14027448463) (lf 1007667)) (node (lf 1237015) (lf 136901614280873) (lf 119311441649815) (lf 69827243532351)) (node (lf 1351717) (lf 11732696719070832541742) (lf 14967070935) (lf 3178789)) (node (lf 8560118005452542083208) (lf 118210990497927) (lf 66527500738601) (lf 3309923)))) (node (node (node (node (lf 2483200005) (lf 1376296) (lf 2483200005) (lf 2483200005)) (lf 11879686309) (lf 110514274869385) (lf 16712016073)) (node (node (lf 2951623176328392572936) (lf 125358553464916) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 29140480991253) (lf 123709085556937) (lf 9224480056518695862450)) (node (lf 14698373275) (lf 12550824091) (lf 778331) (lf 16980385985)) (node (lf 810742502202318980) (lf 35738289143840) (lf 59930430971973) (lf 3326257))) (node (node (node (lf 2617319431) (lf 109961632350236) (lf 2617319431) (lf 2617319431)) (lf 7449600047) (lf 1794253) (lf 139104127590573)) (node (node (lf 3025491222364862709779) (lf 139653412798566) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 9002857885867424645268) (lf 14430150867) (lf 17114783927)) (node (lf 10805797007) (lf 95507501207548606221221916) (lf 6510256157) (lf 3178761)) (node (lf 96218610196615) (lf 117111747322053) (lf 61029942616135) (lf 3227973))) (node (node (node (lf 40133315338247) (lf 100067638165556) (lf 40133315338247) (lf 40133315338247)) (lf 35737416605713) (lf 5436465223) (lf 131407143362735)) (node (lf 46732801122309) (lf 9076653869361651925142) (lf 1098997070630109332) (lf 17114816731)) (node (lf 53328528777233) (lf 9298023808194401632412) (lf 69825498701903) (lf 3293463)) (node (lf 26940786647049) (lf 56630687899719) (lf 8781695141208057757862) (lf 3260753))) (node (node (node (lf 9887797121271134789636) (lf 117660629778496) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 3691421747) (lf 16040714383) (lf 67076786634802)) (node (lf 1252047976952643590) (lf 1116994424628740264) (lf 9076798002144061571222) (lf 69827176415294)) (node (lf 55528894308389) (lf 12953575607) (lf 17114587343) (lf 3309861)) (node (lf 483373) (lf 127007486173319) (lf 15638257893) (lf 3178861))))) (node (node (node (node (node (lf 155655) (lf 3211631) (lf 155655) (lf 155655)) (lf 1532079) (lf 1646665) (lf 15638257865)) (node (node (lf 112711552966797) (lf 139650862661696) (lf 112711552966797) (lf 112711552966797)) (lf 3959840787) (lf 53331750395977) (lf 2007219)) (node (lf 12282159239) (lf 4094124083) (lf 119311441764553) (lf 9408965512754617893054)) (node (lf 10773348923201055662084) (lf 12819292335) (lf 53332622835744) (lf 3309863))) (node (node (node (lf 11074084997) (lf 1736788) (lf 11074084997) (lf 11074084997)) (lf 15906349229) (lf 119310502109321) (lf 1941613)) (node (node (lf 7674638247921714299016) (lf 138552827412566) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 32988905898004) (lf 15101206729) (lf 16980549845)) (node (lf 4093878293) (lf 35738222026781) (lf 16846151899) (lf 3162371)) (node (lf 25841275035655) (lf 1613893) (lf 468429893160960036) (lf 3244349))) (node (node (node (lf 10134560903) (lf 126454307012636) (lf 10134560903) (lf 10134560903)) (lf 16040468655) (lf 663629) (lf 69826438291503)) (node (lf 10403111059) (lf 34638307581975) (lf 14698569875) (lf 16711884985)) (node (lf 10403111055) (lf 103916399665309) (lf 5704884253) (lf 3244301)) (node (lf 100617059360903) (lf 125908377247941) (lf 61029808136231) (lf 3227975))) (node (node (node (lf 9740205138888510980100) (lf 139650057355316) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 97318524493969) (lf 5302181903) (lf 1958065)) (node (lf 117110136283283) (lf 101717107974313) (lf 52232641470487) (lf 8389615725)) (node (lf 1297089473536073756) (lf 69823350956087) (lf 12913288357382577635406) (lf 3293467)) (node (lf 468400752277356552) (lf 12027664488512367419398) (lf 66527500755045) (lf 3277149)))) (node (node (node (node (lf 1204359) (lf 3342703) (lf 1204359) (lf 1204359)) (lf 4094042157) (lf 468418346611163204) (lf 128108608430249)) (node (node (lf 9731956871) (lf 125357748158536) (lf 9731956871) (lf 9731956871)) (lf 12148170899) (lf 12396644407632502292496) (lf 2023603)) (node (lf 1270064574820999186) (lf 8254906427) (lf 123709622493385) (lf 17114800321)) (node (lf 125905692598437) (lf 9371810785588751548590) (lf 194620404039779) (lf 3244331))) (node (node (node (lf 13221601413) (lf 1884262) (lf 13221601413) (lf 13221601413)) (lf 3288719399) (lf 8560262142083443769480) (lf 1639378441399271468)) (node (node (lf 1204243) (lf 139653010145376) (lf 1204243) (lf 1204243)) (lf 101716973625493) (lf 5839167571) (lf 16443416757)) (node (lf 6936696433977169445004) (lf 35738221977629) (lf 8389402715) (lf 3227907)) (node (lf 56627600613383) (lf 46734143692805) (lf 130307497435301) (lf 3211583))) (node (node (node (lf 13355835527) (lf 100066832859176) (lf 13355835527) (lf 13355835527)) (lf 8781505959783715618958) (lf 630797) (lf 17114718439)) (node (lf 1220629) (lf 34088551759894) (lf 5704933397) (lf 8389615675)) (node (lf 855771900466610318) (lf 106115557138589) (lf 12839492374438240419868) (lf 3227925)) (node (lf 819750800968704134) (lf 954875284611965060) (lf 495453140528185382) (lf 3195211))) (node (node (node (lf 110512261111943) (lf 123157516910646) (lf 110512261111943) (lf 110512261111943)) (lf 97318390276241) (lf 4058707078566841466894) (lf 1071986469257216176)) (node (lf 117110136283269) (lf 136901614297257) (lf 51682885648406) (lf 1139548161054703804)) (node (lf 15100813457) (lf 11732417495893935570990) (lf 140202833862871) (lf 3244321)) (node (lf 101716168319113) (lf 127007486189767) (lf 66527500754985) (lf 3162467)))) (node (node (node (node (lf 2483101701) (lf 3342715) (lf 2483101701) (lf 2483101701)) (lf 7315234853) (lf 468418346611146760) (lf 136904835899593)) (node (node (lf 13892706439) (lf 139651399532616) (lf 13892706439) (lf 13892706439)) (lf 1482805) (lf 15101206735) (lf 1859795)) (node (lf 12550643867) (lf 16845873339) (lf 1117015867454570696) (lf 2072825)) (node (lf 99517413499013) (lf 35738356162593) (lf 59930162520133) (lf 3178801))) (node (node (node (lf 7231862348606289805445) (lf 92369446043676) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3154436111) (lf 745551) (lf 16980484301)) (node (node (lf 1812127763) (lf 139653278580836) (lf 1812127763) (lf 1812127763)) (lf 9002857885867424759956) (lf 5839151123) (lf 16712130743)) (node (lf 846763051944411276) (lf 68723839311901) (lf 8389353501) (lf 3318163)) (node (lf 10847144907794660253702) (lf 11953868503918762827780) (lf 9003056068993060733092) (lf 3350935))) (node (node (node (lf 7305658333200028598407) (lf 125355600674856) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 35737416622097) (lf 15906480269) (lf 17114718383)) (node (lf 29139004465157) (lf 101717107859607) (lf 119311307415701) (lf 17114833147)) (node (lf 999903581619536014) (lf 139100905971869) (lf 69825498701915) (lf 3211543)) (node (lf 26940786663461) (lf 47834058006599) (lf 131407143297191) (lf 3342667))) (node (node (node (lf 110512261177481) (lf 139650191573046) (lf 110512261177481) (lf 110512261177481)) (lf 11879653521) (lf 14966972615) (lf 811091)) (node (lf 47832446984211) (lf 136902151184553) (lf 135804250415255) (lf 69826438225983)) (node (lf 29140078370853) (lf 106115691405495) (lf 17114587355) (lf 3195173)) (node (lf 8560118009301034123400) (lf 127007083520135) (lf 57731139051561) (lf 3342691)))) (node (node (node (node (lf 4630683653) (lf 1474612) (lf 4630683653) (lf 4630683653)) (lf 12685025453) (lf 119311039013063) (lf 16712016041)) (node (node (lf 2951695233922430500872) (lf 126458065109076) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 33538661720085) (lf 14027432137) (lf 16712114405)) (node (lf 1286173) (lf 16845856923) (lf 745555) (lf 2040033)) (node (lf 1026915284316102788) (lf 292768064666468384) (lf 57731139018789) (lf 3227955))) (node (node (node (lf 4764803079) (lf 116558702215196) (lf 4764803079) (lf 4764803079)) (lf 7449468943) (lf 1794255) (lf 139104127393965)) (node (node (lf 10134659219) (lf 139654620758136) (lf 10134659219) (lf 10134659219)) (lf 1499191) (lf 14698586323) (lf 16577781975)) (node (lf 12819112091) (lf 95509714830349899919622172) (lf 8389402701) (lf 3211529)) (node (lf 127005338443943) (lf 125907840344261) (lf 57731273252903) (lf 3260741))) (node (node (node (lf 40134925950983) (lf 105565196386356) (lf 40134925950983) (lf 40134925950983)) (lf 35737416572945) (lf 6376005711) (lf 1144045712428351662)) (node (lf 10182836931262867980292) (lf 9076626847213796245654) (lf 9002984002601856041108) (lf 17114816699)) (node (lf 53330676293661) (lf 1564735) (lf 69825364451415) (lf 3326231)) (node (lf 216195324652584968) (lf 47833655336967) (lf 9076843046387410583718) (lf 3293521))) (node (node (node (lf 86321394720901) (lf 125357211287616) (lf 86321394720901) (lf 86321394720901)) (lf 3959857203) (lf 8781650092566125265038) (lf 2023669)) (node (lf 1252047979033059334) (lf 1116998273120780456) (lf 9076770979996205891734) (lf 69826371108926)) (node (lf 55528088969221) (lf 12953575599) (lf 1843297) (lf 3326245)) (node (lf 483375) (lf 127008023044231) (lf 136904835916005) (lf 3195245))))) (node (node (node (node (node (lf 141838207991812) (lf 3244399) (lf 141838207991812) (lf 141838207991812)) (lf 12483674284) (lf 57729259987013) (lf 15638257833)) (node (node (lf 918828891648401540) (lf 116561655005256) (lf 918828891648401540) (lf 918828891648401540)) (lf 11289668611578937106450) (lf 53331750363153) (lf 2056439)) (node (lf 14429642887) (lf 8254890043) (lf 136903762043093) (lf 2089213)) (node (lf 10773348927599370608644) (lf 140200551833775) (lf 1013431976446263456) (lf 3326247))) (node (node (node (lf 13221568645) (lf 1753174) (lf 13221568645) (lf 13221568645)) (lf 15906218125) (lf 8560262142083443769540) (lf 68726792429645)) (node (node (lf 7674638256168252850316) (lf 139652339056726) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 103915996995749) (lf 14027399313) (lf 16980549813)) (node (lf 2213753419977885646860) (lf 68723839311931) (lf 14698569883) (lf 3187075)) (node (lf 56628003282983) (lf 46734412161093) (lf 486444291670442020) (lf 3277117))) (node (node (node (lf 11208302727) (lf 138548935098396) (lf 11208302727) (lf 11208302727)) (lf 12819226791) (lf 630853) (lf 69826438094895)) (node (lf 14161207443) (lf 34088551858214) (lf 981902380739747986) (lf 9187586568371679461560)) (node (lf 12819062935) (lf 139100906021045) (lf 8389304349) (lf 3326221)) (node (lf 127005875364007) (lf 117111747289221) (lf 495453140528414790) (lf 3293511))) (node (node (node (lf 9740205152082650513412) (lf 105565330604086) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 11879702697) (lf 7449862223) (lf 1941737)) (node (lf 99516339626117) (lf 136901614297269) (lf 47834326425623) (lf 8389615677)) (node (lf 10805813393) (lf 69823350956079) (lf 123710025195735) (lf 3326235)) (node (lf 101716168335525) (lf 12027736546106405347334) (lf 57731273498697) (lf 3293533)))) (node (node (node (node (lf 9798992004) (lf 3252619) (lf 9798992004) (lf 9798992004)) (lf 7315267629) (lf 360328107062231048) (lf 16712016101)) (node (node (lf 11745239183) (lf 126457259802696) (lf 11745239183) (lf 11745239183)) (lf 12550856883) (lf 123709085573321) (lf 2056419)) (node (lf 1270064576834273307) (lf 4501284810151336230938) (lf 136904298930389) (lf 2089185)) (node (lf 99517145063557) (lf 1581121) (lf 15504023779) (lf 3260715))) (node (node (node (lf 11074183301) (lf 2031736) (lf 11074183301) (lf 11074183301)) (lf 4228259887) (lf 8560262142083443753096) (lf 16980484325)) (node (node (lf 1543675923) (lf 126459138850916) (lf 1543675923) (lf 1543675923)) (lf 103915996881045) (lf 6107603027) (lf 17114800375)) (node (lf 720662262378037388) (lf 68723839311925) (lf 6510305309) (lf 3252619)) (node (lf 56628540203047) (lf 55530236715013) (lf 9003074085041039229124) (lf 3277119))) (node (node (node (lf 11208417415) (lf 109962437656616) (lf 11208417415) (lf 11208417415)) (lf 1450033) (lf 14027432133) (lf 16040911055)) (node (lf 29139004465171) (lf 101717107957927) (lf 5704818709) (lf 8523833435)) (node (lf 999887088542466190) (lf 106115557073053) (lf 12839492371139302883356) (lf 3277077)) (node (lf 1035923583082487942) (lf 1026932878649892996) (lf 495452590436827174) (lf 3244363))) (node (node (node (lf 92918464454789) (lf 125356540198966) (lf 92918464454789) (lf 92918464454789)) (lf 11879686313) (lf 14027448519) (lf 1007715)) (node (lf 810733704834072708) (lf 106115288703145) (lf 47834259308566) (lf 2089087)) (node (lf 15101075617) (lf 11732696719620923932726) (lf 15101321431) (lf 3293473)) (node (lf 8560118009301034123428) (lf 113812943986823) (lf 57731273269289) (lf 3195235)))) (node (node (node (node (lf 4630585349) (lf 1179664) (lf 4630585349) (lf 4630585349)) (lf 4094009357) (lf 114912455614661) (lf 136904835899561)) (node (node (lf 1187857) (lf 117661971955796) (lf 1187857) (lf 1187857)) (lf 33538661834789) (lf 123709085573265) (lf 1859763)) (node (lf 14698127515) (lf 12819325083) (lf 1117015867454554312) (lf 2072801)) (node (lf 125906229502117) (lf 292768064666468384) (lf 59930162520101) (lf 3244337))) (node (node (node (lf 1105927) (lf 100066027552796) (lf 1105927) (lf 1105927)) (lf 7449468967) (lf 181425459019852) (lf 16980484269)) (node (node (lf 3422740499) (lf 136354877866086) (lf 3422740499) (lf 3422740499)) (lf 9002839869819446395028) (lf 6107586579) (lf 17114783975)) (node (lf 846764701413179532) (lf 68723570810925) (lf 6510256205) (lf 3326211)) (node (lf 10847144912193109417990) (lf 11953940561512800755716) (lf 9003074085041038983332) (lf 3178821))) (node (node (node (lf 1122313) (lf 126455112319016) (lf 1122313) (lf 1122313)) (lf 35737416605737) (lf 1062963875027648652) (lf 140203773452495)) (node (lf 46731190509573) (lf 7010591510958326464662) (lf 1098997070630109380) (lf 16980599003)) (node (lf 1318945) (lf 139100905906333) (lf 53332690001999) (lf 3227927)) (node (lf 22542605918217) (lf 56630151028807) (lf 9076870068535266394310) (lf 3178833))) (node (node (node (lf 756683911430455428) (lf 109964048269376) (lf 756683911430455428) (lf 756683911430455428)) (lf 12953460881) (lf 16040714439) (lf 811059)) (node (lf 47832446984199) (lf 864792845495992488) (lf 9076798002144061571270) (lf 69827176546398)) (node (lf 55528357437477) (lf 12953575611) (lf 14967038159) (lf 3227941)) (node (lf 8560118009301034107016) (lf 127008023109831) (lf 66527500509225) (lf 3178857)))) (node (node (node (node (lf 4630814725) (lf 1490998) (lf 4630814725) (lf 4630814725)) (lf 12684992677) (lf 119310502125705) (lf 15638012073)) (node (node (lf 2951695242168969052172) (lf 138552693194836) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 32988906012708) (lf 114912724066449) (lf 16712114389)) (node (lf 2214830107) (lf 9224227824150620029082) (lf 1007707) (lf 2040001)) (node (lf 1026919682362613892) (lf 35738289045536) (lf 59930162274341) (lf 3277107))) (node (node (node (lf 2617434119) (lf 117658213859356) (lf 2617434119) (lf 2617434119)) (lf 4058562945784431820814) (lf 14631420108) (lf 1135037413527748780)) (node (node (lf 10403094675) (lf 139654889193596) (lf 10403094675) (lf 10403094675)) (lf 34638307680295) (lf 14295916691) (lf 16577781943)) (node (lf 14966595739) (lf 95509714816837451367415836) (lf 6510190621) (lf 3227913)) (node (lf 100616656707719) (lf 125908377215173) (lf 61029808365639) (lf 3293509))) (node (node (node (lf 40134925950981) (lf 109963242962996) (lf 40134925950981) (lf 40134925950981)) (lf 11215841098488869093392) (lf 7449747535) (lf 1958125)) (node (lf 10182981046450943836164) (lf 9076653869361651826838) (lf 1098995421161226388) (lf 16846119099)) (node (lf 53330676293649) (lf 35738356244535) (lf 69825364418639) (lf 3162395)) (node (lf 468400752277372964) (lf 56629748359175) (lf 9076870068535266164902) (lf 3227987))) (node (node (node (lf 95118293082253) (lf 126456722931776) (lf 95118293082253) (lf 95118293082253)) (lf 3557187603) (lf 1712209) (lf 2056437)) (node (lf 12282159251) (lf 1116998273120764072) (lf 9076798002144061472918) (lf 572024230268092478)) (node (lf 55528894341157) (lf 12819325111) (lf 6510338129) (lf 3211559)) (node (lf 163831125229612) (lf 963883583378350214) (lf 128108608659657) (lf 3244397))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13aa460c3db09d5 0xb7a461c3e10aae 0xaea16bc2d70d1a 0xd44158c2b10d0a) (w 0xb6a15dc0e7032a 0x63c15842df8512 0x1b2c37d48c581ce 0x232625684ec918f)) (q (w 0x13c2465c6710df5 0x1a042db48cd87b6 0x68c16345b38b66 0x1e340c281ff06d6) (w 0x1cb4393872f0ee6 0x17622dbc0070e4a 0xb22467c68d0d2e 0x15a421f48d18ce6))) (q (q (w 0x19e427648d38ae2 0x235e071800e91ab 0x236626b84db0062 0x1366270868309b1) (w 0xb22270c69109b5 0x1ae427d48db84f6 0x13e434584fe91bb 0x13fe2b583eb09f3)) (q (w 0x237e07683c109b9 0x81a3c1c8090f05 0x171a1bec37706fa 0x144441248e18b16) (w 0x13aa471c82f1046 0x204c3e648e5895a 0x23a61c5820691cf 0x1692475c38905ad)))) (q (q (q (w 0xe2416d48ed8cea 0xba441048ef8d76 0x13f2478c81f1036 0xbd441748f387e2) (w 0x1bda17ac81b1042 0x23de27588f58ce2 0x23e640d82ef1041 0x13e247dc3bb09ad)) (q (w 0xd9437d48fd87e6 0x1d86409876091ff 0x81a480c75501f1 0x1a3415a49038312) (w 0x241e1358206920b 0x8d611c8235058d 0xa8a484c3bb09b1 0x1cd43ad490b84f6))) (q (q (w 0x1e443f587d28e6b 0x81a3adc1ff086e 0x6fc16e490d8caa 0x244614682b4921f) (w 0x394007491381ca 0x119423588f6922b 0x11ae1f9800e88cb 0xb6a47bc1890561)) (q (w 0x1ce43c9491786ba 0x12ec26d479383fe 0x246e33b85a49233 0x136a3abc80f0ead) (w 0x1ce43ae491d8d4a 0x247e10d82068ebb 0xb5a490c3550569 0xe0410349238372))))) (q (q (q (q (w 0x249629c88308703 0x1bea493c4ad09a1 0x1a6416e49298d9e 0x19e4268492b8d16) (w 0x1e463c881fe925b 0x24be30681c303e9 0xb72498c8cb09d9 0x1a9c49049338d82)) (q (w 0x9cc0fa49218512 0xcb415049358c3e 0x24e60768914926f 0x136249dc27b0541) (w 0x10fc00783bb01d2 0x24f646c84bd097e 0x236449fc5411031 0x250641888250976))) (q (q (w 0x207a4a1c70b1065 0xb1a4a2c81d05ce 0x9ec4a1894786ca 0x252e1df85b49293) (w 0xa924a6c6df0d35 0x1274217494f819a 0x150441849518776 0x255640c89538e2a)) (q (w 0x14c1f68511127a 0x1564275493d8d3e 0x2566382883312af 0x23624adc0bd001d) (w 0x206434f80530d22 0x239c402495392a6 0x257e324895d886e 0x209c1ff847512b1)))) (q (q (q (w 0xb3c34d84ab0976 0xf4c1c782f705a2 0x5cc0ef42cf80a6 0x1b1c38f82f692b3) (w 0x74c34f85d10d62 0xbac167882085ef 0x174c2ea81d305ee 0x254c2e886b10d8e)) (q (w 0x207a167c69f127a 0xbd440d81c11292 0x684361881d059e 0x1744358869f0d8e) (w 0xbde33988fe859f 0x25022e9c559128e 0x20cc2e988270e2a 0xbc44a288210e16))) (q (q (w 0x1ac436382cf052a 0x13242e880530342 0xcb41d042cf8d3e 0x17460af858485e3) (w 0x1cb24a0c061102d 0x1c3c68949901e 0xd1c1a9820692a7 0x1f34296843692c3)) (q (w 0xd9c32488050e56 0x1b2c2ac88c70dee 0x1c4a487ce92c7 0x18943754949886e) (w 0x259e00f81e092cb 0x24024b1c53d12c5 0x1cae00387290e56 0xffc22c89631061)))))) (q (q (q (q (q (w 0x1c54410882700a6 0xb3c28385b90e3e 0x1a4c38242cf927a 0x24f613d829e9203) (w 0x168a4b1c80f0f9d 0xa2415b49698cde 0xb3e167894292d7 0x14a24b6c4ad12ad)) (q (w 0x18e42d7496f822e 0x25ce31c85b092e3 0x81a4bac27b058d 0x16921a4c34906ae) (w 0xc5c1c6497782f6 0x1cda18bc155029e 0xa34065438d8e72 0xdfc10f82068e6f))) (q (q (w 0xa2416f82b7056a 0x39c070800e8e73 0x206414482b512f3 0xcbc19a881d128a) (w 0x1a6a4bdc2bd0642 0x1c54492497d851e 0xb3e167882512ff 0x77a488c0e11221)) (q (w 0xa3c103498182f6 0x26161b289749307 0x16924c3c673058d 0x16ba4c4c17b0bea) (w 0x7ac0e6498b8c62 0x1b7410341eb8482 0x263e2b984fa931b 0x7824c8c34f06f9)))) (q (q (q (w 0x1cb400349938bea 0x1a742d7472d8e5e 0x26561bd82da8e5f 0xb324cbc11502a1) (w 0x13044a6499981e6 0x266e3c9880c929b 0x71c4cec98305b5 0x268614482b2933f)) (q (w 0x7fa4d1c1bd040d 0x65c4d0495392a6 0x25ae173896a934b 0x269e0b983a50b69) (w 0x7fa4d4c6730541 0x19dc163478d8f1a 0x26b633785a09357 0x81a3e7c7cf086d))) (q (q (w 0xd1410349af8682 0x15d44b749b186a2 0x18bc2d849b38db6 0x26de10f82b4936b) (w 0x26824dcc07f0451 0xb9c16f49bb85ce 0x26fe31d85b0937b 0x1a4e0c6730df5)) (q (w 0x13c2392c7270e4a 0x15d4382472781e6 0x271625684ee9387 0xbae43d82eb10d5) (w 0x8ec32483611335 0xb2a435c6f70df6 0x5ec4c949c784f6 0x272628886c69327))))) (q (q (q (q (w 0x272e27786790595 0x25924e6c3cb0b69 0x44c0984965865e 0x274603f80a6939f) (w 0x255a3afc8110ebd 0x9e416d49d38cf2 0x275e13880a693ab 0x13622e8c4870ba1)) (q (w 0xa4434d49d98796 0x44c06549db897e 0x12fc14889dd81c6 0x27861c1870493bf) (w 0x4c24f1c715113d 0x36415049e5822e 0x12ec27d49e78672 0xc7418d869a93d3))) (q (q (w 0xc7612e83a08637 0x239e21b88e70fd1 0xc4c1ac45658aca 0xd6636e89e08627) (w 0xd6a1a5c34b135d 0x15bc2c349af843e 0x27ae1d284d893c3 0x27b6167871d1159)) (q (w 0x1a6a4f7c4bb09b9 0x1c2c4f649f18986 0xa8c33b85a293db 0x272634f89c893e7) (w 0x27d634f85070d8d 0x27de2e3866f0dfd 0x27e627786750b8d 0x81a4fdc08f0151)))) (q (q (q (w 0x4da1bcc37506f2 0x130c27e49fd80fe 0x13424ffc6c10206 0x3a476c3ab11da) (w 0xd3c1034a018206 0x204c3dc43438686 0x14402982dc869f 0x190c322875a8f73)) (q (w 0x281633a85ca9407 0x1762503c4a5085d 0x18243634a098b1e 0x28361ae88c69417) (w 0x1ac42fe869d0d8d 0xad418889ae941f 0x23c12649af856e 0x284e0e382d89423))) (q (q (w 0xc7a50aca0509dd 0x140c4f44a17822a 0x28661d285a493d3 0x286e01180250561) (w 0x223a50ec6410bad 0x13ba50fc5f70bda 0x90c48f4a2187b6 0x288e02485dc923f)) (q (w 0x28963408697056d 0x17721c6c38d000d 0x289e2c785fb0d7a 0xb72514c0610829) (w 0xf6c2e64a2b8396 0x28be0478154945b 0xe02518c08d0151 0x8141ad4381870e))))))) (q (q (q (q (q (q (w 0x1aac0cc82b6870f 0xb7c12382dc9467 0x1b641038a358512 0x162c2e44a378d0e) (w 0x28ee35f8a129473 0xada51ec6bf05bd 0x15b446e49b7936e 0x6841ae82d68adb)) (q (w 0x28fe18a869a91bb 0xe1416b824902a9 0x290e01581369483 0xf6c522c58b0b95) (w 0x1ce651a8738948f 0x292625286050859 0x292e023804b0141 0x2936006800901e1))) (q (q (w 0x16ba527c04f05b1 0x2872528c631077a 0x163c2eb4a1d87a6 0x295636586f894a7) (w 0x1eea524c3f51491 0x258e1db843712c6 0xae01582210339 0x26ea27fc50909fd)) (q (w 0x1ad44de49bb8d42 0x25ae350896a937b 0x24ba4fac6b313e9 0x1a8c4b9492f80da) (w 0x252e354894a92e7 0x27324dfc6a3137d 0x179c52349cd8d52 0x267e35f899e948f)))) (q (q (q (w 0x1a232c55f08c9 0x1ca400347338e66 0x1e39880068e53 0x7fa398c78903fd) (w 0x1e3c0ff47898f16 0x1e2e3ce828683ff 0xa1a3c7c79f050d 0x1f2c21b42878f42)) (q (w 0x1e7e3e684368f3b 0x10da3d0c7d1086d 0x1f5421b47cb8fa6 0x1f363ef84b8886f) (w 0x163225cc7e10971 0x1fd42c647d18fe2 0x1f563f7858c8fa7 0x16323efc7f30b19))) (q (q (w 0x2054369458d8fda 0x1cc640887308da7 0x16323cec8110f39 0x204c3ba458d9022) (w 0x1f8640987fc8eeb 0x1e22394c8130e51 0x204c3cf47899026 0x1f5640987d48f3f)) (q (w 0x1d3239fc80f0e7d 0x203c3bb474d901e 0x1e0640787808eef 0x1f123ddc80f0f75) (w 0x203c3c547c5901e 0x1f3640787cc8f17 0x1de23e8c80f0fa1 0x20243de47799012))))) (q (q (q (q (w 0x1e6640487988f7b 0x1a3edc8090fb5 0x20240ff40079012 0x1e8640487a083ff) (w 0x1d923a8c7eb0ea1 0x1fac3b747658fd6 0x1efe3f587be8edf 0x1f723e3c7eb0f8d)) (q (w 0x1fac3f347dd8fd6 0x1cce3f587328fcf 0x1eca3e5c7eb0f95 0x1ed43be47b38f6a) (w 0x1d9e3da87668efb 0x1d023c3c7b50f0d 0x1ed43a947418f6a 0x1eae3da87aa8ea7))) (q (q (w 0x1dc23a3c7b50e8d 0x1ed43cd47718f6a 0x1ed64cf82d68f37 0x16a23f5c17b13e5) (w 0x246c14f47ed82f6 0xf0400747ef82f6 0x17dc2f9888c8fe3 0x9fc13e89528fe7)) (q (w 0x26dc012819c8feb 0x1afc2ee47fd856e 0xad2407c1c11013 0x1a4c36e89b706b6) (w 0x12ac1d284dc86b7 0x2046224875a8dbb 0x13c425a83dd0e59 0x63c15b481389da)))) (q (q (q (w 0x267e3538289102b 0x27ce44a85f11169 0x3a1adc67f06b5 0x137a52bc92b037e) (w 0x292c16e4a59874a 0x1be252dc6c10216 0x1a3c36485e10c82 0x297e01782b294bb)) (q (w 0x2522530c02b026d 0x1402531c4b1095e 0x24b41504a658aa2 0x69c0d6895294cf) (w 0x29ae0d081de94d3 0x432494c5551251 0x1a4427e40b5816a 0x29be1458a1694db))) (q (q (w 0x1b5c2b984c112dd 0x130c08080ca94e3 0x384089828d14e7 0x29de003875894eb) (w 0x265253cc2830591 0x1b0414482e30212 0x29ee2ca867a932b 0xdc253ec0cd09a1)) (q (w 0x26821b7c36f03fa 0x19e4164437185c6 0x2a060ff87a694ff 0x86c0ce433f867e) (w 0x22622980889507 0x136a542c1ab0b95 0x3b426d4a8781d6 0x2a2e2b9843e9513)))))) (q (q (q (q (q (w 0x2aa546c1a90595 0x28c2547c07d00e2 0xb8c1d14a3180d6 0x23403f80a09523) (w 0x2a461bd8a909527 0xf3a47ec10711f9 0x137c54ac453005a 0x2a5e35680eb026e)) (q (w 0x3ac54cc50509b5 0x2a76140867a9537 0x3a46fc6ad11bd 0x280254fc101020e) (w 0x8c437c4aa18216 0x8c437e4aa3845e 0xa2417e4aa5845e 0x18b2553c2b10572))) (q (q (w 0x83c554c79d0ff6 0x8b44c38aa29557 0x1cc43ca4987845e 0x16a2556c2610f2b) (w 0x1e743eb4aaf803a 0x13da558c48b0faf 0x1f02559c6bd07e2 0x2ad600e83b5071a)) (q (w 0x2ade14482e30569 0x2ae625d850509f5 0x172a508c3851421 0x8b41664abb8cee) (w 0x8bc1634abd845e 0x2b062c5867a957f 0x19ea561c6050cd9 0x165c33d4ac58586)))) (q (q (q (w 0x2b2602085ca958f 0x2b2e118822d1471 0x171a566c58b0b45 0x2b462308acf88ce) (w 0x1682564c03f1591 0x5f45574ad38b16 0x10d4219848a955f 0x111c22585a88867)) (q (w 0x1b0408482e095ab 0x2a6625d8a9895af 0x200a555c44b1555 0x1b4437d4ad98f26) (w 0x221256ec36115b7 0x22fa56fc7070e32 0x2b7e56f88830e22 0x175a570c44b0b41))) (q (q (w 0x162c5644ae387e2 0x2b9e25d84de95cb 0x1bda574c6290b51 0x2bae2ad858508be) (w 0x2a6a576c3610735 0x2b1a54dc6ad0976 0x26b43754ac78dca 0x2bbe2408412935b)) (q (w 0x782578c033001d 0x19343824af38036 0x12ec28288f295eb 0x12ec07584de91e7) (w 0x29865308aa695ef 0x192257cc35d0df5 0x156c37d4807900e 0x2bf636886f895f7))))) (q (q (q (q (w 0x2bfe0488499014d 0x126432783f708f9 0xc3a580c5770122 0x20043154b03821a) (w 0x20343244b058f96 0x2a3c518800e960f 0x2c2636c8a169463 0x2c2e302864d0bb1)) (q (w 0x1e42576c32715d9 0xe7a586c25104ae 0x71c2ec4b0f86ce 0xdcc1cd4b118ca2) (w 0x2c563d783729627 0xe6a58bc363073d 0x1c1258cc32706be 0x42c27e4b1b8d1e))) (q (q (w 0x1d6a1f9c6c107e6 0x1b643764b1d95ba 0xbde17b82c8963f 0x2ada590c58b0b49) (w 0x2c8e356834d01d6 0x2aca592c80b0c91 0x10fa559c5050976 0x136a593c491093a)) (q (w 0xd944634b2981ca 0x2cb632885de9657 0x2cbe26e83a50821 0x78a574c17715d1) (w 0x15543e54b31834a 0x2cd637d8b338ab6 0x2cde2ad85550f9d 0x161259cc673128d)))) (q (q (q (w 0x141c26d4b3b8902 0x4244774b3d8976 0x2d0623b8704967f 0x29a5a1c3eb087d) (w 0x12ec46f4b4584d2 0xfac2bb84f6968f 0xbde1b282f69693 0xad25a5c0e509b9)) (q (w 0x266427c4a5f94be 0x2d36261800e9333 0x2cfa5a7c6cb0ded 0x20409b4b518512) (w 0x9a404780a696a7 0x284e1c28a1296ab 0x3ac5abc9b10569 0x2d6e04680a096b3))) (q (q (w 0x2d7601586990571 0x120420684610b09 0x2d8619983a096bf 0x2b3a5b1cacb073d) (w 0x189c2d04acf87ae 0x11441e74b658752 0x2da62c58ace96cf 0x16125b5c3d70819)) (q (w 0x1efc4004ad195a2 0xd8c0d782c696db 0x2dc60d882ca96df 0x2dce22f845b0b8d) (w 0x9e433d4ad195a2 0x2dde402864a96eb 0x860548021014d 0xe825bcc64d0cd9)))))))) (q (q (q (q (q (q (q (w 0x6e416c4b7b84b6 0x60e10a818296fb 0x1bbc2eb89ed0bb1 0xcbc37546af8d5e) (w 0x2dfe3fd862a93db 0x3dc0da4b818e62 0x100e23a84029707 0x13aa5c2c69f09b9)) (q (w 0x1afc5154b878aa2 0x288e0238a229457 0xb5a5c4c6250b41 0x17ac42b4b8b838a) (w 0x1edc1db4857909e 0x26dc0ce4b8d8e4a 0x1fc0554b8f856e 0x2e4e31d86ec9723))) (q (q (w 0x684502ca051181 0x23341ae80f305ae 0x18cc0cb85b0972b 0x175c16785d8972f) (w 0x2e6e2c785b09733 0x2e7604782410141 0x3fc5cfc105001d 0x2e8e25d84fc9743)) (q (w 0x26f25d2c1a1148d 0x293e14486b5149e 0x2e625d3c1a105ad 0x2ea635885fd0b1e) (w 0x11b25d5c2151551 0xe9426b446d88ca 0x185428586c6975b 0x282e2858a0a8c2b)))) (q (q (q (w 0x24625d7c3ab0b49 0xd444d24bb18a06 0x2ece0738a32934b 0x4ba5d1c10b1745) (w 0x1a6a0a1c1430292 0x2ed634e81498b1e 0x136a5dbc6cb0cf5 0x1a7c5dcc4d70062)) (q (w 0xad41468af09777 0x13625dec4df0562 0x161a5dfc0e90782 0x1adc57a4bc1894a) (w 0x2f0e1f685d695eb 0x19ea5e2c6b70cae 0x1af45714bc784f6 0x2f2613d8bb695c7))) (q (q (w 0x9ec5e5c0d9126d 0x2f3e35e84fc979b 0x1bb25e8c2230335 0xd941cc4bd38d4a) (w 0x1acc28384fa97ab 0x2f661b2839a97af 0x15b25edc25d073d 0x14427d456d820e)) (q (w 0xfe427c4bdd89ee 0x141c5ee4bdf820e 0x14025f0c6b30976 0x19343574be3820e) (w 0x18bc31a83ce8d5f 0x174e0d585d297cb 0x23ea5f3c5591655 0x2fa625d85050d4a))))) (q (q (q (q (w 0xa825f5c3f90a01 0x12442174bed8672 0x2fc604a815497df 0x2fb25f9c56f11f9) (w 0x12fc26d4bed84f6 0x2fde0ac83a097eb 0x161a5fcc58f0b69 0xfc42ef4bfb8ae2)) (q (w 0xd941644bfd8d7a 0x300630586c697ff 0x2aa601c32f053d 0x10b2602c4a30102) (w 0x5741cd4c0787da 0x263e260898e9813 0x16ba605c4c109f5 0x1a0c34a85b517a2))) (q (q (w 0x30360e081f297a3 0xb82607c6330b65 0x8dc3254c118d82 0x30560e082dc9827) (w 0x16c260bc5510b0d 0x1aac15b4c198cbe 0x1e040db4c1b8512 0x307e31985b0983b)) (q (w 0x308635d838905c1 0x306a611c2e50569 0x3082612c2e50322 0x171c0d086411202) (w 0xcbc1cd49018b96 0x30a646a82ca984f 0x26344d8838314dd 0x9c41348a6f840e)))) (q (q (q (w 0x13ec1fe8b4c9857 0x254a5a6c6bd09f2 0x2dbc165835f015e 0xa2c1594c2d858e) (w 0x98c4834c2f8322 0x6f413381f4920f 0x30ce35f82d89863 0x10da61ac6b70bad)) (q (w 0x23ca61bc44b0a36 0x1afc4be48f38d7a 0x193435b85de92fb 0xda41b5875a9873) (w 0x30f6019819a9877 0x171c2e582370365 0x30fe2c7880e8367 0x2c7e1038349163d))) (q (q (w 0x310606980db0719 0x1bac00d838d186d 0xa82621c29f0542 0x7c39547f58fea) (w 0xa84152827b04fe 0x180461f4c45899e 0x2b1c10a8b80987f 0x612623c6eb0896)) (q (w 0x1ccc3bb80f7151a 0x13ba624c7910f1a 0x312e07b82cb0086 0x24c2626c45b07cd) (w 0x2052627c3650ab2 0x243a628c6ad01da 0x14145a34c538216 0x32e34180ca968f)))))) (q (q (q (q (q (w 0x31560c7802303e5 0x6e462bc38505ad 0x28260e38a0898b3 0x289a509c6bf1425) (w 0x23d42764a2787e2 0x316e34c82b691eb 0x1bb262ec197137d 0x6240f74c5f8642)) (q (w 0x318e22883cc98c3 0x319638286910a01 0x319e36585590ded 0x1baa634c55911fd) (w 0x6f45964c6b8c56 0x1aac1a08c2e965b 0x11dc1ff434185de 0x137a636c5d9185f))) (q (q (w 0x203a637c6a9077e 0xbb43634c7198da 0x1ef43d34c738d6a 0x27aa3d3c33d076e) (w 0x9944fd49eb819a 0x31de367867a98eb 0x255a63cc4450a9d 0x31ee575845b0ce2)) (q (w 0x285a504c6bf1411 0x180c3574c7d851e 0x1a9428184da8d5f 0x1aa454a4c7f8976) (w 0x2a5626d813709b2 0x2cf2640c6a909b5 0xb9c5274b3d8d3e 0x2f5e25d8bd6949f)))) (q (q (q (w 0x267a5f9c50917e5 0x1ab457b499f85ca 0x29162f28a4495ef 0x2e62572c5e515c9) (w 0x1ac45054b998d62 0x269635589a49417 0x2e8a5dac6b11769 0x1ab45444ba38d82)) (q (w 0x314e3608c529513 0x2cb2618c6071861 0x1b541ad4b2d8c0e 0x320e2f28acc86b7) (w 0x2d62594c6ad1651 0x1ab45de4b598d5a 0x29763438a5c977b 0x176e2ed86890bbd))) (q (q (w 0x22ba2efc4bf1651 0x242a594c5ed0be6 0x14dc21b4c8582f6 0x162c4bb4c878a56) (w 0x215e50f885692ef 0x254a4a0c9411045 0x8bc18180af1592 0xb2c0ef82a3053e)) (q (w 0x254e0d5827b12ea 0x254c0ef820d053d 0x77a4a9c1ab04f6 0x4c1514a1f9596) (w 0x17a40f0827b12a6 0x254e0bd858b0356 0xb041c687d30cf5 0x231c1ee83db01ea))))) (q (q (q (q (w 0xa8a644c4eb09da 0xc141634c8b8302 0x26ac2e44c8d8606 0x171a4d5c231045e) (w 0x2962647c58b07b6 0x2966275840d0956 0x324636a86bb0d35 0x324e3cf87e90ac5)) (q (w 0x137c20cc41909b5 0xa0c1654c959272 0x1d2c06e4c9781ea 0x11742094c998e4a) (w 0x61a64dc3d511ca 0x15644664c9d8416 0x1c0c380869a993f 0x1c0e32c87048e03))) (q (q (w 0x328607a80f71931 0x308a25cc5210971 0xfc07d45218512 0x1bda611c2c9058e) (w 0x1be2651c6cf0aba 0x1f241f348d191a2 0x15742af875a994b 0x128424b843e994f)) (q (w 0x1a0434a84de892f 0x32a622285848943 0x31ca655c4810eb5 0x141c4134cad8c2e) (w 0x3cc2764caf905e 0x1ccc3c281b49963 0x32d63d087e49967 0x96c3ad4c7998f2)))) (q (q (q (w 0x1c544184ab19562 0x1b0c6578824996f 0x70430085d89973 0x19743364cbb8b1e) (w 0x88c10d866c997b 0x32fe392873a8437 0x33060c287330ef5 0x1bf2661c55f0df9)) (q (w 0xd7c5864cc58ab2 0x1032663c39b0742 0xa7a664c48107aa 0x19dc1978361188e) (w 0x25d2665c6750cde 0x20c2666c1af06d6 0x4da667c5390dda 0xa8a09fc135027e))) (q (q (w 0x1cc0074cd182f6 0x24be306892f03ea 0x334e0fa802503dd 0x152a66ac9a30bb5) (w 0x330266bc79d0fc6 0x330614f82a10036 0x1d6c52a823712e9 0xca42a185311876)) (q (w 0xa742d44cd9866e 0x336e1d585f109a2 0x33762af83d509d5 0xa7a58ac1ff1629) (w 0xb944d04cdf82fe 0x338e0578c9899c3 0x33962ab85530f9d 0x1c12673c2310c91))))))) (q (q (q (q (q (q (w 0xe9c4a44ce98702 0x305635f8c1499d7 0x137a628c2e518a1 0x2622676c6ad01da) (w 0x32ea4c4c2a30cee 0x15644634cbb8d7e 0x33c602483fe99df 0xf9a679c5fb0bb1)) (q (w 0x2f8a67ac7cf0f8a 0x17041634be387fa 0x33e60d582c699ef 0x33e267dc1ab03c5) (w 0x1a7430a4cf984f6 0xe3465246158d66 0x33f63c98b06994b 0x33fe17083d30e4d))) (q (q (w 0x16ba680c6bf0bc2 0x19ea61ec5b1187a 0x1f4433d4d03896a 0x341e07a84ec9a0b) (w 0x2fe01880bf001d 0xb1a684c72b09dd 0x8443c44d0b9382 0x286426f4d0d8efe)) (q (w 0x343e14482d89433 0x168a688c4e90599 0x1d6a689c2110432 0xcac3c94d158476) (w 0x232c4604d178646 0x346e34282d89a33 0x29a613e827f14d1 0x34761978179053d)))) (q (q (q (w 0x347e0d58abb128d 0x348619383330eb5 0x2812691c3ab12ed 0x32fc0324a0587b6) (w 0xf8c07b8a14997f 0x34960d58a04942b 0xb1a693c7770f19 0xaca55dc1ab1576)) (q (w 0x342a694c67d0d1a 0x34c3954d2b8aa2 0x347c6888d0a9a5b 0x1baa688c1ab06ca) (w 0xd9437e4d2f8d96 0x34ce39987849a63 0xa7a69ac52d1405 0x19e44604d3782f6))) (q (q (w 0x13602684009a73 0x66a69dc3ab09a1 0x60c2d04d3d805e 0x9f414f4d3f8b4a) (w 0x156c32186f69a83 0x15bc28185869a87 0x12cc2ae84ea9a8b 0x17140f04d4787b6)) (q (w 0x352e3998b0c9a93 0x35360bb825703c9 0x27723ebc7d70919 0x277625f829101fe) (w 0x353e0be83b30b49 0x2bf254cc6a51531 0x14244f04d5186c2 0x1b3419486ea93c3))))) (q (q (q (q (w 0x355617282de9aa7 0x249a6abc20d0eb5 0xc2c0874d59874a 0x6d43c4877e8617) (w 0x32060668c809ab7 0x35761b383610f21 0x357e33a86f509d5 0x27126b0c95d19cd)) (q (w 0x543964d6395ca 0x325c0ef81e301ee 0x359e23184369acb 0xa7a4ecc0e913b1) (w 0x19bc2e44d698416 0x35b603084129ad7 0x1cb258bc255162d 0x6c450a4d6f81ee))) (q (q (w 0x8cc11d85c89ae3 0x25d40ea829e9ae7 0x308a6bac27b0732 0x9c1e64a7794ee) (w 0x5ec1d589889aef 0x2f6e0af8bda9313 0x1cb26bcc0490a01 0xcc46ae4d7b81b6)) (q (w 0x1046714d7d8742 0x35fe25688c909d6 0x3606009817d03c9 0xe626c1ccf509dd) (w 0x2712090c39f0242 0xf8c0f18d858072 0x35746614d87835a 0x36261db89630f7e)))) (q (q (q (w 0xa1c18483050731 0x2b861d88ae09b17 0x28e40ef81771405 0x363e2318b4e9b1b) (w 0x358a6c8c55f09d6 0x1f942a64d6387c6 0x12942894d938f42 0x2bf26cac42b0852)) (q (w 0x365e6ae855f19ce 0x339c570866f0df1 0x1e7a6ccc80d086e 0xc3c402867715c2) (w 0x43457e86d10c92 0x324c6cc87670f26 0x29861aa8a60821b 0x18a43754d998d4e))) (q (q (w 0x367618482869b37 0x7840f2822d036d 0x3686230879c9b3f 0x15326d1c04303c1) (w 0x1b2437b4da58fc6 0x1b346354da78dda 0x1d6c6d5c7fb1b53 0x1baa6d6c5310f3a)) (q (w 0x7e40db4daf8d9a 0x367c64e818703c6 0x10dc3c38d9e9b63 0x1e746d68da49b67) (w 0x36a61938da89b4b 0x36c26dac3650df1 0x1ca4399877f0ef6 0x10dc1d38ca49b6f)))))) (q (q (q (q (q (w 0xd9468882cd0352 0x12b427784610aba 0x78464e81e2994b 0x5c2048b8c9b73) (w 0x36f62e289809b77 0x35f65868d7d073d 0x36fe0bd832d0549 0x1d6a540ca810679)) (q (w 0xa1a6e0cb4f08c6 0x150c21b42878e66 0x367a6e1c55d0abe 0x1e24233877f0b8e) (w 0x7840f2822d0eb6 0xcac0bf82a49b8b 0x1bf428f8d669b8f 0x1ccc6ae8d678df6))) (q (q (w 0x231c11d8dc09b93 0x72c6804dc1969e 0x16242c5800f105a 0x2dc6cc867b01ce) (w 0x1cac144816b015a 0x23fc1ae8641103e 0x206441886fb1946 0x1b0c40e88211052)) (q (w 0x34062c984eb0082 0x2c961f387c71649 0x147c29985311a01 0x34061d988c9095a) (w 0x20c46ccc7171051 0x366e1998d9a9b97 0x2b746e586cb1b82 0x134422384eb1042)))) (q (q (q (w 0x2b041f34dcd895a 0x1f3c1c687c5016e 0x2d3c3658463086e 0x34046e64ac18082) (w 0x20c2680c4ad09a2 0x20a441987098e12 0x373e38788329b9b 0x34066808dd19052)) (q (w 0x20a46e9c71b1061 0x375e38988329bab 0x14c45608dd99052 0x13ac4648d011baa) (w 0x13441d583b3088e 0x1e046d84ac1895a 0x34063ce87cf0ee6 0x6da6edc7171061))) (q (q (w 0x8543c381df0b8a 0xccc23186eb086e 0x2cac36581f904ae 0x372c2988dc1169e) (w 0x13ac020844715ba 0x13446e788c9095a 0x36c26eec829095a 0x258c20483db1912)) (q (w 0x10dc3c3877d0d96 0x7c6a48cf49913 0x118c64483ad002e 0x1c6c4188531169e) (w 0x12b42758041088e 0x37744108dd71192 0x322625684d11052 0x352633d82c31b71))))) (q (q (q (q (w 0x1f4c3b987871b61 0x147c6804dd78b1a 0x36dc05b8dd70cf6 0x1dec28f8d489a03) (w 0x1cd407c4d498fa6 0x1d6c1938da49b6f 0xc9c6d74da58a62 0x1f846d487889bbb)) (q (w 0xf846cf877f0fc3 0x78411682571b4a 0x111c00b801f03ca 0x6ac4b38b8c9b53) (w 0x25224b3cdbb07b6 0x35226efc3ad07aa 0xeb46ef838d0e66 0x3d44b38dbb095a))) (q (q (w 0x32226a4c4470082 0xe346e44ac19582 0x19a433384269913 0x20641aa86a7199e) (w 0x333e29c88310a76 0x33d458685c51b19 0x1b2437b84630f96 0x14ac1e98add199e)) (q (w 0x20ca6c6c8211046 0x20c46c68dbb8e0e 0x1324361881d0a26 0x12b4275804109c6) (w 0x363629c857d1192 0x37261f081a70eb5 0x363260ecc1d0f19 0x363622383a50756)))) (q (q (q (w 0x258c3ae800301f1 0x23fc2318de1990e 0x208c66786c90dee 0x1041e98447074a) (w 0x34026f1c8210a56 0xeb41ea84091a92 0x10422384ad1182 0x138c2898de29a03)) (q (w 0x36ec2be84c90d86 0x340429c881d1062 0x340646484ad09d6 0x352629584471bc1) (w 0x20c2680cd8d1a01 0x378629c8d8d8e32 0x12b42688ac11a02 0x34062318da69583))) (q (q (w 0xb6a6f1c1cb0bb9 0x2be634386c915f2 0x25226f2c37905b5 0x151606b85330a8a) (w 0xb144a4c01315e5 0x379e06b872a95e7 0x37a6009801b03c9 0x37a412b899b19cd)) (q (w 0x118c11b85451afe 0x34441b286fd1a16 0x12b42758041015e 0x2c326f5cadd1192) (w 0x1040578de91b6e 0x208456e8deb0e56 0x13ac0208ac1015e 0x30e26dbc8c9095a))))))))) (q (q (q (q (q (q (q (q (w 0x36dc6e84deb8c0a 0x37b66dd88309b6f 0x36ca38dc71b1051 0x231c23185c5058a) (w 0x20c42a18531169e 0x6c38d81e10082 0x23245608d7f0026 0x12b427582951b6e)) (q (w 0x1c6c2a38dd48e37 0x1caa38dc2951b6e 0x36de2758db38082 0x10d436786490dfd) (w 0x23242568db69bab 0x37be129878c9b6f 0x37c60ba832b0549 0xa940f283911381))) (q (q (w 0x37ce00b801f0546 0x3222696c0db1a59 0x13446f884471be6 0x5d410682a49913) (w 0x37d636784369be7 0x359a6fbc20f03c9 0x37e612883910f26 0x1bf436784631b25)) (q (w 0x6dc0f14dfb8df6 0x1e041db840907b6 0xd9c6ae878d0f7e 0x2b745e58df91bf6) (w 0x7f41b48dd49bf3 0x2e344b385b71bbe 0xe340bd8175101a 0x10413d80f51216)))) (q (q (q (w 0x134422388c909d6 0x118c3244967895a 0xb1c37f81ab1bab 0x7f41b482810da2) (w 0x1c6e38d881c8dff 0x259e485817912cd 0x7946fdc09f197d 0x37fe10682171bfb)) (q (w 0x16de13d81750b6d 0xecc151827f1b6d 0x380625684d102f6 0x220a2dbc17b0b6d) (w 0x232427580411bf2 0xa8425684d1088e 0x14c41948dc09bf3 0x9fc1508df91c07))) (q (q (w 0x5e40bd81751b6e 0x12b4268844709d6 0x14c419b8dc09bf3 0x9fc13e8c891106) (w 0x1046fc82a3054a 0x134422388c909d6 0x380c4184dc1895a 0x111c275827f0542)) (q (w 0xcf26fcc4ad09a2 0x17146e48b4f0a66 0x1cc43c087a31b3e 0x9f41168df30f1a) (w 0xa8c15281e103ca 0x13ac0208179002e 0x12b426884471192 0xa8c0ba8df88f47))))) (q (q (q (q (w 0xe3c3d18db704fe 0x13ac0208d2d1b82 0x1e326e0c8c9095a 0x37ce463833706d6) (w 0x20c26fcc08d00a9 0x1bfc2db829f1be6 0x36c620872d101a 0x370413d80f512ce)) (q (w 0x13ac0208d990e36 0x379a38dc4ad1192 0x118c3e54dc1815e 0x19cc4e086f71b3a) (w 0x1e0c4618d9e9bcf 0x1e0e3aa87590f3e 0x1e346e487811b3d 0x1e0c07c4e0383c2))) (q (q (w 0x4c00d852b0a6e 0x13ac0208dc11afe 0x1e0e46480af095a 0x13ac020853b19c5) (w 0x35826bfc8c9095a 0x6ac29b86fd08c6 0x37a40f0852b058a 0x1e0c6bf80130036)) (q (w 0x12b427588c91582 0x23044b147838e36 0xc0c37d4ac19186 0x8dc37e4d618da2) (w 0x2a9419e81e31aba 0x1f2c3ad87ab0812 0x14dc2958c8719ea 0x1e9a3d5cd610a72)))) (q (q (q (w 0x1eac23183d51b12 0x9fc1508ac11ac2 0x1040bc81751b6e 0x134429d88c909d6) (w 0x14e470085370a56 0x1e8c6db47a7895a 0x1e9c151827f1912 0x232425684eb0082)) (q (w 0x12b427580411a5a 0x8340ef47a39192 0x1e9e1b282c5067a 0x25d437e81a31ba9) (w 0xa7c6f987a719f2 0x20343d286ff0b6e 0x259c06d8c410e5a 0x14ec3d1827b01ea))) (q (q (w 0x12b427580410f06 0x30d237fc71b1192 0x1c6e2fd864d0b1e 0x1e743de83d5076d) (w 0x111c2a687e30fca 0x1e0e3e587de8a9b 0x16323d1c3d507b6 0xedc4b187b707c2)) (q (w 0x1534373867b0f46 0x1aec170454d888e 0x150c29887ce8f4f 0x96612c8dee8f57) (w 0x1ef631786110b65 0x9641168cbf03c1 0x350212cc72d0f1a 0x26c13047e38652)))))) (q (q (q (q (q (w 0x259e6fd81e28fcb 0x3742560c0af0e55 0x1e1c0db4c898dfe 0x32fe1ea83db086e) (w 0x10526a0cdd91041 0x68c3c64d7f83ae 0x111c5c64d8983be 0x6ac6164db789a2)) (q (w 0x147c18386d29b83 0x36c0bc890a860f 0xc8c5868d888da7 0x375613d829f0656) (w 0x1f92045c2390115 0x7f46468dfd03b2 0xc341b1878c8473 0x1f7c12e867b0732))) (q (q (w 0x5d46638dc102c6 0x1db413d8dd5065e 0xb0c11f878c861b 0x37b23f2c2810582) (w 0x1bfe64485390dfe 0xe9e1d383dd1bbd 0x782644c03d1b45 0x1c1c4184da38072)) (q (w 0x13bc01f8da29b83 0x15646cc4c899912 0x20c46f686ff1b47 0x317e62f82a09bab) (w 0xecc61b827f0719 0x5ec26887eb0546 0x37b62308d089bb3 0xa8c6ec83b304fe)))) (q (q (q (w 0x37660bd84ad09a2 0x13ba6f7c0f50175 0x1c945bf4df381ea 0x9fc15281791be2) (w 0x2c345984b7f8542 0x258c3e5875b00ba 0x1fec12887309663 0xe401f862b03c6)) (q (w 0x2dfc598846109de 0x5e4339827d0dd6 0xcbc6f882a50542 0x2e346ef8d089663) (w 0x17325bfc4ad04fe 0x1fa40d385631406 0x1f3c3cf875b0fa2 0x17340eb8412971b))) (q (q (w 0x34263e087d3076e 0x76e0ed81d7047d 0x16346efc1a70b99 0x76c20983b70f6e) (w 0x34243d9879306de 0x117423484670abe 0x1b9c2a6867b171a 0xa8c15081750652)) (q (w 0x2cc429c854716fe 0x12b4268851b0a86 0x78c129848c83b7 0x1743ec81a50826) (w 0x258c3cf875b07ba 0x1efc4008c6a84a7 0x13bc01c8413076e 0xa5c129846108ba))))) (q (q (q (q (w 0x32240ba867304fa 0xedc3df87de852f 0xe401f84130b9a 0x19ec277845d08ce) (w 0xca4373854d04a6 0x32240ba82970542 0x150c29c854703b6 0x76e25684d10a36)) (q (w 0xcdc1168e031b89 0x7840f2867704fa 0x5e400b82a3054a 0x146c2a181db0002) (w 0x1eaa0edc4ad09a2 0x12b4644872d1bda 0xa6c129c0d301b6 0x1124315429783b6))) (q (q (w 0x163c3268cf286df 0x3e4277458d8d6e 0x10dc3ac87b388c2 0x36c2568c41000e) (w 0x174208400781a6 0x9446d64b3187ba 0x35742b14b7f8a86 0x1e7c3f48b7f0732)) (q (w 0x150c28d85390f96 0x1ebc0b18b1296ff 0x2c4e3c881ff0ede 0x33ce31587d10ffd) (w 0x2c4c3668daf0cf6 0x78c2e6825d04a2 0x157c2778039007e 0x12b45bf846108ce)))) (q (q (q (w 0x31aa6d6c5430a72 0x20043f485630d96 0x146c29c87cb0f3e 0x33cc37545638a86) (w 0x157c6a047e98cf6 0xa740038dad0ac6 0x146c2a1825302ea 0x1bfc0ed82970a72)) (q (w 0x37620edcdd50a8e 0x76c0bd8c8904a6 0x76e6ea86ff095a 0x1174233838d1a11) (w 0x19ec2778b8d01ea 0x5d419486e70a9a 0x146c15085390a86 0x1b4c2a384d11216))) (q (q (w 0x94e256827b1896 0x259a14bc1ab0b99 0x31240d18975045e 0x1d0c13d817500f6) (w 0x1b9c14f454d8e4a 0x1f4c33d86cd0a9a 0x10341868165052e 0x118422e846908ce)) (q (w 0x14e426785430f56 0x1cb43998c410a8e 0x94c06987250ed2 0x1b4c256827b1896) (w 0x94e0ed8dd50dfe 0x68c4c0822f12e9 0xca419b87330f22 0x5ec485829f01a6))))))) (q (q (q (q (q (q (w 0x9ec3698c4b04a6 0x76e2568dd503b6 0x13bc51084091b61 0x94e1db838d016e) (w 0x36e41db87bf0ef5 0x13bc01c803f0826 0xc36000846108ba 0x1746dc803f09dd)) (q (w 0x1f2c4b1877b07ba 0x16ba186c001061a 0x3442a244098d1e 0x15162ac8dba81a3) (w 0x16ba2a6c6f30cf5 0x3d453c45638bf6 0x1536141854d0e87 0x7841f382c309dd))) (q (q (w 0xe3400f83ad002e 0x12b43ef854d0cf6 0x5c0f04a798abe 0x31ae64b838d003e) (w 0x6a4277803d1b71 0x33ce3ba872901ee 0x329416681a90719 0xe6a652c3650e86)) (q (w 0x20b2092c1250246 0x163c2b14d098b1a 0x74c3718dd48ac7 0x325c4a480dc9b5b) (w 0x37166d689249b63 0x13bc01f80391b71 0x37b6171881e9bb3 0x1e743bc84611bb1)))) (q (q (q (w 0x406e874b0e9e 0x2edc6494dd9800a 0x2c42308cf50f46 0x2ede5608c9909de) (w 0x1e143cf87350f65 0x4c00d8d9f0efe 0x1ece6ec8bb70006 0x37542a3851b0a86)) (q (w 0x74c37f81db095a 0x150c6e64bb79b8a 0x1be26e6c51b1926 0x326415f8de919ce) (w 0x6a4405854d0cf6 0x1d4c6d887cb0fa2 0x1b2c2a385430f56 0x146c0ed84ad1b86))) (q (q (w 0x20c42a6c1d30dfe 0x36b40e986ff1b9a 0x20aa3a9cbb71b8a 0x25240d088331a12) (w 0x157c0ed85471942 0x1bfc3a9846109de 0x20c42568bb703a6 0x1b3454e47539b5a)) (q (w 0x361c3bc8c9c953b 0x37464c874f1912 0x1de60e981db095a 0x20a25dbc7111065) (w 0xd3455b4c9d82de 0x2084355881f1032 0x76c2a3881d1056 0x32626c3c0cd03a6))))) (q (q (q (q (w 0x74c0ed89490a8e 0x1d4c0d58c97142a 0x1d4e6d688311b0e 0x31ac3e281ab14f1) (w 0x20c429c8d40942b 0x41416b4a799b5a 0x77c00781a118d7 0xdc412780e102e6)) (q (w 0xdec5488bb3156e 0x206414486ab069a 0x32746f6881f1056 0xc3450a4371903a) (w 0x12b46e187ab0f96 0x1bfc2af855d03b6 0x28562a186cb03a6 0x12b42a384d106e2))) (q (q (w 0x1564410875303b6 0x37540e986ff14f2 0x1184649437183a6 0x12b4671875389de) (w 0x1bfc28d853903b6 0x1d5253cc54303a6 0x13bc3f0c0f90fc2 0x94412b8da508c2)) (q (w 0x376453c80031bd2 0x1bfc256851b0a86 0x14e41b881d303b6 0x32843a94a798a8e) (w 0x29e429c81db095a 0x74c37f851b0a8e 0x34143c64a918a86 0x2c3255bc3270dce)))) (q (q (q (w 0xe6c36681630ede 0xb0c1628ab70fd2 0x369423084ef0587 0x94412b825d0356) (w 0x150c5488de91292 0x74c37f84ad0a8e 0x29e653c853906e2 0x9741998c4703bd)) (q (w 0x1941b383611aba 0x170c2df8db914aa 0x2c42778a210cf6 0x1f2c6ec877919c6) (w 0x1b2c2a187b30abe 0x76c2ae85390a8e 0x370c3a0877d095a 0x74c1b886ff14f2))) (q (q (w 0x94412b8da480cb 0x157c29c80651bd2 0xdc453c85430dfe 0x1532032c54703a6) (w 0x29e42af80651a22 0x1961b881d30dfe 0x8cc2a6c163073d 0x61c1db81df00c2)) (q (w 0x9443be87710f7e 0x375c55b87d30fbe 0x1d06373867b0666 0x104c03081d90a99) (w 0x1dbc3d783b706e6 0x1e4c3c881ff0f82 0x2dc3a085cd034e 0x117423384ef0e56)))))) (q (q (q (q (q (w 0xc9c1868c9308c2 0x974589454d8666 0x1841db474184a2 0x1dec3b787bf02c6) (w 0x61e0ef81e3030e 0xe840c382331839 0x1fa436687410732 0x7640b183a0830f)) (q (w 0x1efc1db841300c2 0x18ac40188010ee2 0x171c2e6866f0dd6 0x35b40b14187830e) (w 0x1ec41a7876f076e 0xe641d083730f5a 0x61c0fd81f904ae 0x119c277872b016e))) (q (q (w 0xc34649846108ba 0x146c26881db0a9a 0x150c2a385390dfe 0x74c1b884ad00ca) (w 0x94412b87e0830f 0x5c6d481e509de 0x151c29c8003003e 0x146c2a184d1061a)) (q (w 0x1bfc0ed837100ca 0x2e321a7c4ad03a6 0x58a1b9c3270666 0xe840f2854d80c2) (w 0x2dfc3758257042a 0x94c33d87a306e6 0x1df43c387710f76 0x1b2c6e187cf12c6)))) (q (q (q (w 0xc341a781870abe 0x1bfc28d84d103b6 0x1942a185470a72 0x61e0e98371095a) (w 0xccc129c3630f21 0x58c5868cc7073e 0x1dac3ef8061153a 0x36dc67987331936)) (q (w 0xa5c0ed830d0a8e 0x118427780f508ce 0x146c2688a151926 0x1bfc03285430a72) (w 0x61c25681d306e2 0x95c12e82c2861b 0x5c0f281e104a2 0x13bc14b830d003e))) (q (q (w 0x2854649846108ce 0x151c29c851b09a2 0xdc40c384ad0a86 0x37540e986ff00ca) (w 0xe4277406583a6 0x344c19d418783c6 0xc366e48a1e8587 0xd3e11b823314a9)) (q (w 0xdc63658aa303be 0x6c6a7858b1b3d 0xdce06e80010026 0x19ec142830d0f21) (w 0x162c2d186e50c52 0x1d063728a7a861b 0x20a43bcc7211041 0x6940c3477b8a72))))) (q (q (q (q (w 0x1e743988b0d08c2 0x37464c874b0ea2 0x69629c8dd0830f 0x162c1868ac70b41) (w 0xe641198cbe8f5f 0x1e041b947b383be 0xc3467a43738e9a 0x1baa186c0050f96)) (q (w 0x13bc05b87411a42 0xc363658371061a 0xa1405b8a031b05 0x16646ae867b0df2) (w 0x12b41d5830d02ee 0x150c2af87cb0d96 0x74c37f851b00ca 0x365c3d94285800a))) (q (q (w 0xdc431486e9194e 0x33d43e5880b0b52 0xe7a186c51b0abe 0x2c3411b81e30a9a) (w 0x26b437c83270eb6 0xc340bb8ac71aba 0x2c427787af19ea 0x1414284d1015e)) (q (w 0x1f2c3658539095a 0x146c03285430abe 0x1bfc0d28dc30ee2 0x1e2a142c1d30ef6) (w 0x167c33d86eb064e 0xecc3968c890b32 0x1f3c142837309a2 0x146c0d2855f0d96)))) (q (q (q (w 0x150c0ed86ff095a 0x151c0e9877b00ca 0xa1661d8c92834b 0x118467a83ab15d2) (w 0x325c3a184ef0356 0x150c256800501ea 0x146c29c8065034a 0x1f92186c1d30dfe)) (q (w 0x18a43a08a9d04b2 0x8e21b8c72d0b2a 0x1bac6ff833b00f6 0x1cb43d287970e8a) (w 0x5941b885a30cde 0x1174234846709de 0x1cb43b687ab08c2 0x150c37f84ad1912))) (q (q (w 0x74c0ed8539034a 0x1941d583b3061a 0xb1c33986ea8473 0x68c0b28967045e) (w 0x1ec161845d08d2 0x1db43d287ab0f1a 0x150c37f872d0e8a 0xc340e981db0a72)) (q (w 0x167c0bb83ab0766 0x19411c8599153a 0xa12161c4ad034a 0x6a427782cd08c2) (w 0x8e40bb82c301ee 0x1940d28543095a 0x74c37f851b0a72 0x1bfc142810c8473)))))))) (q (q (q (q (q (q (q (w 0x1940d2854303a6 0x26e0b2809a821b 0xb0e3c88aad0ede 0x1e643b4809b04c1) (w 0xc3c05a87630ebe 0x11a427782c50586 0x68c086846108ba 0x4c00c8d811292)) (q (w 0x1ba433b858b1932 0x169464486e50c52 0x146c29c81db0b52 0x134418681d30dfe) (w 0x1940d284ad0472 0x13bc6d0874a8137 0x26c00d8ca101ba 0x146c186823909a2))) (q (q (w 0x74c0ed86ff095a 0x362204dc1a50a86 0x18a454e80b584b2 0x2d211cc72d0b2a) (w 0x151c04d40b58e5a 0x167c64482388137 0xc9c19980b48473 0x32242d1866f0dd6)) (q (w 0x68c1b1823e816b 0x1e34586846908ce 0x96639687330f56 0x96407b8ca50ea5) (w 0x2d40bb8599153a 0x12b41d983ab0472 0x26c03281a50a86 0x74c37f851b0a72)))) (q (q (q (w 0x2c0c3c440b5861a 0xe6c0b1876b0ec2 0x43423084ef058a 0x36044a4825104ba) (w 0x322433b858b1932 0x14e404d81db0b4a 0x151c0e986ff0a36 0x12b405a84d1061a)) (q (w 0x19431486e5034a 0xa040c3410d8dd2 0x18a4086801b158e 0x146c04d854303b6) (w 0xc342a381d30dfe 0x69425680b509a2 0xccc0c3410d80ca 0x4344d68aaf064e))) (q (q (w 0x151c18680b509a2 0x76c37f84ad0a36 0x26c032854303a6 0x26e06884d080cb) (w 0x2842032c0651061 0x2d60e382690ca2 0x22b2032cdad00c9 0x19440d410d8e0e)) (q (w 0x6961c48c32830f 0x312a0edc7111041 0x966620823984f6 0x986309818d183d) (w 0xb0e309818d181d 0xe8a186c0390825 0xdc61be833b920e 0x9621b9c67d1209))))) (q (q (q (q (w 0x2b240d94259895a 0x153603e803488d3 0xa7a2cac59f0309 0xb940c346e58ce6) (w 0x1d1638788288dff 0xe623a9c60117f1 0x1d7e14f8cc10416 0x1e423b0c5c30369)) (q (w 0x29123b4c3230656 0x16ca3bdc8e11826 0x13ba3c5c6130c5e 0x36440e479987ba) (w 0xe2c38147a59032 0x3dc3cc47038d6e 0x1ebe29c8dc08f33 0x6443a947b39ba2))) (q (q (w 0xe045be47538d56 0x1f9604780a08fc3 0x1fa6133826f040d 0x37ba456c61f03e2) (w 0x7c39687430616 0x9ec12c82a309a2 0xc2e3b384ad0472 0x4c403f8115040d)) (q (w 0x612482c349026e 0x82c04e49498ee6 0x1d8433d49678426 0x1aac0c88ce08ec3) (w 0xe141bf8206935b 0x287e2c581b2942b 0xcea3d9c7b31065 0x24c02a433b822a)))) (q (q (q (w 0x10469640558376 0x2b2c1ce4a7989d6 0x29ee4bc8818873b 0x12b41ea83a70135) (w 0x167c6db409b8a66 0x9fc00f83a70dd6 0xa8415284d10ce6 0x1bb2299c531095a)) (q (w 0xcac66f463d8c7a 0x330419187909523 0x2ade04e8162955f 0x3052565c53b1091) (w 0x1a5c4074ae98512 0x6d2581c60d182a 0x325c3a18b138466 0x2e366f0882096ff))) (q (q (w 0x20a25fccd8d1041 0x20845c68c0f8e42 0x307619d81309827 0x34a21b8c11506e1) (w 0x1a5c16c4c478312 0xdc61b881309897 0x1d82649c1bf18d5 0xb2416586f306d6)) (q (w 0x19ec2df87de8ec3 0x35846d783090e82 0x248a184c6cb0dee 0xd4c3a0c961142a) (w 0x326e3f481f49933 0x6d23d1c7a30cf5 0x1e1c5834c9d846e 0x8dc0218b07836a)))))) (q (q (q (q (q (w 0x13bc46882cd0b8a 0x1ecc1b2855f095a 0x4c20848d180ca 0x33aa652c3ad09a2) (w 0x8dc5834cbf875a 0x1bf468584630b8a 0x13ac020806506ca 0x2c1e3d988c9095a)) (q (w 0x26c450a867d16f9 0x63c46282bb056e 0x2e843a04b7d8512 0x1a9c4cf8521136e) (w 0x1ecc2ac88288e83 0x3c5be8818933f 0x3fc0c3854716fb 0x207c37f881f020a))) (q (q (w 0x168400d8182998f 0x20ac416858b0b4a 0x1df403284cf0307 0x2ba461287b31b86) (w 0x243a671c1870dfe 0x2b44d88b7d06e6 0x5ac1f1838d1482 0x20ac40c882d0766)) (q (w 0x151c5748c250512 0x15440c38ce309a2 0x12b42778dc3133e 0x207c37f8cc70f66) (w 0x2df607f800e921f 0x1d0614487411061 0x331e45c89211089 0x1d02671c20b0741)))) (q (q (q (w 0x61c487881f0dfe 0x20b45728a1e921f 0x370c3c38a1f9056 0x309427487b300ca) (w 0x1bfc48780f315d2 0x1bfc3a08187103e 0x2f52487c187103e 0x16a42dc86e919ce)) (q (w 0x2f520c1c82b0306 0x1b2c19986eb041e 0x33ce3228da499d7 0x9e411589b10571) (w 0x1f7c54e867b194e 0x164c355819119e6 0x35c00d88190306 0x61c03284ad003a))) (q (q (w 0xe343be8a550ab2 0x3dc1b287431b86 0x150c3e5880b11a2 0x33ac2af855d0d96) (w 0x35e3d98c13121e 0x16d40c1c58f1059 0x33cc35581910c32 0x32fc1d988231056)) (q (w 0x35c2688547074a 0x29546e1838d19d6 0x15640c384ad0a86 0xd943a1855f0aba) (w 0x304c46880f70f66 0x6443de40d7921e 0x10dc1d88ceb9056 0x7465f838d1046))))) (q (q (q (q (w 0x15418b4cf3874a 0x3c04a83ef00da 0x45c0898823087e 0x11140088131081a) (w 0x32840b583550882 0x33cc06888191b26 0x15440c3838f0dde 0x267c2af855d0ab2)) (q (w 0x3cc1b28743057a 0x20c43d980f709d2 0x243c60988d101ae 0xe341d98cea80ab) (w 0x111c65f84371046 0x20c402a84d1074a 0x1d0c46880f701ae 0x304c256890f06ca))) (q (q (w 0x1ecc2af855d030e 0xb744d88c4680ab 0x4140b58a41142a 0xa2437f8c93037e) (w 0x20a440f8a7b1032 0x1ecc2ac85510a8e 0x25840dc88ac812b 0x63c0118a5f068e)) (q (w 0xa241c680ad01e2 0x34641186a7103e 0x183405e8c5501e1 0x10da06bcb030382) (w 0x32644d640d181a2 0x3c441580bd115b 0x3c626480110766 0x35c487c3e31059)))) (q (q (q (w 0x157c2ae882301a2 0x20aa068c3d3103e 0xeac06bc82d187e 0x13bc1e980d11442) (w 0x207c07884ad0992 0x30544568a1e81a3 0x1bfc06880f309d2 0x19440f88310512)) (q (w 0x157c2ae87cb0f0a 0x2546c9811d0f66 0x157c2ae84470ab2 0x1ecc25680cd09a2) (w 0x172c3788ac4812b 0x16242c7882d0b8e 0x186435581910b6a 0x32fc1d988231056))) (q (q (w 0x1d0c27480f7071a 0x10dc04a836511a2 0x33426883a5088e 0x61c60984ad00aa) (w 0x1563d9855f0aba 0xf7427780390821 0x3e43ab87aa812b 0x232425684eb0082)) (q (w 0x3c611d864881a3 0x12b436585310f45 0x134405780d08de3 0x2ba2068c8c9095a) (w 0x1e8e40f882d0dfe 0x1e8a456c7d318ed 0x13ac079818707b6 0x1e8e02a88c9095a))))))) (q (q (q (q (q (q (w 0x13ac5a7846301a1 0x1d02068c7b3095a 0x234625684d1019a 0x234250fc58b15c1) (w 0x3440c3881f0dfe 0x2dc6f340d180aa 0x14c467a85bf0cf6 0x1b2c5a7854308c6)) (q (w 0x232425684eb0082 0x1543d18dcb0f66 0x333c37f8af891a3 0x3cc40f88230512) (w 0x12b427583d31192 0x1b0c271857d0a26 0x3441d288d10992 0x2c1c3d980550f46))) (q (q (w 0x15640e8c1300aa 0x20a400385431bb5 0x154256809509a2 0x2563d9855d0ab2) (w 0x36544168af11819 0x3c1e983e300e6 0x138c07980ff09de 0x20b2068c61f006e)) (q (w 0x144e1e983e31606 0x305420f828f1935 0x1bfe30f81c11606 0x19dc3d1c215053d) (w 0x23466b18ac90c56 0x144c27786ff105a 0x1324252858701a2 0x7c2289c6c3095a)))) (q (q (q (w 0x36542ed8af10cca 0xf4c1f18073105a 0xb5407f84ef001e 0x187c01b84e301e6) (w 0x2b866ae8a54958b 0x176c41586410c52 0xf8c41681c1187e 0x339c1cc4b0387a6)) (q (w 0x332c5ba4c138df2 0x304c1ae836705c2 0x1b2c41686bf0382 0x2c0c27788d1065e) (w 0x1bac289861f158a 0x1b0c25684c9065e 0x1e7c40286cb0aa2 0x15742af87cb1002))) (q (q (w 0x15414a87a502d6 0x24bc48745138f66 0x248c07980ff09de 0x30741a182630372) (w 0x144c478882106f6 0x1e94003882302d6 0x12b42a184d1019a 0x157402a829500ca)) (q (w 0x20a46ed80950f66 0x61c40f87b30ab2 0x1bac10a8184800f 0x81a04ac32f054a) (w 0x542289ca15132e 0xdec19dc3430676 0x56424684128f4b 0x84c27781270072))))) (q (q (q (q (w 0x61465f83a70222 0x2f2c152827f04fa 0x15403284ad065a 0x1e7c3ec84cf0ab2) (w 0x10dc3be87a10ec6 0x1ecc2af855d088e 0xe62088c3ab075a 0x357465381279546)) (q (w 0x9fc37842139b8e 0xcea1d3c3ab074e 0x20840b5837b1482 0x25427780f31032) (w 0x15441d683ab074e 0x151c36585430aba 0x133c6e1877d095a 0x208c0688532812b))) (q (q (w 0x15436184c9065e 0x1de425680f309de 0x1ecc02a8095099e 0x7c2ca409580ca) (w 0xcbc37582a5042a 0x20643d2882081a3 0x151c2a880951482 0x370c3be84cf01a2)) (q (w 0x1ecc02a80070d96 0x5ac41c409580ca 0x3442a3809502de 0x1b2c6e1877d099e) (w 0x19402a80070f66 0x2563d985591052 0x15403280d111e1 0x1ecc3658dc30efa)))) (q (q (q (w 0x1c2678095000e 0x7c10983b6800f 0x2f2c152867304fa 0x133c02a8111065a) (w 0x111c3ce87b70f96 0x2563d9855d0abe 0x1c4188da30f65 0x2546c94007903e)) (q (w 0x157c2ae8559088e 0x1c0c340958f66 0x36c39687aa800f 0xdb2088c4d101a6) (w 0x1ddc3d6830901a2 0x14c43d5879f0f96 0x8ec3658543099e 0x1045a784630222))) (q (q (w 0x231c46484ad09d6 0x1c02a87b300ca 0x232453c84d081a3 0x5be0038055095a) (w 0x1bf2109c0d11bb5 0x3112184cd5d1406 0x111c3e583090656 0x35a184c04107c2)) (q (w 0x12b427583d307b6 0xe4c62240d78756 0x116c23185850dfa 0x20a4295830919ea) (w 0x13ac020844715ba 0x21da184c8c9095a 0xc245fc433b8e32 0x84c3d980d701a2)))))) (q (q (q (q (q (w 0x207c02a800702de 0x44429883a6800f 0x3462568cdd0a86 0x337a003c007030d) (w 0x30dc33d87d319b6 0x8cc37983690f12 0xb2c164877f0f0e 0x12b427483db0ec2)) (q (w 0x103206bc55f04f6 0x32fc21b816f888a 0x13bc65280f5071a 0x12b411c806501ae) (w 0x157c2ae8055000e 0x170c1f340d78f66 0x1e1437987c70cf6 0x13a43b082cb0592))) (q (q (w 0x2adc1cf41878abe 0x84e1b28987046a 0x287c3af832b155d 0x1dfc0338213036a) (w 0x1114226876d0e76 0x1cb439287290e66 0x134408880db1b26 0x9ec5e58365130a)) (q (w 0x25466c8c448427 0x3d42af855d0426 0x8e406b818709de 0x15403287b304f6) (w 0x310a04ac007095a 0x84e13d86cb19b2 0x359c651836b0c91 0x1bf2184c80d1b26)))) (q (q (q (w 0x35a21d3c975193a 0x22c3c6809f041a 0x18c1d3836b06d2 0xc24222844d082a) (w 0x1db439d877f02ca 0x1cb439287290e92 0x19426880db04b2 0xf6c66e8b0704f6)) (q (w 0x239404d87b301a2 0x232407a84ad0472 0x22b2045c00700aa 0xeb41d58cbf071a) (w 0x1ecc66e83db0116 0x2394256823904f6 0x1c02a88c901ea 0x1e341b58d668117))) (q (q (w 0x7c108838d0e5a 0x3114151809f9ac2 0x374a068c4cf088e 0x25407a88210426) (w 0x157c06b818709de 0x8e413d87b300ca 0x15f402a8007095a 0x2d3c2318110812b)) (q (w 0x239425682391ba6 0x232441080f501a2 0x9ec04a88e5160e 0x1543d984ad0472) (w 0x3464cf8095800e 0x14dc295830b0f9d 0x337404d808b190e 0x23943d984ad0472))))) (q (q (q (q (w 0x1c02a88c901ea 0xa84223809e8117 0x26e13d84d10546 0x27e10b820d0139) (w 0x58404f8967053d 0xdac1b485850f1a 0x321c6b3845b08ca 0x1db4472827b0a6e)) (q (w 0x1c9439d80671052 0x36406d82590e5a 0x232407a808b0136 0x25406888e5160e) (w 0x1ecc256823900ca 0x1772003c00700aa 0x26ba02ac60b18da 0x4b2032c2b512c2))) (q (q (w 0x33c40fa408b8106 0x11dc103826f0dfe 0x233c40786c70496 0xa3c34b82d70c16) (w 0x26fa04ac6b505ba 0x23dc1b8409b831a 0x19442ec409f869a 0x44c06582b481a3)) (q (w 0x7d2065c28d01c2 0x2a4a06bc2670376 0x184c2d8411180d2 0x90c0aa41658c5e) (w 0x84e63185b0830f 0x85e37c86410bb1 0x318a184c6b11801 0xc2e2da85b10062)))) (q (q (w 0x81a1b8c71f1041 0x107c59643a78456 0xa2c48143b79862 0x26c41f3c2b50562) (w 0x4461368110889b 0x9b631883bd0b65 0x49a232c27b17fd 0xe9453e412786ce)) (w 0x13a632085da891b 0x3052299c1c10129 0x16ca299c5330d0a 0x165630c81930786))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,66527433515093),(16,7674638256168252850309),(21,125355601207437),(38,1035941177416278159),(42,5050929127632399317604550258770054),(50,4949383369999090273135759551856788),(68,887303695062114436),(69,56825896815999337094086789),(74,5050924175871799319108346963083414),(77,9335097462319832473769),(79,58337460013469434819879060),(90,127005875363985),(95,108312298430598),(101,6936804533562567213203),(104,9076843046387410395302),(107,8560118008751278063751),(120,1648378493358686271),(134,139103254331488),(136,6383334645811997974663),(144,292768063861006357),(146,35738288889877),(147,572024227247915055),(159,1004406081533935756),(161,1004389038701052044),(164,75566940623003906559590578),(178,9335151505515360886948),(183,468416697343721540),(193,15369789542),(195,8191151602079091572878),(210,9408879910273146044582),(217,727940178971584252433408524294),(237,2089024),(245,833265998501306502),(255,220455974060076),(265,4949482416688578056022604863799428),(267,609136625549358410580089585726),(269,1071984268623061157),(282,30239925592079),(284,391858251249393671),(297,14905261980171605827628),(300,15089828512194930057237),(304,1099004218327802025),(310,1044961021390299300),(322,237713202851774116047855476780),(323,17531416866987303042596868),(331,4058752127206894788649),(344,846777897163456660),(349,828761848849604741),(353,125907236135081),(359,1121523314164293729),(363,855785096552431766),(367,9076653869361651949718),(373,9187442420738211446838),(376,292763116058705949),(378,101712879157288),(379,572008834085085206),(387,1837537925522219069),(388,9187577554024525136041),(389,604184865318429938479321612437),(390,3837283095438648598535),(393,9298023808193998979227),(395,628940642424331266672850813070),(397,9076897086833086128283),(398,292766963879641105),(413,139101643276352),(415,37478951172067865758367772),(416,1031430430090764457),(417,106115557081245),(420,139100905914525),(421,106115557138606),(423,69827377356839),(428,1148553160883421371),(429,77078282130749907755303060),(439,1639370194458026028),(440,2039872),(441,1112492474403037332),(444,106115691372716),(446,12953575596),(448,140200551833772),(451,9298023808193663434908),(454,224851335888900),(462,257522661737749244834262409248),(467,12483657775),(475,74357461279453380464730281),(499,73751411801025943365296276),(505,7969961829224622252167),(513,1035950524204638342),(516,9261364533069216522436),(524,73752334255334215948738708),(537,1513259508011958288),(539,224306412503116),(550,73751264213558706180432020),(562,571992890495377430),(564,727940178971584252433408524311),(565,968384434159108228),(566,38387453479846891496267846),(582,108311895253074),(587,123709689569425),(592,124808865546388),(604,14757823148216879308818),(620,118761551593620),(624,1130537661385842836),(628,1044962120431878255),(636,999917878962077846),(639,1013428127551529110),(649,67102135280663800793243798),(656,9002857885317668872340),(665,75264155630644207547654294),(674,139094731251799),(678,59243416400319521383055493),(689,1099008066954502340),(690,4649007398023202455628),(694,9408852906269715611783),(710,140203236565158),(714,1062975419631083653),(729,1062977070777794724),(731,2576009637333004807194080471728132),(744,436900845800923153),(745,38387195238940657437827113),(749,1071984270166769830),(751,118761551470739),(778,1121522215726686392),(798,9335178535358053187757),(855,140204444541154),(873,382836208453361669),(878,9002984002597694365765),(882,67623992074276),(896,9408938487307757568178),(897,1148555359436914863),(900,17114603644),(909,140203236565190),(914,213856219611140),(915,83019436843078),(916,216055242866692),(917,243207025469734916),(918,218254266122244),(919,9187541525778134745284),(920,213858904293420),(921,222652312633348),(922,3318039),(923,7748447747163028619411),(924,74357940746170613403664532),(927,3252489),(928,6789226077374068719740),(929,47832917008403),(930,2089056),(931,3350797),(934,3252501),(936,3318037),(937,1040457421158785193),(939,3252503),(941,3320765255823988736044),(942,3350807),(943,2028401911310838193864330094723078),(946,3318043),(947,3350811),(948,1819489987679658030),(951,3318049),(952,3350817),(954,3219749),(955,3252517),(956,1843264),(957,906210194384796718875747663942),(960,3252519),(961,3763586205431351590988),(963,3350823),(964,216057927548972),(965,1139536612960837796),(966,217707194990636),(967,14757656497436332810258),(968,222105241501740),(969,224854020571180),(970,167679415926828),(972,391858252457369607),(973,3350833),(974,213861052039244),(975,216060075294796),(976,220458121805900),(977,490925348289396781),(979,9408695262138332397718),(981,217711691604046),(983,17113555029),(986,8523251547150365327510),(988,9076694401758298259591),(989,3252549),(990,1139536613296603300),(991,3318085),(994,3252551),(995,3318087),(997,222657145061452),(998,14647120165776485146642),(999,217709342736460),(1000,218259904036963),(1001,224307217989731),(1002,216060880781411),(1003,3542180230654153293840),(1005,3285329),(1006,3318097),(1007,222108194734179),(1008,631423775762676315618001911977),(1009,68723436593188),(1010,6494042131851214160008),(1011,3318109),(1012,12483698857),(1013,3984965149811403989012),(1014,3984965149812410720297),(1015,3837377668281373466665),(1016,959377234770149510),(1017,1026930674324283433),(1018,18135842856281024290144260),(1022,604183654732200676539210301577),(1027,1783486482179801134),(1028,8560329705973257527462),(1031,8560329705973257527465),(1032,32946549349750620708782124),(1033,14647138180724011745284),(1034,73751264213560905203613829),(1067,1035937876733272169),(1077,38387896237737305700835372),(1120,463922444504809545),(1121,463924093772251215),(1122,6936804533563372576901),(1123,69827377741886),(1124,51682885672982),(1125,69825297276990),(1126,463922444504735766),(1127,1071984270166614182),(1129,15101321420),(1130,51682885394454),(1131,959353042293014660),(1132,9002984002601855721606),(1133,34088551882774),(1134,828762946816958503),(1135,7969952822025367494789),(1136,495453140528439366),(1137,119305065365576),(1139,192970331111500),(1140,140200551858348),(1141,1148519072331514006),(1142,3837377677628094578708),(1143,1148519072331612310),(1144,101709120978984),(1145,1040449725718405270),(1146,572017632124526614),(1148,101716972797992),(1149,9002984002601856114889),(1150,999917878962102407),(1151,572024229194113079),(1152,42374132388109499931057606114581168198),(1154,9334836215603663110289),(1155,106115355779241),(1156,972894631259349140),(1157,30240126828564),(1158,140203773083820),(1160,9002857885867424587923),(1161,9002970478057333629075),(1162,959366236432547972),(1163,9076626847213796114495),(1164,1098997070764351636),(1165,468429891147554852),(1166,1139529467276443796),(1167,105015844151461),(1168,9334881264245931221140),(1169,7010591510958125162646),(1170,16912228437),(1171,47834460618772),(1172,69825498669118),(1173,950360688727212182),(1174,46733808001044),(1176,572008835561537558),(1177,7932928714643804045462),(1178,7416460413525734768776),(1179,292763116192899092),(1180,117110136283270),(1181,32989040254996),(1182,32989040255012),(1183,10470006881),(1184,109960826789897),(1185,2039934),(1186,136901613240372),(1187,571992890495352870),(1188,14315123785353289572356),(1189,8560320698775009566884),(1190,74357940935341591244529842),(1191,81917643235364),(1192,8560262144832491298952),(1193,463926290647785513),(1194,16711385185),(1195,572010484829143110),(1196,743151116342337574),(1197,83023128215684),(1198,201766424133708),(1199,4095636601008770613294),(1200,139100905971886),(1201,30226466255621554296102916),(1202,1067421839351357493),(1204,554002134774620196),(1205,1121496924677243028),(1206,572010484829167686),(1207,1126021967331868829),(1208,76473561146694288360972484),(1209,9335097462319832735908),(1210,34088551882790),(1211,3837386693623106936873),(1212,99516339626118),(1213,75264635106351043863650365),(1214,75566866777478066511241399),(1215,16710901845),(1216,3837377660034230853670),(1217,100617327853740),(1218,571992890495377446),(1219,69822679752751),(1220,3726625148993387438100),(1221,9003056068993060806852),(1222,140204578291884),(1223,1108005919353659542),(1224,106115691421853),(1225,3726571094801937383432),(1226,118210453495989),(1228,67103352950434537419497510),(1229,201764276387884),(1230,74355948497810652302508182),(1232,9002857885867559002276),(1233,1040433780048076967),(1234,8449437548707872874653),(1235,9003056068993059692581),(1236,67623992074260),(1237,3837386668333064380454),(1238,1031427681043259561),(1240,103915996954781),(1241,140202431103133),(1242,9335151507164830122148),(1243,9002839869819446468756),(1244,71333560125763489279221905),(1245,1121499673590669476),(1246,1121500773102297238),(1248,69825297104947),(1249,9408965512754617868478),(1250,47834460635158),(1251,30240126844950),(1252,9187586561773334503608),(1253,391851654179504150),(1254,8560320698775009263749),(1255,846764701413179539),(1256,62870636653085369849487502),(1257,572010484829044787),(1258,9076653869361651695667),(1259,7674624745369370738828),(1260,1031443076219117701),(1261,75566940623001156706558099),(1262,117110270566547),(1263,959367336481177747),(1264,1013428127618637984),(1265,136903425753172),(1266,986391683225854100),(1267,562996686222671901),(1268,9076811516241478590614),(1269,118761550553109),(1270,563017030878896181),(1271,9002984003701568995476),(1272,75566940623001156840734867),(1273,9371972920119112179817),(1274,1121523864994226360),(1275,38387453524891684802445374),(1276,4058752127208035762198),(1277,7674638264415596716168),(1278,6936754982421794029713),(1279,972895730301067411),(1280,968374535333134468),(1281,38387490413869084560539692),(1282,3837386689776091471910),(1283,8560302678878136598664),(1284,8781695141208258961583),(1285,9187577554024458166456),(1286,105011884302430),(1287,1121523316177961144),(1288,8781474434586324025489),(1289,1040432681274720431),(1290,12819292332),(1291,9224227824150620029085),(1292,604179122219459154038571679780),(1293,846777897163235461),(1294,9076843046387409870919),(1296,463918595878494230),(1297,9076843046387410083975),(1298,1022418282630906004),(1299,1040457422434017446),(1300,3837283095438514528273),(1301,8523224525002509566087),(1302,4058752127208035786790),(1303,8191210148874247389329),(1304,62871559003799854209187985),(1305,8449437547608159715461),(1306,9076626847213997645974),(1307,76473819184913246393303190),(1308,495453140528439334),(1309,8523251547150365376687),(1310,8523251547150365401238),(1311,74357940935336641697374386),(1313,6936718953624775065733),(1314,544992186539229222),(1315,463926292795432998),(1316,8523409190730717003911),(1317,6494006103054195196039),(1318,116558702747783),(1319,1121500773102297223),(1320,9003056068993060806857),(1321,9076870068535266418886),(1322,69827377872958),(1323,63777626210742464689619076),(1324,4949435350481835827335046489514054),(1325,4361173682034490242070852326752391),(1326,9261305965378909757502),(1327,9002857885867424759941),(1328,42041866008463325122196613420153020564),(1329,3136320334185749331972),(1330,9076766473646993752159),(1331,382843355748802580),(1332,31131795439656287464644612),(1333,752158315597078564),(1334,9261373529272213880982),(1335,1148517422460141725),(1336,139102919516317),(1337,968371786755506323),(1338,118209647976595),(1339,25994192765705135744663556),(1341,99515802632220),(1343,45633893752854),(1344,37479061866046405432672284),(1345,1026918033095172228),(1346,3837386691973973729321),(1347,9002984002601855918237),(1348,972894631594729605),(1349,122609976590540),(1350,247725470047715335),(1351,62871559003799854209179781),(1352,454899300049502253),(1354,534854480019712092008292262036),(1355,564565040962561218607280554141),(1356,1139528917520556180),(1357,968391031363379357),(1358,563003834994483255),(1359,14429642884),(1360,118209782145156),(1361,69827176046639),(1362,69825296998447),(1363,614092011044941609281114112148),(1364,4575283472122610548780),(1365,558506283218092081),(1366,2361444477154332344336),(1368,1825617434191872281639170223775790),(1369,1040453574143418569),(1370,25390246441303524251942918),(1371,5841571674519511303467430418939912),(1372,9076798001594171465878),(1373,3837386676580274069545),(1374,30239858483222),(1375,247725470584791078),(1376,243207025671061508),(1377,8781713155605359304880),(1379,4612176966317611827237),(1380,468430992672219143),(1381,1144000075715584085),(1382,486445941273698340),(1383,3837386691975651647561),(1384,3837386691975785865248),(1385,486445941273698372),(1386,57181383270436),(1387,968378385771675814),(1388,200664764760108),(1389,69825297104955),(1390,69825297129531),(1391,8456732736),(1392,14905541237436853002284),(1393,8781695141208057897161),(1394,544992186538844167),(1395,1098996520874180756),(1396,8523224525002711048342),(1397,572024229395554336),(1398,572025876515348512),(1399,3837359659931050491912),(1400,108312969494662),(1401,31434395847454166983286789),(1402,1148555359436914878),(1403,968391031027835037),(1404,75866884406893704238850142),(1405,572024229395554366),(1406,69826370846779),(1407,932341890627543180),(1408,127008023109777),(1410,4021840617514677665836),(1412,9334908288592877338781),(1413,9408947490108965724326),(1414,1819489987478298665),(1415,571992890025566240),(1416,9076843046387410460847),(1417,10847144917140509089798),(1418,4648863265240792809516),(1419,292764215503224849),(1420,562985691509088288),(1421,9408947493957323702462),(1422,314465183056012789434441646124),(1423,9335151509360161947805),(1424,468430992873914404),(1425,959372835784401053),(1426,33551454981417354465230854),(1427,14631444681),(1428,1035953266741813289),(1429,572025878461554743),(1430,1108012515215138985),(1431,4949442797771027061301771655233544),(1432,3837314620635906121735),(1433,1824027674583752780),(1434,14942434723934132338750),(1435,1783495277937418316),(1436,572024777003687974),(1437,436900846203641888),(1438,136903627808916),(1439,1148536114828992690),(1440,77078245480477032680317118),(1441,981902929958609095),(1442,7674633752568625479820),(1443,968391031363379333),(1444,9076770979996205965513),(1445,73752444949314404689027219),(1446,8523395679932774531204),(1447,69827377872990),(1448,1148536114828992693),(1449,7564011834922329342097),(1450,936844940499099788),(1451,73751264213560905539231892),(1452,7859141737249454276765),(1453,6493974569610130817159),(1454,604183655728356383366185123981),(1455,3837359659931050475552),(1456,562985690770808864),(1457,31435871794158843363450912),(1458,4612154448320548937801),(1459,1067478469435760772),(1460,3837386693624919089225),(1461,3837386682078973206596),(1462,2990405),(1463,463906499438460975),(1464,463901001544548359),(1465,468430992672694351),(1467,1765480330611507246),(1468,9408902454662783434928),(1469,292766964148076561),(1470,100615448477828),(1471,88859811269309687924940806),(1472,4021840609816753848364),(1473,727939573918184966781059522583),(1474,9187451443338951557268),(1475,122601385640006),(1476,1067410293070250052),(1477,7010591510958125006983),(1478,6510256192),(1479,604183654732200676539210301572),(1480,62870636653085369849487496),(1481,9335178535359663800493),(1482,3732416484562157569832648654241855),(1483,9003056068993060610221),(1484,9187550532977523703905),(1485,9003074085041173471396),(1486,6457112614906776092808),(1487,100615448576132),(1488,12282159236),(1489,7969961830873688367239),(1490,752157769398411337),(1491,855785096552300583),(1492,1121527164602982497),(1493,4575283472122610548773),(1494,1098997070630109253),(1495,3837377684775725768740),(1496,1099002018566676628),(1497,8449437547608159789189),(1498,9224493560170953719986),(1499,1581182),(1500,1098997070630109317),(1501,1121515068766961797),(1502,64383048373767858728108166),(1503,972894630990553221),(1504,1013431976446206112),(1505,74357719601440902302261449),(1506,9408884439714182586569),(1507,549493036112338997),(1508,4686035998557220560949),(1510,382841706145816605),(1511,8523368657784919343254),(1512,70126147096801536703266948),(1513,1139548160517644476),(1514,571992890830938160),(1515,1121518367436087446),(1516,571992890830938144),(1517,436884902143926289),(1518,9076798002144061571207),(1519,999917878962151559),(1520,1121518367436087431),(1521,9076838537839242788999),(1522,1139541011276013700),(1523,4686035998007800373303),(1524,1139528917520589001),(1525,74357129229057803783684231),(1526,562980193548083220),(1527,8560262141533687939208),(1528,8191286718314249896071),(1529,123709488177287),(1530,1098997070629601427),(1531,292766964349378577),(1532,1015872),(1533,1013428677374501024),(1534,8781695141207319584934),(1535,571992890495352854),(1537,562985691106394148),(1538,7563957791726800871560),(1539,70126220906302428560302216),(1540,436884902144081949),(1541,9076798003793396162710),(1542,70126220762173494038659208),(1543,1581152),(1544,7932955736241568268438),(1545,906210496653136089734894305340),(1546,8523224525002509721750),(1547,1013428677374115935),(1548,9003087595839921340580),(1549,8449437548707872800916),(1551,9003056068993060544676),(1552,1148518522240155798),(1553,10256777048639016419346),(1554,1031424932129874068),(1555,562985691710398496),(1556,423386197419933718),(1557,1148517422661345425),(1558,2089249138005804045390101610545156),(1559,1076477972109123718),(1560,1040432680737775752),(1561,8523251547150365376678),(1562,9408911461862038323398),(1563,224307687710798),(1564,1148545463832068262),(1565,38386715538020300621275180),(1566,604186074354943536044875022504),(1567,1040457421293019305),(1568,1842018980395655174),(1572,16617114660564635238629881849370001412),(1573,9076820505846466666662),(1574,12027736547755672788998),(1575,4685909891719199383574),(1576,7859137233649826865285),(1577,7932928714643804070023),(1579,828762948495523990),(1580,828762948495548566),(1581,9002961468658854166676),(1582,9335097462319832539309),(1583,76473782561670205083631636),(1584,70124486754715918436475046),(1586,631423777755100336306609701014),(1587,572025879535558743),(1588,4686022487208918261815),(1589,855785096552431751),(1591,1031441426750709908),(1592,40878466961410820634091620507504132230),(1593,9187577554574280941737),(1594,7674633757517434462344),(1596,37480021200333676290342940),(1597,4685909891720273322016),(1598,9224227824150620070045),(1599,1139534415213011092),(1600,1031443076219551765),(1601,544994935452770340),(1602,454893802491289620),(1603,224306882322510),(1604,3837314625581896466439),(1605,454892702778163205),(1606,33539064520742),(1607,4058752127208975425609),(1608,77078356151936474907336882),(1609,855785096552456327),(1610,73752334255334215948607622),(1611,47832447107091),(1615,4685936918815998287894),(1617,69826371084375),(1619,38386900045993434027507756),(1620,53332622811168),(1621,240187571441019956135555612716),(1622,9187577552925013500073),(1623,119311306784854),(1624,83019436843090),(1625,30829305680793252013326340),(1626,191870819483724),(1627,2039932),(1628,136903760986196),(1629,1071983720276615337),(1630,628944875140655635248625090734),(1631,27203967239142594794635270),(1632,247606143699950350403966746630),(1633,572017631654699070),(1634,572017632325853246),(1635,569508035411300763278066368540),(1636,3837359664329499680836),(1638,572013781216305199),(1640,454892702778335252),(1641,8560118009301034123397),(1642,71939646596761015184359593),(1643,3542180232303420735516),(1646,572004986935435337),(1648,9002857885317668872356),(1649,292766964148117536),(1650,1783478785128718412),(1651,1648378493358686257),(1652,77078245480485829779841196),(1654,959382182505652357),(1655,572025878663061566),(1656,963883583378350217),(1658,30830929165428868883472390),(1659,4095641109555126394930),(1660,463904850171043881),(1661,3837386668332997222408),(1662,4095636594410358423596),(1663,609126650398519927660924878935),(1664,626471413061108860824765194311),(1665,549493036447842323),(1667,423386199232012307),(1668,140203101831270),(1669,572008833883758630),(1670,1328595429071634469),(1671,9076653869361651949734),(1672,38387232159450402621153321),(1673,468429893160902701),(1674,33551012259561783922475052),(1675,1842007985816510510),(1676,4685936917166730846270),(1677,9076901570639759335590),(1678,4611978781543580901381),(1679,38387232159441056772317225),(1681,31435871794169839217975337),(1682,31435871762645741338026025),(1683,161082346160172),(1685,1004372540053184550),(1686,3136189716049103593478),(1687,69827377856572),(1688,572017632124346423),(1689,162179173105668),(1690,314474553005990655442641436716),(1691,454896551270432809),(1692,463922444504735795),(1693,454910297112125460),(1694,810742502202318997),(1695,722988418740655753939327975428),(1697,572024229798355023),(1698,1013428127954239648),(1699,572013783632502857),(1700,2028481146425340089351534157160454),(1701,19647184611749197334495236),(1702,3837377666631099293704),(1704,69826370871355),(1705,68726724976693),(1706,9076653868811761819798),(1707,27203708975711765798461486),(1708,108307734503444),(1709,30829748429675369062522886),(1710,1819524072808636460),(1711,4685972948712528855103),(1712,69825297096763),(1714,982955826473883111824445194263),(1715,15053115172981817532478),(1717,554003234286264358),(1719,14647106637931078631428),(1720,468430991934283783),(1721,468430992672546863),(1722,2398355985748178935849),(1723,954875284611965065),(1724,74357129229057799958372487),(1725,14647097629632178044934),(1726,122106193546838133239447581),(1727,31435023117832311015792677),(1730,391859901523107847),(1733,122103906101030099490308114),(1734,1581180),(1735,572025878461669447),(1736,572025877991931983),(1740,2072672),(1741,563017030409134125),(1742,14905252968024146075666),(1747,76473561164686140237529182),(1749,117270416639039205540323372),(1753,319785261900906500),(1754,572024230267854903),(1757,2072702),(1758,274854124593148583168899940393),(1759,3726535066004918345748),(1760,2089084),(1763,454899300049461268),(1767,1843326),(1768,1032288),(1773,1843324),(1774,68726725025851),(1775,4058752127206894723113),(1776,12952805461),(1777,74357498236005667501957255),(1778,74356059178275094828253334),(1780,468400752277233669),(1781,1148544912062988454),(1782,106115288703030),(1784,292763115857453076),(1785,391858252256043027),(1786,1837538475210555468),(1787,4021858607171692167176),(1788,7305658333200229924999)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2744487,get4 s2744487 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2744487 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x299a02ac1c100a9 0x1a242da46f1803e 0x1ee400746f38cfa 0x104401d85ca8dff) (w 0x74612081d08e77 0x1d262a185310eb5 0xb823b0c47719e1 0x1ad402a4763870a)) (q (w 0xf4c2144055820a 0x45c097477d80ae 0x1e962a388188f0b 0x704407841f03e9) (w 0x13a61e984e8883f 0x6123d9c0910151 0x1ede15082a30656 0x94a43bcd270309))) (q (q (w 0x344103425386be 0xb8434b828f115b 0x2a02468c6bf142a 0x121c20948e58422) (w 0x240e50189f691ef 0x6d2299c2ed0a65 0x5e42db490f9a1a 0x24be2438a288b6f)) (q (w 0x31d24b3c6411731 0x6642da499780ea 0x193c21f43c38786 0x214c2f988a8933f) (w 0x26d635189b4935f 0x20aa4dfc5f31055 0x17bc69149f78c5e 0x284e13c8a12943f)))) (q (q (q (w 0x1c485859d124d 0x28a638c88208b3b 0x27ea4b8c3bd12e1 0x1a3c58849fb84d2) (w 0x290635f86ed163e 0x2f0a53cc715105d 0x31f41034a7d8c9e 0x2a4e2f48acc9503)) (q (w 0x33e2557c61b1045 0x28545d34ac586ca 0x1b5c3764acd83be 0x2c1e0d084e89607) (w 0x1bec37b83611405 0xe0e1c188e896eb 0x1b64474cb11040d 0x28540aa4ba78d1e))) (q (q (w 0x2e6e2fd8b9a9787 0x16125e5ca150f69 0x1ccc3b44c018906 0x18ec50a8a80983b) (w 0x16dc14f4a818dda 0x311669981b69887 0x1d8a623c27d0eb5 0x5d414f4763838e)) (q (w 0x1d8e35f876298ab 0xc7c0648527098d 0x78a064c28f12fa 0xb4044431f80ba) (w 0x149e1448c508113 0x2ba2183c6e7060d 0x184413646e785ca 0x25de2f4897684db))))) (q (q (q (q (w 0x592574c16b1a89 0x1aac1e141658d46 0x2c4635f8b108787 0x33ea53ec60514f9) (w 0x1aec6744c518bda 0x31b63568c9498c7 0x27a3a0c2e50e81 0x183420f409f85de)) (q (w 0x18360d789aa883f 0x2dfa4d5c69315f1 0xda457e4af9800a 0x2a063518a8095fb) (w 0x2dfe35383551221 0xf3c212842301ad 0xa2c10384db08a2 0x2ef40048223033a))) (q (q (w 0x1bb434c84df0b5a 0xac435382b50d26 0x323a06bc35501d6 0x59c08844238bce) (w 0x27e0b4809e8223 0x175a212c3491501 0x1a4c17045ad88de 0x1a3c3764a818d0e)) (q (w 0xe9420486ec977b 0x285451785128813 0x31d608b8150945f 0x206263bc15d1031) (w 0x5745ec4c7d8a76 0x61e0c38316991f 0x265a18bc331072d 0xf8c2e74397894e)))) (q (q (q (w 0x7d22e7c72b007e 0xd1c4b087e90372 0xf9a1a3c6a70a42 0x32cc4c243e792c2) (w 0x81c0ca800e8fd3 0x4e417087630396 0x4dc09e8113022a 0xac35f8289026a)) (q (w 0x1fcc427499786aa 0xd544cb8aa6992b 0x1b0c3538a29071e 0x65c520499794f2) (w 0x1c2f189970c5e 0x28a41c78355154e 0x265e53c86c30d4e 0x1c2f18409124d))) (q (q (w 0x17b4455440994f2 0x17b44164a4190a6 0x1c4cb8c999036 0x17cc421499794f2) (w 0x1c4d7853b106a 0xaa45d386ec935f 0x1afc2c78b9b18ba 0x211264dc62f0d4e)) (q (w 0x290429d88350bda 0x178c4cb89af1936 0x28a41c782fd05fe 0x265e53c80070d86) (w 0x10224d7c9bf1035 0x33415589af0c5e 0xbfc3538007132e 0x29e43618a29071e)))))) (q (q (q (q (q (w 0x32542f88854932f 0x26bc00348558fe6 0x17b445d4c9594f2 0x1c5c4cb4c9b90b2) (w 0x26a61c989a8932f 0x161437b86fd1a5a 0x255c020845b08c6 0x3276256855909da)) (q (w 0x10429b852b19e9 0x3274650c4ad09da 0x3296256855912ae 0x255c6858b070df9) (w 0x2c0c21f4ccb8ab2 0x225453e8971199f 0x30f410f88590bee 0x163c53c80070bc6))) (q (q (w 0x3366351862f1736 0x255c6d3846310d5 0x1b2451484ad0ab2 0x25c421f4cdb8dda) (w 0x337e2c786a314fa 0x1b5c674ca7d087d 0x1a8c3764ceb8d0e 0xf3267dc62f19e7)) (q (w 0x33ea20bc417089e 0x211447f83550d92 0x28a42ac853b10e2 0x249c4d382a49a0b) (w 0x1c2f180d9065a 0x123e2478bfa934f 0x33ea5fdc3651995 0x1afc62e8961174e)))) (q (q (q (w 0x336262ec58f1622 0x1a1c67d4cd98e0e 0x2e6c61e8cd9043e 0x325431786a30b1e) (w 0x336653c80070bc6 0x33aa445c5f71115 0xd5444a8cfb12e2 0x1c1c42c88490bee)) (q (w 0x163c66c810d0a76 0x1a8c53c80070bc6 0x1c1c64d410d992a 0x43653c8007021a) (w 0x1b5c4298cdf1115 0x87c67d8cdb0d0e 0x1a8c5cd85b90412 0x1c2f18c950c5e))) (q (q (w 0x3402424ca79021a 0x10441b8cf506aa 0x14ec295853709da 0x178c2ac895717f6) (w 0x28a425685b9000e 0xdcc66f483794f2 0x49442083551606 0x101441b886d06ca)) (q (w 0xe9449380cd132e 0x30f462e810d0b5e 0x18bc351858f1092 0x1c2f18a29192a) (w 0x17dc426485994f2 0x18bc3518bfb106e 0x178c5148c9518ba 0x20de2568a79000e))))) (q (q (q (q (w 0x216441b888b10a5 0x178c2c78849187a 0x18bc3518a79000e 0x328241bc10d192a) (w 0x212600384630b76 0x214e344869705b5 0x16c461e821f19f5 0x18bc35189ab10a6)) (q (w 0x21c42f6884c90b3 0x1bf41ae885906ca 0x32544cb85e31092 0x3cc4ab8857080a) (w 0x20dc520855909da 0x12b4514810d000e 0xabc204484994f2 0x16bc3448739019a))) (q (q (w 0x1a8c4cb85e30f7a 0x3cc42b8c950c5e 0x20dc520855909da 0x29e4256810d000e) (w 0x17b441a48579092 0x33ec0668355198e 0x26ac42b83a5124e 0x14ec64a89970dc6)) (q (w 0x29042ac84ed01e6 0x12b40868007106e 0x213241ac84914f2 0x34142f685bb1a62) (w 0x15644ab8849106a 0x12b408688371482 0x325453c8a29000e 0x2fec652410d8e2e)))) (q (q (q (w 0x20d600385e3095a 0x203c07983d31389 0x1c2f181c111a2 0x46e08d8528906f) (w 0x212645a85e51175 0x20a242bc5e51059 0x1c2f885b9106a 0xb841ae86fc90b3)) (q (w 0x17742ed86970c82 0x255c27683d301e6 0x2184438c5590d7e 0x70400385e3095a) (w 0x216443888a89117 0x178c25681c11116 0x30dc2d34859800e 0xa7421b866f0762))) (q (q (w 0x328c37e8cc30df2 0x32cc4c3823717aa 0x8e43a180db1882 0x21b41b289850b3a) (w 0x17c42dc84ad106a 0x2fec430429d800e 0x2fec437459d90b6 0x12b42ce829d1152)) (q (w 0x74c42c80070bc6 0x29e45148dbb021a 0x29e400388570e2e 0xc1c5e3429d9056) (w 0x9ec12c829f0fa6 0x12b4493883710ea 0x36cc27643078b72 0x169e2ac8bfb12ae))))))) (q (q (q (q (q (q (w 0x2c7c11c822b0fd1 0x36c2d3884110da 0x249c4d3883701a6 0x74c51484ad060e) (w 0x5cc04d85b90b26 0x18bc2d783a51736 0x4342c787070d46 0xc1e53c80070bc6)) (q (w 0xc1c43288370b39 0x26c51484ad0e0e 0x178c14e810d0b1e 0x26e38b8a79000e) (w 0x34b426884071a91 0x255c64e84ed0082 0x164c00384ad0ab2 0x1e2a183ca791452))) (q (q (w 0xc841d282a502e6 0x434256840909a2 0x13aa204c62f0d46 0xc1c414459d8b76) (w 0x8dc659478b857a 0xd944c286fd0b7a 0x255c18382f70082 0x74c00384ad0ab2)) (q (w 0xbde53c8a29021a 0x8e40d78c1d0ebd 0x21b41b2898504f6 0x36c3c582f71156) (w 0x74c256840901a6 0x26c14e8593021a 0x1c5c40e8a291b76 0x8e635383e68137)))) (q (q (q (w 0x248214ec8571055 0x21c217bc81914f6 0x29e400385e3095a 0x36ec414810d0382) (w 0x12b45fd881e860f 0x36ec41480070bc6 0xc1e1838a791452 0xc1c53c829d000d)) (q (w 0xd5463e8828860f 0x6440b2868f19f6 0x26e04d810d060e 0x4362f885e5111d) (w 0x43444685eb115d 0x30c46788cd4821b 0x26a0b2c2050ca2 0x3534435409b8e2e))) (q (q (w 0xa940c087f4860f 0x147427543e79b8e 0x10263e387cb189a 0x24720dbc03b036d) (w 0x37e228ec0e3097e 0xbc26c45bd80d6 0x1e2e1e589cd0ebf 0x16f23e3c5591355)) (q (w 0xb822dec1cb07ea 0x5ec41547d384f2 0xc8410f82a51736 0x2c723f4c6370dda) (w 0x24a437e825108be 0x1fa43da835d073e 0x15643e385851952 0x26c41286a51066))))) (q (q (q (q (w 0x206c38388211be2 0x2f4c2128b668f6b 0x24ac28a869309ae 0x3c0e585bd05ba) (w 0xd5c4ef813701d2 0x206440b820100fe 0x55c0ae815f1796 0x15f436184e30f6a)) (q (w 0x26c41286a50d7e 0x118c68a45bd9042 0x13c447a84b31196 0x156456e8ca909da) (w 0x284c15047b59b76 0x3a409b83210692 0x206440b800f00fa 0x5740af810501fe))) (q (q (w 0x16f407987b502ae 0x209441082ff1be2 0x26c361881b103a 0x322439545bd8e32) (w 0x207c2de8a788f6b 0x1f1e1288b0e8b7b 0x45c0a284970145 0x125e0488154828b)) (q (w 0x17fc4a545718ae2 0x16f46cc45ff8b1e 0x70417680948b7b 0x90e1218206812b) (w 0x1fa60e086bf18e1 0x20d62c781931399 0x19042ed88cf19fd 0x19c446586f706ba)))) (q (q (q (w 0x20de35f855910e2 0xb4c50a818b1819 0xb4e08280ff001e 0x512420cb670dd9) (w 0x1e420a2c07d02d6 0x246a42bc3250662 0x21660c08c8b075e 0xf3a42dc27f0175)) (q (w 0x181c41b4861889e 0x9f415048658382 0x207c4328dba90db 0x16f62de87171052) (w 0x273a438cb0711e9 0x338c152488b81c6 0x18244e4488f8656 0x1b5463488328c13))) (q (q (w 0x181c5fd48a98d92 0xd942ac88cb1157 0x20844148dbb115f 0x206c64289f6916b) (w 0x20a445486ed116a 0x1a9449d83210e2e 0x16f4410809b104a 0x232c66545bd903a)) (q (w 0x10c27848a98ab2 0x16f2021c0f70596 0x2e0c4c245bd8e32 0x1b2410b48b588ca) (w 0x79210bc6870d1e 0xf1421f491b84ba 0x204c23188069243 0x232a403c4f111ea)))))) (q (q (q (q (q (w 0x201c47a84ed0476 0x204e0d08c32900f 0x1e3226fc3bb09bd 0x13b247ac29f02ea) (w 0x1e0445a492b8966 0x7540da48b58f1a 0xcb4090829f130e 0x1ca43a5877f01be)) (q (w 0x26141b2827b0e4a 0x1c943a580de8243 0x75400d829e83ab 0x5ec2ff882a8e4b) (w 0x12d4683499782e6 0x24160b38904934f 0x24bc07988170ec6 0x1a6425583a509da))) (q (q (w 0x26c412891d09b2 0x2cc436e8956939f 0x33c403872b0082 0x16e44e7881901aa) (w 0x26c41286a5019a 0x14542fb82bd0ab2 0x20bc2be84e3080a 0x1da402c84088dbb)) (q (w 0xd9c1d081dd0906 0x2f6c12e8ca90b0a 0x2084482881702be 0x265c2ac85b90e32) (w 0x26c41288651036 0x181441b81c70342 0x19e414f44839046 0x33c19685a7139f)))) (q (q (q (w 0x334241881901aa 0x206c41189970c0a 0x208404d882510ca 0x219440d86dd0e32) (w 0x2f4a241c81d0b7a 0x1a4414f832117ca 0x2474008801b09b2 0x169e41280cd03aa)) (q (w 0x169c06a81211451 0x16e427184050a2a 0x10c4d3857d0136 0x28a22d3c27b0ab2) (w 0x208c30288a906ca 0x3664241881f0b4e 0x120e40e88330b7a 0x75456084b509d9))) (q (q (w 0x16f602e81e08b4f 0x25d2241c7150905 0x206236ec36b0346 0x1c1c24149df9812) (w 0x28e04680a293ef 0x1bec4e086c918bd 0x113c238843e9427 0x2a3607b8a8c9483)) (q (w 0x5ec3f789eb0549 0xa7c00d812093d7 0x2e6a090c27b1276 0x9ec69b4ac18d46) (w 0xa9413f8ab49607 0x2c1e33a84ea956b 0x2862598c5ef1a49 0xb6250cc4ab0cea))))) (q (q (q (q (w 0xe943f64b67974a 0x2e0e25988c08fdb 0x196c0e483fb0bc1 0xfee05e80ee8393) (w 0x1e422f0c94103c9 0x1f2c6be4ba586d2 0x23044354be58a5e 0x2f925fdc4b30d9e)) (q (w 0x246a5f2c58518f6 0x27dc416491b80c2 0x30c60758818981b 0x118c5924c4d903a) (w 0xb1c4ab85c5046e 0x3dc46586fd1382 0x2c962ac8c4f06ca 0x310a627c3c119d9))) (q (q (w 0x9ec54689a706d2 0x2a3456d85b69887 0x9ec4d38c43053e 0x23040eb89ce8b6f) (w 0x9a410349cf940a 0x235400e87b495b7 0x34dc152867904fe 0x16de2db87ef02f6)) (q (w 0x56e40c815b102d 0x122a3dac9a703a9 0x31ec3ee87cb17f6 0xe6c2c28ca91aba) (w 0x15641d0825704ba 0x2a5c5ae81368917 0x153e65a854e8fbb 0x1fba5aec3bb08ad)))) (q (q (q (w 0x2ad60bd8d37156a 0x16125fdc3e111c1 0x2b745f24c4398f6 0x31760ae8ca917cb) (w 0x20340ef8787036d 0x21ac32481771a9a 0x5f414341b791fe 0x171433d81df016e)) (q (w 0xe4c2db81b70b16 0x13b42758041072a 0xc1a0bec36711fe 0x10220dbc8c10816) (w 0x122c3b483911b7a 0xa1e2c283670be6 0x5dc337858b10d5 0x112c56a84470b42))) (q (q (w 0xe5662e8832860f 0xe54204c5591065 0xe56514881b0e0e 0xe5404d86e30a9d) (w 0x1bec56e817c8817 0x161428f88330dee 0x2d72245c4b30be6 0x4ec23e843f0c6a)) (q (w 0xac09b813f026a 0x20740758355154e 0x6dc32082871046 0x20cc40c89291946) (w 0x17cc1c786c30d4a 0x1041e98519072a 0x11fc25984eb09da 0x147c40d87070916)))))))) (q (q (q (q (q (q (q (w 0x328a015c40b1452 0x2b74367892902fa 0x102c259802b1066 0x1c1c40d85f31452) (w 0x161463d88328057 0x5f601587070277 0x6de35280eb14c1 0x120c416864317f5)) (q (w 0x55c4198819036e 0xe3c361802b02fa 0xe5440d85f31452 0xc1c419402b8e0e) (w 0x17cc514802b0862 0x1c1c20487071036 0x5742ac8be48057 0x6de2ac8c4282fb))) (q (q (w 0xe82015c02b1055 0x1bda143c33104ae 0x19c446580f181e2 0x13b40208cf4860f) (w 0x9fc07c439589d6 0x12ac5d6841081f3 0x2d52205c8c107b6 0x128421286ed0256)) (q (w 0x13c2095c5af0d1e 0x23041ed867508d2 0x206c0be88328863 0x15145148ca90e0e) (w 0x17ec0e585da82fb 0x1b8c09d854e88d3 0x3a09dcca90136 0x20b4320881f08d2)))) (q (q (q (w 0x328c47f851d13b2 0x208c41988191182 0x1b0c27185150966 0x13ac1e9851f0afa) (w 0x207209dc13b0966 0x33419082af054a 0x5cc34784a10dda 0xefc30887bd0b5e)) (q (w 0x1a94383862f0276 0x1514514817d0056 0x23040e4882c8277 0x12ac34a84bd087e) (w 0x136426d83c50d16 0x276400786a5120a 0xe4c4e7417d8a3a 0x2074416840b1426))) (q (q (w 0x5f406680eb0906 0x1a9427184050a2a 0x57c40b857d0d86 0x5f6419815d1032) (w 0x1844253812b103d 0x5f44118b25077e 0x1a94383862f1066 0x20640af881702ae)) (q (w 0x4ec015881b02ba 0x16ba095c5451452 0x178c41183bf0306 0x1a9440d85f70bda) (w 0xae015862f0256 0x24ea095c01b03a9 0x8dc45a413b8e4a 0x26141b2832b0dfa))))) (q (q (q (q (w 0x1f3a090cadd0242 0x19c425987811a86 0x201a0bec8c10862 0x8bc55841838022) (w 0x14bc19682f10736 0x1da45bd84328393 0x1d6439a87890fb6 0x3d46b7440b8eaa)) (q (w 0x1e7c11b8b7681eb 0xee2218c423148e 0x10ce209840d002e 0x3392234c35f0f11) (w 0x37ca241c4330f76 0x18c39e8729096a 0x35c42068413002e 0x124c603406387b6))) (q (q (w 0x16de24987b28917 0x27a09dc27b0275 0x22ac416409f81d6 0x232c37e84eb0b8a) (w 0x20cc2ac83651a16 0x1b3e51487070056 0x1c9630c83bf0851 0x10420580f90cf5)) (q (w 0x13b427583670b7e 0x12cc28f89291946 0x32a42c281c918f2 0x20cc0be8add1886) (w 0x27dc4168ca90e0e 0x74c04d86e3052a 0x3e651486cf0056 0x32442558cb114ad)))) (q (q (q (w 0xac352859113b6 0x1b3c40f86bb0daa 0xd4c3f089608393 0x102e35d828905ca) (w 0x6240e083811865 0x102c4d68ce10392 0xac29382e50d4a 0x726367881f0512)) (q (w 0x8e20bec53f02f9 0xb5c49181bf122a 0x2df2205c52705ca 0x149c172840b1926) (w 0x2ac418b8a028817 0x230c32285851952 0xd7449488cb0dfa 0x74c56e817d0816))) (q (q (w 0xb9406b88191452 0x20cc367881f0056 0x5f607c881d0392 0xac0be88651059) (w 0x72441986cf103e 0x3e62a280f9103a 0xa8414f801b0b4d 0x24c41f1817d8726)) (q (w 0x24120e4c8d509e2 0x129c214842d09aa 0x208c30f8075072e 0x5f218bc3d307b6) (w 0x19e433a88cb1592 0xc5c275417d8392 0x20b4383883302fa 0xac04d89f7103a)))))) (q (q (q (q (q (w 0x57c40b81570d9e 0x28a407c815d1032 0x72617280d682fb 0x20640e4854502f9) (w 0x207c51480f902ba 0x20ca07cc6cf0056 0x1ef20bec81f164a 0x20ac0c88823077e)) (q (w 0x3e42f585e50056 0x21fc2f2887c8393 0xe5e14e80f8862f 0x482205c5eb1045) (w 0x22ec2ac8043134e 0x26c431827b0e0e 0x5f2090c02b03a6 0x3e409085eb0e0e))) (q (q (w 0x72441641219452 0x210a090c81f0242 0x22bc40f417d8be2 0x28a409087071066) (w 0x17ac44a41218056 0x102c41641c99176 0xb82276c0f90817 0x1a5c344885303ce)) (q (w 0x16bc50a8ba10a8b 0xefc2ca82c30f7a 0x3e42f186a509da 0xac1cb862f0242) (w 0x1b9a276c9f7072f 0x14542ef8595973e 0x106c26e46cf8a4e 0xd1c11c83b7165a)))) (q (q (q (w 0x1a942ca84bf01ca 0x1b3c29382e50d7e 0x15f436184e309da 0x4841cb80f90bc6) (w 0xae38b88290056 0x26ca07cc6771ae5 0x1242134121897a 0x4141704239885e)) (q (w 0xe5e53f8a20868f 0x1e3439980f516e1 0xffa1dbc35f04a6 0x106e2eb85d900a6) (w 0x343a1a3c1cb068d 0x13b60e082e50d7e 0x7c22cac0af03a9 0x81c51188cf048a))) (q (q (w 0xa34145800f1346 0xd9468c42458d1a 0x1b3e015882e8d1b 0x241236ac79504bd) (w 0xa544fb40b5816a 0x1b441b486fa8e7b 0x1a362ac868c8eb3 0x171a3cac0ed1465)) (q (w 0x57c18e47b38bda 0x1f6e3278a52863b 0xb6a3f0c10913d1 0x12ec28b48078212) (w 0x2196319819a90c7 0x75243fc01503bd 0x1cb43e787ab0a6a 0x22ae2b48586912b))))) (q (q (q (q (w 0x22be5b9845d160d 0x193c27987b907fd 0x1ee62ec85dd05ba 0x73245ac1af1471) (w 0x24562ec85d700a6 0x179e1d585e715a5 0xb82491c02b1049 0x19f468d493180a6)) (q (w 0x273e04d88269367 0x2b4a1f5c3eb09ed 0x14241f54a138756 0x1a1c53643eb8ad6) (w 0x195c1fb8c349473 0x2d3c27484ea8caf 0x294e12b8b6089d3 0x29861998327194d))) (q (q (w 0x29b638d80530b19 0x169a53fc33718a9 0x28944e645a78f6a 0x8440ef47b58332) (w 0x2ac62968436944b 0x2c1e35680eb1761 0x285255ecabd073d 0x16ca592ccd304de)) (q (w 0xa840b9867312ca 0x32f24b2c32f054a 0x19b25aec439089e 0x83c0ef4b618c7e) (w 0x24f25bbc1771526 0x18bc5604b7d865e 0x12cc28d84ea9583 0x5be223816e975b)))) (q (q (q (w 0x15825d8c44b19ad 0xb14466456191ce 0x2dae5b98b6a91cf 0x29da5b9c6430ac1) (w 0x29de13d80d301b6 0x31925f2c4610eb5 0x55435c847908f6 0x2fee0698d7a88f7)) (q (w 0x1002603c3df0e59 0x424610440188de 0x30d60848a2e9843 0x135a532c0f314c9) (w 0x1fc0964c438d5a 0x31762b58bdc98ab 0x13ba62fc56717b9 0x35cc1ce44ef8ce2))) (q (q (w 0x35cc5b1439d8b16 0x1ac05146718b16 0x1826358860896c7 0x1d7a3edc3f70fb5) (w 0x11cc050475f8066 0x260c6f240ab8156 0x260e3568b4a88e7 0x6ce0d98787186d)) (q (w 0x1e1e10c820f0741 0x24d25a5c58f1011 0x12fc4c14c6585d2 0x161e28685869307) (w 0xc4e0978313026d 0x2fda221c4430771 0x15cc4904bf7866a 0xbbc13981ee98d3))))))) (q (q (q (q (q (q (w 0x31e619a8bd898e3 0x2ae42b98b4309f9 0x31ee08484bb17d2 0x2d32648c4a316a9) (w 0x1b043f04a9f953e 0x2d361fe8ba28fc3 0x30ba4ccc3d31331 0xb6416b88cf020a)) (q (w 0x7aa167c6b5059e 0x7ae2eb85d900a6 0x28765a78a1d09d5 0x30427d85250d35) (w 0x1aa425d84db017a 0x1f6a060c58f0d7a 0x18c42b145258d7a 0x1402617c9210fb7))) (q (q (w 0xf3a64ac1090d82 0x136c22784210d52 0x29b41ff442189b2 0x18cc2b1444f8e36) (w 0x18b43238ad89937 0x16842d282151552 0x2dc65648b7095b3 0x1a4464ec65f0dd9)) (q (w 0x2b8e341869515c6 0x1bea292c5fb0a49 0x118c20640f181e2 0x32862ad84810dee) (w 0x103420a803d07d1 0x30d60b38c3487d3 0xb725e7c3fd179d 0x329636082910206)))) (q (q (q (w 0x1c9603683ef0e49 0x2f5a658c0e911ad 0x2f3a4adcbe112b6 0x4645394bcf820e) (w 0x29ce10885a88233 0xdb25ebcd730df1 0x8ec6b0875b0666 0x1ec436586fb169e)) (q (w 0x2fc29447b18f96 0x19fc29440bf89ae 0x3574552839e9967 0x32d6106839e954b) (w 0x29a65ec4a3014d 0xf2c57340a7811a 0x1e1c3ad4cc38d52 0x2eec4ad8b3c998f))) (q (q (w 0x318a4adc4bb0a0e 0xd945ed490d921a 0x32be65784da9777 0x332e1e08aa111e5) (w 0xb601684530799 0x90a22dc45b115d 0x2c2a121c311043a 0x2d8a457c6810cfa)) (q (w 0x2db42214b0b893e 0x7c10a859f06de 0x358411d899a86df 0x157465188c701e2) (w 0x11bc5b044438d96 0x99c59681650872 0x27d45cc869716b2 0x1ac417986090c3a))))) (q (q (q (q (w 0x10e60848c1482cb 0x2d021dac0170769 0x378a2cfc3ff08ea 0x1cda4cdc6bf07ea) (w 0x1cde14482b505aa 0x71c504824b05c1 0x29441ff424b8d7e 0x202423b8a51887e)) (q (w 0x130c00686ab0b1e 0xb4415a4b2d898a 0xf32168c2890622 0x16d42d8845119d2) (w 0x1afc0648a3d0552 0x1a4400586ab0b1e 0x131406384c3097e 0xb4459685d8818f))) (q (q (w 0x163c35f80c3018e 0x40c52840c38d56 0x20242ec82e108ee 0x1a6c18c86df001a) (w 0x1afc2c782890186 0x114467440c78d56 0xab418585b50b62 0x1cdc07280bd147a)) (q (w 0xc5436f8319018e 0x1afc061869b0636 0x30e35582890b1e 0x163c0e38b97040d) (w 0x307a063c0c30d56 0x92c16e8207055a 0x30c3558289017a 0x32635f858f018e)))) (q (q (q (w 0x65c2d882250571 0x32445682258d56 0x163c35f80c3018e 0x131c51f40c38512) (w 0x18cc21e82b9040e 0xf0c2d883ff0616 0x31e35580090332 0x3264cd83c3001d)) (q (w 0x28240e580c7001d 0x163c35f85d90bae 0x3a063c0c30512 0x16d4018830b1336) (w 0xa242c78197044a 0x16ba018c0c30d56 0x131c21d83cd0cbe 0x14417083190d36))) (q (q (w 0x1afc4cd81cb1012 0x30c35582890b1e 0x81c061800f018e 0x66460c42258062) (w 0x31c355858f044a 0x3c1e183fe844b 0x196c125880900a2 0xa242c78225038e)) (q (w 0x2e5a063c0c70186 0x262c21f42258d56 0xc6434d84bd1242 0x17541ff805105c2) (w 0x89410386ab0512 0x1afc063858f1622 0x664007424b8c9e 0x3a185c1cb05a3)))))) (q (q (q (q (q (w 0x72c1858315939a 0x30c12585dd0617 0x92e35f80c70b1e 0xc5600781990629) (w 0x30c2c7830b0bb1 0x92a063c6bf018e 0x30c2c780c70192 0x32608488f2818f)) (q (w 0x92e2c780c30629 0xc2e35f83fd1bc5 0xc5600783c9133d 0x253418a82d10b69) (w 0x175c0e38031040e 0x1aac14486bf0bba 0x31c185824b0186 0x253447441c78b1e))) (q (q (w 0x6642da83c9087e 0xa2435f8031001e 0xc2c12580c30d56 0x31c0e383f70b1e) (w 0xd607380348063 0xae2018c5fb0061 0x30e355819706a6 0x28aa063c6bf068d)) (q (w 0x273c41241c78216 0xb4649085ae8497 0x221c44989e71075 0xb4635482d0862b) (w 0x1e1c3b8854702c5 0x13a218cc75b086e 0x2d3c2dd882d0382 0x1c25685e309d6)))) (q (q (q (w 0xd1e10783988637 0x1e7452a84670df5 0x1b2c1a3862b0ff6 0x34bc2a18531065e) (w 0x146c4af4347865e 0x1bec37c823108ce 0x1b2c4f6844b0732 0x33bc41443c9865e)) (q (w 0x1a545c243ff8e3a 0x198c03b80231732 0x1814213842b094e 0x9745fb40778a22) (w 0x1aa41df8c9a887b 0xf401d89ca898b 0x304c225895c8077 0x119c28d86cb0dd6))) (q (q (w 0x522263ca55118e 0x14b465541498d52 0xb2a2ddcca90b0a 0x280a32dc2c91626) (w 0x83c375473782de 0x2a72404c3330732 0x1cdc272828119ee 0xf6c46383970aba)) (q (w 0x23042598736872f 0xf6c1cb83690dea 0x18ac1d7840c872f 0x1cb239bc7cb08be) (w 0x1d6c39b845f061a 0x13c427584b3096a 0x1e346538803169e 0x2d3a186c7910f26))))) (q (q (q (q (w 0x73239bc8c70476 0x11f435f804b0492 0x20d2401c5d70bb6 0x1ab448948358c02) (w 0x1f862b787e0915b 0x25c208cc2930231 0x5b42b842938d46 0x1ed607687b48ae3)) (q (w 0x317a474c50d11f5 0x15ec23d48fb8982 0x244e3438ba688f7 0x2d724aec167145d) (w 0x17a45bb445188a2 0x262e1b18abc92e3 0x1ee23eec0eb0fb9 0x17ac45c47b98d7e))) (q (q (w 0x241c63048939126 0x704276837506f2 0xde604d883086eb 0x1c2f18d5912c9) (w 0xd044d18c70920f 0xd062c782250322 0x33415c83211a5d 0x18946e78831124e)) (q (w 0xf0c5cd83a5048a 0x1aac0c88753044a 0x163c00385e30136 0x207412c8926848b) (w 0x2f2440e4259903e 0x12b404d8831103e 0x150c2af879e9337 0x20c4419899b0636)))) (q (q (q (w 0x157418d499f8136 0x20c4419899f1336 0x1fe43ea870f0136 0x101400381d30bf2) (w 0x91612285b90b26 0xd7407987d30cf5 0x12b43658a55138a 0xc6c2a187828637)) (q (w 0x12b4275855f1946 0x164c04d84eb9062 0x19045a583d30b72 0x1c2f1858f0bb2) (w 0x245c52a47d38d7e 0x9e44e28ce701e6 0x17e433d8cf503ba 0x2014000801f002e))) (q (q (w 0x1e7c4b187f70fa2 0x12b4003879d0f9e 0xc623eac6cb0a86 0x2c341b381dd00b2) (w 0xa6c41083471a5e 0x15f413e8c410532 0x354202cc7cb086e 0x21743c78d8b19ce)) (q (w 0x17e433d80b100b2 0x1fdc3e88805124e 0x1f3c3cf87cb0faa 0x1c8417f879d0f42) (w 0x150c50e855d0abe 0x1f4c0d083790d96 0x1b0c15e80310d7e 0x101400385e3095a))))))))) (q (q (q (q (q (q (q (q (w 0x9142c785b90b26 0x150c12c843680b3 0xe5212cc53100b2 0x12b46c885b90a62) (w 0x1bcc43285628533 0x8340ee43198cfa 0xc1411581a10f26 0x197c69789150bb2)) (q (w 0x357443341dd8c4a 0x86c3208a550582 0x7742d9819b0412 0x19ec67a89c50632) (w 0x400f80170bf2 0x258c3fb87d10022 0x1e7421b87cf0f96 0x9641d282990aba))) (q (q (w 0x129420280070bc6 0x9142c785b90b26 0x364402c86cb0a86 0x26c4188721095a) (w 0x7761f68802802f 0x21a12cc3bd0fb5 0xc840b18133012e 0x20146738c13073e)) (q (w 0x45c1b28db50ee2 0x208421b879f02d6 0x150c2dc857d1032 0x14642568d910d96) (w 0x2c44b18926810f 0xc1460940978006 0x19ec04b878f1b3a 0x1e7c3e587d1100a)))) (q (q (q (w 0x21c43387cf0f42 0x364428c85470b72 0x12b420286cb0a86 0x193c0ee40878e42) (w 0x178c1ca8551087e 0x16e42528405000e 0x14c42568d910a86 0xf0c12c8379010e)) (q (w 0x5c14a86ab044a 0x164c00385e300b2 0x245200bc2450b1e 0x16633685d90482) (w 0x36aa00bc0171b9d 0x19143ce8a0314c2 0x16ca043c7cb15c2 0x25e0c88c25091a))) (q (q (w 0xc84058c6251a5d 0x2d3a04bc9ad012e 0x202404341dd8b3a 0x1c844108b2b06ca) (w 0x150c6c8881f105a 0x12b46e786cb0a62 0x9161bc80170b26 0x300c4e286770b9d)) (q (w 0x36c069821507c6 0x241c4f686f51882 0x208440e8087068e 0x364415e81dd086e) (w 0x25c2c985310a86 0x12b400385e3048a 0x20b41bc8dcf0d96 0x5c0038c99002e))))) (q (q (q (q (w 0x1c14e80178e42 0x27b43148d5c810f 0x1b2c06e80978792 0x20843a680050002) (w 0x1eac3e58cf51066 0x2324230870f0e42 0x14c404385b9138a 0x20c400b882b0a86)) (q (w 0x25a122c4050136 0x8f455b40978d96 0x36d46738649073e 0x4c00c881f06ca) (w 0x25c40e80dd0dce 0x201439084891042 0x1f2c3a687710fb2 0x36443d584370f3e))) (q (q (w 0x16e4256857d0d96 0x20ac2a18531010e 0x101404d8831002e 0x6612280af01e6) (w 0x274033803d1b09 0x29541cf823d02c6 0x298403d8d5d1546 0x1c8469788210666)) (q (w 0x249c39f83b30b36 0x1b2c0e980190f56 0x10dc3b887470f96 0x1f6424485b9072a) (w 0x20ac2a185310f3e 0x1c3c4198d91002e 0x12b404d8831010e 0x151c00384050afa)))) (q (q (q (w 0x1c4d7809b1062 0x9042ec4017802e 0x6635b868f131a 0x19e41d85eb1089) (w 0x19ea03dc0d91215 0x64410940878f06 0x25e2c786ab0ea6 0x1afc1e986410635)) (q (w 0x249a04ecc3f1976 0x21a421b8cbf1882 0x150c6c8855d013a 0x1c2f184ad09d2) (w 0x26c418827f0cee 0x13aa04ec1c3006e 0x32ec35f83d30c82 0x164c2dc809b187e))) (q (q (w 0x3762ae87ca81b3 0x19ec3ef8cdd09d2 0x21a443986cb0a86 0x26c419809d01b2) (w 0x16e400385e3095a 0x37204ec1c30b26 0x19ec3ef84e91b22 0x178c25686cb0a86)) (q (w 0x164c1bc85b9000e 0x1c3c04e827b0386 0x20743878833002e 0x1c2f184c9012e) (w 0x208a04ec009002e 0x206c00b80070bee 0xc442f409d813a 0xc442540d990d2)))))) (q (q (q (q (q (w 0x36606c85f7109a 0x2034078855d086d 0x58e2f8882a81bb 0x5c411809d000e) (w 0x84e00b8822813b 0x8f606d80d31129 0x58e00381630425 0x271404380b7197d)) (q (w 0x12b449384070a62 0x84e00385f10a86 0x138c122c7e9103d 0x27400b80070bc6) (w 0x17dc40d81630b1e 0x208c2568799000e 0x1b2c1094299802e 0x25a109c4ad1b22))) (q (q (w 0x1d0c40e838d0022 0x20841b280dd0792 0x16e400385e30992 0x1b2c2a184ad1b22) (w 0x25e00385f71036 0x84c11e824501b1 0x16e42f184e3012e 0x12b46c880070b1e)) (q (w 0x8f440e40978a86 0x16e42f183410426 0x25c2a184ad1b22 0x2740b18299000e) (w 0x17dc40d8dcf002e 0x25e00b8823000e 0x20c204ecdf501b9 0x17ac416809b012e)))) (q (q (q (w 0x25e00b8823000e 0xcdc69782151279 0x376100838681b3 0x168a0b1c09b1135) (w 0x2afc0ef42138416 0xc1418182c8847b 0xa660408b0a848b 0x162182c0e317e9)) (q (w 0x175c0cc8191082e 0x158c5cd858f0d7a 0x2d1202cc6ab0bf6 0x11846c743198952) (w 0x117c22e8b4e8637 0x98613082068683 0x9821a3c10b1821 0x2f4a130c697051e))) (q (q (w 0x8ec2e643878692 0xb9440a43e38466 0x107c3dc43ed8512 0x2dbc1db44078382) (w 0x105e17386c6876f 0x34f201dc0390075 0x346220fcc6f18da 0x11761ed8559172a)) (q (w 0x24ca22fc4630825 0x112c53144618512 0x150c3eb44899a76 0x115431f448d8a62) (w 0x344c6974227844e 0x156439b44558c52 0xea4222841489d3 0x13ae1ea8aee888b))))) (q (q (q (q (w 0x2b6a28cc3c709b1 0x1a74656459b84e2 0x173e29e87ca8b3b 0x2d9a2fccb3b1639) (w 0x2cea31fc8c706ba 0x1e1c69746f58aae 0x1f2c40580f08e7f 0x1d4e3548b9a8e8f)) (q (w 0x34ba3b8c07f13ad 0x1a1413047839762 0x1e3e3518b9284c3 0x1a442558b870e09) (w 0x14042ea87048f33 0x1a1634286ec8bab 0x2ae23cecca716e9 0x1e8635d81090af2))) (q (q (w 0x17323d5c45b086d 0xf8c1cf822d0462 0x1ee635d89008b9b 0x1cc23e9cb33169d) (w 0x6ac4b847d586c6 0x28123eccc3b12be 0x266468f47db91ce 0x1f7e1b281ab0bda)) (q (w 0x32ba026c4790099 0x8f223cc6c30d3e 0xd2c40e423d8346 0x6ac59c86f88697) (w 0x317421f47e986ca 0x17ec11247f791f6 0xda418742258b1e 0x227a3fcc6d10502)))) (q (q (q (w 0xac0b148038a76 0x128c31a845682c7 0x1aa4617843e902b 0xd6e1ad881c9097) (w 0xe52426cbb9001d 0x25ba42ec5591b22 0x14f461d45698ad2 0x8fa42fc0d9118e)) (q (w 0x8d432281af130e 0x1fb426c41af86d6 0x350c3ad42358dd2 0xfbc21341af835e) (w 0xfbe2828c7a847f 0x340a3f6c5771929 0x6e44d9486584fe 0x209400b882690cf))) (q (q (w 0x11c02282d6802f 0x21ce286890890d3 0x207244ac9951039 0x1aa4573489b9646) (w 0xdb63d6836c913f 0xcdc69782150549 0x26bc1ba829c8f5b 0x209a171c2e30bc6)) (q (w 0x2c8c4128007132a 0x32621bac81d1032 0xdd41718031135a 0x150440e8819069a) (w 0xdd62a0883c85c7 0xb8c41848c98a72 0xb8e38c87211052 0x34d21f7c6c107dd))))))) (q (q (q (q (q (q (w 0x1e241b648e78a7a 0x1994130840686db 0x163c2fe8b1105da 0x32e4633883284c3) (w 0x2e6432086af0a72 0x101e41885fd0b1e 0x12f447dc94f09b5 0xcbc29c882505a2)) (q (w 0x16c40b98031103a 0x20c4203865f0b1e 0x163c5cc869d0c9e 0x15404a44078bfa) (w 0x207c38a840680ab 0xa442618bb4812b 0x17f42c7830b15e2 0x2406633887a880f))) (q (q (w 0x80c21d86e1080e 0x16c461e8033079a 0x190434e865f0e5e 0x1abc44285fd1732) (w 0x1c5444180310b1e 0x9842ce40338e3e 0x190428389008407 0x1c5444185fd1732)) (q (w 0x9862c786af110a 0xbac18580c115e1 0x197c39785b118ce 0x212c4418261141e) (w 0x193c32080330e2a 0x80c34e86af110a 0x2542fe858f1732 0x13f2019c81f0e3e)))) (q (q (q (w 0x289c1f884c105aa 0x2404358850b0c2a 0x1c5412c8883087e 0x1c7c32788850066) (w 0x190440f869d0d5e 0x2542fe858f1732 0x2562ba8c748067 0xcc060c71d1051)) (q (w 0x203c27980548067 0x1ac416c82d70d2e 0x182c63981c105da 0x87410f81ee80ab) (w 0x1fac06682348407 0x8d61998792843b 0x9861fb85770a01 0x15602a8b251741))) (q (q (w 0x27aa16ac9b1026d 0x19440b242eb865e 0x596075844d0402 0x20c21e6cc67104d) (w 0xf5418644078496 0xfdc2ed443b90d6 0x334c00743f78c9e 0x180c5cc830b0cca)) (q (w 0x207c1768ca50182 0x13ce29c80c0889b 0x10e621c86970899 0x213c197817b11f5) (w 0x141c17382ed103a 0x221c25d869f13ea 0x180c019888d1112 0x11362798371103e))))) (q (q (q (q (w 0x27d44bd89eb1289 0x20942fa8b4d0d3e 0xcc4158cb91036 0x13cc1b8881f0c06) (w 0x152226c827089a 0x180c41285330d3e 0x10e440f81c105da 0x13cc40f82ed0382)) (q (w 0x3a02accb7089a 0x214c0e580f30306 0x138c2dc82cf0bb6 0x231c1ae881913ba) (w 0x207c63386411732 0x15465b85590a82 0x21320c1c6030182 0x1a540c180c70d8a))) (q (q (w 0xd743208b990d2e 0x20644ee88c718ce 0x150440f86030d3e 0x32dc06080550ab2) (w 0x60e29c882480ab 0x208c65b80c100aa 0x20c42a080c080ab 0x25e441e42cf8e2a)) (q (w 0xb9c5278a3b16ae 0x1564506883d0512 0x20c41678539112e 0x3041738a0b0c12) (w 0xb3e02a8715103e 0x30421cc1831061 0x332c03b444d8e2a 0x144406083f1169a)))) (q (q (q (w 0x1ac430189c905da 0x11344138077903e 0x259c1e644f380aa 0x144406084dd0d2a) (w 0xcbc15280cd00ee 0x265c1b887151062 0x1544e482ed1036 0x207c301844d0d62)) (q (w 0x3a03bc2cf103a 0x1dc1e083cd97ea 0x34dc0668279018e 0xcbc1ff835d054a) (w 0x20c4415881b132e 0x272428882ed09e6 0x1ac4167881d089a 0x1c5440f86030066))) (q (q (w 0x60a019c05506e2 0x20c401980c10d3e 0x1a8420b40338e2a 0x1c2c019883280ab) (w 0xa3407282b88067 0x1c4035800e80ef 0xffe197893a859f 0x135a20bc5531255)) (q (w 0x113634f84bb0a0e 0x4d226ec519087d 0x4d60428137027a 0x4f607b83dd09e1) (w 0x10ac2ed8a410859 0x15040b2881887bb 0x20a42c987151062 0x209434f83090a1e)))))) (q (q (q (q (q (w 0x2ea40c88c1882cb 0x182c0b2882b0b1e 0x1a7c184850f1052 0x2f9c4104165904a) (w 0x1c2c38f8833085b 0x20a40b289f71062 0x27d418488270a1e 0x209434f860b0066)) (q (w 0x1c2c5f3883282cb 0x1b0c17a80330613 0x2f3c46c42f583a6 0x32e425d85411032) (w 0x209434f82f5104e 0x5960b280c1196e 0x94c07b801b0e65 0x325c14f82a11522))) (q (q (w 0x3de13d89750596 0xa8c17ac03f14ed 0x9ec1b28465130a 0x3044bf816489e7) (w 0xb2417a82c682cb 0x15a421f42f584f6 0x142e1978d7489fb 0x33f44af8523061d)) (q (w 0x30c423c430f88ce 0x11e641384bb0a82 0x302287c4bd09b5 0x209c01983710612) (w 0x14661b2850a8613 0xdc401983651285 0x14ce4b489ec8a47 0x138c29c84791049)))) (q (q (q (w 0x206a184c0c10612 0x148c184881d0a16 0xce019816506e2 0x12f40a482a70dd9) (w 0xcc65b41498dae 0x23c1c581528067 0x29bc4d88c5482a7 0x54e070811302a6)) (q (w 0x13e022804f07b9 0x2a24076875f18b5 0x21ec19a883e82cb 0xc262338560854f) (w 0xf7643c809b10f5 0x11e619b87a30dd5 0xa82179c2f31039 0xcd413d8c790246))) (q (q (w 0x130c08084fa8a17 0x148e1af87d489f7 0x46a2b0c59b0041 0x207208dc4c10ae6) (w 0x248426b4575869a 0xa2c1bb8a168b3b 0x218c27c434d869a 0x17f652f881c86ef)) (q (w 0x137e26d84df0a29 0x2f1a24bc57b092d 0x23f400744b38966 0x18263028bfc8c07) (w 0x1ec2305c8f91039 0x1002327c8c71876 0x1fc4e880a10092 0x15fc3a34665809a))))) (q (q (q (q (w 0x1cfc6ae469d8902 0xf1c3c2843e8d5f 0x1ac60b3807d15ce 0x2072362cb071039) (w 0x24842b146e181d6 0x2072397c6a90c5e 0xa3440e473f937a 0x223c62382a0851b)) (q (w 0x1d1e1cd83a1045e 0x1d6a3afc67908f1 0x3ac16a47859bba 0x232c2e2895681d7) (w 0x82c37242d5998a 0xcac3c383a113da 0xd461a8881c8dcb 0x20720cac1951039))) (q (q (w 0xacc40e41898312 0xade15b881c8567 0x207215dc2bb1039 0xad440e42df85be) (w 0xb9e173881c856b 0x207215cc2b91039 0x231440e42b18562 0x3be14a80ee8f0f)) (q (w 0x2072073c0e71039 0x39440e40e181c2 0xaae155881c81cb 0x2072076c0ed1039) (w 0x1a8440e42ad855a 0x1a9e353881c8d43 0x2072356c6ad1039 0xbbc40e46ab8d56)))) (q (q (q (w 0x63e0c7881c85df 0x2072172c2e51039 0xa2c40e42898512 0xd161a2881c8517) (w 0x20720c8c1911039 0x66440e4197832e 0xbfe14a82fe8333 0xbe217dc29505f5)) (q (w 0xa540cd42f9852a 0x67e14a819e8337 0x2072154c2a91039 0xd5440e42af855e) (w 0xd4e1a9881c86ab 0x20723d1c9a11039 0x1ce440e47b19376 0x1f564d8881c8e73))) (q (q (w 0x20723f5c96b1039 0x26dc40e480f9436 0x213e4b0881c907b 0x2072431ca351039) (w 0x29d440e48799466 0x1ff63fe881c9107 0x2072442caf71039 0x2a5c40e4887954e)) (q (w 0x177e2ef881c9113 0x2072446c8df1039 0x24e440e489796b2 0x232e527881c918b) (w 0x207246ccb511039 0x269440e48df9536 0x23ee5d9881c91f3 0x207247ec29517a1)))))))) (q (q (q (q (q (q (q (w 0x309440e4901968e 0x245660d881c920f 0x2072493cc2b1039 0x148440e492b98da) (w 0x149e293881c8a43 0x2072499cd551039 0x37b440e4939946e 0x258651e881c929f)) (q (w 0x20723a0c7411039 0x1b9c40e496394f6 0x259e537881c8dcf 0x2072032c0651039) (w 0x26b440e40cb8196 0xdce1b9881c92d3 0x2072488c9111039 0x2dfc40e40d781ae))) (q (q (w 0xf0e1e1881c92d7 0x207217bc2f71039 0xa5460644ed89da 0x1f763ee881c92df) (w 0xfea3dac7b51039 0xa5418943fb852a 0xc4e621881c852b 0x20724b8cb8f1039)) (q (w 0x22b440e49799306 0xc6018881c915b 0x207201ac0351039 0x1e5440e40c38186) (w 0x16602c881c8f2b 0x2072230c4611039 0x27c40e43ed87da 0x15602a881c813f)))) (q (q (q (w 0x207203bc0771039 0x89440e497b989e 0x5260a4881c844b 0x20720a9c1531039) (w 0x2a1c40e416582ca 0xd361a6881c92ff 0x322a075c0eb1039 0x231a1d9c3b3125a)) (q (w 0xc2636586f90612 0x1bc606d86f10549 0x259a40ec1750549 0xae2496c7d513fa) (w 0x16724c1c28b068a 0x167628184bb0d52 0x357211ac3270469 0x5743e58c09050e))) (q (q (w 0x235e5df88d6932b 0xa4217866708ad 0x15bc4f483fb0046 0x12ec474867d0626) (w 0x21cc284849b0776 0x10fa011c49b15d2 0xfec09c8bb91966 0x12ec28483eb13d2)) (q (w 0x2fc21f40298046 0x1a1c5dc83fb09fe 0x8c25d85090cfa 0xa60148bc0817f) (w 0x10fc2b380bf1815 0x342ef80bd09fe 0x2132006c0230a12 0x2fcc25d85090cfa))))) (q (q (q (q (w 0x2fcc462400d801a 0x14242b7800d0052 0x342528ae8801b 0x1fdc3f884d8801b) (w 0x12ec00684db0cfa 0x14a2014c5090046 0x10fc2b38c0b018a 0x19f433f83eb0052)) (q (w 0x1424011800d09b6 0x5cc590400d8976 0x2dca011c3a500ee 0x152452a88c70a6a) (w 0x30a443884f08053 0x3c101880e80ef 0x3fc0828a1505a6 0x70417286e709da))) (q (q (w 0x231c4048ca6817f 0x83c10940c58d96 0x80e61d8a548273 0x350c29e852d1609) (w 0x34ba109c6cb0dd6 0x5d419b81df041e 0xfae0ba8df685a7 0xef431886110b5d)) (q (w 0x1194122833e877b 0x18aa122c3650736 0x126e4f684578896 0x16ca27fcb330b75) (w 0x2522294c6190322 0x8ec4ba462b8a46 0x285416b47f7846e 0x10414180fa909b)))) (q (q (q (w 0x17b455d8947059a 0x1e3467e87570356 0x5ec22b404186ca 0x115e0fd87e31aa6) (w 0x3ba438c6690b65 0x136434a84bf0f16 0x18441df86a909ae 0x1b45f7843e81df)) (q (w 0x12f447e800f077a 0x135c4ec83050d2a 0x3bc30883bf0d52 0x3c248872481df) (w 0xefc25f843f11fa 0x124411f43058c22 0x25e4007423f887e 0x8e226bc3bf01de))) (q (q (w 0x223211cc23f093a 0x135a11fc3c30d2a 0x3bc11f83bf0472 0x3bc18942398c22) (w 0x3be11c84bd077e 0x56c25e86e118dd 0x193c1094239887e 0x20cc3658d430f5a)) (q (w 0x12f463780cd0242 0x20b40ad853d0a5a 0x160411c8831087e 0x129c24e84910b26) (w 0x1564090883282b7 0x10fc2a088190b0a 0x56c109c8271062 0x141423f849d0922)))))) (q (q (q (q (q (w 0xac413415b81de 0x3bc282815b047f 0x1564370883e82b7 0x31bc01785850336) (w 0x66a189c5050a82 0xc4c6378239005e 0x198441885d70d16 0x158c26288330c5e)) (q (w 0x56c2c785ff0e36 0x11fc30883bf0d52 0x1074248849d094e 0x19a42b1415b81de) (w 0x1eb211cc3bf0d52 0x319c47384a1019a 0x16bc3f18827105a 0x141430886a90cd2))) (q (q (w 0x5cc0778239077e 0x84a0adc15b0322 0x205c0ed86e302be 0x8e60668c6e8427) (w 0x11fc109431392ca 0x1414248849d094e 0x56e0ad883301de 0x21c2109c3bf0625)) (q (w 0x56e1df861102b6 0x56c11fc23f1061 0x10fa0adc0ef0a0a 0x56c4144313897a) (w 0x270a0adc0ef0a1a 0x114170441d8cbe 0x24c2022c429008e 0x65c2d9405180a2)))) (q (q (q (w 0x143441444918c66 0x834512449d81de 0x2ab226bc1ab1406 0x7840ef8099041a) (w 0x1dc0db8173058a 0x135c416895f0bfe 0x2662ac87590c22 0x31bc06682a30dc1)) (q (w 0x21740b982c10956 0x32642f685ff00ee 0x13a44638c670132 0x14f429688191a5e) (w 0x20c440d8be70a82 0x127430884050ab2 0x1414413862f0c4a 0x354c0d7409981de))) (q (q (w 0x14f4365827b01b2 0x141441341af8a5a 0xfd421441b781de 0x17fc41a81ed001e) (w 0xc8441683a31116 0xdf40b48d2f035e 0x208440c8273013e 0x56c30883bf0a82)) (q (w 0x2f9c04c86330c4a 0x18bc418849d036e 0x27e11c890a8133 0x1aa42d786950a52) (w 0xefc04c85b302e6 0x1a5404f41af8c22 0x16cc0b986a90b5e 0x27e30883bf0132))))) (q (q (q (q (w 0x6ac0f0877d0b95 0x214445185ed0473 0x206437084a08583 0xb0401588310a82) (w 0x16240b981af013e 0x2642d785630b66 0x141430883bf0d52 0x26624e815b01de)) (q (w 0x206c4168c990471 0x27e0ad8611077e 0x14f42968c8d1aad 0x230c11e86eb03be) (w 0x20b464c88310356 0x16242d786251036 0x27c33b866f0cea 0x127430883bf0d52))) (q (q (w 0x37743c4409f8056 0x192c38888051042 0x15c0f1860d0416 0x17241e983e10852) (w 0x326441881ab150a 0x189440d8833105a 0x5cc4a585b30b12 0x56c30883bf013e)) (q (w 0x107a04fc02b0132 0x2f14536871b0626 0x17fc12c84c51066 0x1844354809f0b1e) (w 0x1a2458d409f8132 0x27e04f81b6835f 0x8e60b98b7d0321 0x8f6329857b035d)))) (q (q (q (w 0xefc04f82c30705 0x107421f423d847a 0x184413685b3047a 0xb0c1c1868f0d12) (w 0x76a11ec3bf013e 0x8f411cc8310472 0x20cc0db802b013e 0x12f4182423d8132)) (q (w 0x252c11c88328583 0x27c0db802b047a 0x26640f86110132 0xefc418896503b5) (w 0x27e38380cd0c22 0xa8a022c0510089 0x209c1e9823993a6 0x7b40f4884c847b))) (q (q (w 0x56c05e823d0852 0x5cc0778505019a 0x66c24e809f1066 0xbc1df85af0c66) (w 0x1aa430880991296 0x18444a5802f001e 0x84c632887a817b 0x10a41e98239114a)) (q (w 0x66c05e81bf00da 0xbc419862f0c66 0x1aa44a585af02e6 0x12740ad8611077e) (w 0x27c26980cd0132 0x66a05ec0ef0a0a 0xd74079821b0a8a 0x1bdc37d88d50c82))))))) (q (q (q (q (q (w 0xa8c33981b70ab2 0x33404c815b0c22 0x20cc0178173017a 0x112017c49d013e) (w 0x38c37d800f06ba 0x1a5c34485411032 0x2640ad86110d96 0xbc3de8831017a)) (q (w 0x14144138559077e 0x27c419849d01de 0x27c074893e813f 0xbc3de849d1062) (w 0x2854022402f877e 0x377c3c9409f801e 0x14f419b843711ce 0x354c69785ed0a5a))) (q (q (w 0x255c45288a310a2 0x100c23b8c631066 0x24012842907a6 0x18bc319845914fa) (w 0xc4c16081930c4a 0xef434586910956 0x1284637894b0b5e 0x18441df86a9005e)) (q (w 0x12740ad80ef0a0a 0x12fc04f402f8132 0x128463783c30d16 0xefc308849102b6) (w 0x27e04c802f0512 0x1ef42d782af1779 0x18441df86a90c5e 0x2c7205ec09f005e)))) (q (q (q (w 0x13a42ac8d430666 0x14f415388451072 0x1b2c697852d0a82 0x1aec2d788330c4a) (w 0x11446241b78d12 0x56c3548a15036e 0xa241df86110922 0x27c37085050062)) (q (w 0x26401782e3093a 0xbe05e883101de 0xbc264840511c5 0x21409f404581de) (w 0x2662528586810b 0x10ea04fc6af0735 0xf41c640bd8d96 0x136c4bd8514807b))) (q (q (w 0xae2077c6ad0d22 0xae209fc351032a 0x1f457f415b832e 0x8d45bd41b7924e) (w 0x84e3fb86f883db 0x21b202ac6b500a9 0x39c09b421b8646 0x82c49e423980fa)) (q (w 0xa9e0188058847b 0x3542157ccb50735 0xb065828b8108ce 0x8b6551822d1ad5) (w 0x1e44161c64514a9 0xfc46d43059aba 0x357460443bd92ea 0xe7c4c388568787))))) (q (q (q (w 0x36e06d83b28807 0x1b243378b890dd9 0x86610c8a728767 0x1694554866f1941) (w 0x1a741f4441d8b52 0x284c2d087c30cde 0x107e29b8aa90f3e 0xf643168bfb0ffd)) (q (w 0x1204337840d0b42 0x107e29b841f1942 0x134419784af1551 0x147c554442994ce) (w 0xa6c2668ac70cf6 0xc7a14dc2150852 0x11c42d6431f8bee 0x92e015824a8853))) (q (q (w 0x236c3bf836308d1 0x9ec00280af0cb6 0xb1425a8a20800b 0x56412f43b7876e) (w 0xf6c14b44698f2e 0x84e1b58212852f 0x1f5448885fd001d 0xa244998c590cfa)) (w 0x238c2e51926 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,252559415088166876883751968787),(3,66527433515093),(6,123709488275657),(11,1013427578131259513),(12,77078282337941882249027756),(16,7674638256168252850309),(17,4949435365294276409318764727541812),(20,38388006922706447633989661),(21,139102516093015),(22,116561655931021),(23,125908377215097),(24,127008962437172),(25,2040039),(26,59243416400315122732539956),(29,47832446869511),(30,1842011281465352196),(32,172883549220833401560516293576421726847017),(33,423386197420032007),(34,15369674953),(38,126457260597391),(39,574474001738252496559116836999),(40,9076694405056833142919),(42,1121523865061089332),(44,589330793846625478553500041268),(49,257522661221307970811783872528),(50,4949383369999090259622760438464564),(51,8486403079601895841820),(59,70126220505419381507285014),(61,382836208453320733),(66,8228171198163775103124),(67,302088200883787143912926838834),(68,108313439338637),(69,56825896815999337094086789),(74,9408825870374608806038),(75,123703179010133),(76,1013431976244879520),(77,16979255381),(78,15053115177380602298444),(79,14905541237433833062432),(81,7674566190327542120583),(83,7674638256168252833927),(85,7637744768020833730696),(88,130300651741244),(90,9335092933426806947985),(94,11602063191269344087701006915253460573347559882796),(95,1044962119425269812),(96,2039904),(97,9335083923479846879284),(98,314474552120425325121518387246),(99,1040435979809603719),(100,1040449725718405303),(101,6936804520367957893172),(104,9076843046387410395302),(107,1139527816062410804),(108,572025875844210733),(109,55531041890309),(110,1135012671898640540),(112,86321663205428),(114,117107988783156),(115,86321663090740),(117,7859096689706898915380),(118,117107988668468),(119,621520861387182237458250113076),(120,13503588686185123004494),(122,1787976884513071108),(123,30528586971505176942649382),(124,468430990323638319),(134,1035953272043544681),(136,779215654804922503),(140,118210050556051),(141,137453652074683),(144,140202431127709),(146,35738288889877),(147,572024227247915055),(149,3099219652963989602310),(154,7564025361115448058004),(156,468429893160804397),(157,25389656068923176257732614),(158,423386198628032519),(159,73751042816591677388529716),(161,1004389038701052044),(162,68007870329103000978653317),(164,42041825443646537109557233356562014260),(169,77077212075463598836686900),(173,73752924452052736723288116),(177,1139536058171293783),(178,9002984002600110694452),(183,57179772624966),(190,8412417925680925843484),(193,14228103265),(195,628940642424331268322118254734),(196,95119098552372),(199,92919806599220),(200,125905424130100),(202,95118829854772),(203,125905692565556),(204,125905155432500),(205,774711505958502453),(207,1026913085091250229),(210,9408879910273146044582),(215,1148548762098712766),(217,18112841068213528822640050016734216198),(219,77076658673141387415822388),(227,8523364137141049639047),(228,9371981927318366920809),(232,1035927981732978822),(234,3099179116718851145732),(237,2089024),(238,38388006931717495716503634),(245,609138438975003871658649239729),(246,123617277034373528068292625),(255,220455974060076),(257,314474552969038610054706028588),(265,572024226576769071),(267,9261310487120478986302),(268,468429891147636781),(269,35738087759892),(270,4381527874628413211676686955225129),(274,127008962355252),(275,138554371768461),(278,4685968447862754123823),(282,1842040971433844782),(284,6936696433976565342260),(286,270246217769164845),(287,117662039375993),(289,12819341489),(290,2576173048440578835925082298351638),(293,139102583201879),(297,1819489987813892140),(300,1099005318041018569),(304,9076838533990616522902),(310,125907840344228),(322,237713202851774116047855476780),(323,292758717542432797),(324,12282388532),(325,12550823988),(326,12013690932),(329,9335097462319832735945),(330,623979814585573784367605579829),(331,33249297426088229165522985),(332,7564070381717485133959),(333,18112780208601387838662921077018501157),(334,126459139006569),(339,71939794170730649237487668),(340,103916265316404),(341,103916265185332),(342,101715899752500),(343,35738289020960),(344,846777896022474804),(345,9002857885867223318580),(346,9002857885867223187508),(347,9002839868169239298100),(348,9002857882567748780084),(349,828757449729155124),(352,2576135920818977133846715372519468),(353,572025879065509935),(359,110510717673609),(360,71335183677961896652873934),(361,38388006927186405009727526),(362,38387195238944507204976679),(363,855785096552431766),(367,9076653869361651695668),(369,106115153993780),(370,101717107875892),(371,136901614297140),(373,534854476883333206078308917289),(375,106115288604724),(376,292763116058705949),(377,136901614182452),(378,3173222820734921252885),(379,9334881264242776244252),(380,1116998273120780341),(381,1116994424628641845),(383,1116998273120665653),(386,122106193817078851504128044),(387,13503588675189469765710),(388,38388006891177951707627582),(389,8560329705974398378119),(390,172884213794311043373052668386732539232300),(391,20272978535754455203817894705942085676),(393,117112150016204),(394,76170148956014583069712434),(395,8486529200182671515712),(396,8301823051074750234764),(397,69827377619015),(398,436884902009708561),(399,4464440855001540378631),(413,139101643276352),(415,37478951172067865758367772),(416,69827377635407),(417,106115557081245),(418,103916399468596),(419,7932955736241568268423),(420,139100905914525),(421,106115557081140),(422,1126006022265348148),(423,69827377356839),(424,103915459944500),(425,139100905906228),(426,139100905775156),(428,1148553160883421371),(429,77078282130749906077515828),(438,2361467000100808409132),(439,490938544308133925),(440,2039872),(441,1112492474402766900),(442,954848891298914388),(443,614085967522769794242574860438),(444,8322211925),(446,12953575596),(448,140200551833772),(449,17114325164),(451,9335178530960543432861),(454,224851335888900),(458,252568181091784311385539313736),(459,2576175538225112369901912153579564),(462,31435871794158843229233184),(467,12483657775),(473,76473560948477622452265028),(474,11953868503918762827785),(475,17115575196125202663735135928985116676),(478,34088551882759),(481,122106193690957170881167389),(484,4686036000755103023157),(486,9002984002597694783620),(494,1139528367697559616),(497,468430990793498671),(499,30527775292244086690578438),(500,807168341448901064183173947460),(501,4021858611570007154696),(502,9002835359620735737908),(503,1139528917520556215),(505,7969961829224622252167),(507,1044962121573064870),(509,702644564997996597),(511,562985691240636436),(512,1035942826683719814),(513,1000293937535716012892723871773),(515,14363033724),(516,139644487065687),(517,126457259958377),(523,53332421566486),(524,73752334255334215948738708),(525,609138438975003871660595593416),(526,172884047539392097622905562392549977849892),(527,11602052034090598922050295694202444502266798243861),(528,65289853518036206349262980),(529,495452590638293065),(530,9335178527110239469725),(532,9076843046387410673871),(534,7084121750183130882103),(536,311992023466418580665611681865),(537,802216581217963559589350285382),(539,224306412503116),(540,16913170529),(541,95044101807840116536703393396551173586330705983815724),(542,562985690300915729),(545,314474552673895213422917165100),(546,468429891751714824),(550,136903627808964),(551,9408879935014238273736),(552,76775349870719781284741294),(554,4686036001857030864941),(555,1639378987799453737),(557,468430991934496847),(558,455617247499208736162452267081),(559,4095645602710534299656),(560,7932928714642998607924),(562,571992890495377430),(564,980468157966578024442530897949),(565,968384434159108228),(566,38387453479846891496267846),(568,7010586999660708282420),(569,74356059178275094559817878),(572,563017027187785773),(573,9408807865323961450646),(577,17281992426353354334483322461829537862),(580,269901457077455982749745725444),(581,70126220906301878401376392),(582,4612118410726296109072),(583,1013428677307343008),(584,1044961020786090036),(587,9408771827179080302737),(589,110016861820443816769265708),(592,124808865546388),(601,4501446956782230888501),(604,14757823148216879308818),(611,4686036000755103023164),(620,118761551593620),(622,8043753310768690528389),(623,614092012225650341183842001044),(624,1130537661385842836),(628,572025878663061551),(629,3837359664329499680776),(630,1040435979809529908),(631,67625804152854),(633,38386567995586860485615652),(636,999917878962077846),(637,1108007568621101203),(638,9224385462233481183389),(639,67294743462145358904603691075447914528),(645,4686035980413466746909),(647,1098998720098902164),(649,67102135280663800793243798),(652,4686035980413466746921),(654,1139529467276009619),(656,9002857885316863393844),(657,1751935993403334700),(658,127008962699471),(659,959367337286344756),(665,37782916828106973918961700),(678,59243416400319521383055493),(679,4575197900431155626012),(688,7674683292164526555269),(690,4649007398023202455628),(692,1126023616599310493),(694,9408852906269715611783),(696,1013423728363749521),(698,106115556941876),(710,140203236565158),(714,3099179117818564100100),(717,12483698833),(718,8449622215536330580174),(719,631424986976031819071848169606),(723,28412966872730374338822148),(729,1062977070777794724),(731,7637857366808617689224),(733,309514329740787404001386004512),(734,3837251552646923583495),(742,3837386676580475330592),(743,1824026575072084046),(744,436900845800923153),(745,38387195238940657437827113),(746,42374213577181429352227435052864430230),(749,1071984270166769830),(751,118761551192116),(752,7379346205007988203556),(755,486445391383535689),(764,21103462059577024715205778516656619552),(766,9002857885867223064628),(769,8191327264457543008388),(772,1071983719337238694),(773,101709120962600),(774,468430989786751023),(778,1121522215726686392),(789,247607655226182268162763169796),(798,9335178535358053187757),(799,334868425006228203623285606944654391697481),(811,9408884439714182652111),(813,88859811125191751070040070),(818,569512871704852527901645709457),(824,3837386693622905561120),(834,1139548160517439667),(838,38387195238940657974779959),(848,16712114228),(851,16980549684),(853,16443547700),(854,16443416628),(856,604179726793310663714016469125),(866,1013428127953821748),(871,139104865656919),(873,382836208453361669),(874,2140043014223769698320),(878,571987392802971689),(880,117108525670452),(882,562985691106353184),(883,1040432130579152948),(888,46733271146501),(889,1112516666678870180),(890,436896997912944672),(895,74356280539203979342659716),(896,9408938487307757568178),(897,1148555359436914863),(900,17114603644),(909,140203236565190),(915,83019436843078),(916,216055242866692),(917,243207025469734916),(918,218254266122244),(919,9335092958719668560078),(920,213858904293420),(921,222652312633348),(922,3318039),(923,69827377741871),(924,74357940746170611323273268),(925,31435871780652443064893447),(926,139103723774005),(927,1121500773102043188),(928,824251650474475572),(929,47832917008403),(930,2089056),(931,222852783929048800919285923860),(932,4612068867280560570412),(934,3252501),(936,3318037),(937,1062976521022120100),(939,3252503),(940,69825297080375),(941,3320765255823988736044),(942,3350807),(943,563017029201076269),(944,1076477972109123721),(945,1040432131183337622),(946,3318043),(947,3350811),(948,1819489987679658030),(951,3318049),(952,7674624745370176069774),(954,3219749),(955,3252517),(956,1843264),(957,906210194384796718875747663942),(960,3252519),(961,314474552452529779289507725340),(962,309517654139239919536956620844),(963,6936804526965497307188),(964,216057927548972),(966,217707194990636),(967,1139548160047677613),(968,222105241501740),(969,224854020571180),(970,8449568153646620778548),(972,77078097870489597529219142),(973,3350833),(974,21103969142100037119945102567420575788),(975,216060075294796),(976,1148536116775297207),(977,9002857885867558862900),(978,10470006869),(979,9408695262138332397718),(981,123314270987379752888311884),(982,572025875709927444),(983,17113555029),(984,1121499673590530100),(985,4464607518428148318249),(986,8560320691626237272116),(987,722987208486467894123423760388),(988,5172564151739347282571593406758982),(989,3252549),(991,3318085),(994,3252551),(995,571992889958408224),(997,222657145061452),(998,14647120165776485146642),(999,217709342736460),(1000,218259904036963),(1001,14942434725584272367692),(1002,103915527053364),(1003,3542180230654153293840),(1004,21103746030642636462387523621575049257),(1005,31435871762645741338091575),(1006,4949472508331601155726070349275188),(1007,4503229787092090940668270696914985),(1008,123709488275639),(1009,68723436593188),(1010,6494042131851214160008),(1011,3318109),(1012,4685968447310448222249),(1013,1121496923536261172),(1014,968389382498730167),(1015,3837377668281373466665),(1016,959377234770149510),(1017,1026930674324283433),(1018,18135842856281024290144260),(1019,61026586763311),(1020,571990141984759834),(1022,604183654732187160241427783732),(1025,1135023662652203037),(1027,9076766462650938220722),(1028,563017027993190445),(1031,846777894210412596),(1032,32946549349750620708782124),(1033,8523251547150365376551),(1034,1139523418821107852),(1038,270245117720600596),(1051,70126220757660545743331415),(1054,9002839868169843277876),(1056,626473226745166372072062419076),(1060,9371981942711529709673),(1061,1040457422635442382),(1063,139100905914420),(1065,1022421581367271574),(1066,1026930677478531177),(1067,1819489987679600669),(1068,3837377671029682503685),(1069,3025504733163744821267),(1071,314474552489441285133971152949),(1072,1026935627428962436),(1073,9076626847213594787892),(1074,549493036447866899),(1075,9039760381214232797353),(1076,855785096552194183),(1077,38387896237737305700835372),(1078,32989308690452),(1081,1013427027905683604),(1083,30225285519868054475153412),(1084,8449437545956878884916),(1087,3837138962656239099909),(1089,118208037281844),(1090,968391031027638324),(1091,614092011044941602134019964980),(1092,564565040962561218605871243316),(1093,959370085461631123),(1095,292763115857379348),(1097,9298194951023394496617),(1098,118210453495860),(1099,7859141735599918260276),(1101,959372835784204340),(1103,1031442526463623316),(1108,70126220505421030774784055),(1109,1013430327178821792),(1110,959370087072161844),(1111,1148552610657673382),(1114,4058752127208975163439),(1120,463922444504809545),(1122,117107988676660),(1123,69827377741886),(1124,116558702551137),(1125,1121500773101920308),(1126,463922444504735766),(1127,1071984270166614182),(1128,8560329682332012560534),(1129,15101321420),(1131,7969952817074612117638),(1132,1148536114828992564),(1133,34088551882774),(1134,828762946816958503),(1135,968391031363182644),(1136,495453140528439366),(1137,119305065365576),(1138,37479061866046405432614940),(1139,38388006958739093681815596),(1141,1148519072331514006),(1142,3837377677628094578708),(1143,1148519072331612310),(1144,101709120978984),(1145,1040449725718405270),(1146,119685870012375052243550249),(1147,3837359656632313847816),(1148,8449437548707335872564),(1149,8449437545957482864692),(1151,572024229194113079),(1152,968391031362986036),(1153,21103604058728380426377553337377046572),(1154,1139506373773656209),(1155,1031424931324395572),(1156,972894631259349140),(1157,30240126828564),(1158,9408965499556988379308),(1159,252558206272996199300352745478),(1160,9002857885865813893172),(1161,9335183032362355581100),(1162,8449437548706731819060),(1163,9076626847213796114495),(1164,1098997070764351636),(1165,3837251565841264443409),(1166,1139529467276443796),(1167,105015844151461),(1168,1031444175731146949),(1169,139096341798996),(1170,16912228437),(1171,1148515222295814196),(1172,69825498669118),(1173,7859258841836291145780),(1174,77075441188032522786840628),(1175,3837359656632179826705),(1177,9076653868810956357684),(1178,7416460413525734768776),(1179,292763116192899092),(1180,76473819184913245789143092),(1181,32989040254996),(1182,32989040255012),(1183,10470006881),(1184,109960826789897),(1185,2039934),(1186,136901613240372),(1187,571992890495352870),(1190,74357940935341591244529842),(1191,106115287662644),(1192,8560262144832491298952),(1193,463926290647785513),(1194,16711385185),(1195,572010484829143110),(1196,743151116342337574),(1197,136904097587413),(1198,8191178622027387027601),(1199,4095636601008770613294),(1200,8523251547150365147188),(1201,81922609283100),(1203,1148513574035103796),(1204,1031427681043161140),(1205,1139511871331786804),(1206,572010484829167686),(1207,139095066730549),(1208,604183654732187160241427742772),(1209,9335097462319832735908),(1211,463926291520200745),(1213,959382182840803380),(1214,75566866777478066511241399),(1215,9002984002601855721524),(1216,3837377660034230853670),(1217,9002853371271070253108),(1218,571992890495377446),(1219,69822679752751),(1220,3726625148993387438100),(1221,292764215503224854),(1222,140204578291884),(1223,1108005919353659542),(1224,106115691421853),(1225,3726571094801937383432),(1226,2576106207235092483328596299292701),(1230,74355948497810652302508182),(1235,51682885427219),(1236,4538191810746502094868),(1237,9261094287949012394078),(1239,125355600846953),(1242,1139538264443338916),(1244,71333560125763489279221905),(1247,125352446599209),(1248,69825297104947),(1251,30240126844950),(1254,8560320698775009263749),(1257,572010484829044787),(1258,9076653869361651695667),(1261,75566940623001156706558099),(1262,117110270566547),(1263,702614872546328636),(1264,1013428127618637984),(1265,136903425753172),(1266,986391683225854100),(1268,9076811516241478590614),(1269,65289853040595266313822249),(1270,563017030878896181),(1271,9002984003701568995476),(1272,75566940623001156840734867),(1273,9371972920119112179817),(1274,1121523864994226360),(1276,4058752127208035762198),(1277,936844940499099784),(1279,972895730301067411),(1280,968374535333134468),(1281,38387490413869084560539692),(1282,3837386689776091471910),(1283,8560302678878136598664),(1288,8781474434586324025489),(1290,12819292332),(1292,73752333976057706160218148),(1295,3800484189480675614761),(1296,463918595878494230),(1297,9076843046387410083975),(1298,3837197513300155637798),(1300,2072640),(1302,4058752127208035786790),(1304,62871559003799854209187985),(1308,1130522268155822230),(1313,6936718953624775065733),(1314,544992186539229222),(1315,463926292795432998),(1316,8523409190730717003911),(1317,6494006103054195196039),(1318,116558702747783),(1321,562985690569449504),(1322,69827377872958),(1323,63777626210742464689619076),(1324,4949435350481835827335046489514054),(1325,4361173682034490242070852326752391),(1326,9261305965378909757502),(1329,3136320334185749331972),(1330,9076766473646993301527),(1332,31131795439656287464644612),(1333,752158315597078564),(1334,140203236565127),(1336,139102919516317),(1340,2072696),(1343,562979093835259945),(1344,1130507972356915350),(1345,1026918033095172228),(1349,122609976590540),(1350,391843407506776071),(1351,62871559003799854209179781),(1352,454899300049502253),(1353,486445391383175204),(1354,534854480019712092008292262036),(1356,1139528917520556180),(1359,1040453574210543748),(1360,118209782145156),(1361,69827176046639),(1362,122106193677446371126640672),(1364,4575283472122610548780),(1365,558506283218092081),(1367,16712015944),(1368,1837537373954097228),(1369,1040453574143418569),(1370,2109620688057955812204622354128902),(1372,9076798001594171465878),(1373,3837386676580274069545),(1376,139103724937380),(1377,8781713155605359304880),(1378,4685936901221664596009),(1379,4612176966317611827237),(1380,468430992672219143),(1381,1144000075715584085),(1382,455617249159622868925638058020),(1383,3837386691975651647561),(1384,3837386691975785865248),(1385,486445941273698372),(1386,57181383270436),(1387,968378385771675814),(1388,21104009726730516808828613063193690170),(1390,69825297129531),(1391,8456732736),(1393,76473118420325222116303036),(1394,544992186538844167),(1395,1098996520874180756),(1397,572024229395554336),(1398,572025876515348512),(1400,108312969494662),(1401,31434395847454166983286789),(1402,1148555359436914878),(1404,10847144930335655264275),(1405,572024229395554366),(1406,69826370822199),(1408,127008023109777),(1409,454896551404675113),(1410,4021840617514677665836),(1412,9334908288592877338781),(1414,1819489987478298665),(1415,571992890025566240),(1416,1044962122311065775),(1418,4648863265240792809516),(1419,292764215503224849),(1420,562985691509088288),(1422,314465183056012789434441646124),(1423,9335151509360161947805),(1424,468430992873914404),(1427,14631444681),(1428,1035953266741813289),(1429,572025878461554743),(1431,4949442797771027061301771655233544),(1432,3800452665382795665449),(1433,1824027674583752780),(1434,14942434723934132338750),(1435,1783495277937418316),(1437,436900846203641888),(1438,136903627808916),(1439,1148536114828992690),(1441,981902929958609095),(1444,9076770979996205965513),(1447,69827377872990),(1449,7564011834922329342097),(1450,936844940499099788),(1453,6493974569610130817159),(1455,3837359659931050475552),(1457,7674750846158937096327),(1458,4612154448320548937801),(1460,3837386693624919089225),(1461,3837386691974577856580),(1463,463906499438460975),(1464,3837386691972967055367),(1466,314473646016437503046470606892),(1468,9408902454662783434928),(1469,292766964148076561),(1470,562985691240636452),(1472,4021840609816753848364),(1473,463922444773285961),(1477,7010591510958125006983),(1478,6510256192),(1480,62870636653085369849487496),(1486,6457112614906776092808),(1487,100615448576132),(1488,12282159236),(1489,7969961830873688367239),(1490,14905541203348301398060),(1493,4575283472122610548773),(1494,6107619398),(1495,3837377684775725768740),(1499,1581182),(1501,4685909879623900274705),(1502,1139544861982875836),(1503,972894630990553221),(1505,8191178622027588354190),(1509,1040432681274671254),(1510,382841706145816605),(1513,1139548160517644476),(1514,571992890830938160),(1515,38387896273771601955930159),(1516,571992890830938144),(1517,436884902143926289),(1518,9076798002144061571207),(1519,999917878962151559),(1520,1121518367436087431),(1521,9076838537839242788999),(1522,28715308972093318854197292),(1523,4686035998007800373303),(1524,1139528917520589001),(1525,74357129229057803783684231),(1526,562980193548083220),(1528,8191286718314249896071),(1532,1015872),(1533,1787975784867209222),(1535,571992890495352854),(1536,436900846203306001),(1537,562985691106394148),(1538,7563957791726800871560),(1539,14647178705423942434820),(1540,436884902144081949),(1543,1581152),(1544,7932955736241568268438),(1546,8523224525002509721750),(1547,1013428677374115935),(1550,19647295310230786880356356),(1552,1148536114761842854),(1553,10256777048639016419346),(1555,562985691710398496),(1558,2089249138005804045390101610545156),(1561,8523251547150365376678),(1562,8191322743263783526545),(1563,224307687710798),(1564,1148545463832068262),(1565,38386715538020300621275180),(1568,1842018980395655174),(1570,30829600855720029130375172),(1572,16617114660564635238629881849370001412),(1573,9076820505846466666662),(1574,117107988004892),(1576,4464575966839121977352),(1577,7932928714643804070023),(1579,828762948495523990),(1587,572025879535558743),(1588,8449613206687674122437),(1589,855785096552431751),(1595,85768417058849),(1596,4686035980413466574877),(1598,10469777493),(1599,1139534415213011092),(1600,1031443076219551765),(1601,544994935452770340),(1602,454893802491289620),(1603,224306882322510),(1604,3837314625581896466439),(1606,33539064520742),(1607,4685909879624235933725),(1608,923334141616988300),(1609,855785096552456327),(1610,999917328870719671),(1612,126455112474729),(1614,1139548161054728380),(1615,4685936918815998287894),(1616,38387896246746154290192452),(1619,38386900045993434027507756),(1620,53332622811168),(1624,117108525670534),(1627,2039932),(1628,136903760986196),(1630,7563957791725995540620),(1631,27203967239142594794635270),(1632,247606143699950350403966746630),(1633,1031442526463230085),(1635,269898132273188613892830773280),(1636,3837359664329499680836),(1638,572013781216305199),(1639,9335151509362309693628),(1640,454892702778335252),(1643,3542180232303420735516),(1646,572004986935435337),(1655,572025878663061566),(1657,1139548160517775548),(1660,463904850171043881),(1662,4095636594410358423596),(1668,140203101831270),(1669,572008833883758630),(1672,38387232159450402621153321),(1675,1842007985816510510),(1676,4685936917166730846270),(1678,4611978781543580901381),(1679,38387232159441056772317225),(1685,1004372540053184550),(1687,69827377856572),(1691,454896551270432809),(1692,463922444504735795),(1695,722988418740655753939327975428),(1697,572024229798355023),(1699,572013783632502857),(1701,19647184611749197334495236),(1705,68726724976693),(1709,30829748429675369062522886),(1710,1819524072808636460),(1711,4685972948712528855103),(1714,982955826473883111824445194263),(1715,15053115172981817532478),(1717,554003234286264358),(1720,468430991934283783),(1721,468430992672546863),(1722,2398355985748178935849),(1723,954875284611965065),(1724,74357129229057799958372487),(1727,31435023117832311015792677),(1734,1581180),(1736,572025877991931983),(1740,2072672),(1741,563017030409134125),(1754,572024230267854903),(1759,3726535066004918345748),(1760,2089084),(1763,454899300049461268),(1767,1843326),(1768,1032288),(1773,1843324),(1774,68726725025851),(1776,12952805461),(1778,74356059178275094828253334),(1780,468400752277233669),(1781,1148544912062988454),(1784,292763115857453076)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2744487 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e1c1f688670fa9 0xb942388ba101ce 0x11de07486b088e3 0x624007893913e1) (w 0x25a43d185fd0b22 0x314c60a86a7109e 0x127636088630512 0x792257cc531401)) (q (w 0x2741c88cdd076a 0x2b5450c85a9018a 0x1f0419380070dd2 0x14840b9881b046a) (w 0x1ab414483210572 0x12ac4bd8822813b 0xc6c2a5895714b2 0x21ac00784350682))) (q (q (w 0x357465380c70fce 0x131c313835d06c2 0x2774370809d1a5e 0x1ab42dc8289023a) (w 0x20ac6cd8007104a 0x27641086cb0062 0x143443988ab087d 0x12f405e8822897b)) (q (w 0x10f440b84a902da 0x31c22c881b118a 0x20a43e58ca709da 0x15241ae83611aba) (w 0x34bc26385410a6a 0xa2404e8819066a 0x366c00388250b72 0x208436580311056)))) (q (q (q (w 0x26429087dc813b 0xcd40ab88190dc2 0x20a42a8839f0642 0x13a439b8aa3024e) (w 0x2094356809d06ce 0xc43658821000e 0x178c05f89ae8133 0x31204cc0310132)) (q (w 0x27619382510722 0xed40d382350f81 0x111c04e81e503be 0x14840b9881b1642) (w 0xcd440c86e10572 0x1ab426482890642 0x1b8424784bc817b 0x20a440c850d094a))) (q (q (w 0x2d3c5ba88e70a6a 0xe640ab8361194e 0x1b2c41081270742 0x27740b38a30817f) (w 0x14340b68c16818b 0x150429a882916ea 0x1b2c25380c51032 0x14d4576879c818b)) (q (w 0x324a0b6c6cb02b2 0x277444b800f070a 0xb94293816d1032 0x31440b825d1036) (w 0x49c31380bf049e 0x162c22a80bd1a5e 0x1014017882b053a 0x20c436582891042))))) (q (q (q (q (w 0x156466b402f905a 0x108c6cd864316ea 0xdbc20840bd8d96 0x9744a081e50826) (w 0x2f441589071036 0xf6c0b78d2f175a 0x20b441185eb1042 0x178205fc8170132)) (q (w 0x14840b9881b013a 0xa2405f83210572 0x17ac41083db02de 0x27604c882d1046) (w 0x10fc22c8bad0f95 0xccc4f28b53060a 0xf6c0b78321064e 0x20842f581670dc2))) (q (q (w 0x12642cd80a8817f 0x4c421f81150122 0x3160b389e516a6 0x12a43208c671051) (w 0x1f544fd82691422 0x77c02b81a1018a 0xd84186821503ca 0x49c0b386e10732)) (q (w 0xb045ba40c58d96 0x206c06282570263 0x2eb405e882b120e 0x27405f8d2f024e) (w 0x1324365811d0dc2 0x17ac1ed816f0d5a 0x208c4108099105a 0x104c0ec825e813b)))) (q (q (q (w 0x30dc3eb8a450f36 0x83c5ba855f0582 0x10ca05ec3db0bd6 0x2fe3e787d70f76) (w 0xd04321855f08d9 0xe646cd8d5c818b 0x27c0ac80bd017e 0x2eb42a080c50f96)) (q (w 0x206419a8d2f024e 0x17ac1ed816f013a 0x2084264802f1046 0x20c404c882d0d96) (w 0x26629c8828805f 0x20c40178825012e 0xbe271824b1066 0x17ac04ec0451045))) (q (q (w 0x5b641680bd853a 0xb943738527095d 0x5b401889af03b3 0xa240ec416d8512) (w 0x25c40e388c483b3 0x176a0e3c0310512 0x29743768c9d0cce 0x72c1a383fd06ba)) (q (w 0x1a9c14488c50556 0x213c31b8bd283cb 0xd7452e8763142a 0x72c085834707fa) (w 0xe9457341cb8512 0x14bc29f8173083a 0x81c40c82b90412 0x4643b189dd109e)))))) (q (q (q (q (q (w 0x208c26d85031052 0x794007810311e6 0x1a9c3718289038e 0x5b4018882b0976) (w 0x2b9a08cc1cb03b2 0x213c15c81c795e2 0x231400581090ec6 0x1a9c14481cb0232)) (q (w 0x20ac0118ae68017 0x20b40ca80c3001e 0x8e35388c50572 0x206408cc8570785) (w 0x71c05689dd0e66 0x8ac12b805d00be 0x6840e781df03c2 0x2c0118a1515ae))) (q (q (w 0xfbc411881b02e6 0x20cc0b687171052 0x148401788271042 0x1a9c14488c50572) (w 0x2ccc59d84368047 0x1e443c9852f0a7e 0xe6c1d0836104ae 0x65640c882118ee)) (q (w 0x141441187411036 0x8ac63f88291232 0x8c1908355109e 0x209c35386e3118a) (w 0x652011c833005e 0xc841aa884f0456 0x7141c28c10832b 0x16ac31141c78216)))) (q (q (q (w 0x128c31a866d15ce 0x93c4a0865d087e 0x77c0f085770ae6 0x2b5c02881a10a02) (w 0x206c08584bb0d82 0x350a0e5c1c702e6 0x16942248aa90d92 0x16442c58a930d36)) (q (w 0x24a410480c31056 0x5cc0e5835d142a 0x141441181950572 0x12ec37182890d86) (w 0x20cc005882d02da 0xb9440d8c7f1052 0x42c35386c10e72 0x136c01788270046))) (q (q (w 0xbc41384bb0d4e 0x14bc29f8902832b 0x31dc1cd8331064a 0x15441ae87171052) (w 0x2e8c5ee83d300a2 0x12ec36082891042 0x72e370881902da 0x1bb450186c90df1)) (q (w 0xe6c1578637064a 0x796297835d142a 0x1f1c14385510bf1 0x24cc028881b0a02) (w 0x14fc0e3884f03ca 0x208c4148c770a5e 0x20640e585050a06 0x8c08581950dc2))))) (q (q (q (q (w 0x2084419800b105a 0x12ec35386c10512 0xc22005c02f104e 0x150c2988829012e) (w 0x1d22011c35d0a72 0x150c58241959bba 0x190c32281950a36 0x65640486fb0df2)) (q (w 0x20a205ec5b90179 0xbc47388270d8a 0xcd419783271032 0xba0e5c6ef1042) (w 0x494014825f1b7e 0x16043cd8cd702b2 0xe642258c37160a 0x146c0e5839b1a5e))) (q (q (w 0x295432288090c86 0xdec410835d118e 0x8c41286cb0dde 0x221c4ac881a8397) (w 0x1b84551823703b2 0x1ab440c8cfd104e 0xcd41938333005e 0x131c23383c90642)) (q (w 0x208436188c714aa 0x76641686cb0dde 0x5b6017816d104d 0x79641585f11045) (w 0x72c0ec83c902d9 0x20841ae8023104a 0x206a011c6ef06f6 0xe24419416d92d2)))) (q (q (q (w 0x4c01e40238046 0xb8201ec415081a 0xd941e441cb81fe 0xdac06c8ba483b3) (w 0x23244018846842b 0x228404d88a68497 0x8d45518b0e8137 0x14b43e58437013e)) (q (w 0x27e365815f0a7a 0xac20fbc1f71035 0x1a5c15a425f8aea 0x9cc40d42698d02) (w 0x6460c8881a84e7 0x20ea155c28d056d 0x2e444b3417d82fa 0x2962182c9fb124e))) (q (q (w 0x1a186c55f0682 0x187440d43258bda 0xcce2ac8b308663 0x206a0f9c1f31035) (w 0x5ec2994347926a 0xd8412b879286df 0x1f1c68b839b0742 0xed62338cfc8723)) (q (w 0xef41fec01b0b29 0x2e72211c8db083b 0x3c4b3807d004a 0x258c07f87eb107a) (w 0xb9c465873f05b2 0xe2435d82890d42 0x209435687fc888f 0x6e412080070142))))))) (q (q (q (q (q (q (w 0x1f44b3829d011e 0x258c00782bb11f6 0xb64413810501fe 0x1aec14488d911de) (w 0x286223882f0712 0x554100808d039d 0x11261c48579186a 0x3ac04782411979)) (q (w 0x11244138007104a 0x25424b843f0102 0xe2435d828905c2 0x1532170c82f1932) (w 0x4dc1e380710552 0x1f426e843f0a2a 0x1c4128121036e 0x3fc4138963001e))) (q (q (w 0x32641708109020a 0x111c41780a105ca 0x5740af881718ee 0x2efa038c1570afa) (w 0x1c43a240a18a1a 0x50c0778af480e3 0x1c40b882500fa 0x258c41489af02be)) (q (w 0x13b44178827001e 0xa241c480c701fe 0x42403880310066 0x20a2077c11d0e1e) (w 0x1c3c077814398ee 0xaa6387814281df 0x258c0af892d102d 0x1d8c0ab811d1052)))) (q (q (q (w 0xaa43878389018e 0x1c603880ef0512 0x3be35086b50e71 0x209c038838f005d) (w 0x209a170c6c10553 0x514096402f805e 0x782096c07d101e 0x247c1108a5b1282)) (q (w 0x1e8c40d885502e6 0x1a0c52b800f0a12 0x23e437f8c9509f2 0x28541bf87d50576) (w 0x118416f88630342 0xaa4084856f1106 0x5160ab828905c2 0x296a110c15f1051))) (q (q (w 0x1fc144800f04e2 0x220c16f8a150576 0x205c0ab86c10212 0xe3c01781450442) (w 0x2a0c3d8414580e2 0x23e403f81111496 0x285407389630faa 0x1cfc07782dd10c6)) (q (w 0x55c144882f0d6a 0x88440b8145023a 0x945ce82d88223 0xadc03e8a150faa) (w 0x1a8435a883d056a 0xa244178963001e 0x44408280ff023a 0x5140ab8221102e))))) (q (q (q (q (w 0x23c03e8318804b 0x39c09641119742 0x9408887d51742 0x974535411182ae) (w 0x20ac40d82d90bd2 0x21e41f68a1502e6 0x258c007883d0fd6 0x1ad4416810501fe)) (q (w 0x20bc40b80330d42 0x4440a2811d0512 0x20ac2f481de8223 0x206c47c817304ba) (w 0x1f540df8a150f62 0xb7443189630342 0x1ad439f80ef105a 0xa2441788170066))) (q (q (w 0x3be0888145023a 0x21a446980810145 0x2343b88a1512ba 0x20421f40a38952) (w 0x1a2c0e7856916aa 0xb5c2b884710d0e 0x28c25482df12c2 0xaec065800e825b)) (q (w 0x4b41c28a150faa 0x9408880ef0146 0x1a9c41e402582ae 0x8c3f08831149a) (w 0x1c41c78289005e 0x28e0128a150286 0x28c065c71d105d 0x20ba051c0250286)))) (q (q (q (w 0xb7c39f86c1005e 0x1c41c781050146 0x26bc47688228147 0x5cc0cb85091056) (w 0x1e8c0e780cd153e 0x213c24e80650bfa 0x285401188310d4e 0x118443182df104a)) (q (w 0x1b04084856f0fc2 0x1c41c78289005e 0x19605180250286 0x194417871d0285) (w 0x1c5c0a14025804a 0x28e2a3883080cb 0x20643f0882500ca 0xe3c0a1882f005e))) (q (q (w 0x19601282e700e2 0x144c041c083026d 0x9244b1800f0faa 0x4742b781550096) (w 0x4241448c111106 0x1fc4b1813681df 0x55461a804b06a2 0x4241448c11023a)) (q (w 0x11dc0e3800e8223 0x2040c186ad01d6 0x4442b98577087e 0x3bc1108829102e) (w 0x220c0ab82890046 0x94173882f005e 0x3ae032838f00e2 0x81c0288a390c79)))))) (q (q (q (q (q (w 0xa6408a814b0a2e 0x2040078133038e 0xa242bb843f0472 0x1a9c44181090d82) (w 0x8a2077ca7106aa 0xab431b811184e2 0x1fc1008355120a 0x88440b80ef186a)) (q (w 0x2c032802f02ae 0xe3c03880eb1062 0x1c5c01282e7105e 0x2d8a005c0eb1062) (w 0xf54186402580fe 0x2bac2968b1c805f 0x1c624485e680cb 0x46a03fc61f1035))) (q (q (w 0x15dc5ef40eb8dbe 0x46e110881681df 0x25fa096c0e909b9 0x1ab40b241338d5a) (w 0x52e32288b4828b 0x8b20b2c53106f1 0x17943bd42218462 0x8b635b85d48453)) (q (w 0x1e6214cc5390919 0x1b2c09342a98d16 0x5263538148824f 0x312156c1671259) (w 0x17ac1cb40c587c2 0xc362f8844485c3 0x27aa18cc4350885 0x9ac40d421d843a)))) (q (q (q (w 0x9be137881a84d7 0x206a0c5c18b1035 0x98c40d41898312 0xdfe30b881a84c7) (w 0x206a1cbc6211035 0x180440d43c78c26 0xf8630c881a87ab 0x206a1f6c6071035)) (q (w 0xba440d42ed85da 0xbbe177881a85d3 0x206a13ac2751035 0x99440d426784ce) (w 0x1d603a881a84cb 0x206a037c06f1035 0x1b440d406980d2 0x63e0c7881a80db))) (q (q (w 0x206a172c2e51035 0x6ec40d41b98372 0x6f60de881a8377 0x206a0e1c1c31035) (w 0x63440d41c18382 0x64e0c9881a831b 0x206a039c0731035 0x7a440d41e783ce)) (q (w 0x6fe0df881a83d3 0x206a179c2f31035 0x7d440d41ef83de 0x7c60f8881a83eb) (w 0x73a0e6c1d30399 0x74c0ce41cf83a6 0x66e0e9819a833b 0xbf20cfc1d3033d))))) (q (q (q (q (w 0x74c03c42fd83a6 0xbfe0e982fe80f3 0x2b620e9c1d305f5 0x2b7437e866f0a6e) (w 0xbee1b283ab11fe 0xfae19b83eb1a5d 0x16d42d782230335 0x88e0e085dc8337)) (q (w 0x3c2221c64517ad 0x91c0e644459666 0x111e02e8d4a848f 0x16ca111c6bf0445) (w 0xba416b40b18162 0xd0a224c37b0382 0xdec16b83a30372 0x3222236c2e90212))) (q (q (w 0x11c614f8ab50cf2 0xae2244caa30da9 0x39c09f448d8d5a 0x22a09fc6930cfe) (w 0x5041c1814706a2 0xcc416408b81ce 0x51e13781f68283 0x12761378267040d)) (q (w 0x17d44c984471301 0x1dcc0018184888f 0xcac39a873101f6 0xa8415187690646) (w 0xb1c17a82c90362 0x1b8412f41b184f6 0xa8e491883084bf 0x1f8c150801b0309)))) (q (q (q (w 0x1dd43c4832904fa 0x6fc08582d6895f 0x25cc0c68b1e897b 0xbaa262c6a30c72) (w 0xf1426c42eb8be6 0xfd40e185da878b 0xfd60c989cc8387 0x27ba268c3d50b1e)) (q (w 0x1340aa44d38796 0x5cc279819089af 0x13b669587de89bb 0xe5e17683970d8d) (w 0x7460fb81d103e5 0x2b3227cc1b9040d 0x1426104817504ae 0x37a28dc1911229))) (q (q (w 0xd94263451f90ca 0x7041f681f48a43 0x14a62f989808a4f 0x7e00f801d1215) (w 0xeda299c32910d9 0x1a45ad42bf857e 0xb6412181ee876f 0xb0e1b382c28a8b)) (q (w 0x1a7c35a8511072d 0x2d3c6b98be4872f 0x162c50186f911c2 0x5fc2d1454b8d96) (w 0x2dac5d5454d8c52 0x158e2c585e71642 0x15a603f864d0385 0x3422b8c921113d)))))))) (q (q (q (q (q (q (q (w 0xa9a068c3ed037a 0x6442d942a78c5e 0x161e4908631078e 0xa5e41682971045) (w 0x16560c686330ea5 0x18ec2d0c18d0b61 0x6243d145a38d46 0x16a60c782b68b4b)) (q (w 0x16ae2a783d302dd 0xb940df810b08c1 0xb941a985a48217 0x2dac03843538d4e) (w 0x6c42c583ab01b6 0x1c617a827b16de 0xf606984cf0079 0x6c60c287770ffd))) (q (q (w 0x25623d8095087d 0x1d6a23dc00b103d 0xd7c31585bb16d2 0x309c372853d0a5a) (w 0x2df400d827b16de 0x94a1afc5eb07fe 0x8d41d0839b0272 0x1e1209cc4370f96)) (q (w 0x1ebc41245a5960a 0x6c424d45ad9052 0x126e048843e8363 0x27822d6c70f0b59) (w 0x3e458a45af894a 0x51a07cc5330542 0x28c40c41478312 0x14cc19b88768147)))) (q (q (q (w 0x30822dac93b1216 0xaca2e4c1c1119e 0x1cc00742b38516 0x1a3c38145d580da) (w 0x7d22ebc6b701a2 0x99e1f68267037a 0xa2417281c10349 0x108c291874a834b)) (q (w 0x14291c01b01be 0x1e0457c872c8bb7 0xfb432685c88bbb 0x23c132824c8b93) (w 0x93632c81bd0716 0x35fa1c5c249039d 0x207a2f0c29f099e 0x1a6411645e78212))) (q (q (w 0x2cfc084869311d6 0x39c52182b8845b 0x1aac1a8815a8beb 0xd46145894c82b7) (w 0xd540cb863b1371 0xa0c258867a832f 0xe2e025838a8963 0x35922fcc87f03c5)) (q (w 0x2bc16542c5858a 0x150c5c042cb8506 0x29b412345fd8dd6 0x9ec53f42478b1a) (w 0x11c60bd84708bff 0x105c3e585571801 0xd8c129878d058a 0xc745ed853d064e))))) (q (q (q (q (w 0x94e0af8a5304ba 0x2faa162c42316f9 0xb141ff4363820e 0x105e3df8432858b) (w 0x3a211c60d10ad 0x1a4037812f0226 0x4be13a8c050102 0x41c0808021001d)) (q (w 0x10fc04a84990122 0x48413a835d025e 0x5740a1811b058a 0xffc1af80cd02ae) (w 0x207c411882d1062 0x2562d687070992 0x19c4568852d0271 0x10fc2c3882b0b16))) (q (q (w 0x2012097c5ad0242 0x162c1148d3f0eea 0x330c442882b074a 0x442d686e10dde) (w 0x14041e983f9001e 0x220c2d684bb0d72 0x331c375413988b2 0x1b2424683210a5a)) (q (w 0x63c04587050d26 0x41c4c58b19001e 0x1164329813901e6 0x20643708883025e) (w 0x20c435c853d0a82 0xeda045c5ad0e0e 0x11dc21f800f0102 0x11f41fc800e825f)))) (q (q (q (w 0x194c24c8091036e 0x54c0908275025e 0x22c0ab81430236 0x1ab440f882d0816) (w 0x208441485ad012a 0x2560b3812e8117 0x2ae037807d0155 0x1b6c1c186630e09)) (q (w 0x10bc0e88b270316 0xbe423583c100e6 0x2ae45ee84f70202 0x1b0c045807f0a0a) (w 0x1c442d684bb0d72 0x15042ed83fe825f 0x207c09cc82116fa 0x1c442dc84c91b82))) (q (q (w 0xd6410382090b5a 0x4bc2eb864d0d72 0x24ac27b412f9052 0x12ec35c850517ba) (w 0x4bc2d6808b0317 0x3444c6408b8e22 0x7463268af5035e 0x2bd432b8135087d)) (q (w 0x3c246813f0d2e 0x206444181210faa 0x12ec5f188c50a82 0x62441885ad0d72) (w 0x193435c8359040e 0x4bc04583ed0bae 0xa72045c8290e0e 0x4be20585ad008a)))))) (q (q (q (q (q (w 0x6bc54083f51541 0x81432a81b9121a 0x3a4661413f878e 0x1c042c485c6835f) (w 0x81c382828f0c82 0x1ae41c0813f131a 0x4fe2d686a90976 0x8160fd8b051aa5)) (q (w 0xf1c09f86330b41 0x16242c588b30d52 0xe2438388b90f72 0x12ec0848c9507a6) (w 0x1ee4416413f8b5a 0x354c00d81b10b2e 0x2c543f185330d9a 0xe841cd822f0dca))) (q (q (w 0xe2415e86ef065e 0x5541e981db02ae 0x16b425d8c95009a 0x22c09f81090712) (w 0x172404585ad0f42 0x4be097813f8116 0x2acc0e0858d03c9 0x16b4045813f025e)) (q (w 0x1ab44628738825f 0x3c07685a8827f 0xb94085813f0206 0x22c09786ad0512) (w 0x22e38786b90b5a 0x3422097c6a909a5 0x20ac16581a10356 0xffc2a08b030a46)))) (q (q (q (w 0x16b4264832f16fa 0x22c40f81db0bfe 0x59c26b413f9b82 0x206440b8109192a) (w 0x20841978541063a 0x22c6e084bb0046 0x8b20d8c5ad027e 0x4fc17f81b10712)) (q (w 0x325209fc6c30116 0x1c4409f41b18cca 0x2084175882a827f 0x141402288310e22) (w 0x16b4383808b027e 0xe945af413f9052 0x161429688850aca 0x14f42d686ef09c6))) (q (q (w 0x1ab40db84768453 0x41c6bc422d82ce 0x59c182822d001e 0x1ae423f8487102e) (w 0x3012117c8830976 0xd8c280843f0092 0x249c116800f020e 0x8bc11481570236)) (q (w 0x150440c88830242 0x16b425d86b91042 0x22c2fb8dc1027e 0x4fc0c588230e22) (w 0x1c24024c8290b5a 0xffc640882a827f 0x22c25d882105d6 0x1c4c2d680490a06))))) (q (q (q (q (w 0x22e024813f103e 0x15b446286ad09b5 0x12404584bb0a06 0x1242d687e10b5a) (w 0x178c185840a8093 0x1262bc80488117 0x30e209fc3ed16f1 0x235c1fd418b8382)) (q (w 0x109c02780730842 0x12ec1f888f30856 0x2282027c3bb0a0a 0x88468b40739596) (w 0x223c6ae839b073e 0x8b62e084b08453 0x1222117c0491065 0xe7c12a87b70ce6))) (q (q (w 0xc8c3b483ad0756 0x223c3a383e91aba 0x14ac21b803d0452 0x8b40da42298a6e) (w 0x323457e8c23077a 0xcf461d81fd0da2 0x9ec485893b0422 0x138c2bf8228836b)) (q (w 0x1f143bb8b330ab6 0x6d20fec537166e 0x14ac21b803d0a72 0x11b440f857f0a6e) (w 0x7f4410827302d2 0x2ccc3ab87810f52 0x474271855b166e 0x2c720dac22f0a6e)))) (q (q (q (w 0x1cea0fec7cb154a 0x19cc33b80f107be 0x3104267820b053e 0x7f4195888f0742) (w 0x12043e5880b086e 0x7f629b852b0b0a 0x8a648588e51275 0x120414c81fd17f1)) (q (w 0x8bc0da8585090e 0x1cb405787b6836b 0x2a624d80a8845b 0x2a20dac1b51049) (w 0x208a054c167180a 0x6d64128c7d036a 0x2a414cc499087d 0x24ea162c275180a))) (q (q (w 0xbd403887f7121e 0x26141b2803f0dfa 0x2b7413d8bff09e6 0x3c1e989fe807f) (w 0x15c034806f0826 0x160401f881f058a 0x46c27181570b06 0x15f429c883114e2)) (q (w 0x8bc2be86c30a2e 0x1fdc37e403f836a 0x424239407186d6 0x2e32131c26b04c6) (w 0x8a201fc823007e 0x160429c875900e2 0xfe01f882480e3 0x9ae37b89a90df9))))))) (q (q (q (q (q (q (w 0xfc63b8a290145 0x10fa01fc825036a 0x14e44c78831098a 0x424292858f1622) (w 0x207c20581e50d82 0x178c2be86c30a2e 0x34458f40a3807e 0x6d6351862f0b46)) (q (w 0x22fa051c0a318f9 0x14e435e858f036a 0x178c02481c913e6 0x2ef44da41b5807e) (w 0x43444986a30c5e 0x1604135410d8bc6 0x356c4c38237073e 0xc84191810d0b72))) (q (q (w 0x13cc49d81730422 0x14e44c283bd05ea 0xfc27181b506ca 0x4366f088210146) (w 0x19c42384dd1581 0x5f65e6853902fa 0x20e2033c53b00cd 0x2b0438c817300f6)) (q (w 0x5f403381e51062 0x434271822f127e 0xfe412803f0146 0x10fa033c03d1be1) (w 0x5342bb81291922 0xd5c1c2808f186a 0x29c40b381090692 0x1dc42bb8bc280f7)))) (q (q (q (w 0x59c08484990122 0x73c0298c94811f 0xb6c16e8551070a 0x1b0434886931356) (w 0x16041c88c8680a7 0x19c64340a38ab6 0x14dc29586431406 0x19cc2f08d6a80cf)) (q (w 0x1bf437b826b0726 0x7f456e858300ce 0x3f405d40678146 0x8dc339831f197e) (w 0x3c418383e90eb6 0x1f0c0878df104d6 0x1d7401e880b161a 0x321c3e5879f0ece))) (q (q (w 0x160c56e85370a56 0x216a05dc0a303fa 0x1d9439680fd021e 0xeb4265805d0e6a) (w 0x103420987910f1a 0x37c413584630c8e 0xe4c5fd88f481fb 0x359c1ec867306ce)) (q (w 0x133c01e840d1942 0x2b742c180bb01fa 0x14ac29b80a303fa 0xf5c33787b2807b) (w 0x78205dcd430c86 0x1fba07ec05d035a 0xeac4c4841f0432 0x2fe2086c52b0a72))))) (q (q (q (q (w 0x2fe2087c53900ce 0x47429c810f007a 0x208c271803f045e 0x160c22f403d98fa) (w 0x1bf40eb81fd12be 0x261405184f300ce 0x138c11786dd06ca 0x14dc295803d007e)) (q (w 0xef4531808680cf 0x1b441b48aeb19f2 0x1b4c13d822900e2 0x1b7429b852b0a72) (w 0xe340d485bc80e3 0x14ac61d8c8702ea 0x2fec3b640878a6e 0x2d7c20a816100ba))) (q (q (w 0x133c49780870902 0x43403880d305ea 0x19c56f80718da6 0xf401f84e30a72) (w 0xef460e4067823a 0x21e36e83651aea 0x210a033c0671045 0xbec0b988451582)) (q (w 0xd9405184f319f2 0x1c429d852b09c6 0x1cc12588c90a76 0xfc01e804909c6) (w 0x2f3419d407180ce 0x19c038883b062a 0x2e0201ec03d04f6 0x3282033ca7f1a6e)))) (q (q (q (w 0x5e458287bf0772 0x115c3f18d371002 0x7ec13e8d530652 0x1c6296853d0d96) (w 0xb5c104828f09f1 0x59c162407385b6 0x43e3498684821b 0x4a631c8bbd0525)) (q (w 0x277413a808f0129 0x5361188cfc812b 0x704111869715ad 0x5f61ea85b082f3) (w 0x33417683ff10e9 0xcc459e89f50e16 0x6a629c882f104a 0x154417688ff103d))) (q (q (w 0x1b2c198895b13ea 0xd740398d5c836b 0x6a40da882480e7 0x26720d4c539105e) (w 0x6a441841b5942a 0x17a44f541a994f2 0x75e2bb8c688393 0xe9441689771056)) (q (w 0x2094019895b089a 0x6a60d48539105e 0x7863178259199d 0x20ba0fdc60515c5) (w 0x32dc41741fd8282 0x30d20d4c1a90433 0x59c26085730362 0x1c740d488288363)))))) (q (q (q (q (q (w 0x168c0dc81b48353 0x20ba0dac85305ae 0x1a400741a98352 0x8c61b283088453) (w 0x1f920d4c1a906e1 0xcdc40e423784ca 0x6a60d4882e8497 0x44c445899102a1)) (q (w 0x3a080c1690202 0x5a4236411389a2 0x99635e8be284b3 0x9ae2b3856b0b39) (w 0x962147c7a51049 0x98e17486c104c6 0xa4e19483370f19 0x2563528a710129))) (q (q (w 0x27741f98bbf001d 0x3042162c5050976 0x13464a86990716 0x270217dc155009b) (w 0x2f62184c279122e 0x6d218ac15d065a 0xbea18fc109142a 0x8840f142fb8212)) (q (w 0x3bc0074221834e 0xcee27d800e8663 0x7dc2d984511aed 0x8041378633031a) (w 0xcf61b8882e84df 0x25721a4c64506d9 0x6c62b981b104e2 0x5f2138c67f09c1)))) (q (q (q (w 0x88a0bec58f0d52 0xba40e083ed1896 0xd0c1d1435f8d7e 0x70441b434382d2) (w 0x144347859e86cf 0x23421b5c5d9119e 0x277400743818382 0x106425040a18142)) (q (w 0x37ac45785d90d2a 0x1fc35d864d0382 0xe362f78a048717 0x24f211bc237040d) (w 0x56463c439187fa 0x20cc63c881e82b3 0xeb6249843e8727 0x209a1dbc06f0451))) (q (q (w 0x20cc40f81a90d1a 0x1ca1dcc1fd067a 0x3cc68c8d430b9e 0x15641ed8d4709e2) (w 0x1ad417688330d96 0x7f441782190772 0x1ce0d48827067a 0x7f60d48c9f104d)) (q (w 0xe32176cd1d0e55 0x255c25a82ed035a 0x209c1ed85d30ab2 0x20c44e981fd0352) (w 0xcc41683db14f2 0x209c19e8073105e 0x15fc24140738352 0x1ce0398832835b))))) (q (q (q (q (w 0x1cc0fec70b105d 0x154c2ab843080e7 0x6a4204882685db 0x208c022882a871b) (w 0x208c1cb881e8773 0xcf45958832872f 0x20bc1cb838d0432 0x20bc385882500e6)) (q (w 0x20b40e483b8867b 0x20bc1b8832f0066 0xcf403988e30432 0x1ce41780c1104a) (w 0x1cc0e4c09906f1 0x20bc38e81a9104e 0x6a60b78b3280e7 0x325210cc1090891))) (q (q (w 0x209219ec10906ee 0x295201ec073007a 0xdde1b688c7076a 0x280c3ad83e314a9) (w 0x3146a3816f0f5a 0x1cc29983db0bd6 0x196c2738410871b 0x400f80150cf6)) (q (w 0x242c13d85b50fa2 0xed649d82930f02 0xe1c21f81351501 0x8040848a7106ae) (w 0x81c075884a826b 0x11d438d40eb81a2 0x155410143bb889e 0x14f457580f10c92)))) (q (q (q (w 0x10d418343d58d96 0x3c2183c7cd0972 0x40400743d78682 0x163c2ca80ea8203) (w 0x34ba075c6bd0a4a 0x4021ecc3370c52 0x6bc0cd81d704ca 0x12ec2c785fb0d52)) (q (w 0x2a8c1a781e28203 0xdac0c5419b8d96 0x78e25b854a8317 0x1f2a1b5c56f05f5) (w 0x14fc2978b331676 0xc6c1d4844487e7 0x121c36588f7082a 0x166465083e88753))) (q (q (w 0x196c39680b90cf6 0x58424383a900b6 0x203441583d510b2 0x3ac3c087c50ede) (w 0x84c14987910f26 0x2fe429986cb17da 0x20cc485893b04f6 0x86440f80730092)) (q (w 0x303c41688271042 0xfc60743e99042 0x208420283e907eb 0x196a1f4c073104e) (w 0x614001800101f6 0xa4c3ab87770f02 0x24ec41886cb0426 0x20b448581731582))))))))) (q (q (q (q (q (q (q (q (w 0x1cc41380491066 0x17c4149c81f04f6 0x1cc20283e903ca 0x20b441388210432) (w 0x24ec108890a87d3 0x5cc560883087f3 0x207c1fc83e887f7 0x209c41688210432)) (q (w 0xe7c38b811a87d3 0x356c0f7898704ea 0xef419181a102e6 0x261448582f91062) (w 0xaf40ec83651276 0xe3c41683ed0d86 0xfe603980491066 0x3a1f9c15d07e5))) (q (q (w 0xe1c074868f0616 0x3a610089dd026a 0xfcc3398aa30f21 0x206463b893705e2) (w 0x4241c0863701d2 0x1244198405007a 0xfb40e083f700e6 0x3a610d87171052)) (q (w 0xa84100c27915ad 0xc2e039832f0046 0x70418580e91061 0x3a641683f9103e) (w 0x81c00784c312f9 0x1a8c2d181931226 0x22c18588311582 0x17c41f682930382)))) (q (q (q (w 0x3a40f2858f01a2 0x1af4039840507d2 0x20aa045c82d104e 0x371c15287ad07f6) (w 0x20b41f4808b0656 0x1cc41380491066 0x37c6ad82ca8117 0x5841d4801300b6)) (q (w 0x1d443b7880d07aa 0xc3a02dc7910f26 0x2bf43ac83290a7a 0x3ac415805b06d2) (w 0x84c13d808b0a82 0x1244198d8d0d96 0x208410c881f00e6 0x303c264882d104e))) (q (q (w 0x208420283f51042 0xc1a02dc073104e 0x7fc3e8867b0166 0x165410383010f1a) (w 0x12bc40283f50992 0x9ec04584050426 0x163c0688219103e 0x1c6441886cb0d7a)) (q (w 0x209c0248833105a 0x16c0f285f100e6 0x16e410840500e6 0x12441980d91b19) (w 0x16c0398219103e 0x16e413882d1042 0x44190884115cd 0x75409d821701d6))))) (q (q (q (q (w 0x1418a83bd0342 0xfb42028365130a 0x20a435284c9105a 0x209c63f80491066) (w 0x1cc02d808b019a 0xcb41f983c2800b 0x18dc09a881901a3 0x70408483f70702)) (q (w 0x31fc4148005103e 0x124419882d07da 0x16c04580cd104e 0xd9417a400580e6) (w 0xfe01f8d9881d3 0x1cc4138405000a 0x133405984b8800b 0xa7c3208ac7169e))) (q (q (w 0x2e0456b8279119e 0x207c22581ff0382 0x27b4093835d06c2 0x1b2c19783c903b2) (w 0x20b41f680051062 0x209c02488330116 0x2f52002c07300b6 0xe02045c32b047a)) (q (w 0x22c40f83ed0212 0x20cc41680050412 0x1cc02d88270092 0x157c2ac8284800b) (w 0xec09e83bd061a 0x6043c683190bba 0x242c299893b076a 0xee03986cb0426)))) (q (q (q (w 0x33f40ea801f1991 0x319c4d387590086 0x9ec00385590a82 0x303c03986cb0426) (w 0x144b788310076 0xd7c3b088ce8077 0x7041bd85271866 0x9cc1f6881f11e2)) (q (w 0xf5c207405b9042 0x19ec32d84e709ca 0x1f44000801f002a 0x242c299878d1892) (w 0x1dfc57c880504f6 0x4d63658213095e 0xd0400f8013081d 0x3c43c680f50636))) (q (q (w 0x1b2c109875900ee 0x3c42ac8c0e81e3 0x84c2578805026a 0xfb4365803b0be2) (w 0x16c410896f1062 0x14202882d09c6 0x76c41980d900e6 0x138c416840500b6)) (q (w 0xee002896f1062 0x2e0465385f10875 0x3fc089405b8d96 0xf641c0882b020a) (w 0x25c412805b0412 0x112c0e088371052 0x34bc093881f06c2 0x20b41f681d90792)))))) (q (q (q (q (q (w 0xec4b78831065e 0x1d12078c073000a 0xe3c4b788310272 0x16b426480050076) (w 0x62a07ac0f11066 0x1adc1f681c10046 0xeec0e841138c9a 0x5fc104882b0706)) (q (w 0x44c40f8b7d01ea 0xec07888330d6e 0x14271896f1062 0x162028073105a) (w 0x271c2e284850fa5 0xee07d8411082a 0xc000801f002a 0x1cca00ac0730bd6))) (q (q (w 0x2dc45b2867b03c6 0x1d5400a85b50b16 0x242c29987890f22 0x17ac3658ccd04f6) (w 0x4c01d401580e6 0x1cc2f58003003e 0x170c0d48b4e8027 0xb2c059867b0b82)) (q (w 0x1cc2f5827b0d96 0x37c0008012803f 0x7fc3c8874f003e 0xb22000c541199a) (w 0x9ec1b487e3083a 0x1e243aa80008027 0x150426480150026 0x20cc6668405007a)))) (q (q (q (w 0x142f588270092 0x2fe44108c0f00e6 0x150412c88188027 0x303c40f882104e6) (w 0x209c5fc80131042 0x199c33581ee8027 0x5cc33d86c90dda 0x8b448583210b16)) (q (w 0xc05780b90fea 0x1e343aa87771846 0x119413d8b6f0f12 0xe3c36182bd05f2) (w 0x26140d08365077a 0x12441980050d4a 0xe0098073104e 0xc19183910435))) (q (q (w 0xd941de8465062a 0x4c41380491066 0x1c5c41484c900e6 0x1cc4138405007e) (w 0x156c2d5833c8007 0x205c2e885510aaa 0x20a40688819012a 0x12441984050d86)) (q (w 0x20c403980050bd6 0xfc41887170992 0x10144188003103e 0xe0398013104e) (w 0x24f41de80e907f9 0xd94232850b07fe 0x16045764015865e 0x350c2968b1d0eb6))))) (q (q (q (q (w 0x1f84414401f8d96 0x2ebc567829a8077 0x2dd4160858b0756 0x7c01d88250a62) (w 0x27b42258015103e 0x4c00182c30d96 0x12441980050bd6 0x3792001c073104e)) (q (w 0x4e36081030522 0x2c205cc58b0a99 0xf1c0c981f7004e 0x4c00780b91056) (w 0x207c478837b097a 0x9cc5fc833701b2 0x20cc00285eb1042 0x82403988270092))) (q (q (w 0x301c2e540138006 0x2b5c6a181a10f9e 0xa7c13c86730cee 0x14bc06780d50416) (w 0x57444782f10a7e 0x285403985eb0656 0x46c5bd40278412 0x9c40c8095102e)) (q (w 0x207c19587171052 0x4c00280030116 0x209c03980491066 0x1cc4138405007e) (w 0x15cc490802c804f 0xa5428985b30aee 0xb6c40c81b903ce 0x4240ab812315ae)))) (q (q (q (w 0x20ac13c83a1078e 0x8c312820f019a 0x34bc3d683d908f2 0x1b0401388310d96) (w 0xe3c195808b103e 0x20cc00182090026 0x1cc20288270092 0x31417082028007)) (q (w 0x17ac6a383db02de 0x1174607401380e6 0x4c013c81f11e2 0x17ac00180070546) (w 0x2edc4108073000a 0x36401340139042 0x1c15180131042 0xc03980050bd6))) (q (q (w 0x11a2009c821176e 0x309c1cc813b0e5a 0x6c61682bf0e86 0x35c45b783ff16fa) (w 0x1cc2f5800704f6 0x4943c14027865e 0xe343e5801f1aba 0x3140b78d470586)) (q (w 0x1cc2f5800707b6 0x5bc0d6402d865e 0x17ac00383db119a 0x6b469c403f80e6) (w 0x1c1ed82a10117 0x330204ac0730bd6 0x17ac00383db0116 0xfc04a80af00e6))))))) (q (q (q (q (q (q (w 0xaa401c8b2e8117 0x143c21f86530116 0xf6c04a80cd078a 0xfc35480730bd6) (w 0x207c01188251056 0x14540168833004e 0x138c20286c30afa 0xa8c009832f0a7a)) (q (w 0x142f58003000e 0x4ac150402780e6 0x19e425a8ae51806 0x9c17688c1119a) (w 0xb419785410a7a 0x17ac00382a30026 0x1d14002800300e6 0x1c151802d1066))) (q (q (w 0x1cc00285eb0006 0x1d7c4ab40278026 0x160c209402d8d96 0x20cc090810d00ae) (w 0x15f449f811b005a 0x9c372882507b6 0x142f580070546 0xe603980130006)) (q (w 0x351c1c681230f05 0x1cc2f58007018a 0xe44148dcf065e 0xa8c00980270dca) (w 0x142f58003000e 0x2b04415400380e6 0xc49e8b0302e6 0x87c36b878e800b)))) (q (q (q (w 0x163c2fd8ac105a2 0x68422340138c6e 0x9f413f801d05ba 0x34dc3f782a504f2) (w 0x2f2c009882b02f6 0x205c40f8b010212 0xbfc35e831d000a 0x101401e86c3071e)) (q (w 0x1603980030bee 0x81a009c5250e5d 0x20436c811116aa 0x67c31a84a317a6) (w 0x2c0423b8167087e 0x20ac0bd891b102e 0xcb440c8a710026 0xf435280050642))) (q (q (w 0x1cc00185f7080a 0x2fe438b8829000b 0x40401e40279062 0x9c2a08819080a) (w 0x1cc00185f7105a 0x1d2c0cd87308073 0x740ea80df00ba 0xa7c15287ef04fe)) (q (w 0x1cc2fb817b0fc6 0x58403083a8803b 0x1e443b5880507aa 0x1f8c2a086dd0f12) (w 0xfe03985f702f6 0x1cc551834f0a51 0xfc1bb80578d96 0xe4415817b0fc6))))) (q (q (q (q (w 0xc02488331042 0xe6039882d004e 0x741b0853d1701 0xcbc26389ed024e) (w 0xf42a084c90072 0x1b2c00185f7080a 0x124419882d004e 0x19a00ecc0f00e6)) (q (w 0x207c225810913aa 0x27b4093835d06c2 0xbfc19784c70a32 0xc361801d1042) (w 0x20b401386cb0d7a 0x7603980491066 0x109400783851715 0x1bb2013c9dd035e))) (q (q (w 0x2a4c40b862500f6 0x9c415817b1236 0x1a9440c810900a6 0x16e4202803d01a2) (w 0x17dc00e8ac5103e 0xc03980491066 0x363441082ff1b32 0x1cc00186c31062)) (q (w 0x25046284027904e 0xc841d1824f04ee 0x1cd40b480011276 0x74c1ae8369042a) (w 0x101436182bd19f2 0x9c2a08819003a 0x209c02488330006 0x17dc038400180e6)))) (q (q (q (w 0xd24463403980e6 0x5a417d8551169e 0xdec2dc80491066 0x401c8821103e) (w 0xc20285411032 0x1244198027003a 0x303c4108073104e 0x303a000c8210992)) (q (w 0x10144108001007a 0x209c03980030bee 0x287c29881308003 0x112c00f803b104a) (w 0xb0c00a89ed103e 0x1b2c00e80030002 0x209c0248833004e 0x14514400180e6))) (q (q (w 0x20c441387171052 0xd740d08200800b 0x207c1cc81df053e 0x20cc56282570656) (w 0x1cc2fb88270092 0x2fe4001800102ea 0x2b5a002c005105a 0x207c13c81a10046)) (q (w 0x142ff8a7f05a6 0x209c02488330002 0x603980030bee 0x13ac3b5806102c1) (w 0xe42dd8cfd0f12 0x13a42a0855918ce 0x303c03985f7000e 0x1cc2fb80070546)))))) (q (q (q (q (q (w 0x1641080030002 0x9fc02e805f1889 0x7e41f585ff05a6 0x20cc365800508f2) (w 0x1c15188210e22 0x1cc00185f70002 0xd84225805a800b 0x762638d2f024e)) (q (w 0x15842cd80790151 0x15ec214809106b2 0x113c536858f0bf6 0x205c17581671056) (w 0x24fc18e85150242 0x138c20286c30afa 0xa8c002832f104a 0x1cc00185f7000e))) (q (q (w 0x20b432686b70002 0x9e440940278e8a 0x11e41ae881f05a6 0x1b2c2638519003a) (w 0xcbc17f80271066 0x1b0c4168005071e 0x17dc00080070546 0x1e42002c0730006)) (q (w 0x17dc00384e90072 0x8843ad402780e6 0x5bc05f820500c2 0x152a01cc0730bee) (w 0x9c01c817b0fc6 0x351c062816f0f96 0xf6c03985f7000e 0x10cc5d687aa804f)))) (q (q (q (w 0x1f041ed8073000e 0x116c20b40398f26 0x2eb422b8b051002 0x17dc0038d5302de) (w 0x2fa01dc3db00e6 0x2e41f5802d00c2 0x351c062816f004e 0xf6c03985f7000e)) (q (w 0x9441f18398804f 0xec0b78038805b 0xe61ed80730bee 0x291c69b83af14d1) (w 0x288201cc03912ee 0x19e413f8de90e56 0x17fc53f825701fa 0xb401c81750496))) (q (q (w 0x20cc3888821065e 0xa8c00283db004e 0xc2fb8001000e 0x1d4086400180e6) (w 0x1d6c5998c008007 0xcc421f40058ed2 0x2fa42828bbf0a3a 0x13c21f402794e2)) (q (w 0xb655985770ae6 0xe62b48cb10715 0xeb201dca1515ad 0x14940f0403d893e) (w 0xd8c007403f8d46 0x12ec4908cc303ae 0x10fc5a187ec809f 0x14e4da826d0d2a))))) (q (q (q (q (w 0x7d202dc5ad0135 0x27741a185d50372 0x1bda02ec2e906f6 0x17e32281a71ad6) (w 0x228202ec27300b9 0x14f455840618b5a 0x155c22d858480cf 0x9c418984fc80e3)) (q (w 0x5ac2868873091e 0x2ca4064886e8117 0x1f8c1b640958be6 0x15440bd8057118e) (w 0x4241628ab91086 0x189c59a409b8d82 0x8743f1836d0f22 0x26c437817b00ae))) (q (q (w 0x1cc04a85050d96 0x2a4c4948810812b 0xddc1b68d4312ee 0x5ec02b83d90fc6) (w 0x112c23840578d96 0xcbc03985f306de 0x5ec56a84708137 0xa3a054c0730be6)) (q (w 0x360008823001a 0x34057c16b0b5d 0x7a006c0011046 0x162c05c853d0886) (w 0x114016882d053a 0x1fc29c88250772 0x20cc36580011046 0x3441480730092)))) (q (q (q (w 0x19ec059813a8163 0xa742c5893b16e2 0xee4022802d105a 0x207c13d8539104a) (w 0x1fc49f811d04c6 0x20cc36580011046 0x3441480730092 0x19a058c0b11042)) (q (w 0xa740a587931a86 0x98c016881f105a 0x12441986cb00fe 0xca419b8073104e) (w 0xcbc41083391032 0x441180450772 0x20a405881831052 0x207a016c827001a))) (q (q (w 0x12441983ef17b2 0x2c603980011046 0x50c058853b1049 0x5e2058c8291032) (w 0x2b4464340b387e2 0x1e4c415829d0b16 0x80414f40b9905a 0x14c0da818503ce)) (q (w 0x1dcc05980b90b26 0x1b041ae83610e62 0x96c12a839b0bce 0x1bc45ec83a1103e) (w 0x209400188170236 0x20cc058802714e2 0x208c03f80730092 0x376c41488310002)))))))) (q (q (q (q (q (w 0x20c45148827005a 0xcb451440b1805a 0xb441880b11032 0x1a3c3408c9c8167) (w 0xfc40e082230c12 0x1e4c64340b980fe 0xa742c5867115a2 0x20b403988251056)) (q (w 0x79c0878ad6817f 0x14c0c68a15063e 0x1b0405c80bf0c5e 0x9c538807f103e) (w 0x1205cc0011046 0xd941cf853704aa 0xc8c08d852b0172 0x209405883210656))) (q (q (w 0x20cc5388003102e 0x20c405980270092 0x376c41480011046 0x28a40398827005a) (w 0x10fa002c02d1062 0x72a013c6a30252 0x29243f8402d8522 0x143403f85d5140e)) (q (w 0x704011802c8163 0x254421f402d8d7e 0x205c45580750916 0x1fc1c9815902ae) (w 0x207c28684a50dde 0x138c00b80b1005a 0x1cf441880011046 0x22a03ac073000a)))) (q (q (q (w 0x208403a881901c6 0x1cc00b80b10e42 0x208c414800509c6 0x5a444540758002) (w 0x3c412813b0642 0x1ccc18d801112da 0x1d6410a882119fa 0x2f9c4d380d90086)) (q (w 0x70c1b3881f04f6 0x13a463386fb0c82 0x1d42ac85411032 0x4411807f0d96) (w 0x1439e88310b72 0x20c401c893e8023 0x1cf42d6870f1052 0xe600280011046))) (q (q (w 0x9ec4108a910271 0x20a401c881f0e22 0x16b426483b90e1e 0x1cf441880111066) (w 0x4600080050b72 0x152c299812315d9 0x3341f340398a6a 0x2064050808b006e)) (q (w 0x49c4f686270072 0x5c3908821065e 0x1534000882309c6 0x25c15186cb0b16) (w 0x142c09d403980e6 0x2dc43908821065e 0x219401c881f04f6 0x162c04b82a30d96))))) (q (q (q (q (w 0x20a400b80bd0772 0x1cc000882309c6 0x20b400288291b9e 0x17441040398022) (w 0x13a429e8819003e 0xa8c2c584550a82 0x1fc26483b9017a 0x4441680011046)) (q (w 0x7e01c800500e6 0xde400384ad03b9 0x207c259885e8087 0x7c36580c50b16) (w 0x10c41282a30772 0x4441680010ab2 0x7e03980050072 0x1b343a6801b0a3d))) (q (q (w 0x3e458a87cf0fc6 0xe6c296839d0a7a 0x484001811b00e2 0x162c2a6857d1046) (w 0x20b405e80010772 0x1504197893f0022 0x16b426482a31042 0x1401c801f1066)) (q (w 0x20cc15e871100e6 0x17540f9401b803e 0x3dc0b980ad0342 0xbe41978b7d0276) (w 0x208c03f86c31042 0xa8c2a080010772 0x6c40f8d710992 0x16b405e80050072)))) (w 0x20b4039801f1066 0x7c41987110022 0xb 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,598069),(1,981895230222639144),(2,434216),(3,66527433515093),(5,100609676443681),(6,123709487554613),(9,9335092958719668576469),(10,4686035991959009943605),(11,1013427578131259513),(12,77078282337941882249027756),(14,2576175541247353059896899095986220),(16,7674638256168252850309),(17,105015642398841),(18,62871558990289055327068295),(19,76473118411319671793459388),(20,38388006922706447633989661),(21,139102516093015),(22,8523220001608115888168),(23,4949435350482684517183371896021065),(24,127008962437172),(25,2040039),(26,59243416400315122732539956),(29,968374537145385126),(30,119860794826897),(31,9335092958719467135164),(32,172883549220833401560516293576421726847017),(34,15369674953),(36,17114521721),(38,4665503919204469264050269549879337),(39,609135718375328839939080224914),(40,9076694405056833142919),(41,626467786025530756279821590692),(42,1121523865061089332),(43,314474552637028734227267887145),(44,589330793846625478553500041268),(45,139102583947390),(47,4685941425714630090793),(48,14228111444),(49,257522661221307970811783872528),(50,21104030036372685446239567487525290016),(51,224308761469006),(52,79723788034088),(54,110510113611816),(55,79723788017704),(57,983093),(59,70126220505419381507285014),(60,900795251014271017),(61,9335020879133048807569),(63,15638011944),(65,6936754982421794029701),(66,8228171198163775103124),(67,38385793097221177853755396),(68,108313439338637),(69,1013427027636887700),(71,968387731620339857),(74,20828795952028184672599424830419257442952884330524),(75,123703179010133),(76,15033409621),(77,309515538408402148892384600105),(78,15369674824),(79,4686035998007196393489),(81,38386973869003474156822569),(83,7674638256168252833927),(84,30528587057080167267999785),(85,62568405139633267327148072),(87,123709488177309),(88,8523409189081449644072),(90,9335092933426806947985),(93,38387859348754407243718697),(96,2039904),(97,9335083923479846879284),(98,572025879065714767),(99,1040435979809603719),(101,1843320),(107,1139527816062410804),(109,55531041890309),(110,1135012671898640540),(112,86321663205428),(114,117107988783156),(115,86321663090740),(117,1040457422434115624),(118,117107988668468),(119,118761685901447),(133,968374534258720808),(134,981871040161447976),(140,122106193690957169941643293),(141,123154966519841),(144,140202431127709),(147,572025876515356719),(150,8043753310768690602117),(151,8449581681490282053765),(153,972894631594532916),(159,9408902454111483854888),(160,2039910),(161,123155771826209),(162,972894629849505844),(163,8560118007649551155240),(164,5132058767558347808823805551616052),(166,4095636594410358448172),(169,77077212075463598836686900),(173,8449410521610939695156),(177,1139536058171293783),(178,6107619413),(182,1031427681042202664),(183,57179772624966),(190,8707903660213207859240),(193,14228103265),(195,628940642424331268322118254734),(196,95118829191208),(199,90718635196456),(200,125905154768936),(202,314474553411819026714123051070),(203,76473007492139706985095220),(204,125905155432500),(206,1026915284114505769),(210,1148544910853832744),(214,2109618216107587199033608430493766),(215,1031442526463303813),(216,569518614692899599637344862353),(217,18112841068213528822640050016734216198),(219,77076658673141387415822388),(220,100617059360808),(221,96218475716648),(222,127005338427432),(223,100616522227752),(224,127005875298344),(227,968374537145409671),(228,15033098325),(230,819750800901324841),(231,1035923583015108649),(232,77078097838970447452274728),(235,1031446924644491461),(237,2089024),(242,125357748330601),(243,101716034101288),(244,91820295004200),(245,609138438975003871658649239729),(246,123617277034373528068292625),(247,8560118009300832780328),(248,8560081975006121230376),(249,8560118003803140194344),(251,8560118009300698333224),(253,9335092951022617305276),(254,2089080),(274,127008962355252),(275,138554371768461),(276,657605269384101928),(279,14429438073),(280,314474552452529780388885176375),(282,1842040971433844782),(283,56221397012697277078241320),(284,6936696433976565342260),(287,117662039375993),(289,12819341489),(290,2576173048440578835925082298351638),(291,9408879935012694573097),(294,1148544910317723688),(297,309516445471715248288376889361),(303,7859182271294428389428),(304,9076838533990616522902),(306,1040453574143393927),(307,1040432680737505320),(308,1022420481855356980),(309,1031448024693006549),(311,5152306513027436895630176055304232),(313,12953460776),(314,11879456808),(323,292758717542432797),(324,12282388532),(325,12550823988),(326,12013690932),(327,14228357245),(331,69520613820923800820572201),(332,119860794851473),(334,126459139006569),(337,68177841807444),(339,76473339781261803480842292),(341,9002839860471584153652),(342,9408623190248629870644),(343,35738289020960),(344,846777896022474804),(345,9002857887516893413428),(346,9002857885867223187508),(347,9002839868169239298100),(348,9002857882567748780084),(349,828757449729155124),(354,968391031363395741),(359,110510717673609),(362,38387195238944507204976679),(363,855785096552431766),(367,9076653869361651695668),(368,2576175541247685173355517024067628),(369,106115153993780),(370,101717106917416),(371,136901614297140),(373,534854476883409767271974215721),(374,311992023466450110261653766217),(375,106115287646248),(377,136901613223976),(379,9334881264242776244252),(381,569519521387264314459261501481),(382,1116998273120780329),(383,1116998273119723561),(386,77076695566629534834950196),(388,74355727132360023063904307),(395,8486529200182671515712),(397,69827377619015),(398,436884902009708561),(402,544992185599828009),(409,38387195238940657974698025),(413,9076798002144060948612),(414,74961665957369358910537911),(415,37478951172067865758367772),(418,103916399468596),(419,7416460413525533196328),(421,106115557081140),(422,1126006022265348148),(424,74357940935341591244529716),(425,1139511322648936488),(426,139100905775156),(429,77078282130749906077515828),(437,569520428081629025431142531113),(440,2039872),(441,1112492474402766900),(442,954848891298914388),(444,8322211925),(446,12953575596),(447,136904835899432),(449,17114325164),(458,252568181091784311385539313736),(459,1121513410035892264),(467,12483657775),(473,76473560948477622452265028),(475,80274080735272),(476,14295007304),(482,1031443076219510932),(483,15638241320),(486,9002984002597694783620),(492,572025878931218477),(494,1139528367697559616),(496,128108474212392),(497,468430990793498671),(502,15638257704),(503,1139528917520556215),(505,14942434710188626288669),(512,1035942826683719814),(513,1000293937535716012892723871773),(515,14363033724),(517,126457259958377),(525,609138438975003871660595593416),(529,1000286987614219289175777484829),(534,7084121750183130882103),(536,311992023466418580665611681865),(539,224306412503116),(540,16913170529),(542,562985690300915729),(551,9408879935014238273736),(554,4686036001857030864941),(560,7932928714642998607924),(571,73752408055824055629127813),(573,35737752207393),(582,7859159749997756579892),(584,1044961020786090036),(587,9408771827179080302737),(590,12483698728),(611,4686036000755103023164),(620,118761551593620),(623,614092012225650341183842001044),(628,572025878663061551),(630,35893516918730857462395918892006711334),(631,67625804152854),(639,67294743462145358904603691075447914528),(644,455617248347758942659417579561),(647,1098998720098902164),(653,8449437548705657290792),(656,4686036000755103006775),(658,127008962699471),(674,4990047223805073543605530114949160),(677,2576175536109455283082613892792364),(679,4575197900431155626012),(689,2515276313514544994416929563811908),(692,1148544912062472232),(696,8449590688689537269908),(698,106115556941876),(710,140203236565158),(714,1040457422299570216),(719,631424986976031819071848169606),(722,309515236287600690278607208492),(723,28412966872730374338822148),(726,2089172),(731,7637857366808617689224),(742,3837386676580475330592),(744,436900845800923153),(746,110510717607976),(751,118761551192116),(762,73751411773992799587835956),(764,468400752277372933),(766,309521885748574968614087933996),(769,8191327264457543008388),(772,1071983719337238694),(773,101709120962600),(778,1121522215726686392),(799,334868425006228203623285606944654391697481),(824,3837386693622905561120),(851,16980549684),(853,16443547700),(854,16443416628),(866,1013428127953821748),(871,139104865656919),(880,117108525670452),(889,1112516666678870180),(890,436896997912944672),(909,140203236565190),(915,83019436843078),(916,216055242866692),(920,213858904293420),(924,74357940746170611323273268),(927,1121500773102043188),(930,2089056),(940,69825297080375),(941,3320765255823988736044),(942,3350807),(956,1843264),(961,314474552452529779289507725340),(968,222105241501740),(969,224854020571180),(970,8449568153646620778548),(975,216060075294796),(979,9408695262138332397718),(986,8560320691626237272116),(995,571992889958408224),(997,222657145061452),(1002,103915527053364),(1004,21103746030642636462387523621575049257),(1005,31435871762645741338091575),(1007,4503229787092090940668270696914985),(1008,123709488275639),(1012,4685968447310448222249),(1014,968389382498730167),(1017,1026930674324283433),(1020,571990141984759834),(1027,9076766462650938220722),(1028,563017027993190445),(1034,1139523418821107852),(1054,9002839868169843277876),(1060,9371981942711529709673),(1061,1040457422635442382),(1063,139100905914420),(1067,1819489987679600669),(1072,1026935627428962436),(1073,9076626847213594787892),(1076,855785096552194183),(1089,118208037281844),(1090,968391031027638324),(1092,564565040962561218605871243316),(1098,118210453495860),(1099,7859141735599918260276),(1101,959372835784204340),(1108,70126220505421030774784055),(1110,959370087072161844),(1122,117107988676660),(1123,69827377741886),(1126,463922444504735766),(1134,828762946816958503),(1135,968391031363182644),(1137,119305065365576),(1139,38388006958739093681815596),(1148,8449437548707335872564),(1149,8449437545957482864692),(1152,968391031362986036),(1156,972894631259349140),(1157,30240126828564),(1160,9002857885865813893172),(1166,1139529467276443796),(1170,16912228437),(1171,1148515222295814196),(1172,69825498669118),(1173,7859258841836291145780),(1175,3837359656632179826705),(1182,32989040255012),(1183,10470006881),(1185,2039934),(1186,136901613240372),(1187,571992890495352870),(1191,106115287662644),(1193,463926290647785513),(1194,16711385185),(1196,743151116342337574),(1198,8191178622027387027601),(1199,4095636601008770613294),(1200,8523251547150365147188),(1201,81922609283100),(1205,1139511871331786804),(1211,463926291520200745),(1217,9002853371271070253108),(1219,69822679752751),(1226,2576106207235092483328596299292701),(1242,1139538264443338916),(1247,125352446599209),(1261,75566940623001156706558099),(1262,117110270566547),(1263,702614872546328636),(1265,136903425753172),(1266,986391683225854100),(1268,9076811516241478590614),(1274,1121523864994226360),(1276,4058752127208035762198),(1290,12819292332),(1296,463918595878494230),(1297,9076843046387410083975),(1298,3837197513300155637798),(1300,2072640),(1302,4058752127208035786790),(1318,116558702747783),(1321,562985690569449504),(1322,69827377872958),(1330,9076766473646993301527),(1333,752158315597078564),(1334,140203236565127),(1336,139102919516317),(1340,2072696),(1349,122609976590540),(1350,391843407506776071),(1351,62871559003799854209179781),(1354,534854480019712092008292262036),(1356,1139528917520556180),(1360,118209782145156),(1364,4575283472122610548780),(1365,558506283218092081),(1367,16712015944),(1373,3837386676580274069545),(1376,139103724937380),(1377,8781713155605359304880),(1378,4685936901221664596009),(1380,468430992672219143),(1384,3837386691975785865248),(1385,486445941273698372),(1387,968378385771675814),(1390,69825297129531),(1395,1098996520874180756),(1398,572025876515348512),(1401,31434395847454166983286789),(1405,572024229395554366),(1406,69826370822199),(1408,127008023109777),(1412,9334908288592877338781),(1414,1819489987478298665),(1418,4648863265240792809516),(1419,292764215503224849),(1420,562985691509088288),(1422,314465183056012789434441646124),(1423,9335151509360161947805),(1424,468430992873914404),(1427,14631444681),(1429,572025878461554743),(1432,3800452665382795665449),(1433,1824027674583752780),(1444,9076770979996205965513),(1447,69827377872990),(1455,3837359659931050475552),(1457,7674750846158937096327),(1458,4612154448320548937801),(1473,463922444773285961),(1487,100615448576132),(1488,12282159236),(1499,1581182),(1501,4685909879623900274705),(1509,1040432681274671254),(1513,1139548160517644476),(1517,436884902143926289),(1520,1121518367436087431),(1523,4686035998007800373303),(1524,1139528917520589001),(1528,8191286718314249896071),(1538,7563957791726800871560),(1540,436884902144081949),(1543,1581152),(1544,7932955736241568268438),(1561,8523251547150365376678),(1574,117107988004892),(1579,828762948495523990),(1587,572025879535558743),(1589,855785096552431751),(1595,85768417058849),(1598,10469777493),(1601,544994935452770340),(1602,454893802491289620),(1606,33539064520742),(1607,4685909879624235933725),(1610,999917328870719671),(1619,38386900045993434027507756),(1620,53332622811168),(1627,2039932),(1628,136903760986196),(1640,454892702778335252),(1655,572025878663061566),(1657,1139548160517775548),(1662,4095636594410358423596),(1669,572008833883758630),(1672,38387232159450402621153321),(1679,38387232159441056772317225),(1687,69827377856572),(1699,572013783632502857),(1710,1819524072808636460),(1711,4685972948712528855103),(1722,2398355985748178935849),(1734,1581180),(1736,572025877991931983),(1740,2072672),(1741,563017030409134125),(1754,572024230267854903),(1760,2089084),(1767,1843326),(1768,1032288),(1773,1843324),(1774,68726725025851),(1776,12952805461),(1781,1148544912062988454)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2744487 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x376a008c3790545 0x1de2006c829001a 0x4400283b905d6 0x3400b850d104e) (w 0x20a4000882300e6 0x14141758094801b 0x342a080011046 0x20cc002882b07b2)) (q (w 0x60c15e80730092 0x2d2421f4017801a 0x141425d890913ca 0x208435e81690872) (w 0x5441680cd0642 0x207c4a9890b127a 0x1b8c2a08819002e 0x5ec00680011046))) (q (q (w 0x12441980051056 0x208a00ac073104e 0x247200bc00107de 0x5c40f890b019a) (w 0x441185050976 0x2d200bc00502f6 0xc741528817019a 0xc2200dc00d000a)) (q (w 0x140068cd10146 0x1404042843e803f 0x2f2c1ab81fb0fda 0xe653886c107e2) (w 0x2ccc56e805f0e61 0xec431687fb1002 0xe441689771906 0x424284801f019a)))) (q (q (q (w 0x1b0438c882105fe 0x5ec00088230d86 0x206402488330be6 0x20c400b88250a76) (w 0x7e0398005001a 0x242c06980871451 0x209406d801f103e 0x5ec00a8831002e)) (q (w 0x12441980051056 0x60a00ac073104e 0x44118015008a 0xc8400d4017801a) (w 0x29c40298173007e 0x114412853b1032 0x44118611001a 0x1ec04780268037))) (q (q (w 0x77a00fca710c22 0x205c12e8bdb11ba 0x6c41685ed003e 0x2064538805302e6) (w 0x208417f853b0212 0x209430886c30e32 0x44118015008a 0x1cc4138005001a)) (q (w 0xfa00dc0171062 0x2b146ba882d0642 0x14000882306ca 0x28a403980491066) (w 0x5c418801b103e 0x15a00ac827002a 0x342f980070136 0x540088001000a))))) (q (q (q (q (w 0x208415e8bb700e6 0x142f980070136 0x1cc00a80110002 0x1dc57985a6802f) (w 0x2edc003855919de 0x254c642882d0c0a 0x5c40f827b151a 0x2a404d83391042)) (q (w 0x441185f3000e 0x1400a800d0022 0x150c1ca401780e6 0x12b42ac85ed1b22) (w 0x20944198165000e 0x4400b83b90b5a 0x1cc0028001002a 0xe0c0e84001801a))) (q (q (w 0x1c6c227859508ea 0xfb445440058d6e 0x5616a8d0a801b 0x5e1b281ab09d9) (w 0x1ca200dc8571329 0x1043aa82570bf2 0xf7c14080b701f6 0x347c3228947059a)) (q (w 0x17dc3f486430356 0xd545e9403986ca 0x41a8403f8002 0x23c0d885708083) (w 0x10e00081090062 0xe7a029c2ab001d 0x50c1f98c8f0846 0xfc40c8a2906ca)))) (q (q (q (w 0x20a4205882d0d1e 0x18bc1e380eb136a 0x12441981910e2e 0xac41380451046) (w 0x146a01fc8310002 0x15e172810b118a 0xac413803f103e 0x15a01fc0011062)) (q (w 0x1bcc2a240578002 0xa240c883bf07c2 0x176000816d05ca 0x1af400981491581) (w 0x5c2009c0010c5e 0x220c1208089014a 0x10040078079039e 0x325417d804d00a2))) (q (q (w 0x1b0425d83cb03ae 0xa2401d8a150212 0x1aac0618ae70002 0x28a201dc0010512) (w 0xac009882d0072 0x462009c0491066 0x13640c83f3050e 0x2c3e3803b0dc2)) (q (w 0x20cc20287191042 0x207c018857d0092 0x27441880010026 0x4e4188d99007e) (w 0xee00086e10085 0x4ba009c013047d 0x4c53c403f81da 0x1af413040139062)))))) (q (q (q (q (q (w 0x14626a84908087 0x1b8c02fc57d0e45 0x2062038c6ef0026 0x20a441686c50052) (w 0x4413801301d6 0x1c6410836500e2 0x206460785410025 0x64403882ef04be)) (q (w 0x260c10340718002 0x33f440c822b0dc2 0x18946978ddd066a 0x157c416817d0b2a) (w 0x295440488c705c2 0x1b2c35585930772 0x41b280130322 0x1c6038882f1042))) (q (q (w 0x97c40c8541181d 0x4c0c8807105de 0xbc4af40718002 0x5cc24640738a5a) (w 0x68c4a381df04f2 0xc84193814d19fa 0x295468884c71012 0x1d600083650d96)) (q (w 0x2c041328477001d 0x206441688171106 0x12ec2a0803917b6 0xd944638551104e) (w 0xcd426340778002 0x140c40c87df00f7 0x154403b88290d8a 0x1aac2c983b9118e)))) (q (q (q (w 0x441383650026 0xcd46268074810b 0x344446384c70abe 0x4c2c983b90bee) (w 0x2084000808506ca 0x81a042c071105e 0xd340aa800f0126 0x1234343837d0332)) (q (w 0x3cc13c850102b6 0xb34163855107a6 0x4c25d88c71576 0x220c0b485750dc2) (w 0x2fc2043c0010356 0x15c40eb800f09ea 0x22140d7804f152a 0x279444184bb06ba))) (q (q (w 0x212a027c0010dc2 0x13c043882d0a4a 0x1b842ba816913ca 0x164c1dc85f7008a) (w 0x209c414893f0002 0x172a027c7210026 0xf6c0d58abb1abe 0x21e2fb882d052e)) (q (w 0x14f440c86e100e5 0x42a084e918ce 0x21c2dc8c0f00e7 0x164c02283b90bee) (w 0x402780130d56 0x13e0388085105e 0x7dc02388c500a5 0xf1c13987b503de))))) (q (q (q (q (w 0x11e00081910d56 0x192c402853d0f3d 0x1bac11a806680a7 0x64115866d0c4a) (w 0x11bc2cf81cd0d92 0x91c35b864d08b2 0x113c38d858d14da 0x6600085fb044a)) (q (w 0x154c55d83e300a5 0x2cc41ed8a2d0aae 0x6b2029c5f70356 0x8a2038c5d10a7a) (w 0x2440a984990042 0x1c440b810d02ce 0x1274416840b07b6 0x4c2648593000a))) (q (q (w 0x101402488271052 0x1b8435589830242 0x10fc000857b0322 0x20643708121078a) (w 0x101428a80130a82 0x20cc0248829013a 0x16000882f009e 0x86410860b008d)) (q (w 0x13c6e78001000a 0x1c4400c8820800b 0x209c15e8053105a 0x27420288330092) (w 0x20bc02780131052 0x13c419870f000a 0xa3407282b6800b 0x4177825e8033)))) (q (q (q (w 0xfe000803e808f 0x27a200cc0010031 0x15c40f404f84d6 0x23140df805c80a7) (w 0x207c172851b1046 0x6fc46240578002 0xb9428d802305ae 0x1760008013103e)) (q (w 0x19d423381b30dd5 0x288401b89f909de 0xc8446288cd07b6 0x146c079882d0816) (w 0x17401882e502da 0x15c2028013103e 0xde0008053104e 0x27c40c803b102d))) (q (q (w 0x20a441080bb0a82 0x4c4a7882d1066 0x27401b8049080a 0x440f8031104e) (w 0x8c55082de8077 0xa24360803b0f2a 0x44138013103e 0x1b04550804e8077)) (q (w 0xec281803f103e 0x207a01dc005104e 0x14b42d2404f800a 0x116429e8a530b9a) (w 0x143c410843f08f6 0x164c44d86e1078a 0xf6c2fb80130d56 0x2740188037105a))))))) (q (q (q (q (q (q (w 0x101428a893f0002 0x13c2718829013a 0x14e009803b000a 0x351c0b78aed0eb5) (w 0x15e1ed85cd018a 0x17dc0058a531b9e 0xc441687790002 0x13c029809d0002)) (q (w 0xec00280370026 0x7cc1218868800b 0x40df82e503de 0x71408287a6806f) (w 0x20ba01dc0010512 0x2f8419d4005800a 0xd9435988c70aa2 0x13e00089f5128a))) (q (q (w 0x13a029c3710009 0x1401f80130c1e 0x32e4413894300a6 0x4ca01fc0050992) (w 0x302027c0010976 0x14009803f17ce 0x4c4a180048027 0x40104013903e)) (q (w 0x20cc38688208043 0x11441180210666 0x140098141007e 0x4c06080048027) (w 0x14450a4013903e 0x1545d0873f0e72 0x1e5435a86ab0c1e 0x4c00282e70512)))) (q (q (q (w 0xd544ef40058002 0x26d43478cf30642 0x10e4009c0010c5e 0x207c2d6883306ca) (w 0x41e38191000a 0x3ec3ae87c88043 0x16fc1418ac907ca 0x347c4a382cd0c86)) (q (w 0xd940d587e90072 0x14bc3e3801a8073 0x6e0ae83f30a7e 0x1ac2db8577030d) (w 0x3c0138107011a 0x25ac538816706aa 0x17c00981990002 0x207c1b2838f0c22))) (q (q (w 0x400285ad1066 0xa9c3288b1e8027 0x20b411289250c5e 0x31f40098517002e) (w 0x16b44198bbb102e 0x207c412882705fa 0x15f400286ab105e 0x4e000838f0042)) (q (w 0x28a400bc0050871 0x14e400840138026 0x20bc0098005104a 0x40b383048027) (w 0x9e00288248043 0x2a2a009ccb70025 0x1b8c00b403f81de 0xd1415940138026))))) (q (q (q (q (w 0x4c6cc40178002 0x14600082b6808b 0xad2029c0010575 0x415c405d8002) (w 0x1c600082b080d7 0x392042c0010dc1 0x407640878002 0x23e000828c8113)) (q (w 0x1ab2048c0010d4d 0x435540938002 0x26e0008288812b 0xd5204ec0010515) (w 0x430540a18002 0x296000873e8147 0x2512054c0010e71 0x43ea40ad8002))) (q (q (w 0x2d6000834a8167 0x213a05bc0011079 0x443140b98002 0x2fe0008882817b) (w 0x2212060c00106b5 0x444440c38002 0x32600085de818b 0x225a066c001067d)) (q (w 0x446f40cf8002 0x34e00088f881a3 0x240206ac00111f5 0x449340d98002) (w 0x37e000892a81b7 0x258a071c00112c1 0x41b940e58002 0x3ae000891081d3)))) (q (q (q (w 0x1b12076c00105ed 0x445640ef8002 0xd6000803481e3 0xc207ac0011189) (w 0x402c40318002 0x3de000846080b3 0xb8a02ac00100a9 0x411240f98002)) (q (w 0x35e00080d681f7 0x2252070c00101c1 0x417340fd8002 0x40e00081448203) (w 0x39a087c0010ae9 0x40db40e78002 0x44e00082388223 0x260a08cc0010559))) (q (q (w 0x417941238002 0x4a60008190824b 0x9a2095c00105dd 0x40c7412f8002) (w 0x2e000800a8263 0x622099c00105c9 0x40b641358002 0x4ee000851a8273)) (q (w 0x51a09ec00106a5 0x424641418002 0x42e000810a8287 0x65a0a2c00108f5) (w 0x42fa41478002 0x600081a48293 0x652022c0451061 0x16b441986cb0b26)))))) (q (q (q (q (q (w 0x16b44198365000a 0x1de40138045000a 0xe9a022c0131052 0x4c41440418082) (w 0x150c020875a8027 0x119c2988ddd087e 0x202459586250c62 0xd9452a864100b2)) (q (w 0x3ec2c78005012a 0x1de435e85250d96 0x1c3c04b8833104e 0x376c4168033105e) (w 0x4e0098045004e 0x1062a185310461 0x207a022c0e7001d 0x27410340138026))) (q (q (w 0x39e2d6883280b3 0x209c36083c70a89 0x2e40dc802706f2 0x4cc094809b1062) (w 0x29205cc0130272 0x9bc10383110212 0x52e011880681f7 0x1b04099809b105e)) (q (w 0x185407d414d8026 0x47406e814d0e16 0x1408580e5078e 0x4cc09d81390062) (w 0x2e4371838f0026 0x209c04b81c881bb 0xdc2a380e481f7 0x37407d882f06fe)))) (q (q (q (w 0x4ec09c8129004e 0xde05c80130266 0x9cc05a81b903dd 0x4a41e388210266) (w 0xde01b80130272 0x7e40b801f18f9 0xdc009802717b6 0x9c12e801e816b)) (q (w 0x33200fc0370026 0xe840ef82110a76 0xd8456b81a1003e 0x26c41480b506ba) (w 0x20c400580270f8e 0x7e00980370bda 0x205c0a3855112b9 0xabc5ed824f163a))) (q (q (w 0x4c00587c7073e 0x28941d040b5806e 0x357456b8b0d0342 0x206405a835d06c2) (w 0x2ec29b801b0f96 0x42441488230a56 0x2c04d85ed003e 0x20c401380370026)) (q (w 0x6e0098031105a 0x3c0e38b09040d 0x20ba00fc09b017e 0x14073401b8036) (w 0x6e6ed801b016b 0xdaa04cc099004d 0xcd440c80af02d6 0x1f1c0118a530bfa))))) (q (q (q (q (w 0x9c005859315da 0x1b2c01b80130062 0x20bc00d80b50132 0x29340698a148037) (w 0x2f40e78013000a 0x42405280a901ee 0x1b0401b8031012a 0x6e009801b0202)) (q (w 0x28540e780d31499 0x6c4134099817a 0xb7404c80a88037 0x26c0028095014a) (w 0x40435a80370062 0xc9441740958026 0xdc0098031105a 0xc600d8027804e))) (q (q (w 0x226400780d506e9 0x278c38e810501fe 0x40404d8005012a 0x722002c0130062) (w 0x6c00280310e3a 0x209c07e8820800b 0x4e0028013004e 0x6e0508a15003d)) (q (w 0x4c38f80051041 0x3642828602800b 0x53c08b810c8027 0x59c083808d00d2) (w 0x3c0558476803f 0x205c13a8167003e 0x2cac57d8551013e 0x15040498819017e)))) (q (q (q (w 0xbf441886cb06ca 0x3d401f8012804f 0x2a642828be9010e 0xfcc2018c088027) (w 0xd9440c8c770063 0x10fc021882c806f 0x2aac079844115a6 0xe7c4c382450a9e)) (q (w 0xe940ab8b5f055e 0x28453880c3018a 0x208c4948037023a 0x1b8c415801303ca) (w 0x141b284bb004e 0x4c01b8822804f 0x5c11b401381ae 0x4c4029806f00fa))) (q (q (w 0x205c0b3801f001e 0x1dc2a8855b013e 0x2fc0688823118e 0x4c41885411032) (w 0x207c0498365004e 0xd940ae80308027 0x20bc0098824802f 0x1e42009c821104e)) (q (w 0x31200fc53d09fe 0x20a2013c0050142 0x3d405440138026 0x24c36081330216) (w 0x59c49788168063 0x12ec0618027074a 0xfbc411804d1046 0x2c41585f30f8e)))))))) (q (q (q (q (q (q (q (w 0xb144114027800a 0x366c5768819003e 0x9c41886cb0a82 0x2c41580310f8e) (w 0x7e41280050212 0x24c044813100a1 0x4c00f882e804f 0x4e4108829104e)) (q (w 0x158c066895f15f9 0xabc29b8b5f130e 0xd94494839f0736 0x2aa200bc3ab002e) (w 0x5cc5908c830762 0x190430481f1105a 0x323457e8afb0342 0x93c4c380cd0da2))) (q (q (w 0x46c1cf839b055e 0x24a403f85d50006 0x14ec40c80bf06ca 0x43200fc0051056) (w 0x208c00b811b076e 0x24943718a71003e 0x20ac29d8819017e 0x5e40f80050026)) (q (w 0x20540078b6307a1 0x10fc25180810226 0x28453881671602 0x31f440b882d017e) (w 0x2eec01c85391062 0x1400b80130992 0x1bbc02f4017903e 0x9145328758803f)))) (q (q (q (w 0xe6c4c3820d019a 0x7ec086811b073e 0x2fc2ea80a114e2 0xfc435e83651032) (w 0x79400f853b0dc6 0x140098017053a 0x207c0028017137e 0x5e410882f1052)) (q (w 0x26c076814b1061 0x7e08581330d82 0x20c416d813d1429 0x26c00f85410212) (w 0x29aa00fc1330d82 0xd740668c1102ee 0x26c12e8bdb063a 0x96012800e8063))) (q (q (w 0x205c0b381130036 0x2842f980bf0062 0x14e421c847f1056 0x4242648add0b0a) (w 0x1408e800b0f8e 0x2f6c1b080308037 0x92018c00b0f8e 0x59c089895d007a)) (q (w 0x2fc5388031102e 0x20c4050882b0be6 0x1408e81090a72 0xc6002882a804b) (w 0x31f400d85510049 0x158c4af86f68037 0x2841d58b5f0766 0x10e441588230122))))) (q (q (q (q (w 0x14ac2648ca90a72 0x1032012c0050016 0xcf41d583d30afe 0x942a8882b1046) (w 0x6c3f9800b0f8e 0x4c00f8c7d000a 0x20bc4108829002e 0x4ac1a34013904e)) (q (w 0x3c0988070802f 0x5a00dc0f101ea 0x363200bc06d0376 0x5c103401f8a82) (w 0x21402e809d026a 0x3ac0238131001e 0x5e049812b021e 0x43c0b480d10189))) (q (q (w 0x9600284bb1032 0xf3c4308453014d 0x92004c0050012 0x20a44128013003e) (w 0x112009c0131bc2 0x4c414401f81c2 0x141c0274013904e 0x10e400989550026)) (q (w 0x209c41480130e2a 0x58c5f388308027 0x9600288b110fa 0x138c1ee83650029) (w 0x20c436780130ab2 0x2f9c00940158026 0xe622a88e6806f 0xc5c4638b4f06d2)))) (q (q (q (w 0x16e400985591102 0x5401b80050b16 0x3200ac013004a 0x138c1ee889d06ca) (w 0x20c400a86cf0026 0x33a006c01306f2 0xfb4133814100b2 0x4c216800c802b)) (q (w 0x96008882e801b 0xd8401c403d8026 0x17942c588c7169e 0xe6002882b0ab2) (w 0x26c099802305b1 0x20b440f81c10d7e 0xf441788210072 0x315a006c00d0026))) (q (q (w 0x31aa01cc1330372 0x3201fc133037e 0xdc4104043996e 0x1ad431f40458086) (w 0x207c1cb80478136 0xcc2ac882b105a 0x340098005024a 0x10c0c180450086)) (q (w 0x10e5f3881e801b 0x14f42748a5300c9 0x10a022c5590d96 0x208400980450016) (w 0x672006c03d001a 0x32dc0064043816e 0x144402a881e808b 0x4c2ac8b2b0c36)))))) (q (q (q (q (q (w 0x208a026c045001a 0x20ac416881f008e 0x15640268037015a 0x11400680330026) (w 0x101a006c821000a 0x4c006818309c6 0x5e00b893e801b 0x79403987db118d)) (q (w 0x156441780171046 0xf400980050126 0x3e440f4017801a 0x3400b8033905e) (w 0xde11d87d8802f 0x364421f84ab09bd 0x2794296803708b2 0x5a408780850a7a))) (q (q (w 0x231c2a08b4f1032 0x342ac84e31056 0x5c01e80930026 0x4e0068033000a) (w 0x1c7c00981830079 0x1f84006c829001a 0x5e2f68d108027 0xe2019c0850115)) (q (w 0x9c06789dd173e 0x3bc41340378136 0x15f401488190073 0x2062014c365001a) (w 0x20c4014803900f6 0xa600683650e2e 0xa440f8013104d 0x20c438b800c8027)))) (q (q (q (w 0x342be80408053 0xe60098029104a 0x2cc00f8083001d 0x454124804b040e) (w 0x2fc0a88ad702aa 0x8c084856f02d6 0xa3c01c881f0136 0x340098029104e)) (q (w 0x343bc800d0196 0x7e3bc800c8027 0x106c0f584950cd9 0x1a2c34a822707da) (w 0xb840628137105a 0xcc3c188230642 0x15f408e808502d6 0x2094099881f09c6))) (q (q (w 0x44371800d012e 0x1fe2014c0050c82 0x131c2a58039823e 0x206419a85490736) (w 0x157c2ae88090052 0xd940188a55118e 0x1b2c0518133103e 0x2c2014c0130022)) (q (w 0x79414e850d0192 0x25c4128029007b 0xa60028013001a 0x6c074812f1445) (w 0x20b419083ed002a 0x36d42ae82e10f06 0x208c40f802f1656 0x4740428033006e))))) (q (q (q (q (w 0x209404986cb0afa 0x6e008800d012e 0x2cac1cd8039194d 0xcd4093854906ca) (w 0x152c016882c805f 0x9c576803f001e 0x207c04d800b0046 0x20642a48535005e)) (q (w 0x20943658d9b0036 0xa400680970022 0x343bc80130062 0x25c01e88248037) (w 0x4c006801b000a 0x44009401b905e 0x2cac2af80748023 0xa600980310be6))) (q (q (w 0x3a016c38f05f9 0x7406383210292 0x27744118057105a 0x366c006816b0066) (w 0x2c04d80930d96 0xbe00980310046 0x743208ac31045 0x93c2548b4f105a)) (q (w 0x205c653854b0c4a 0x152429a8d2f0742 0xbc40c8335087a 0xb400587c715da) (w 0x443658d9b001a 0xc4009801b0be6 0x214014881e803b 0x5c19a85208053)))) (q (q (q (w 0x4c014881f1032 0xc6c39380e2802f 0x329c2a58437105a 0xbc40c85490a6a) (w 0x8c3e38aed0f26 0x366c00e80170016 0x6c2f980110d96 0x25c41280130062)) (q (w 0x20bc00f8013001a 0x1402180508023 0x4438e800c8027 0x341178826801b) (w 0x9400bc82f0023 0x7600688328037 0x14b403381ed0eb5 0x19c4568853d003f))) (q (q (w 0xa62f2858b1632 0x48400188170236 0x6c6e8801d0afa 0xc42f2800700c2) (w 0xa2001c00d002e 0xc411402982be 0x10c41768b828007 0x2d9401480630902)) (q (w 0x374400685e50b16 0xc400b801b0006 0x346e74003801a 0xc49f8dd08053) (w 0x20bc40f800d0036 0x138c015805a8007 0x6e00688310022 0x3d400780c113b5))))))) (q (q (q (q (q (w 0xb640dc81bf019e 0x24c01188330d76 0x3404d8133004e 0x16b44248006804f) (w 0x6c008802700c2 0xc2dc8591071e 0xe417800d000a 0x37aa003c049104d)) (q (w 0x2cc0a1402d81be 0x12fc01681e7037a 0xbe2b48085011e 0xd424e8227027d) (w 0x4c41e08b270246 0x15a401785d5001e 0x48400280850126 0x206441685ad0056))) (q (q (w 0xc416402f8006 0x640f4802c8067 0x542b485d5097e 0xbc2d680330126) (w 0x15043a240159032 0xac41880150033 0x5600e80110b5a 0x1bd458c8b17003d)) (q (w 0x15f440b811b0a7a 0x7c1268118803f 0xc416802b1062 0x1d142d680851046) (w 0x5400e80111032 0xac4188019103e 0x20bc00e85ad0022 0x22ec01385ac802b)))) (q (q (q (w 0x66002800d0b22 0x640e080231865 0xc099809b0036 0x22da00cc015071e) (w 0x5400c88bd0002 0x72000c00d0006 0x3a000c0010e16 0x32408184d90012)) (q (w 0x1c4400088208007 0x370400e4001803a 0x12406888908013 0xb3c0478012801f) (w 0x129c0b38021151e 0x17cc129881701b6 0x208417e8823104e 0x2140188093105e))) (q (q (w 0x24fc0008825001e 0x1c44414801d0012 0x74385881f003a 0x1ac11989588013) (w 0xc741818321162a 0x34000825d17b6 0x129c1678020801b 0x2144ee800d102e)) (q (w 0x51452985411032 0x9407c85f31042 0x5c41788231056 0xaf441280931052) (w 0x400e80090136 0x2abc363400f800a 0x3c361810111c6 0x209404980090d76))))) (q (q (q (w 0xf32004c029003a 0xe2409681190076 0x3e04280930a1e 0x36c0108c050531) (w 0x20c2009c12102ce 0x560158829003e 0x36c17e85150005 0x1014042801502ce)) (q (w 0x402486c3071e 0xac41885411032 0x2400e8829000e 0xe00e81fd103e) (w 0x44424b810500f1 0x205c0b38013001e 0x14540118a53001a 0x24c38380851062))) (q (q (w 0x124005809b057a 0x1b0c41484050fe6 0xa8a000c0050002 0x20a40008011127e) (w 0x74004800303fa 0x40ed801c8003 0x62648029104a 0x85ad0039)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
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
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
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
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h28 h44 h46 h58 h59 h64 h76 h79 h120 h128 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u110 := (R u46 Z2329 46)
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
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2744487 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3816,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1060 85),(R Z1814 u97 97),Z2677⟩,⟨⟨Z288,Z4076,Z288,Z288⟩,(R u57 Z1248 57),Z2016,(R u121 Z2932 121)⟩,⟨(R u79 Z551 79),Z1447,Z2222,(R u128 Z3239 128)⟩,⟨Z903,Z1592,(R u46 Z2439 46),Z3501⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z3925 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1108 85),Z1857,Z2693⟩,⟨⟨Z400,Z4123,Z400,Z400⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2052,(R u121 Z2976 121)⟩,⟨Z683,Z1500,(R u37 Z2287 37),(R u128 (R u120 Z3310 120) 128)⟩,⟨Z936,(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R Z2562 u58 58) u178 178),Z3560⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3952,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1156 85),Z1905,Z2806⟩,⟨(R u65 Z440 65),Z1353,(R u121 Z2102 121),(R u121 Z3041 121)⟩,⟨(R u79 Z756 79),Z1527,(R u46 Z2345 46),Z3359⟩,⟨Z971,Z1753,Z2607,Z3641⟩⟩,⟨⟨⟨Z160,Z4041,Z160,Z160⟩,(R Z1206 u56 56),(R u37 Z1969 37),(R u120 Z2888 120)⟩,⟨Z491,Z1393,(R Z2169 u110 110),(R Z3155 u117 117)⟩,⟨(R (R Z798 u12 12) u15 15),Z1557,(R Z2404 u15 15),Z3443⟩,⟨(R (R Z1013 u28 28) u148 148),Z1782,Z2646,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3823,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1076,Z1822,Z2681⟩,⟨⟨(R Z298 u69 69),Z4104,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u121 Z1265 121),(R Z2032 u56 56),(R u121 Z2936 121)⟩,⟨(R u79 Z557 79),(R u21 Z1458 21),Z2254,(R u128 Z3293 128)⟩,⟨Z920,(R u79 Z1598 79),Z2488,Z3517⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3931 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1128,Z1867,Z2771⟩,⟨⟨Z404,Z4133,Z404,Z404⟩,Z1325,(R u120 Z2057 120),(R u121 Z2980 121)⟩,⟨Z705,Z1507,(R Z2325 u110 110),Z3319⟩,⟨Z944,Z1724,(R (R Z2567 u58 58) u178 178),Z3603⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3960,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1167 85),(R u37 Z1911 37),(R (R Z2829 u53 53) u56 56)⟩,⟨(R u65 Z450 65),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2117,Z3105⟩,⟨(R u79 Z763 79),Z1536,(R u46 Z2349 46),Z3385⟩,⟨Z981,Z1757,(R (R Z2616 u59 59) u179 179),Z3651⟩⟩,⟨⟨⟨Z173,Z4053,Z173,Z173⟩,(R u120 Z1218 120),(R u37 Z1973 37),(R u128 (R u120 Z2899 120) 128)⟩,⟨Z503,Z1425,Z2188,(R u46 Z3178 46)⟩,⟨(R u79 Z806 79),Z1566,(R u79 Z2412 79),Z3469⟩,⟨Z1018,(R Z1791 u33 33),Z2651,Z3752⟩⟩⟩,⟨⟨⟨⟨Z35,Z3866,Z35,Z35⟩,(R u21 Z1081 21),(R (R Z1842 u44 44) u164 164),(R u120 Z2685 120)⟩,⟨⟨(R u79 Z335 79),Z4111,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u121 Z1277 121),(R u120 Z2043 120),(R u121 Z2940 121)⟩,⟨(R (R Z644 u5 5) u15 15),(R u85 Z1475 85),Z2263,(R u128 (R u120 Z3299 120) 128)⟩,⟨Z924,Z1608,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3524⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3938 u12 12) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1133 21),(R u37 Z1873 37),(R u120 Z2791 120)⟩,⟨⟨(R u1 Z414 1),Z4145,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1335,(R u57 Z2074 57),(R u121 Z3027 121)⟩,⟨(R Z720 u110 110),Z1514,(R u46 Z2335 46),Z3323⟩,⟨Z956,Z1729,Z2589,Z3611⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4024,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1187,(R u101 Z1937 101),(R u120 Z2839 120)⟩,⟨Z466,Z1372,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z3118 57)⟩,⟨(R u79 Z773 79),Z1543,Z2382,Z3418⟩,⟨(R Z988 u81 81),(R Z1762 u97 97),Z2630,Z3666⟩⟩,⟨⟨⟨Z180,Z4058,Z180,Z180⟩,(R u120 Z1224 120),(R u101 Z1987 101),(R u57 Z2924 57)⟩,⟨(R Z507 u76 76),Z1433,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3225⟩,⟨(R Z829 u76 76),(R Z1578 u15 15),(R u79 Z2417 79),Z3475⟩,⟨Z1038,Z1799,Z2661,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z3918 u12 12) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u21 Z1085 21),Z1846,Z2689⟩,⟨⟨Z370,Z4115,Z370,Z370⟩,Z1294,(R u120 Z2047 120),(R u121 Z2944 121)⟩,⟨(R u79 Z656 79),(R u85 Z1488 85),Z2276,(R u128 (R u120 Z3305 120) 128)⟩,⟨Z929,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2551,Z3548⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3946,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1143 21),(R u101 Z1889 101),Z2796⟩,⟨⟨(R u1 Z421 1),Z4152,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1339,(R Z2086 u33 33),(R u121 Z3037 121)⟩,⟨(R u79 Z751 79),Z1519,(R u46 Z2341 46),Z3328⟩,⟨Z967,(R Z1737 u33 33),Z2594,Z3633⟩⟩,⟨⟨⟨Z147,Z4033,Z147,Z147⟩,Z1194,Z1958,Z2850⟩,⟨Z478,Z1389,(R Z2165 u110 110),(R u121 Z3138 121)⟩,⟨Z791,Z1548,Z2388,Z3427⟩,⟨Z995,Z1772,Z2642,Z3690⟩⟩,⟨⟨⟨(R Z191 u76 76),Z4068,(R Z191 u76 76),(R Z191 u76 76)⟩,Z1235,(R u101 Z1997 101),(R u57 Z2928 57)⟩,⟨(R (R Z533 u12 12) u15 15),(R Z1443 u76 76),Z2218,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z897,Z1584,(R u79 Z2427 79),Z3493⟩,⟨(R u21 Z1044 21),Z1809,(R Z2670 u56 56),Z3794⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3817,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1062 85),(R Z1817 u97 97),(R u120 Z2678 120)⟩,⟨⟨Z290,Z4077,Z290,Z290⟩,(R u57 Z1251 57),Z2020,(R u121 Z2933 121)⟩,⟨Z554,(R u21 Z1449 21),Z2250,(R u128 Z3242 128)⟩,⟨(R Z904 u17 17),(R u79 Z1595 79),(R u46 Z2450 46),Z3503⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z3928 u12 12) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1109 85),Z1858,Z2697⟩,⟨⟨Z401,Z4126,Z401,Z401⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u120 Z2053 120),(R u121 Z2977 121)⟩,⟨(R u46 Z684 46),Z1501,(R u37 Z2291 37),(R u128 Z3313 128)⟩,⟨Z941,Z1653,(R (R Z2563 u58 58) u178 178),Z3598⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3953,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1157 85),(R u37 Z1906 37),Z2823⟩,⟨(R u65 Z441 65),Z1355,(R u121 Z2106 121),Z3052⟩,⟨(R u79 Z757 79),Z1529,(R u46 Z2346 46),Z3372⟩,⟨Z972,Z1754,Z2610,Z3644⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4043,(R Z162 u12 12),(R Z162 u12 12)⟩,Z1213,(R u37 Z1970 37),(R u128 (R u120 Z2893 120) 128)⟩,⟨Z492,Z1421,Z2170,Z3158⟩,⟨(R (R Z799 u12 12) u15 15),Z1558,(R Z2406 u15 15),Z3446⟩,⟨(R (R Z1014 u28 28) u148 148),Z1785,Z2647,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3824,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1077 21),Z1825,Z2682⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4105,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u121 Z1268 121),(R Z2034 u56 56),(R u121 Z2937 121)⟩,⟨Z558,(R u21 Z1461 21),Z2257,(R u128 (R u120 Z3295 120) 128)⟩,⟨Z921,(R u79 Z1599 79),(R u57 Z2490 57),Z3519⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z3932 u12 12) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1129,Z1868,(R (R Z2776 u53 53) u56 56)⟩,⟨⟨Z405,Z4134,Z405,Z405⟩,Z1326,Z2064,(R u121 Z2981 121)⟩,⟨Z714,Z1511,(R u46 Z2330 46),Z3320⟩,⟨Z945,Z1726,Z2583,Z3604⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4017,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1170 85),(R u46 (R u37 Z1913 37) 46),(R (R Z2830 u53 53) u56 56)⟩,⟨Z455,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u46 Z2122 46),(R u57 Z3106 57)⟩,⟨(R u79 Z766 79),Z1537,(R u46 Z2351 46),Z3412⟩,⟨Z982,Z1758,(R (R Z2618 u59 59) u179 179),Z3661⟩⟩,⟨⟨⟨Z174,Z4055,Z174,Z174⟩,Z1219,(R u37 Z1974 37),(R u128 (R u120 Z2900 120) 128)⟩,⟨Z504,Z1427,(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z807 79),Z1571,Z2413,Z3470⟩,⟨Z1020,Z1796,Z2655,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3868,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1082 21),(R (R Z1843 u44 44) u164 164),(R u120 Z2686 120)⟩,⟨⟨(R u79 Z343 79),Z4112,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u121 Z1280 121),Z2044,(R u121 Z2941 121)⟩,⟨(R u79 Z645 79),(R u85 Z1481 85),(R Z2272 u76 76),(R u128 Z3300 128)⟩,⟨Z925,Z1609,Z2541,Z3525⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z3939 u12 12) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1140 21),(R u37 Z1875 37),(R u120 Z2792 120)⟩,⟨⟨(R u1 Z415 1),Z4146,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1336,(R u57 Z2076 57),(R u121 Z3028 121)⟩,⟨(R Z721 u110 110),Z1515,(R u46 Z2336 46),Z3325⟩,⟨(R Z957 u17 17),Z1732,Z2590,Z3612⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4025,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1188,(R u101 Z1938 101),(R u120 Z2840 120)⟩,⟨Z469,Z1373,Z2147,(R Z3129 u53 53)⟩,⟨(R u79 Z774 79),Z1544,Z2383,Z3420⟩,⟨Z989,Z1765,Z2636,Z3668⟩⟩,⟨⟨⟨Z183,Z4063,Z183,Z183⟩,(R u120 Z1226 120),(R u101 Z1988 101),(R u57 Z2925 57)⟩,⟨Z512,Z1435,Z2205,Z3227⟩,⟨Z883,(R Z1579 u15 15),(R u79 Z2421 79),Z3488⟩,⟨Z1039,Z1800,Z2662,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z3922 u12 12) u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1103 85),Z1848,(R u120 Z2690 120)⟩,⟨⟨(R Z375 u136 136),Z4116,(R Z375 u136 136),(R Z375 u136 136)⟩,Z1296,Z2048,(R u121 Z2945 121)⟩,⟨(R u79 Z660 79),(R u85 Z1490 85),(R u46 (R u37 Z2278 37) 46),(R u128 Z3306 128)⟩,⟨(R Z930 u81 81),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2553,Z3551⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3949,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1144 21),(R u101 Z1891 101),Z2797⟩,⟨⟨(R Z429 u137 137),Z4153,(R Z429 u137 137),(R Z429 u137 137)⟩,Z1340,(R u121 Z2093 121),(R u121 Z3038 121)⟩,⟨(R u79 Z752 79),Z1521,(R u46 Z2342 46),Z3351⟩,⟨Z968,Z1749,Z2600,Z3635⟩⟩,⟨⟨⟨Z148,Z4034,Z148,Z148⟩,Z1196,(R u37 Z1959 37),Z2851⟩,⟨Z479,Z1390,(R Z2166 u110 110),(R u121 Z3143 121)⟩,⟨Z792,Z1550,Z2390,Z3428⟩,⟨Z1001,Z1773,Z2643,Z3692⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4069,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u57 Z1239 57),(R u101 Z2000 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R (R Z534 u12 12) u15 15),(R Z1444 u76 76),Z2219,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z898,(R u79 Z1585 79),(R u79 Z2428 79),Z3495⟩,⟨(R u21 Z1046 21),Z1810,(R u120 Z2674 120),Z3810⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3820,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1066 85),Z1818,(R u120 Z2679 120)⟩,⟨⟨Z293,Z4078,Z293,Z293⟩,(R u57 Z1254 57),Z2022,(R u121 Z2934 121)⟩,⟨(R u79 Z555 79),(R u21 Z1452 21),Z2251,Z3263⟩,⟨(R Z906 u17 17),(R u79 Z1596 79),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3505⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z3929 u12 12) u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1111 85),Z1859,Z2753⟩,⟨⟨Z402,Z4131,Z402,Z402⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u120 Z2054 120),(R u121 Z2978 121)⟩,⟨(R u46 Z690 46),Z1503,(R u101 Z2316 101),Z3317⟩,⟨Z942,Z1712,(R (R Z2565 u58 58) u178 178),Z3601⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3954,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1159 85),(R u46 (R u37 Z1907 37) 46),Z2824⟩,⟨(R u65 Z443 65),Z1358,(R u121 Z2109 121),(R u128 Z3097 128)⟩,⟨(R u79 Z761 79),Z1532,(R u46 Z2347 46),Z3375⟩,⟨Z979,Z1755,Z2613,Z3645⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4049,(R Z163 u12 12),(R Z163 u12 12)⟩,Z1214,(R u37 Z1971 37),(R u128 (R u120 Z2894 120) 128)⟩,⟨Z495,Z1422,Z2183,(R u46 Z3166 46)⟩,⟨(R (R Z800 u12 12) u15 15),Z1560,(R Z2408 u15 15),Z3447⟩,⟨(R (R Z1015 u28 28) u148 148),(R Z1787 u33 33),Z2649,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3825,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1078 21),(R (R Z1839 u44 44) u164 164),Z2683⟩,⟨⟨(R u79 Z331 79),Z4106,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u121 Z1271 121),(R Z2035 u56 56),(R u121 Z2938 121)⟩,⟨(R (R Z640 u5 5) u15 15),(R u21 Z1462 21),Z2260,(R u128 Z3297 128)⟩,⟨Z922,Z1601,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3521⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3933 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1130 21),Z1869,(R (R Z2777 u53 53) u56 56)⟩,⟨⟨Z406,Z4140,Z406,Z406⟩,Z1328,(R u57 Z2067 57),(R u121 Z2982 121)⟩,⟨Z718,Z1512,(R u46 Z2332 46),Z3321⟩,⟨Z946,Z1727,Z2586,Z3608⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4018,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1180,(R u46 (R u37 Z1914 37) 46),(R u120 Z2837 120)⟩,⟨Z459,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u46 Z2124 46),(R u57 Z3112 57)⟩,⟨(R u79 Z771 79),Z1538,(R u46 Z2353 46),Z3415⟩,⟨(R Z983 u81 81),(R Z1760 u97 97),(R (R Z2619 u59 59) u179 179),Z3663⟩⟩,⟨⟨⟨Z177,Z4056,Z177,Z177⟩,Z1220,(R Z1983 u167 167),(R u120 Z2908 120)⟩,⟨Z505,Z1429,(R (R (R Z2193 u44 44) u59 59) u171 171),(R Z3209 u110 110)⟩,⟨(R u79 Z812 79),(R Z1574 u15 15),Z2414,Z3471⟩,⟨Z1029,Z1797,Z2656,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3872,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1083 21),(R (R Z1844 u44 44) u164 164),Z2687⟩,⟨⟨(R u79 Z344 79),Z4113,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1288,(R u120 Z2045 120),(R u121 Z2942 121)⟩,⟨(R u79 Z647 79),(R u85 Z1482 85),(R Z2274 u76 76),(R u128 (R u120 Z3301 120) 128)⟩,⟨Z926,Z1614,Z2547,Z3545⟩⟩,⟨⟨⟨Z87,Z3943,Z87,Z87⟩,(R u21 Z1141 21),(R u37 Z1879 37),(R u120 Z2793 120)⟩,⟨⟨(R u1 Z417 1),Z4147,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1337,(R u57 Z2080 57),(R u121 Z3029 121)⟩,⟨(R Z722 u110 110),Z1516,(R u46 Z2339 46),Z3326⟩,⟨(R Z959 u17 17),(R Z1734 u33 33),Z2591,Z3613⟩⟩,⟨⟨⟨Z139,Z4026,Z139,Z139⟩,Z1190,(R u101 Z1941 101),(R u120 Z2841 120)⟩,⟨Z476,Z1375,Z2158,(R u121 Z3132 121)⟩,⟨(R u79 Z775 79),Z1545,Z2385,Z3424⟩,⟨Z990,Z1770,Z2639,Z3670⟩⟩,⟨⟨⟨Z186,Z4064,Z186,Z186⟩,(R u120 Z1227 120),(R u101 Z1995 101),(R u57 Z2926 57)⟩,⟨Z528,Z1438,Z2206,Z3231⟩,⟨Z894,Z1580,(R u79 Z2424 79),Z3489⟩,⟨Z1040,Z1801,Z2663,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z3923 u12 12) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1104 85),Z1849,(R u120 Z2691 120)⟩,⟨⟨(R Z376 u136 136),Z4117,(R Z376 u136 136),(R Z376 u136 136)⟩,Z1305,(R u120 Z2049 120),(R u121 Z2974 121)⟩,⟨Z671,(R u85 Z1493 85),(R u46 (R u37 Z2281 37) 46),(R u128 (R u120 Z3307 120) 128)⟩,⟨(R Z932 u81 81),(R (R Z1630 u64 64) u160 160),Z2557,Z3557⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3950,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1145 21),(R u101 Z1895 101),Z2799⟩,⟨⟨(R u65 Z434 65),Z4166,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1341,(R u121 Z2096 121),(R u121 Z3039 121)⟩,⟨(R u79 Z753 79),Z1524,(R u46 Z2343 46),Z3352⟩,⟨Z969,Z1750,Z2604,Z3637⟩⟩,⟨⟨⟨Z151,Z4035,Z151,Z151⟩,Z1199,(R u37 Z1960 37),(R Z2858 u117 117)⟩,⟨(R Z480 u12 12),Z1391,Z2167,(R u121 Z3144 121)⟩,⟨Z793,Z1553,Z2394,Z3430⟩,⟨(R (R Z1010 u28 28) u148 148),Z1774,Z2644,Z3694⟩⟩,⟨⟨⟨Z284,Z4071,Z284,Z284⟩,(R u57 Z1242 57),Z2009,(R u121 Z2930 121)⟩,⟨(R (R Z537 u12 12) u15 15),(R Z1445 u76 76),Z2220,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z899,(R u79 Z1587 79),Z2435,Z3496⟩,⟨(R u21 Z1050 21),Z1811,Z2675,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3821,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z1821,(R u120 Z2680 120)⟩,⟨⟨(R Z296 u69 69),Z4103,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1256 u17 17),Z2029,(R u121 Z2935 121)⟩,⟨(R u79 Z556 79),(R u21 Z1456 21),Z2252,(R u128 (R u120 Z3292 120) 128)⟩,⟨(R Z908 u17 17),Z1597,(R Z2483 u110 110),Z3506⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3930 u12 12) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1112 85),Z1865,Z2770⟩,⟨⟨Z403,Z4132,Z403,Z403⟩,Z1319,(R u120 Z2056 120),(R u121 Z2979 121)⟩,⟨(R Z692 u142 142),Z1504,(R u101 Z2320 101),Z3318⟩,⟨Z943,Z1723,(R (R Z2566 u58 58) u178 178),Z3602⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3959,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1166 85),(R u46 (R u37 Z1910 37) 46),Z2826⟩,⟨(R u65 Z447 65),(R (R (R Z1363 u28 28) u59 59) u155 155),(R Z2112 u97 97),Z3102⟩,⟨(R u79 Z762 79),Z1533,(R u46 Z2348 46),Z3380⟩,⟨Z980,Z1756,(R (R Z2615 u59 59) u179 179),Z3649⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4050,(R Z165 u12 12),(R Z165 u12 12)⟩,(R u120 Z1215 120),(R u37 Z1972 37),(R u128 (R u120 Z2896 120) 128)⟩,⟨Z502,Z1424,Z2185,(R u46 Z3168 46)⟩,⟨(R u79 Z805 79),Z1562,Z2409,Z3449⟩,⟨Z1017,(R Z1788 u33 33),Z2650,Z3747⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3854,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u21 Z1080 21),(R (R Z1840 u44 44) u164 164),(R u120 Z2684 120)⟩,⟨⟨(R u79 Z334 79),Z4107,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u121 Z1274 121),Z2042,(R u121 Z2939 121)⟩,⟨(R (R Z642 u5 5) u15 15),(R Z1470 u157 157),Z2261,(R u128 (R u120 Z3298 120) 128)⟩,⟨Z923,Z1606,(R u121 Z2516 121),Z3522⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z3937 u12 12) u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1131 21),Z1870,(R u120 Z2790 120)⟩,⟨⟨(R u1 Z408 1),Z4141,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1331,(R u57 Z2070 57),(R u121 Z3026 121)⟩,⟨(R Z719 u110 110),Z1513,(R u46 Z2333 46),Z3322⟩,⟨Z954,Z1728,Z2588,Z3610⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4022,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1182,(R u101 Z1932 101),(R u120 Z2838 120)⟩,⟨Z465,Z1369,(R u46 Z2135 46),(R u57 Z3117 57)⟩,⟨(R u79 Z772 79),Z1540,(R u46 Z2354 46),Z3417⟩,⟨(R Z985 u81 81),(R Z1761 u97 97),(R (R Z2620 u59 59) u179 179),Z3665⟩⟩,⟨⟨⟨Z179,Z4057,Z179,Z179⟩,(R u120 Z1221 120),(R u101 Z1985 101),(R u57 Z2923 57)⟩,⟨(R Z506 u76 76),Z1431,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3211⟩,⟨(R u79 Z813 79),(R Z1576 u15 15),(R u79 Z2415 79),Z3473⟩,⟨Z1037,Z1798,Z2657,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z3895 u12 12) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1084 21),Z1845,Z2688⟩,⟨⟨Z353,Z4114,Z353,Z353⟩,Z1293,Z2046,(R u121 Z2943 121)⟩,⟨(R u79 Z648 79),(R u85 Z1487 85),(R Z2275 u76 76),(R u128 (R u120 Z3304 120) 128)⟩,⟨Z927,(R (R Z1627 u28 28) u160 160),Z2548,Z3547⟩⟩,⟨⟨⟨Z88,Z3945,Z88,Z88⟩,(R u21 Z1142 21),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u120 Z2794 120)⟩,⟨⟨(R u1 Z420 1),Z4151,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1338,(R u57 Z2083 57),(R u121 Z3036 121)⟩,⟨(R Z723 u110 110),Z1518,(R u46 Z2340 46),Z3327⟩,⟨(R Z962 u17 17),(R Z1735 u33 33),Z2593,Z3632⟩⟩,⟨⟨⟨Z141,Z4027,Z141,Z141⟩,Z1193,(R Z1957 u110 110),Z2849⟩,⟨Z477,Z1388,(R Z2164 u110 110),(R u121 Z3137 121)⟩,⟨Z777,Z1546,Z2387,Z3425⟩,⟨Z992,Z1771,Z2641,Z3689⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4067,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u120 Z1228 120),(R u101 Z1996 101),(R u57 Z2927 57)⟩,⟨Z532,(R Z1441 u76 76),Z2217,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z896,(R u79 Z1582 79),(R u79 Z2426 79),Z3491⟩,⟨Z1041,Z1808,Z2667,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z3924 u12 12) u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1107 85),Z1853,(R u120 Z2692 120)⟩,⟨⟨(R Z377 u136 136),Z4122,(R Z377 u136 136),(R Z377 u136 136)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2050,(R u121 Z2975 121)⟩,⟨(R u46 Z675 46),Z1496,(R u46 (R u37 Z2284 37) 46),(R u128 (R u120 Z3308 120) 128)⟩,⟨(R Z933 u81 81),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2560,Z3559⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3951,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1154 u151 151),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z2804 u117 117)⟩,⟨⟨(R u65 Z437 65),Z4167,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1352,(R u121 Z2100 121),(R u121 Z3040 121)⟩,⟨(R u79 Z754 79),Z1525,(R u46 Z2344 46),Z3353⟩,⟨Z970,Z1752,Z2606,Z3639⟩⟩,⟨⟨⟨Z157,Z4038,Z157,Z157⟩,(R Z1205 u56 56),(R u37 Z1961 37),(R u128 (R u120 Z2887 120) 128)⟩,⟨(R Z481 u12 12),Z1392,(R Z2168 u110 110),(R u121 Z3150 121)⟩,⟨Z797,Z1554,Z2399,Z3441⟩,⟨(R (R Z1011 u28 28) u148 148),Z1775,Z2645,Z3701⟩⟩,⟨⟨⟨Z287,Z4072,Z287,Z287⟩,(R u57 Z1245 57),Z2011,(R u121 Z2931 121)⟩,⟨(R u79 Z550 79),(R Z1446 u76 76),Z2221,(R (R Z3237 u59 59) u191 191)⟩,⟨Z901,(R u79 Z1591 79),(R u46 Z2437 46),Z3500⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z1813 u97 97),Z2676,Z3813⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
