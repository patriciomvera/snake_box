import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2651124 : Store4 := (node (node (node (node (node (lf 57349) (lf 1432179320012849198) (lf 2023651) (lf 2064508)) (node (lf 100065692762246) (lf 16040714439) (lf 9445872513899808129212) (lf 100065692762246)) (node (lf 483375) (lf 8389369941) (lf 3326251) (lf 483375)) (node (lf 103915996881045) (lf 136904835915945) (lf 3228003) (lf 103915996881045))) (node (node (lf 1543626759) (lf 11953940565911115702276) (lf 16980549813) (lf 138550545711156)) (node (lf 29139809902597) (lf 1744981) (lf 3227907) (lf 29139809902597)) (node (lf 15906349229) (lf 14967062734) (lf 3244349) (lf 15906349229)) (node (lf 105015777091751) (lf 13429734148748914294828) (lf 3342701) (lf 105015777091751))) (node (node (lf 82814444134824463330082835) (lf 117661570228358) (lf 3080313) (lf 138552827412566)) (node (lf 1026919682631049348) (lf 1540282755446358086) (lf 3522833) (lf 1026919682631049348)) (node (lf 16040583343) (lf 1603336999258325028) (lf 3162443) (lf 16040583343)) (node (lf 136901614280873) (lf 7584211023) (lf 3252619) (lf 136901614280873))) (node (node (lf 117110136283283) (lf 15906513101) (lf 1007675) (lf 117110136283283)) (node (lf 127005875298439) (lf 6376104027) (lf 3227941) (lf 127005875298439)) (node (lf 3691405331) (lf 1612345298024710182) (lf 3424599) (lf 3691405331)) (node (lf 1423205656064065580) (lf 9445818464107210014896) (lf 3359103) (lf 1423205656064065580)))) (node (node (node (lf 1204359) (lf 17248542897) (lf 2056403) (lf 117659019165736)) (node (lf 2293782) (lf 6107603027) (lf 210014909087838) (lf 2293782)) (node (lf 1532079) (lf 14832853205) (lf 3424565) (lf 1532079)) (node (lf 9002839869819446395028) (lf 136905372803241) (lf 3424613) (lf 9002839869819446395028))) (node (node (lf 10134560903) (lf 116561924366468) (lf 16712130791) (lf 126456051843126)) (node (lf 55528894275589) (lf 1531274456545771540) (lf 3318163) (lf 55528894275589)) (node (lf 4228259887) (lf 23623090268) (lf 3309887) (lf 4228259887)) (node (lf 9076653869361651925142) (lf 132507057823949) (lf 3285391) (lf 9076653869361651925142))) (node (node (lf 12013756563) (lf 2687046) (lf 136904835801273) (lf 138553766936676)) (node (lf 30239321546759) (lf 119311441748167) (lf 3293463) (lf 30239321546759)) (node (lf 7583703081) (lf 128108474179749) (lf 3293515) (lf 7583703081)) (node (lf 94905178124558541550665754) (lf 13503521126143398363182) (lf 3449251) (lf 94905178124558541550665754))) (node (node (lf 117110136283269) (lf 15906611405) (lf 138555311210682) (lf 117110136283269)) (node (lf 26940786663461) (lf 6376087579) (lf 3309863) (lf 26940786663461)) (node (lf 12550856883) (lf 131407143297191) (lf 3440987) (lf 12550856883)) (node (lf 12685058221) (lf 1007699) (lf 3473791) (lf 12685058221)))) (node (node (node (lf 4630814725) (lf 2105521) (lf 1728691) (lf 136350717116456)) (node (lf 155037179789339) (lf 12470404365078758055954) (lf 141304224751857) (lf 155037179789339)) (node (lf 7315267629) (lf 16980353229) (lf 3359031) (lf 7315267629)) (node (lf 34638307680279) (lf 1941613) (lf 3359079) (lf 34638307680279))) (node (node (lf 13355901063) (lf 6912860231) (lf 16577781943) (lf 117661971955796)) (node (lf 125905692598437) (lf 121510599237781) (lf 3449251) (lf 125905692598437)) (node (lf 7449468967) (lf 6913040483) (lf 3293509) (lf 7449468967)) (node (lf 12416639157) (lf 139104127590605) (lf 3441009) (lf 12416639157))) (node (node (lf 3556941843) (lf 1794253) (lf 9187586568371679461560) (lf 136355548954736)) (node (lf 10847144907794660253702) (lf 8191327264458147414166) (lf 3424537) (lf 10847144907794660253702)) (node (lf 132503030833321) (lf 8707908163813707907236) (lf 3375445) (lf 132503030833321)) (node (lf 12550824091) (lf 131407143362735) (lf 3187075) (lf 12550824091))) (node (node (lf 3691175943) (lf 7449731143) (lf 1711436586065690716) (lf 3691175943)) (node (lf 162730942472228) (lf 14698569883) (lf 3424553) (lf 162730942472228)) (node (lf 1482805) (lf 9076843046387410583718) (lf 3375457) (lf 1482805)) (node (lf 2072765) (lf 679987) (lf 1474612) (lf 2072765)))) (node (node (node (lf 11074183301) (lf 6778626117) (lf 16712114389) (lf 125356405981236)) (node (lf 990895282450497676) (lf 14698602707) (lf 141304157634800) (lf 990895282450497676)) (node (lf 11879686309) (lf 778327) (lf 3522871) (lf 11879686309)) (node (lf 1396149973036711958) (lf 68727060930637) (lf 3539303) (lf 1396149973036711958))) (node (node (lf 1216014783430647814) (lf 56630687948871) (lf 3080313) (lf 136353669906516)) (node (lf 125906229502117) (lf 9002984002601856041108) (lf 3383707) (lf 125906229502117)) (node (lf 11879702695) (lf 59930162520101) (lf 3424585) (lf 11879702695)) (node (lf 16711622839) (lf 1957999) (lf 3359091) (lf 16711622839))) (node (node (lf 5704687637) (lf 7315497029) (lf 1024123) (lf 5704687637)) (node (lf 100616656707719) (lf 9076798001593970114710) (lf 3244315) (lf 100616656707719)) (node (lf 3691421747) (lf 1892455) (lf 3490133) (lf 3691421747)) (node (lf 68723570860085) (lf 202317723713644) (lf 3416479) (lf 68723570860085))) (node (node (lf 47832446984199) (lf 12322920488879339913230) (lf 139105067180221) (lf 47832446984199)) (node (lf 8560118005452542083208) (lf 6241869909) (lf 3162411) (lf 8560118005452542083208)) (node (lf 1387137825643986964) (lf 136904835916005) (lf 3490145) (lf 1387137825643986964)) (node (lf 16980091053) (lf 2007267) (lf 1867876) (lf 16980091053))))) (node (node (node (node (lf 141838207991812) (lf 12819325111) (lf 2023635) (lf 98967321215016)) (node (lf 117657878806662) (lf 16040845519) (lf 9335178535360133824700) (lf 117657878806662)) (node (lf 163831125229612) (lf 8389369933) (lf 3457327) (lf 163831125229612)) (node (lf 6936804533563976614036) (lf 136905372803301) (lf 3342691) (lf 6936804533563976614036))) (node (node (lf 2617434119) (lf 125908377247941) (lf 16443547861) (lf 116560447045686)) (node (lf 55528894308389) (lf 46734814781461) (lf 3252619) (lf 55528894308389)) (node (lf 15906218125) (lf 23623090268) (lf 3277117) (lf 15906218125)) (node (lf 101717107859607) (lf 13429788193594314162220) (lf 3211631) (lf 101717107859607))) (node (node (lf 10134659219) (lf 22012280900) (lf 141303956283609) (lf 126459138850916)) (node (lf 1368103) (lf 1540282755446358038) (lf 3358995) (lf 1368103)) (node (lf 62125695688745) (lf 1603340847750348836) (lf 3195211) (lf 62125695688745)) (node (lf 16711622825) (lf 7584210991) (lf 3375481) (lf 16711622825))) (node (node (lf 12147925125) (lf 14832738501) (lf 16980599003) (lf 12147925125)) (node (lf 819750800968704134) (lf 6241869907) (lf 3309861) (lf 819750800968704134)) (node (lf 12282405043) (lf 1612349146650951718) (lf 3473751) (lf 12282405043)) (node (lf 12685107381) (lf 9445818464106941382832) (lf 3383707) (lf 12685107381)))) (node (node (node (lf 9798992004) (lf 1548465) (lf 2056371) (lf 125355600674856)) (node (lf 2293780) (lf 5704933395) (lf 210014909087806) (lf 2293780)) (node (lf 12483674284) (lf 16980353243) (lf 3473717) (lf 12483674284)) (node (lf 9002857884217955877012) (lf 1080992019110461608) (lf 3457381) (lf 9002857884217955877012))) (node (node (lf 11208302727) (lf 125358017388676) (lf 16712130775) (lf 131953610063926)) (node (lf 10773348923201055662084) (lf 1531270608053633044) (lf 3326211) (lf 10773348923201055662084)) (node (lf 7449485359) (lf 2883678) (lf 3350935) (lf 7449485359)) (node (lf 9076626847213796245654) (lf 132507057823917) (lf 3342703) (lf 9076626847213796245654))) (node (node (lf 14161240211) (lf 2687044) (lf 9445854497302812360920) (lf 131956831289446)) (node (lf 56628540153895) (lf 122610110881991) (lf 3326231) (lf 56628540153895)) (node (lf 11879702697) (lf 130307497435301) (lf 3342667) (lf 11879702697)) (node (lf 12819341499) (lf 132507192058063) (lf 3473785) (lf 12819341499))) (node (node (lf 1237015) (lf 15906480269) (lf 2072701) (lf 1237015)) (node (lf 1333091880732508196) (lf 104576584825608357357961242) (lf 3326247) (lf 1333091880732508196)) (node (lf 12282388627) (lf 9076870068535266394310) (lf 3178845) (lf 12282388627)) (node (lf 1548469) (lf 1007667) (lf 3506559) (lf 1548469)))) (node (node (node (lf 11074084997) (lf 1153025970829459632) (lf 9224480056518695862450) (lf 138549740404776)) (node (lf 12550627475) (lf 14430150867) (lf 17249050873) (lf 12550627475)) (node (lf 4094009381) (lf 1135028616763703500) (lf 3424567) (lf 4094009381)) (node (lf 30239992635415) (lf 68727060930661) (lf 3424615) (lf 30239992635415))) (node (node (lf 13356032135) (lf 6912925767) (lf 16577650871) (lf 125358553464916)) (node (lf 99517145063557) (lf 9003002018649834406084) (lf 3482023) (lf 99517145063557)) (node (lf 4228243471) (lf 194620404039779) (lf 3211591) (lf 4228243471)) (node (lf 101717107974313) (lf 139104127590573) (lf 3457393) (lf 101717107974313))) (node (node (lf 5704425491) (lf 1794255) (lf 9445854497302006923448) (lf 138554572243056)) (node (lf 10847144912193109417990) (lf 9076798002144061571222) (lf 3473689) (lf 10847144912193109417990)) (node (lf 16174686381) (lf 9003056068993060733092) (lf 3391829) (lf 16174686381)) (node (lf 16845856923) (lf 131957436039342) (lf 3219847) (lf 16845856923))) (node (node (lf 5838659591) (lf 5302181903) (lf 1711436586065690684) (lf 5838659591)) (node (lf 101716168319113) (lf 16846119067) (lf 3457321) (lf 101716168319113)) (node (lf 33538661720085) (lf 9076870068535266164902) (lf 3408225) (lf 33538661720085)) (node (lf 12685058221) (lf 1666398938913718322) (lf 1490998) (lf 12685058221)))) (node (node (node (lf 13221666949) (lf 6778691653) (lf 16712114357) (lf 126455917625396)) (node (lf 1351717) (lf 14430134419) (lf 3162371) (lf 1351717)) (node (lf 15906250925) (lf 778319) (lf 3359035) (lf 15906250925)) (node (lf 1396146124410372118) (lf 68727060930605) (lf 3178861) (lf 1396146124410372118))) (node (node (lf 18253725708) (lf 12027736550504854511622) (lf 3080313) (lf 138552693194836)) (node (lf 125906229436549) (lf 9003002017000365523092) (lf 3178765) (lf 125906229436549)) (node (lf 12819243183) (lf 59930162274341) (lf 3457353) (lf 12819243183)) (node (lf 136901614297257) (lf 7584211047) (lf 3391859) (lf 136901614297257))) (node (node (lf 10182981059645083369476) (lf 7315628109) (lf 8389615707) (lf 10182981059645083369476)) (node (lf 127005875314855) (lf 136903762043093) (lf 3277083) (lf 127005875314855)) (node (lf 3959857203) (lf 61029808136231) (lf 3539285) (lf 3959857203)) (node (lf 68723570810925) (lf 1657386792662171696) (lf 3441021) (lf 68723570810925))) (node (node (lf 10256777044238822162438) (lf 14966989007) (lf 9445872513900345131228) (lf 10256777044238822162438)) (node (lf 8560118009301034123400) (lf 8389369947) (lf 3195179) (lf 8560118009301034123400)) (node (lf 1387141674136010772) (lf 128108608659625) (lf 3514795) (lf 1387141674136010772)) (node (lf 1564735) (lf 2007251) (lf 1884262) (lf 1564735))))) (node (node (node (node (lf 1106053) (lf 12819292335) (lf 2023603) (lf 100066832859176)) (node (lf 18790662164) (lf 1728595) (lf 9445872510601273245884) (lf 18790662164)) (node (lf 1433773) (lf 68725718556749) (lf 3375413) (lf 1433773)) (node (lf 9002857885867424759972) (lf 132506789388457) (lf 3375461) (lf 9002857885867424759972))) (node (node (lf 4764917767) (lf 125907840311429) (lf 16443547829) (lf 117659958689846)) (node (lf 55528088969221) (lf 51132995510293) (lf 3260675) (lf 55528088969221)) (node (lf 1433647) (lf 23623090268) (lf 3309885) (lf 1433647)) (node (lf 7010591510958326464662) (lf 13429788191944442740780) (lf 3244399) (lf 7010591510958326464662))) (node (node (lf 14161191059) (lf 22012280900) (lf 141303956185305) (lf 131956697071716)) (node (lf 30239724216359) (lf 1540278906820018198) (lf 3277077) (lf 30239724216359)) (node (lf 3288703017) (lf 130307766132933) (lf 3244363) (lf 3288703017)) (node (lf 4228358203) (lf 7449927759) (lf 3408249) (lf 4228358203))) (node (node (lf 14295408773) (lf 15906480325) (lf 16980598971) (lf 14295408773)) (node (lf 1035923583082487942) (lf 8255152219) (lf 3211559) (lf 1035923583082487942)) (node (lf 12550840499) (lf 128108608413863) (lf 3490135) (lf 12550840499)) (node (lf 139100906021045) (lf 9445818463007429755056) (lf 3408255) (lf 139100906021045)))) (node (node (node (lf 2483200005) (lf 17248493745) (lf 1859795) (lf 126455112319016)) (node (lf 155035032051730) (lf 6107619411) (lf 210014908956734) (lf 155035032051730)) (node (lf 3288703013) (lf 14832804045) (lf 3506485) (lf 3288703013)) (node (lf 9002857885867424645268) (lf 1117024664621465768) (lf 3506533) (lf 9002857885867424645268))) (node (node (lf 13355786375) (lf 1630279) (lf 16712130743) (lf 136351656640566)) (node (lf 10773348927599370608644) (lf 1531274456545656852) (lf 3350935) (lf 10773348927599370608644)) (node (lf 4228243495) (lf 2883676) (lf 3547567) (lf 4228243495)) (node (lf 9076653869361651826838) (lf 139104396091597) (lf 3375473) (lf 9076653869361651826838))) (node (node (lf 7748434236364146507923) (lf 181425459019852) (lf 9445854497302812360888) (lf 136354877866086)) (node (lf 56628540203047) (lf 119311441649815) (lf 3375385) (lf 56628540203047)) (node (lf 16174686383) (lf 9003074085041039229124) (lf 3359055) (lf 16174686383)) (node (lf 16845873339) (lf 132507192058031) (lf 3506553) (lf 16845873339))) (node (node (lf 3691175955) (lf 1695823) (lf 68727732019293) (lf 3691175955)) (node (lf 162730472685604) (lf 14967087323) (lf 3375401) (lf 162730472685604)) (node (lf 12550824083) (lf 9076870068535266394278) (lf 3277149) (lf 12550824083)) (node (lf 16980091061) (lf 811091) (lf 3539327) (lf 16980091061)))) (node (node (node (lf 13221568645) (lf 1613893) (lf 16980582645) (lf 100067638165556)) (node (lf 14698111123) (lf 14698586323) (lf 17249050865) (lf 14698111123)) (node (lf 7315234853) (lf 1826911) (lf 3473719) (lf 7315234853)) (node (lf 34638307581975) (lf 62129722662989) (lf 3457383) (lf 34638307581975))) (node (node (lf 9195012228) (lf 5839052807) (lf 2039929) (lf 126458065109076)) (node (lf 125906229469349) (lf 8117540287063797563540) (lf 3514795) (lf 125906229469349)) (node (lf 7449600047) (lf 15504023779) (lf 3375433) (lf 7449600047)) (node (lf 136901614297269) (lf 1080994217999302828) (lf 3482023) (lf 136901614297269))) (node (node (lf 3556941829) (lf 14631420108) (lf 9445854496202495295672) (lf 138555109113976)) (node (lf 100617059377319) (lf 9076770979996205891734) (lf 3490073) (lf 100617059377319)) (node (lf 16174686377) (lf 9003074083391570215076) (lf 3424597) (lf 16174686377)) (node (lf 9224227824150620029082) (lf 131407076245678) (lf 3375485) (lf 9224227824150620029082))) (node (node (lf 5838921751) (lf 7449862223) (lf 1711436586065559612) (lf 5838921751)) (node (lf 6789194545579406164104) (lf 9224371956933029675162) (lf 3506473) (lf 6789194545579406164104)) (node (lf 1387141674136125476) (lf 9076870067985174806694) (lf 3440993) (lf 1387141674136125476)) (node (lf 139100905971885) (lf 2023669) (lf 1736788) (lf 139100905971885)))) (node (node (node (lf 13221798021) (lf 5704818693) (lf 16980549861) (lf 131953475846196)) (node (lf 29140078370853) (lf 14698569875) (lf 3187075) (lf 29140078370853)) (node (lf 12684992677) (lf 6376087639) (lf 3522875) (lf 12684992677)) (node (lf 1396149973036613654) (lf 68726792429645) (lf 3244397) (lf 1396149973036613654))) (node (node (lf 1543675923) (lf 127008023109831) (lf 3080313) (lf 125358687682646)) (node (lf 810742502202318980) (lf 9003002018649834291348) (lf 3260685) (lf 810742502202318980)) (node (lf 12819226791) (lf 1603340847750594628) (lf 3490121) (lf 12819226791)) (node (lf 12416622761) (lf 62129856897103) (lf 3424627) (lf 12416622761))) (node (node (lf 12147925139) (lf 6241755149) (lf 8389615675) (lf 12147925139)) (node (lf 127004935774343) (lf 14564376788) (lf 3293467) (lf 127004935774343)) (node (lf 3557187603) (lf 1612349146651181126) (lf 3359063) (lf 3557187603)) (node (lf 1423171021246464044) (lf 202317723713584) (lf 3506557) (lf 1423171021246464044))) (node (node (lf 118209782145171) (lf 16040730831) (lf 9445872513900345131196) (lf 118209782145171)) (node (lf 8560118009301034107016) (lf 68725718605909) (lf 3244331) (lf 8560118009301034107016)) (node (lf 103916265447589) (lf 136905372803303) (lf 3539297) (lf 103916265447589)) (node (lf 4228341815) (lf 2007219) (lf 1966192) (lf 4228341815))))) (node (node (node (node (lf 1204357) (lf 105015844192430) (lf 2056419) (lf 116559507521576)) (node (lf 18790662164) (lf 5839167571) (lf 7449862207) (lf 18790662164)) (node (lf 1532077) (lf 12839492372788973043788) (lf 3391797) (lf 1532077)) (node (lf 9002857885867424759956) (lf 136904835899561) (lf 3391845) (lf 9002857885867424759956))) (node (node (lf 4765048839) (lf 125908377182341) (lf 16443416757) (lf 125356540198966)) (node (lf 55528894341157) (lf 1531274456545771588) (lf 3293443) (lf 55528894341157)) (node (lf 3288719399) (lf 23623090268) (lf 3211583) (lf 3288719399)) (node (lf 9076653869361651925158) (lf 139104396091621) (lf 3260783) (lf 9076653869361651925158))) (node (node (lf 14161207443) (lf 22012280900) (lf 141303956054201) (lf 136354743648356)) (node (lf 56628003282983) (lf 1540282755446259734) (lf 3277079) (lf 56628003282983)) (node (lf 62125695672361) (lf 130307766132901) (lf 3260747) (lf 62125695672361)) (node (lf 4094124083) (lf 7449927727) (lf 3424633) (lf 4094124083))) (node (node (lf 14295670933) (lf 13758931085) (lf 16846119099) (lf 14295670933)) (node (lf 1384489) (lf 6376087635) (lf 3227943) (lf 1384489)) (node (lf 12148170899) (lf 127008828350631) (lf 3391835) (lf 12148170899)) (node (lf 16980091067) (lf 1007715) (lf 3441023) (lf 16980091067)))) (node (node (node (lf 4630683653) (lf 2105529) (lf 1859763) (lf 131952670539816)) (node (lf 155037179535378) (lf 5839151123) (lf 210014103650366) (lf 155037179535378)) (node (lf 4094042157) (lf 16980353237) (lf 3522869) (lf 4094042157)) (node (lf 1499191) (lf 1117024664621449384) (lf 3539301) (lf 1499191))) (node (node (lf 11208417415) (lf 5839118407) (lf 16577781975) (lf 138550679928886)) (node (lf 99517413531813) (lf 117112149942421) (lf 3416479) (lf 99517413531813)) (node (lf 3154436111) (lf 1859683) (lf 3178821) (lf 3154436111)) (node (lf 9076653868811560468630) (lf 139104396091565) (lf 3408241) (lf 9076653868811560468630))) (node (node (lf 1220629) (lf 1695949) (lf 9445854497302812229816) (lf 138553901154406)) (node (lf 56628540137479) (lf 9076798002144061571270) (lf 3408153) (lf 56628540137479)) (node (lf 11879686313) (lf 9003074085041039229092) (lf 3277139) (lf 11879686313)) (node (lf 16845889723) (lf 132507191861423) (lf 3539321) (lf 16845889723))) (node (node (lf 5838659603) (lf 6375989319) (lf 68726792364093) (lf 5838659603)) (node (lf 162730942472230) (lf 16846135515) (lf 3408169) (lf 162730942472230)) (node (lf 837769598330101906) (lf 8781695141208057757862) (lf 3318163) (lf 837769598330101906)) (node (lf 16980091053) (lf 811059) (lf 1376296) (lf 16980091053)))) (node (node (node (lf 13221601413) (lf 5704884293) (lf 16712114405) (lf 117659824472116)) (node (lf 119859250946194) (lf 14295916691) (lf 17249018097) (lf 119859250946194)) (node (lf 7315365933) (lf 778331) (lf 3506487) (lf 7315365933)) (node (lf 1396149973036711974) (lf 62129722662957) (lf 3506535) (lf 1396149973036711974))) (node (node (lf 1207006484530044932) (lf 6912794631) (lf 3080313) (lf 131955623329876)) (node (lf 125905424130181) (lf 9003002018649834406036) (lf 3547567) (lf 125905424130181)) (node (lf 91277957943850287122137102) (lf 1876069) (lf 3408201) (lf 91277957943850287122137102)) (node (lf 12416639145) (lf 1135039063399170220) (lf 3539313) (lf 12416639145))) (node (node (lf 5704425477) (lf 6241755205) (lf 2056315) (lf 5704425477)) (node (lf 127005338443943) (lf 9076798002144061472918) (lf 3522841) (lf 127005338443943)) (node (lf 1466419) (lf 9003074085041038983332) (lf 3473749) (lf 1466419)) (node (lf 1548349) (lf 1974385) (lf 3391869) (lf 1548349))) (node (node (lf 47832446984211) (lf 7449731087) (lf 1711436585126035516) (lf 47832446984211)) (node (lf 8560118009301034123428) (lf 1810525) (lf 3522857) (lf 8560118009301034123428)) (node (lf 1387141674136125460) (lf 132506789404901) (lf 3473761) (lf 1387141674136125460)) (node (lf 16980091061) (lf 2056437) (lf 1753174) (lf 16980091061)))) (node (node (node (lf 1105927) (lf 6778560517) (lf 16980549845) (lf 136351522422836)) (node (lf 55528357437477) (lf 981902380739747986) (lf 3195139) (lf 55528357437477)) (node (lf 15906218149) (lf 6376054863) (lf 3178813) (lf 15906218149)) (node (lf 11437260579116744491030) (lf 68726792429613) (lf 3309933) (lf 11437260579116744491030))) (node (node (lf 1812111379) (lf 127008023044231) (lf 3080313) (lf 136353804124246)) (node (lf 1026915284316102788) (lf 1761367) (lf 3211535) (lf 1026915284316102788)) (node (lf 16040452263) (lf 1603340847750594596) (lf 3539273) (lf 16040452263)) (node (lf 16711622837) (lf 62129856897071) (lf 3506547) (lf 16711622837))) (node (node (lf 14295408787) (lf 14027432133) (lf 1007707) (lf 14295408787)) (node (lf 127005875364007) (lf 16644776150) (lf 3178789) (lf 127005875364007)) (node (lf 3959873587) (lf 1612349146651181094) (lf 3408215) (lf 3959873587)) (node (lf 1423205656064114732) (lf 202317723697200) (lf 3539325) (lf 1423205656064114732))) (node (node (lf 118209782145159) (lf 14966972615) (lf 9445872513900345000124) (lf 118209782145159)) (node (lf 483373) (lf 6241820749) (lf 3309867) (lf 483373)) (node (lf 101716973625493) (lf 132506789404841) (lf 3195235) (lf 101716973625493)) (node (lf 4228309039) (lf 2056439) (lf 2031736) (lf 4228309039))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x120a32bc2330581 0x10140d64659861e 0x17242ba41a5834a 0x63232dc4d1035b) (w 0x6a20c1c18307fa 0x2cc0c1418d82c6 0x1164246465d80c6 0x198614382c28cbf)) (q (w 0x198e23883e9054d 0x161a332c3e90919 0x19a62d786678bb2 0x133425c855d058d) (w 0xfdc240466b8112 0x1640bb4481890a 0x1572336c159090b 0x19c629a866f8bc6))) (q (q (w 0x145c1b083ef0335 0x159425984b50b2a 0x8cc06582c70ac6 0x19ce2f185108967) (w 0x2140cc8675899a 0x175a33bc05902b2 0x19ee2b986798bb2 0xc0c33ec32708e2)) (q (w 0xfe41ab467f873a 0x3140cb435186a2 0x13f4055810303fe 0x128424e84a309be) (w 0xdb21abc0030936 0x212340c405081e 0xeec245468380ea 0x1a1e33784cc8d0b)))) (q (q (q (w 0x2a344c3f10585 0xadc00d805f80be 0xfec15a468b8566 0x102415b42b5857a) (w 0xfee20f847b057b 0x1782346c1590331 0x100c16b468f8bc6 0x19e42d742d185a2)) (q (w 0x1a461ec847105af 0x1a4e25c85e1091d 0x18dc31d83a70c65 0x1a5e1ff847a8d2b) (w 0x10ec2f085e30b85 0x12c42e3843c8d33 0x178c2a8469b8aea 0xfd4229469d8aba))) (q (q (w 0x178c2b8445388aa 0xcac34fc5e108ab 0x1a8e34e82aa8d43 0x16e625c85b907e5) (w 0x1422352c4150895 0x15c419545098b92 0x16542da85628d4f 0x1aae1f683408d53)) (q (w 0x15cc356c5d90aa5 0x115622a855c8d5f 0x1a4c2b846b18582 0x15e62bd85788d27) (w 0x1552359c4590911 0xfa424445558b92 0xcb235bc2c10d6b 0x1ae62a984af0ae6))))) (q (q (q (q (w 0x1aee25785c50879 0xca235ec4590915 0x10140c343298632 0x1b060a7810a8d7f) (w 0x5640bc86bb0a0d 0x4cc09781968d77 0x4ce2888196825f 0x16b2361c15902f1)) (q (w 0x105431046c58bc6 0xe9c24046c78836 0x12a625484c88d93 0xcaa264c5d90b5d) (w 0x15bc2a4469b8d36 0x1b2e081824d09fe 0x61a366c42d089d 0x1b4603086cf82ce))) (q (q (w 0x1ada369c0610015 0x11fa139c27304ee 0x1ade210827783da 0x140608184ad0a01) (w 0x1b5628385d90b89 0xcaa36bc4650215 0x107c15b46d98632 0xc3412a46db861e)) (q (w 0x12b426543098612 0x1b762ec85068997 0x1b7e18883ad0901 0x1b862c585b50aad) (w 0xdca371c3410556 0x61a372c0db0862 0x19c0b186e783ee 0x1ae415646e9883e)))) (q (q (q (w 0x15662bd85588d73 0x1642375c3910901 0x117c24645918bc6 0x1bb61f5848c88bf) (w 0x952377c46305e9 0xfc415546f18616 0x13fe27f81028de7 0xbd22f0c6c50bc1)) (q (w 0x3f204ac29d012a 0x6aa0a7c14f015e 0x1084373429d8866 0x14242ed46c582c6) (w 0x1a2e184868a8a13 0x11d2373c5c90bb5 0x1a436945098a12 0x1bd622c84728da7))) (q (q (w 0x13ba37bc2930d15 0x104a37cc5070bb2 0xc64160446788ce 0x1bf625c855d0df7) (w 0x1bfe01986f70481 0x179c380c5c90ac1 0x172429c47038582 0x924383c5750e0b)) (q (w 0x172428947098656 0x12340cb85138bce 0x1c362e084a08e17 0xeda387c00309fa) (w 0x1c461a68353023e 0xedc08d811f01f9 0x16c42e484f08e27 0x1c5e17b82ba8e2b)))))) (q (q (q (q (q (w 0x934001870d0a89 0x1c6633d84748e1b 0x89c388471b865a 0x1c7e0ac81748e3b) (w 0x1542390c1630311 0x176429b46fd8dfa 0x12e409947238aa6 0x1c961f781968267)) (q (w 0x42a393c159032d 0x1bc20f3c1e703f2 0x118c04a41f98622 0x12ae25684aa812b) (w 0x1502026c1670099 0xdc12684bb0ba2 0xa9c1f6833c895b 0x161e25785530b0e))) (q (q (w 0x104a378c05d0015 0x15e4191472982d2 0x15ec2b2472b8bd6 0x1b3a397c5170e5b) (w 0x28c07546cf80ba 0x1cce0b4810a8e63 0x104a39ac45908e1 0xb74225473788c6)) (q (w 0x106c0df844c8e73 0x1cf605183428e77 0xc9a33dc67b0659 0x1c6419346b18d62) (w 0x106416d844a8e33 0x12c42ba832a8e7f 0x8b438447418a72 0x1cbe397819a8e87)))) (q (q (q (w 0x1d1603a8159058e 0x1d123a1c3190e85 0x15ec29e47458632 0x135e25b84d68e8f) (w 0x106c2f847498116 0x1d3610d82a68e97 0x176a3a7c1c30899 0x11c415685558aaa)) (q (w 0xd3c1a98391042a 0x128c25080028ea3 0x128e38781028943 0xaa2387c4170699) (w 0x84a37ec2870dfa 0xcb23a9c13d0272 0x13443aac4b10aea 0x86c35c44d18116))) (q (q (w 0x1d6610d82468eaf 0x1862233c29908cd 0x86c313475b8436 0x1d7e12c84708ebb) (w 0x6a23b0c0190de1 0x612399c0df0e66 0x6b4278476382c6 0x13c625b84f6835b)) (q (w 0x2a27bc4b70a31 0x35c085451982ce 0x1d563aa85388ecb 0x8b418087678492) (w 0x1dae02c86c28ed3 0x143a33dc67b08e1 0x99411444b7896e 0x1c860da87208a1f))))) (q (q (q (q (w 0xcf227ec4fd0205 0x1514126476d87ce 0x7cc0f1810a8a8b 0xa9c1f484748edf) (w 0x1dc625785530bae 0x15dc2d9c5b50b65 0x1adc205818a8ee7 0x141c2ec84ce8eeb)) (q (w 0x1de633385368eef 0x154c379c6f302f1 0x22c26784af0a0e 0x141e33384ee895f) (w 0x61a2a9c019030d 0x1640bc477b823a 0x1054249874e8efb 0x14ee2da853a8e9f))) (q (q (w 0x1240b7477f89a6 0x1dfe3bf808a8093 0x1d3a3c0c7230555 0x1d8a3a7c3650852) (w 0x5240774783836a 0x14f425a84f50f0b 0x13d606186030492 0x13d402c877f0491)) (q (w 0x8b4249844d037e 0x1d3c20a83650852 0x1e1e0da818c89eb 0x11323c4c3b3069d) (w 0x10a40dc878b8926 0x112a3c6c41506ca 0x1e46164878f8926 0x1e2e20a84290f15)))) (q (q (q (w 0x12417ac1f905e9 0xcc0718109037e 0x954231841308c6 0x111c2fe83e1075a) (w 0x8f41b484290596 0xcc0718139082a 0x1d3c27a878d0f16 0x22209cc36506ce)) (q (w 0x6760ce83678cea 0xd9421481390f1d 0x10a420a8791082a 0x126c001413986ca) (w 0x28c25743ad893a 0x192424dc0590436 0x1b1c0518648893b 0x4e430044af882e))) (q (q (w 0x7ac0c341398ed2 0x6fc042804f09eb 0x133428b819b02ae 0x15742b284b9096a) (w 0x8b43178075058a 0x61a25ac2870186 0x6d43b787830ec2 0x12d401980df02c6)) (q (w 0x141225ac1390c82 0x1d43b582c50cde 0x16d42794517850e 0x18ba2b2c4d309e7) (w 0x145e11685170372 0x1d434186870589 0x8b40dc862f050e 0x188402c81390c82))))))) (q (q (q (q (q (q (w 0xb7422844b5896a 0xd9421484b50e9f 0xb1225ac1390542 0x1d40ac872f8e5e) (w 0x7ec18c848c8ec3 0xfac042806b0352 0x133428285e70efa 0x15742b084b90962)) (q (w 0x12bc28b86fb00b2 0x1d8431780db0c26 0xa1c25a83fd0d8e 0x30c214822d0c82) (w 0xc6435844af8272 0x17dc1438301045a 0x222257c4af0272 0x149c10044b180e2))) (q (q (w 0x1ce424984ae896b 0xa8409c84af082a 0x5e209cc3650852 0x145e04584af8eee) (w 0xd4a293c1590335 0xb6c37b4561844e 0x1ac6019841b047a 0x1ac437bc7430bed)) (q (w 0x1bee29a82488d63 0x1ac609c86b10be9 0x22a09cc1390be9 0x28c076473980aa) (w 0x12e4288819a8e87 0x1064019868a8973 0x4e411e829305b6 0x1a2e01982408a23)))) (q (q (q (w 0x30c28887450bed 0x1bfa288c5f3045a 0x1a2e20c868b05b6 0x1d0222ac4550655) (w 0x1bda37fc2490632 0x10a40dc845105b6 0x144409c841906ca 0x1bde18c86088a23)) (q (w 0x1d0614b816b0825 0x8b428886ff0c2d 0x15f2288c23d0d62 0x1ac6193804f0e92) (w 0x4e609c85110d15 0x11c21f1c49107c5 0x74420945118726 0x76c239468b83a6))) (q (q (w 0x177428846ff8736 0x12242f083da8e8b 0x1d861e181430e93 0x1da620d81b50899) (w 0xad23bec265069d 0x1c54077478b842a 0x1e3e14982b88f1b 0xcfa3c8c5e30b09)) (q (w 0x1e560bc879387de 0x1e5e20c82db08a1 0x6123ccc23d05b9 0xffc202847d068e) (w 0xd1e20d8453089e 0xdc23cdc3bb0911 0x1e762148379066a 0x1e0a3cfc6e70b11))))) (q (q (q (q (w 0xaaa2a9c1630aa6 0x1f400546ab8d56 0x1e8e1f384708f43 0x1a76330869d0551) (w 0x1e9629e857b0b2d 0x41c0b280bf0309 0xc401981aa8f4f 0x1eae14083d28f53)) (q (w 0x1eb61e283c70d95 0xdb2338c671048d 0x17242d847af866a 0x1ec61f3835c8b63) (w 0xcf22c4c5c90b11 0x16d42ca46e18dc2 0x1ece1c984728b2b 0x6aa3dac22d06e9))) (q (q (w 0x6aa3dbc2d506ca 0x162a3dcc0c300d6 0x105c228458b8b6a 0x1ef621483790f77) (w 0x92c1ef85b10a71 0x16c606f81a68a73 0x10dc23a86e70b8d 0x197a373c4590b8f)) (q (w 0xe9c23e47bf8d32 0xd043c8855c8f83 0xcc4119821b058a 0x1e4601683708abb) (w 0x14f62bd853d0491 0x61216bc2d707bd 0x92a3e1c3f9081e 0x103c0c447c5842a)))) (q (q (q (w 0x12ac00147c787f2 0xddc21783708957 0x3840d547c9866a 0x109405d81888f97) (w 0x1f3e09f81a68f9b 0x58c0c6813d0355 0x1f46198835e827b 0x6322d8c4310b61)) (q (w 0x1dec0c447d38862 0x175c26483da8ef7 0x175e0a486368993 0x164a3eac02f034d) (w 0xa1c34e45938b92 0x1f5e10d86488d3b 0x1e1a3c1c41b0f05 0x10ac39f4787885a))) (q (q (w 0x1c8620d87208e7f 0x1da2024c1d10091 0x10ac3cb41d1885a 0x53e0de814e8ed3) (w 0x154a3c4c41d0f11 0x108c2b04553836a 0x1cce21887328ac3 0x1c72139c31f04e5)) (q (w 0x52429c471d8846 0x129e25380028f2f 0xa24fc49f0005 0x130c0204003894a) (w 0x129627c81028083 0x4da081c4fb0205 0x146c0e441378a06 0x72628e81c88987)))))) (q (q (q (q (q (w 0x93227cc5410499 0x151c12644fb8a86 0x146e2a4824c8a07 0x9e2126c54b0499) (w 0x153c14842798a9a 0x14762b382ea8523 0xcca175c56905d5 0x160c19945418b02)) (q (w 0xcce2bf83328a87 0xfca2a3c5bb07e5 0x16fc1f945498b7a 0x1062f1804087e7) (w 0x9e2261c5e30985 0x176428e42798bc6 0x151e2ec85468a3b 0x152209bc5b5026d))) (q (q (w 0x15ec26a45498b92 0x130629684c089ab 0x12920e4c52d0391 0x174427c44a58ba2) (w 0x127e2e9849e89f3 0x13ea081c5d30205 0x174c19944fb8ba6 0x13862e084e08667)) (q (w 0x1502273c5c109cd 0x16a42d3452d8b82 0x12f62d484bc8a83 0x140a001c5a90005) (w 0x15bc26e45038b52 0x14c62b7853089bb 0x146a253c56f094d 0x14ac275451b8ade)))) (q (q (q (w 0x14ae20d855289d7 0x1e522a5c7330349 0xe441aa454d8146 0xae417b840d08ee) (w 0x128a206c423056a 0x5dc050815d02b6 0x1e4c0ba447782f6 0x177c2ed84b70b12)) (q (w 0x128e051839308e6 0x36c2a7c43106e1 0xed4090847e8aa7 0x10e436a81768acf) (w 0x8cc30d443982b2 0xa3c11a84a08ad3 0x11ea2b7c2c3058e 0x1c541ef45678ace))) (q (q (w 0xcfa2bdc14901e2 0x5d41f3850b0b16 0xfac1c980a30946 0x1ac16a44a38946) (w 0x160611682488aff 0x5942c1c0190309 0x1e8c19f45a78f4e 0x92a2d4c6670cf2)) (q (w 0x92a2dac63b0fae 0x1d5412545bb8436 0x60c04d83408b7b 0xab4153804f07da) (w 0x170608f83b48b7f 0x16fe35686670b7d 0x6142e4c2690b81 0xffc202847d08fe))))) (q (q (q (q (w 0x11fc08d86d68ba3 0xb6c227411b8902 0x2fa2e9c42b0832 0x6140c38019023e) (w 0x47e240847f0816 0x169e0b285a7030d 0x3c22ecc06d0941 0x22c02781830136)) (q (w 0x135c27881ed0bae 0x18e41eb84410b9e 0xee41c786808bc7 0x18d427e84610916) (w 0x65406284a10316 0x27c05280c30196 0x3bc038803d0136 0x39c027808901e2))) (q (q (w 0x173c27884d70c66 0xf5c22085c30d1e 0xc5c22f438f8c72 0x135c1c7808a88bf) (w 0x108431c84410b9e 0xe3e2f181b10c46 0x1f422f1c39507b1 0x65407746d58196)) (q (w 0x1b438646d78112 0xf5c2eb838e8e2b 0xf74243832a871f 0xe3e0fb838e890f) (w 0x121a2ebc4d70b6d 0x17342bc85cb0b66 0x13c426b86d6890f 0x1ec00184c68daf)))) (q (q (q (w 0x15c0298023098f 0x135c045808901de 0x121c220473389e2 0x146c2cf83a4890f) (w 0x14c03884aa8eab 0x1e56045808900ae 0x1e8e03680530109 0xcac17f831b0499)) (q (w 0x15e422f8795065a 0x170c2e684d70d1e 0x117a3d3c4410b9e 0x1f5e17c83170e56) (w 0x1f6603681610331 0x1cce22087330b9d 0x11043edc4f30b95 0x1f7617c82a68883))) (q (q (w 0x1f7e17c8317064d 0xe3c24387a70e65 0x3ac3dc8084871f 0x1d8a243c09b009e) (w 0xe3c2ff47338362 0x1e9e00184c4871f 0x1f64006805b00e2 0x1b5c045808901e2)) (q (w 0x1ee627884d709ee 0x6c43b18487030d 0x13e42b58306890f 0x9d43f0c2e10ad7) (w 0xcac1ef83dd04b6 0x172c2bc85b3065a 0x1f8e150846b0b9a 0x121e2198163090d)))))))) (q (q (q (q (q (q (q (w 0x1f8e1c787e3087d 0x9940c5801d0455 0x11fc24082bb0816 0xa4c210830f00ce) (w 0x1ee429f824a8fcb 0xaec10a82a102e2 0xa4c187842100ce 0xc3c03382b68fcf)) (q (w 0x83c37447e98842 0x18fc3f3862d0fca 0xf7a1c7c7e3071e 0x1ba612580f10676) (w 0x65a1c7c1f7071d 0x3240cd47e387d6 0x176603885d88fcb 0xcb410a804f0e2d))) (q (q (w 0xe3a3f3c24b0116 0xe4c19e438f8292 0x1fb6180832c8fd7 0x7723d9c4590f65) (w 0x18023f7c4a50a3e 0xe3c2e685790fda 0x1ba431947f1887e 0x1d1c2e784f10fe2)) (q (w 0x172c2d981490b9a 0x135c3f347f1887e 0x17342bc87470b9e 0x1fc41498427087e) (w 0x17343a386e88fcf 0x172c2d985cf09e2 0x117423a46e9887e 0x18f40a486e88fe3)))) (q (q (q (w 0x19e439a46e98fce 0x1fce1c987348fcf 0x19541c982d70c8e 0x1ba41c786470292) (w 0x1fd603f87a085af 0x19c15d82150a71 0xc0431c84270526 0xe4c0a482d705ee)) (q (w 0x1ba4323863f0caa 0x4ac24542d7871e 0x4ac247438f8252 0x1e5412645398252) (w 0x1ba60d886c48c8f 0x135c044802301d9 0x166c1d147f789e2 0xe3a3fcc11109f2))) (q (q (w 0x1f8e09481270fc6 0x61a3fdc00f0685 0x2223fec1630362 0x3c04547ff89ae) (w 0x1ec265824c9003 0x122a265c5cf0fee 0x15e419648038792 0x16a402c43f0b9a)) (q (w 0x941b047a78f4e 0x4ac09387d0900f 0x202602b808a8fa3 0x9bc405c27506b9) (w 0x201e0118806901b 0x224407c4d70b9d 0xcc419e4811887a 0x1fee05287fa9027))))) (q (q (q (q (w 0x6c421081ed0ec5 0x18bc24a862a902b 0x95c12d8342902f 0x15b402983069033) (w 0xc1e2a285030942 0x8401d825d0959 0x12b601e80a5098e 0xf425688190995)) (q (w 0xc6c0a280890116 0x173c26084d705c2 0x51621f85c50cce 0x69a0c6c1b10319) (w 0x51419544ad8362 0x10fc2e68579100a 0x200438a87fe828b 0x1fdc40c87f90686))) (q (q (w 0x97401b44cb89ae 0x12fc25d80390076 0x1c4036849f075a 0x132c08680a50112) (w 0x130426b82e10636 0xb5c0a287e30656 0x199c2e784f7100a 0x15e42e1868f0b8a)) (q (w 0x123201cc43f0b9a 0x7ac0c1414588c2 0xcf2170c1b104bb 0x203c21f44bb84b6) (w 0x132e2108774897f 0xea2b6c2930575 0x8426284bd006e 0x22c01e87a700b6)))) (q (q (q (w 0xc0408680a50112 0x173c26084d70606 0x12a403d4021887e 0xd0419880d309d2) (w 0x22c01e87a71002 0x13c426b80ed0112 0x11641c785c50cce 0x173c3fb85c30d1e)) (q (w 0xc6c1954037887e 0x32c0ca88028077 0x168c0768089006e 0x5c4010803b09f6) (w 0x135c17d83030602 0x17342bc85cf09e2 0x11642e1868f071e 0xce42dc4021887e))) (q (q (w 0x1db4239403788da 0x1ee01e87a680b7 0xe219cc01d0015 0x8616b88050042) (w 0x17e201cc00d01d9 0x29407840218042 0x22c011807a88db 0x212254c0ef0112)) (q (w 0x12fc04244bd89aa 0x110622080ee8983 0x26c21f87db01e1 0x13ee3a385cc898b) (w 0x12a238ac43f0496 0x173c26b84f108da 0x11b60108171087a 0xb8440b84cb0c5d)))))) (q (q (q (q (q (w 0x22c02784c503d6 0x8416b84bf05ee 0x13f2170c46d0602 0xe8c19e83e70986) (w 0x3140c9808f03c2 0x3c407782a5013e 0x167436b80890116 0xc25084db0a46)) (q (w 0x199c25888090f46 0x17142e184d709e2 0xbe4170843d0b9e 0x5c4236830105fe) (w 0xaea001c02105ae 0x12320f0c29300ce 0x86c2de42a583f6 0xf22001c00308da))) (q (q (w 0x118424542d78b4a 0x10f42ca85ca85c3 0x121c3dc86268747 0x13c426b817103d6) (w 0x173c236c4270542 0x167c1d044a9887e 0x12a431944bf8a36 0x10fc2e685790fda)) (q (w 0x130e2d583c88953 0x1e5412682ff0659 0x11b431987df098b 0x7b424386270076) (w 0x192421084f109ae 0x17342bc85cf0952 0xe0108003087e 0x861e680df06d9)))) (q (q (q (w 0x17da236c0670ff9 0x81410940038006 0xcac383824a890f 0x134c29d824a8953) (w 0x148e11e837489b7 0x32c1a0850701d9 0xc2ff45078662 0x109c0f5846c8007)) (q (w 0x1b5e0ff84fe88db 0x8aa383c3b90911 0x1db615b82b904c6 0x1e543bac6750fb1) (w 0x1e8e2a2824d0942 0x146a3dcc56501d9 0x15123edc31b062e 0x2223efc31b062e))) (q (q (w 0x1dd62ec84a10eea 0x16ea3eec2890fb9 0x57c0cb85150a76 0x141c052877509fa) (w 0x2960ce80710436 0x292099c13309d9 0x27e10d8507013e 0x176405687b90111)) (q (w 0x9c434940a589c2 0x1e8c3ef87090656 0x1f5c10e82170eea 0xae417b86b082bf) (w 0x67614982db0566 0x141e14982db056d 0x91c044822d0afd 0x134c29d82488aff))))) (q (q (q (q (w 0x8b403586938112 0xa4c16d82cf05a6 0x159404446b18856 0x1dd618083268acb) (w 0x125c3d1c5d30be9 0x199c35547b9837e 0x13c04584cf0d5a 0x1aae3b187fd0136)) (q (w 0x6fc20d821b03d6 0x54c0a6810a8faf 0x17e43eb85f282a7 0x32c04f47b98f72) (w 0x63c10385fb024a 0x17e40a9821303f6 0x7ac07385a70bea 0x11341be85d30f72))) (q (q (w 0x10ac20d81bf092e 0x8b416c409f8006 0x91c208812580d6 0x133c29b81870112) (w 0x86c35c85bf009e 0x169e180862e840f 0x17e410d82070d56 0xc6c26b86468d57)) (q (w 0xbfc2da84a90a7e 0x86c10382f90602 0x57c0c885b8840f 0x1e5425882a30a86) (w 0x15c426b80890116 0xc042de832d0afa 0x1aac103864908b2 0xd642fa81eb0963)))) (q (q (q (w 0x1ac40df842b0836 0x1ea2dac0030926 0x22404588070ff6 0x16b426b86670b22) (w 0xcc41ec85b70b5e 0x18ec31a83bb0726 0x1222323c6370c66 0xe6c052868f0fbe)) (q (w 0x1a4410e82170ae2 0x116418085bd065a 0x32c32286490776 0x5c435584b1040e) (w 0x16d432381eb014b 0x106c0b884930d62 0x27c00181bf0856 0xc0df87a2840f))) (q (q (w 0xb6420881868963 0x224045806b009e 0xcb4116857d09ae 0x29408f82f70ece) (w 0x174c25881eb01ce 0x6fc215841b040e 0x141a052c09f0006 0x81e20d82f700ce)) (q (w 0x15d426b87050afd 0x85410383270afa 0x106c14982db033a 0x1e9a0cec3150856) (w 0x224045803d004a 0x86c10f857d09ae 0x5c4254832b0e12 0x7740fe815e840f))))))) (q (q (q (q (q (q (w 0x12843fe85210c4e 0x22c01e8025009e 0xe6c0eb84d70112 0x19f438c821d0afa) (w 0xc04254832b0e12 0x1914319864908b2 0x5c4249819d040e 0x12a20afc3150836)) (q (w 0x55c2a4419d8436 0xa8c25581870a86 0x22c01e8025009e 0x15d40eb84d70112) (w 0x1c2438c821d0afa 0x116418084a90656 0x11f20cec19d0c92 0x61c0c1840b0b92))) (q (q (w 0x15f426b808b009e 0x7b408f82f7064e 0xe2c2588359033a 0x29418a815f089a) (w 0x106c07381bf013e 0x1dc2001c0030856 0x161a04fc5bf03ae 0x11c2052c3010726)) (q (w 0x4fc071415f88b6 0xaa20cec37106d6 0x61a0eec3270d5e 0x1a7c24442078b06) (w 0xc2fb42a3864e 0xe4c22c867a8007 0x11f611682ce88b7 0x912258c2650455)))) (q (q (q (w 0x20341954245845a 0x16342ac82a68a93 0x160e067819a8aff 0x13fc27e84a70bb2) (w 0x16d6023829e8b0f 0x17261dd84590d21 0x191e1dd84590e91 0x11ea33dc4190571)) (q (w 0xd142b34691874e 0x1aae21887ca8acf 0x1c22358c02b0f21 0x124c22747198466) (w 0x8c41ae4749882a 0x1dcc19643bd877a 0xd2405f477187ba 0x1dec05f4791803a))) (q (q (w 0x2e41a740bf8312 0x10a422647a38756 0x10a41be844c8f73 0xdac09c836c8f97) (w 0x1f5e19a834e8273 0x1c3a3f1c3830899 0x1f3a3fbc379066a 0xa4c16a47cf8282)) (q (w 0x1fee070879c8ff3 0x58c21687d50f0d 0x1f8e24887e28fab 0x4e2072c02f01c9) (w 0x1ffe2148379066a 0x200621483790899 0x12222e9c4930ba5 0x1cc25548038782))))) (q (q (q (q (w 0x1514126856f00de 0x8bc13982789013 0x9ce347866f0782 0x1134229841905b9) (w 0x2036354835c84f3 0x1a5c3f14817858e 0x1faa34bc417074e 0x1aa41b047e38662)) (q (w 0x17862f083d88d53 0x1b8a3f5c3bb0f36 0x1f3240cc3310436 0x1fc3fc481b80c6) (w 0x207e198833e903b 0x122a378c0630de1 0xb1234cc4590d32 0x19cc2e1482180ea))) (q (q (w 0x104a412c43b1047 0x5da413c417066a 0x12f4286482982b2 0xacc00d82b6897b) (w 0xd82416c4191057 0xce21b0c5150b2a 0x20be0c1818702ce 0xaea418c1f108fd)) (q (w 0x124c13b482f905e 0x10ec27d824684ef 0x20ce21782d489f7 0xaea41ac1f10901) (w 0x107c32c48378696 0xe8e1d1835c8cb3 0x9fe169827f05a9 0x20e621582db05a5)))) (q (q (q (w 0x112a41dc1bf030d 0x98c15c483d8852 0xdf4225483f856e 0xde441e48418852) (w 0xb3c01882d2907b 0x210e215829305b6 0xb52422c3a7069d 0x19a41ec4847805e)) (q (w 0x21260be834e8cd3 0x1a4241dc41b1075 0xeec34c4691883a 0x213619a83529097) (w 0xeda3e0c41d0f81 0xe04228484f8242 0x214e350848e90a3 0x113242ac1fb035d))) (q (q (w 0xc8242bc4150922 0x36c0d542ed85da 0xc86128832090b3 0x75242dc1b3030d) (w 0x1a240cd40938126 0x1b060a586c090bb 0x91a42fc431034d 0x10c439448618466)) (q (w 0x7f40ff86ca8e53 0x219600e80bc90c7 0x101c1a7870f023a 0x12441d386c908f6) (w 0x11ee19a8552823b 0x1c3e0f884950901 0x219e14b80610099 0x19cc03a86890331)))))) (q (q (q (q (q (w 0x76c23a46898cde 0x11ee1bd847a90d3 0x138403c87e50155 0x21ae27f84fd094e) (w 0x1b9a2aec2870ab9 0x203c04546e785ee 0x37c3d7480f8876 0x1ad635a82c28f5f)) (q (w 0x208e21e88230335 0xa42436c2590485 0x144c24545038a06 0x116418c848890df) (w 0x21ce140824090e3 0x5a40d3487586da 0x10b40dd845090ef 0x1bae0eb86ea90f3))) (q (q (w 0x48e13581230769 0x11fa135c2f71061 0x10c43d743b5861e 0x209641287268f5f) (w 0xc44418c01d0451 0x1074240834f069a 0x1b7a188c7c1080e 0x106428346df83e2)) (q (w 0x1f060da87d48a0f 0x1b7a3eac2931071 0x109c0f046df892a 0x4e6214813883c3) (w 0x2072413c429104d 0x124434b481d8866 0x9de20d82768d2f 0x47a2e8c3f50ba1)))) (q (q (q (w 0x109c417411f8842 0x47620b811c905f 0x9ca3dbc4310f6d 0x10041b94273863e) (w 0xe0c08e431f86de 0xdbe0578814823b 0xdce17c82ff0499 0x12042658409106d)) (q (w 0x19c0fb830f08fe 0xaec00e84b0902b 0x1adc26584810812 0x107c187806703ee) (w 0x4d409980ea8997 0x3ae36a80cb0fa2 0x3c403803d094d 0x19cc0bc83410336))) (q (q (w 0x13bc27686dd0cce 0x32c051833102b2 0x3ac06584ff01da 0x3b2075c0a302b2) (w 0x1eb429641338196 0x45c09a81c509fa 0x17ac238865f0912 0x1cb433c85470a3a)) (q (w 0x1dc01f86610abe 0x1b5a01fc28702c2 0x11c432f8117038a 0x157c39686790bd6) (w 0x146c04682ea82c3 0x12942cd83a10782 0x122408b81c503fe 0x17ac26e84710cbe))))) (q (q (q (q (w 0x1cb438081610cf2 0xfc03a86610abe 0xfe10b821b050e 0x64425585430b71) (w 0x197c11a823300ee 0x19bc34782c10586 0x11d401f82a880ef 0x87403b85d50aa2)) (q (w 0xf2201fc2870436 0x14042d585430726 0x7140ff811707e6 0x11d411782330322) (w 0xb0c32f848908e2 0x19bc34785dd0582 0xfc15385510ab2 0x2a40bc403f850e))) (q (q (w 0x10b40dd844c80ef 0x58603a869c811b 0xc420c8c38910ad 0x12ca175c491074e) (w 0x14ec430431180ea 0xfce143874d0aae 0x12ce339866f10b9 0x232131c2631061)) (q (w 0x1a1c330451d8712 0x71c0cb452d810a 0x1c941af4197838a 0x4a609581290a87) (w 0xd2600e83490455 0x8cc1ae4547907e 0x1bc11c870c86bb 0xb12037c6610582)))) (q (q (q (w 0xe5419e459b8466 0x2b21cac3ed0432 0x4c41ee40ad821a 0xfa440145ab824e) (w 0x1536333854c8bab 0xf641ee81110ea9 0x1a76350879a8d0f 0x216a148c2e70521)) (q (w 0x124435242e782c6 0xe1c43c46a18856 0x1b5621486288d4b 0x147236bc87908a2) (w 0x13a4068451d8922 0x1a040d544e9894e 0x2ac25384e28e4b 0x147620a851c8fa3))) (q (q (w 0x90a401c0750a59 0x21bc3934837845e 0x20e606683c703fe 0x3da42bc0a302f1) (w 0x1f4242dc0fb0026 0x1f460ba8177001a 0x10bc06e823f06e1 0x21be10b870c90c3)) (q (w 0xd3a42cc43110b1 0xb412048319062 0x116418c803e805b 0x21ee0658726807f) (w 0x21a342c4590d09 0xe6c365487d80b2 0x7f408b80ea90ff 0x1b740ac887b02ea))))))))) (q (q (q (q (q (q (q (q (w 0xcfc27685910ce6 0xcc405184ef0cce 0x69c07281a881d7 0xfce10d83f281cb) (w 0xb1a276c0750965 0x6c114488180ea 0xf6e1c983da9107 0x21961a788650699)) (q (w 0x69a031c0630015 0x12843ef488587fa 0x138627084fc910f 0x22261fa84050309) (w 0xd72423c033108d 0x1a742b883e70b22 0xc64445c3bb0656 0x1eb617d87ac911b))) (q (q (w 0x164c40f80e906bd 0xfb41ae488f8cce 0x179c38085930cae 0x1d32380c31910e2) (w 0x1e6a2aac4710aaa 0x164c1ae47038e06 0x1e6c38185e707da 0x5d21aec2330776)) (q (w 0x1442c347038146 0x176427e487180aa 0x220618c88809123 0x5d2386c0510e19) (w 0xf14244489382b6 0x95c19648958636 0x12ec19648978496 0x32425044bb8432)))) (q (q (q (w 0x7c432c489989fa 0x11740ec84729137 0x84a44ec6cb08e7 0x11643cd489f83e2) (w 0xf7408883d89143 0x34408184e49147 0x229e1f3835e914b 0x77a454c3bb0f36)) (q (w 0xd7a252c4a50a3e 0xf7a455c12d026a 0x86c2df48ad822e 0xb9617285b8915f) (w 0x1be03782391015 0x151211cc2710d65 0x19bc14384a100de 0x9bc11c406f8b22))) (q (q (w 0x3c409380d28473 0xc6434d40d381da 0x120c22b848884df 0x3b405680ee9017) (w 0x3be02c880e815b 0x6a2458c0e106e1 0xa961ff8457054a 0x80e10182050215)) (q (w 0x9c41ec41a98352 0x44608880f09167 0xd5a0a2c1fd0289 0xd5e0518159013a) (w 0x22d623081c50919 0x22de0a3814309f9 0x1d52449c1d91125 0xddc1a6475584b2))))) (q (q (q (q (w 0x22ee1d980bc9173 0xb1245cc3351171 0x1a62162c079046a 0x1afa45ec131025a) (w 0xfac0ba46bf87ea 0x21361bd884c917f 0x187245fc8bf08e9 0x2d442648c180b2)) (q (w 0xa407a484d884a 0xefe1df83dc81eb 0x21ba461c13101a1 0x15c255486f843a) (w 0x21d41b8405380a6 0x1eac1b648758702 0x231e007824a918b 0x223422883810c35))) (q (q (w 0x1eaa464c2bf05ba 0x15e436c48cb8282 0x58c20d84f4919b 0x42c049808289eb) (w 0x7ec0d380d501b2 0x198439685eb0cbe 0xfdc05781a900d6 0x7ac17381830d7e)) (q (w 0x1ba432a8163057e 0x6a2049c319009e 0x24a173c1630ef6 0x1fba049c04f09ea) (w 0x11c40e28135022e 0xc0432f86b308ea 0xb743a4411788b2 0x17742f581170c42)))) (q (q (q (w 0xafc1508319119a 0x9bc049861f085a 0x4ec07a80828127 0x58c3b780d5034e) (w 0x3d602e8181085a 0x80a09dc26f0bfd 0x1f040414181815e 0x1e0c05782bf0406)) (q (w 0x3d602e82bf01ea 0x4f43b781810f05 0x10b427a80f50f0e 0x17ac45440f58276) (w 0x6062b1872d0b2a 0x42c0a8802d01f5 0x154c0a087ab0502 0x103c0d283810d02))) (q (q (w 0xb621681ab02d2 0x156434785dd022d 0x45e18082a90aa2 0x188428e88c90c39) (w 0xa8418c81170d8e 0x3d430f842d050e 0x1ee2049c26f0126 0x2c43c440f58702)) (q (w 0x6ec0d9861e8163 0xdb2049c26f0126 0x1aa44104117879a 0x9cc11786fa82a3) (w 0x13d61dd87b088eb 0x1982340c3b30215 0x115603a831908aa 0x1aa6049826f0c5a)))))) (q (q (q (q (q (w 0xd3a01fc301007d 0x1bee1a986c78a1e 0xca22bfc57f0681 0x1c02357c74d0d5e) (w 0x18bc31586290776 0x8cc1dd88168e03 0x193c32980750662 0x1922396c03f0632)) (q (w 0x1c043968783807e 0x1c0622883890702 0x24c15f82a105ba 0x2222396c6a90836) (w 0x1ba396c72d03d6 0x15c2c2830505fa 0xd042bf8073007a 0x18a4198855d1032))) (q (q (w 0x1afa037c21b050e 0x67a17ec04f03d6 0x218c275848b1186 0xc741cf839d049a) (w 0x20843308343045e 0x19bc347858b058a 0x15442ab83ef09ee 0xbf415586e30ab6)) (q (w 0x1bc03a855d08b2 0x86c214809b050e 0x193c03a855c80df 0x10a404d806f0c5e) (w 0x106c04980e70e02 0xafc16e872d0d52 0x1e0c313406f8542 0x114a037c09300de)))) (q (q (q (w 0x1b5a0cfc3890922 0x18ac44686290702 0xafc15082dd033e 0x10a442842fd8836) (w 0x15c11a8306863b 0xaac121883705fe 0x1ab429d874d0fba 0xc64330855f0ac6)) (q (w 0xbf410d828700ea 0x1bc23586a90126 0xd741f3881680af 0x190c18c83bb0466) (w 0xb740cf831d0c8a 0x1bc02b862700ea 0x106c04982bf0542 0x6c28740578d52))) (q (q (w 0x624037c353069e 0x2d43a78401080a 0xafc1508057070e 0x207a02bc6a90836) (w 0x2bc085419f8b0a 0x1dbc0c3818302ca 0x9dc1ff844c82cb 0x21fa17ec41b0926)) (q (w 0x1406043078732 0x166a060c11910ea 0xd0630d85690ce2 0xfd407c80c101f5) (w 0xfc30a40c187f2 0xfe02b86210126 0x1d1207cc6e1054d 0xa9c07c855907ce))))) (q (q (q (q (w 0x1d6c1a040f98726 0x124c07a42a7850e 0xfc20a82a70683 0xa9e02b826f0c3e) (w 0xd0e1398535106d 0x15c30a8075054d 0x9ac19142a78126 0x19bc226857107fe)) (q (w 0xe1c18c86610926 0xfc20a8075054e 0x15c30a826f0c3e 0x4c4245403f8126) (w 0x24e2d584e880af 0x19c2135c1bd007d 0x222153c2c5046a 0x8a4388439d89b6))) (q (q (w 0x9ac0e1861e8803 0x45a01fc26f007e 0x101c232810b0eca 0x136e1dc831e84d7) (w 0x1d62275c0db10e9 0x1ea4005450f8a6e 0x86c35186568aaf 0xe1c3dd455d850e)) (q (w 0x3e610d80f88ac7 0x7722b4c5730645 0x20322bfc301050e 0xd74119865707ce) (w 0x15fa1aec3bb0632 0x180402c857f8632 0x82443b4585807e 0x10b427542098d82)))) (q (q (q (w 0xe1c20b808c89d7 0x13ac35880c08b17 0xfe421681bb01b6 0x162c0dd838101ea) (w 0x166e20b844c8183 0x187e1c483810c95 0x200a310c2dd08a5 0x8b426d465780b2)) (q (w 0x19863c0824a89b7 0x1292270c4e10155 0x80c10946718226 0x1a8e0db8155075e) (w 0x161609d84930b09 0x187e30f808d0c51 0x147628e858b0c89 0x30428e855d0c3d))) (q (q (w 0x1a42060c415057e 0x157437e862705ee 0x113430f83ff0466 0xe2418c841501ea) (w 0x6ec366451d8c56 0xf643b9832a8abb 0x157616e855c8b17 0x147230fc3190cad)) (q (w 0xa1c18c835d0182 0x30630f805902e2 0x3d4060861f0c51 0xa8415f84150aba) (w 0xd7638381388183 0xfc2c281c30181 0x28c0758132807f 0x3ae05083568183))))))) (q (q (q (q (q (q (w 0x11343dc842d0c51 0x18a41bc862686af 0x163c27881328a3b 0x157619880a3067e) (w 0x161630c82870d5d 0x16432b875d0cc1 0x14c1b94619850e 0x16141a182a70cc2)) (q (w 0x186430a861d0eb6 0x6fc0dc837906fa 0xa8416e87490896 0x124c20a8287057e) (w 0x187c2f942a78632 0x161616e844e8687 0xa841a186198372 0x18762498415057e))) (q (q (w 0x180a2c2c1bf0b09 0x161430d86150622 0x124c18c82bf0542 0xa9c30e8619082a) (w 0xfc20a82bf0542 0x139c45b42a78926 0x1862273c0d301e2 0xd0a2c2c493082a)) (q (w 0x18521a1c2a7085a 0xc4618c861b0622 0xbdc02781610be5 0xc440f686b71076) (w 0x10a420283ff0926 0xd0c1538319085a 0x1d4027852c82c3 0x180c30281ed1076)))) (q (q (q (w 0xfc18c834302c2 0xfe153842d080a 0x3960d3875301c9 0x5860df81b90c29) (w 0x10741a688bb06a5 0xbe0178370854f 0x4ca188c41d1089 0xd0e051851509e6)) (q (w 0xdc2296c5ed1151 0xfc09d4615918a 0xdbe1b78202807f 0x11fa30cc77702f5) (w 0xf34085430b8616 0xebc20384650272 0x187e1d7810a8c3b 0x21ea32bc4310e49))) (q (q (w 0x30c26d43438686 0xbae1c182ea89b7 0xd721bbc3770fad 0x1a021aec40708ae) (w 0x79c23f848108ca 0xa9e11482a68cc3 0xba40484681800a 0xba604e81748123)) (q (w 0x75402582f1053d 0x20f2025c1690e52 0x109440a41d5882e 0xbc60df82fc853f) (w 0x1872010c4310041 0x107433042fd86fa 0x82610682088c3b 0x4a2106c4950d45))))) (q (q (q (q (w 0x102c1524129819a 0x19860518132854b 0xd2c41780050961 0x102c24184110576) (w 0x60c210830f030e 0x132a351c1f700ce 0x119430f429f853e 0x132e0f3847f0902)) (q (w 0x133230fc4f30cc1 0x2840bc44b98972 0x5441f7872e8cc3 0x1244420415180ea) (w 0x101c1fc847e87df 0x1abe05185168d53 0x188a2a6c6dd0a99 0x15f436c45858b0a))) (q (q (w 0x21235bc08b09ae 0xc3c41a46c18cb6 0x158400c82b48d9b 0xc641524019844e) (w 0x1b5e06f810a854b 0x1b8608a810d07bd 0xb2371c3810119 0x154a016c0db0376)) (q (w 0x13ae1c084eb0062 0xd0217ec2fd08fd 0xe542a243418386 0x9cc161856f051a) (w 0x5da146c66f0632 0x103c42f439582b6 0x8b41dc81fb06ea 0xb0c16386b50cca)))) (q (q (q (w 0x1bf6218866f0d1e 0x19941dc87b50581 0x135c34142c1891e 0x13a2380c43b0b9e) (w 0x136c35a44e9851e 0x13a226dc8810966 0x1a2425982c303fe 0x136a274c0750cde)) (q (w 0xc6403a866f0d1e 0x3d60e180f489b7 0x132a344c22304a9 0x9c416b470781be) (w 0xb1e16386b50ade 0x34a16bc0310349 0x1f1415d40d38146 0x882392c2c3050a))) (q (q (w 0x1e2c254452f8a5e 0x1adc02782bf05be 0xc6401f8639061e 0x4d4332472984de) (w 0x1cb616386b50586 0x1d16051809d10d5 0x12cc27480271101 0xc64259c0750cde)) (q (w 0x1d3603a881089d3 0x1ca43a7c4150681 0x84c187811a8eb3 0x6e437e80df03ce) (w 0x19940fd8493082a 0x1a3c18c866f0586 0x1c943bc828c83cf 0x10540f38627061e)))))) (q (q (q (q (q (w 0xc6435a83b90ffe 0x4d4163868f0cde 0xd6416186b50cca 0x79e337868f0632) (w 0x11fc20881ef0351 0x12a410a830f0576 0x10a420a81b9054a 0xd72152c3190926)) (q (w 0xc3c069847f0a3a 0x13c4152860503e2 0x10541ac832b0afa 0x127c27283190926) (w 0x1a3c0f3806b00e6 0x34e027805100aa 0x34e06985710db1 0x7c418782fd0e1d))) (q (q (w 0x1adc069872883cf 0x10a42c240d38eb2 0x1ca401f82bf01a6 0xd643cb84e881a7) (w 0x102415d82150d4e 0x7c4366847f0722 0x15420a804f061e 0x1cb2152c4930632)) (q (w 0x222163c66f0d1e 0xa9416382fd899a 0xc6403a805506b2 0xa9606986b70e52) (w 0x79e248841503cd 0xb1e24083910af5 0xa321aec1f10c6e 0xca42b985710cce)))) (q (q (q (w 0x18cc051835d05ee 0x18dc15f82dd03aa 0x10541a086070926 0x1d402a8729007e) (w 0x34e35b82a501a6 0xa9406982dd07dd 0x34e3948415057e 0x8d414788c70f4d)) (q (w 0x15c4337866b0586 0xc6419585750e0a 0x1cc463807a846b 0xcac2ba8705046a) (w 0x34c35b803f0632 0x1ee0ac874480e7 0x34e0ff80c50e4d 0x130a03cc0790fc9))) (q (q (w 0x80c2a542358a02 0xa9620e8376851b 0x208a042c4b90109 0x84a161c1590196) (w 0x12c21a0c155037a 0x7c41da435d800e 0xed61ff8377883e 0x17bc2fd855d0bf1)) (q (w 0xc3c0f3870f0722 0x6e410180e48987 0x11fc1d7840b0be6 0xc3c0f381f10e1e) (w 0x79e20f83b50986 0x79e0f3830f0239 0x22a1dac42d0da9 0xfb41b044c38c32))))) (q (q (q (q (w 0x5441f8872f0336 0xd8610a873c82a3 0x542274c4090565 0x546065823300ea) (w 0x1a0a280c0970131 0x101c42444af895e 0x1a4434b86c9023a 0x113a28ec383074e)) (q (w 0x17c22bac42d0372 0x13a423f4585853e 0x4d41e444e9883e 0xcd41c646198912) (w 0xe4404d835506a2 0x92c1ef80f1042a 0x14425543518292 0x12541a0438d80aa))) (q (q (w 0xd321a0c1ed06de 0x3c212fc26104be 0x17040c542618292 0xd2c0c5436f8906) (w 0x2ec11383548697 0x1934446865086ab 0x183a2e0c493092a 0xafc30686f71116)) (q (w 0x9bc2e0861103ce 0x18340a885fa8c1b 0x186c0a886028c1b 0x223431546038c1a) (w 0x10b40dc82788c1b 0x4ec0f3838b0c1a 0x180c13785c1057e 0x6e41c5835684f3)))) (q (q (q (w 0x9e4326862903ce 0x180c13785c1083e 0x9bc2e0829f0be2 0x9941b741e780e6) (w 0xad420484110cb2 0x1a8c0fb84470fd2 0x9e620f830f00ce 0x20b2052c21b0149)) (q (w 0x31444c429f85da 0xb343d4824085db 0xdb41b881ab0796 0xbb42ec819a86af) (w 0xdbe0ac805100aa 0xdb41b5803301c5 0x22409282488067 0x173c2e684d70e8e))) (q (q (w 0xebc0f7848081c7 0x7be1fa8884824b 0xebe42d803501f5 0x199c1fac21b1025) (w 0x1d4c0d344478a6e 0xcd436b83748b83 0xc6c1e0848e8c07 0x179444785e6891f)) (q (w 0xcc445083bb0c8e 0x76c17445e58726 0x9ae1bf826a85d3 0x183605d87c70ac1) (w 0x195a308c37906a5 0x41406f854b0282 0x54e0b481528a97 0x1c4a0b4c4970ae9)))))))) (q (q (q (q (q (q (q (w 0x6f40b24015802a 0x186e001860882cb 0xa922cdc3830b35 0x95c12142a5874e) (w 0x11f618a847c8c8f 0x15a618080a50ad1 0xc1a326c1fd05c1 0xe64331465183fe)) (q (w 0xbec0af4659842e 0x10fc3f385c482bf 0x199c3c980768cc7 0x142a054c0a90dba) (w 0xc1432c461f8c3e 0xef61de86ca860b 0xdc41b5813f07a5 0x13dc2ca852c827f))) (q (q (w 0x29428745158a2a 0x104c17982548a1f 0x127a296c335047a 0xd2433d459580a2) (w 0xd2620d8183107e 0x196636e8679117d 0x102413285670895 0xadc15a83fb0806)) (q (w 0xc0c19642b7883e 0xae62a382b887f7 0x166a201c159095d 0x10b40dc84af892e) (w 0xea61d4834c8a8f 0x22215cc2b90ed1 0xf4a067c0cf0972 0xa0c16844b9820a)))) (q (q (q (w 0xbc0ce42d18502 0x15962b28742805f 0x18422b3c0711021 0x1c0a2cdc417066a) (w 0x5ea308c1590c3e 0x222086c10f021a 0x155230fc32b0cb6 0x176c2c4833d07da)) (q (w 0x145442e433d8a22 0x195a0c0c0cb0302 0x1446166854b0f56 0xacc41584b10d99) (w 0x124c16d8293061e 0x13dc2c985428a2b 0xd4c13280148a87 0xd8a00ac0b7069e))) (q (q (w 0x84a132c2490f4a 0xe0c225415382a6 0x150c2f3444b892e 0x92a2a1c48b0bda) (w 0x136c17e454b8ef2 0x136e0a383de85fb 0xcb22aac4171001 0xa4c16745898d82)) (q (w 0x160a2c9c42b05b6 0x93c1904583900e 0x186630c848c8643 0xc6c24482710485) (w 0x9c618d83228487 0x196e19a837b10c1 0x6aa335c23f1065 0x1a5e219816b00fa))))) (q (q (q (q (w 0xb4c11683150e11 0x19402f42d385aa 0x1f54021800a85ab 0x1d1c3e246a79086) (w 0x22d410046b78b9a 0x116424686b3026a 0x15b2100c51b0a52 0x141a246c423044e)) (q (w 0xa4c16d882d0d4e 0x1a9e0a083d28a53 0x2c619a837b0161 0x5e00b82670451) (w 0x132114c0550b29 0x1360b181870346 0x37c3d78141035d 0x21cc2a741a38862))) (q (q (w 0x99e14d8009066a 0x58c0e581a1030d 0x1f4c0be86fa8343 0x1c21283350096) (w 0x11c14d82970812 0x684133836c808f 0xcd42188045008e 0x1f41204045884a)) (q (w 0xdb40d78281008f 0x104c0e780090a9e 0x10c419a8163008a 0x5fc037404b884a) (w 0x13403080430fa6 0x1a2c0e681cf0096 0xcd421880450826 0x62a022c42502c6)))) (q (q (q (w 0x2e41a7812100ba 0x58c19a80df0216 0x1a9a025c045084a 0x42c0bf834f0756) (w 0x10c0d181af0356 0xa04022842502c6 0xcd4025836d0a9e 0x4840c5404d8862)) (q (w 0x17621280b9069e 0x17408580470345 0x153c1b68281009a 0x10c400480450096) (w 0x1f32004c163066a 0x11621280bb00de 0x172023c13b0bed 0x58c19a80b900de))) (q (q (w 0x6d4023404b884a 0x3842a787a9008f 0x2c0b183350862 0x11c022404d8012) (w 0x1160b18335009a 0x952023c4250f45 0x104c14a86890752 0x90401881af039e)) (q (w 0x42c212816306d2 0x11419a8021008e 0x2a010c3cb0862 0x13607080478176) (w 0x13402ec5610015 0x841b8804d81c2 0x10c402283350012 0x2c05d805c8043)))))) (q (q (q (q (q (w 0xcd4026836c80bb 0x13621880450012 0x153c01881a30f55 0x58c19a805d01c2) (w 0x8402680450012 0x2402e4021809a 0x8fc4584045866a 0xf2c1db404d8862)) (q (w 0x62c1a7825503ca 0x2c00d8339044a 0xd4a00dc425066a 0x42c233801b008e) (w 0xdc41b580df0096 0x2421281630862 0xcd4010804d008a 0x45c23c83b68037))) (q (q (w 0xa64085841301be 0x8940c5825508ce 0x2ec1a9834f00de 0x58c218804b0016) (w 0x1340228009084a 0x8400d823d066a 0x6e14c87368013 0x58c34b881b0aad)) (q (w 0x241b284310362 0x1ea404181aa8043 0x1160b184310362 0x11e0e786c508d1) (w 0x104c023804300c5 0x6ac12082530b6a 0x58c19a885f0f52 0x10c40048365084a)))) (q (q (q (w 0x1dba010c1b10042 0x114368885f040a 0xd9421281630362 0x952004c0210012) (w 0x12341aa82ef04d2 0xc3415d4045884a 0x1f4433852d0446 0x1b4c20980450016)) (q (w 0x2411f823d0526 0x58c19a84310042 0x1f3c3014009884a 0x1dec0f1876f0043) (w 0x58c21881b10ffa 0xf4a022c009084a 0x1cca023c46904a6 0x1094101876f0172))) (q (q (w 0x3841ba81410097 0x12b400483350862 0x1760b1843101c2 0x10c43e9813d0095) (w 0x7a401040638362 0x2c10381e30ede 0x11402e80630086 0x10940b184310362)) (q (w 0x1fc35540098012 0x181c01f86088043 0x1eac08484688087 0x22e413182a4808b) (w 0x14640c3405d874e 0x18e0c184250176 0x1cd2041c3f10589 0x171433c864710da))))) (q (q (q (q (w 0x42e21b85cd0e8e 0x1b4209ec41507dd 0x1a4306417d884e 0x62e20b844a82ff) (w 0x132a025c2050095 0x105c28e41a1892a 0x6be1ff826a8347 0xd5a0e5c4190a29)) (q (w 0x1c406741cd8862 0x73e0738350819f 0x109442680b50d8d 0x45438f41e3866a) (w 0x173c25b81db0dea 0x171a08ac5c50cf2 0x125c39d41e58602 0xc641dd82a2840f))) (q (q (w 0x6c410181a6844b 0x71c0e2819884c7 0x99e0e0831c838f 0xd8a135c1150875) (w 0x1ad209ac12d026a 0x53c3b2428186b6 0x7320a7c1bd01f6 0x1420041cd81b6)) (q (w 0xcd409f819d049e 0xc6403a861e852b 0x1d418c8180852f 0xa24145886e8303) (w 0xa72162c2ad0552 0xc3c0f0429d82c6 0x185c19b800283c3 0x105c35242ef8936)))) (q (q (q (w 0xd461cd84da861b 0x21a1a9c317060d 0x1b2408f435580e2 0xd6e3b785f086af) (w 0x18c21b1c2570ebd 0xafc00142ef85de 0x1e6041807886cb 0x218a041c3630d95)) (q (w 0x2a1b4c6650baa 0x13d43cd43758cd6 0xeae0f585f08753 0x7b424983470ba1) (w 0x7c417543478e92 0x13c407580ec85d7 0x7f4036807109ee 0x10f441282c30b9e))) (q (q (w 0x4a409b40eb8196 0x7fc09783c7019a 0x4a639c85d8819b 0x6640e3812d0ce1) (w 0x5140ef412d8336 0x4b42ec85210fbe 0xaac15482570022 0x4be089817302b2)) (q (w 0xbdc23783610569 0x5ce0d885f0826f 0x17c2072c15301c9 0x7b41ab415388da) (w 0x6c624a81b10682 0x74c15d835d0a01 0x2641fb840905e6 0x74e211856c838f))))))) (q (q (q (q (q (q (w 0x12d2155c3030f59 0xa1c31e41038206 0xb0e180856903ba 0xeda179c49707a5) (w 0x105c2cd834f0446 0x88e05e8379066a 0x1cea1a0c3d30065 0x17434843578926)) (q (w 0x68a058c0b1035e 0xde40f1405d80ba 0x6be02a870c8347 0x1720f1c7230559) (w 0xb5c3fd405d882e 0x9a43fb40e181c2 0xcd400c871d044e 0x1443e8401986f2))) (q (q (w 0x13ac016422782ee 0x10a40238740805b 0x41c0828335082e 0x2192134c0090446) (w 0x48404c42d7876e 0x12dc35686f28133 0xb2090c5b70b5e 0x36c186847b0a22)) (q (w 0xc361bc83350376 0xce40b5829b104d 0xce61bc8335009a 0x2a1aec5470be5) (w 0x93c3fd871d04d2 0xde419a82f30f56 0x9a60dc85550926 0x5043ce80e10481)))) (q (q (q (w 0xb6c13480df07a2 0x902134c1b90f7a 0x5043ce80e10a22 0x6e43de80df07a2) (w 0x37e1bc83350272 0x3860dc82dd0f79 0xd3c00380970131 0xce420080171106)) (q (w 0xc4c083804701c2 0x93c12982d70e22 0x105c13480df05e6 0xde419a81390012) (w 0x6e42aa849306ba 0x17cc1ae830d0be6 0x154c465836c8013 0xe0421483f903de))) (q (q (w 0xb200bc0db0376 0x6942078553059a 0x36c0dd8429034e 0x822016c38110f2) (w 0x5c04680db0852 0xa401a40478702 0x36c023885b01f6 0x1eac2a9840f10b2)) (q (w 0xe0400b802d0282 0x11c1d740178376 0xc41c080db0376 0x36c00b86e50cae) (w 0x92a00bc3810376 0x86c05280298a6e 0x5e00b85f2805b 0x87c02a80a90051))))) (q (q (q (q (w 0xc0414380f88063 0xc5414282ce806b 0x143c2b480f9045a 0x13c413040478602) (w 0x17c4051833f0b1e 0x189c0df86050726 0x15340278136811b 0x25e05186670b52)) (q (w 0x139c013c0270491 0x28c27785370e86 0xc643b086ca8133 0xc0c16d862508ea) (w 0x19e42d4809702be 0x128c0ec81db0132 0xf9c0df85f10146 0x5c3028359011a))) (q (q (w 0x24313862b0726 0x79c0e58624811b 0x2343178009002e 0x181424d8160811b) (w 0x188c0048627002e 0xbdc2df408d811a 0x17c429b81ed023e 0x124c3ae849b0b76)) (q (w 0x29600486270c0a 0x189c24d83650be1 0x2a401a86248153 0x29431786270c0a) (w 0x234004862b002e 0x1a3c100805a806b 0x14dc29a86670cf2 0x19f418182fb0496)))) (q (q (q (w 0x15342f8405b88b2 0x202402780670abe 0x16c10a821f056a 0x19f417b82fb0606) (w 0xe4c18c845908ea 0x188c31381e70c5e 0x16042c9405b8c0a 0x19f42ed83150e0a)) (q (w 0x29622c83930fe6 0xacc054c3210455 0x29417b85291056 0x16c31282930c4e) (w 0x2400b862b0832 0x18ba02dc0350c46 0x10a4227805b0926 0x23401a86230832))) (q (q (w 0x15c4337880880b7 0x236384832b045e 0x15cc046867902bd 0x12a4195821f0432) (w 0x79c31783930632 0x5c02d82db0c4a 0x188c00486270c56 0x126c3184035806a)) (q (w 0x16c202dc0430c7a 0x1fd41ba408d840a 0x2940b587b6814b 0x11f434940a58fea) (w 0x37e169806b0c3e 0x17ba070c1b90069 0xa7c05240f9802e 0xa4c3b487d504fe)))))) (q (q (q (q (q (w 0x1aac37840a58852 0x41e20d81630ef6 0x17c208fc2db0be9 0x47c146849b020e) (w 0x17e401a80e101f2 0x11c30041078012 0x17d421487490bf2 0x17f401a8107014a)) (q (w 0x17c2052c00901c2 0x2343b741078006 0x17d209bc1630a56 0x174c2fc81398936) (w 0x17d416d80968283 0x128c0ec849b0132 0x50430083590726 0x2943fa81370be2))) (q (q (w 0x2407080f9006a 0x25e00485f90bfa 0x15ea04cc0090bf1 0x2962fe80a30726) (w 0x71a07cc0730c01 0xc3c1bb86cd0246 0x3e42fb412383e2 0x26604b8099014a)) (q (w 0x10e30481e70085 0xbec33782731011 0x11642b8867d0cfe 0x18241c986f70656) (w 0x10c30983930062 0x26430585fd012e 0x18f2018c0170012 0xc64161404385de)))) (q (q (q (w 0x13c2fa803f0c02 0x11b40218137017e 0x17c42f781630836 0x2407080970062) (w 0x5e2fe8035002e 0xc61fc83fd0399 0x17c201ac49b0bdd 0xc42294043840e)) (q (w 0xdf42f981bb0dc6 0x1643ab4031802e 0x17d418080978bf2 0x7442f880090133) (w 0x5c20c837d0be6 0x184c24d863a814b 0x106420a80a50c92 0x17cc0e885f10012))) (q (q (w 0x26018801706fa 0x5c00481b90f95 0xc2441540098be6 0x5c24b80088063) (w 0x5e1be82068013 0x93c34040a58852 0xcd43d583d3033a 0x38620d8266817f)) (q (w 0x3da07cc1bf04b9 0x210209bc0d70296 0x70c18e4141892e 0xa4c16d82b282bf) (w 0x19c07c41618832 0x68a0cec5f101f3 0x110c1c08335002a 0x68e37f889c802b))))) (q (q (q (q (w 0x5b6232816d104d 0xcf20d3c79f0fe5 0x6ee22c821b0726 0x19c41d84110691) (w 0xf4405f41c783d6 0xde4004818f0852 0x4160828222817f 0x27a0e6c77d0b35)) (q (w 0x47425c409f8602 0x181a08ec41710ca 0x1f8419541e78436 0x1044157834a83db) (w 0x8060df85f083df 0x6fc22881bf038d 0x71e2f8841b0852 0x182c30980470c1d))) (q (q (w 0x11e15f80030c0e 0x11423481090065 0x10040b38251104e 0x106c14a83350016) (w 0xce2148009031e 0x1f7c2a283c110a5 0x8f401782d0808b 0xd1c0708046805f)) (q (w 0x11e21481bf0f7a 0x1ef402382970c35 0x17c40708009037e 0x17c42148017038e) (w 0xde419a81cc802f 0x18406e800a808f 0x1f0c0b2861500d2 0x60a030c1370ede)))) (q (q (q (w 0x1bc023834f109e 0xb2411f80330176 0x63c21482dd052a 0x29400b841b0012) (w 0x15542498379066a 0x17da019c5f1037e 0x39c001803305b6 0xe2f785f1002e)) (q (w 0x17f4016c02d0c01 0xee4334833e8067 0xcbc3e1831f0136 0x2c06e8861047e) (w 0xe4c0f586cf0cba 0x2ee31b86330c76 0x5405d80330bf1 0x2940df801705ba))) (q (q (w 0x106c07a874f0702 0x1ac40a740158be2 0x2c084814b081e 0x19c36781651076) (w 0xe0403080b303d6 0x10a420d81bf014a 0x17c400180150067 0xb7401985f08007)) (q (w 0x5600b8003057e 0x24001807505f9 0x135c2be83288067 0xc00480750112) (w 0x7ec1b3819880c3 0x1843c88716814b 0x104405282130232 0x19c07c883b02ae)))))))))) (q (q (q (w 0x54019844503d6 0xc15f807505ba 0x17c420d8009037e 0x19442454003802e) (w 0x11642ee85eb08e2 0x154434785590c9a 0x5e03985f6802b 0xde419a88310fed)) (q (w 0xecc3b2879c8067 0x1bbc01982a70596 0x5c16d841504a2 0x1242088379066a) (w 0xc0b8816f000e 0x17d2019c009031e 0x26c0eb84c300b2 0x9541d880470906))) (q (w 0x1054001840b0066 0x472019c01705b6 0x6c12a83b10e9e 0xc0b884290066) (w 0xde419a84150ffe 0x17200dc1f9002e 0xb6c20a84910162 0x33802e))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,16711999540),(4,16711999542),(10,844312889893951911843857023031),(11,16980435158),(12,623997044287580282018370068613),(13,76473745609631425225146554),(16,8523364137141049639047),(19,22012026887),(20,3407940),(22,138546049228885),(23,40878608940755437874423799932333244584),(24,9002984002601856123013),(25,9335174030110903541977),(26,92365755424821),(27,1022576255403432186992226877477),(28,1333088032240345093),(29,2883663),(31,16979255381),(32,124824616366432827151122451),(33,1121531563320606772),(34,1783487580886106174),(35,9187577554025397723300),(37,125906900672693),(38,8560329705974398378119),(41,224855832305670),(43,1720442132025958439),(45,76472970769809786620526645),(47,117107988676740),(49,8449455563656137965702),(55,73753035317191154599231637),(57,16980435031),(59,11363649242107861958661),(60,12618969110134265290759),(61,51509349549918677013035279974718914564),(65,7707625171273014369666845796319276),(66,247725469846388756),(70,1040432681274720431),(72,155037515333659),(73,911158024831759952063468978180),(74,1139532766281162899),(75,125350500278325),(76,125358553669685),(79,126037305911864475387600964),(84,125359292457092),(86,89471284000410158097547268),(95,42041886280972734444650170122310680744),(96,463926290647785513),(102,128461577598983638876569647),(103,56628540227591),(105,1396146124611772457),(111,135254427492562),(113,1697992314348822738),(114,5192905997880423025468356511064232),(117,544992183452082217),(119,8120868917),(129,283758665985802284),(130,41875732781497202035038913498216464516),(131,125350097354793),(133,68727597539398),(134,1387137825576951828),(136,1333125416105615396),(138,1697925782686834733),(139,74357830281905344559308966),(141,77380587606836832189685934),(143,136903762042964),(144,13614079969752927993876),(145,9445872508401713062036),(146,1153060609002799277),(148,1788082987385397271),(150,93696326087413858203639830),(151,63477533585555278692760574374560833573),(153,1333122118241820708),(154,1612345296145604655),(156,116555010973737),(157,2031703),(158,1139547611097522392),(159,74357793388417197140459718),(160,1121530463808970968),(162,210013029621815),(168,56630687752233),(169,14295687220),(175,1121530463137759401),(176,1121517267924459716),(180,1121530463808848055),(182,76473745609631424755228819),(185,12416639028),(190,959370087072440467),(191,8560320691626237665413),(192,508963388580618281),(193,846777897163456660),(197,1121531563320582360),(198,1107989974220185750),(200,9335174032860353331369),(203,1396149423549374502),(206,136903493189684),(207,1855542427017584676),(208,1139544862318362798),(209,63140865403075486146672815893079564334),(210,855785096552431766),(211,1607853794032132188),(212,9076626847213796294806),(214,2892073),(215,3320765255823652986886),(216,1139543211641331893),(221,563012082607030357),(228,130870721258093759498174490),(229,1139547610224976085),(231,7464738912279247261026307007193129),(232,1153058409375260853),(233,8449599695888791928980),(234,1153058409308528856),(238,423388948212629524),(240,1139528917520515253),(241,1481734860644581396),(242,563017031751475260),(243,954855486757838888),(246,12987066325378246754380),(247,604186376475645909420677234869),(252,16980353230),(256,16711622708),(257,12819292332),(262,9335137999111975264425),(274,549501283859136599),(275,762601289559132622183368818694),(276,216057591799814),(282,33854018585804027250196524),(284,210015110160455),(289,1720555385750413380),(290,22013337668),(294,224306412503116),(303,9003056068993060839629),(305,9076622342514657296550),(306,60480052314150),(309,563016477566214189),(311,991319),(312,23623073871),(315,1139548161390117045),(316,77682819084269485421142197),(319,9076770979996205965462),(320,945889556972060246200029601814),(328,14757823148216879308818),(331,712759),(334,7932928714644005372054),(337,67077592039516),(338,1139543212379906212),(341,4612185974617116459052),(346,990910679573102740),(347,633901773859764859622353707156),(348,5050924171338364519660868584382612),(350,9261364524272049627284),(352,7748727293939270622022410609287230),(354,12544200348022692020230),(355,77380587498732843912470564),(362,14295408774),(368,210014103388219),(370,15237452008780970213426),(371,74357940746170613403664532),(372,11363757328498919055401),(373,1139547611097506004),(374,17531453724441157293981700),(376,1139547610493452469),(377,1157562009472581806),(378,76473782462581677970014362),(386,14021056788619625930829),(387,37783101318059662709833774),(389,9445872513900344991932),(392,9335137996365948010660),(409,216060880781411),(416,4990067043843388858160299040424104),(417,3800484176835083935785),(420,5050896936657426440795632455557268),(424,1657393389932748841),(425,37783101318062411488903214),(426,153935319040007),(427,1139547611433074869),(429,12685000756),(433,1711436586065436741),(436,945820345636827898755808682028),(439,983018085083682111700768989205),(441,224306613887054),(443,140754468946133),(454,224853684822022),(455,210014908588079),(458,1387141674538803220),(462,557078),(465,544996034964373574),(468,14094924823110016024646),(469,1548340),(470,213856219611140),(474,136905774383158),(478,7261382443689632329996143281160236),(479,1657386792191918127),(493,13577366650333441073200),(497,76473745654672370307825840),(505,463926293131092053),(506,1603340847884836949),(509,23623344205),(513,391843407708061716),(518,7707882691215480920226931841933372),(540,544968543952085012),(544,66523675041830),(547,1481743657945833557),(553,1153058409375531192),(554,5839167543),(557,68727060865116),(559,25636331582),(569,1711436585125765173),(571,762589200042650530363560067078),(574,9076770979996205047879),(576,1153060608667254972),(578,1387155418501259314),(579,9445579743636588200111),(582,8449599695888791535749),(583,210014304854078),(589,55531041890345),(590,9298185902040080097321),(591,216055242866692),(592,218254266122244),(594,558479892791279660),(595,222652312633348),(597,224851335888900),(599,1121531563320582328),(600,130307430326404),(601,124825354434387696456892420),(603,3547445),(605,1603474988169183309),(606,20736819220),(607,33853944789827131569438764),(608,8120352788),(610,12987768885270916218935),(611,3173083187703512612868),(612,1715933587817988144),(613,9445872510601608790190),(616,753684),(618,3514649),(619,3547417),(622,3318043),(624,30225285519868054475153412),(628,77380587498748243787415740),(630,1860038328989442086),(632,3547433),(633,3481897),(635,3547447),(636,213861052039244),(637,8120746052),(638,217707194990636),(639,222105241501740),(641,27204004159657838140555282),(643,1121517267924459668),(644,1391681012522254396),(649,3137847),(651,29140413874196),(653,222657145061452),(657,74357719596934553157623974),(659,1396146124611698710),(660,1121518367771648213),(663,14315123807345938309124),(664,3318085),(668,210013029539887),(669,3481929),(670,3514438),(672,3285359),(673,4501501006573151379494),(674,217709342736460),(675,136905372770487),(676,1612482187558142031),(677,2924612),(686,3984960646211910934569),(689,9187586560124268249257),(690,454892702174330902),(691,8120623111),(693,4575211414528975290444),(695,14648255077280829849604),(698,1153058410180837559),(700,3514721),(703,68725315903508),(705,108210298300759652438523911),(706,140754468642868),(707,6287802010311564371225781291073540),(708,6174195732),(709,62129789829214),(712,3383655),(723,1135007167897313334),(725,202317723197479),(729,3481969),(732,1860053722890649650),(733,22012534869),(734,753732),(736,633899656062630526349523435695),(740,563012083076882524),(744,633901773785977887723682726069),(745,1139547609352544440),(747,3023129),(748,218256749289476),(752,210564060921964),(753,1657386792662114381),(754,4612194981816908365865),(776,3800484175735572308009),(780,115465919339359775612452942),(782,1153060608197492910),(784,9445854489604217536696),(806,210014103363639),(812,15385147558008749203492),(813,1040457422433755271),(815,210015110283326),(816,11363433067675876753413),(817,68727597793372),(819,3416421),(822,1387155418501275701),(823,3383639),(824,558479892791279653),(825,3383607),(826,2547993),(827,382840056878374934),(828,3416445),(829,9187451443338951557268),(833,153937466810388),(834,1720443784716410942),(835,911161349783907547429162565708),(836,1031444175731146949),(837,9076897086833086128283),(838,1396149973036736534),(839,3383679),(840,9445872513900143747292),(842,8744711522236567945300),(843,968375087236694163),(844,68727597809726),(845,991326),(846,67077793439838),(847,3137889),(848,9335174030110970544343),(849,139102516609205),(852,1153060608063275196),(854,3416405),(855,454892702778335252),(857,210015110414430),(858,14094852763866106617878),(859,3088581),(860,50583239688212),(861,544965795038658580),(862,210015110414398),(863,1112492474403037332),(865,1387138925356941332),(869,3320765255823988736044),(870,140754468831445),(871,1098981675520925843),(873,117110136283270),(877,1139529467276443796),(879,16980517069),(880,202317723181093),(883,121504424468540),(884,139100503318676),(885,1153060607592603709),(886,210013029646387),(888,12147925126),(890,208915598770236),(892,2531625),(894,1022608294705032921024213737494),(895,14020088513050473570349),(896,66526292402196),(897,11363649245956354228265),(898,3449161),(899,633901773675301928532467703975),(901,4501428926438655279142),(903,139104396083420),(906,991300),(908,6912983127),(909,68727664771132),(911,1387141674270367780),(912,1121496924677243028),(915,1396149973036736550),(917,25703465052),(920,10920927384338698674214),(924,18790916101),(926,13134568224770857803817),(927,1153058409375523029),(931,3514697),(932,1139547611432943800),(933,16712114228),(934,8120885303),(935,139104932913321),(936,40546159957512829663711936759556907028),(938,37480722248671019093499948),(939,55531511914516),(942,1026920776303419446),(945,9002857885867559002276),(947,753734),(948,1121523864994226360),(949,1387155418165714980),(950,73752887684684622807072900),(952,62129789698096),(954,193522435866709),(955,2531609),(959,2695188),(962,162735304548390),(966,202863116886054),(967,9002984003701568995476),(970,224868919058487),(972,1040450825162973383),(973,1720442135448969310),(976,968374535333134468),(985,1711436585461653564),(991,68727597678654),(992,1121500773102297223),(993,1022420481855627428),(994,2687173),(996,8892371100950437871782),(998,8449437547608159715461),(1002,1121518367436087446),(1004,170428463505427),(1005,27179868236),(1007,26575888460),(1009,13134644792563942072388),(1013,549501284194771038),(1014,23623344213),(1016,1711436584052031547),(1018,118209782145156),(1020,9076770979996407218326),(1022,1098981675453816980),(1023,136905171460325),(1026,991324),(1029,945862663575195233759448121438),(1031,991252),(1032,991254),(1037,1031425481885761669),(1038,7969961830873688367239),(1042,544969643463712806),(1044,1387141674270367764),(1046,9187469459386929922181),(1052,549495783079452719),(1053,1121499673456427156),(1059,9076770979996205637767),(1061,563016481458937918),(1066,9076622340864584368191),(1067,11363649242107862130708),(1073,3320765255824324354092),(1076,14020088513049064284205),(1080,6287802010311564384738779330871317),(1086,153937332576278),(1088,188022327394359),(1091,427883747250061316),(1093,62129319952471),(1094,7584145495),(1096,2140070035821533782020),(1097,1387177408666705956),(1098,210014909030479),(1099,23625007181),(1101,139105000063189),(1103,1153060605579952304),(1104,1720443784716410974),(1105,202317723713581),(1106,30829748429675369062522886),(1107,1612356293946564646),(1109,1612345298024652847),(1110,1657386789373345837),(1111,126037453499358650271760469),(1113,1657386792527716423),(1116,9003096605238333579460),(1118,68727597293607),(1120,1080962874132307989)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2651124,get4 s2651124 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2651124 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x240c784290681 0x1260848379066a 0x1a2c09f82cb05e9 0xcd420a84290532) (w 0xcc00d846506f2 0xa6c0b6405d802e 0x95402380b70016 0x6c024865b00ba)) (q (w 0x6e0198017082a 0x1e641b5874f017d 0xcc1bc83350852 0x6c001817105b6) (w 0x9b411d401b802e 0xb1c17b81f90ece 0x1abc11481f10a66 0xce31980a30c6e))) (q (q (w 0x17e200bc11f002d 0xc00b80350036 0x1ddc03b40178e9e 0x1c4250801b8e72) (w 0x56433b804500da 0x1643ab82f905fe 0x29c09083d8806b 0x151427e83c1072e)) (q (w 0x1142ec839c808b 0xd40fe81ff0036 0x5643ab82ff05f2 0x183c30581e700b2) (w 0x1643bf824a8037 0x11624d860e806b 0x5c20a815f0c0d 0x1c40648564808f)))) (q (q (q (w 0xd6424980328093 0xc039800902b2 0x12419b8017027a 0xce0018009008e) (w 0x12c2023c4bd10ad 0xadc36684e900ca 0x5c09e849303e2 0xcdc0198049861e)) (q (w 0x124c0ea80488067 0x124c0ea4049802e 0xcc024863300bb 0x5c02e4033802e) (w 0x10540af805a8093 0xa8400b800300e6 0x21f202dc0490066 0xbb42ec819b0cea))) (q (q (w 0x1daa02ec15909fa 0x51c04e80f10df2 0x117c247854480c3 0x3b443e81950bb2) (w 0x143434784f309aa 0x1963b585050a16 0x1764039c7df0289 0x1354069887d00ba)) (q (w 0x141428686730d1e 0x16cc07483de80bb 0x11840fe85e90e16 0x1f7c0ef83a5028a) (w 0x21f42ec85210b3a 0x194030849b02b2 0x29601a821d042e 0xa14144847d06d1))))) (q (q (q (q (w 0x1a3c29d812f0492 0x133426986ad0ce6 0x19403080a5099e 0x19601a821d042e) (w 0x17426a806d10f9 0x184032866d0a1a 0x6c01a821d042e 0x24001842902be)) (q (w 0x5c09e841508d6 0x16c02480330542 0x19140af80448037 0x4f420a80030036) (w 0x5e0248033002e 0x14018808104fd 0x240c78429000e 0x1e14982db0832))) (q (q (w 0x17ba00dc0170c01 0x4141794031808e 0x1ffc0ea8019005e 0x63c214833506f2) (w 0x5c00181710012 0x106416d815f0282 0x1ac01885f8802f 0x17a00cc04f0ff2)) (q (w 0x10a43b68019047e 0xa4c004800302b2 0x5c20c82db02be 0x76c27e4007800e) (w 0x6c0038098802f 0x26c28b40198006 0x16418084590ea2 0xc00d800902b2)))) (q (q (q (w 0x641bc8335082e 0xe2fb80070bea 0x15bc14780910081 0x137420180a100f6) (w 0x19bc27e84ff06de 0x1d4339819b018a 0x13e4297400782b2 0x2414b80028033)) (q (w 0x56417480068007 0x260e085f0800f 0x6e22c83010449 0x612017c72b1141) (w 0xa8a018c0b903d2 0x14e41ee403387d2 0x19c2f840358786 0x1160b385f08083))) (q (q (w 0x11e1e1838f07b9 0x7640ad87b3044d 0x492024c4590dfe 0xd8c125405b892a) (w 0x17e0f985f080bb 0x17c2030c0af0be1 0x61c2f840658312 0x1ee0da85f080cf)) (q (w 0x17c2040c1830be1 0x10842f8406980d2 0x29621385f08123 0x17c2057c4250be1) (w 0x2cc2f840b1837a 0x2de0d985f08167 0x17c205cc1630be1 0x5c405e40b5816a)))))) (q (q (q (q (q (w 0x2f60fb85f08177 0x17c205fc1f50be1 0x1c842f840c98ec6 0x3860e885f081bb) (w 0x17c2074c7cd0be1 0x17442f840f18f86 0x3e60c685f081eb 0x17c2082c6e90be1)) (q (w 0x1f042f841098ffa 0x47637885f08233 0x17c2090c83b0be1 0x206c2f8412584ee) (w 0x4de17385f0825f 0x17c209ec1711181 0xbc42f8413f8d7e 0x53e36785f08283))) (q (q (w 0x17c20afc6a30be1 0x9e42f8416382fe 0x59e1a485f082cb 0x17c20b6c17d0be1) (w 0x18c2f8404b8096 0x5be13185f080c7 0x17c20b8c29d0be1 0x1b4c2f8417d83c2)) (q (w 0x60e0d885f082ff 0x17c20c2c8af0be1 0x7bc2f8409f813e 0x6261ab85f0830f) (w 0x18d2018c0310be1 0x9220c6c6390006 0x34c44841998472 0xd7a069c1590336)))) (q (q (q (w 0x19820d8c2a907da 0x7f406941b380aa 0x34e050809d0e4e 0x19cc27981338266) (w 0x1f8a0dac5050a16 0x189c315862f034e 0x6f64318698834f 0x44201fc03f0c01)) (q (w 0x96c1d0409d813a 0x6fe02383528223 0x224c23980a30221 0x19e42e784b701fe) (w 0x50c1df40a38b8a 0x220414084b28223 0x19bc18c807509da 0x71e02a81c18d1e))) (q (q (w 0x5241ef85d70115 0x74602082b4839b 0x1a3c18c83bb0d69 0xc5407141d58cde) (w 0x57a0f0c32b01c7 0x57a0f3c585041e 0x121405e41e980f6 0x122440583eb03ae)) (q (w 0x11c2d588a683af 0x170c34785910776 0x229a0f5c5cb0b66 0xef2093c38f024e) (w 0x8c34641ef9156 0x15e426240238e4e 0x7ce2c7858d09ae 0x1b6a0fac0d30ed5))))) (q (q (q (q (w 0x15c39341f78812 0x15e0ff86730d1e 0xeb2085c10b0fb5 0x188a0fcc06d00e2) (w 0x9bc31242078b4e 0x83e24885848413 0x122a019c03303b9 0x3f42f741dd8bc2)) (q (w 0x8661d5808081fb 0x19e04881f100cd 0x19205ac0b50bdd 0x158c2f74045808a) (w 0x87e446818c80cb 0x194a111c88d0c51 0x7141704225911a 0x80c04680e4838b))) (q (q (w 0x23602d81a1041a 0x1a12072c2750469 0x1a3c23986ff03de 0x16bc2d686790b22) (w 0x17241ec830305f6 0xeec22c83930662 0xe6418185c883df 0x83621988548407)) (q (w 0x642058c0b10bdd 0xc20c8c5ef0386 0x5942c24031815e 0x5be05c816e82cb) (w 0x49a052c0a5030d 0xe242f741278256 0x18603085ee8257 0x17ba0a5c14b0bdd)))) (q (q (q (w 0xe1c2f7415582aa 0x8ae1c285ee830f 0x17ba117c37b0bdd 0x70c2f7423586fe) (w 0x6de0db85ee8387 0x17ba059c0b30bdd 0x3542f740b7816e 0x35e06b85ee81ab)) (q (w 0x17ba06dc0db0bdd 0x3642f740f381e6 0x2600485ee81b3 0x17ba07bc0f70bdd) (w 0x39c05d40fb81f6 0x39e073838a8177 0x3e20e7c3d7039d 0x27437a42418096))) (q (q (w 0x55407d409d83b6 0x93e0e1845281f7 0x17343a382330491 0x3cc34b800a8467) (w 0x6dc07d40138026 0x118c0f8830a81e7 0xc6c02386ca81f7 0xea2128c4590606)) (q (w 0x862129c5eb0b2e 0x11dc02442198082 0x60ec800100aa 0x6ac0fd840f0581) (w 0x36c37e806b034a 0x126347866f0862 0x69618a822d0751 0x576028815d02f1))))))) (q (q (q (q (q (q (w 0x6e40b480e70ed1 0x1cc20d5c4190006 0x4c60a183db0262 0x3e008800f0d85) (w 0x5ba008c1d90729 0x17e02f835b01aa 0x2ea06ac0d7022d 0x127431d401d803a)) (q (w 0x45e24d86448177 0x96e32781510c5d 0x5c2030c0610191 0x32605b80d900fe) (w 0x24405b80bf00c1 0x24608788ac80c3 0x92a05bc2e305c9 0x4a4260400f801e))) (q (q (w 0x2fe21d85cf09ae 0x173c25b800f0125 0x172c2d985cd0e8e 0x11740f240938876) (w 0x3c4037410f83b2 0xeac08e806280df 0x7e426f80ac80c7 0x22cc0d140398072)) (q (w 0xba2056c1310726 0x7643f840f182b2 0x209401180928253 0x10fc2e784f70fb2) (w 0x15e40f688048047 0x149a049c43f0b9a 0x12fc23941318bb2 0x1a240e9417181fe)))) (q (q (q (w 0x3be07785f483a7 0x79635d86710871 0x16cc2e1868f0069 0xeec01140358b96) (w 0x170c347864d03fa 0x6fc3ba41ed886e 0x1a3c13885fd08b2 0x16cc2e685790b86)) (q (w 0x43c331843f0b96 0x83437641bf8602 0xf9c1d1415782ae 0x83644a83c50462) (w 0x9761e1814307b9 0x12fc29882210485 0x224c381859f0142 0x56c23981d90146))) (q (q (w 0x19e42e784b701fe 0x1d1c2e1868f0b8a 0xbec18184590b9a 0x12dc34781d68143) (w 0x162c2be85710722 0x3fe1dd831b0656 0x101c1e7825f04a9 0x1a820ebc3e507c2)) (q (w 0x61c22642218256 0x741a64243882e 0xe9c34884070622 0x7624884150706) (w 0xe440c6855d0d29 0x15d438781cb0c46 0x105423583d705ee 0x1a841c18221092a))))) (q (q (q (q (w 0x98624d85f884bf 0x1a841c1822104be 0x122417482aa8443 0x12dc347801102ae) (w 0x1164123853f0a6a 0x20b40c580a882af 0x10ac17b829302c2 0x4ac127425f8bea)) (q (w 0xc0405d424f892e 0x97c150818b049e 0x188a05dc42b0442 0x62e0c686330686) (w 0x17e410d854b0e79 0x84c04681fb0316 0x9ec14183e30892 0x11fc1c882550816))) (q (q (w 0x7c438786df01f6 0x6840a682db0856 0x125402d801d082a 0x2ec215819105ee) (w 0x62e1808600811b 0x23605d808d023e 0x75a05dc18b0be9 0x227a08fc691074e)) (q (w 0x30431181b9040a 0x53424a818d0c66 0x16c00e8260829b 0x64400e814d0322) (w 0x10ac20a805b0342 0x7617b808d0a52 0x225202dc0cb0369 0x5e436580d30a26)))) (q (q (q (w 0x20e406581590022 0x2ea069c0f108b2 0xbdc0468529003a 0x1cfc1a281ca803b) (w 0xbdc0b084930d9a 0x3c629e8252811b 0xdcc34385d70f29 0xbe423582f701fe)) (q (w 0x170207fc3bb05fe 0x17ca0a6c1b9040a 0x102c0a685fb01fe 0xbdc0f8861d08fe) (w 0xcdc24984150006 0x23421585f50bfa 0x1bac30840ff803a 0x39c226418b8aba))) (q (q (w 0x105421580030372 0x62c31141b58926 0x45a0c5c18d0c66 0x7c42408391039a) (w 0xbdc0da818b00b2 0x111c12541178926 0x86c0f884810722 0x7720c5c64b0c8a)) (q (w 0x7ec2fd81b58776 0xe440a6811b0426 0x11fc240840b08ae 0x1054249800303e2) (w 0x70c00182f70316 0xfd20a6c4930856 0x17e42f9831b03e6 0x115c1c885fb0d3a)))))) (q (q (q (q (q (w 0x17f40f8847f0902 0x45c2fa82f9029a 0x105400182f701fe 0x23600e808d0926) (w 0xc0c17d805b01a5 0x16e2fd86010be6 0x34e32981570c95 0x8b406980f10bf5)) (q (w 0x20b400187f5103a 0x58410a8529062a 0x141c16a8847009e 0xa4c21582db05ee) (w 0x141c027800300b6 0x7600e808d05ee 0x740e180650151 0x14a40b082db105a))) (q (q (w 0x7621582f70526 0x16e32983010c6d 0x2a632783010c69 0x1b2a069c0cb0265) (w 0x3c6414801103b6 0x16cc32688a304a1 0x3c4282850b0d1e 0x5641dd80cf071a)) (q (w 0xc0c12684591072 0x922078c31b062e 0x179c38286cb0462 0x43426440ff9142) (w 0x3fa086c39b0dfe 0x17b425b810d0022 0x3fe22c83bb1142 0x76046801d0175)))) (q (q (q (w 0x2361188237035d 0x2ee0a581b7090d 0x45e16a848d0015 0x17fa08fc463023d) (w 0x874125401d803a 0x53628488288267 0x1c6c00bc1d9002d 0x56441c80cf0942)) (q (w 0x85c25f40cf88b2 0xaa415684710512 0x4ca0abc6ad0cf2 0xf720b0c21d03c6) (w 0x62e1dd80cb0f1a 0x1a7c13841498292 0xc1436541af912a 0x6e635686790252))) (q (q (w 0x17d20e5c1d9060d 0x70c2498243012e 0x17fc00e82db0856 0x228c0dc8686812f) (w 0x164434785b3024e 0xc6c18b821b042e 0x1dc42b985710aee 0xeec19680330d72)) (q (w 0x49e00185fa8067 0xb6c2fa80590066 0x86c0ed81568373 0x1fb435c871b0ae6) (w 0x4f43298459035e 0x742fa81b90c96 0x25c2ff82db0006 0x22406984c6812f))))) (q (q (q (q (w 0x8dc27b84d709e2 0x14419687670afa 0xc31a84d100aa 0x50c063878c81a7) (w 0x16426840c78222 0xafc16d80d381a6 0xa2c11b88868223 0x15f41548249064a)) (q (w 0x134c26b86ad0a76 0x1ae40458217099e 0x32c0fa408b82c2 0x25a09ec4b709ee) (w 0x25e2ff801d0222 0x192c327845b0c85 0x6943ea41118006 0x1ac2c8868f0ff2))) (q (q (w 0x10ac19685890ae2 0x8542de41438bfa 0x4440a1804f0cf6 0x1d242fa829300ca) (w 0x17fa032c42b0386 0x1640194111824e 0x7403281110bfa 0xb12019c5ff012e)) (q (w 0xafc069406580e2 0x34c14980de81a7 0x16404540d38856 0x7406980328117) (w 0x6c2019c0970bfe 0x4f4065855b0b32 0x12ba069c633012f 0x64206fc42b0386)))) (q (q (q (w 0x2620a1c6010856 0x50c09581c30ed2 0x2662ff803301be 0xe0c09380c10bf1) (w 0x37e04c80330bfe 0xc321849b0c69 0x156c1e280648287 0x16409e80d3010a)) (q (w 0x30406581590c66 0x6ac2f940658286 0x17fc1c1809905b6 0x18ca060c0df0066) (w 0x34e0a181390116 0x26400e83830182 0x17d2060c5ff0066 0xb1206fc4970e7e))) (q (q (w 0x25c09e83c50ab6 0x32c0ac808500e2 0x18ea038c12701be 0x15402882eb019e) (w 0x1cfc093807100b2 0x125c39f8065092e 0x18a4045862280cb 0x19406980030a8e)) (q (w 0x26400e80c10e7e 0x762ff8033092e 0xce311849b0c4d 0x12dc008810d0d95) (w 0x6d2008c1a30bbe 0xfdc15e406583f6 0xc3c05d84ca80e3 0x82c08d408583e2)))))))) (q (q (q (q (q (q (q (w 0x14da045c2110296 0x24425240978cb2 0x440e5814c8133 0xeec18b831b01e2) (w 0x4622c88390406 0x4401782fb01fd 0x4622c88390406 0x2ac12481d9012d)) (q (w 0x1724271839b060e 0xc6c07887db011a 0x20e410181ef062e 0x4434e805508b2) (w 0x742fb401188b2 0x25e08f8690803b 0x7418c87190039 0x25408b401d8222))) (q (q (w 0x8f411f82cb03a6 0x8bc19a80d706e2 0xc3c30e85fb085e 0x48c32440958c02) (w 0xb7c02780950157 0x12dc0ac8177086a 0x25600e843b0b9e 0x108c02787c50f1d)) (q (w 0x19040fb83768177 0x2ec05540c1809e 0x7421d85cd0e8e 0x5dc04a80c1009e) (w 0x56421d85cf096e 0x1c5400e4095803a 0xa4c02782bb042a 0x126420f830f0157)))) (q (q (q (w 0x5640bb801d086a 0x7421d85cf096e 0x1b9c05540bb8bee 0x10ec2e784b702ee) (w 0xb7c211801d02b2 0x1382055c01d086a 0x8c08a80c183fe 0x2ac067c64503da)) (q (w 0x12dc0bb871f001a 0x7421d81590b9e 0x26c35b840c8157 0x13c2e286790e3e) (w 0x10ec2e784b702ee 0x254055801d02b2 0x2ec04a80cf0176 0x12dc38f8177001a))) (q (q (w 0x740ac843b0b9e 0x1c7c00685c30382 0x10ec2e784b702ee 0x66a04ac01d02b2) (w 0x13f42ec84a1004e 0x5640f6802303fe 0x17343a385cf09ee 0x17f4013c01d0876)) (q (w 0x5dc028871f001a 0x10ec0ac85cf096e 0x12dc38f80a7003a 0x25400e843b0b9e) (w 0x3c0f680c0812b 0x1d1c2e784b70046 0x17f400e843b0b9a 0x12dc0ac81790226))))) (q (q (q (q (w 0x8e00e843b0b9e 0x172c2d98091004d 0x14402a801d0876 0x8e01180278bfa) (w 0x10ec2e181c70e01 0x3440cb40a7803a 0x127c0ef84e50202 0x4b40fc806d0a3e)) (q (w 0x2294098406d8226 0x11640ec8057002e 0x5e403b811300da 0x13dc2e1815906aa) (w 0x10ec2e784b709ae 0x2540118027003a 0x8e077801c802f 0x228c2c34017802e))) (q (q (w 0x3342d981ed0776 0x172c27b85c30b22 0x5dc028871f001a 0x56421d85cf096e) (w 0x176426c4027803a 0x72418b868d011e 0x13dc230814503fa 0x5dc028871f001a)) (q (w 0x17f2036c159096e 0x7b404c4027804e 0x56406685b30022 0x173c27b85c30b22) (w 0x4600e843b0b96 0x1de2ec88970fbd 0x5c01380110bf9 0x123c44b851a8023)))) (q (q (q (w 0x1a3c27f810308be 0x17342bc87470b86 0x22200bc01d0876 0x9e2e784d7098e) (w 0x9a047c26f0039 0x5dc0288175001a 0x222013c5cf096e 0x9c012c249004a)) (q (w 0x56c2e7874709ae 0x7421d85cd002e 0x178c1264027811e 0x172c2d984ab044e) (w 0x5dc0288175001a 0x1d52006c5cf096e 0x11640ba824b0676 0xf6418b831b07d6))) (q (q (w 0x9c1e18035008e 0x170c34785cf096e 0x172c2d985cd0e8e 0x922013c01d0876) (w 0x9424f85330476 0x5740bd8055011e 0x9c45183c10dc2 0x1d1c2e784b709ae)) (q (w 0x10ec2e585b30b9a 0x203c00e4025803a 0x117c041824a804f 0x20e22c81d90206) (w 0x40a04ac2590495 0x11e22c86bd008e 0x15e43a388970125 0x7421d80938b9a)))))) (q (q (q (q (q (w 0x20c1e0802700b2 0x171433c83c30782 0x17343a385c30d1e 0x172c2d980250122) (w 0x1f6a041c01d0876 0x77c01a8525012a 0x2442e68747094a 0x7421d85cb0b66)) (q (w 0x20c1ec81c5008e 0x170c34780250122 0x7421d85cb0b66 0x922012c0110bfa) (w 0xc5c0064035846e 0x11840ad879b112a 0x7ac2e1868f002e 0x172c2d983bb1146))) (q (q (w 0x10dc2e68747006a 0x40c425400d803a 0x228c00681c5094a 0x170c34783bb03d6) (w 0x7421b85cb0b66 0x3600880250bfa 0x135c04480770d35 0x17342bc87470b9e)) (q (w 0x12dc0078011887a 0x10f42e687470b9e 0x15aa007c5f3003a 0x225c02c83170636) (w 0x1d1c407869b065a 0x7421e85cd0af2 0x60008018802f 0x197c17d8103015a)))) (q (q (q (w 0x173c25b84f10646 0xd4412e85790496 0x19e402e85cb0b66 0x92411c84590b8a) (w 0x170c34785cd0e8e 0x1b2a012c01d087a 0x9418b80ad0002 0xd440df805d0472)) (q (w 0x3c0c7801708b2 0x19e42e784b709e2 0x9242e1868f0b8a 0x9742e687470496) (w 0x3421e85cb0b66 0x1f7c1954001803a 0x135c04488970bb2 0x6cc2e685790e8e))) (q (q (w 0x10f42e784b702b2 0x42fe400d803a 0x1efc07286988003 0x1684051400f8206) (w 0x1e4003838d0252 0x12dc26b84f70d06 0x19bc2e286790b9e 0x1e00e843b0b86)) (q (w 0xcac149842f01c5 0x5e2e685790c82 0x684354842f01a9 0x7c420f84950bee) (w 0x7421f8017061e 0x8c2fd8001046a 0x1342078020804b 0x6dc07980f70026))))) (q (q (q (q (w 0x4e06d823502aa 0x1f7c16c82570489 0xcb403585d9062a 0x92010c0890656) (w 0x1f22012c01d04de 0x3b427d80c3045a 0xa9445c809b042a 0x173c278841d074e)) (q (w 0x135c0104035887a 0xa4c2e685790e8e 0x173c25b81590366 0x862f9801d087a) (w 0x94010800d0065 0x9541e68522801b 0x7c40d086a90e0e 0xc3c24a80fb0dbe))) (q (q (w 0x3bc000841f085e 0x10bc01a800d003a 0x17ec00e80250002 0x5c011400d8bee) (w 0x34327801d087a 0xc5c0de400d811e 0xfec01d86190792 0x8a405f401788b2)) (q (w 0x5c2b385a30b4a 0x9ac2e685790d1e 0x7421d85c300ae 0x41eb800d08b2) (w 0x862818036802f 0x960ed839f0de9 0x17da00bc0170be5 0x400b85fb0026)))) (q (q (q (w 0xe3c45e84408027 0x10ec2e1868f08b2 0x43c0504033803a 0x19e404e800f0252) (w 0x10ec2e784f10b8a 0x3e1eb801d0066 0x5c000800d031e 0x29c2f940138026)) (q (w 0xc6402440178026 0x10ec2e181b70bf6 0x5e00b8013003a 0x5c1eb8007001d) (w 0x1e0008013001a 0x362e6857903c1 0x9f4187809707a9 0x8ac1d383e107ca))) (q (q (w 0x2fc039400f883e 0xc9a009c01d03ca 0x128412687df016e 0x12ec0098051071a) (w 0x199c26b87390a92 0x17342bc868f0b8a 0xcc42c185cb019a 0x16442e784f702b2)) (q (w 0x17e400e84370b86 0x12540aa80ef001e 0xd6400e80010c02 0x107c042400f800e) (w 0x8c30085f3092a 0x1b2007c00f0002 0x564438401383b2 0x56406684fd017e))))))) (q (q (q (q (q (q (w 0x9ac2e584f70b22 0x173c2e1868f0026 0x42a009c01d086e 0x40c253865f046e) (w 0xc5c046401789fe 0xf1c34c86b3026a 0xfec2e1868f0b22 0x7421b85cd0af2)) (q (w 0xbec01081708047 0x56c44984730252 0x23400c82468043 0x2254012886905f6) (w 0x15402c85c30d1e 0x1d1c2bc845907f6 0x10dc2e286790b9a 0x8c0108017003a))) (q (q (w 0x1a3c44a85cf096e 0x14402a80590b86 0x17342bc845907f6 0x7421b85c50cf2) (w 0x3c0098027002f 0x23c00083d7000e 0x4e075801c801f 0x170c347820d0125)) (q (w 0x16400b801d086e 0x401383d70026 0x10da000c00f000e 0x1c000801d0466) (w 0x1f40b581a88003 0xa442dc40078866 0x170c3478198801f 0x2a009c5cd0e8e)))) (q (q (q (w 0x3f4015817f008a 0x8ac0aa816301ee 0x405880b5015e 0x2d40588218802f) (w 0x16cc0e740198002 0x1804058815e803b 0x1f140be40218002 0x10fc2e687470002)) (q (w 0xc3c0e840238c02 0x10d416f824b042a 0x8c21f85cd0e8e 0x59a011c0010c02) (w 0x1da4012c3ab0082 0x195416d82930402 0x79a013c0010046 0xad2013c0270002))) (q (q (w 0x2f436d889b014a 0x1c4000830f0082 0xb7c000830f0082 0x8e01380230caa) (w 0x9c2fb80170449 0x5e01180030c9e 0x894001854704b5 0x17dc001864f002e)) (q (w 0x57a00bc0270046 0x400b80230012 0xce000820e8057 0x222c0a881e90c55) (w 0xc2fd80010632 0x9c2fb802b0066 0x3a00bc0170046 0xf242d185410666))))) (q (q (q (q (w 0x116400986990cbe 0x6540c980cb018a 0x203c408803d0072 0x170c34785cf09e2) (w 0xa8400b8001087a 0x742e5400f866e 0x13c405785cd0e8e 0x64007843d0b9e)) (q (w 0x3e2ff874d0002 0x17ca009c00102a5 0x672007c013001e 0xa4c02082010572) (w 0x2bc007800105b6 0x17cc14b85f70002 0x92007c00102a6 0x3c2fa40178002))) (q (q (w 0x1d1c09980108033 0x17cc00c843b0b9a 0x6602982c48023 0x202008c0110bfd) (w 0x10ac310401d80de 0x41008043092e 0x17f4008800f0706 0x3c057801c8047)) (q (w 0x2d400481870002 0x6b43c240098002 0xfc2fb401d865a 0x41d58008804b) (w 0x10d40a4818c8013 0xeaa007c00f0012 0x2400840278002 0x1b2c23085428013)))) (q (q (q (w 0x51c17c82ff10c6 0x994063818b0462 0x32c00e83bb0196 0x2400185fb001e) (w 0x262f980230022 0x5ca007c0010401 0x404040118002 0x8e0008040803b)) (q (w 0x1d2a015c00100d1 0x405c40338002 0xde00080bc806b 0x38201cc00101b9) (w 0x4074403b8002 0x10600080f4807b 0x412022c00101f1 0x408440478002))) (q (q (w 0x13600081068093 0x482028c0010231 0x409240538002 0x15e000812e80ab) (w 0x4fa02cc001026d 0x40a0405d8002 0x1b6000814e80d3 0x5b2037c00102c9)) (q (w 0x402540718002 0x1ce000816e8097 0x672021c0010085 0x408e40778002) (w 0x1f6000818280f3 0x612040c00102bd 0x404f40838002 0xc60008030810b)))))) (q (q (q (q (q (w 0x62203dc00100f5 0x405840898002 0x23e0008240811b 0x2ca033c00100cd) (w 0x403040918002 0x24e00080c880c3 0x18a02fc00100bd 0x13c02940018002)) (q (w 0x2c027803c80a7 0x23c035807f010e 0xd40088031000e 0x135c2fb84330012) (w 0x1e004843b0b9e 0x10cc02280570fe9 0x1c31f804b0022 0x1e09d8009006a))) (q (q (w 0x12c028807b0001 0x72000c009000e 0x2600580078122 0x1e005802b000d) (w 0x22005c0810c5d 0x174006400980f2 0x23421d8023004e 0x1a006c5f50526)) (q (w 0x134006400780e2 0x16ec2fc400d8002 0x421d85cd0e8e 0x4026400d801a) (w 0x17fc00685f68023 0x7600085f8801b 0xe402c80910f41 0x70c019809300f2)))) (q (q (q (w 0x1d740d3402b8856 0xe609580428063 0xa4c3b482db002d 0x21401440178386) (w 0x191400b86370436 0x10ac01c81c30ca6 0x8c3b640178002 0x4019829305b6)) (q (w 0x93400a80188047 0x80c01781af062e 0xeec32484590602 0xc200ac02d0002) (w 0x560008015040e 0x2a432181bb0c9d 0x7c01185f5002a 0xac0368009000a))) (q (q (w 0x70c0198003004e 0x3400b842b0072 0x19410940058002 0x120422b808b0722) (w 0x7c40e1803300aa 0x20c01440098926 0xbdc00e85f50436 0x17ec0f881c30012)) (q (w 0x142e985fd0006 0x340e1842b0072 0x222002c0110bee 0xdc003400981ce) (w 0x18b2003c1b701b2 0x12006c0130412 0xac403340118276 0x1200ac00f00d2))))) (q (q (q (q (w 0x543174017852e 0x93c0958405085a 0x10b403940158072 0x194c315800700c2) (w 0xac40234007802a 0x1c64327401580fa 0x2c0b480150632 0x2e00780330006)) (q (w 0x39c31584930075 0xc003800b0ca6 0xafc01285f50002 0x1e00b80050022) (w 0x17ca005c0130be5 0xafc16e803302d2 0x1400880170016 0x16c1f9864a802b))) (q (q (w 0x2c00a86450c6e 0xc00b800708d6 0x1e00080050022 0x4001888d0c85) (w 0x56037864e8017 0x1415f80170019 0xf5c0c08014801b 0x1c00680030042)) (q (w 0x18ba00ac001000a 0x10400440178026 0x5400b81f10926 0x840068003001e) (w 0x26000800707ae 0x26c2fd81d5033d 0xc005839300ee 0x4c111400b80ea)))) (q (q (q (w 0x24006800b0006 0x87a004c007000a 0x1c002803f04de 0x6c321400b8012) (w 0x18d2000c0010c66 0x116418c84550fd6 0x1a006c0010726 0x122007c005111a)) (q (w 0x18a42bf805f009e 0x10d4007818d076a 0x44001800d0066 0x1400380090016) (w 0xd40138052801f 0x17940c686290afe 0x10d4000800d001e 0x2400580110006))) (q (w 0x28319000e 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H4 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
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
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h14 h15 h28 h36 h44 h52 h58 h59 h63 h64 h78 h80 h96 h100
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u79 := (R u96 (R u80 (R u78 Z806 78) 80) 96)
  have u76 := (R u96 (R u80 (R u78 Z815 78) 80) 96)
  have u72 := (R u96 (R u80 (R u78 Z817 78) 80) 96)
  have u112 := (R u96 (R u80 (R u78 Z819 78) 80) 96)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u8 := (R (R (R Z3897 u15 15) u72 72) u79 79)
  have u12 := (R (R (R Z3919 u15 15) u76 76) u79 79)
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u48 := (R (R (R Z3972 u15 15) u79 79) u112 112)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u4 := (R u36 (R u12 (R u8 Z159 8) 12) 36)
  have u40 := (R u48 (R u36 (R u8 Z2029 8) 36) 48)
  have good : Claims4 f s2651124 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z1574 u15 15) u32 32),(R u121 Z2936 121),(R (R Z3979 u15 15) u79 79)⟩,⟨(R (R Z559 u76 76) u79 79),(R u101 Z1996 101),Z3208,(R (R Z559 u76 76) u79 79)⟩,⟨(R u21 Z1050 21),(R u48 Z2341 48),Z3525,(R u21 Z1050 21)⟩,⟨Z1331,Z2682,Z3769,Z1331⟩⟩,⟨⟨(R u1 Z99 1),(R Z1737 u33 33),(R u121 Z2979 121),Z4048⟩,⟨Z897,Z2117,Z3321,Z897⟩,⟨(R u85 Z1111 85),(R (R (R Z2432 u79 79) u112 112) u127 127),Z3601,(R u85 Z1111 85)⟩,⟨Z1372,(R Z2776 u53 53),Z3817,Z1372⟩⟩,⟨⟨Z429,(R (R Z1813 u97 97) u100 100),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z4131⟩,⟨(R Z934 u81 81),(R (R Z2191 u44 44) u59 59),Z3399,(R Z934 u81 81)⟩,⟨(R u85 Z1170 85),(R (R Z2565 u52 52) u58 58),Z3661,(R u85 Z1170 85)⟩,⟨Z1435,(R u63 Z2814 63),Z3854,Z1435⟩⟩,⟨⟨Z495,(R u101 Z1934 101),(R u63 (R u57 Z3118 57) 63),Z495⟩,⟨Z982,(R u37 Z2278 37),Z3491,Z982⟩,⟨(R u57 Z1251 57),(R (R Z2618 u52 52) u59 59),Z3719,(R u57 Z1251 57)⟩,⟨(R (R Z1526 u14 14) u32 32),Z2907,Z3880,(R (R Z1526 u14 14) u32 32)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u96 Z1641 96),(R u121 Z2940 121),Z4024⟩,⟨(R (R (R (R u12 (R Z590 u4 4) 12) u16 16) u28 28) u44 44),(R u57 Z2070 57),(R (R u63 (R Z3232 u59 59) 63) u64 64),(R (R (R (R u12 (R Z590 u4 4) 12) u16 16) u28 28) u44 44)⟩,⟨(R u85 Z1066 85),(R u78 Z2362 78),Z3566,(R u85 Z1066 85)⟩,⟨Z1338,Z2691,Z3778,Z1338⟩⟩,⟨⟨(R u65 Z116 65),(R (R Z1760 u97 97) u100 100),(R u121 Z3027 121),Z4058⟩,⟨Z903,(R (R Z2140 u44 44) u58 58),Z3326,Z903⟩,⟨(R u21 Z1131 21),(R (R u48 (R (R Z2459 u16 16) u40 40) 48) u64 64),Z3611,(R u21 Z1131 21)⟩,⟨Z1390,Z2791,Z3823,Z1390⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R (R u36 (R Z1843 u4 4) 36) u40 40) u44 44) u52 52),Z3098,Z4146⟩,⟨Z944,Z2198,Z3428,Z944⟩,⟨(R u8 Z1201 8),Z2583,Z3668,(R u8 Z1201 8)⟩,⟨Z1470,(R Z2829 u53 53),Z3861,Z1470⟩⟩,⟨⟨Z505,(R u101 Z1939 101),(R (R Z3155 u117 117) u127 127),Z505⟩,⟨Z990,(R u37 Z2291 37),Z3505,Z990⟩,⟨(R u121 Z1274 121),Z2639,Z3737,(R u121 Z1274 121)⟩,⟨(R u96 Z1537 96),(R u57 Z2924 57),Z3884,(R u96 Z1537 96)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u96 (R u80 Z1652 80) 96),(R u121 Z2944 121),Z4031⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R Z2086 u33 33),Z3301,(R (R (R Z642 u5 5) u14 14) u15 15)⟩,⟨(R u21 Z1080 21),(R u78 Z2375 78),Z3572,(R u21 Z1080 21)⟩,⟨Z1353,Z2753,Z3784,Z1353⟩⟩,⟨⟨(R u65 Z129 65),(R u36 Z1771 36),(R u121 Z3040 121),Z4114⟩,⟨Z922,Z2156,Z3333,Z922⟩,⟨(R u21 Z1142 21),(R u57 Z2490 57),Z3639,(R u21 Z1142 21)⟩,⟨(R u96 Z1421 96),Z2796,Z3828,(R u96 Z1421 96)⟩⟩,⟨⟨(R u12 Z462 12),(R u101 Z1891 101),Z3102,Z4162⟩,⟨(R Z959 u17 17),Z2218,Z3434,(R Z959 u17 17)⟩,⟨Z1221,Z2590,Z3707,Z1221⟩,⟨(R u85 Z1490 85),Z2851,Z3866,(R u85 Z1490 85)⟩⟩,⟨⟨(R u12 Z520 12),(R u37 Z1970 37),(R (R Z3179 u58 58) u64 64),(R u12 Z520 12)⟩,⟨(R (R (R Z1015 u4 4) u28 28) u52 52),(R u101 Z2320 101),Z3510,(R (R (R Z1015 u4 4) u28 28) u52 52)⟩,⟨Z1288,Z2644,Z3758,Z1288⟩,⟨(R u96 (R u78 Z1542 78) 96),(R u57 Z2928 57),(R (R Z3964 u15 15) u79 79),(R u96 (R u78 Z1542 78) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u36 Z1724 36),(R u121 Z2975 121),Z4042⟩,⟨(R u78 Z722 78),(R u121 Z2102 121),(R (R Z3311 u112 112) u127 127),(R u78 Z722 78)⟩,⟨(R u85 Z1103 85),(R u63 (R u48 Z2388 48) 63),Z3579,(R u85 Z1103 85)⟩,⟨(R (R Z1364 u28 28) u59 59),Z2767,Z3792,(R (R Z1364 u28 28) u59 59)⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z1782,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z4121⟩,⟨Z927,Z2167,Z3341,Z927⟩,⟨(R u85 Z1156 85),Z2548,Z3654,(R u85 Z1156 85)⟩,⟨(R u96 Z1427 96),Z2806,Z3833,(R u96 Z1427 96)⟩⟩,⟨⟨(R u12 Z475 12),(R u37 Z1911 37),(R u63 (R u57 Z3106 57) 63),(R u12 Z475 12)⟩,⟨Z970,Z2222,Z3445,Z970⟩,⟨(R u57 Z1239 57),Z2594,Z3713,(R u57 Z1239 57)⟩,⟨Z1507,(R (R (R Z2880 u40 40) u52 52) u64 64),Z3875,Z1507⟩⟩,⟨⟨Z532,(R Z1983 u40 40),Z3193,Z532⟩,⟨Z1039,(R u48 Z2330 48),Z3517,Z1039⟩,⟨(R (R Z1312 u28 28) u58 58),Z2675,Z3762,(R (R Z1312 u28 28) u58 58)⟩,⟨(R u78 Z1546 78),(R u121 Z2932 121),(R (R Z3973 u15 15) u79 79),(R u78 Z1546 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u96 Z1580 96),(R u121 Z2937 121),Z4017⟩,⟨(R (R Z560 u76 76) u79 79),(R u101 Z1998 101),Z3209,(R (R Z560 u76 76) u79 79)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u48 Z2343 48),Z3540,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1335,Z2684,Z3774,Z1335⟩⟩,⟨⟨(R u1 Z102 1),Z1755,(R u121 Z2980 121),Z4054⟩,⟨Z898,Z2126,Z3322,Z898⟩,⟨(R u85 Z1112 85),(R (R u48 (R (R Z2456 u40 40) u44 44) 48) u64 64),Z3602,(R u85 Z1112 85)⟩,⟨Z1375,(R Z2777 u53 53),Z3820,Z1375⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R (R u36 Z1839 36) u40 40) u44 44) u52 52),Z3090,Z4141⟩,⟨Z936,(R (R Z2193 u44 44) u59 59),Z3401,Z936⟩,⟨Z1189,(R (R Z2567 u52 52) u58 58),Z3663,Z1189⟩,⟨(R u96 Z1438 96),(R u63 Z2815 63),Z3858,(R u96 Z1438 96)⟩⟩,⟨⟨(R u78 Z502 78),(R u101 Z1936 101),(R u121 Z3137 121),(R u78 Z502 78)⟩,⟨(R Z983 u81 81),(R u37 Z2281 37),Z3495,(R Z983 u81 81)⟩,⟨(R u121 Z1265 121),(R (R Z2619 u52 52) u59 59),Z3721,(R u121 Z1265 121)⟩,⟨(R u96 Z1527 96),Z2910,Z3881,(R u96 Z1527 96)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u96 (R u80 Z1646 80) 96),(R u121 Z2941 121),Z4026⟩,⟨(R (R (R (R u12 (R Z591 u4 4) 12) u16 16) u28 28) u44 44),(R u57 Z2074 57),(R (R u63 (R Z3233 u59 59) 63) u64 64),(R (R (R (R u12 (R Z591 u4 4) 12) u16 16) u28 28) u44 44)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u78 Z2365 78),Z3568,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨Z1339,(R Z2696 u100 100),Z3780,Z1339⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1761 u97 97) u100 100),(R u121 Z3028 121),Z4061⟩,⟨(R Z906 u17 17),(R (R Z2141 u44 44) u58 58),Z3327,(R Z906 u17 17)⟩,⟨(R u21 Z1133 21),(R (R u48 (R (R (R Z2460 u16 16) u40 40) u44 44) 48) u64 64),Z3613,(R u21 Z1133 21)⟩,⟨Z1391,Z2792,Z3825,Z1391⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R (R u36 (R Z1844 u4 4) 36) u40 40) u44 44) u52 52),Z3099,Z4150⟩,⟨Z945,Z2201,Z3430,Z945⟩,⟨(R u96 Z1213 96),Z2586,Z3670,(R u96 Z1213 96)⟩,⟨(R u85 Z1475 85),Z2838,Z3862,(R u85 Z1475 85)⟩⟩,⟨⟨Z512,(R u101 Z1941 101),Z3158,Z512⟩,⟨(R (R Z1011 u28 28) u52 52),Z2299,Z3506,(R (R Z1011 u28 28) u52 52)⟩,⟨(R u121 Z1277 121),Z2641,Z3742,(R u121 Z1277 121)⟩,⟨(R u96 (R u78 Z1538 78) 96),(R u57 Z2925 57),Z3885,(R u96 (R u78 Z1538 78) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u96 Z1654 96),(R u121 Z2945 121),Z4032⟩,⟨(R u78 Z650 78),(R u121 Z2093 121),(R u96 Z3303 96),(R u78 Z650 78)⟩,⟨(R u21 Z1081 21),(R Z2376 u112 112),Z3575,(R u21 Z1081 21)⟩,⟨Z1355,Z2764,Z3787,Z1355⟩⟩,⟨⟨(R u65 Z130 65),(R u36 Z1773 36),(R u121 Z3041 121),Z4116⟩,⟨Z923,Z2164,Z3335,Z923⟩,⟨(R u21 Z1143 21),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3644,(R u21 Z1143 21)⟩,⟨Z1422,Z2797,Z3829,Z1422⟩⟩,⟨⟨(R u12 Z463 12),(R u101 Z1895 101),Z3103,Z4163⟩,⟨(R Z962 u17 17),Z2219,Z3436,(R Z962 u17 17)⟩,⟨(R u96 Z1223 96),Z2591,Z3708,(R u96 Z1223 96)⟩,⟨(R u85 Z1493 85),(R (R Z2856 u117 117) u127 127),Z3868,(R u85 Z1493 85)⟩⟩,⟨⟨(R u12 Z521 12),(R u37 Z1971 37),(R (R Z3180 u58 58) u64 64),(R u12 Z521 12)⟩,⟨Z1029,(R u101 Z2322 101),Z3512,Z1029⟩,⟨Z1305,Z2645,Z3759,Z1305⟩,⟨(R u78 Z1543 78),(R (R (R u57 Z2929 57) u58 58) u59 59),(R (R Z3965 u15 15) u79 79),(R u78 Z1543 78)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u36 Z1726 36),(R u121 Z2976 121),Z4043⟩,⟨Z883,(R u121 Z2106 121),Z3317,Z883⟩,⟨(R u85 Z1106 85),(R u63 (R u48 Z2390 48) 63),Z3589,(R u85 Z1106 85)⟩,⟨(R (R Z1365 u28 28) u59 59),Z2768,Z3810,(R (R Z1365 u28 28) u59 59)⟩⟩,⟨⟨(R (R (R u8 (R Z375 u4 4) 8) u16 16) u40 40),(R Z1791 u33 33),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4122⟩,⟨Z929,Z2168,Z3372,Z929⟩,⟨(R u85 Z1157 85),Z2560,Z3656,(R u85 Z1157 85)⟩,⟨Z1429,(R u63 Z2811 63),Z3835,Z1429⟩⟩,⟨⟨(R Z484 u14 14),(R u37 Z1913 37),(R u57 Z3111 57),(R Z484 u14 14)⟩,⟨Z971,Z2252,Z3446,Z971⟩,⟨(R u57 Z1242 57),Z2613,Z3715,(R u57 Z1242 57)⟩,⟨Z1518,(R (R Z2881 u52 52) u64 64),Z3876,Z1518⟩⟩,⟨⟨(R Z538 u15 15),(R u101 Z1986 101),Z3205,(R Z538 u15 15)⟩,⟨Z1040,(R u48 Z2332 48),Z3519,Z1040⟩,⟨(R (R Z1314 u28 28) u58 58),Z2677,Z3763,(R (R Z1314 u28 28) u58 58)⟩,⟨Z1553,(R u121 Z2933 121),(R (R Z3974 u15 15) u79 79),Z1553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u96 Z1584 96),(R u121 Z2938 121),Z4018⟩,⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),Z2064,Z3210,(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,⟨(R u85 Z1060 85),Z2346,Z3563,(R u85 Z1060 85)⟩,⟨Z1336,Z2686,Z3775,Z1336⟩⟩,⟨⟨(R u1 Z103 1),Z1757,(R u121 Z2981 121),Z4055⟩,⟨Z899,Z2135,Z3323,Z899⟩,⟨Z1129,(R u48 (R (R (R Z2457 u16 16) u40 40) u44 44) 48),Z3603,Z1129⟩,⟨Z1388,(R Z2778 u53 53),Z3821,Z1388⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R u36 (R Z1840 u4 4) 36) u40 40) u44 44),Z3095,Z4144⟩,⟨Z941,(R (R Z2194 u44 44) u59 59),Z3417,Z941⟩,⟨(R u8 Z1194 8),Z2579,Z3665,(R u8 Z1194 8)⟩,⟨(R u21 Z1449 21),(R u63 Z2823 63),Z3859,(R u21 Z1449 21)⟩⟩,⟨⟨(R u78 Z503 78),(R u101 Z1937 101),(R u121 Z3138 121),(R u78 Z503 78)⟩,⟨(R Z985 u81 81),(R u37 Z2284 37),Z3500,(R Z985 u81 81)⟩,⟨(R u121 Z1268 121),Z2630,Z3722,(R u121 Z1268 121)⟩,⟨Z1533,Z2911,Z3882,Z1533⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u96 Z1650 96),(R u121 Z2942 121),Z4027⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u57 Z2076 57),(R (R u63 (R Z3234 u59 59) 63) u64 64),(R (R (R Z639 u5 5) u14 14) u15 15)⟩,⟨(R u21 Z1077 21),(R u78 Z2373 78),Z3569,(R u21 Z1077 21)⟩,⟨Z1340,(R Z2698 u100 100),Z3782,Z1340⟩⟩,⟨⟨(R u65 Z118 65),Z1765,(R u121 Z3029 121),Z4062⟩,⟨(R Z908 u17 17),(R (R Z2143 u44 44) u58 58),Z3328,(R Z908 u17 17)⟩,⟨(R u21 Z1140 21),(R (R u48 (R (R (R Z2461 u16 16) u40 40) u44 44) 48) u64 64),Z3620,(R u21 Z1140 21)⟩,⟨Z1392,Z2793,Z3826,Z1392⟩⟩,⟨⟨Z455,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3100,Z4151⟩,⟨Z954,Z2205,Z3432,Z954⟩,⟨(R u96 Z1217 96),Z2588,Z3680,(R u96 Z1217 96)⟩,⟨(R u85 Z1482 85),Z2839,Z3863,(R u85 Z1482 85)⟩⟩,⟨⟨(R u12 Z515 12),Z1958,Z3166,(R u12 Z515 12)⟩,⟨(R (R (R Z1013 u4 4) u28 28) u52 52),(R u101 Z2304 101),Z3508,(R (R (R Z1013 u4 4) u28 28) u52 52)⟩,⟨(R u121 Z1280 121),Z2642,Z3746,(R u121 Z1280 121)⟩,⟨(R u96 Z1539 96),(R u57 Z2926 57),Z3886,(R u96 Z1539 96)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1712,(R u121 Z2973 121),Z4034⟩,⟨(R u78 Z651 78),(R u121 Z2096 121),(R u96 Z3305 96),(R u78 Z651 78)⟩,⟨(R u21 Z1083 21),Z2382,Z3577,(R u21 Z1083 21)⟩,⟨Z1358,Z2765,Z3789,Z1358⟩⟩,⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),(R u36 Z1774 36),Z3052,Z4117⟩,⟨Z924,Z2165,Z3337,Z924⟩,⟨(R u21 Z1144 21),(R u121 Z2516 121),Z3652,(R u21 Z1144 21)⟩,⟨Z1424,(R Z2802 u117 117),Z3830,Z1424⟩⟩,⟨⟨(R u12 Z473 12),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3104,Z4165⟩,⟨Z967,Z2220,Z3437,Z967⟩,⟨(R u96 Z1226 96),Z2592,Z3710,(R u96 Z1226 96)⟩,⟨Z1496,(R (R Z2858 u117 117) u127 127),Z3873,Z1496⟩⟩,⟨⟨(R u12 Z522 12),(R u37 Z1972 37),(R (R Z3181 u58 58) u64 64),(R u12 Z522 12)⟩,⟨Z1036,Z2325,Z3514,Z1036⟩,⟨(R (R Z1310 u28 28) u58 58),Z2646,Z3760,(R (R Z1310 u28 28) u58 58)⟩,⟨Z1544,(R u121 Z2930 121),(R (R Z3970 u15 15) u79 79),Z1544⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u36 Z1727 36),(R u121 Z2977 121),Z4046⟩,⟨Z894,(R u121 Z2109 121),Z3318,Z894⟩,⟨(R u85 Z1107 85),(R u63 Z2394 63),Z3596,(R u85 Z1107 85)⟩,⟨(R (R Z1366 u28 28) u59 59),Z2770,Z3813,(R (R Z1366 u28 28) u59 59)⟩⟩,⟨⟨(R u1 Z408 1),Z1808,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z4125⟩,⟨(R Z930 u81 81),Z2169,Z3376,(R Z930 u81 81)⟩,⟨(R u85 Z1166 85),(R (R Z2562 u52 52) u58 58),Z3658,(R u85 Z1166 85)⟩,⟨(R u96 Z1431 96),Z2812,Z3837,(R u96 Z1431 96)⟩⟩,⟨⟨(R u78 Z491 78),(R u37 Z1914 37),(R u57 Z3112 57),(R u78 Z491 78)⟩,⟨Z972,(R (R (R Z2271 u76 76) u100 100) u112 112),Z3447,Z972⟩,⟨(R u57 Z1245 57),(R (R Z2615 u52 52) u59 59),Z3716,(R u57 Z1245 57)⟩,⟨(R (R Z1521 u14 14) u32 32),(R (R (R Z2884 u40 40) u52 52) u64 64),Z3878,(R (R Z1521 u14 14) u32 32)⟩⟩,⟨⟨Z554,(R u101 Z1987 101),Z3206,Z554⟩,⟨Z1041,Z2335,Z3521,Z1041⟩,⟨Z1325,Z2678,Z3764,Z1325⟩,⟨(R u63 Z1566 63),(R u121 Z2934 121),(R (R Z3977 u15 15) u79 79),(R u63 Z1566 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z1605 u79 79) u127 127),(R u121 Z2939 121),Z4023⟩,⟨(R (R (R u12 (R Z589 u4 4) 12) u28 28) u44 44),(R u57 Z2067 57),(R u63 Z3231 63),(R (R (R u12 (R Z589 u4 4) 12) u28 28) u44 44)⟩,⟨(R u85 Z1062 85),(R Z2354 u14 14),Z3564,(R u85 Z1062 85)⟩,⟨Z1337,Z2688,Z3776,Z1337⟩⟩,⟨⟨(R u1 Z104 1),Z1758,(R u121 Z2982 121),Z4057⟩,⟨Z901,(R (R Z2138 u44 44) u58 58),Z3325,Z901⟩,⟨(R u21 Z1130 21),(R (R u48 (R (R Z2458 u16 16) u44 44) 48) u64 64),Z3608,(R u21 Z1130 21)⟩,⟨Z1389,Z2790,Z3822,Z1389⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R u36 (R Z1842 u4 4) 36) u44 44) u52 52),Z3097,Z4145⟩,⟨Z943,(R (R Z2195 u44 44) u59 59),Z3427,Z943⟩,⟨Z1195,Z2580,Z3666,Z1195⟩,⟨(R u21 Z1452 21),(R u63 Z2824 63),Z3860,(R u21 Z1452 21)⟩⟩,⟨⟨(R u78 Z504 78),(R u101 Z1938 101),(R u121 Z3150 121),(R u78 Z504 78)⟩,⟨Z989,(R u37 Z2287 37),Z3501,Z989⟩,⟨(R u121 Z1271 121),Z2636,Z3735,(R u121 Z1271 121)⟩,⟨(R u78 Z1536 78),(R u57 Z2923 57),Z3883,(R u78 Z1536 78)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u96 (R u80 Z1651 80) 96),(R u121 Z2943 121),Z4030⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u57 Z2080 57),(R (R u63 (R Z3236 u59 59) 63) u64 64),(R (R (R Z640 u5 5) u14 14) u15 15)⟩,⟨(R u21 Z1078 21),(R u78 Z2374 78),Z3570,(R u21 Z1078 21)⟩,⟨Z1341,(R Z2699 u100 100),Z3783,Z1341⟩⟩,⟨⟨(R u65 Z128 65),(R u36 Z1770 36),(R u121 Z3039 121),Z4063⟩,⟨Z920,Z2152,Z3331,Z920⟩,⟨(R u21 Z1141 21),Z2488,Z3632,(R u21 Z1141 21)⟩,⟨Z1393,Z2794,Z3827,Z1393⟩⟩,⟨⟨Z459,(R u101 Z1889 101),Z3101,Z4152⟩,⟨Z956,Z2217,Z3433,Z956⟩,⟨(R u96 Z1219 96),Z2589,Z3703,(R u96 Z1219 96)⟩,⟨(R u85 Z1488 85),Z2842,Z3864,(R u85 Z1488 85)⟩⟩,⟨⟨(R u12 Z516 12),(R u37 Z1969 37),Z3178,(R u12 Z516 12)⟩,⟨(R (R (R Z1014 u4 4) u28 28) u52 52),(R u101 Z2310 101),Z3509,(R (R (R Z1014 u4 4) u28 28) u52 52)⟩,⟨(R Z1282 u81 81),Z2643,Z3756,(R Z1282 u81 81)⟩,⟨(R u96 Z1541 96),(R u57 Z2927 57),(R (R Z3963 u15 15) u79 79),(R u96 Z1541 96)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u36 Z1723 36),(R u121 Z2974 121),Z4040⟩,⟨(R (R Z670 u69 69) u79 79),(R u121 Z2100 121),(R u96 Z3308 96),(R (R Z670 u69 69) u79 79)⟩,⟨(R u21 Z1085 21),(R u63 (R u48 Z2385 48) 63),Z3578,(R u21 Z1085 21)⟩,⟨(R (R Z1363 u28 28) u59 59),Z2766,Z3791,(R (R Z1363 u28 28) u59 59)⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),(R u36 Z1775 36),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4120⟩,⟨Z925,Z2166,Z3339,Z925⟩,⟨Z1154,Z2541,Z3653,Z1154⟩,⟨(R u96 Z1425 96),(R Z2803 u117 117),Z3832,(R u96 Z1425 96)⟩⟩,⟨⟨(R u12 Z474 12),(R u37 Z1910 37),Z3105,(R u12 Z474 12)⟩,⟨Z969,Z2221,Z3439,Z969⟩,⟨Z1235,Z2593,Z3712,Z1235⟩,⟨Z1500,Z2859,Z3874,Z1500⟩⟩,⟨⟨Z528,(R u37 Z1974 37),(R (R Z3184 u58 58) u64 64),Z528⟩,⟨Z1037,Z2329,Z3515,Z1037⟩,⟨(R (R Z1311 u28 28) u58 58),Z2674,Z3761,(R (R Z1311 u28 28) u58 58)⟩,⟨(R u78 Z1545 78),(R u121 Z2931 121),(R (R Z3971 u15 15) u79 79),(R u78 Z1545 78)⟩⟩⟩,⟨⟨⟨Z88,(R u36 Z1728 36),(R u121 Z2978 121),Z4047⟩,⟨Z896,(R Z2112 u97 97),Z3319,Z896⟩,⟨(R u85 Z1109 85),(R u63 Z2399 63),Z3598,(R u85 Z1109 85)⟩,⟨(R Z1367 u59 59),Z2771,Z3816,(R Z1367 u59 59)⟩⟩,⟨⟨(R u1 Z411 1),Z1811,(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),Z4130⟩,⟨(R Z932 u81 81),Z2170,Z3384,(R Z932 u81 81)⟩,⟨(R u85 Z1168 85),(R (R Z2563 u52 52) u58 58),Z3660,(R u85 Z1168 85)⟩,⟨(R u96 Z1433 96),Z2813,Z3840,(R u96 Z1433 96)⟩⟩,⟨⟨(R u78 Z492 78),(R u101 Z1932 101),(R u63 (R u57 Z3117 57) 63),(R u78 Z492 78)⟩,⟨Z980,(R (R (R Z2274 u76 76) u100 100) u112 112),Z3488,Z980⟩,⟨(R u57 Z1248 57),(R (R Z2616 u52 52) u59 59),Z3718,(R u57 Z1248 57)⟩,⟨(R (R Z1524 u14 14) u32 32),(R (R (R Z2885 u40 40) u52 52) u64 64),Z3879,(R (R Z1524 u14 14) u32 32)⟩⟩,⟨⟨Z558,(R u101 Z1995 101),Z3207,Z558⟩,⟨(R u21 Z1046 21),(R u48 Z2340 48),Z3524,(R u21 Z1046 21)⟩,⟨Z1328,Z2680,Z3767,Z1328⟩,⟨(R u63 Z1571 63),(R u121 Z2935 121),(R (R Z3978 u15 15) u79 79),(R u63 Z1571 63)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
