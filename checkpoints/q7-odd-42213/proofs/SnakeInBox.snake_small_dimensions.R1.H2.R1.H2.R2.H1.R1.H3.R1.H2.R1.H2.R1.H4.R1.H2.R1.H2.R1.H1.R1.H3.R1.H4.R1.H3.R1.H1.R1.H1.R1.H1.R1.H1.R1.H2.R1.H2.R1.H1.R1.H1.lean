import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2753252 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 9076653869361651925142) (lf 140202699579599) (lf 3473729)) (node (lf 7748434236364146507923) (lf 117111747289221) (lf 13429788193594314162220) (lf 3375473)) (node (lf 56628003282983) (lf 15906611405) (lf 1859795) (lf 126457259802696)) (node (lf 12819243183) (lf 1540282755446358086) (lf 141304359002353) (lf 12819243183))) (node (node (lf 13221666949) (lf 16845856923) (lf 15504023779) (lf 3195211)) (node (lf 3691175955) (lf 12027736550504854511622) (lf 62129856897071) (lf 3416479)) (node (lf 127005875298439) (lf 16040714439) (lf 17181884600) (lf 138553766936676)) (node (lf 11879702697) (lf 119311441764553) (lf 3350935) (lf 11879702697))) (node (node (lf 13356032135) (lf 1135011022429913260) (lf 57731273252903) (lf 3473751)) (node (lf 12684796045) (lf 57729259986953) (lf 1144045712428351662) (lf 1736788)) (node (lf 828759099802173604) (lf 16174948553) (lf 1144052860663316666) (lf 828759099802173604)) (node (lf 12282388627) (lf 14698569883) (lf 3326245) (lf 12282388627))) (node (node (lf 1679501) (lf 175926021685296) (lf 62129454243913) (lf 3424613)) (node (lf 55528894275589) (lf 1695949) (lf 1153054011731607728) (lf 125356405981236)) (node (lf 11879686309) (lf 51132995510293) (lf 1720444884832075838) (lf 11879686309)) (node (lf 846776247694688404) (lf 1810637) (lf 3391797) (lf 846776247694688404)))) (node (node (node (lf 9798992004) (lf 101717107974313) (lf 17248805073) (lf 3227973)) (node (lf 46732801122323) (lf 1026932878649892996) (lf 132507057823917) (lf 3482023)) (node (lf 56628540203047) (lf 6376005711) (lf 2089207) (lf 117661971955796)) (node (lf 16040452263) (lf 122610110882003) (lf 17249067249) (lf 16040452263))) (node (node (lf 4764803079) (lf 8389107771) (lf 13134568226422340206660) (lf 3359055)) (node (lf 5838921751) (lf 127008023060679) (lf 69826438291535) (lf 3539325)) (node (lf 22542605918217) (lf 1712209) (lf 2056315) (lf 139653412798566)) (node (lf 1080961229026328744) (lf 14564384969) (lf 3514795) (lf 1080961229026328744))) (node (node (lf 40134925950983) (lf 4228309039) (lf 13208337187768711561254) (lf 3244381)) (node (lf 120956615032972) (lf 12101532530700077023240) (lf 62129856716849) (lf 1966192)) (node (lf 828759099802157192) (lf 5839167571) (lf 1711436586065690684) (lf 828759099802157192)) (node (lf 1387141674136125460) (lf 68725718556749) (lf 3326247) (lf 1387141674136125460))) (node (node (lf 114358739894408) (lf 55531042054213) (lf 62129454227497) (lf 3359079)) (node (lf 99517413531813) (lf 5436448837) (lf 1007667) (lf 139650057355316)) (node (lf 11611185293) (lf 12544200348022960848916) (lf 141304358985951) (lf 11611185293)) (node (lf 1396149973036711974) (lf 16980353237) (lf 3522869) (lf 1396149973036711974)))) (node (node (node (lf 4630683653) (lf 101717040857256) (lf 122060556402896) (lf 3293511)) (node (lf 12147925139) (lf 56630151028807) (lf 139104127590573) (lf 3506547)) (node (lf 100617059377319) (lf 5302181903) (lf 17114783975) (lf 138552693194836)) (node (lf 1450033) (lf 118211661586583) (lf 2105585) (lf 1450033))) (node (node (lf 10134560903) (lf 68723570810925) (lf 130307497435301) (lf 3391829)) (node (lf 118209782145159) (lf 127007486173319) (lf 132507192058063) (lf 3441023)) (node (lf 10920940892388331913224) (lf 1513271052884099148) (lf 8523833435) (lf 10920940892388331913224)) (node (lf 3557187603) (lf 1777865) (lf 3326217) (lf 3557187603))) (node (node (lf 9740205152082650513412) (lf 69823216672815) (lf 1108016365720846502) (lf 3318163)) (node (lf 1351717) (lf 119310502125705) (lf 13577312605488242360368) (lf 116559507521576)) (node (lf 1532077) (lf 14430150867) (lf 139105067180253) (lf 1532077)) (node (lf 99517816152213) (lf 16980353243) (lf 3457321) (lf 99517816152213))) (node (node (lf 1204243) (lf 11953940561512800755716) (lf 68727060930661) (lf 3506535)) (node (lf 125905424130181) (lf 7315497029) (lf 1666398938913718322) (lf 125356540198966)) (node (lf 1433647) (lf 990910679573217476) (lf 140204578824415) (lf 1433647)) (node (lf 11437260579116744491030) (lf 1576312102422495310) (lf 3473719) (lf 11437260579116744491030)))) (node (node (node (lf 13221568645) (lf 16845873339) (lf 140752254075088) (lf 3424585)) (node (lf 14295408773) (lf 47834057990151) (lf 1135037413527748780) (lf 3187075)) (node (lf 127005875314855) (lf 14027448519) (lf 16577650871) (lf 131955757547606)) (node (lf 3288703017) (lf 9076798002144061571222) (lf 3227907) (lf 3288703017))) (node (node (lf 11208351879) (lf 12685058221) (lf 129757741613220) (lf 3539285)) (node (lf 188425) (lf 1035945575865442438) (lf 140203773452463) (lf 1376296)) (node (lf 101716705222821) (lf 1712335) (lf 16980598971) (lf 101716705222821)) (node (lf 12282405043) (lf 14967087323) (lf 3522841) (lf 12282405043))) (node (node (lf 13490004101) (lf 139650796044462) (lf 9076870067985174806694) (lf 3309923)) (node (lf 55528894308389) (lf 972888033719779464) (lf 141303419363505) (lf 131952670539816)) (node (lf 7315267629) (lf 14430134419) (lf 1153060609606779068) (lf 7315267629)) (node (lf 103915996881045) (lf 14832804045) (lf 3326251) (lf 103915996881045))) (node (node (lf 14161191059) (lf 125908377215173) (lf 68727060930605) (lf 3211631)) (node (lf 1026915284316102788) (lf 15906513101) (lf 2023603) (lf 139650191573046)) (node (lf 4228243495) (lf 990910679573102740) (lf 9445881521099733975230) (lf 4228243495)) (node (lf 105015777091735) (lf 14967038159) (lf 3350935) (lf 105015777091735))))) (node (node (node (node (lf 1106053) (lf 9076626847213796245654) (lf 14967087321) (lf 3522881)) (node (lf 1220629) (lf 125907840311429) (lf 13429788191944442740780) (lf 3408241)) (node (lf 30239321546759) (lf 15906480269) (lf 1859763) (lf 131954818023496)) (node (lf 16040468655) (lf 1540282755446358038) (lf 17249067261) (lf 16040468655))) (node (node (lf 13221798021) (lf 9224227824150620029082) (lf 1876069) (lf 3244363)) (node (lf 5838659603) (lf 118211393167559) (lf 69826572574799) (lf 3441021)) (node (lf 819750800968704134) (lf 13893165199) (lf 140753998905528) (lf 139653278580836)) (node (lf 132503030849705) (lf 14564384981) (lf 3416479) (lf 132503030849705))) (node (node (lf 1122313) (lf 1564735) (lf 61029808136231) (lf 3490135)) (node (lf 14832607381) (lf 44535120437257) (lf 1974385) (lf 1753174)) (node (lf 792726454291169416) (lf 1712329) (lf 2072701) (lf 792726454291169416)) (node (lf 1482805) (lf 16846119067) (lf 3211559) (lf 1482805))) (node (node (lf 113261375774854) (lf 1613893) (lf 62129454243881) (lf 3457381)) (node (lf 10773132750418941878276) (lf 1794253) (lf 1153054011597390000) (lf 126455917625396)) (node (lf 12685025453) (lf 1531274456545771588) (lf 1720444884831944766) (lf 12685025453)) (node (lf 846777897163456660) (lf 2072797) (lf 3424565) (lf 846777897163456660)))) (node (node (node (lf 2483101701) (lf 12416639157) (lf 14832836817) (lf 3260741)) (node (lf 5704425477) (lf 1026937276964839556) (lf 139104396091565) (lf 3539313)) (node (lf 56628540137479) (lf 7449747535) (lf 2023655) (lf 125358553464916)) (node (lf 12819226767) (lf 119311441748119) (lf 17249050865) (lf 12819226767))) (node (node (lf 2617434119) (lf 4094074925) (lf 13134568226422340206628) (lf 3211601)) (node (lf 47832446984211) (lf 118210990497927) (lf 69826438291503) (lf 3359103)) (node (lf 10920940892388331929636) (lf 62127843434569) (lf 8523849851) (lf 138554572243056)) (node (lf 1466419) (lf 14564368585) (lf 3547567) (lf 1466419))) (node (node (lf 2751537157) (lf 8523341879) (lf 13208364209916567142438) (lf 3277149)) (node (lf 120958896783500) (lf 12101532530700077006856) (lf 13577312605488510992464) (lf 2064508)) (node (lf 483375) (lf 6107603027) (lf 1711436586065559612) (lf 483375)) (node (lf 1387137825643986964) (lf 1567303803656110156) (lf 3375401) (lf 1387137825643986964))) (node (node (lf 936845489046913160) (lf 46734143692805) (lf 57731139051561) (lf 3408231)) (node (lf 125905692598437) (lf 6241787981) (lf 811091) (lf 109963377180726)) (node (lf 15906218149) (lf 1531274456545656852) (lf 141304358953199) (lf 15906218149)) (node (lf 1396149973036711958) (lf 1826911) (lf 3359031) (lf 1396149973036711958)))) (node (node (node (lf 4630814725) (lf 94905178124558541550665754) (lf 140752388325592) (lf 3342663)) (node (lf 14295408787) (lf 56630687899719) (lf 130307497500845) (lf 3539315)) (node (lf 96218610196615) (lf 7449862223) (lf 17114783959) (lf 139652204838996)) (node (lf 3288719401) (lf 135804653068439) (lf 3162371) (lf 3288719401))) (node (node (lf 11208302727) (lf 12685107381) (lf 129757741859012) (lf 3424597)) (node (lf 100065692762246) (lf 127008023044231) (lf 132507192058031) (lf 3473791)) (node (lf 101716168335525) (lf 14027448521) (lf 8523833403) (lf 101716168335525)) (node (lf 3959873587) (lf 6376104027) (lf 3375385) (lf 3959873587))) (node (node (lf 11342520455) (lf 140200551866551) (lf 1071983720075411622) (lf 3342687)) (node (lf 29140078370853) (lf 119311039013061) (lf 13577312604388730732592) (lf 117659019165736)) (node (lf 1532079) (lf 14698586323) (lf 139105067180221) (lf 1532079)) (node (lf 103916265447589) (lf 1810651) (lf 3522857) (lf 103916265447589))) (node (node (lf 1543675923) (lf 11953940565911115702276) (lf 62129722662989) (lf 3539303)) (node (lf 125906229502117) (lf 7315628109) (lf 2056439) (lf 126456051843126)) (node (lf 3288719399) (lf 990910679573217428) (lf 140204578824383) (lf 3288719399)) (node (lf 101717107957927) (lf 1576329145188302926) (lf 3506487) (lf 101717107957927)))) (node (node (node (lf 11074117765) (lf 12819325083) (lf 1859683) (lf 3457353)) (node (lf 14295670933) (lf 56630687883271) (lf 1957999) (lf 3219847)) (node (lf 127004935774343) (lf 14966989007) (lf 16577667257) (lf 139652339056726)) (node (lf 7583703085) (lf 9076770979996205891734) (lf 3252619) (lf 7583703085))) (node (node (lf 13355835527) (lf 139100905971885) (lf 1892455) (lf 3359063)) (node (lf 153933104447496) (lf 1646665) (lf 131407143362735) (lf 1474612)) (node (lf 101716168319113) (lf 14027432137) (lf 17114816731) (lf 101716168319113)) (node (lf 12550840499) (lf 14832853203) (lf 3326235) (lf 12550840499))) (node (node (lf 110512261111941) (lf 4228358193) (lf 62129454243941) (lf 3342691)) (node (lf 55528088969221) (lf 972891882211819656) (lf 141303419347121) (lf 139649252048936)) (node (lf 4094009381) (lf 14698569875) (lf 1153060608667254972) (lf 4094009381)) (node (lf 846777897163571364) (lf 16980353237) (lf 3309873) (lf 846777897163571364))) (node (node (lf 10403111059) (lf 117111478853765) (lf 68726792429645) (lf 3285391)) (node (lf 1026919682631049348) (lf 14832738501) (lf 2056419) (lf 116561655005256)) (node (lf 7449468967) (lf 1761367) (lf 9445881521099197104318) (lf 7449468967)) (node (lf 101717107859607) (lf 17114587351) (lf 3375425) (lf 101717107859607))))) (node (node (node (node (lf 1204357) (lf 9076653869361651826838) (lf 14967054545) (lf 3547567)) (node (lf 3556941843) (lf 125908377182341) (lf 139104396091621) (lf 3441009)) (node (lf 56628540153895) (lf 8707854109071898083468) (lf 1728691) (lf 138551887888456)) (node (lf 12819226791) (lf 1540278906820018198) (lf 17249067249) (lf 12819226791))) (node (node (lf 1105927) (lf 1548349) (lf 59930162520101) (lf 3293515)) (node (lf 3691175943) (lf 127007486189767) (lf 69826572574767) (lf 3473789)) (node (lf 1384489) (lf 16040845519) (lf 16510550200) (lf 131956831289446)) (node (lf 11879686313) (lf 14564384969) (lf 3449251) (lf 11879686313))) (node (node (lf 2751537159) (lf 4228341815) (lf 13208364209916567371846) (lf 3539287)) (node (lf 14832607373) (lf 12101532530700077023300) (lf 62129856946257) (lf 1867876)) (node (lf 828755251310133384) (lf 1974481) (lf 68727732019293) (lf 828755251310133384)) (node (lf 29140480991253) (lf 1810525) (lf 3227943) (lf 29140480991253))) (node (node (lf 11879424137) (lf 46734412161093) (lf 57731273269289) (lf 3506533)) (node (lf 10773348923201055662084) (lf 1794255) (lf 1007715) (lf 131953475846196)) (node (lf 15906250925) (lf 1531274456545771540) (lf 1720444884026638398) (lf 15906250925)) (node (lf 1499191) (lf 139103053717709) (lf 3473717) (lf 1499191)))) (node (node (node (lf 4630585349) (lf 12416639145) (lf 17248788697) (lf 3342661)) (node (lf 5704687637) (lf 1630279) (lf 132507057627309) (lf 3359091)) (node (lf 10846928735012546469894) (lf 6375989319) (lf 2023639) (lf 126458065109076)) (node (lf 16040583343) (lf 122610110881991) (lf 2105597) (lf 16040583343))) (node (node (lf 4764917767) (lf 8389107765) (lf 13134550210374361710628) (lf 3342673)) (node (lf 47832446984199) (lf 127007083520135) (lf 13503521126143398363182) (lf 3383707)) (node (lf 10920940888539839889416) (lf 62127843418185) (lf 8389615707) (lf 139654083887216)) (node (lf 3691421747) (lf 1777877) (lf 3383707) (lf 3691421747))) (node (node (lf 4899020805) (lf 8523341871) (lf 131407143297191) (lf 3342685)) (node (lf 990895282450497676) (lf 114912455614661) (lf 13577312605488510992432) (lf 2080894)) (node (lf 163831125229612) (lf 5704933395) (lf 14020088513050138345532) (lf 163831125229612)) (node (lf 1387141674136010772) (lf 1567320846287716428) (lf 3408169) (lf 1387141674136010772))) (node (node (lf 114361021612172) (lf 55531042086981) (lf 62129453998121) (lf 3424615)) (node (lf 99517145063557) (lf 7315529805) (lf 811059) (lf 116560447045686)) (node (lf 15906349229) (lf 117112149942421) (lf 141304358887647) (lf 15906349229)) (node (lf 1396146124410372118) (lf 69825364451415) (lf 3408183) (lf 1396146124410372118)))) (node (node (node (lf 9463472261) (lf 12819341499) (lf 140752388325584) (lf 3375433)) (node (lf 117110136283283) (lf 47833655336967) (lf 1080994217999302828) (lf 3252619)) (node (lf 127005338443943) (lf 7449731087) (lf 16577781975) (lf 125358687682646)) (node (lf 62125695688745) (lf 9076798002144061571270) (lf 3187075) (lf 62125695688745))) (node (node (lf 13355786375) (lf 139100906021045) (lf 129757741858980) (lf 3473749)) (node (lf 117657878806662) (lf 963883583378350214) (lf 140203907735759) (lf 3506559)) (node (lf 101716705222823) (lf 132505178595529) (lf 17114833147) (lf 101716705222823)) (node (lf 3691405331) (lf 6376087635) (lf 3408153) (lf 3691405331))) (node (node (lf 110512261111943) (lf 140200551833775) (lf 1108012517094375590) (lf 3514795)) (node (lf 55528357437477) (lf 119310502109321) (lf 141303419363565) (lf 125355600674856)) (node (lf 12483674284) (lf 14295916691) (lf 1153060609606910172) (lf 12483674284)) (node (lf 103916265447573) (lf 14832853205) (lf 3244331) (lf 103916265447573))) (node (node (lf 1812127763) (lf 117111747322053) (lf 62129722662957) (lf 3309933)) (node (lf 125906229436549) (lf 14027432133) (lf 2023651) (lf 131953610063926)) (node (lf 4228259887) (lf 972894631594852500) (lf 9445881521099734106334) (lf 4228259887)) (node (lf 101717107957911) (lf 14967070935) (lf 3522871) (lf 101717107957911)))) (node (node (node (lf 13221601413) (lf 16845889723) (lf 6913040483) (lf 3490121)) (node (lf 117110136283269) (lf 12027664488512367419398) (lf 69826572574823) (lf 3375485)) (node (lf 127005875364007) (lf 16040730831) (lf 17248755897) (lf 126459138850916)) (node (lf 7583703081) (lf 9076798002144061472918) (lf 3293443) (lf 7583703081))) (node (node (lf 11208417415) (lf 16980091061) (lf 61029942616135) (lf 3408215)) (node (lf 155037179535378) (lf 40136939708425) (lf 1080995317645164718) (lf 1490998)) (node (lf 101716705222793) (lf 16174948557) (lf 17114816699) (lf 101716705222793)) (node (lf 12148170899) (lf 16846135515) (lf 3178789) (lf 12148170899))) (node (node (lf 13490266249) (lf 516157) (lf 57731273498697) (lf 3375461)) (node (lf 29140078338053) (lf 972891882211803272) (lf 1153054011731837136) (lf 100067638165556)) (node (lf 7315234853) (lf 981902380739747986) (lf 2089087) (lf 7315234853)) (node (lf 846777897163571348) (lf 1810645) (lf 3309875) (lf 846777897163571348))) (node (node (lf 14161207443) (lf 125907571875973) (lf 68726792429613) (lf 3309935)) (node (lf 1368103) (lf 15906480325) (lf 2056403) (lf 117661166649416)) (node (lf 7449600047) (lf 52232641470535) (lf 9445881518900173848766) (lf 7449600047)) (node (lf 7010591510958326464662) (lf 17114587343) (lf 3408193) (lf 7010591510958326464662))))) (node (node (node (node (lf 1204359) (lf 9076653868811560468630) (lf 17248805081) (lf 3178821)) (node (lf 5704425491) (lf 954875284611965060) (lf 132507057823949) (lf 3457393)) (node (lf 56627600613383) (lf 5436465223) (lf 1126035161941164210) (lf 139651399532616)) (node (lf 11745419407) (lf 1540282755446259734) (lf 2105599) (lf 11745419407))) (node (node (lf 2617319431) (lf 4094124085) (lf 59930162274341) (lf 3342667)) (node (lf 5838659591) (lf 113812943986823) (lf 62129856700463) (lf 3506557)) (node (lf 26940786663461) (lf 16040714383) (lf 17181638840) (lf 138553901154406)) (node (lf 132503030833321) (lf 1777879) (lf 3482023) (lf 132503030833321))) (node (node (lf 4899020807) (lf 8523341883) (lf 13208364209916567371814) (lf 3178845)) (node (lf 103364428988556) (lf 12101532526851584983048) (lf 62129856946225) (lf 1884262)) (node (lf 828759099802173576) (lf 1728595) (lf 1711436586065690716) (lf 828759099802173576)) (node (lf 1387141674136125476) (lf 68725718605909) (lf 3309863) (lf 1387141674136125476))) (node (node (lf 96766553849992) (lf 55530505183301) (lf 62129454227529) (lf 3539301)) (node (lf 10773348927599370608644) (lf 14631420108) (lf 1007699) (lf 138550545711156)) (node (lf 12684992677) (lf 1531270608053633044) (lf 141304358985967) (lf 12684992677)) (node (lf 34638307680295) (lf 14832804045) (lf 3506485) (lf 34638307680295)))) (node (node (node (lf 2483200005) (lf 12416622761) (lf 1153043565163249872) (lf 3227975)) (node (lf 46732801122309) (lf 47834058006599) (lf 139104127590605) (lf 3391859)) (node (lf 10847144907794660253702) (lf 7449731143) (lf 2023607) (lf 131955623329876)) (node (lf 16040452239) (lf 119311441649815) (lf 17249050865) (lf 16040452239))) (node (node (lf 4765048839) (lf 8389107757) (lf 13134568226422339960868) (lf 3375445)) (node (lf 118209782145171) (lf 127008023109831) (lf 140203907735783) (lf 3408255)) (node (lf 10920940892388331929608) (lf 1513254010252525640) (lf 8389615675) (lf 139654889193596)) (node (lf 3959857203) (lf 14564368585) (lf 3227913) (lf 3959857203))) (node (node (lf 4899282953) (lf 69823216705591) (lf 1108016365720846534) (lf 3211615)) (node (lf 120958896734348) (lf 110514274869385) (lf 111225344864161882050265136) (lf 109962437656616)) (node (lf 1433773) (lf 5839151123) (lf 1711436585126035516) (lf 1433773)) (node (lf 101716973740197) (lf 14832853205) (lf 3424553) (lf 101716973740197))) (node (node (lf 114361021612168) (lf 55531042021381) (lf 1941613) (lf 3457383)) (node (lf 125906229469349) (lf 6241755205) (lf 679987) (lf 117659958689846)) (node (lf 15906218125) (lf 121510599237829) (lf 141304358887615) (lf 15906218125)) (node (lf 1396149973036613654) (lf 69825364418639) (lf 3424567) (lf 1396149973036613654)))) (node (node (node (lf 11074084997) (lf 12685107355) (lf 140752388292816) (lf 3408201)) (node (lf 12147925125) (lf 56630687948871) (lf 1135039063399170220) (lf 3449251)) (node (lf 100616656707719) (lf 100949364644900102929432590) (lf 16577781943) (lf 126458199326806)) (node (lf 7583703087) (lf 8191327264458147414166) (lf 3195139) (lf 7583703087))) (node (node (lf 10134610055) (lf 16980091067) (lf 125909249589412) (lf 3490133)) (node (lf 188437) (lf 1035941177416278150) (lf 140203773452495) (lf 3539327)) (node (lf 101716168335497) (lf 16174948559) (lf 16980599003) (lf 101716168335497)) (node (lf 11289668611578937106450) (lf 8255168603) (lf 3490073) (lf 11289668611578937106450))) (node (node (lf 11342520453) (lf 105015844192430) (lf 1108016365720617126) (lf 3228003)) (node (lf 29139809902597) (lf 972891882211819716) (lf 141303419363537) (lf 126455112319016)) (node (lf 3288703013) (lf 14698602707) (lf 1153060609606910140) (lf 3288703013)) (node (lf 101716973625493) (lf 16980353243) (lf 3309867) (lf 101716973625493))) (node (node (lf 10134659219) (lf 125907840344261) (lf 68727060930637) (lf 3342701)) (node (lf 810742502202318980) (lf 14832771277) (lf 2023635) (lf 138550679928886)) (node (lf 7449485359) (lf 990909030104334484) (lf 9445881521099734106302) (lf 7449485359)) (node (lf 105015777091751) (lf 17114587355) (lf 3391803) (lf 105015777091751)))) (node (node (node (lf 11074183301) (lf 12550824091) (lf 194620404039779) (lf 3162443)) (node (lf 1237015) (lf 12027736546106405347334) (lf 62129856897103) (lf 3391869)) (node (lf 127005338427527) (lf 14966972615) (lf 17181884632) (lf 131956697071716)) (node (lf 11216124826914795126824) (lf 14564384981) (lf 3326211) (lf 11216124826914795126824))) (node (node (lf 13355901063) (lf 16980091053) (lf 61029942616103) (lf 3424599)) (node (lf 119859250946194) (lf 44535120453641) (lf 1144046262788145326) (lf 1638472)) (node (lf 6789194545579406164104) (lf 1712333) (lf 16846119099) (lf 6789194545579406164104)) (node (lf 12550856883) (lf 16846151899) (lf 3309861) (lf 12550856883))) (node (node (lf 900812293645844612) (lf 499761) (lf 57731273498665) (lf 3391845)) (node (lf 55528894341157) (lf 181425459019852) (lf 1153054011731837104) (lf 109963242962996)) (node (lf 7315365933) (lf 1744981) (lf 1720444884832075870) (lf 7315365933)) (node (lf 828761849185206420) (lf 16980353229) (lf 3375413) (lf 828761849185206420))) (node (node (lf 14161240211) (lf 125908377247941) (lf 13429734148748914294828) (lf 3342703)) (node (lf 30239724216359) (lf 13758931085) (lf 2056371) (lf 125357748158536)) (node (lf 11879702695) (lf 52232641372183) (lf 17249067261) (lf 11879702695)) (node (lf 9076653869361651925158) (lf 140202699612375) (lf 3440961) (lf 9076653869361651925158))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x812398c2930701 0x8020fec1fd09f2 0x3b40f142058372 0x14ac2b14733812e) (w 0x1cde1a483828e6b 0x1ce62a384e706c5 0x16942d386a30c6a 0x119c21786610cc6)) (q (w 0x197a2d3c47104d2 0x2340e4473b8d42 0xe5239fc1ad0e7b 0x18ea3a0c5130802) (w 0x1d1630a87438d5a 0x1a7a3a3c6ad0bd5 0x140c22847498d42 0x12742b0474b89f2))) (q (q (w 0x13dc27e85748e9b 0x33c10b80be8e9f 0x1d0c2d947518192 0x158c27481ea8ea7) (w 0x16942d486b10be6 0xe0a3aac63f0c86 0xfdc173475789de 0xd923adc3fd0eb3)) (q (w 0x144c1cc475d8692 0x1d8635686aa8ebf 0x13dc1ce47638d3a 0xfe41518397872e) (w 0x27413d8374873b 0x1d9e3a486828ecb 0x15523b4c4cb0a8e 0x1074222476b89e6)))) (q (q (q (w 0x18ec356862e8edb 0x1dc635085fc8edf 0x15623b9c69b0c41 0x1dbc1b347758a6a) (w 0x16b434684f08eef 0x1a3634b85e28b5b 0x1de633786890c81 0x18c23bdc7470bbd)) (q (w 0xaa422a477d8d42 0x1dc63b885e08eff 0x18ca3c0c2a90735 0x139c2af47838d2e) (w 0x9d41b847858702 0x1e2612585628f0f 0x17ea3c5c20f0a4d 0x160c3ba478d8d5a))) (q (q (w 0x1e3e356869c8eeb 0xde23c8c4f903b9 0xd0420c479384ea 0x1e5e0d681ca8f2b) (w 0x156a3ccc6ad0d01 0x1944312479b890a 0x1e760a682df0bae 0x7723cfc50d0a45)) (q (w 0xc543c247a1837a 0x16842ec43118622 0xd441b94315829a 0x1e1611e85588bb3) (w 0xb6a1f4c3e906e5 0x5523d1c2d905ea 0x1a842f047a582c2 0x18dc32a85e68f4f))))) (q (q (q (q (w 0xd9c3d5c1cb0f53 0x198c34486348f5b 0x1ec621683670f5f 0x1ece08c851708ad) (w 0x5523dac23d03b9 0x1e34355425384a6 0x1ede32a86368f1b 0x156a3dcc20f0a41)) (q (w 0x1ab433447bb88de 0x1efe27783668f7b 0x148a2ebc5d70299 0xf8c20c47c18a12) (w 0x1f161e284188f87 0x1584355c7990d55 0x1f1e15282e68f33 0x13023e4c3e30f09))) (q (q (w 0xbf426e47cb8642 0x1ed60dc87b48f9b 0x1a8a346c68d0d45 0x1a342a547cf8d2e) (w 0xef61de85068fa3 0xb723e9c3e70f25 0x15a42a047d58086 0x1a722b4c153077e)) (q (w 0x152c0f487d78e8e 0x7a23ecc52b0496 0xbf424b47db8496 0x1f7e29f85068fbb) (w 0x19e23f0c5ab0d51 0x19e625682df0ee6 0x1ac431fc6970c7d 0x18623f2c3810fc7)))) (q (q (q (w 0x1f842a447e78d2e 0x14d42ba47e18bea 0x17be34b85ee8fd3 0x1a542cc47eb8d62) (w 0x1fbe00085d50fdb 0x10cc21b816b092d 0x5940b581488fe3 0x8ec0aa47f3892e)) (q (w 0x173e34b85ce8477 0x188a11dc2350475 0x1fb616f80010fda 0x188a3fac2850fe1) (w 0x139421547f78d2a 0x1fee0dc81de8ff3 0x1ff631886a10c2d 0x7a23ffc48f0869))) (q (q (w 0x6b40f4480189da 0x8dc11f81549007 0x8fe06c842c846f 0x2022cfc5a10b3d) (w 0x136c3ee4081837a 0x10d40a4843702ca 0x10a226dc20f01de 0x18c432f836309d6)) (q (w 0x6fc28345a18b46 0x197e32a86428c63 0x16416e47dd8be6 0x1e8604887a080b3) (w 0x200a402c1bf02a9 0x14dc28348078496 0x202e116873e9013 0x8b40e4480d8bce)))))) (q (q (q (q (q (w 0x1bc423886f4901f 0x204e1a483809023 0x1372246c48d09b9 0x147a40ac4e102ca) (w 0x12621c6c57d071a 0x48a40bc4dd102a 0x55240cc17f026a 0x674097453d8a7a)) (q (w 0x20763ee81ec9037 0x8b440fc4790a91 0x187632a861c9043 0x16e2411c4c70a91) (w 0x9a41b145b98b56 0x209e3c186a2904b 0x11bc131854706d6 0xd92414c435086e))) (q (q (w 0x18dc415c54b09ce 0x179c2d285a90d46 0x166400045a98bc6 0x18cc1b245998b36) (w 0x72435184ef0b4a 0x8b42cdc5a90a96 0x178e19484dc8b4b 0x137c27082f90931)) (q (w 0x18ce23582c689bf 0x20b637f84710e05 0x18ca3efc3570fbd 0x2342d24633809e) (w 0x1bc413486ea8b4b 0x20c61788546905f 0x20ce08e88050401 0x76a41ac08306d5)))) (q (q (q (w 0x16ac2e948378372 0x17d62d585f48ba7 0x1e5a41cc11502a9 0x16ac2f44797811a) (w 0x1fbe3f7814c8b57 0x1fea41dc46f0a8d 0x16a40e4483d8416 0x8b404685a989d2)) (q (w 0x17540a645a58b4a 0x151c4138364829b 0x20fe27284288bab 0x1c7a420c04f058d) (w 0x188c16f484388d6 0x8e411981548c47 0x1a1e34486868473 0x211613484670589))) (q (q (w 0x185a12bc15104ad 0x7c0ee48478e76 0x212e0b381dc9093 0x186a426c08d0395) (w 0x1ff41b3461b8d12 0x21461058836909f 0x10d2429c20b0409 0x1df42da48558922)) (q (w 0x16542c9800090af 0x16563a185de8b27 0xe122e8c6890ba1 0x20741c248598ea6) (w 0x21362d5884c903b 0x1bd242dc0a90d85 0xf141b9485d8152 0xebc292485f8106))))) (q (q (q (q (w 0xe1427781ec90c3 0x2196142843690c7 0x1522433c1bd0165 0x13a42a54869845a) (w 0x168c2f0869f0392 0x178614283788b47 0x1a7e1aa81c10a0d 0x21ae32a8665085d)) (q (w 0x17ae2f586ad0b95 0x141a436c4710a8d 0x193a10fc221043e 0x902110c2df0ee6) (w 0x1f741c24217842e 0x13323b9c1f10483 0x1e223eec55f0d56 0xec415a486f8a56))) (q (q (w 0x15f418f851f10e3 0x48c0c2838d871a 0xc8c03748738082 0x147c1d882b50632) (w 0x1dec0e448758082 0x21cc09b887490ef 0x104226850b1032 0x21cc1d3851e90e7)) (q (w 0x7dc1c648738a16 0x1134020850b10e6 0xe36366850b0a42 0x10d2439c20b0a41) (w 0x98c1bc487585fa 0x21ee413836290f3 0x4aa43ec2690a9e 0x161c366487f8ba6)))) (q (q (q (w 0x1ab432e438d871a 0x220e276842a9103 0x17a433088858396 0x1aa435186050d2e) (w 0x221e027812e8bd3 0x1e64266488988da 0xe1427584448f33 0x1e7e1d3879e9117)) (q (w 0x1342446c49d0abd 0x1ac2447c55f0d56 0x164429048918d2e 0x6a244ac50b1127) (w 0x225e0c0825902a2 0x22660a7815104b1 0x226e285842108a9 0x227600280030169))) (q (q (w 0x198244fc7fd0595 0x10bc2a487cf8f9e 0x228e1fc83949143 0x21260dc884910a1) (w 0x22961ab83f50729 0x146405783590735 0x1cdc3b78364914f 0x15243c786689153)) (q (w 0x19a620e8471088e 0x76a3c7c3b10a49 0x22ae0a881bb01f2 0x22b601f80410405) (w 0xb1a457c321097d 0x12ac3ce4847908e 0x13ac22448b18952 0x22d63a282c69167))))))) (q (q (q (q (q (q (w 0x1a1245bc42108a1 0x19b426688b98d2e 0x127433448bb888e 0x1dbc1c246698a56) (w 0x22f61a482930eba 0x13b432a86710891 0x190e1c287730c86 0x15323b9c33b0831)) (q (w 0x9b423d8369104e 0x198634b86608a9b 0x155a45fc7af0851 0x224433648c188de) (w 0x223e295888e9123 0x105a337c6890cdd 0x1062461c33707f2 0xf4c20948c587c2))) (q (q (w 0x11c42a448c787ea 0x9a423888a09193 0x11c443586369143 0x3f404f82028c6f) (w 0x198e344866290d7 0x1862344c50b0a49 0x13fc0ee46199172 0xf1404185591173)) (q (w 0x10ba465c36306ce 0x77406884ff1182 0xa3422a48c183c6 0x4740ff48cd81fa) (w 0x22ce4598384919f 0x155a468c03d0245 0x127438648d3890a 0xd2438b48d58e1e)))) (q (q (q (w 0xa4c38148d78e1a 0x220431d48d98e32 0xa4c1348385085a 0x6043d2463b883a) (w 0x220601a84548f4b 0x77a46dc50303b5 0xbe420c48dd8a06 0x23861a084e091bf)) (q (w 0xe5a2cfc59f0001 0xfec1cb48e387ea 0x239e090820291cb 0x962474c34300dd) (w 0x9541294259842a 0x23ae07a81de84a7 0x80a476c18903fd 0x23be0dc8205030a))) (q (q (w 0x111a478c6190591 0x145c46748f3883a 0x23d628b8204919f 0x81610288ef04b1) (w 0x77a12cc2ad05b5 0x213c163484b9096 0x180e302860291ef 0x1816149841d0891)) (q (w 0x7720d4c1610351 0x152a102c1b9040a 0xd0416d48f98a56 0x23f601e81fe91f7) (w 0xd9a47fc8910ac9 0x1a5c33646378c6e 0x121c13b84328cdb 0x24061f584128d2f))))) (q (q (q (q (w 0x22a2481c421089d 0x14ac45048a98692 0x241e2958560920b 0x1822484c3b10a4d) (w 0x9c4304c2df0fee 0x15ec279857c8fef 0x1c1413487208af7 0x6c0b480f88afb)) (q (w 0xe761d2839c9217 0x21ca429c50f10a5 0x164448448738a1e 0x21261058848921b) (w 0x1812487c50b0f1d 0x145c419460588ba 0x19a622d86689067 0x1532482c4671209))) (q (q (w 0xfbc188454d8792 0x228623388a08623 0x22cec59d0001 0x17740db40018b2e) (w 0x84e2fb8212836f 0xb7a2cbc61f05bd 0x189416f45dd8c42 0xb7e31382de8bef)) (q (w 0x107a18bc629062d 0x196c20f461f8cae 0x107e32c841e8c43 0x13c2312c68f09e1) (w 0x1a4427846278d26 0xc5e356831689e3 0x1892109c6a10425 0x19542db46258d42)))) (q (q (q (w 0x165e34c85968b6f 0x1772000c69b0001 0x1a542d745dd8d36 0x171634a85c48b5f) (w 0x187a307c6950c1d 0x19ec305461f8d2a 0x184632886108c17 0x17da2cec6510b39)) (q (w 0x17e42e045f78ca2 0x16ee2fc85ba8b83 0x16c22e4c5f90b91 0x20cc0fe45b18bf2) (w 0x18a622e863a8bf3 0x2231dc0d91109 0x1fba328c35504f6 0x35c32ac1b1035e))) (q (q (w 0x3e206bc1cd0392 0x195e0ef884b002e 0x16ac3308883038d 0x11c42a486a90d46) (w 0x115232cc0d908d2 0x19ee08c865b8a2e 0x1adc347c5f503d5 0x12540b685588d23)) (q (w 0x1c8c1348706892b 0x1a5608b80088d27 0x1cda24ac4950aa9 0x46422846998eaa) (w 0x1794331842a8d37 0x11a432c81c709ca 0x1964274847101b2 0x6040c580668cb3)))))) (q (q (q (q (q (w 0x1ab60c780668d43 0x22ac0dd801f03b5 0x10ac27285469067 0x1fb2442c73b0e92) (w 0x7aa455c34d0696 0x1efc0e448839106 0x166a3dfc7a70efa 0x41c3f7459b8b52)) (q (w 0x14d42bc45a98202 0x7c0b580f89223 0x156427f81db03ba 0x20cc0ee49138ab6) (w 0x2842cc48338376 0x1d603a80bc922b 0x23ca05ec4fd0735 0x6cc3f74917820a))) (q (q (w 0x17dc33a84828fdf 0x24660da81ea8907 0xf143dd40a18142 0x247627781ea9237) (w 0x112248fc5390ab1 0xdca490c41d020a 0xf943c349238136 0x249604e837287cb)) (q (w 0x249e20e849d0889 0xb2a494c4e903d1 0x2452495c04f04d2 0x14ac4644915814a) (w 0x1c46388870b125b 0x1582497c59d0b7d 0x18320bac17502ee 0x2bc004460d8b3e)))) (q (q (q (w 0x9b42d049318162 0x20fc2a345a188f6 0x1122499c47b05d2 0xc4c222402d805a) (w 0xae015802c926b 0x10a2016c4af09c1 0xbcc2174937883a 0x13fc2ac493985de)) (q (w 0xc5433b493b83c2 0x24fe2768428927b 0x113a4a0c2f30851 0x13c16449438552) (w 0x151421285ac928b 0x251e41f8548884b 0x4c24a4c0230011 0x15824a5c0db0096))) (q (q (w 0x12d43f4494d8a66 0x17dc33a847e929f 0x64c0cc85d68ceb 0x12cc08e84508327) (w 0xaac058839a92a3 0xd2c1b149538a32 0x255e082812c92ab 0x151c3e7c7cf0851)) (q (w 0xa224acc47b05d2 0x256e1b9837505f6 0x19ca4aec263058d 0xe8c1b9495f8bea) (w 0x11b4421496186a2 0x258e15182e69087 0x25962fd874703d5 0xb624b3c0950011))))) (q (q (q (q (w 0x48a4b4c7a30516 0x25ae22a844f0312 0x25b616d801905ad 0xdd24b7c28b05ad) (w 0x1d842b04971812a 0x12f60c684bc92e7 0x10ac47981270999 0x2c41cb49758d0e)) (q (w 0xd6400449778556 0x25ee295855e92f3 0x7724bec4b5102d 0x147a4bfc09b0472) (w 0x4b24c0c5090b0a 0x13dc1b9412d8bd6 0x12fa4c1c8610136 0x184c1504985863a))) (q (q (w 0x261e14889348543 0x99e133847b0851 0xa724c4c2fd0511 0x1edc1b1429d805e) (w 0x9b439c498b8cca 0x26363a4877d08f6 0x263e124810903d1 0xc2e18583070889)) (q (w 0x56037801500d9 0x38a4c8c3ff0729 0x22c1b5499382ba 0xe34228499584de) (w 0x265e284855d089e 0xb9a4ccc321056d 0x1aba4cdc3d9079e 0x14ac3ee499d8c4a)))) (q (q (q (w 0x163429147dd893a 0x1f062c387c08a47 0x1e66238852b0f31 0x239a4cfc4850aa9) (w 0x1ad42b048e78a2e 0x11bc21c49a18cbe 0x220601988809347 0x8b423887cf0a9d)) (q (w 0x26963a187308f9f 0xa4624f82910889 0x9c24d3c49d0ac9 0x10d2303c5930c0e) (w 0x14824d4c48901e6 0x108421a49ab8a16 0x26be2108432935b 0x22476c18d11d9))) (q (q (w 0x48444d49b18122 0x143c47e88529367 0x162c29048fd8372 0x28c053859e936b) (w 0xa3c1888316936f 0xc463b087430946 0xe1c18bc7790889 0x12143b589b49373)) (q (w 0x1de63bc84489377 0x26f61d482a905ad 0x1492355c6ab0995 0x142448849bf8752) (w 0x270e13487b09383 0x27161d5827906e1 0x222e3a187bd1115 0x138a4e3c6150591)))))))) (q (q (q (q (q (q (q (w 0x22442b049c98682 0x273645f83669397 0x10aa4e7c09711d5 0x26c24e8c41d08b6) (w 0x4243f749b1812e 0x1fbe0f781eb0142 0xe944e9c341082d 0xecc1da836493ab)) (q (w 0x275e0548384876b 0x7224ecc4210a0d 0x8b432c49db835a 0xdc401083728cb3) (w 0x984411856093bb 0x277e3d481c89047 0x27861a083a5081d 0x9ee04c827b06f1))) (q (q (w 0x113a4f1c3450829 0x12bc2ba49e5854a 0x14544a149e78a22 0x12d41fe857a93d3) (w 0x27b60b580f693d7 0xdd23c0c5150f01 0xaa416c49ef84f2 0x25be4b6896e93e3)) (q (w 0x19124f9c5350f91 0x21fc33349f58d1e 0x1f262c687c890ff 0xe624fbc5ab0ccd) (w 0x7224fcc50d0746 0x27024fdc5ad0bbe 0x142c28f49c18afe 0x27fe1d683e893fb)))) (q (q (q (w 0x50a500c7bf0c79 0x280e07e80d10322 0x2816338861d0c65 0xe62503c24b0ac1) (w 0xe8c504c395007e 0x12fa505c50d06a2 0x1154227811f064a 0xc6c1ab82e6941b)) (q (w 0xb6c3d1839b072e 0xcc01e850d0752 0xe9c2c8851e941f 0xe5c5068a118a1a) (w 0x115401e83a711ca 0x275a472c50d0566 0x7aa3a2c2c70e8a 0x28560d68a138496))) (q (q (w 0x147a50bc1d30869 0x12f42bc4a1989ee 0x286e28485758aea 0x19cc50ec5f50fb5) (w 0x288604181c8943f 0x2fa511c33505b9 0x28221e1c5390786 0x104a512c4f309fa)) (q (w 0x237c2ad4a2787c6 0x28a619d841091bf 0xdca515c27906f1 0x5bc24b4a2d86aa) (w 0x28be1aa89ee82df 0xd9a518c421086d 0x18942f649df93be 0xdc427e85549467))))) (q (q (q (q (w 0x32a51ac2f505f2 0x8bc40f40cb80c2 0x28de0548a14903f 0x134251cc16d092d) (w 0x8b42a74a3b833a 0x25ac5078454947b 0x1084507c2a90a1a 0x290642b80ba947f)) (q (w 0x502521c23d0f35 0xadc1ca4a4581fa 0x29261ab8398948f 0x140421b89ed0865) (w 0x292e1a082dc93db 0x81a526c1190289 0x16042aa4a4f8a32 0x18922c0c535090a))) (q (q (w 0xf6c1b84a51838a 0x295608c820294a7 0x3da4a7c3fd129d 0x8240ee4a5782d2) (w 0x82407787fa94b3 0x25b417e828a8ff7 0xcdc4be428b85ae 0x7b24bec58905c2)) (q (w 0xacc4bc4a5b8eae 0x25e628a83970732 0x76a52ec183097d 0x7fa52fc0ef0376) (w 0x14442274a618a2e 0xa4c09482c694c7 0xecc16f41298c0a 0x145c3184a6585e6)))) (q (q (q (w 0x12bc28884568c63 0x93c128879c94cf 0x29ae1d6851e94d3 0x59c536c02301ed) (w 0x29be21a81678866 0x12143cd855509f6 0x5ec0864a718b16 0x19ea539c4450892)) (q (w 0x11841484a758842 0x224047859e8523 0xccc19d82e694ef 0x29ee2fa863894f3) (w 0x1524007859f14c9 0x29f60e3854b0392 0x264253fc6550391 0x1e1a4c8c51306ae))) (q (q (w 0xd24314478787b2 0x2a061d887c08c53 0x215245bc11d116d 0x10844a14a8381e6) (w 0x23fe47f84469287 0x2a1612587eb0ac1 0xa1a543c5850a41 0x2a2e00c8a8985fa)) (q (w 0x275a3e0c3a70f81 0x1482546c6250c7a 0x2a462848a8f8b0e 0x1144549c3210569) (w 0x2a5e17c8432952b 0x232254cc4af132d 0x2a6e29585ad0d3a 0x2a76287820d0a49)))))) (q (q (q (q (q (w 0x1eea54fc3b10a3d 0xca416b47bb844a 0x1562550c263051a 0x20c43c4aa387c6) (w 0x2a9618d841890f3 0x71a45bc517116d 0xa1a553c5d10bca 0xf7c46f4aa98046)) (q (w 0x2aae19e841891bf 0x5ba448c8911119 0x82c47e416f8606 0x27e61a889f891fb) (w 0x28d2543c511150d 0x142c4ec4a3585ee 0x26ee2c589ba93b3 0x2632493c45b124d))) (q (q (w 0x11ac495498d8792 0x256617589589257 0x115a188c3ef0621 0x245a229c45309ea) (w 0xf242d0445788be 0x245e17589328b43 0x8fa188c32b0621 0xf8c521423f883a)) (q (w 0x290e52883669267 0x278a44fc89f06c5 0x8342904aad8b12 0x1ea40e64aaf8a1e) (w 0x155c1e2822506ca 0x1405f47a98aaa 0x2fe48580f9019a 0x3e629b83d70f09)))) (q (q (q (w 0x186c33181290859 0x209431786350f7a 0x156a1ebc41d0692 0x1d0c52d478585fa) (w 0xbec5544a5b8e8e 0x26ec21984351563 0x28c1c24ab3890a 0x10b255ac293069e)) (q (w 0x22f255bc1cb13ee 0x200422348bd8152 0x2ae614984449003 0x2a405d4abb883a) (w 0x2afe1ef82e6957b 0xa5c3f64ac187a2 0x1cdc1c080a31587 0x177432783f2958b))) (q (q (w 0x193e14983848bbb 0xd8a4b3c09d12cd 0x167c30382df078e 0x2ac0da81ec958f) (w 0xf2441883629593 0x141a565c7490efa 0x23222b5c56b0ace 0x2a9420947f98ff2)) (q (w 0x2b362bf87e8954b 0x2b3e19e83e10829 0x5ce0b9817b09a1 0x132c26881590905) (w 0x29660dc8a5895a3 0x92c0d6896504c1 0xbc423a879c92cb 0x2292178c42d0856))))) (q (q (q (q (w 0x157a23ac5150552 0xa7a569c53107da 0xfbc3ce4ad58c26 0x180c1304ad787da) (w 0x6bc39e4ad98d52 0xcfc19c82e68e7b 0x149428586f28673 0x12a43924adb953a)) (q (w 0x162c5574add8946 0x16742e3810e95bf 0x2b8e3a5820295c3 0x23fa34dc4210d35) (w 0x2b9620e849d08b6 0x1be2072c92f01c9 0x24be55785210a12 0x17160a685c50219))) (q (q (w 0x270a573c3ef0ac9 0x142c39449c3883a 0x2bc1cc4ae98a12 0x1e12575c3590a32) (w 0x5c0a0478585f6 0x13fc2aa4aed828e 0x2bc641c845295df 0xf2a423c8470851)) (q (w 0xe5a1e5c5970c8e 0x392579c979056e 0x3e0e381c9001e 0x2012072c209106d) (w 0x143c0fe82010222 0x9943f64805841a 0x295628b8a5495eb 0x2bde0d680a903d5)))) (q (q (q (w 0xad257cc5170d35 0x3640984afb806a 0x188c307829e95fb 0x200e082880295ff) (w 0x1e62580c52b0e99 0x23405d4b03893a 0x2c1e2dc80ba960b 0x1e72584c50d137d)) (q (w 0x13b455c4b0b88f2 0x21fe43f842a961b 0x15da587c2930589 0x2a452d4b118a22) (w 0x2b562cf8ad494b7 0x10ca589c021050d 0x1372536c43514da 0x24744eb44dd868a))) (q (q (w 0x21c61d38870962b 0x2c5e215826f01c5 0x2c0a3b8c77104c1 0x9a411f4b0388b6) (w 0xa6c05688b2847f 0x14b41e385469167 0x21142628aba9633 0x2c6e27c81da908b)) (q (w 0x1e7258ec04f0261 0x11941eb4b1f8942 0x9a41a489cc87af 0x1cc0074b21811a) (w 0x6b440181c903d6 0x201c40f88c90216 0x16ac2fa852b045a 0x2c0435787490d6e))))))) (q (q (q (q (q (q (w 0x3440e648038496 0x1ef43308974900f 0x107434e86a30d4a 0x133412d874c92eb) (w 0x1d2434086b31192 0x11c433587bd0cde 0x1efa12dc52b093a 0x1d5c3484b23811a)) (q (w 0x2a4348c86f0eaa 0x209c41247558496 0x2232592c5470eaf 0x18644a24b278fca) (w 0x2ca612d8926928b 0x1ac4275866d1571 0xa4c24e888d164e 0x2cb656c88c89657))) (q (q (w 0x2cbe580878d04c1 0x10a2598c26906cd 0x7a24c9c42d1326 0x9a43df41e98366) (w 0xf1c4aa4b33811a 0x664098495584d2 0x21c05d4b3581aa 0xfbc3114b378146)) (q (w 0xb7a59cc59907da 0x91c4a64b3b87de 0x2cfe1e48546967b 0x10425a0c04f0595) (w 0x40c2cc4b438686 0x6742694b45829a 0x2d260ce8260968f 0x151a5a5c0a90e6d)))) (q (q (q (w 0x5325a6c52d0766 0x22325a7c915094a 0x66c1304b518a56 0x5642654b53845e) (w 0xa42cc4b5589a2 0xa4013886296af 0x91c2eb40278152 0xd245654863849a)) (q (w 0x73406980d696b3 0x178604c85e096b7 0x22345aec4e5088d 0x42c4594b5f893a) (w 0x2d8607d81429167 0x2d8e02280a70175 0x1346189830909a1 0x26dc2cf829b0709))) (q (q (w 0x1c9c4f9872896cb 0x9b44a0836293e7 0xf342cb86469283 0x2b1414b893496cf) (w 0x1d0c1a48b6505be 0x14443f449358f7a 0x255414f47e9895e 0xa7e2cf861305be)) (q (w 0x2ea309c47d0a91 0x163c4994ac5808a 0x2da629785489267 0xc3400682bd0fed) (w 0x1cdc1da83850176 0xd241b2836705de 0x2dae04686ba857b 0xb7a0dbc59d036d))))) (q (q (q (q (w 0xfb41f7852b16b2 0x2dbe14782de96db 0x2dc611580df0399 0x184a028c02900a1) (w 0x49c4794613845e 0x2dce0d985d6824f 0x1ba437085810dc9 0x8a45b44b758dce)) (q (w 0x9ac14787ec96ef 0x2dee090845496f3 0xc1e183830f0995 0xc3e069822b0399) (w 0x4c25bec53105bd 0x57c2404b7f82b2 0x120606c863b039a 0x2e062cf829f0c41))) (q (q (w 0x298e257842114c5 0x165c305828f04e1 0xbbc1e686470c96 0xf241e3862284e3) (w 0xd9c17786068b2f 0xa545bc460786ca 0x6c52b460b84ca 0x24e41d983cc8037)) (q (w 0x108425784508c8f 0x124163464b8a22 0x253c1734049852a 0x2dd437283d107be) (w 0x2462374c6e90b06 0x124407b49198156 0x295e0d985ac9273 0x295a073c15d01cd)))) (q (q (q (w 0x9242eb415d8a5e 0x295e53485dc8493 0x6dc2e3814b0219 0x1db4223829b0b3a) (w 0x10743de85ad083a 0xc3418482c4821b 0x6de3b7864e8297 0xc2607584890869)) (q (w 0x13941db89870bb9 0x1dbe20e842a876f 0x29ca4c3c08d0db9 0xa41c2402b8056) (w 0x3c0ab826094e7 0x8ac2eb400f838e 0xa541c245d7844e 0x2de620e842c96eb))) (q (q (w 0x1b925c1c1130289 0x2b45ba46e5811a 0x2e1e238842e970b 0x17725c4c0ef1461) (w 0x5525c5c3b30792 0x3920d1c1a3034e 0x4c30340e581de 0x8ac06f81c68c0f)) (q (w 0x4fe018813e8457 0x2e3652a85030cf5 0x51a0bcc179021d 0x5ec0874b8f8346) (w 0x2bd61358af49723 0x167e043808b0b3d 0x2e4e1b382690579 0x1b2a5cac59f06cd)))))) (q (q (q (q (q (w 0xbbc5b34b978f6a 0x2e6e25285609733 0x2e7655c84e50e99 0xf1c16f808b136d) (w 0x1df420e8940973f 0x22bc34d4ba18e76 0x2e3a34dc51714ea 0x2e3452a82d1037e)) (q (w 0x131c1304b8f8232 0x152441088630ac2 0x1b1a5d1c52b045a 0xe14327828d14ea) (w 0x5d60ba8260974b 0x165a5d3c4a50999 0xd8c044808f0b32 0xc1c56a4ba986ce))) (q (q (w 0x2a5654a84549757 0x115444a88af08a1 0x2ebe30b82c6975b 0x241436388950d91) (w 0x89404f86bf0c52 0x8143c780d10d8a 0x20f40dc87fb03ba 0x2ec62ae86bb0a1e)) (q (w 0x2e5c35d4bb38106 0x2ece0418bb3172f 0xa340218471108d 0x2bc40a3872d0836) (w 0x18a4394889508a2 0x60434987230e0e 0x23b40ff809f04aa 0x8e4119811111de)))) (q (q (q (w 0x774425878f01a2 0x6e43fd850f107a 0x1c842be842c8ff7 0x7f40c688ae8afb) (w 0x4645c68a550e96 0x9543fd872e9097 0x77411c811103fe 0x9560dc87b50a1e)) (q (w 0x1ed65d986bb0106 0x1df439d8b1706cd 0x2bc65d88b968ff7 0x7fc0c0813f0169) (w 0x143c0dc82390222 0x2441bd813f83b2 0x1ec420d845483b3 0x1afc4e182690d8e))) (q (q (w 0x1b1408b88ad0f1e 0x6e41a4837b016a 0x214407280d10a1e 0x1ed4578809103b2) (w 0x45c4d8820483b3 0x6e42ae81d90406 0x24409f41d98a1e 0x270c3c78706827f)) (q (w 0x1ec43c7869295e3 0x2bc439484550836 0x45c45682530e46 0x34407480b511fa) (w 0xdec09f885101ca 0x24428781b90692 0x4fc34a8202827f 0x76412a8091012e))))) (q (q (q (q (w 0x4fe28781b90f6a 0xd9a0ecc591155d 0x4fc35d425595ea 0x1a562c68aa2827f) (w 0x69c5c78afb028d 0x634457832102aa 0x7f43a5867b0a4a 0x143c10181bf0a06)) (q (w 0x4fe106813e834f 0x167a3b3c7671191 0x2db432f8367170a 0xd242f685f30efa) (w 0x2bc60d98ad68f6b 0xd9a259c4b308a1 0x20c0218a419482 0x177258bc1e3028a))) (q (q (w 0x1d0c30e87370296 0x197433283c9078e 0x52e1348b870b4e 0x275c5a6830d07e5) (w 0x197433187430d4a 0x1de63bc89d687e7 0x10621dbc3b71025 0x9b45b34b4d868a)) (q (w 0xd240db882496cf 0x16dc32f82bc836f 0x2e362f685f30efa 0x2e3e188828f138d) (w 0x5525cbc49102a9 0x8ec52f88db10aa 0x5260a2814902fe 0x149a3abc7570a95)))) (q (q (q (w 0x20fc43648558b22 0x1ef41db85ac907f 0x10d21dbc65d0e86 0x13141624a5f9512) (w 0x232a262cabb0852 0x10b23d7c8c10f5e 0x3bc0a448c19316 0x1bcc59486f48293)) (q (w 0x1bcc14988cb8dee 0x1a3c354498b8dd6 0x14ac464824b0152 0x2a32594c7270e4a) (w 0x275a546c72b0a56 0x2a3449386710cbe 0x2a6c3824a8d883a 0x1074546829311b2))) (q (q (w 0x77c11281ab1652 0x7aa546c37b03c6 0x18d43da8663127e 0x92c05483670eaa) (w 0x1c9c392826908e2 0x275a49fc3490e02 0xa4c1b3862f0e86 0x1fea54dc34904d2)) (q (w 0x1abc0cd8b6d0b82 0x92c2b087990eaa 0x1c0c416852b093a 0x24fc20e8a9b0e0a) (w 0x262c54680830b83 0x17023fdc3490b22 0x1fec3dc45c18692 0x2c023fdc13f024a))))))))) (q (q (q (q (q (q (q (q (w 0x24fe2c8871f0496 0x275c32f86b50f72 0x1bc4390871d0526 0x4fc1a487fb0dfe) (w 0x4540d081408ff7 0x2eb408d80089317 0x78c46d87330122 0x2a362ae898b0472)) (q (w 0x2a43aa87b503d5 0x512594c72b0496 0x2ec0f7804301fa 0x16e42fa824b0152) (w 0x1fee54687fa975b 0xeda546ca910df1 0x11c443e84290792 0x1b1c20e82930d92))) (q (q (w 0x78c0ef82250356 0x7aa1dbc2690692 0x10a44a384ed04ba 0x2ec639284710152) (w 0x2ec45d9c29313ad 0x17d43a186630d4e 0x18e431786350f6e 0xd241db808306ce)) (q (w 0x19bc26243b784d2 0x18f4320873b0c36 0x2a420e82930c9e 0x9a41db87270e56) (w 0x2a3435f88930692 0xd9c53d81ec876f 0x2c5c04181ab01fa 0x262c11c81e303b6)))) (q (q (q (w 0xedc54886930152 0x1fec3628349151a 0x126c2f143b7827e 0x13161498abb058a) (w 0x158411c81710959 0xf1c2fb8a690cfa 0x14ac4eb8757051e 0x11ec26286f315d2)) (q (w 0xd244a3846f08fa 0x9a426182250a16 0x1bdc5d98726898b 0x186c33186a7098a) (w 0x1edc3a187bd0ec2 0x9a41b3862f0c6a 0x278a262c50b0692 0x1c1c3aa83eb0186))) (q (q (w 0x164426286eb0e0a 0x77c0418b1b0a12 0x2a6c39240c389f2 0x198c4a3881108e2) (w 0xd9c3db86a70c6a 0x1c9a262c34904d2 0x131626286f71536 0x131437585c10e0d)) (q (w 0x142409f81250186 0x20c58d82250a16 0x30e1db84f903be 0x92c13081590fdd) (w 0x15244d8826b004a 0x17d43be874906ce 0x193c322863d0c06 0x1c8c38e852b0152))))) (q (q (q (q (w 0xd2437f86f10e42 0x77c0618083044a 0x13e4284850b1636 0x2dd2061c13f076e) (w 0xb7c1b3859f014e 0x19943a183110f6e 0x10bc1e483c70cba 0x2a3440886f50b4e)) (q (w 0xede13483490dee 0x165c3a18b850b31 0x10b446083ef0cba 0xd2459484ed0eaa) (w 0x1316045808704d2 0x2e142e0c59f05bd 0xf241e387430622 0x13145c385a70cba))) (q (q (w 0x2ca2262c2690692 0x18d42768663170e 0xd2426283670f62 0x2a40a544c584d2) (w 0x52e2628a910e5a 0x1a0c0f78173021d 0x10bc333873b0bea 0x171c16f8473065a)) (q (w 0x167c2ce828f07da 0xd245c289d70e6e 0x21c054862904d2 0x13b42be410f8116) (w 0x18f42fa873b03d6 0x13b434741738c8a 0x43c1b387b10c72 0x2a44397824b02e6)))) (q (q (q (w 0xedc0a5872b0152 0x4fc092834904d2 0x1582087c0c301a2 0x1d842d6844703ce) (w 0x12744e8865d0f7a 0xbc56a414b883a 0x17d43a181ef13ae 0x5ce05486670cba)) (q (w 0x22141dbc5ed03d5 0x2e1c215836109da 0xd24043808b02e6 0x1444eb41738152) (w 0x2a42db865f0176 0x17cc332888280a3 0x16bc31b826f00a2 0xfbc0b985d50b2e))) (q (q (w 0x14ac0a5824b0eaa 0x5ce05481250692 0xb7c2cb826d1181 0x21c045859f0b32) (w 0x5cc548870688e7 0x1bac3828703105a 0x30c068813f021e 0x193c3f1874c821f)) (q (w 0xa5402388b482e7 0x8e40b88ae1170a 0x7bc0f581ab03ba 0x131605483490f6a) (w 0x158402684a515c1 0x1d0c3b080bb170a 0x2a431c862f0b72 0x169e58386448afb)))))) (q (q (q (q (q (w 0x16be449810f0d89 0x19741e483c71269 0x230405380730116 0x107431489c3085a) (w 0x1ce13483490de6 0x22c12584c50ea9 0x7c2262c083010e 0x29a42e485611722)) (q (w 0xfb423e847b05be 0x275c39b842f051e 0x1d0c3b08663170a 0x18bc31a84ed0bea) (w 0x13141b387b10c72 0x2a43148ae90a56 0x142c068834900e6 0x2a4314407384d2))) (q (q (w 0x34403986f70e4e 0x19b445940738a16 0xfb435884730c7e 0x126c3aa856107de) (w 0x8cc0d184df0496 0x14ac1a480830f22 0x13c20d1c41d0e0a 0x16c45b281b500a2)) (q (w 0x1cdc14b83ed05be 0x2a4092834913ae 0x22c450340518a56 0x10ac0d983c708fa) (w 0x1cec31286b506ca 0x14431e865f0efa 0x68c3d8826d04de 0x1c1c380852b083a)))) (q (q (q (w 0x164403986eb0e0a 0x4fc0928349021e 0x142406180e901a2 0x2e52028c5af0a16) (w 0xfb45b6810b15ea 0x1e2405081ef07de 0x17d43be86b50496 0x193c322863d0cbe)) (q (w 0x1c8c38e80a90a56 0x14437f86f10e42 0xd242d785090a16 0x13cc3e44051827e) (w 0x1eba061c9b500e7 0x2112087c083047a 0x18bc31a87bd0c36 0x1bd408789cd06ce))) (q (q (w 0x1bcc20e82930186 0x9a41a4858d1356 0x7bc274857c8347 0x2a412580a103d6) (w 0x4940f8c6390bea 0x1c94087836713e6 0x150c1a48073136a 0x43e2c689ab04d2)) (q (w 0x20c2378aef03bd 0x1df439d83670852 0x6dc31e80d1078a 0xa4c05489d70c52) (w 0xd242c6810f083a 0x14409f81a304d2 0x1f2411e88b8821f 0x14d43e441a38106))))) (q (q (q (q (w 0x52a217c7070467 0x156c0ed846f01a2 0x1f2411e84ff0a52 0x1c041a4858d07c6) (w 0x30c381858d1356 0x4fc08786eb085e 0xb0c05d40c380a2 0x2cac56983ef15a2)) (q (w 0x14a44da871f093a 0x16e42a187c909e6 0x1ad432086870c8a 0x26ac38e864f0cbe) (w 0x1c8a087c0a90b1a 0xd9c177810f0466 0x193c31e877d117a 0x2a42c689ab0e3a))) (q (q (w 0x1bfc37881a30692 0x14609f80510186 0x26ac26d8a8b0869 0x30e07784211712) (w 0x5b417e8893092d 0x78c21b843509f2 0x43e07788dd03be 0x10dc21a80211511)) (q (w 0x2bd401280088297 0x273c04883ef07da 0x1d545c680a106ce 0x1c94054824b03e2) (w 0xd2437987270e52 0x2bd20f8c0830846 0x197c0128367156a 0x19ac33880090efa)))) (q (q (q (w 0xfbc1f689cf0122 0x14ac24e8b2b1572 0xd2437b86f90dea 0x10c05d42c38106) (w 0x112407e81450087 0x191432085b90cde 0xa4c16180a913ae 0x3bc092834903e2)) (q (w 0x6440a041458106 0x2e340f78b2f01fa 0x1c14383824b0152 0x51438087030dd6) (w 0x106c46d8893044a 0x20c0a584f50a06 0x3bc2118a91021e 0x77a061c35f0186))) (q (q (w 0x43e27a84f90296 0x43c3dc858d0185 0x4fc1af805101de 0x6440688a4480a3) (w 0x34432e89d08187 0x21c04581df021a 0x22086c3490106 0x166402a805b00e2)) (q (w 0x165c131826f05b2 0xa5c08685d5139a 0x14ac24e828d0536 0x1bd440888cb083a) (w 0x49437b86f10df2 0x24242c683490d8e 0x24341d8878f09f2 0x4fc0288a81121e))))))) (q (q (q (q (q (q (w 0xa6c085864280e3 0x1d541f783ed08e6 0x2a41a4872b0496 0x26744a6410b883a) (w 0x1582086c5330366 0x17d43b081eb09d2 0xfb417886670cba 0x92c086869907de)) (q (w 0x5c409fc0a90692 0x344085849d0472 0x107404181df03ba 0x4240cd8ad68217) (w 0x14ac3348b030a9a 0x894365824b0692 0x43405486991636 0xd2420e849d0496))) (q (q (w 0x7bc4af88f2828b 0x514068813f0212 0x127420e80a90496 0x13e4486810b0d92) (w 0x42e484858d0f1e 0x1cdc5b2865307e5 0x3444e8865d0e86 0x20c043808b03be)) (q (w 0x4fe23880a90692 0x25c00480551705 0x2c6c0ef82390122 0xa5c5c5414589f2) (w 0x1edc4eb873706ca 0x274432e86650e86 0x11c409f814501a2 0xd24085872f0e5a)))) (q (q (q (w 0x1e3c27c890d1502 0x42e05489090b1a 0x28415e808b16c9 0x16e43be8b6d0c7e) (w 0x1abc35887550bea 0x1c8449f824b0d6e 0x1c4054810b0e46 0x243c484858d0d8e)) (q (w 0x1c602883491502 0x78c0dd80e902a9 0x42e11c80e983ba 0x28e209fc63d16c9) (w 0x10dc0a2c43504ee 0x1e3c48684f51636 0xb5426d41bb81de 0xb0e23b8b0a83e3))) (q (q (w 0xb5603881bb00a1 0x522178c58d1211 0x14403882d500ba 0xf4c1f082e680a3) (w 0x14602886ba80e3 0x2ea0a4c8bf06c5 0x83c0284027804e 0x14dc17340518d76)) (q (w 0x14242c3851e85ab 0x10be14387f087e7 0x522239ca910e51 0x2c340f5414984d2) (w 0x191432085f50cde 0x1df452144c58c9e 0xd2432786290c7a 0x10b226dc41d04d2))))) (q (q (q (q (w 0x1cec3128367038a 0x2e145d441c58efa 0x17cc1f7877d0cbe 0x92c0f586990bda) (w 0x1f8c409442d835a 0x13c61f7828f10de 0x6c41f78b6514c9 0x18bc07084250e6e)) (q (w 0xd9c3d889cd0c7a 0x10742958349038a 0x109c43441c5811a 0x18f42d58749039a) (w 0x2bfa212c22d0c8a 0x1cdc1c283ef0052 0xd242da863d0176 0x10b61a4842c8053))) (q (q (w 0x29fc0bac24d02e9 0x16ac0e68b7101c2 0x1efc2fe86af0c72 0x2245c0457d86ce) (w 0xd9c2148307052a 0x1e0c3308687070a 0x1a7435186a50e86 0x228446484db01c2)) (q (w 0x11c443e83c904d2 0xa5414f44db8692 0x1a0c3278385060e 0x199439d87430f6e) (w 0x10a4044808f0cba 0xf2426d84e5139a 0x11c41a4826910fa 0x1cdc1838b8a853f)))) (q (q (q (w 0x17943a18687070a 0x2eaa26dc1c90bbe 0x10740178089011e 0x1a1c0f681c9070a) (w 0x17d42d587430b5a 0x2324354869d0d4a 0x23e0d684710692 0xe1439b830714ad)) (q (w 0x1a0c115c1eb0456 0x1cec2fa85ab0e86 0x10a41e486670cba 0x6b423883490f9e) (w 0xa7c047852d09ca 0x1a1c11545af845a 0x1a942fa85ab0e86 0x6b41a486a90d3a))) (q (q (w 0x1cdc18385dc8457 0x16c63a18687070a 0xd840e485df0bca 0x16bc136822b147a) (w 0xd2414f808f0a5a 0x23e0d68471045a 0xd2434e85b10d49 0x21a427484da8457)) (q (w 0x23411683490456 0x1442d283c70792 0xb7c25384cc853f 0x37c53f89b7032e) (w 0x17a42d5868701c2 0x129e05386a90d4a 0xe0226dc197174d 0x29fc56b879d0532)))))) (q (q (q (q (q (w 0xa660e481af09b6 0x16d405380470175 0xd241348b330afa 0x1efc0e2802889b7) (w 0xf1c1a4852b0a9a 0xb642db8042838b 0xe140e6828d0bce 0x7141318425084e)) (q (w 0x14ac26d85a50692 0x143c3c74043845a 0x1c0c1d8804310ba 0x161c396852b09b6) (w 0x10e2c88051045a 0xa439b8b651675 0x12ac57340298692 0x29fc16f87250486))) (q (q (w 0x29c4db884b0402 0x6c42878029013e 0x2eb40e486f50356 0x37c2d587430ec2) (w 0x1a743a480d101c2 0x10c2a485e90d52 0x16942a683c709b6 0xd24372872d0a56)) (q (w 0x8b42c885870386 0x234028402980a2 0xa64253822a8087 0xd9c5b883c704de) (w 0x1a1c02185d50a9a 0x1a942d587430f06 0x2324354869d0d46 0x144238822d0692)))) (q (q (q (w 0x1ca4183802a838b 0x1a1c42585970b86 0x1be42cc80010f7a 0x29c2ef85e504de) (w 0x273404f80a90146 0x2342d2829f0392 0x71427484e50a56 0x4941a4802908e2)) (q (w 0x14411685910b0e 0x1cfc3bd8af68053 0x1cb437a802b8496 0xf1c0708298838b) (w 0x166c2a685e916e2 0x16ac3a186870086 0x2324354869d0d4a 0x14411683490a56))) (q (q (w 0x2a404740e188e2 0x8340e280e10df2 0x161c028822d0052 0xc6415c40298b22) (w 0x1b2a047c2d905ba 0x4640d340298052 0xa6614989268457 0x10961f782971371)) (q (w 0x21a2253c9b705bd 0x91c1f787490586 0x5cc595863d049a 0x21a20b9c52b0c9e) (w 0xa436244db898e 0x21a413189a28053 0x153611687491646 0x191431e85ab100e))))) (q (q (q (q (w 0x187a2bec08d045a 0x189432f86230c9e 0x17cc13283ef07da 0x7ac21686990bda) (w 0x92c29581ad0692 0x1cdc14785dc885b 0xf1c2ef8743070a 0xd242cd81c90792)) (q (w 0x180c2d5800e8b5f 0x23e41e38af4801f 0x3c31c86a91752 0x10b405680ab09e2) (w 0x6b411683490496 0x107c4598a76885b 0x19bc32f85f70392 0x1e9c5b6862516b2))) (q (q (w 0x17c42f983ef07da 0x92c0f586990bda 0x6b411683490a56 0x16dc3db82bc883f) (w 0xaf62ef85e70e86 0x170e04685b18e7e 0x2e922e4c1191529 0xd2404f852b0afa)) (q (w 0x1af22eac0510d7e 0x1442ea85e3883e 0x11ca2eac09f0846 0x34432784350842) (w 0x11bc2a281cd0afa 0x108c1a4829f057a 0x1442d2808d045a 0x11ce383809f041a)))) (q (q (q (w 0x1be40d6808d0b5d 0x1754396870708e6 0x11ce04f8051045a 0x11bc1b3882710d1) (w 0x16be21b843504c6 0x2c3df85b50175 0x1fdc500400b8026 0x109416f800b16ca)) (q (w 0x16bc21086f3093a 0x73427681b101a2 0xaf41e483c70392 0x178a212c9870b4a) (w 0x175604f80510846 0x2a742ea85c30df1 0x108c04f84730762 0x1fb2239c051045a))) (q (q (w 0xa3c14a81b10016 0xf1c1c281c9039a 0x16942be82bd0792 0x8b42118349011a) (w 0x2e35f852b00a2 0x132405c8af50595 0x1cd42b0826107de 0x1abc28182010486)) (q (w 0x15342d785fd0c2e 0x166c1e3852b0692 0x132605380a3045a 0x20142ef824312e5) (w 0x344075849d039a 0x1b2411584c90d8e 0x144116837b0086 0x1afc295820d0a1e)))))))) (q (q (q (q (q (q (q (w 0x8343c786cd0016 0x2e2c885870a1e 0x1bcc06884210b5d 0xd2415e8173039a) (w 0xf1c295822d0846 0x1345d741738b4a 0x165c57a85991646 0x8b41498b2b07de)) (q (w 0x8ae2d283c70a56 0x179c18887b704a9 0x16bc06881cd0bbe 0x29c11586f30842) (w 0x16941e381730146 0x4941a4842d130e 0x14411684230386 0x107c21241738a56))) (q (q (w 0x8b421181c30692 0x1884313422b8a56 0x200c056800f14ee 0x2244c381ad0496) (w 0x14ac11681c30692 0x1adc2fe88228113 0x72400787a70d52 0x6b412580ad0156)) (q (w 0x22435e852b045a 0x4940e281730456 0x3e028822d0846 0x22604680a90b61) (w 0x11cc005800f0df2 0xa42118051045a 0x2e36585910b0e 0x1d2a014c4f5086d)))) (q (q (q (w 0x46452a81fd0ade 0x2b64e588f28157 0x27620b9c165092d 0x3f40f641c586ba) (w 0xa4c44589c68457 0xf1c3ce4255893a 0x24f423f43118792 0x1cc42728316883f)) (q (w 0xa1a18bcb2b0526 0x143c2e44425867a 0x11ce1d88794885b 0xaf223fc00b155d) (w 0xaf639f89df04d2 0xaf2264c3b113a5 0x2a40d6808d0692 0x2d2a2a6c6bd057b))) (q (q (w 0x177c264874307d6 0x153435e873f0d7e 0x2c028847f045a 0x2a435e400b8d96) (w 0x384238829f0afb 0x8b42a640e18d92 0x3c37c429f80a2 0x1bc437583b107e6)) (q (w 0x8b4070829f0112 0x2e005847f00a2 0x1b2a007c20d1355 0xb440a3400b8016) (w 0x1baa070c1190cf6 0xa6c561429f9212 0xd9c5b3836485a3 0x4c138447f8efa))))) (q (q (q (q (w 0x72c1b38365070a 0x17cc3d3877d0cbe 0x6b41a481eb0bda 0x9c64fa87368397) (w 0x16d431e8a730175 0x2e641b245af814e 0x13425345b186ce 0x186c16282c7065a)) (q (w 0xd2457a83670c6a 0x11fc1db44a78146 0xd241f783ed0496 0x914124447f835a) (w 0xfb412581ca848b 0xf8c11b87748397 0x170e11280ce8493 0x1df43df86070399))) (q (q (w 0xc345cc45c98f4e 0x178e2d5873e8bab 0x1cdc138825d0c8a 0x72a12ec0a9035a) (w 0x2a0e5c0a908fe 0x17d450a42718b1a 0xc5e24e831688ff 0x1af22f4caaf0de5)) (q (w 0x187e1388607955e 0x10c2a180510396 0x97430340438016 0x10e13880510086) (w 0x134a0e5c1cb04b9 0x3c363460784be 0x188e1d889fc8c43 0x2abc37c87e90de9)))) (q (q (q (w 0x8943ba45e98bd2 0x147c37c84030a9a 0x153657485e9155e 0x275a2f4c6210d79) (w 0xd9c1b283b50baa 0x17b42f9877d0cbe 0x1424488824315ee 0x23412e83eb0d9a)) (q (w 0x1441a480430c3e 0x2e138800b0a86 0x10e06c82690f59 0x105212ec7ab06c9) (w 0x1bca138c31f0632 0xed629089ab0a1e 0x1ec22eaca9312d5 0x1e5a021c04309da))) (q (q (w 0x17b45c687a701b2 0x18862d387368c3f 0x189614680fd1135 0x10a253c37f094d) (w 0x193a021c0d904d2 0x189e02785a78b4e 0x2a40d6861f03d9 0x1cec237863a8c3f)) (q (w 0x191431e855b0b56 0xd244548383078a 0x19142d581cc8c6f 0x36431b8737044a) (w 0x7343dd863a8c6f 0x187e046861e8c87 0x10da329c3b10dd5 0x10da338c4331272)))))) (q (q (q (q (q (w 0x115233ec27d01ea 0x12e4228403d807a 0x9f40788a308d1f 0x1ef43b08b5e8e0b) (w 0xd9448d863a8e43 0x18ee3d3877d0e76 0x187a393c183116d 0x224370461f820a)) (q (w 0x1b8623580428113 0x14440aa88390d1d 0x1cae25882e68d1f 0x2b8a397c6230d7d) (w 0x163c397477b8a2e 0x1cbe25889e48b1f 0x26023c4c3b10e0d 0x19dc24047918762))) (q (q (w 0x6c42d5866316ca 0xd9412e86390c6a 0x10743d8826d04de 0x117c046834901b2) (w 0x16b4187865484bb 0x199c32e81710b56 0x14a429c842b02aa 0x16bc137846f0916)) (q (w 0x18ec3d8855b0ab2 0x36422f841d07c6 0x2341d886ff0e02 0x143c2c583490a3e) (w 0x84429044818b1e 0x122c2798aa28917 0x2a7a240c58b0902 0x13222d6c58b0a1e)))) (q (q (q (w 0x15641458ac1063e 0xec41a084f30aae 0x120436f85ad0916 0x1dba145c58b06be) (w 0xec4380448188be 0x11bc33184808aaf 0x3640e687a90bca 0x191c05c86368903)) (q (w 0x167432681930262 0x6c40d7825d16ca 0x1d0c2e886630b5e 0x17943d3826f13f6) (w 0x7343d885290bbe 0x36422f841d0902 0x23411285430692 0x2e41d886fe8173))) (q (q (w 0x130c287851f0aae 0x2e6145858b0b1e 0xd24363808d0901 0x1c7430f86f0835f) (w 0x2e424584f3035e 0xa2c112858b0b1e 0x58427140b98d76 0x29b421a82d3035f)) (q (w 0x13d453788d284bb 0x9be2c5848509e6 0x162c145ca9f0d7d 0x97612e843285a7) (w 0x2e605c826f05a5 0x6be53681af0869 0x58653681610869 0x1dd205cc0b90d71))))) (q (q (q (q (w 0x234021426f87c6 0x2ce41c0404388d6 0x16e43a185af166e 0xd2431c862f0efa) (w 0xd2402180b885a7 0x2aa2021c6bb0d8a 0x13ec21984350f0a 0x2e6242858b11a6)) (q (w 0x1ae402183e314e1 0x12062d580d68087 0x29b2245c539172d 0x18822c7c55509f6) (w 0x842022c0a7008a 0x1afc54f89090a1e 0x17963f589a68b5b 0x28ec26682ed0905))) (q (q (w 0x16b62c685ac85db 0x23fc35b84ed1439 0x18de00185d48c3f 0x22da31dc2f90929) (w 0x124417381550976 0x156c29b8539091e 0x12461f182370ab2 0x11bc14688f1099d)) (q (w 0x22dc536889b0936 0x133e210814f023a 0x63c1948afb00dd 0x1c9c267889b0976) (w 0x13c248811d116e 0x1b8439189ab0422 0x11b415d834906f6 0x1246364808d033a)))) (q (q (q (w 0x133e1a486e10d89 0x10844cb84b90491 0x124404684cf0a6f 0x1564245855a8923) (w 0x89c2d44237846e 0x1144448b3701ae 0x174c2dc819d009e 0x9ac32285ab061e)) (q (w 0xe0431e877d06ce 0x5c436383490526 0x63412440458492 0x1141f58acd1382) (w 0x1b3404685090d92 0x1552022c6b90922 0xc5c38f42498c76 0xbb21c0c8430e3a))) (q (q (w 0x18d42d58687061e 0x19c2176c19d0c72 0x123c15a8003050e 0x22dc2c7889b0976) (w 0x84411b814f023a 0xd7c26784211356 0xc3e1f182bb06f6 0xfbc1f682ed0b61)) (q (w 0x1c7438f849d0702 0xd2437085431086 0x177c1f689a485db 0x19243ae8b5b079a) (w 0x16742cc82d30bae 0x29c051826504d6 0x13c0b885a711ee 0x1c9411b84650526))))))) (q (q (q (q (q (q (w 0xb4e17685430692 0x11b41a483170d8d 0x16bc25380ba85db 0x16c431c877d0b72) (w 0xbb41f783ed0692 0xb4c2368543009e 0x234022830f07c6 0x10c35d858d0d72)) (q (w 0xf8c11b40438b5a 0xb4e4a28a3a808b 0x2c7a176c4b9116d 0x184182430f893e) (w 0x1fc1e0835c80c3 0x6fc318822300ff 0x92c3b881c88447 0xe9423a4305835a))) (q (q (w 0xf0628a89428703 0x13221e6c583129d 0x145c4a844758b22 0x96e22d825a8917) (w 0x2aa11fc46b047d 0xbc40dd4491841a 0x129e37486e68377 0xc5a264c4611655)) (q (w 0xcac5c7431788c2 0x436127810c899f 0x25d2094c45d0251 0x22ac563458388c6) (w 0x169e11e87a08b1f 0x16a62c683ad0a4d 0xf5a0ddc20f0375 0x163431143d784d2)))) (q (q (q (w 0x16be0278abc8b5b 0x16c61b386390b72 0x82c28783b10a45 0x26d427a8ab28a47) (w 0x10c11986cc8baf 0x8f41f189128c77 0x10c29186be8c8f 0x19261f584748a47)) (q (w 0x17cc32f89010e6d 0xf8c363810503de 0xec42c680a90496 0x193635f86bd0b5a) (w 0x187e24e861f134d 0x1ae431d85230c99 0x1af42c688728a47 0x275c30583668c9b))) (q (q (w 0x1df43a387431232 0x18842da85b307da 0x193412580a90b5e 0x1c921b3c349009e) (w 0x1ae2305c46d08ca 0x10c31d852306ce 0x148e10686bc86cf 0xfcc310c3b10d7d)) (q (w 0x2abc14f463b8d9a 0xa7e1b385230b1a 0x150c0e5c1cb0d75 0x1ee214fc63b053e) (w 0xa7c039c58d00e6 0x119c2a6429f86ce 0x16022a6c00b08ba 0x17a21e6c3cd1582))))) (q (q (q (q (w 0x1bc41e686f508c2 0x14242bf800b0a9a 0x24ba1e6c6dd0df2 0xf361e6820d0b1a) (w 0x1d0c4eb82c10015 0x9a45988a410c5e 0x9ba2a6c0a90692 0x2263918089044a)) (q (w 0x9be15e82250d29 0x129c23085370dc5 0x14242a1800b04de 0x153404486cd0a6a) (w 0x2261b3829f079a 0x1174291858d0769 0x175c37a426f8016 0x2abc1da86f108c2))) (q (q (w 0x2c13785230b1a 0x150c0e582bb06be 0x1cc1b3829f0112 0x257c224407386ce) (w 0x1de4276881c8113 0x12dc4cb41cb8152 0x5ac05f426f8842 0x3e42ad893b0a72)) (q (w 0x16341f187c9047a 0x2fe02180730106 0x13fc0ee820b0d79 0xa7e04187c9047a) (w 0xb9c25d8271089d 0x72a15ec3e30b1a 0x27cc30581050526 0x1fac0f743678f12)))) (q (q (q (w 0x155c38181050e9a 0x4b40f743cd8496 0x4b408286c6825b 0x92c1e6804f0c16) (w 0x150c05482bd06ce 0x14a427d80f90692 0x16343e484f30a3e 0x2a7c24780450d72)) (q (w 0x24ec279855b01a2 0xf8c3e48933047a 0x1cc041829f0b1a 0x10c11980bf0086) (w 0x2fe5ae874c8087 0x1ca07cc58b13f9 0x68c039412d96d6 0x10e021812d041e))) (q (q (w 0x1ce0cd81970629 0x26b2096c72f05cd 0x5520b3c42102ce 0x1a3a0cbc23b123e) (w 0x94c5308503037e 0x63434d41a38232 0x8ee04f8a148467 0x1bea14fc3af0a3d)) (q (w 0x1cec32142bd94d6 0x29aa1b3c0d90f4e 0x121412e43cd8b1a 0x97621080f90b16) (w 0xfa2253c28d12b9 0xde21f4c09306aa 0xa1443284ff803e 0x14d602186c08a53)))))) (q (q (q (q (q (w 0x4641068491034d 0x10b401f867a834f 0x14de0c08154885b 0x153652e814f16c1) (w 0x21922abc50b0799 0x2be22bfc42101e2 0xd0c16e42338466 0x175e04980088b03)) (q (w 0x28aa2f4c31905cd 0x9fc173463b8756 0x69e0d38aae8c87 0x210c38184690dfd) (w 0xdcc15686508c9b 0x19461d782db05ba 0x14041aa88810011 0x19441b983790032))) (q (q (w 0x14d2328c50b075e 0xc7417345358aae 0xcf4173465585ea 0x19de1448a52867b) (w 0x95a0b3c48502cd 0x26241b84257829e 0x10ca2aac55513ba 0x146c2aa436f86de)) (q (w 0x22228dc4f309ee 0x22640e81ed09d6 0x222115c22b08a9 0xdc2044c1cb09de) (w 0x27dc0e641cb89fa 0x1a3e1fb89e68aab 0x19da302c1050c09 0x22233bc3db13ba)))) (q (q (q (w 0x1a6e08280898152 0x22608282930111 0x1b761d58333081d 0x1b7e1d5833b081d) (w 0x285a370c87715ed 0x26ec3cd8a7109f6 0x19da371c485133e 0x92451a867789fa)) (q (w 0x13cc1e6424987b6 0xeb450c89fe8dcf 0xf6c37385588dd3 0x1c0c23187008dcf) (w 0x118436b460b8c16 0x1b3e30586d90d9e 0x105a044c4650111 0x205412943fd87fa))) (q (q (w 0x132427383168daf 0x72e0e58558862f 0x5f62af817d0959 0xb24162800d04e5) (w 0xa341bf822a801b 0x13ac1be84448457 0xdf61498840858b 0xb72124c2490831)) (q (w 0xd416b437f94f2 0xa6c44544ad85ba 0x1d845ce44c9814e 0x1aea393c49d0f7a) (w 0x146c28f472f81de 0x146e2c683ad0b52 0x13bc162895f03d5 0x834248892e858b))))) (q (q (q (q (w 0x2adc27787b08923 0x1d3606c846b04d2 0xe523aec3a707e5 0x15223b7c351073e) (w 0x2d123b8c1b30586 0x136c2b0477581fe 0x177c2d587610d52 0x14ac0d681c9060a)) (q (w 0x11c423484cc860b 0xe3c45682b489b7 0x114422a82030962 0x94408480ac8ef3) (w 0x113c0208122815b 0x197c5c9412388a2 0x1e261a485b70f6e 0x104a3cac1fb08a1))) (q (q (w 0x6c42e4479787a2 0x1cec49b45c989de 0x1ea613489368f37 0x5a621a816914d9) (w 0x25dc575896d0011 0xfe41d283330546 0x1eae19f82e68547 0x2f23d6c3f50f2d)) (q (w 0x118458740bd89e6 0x8bc1148ad68f5f 0x1eee28589028f6b 0x1cec33681270855) (w 0x12743ee86af0d62 0x49e238841d16a2 0x192e53180410c95 0x4ac175815b0f39)))) (q (q (q (w 0x2582095c19d09a6 0x14ac59647cf8136 0x6343bd47e38496 0x17e60a7811d0bf2) (w 0x14be297852d0585 0x29323f4c19d165d 0x643f947ed841a 0x1b860d686e08fdf)) (q (w 0x13ae3a684eb1661 0x26b23f9c59113f9 0xbcc1e547fb890a 0x88611083f08797) (w 0x153a1f8c19d0fc5 0x98c2138379078a 0x20161f08a28884f 0x49a3b9c3d90ee5))) (q (q (w 0x234275412788be 0x99423b873889d7 0x111c14e84448e73 0x11162ca89d6853b) (w 0x226c22883f3115d 0xcfc20c45958a16 0x14ac3b384cc900f 0x1d9e238845b093a)) (q (w 0x104a124c3db0491 0x153a409c3f5079e 0xf743e7436186c2 0x9c613882b48f9f) (w 0x207628683a70729 0x151a411c3c70a95 0xf2439c482788ee 0x21c045859c8e73)))))))))) (q (q (q (q (w 0x113c0c484be9073 0xe8c1ba484188aa 0x210e0278b0486eb 0x25aa422c3dd06e1) (w 0xebc1b8484b8a16 0x16bc42b8b3090bb 0x127455c45af8692 0x21de1fc8a0890af)) (q (w 0x1fc243ec3f51411 0x13940a44883952e 0x111439f414989ce 0xa944b744458692) (w 0x222e2858860910b 0x21fa450c0890e0d 0x13fa43fc105083a 0x121c21944ff8046))) (q (q (w 0x71c27488c89153 0x199c33185ab0d4a 0xdd20e3c47113a2 0xdd61a88023003e) (w 0x199e1908325072d 0x25aa458c04f12ad 0xabc451403d807a 0xf6455548a38a2a)) (q (w 0x1dc03d80c69167 0x22d61aa897080f7 0x18ea45cc30d15fd 0x85c067463b87ba) (w 0xba413940c98192 0x85e1fa8a48819f 0x9ce19b8591081d 0xdca174c3d506e5)))) (q (q (w 0xb21eac355012a 0xc74442402d8b12 0x2216227884105c2 0x1d0c52d88cd070d) (w 0x92c59748bd8152 0x1e1c13c87f0917f 0x4aa460c4f709ea 0x1adc436886f0766)) (q (w 0x17d43a485d10d0e 0x14ac0f785ed0be2 0x12943f1822908e2 0x92c0ce87990946) (w 0x12b88d2 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,216055242866692),(5,92915712581717),(6,6653432566578965862614287772098630),(7,140752992002217),(10,114361021612165),(13,98967322140813),(19,846844688952788766475017158663),(20,135805055565988),(21,4685864854623078506549),(22,1148550411634475184),(30,74357461319984127709347991),(33,16979255381),(34,140754468774062),(36,99135754523020228232028167),(40,761165517469425716),(44,972891882211803269),(48,1062970472298815684),(56,1810638),(57,224857711657009),(58,155037179535383),(61,103364227653772),(63,117661972979867),(64,7748447747163028619411),(68,463918595274367017),(71,69521204585161854402232454),(80,170428463505427),(85,77682892790150197620842646),(86,314473646274736963223181254703),(92,9335137994715539505340),(94,1130522268155822230),(95,7748766872050630666602952947908646),(97,828755243457372197),(100,9298149904035225960588),(101,120960037912730),(103,11953940565911451246596),(107,762589200042650530363560067078),(112,571996610465446166234165280937),(114,1031427681043259561),(115,10773389486384832880644),(116,6936804533563708219540),(124,139104396042456),(133,828761848916811924),(134,4685968444562810036279),(135,74659618924862195027583140),(145,74357719596934550942761128),(147,38388006967746293205286953),(148,7261914757906635710466344683380773),(149,314474553079768601446131744790),(150,74357830277398995616235721),(159,125743375140492324460707844),(162,623994323798635246088541937828),(164,37178453918299661143810121),(165,8449626715836416032917),(166,217707194990636),(174,15237573608719084118071),(176,8707894651362471190696),(179,76473450461726243993059496),(180,8707894651362471116941),(183,138554573168781),(185,1135039063399170225),(186,14094753694022032130095),(188,10847144917140509089798),(190,7748786679091591283086777245089855),(201,222105241526313),(203,9445872497403442348204),(209,9408879910273145995433),(211,1040449173949063318),(212,1080961229026295973),(215,633898146602641133520477913256),(219,31133566511758590756855830),(221,125907571744937),(226,619039843558363570424115511442),(227,37783101291044111051563044),(229,77380587498748243787415740),(236,16174735529),(244,1396149973305188390),(248,5213203259137621209263462988292265),(254,855785096552431766),(258,76775866172376166591283348),(265,126035017979635242799349786),(267,1108005919353659542),(271,1108009767241474203),(272,427891448395448396),(273,5071174397523272421231499501068471),(277,6288156113455150677474847945580594),(281,76775645023141754001875113),(283,1153060608197492910),(284,12685058222),(285,1396198906136027189),(287,107598198429891477224464425),(288,1400667318371532822),(290,222105577119788),(292,77380587588826833606058184),(297,140200551833772),(298,2576145825548512370900123770863624),(299,12819284141),(300,8523368653936024158343),(301,13245334270803194994789),(302,76473450461726244798365864),(307,107599010100150317097787465),(311,140203236565199),(312,9445723875318479511686),(313,1085489570752692431),(317,990910679573143685),(325,17181884488),(328,13208377720165357969481),(332,108203546837467422882717769),(334,7261909808262209505806627541467208),(335,140753998880969),(336,15053002578593220976646),(337,118211393167543),(350,1153056757959524424),(353,37783101318059662709833774),(354,2231322579063200234040884197777430),(360,31133160660864922755940356),(361,34156213156227836897968169),(362,139105066926284),(367,224306412503116),(372,986407079945846932),(374,1148544913941913775),(376,16980189368),(386,314474553079592963810383011860),(387,13577312604388730724423),(388,1085493419445690537),(389,13208337187768711651407),(391,34156250045217882449068076),(392,37782363340203724858834988),(394,224854020571180),(395,4685981958111276752969),(412,1786065),(414,132505782591694),(432,114852565035843692616187925),(435,8458398706495535807934369781587988),(439,8707894651365222981845),(442,118211795525765),(446,99135754595085519187116073),(447,981903479513055368),(448,127008291610825),(454,127006949040254),(459,999917878962077846),(462,118211393167510),(474,140749837221942),(475,1873531533537984534),(478,9076816019291618558130),(480,1071983720276877513),(481,139105066508434),(485,490943492714561614),(486,16980558037),(490,990910679572979859),(491,31133566511758590756855849),(498,9335025395928628043977),(500,139102718173331),(504,38388006967745190941876265),(505,2089176),(510,1153061706836607183),(527,33853944789819433645621292),(530,8892285521561394913412),(531,7707850503865366739109016880250917),(534,69823804974946435258982551),(535,623994323798635252136325742724),(546,3210116313280722427957),(553,130857387475110),(555,13208364209366676987945),(569,140753663393993),(570,16175055049),(575,1950128461331210262),(576,1072074209863995599088341123078),(577,37480722248671019093557292),(581,1085494518957400239),(582,9445818464105330745517),(584,77077544220446314309074998),(586,77380587633869427754893516),(595,12101960436988187844616),(598,972891882211803271),(601,9076883578784056729766),(606,1080995317645164735),(610,2231322579062905063612209149960214),(612,15237506058024617959431),(615,38387564205347329960124424),(616,13577312602189103489072),(621,111225787599531549271654441),(622,140753663541484),(623,77380550699847784177467564),(629,12544240880419003080745),(632,38388006850642805812437047),(639,990910679572848773),(653,1139536064815997128),(657,12416524342),(660,8449626720235536687237),(663,4612240023311276949550),(666,16980435031),(667,105015844151468),(670,140204578291884),(678,345766766479607484551960406334024570699908),(682,1607818055877165076),(683,16980435157),(692,1157563659545469103),(693,9482775003198496850098),(698,633902378359595187678180262094),(701,1153061708313116862),(702,12214525975),(703,1040457422299537541),(704,118760746287240),(705,115154353777909426801123369),(711,56494725369673081465992047972109565956),(713,213856219611140),(714,72544072604088378273939622),(715,1783494178157273166),(716,218254266122244),(717,4612100396326377136148),(718,222652312633348),(719,224855832305670),(720,15385147564608570695757),(721,15385147558008749203476),(722,68725651447861),(723,139100570427539),(724,16980287672),(725,3547445),(726,16980435145),(727,30528587061584316315541524),(728,215427259534917806950661300244),(731,3514649),(732,3547417),(733,3350811),(736,3320796782122099712006),(737,120956212314173),(738,17531416839961858464342022),(740,8458012418422933911043585872134150),(743,3449129),(744,3481897),(745,3547433),(746,4990064567660894311008860789604486),(747,117107988676740),(748,990910679707459732),(750,567505785891438668),(752,1031445275444158597),(753,1950105371922587701),(754,11474446833129337110590),(756,119860794851527),(757,2548009),(759,3449143),(762,3547447),(763,222657145061452),(764,1040432681274695830),(769,3547457),(770,108202661339699891323461673),(771,13577312604388730732605),(772,178676679950412),(773,1080990367828746281),(774,178671847522308),(775,3252551),(776,3318087),(777,1711436586065633325),(780,3023177),(781,3481929),(782,3514697),(783,314470925970277392872976605222),(784,1777736),(785,17181761737),(786,127008961519655),(787,31133049957880831081103380),(788,31133566489239492302766102),(792,9224412492627606724791),(793,12101519016052702871593),(795,4990064567660894311008860789604485),(797,125908377215124),(799,3449175),(801,1031444175731146949),(803,9445872501801690243240),(804,16174882911),(805,1148550411634647175),(806,1080989268317118505),(807,12618036865013211799574),(808,8523386671083783004308),(809,119309226016822),(810,131406270963909),(811,68915560935102388437680265),(812,563012082606710825),(813,1040455772025577638),(815,3514711),(816,3449189),(817,3481957),(819,1076479072627450006),(820,38388006967746293205008422),(822,3449191),(823,3481959),(824,76473007717332334281031812),(826,33853944789827131569438764),(827,76473819383089774087209160),(828,33854018585810625662386222),(829,1040455772025577641),(830,1031448572972146821),(835,3481969),(836,15503917240),(838,3121461),(839,9445881521099398504667),(840,38388006882169101574660118),(841,9371972920119111884869),(842,16980590780),(843,1085493419445952713),(844,38386863152510234679238678),(845,3837386685926659776553),(847,9224480046622218576019),(848,105015105650824),(853,14130714927699797540944),(854,1076457079709991048),(871,1080990367829262441),(875,77380661380312225092722871),(878,9445732885817141616841),(879,9445732885817141600457),(880,3210012724991399206932),(881,9445872508951536042152),(882,1080962874132307989),(883,140754468643004),(884,140754468642964),(898,1040457421494231173),(904,940910600596194861120471334972),(912,124826276857169123925016614),(915,1022576860013929463193266626622),(917,1085498917339742412),(919,125905424130100),(920,12618036868861838114889),(921,846777897163497605),(922,1720444885033271358),(923,1540282755446382614),(924,114860497212371975625351241),(925,3416421),(926,1387155418501308469),(927,1387155418501275701),(928,9408812373322977894598),(929,3383639),(930,257517825333530544712203034632),(931,3383607),(932,3416445),(933,130857387319462),(934,30528992889953937791459348),(935,1153061708313116883),(936,990911774722244748),(937,2810137),(938,572025878461734967),(939,309521885785499995704404811836),(940,140202699505868),(941,17114587340),(942,2089175),(943,9408839395470833500310),(944,3383679),(945,3137917),(946,7969952822025367494789),(947,38388006967746293205008432),(948,309521886228302930912586989648),(949,1153060609405583580),(950,13208364209916567396422),(951,1108007568553976006),(952,63140865403075485482535976146993307694),(953,1153040266158514377),(954,17531453724441157293981700),(955,1544781406935744532),(956,40878649503097253609805901025718452390),(957,8781690611767021191318),(958,3416405),(959,9076838540038265970854),(960,8523368657784919367830),(961,3449173),(962,1153060606586691772),(963,972894631594926281),(964,15827698275144519827476),(965,140751985352873),(966,3137857),(967,16510427320),(968,17114734793),(969,8117540287063462060180),(970,74357719596934551144161431),(971,1153060607727722712),(972,314474553079809160784839688240),(973,15385071003415039746116),(974,3320765255823988736044),(975,17181630648),(976,103366442524819),(977,972890232944377992),(978,105015844151461),(979,3416373),(980,107598382910852910686052425),(981,14631444686),(982,1153060607526371543),(983,99136086636478846428848196),(984,257522057164249056065618214932),(985,1071983718196240553),(986,38388006886672702141603886),(987,3514709),(988,140753998618793),(989,130857387729094),(990,3383655),(991,15384967400829514850324),(992,17114521784),(993,140754468667600),(994,140751985573981),(995,1040451374381867207),(996,16980590773),(997,1144045712428294318),(998,9445818464105330745541),(999,14430150837),(1000,1391681012522254396),(1001,972894631259349140),(1002,972891882211803145),(1003,3121463),(1004,38388006873147058443141158),(1005,1396185707164614694),(1006,314474553079800153585719427120),(1007,9076816018191838306482),(1008,1400688211777126460),(1009,38388006967745190941876272),(1010,1724930340168548422),(1011,3449161),(1012,38388006967746290587762729),(1013,3137847),(1014,1040432130579267720),(1015,623994324093684069876196778117),(1016,9298240002969432588484),(1017,16175128792),(1018,76171182104325592368906373),(1019,30226466255621554296102916),(1020,7708197100478707265419444872511524),(1021,1139543212379906212),(1022,2793801),(1023,1139536614974398628),(1024,886458763938104537795170590758),(1025,4686036006804967055413),(1026,122060287877321),(1027,140752254075085),(1028,9335160511064878760114),(1029,1387177410411552821),(1030,1927609365696012341),(1031,1387177408264028180),(1032,8855464076159572877366),(1033,1153041915627364565),(1034,1153054011731607725),(1035,77380550699847784177729740),(1036,833265998501306502),(1037,10920981455571303841800),(1038,122060220809414),(1039,1711436586065731629),(1040,14020088513050473570349),(1041,14020088513048997437500),(1042,12544240884268099321929),(1043,14020088513050473889869),(1044,567044848352607465658708041748),(1045,114860497212360430753120276),(1046,8855464086055177527368),(1047,8412616117598292582454),(1048,14020088513049064480837),(1049,8412562077158187901096),(1050,1531305793096949828),(1051,846777897297813668),(1052,222656809050118),(1053,1711498158918287452),(1054,100617461989524),(1055,7708197100478707265419444872773700),(1056,76775866424604137023455430),(1057,10330559527381406916630),(1058,118761551708356),(1059,267426484283635815526437519368),(1060,103366375415941),(1061,8523413684433464918150),(1062,1950105371452784676),(1063,1481731012152557588),(1064,103366375415972),(1065,104465887043734),(1066,16175005880),(1067,886403455692537632955101274185),(1068,1265559329550417942),(1069,14361747479),(1070,990909030104375492),(1071,972894631594008597),(1072,135254226051256),(1073,222109872152620),(1074,1031448573777313925),(1075,819754649997467782),(1076,1711436586065690677),(1077,9076626847213795205143),(1078,14020088513050473963612),(1079,1720444885033271351),(1080,119310837670022),(1081,17181368501),(1082,1031448573240713380),(1083,9076770979996205965447),(1084,990910679572062229),(1085,1715922041267961924),(1086,9076784491345179459719),(1087,267426484357436292723076571172),(1088,1108012517093875847),(1089,9298240002969432629444),(1090,42207978933214620011418671862962004166),(1091,10920940906132697063462),(1092,10920981438529343397926),(1093,127007888842936),(1094,14093884496544566927454),(1095,314474553079809160784370073648),(1096,13245334269153927553118),(1097,16510755000),(1098,16175128760),(1099,1144046259566682280),(1100,17047216301),(1101,127008962560166),(1102,14362534021),(1103,257519336601526065335468851208),(1104,76774168810668620150923305),(1105,1040450275608510671),(1106,1108005919353659590),(1107,972895730301067411),(1108,1085493419445952708),(1109,3136320334185749331972),(1110,9076694401758298259591),(1111,1144046262788087982),(1112,89464348038160787999891492),(1113,1153054010255253709),(1114,972894630655205523),(1115,1071983720276615343),(1116,30831113686912801507434502),(1117,279807698323500495343442067494),(1118,124830667713750492433276983),(1119,38388006967746290453504048),(1120,76171440408283869672546505),(1121,1153054010255270095),(1122,140751985574093),(1123,140752186966231),(1124,14020088513050473963580),(1127,8523251547150365376687),(1128,819750800968704151),(1130,8855473099851636269140),(1131,1035945576267300947),(1132,8855401035659521876039),(1133,1022420481855627428),(1135,1153060607324954812),(1136,1153054011731550384),(1137,986407080079966358),(1138,127008761372807),(1139,8523224525002509566087),(1140,110512730914952),(1141,8449437547608159715461),(1142,9076874545743393079471),(1143,9076626847213997645974),(1146,8523251547150365401238),(1148,1711437685778513980),(1149,1085486270942593160),(1150,104465887043719),(1154,314474553079768617940953825316),(1155,1720444885033402430),(1157,125355601207437),(1158,16174883000),(1159,15503794360),(1162,218256749289476),(1163,114861087508177387602452557),(1164,1396163717401862163),(1166,1396161518378606614),(1168,108202698242202934377373737),(1169,990910679573217461),(1170,8117540287063797440645),(1171,13208440776058035019846),(1172,1396183508611162150),(1173,12101519022650443767849),(1174,14020097521898996146236),(1176,118209782145156),(1177,139104396026037),(1179,13134568226422474448964),(1184,881516070503235683983752314957),(1186,13614165544744260255785),(1187,940942028867007175288410374204),(1188,108312969494662),(1189,10920940921525859852293),(1193,7969961829224622252167),(1194,12544348975607361216585),(1196,37783433336941040001228877),(1197,68916741670855888258367620),(1200,120960709206164),(1201,981902929958609095),(1202,4685743240939995267094),(1203,117110136283270),(1204,68916741666347340694356100),(1205,74357461319984127709347974),(1206,972891882211819653),(1207,68916741666351189388239046),(1212,8523395679932774531204),(1213,1720444885033402462),(1214,1148556459619680463),(1215,959367887847833774),(1216,17114734808),(1217,8117540287063193485493),(1218,1144046262788169902),(1222,1878069770868924493),(1223,1396172513025081391),(1224,1148538315999994054),(1225,7221260807318735326679160785797124),(1226,1531279404817883141),(1227,140203706343650),(1228,1076486768202145926),(1229,14832804046),(1232,1544804499364626494),(1236,1085493419445756077),(1237,17181761720),(1239,129757876101316),(1240,12147925126),(1241,1040457421293019271),(1246,1040449725382860996),(1247,135254360268984),(1250,1031445275242807497),(1252,1153054011597332656),(1253,1616862093402554430),(1256,13134590746619634556964),(1258,1153054010657923273),(1259,1540278906820018231),(1260,1126026915805282482),(1261,1387141674270367764),(1262,990910679573217413),(1264,9445818455310043111625),(1265,140753663410396),(1267,9445881521099398504670),(1268,1071983720075550921),(1269,1153061708514320574),(1270,8449559153044570308740),(1271,8449581680390569533588),(1272,8523368657784315347080),(1276,122060220833942),(1277,36875853429412795251048468),(1278,17181761752),(1281,761183107104956453),(1282,13245217148622695071785),(1283,1720444884832075831),(1284,9076798002144061571207),(1285,122060220833927),(1286,628947897750357090497287733383),(1287,8523413693780588937384),(1288,1974487),(1289,1396185707164614678),(1290,1396185707164639254),(1293,77380661420845722727334094),(1294,1950128461331185702),(1295,1616862088905768998),(1296,1387190602873348146),(1297,8892303534860459868296),(1298,1130525566757953671),(1299,140754468716760),(1302,990910679572709523),(1303,8449581680389965119635),(1304,127008962543780),(1305,1400686560898859058),(1307,1396185709312139317),(1309,13577312605488242360361),(1310,1711436585126035509),(1311,8523427204579471048872),(1315,4990042282019735149658621567631494),(1316,9076798003793396162710),(1317,1085486270942576776),(1319,7932955736241568268438),(1320,126035018141776923609833493),(1322,8523224525002509721750),(1323,28715308981103267223625772),(1324,846777347407683732),(1326,1144046262788145329),(1327,69219342056131922356371588),(1328,8523251547150365376678),(1329,1148550411634647238),(1331,1148550411634393254),(1333,17181884629),(1334,8707894651362471149736),(1338,1040457421293019305),(1340,14631444681),(1342,517280375533267470266346813816649917022214),(1345,1139536614974202029),(1346,1400689311288770615),(1347,140203907670200),(1351,17114775736),(1352,2089144),(1356,140203907670242),(1358,14497013929),(1359,17181884617),(1360,972888025867018309),(1362,140752254075087),(1363,1337602078235050020),(1366,140203907596508),(1367,17181368489),(1368,995412079304810661),(1370,1540287703248609299),(1375,139103053758670),(1378,1261030437128667143),(1380,1396163716931960851),(1381,15385147574503101579341),(1383,140753663410381),(1385,1720444884026613847),(1387,38386900045993434027507756),(1388,209461126332464),(1389,972878685924016182),(1390,1080990362929848399),(1391,139104395649193),(1394,38387564200851427920691238),(1398,828759099802173573),(1400,314465485176778209904411656236),(1401,549710667369995835210221011076),(1402,27203967239142594794635270),(1403,1396163717401862197),(1404,1071983720276615337),(1406,89464348029142593159110664),(1407,30830929165428868883472390),(1408,14093884498193834369086),(1409,38388006967746293205024816),(1412,14430052536),(1416,9445881521099197178046),(1417,954875284611965077),(1418,103374594950228149008785430),(1420,1711436585126027349),(1421,1112492474403037348),(1422,10920940906132697063460),(1424,267426484283635823224025587765),(1425,1878047778421571637),(1426,309521886043794948981476966473),(1427,314473646385412919117069566022),(1431,38388006967746290587762736),(1432,12544240880419607224340),(1434,10920940921525658525704),(1438,210015244632123),(1439,14020088513050138288205),(1440,12101532530700077006889),(1441,122060556402889),(1443,13577312604388730732585),(1444,1441214007326769193),(1446,140753663394008),(1447,314470926228329126479993692164),(1448,14093884498193834369118),(1449,1441220607819104301),(1450,13577312605488242360365),(1451,1787968085936906244),(1452,15385147574503235821645),(1454,13208422760010325221414),(1457,1261055727171174407),(1460,1711436585125773371),(1461,12080291861),(1463,15052948535947314143303),(1464,1387164214124453908),(1465,1819484489450373164),(1467,208915598770235),(1468,13134550211474074664996),(1469,9076838540037124972679),(1470,1837538475210555468),(1471,89464532510089730620424200),(1474,12617964804669790674951),(1475,107599010140684363212816420),(1476,1040457421158785193),(1478,11474325221644538396692),(1485,14093884496544566591535),(1487,309513120556767426532935393301),(1488,126034354081518715711144013),(1489,1000371018179327176932072497205)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753252,get4 s2753252 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753252 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c921d9c9cb08ad 0x8bc18841498292 0x1e643f184a30452 0x232e234824b033a) (w 0x2b92466c25b124d 0xd3c51948d38496 0x5521a7c1b51592 0x24a41d948dd831a)) (q (w 0x115c33985f5020a 0x92c082861e8767 0x22bc3bd445788c6 0x20022fcc38f0bf2) (w 0x112230fc5f50cda 0x112620e8465140a 0x237230cc619168d 0x85427184e102da))) (q (q (w 0x10dc17e87ee89c7 0x24da3f7c0f1086a 0x2376238880188b6 0x1dd203fc07f043d) (w 0x187c35848f18366 0x9c230fc5610d6e 0x10843dd84510082 0x2062138c50b153e)) (q (w 0x23ce22784510082 0x192e531864b0569 0xc643a0c74f0e81 0x14343b748f7863a) (w 0x4600887f691ff 0x158a382c7050011 0x22ac1b1417d82fa 0x1e6c34145638116)))) (q (q (q (w 0x27e403b80088f37 0xf7420849019416 0x15d629d85749207 0xe8c4ee890112c1) (w 0x86c29b490186a2 0x1cec3a489468437 0x24460c684be9213 0x127422d879b0999)) (q (w 0x7417f82868f37 0x5ec195879c803b 0x6744448b41099a 0x11541678a309227) (w 0x142c21081370276 0x50c26a8172859f 0xbcc2fb417388a2 0x15242a583ef10c6))) (q (q (w 0x1aa4569897b0ac2 0x14ac2ef85ab0ec2 0x8540b1853689ab 0x145c1568b7a82c7) (w 0xef61ad83bc8a6f 0x7dc129891108a1 0x6e428b822303ba 0x7740fd80809237)) (q (w 0x63410340818372 0x22de28b811d116e 0xb9c15a86971235 0x196c1038321042a) (w 0x1c0dc84210a2e 0xd641aa84fd02a2 0x246e1ad807d00f2 0x6e410a81f703b9))))) (q (q (q (q (w 0x4b60968496923f 0x10dc21a82fd050e 0x88c47a823503a6 0x54400284210a2e) (w 0x1f41ac835509fa 0x246c228407d86b6 0x145c03c807d123e 0x1a5c15a407d8842)) (q (w 0xc8445780af05ce 0x1c32d8451040e 0x141c29e821d0a7e 0x145c21081b900fa) (w 0x4b2111c15102a6 0x52c21b843505fa 0x25403b88f503ae 0x14fc10e82230102))) (q (q (w 0x141c10f85390432 0x108428b815100fa 0x2440f0407d8372 0x554079843502da) (w 0x1f40dc8421023a 0x10d424489108103 0x141c0aa81d70ae6 0x1e445b82070406)) (q (w 0xc8403e81b900ee 0x108404084510cb6 0x5b40f040798a2e 0x23b204ac0f3086a) (w 0x1e404a81550416 0x145c03e808108a2 0x23aa03cc1b90842 0x1f607a867d0296)))) (q (q (q (w 0x840a585370011 0x10840798095086e 0x22b2040c0790372 0x145c090865b0416) (w 0x1e400481b90842 0x4b4105807c825b 0xb9a03ec1b90842 0x141c1a986431152)) (q (w 0xad401f8207043a 0x26a40aa81b9089a 0x145c03e84210916 0x3d4004412d8962) (w 0x2210ec12102db 0x48410e821f90ca 0x1e40968455043b 0x4b628b807d0842))) (q (q (w 0x87e00480f5043d 0x1e4210821d08a1 0x10da10ec51700fa 0x141c079809506da) (w 0x81c457857304a6 0x48432d803f116e 0x1e40dc8421043e 0x1f610e851700fa)) (q (w 0x4b429b867d0011 0x1e4210821d00fa 0x108403c821e80fb 0x145c1598b7a812b) (w 0x8d42588496825b 0xa0c0f0843505ce 0x108400480211292 0x840b684368043)))))) (q (q (q (q (q (w 0x47404081550fbe 0x6e428b8455089e 0x1f4096809500f2 0x154c24b40218842) (w 0x554283811d0966 0x78417387df06ae 0x10dc21a814b0506 0x145c040800901ea)) (q (w 0x4b404a80790372 0x8415782a90842 0xd5c404402180fa 0x1b4c40d871880f3) (w 0x1b4402186d280fb 0x25602186c28103 0x15cc103416d8d82 0x26cc00442078a0e))) (q (q (w 0x5a40b08066843b 0x81c0df81550926 0x3c4cb835d05da 0x108428b83ad0b0e) (w 0xacc17381210042 0x87401d803f006a 0x26ba007c3f30012 0x1502103c30305fe)) (q (w 0x1ed210ec8af02a6 0x2d6435a82611736 0x191431e865f0c06 0x2ac43fd42238a56) (w 0x278a11ac485135e 0x5e40f64303878a 0xd34598417983d6 0x16f42df85931072)))) (q (q (q (w 0xdaa023c047009a 0x22c2cc436d8ac6 0x1522226c597010e 0x566117826102b2) (w 0xd24054824103dd 0x12c60e180508483 0x1ba2259c3d90dbd 0x163437345398b1a)) (q (w 0x158e1d587868aa7 0x21121abc35710f9 0x100447b4573875a 0xdf6232837c8b27) (w 0x138a2dec46110ad 0x10043a044e382c6 0x196e23087268803 0x23022cac4210b29))) (q (q (w 0x119445846df875e 0x95623082548dcf 0x1de2374c45f10fd 0x142c44245178a2e) (w 0x1d0604987928e4f 0x1c123bcc0430d95 0x441b247058382 0x14ec347401186c6)) (q (w 0xf4c556468f8b12 0x465ac80108f0f 0xcf23c9c7cd102d 0x3bc52f4337866e) (w 0xb7a077c4211712 0x2df433f817d07da 0x143410789be82fb 0x19fe2c88b4c867b))))) (q (q (q (q (w 0x1eae20c8aa50f55 0x1f36002800700bd 0x1dfa3efc52b10d9 0x187a28ac5150842) (w 0xfec504477f8496 0x24c51647fb8a26 0xe0c1868a569013 0x1d1c3a189d715ee)) (q (w 0x22e41c1481b8152 0x1a221c1c0a913ae 0x11040054845841e 0x10fc4d089d690af) (w 0x22c05d44418882 0x5643ba404b8096 0x6d40d984e903ce 0x1be446686f083cf))) (q (q (w 0x232c3ef46f78dee 0x1064463833890cb 0xada43fc3e310fb 0x103c51283950676) (w 0xcee27e84f305c2 0x92c0f581e703dd 0x6fc184815483cf 0x33c16343098a06)) (q (w 0x164c20b40cf8592 0xd243bb864e8593 0x22161a48b308eef 0x1312454c4610015) (w 0x2bf2162c24b058a 0x186449544c588d6 0x114424d8a068c33 0x12e625c853c9163)))) (q (q (q (w 0x7ba1d9c49d0765 0x210a2f5c8890bd6 0x1d4e1a4864f0ea6 0x210e1a4884f06f9) (w 0x213e1f683ef15e9 0x1d3431c84ed1099 0x234275c0d909d6 0x33e30680ce8e9b)) (q (w 0x9ea306c2b51081 0xf3c4e2484d87ba 0x38428b488986a6 0xc21740e18232) (w 0x1084420896b05c2 0x22de3408a3a8a2f 0x2bd245cc20b0a49 0xdac1b2834b069a))) (q (q (w 0x1ce45b489128697 0x1874134846b08e2 0x198c352873b0d06 0xd3633287b712aa) (w 0x2da2150c59f0541 0xd96114824715b2 0x1edc114831106c5 0x106c2148665069a)) (q (w 0x126c0bd84591156 0x136c07e828d005e 0x252c4438b350c66 0x11a42e686170d06) (w 0x5ee027819d08e2 0x4062508101088d 0xd3623d83c91649 0x10a63a387431629))))))) (q (q (q (q (q (q (w 0xd243aa82230709 0xfac3aa42238152 0xa061408378888f 0x34444d84a71461) (w 0x173c0978b1d01fa 0x209a22cc04f0fce 0x8a43da84a30622 0x9845cd85610e6a)) (q (w 0x17fc35186b116a6 0x1adc50344a78a56 0x7bc12085f5087a 0x92c05483490882) (w 0x292c09e89c88883 0x10e226dc2fb0602 0x1e8c16b813b05f2 0x9bc32545ff84ee))) (q (q (w 0x12441c78a748c3b 0x502248c55d03ca 0x4640d180eb034a 0x55429e863081d7) (w 0x13602682ca8347 0x15d2023c04701c5 0xbbc41840e385ca 0xd5c43b82e6834b)) (q (w 0xbbe1cf88128597 0x1446288853b0af1 0x14cc0d9824f0425 0xddc1d782888427) (w 0x131c33a424f86e6 0x158413088690626 0x1d842fe86a90e6a 0xdde2ef87a70b56)))) (q (q (q (w 0x46453080eb0465 0x8ce1ec828081d7 0x175a0dac1b511e1 0xffc52440998132) (w 0x17d448e42818a26 0x14ce15382d687ff 0xee620b83b90831 0xa8c498821705cd)) (q (w 0x258a151c519074a 0xe9405788a7042e 0xfd44f045198a32 0x15d6046870c8a77) (w 0x28c421a827f092d 0x1a340e6427f8842 0x8d437145d790d2 0x138647984e0846b))) (q (q (w 0x29b2212c0230849 0x125c143843501ea 0x47c15a82e10fe2 0x48c228844f029e) (w 0x7c4077411f8842 0xdaa077c4211712 0x89c39e41f18ffa 0x136418480e0844f)) (q (w 0x1084245820d155e 0xa1418089ae81c3 0xa1621085290fea 0x1084285869f0012) (w 0x69e21681a68603 0x15e2184c49714d9 0xe2c1c482010a3a 0x68c29e82530a0a))))) (q (q (q (q (w 0x806210850b05da 0x27c21b5c2ed0345 0x12442fc43898752 0x46454e8a75034e) (w 0x2e21c5c421041a 0x2e60108adf02ce 0x25240e0835913b1 0x2a720b3c421025a)) (q (w 0xc30640e181c2 0x1fc40b580f705c2 0x108428589af1462 0x11b422c86a28383) (w 0x2a9a216c19d10d2 0x6742168b1d09d2 0x10b635d846d045a 0x8b422cc52b0bad))) (q (q (w 0x1aec387872d0dca 0x8b404684588923 0x14a637d870709b3 0x124435d86cb085a) (w 0xdd400b83890d96 0x28c4068816b01ee 0xe2601089af08de 0xe2436884d90db5)) (q (w 0x34423786bb0d96 0x26bc0b580f706ea 0x1eb21baca310042 0xb9c1c4c58d074e) (w 0x10b615789af091e 0xe342828391149d 0x157417681a304a6 0x5ac210842d06ea)))) (q (q (q (w 0xe5a0d1c9af1462 0x27f4344856d03f6 0x142c22784550402 0xc9c03542018842) (w 0x6a41008841130a 0x68c22a844f023a 0x6c0b580f7002e 0x108428589af1462)) (q (w 0x53c184411d8042 0xb9c2b58079115e 0x7ec44d82af0722 0x142c4fe868903ea) (w 0x1a243ca80210842 0x142c4988283074e 0xb9a03cc11d0842 0x16342a041a38506))) (q (q (w 0xbf42838a6d02a2 0x68c004828706b2 0x1a240f982170c86 0x474010812d13fa) (w 0x265c22889e900f2 0x1084285844f055e 0x159c457412d874e 0x29b40b3814f017a)) (q (w 0x27f40108421086a 0x21040a788ae817b 0xbf42c683f30612 0xe9c4fe8667017a) (w 0x142c08e8079025a 0x1e635e80210842 0x12fc4c2832700d9 0xc240a78165017b)))))) (q (q (q (q (q (w 0x84210858d02de 0x2f208ec2fd13fa 0x5845368169029e 0x2f60108421023a) (w 0x2f208ec4e910d1 0x70205ec9fd0b0e 0xbe41ae82dd06d6 0x10843f8828505c6)) (q (w 0x5ac07b8017000a 0x5e5188021135e 0xef44ec83bf0821 0xb3400482e706b6) (w 0x142c13b827d054a 0x14217412d8842 0x1504283830106ba 0xb84172830902a2))) (q (q (w 0x4840f9812d056a 0x2f4228844f132e 0x27f4344858d002e 0x5e01084210a16) (w 0x6421a816500d5 0x7418480238046 0xb8418c8323050e 0xeb41d888710382)) (q (w 0x1144090844f0042 0x2f600b84210a16 0x10ba090c32110e1 0xc7419383090046) (w 0x1084285884105c2 0xeb401081c1003a 0xbf418440238762 0x8c457814f14da)))) (q (q (q (w 0x8421083b10382 0x3a011c017017a 0x1c001842f05c6 0x10844cb826f0242) (w 0x1442007c3b1075a 0xbd420a40bd87ee 0x14f4249843305f6 0x1a2096c5870af2)) (q (w 0x141c031835d0f9a 0x81c09684050ae2 0x7cc0fb80bd05ce 0x161c00784551366) (w 0xbb41d683b11522 0x142c011826f132e 0x1af403c80170842 0x1f431282c6801f))) (q (q (w 0x13c59185cd0c2e 0x8e38c86d308da 0x1a5400283c30199 0x1e14589828707c6) (w 0x98c00e8023044a 0x732011c6fd0e12 0x17343d383e30b86 0x34400d801f0262)) (q (w 0x11b40118a310ce2 0x1c2437e808d009e 0x1b4c0ce83ad0762 0x3c29a858d0e32) (w 0x1aec2108079002e 0x2e2007c6bd0042 0x3e4371825d06de 0x84210858b090a))))) (q (q (q (q (w 0x1b045b58458802f 0x34435d822d0d9a 0x844d78a3108de 0x5c36584211532) (w 0x10940d7401b875a 0x84064401f886a 0x121c589801d002e 0x842c8801f0912)) (q (w 0x276200bc4210762 0x31a011c53f0776 0x8c1ae86310432 0x6fc002807f002e) (w 0x121c0aa8b13050e 0x164400e801f0912 0x8428583b1074e 0xeb400d84210916))) (q (q (w 0x1635e800f0fe6 0xe2c07585370e09 0x141068af901c2 0x243a002c4210d7a) (w 0xe3c0d3400f841a 0x7fc00bc5030cf6 0x83428580ab0ade 0x6e5578a9d0232)) (q (w 0x142c0ff801703f9 0x5e54e8119041a 0x140448883251039 0x5c0c688af0cf6) (w 0x1b2200ec00f0036 0x9a41a487b108ce 0x34436286c30d7e 0x1b0407481db0106)))) (q (q (q (w 0x740b183ad0836 0x634457867b0a06 0x83454e80170036 0x2200fc005001e) (w 0x1fb4018806500f6 0x58c44e889901f6 0x140c52a800f002e 0x19ec00f8021841a)) (q (w 0x6c00b818d115e 0x7600e8005001e 0x55407d821501d1 0xc400480771132) (w 0x745768141028e 0x19ec2818a550232 0x6c00b818d115e 0x6e1068005001e))) (q (q (w 0x2d403b8a590041 0xe3c007801702c6 0x1b0200eca9d007e 0x1b1436686bf120a) (w 0x314365824f0d92 0x894106806d0b4e 0x1dc44c80fb03ba 0x2bb40a0800901a2)) (q (w 0x5c08c820d003a 0xc8c18c82e10a02 0x3c54e838f056a 0x1dec3a58a91007e) (w 0x46400d87b308a2 0x3e002850b041a 0x5e23884670291 0x22007c00f0d79)))))))) (q (q (q (q (q (q (q (w 0x7613d801b9012 0x7e25b82af0801 0xf2010c33f1189 0xfe445183970a02) (w 0x70c1084023855e 0x18e2348618807f 0x1edc33186a7128d 0x8bc18a40658c6a)) (q (w 0x9a40328b3080d3 0x722032c47108ce 0x196435c4077823a 0x1e600780050d8a) (w 0x242c11c86a1119d 0x6e441e81dd0cae 0x1a8411c407b8416 0x1e94033407d8182))) (q (q (w 0x1f441b88331216 0xc44d888fd0416 0x1ec4d888e7006e 0x1e435d820b0372) (w 0x19e00786bd000a 0x1e61d383890f55 0x1ee2c683e30dfa 0x6741b385cd0989)) (q (w 0x163403d804f07c6 0x1f61d3887e80f7 0x163403d808d0e12 0x16b432685350d76) (w 0xf8c03c871480f7 0x1e629a858d00f6 0x163403c807d0101 0x19c365800f000a)))) (q (q (q (w 0x1e4105864680f3 0x163435e800f000a 0x1bf2007c0670d96 0x1c5438480798e9a) (w 0xf34007407b8102 0x3e28580670d96 0x1b22033c59f16dd 0x1d243fc400f801e)) (q (w 0x1e0203fc4710e76 0x1e438a40818a02 0x2ae10686b880f3 0x1b6c391874d0e0d) (w 0x12bc27d8b10816b 0x14d403d40b99532 0x2254007407b8d76 0xcdc2468252817b))) (q (q (w 0x25f427d857705ce 0x2d454c84af0d1e 0x21cc35d80050a16 0x1b1205ac00f0b22) (w 0x126c26e40c1800a 0x734237847d09aa 0x3043a680d90a52 0x1ae403c80b50aba)) (q (w 0x1ec04686cb045a 0x142c53580050d82 0x3c2c888730d76 0x23e2002c0bd041a) (w 0xd042d586a90f8a 0x188c0024079845a 0x3c508800f0b22 0x245c19840058d7a))))) (q (q (q (q (w 0x124147859f0c5a 0x198c35386331256 0x11ac31a87b70c36 0x2343c4880c801f) (w 0x16dc01383828093 0xf241e387470e86 0x1cfc2d285df0bce 0x8b41a480a9011a)) (q (w 0x1702013c0430d96 0x135c4c2407b852a 0x212c0c4803305b6 0x108400281e51136) (w 0x2f60d6880e816b 0x20fa060c58d13f9 0x316238873b0e92 0x31e1a883a306e1))) (q (q (w 0x3ba064c25709bd 0xb6a066c4210fde 0x46c16c84530caa 0x38600e82ad00aa) (w 0x1a7407e87611161 0x3a629588f90fb2 0x2852075c24b0609 0xfac04f85650fd6)) (q (w 0x126c12583950736 0x142c15483a908a6 0x9c2077c501000a 0x79428584e10816) (w 0x27f44d58421000a 0x1e64252886481f3 0x3ee234819d0496 0x4660f581b503dd)))) (q (q (q (w 0x4760a784bf0245 0x4b623882691211 0x1fa0a3c35305d1 0x1d242388909084e) (w 0x52643a8a3080ff 0x283a0a8c88104b1 0x140f283a90102 0x2d605a87ba8103)) (q (w 0x5562fa8b4f0231 0xa3412582230d81 0x29e44b64161833a 0x250407f87b482c7) (w 0x4ac34c87830cc2 0xd2425384690fc6 0x92c05486c10d8a 0x2d4393841b033a))) (q (q (w 0x1b2c422800502c2 0x3044fe86cd0d86 0x2e6c3b8412b8d76 0x1d1c3b0874903d6) (w 0x14ac13085fb0bfa 0x4ac36441618496 0x4ae35d88450d72 0x79a05ac0b512dd)) (q (w 0x16cc2fa81658096 0x10a432285fb0d3a 0xd2412580a913ae 0x27f42c8812a82cf) (w 0x12e02581188257 0x4ae4fe85870255 0x297425f818f00d9 0x20640c3806c82d3)))))) (q (q (q (q (q (w 0xc40b4845311a2 0x26f416d80b505fe 0x1fcc3ae80230812 0xaa40408501072a) (w 0x140f2812b141e 0x142c29289fd108a 0xf3c491406d8d76 0x1aec036856305ce)) (q (w 0x241ee83d48103 0x114c1928902816b 0xa9416d80b50066 0x1b43b280810666) (w 0x27400440818d76 0x140428581510ca2 0xf643e340b586aa 0x29e40a880b51096))) (q (q (w 0x142c040850106a6 0x1aec422800503ca 0x75c518406d80da 0x75c13f408186f2) (w 0x16541a9814f06e6 0x87c15880410c86 0x2043f983d50842 0x1042040c0c10d12)) (q (w 0x21043dd8a0d063a 0x108410f83f30102 0x2063f983d50a16 0x1042288a5d00d5) (w 0x142c44088410076 0xa2417082f505fe 0x26c4ad83790a02 0x1b400180810fe6)))) (q (q (q (w 0xc74227403b8d76 0x1042020c50b0632 0x1ae3658005088e 0x1b4c38a83f10e31) (w 0x1fcc422800500d6 0x10411286cd0d96 0xd4411981e105ce 0x13fc282850106a6)) (q (w 0xec0048925013a 0x1aec2ab808107aa 0x6740b0403b87e6 0xee1ee803a8083) (w 0x18cc081832b0541 0x186c05d88871256 0x18e431a85b90ba6 0x1ae0ce804f04d2))) (q (q (w 0xb7c58e80e71631 0x1edc19685d30d4e 0x165c1b1889f0c72 0x167c41c85990b7e) (w 0x16c4027808b010e 0x13c3a2828f052a 0x3c41240818692 0xa3c14a85990b2e)) (q (w 0x3e04580870e8a 0x1aa204ec9150231 0xd943cc822f02aa 0x67412587e301f6) (w 0x231c19c8416816b 0x252a073c58707f6 0x3ec05a86a90ba6 0x1441680e70d9a))))) (q (q (q (q (w 0x1c0c0ce86fb0dfe 0x228c46f82e6816b 0x163411e87c909fa 0x1bf405a86cb0712) (w 0xfec0388412816b 0x5ea00fc587003e 0x128c19680fb0e92 0x92c238879900c6)) (q (w 0x1aa031c19d04d2 0xd1c1cb8363013e 0x2afc45182af07f2 0x16341c4887d078a) (w 0x142c21d80630d96 0x1b343648269000a 0x1b0405a86c30d8a 0x2d62c6887e80d7))) (q (q (w 0x108408f8637085d 0x40e01d86c081f7 0x3fc040826515ad 0x18c2f5822f0452) (w 0x142c236819d0082 0x92c05488450d72 0x1b2c3aa83ed09e2 0x1b3400281030182)) (q (w 0x16ba031c6bb07e6 0x145c38f834d0b82 0x18c0b3828d052a 0x142c278875507da) (w 0x1b435c800503ca 0xfcc366852b108a 0xec06086cb0d76 0x18e36181030692)))) (q (q (q (w 0x1bfc4a5822f0231 0x173c2f780410c9a 0x129c1f783ed0a2e 0x6740548691051a) (w 0x1bf437d824b02ce 0x1b2c36680630e06 0x142c35c80c107e6 0x794422803b00da)) (q (w 0xe5a031c6bb000a 0x219c2b5403d807a 0x68c51840818722 0xa044bc810381ea) (w 0xacc040411984de 0x265c2b6803d0232 0x140f288450a16 0x48a01ec42113fa))) (q (q (w 0xd644ec8569043a 0x40c0048af3037a 0x79401189fd042e 0x23942858845000a) (w 0x54c09140818842 0xb8c4ec821d0a82 0x1084004842f037a 0x142c00281e50a2e)) (q (w 0xb8c08e84968233 0x46407a8103086a 0x8c47280810722 0x142c210803d0a2e) (w 0x8e422800503ca 0x211435c837b00d5 0x1b6423386d4807b 0x8c01e806b8c9a))))))) (q (q (q (q (q (q (w 0x1b42c388450d7e 0x18c35d89fd0076 0x275a011c7f30182 0x17d431f81ef0c4a) (w 0x92c50386b70d62 0x1ada01dc0050152 0x92c503803b07fe 0x59201dc0050152)) (q (w 0x17d42dc874910b6 0x281c35b86af0c06 0x1401d86d30e12 0x1b34107849b0a56) (w 0x1aec21088951532 0xec2c880f88077 0x164410782350d96 0x52201dc6bb112a))) (q (q (w 0x87428b403d8842 0x3cc0e789d90972 0x3ec171835d007a 0x108410785d5000e) (w 0x18e285800503ca 0x123c1ef81d30ab5 0x12ec16a406d8ffe 0x712040c1970ab2)) (q (w 0x74c04083d10aa2 0xa1c51889af039e 0xc0318a8300da 0x140f285d5000e) (w 0xe107850b0842 0xc08f83e304e1 0x79410780230a3a 0xe28586bb000a)))) (q (q (q (w 0xd744ec81d10ea1 0x81c01e8007043a 0x47c07d812105c6 0x163420680cd0a2e) (w 0xec00189ab1522 0x1aec00281e50a16 0xec401140038046 0xe9c01140038006)) (q (w 0x21b2001c003000f 0xee1e4826d10f6 0x16ba031c6210045 0xd24235804f001e) (w 0x1cac40b400f84d2 0xd1420a8acf07a6 0x138c10d80ca80db 0x2e40168815102e))) (q (q (w 0x100c3aa86cd095e 0x141a2806d07d6 0x19a016c5910a86 0x255444289d7170a) (w 0x16cc3be898d0e86 0x2092033c3490b6a 0xa3c1a48885089a 0x299c035406d852a)) (q (w 0x7740f7820f01fa 0x5f411282450d9a 0xd343ab86131326 0x5e40d584e909da) (w 0x171c2cb8017001e 0x167c41c85990b7e 0x10ec041808b010e 0x9a41a480a90d76))))) (q (q (q (q (w 0x17d414a828f051a 0x198c31787610c72 0x1b43db86a70c6a 0x181c032400f800a) (w 0x2c01686d908e2 0x16bc05d82c1057e 0x1b431a8687001e 0x18c03383490762)) (q (w 0x2e00280a90046 0x4b43a2815b008d 0x18cc39d8467170e 0x22c13486410c36) (w 0xe1431e877d110a 0x281a007c3490152 0x14ac3aa83ef0cf2 0x42c54881710d9a))) (q (q (w 0x1421d86d9041e 0x3c01680830d76 0x1ad44aa88850c66 0x197c3be898d0c36) (w 0x2c1c2863d0c82 0x9a41a480a90046 0x2e361800500c6 0x2c007c0950d95)) (q (w 0xe00380030d8a 0x90c12580b90d99 0xc3604007800a 0x163a001c023075a) (w 0x1b0a005c0870116 0x16344fe83a70a6a 0x26144c882e68047 0x45416d84d7063a)))) (q (q (q (w 0xf0428a85ff059e 0x140f282a9147e 0x842016c9fd0d12 0xc6c22982db026e) (w 0xc0e181e5064a 0xaa41ca8525000a 0x8c36540478a16 0x31c17b89bc80c7)) (q (w 0x2a1450a406584ea 0x9c36040678a56 0xc15d80050876 0x8ac45e406b8d86) (w 0x111439f85df0e8e 0x153425f406d835a 0x154172888908a6 0x7407082ad0236))) (q (q (w 0x1fcc0e183dd109a 0x222c108800307e6 0x70c00281e500d6 0x11c173406b8006) (w 0x11e1c0806506a2 0x1c9c366813701dd 0x14943f983f30422 0x70c00281e50a16)) (q (w 0xb402389690006 0x1ac154838102c6 0xf64173402d8762 0x228c4cd8900808f) (w 0xe9c3f9406586a2 0x23418286c880d7 0x11fa040c24b045a 0xc1438886a9016e)))))) (q (q (q (q (q (w 0x8b412580810e1e 0x8c365800500d6 0x7c366406b8006 0x3aa00fc3a700d6) (w 0x20c36686c9045a 0x1943f9896107f6 0xc1d3801f07ba 0x7e01186cb000a)) (q (w 0xddc2fe86a902b1 0xf241e387a70b56 0x92c295822d0e7e 0x23942bf801a80cb) (w 0x108411680e9078a 0xc0d6875d0d9a 0x6e2858005074e 0x4ec2ca86ad08a1))) (q (q (w 0xf410381390266 0xb4011850b085e 0xe9c34484210fe6 0x3f450e86a880d7) (w 0x6423781730a92 0x3c4518803d086a 0x142c116801b00d6 0xc0118005035a)) (q (w 0x14ac1d389fd0842 0x1a24108875d0d9a 0x794365801f074e 0x8c00181c3000a) (w 0x131c3f040198d86 0x8b44b28a3700ce 0xc00dc52b0152 0x1c2a00fc019000a)))) (q (q (q (w 0x1b342c38a6b0092 0x14054850b003e 0x1b0200fc0190006 0x1b34285858714d6) (w 0x1084116801b00da 0xc002850b003e 0x8c440d401f8032 0x1b431783c9078e)) (q (w 0x2341a48b31002e 0x64002850b0d82 0x1b3200bc01f0006 0xf61d683f30036) (w 0x640028003002e 0xc01e8004802f 0x106c59086c10032 0x7c2388467002e))) (q (q (w 0x1d6200bc0030032 0x7e4038413154a 0x1b2c00b802d0d7d 0xbcc47c40178046) (w 0x5dc3a4867910d2 0x19c2f683ed07de 0x8b44b28a370eaa 0xc21d852b0152)) (q (w 0x18c3668017000a 0x4d4064403d8032 0xdec30e802303ca 0x299c2578a87005a) (w 0x17cc32f8387051a 0xc05c824315ee 0x2a6427d89e707d6 0x6400280a90b0a))))) (q (q (q (q (w 0x7945438211007a 0xf400280030386 0x29ac024870e8047 0x2a428580230b0e) (w 0x18c00b80050032 0xaf2011c03d0006 0x8b400386e1011a 0xf401187030b0a)) (q (w 0xb400c801700c6 0xe28580050006 0x1d1c013885703d9 0x8b439f84450bbe) (w 0x10c36580a9035a 0x1e2c38aae800b 0x1bec1d380050df9 0x1aec00386eb14d6))) (q (q (w 0xfcc2c385090f72 0x5e2848a9e800f 0x1e00380198b0e 0x143c29084071539) (w 0x83c35d4023841a 0xf63b1892c805b 0x29c2e4404996a2 0x1bba031c08d0e6e)) (q (w 0x1ae1d88a9d1612 0x18e04680630391 0x1bc2036c0230dd9 0x1b44308a9d0dbe) (w 0x18fc496806b00c6 0x1abc35885ab0e92 0xec436483eb0d6e 0x223436340638d96)))) (q (q (q (w 0x1b241f5800300c6 0x1bc2031c6cb0a56 0x6ec54e8adb0092 0x1b2c1f580630d76) (w 0x1be2031c3b10d92 0x148c00380630046 0x18c01186ea80c7 0xb6c14686f68047)) (q (w 0x15454e8adb0812 0x18e107878b0376 0x1c0318a9d0dd5 0x89439987a10012) (w 0x8c11686bb041e 0x194a011c6c90d96 0x8e0118407155e 0x234c4e880c31605))) (q (q (w 0x1abc39d824b08e2 0x1d5438a406396a2 0x18c366406b8e46 0x1c5a036c20f07d6) (w 0x1ac03687290eaa 0xc35d81bb067a 0x21ba035c3eb000e 0xd840e4406d807a)) (q (w 0x2063d387491212 0xc4418783070ed9 0x153c5bb8b190792 0x1aa204ac45b08e2) (w 0x1a0c4c780950bc6 0x6b404085ed0cd6 0x71c06f845b08e2 0x20611680030e52))))))))) (q (q (q (q (q (q (q (q (w 0x19840e488791001 0x25635486a30b56 0x6440a1803911d1 0xbac18740b980aa) (w 0x1fa05dc4cd09a6 0x1a2c34185ab1442 0x2ddc29680b90176 0x7404a88690a9e)) (q (w 0x37c040871307ba 0x1ca422d81c701a2 0xec4001847100da 0x1b3200ec22d035a) (w 0x18ec386406d800e 0xc1438e8083011a 0x7403688030496 0x1c001806b045a))) (q (q (w 0x8c36486cb07d6 0xf9424a401d8d7e 0x1ae1ed8023938a 0x1c4c12585e5146d) (w 0x1ac38786ed0e1a 0x13dc28686c30086 0x1e2c28f86bb09e6 0x163435f83b1153a)) (q (w 0xfac0038003003a 0x23ec09e88e0803b 0xb9a035c31f064a 0xd0420c83b909b6) (w 0x16441d8890d00d6 0x12644e4401d803a 0x205c3e58183029e 0x1afa035c34112de)))) (q (q (q (w 0x55c431401d803a 0x2c044e884cd0c22 0x1d843308687053a 0x1a7435186a50616) (w 0x96c20e87df0ed2 0x14ac22d8471093a 0xa74307859680ff 0x16343cb4081861a)) (q (w 0x24041e78962812b 0x200455084ca8173 0x1b1c24e88cd08b6 0x11c446486a30cc2) (w 0x2ee11686830a56 0xd0403584db081d 0xec4001859110aa 0x1c7c40186f08183))) (q (q (w 0x200c35e40c38e3a 0x32407586f28193 0x326116808d0006 0x1bd44ed80650fa1) (w 0x8b4295808d0192 0x1d1c11d839880cb 0x1c642ef83470a1a 0x6b400289db13f6)) (q (w 0xc39286f5083a 0x8b4295808d0762 0x7435f806d00ca 0x23243a480ba800b) (w 0xec40018065000a 0x8b4036852b0d7e 0xf140688828800b 0x2a7c20781cd09ea))))) (q (q (q (q (w 0x16441a080790182 0x14ac1168a9d000a 0xec400e80070d96 0x16046806d0d7e) (w 0x74002858d144d 0x12c2002c6bf0762 0x1104028400788b6 0x1bd203cc6f100cb)) (q (w 0x1aec03c800700ca 0x202003c6c70a56 0x1274466845b04b6 0x1c64031841d00fe) (w 0x1c37787150e2e 0x2a7442a82f10d96 0x1aec10781bb067a 0x1afc1d88003000a))) (q (q (w 0x163428f400580da 0x1600286c0800f 0xd4447f85630171 0x1961ee800480c7) (w 0x1e613c888906fd 0x1d5203fc20f1305 0x2b743d3874914fa 0x1b8403385ed010a)) (q (w 0x14ac38c80a9146e 0x19e0d6824b045a 0x19c401801b0e2d 0x1d9c50181c68037) (w 0x6c37a86f30cd2 0x1fc35d822d0186 0x24012805500f2 0xc032884d1012)))) (q (q (q (w 0x18c1d88a9d00da 0x11d400e86bf000a 0xb9a00dc01d0d7e 0xf6c04a84b30dba) (w 0x1400d86cb0b1a 0x1635f83b1003a 0x38a00dc50d1149 0x190c1b8401d8a26)) (q (w 0x14241fb80e280c7 0x11dc00640658006 0xe843a0400d88e2 0x4240f7406787ce) (w 0x1bc00a805e80db 0x1e63e786ba80bf 0x9ca03fc09b0d75 0x214c35d408187f2))) (q (q (w 0x25642486ba810b 0x26e31c86a91055 0x1aea05cc1df0d75 0x82c35d40bb83ba) (w 0x30e0f086ba8183 0x1aea064c1e30d75 0x24435d4097812e 0x32e0ea86ba8123)) (q (w 0x1aea066c0ed0d75 0x6e435d40e18412 0x3a60e180f681c7 0x1aea075c23d0d75) (w 0x8e435d40ed90a2 0x3c643986ba81df 0x1aea079c2050d75 0x236c35d40f591de)))))) (q (q (q (q (q (w 0x3e64bf86ba81ef 0x1aea07dc8fd0d75 0x70c4f641038f92 0x42e49986ba8213) (w 0x1aea08ac9670d75 0x70c37241199636 0x39607286ba8237 0x1aea087c10f0d75)) (q (w 0x19f435d411d8f42 0x48645a86ba823f 0x1aea091c21f0d75 0x22e435d412b9362) (w 0x4ce49186ba825b 0x2b1209ac0030e19 0xc4c11040a5814a 0x4de29585610e6a))) (q (q (w 0x10e09a80430e2d 0xc443ce826d0189 0x31623887491632 0x275453c83810039) (w 0x18a00ec3fb082e 0x27ba031c39f06a2 0xd408a81230a02 0xd609082d705ba)) (q (w 0x71a034c22900d1 0x1e1a06fc23101be 0x1d2403b411587ee 0x19c28c40778f4e) (w 0x241d2884c80cf 0x19c1d2835112a6 0x48e1a8856280cf 0x2cc10b89630735)))) (q (q (q (w 0xb9a059c3a50596 0xaac1d2839d11c6 0x4e41c98b428273 0x9ec00483a50246) (w 0x24c0598093074a 0x1764091806706a2 0x2e2033c3dd074a 0xfec16440b389f2)) (q (w 0x48e1a2805e8173 0xeca069c0d316fd 0xf458041398496 0x13a450f8b5c807b) (w 0x92c09ec61f0277 0x53e082877e8293 0x1a5c02a8a2305cd 0x14041a981090012))) (q (q (w 0x9e41b885e11012 0xb9c19a85328213 0x4261ee810882a3 0x14040a8811f0011) (w 0x1fc3e989ef028e 0xeac13c81090242 0x24e0498a2e8213 0x208208fc58913d5)) (q (w 0x14ac2d584d50d52 0x4b6287812c8243 0x982017c02f0b89 0x5460cd84cd02be) (w 0xe9c00d8357056d 0xcec2f4401b8a1a 0x55627e8395081e 0x6e00182e50035))))) (q (q (q (q (w 0x42061c8350185 0x463bc83490efa 0x146a0abc0890df5 0x56e0b683db0576) (w 0x72c2ac87850ced 0xb1418b415f87b6 0x249a0b0c0a9093a 0x1d8405f41639122)) (q (w 0x152a05fc49d0f7a 0x14b4411416590be 0x7e43a7875e82d3 0x161c1d387c107f6) (w 0x7e433384bc82db 0xc1d387c102da 0xcc204806e82db 0x225c10183970072))) (q (q (w 0x28441d3879f0162 0x304071850f115a 0x5c622e87a882df 0x15820b9c72f0281) (w 0x1cbc35c41778d56 0x1d240b289da82f3 0xc38b41658f4e 0x7fc08880ee82f7)) (q (w 0x2a42070c0e101c6 0x143c07941118182 0x1e3c31386be81e7 0xc363850f0d72) (w 0x5f607180bb0106 0x39400286290d89 0x2c4361834902fa 0x1b1c08e80d10012)))) (q (q (q (w 0x27c360800301da 0x1607780e301f2 0x5f436488a90d7d 0x1bc1a483450686) (w 0x3ec36087a50d86 0x54c05880370062 0x474002800900fe 0x38c04a80ed0176)) (q (w 0x1600186c7013e 0x1b2401e81730d89 0xde00186c703b2 0x2434037803100bd) (w 0x1ae43f486c9068a 0x6140c58181006e 0x1b1c08886cd0486 0xca412a40318006))) (q (q (w 0x48c02f804f0d92 0x2bc361878f0d7e 0x1b1c287809f0012 0xce201bc6b90006) (w 0x22741a1805f8036 0x5fc0c38037002a 0xc407d81ff01c2 0x89407780eb0d96)) (q (w 0x143c07186cd000a 0x127445b40058222 0x1b1c36486c30cb6 0x5bc36786bf0d9a) (w 0x6a403783290686 0xcc01c81170d72 0x90c00181110012 0x3bc0768091012e))))))) (q (q (q (q (q (q (w 0x3cc10180f51126 0x444071850f010a 0x21ba002c0c1000a 0x7bc2fa86b70c92) (w 0x16242848a6a802b 0xce2c380648063 0x7201bc3ab0ee5 0xc50d401d874a)) (q (w 0x1965ac87788073 0x2b2037c4630201 0x13c43bc40858956 0x1de11680768123) (w 0x5d204ac22d0609 0x13cc0aa40978a56 0x5c42a28a50813f 0x1ae4028841d036e))) (q (q (w 0x1904337861b0252 0x18f439d8b790eee 0x1de422e83490c9e 0x68435c405184d2) (w 0x17602e86b8815b 0x1ae202bc0570d71 0x15435c405380a6 0x2be06686b880ab)) (q (w 0x1ae2058c1130d71 0xb435c405b80b6 0x2ee0a086b8805b 0x3a2066c1430d71) (w 0x49401f40e1824a 0x10cc0b580e0807f 0x21ac22440e1886e 0x3a6054805081cb)))) (q (q (q (w 0x33a040c3a70101 0x221c09881070026 0xa4c31f85cf156a 0x33e3f3837d009e) (w 0x15602d80550011 0x4ba02dc02d0a49 0x155411f40eb8b96 0x2ac29240d981b2)) (q (w 0x38628080e081db 0x3ae231872101d5 0x120a077c49d0241 0x9140f440f3865a) (w 0x241a07ac1990326 0x3b207cc24d0956 0x2d8a07dc50f075e 0x29e053829b10b2))) (q (q (w 0x38613c80e110b9 0x144c1fd87fb148d 0xbbc45982e68203 0x29e2088c39f1186) (w 0xeac20b8413079e 0xb7a01bc0370eb6 0x26641ca407380e6 0x15e42bd84fd144a)) (q (w 0x3f405d41138a26 0x98c28180c28177 0x52a061c439086a 0x107c2a340f781ee) (w 0x14c02b800881fb 0x15e00186c680a7 0x7345b880130fed 0x1f208bc7a70f7e))))) (q (q (q (q (w 0xe9c05a407d8b16 0x4462c88110816b 0x48e2c8853b0035 0x1644091802105cd) (w 0x48e1d380818102 0x1b1436480490d8d 0x1b34024c3eb045a 0xfe41fa83fb0c86)) (q (w 0x1b2c0018901018e 0x164c04f8038818f 0x161c01983fb081e 0x48c06386c08073) (w 0x21f204fc3c5016a 0x31e1e2858d074e 0x1f74447832b0585 0x25142684125893a))) (q (q (w 0x494110832b061a 0xf14040412588c6 0x2d0c3814081874e 0x1964392811b01b2) (w 0x93409240d9845a 0x1afc0ce87e9048e 0x496116811b8d92 0x1adc23c81070901)) (q (w 0x2d443ee80eb049a 0x1b24231819d0fd2 0x1f52075c22d011a 0x494075827714f2) (w 0xfe41fa82e70d8e 0xe9c001837b07d6 0xdec5a1811a81d7 0x1b1c07583a7045a)))) (q (q (q (w 0x36436240eb8006 0xe9c00180eb0092 0xe9c00180388093 0x3662c3801e8073) (w 0x1241d380eb8d9a 0xf241e383c50102 0x12604f80c70d96 0x1494040c0ab0d79)) (q (w 0xc36386c91006 0x27e09183a70a1a 0x48c04f80390d99 0xf1406386cb0092) (w 0x12624e81768073 0x18e1fa83f900c5 0x276a026c26b0099 0x7c4026409f8fa2))) (q (q (w 0x17c3e1404d84d6 0xeda02fc3a70b1a 0x92c04f8165016e 0x31e11681ad0a56) (w 0x263c148852f1479 0x13942f6866b0d52 0x2f404f85a30b56 0x258205ec22d035a)) (q (w 0x1ca405e808307ba 0x2041a88003018e 0x1b12040c50d0a4a 0xfac3b7828d119a) (w 0x23e434e876116a2 0x1b2404086ca8107 0x4042c380b88103 0x17c04083510006)))))) (q (q (q (q (q (w 0x1c32040c039074e 0x169438940b98b4a 0x200c2d286ec817b 0x149405580b9017a) (w 0xe4365850d0006 0x2e6040805f074e 0xe405c85a50e1d 0x39c040805f0d96)) (q (w 0x18a02fc6bf074e 0x2402023c3f9008e 0x6e00d804707ba 0x196411680830e45) (w 0x1c36586c90d8e 0xe9c28680390036 0x1b0200dc00300be 0x2d4023c6cb0b4a))) (q (q (w 0xfa00dc01b0072 0x161c089879f02da 0x17c00d800307f6 0x15d404a401b874e) (w 0x160202fc24b1006 0x1761b4826300ba 0x179c04f87b709ce 0x17c389873f011a)) (q (w 0x2ac3c74063845a 0x172041c6ed0103 0x16ac04681c909de 0x23e435187830d52) (w 0x20c00386cb045a 0x17404086f880bb 0x19c00386cb00c6 0xea428680030072)))) (q (q (q (w 0x1763ae86c90036 0xea413e834300b1 0x14341d4800680b3 0xfac40282a280c7) (w 0x1d8402b8b5100b2 0x1b2c11688f90d3a 0xea4584803f00c6 0x18e32c86c480b3)) (q (w 0xe402c80b50d96 0x1b34364801b00ba 0x1642c3801c80b3 0x76088801b8036) (w 0x6c00e807d008d 0xfbc593401b8072 0xfbc0b1401d852e 0x4fa01cc52b052e))) (q (q (w 0x2cbc431811701ba 0x7240e680730362 0x23411680ef044e 0x11e16f85f70692) (w 0x67451d80cf0d09 0x94407f85ea80b3 0x1cda02ec1950152 0x177c14b87430bba)) (q (w 0x1de4116880b088a 0x23e41e5854880cf 0x1f942af407d8a56 0x24b43eb8a128103) (w 0x1ce40b485f68107 0x1a9431a86b31746 0x241a04ac22d0c02 0x58204fc2610f1a))))) (q (q (q (q (w 0x13dc01140b588c2 0x3b2011c29f09e6 0x161c01b40b98a1e 0x8dc05680cc806f) (w 0x21742808882815b 0x2f61d7827905ba 0x2b2063c27b01c1 0x1dac2b9843100a6)) (q (w 0x11428f80b109ee 0x16341f180230492 0x14e404c83ad07d2 0xfc28783cc808b) (w 0x1b0436580450b52 0xfe00d86c30ef2 0x132c00681a50c11 0xa4c24e852b0f5e))) (q (q (w 0xc5c1f783ed08c2 0x3634086150d3a 0xb6404782a71335 0x9e40498055017a) (w 0x1c6a022c3af0006 0x6c38b880301b2 0xfc1ee83ad0006 0x1561f986cc80a7)) (q (w 0xfc1d680571006 0x934123802e811f 0x6c05c86ee805f 0x2cf45aa85c48127) (w 0x1324343844b01f2 0x3435287bd0ec2 0x1274230829300fa 0xca418b83ef07da)))) (q (q (q (w 0x1b3418b83eb0822 0xf74116809300ae 0xfc1d6808f06be 0x361d683dd01b2) (w 0x23c00680b90dd5 0x2284394400d875a 0x23e00d86c280fb 0xfac208832900b1)) (q (w 0x1964366849d062e 0xf7406c835f07ba 0x1afc001860b075a 0x3401f808f00ae) (w 0x1c740418728801b 0x16440186cc80b3 0xc0d680530152 0x1141d683f3045a))) (q (q (w 0xfc006801b0a86 0x19a406f802e80a7 0x1bc437c86f7007a 0xfcc11680530de6) (w 0xc00d80fb008a 0x341d6803f0a86 0x6c06380628037 0xf741d6800d007e)) (q (w 0x2a4033400d8d92 0xf1c1e4805f0037 0x34360402f8b4a 0xc01786bc807b) (w 0x13b433785bc805f 0x48402381c9012a 0xf1c1e4808d045a 0x14ac00e849d0b4a)))))))) (q (q (q (q (q (q (w 0x2a3c366401d8692 0x15c00e80ab0a1e 0x3401e8057005e 0x6a017c08f007e) (w 0x6e2d283c70792 0x2bd4195849f05a5 0xa4c3a988430146 0xf1c05386bf011a)) (q (w 0x1b042d28349011a 0xfc006808f00ae 0xbe001802f0c16 0x7c19c83fd00e1) (w 0x15c00e86c0803f 0x7601f800d011e 0xf61d883f30e25 0xf42d283c501d5))) (q (q (w 0xec401f800d003a 0x19fa006c6c9005e 0x1b0400683ad07ba 0x1de4116802a803b) (w 0xae00e808f0d7a 0x179c3c4801b004d 0x1de4046880b0152 0x74047802b0d7a)) (q (w 0x143c05585208037 0x9e00685910036 0x1b2c2d4890d0df5 0x25c06b402b8ef2) (w 0x16ac03b86b501a6 0x18f432f86030ba6 0x213c398822d0c8a 0x28c23283490ef2)))) (q (q (q (w 0x15c3a98843014e 0x13c00e8349011a 0x202017c027011e 0xf61f784a9052e) (w 0x3435f859108e5 0x8b42cd83c5005e 0x23c00e8779011a 0x12d436b402f8d9a)) (q (w 0x121c030403f823e 0x45401f82e707c2 0xbc2c286c5068a 0x13ac02b884304c6) (w 0x23c006801d011a 0xa2a00ec01b004e 0x3400e802f0b0a 0xae2006c01b0a1e))) (q (q (w 0x1bea00dc2d7095a 0x130200ec6fd0ef2 0x3403c40278306 0xfe0068004805f) (w 0x154a022c00d00b5 0x3429c85a90196 0x340168520808f 0x11e02386ca80a7)) (q (w 0x240a02bc49d029d 0x3fc5b940598672 0x1b0a02dc1ef03d6 0x2ca02fc00d00f2) (w 0x5e4016804500fe 0x4ca030c3ad001a 0x13dc031c00d07ba 0xd44448a7880cf))))) (q (q (q (q (w 0x16201ac00d04f2 0x1d541f5807f028e 0x17c1d6800d008e 0x424018807c808f) (w 0x17c02380610006 0xcc2c3801e8063 0x11c001803500fa 0xeb4030805f0062)) (q (w 0x1600680050d7a 0x4ea018c46300ad 0x1274018810508c6 0x1d2441d80c2806b) (w 0x322023c00d0efa 0x2941a5405781ee 0x26c35185b90f06 0x1402b40598a96))) (q (q (w 0x41405f4057801a 0xb402b40618496 0x32202bc00d02f2 0x340654071801a) (w 0x1e600680e280ef 0x40a03fc00d01e1 0x340854081801a 0x23e0068118811b)) (q (w 0x472049c00d021d 0x340964095801a 0x26600680c0812f 0xb204dc00d0255) (w 0x340bc402d801a 0x3600680ae8147 0x29604781450051 0x180c2fa80f504c1)))) (q (q (q (w 0xb7c03481370d6e 0x41425584a90bee 0x1a61e483c70496 0x1b9c11280d1008d) (w 0x17c43a485d10a96 0x56407e40478bda 0x17443a48acb0c02 0x23436540a78b9a)) (q (w 0x29c12f8886811b 0x2dc27781b300b2 0x14ac12581ef0fb6 0x29e016890c80b3) (w 0x2e343be80650015 0x9040f7829b0bda 0x24c029400b8152 0x28c0028591005a))) (q (q (w 0x2a400a4065814e 0x92c09a8709020a 0xf4082800a802b 0x92c36183490157) (w 0x1d52056c2bb0a56 0xc05687170c92 0x2340028423002a 0x1c2200ac0651422)) (q (w 0x11c02c40ad82ae 0x53c25584a900d2 0x14ac21186fd08ca 0x11e00280ad020a) (w 0x11c1a480890155 0x92c0028423015a 0x5400186c70a56 0x56508808d00ca)))))) (q (q (q (q (q (w 0x1afa023c3b100a9 0x1b0c02ac6c70112 0x194023800300b3 0x563648a11002a) (w 0x11e28683a70089 0x3ca00ac0150d79 0x1334298815109a2 0xc42fd86811476)) (q (w 0x92c030849d08ae 0x284a030c46d033a 0x8a410985bb00ea 0x1963ce82df0366) (w 0x11c00a80350d8d 0x16340a240698006 0x149c27a8029011e 0x1bec1d8802d008a))) (q (q (w 0x292014c0a3000a 0x28c016804509ea 0x64405d40458762 0x92c45f800b00eb) (w 0x1c041a48225007a 0xb402286fd00ae 0x3c2a1852b0006 0x130c21180a30052)) (q (w 0x4d2005c069002a 0x12a014c005006a 0x8bc00885ed0b6a 0xfbc5a18041078a) (w 0x2a43aa83eb07da 0x5ec12584230762 0xa4007852b0062 0x4603480150016)))) (q (q (q (w 0xc400880030e01 0x2c014800f0a56 0x282005c01500d2 0x460548087171a) (w 0x22fc12580750279 0xb40bd849d08c2 0xa405a86c68053 0x894029858d0d96)) (q (w 0xc01680570126 0x1a400a80050146 0x192014c00b0576 0x1d24565881f02d2) (w 0x17ec2fe84a50e8e 0x92c2958b49013e 0x1840214035833a 0xa400184230d96))) (q (q (w 0x1400a80690016 0xcb4045804c8083 0x8a411787750792 0xd400885eb0f6a) (w 0x174125819d0eaa 0x11b402784cf0152 0x104044870d11ae 0x108c01480030d86)) (q (w 0x2c0348015000a 0xb454886cc800b 0x14366400b800a 0x2a7c02c875d000b) (w 0x2c00285870a12 0x1601f86bd0006 0x34038400b8d8a 0x522004c09b0012))))) (q (q (w 0x149a006c49d020a 0x16841b64011805a 0x11ec59f40158efa 0x1b2450886c28053) (w 0x7bc2218906806b 0x1063a387610852 0x17dc13085db033d 0x197430989410f6a)) (q (w 0x1042fd869d0c5e 0x2a4005841d010a 0xfbc1a4852b0496 0x10e01a875507da) (w 0x11621f843d0481 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,216055242866692),(1,231),(2,229),(3,16980558040),(4,846777894814400552),(5,100),(6,4685981958661636284457),(7,14362312789),(8,17181638696),(10,8458074321168365878515876636426246),(11,17181958345),(12,2089161),(13,69521204585165703364550852),(14,963886881912619080),(15,140754602901720),(16,17181638861),(17,77380587588822435559547081),(19,1144045712428351665),(20,14020088513049668526157),(21,1085468673588256840),(22,1515560),(23,1761493),(24,4686022496006084943913),(25,17114726619),(26,917590),(27,17114505417),(28,38388006967746293205229647),(29,37783433377473435775156301),(30,4686022490507453284431),(31,183),(32,1022576860456646808564897603606),(33,314474553042888650488826748968),(34,33551565774480034683666487),(35,1761320),(36,314473646385435442613838282814),(40,3800484190580992712726),(42,1035937871296913449),(45,122112945041656662987186198),(47,1744982),(49,14497259730),(51,16577659093),(53,42540448221151261524202161870651097289),(54,11437445230550092996630),(55,13208377720165357707305),(57,4169369527510876241969),(59,12685090965),(60,1499315),(61,222855504344242882754292277269),(62,76775275948592059533156393),(63,2097335),(64,2072826),(65,314474553079768604195850436630),(66,38387896246749454301323311),(68,463918595274367017),(72,4685864854624353722423),(74,12617973907),(75,1769655),(76,1515703),(78,119997324857331061931450372),(83,16174882856),(98,69288544861295081010345010651770241068),(114,334868425006228196368845110416308288430103),(116,3800484190580992712759),(134,4685968444562810036279),(147,38388006967746293205286953),(154,14227914836),(156,4685981958111746252841),(166,217707194990636),(172,14020966716627682312237),(173,139103523487817),(174,15237573608719084118071),(175,77380587534777040806412476),(179,38388006850642805208309801),(210,1711436586065436741),(290,222105577119788),(301,13245334270803194994789),(307,107599010100150317097787465),(332,108203546837467422882717769),(335,140753998880969),(360,31133160660864922755940356),(376,16980189368),(385,140753663410269),(422,37783433323421443952320585),(423,4501446954581060010003),(434,572025879401029680),(474,140749837221942),(491,31133566511758590756855849),(668,16980287636),(702,12214525975),(705,115154353777909426801123369),(715,1783494178157273166),(716,218254266122244),(718,222652312633348),(724,16980287672),(727,30528587061584316315541524),(734,108203546837467422681391177),(762,3547447),(769,3547457),(770,108202661339699891323461673),(777,1711436586065633325),(799,3449175),(806,1080989268317118505),(822,3449191),(823,3481959),(841,9371972920119111884869),(845,3837386685926659776553),(884,32644797613767974040444964),(925,3416421),(930,257517825333530544712203034632),(932,3416445),(938,572025878461734967),(942,2089175),(947,38388006967746293205008432),(956,8322211925),(958,3416405),(968,17114734793),(969,77380550699847784177729733),(972,314474553079809160784839688240),(973,38387564223370526038982704),(986,38388006886672702141603886),(1005,1396185707164614694),(1009,38388006967745190941876272),(1032,8855464076159572877366),(1047,8412616117598292582454),(1057,31133049971391631775309844),(1059,267426484283635815526437519368),(1072,135254226051256),(1079,1720444885033271351),(1117,279807698323500495343442067494),(1126,4686036006804967432262),(1130,8855473099851636269140),(1131,1035945576267300947),(1132,8855401035659521876039),(1134,13134644792563942072388),(1164,1396163717401862163),(1168,108202698242202934377373737),(1189,10920940921525859852293),(1196,37783433336941040001228877),(1216,17114734808),(1226,1531279404817883141),(1252,1153054011597332656),(1259,1540278906820018231),(1283,1720444884832075831),(1289,1396185707164614678),(1333,17181884629),(1352,2089144),(1380,1396163716931960851),(1387,38386900045993434027507756),(1400,314465485176778209904411656236),(1407,30830929165428868883472390),(1408,14093884498193834369086),(1434,10920940921525658525704),(1451,1787968085936906244),(1467,208915598770235),(1485,14093884496544566591535),(1487,309513120556767426532935393301),(1488,126034354081518715711144013)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753252 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x1adc56b85f500d9 0xa40228a07021a 0x1074020869d0c26 0x2c295824b0152) (w 0x10c01a87550692 0x2e844ca82d08053 0xd3c0f785ed0efa 0x107422f869b020a)) (q (w 0xaa020c3490152 0xb41bd86cb02b6 0x144375402b800a 0x10e03f83b50dda) (w 0x10c36080290d8d 0xb4001800b0afa 0x1fc00883ad014e 0x4601a802b0b22))) (q (q (w 0x21ba014c00502b5 0x5643ed826715e2 0x17d439d87490d66 0x19cc335866f0c06) (w 0x10743028105010a 0x14ac2358035026a 0xa7a015c24b0016 0x10e1d6859100ce)) (q (w 0x10c35e800300a9 0x1b2a021c011006a 0x164428f84f30102 0x9c4e440458762) (w 0xb8400d82fd0f26 0xd04022854300d6 0xd41bd855d0762 0x1402185910006)))) (q (q (q (w 0x1b2c014801c8037 0xfb41818040803b 0x1bec380875507d6 0x14ac00885910006) (w 0x9e12580350016 0xfb40b3834d00f5 0x2443aa88d70b5e 0x2c01380890056)) (q (w 0x7429580110006 0xd41bd80430036 0xd3401e8b9e804f 0xd2402883d71086) (w 0x1bb437586f3105e 0x6c00e852b004e 0xd41bd800b0086 0x4600280110006))) (q (q (w 0x1b24008859100fd 0x1c74006c00d0023 0x4d200dc0050de2 0x1b2a006c6ed001a) (w 0x1e1d3850d000e 0x4437880310e39 0x252c04e4027800a 0x53406285ed0b9a)) (q (w 0xbc25284a311aa 0x92c3f18799045e 0x11c41b284690986 0x9c35e8011033a) (w 0x1c2958003008e 0x6a003c6c3007e 0xc38e801108c6 0x19c430401b800a))))) (q (q (q (q (w 0x284c27685bd0dfe 0x1ac42fa866d0152 0x16a43658b010d6e 0x92c38e801b005a) (w 0x443788003075a 0x2013c005000e 0x2374215862b0026 0x17d439d832f1232)) (q (w 0x12435b86af12b2 0x11c4295824b140e 0xa6420e849d0072 0x44466829b04b6) (w 0x13dc2924001800e 0x2009c3ad00c6 0xb4009400188b6 0x1dc011815e8027))) (q (q (w 0x130c1d685390b1a 0x16a400283db0022 0x4409c86c68047 0x6943da40298006) (w 0x49c3b3858300de 0x127420e825b0f36 0xc014802b8de6 0x1b2c01384710a56)) (q (w 0x1c008819d0046 0x400840138026 0x1b2c178801c8003 0x76016800706f6) (w 0x119c31f8aff13ad 0x2e6c01287990d62 0x2540048073094a 0x4411282290f6a)))) (q (q (q (w 0xfbc000824b0a56 0x26003875507da 0x1f8c04181b300e5 0xec1f783ed0012) (w 0x438688d70eaa 0x1c1bd80a90016 0x14ac01680030022 0x6009801d0d7a)) (q (w 0x1abc437803b15ad 0x8bc25284a3018a 0x14ac0ce802a8013 0x11a4006877908e2) (w 0x6c00880070026 0x1e6200ec0030002 0x7412587e30012 0xd24295847106ca))) (q (q (w 0x6c234800d0ef2 0x440098001033a 0x1b34000c03f000e 0x145488722800f) (w 0x2a4400340098002 0x161c535400d805a 0xc38e40118a12 0x14006846908c6)) (q (w 0x6e00887068027 0x1baa00ec037000d 0x7400d4023807e 0x1b0a00dc6c10002) (w 0x17c00087130eba 0x9604b86f8803b 0xc00883ad00fa 0x74360800d0002)))))) (q (q (q (q (w 0xd7c008c01b0576 0x4bc5ab89208037 0x17b42e6866b1592 0x35406d80c5029a) (w 0x22ec250849f0dd2 0x4c238841d020a 0x1a72009c011001a 0x10740098b7702ba)) (q (w 0x34238819d0692 0x1d7400340138022 0x1bfa013c6c3003b 0x1c742c38089002e) (w 0x1401380030e46 0x1aa014c001001a 0xc1d889810042 0x164400e800f0a86))) (q (q (w 0x6e002801b0022 0x1afa010c0e90021 0x9c01480210036 0x3c009872c8037) (w 0x6c014801d004e 0x9a010c0110002 0xa400e800f0026 0xec400f40138022)) (q (w 0xcc34d801311b2 0x117c00d80210b0e 0x340148027003a 0x2cd4122805a8027) (w 0x165c00a85ed0b9a 0xa3c14a859d0b32 0x16bc3a280870116 0x3c134846b009e)))) (q (q (q (w 0x2a4014801d0692 0x56008800d004e 0x161c00a80170e01 0x400180130e52) (w 0xec43c880248027 0xa4c07240158002 0x1e4287809900a2 0x3437c87070d26)) (q (w 0x600280010022 0x2c13480b71085 0x1afc008800d004e 0x8a00bc013002a) (w 0x2c00a801700a2 0x2e00880270026 0x22003c019000d 0x2600286f10132))) (q (q (w 0x2044149804f108d 0x161c03f86eb105e 0x1934004841d0002 0x74007800b000e) (w 0x140068013004e 0xfc37940018022 0x180130002 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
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
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h16 h28 h32 h44 h58 h59 h64 h76 h79 h116 h122 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u15 := (R u32 (R u16 (R u12 Z783 12) 16) 32)
  have u14 := (R u32 (R u16 (R u12 Z789 12) 16) 32)
  have u8 := (R u32 (R u16 (R u12 Z794 12) 16) 32)
  have u48 := (R u32 (R u16 (R u12 Z796 12) 16) 32)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u72 := (R (R (R Z3897 u8 8) u15 15) u79 79)
  have u78 := (R (R (R Z3940 u14 14) u15 15) u79 79)
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u112 := (R (R (R Z3972 u15 15) u48 48) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u124 := (R (R (R Z3978 u15 15) u60 60) u79 79)
  have good : Claims4 f s2753252 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1390,Z2425,Z3617⟩,⟨Z455,Z1756,(R Z2777 u53 53),Z3826⟩,⟨Z943,(R u101 Z1939 101),(R u121 Z2942 121),Z4107⟩,⟨(R u85 Z1157 85),(R (R Z2191 u44 44) u59 59),Z3292,(R u85 Z1157 85)⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1493 85),(R u121 Z2516 121),Z3663⟩,⟨(R u12 Z515 12),(R Z1791 u33 33),Z2813,Z3875⟩,⟨Z982,(R u101 Z1996 101),(R u124 (R (R Z3100 u116 116) u122 122) 124),Z4146⟩,⟨(R u72 Z1214 72),Z2251,Z3328,(R u72 Z1214 72)⟩⟩,⟨⟨(R u65 Z130 65),(R Z1548 u96 96),Z2604,Z3721⟩,⟨(R u78 Z714 78),Z1828,(R Z2858 u117 117),(R (R Z3970 u15 15) u79 79)⟩,⟨(R Z1037 u116 116),(R u112 Z2054 112),(R Z3155 u117 117),(R Z1037 u116 116)⟩,⟨(R u121 Z1277 121),(R u101 Z2320 101),Z3496,(R u121 Z1277 121)⟩⟩,⟨⟨(R u78 (R u72 Z288 72) 78),(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2653,Z3778⟩,⟨Z903,(R u101 Z1889 101),(R Z2910 u116 116),Z4042⟩,⟨(R u85 Z1103 85),Z2135,(R (R Z3233 u59 59) u64 64),(R u85 Z1103 85)⟩,⟨(R Z1339 u122 122),(R u112 (R u78 Z2370 78) 112),Z3564,(R Z1339 u122 122)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1422,(R u112 Z2469 112),Z3635⟩,⟨Z469,(R Z1761 u97 97),Z2792,Z3830⟩,⟨Z954,(R u37 Z1960 37),(R u124 (R u121 Z3026 121) 124),Z4114⟩,⟨(R u85 Z1168 85),Z2197,(R u112 Z3298 112),(R u85 Z1168 85)⟩⟩,⟨⟨(R u1 Z92 1),(R u32 Z1504 32),(R Z2562 u58 58),Z3680⟩,⟨(R u12 Z522 12),Z1799,Z2823,Z3879⟩,⟨Z992,Z2011,Z3105,Z4153⟩,⟨(R Z1230 u96 96),(R u124 Z2257 124),Z3337,(R Z1230 u96 96)⟩⟩,⟨⟨Z151,(R u32 Z1558 32),(R Z2618 u59 59),Z3745⟩,⟨(R (R u78 Z719 78) u80 80),(R Z1843 u44 44),Z2869,(R (R Z3977 u15 15) u79 79)⟩,⟨(R Z1041 u116 116),(R u57 Z2067 57),(R (R Z3180 u58 58) u64 64),(R Z1041 u116 116)⟩,⟨(R (R Z1311 u28 28) u58 58),Z2346,Z3506,(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z1726,Z2660,Z3784⟩,⟨Z920,(R u37 Z1906 37),(R u57 Z2925 57),Z4049⟩,⟨(R u85 Z1108 85),(R Z2142 u58 58),Z3240,(R u85 Z1108 85)⟩,⟨(R (R Z1363 u28 28) u59 59),(R u78 Z2374 78),Z3570,(R (R Z1363 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z1441 u76 76) u96 96),(R u112 (R Z2483 u80 80) 112),Z3649⟩,⟨(R u78 Z491 78),Z1771,Z2797,Z3840⟩,⟨Z967,(R u37 Z1971 37),(R u121 Z3036 121),Z4122⟩,⟨Z1182,Z2211,(R u124 (R u112 Z3307 112) 124),Z1182⟩⟩,⟨⟨(R u65 Z116 65),Z1518,Z2586,Z3708⟩,⟨Z558,Z1810,Z2838,Z3883⟩,⟨(R Z1015 u28 28),(R (R Z2035 u8 8) u48 48),(R u57 Z3117 57),(R Z1015 u28 28)⟩,⟨(R u57 Z1245 57),(R u124 (R u112 Z2266 112) 124),Z3359,(R u57 Z1245 57)⟩⟩,⟨⟨(R Z164 u8 8),Z1571,(R Z2642 u116 116),Z3756⟩,⟨Z883,Z1853,(R Z2884 u64 64),Z4023⟩,⟨(R u85 Z1062 85),(R u121 Z2093 121),Z3192,(R u85 Z1062 85)⟩,⟨Z1322,(R u112 Z2358 112),Z3512,Z1322⟩⟩,⟨⟨Z406,(R Z1735 u33 33),Z2764,Z3791⟩,⟨Z925,(R u37 Z1911 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4057⟩,⟨Z1129,(R Z2164 u122 122),Z3251,Z1129⟩,⟨(R Z1367 u59 59),(R (R Z2404 u15 15) u48 48),Z3577,(R Z1367 u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u85 Z1482 85),(R u112 (R Z2487 u80 80) 112),Z3654⟩,⟨(R u78 Z503 78),Z1783,(R Z2804 u117 117),Z3866⟩,⟨Z971,(R u101 Z1985 101),(R u121 Z3041 121),Z4129⟩,⟨(R u32 Z1193 32),Z2219,Z3321,(R u32 Z1193 32)⟩⟩,⟨⟨(R u65 Z126 65),(R u78 Z1543 78),(R (R Z2593 u116 116) u122 122),Z3715⟩,⟨(R u16 (R u12 Z570 12) 16),(R Z1817 u97 97),Z2850,(R (R Z3963 u15 15) u79 79)⟩,⟨Z1026,(R u112 (R u72 Z2046 72) 112),(R u121 Z3138 121),Z1026⟩,⟨(R u121 Z1265 121),(R u101 Z2304 101),Z3439,(R u121 Z1265 121)⟩⟩,⟨⟨(R u72 Z180 72),(R (R Z1603 u79 79) u96 96),Z2646,Z3773⟩,⟨Z898,(R Z1868 u116 116),Z2894,Z4030⟩,⟨(R u21 Z1080 21),(R u121 Z2106 121),(R Z3207 u122 122),(R u21 Z1080 21)⟩,⟨Z1331,(R u112 Z2366 112),Z3525,Z1331⟩⟩,⟨⟨(R u65 Z441 65),Z1752,Z2768,Z3820⟩,⟨(R Z932 u81 81),(R u101 Z1934 101),(R u121 Z2938 121),Z4064⟩,⟨(R u21 Z1140 21),(R Z2169 u122 122),Z3260,(R u21 Z1140 21)⟩,⟨Z1373,(R u112 Z2413 112),Z3613,Z1373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1391,(R u112 Z2462 112),Z3619⟩,⟨Z459,Z1757,(R Z2778 u53 53),Z3827⟩,⟨Z944,(R u101 Z1941 101),(R u121 Z2943 121),Z4110⟩,⟨(R u85 Z1159 85),(R (R Z2193 u44 44) u59 59),(R u112 Z3293 112),(R u85 Z1159 85)⟩⟩,⟨⟨(R u65 Z71 65),Z1496,Z2541,Z3665⟩,⟨(R u12 Z516 12),Z1796,Z2814,Z3876⟩,⟨(R Z983 u81 81),(R u101 Z1997 101),(R u124 (R Z3101 u122 122) 124),Z4147⟩,⟨Z1215,(R u124 Z2252 124),Z3331,Z1215⟩⟩,⟨⟨Z141,Z1553,Z2613,Z3722⟩,⟨(R u78 Z716 78),Z1831,Z2859,(R (R Z3971 u15 15) u79 79)⟩,⟨(R Z1038 u116 116),(R u112 (R u72 Z2055 72) 112),Z3158,(R Z1038 u116 116)⟩,⟨Z1288,(R u101 Z2322 101),Z3500,Z1288⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z1712,Z2654,Z3780⟩,⟨(R Z904 u17 17),(R u101 Z1891 101),(R Z2911 u116 116),Z4043⟩,⟨(R u85 Z1104 85),(R (R Z2138 u44 44) u58 58),(R (R Z3234 u59 59) u64 64),(R u85 Z1104 85)⟩,⟨(R Z1340 u122 122),(R u112 (R u78 Z2371 78) 112),Z3566,(R Z1340 u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u124 Z1424 124),(R u112 Z2472 112),Z3637⟩,⟨(R u12 Z474 12),(R Z1763 u97 97),Z2794,Z3832⟩,⟨Z956,(R u37 Z1961 37),(R u124 (R u121 Z3027 121) 124),Z4116⟩,⟨(R u85 Z1169 85),Z2200,(R u124 Z3301 124),(R u85 Z1169 85)⟩⟩,⟨⟨(R u1 Z102 1),(R u32 Z1511 32),(R Z2563 u58 58),Z3690⟩,⟨Z528,Z1800,Z2824,Z3880⟩,⟨(R Z1011 u28 28),Z2017,(R u57 Z3106 57),Z4163⟩,⟨Z1235,(R u112 Z2260 112),Z3339,Z1235⟩⟩,⟨⟨(R u12 Z155 12),(R u32 Z1560 32),(R Z2619 u59 59),Z3746⟩,⟨(R (R u78 Z721 78) u80 80),(R Z1844 u44 44),(R Z2880 u64 64),(R (R Z3979 u15 15) u79 79)⟩,⟨(R u21 Z1050 21),(R u57 Z2070 57),(R (R Z3181 u58 58) u64 64),(R u21 Z1050 21)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z2351 u14 14) u48 48),Z3508,(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨(R u72 Z402 72),Z1727,Z2663,Z3786⟩,⟨Z922,(R u37 Z1907 37),(R u57 Z2926 57),Z4053⟩,⟨(R u85 Z1109 85),(R (R Z2143 u44 44) u58 58),Z3242,(R u85 Z1109 85)⟩,⟨(R (R Z1364 u28 28) u59 59),Z2382,Z3572,(R (R Z1364 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1470,(R u112 (R Z2484 u80 80) 112),Z3651⟩,⟨(R u78 Z492 78),Z1773,Z2798,Z3841⟩,⟨Z968,(R u37 Z1972 37),(R u121 Z3037 121),Z4123⟩,⟨(R u32 Z1187 32),Z2215,Z3317,(R u32 Z1187 32)⟩⟩,⟨⟨(R u65 Z117 65),(R u78 Z1532 78),(R (R Z2588 u116 116) u122 122),Z3710⟩,⟨(R (R Z559 u76 76) u79 79),Z1811,Z2839,Z3884⟩,⟨Z1017,(R u112 Z2042 112),(R u57 Z3118 57),Z1017⟩,⟨(R u57 Z1248 57),(R u37 Z2278 37),Z3432,(R u57 Z1248 57)⟩⟩,⟨⟨(R u72 Z173 72),Z1592,(R Z2643 u116 116),Z3757⟩,⟨Z894,Z1855,(R Z2885 u64 64),Z4024⟩,⟨(R u85 Z1066 85),(R u121 Z2096 121),Z3193,(R u85 Z1066 85)⟩,⟨Z1325,(R u112 (R u78 Z2359 78) 112),Z3515,Z1325⟩⟩,⟨⟨(R u1 Z408 1),(R Z1737 u33 33),Z2765,Z3792⟩,⟨Z927,(R u37 Z1913 37),(R u121 Z2935 121),Z4058⟩,⟨(R u21 Z1130 21),(R Z2166 u122 122),Z3252,(R u21 Z1130 21)⟩,⟨Z1369,(R (R Z2406 u15 15) u48 48),Z3578,Z1369⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u85 Z1487 85),Z2488,Z3656⟩,⟨(R u78 Z504 78),Z1785,Z2806,Z3868⟩,⟨Z972,(R u101 Z1986 101),(R u124 Z3088 124),Z4132⟩,⟨(R u32 Z1197 32),Z2220,Z3322,(R u32 Z1197 32)⟩⟩,⟨⟨(R u65 Z127 65),Z1544,Z2594,Z3716⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),Z1818,Z2851,(R (R Z3964 u15 15) u79 79)⟩,⟨Z1029,(R u112 Z2048 112),(R u121 Z3143 121),Z1029⟩,⟨(R u121 Z1268 121),(R u101 Z2307 101),Z3449,(R u121 Z1268 121)⟩⟩,⟨⟨Z183,(R u32 Z1608 32),Z2648,Z3774⟩,⟨Z899,(R Z1869 u116 116),Z2900,Z4033⟩,⟨(R u21 Z1081 21),(R u121 Z2109 121),(R Z3210 u122 122),(R u21 Z1081 21)⟩,⟨(R Z1336 u122 122),(R u112 Z2367 112),Z3550,(R Z1336 u122 122)⟩⟩,⟨⟨(R u65 Z443 65),Z1753,Z2770,Z3823⟩,⟨(R Z934 u81 81),(R u101 Z1936 101),(R u121 Z2939 121),Z4103⟩,⟨(R u21 Z1142 21),Z2170,Z3261,(R u21 Z1142 21)⟩,⟨Z1375,(R u112 Z2414 112),Z3614,Z1375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1392,(R u112 Z2466 112),Z3620⟩,⟨(R u12 Z462 12),Z1758,Z2790,Z3828⟩,⟨Z945,Z1957,(R u121 Z2944 121),Z4112⟩,⟨(R u85 Z1166 85),(R (R Z2194 u44 44) u59 59),(R u124 Z3295 124),(R u85 Z1166 85)⟩⟩,⟨⟨Z88,Z1500,Z2548,Z3668⟩,⟨(R u12 Z520 12),Z1797,Z2815,Z3877⟩,⟨Z989,(R u101 Z1998 101),(R u124 (R (R Z3102 u116 116) u122 122) 124),Z4150⟩,⟨(R u72 Z1220 72),(R u112 Z2254 112),Z3333,(R u72 Z1220 72)⟩⟩,⟨⟨(R u12 Z149 12),(R u32 Z1554 32),(R Z2615 u59 59),Z3724⟩,⟨(R u78 Z717 78),(R Z1839 u44 44),Z2862,(R (R Z3973 u15 15) u79 79)⟩,⟨(R Z1039 u116 116),(R u112 (R u72 Z2057 72) 112),Z3166,(R Z1039 u116 116)⟩,⟨Z1296,Z2329,Z3501,Z1296⟩⟩,⟨⟨(R u72 Z391 72),Z1723,Z2657,Z3782⟩,⟨(R Z906 u17 17),(R u101 Z1895 101),(R u57 Z2923 57),Z4046⟩,⟨(R u85 Z1106 85),(R (R Z2140 u44 44) u58 58),(R (R Z3236 u59 59) u64 64),(R u85 Z1106 85)⟩,⟨Z1341,Z2372,Z3568,Z1341⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u124 Z1429 124),(R u112 Z2473 112),Z3641⟩,⟨(R u12 Z475 12),Z1765,Z2795,Z3833⟩,⟨(R Z957 u17 17),(R u37 Z1969 37),(R u124 (R u121 Z3028 121) 124),Z4117⟩,⟨(R u85 Z1170 85),Z2201,(R u124 (R u112 Z3302 112) 124),(R u85 Z1170 85)⟩⟩,⟨⟨(R u1 Z103 1),(R u32 Z1513 32),(R Z2565 u58 58),Z3696⟩,⟨Z532,Z1801,(R Z2829 u53 53),Z3881⟩,⟨(R Z1013 u28 28),Z2023,(R u57 Z3111 57),Z4164⟩,⟨(R u57 Z1239 57),(R u124 (R u112 Z2261 112) 124),Z3341,(R u57 Z1239 57)⟩⟩,⟨⟨(R u12 Z156 12),(R u32 Z1562 32),Z2639,Z3749⟩,⟨(R u78 Z722 78),Z1845,(R Z2881 u64 64),(R (R Z3980 u15 15) u79 79)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u57 Z2074 57),(R Z3183 u58 58),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R Z1314 u28 28) u58 58),(R (R Z2353 u14 14) u48 48),Z3509,(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨(R (R u72 Z403 72) u80 80),Z1729,Z2666,Z3787⟩,⟨Z923,(R u37 Z1908 37),(R u57 Z2927 57),Z4054⟩,⟨(R u85 Z1111 85),Z2152,Z3245,(R u85 Z1111 85)⟩,⟨(R (R Z1365 u28 28) u59 59),Z2394,Z3574,(R (R Z1365 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u85 Z1475 85),(R u112 (R Z2485 u80 80) 112),Z3652⟩,⟨Z495,Z1774,(R Z2802 u117 117),Z3854⟩,⟨Z969,(R u37 Z1974 37),(R u121 Z3039 121),Z4125⟩,⟨Z1189,Z2217,Z3318,Z1189⟩⟩,⟨⟨(R u65 Z118 65),Z1533,(R (R Z2589 u116 116) u122 122),Z3712⟩,⟨(R (R Z560 u76 76) u79 79),(R Z1813 u97 97),Z2840,Z3885⟩,⟨Z1020,Z2043,(R u121 Z3132 121),Z1020⟩,⟨(R u57 Z1251 57),(R u37 Z2287 37),Z3433,(R u57 Z1251 57)⟩⟩,⟨⟨Z177,Z1597,(R Z2644 u116 116),Z3763⟩,⟨Z896,Z1859,Z2887,Z4026⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u121 Z2100 121),(R Z3205 u122 122),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨Z1326,(R u78 Z2362 78),Z3521,Z1326⟩⟩,⟨⟨(R u1 Z417 1),Z1749,Z2766,Z3816⟩,⟨Z929,(R u101 Z1932 101),(R u121 Z2936 121),Z4061⟩,⟨(R u21 Z1131 21),(R Z2167 u122 122),Z3258,(R u21 Z1131 21)⟩,⟨Z1370,(R u112 Z2409 112),Z3579,Z1370⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u85 Z1488 85),(R u57 Z2490 57),Z3658⟩,⟨Z505,(R Z1787 u33 33),Z2811,Z3873⟩,⟨Z980,(R u101 Z1987 101),(R u124 Z3097 124),Z4141⟩,⟨(R u32 Z1200 32),Z2221,Z3325,(R u32 Z1200 32)⟩⟩,⟨⟨(R u65 Z128 65),(R u78 Z1545 78),Z2600,Z3718⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z1822,(R Z2855 u117 117),(R (R Z3965 u15 15) u79 79)⟩,⟨Z1032,(R u112 Z2051 112),(R u121 Z3144 121),Z1032⟩,⟨(R u121 Z1271 121),(R u101 Z2310 101),Z3488,(R u121 Z1271 121)⟩⟩,⟨⟨(R u72 Z186 72),(R u32 (R u16 Z1609 16) 32),Z2650,Z3775⟩,⟨Z900,(R Z1870 u116 116),(R Z2906 u116 116),Z4034⟩,⟨(R u21 Z1083 21),(R Z2112 u97 97),Z3211,(R u21 Z1083 21)⟩,⟨(R Z1337 u122 122),(R u112 (R u78 Z2368 78) 112),Z3560,(R Z1337 u122 122)⟩⟩,⟨⟨(R u65 Z447 65),Z1754,Z2771,Z3824⟩,⟨Z936,(R u101 Z1937 101),(R u121 Z2940 121),Z4104⟩,⟨(R u21 Z1144 21),Z2181,Z3262,(R u21 Z1144 21)⟩,⟨Z1388,(R u112 Z2416 112),Z3615,Z1388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1393,(R u112 Z2467 112),Z3632⟩,⟨(R u12 Z463 12),(R Z1760 u97 97),Z2791,Z3829⟩,⟨Z946,(R u37 Z1959 37),(R (R u121 Z2945 121) u122 122),Z4113⟩,⟨(R u85 Z1167 85),(R (R Z2195 u44 44) u59 59),(R u124 (R u112 Z3296 112) 124),(R u85 Z1167 85)⟩⟩,⟨⟨(R u1 Z91 1),(R u32 Z1501 32),Z2560,Z3670⟩,⟨(R u12 Z521 12),Z1798,Z2816,Z3878⟩,⟨Z990,(R u101 Z2000 101),(R u124 (R (R Z3104 u116 116) u122 122) 124),Z4152⟩,⟨Z1221,(R u124 (R u112 Z2255 112) 124),Z3335,Z1221⟩⟩,⟨⟨(R u12 Z150 12),(R u32 Z1557 32),(R Z2616 u59 59),Z3742⟩,⟨(R (R u78 Z718 78) u80 80),(R Z1842 u44 44),Z2863,(R (R Z3974 u15 15) u79 79)⟩,⟨(R Z1040 u116 116),Z2064,(R (R Z3179 u58 58) u64 64),(R Z1040 u116 116)⟩,⟨(R (R Z1310 u28 28) u58 58),Z2335,Z3505,(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨(R (R u72 Z400 72) u80 80),Z1724,Z2659,Z3783⟩,⟨(R Z908 u17 17),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u57 Z2924 57),Z4048⟩,⟨(R u85 Z1107 85),(R (R Z2141 u44 44) u58 58),Z3239,(R u85 Z1107 85)⟩,⟨Z1352,(R u78 Z2373 78),Z3569,Z1352⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u124 Z1435 124),(R u112 Z2482 112),Z3645⟩,⟨Z479,Z1770,Z2796,Z3835⟩,⟨(R Z959 u17 17),(R u37 Z1970 37),(R u124 (R u121 Z3029 121) 124),Z4120⟩,⟨(R u85 Z1171 85),Z2205,(R u112 Z3304 112),(R u85 Z1171 85)⟩⟩,⟨⟨(R u1 Z104 1),(R u32 Z1515 32),(R Z2567 u58 58),Z3707⟩,⟨Z554,Z1808,Z2837,Z3882⟩,⟨(R Z1014 u28 28),(R (R Z2033 u8 8) u48 48),(R u57 Z3112 57),Z4167⟩,⟨(R u57 Z1242 57),(R u124 Z2263 124),Z3353,(R u57 Z1242 57)⟩⟩,⟨⟨(R u12 Z161 12),Z1566,(R Z2641 u116 116),Z3752⟩,⟨(R (R u78 Z723 78) u80 80),Z1848,Z2882,Z4022⟩,⟨(R u85 Z1060 85),(R u57 Z2080 57),(R (R Z3184 u58 58) u64 64),(R u85 Z1060 85)⟩,⟨Z1316,(R u112 Z2356 112),Z3510,Z1316⟩⟩,⟨⟨(R (R u72 Z404 72) u80 80),Z1732,Z2753,Z3789⟩,⟨Z924,(R u37 Z1910 37),(R u57 Z2928 57),Z4055⟩,⟨(R u85 Z1112 85),Z2154,Z3246,(R u85 Z1112 85)⟩,⟨(R (R Z1366 u28 28) u59 59),Z2399,Z3575,(R (R Z1366 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u85 Z1481 85),(R u112 (R Z2486 u80 80) 112),Z3653⟩,⟨(R u78 Z502 78),Z1782,(R Z2803 u117 117),Z3861⟩,⟨Z970,Z1983,(R u121 Z3040 121),Z4126⟩,⟨(R u32 Z1191 32),Z2218,Z3319,(R u32 Z1191 32)⟩⟩,⟨⟨(R u65 Z125 65),(R u78 Z1536 78),(R (R Z2591 u116 116) u122 122),Z3713⟩,⟨(R u16 (R u12 Z566 12) 16),(R Z1814 u97 97),Z2849,Z3886⟩,⟨Z1023,(R u112 Z2045 112),(R u121 Z3137 121),Z1023⟩,⟨(R Z1256 u17 17),(R u37 Z2290 37),Z3437,(R Z1256 u17 17)⟩⟩,⟨⟨(R u72 Z179 72),(R (R Z1600 u79 79) u96 96),(R Z2645 u116 116),Z3769⟩,⟨Z897,(R Z1865 u116 116),Z2893,Z4027⟩,⟨(R u21 Z1077 21),(R u121 Z2102 121),(R Z3206 u122 122),(R u21 Z1077 21)⟩,⟨Z1328,(R u78 Z2365 78),Z3524,Z1328⟩⟩,⟨⟨(R u65 Z434 65),Z1750,Z2767,Z3817⟩,⟨(R Z930 u81 81),(R u101 Z1933 101),(R u121 Z2937 121),Z4063⟩,⟨(R u21 Z1133 21),(R Z2168 u122 122),Z3259,(R u21 Z1133 21)⟩,⟨Z1372,(R u112 Z2411 112),Z3591,Z1372⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u85 Z1490 85),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3661⟩,⟨Z512,(R Z1788 u33 33),Z2812,Z3874⟩,⟨Z981,(R u101 Z1995 101),(R u124 (R (R Z3099 u116 116) u122 122) 124),Z4144⟩,⟨(R Z1205 u8 8),(R u112 Z2250 112),Z3327,(R Z1205 u8 8)⟩⟩,⟨⟨(R u65 Z129 65),(R u78 Z1546 78),Z2601,Z3719⟩,⟨(R (R Z670 u69 69) u79 79),Z1825,(R Z2856 u117 117),(R (R Z3969 u15 15) u79 79)⟩,⟨Z1036,(R u112 (R u72 Z2052 72) 112),(R u121 Z3150 121),Z1036⟩,⟨(R u121 Z1274 121),(R u101 Z2316 101),Z3495,(R u121 Z1274 121)⟩⟩,⟨⟨(R Z191 u76 76),(R u32 (R u16 Z1620 16) 32),Z2651,Z3776⟩,⟨Z901,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z2907 u116 116),Z4038⟩,⟨(R u21 Z1085 21),Z2117,(R (R Z3232 u59 59) u64 64),(R u21 Z1085 21)⟩,⟨(R Z1338 u122 122),(R u112 Z2369 112),Z3563,(R Z1338 u122 122)⟩⟩,⟨⟨(R u65 Z450 65),Z1755,(R Z2776 u53 53),Z3825⟩,⟨Z941,(R u101 Z1938 101),(R u121 Z2941 121),Z4106⟩,⟨(R u85 Z1156 85),Z2188,(R u124 Z3291 124),(R u85 Z1156 85)⟩,⟨Z1389,Z2420,Z3616,Z1389⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
