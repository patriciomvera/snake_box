import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2728273 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244397) (lf 57349) (lf 57349)) (lf 123708011454609) (lf 139100905906333) (lf 1144036915530088654)) (node (node (lf 84122371432583) (lf 15771861020) (lf 84122371432583) (lf 84122371432583)) (lf 97318121808009) (lf 1630403) (lf 68726792429613)) (node (node (lf 86321931657349) (lf 100067638165556) (lf 86321931657349) (lf 86321931657349)) (lf 35737416605737) (lf 14027448519) (lf 8389615707)) (node (node (lf 981886983818403986) (lf 126458199326806) (lf 981886983818403986) (lf 981886983818403986)) (lf 9076653868811560468630) (lf 14967087323) (lf 3211529))) (node (node (node (lf 1597575) (lf 92368640737296) (lf 1597575) (lf 1597575)) (lf 55528894308389) (lf 69823216705591) (lf 1153045214564843680)) (node (node (lf 918828891648401540) (lf 876574) (lf 918828891648401540) (lf 918828891648401540)) (lf 10994736881380318609442) (lf 118211393151111) (lf 69826438094895)) (node (node (lf 30238650343447) (lf 12214403126) (lf 30238650343447) (lf 30238650343447)) (lf 106114751733905) (lf 44535388905489) (lf 68727664771132)) (node (node (lf 103914654638229) (lf 15435915366) (lf 103914654638229) (lf 103914654638229)) (lf 1531963) (lf 68725987057693) (lf 3309861))) (node (node (node (lf 11074183301) (lf 10200834072) (lf 11074183301) (lf 11074183301)) (lf 8412490009117514285188) (lf 140200551833775) (lf 1892455)) (node (node (lf 7674638247921714299016) (lf 589859) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 7315234853) (lf 12175328519692063703106) (lf 17248919761)) (node (node (lf 100615582834823) (lf 12885778496) (lf 100615582834823) (lf 100615582834823)) (lf 6863008549520194945170) (lf 1761491) (lf 69826371108926)) (node (lf 1318945) (lf 35738222026781) (lf 16980353229) (lf 3309885))) (node (node (node (lf 11208417415) (lf 139648178307096) (lf 11208417415) (lf 11208417415)) (lf 127005338427527) (lf 106115557171361) (lf 843849)) (node (node (lf 15944596496403) (lf 17046683683) (lf 15944596496403) (lf 15944596496403)) (lf 4228243495) (lf 7315628109) (lf 2023603)) (node (node (lf 88520954912905) (lf 1597547) (lf 88520954912905) (lf 88520954912905)) (lf 846777897163456660) (lf 51682885648406) (lf 141304358772929)) (node (lf 53330676293661) (lf 95509714830349899919622172) (lf 52232909938719) (lf 3342667)))) (node (node (node (node (lf 155655) (lf 3244399) (lf 155655) (lf 155655)) (lf 1335331) (lf 9298010295745849426076) (lf 53332555735073)) (node (node (lf 92918464454789) (lf 1335326) (lf 92918464454789) (lf 92918464454789)) (lf 792726454291169416) (lf 15369609413) (lf 15906676941)) (node (node (lf 10268876933) (lf 12080185396) (lf 10268876933) (lf 10268876933)) (lf 106114751783081) (lf 14966972615) (lf 114248139091603012690067514)) (node (node (lf 33537319477269) (lf 139652339056726) (lf 33537319477269) (lf 33537319477269)) (lf 106115288719529) (lf 14967070931) (lf 3178773))) (node (node (node (lf 1089541) (lf 9664225296) (lf 1089541) (lf 1089541)) (lf 88255274378863047984037892) (lf 69823216672799) (lf 8634112179769926238370)) (node (node (lf 9961593105863934074886) (lf 11274616867) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 1925293) (lf 1035941177349128326) (lf 16040911023)) (node (node (lf 47832447000599) (lf 126456051843126) (lf 47832447000599) (lf 47832447000599)) (lf 1466419) (lf 15101206735) (lf 139104127525053)) (node (node (lf 8117414157133615939732) (lf 16912449643) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 4501284810151336230938) (lf 15101305051) (lf 3162411))) (node (node (node (lf 1543577607) (lf 100065759117336) (lf 1543577607) (lf 1543577607)) (lf 30239321546759) (lf 1581121) (lf 56631493189671)) (node (node (lf 1543675923) (lf 15033172003) (lf 1543675923) (lf 1543675923)) (lf 15906250925) (lf 1925325) (lf 130857723101360)) (node (node (lf 118209782145159) (lf 589891) (lf 118209782145159) (lf 118209782145159)) (lf 32988906012692) (lf 14430134419) (lf 140203773386943)) (node (lf 53328528793629) (lf 68723570860061) (lf 9298167940976811278492) (lf 3277119))) (node (node (node (lf 13745036271623) (lf 92369446043676) (lf 13745036271623) (lf 13745036271623)) (lf 8486322024707295297670) (lf 7121298999747529801888) (lf 598057)) (node (node (lf 29139004497941) (lf 105564391079976) (lf 29139004497941) (lf 29139004497941)) (lf 12819243183) (lf 14832738501) (lf 1859795)) (node (node (lf 828750302635278484) (lf 17046683715) (lf 828750302635278484) (lf 828750302635278484)) (lf 34088551858198) (lf 118211661586583) (lf 17248821441)) (node (lf 53330676293649) (lf 103916399665309) (lf 69825364418591) (lf 3227987)))) (node (node (node (node (lf 548883) (lf 3252619) (lf 548883) (lf 548883)) (lf 811043) (lf 69823350956091) (lf 53332622835744)) (node (node (lf 756683911430455428) (lf 12885426206) (lf 756683911430455428) (lf 756683911430455428)) (lf 368675) (lf 1630279) (lf 15906480301)) (node (node (lf 12147990677) (lf 126455917625396) (lf 12147990677) (lf 12147990677)) (lf 12953460911) (lf 14966972559) (lf 17114816731)) (node (node (lf 2213753419977885646860) (lf 15772418144) (lf 2213753419977885646860) (lf 2213753419977885646860)) (lf 106115288703129) (lf 16846119067) (lf 3326229))) (node (node (node (lf 4630683653) (lf 123154966773776) (lf 4630683653) (lf 4630683653)) (lf 99517145063557) (lf 96114251527134608856825886) (lf 486444291670442020)) (node (node (lf 26939175854089) (lf 12214255651) (lf 26939175854089) (lf 26939175854089)) (lf 1532067) (lf 5436416009) (lf 140203773452495)) (node (node (lf 30238650327047) (lf 139650191573046) (lf 30238650327047) (lf 30238650327047)) (lf 3959873587) (lf 123709085556881) (lf 1139548160517701820)) (node (node (lf 52229017165847) (lf 139654889193596) (lf 52229017165847) (lf 52229017165847)) (lf 16845873339) (lf 14832853149) (lf 3309867))) (node (node (node (lf 4765048839) (lf 10201137176) (lf 4765048839) (lf 4765048839)) (lf 88859811084653856798556166) (lf 35738289045536) (lf 1108016365720846534)) (node (node (lf 12013707411) (lf 15435874339) (lf 12013707411) (lf 12013707411)) (lf 12684992653) (lf 1794243) (lf 1007699)) (node (node (lf 1253401) (lf 15033172035) (lf 1253401) (lf 1253401)) (lf 103915996995749) (lf 14765670548) (lf 9445881521099197104318)) (node (lf 35736342749201) (lf 35738221912093) (lf 53332690034719) (lf 3227975))) (node (node (node (lf 40133315338245) (lf 10469531676) (lf 40133315338245) (lf 40133315338245)) (lf 26940786663433) (lf 9445602264933327044768) (lf 876643)) (node (node (lf 10182836929063844724740) (lf 117659019165736) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 16040452263) (lf 8707854109071898083468) (lf 17114783975)) (node (node (lf 1269787) (lf 15301640264) (lf 1269787) (lf 1269787)) (lf 101717107859607) (lf 1108007568553951382) (lf 3195139)) (node (lf 106113677893785) (lf 106115557138589) (lf 140202833862875) (lf 3293533)))) (node (node (node (node (lf 1335429) (lf 83572547584016) (lf 1335429) (lf 1335429)) (lf 1859747) (lf 35738356146207) (lf 1153045214564942032)) (node (node (lf 95118293082253) (lf 14362001438) (lf 95118293082253) (lf 95118293082253)) (lf 483375) (lf 56630687948871) (lf 9298226494919463764140)) (node (node (lf 17044108140563) (lf 139650057355316) (lf 17044108140563) (lf 17044108140563)) (lf 11879686313) (lf 53331750412361) (lf 68727731888189)) (node (node (lf 103914654638235) (lf 15301697636) (lf 103914654638235) (lf 103914654638235)) (lf 864792845495992472) (lf 53332555816989) (lf 3293473))) (node (node (node (lf 11074084997) (lf 138548129792016) (lf 11074084997) (lf 11074084997)) (lf 125906229502117) (lf 106115691372719) (lf 129757741858980)) (node (node (lf 2951623176328392572936) (lf 548899) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 3288703013) (lf 745549) (lf 17248936173)) (node (node (lf 84022336846697872777953286) (lf 117660629778496) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12148170899) (lf 1728595) (lf 69826438225983)) (node (lf 3468132018089646800910) (lf 16845856923) (lf 15101304989) (lf 3244337))) (node (node (node (lf 13355786375) (lf 126454038577176) (lf 13355786375) (lf 13355786375)) (lf 100616656707719) (lf 141300197744829) (lf 1108016365720617126)) (node (node (lf 12013756563) (lf 1335403) (lf 12013756563) (lf 12013756563)) (lf 3288719399) (lf 6241787981) (lf 67076786634802)) (node (node (lf 13745371906056) (lf 15435874371) (lf 13745371906056) (lf 13745371906056)) (lf 846777897163571364) (lf 1761367) (lf 141304359002337)) (node (lf 35736342732825) (lf 68723570810925) (lf 69825498701903) (lf 3195211))) (node (node (node (lf 40133852274697) (lf 123155772080156) (lf 40133852274697) (lf 40133852274697)) (lf 97318121824421) (lf 581699) (lf 1925347)) (node (node (lf 10268876947) (lf 11275165736) (lf 10268876947) (lf 10268876947)) (lf 8781505959783715618958) (lf 7449747535) (lf 16577781943)) (node (node (lf 120407060603027) (lf 16912449608) (lf 120407060603027) (lf 120407060603027)) (lf 9076653869361651925158) (lf 6376104027) (lf 3293443)) (node (lf 123708011454621) (lf 139101174472861) (lf 140202699612375) (lf 3318163))))) (node (node (node (node (node (lf 155653) (lf 3309933) (lf 155653) (lf 155653)) (lf 864779649611399312) (lf 7084401006900703232156) (lf 1843297)) (node (node (lf 92918464454791) (lf 138548935098396) (lf 92918464454791) (lf 92918464454791)) (lf 101716168319113) (lf 1728707) (lf 13429720636300764741676)) (node (node (lf 99516339658901) (lf 105565196386356) (lf 99516339658901) (lf 99516339658901)) (lf 35737416605713) (lf 14966989007) (lf 8389615675)) (node (node (lf 119859250946194) (lf 14362173526) (lf 119859250946194) (lf 119859250946194)) (lf 106115288719541) (lf 14832853203) (lf 3244301))) (node (node (node (lf 1335443) (lf 98965710602256) (lf 1335443) (lf 1335443)) (lf 29140078338053) (lf 69823216705567) (lf 1153045214430625952)) (node (node (lf 918828892453707908) (lf 1925150) (lf 918828892453707908) (lf 918828892453707908)) (lf 1433773) (lf 127007486173319) (lf 13503516619794991923246)) (node (node (lf 47830836387863) (lf 117659958689846) (lf 47830836387863) (lf 47830836387863)) (lf 12953460905) (lf 53331750395921) (lf 68726725247036)) (node (node (lf 121508719763613) (lf 15772467302) (lf 121508719763613) (lf 121508719763613)) (lf 4228358203) (lf 68725718491165) (lf 3211559))) (node (node (node (lf 13221666949) (lf 10939990040) (lf 13221666949) (lf 13221666949)) (lf 8412526040113556504708) (lf 864796144299327662) (lf 7449927751)) (node (node (lf 7674638256168252850316) (lf 1335368) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 7315365933) (lf 1695949) (lf 15906513073)) (node (node (lf 118207768879239) (lf 15772155968) (lf 118207768879239) (lf 118207768879239)) (lf 1482805) (lf 1794259) (lf 141304358985951)) (node (lf 18144022470681) (lf 68723839311931) (lf 14832738461) (lf 3162431))) (node (node (node (lf 13355901063) (lf 10469228572) (lf 13355901063) (lf 13355901063)) (lf 127005875298439) (lf 141300197728441) (lf 843817)) (node (node (lf 29138736029715) (lf 17046986878) (lf 29138736029715) (lf 29138736029715)) (lf 7449468967) (lf 14027432133) (lf 2056419)) (node (node (lf 101715631349909) (lf 1925315) (lf 101715631349909) (lf 101715631349909)) (lf 1499191) (lf 47834259308566) (lf 17249050849)) (node (lf 35736342700049) (lf 106115557187765) (lf 69825364451359) (lf 3178833)))) (node (node (node (node (lf 286727) (lf 3285391) (lf 286727) (lf 286727)) (lf 303139) (lf 1564735) (lf 53332622934096)) (node (node (lf 92919001325701) (lf 11274616862) (lf 92919001325701) (lf 92919001325701)) (lf 828755251310133384) (lf 13758931077) (lf 15906676909)) (node (node (lf 12147957909) (lf 117659824472116) (lf 12147957909) (lf 12147957909)) (lf 97318524493969) (lf 16040714439) (lf 17114833147)) (node (node (lf 51129505521685) (lf 125359358771296) (lf 51129505521685) (lf 51129505521685)) (lf 106115288719513) (lf 16846151899) (lf 3227925))) (node (node (node (lf 1409359877) (lf 13087408144) (lf 1409359877) (lf 1409359877)) (lf 99517413531813) (lf 69823216607263) (lf 1876069)) (node (node (lf 113809185431687) (lf 11275624488) (lf 113809185431687) (lf 113809185431687)) (lf 1433763) (lf 1035945575395639430) (lf 17114718415)) (node (node (lf 30238650327059) (lf 12214689846) (lf 30238650327059) (lf 30238650327059)) (lf 3691421747) (lf 123709085573265) (lf 1153060609606910172)) (node (node (lf 8117414157133615939724) (lf 16913358972) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 12819341499) (lf 139103322218715) (lf 3195179))) (node (node (node (lf 2617319431) (lf 105563317338136) (lf 2617319431) (lf 2617319431)) (lf 56628540153895) (lf 35738356260897) (lf 61029808136231)) (node (node (lf 5570207763) (lf 15033720928) (lf 5570207763) (lf 5570207763)) (lf 12684992677) (lf 1695939) (lf 1153052362329948336)) (node (node (lf 819738705199775878) (lf 1597512) (lf 819738705199775878) (lf 819738705199775878)) (lf 29140413874196) (lf 14698569875) (lf 9445881521099734106334)) (node (lf 18144022437905) (lf 35738221977645) (lf 1826911) (lf 3309887))) (node (node (node (lf 22541666164743) (lf 98966515908636) (lf 22541666164743) (lf 22541666164743)) (lf 1384489) (lf 9445602264933595545776) (lf 1925227)) (node (node (lf 29138736029701) (lf 11274838056) (lf 29138736029701) (lf 29138736029701)) (lf 16040468655) (lf 15906480325) (lf 1859763)) (node (node (lf 828746454143238280) (lf 17047249022) (lf 828746454143238280) (lf 828746454143238280)) (lf 30239925518358) (lf 122609976533143) (lf 1157564759124213952)) (node (lf 87045020344130017658339344) (lf 139100906021045) (lf 69825364353055) (lf 3277139)))) (node (node (node (node (lf 9518817198302440767492) (lf 3187075) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1351843) (lf 35738356211759) (lf 53332488618016)) (node (node (lf 15944059559941) (lf 548894) (lf 15944059559941) (lf 15944059559941)) (lf 483373) (lf 47834058006599) (lf 139104127590605)) (node (node (lf 12147925125) (lf 12080472116) (lf 12147925125) (lf 12147925125)) (lf 11879702673) (lf 16040714383) (lf 17114816699)) (node (node (lf 3394345040695296950284) (lf 138553498501216) (lf 3394345040695296950284) (lf 3394345040695296950284)) (lf 101716973658265) (lf 9224371956933029675162) (lf 3162391))) (node (node (node (lf 4630814725) (lf 125353990062096) (lf 4630814725) (lf 4630814725)) (lf 125906229469349) (lf 96114251522628260181950494) (lf 125909316706469)) (node (node (lf 44531361898505) (lf 12215148598) (lf 44531361898505) (lf 44531361898505)) (lf 1925307) (lf 360328107062231048) (lf 140203773452463)) (node (node (lf 47830836371463) (lf 12885450816) (lf 47830836371463) (lf 47830836371463)) (lf 3691405331) (lf 14027432081) (lf 1153060608667254972)) (node (lf 52231030448159) (lf 12819325083) (lf 139103053766813) (lf 3326251))) (node (node (node (lf 9597689991) (lf 117657945423896) (lf 9597689991) (lf 9597689991)) (lf 100617059377319) (lf 35738154827808) (lf 1108016365720846502)) (node (node (lf 10403111059) (lf 15436374118) (lf 10403111059) (lf 10403111059)) (lf 15906349229) (lf 1925339) (lf 1007667)) (node (node (lf 18143619768341) (lf 15033983072) (lf 18143619768341) (lf 18143619768341)) (lf 103916265447589) (lf 14094467220) (lf 9445881518900173848766)) (node (lf 53328528793617) (lf 68723839311917) (lf 53332690001999) (lf 3293511))) (node (node (node (lf 22541666164741) (lf 13087506460) (lf 22541666164741) (lf 22541666164741)) (lf 3288670247) (lf 9445602263833815416992) (lf 1007723)) (node (node (lf 10182836931262867980292) (lf 123156577386536) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 12819226767) (lf 1695823) (lf 17114783959)) (node (node (lf 32437673631771) (lf 15435874376) (lf 32437673631771) (lf 32437673631771)) (lf 105015642742935) (lf 1108003719927611542) (lf 3227907)) (node (lf 123705863938201) (lf 139101174472885) (lf 123710025162959) (lf 3342685)))) (node (node (node (node (lf 1597573) (lf 85771570872336) (lf 1597573) (lf 1597573)) (lf 1351717) (lf 69823350956079) (lf 1013431976714698912)) (node (node (lf 112710479126669) (lf 15033171998) (lf 112710479126669) (lf 112710479126669)) (lf 876591) (lf 56630687883271) (lf 1957999)) (node (node (lf 30238247673875) (lf 105565330604086) (lf 30238247673875) (lf 30238247673875)) (lf 106114751766673) (lf 44535523123217) (lf 68726792364093)) (node (node (lf 86322065875085) (lf 15772450916) (lf 86322065875085) (lf 86322065875085)) (lf 833265998702641304) (lf 68725718605853) (lf 3178789))) (node (node (node (lf 13221568645) (lf 139647641436176) (lf 13221568645) (lf 13221568645)) (lf 125906229436549) (lf 140200686117047) (lf 125909249589412)) (node (node (lf 114910844559501) (lf 1597475) (lf 114910844559501) (lf 114910844559501)) (lf 4094042157) (lf 647235) (lf 16040960209)) (node (node (lf 84023517438318590189256710) (lf 123158187999296) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12550856883) (lf 6107619411) (lf 69827176546398)) (node (lf 3468267126628559306774) (lf 9224227824150620029082) (lf 139103322218701) (lf 3178813))) (node (node (node (lf 10134610055) (lf 10201423896) (lf 10134610055) (lf 10134610055)) (lf 127005875314855) (lf 106115691323553) (lf 9076870067985174806694)) (node (node (lf 14161240211) (lf 1925283) (lf 14161240211) (lf 14161240211)) (lf 4228259887) (lf 7315529805) (lf 2056439)) (node (node (lf 17593863946248) (lf 15436636262) (lf 17593863946248) (lf 17593863946248)) (lf 846777897163571348) (lf 52232641470487) (lf 141304359002305)) (node (lf 53328528777241) (lf 68723570810909) (lf 53332689936415) (lf 3244363))) (node (node (node (lf 40134926016521) (lf 125354795368476) (lf 40134926016521) (lf 40134926016521)) (lf 101716168335525) (lf 680003) (lf 2056427)) (node (node (lf 99516339626131) (lf 15771959336) (lf 99516339626131) (lf 99516339626131)) (lf 1450033) (lf 6375989319) (lf 16577650871)) (node (node (lf 102265051635858) (lf 17046683720) (lf 102265051635858) (lf 102265051635858)) (lf 9076653869361651925142) (lf 6241869907) (lf 3326211)) (node (lf 106113677861009) (lf 103915996946589) (lf 140202699579599) (lf 3162467))))) (node (node (node (node (node (lf 286725) (lf 3342701) (lf 286725) (lf 286725)) (lf 1008894837687255184) (lf 9298023808194401697964) (lf 53332690051153)) (node (node (lf 92919001325703) (lf 139648446742556) (lf 92919001325703) (lf 92919001325703)) (lf 6789194545579406164104) (lf 1859779) (lf 13429788191944845393964)) (node (node (lf 10537345173) (lf 12080144436) (lf 10537345173) (lf 10537345173)) (lf 35737416572945) (lf 16040730831) (lf 8523833435)) (node (node (lf 1286173) (lf 15772336214) (lf 1286173) (lf 1286173)) (lf 101717107974313) (lf 16846135515) (lf 3293453))) (node (node (node (lf 1597587) (lf 100065222246416) (lf 1597587) (lf 1597587)) (lf 55528894341157) (lf 34638307647519) (lf 106993846205060452603936802)) (node (node (lf 1171471) (lf 16912449566) (lf 1171471) (lf 1171471)) (lf 1417379) (lf 127008023044231) (lf 17114718439)) (node (node (lf 30238247673863) (lf 123157516910646) (lf 30238247673863) (lf 30238247673863)) (lf 11879653521) (lf 53331750363153) (lf 141304224653501)) (node (node (lf 6936696433977169445004) (lf 138553901154406) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 4094124083) (lf 12839366271999406604316) (lf 3227943))) (node (node (node (lf 13221798021) (lf 92369177608216) (lf 13221798021) (lf 13221798021)) (lf 1368103) (lf 1144019871287689390) (lf 7449927719)) (node (node (lf 7674638256168252850312) (lf 14362001443) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11879686309) (lf 1679555) (lf 140753462198480)) (node (node (lf 118209782161559) (lf 138551351017536) (lf 118209782161559) (lf 118209782161559)) (lf 29140480991253) (lf 1728659) (lf 141304358756543)) (node (lf 18144022470673) (lf 33539064504349) (lf 16980353181) (lf 3211583))) (node (node (node (lf 13356032135) (lf 10469269532) (lf 13356032135) (lf 13356032135)) (lf 6715398561535624495238) (lf 106115557105825) (lf 827465)) (node (node (lf 29139004465171) (lf 98967321215016) (lf 29139004465171) (lf 29139004465171)) (lf 7449600047) (lf 14832771277) (lf 2056403)) (node (node (lf 6789122479188201341064) (lf 16912449603) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 34638307581975) (lf 51682885550102) (lf 17249050817)) (node (lf 53328528744465) (lf 106115557187741) (lf 69825364418639) (lf 3293521)))) (node (node (node (node (lf 548871) (lf 3309935) (lf 548871) (lf 548871)) (lf 319523) (lf 35738356244535) (lf 53332622934048)) (node (node (lf 92919001391241) (lf 12080021534) (lf 92919001391241) (lf 92919001391241)) (lf 828759099802173576) (lf 15369543813) (lf 16980484301)) (node (node (lf 99516339626117) (lf 123157382692916) (lf 99516339626117) (lf 99516339626117)) (lf 11879702697) (lf 13893165199) (lf 16980599003)) (node (node (lf 51131384602653) (lf 126458870415456) (lf 51131384602653) (lf 51131384602653)) (lf 101717107875993) (lf 14967070875) (lf 3277077))) (node (node (node (lf 2483101701) (lf 9664266256) (lf 2483101701) (lf 2483101701)) (lf 95119098552453) (lf 96111964126363120197550110) (lf 59930162520101)) (node (node (lf 113261375774854) (lf 12080021539) (lf 113261375774854) (lf 113261375774854)) (lf 1532079) (lf 5436416071) (lf 17114718383)) (node (node (lf 47830836371475) (lf 15772074038) (lf 47830836371475) (lf 47830836371475)) (lf 3959857203) (lf 14027448465) (lf 1153060609606910140)) (node (node (lf 8117414155484147122316) (lf 17046683755) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 12685107379) (lf 123709890977949) (lf 3244331))) (node (node (node (lf 4764803079) (lf 10201096216) (lf 4764803079) (lf 4764803079)) (lf 56628540203047) (lf 35738289143856) (lf 131407143526599)) (node (node (lf 10134659219) (lf 15301640227) (lf 10134659219) (lf 10134659219)) (lf 11611185293) (lf 1794255) (lf 140753461969072)) (node (node (lf 963853893275631750) (lf 14362001475) (lf 963853893275631750) (lf 963853893275631750)) (lf 270245118056103956) (lf 14832672917) (lf 9445881521099734106302)) (node (lf 35736342749209) (lf 35738221977629) (lf 53332690034775) (lf 3326271))) (node (node (node (lf 40133852209159) (lf 100066027552796) (lf 40133852209159) (lf 40133852209159)) (lf 26940786663461) (lf 9445602264933595545760) (lf 893035)) (node (node (lf 29139004465157) (lf 13087604776) (lf 29139004465157) (lf 29139004465157)) (lf 12819226791) (lf 13758931085) (lf 1728691)) (node (node (lf 828750302635278472) (lf 14362001480) (lf 828750302635278472) (lf 828750302635278472)) (lf 34088551759894) (lf 1108007568553951430) (lf 3162371)) (node (lf 87046201075363972919820304) (lf 139100906021021) (lf 105785658228184424664121374) (lf 3178845)))) (node (node (node (node (lf 1106053) (lf 3219847) (lf 1106053) (lf 1106053)) (lf 1368227) (lf 35738356211743) (lf 123709890896033)) (node (node (lf 9887797121270329483268) (lf 1597470) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 876589) (lf 56630687899719) (lf 139104127590573)) (node (node (lf 6641530511650192507012) (lf 15772057652) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 106114751766697) (lf 8781650092566125265038) (lf 16846119099)) (node (node (lf 88521223397525) (lf 139653010145376) (lf 88521223397525) (lf 88521223397525)) (lf 106115288604825) (lf 1810525) (lf 3211543))) (node (node (node (lf 9463472261) (lf 126453501706256) (lf 9463472261) (lf 9463472261)) (lf 125905424130181) (lf 106115691405495) (lf 130307497435301)) (node (node (lf 44533509398543) (lf 12885426211) (lf 44533509398543) (lf 44533509398543)) (lf 1053944579064430754) (lf 647245) (lf 131407143362735)) (node (node (lf 47832447049751) (lf 13087801408) (lf 47832447049751) (lf 47832447049751)) (lf 12282405043) (lf 15101206673) (lf 2089087)) (node (lf 52231030431767) (lf 16845889723) (lf 15101305037) (lf 3178801))) (node (node (node (lf 10134560903) (lf 123155503644696) (lf 10134560903) (lf 10134560903)) (lf 96218610196615) (lf 106115691421873) (lf 1071983720075411622)) (node (node (lf 12013723795) (lf 876579) (lf 12013723795) (lf 12013723795)) (lf 8707709976289488437388) (lf 1053962173398220994) (lf 811091)) (node (node (lf 13745439023113) (lf 15301640259) (lf 13745439023113) (lf 13745439023113)) (lf 101716973625493) (lf 120960373522580) (lf 9408965512754617893054)) (node (lf 53330676293663) (lf 68723839311901) (lf 69825498701911) (lf 3342663))) (node (node (node (lf 40133852209157) (lf 10469572636) (lf 40133852209157) (lf 40133852209157)) (lf 26940786647049) (lf 1597507) (lf 1941739)) (node (node (lf 86321931657363) (lf 125355600674856) (lf 86321931657363) (lf 86321931657363)) (lf 16040583343) (lf 5436465223) (lf 17114783927)) (node (node (lf 50029859676187) (lf 876616) (lf 50029859676187) (lf 50029859676187)) (lf 135801968320663) (lf 1108007568553853078) (lf 3252619)) (node (lf 106113677893777) (lf 106115557073053) (lf 140202833862871) (lf 3211615)))) (node (node (node (node (lf 1204359) (lf 9663922192) (lf 1204359) (lf 1204359)) (lf 29140078370853) (lf 69823350956063) (lf 1153045214564941984)) (node (node (lf 95118293049477) (lf 15301640222) (lf 95118293049477) (lf 95118293049477)) (lf 483363) (lf 98531217785703672605851654) (lf 69826438291535)) (node (node (lf 47830433718291) (lf 12214362166) (lf 47830433718291) (lf 47830433718291)) (lf 12953460909) (lf 53331750412305) (lf 68727664902236)) (node (node (lf 103914386186389) (lf 138553766936676) (lf 103914386186389) (lf 103914386186389)) (lf 864792845495894168) (lf 68725987057741) (lf 3195173))) (node (node (node (lf 11074117765) (lf 85772107743256) (lf 11074117765) (lf 11074117765)) (lf 6641602578041397330052) (lf 140200686117039) (lf 1062975421309026468)) (node (node (lf 6493974569610265067656) (lf 1335363) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 7315267629) (lf 745551) (lf 16040960177)) (node (node (lf 100615582834835) (lf 125357211287616) (lf 100615582834835) (lf 100615582834835)) (lf 12282388627) (lf 5839151123) (lf 69827176546366)) (node (lf 3468267126628559306766) (lf 1548349) (lf 123709890863261) (lf 3244349))) (node (node (node (lf 11208351879) (lf 15771828248) (lf 11208351879) (lf 11208351879)) (lf 127004935774343) (lf 141300197744801) (lf 843877)) (node (node (lf 7748434236364146507923) (lf 16912449571) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3288719375) (lf 6241755205) (lf 2023651)) (node (node (lf 17593863929864) (lf 876611) (lf 17593863929864) (lf 17593863929864)) (lf 828761849185206420) (lf 47834326425623) (lf 17249067233)) (node (lf 35736342732817) (lf 68723570745373) (lf 69825498701855) (lf 3260747))) (node (node (node (lf 40134926082057) (lf 126454307012636) (lf 40134926082057) (lf 40134926082057)) (lf 92919941079177) (lf 811075) (lf 1941613)) (node (node (lf 10537312403) (lf 138549740404776) (lf 10537312403) (lf 10537312403)) (lf 35737416622121) (lf 7449731143) (lf 2056315)) (node (node (lf 119857237680274) (lf 123159664394326) (lf 119857237680274) (lf 119857237680274)) (lf 9076626847213796245654) (lf 6376087635) (lf 3350935)) (node (lf 123705863905425) (lf 139100905971885) (lf 1008928926708973774) (lf 3228003))))) (node (node (node (node (node (lf 548869) (lf 3211631) (lf 548869) (lf 548869)) (lf 1008911880453062800) (lf 9298023808194401632412) (lf 53332690051105)) (node (node (lf 84122371432581) (lf 286750) (lf 84122371432581) (lf 84122371432581)) (lf 828759099802173604) (lf 1613893) (lf 16980484325)) (node (node (lf 99516071190661) (lf 13087703092) (lf 99516071190661) (lf 99516071190661)) (lf 11215841098488869093392) (lf 14027448463) (lf 8523833403)) (node (node (lf 18143888236565) (lf 138552827412566) (lf 18143888236565) (lf 18143888236565)) (lf 101717107974297) (lf 14832853147) (lf 3211535))) (node (node (node (lf 873787397950718084) (lf 105562780467216) (lf 873787397950718084) (lf 873787397950718084)) (lf 55528894275589) (lf 69823216672815) (lf 15504023779)) (node (node (lf 43432789811215) (lf 17046683678) (lf 43432789811215) (lf 43432789811215)) (lf 1532077) (lf 963883583311200390) (lf 16040911055)) (node (node (lf 47830433718279) (lf 125356540198966) (lf 47830433718279) (lf 47830433718279)) (lf 12953460881) (lf 12396576851988690042896) (lf 141304224522429)) (node (node (lf 8117288054694580748428) (lf 139653412798566) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 8254890043) (lf 12839492372788972978204) (lf 3309863))) (node (node (node (lf 1105927) (lf 98966247473176) (lf 1105927) (lf 1105927)) (lf 30239724216359) (lf 1144019321196298414) (lf 6912794663)) (node (node (lf 7674638256168252833928) (lf 14362632278) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12685025453) (lf 1794253) (lf 140753462198448)) (node (node (lf 118209782145171) (lf 139650862661696) (lf 118209782145171) (lf 118209782145171)) (lf 32988906012708) (lf 14698602707) (lf 140204578693311)) (node (lf 35736342749213) (lf 68723570860085) (lf 139103053652125) (lf 3244351))) (node (node (node (lf 1122313) (lf 10940022812) (lf 1122313) (lf 1122313)) (lf 8486285992611741450374) (lf 141300197728417) (lf 827433)) (node (node (lf 15944596496389) (lf 100066832859176) (lf 15944596496389) (lf 15944596496389)) (lf 11879702695) (lf 15906513101) (lf 2056371)) (node (node (lf 720660063086346376) (lf 16913031292) (lf 720660063086346376) (lf 720660063086346376)) (lf 34088551858214) (lf 423386199232135190) (lf 141304224555201)) (node (lf 53330676293657) (lf 139101174472891) (lf 52232641437727) (lf 3162451)))) (node (node (node (node (lf 286739) (lf 3342703) (lf 286739) (lf 286739)) (lf 417827) (lf 35738356244511) (lf 436900847076114464)) (node (node (lf 684626317392527492) (lf 12214255646) (lf 684626317392527492) (lf 684626317392527492)) (lf 828759099802157192) (lf 1026932878448541828) (lf 16980484269)) (node (node (lf 10537312389) (lf 125356405981236) (lf 10537312389) (lf 10537312389)) (lf 106114751783057) (lf 16040845519) (lf 16980598971)) (node (node (lf 51131384569877) (lf 15033262176) (lf 51131384569877) (lf 51131384569877)) (lf 106115288703145) (lf 14698569883) (lf 3293461))) (node (node (node (lf 2483200005) (lf 117657408552976) (lf 2483200005) (lf 2483200005)) (lf 125905692598437) (lf 96114251527134608856891438) (lf 7315693605)) (node (node (lf 1187857) (lf 12080930868) (lf 1187857) (lf 1187857)) (lf 1925295) (lf 44535120453641) (lf 16040714415)) (node (node (lf 47832446984211) (lf 138550679928886) (lf 47832446984211) (lf 47832446984211)) (lf 3557187603) (lf 15101206733) (lf 1153060609606779068)) (node (node (lf 8117414157133615890572) (lf 17047576702) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 12685107355) (lf 16980353243) (lf 3260715))) (node (node (node (lf 2617434119) (lf 13087473688) (lf 2617434119) (lf 2617434119)) (lf 56628540137479) (lf 35738289143840) (lf 131407143297191)) (node (node (lf 10403094675) (lf 15302156388) (lf 10403094675) (lf 10403094675)) (lf 15906218149) (lf 1925327) (lf 140753327751344)) (node (node (lf 963870385950048390) (lf 14362894422) (lf 963870385950048390) (lf 963870385950048390)) (lf 32988905898004) (lf 14765670596) (lf 9445881521099733975230)) (node (lf 53328528793625) (lf 68723839311925) (lf 69825498701915) (lf 3350935))) (node (node (node (lf 13745036271621) (lf 105563585773596) (lf 13745036271621) (lf 13745036271621)) (lf 22542605918217) (lf 9445602264933595480224) (lf 909419)) (node (node (lf 10182728842672787832836) (lf 11274879016) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 11745419407) (lf 15906611405) (lf 1126035161941164210)) (node (node (lf 828750302635262088) (lf 15033172040) (lf 828750302635262088) (lf 828750302635262088)) (lf 105015777091735) (lf 999917328870719638) (lf 3187075)) (node (lf 88521223381137) (lf 106115557138605) (lf 123710025195735) (lf 3277149)))) (node (node (node (node (lf 1204357) (lf 3277179) (lf 1204357) (lf 1204357)) (lf 1466531) (lf 69823350956087) (lf 141302345474209)) (node (node (lf 86321394720901) (lf 589854) (lf 86321394720901) (lf 86321394720901)) (lf 385059) (lf 47833655336967) (lf 130307497500845)) (node (node (lf 1237015) (lf 138550545711156) (lf 1237015) (lf 1237015)) (lf 97318390276241) (lf 1712209) (lf 2072701)) (node (node (lf 88521223397517) (lf 126459138850916) (lf 88521223397517) (lf 88521223397517)) (lf 864792845495992488) (lf 68725987057755) (lf 3227927))) (node (node (node (lf 10000343173) (lf 15771762704) (lf 10000343173) (lf 10000343173)) (lf 99517413499013) (lf 140200686117051) (lf 129757741859012)) (node (node (lf 44531361882121) (lf 12886237248) (lf 44531361882121) (lf 44531361882121)) (lf 1417261) (lf 630851) (lf 9372022478413690945710)) (node (node (lf 47832446984199) (lf 12885491776) (lf 47832446984199) (lf 47832446984199)) (lf 12550840499) (lf 1008921229322190992) (lf 69827243532351)) (node (lf 2287540397372235497486) (lf 12550824091) (lf 16980386013) (lf 3211569))) (node (node (node (lf 11208302727) (lf 125354526933016) (lf 11208302727) (lf 11208302727)) (lf 127005338443943) (lf 106115691421857) (lf 1108012517094375590)) (node (node (lf 14161207443) (lf 1925155) (lf 14161207443) (lf 14161207443)) (lf 1433647) (lf 1679437) (lf 679987)) (node (node (lf 17593863946260) (lf 15302418532) (lf 17593863946260) (lf 17593863946260)) (lf 103915996881045) (lf 14765555860) (lf 17249067261)) (node (lf 18143888220177) (lf 33538661785629) (lf 53332690001951) (lf 3162443))) (node (node (node (lf 22541666230281) (lf 117658213859356) (lf 22541666230281) (lf 22541666230281)) (lf 3288670217) (lf 565315) (lf 1958123)) (node (node (lf 99516071190675) (lf 126455112319016) (lf 99516071190675) (lf 99516071190675)) (lf 16040452239) (lf 6376005711) (lf 16577781975)) (node (node (lf 102814874558611) (lf 1925192) (lf 102814874558611) (lf 102814874558611)) (lf 7010591510958326464662) (lf 9076798001593970114710) (lf 3260675)) (node (lf 123705863938193) (lf 139101174472877) (lf 140202833862863) (lf 3293535)))) (node (node (node (node (lf 1335431) (lf 10939924496) (lf 1335431) (lf 1335431)) (lf 29139809902597) (lf 34638576148511) (lf 9445746397716005126304)) (node (node (lf 112711552966797) (lf 15435874334) (lf 112711552966797) (lf 112711552966797)) (lf 876603) (lf 127008023109831) (lf 69826438291503)) (node (node (lf 17044108140551) (lf 13087719478) (lf 17044108140551) (lf 17044108140551)) (lf 11879686289) (lf 53331750395977) (lf 68727664902204)) (node (node (lf 121506572230797) (lf 139653278580836) (lf 121506572230797) (lf 121506572230797)) (lf 864792845361676440) (lf 53332555702301) (lf 3227941))) (node (node (node (lf 13221601413) (lf 10200793112) (lf 13221601413) (lf 13221601413)) (lf 8412526040113757855906) (lf 140200551866551) (lf 129757741613220)) (node (node (lf 7674566190327676371080) (lf 1597603) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 4094009381) (lf 745539) (lf 16040730801)) (node (node (lf 118207768879251) (lf 126456722931776) (lf 118207768879251) (lf 118207768879251)) (lf 12550824083) (lf 12470404365078690807826) (lf 69827176415294)) (node (lf 3468267126628559273998) (lf 35738222026805) (lf 139103322218653) (lf 3277117))) (node (node (node (lf 13355835527) (lf 138548666662936) (lf 13355835527) (lf 13355835527)) (lf 127005875364007) (lf 106115557171377) (lf 6913040425)) (node (node (lf 1220629) (lf 16912769148) (lf 1220629) (lf 1220629)) (lf 7449485359) (lf 7315497029) (lf 2023635)) (node (node (lf 88520954929289) (lf 1925187) (lf 88520954929289) (lf 88520954929289)) (lf 846776247694688404) (lf 51682885648454) (lf 17249067201)) (node (lf 53328528777233) (lf 95507501207548606221221916) (lf 69825364451415) (lf 3293515))) (node (node (node (lf 79791760605864921497911300) (lf 10469859356) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 101716705222823) (lf 1614019) (lf 68726792429645)) (node (node (lf 12147925139) (lf 139649252048936) (lf 12147925139) (lf 12147925139)) (lf 35737416622097) (lf 7449862223) (lf 8523849851)) (node (node (lf 119859250954395) (lf 125358687682646) (lf 119859250954395) (lf 119859250954395)) (lf 9076653869361651826838) (lf 4501428942933745877018) (lf 3178761)) (node (lf 123708011454617) (lf 139100905971869) (lf 1144037465621479630) (lf 3178861))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x113a384c6730e11 0x26d60e389b3882a 0xdfa4dbc4950abd 0xd821bbc3770dc2) (w 0x8de086823707f6 0xd821bfc33506f5 0x1cfa4dcc10d0462 0x26f621489bb8dfe)) (q (w 0x26fe16582cd0349 0x10de21b843d0569 0x188a4e0c6d10e7d 0x13b405049c38ec2) (w 0x271e2eb8564938b 0x15b24e4c39106b5 0x26f24e5c6f30bf6 0x13a40d649cd8bba))) (q (q (w 0x91c1b349cf89da 0x1eb411482a1084e 0x1dcc3b787750f36 0x194a4e8c0130eda) (w 0x110a4e9c6e10dd6 0x110e3a587510dea 0x275636f86e50e95 0x15443438043091d)) (q (w 0x150c386872b0a9e 0x6bc1d7818293af 0x1b4c1b449d9834e 0x15824eec73f13b7) (w 0x1b942a849df8dae 0xda24f1c72b13c3 0x279e09a89e58656 0x15c24f4c70b0e55)))) (q (q (q (w 0x1bfc39049eb8de6 0x27be09a856293db 0x15be2b786df0ae9 0xf342bac0e90691) (w 0x271e09189c693e3 0x27ce1c9839111d1 0x27d6385875b0e5d 0x27a24fbc10b0aa1)) (q (w 0x27ee49e89f98d0e 0x23d24fec945128e 0x27e647f88fd13f2 0x226a4ffc8150fb1) (w 0x1c2c3974a0183fe 0x28161f989f49407 0x1d32503c7610c39 0x1be4385843b0d4a))) (q (q (w 0x223c44f88a5114e 0x282e34386369413 0x2836474838d1235 0x28341c5839511cd) (w 0x21141c4884a941b 0x1cea507ca0d1092 0xe3c4254a118da2 0x1cb2509c9f3108a)) (q (w 0x266c15a4a158e16 0x285e109822b0466 0xad250cc4170e7d 0x1d645014a1b84aa) (w 0x287e32e898a943b 0x4e2510c1f110c5 0x8ac15a47958f2a 0x2896085886a9447))))) (q (q (q (q (w 0xad2513c6e106b5 0xc8c2394a29862a 0x28b6195834a9457 0x1b4c196873b0865) (w 0x28c608588e4945f 0x1cca519c10b1211 0xe544724a358d0e 0x1f7a51bc9f31206)) (q (w 0xa8426087b10ff2 0x28ee12c837c9473 0x28f607f833906b5 0x11aa51fc0ff004d) (w 0x8ac1b04a418646 0x291635686c69487 0x1cba523c3f30e5d 0x64c0c88595077a))) (q (q (w 0xa843be87b28323 0x292608281668f67 0xdea525c5410aa1 0x27042af4a4d8dea) (w 0x294612c8376949f 0xad2529c3ff0e5d 0x20443cb4a558e1e 0x28960828a248f2f)) (q (w 0x240252bc5c50aa1 0x239a52cc8e5071a 0x296652c8393070e 0x1cca52dc2c50569) (w 0x196252ec5c70d1a 0xd6a52fc25b0df2 0x94c1bb4a6187fe 0x299621f82b494c7)))) (q (q (q (w 0x299e48681ff1205 0x29a64be81ff1271 0x8cc535c323051d 0x29be0f9889a94db) (w 0x29c610982150515 0x1cfa539c1f302cd 0x1bb41be4a758e0a 0x16ec30c4a778dbe)) (q (w 0x29ee34386c694f3 0xa8253ec6f506f9 0xbb422347b18f62 0x16fc5294a7f8756) (w 0x2a0e28586b69503 0x14242c084e909a9 0x164a542c6210c46 0x1b320bcc54b02f2))) (q (q (w 0x8ac1474a878646 0xc8c2384a89862a 0x2a364e085609517 0x2a3e0f8810302dd) (w 0x22564448895004d 0x2264548c143027e 0x2a5637d837c9527 0x2a5e10a82171166)) (q (w 0x9a530c33514c1 0xa3254cc141027a 0x2a644984a9b8646 0xfe42394a9992d6) (w 0xf6c3904a9d83e2 0x44c51f4a9f8b42 0x2a862d08720947f 0x2072551c48d0aa5)))))) (q (q (q (q (q (w 0x15042b84aa5860a 0x2aa620b8366954f 0x1ea2555c10102dd 0x3bc15087891026) (w 0x2abe38a86ee955b 0x20fa558c6d70691 0x75441f4ab38bae 0x13044ff8806956b)) (q (w 0x2ade20d89ff8d46 0x75455cc41d08a1 0x2af6385874a9577 0x1dca03dc07b1031) (w 0x2afe00987ad1022 0x2b061f583fd0569 0xd1a511ca2306b9 0xcd41ae4ac38656))) (q (q (w 0x2b1e2ea855e958b 0x1142564c1c10189 0x1c3c3774acb882e 0xcac1b34acd867e) (w 0xfb420082b4959f 0x1dee3be877a95a3 0x1bba3bec33901b9 0x151c38a8ad38676)) (q (w 0x2b5e19d82b495ab 0x11b256cc417159d 0xef42374adb886a 0x140434884d495bb) (w 0x2b7e24086cd0d8e 0x2b8636682c90d89 0xad2571c6c50d32 0x1dcc0094ae58e26)))) (q (q (q (w 0x139c34c47738eea 0x56a34cc6c70d9a 0x151c557477580ee 0x2ba63d9880e95cf) (w 0xdea26fc4df0e39 0x2bae10a825f15ae 0x1bba576c33506b1 0xad4575833b076a)) (q (w 0xad2577c25f042a 0x2afc1504af184ae 0x2bce33e871c957f 0xa8257ac33f0ddd) (w 0x1f6c26047ad8f5a 0x2bde1f182b48fb7 0x2be61fd83e90569 0x19ec37383b11445))) (q (q (w 0x2bee165835a9447 0xb521a0c0d90681 0x1b4c50c4afd8132 0x1f403c882095ff) (w 0x2c0e34a86389603 0x21ba582c12106d9 0x1cfa583c1e703b6 0x1db40094b098da6)) (q (w 0x10a4582476d8ede 0x2c1606b86ee8edf 0x1592585c1db0c19 0x19ec5724b0d822e) (w 0x2c3e2e5860c95cb 0xdb2588c0df02ad 0x1c2c3a64b13882a 0x2c5e091888e962b))))) (q (q (q (q (w 0xb94351841115d1 0x572574c73b0e7e 0xcac1b54b1980ea 0x37c2ca85509637) (w 0x158c36b836a963b 0x2c86246863a963f 0x572591c6d70ac5 0x172c2b84b2581d6)) (q (w 0x2ca63698720964f 0xc7c0614b2b8692 0x2cbe2468556965b 0x23fa598c0df0aa9) (w 0x1bba599c8f10baa 0x23a259ac545067a 0x2fa59bc91b04b6 0x45c0b24b39810e))) (q (q (w 0x2cf620a8ace9677 0x1bba59fc1c90c19 0x2f25a0c3b9076e 0x25c59c4b4385de) (w 0x10161d784049673 0x157a5a2c30508a5 0xfbc57b4b478da2 0x2d26165840695ef)) (q (w 0x2d2e31d84eb0c71 0x114a5a6c5410aa5 0x1cfa5a7c3d503b2 0x1b1a5a8c5e9083a) (w 0x2b25a9c6cd09ce 0x7c0a64b5585de 0xc3c57b4b578046 0x10da5acc47108da)))) (q (q (q (w 0x2d6e23684730636 0x5d60b981751471 0x2d7600b80150299 0x15ca5afc5f30ad9) (w 0x2d8637d81470a92 0xd825b1c5410ae5 0x20b25b2c473058a 0xad25b3c07d00ee)) (q (w 0xd625b4c3e507ea 0x2dae15383370482 0x2db6031806506f9 0x1a7e34e869f1471) (w 0x194a51fc481147d 0xbb41334b6f8c4e 0x2dce2c3818096e3 0x2dc25bac05702d9))) (q (q (w 0x15cc1be837b16da 0xe41ae4b71828a 0x26f25bbc10702de 0xc442384b798bd2) (w 0x11cc21c8b6896f7 0x2da456d4b7d88e2 0x2df418e8311056a 0x2dfe085835c95b7)) (q (w 0x2a5a5c0c5290c41 0x2dc65b88a97828a 0x2e0e29485f30c41 0x854173814104cd) (w 0x196a5c2c37906f6 0x2e2634d8b878922 0x2e2e0b6803702d1 0x5bc5c6c03b0aa5))))))) (q (q (q (q (q (q (w 0xeac5a44b8f8212 0xad25a4c35d06b6 0x11cc21a8439063a 0x97c1bc4b9188da) (w 0x2e563b486c69727 0x1cca5cbc4350569 0x10ec1bc4b998b6e 0x1a6c3284b9b8dea)) (q (w 0x2dd60308b74973b 0x19a45cfc66312e5 0xdcc03082649743 0x1a1c3964ba385da) (w 0x296e1748a5a974b 0x154a5d3c0590cad 0xec31d4ba98216 0x196c371874c9757))) (q (q (w 0x1bac1ac4bad8de2 0x2ec6375835c975f 0x1d325d9c5411751 0x1dec0094bb585d6) (w 0x2ede37886528ef7 0xc4423882f50d95 0x189c37b86569773 0xef4205846c9777)) (q (w 0x2efe1888af6977b 0x2bda5e0c26306f9 0x2f0e23984710872 0x29925e2c3ab0889) (w 0x8ec1ae4a658882 0x1d341788378978f 0x2f2637a870b0882 0xcd41bf82ed06f9)))) (q (q (q (w 0x2f3633e86ca9797 0xdfa5c9c6f91725 0x2f2c5e24bcf8df2 0x2bec1ae4bc586fe) (w 0x5c00a814e95f7 0x2f4e532837e97a3 0x2f1619a8bc506b5 0xdfa5e9c6f517a5)) (q (w 0x1d325eac43b0dea 0xd8c54b4bd795ca 0x84c10b8b7e952f 0x2f6e2db855097b3) (w 0x2f761fb83e70569 0x2f7e15182ad0811 0x19425f0c6e70e99 0x1b7c5c74be38c4e))) (q (q (w 0x2f9637f873c971f 0x21b25f3c6ff16a1 0x2b925f4c92f07aa 0x2fae3a9874f0d5a) (w 0x2fb64bc83d510e9 0x1bf41b4840b0e9d 0x4d44974bef8da6 0x2efc5c84bf1914a)) (q (w 0xc742394bbf9786 0x1b8c31e4bc387de 0x1b6c3a94bf38e56 0xce40a747518ea2) (w 0x17a44dd4753866a 0xf4166824097eb 0x271601f89c497ef 0x2e8a02ec05d16a9))))) (q (q (q (q (w 0x84c5fb4b55842a 0x1ade33b86b69747 0x18a2254c4810951 0x12042534629890a) (w 0x123e23f848e894f 0x9a2132c21504c9 0x8541334269842a 0x12ae24084aa84cf)) (q (w 0x8f2120c2130481 0x84c121423d8426 0x8fe109823e8487 0xd02541c6771505) (w 0xe0c5ea4341876e 0x296e1098a5a97ab 0x1a0a342c66d0d09 0x83412846838cda))) (q (q (w 0x14fe23d853e84a3 0x1a8a24ec4790939 0x19c431246a38cde 0x8a610582288c4b) (w 0x2a22547c391151d 0x238c54c4a89871e 0x2ce60f78b389533 0x2a125fbc1351625)) (q (w 0x1be45754a8588fe 0xaa61548ade95d7 0x275a56fc2b116d5 0x168459f49d789a2) (w 0x1a7e337869e96d7 0x2dc2577c6f915dd 0xcac5174b7186c6 0x274610589d0945f)))) (q (q (q (w 0x4a3bcc7790025 0x1ddc00947718ee2 0x1dde3d482a08027 0xa823d4c7ab0541) (w 0x1f5c26042a18f5e 0x1ebe3ec84c08f57 0x13023ebc7dd0981 0x1f8426047d98fbe)) (q (w 0x1f763f4853e8983 0x14fa3efc7eb0a7d 0x1ff4312453f8fce 0x18963fd86248fc3) (w 0x1f0a384c8170e11 0x204c3c947c39026 0x1dde40987768f27 0x14fa3d5c8130f55))) (q (q (w 0x204c312453f9026 0x1e7640a879c8c4b 0x1ea23b8c8150ee1 0x20543d747a9902a) (w 0x1e2e408878a8f5f 0x1e923cfc8110f3d 0x20443e847a59022 0x1f7640887dc8fa3)) (q (w 0x4a3f0c8110fc1 0x202c15040139016 0x1f5e40587d68543 0x1e3a3c2c7f90f09) (w 0x1fe43cc478f8ff2 0x1f4e3fc87d28f33 0x1fc23f2c7f90fc9 0x1fe43fb47e78ff2)))))) (q (q (q (q (q (w 0x1de63fc87788fd3 0x1f323ecc7f90fb1 0x1f3c3c847cd8f9e 0x1f3e4b180268f23) (w 0x9a265c4cb004d 0x11fc01344838906 0x1fae45d802688ff 0x9a3f8c961004d)) (q (w 0x1204013447588ea 0x121624280268903 0x9a262c4c5004d 0x23b401344d189a2) (w 0x1fe64ab80268fef 0x9a3fdc94b004d 0x259c01347fd926a 0x20464b580269017))) (q (q (w 0x9a409c94f004d 0x256c0134815923e 0x213e4278026902f 0x9a45dc953004d) (w 0x20ac01348ed920e 0x9e43980269057 0x1352012c02509a9 0x6c26a4873917e)) (q (w 0x8601084d48037 0x1f3a26ac8db10e5 0x86431447cf91b6 0xd0610b83408c53) (w 0x1fc23f5c2090fd5 0x22f423a47f191b2 0x121610c848488eb 0x1f82312c2110c49)))) (q (q (q (w 0x22ac3fb47e18422 0x1fe646787f88fef 0x1ff23fdc8c30ff5 0x237c40547fd916e) (w 0x204647188109017 0x2052409c8c71025 0x234c40b48159166 0x213e421884e902f)) (q (w 0x23b2439c8cb1175 0x207c41548bb915e 0x9e4338026903f 0x275a415caeb06ed) (w 0x1bec5b848bf898e 0x8400d848291b3 0x15144ea86ab11b7 0x23b42fb88da91db))) (q (q (w 0x15142a186750d1a 0x236e2db855113c6 0x23b61e683cf1105 0x19a4483c66712e1) (w 0xcbc1968abe923f 0xd3c1a4821f126b 0x2bec01c82409297 0x4f423f494f86ba)) (q (w 0x4d41b449538282 0x1be432b4957882a 0x100a4b0c25b12b7 0x1cac367870f0632) (w 0x101a4b1c6870e66 0xd7431c83370d16 0x259e1198bb106c2 0x25ae344852f0d89))))) (q (q (q (q (w 0x275e2f885f70041 0x279a4f1c2d30e5d 0x101c1ad4abf8852 0x2bae373871315f6) (w 0x2dc6119833906b9 0x113a5fcca651499 0x4243fb4bfb883a 0xf345fd4bfd81f2)) (q (w 0x300635286c697ff 0x159429e84970ee5 0x17843ec4c038ac2 0xcac4ab45e78bce) (w 0x301e118835c980b 0x19944cf4c09866a 0x199444b4c0b92f6 0x19944904c0d913a))) (q (q (w 0xf544354c0f924e 0x14a430c4c11879e 0x11fa60ac5f71827 0x155c4fb8c178a8a) (w 0x225c20a89209833 0x2424332890e9837 0x26743328978983b 0x50409e87f6983f)) (q (w 0x308e1ea89b49843 0x30960a0813d1175 0x194c345825715c9 0x1bc43528c010e9a) (w 0x96c3294c278c4e 0x189c615c6a51853 0x17143994c2d8dea 0x30c621e8470985f)))) (q (q (q (w 0x11b4187831b172d 0x10e42384b9788e6 0x30d62e2872e9867 0xcdc61bc04106b1) (w 0xb2452a4adf95be 0x1d3a52ac7330e5e 0xb3c1204c398e16 0x1b9c1ac835b0082)) (q (w 0xd6a61dc7330e5e 0xad256fc33715be 0x1dca18dc31b061e 0x173c53a4c3d8236) (w 0x30fe073815c94eb 0x2772620c5d10c19 0xda24eec4290242 0x311608d8c438666))) (q (q (w 0x30e2623c5cf0c19 0x10ec4534c498de6 0xe0c5764c4b911e 0x313e36b8368989b) (w 0x1e32628c70f0e5d 0x166462340138026 0x314e27680a2988f 0x171462ac1110aa1)) (q (w 0x10a42ee874098af 0x3fc089847498b3 0x3176089855098b7 0x1ff262fc0e10ef1) (w 0x318600d8021004a 0xdaa631c6d306cd 0x844084c658492 0x30e2633c9af0036)))))))) (q (q (q (q (q (q (q (w 0x108c39f4c698eb6 0x30f60928c3c98d7 0xda2636c1f51039 0x1c7c4d44c6f8242) (w 0xf7a638c66d0ce6 0xa843e44c738f76 0x154263ac3a30862 0xfc2474c7781be)) (q (w 0x6bc2aa84ed18f3 0x19cc38e4c7b8222 0x31fe19886d898fb 0xf24640c7030e41) (w 0xb6c16f873c8793 0xb6c16f87409907 0x321e3ad8a14990b 0xd841af83350739))) (q (q (w 0xb646318c829913 0x1ddc3da4c6385b6 0x149c3d587e29917 0x1a1615e86848fc7) (w 0x323619a838306b5 0x2af2647c6fb154d 0xfbc5f54c918eae 0x1d7c1c1843b08d6)) (q (w 0x5240a3880a9927 0xb6c16c836c992b 0x31f63368c7c992f 0x320264cc2bb0e45) (w 0x4c0794c9b8786 0x1ee63b987b88027 0x1f6a64ec6a50d99 0xfcc5764c9f8a32)))) (q (q (q (w 0x10ec2354ca18706 0x1fbc07085a69947 0x32963ed87d70ee6 0x2594653c7651265) (w 0xd7c373872e9953 0x1a143d988049957 0x19bc39d46858cda 0x1c1c39f48058ce6)) (q (w 0x251a657c411195b 0x26c2658c7570eca 0x32ce65889450ebe 0x155265ac6a50ea1) (w 0xef42274cb78a82 0x184427c873a9973 0x10442274cbb8bb2 0x32fe2a08c54997b))) (q (q (w 0x113a660c04508fd 0xe02661c3c3081e 0x843fc4cc584be 0x3262663c01b004a) (w 0x1a943aa4c99857a 0x332e137836a9993 0x33362a081110aa9 0x3302667c40b0e7d)) (q (w 0x250c6304cc18426 0x334640486a298c3 0x1142669c5d90e7d 0x1c1c39e4cd58832) (w 0x3366090836a99af 0x172266dc5c510c5 0x2af266ec55309d2 0x1a3c50a4cdf8d56))))) (q (q (q (q (w 0x1d5c5014ce187fa 0x1f64401868299c7 0x339e40786a299cb 0x2d563aa8b550aed) (w 0x194a674c67d0d9d 0xf0c65e4ceb8d4a 0xbf418087b0997b 0x33be20d845099db)) (q (w 0x33c6354825f0ca5 0x2faa679c75719c1 0x1bd421d8c93063a 0x844094c938ebe) (w 0x33d64c280250036 0x33de1c1843908d5 0x10ca67cc66712fd 0x1b8c3aa47c98f92))) (q (q (w 0x33f66578a3899f7 0x2a267fc70f0e61 0x2bfc1b44d018f0e 0x1d7c21b8bea95ff) (w 0xc4421b8bd697d7 0x153a5ebc75f063a 0x4446464d038dca 0x1a945a94c8d87e2)) (q (w 0x34163af86a517ae 0x11aa683c69b0e75 0x13a42474d098816 0x3fc685c5510aa6) (w 0x1c3c3964d0d802e 0x344637e873e9a1f 0x52a689c68f0e59 0x34562b8856d00c6)))) (q (q (q (w 0x330268bc5dd0c19 0x6c2474d198042 0x15442a984e91a37 0x17642e787d89a3b) (w 0x17642e787da9a3f 0x26bc0128c669a43 0x348e2ca860c98cf 0x184a692c50b0ea9)) (q (w 0x16843064d278a46 0xc7418882b49a53 0x85c10983589a57 0x338667084369a5b) (w 0x34be0e781e71121 0x34c60888113004d 0x34ce1af8ba30349 0x2bfa698c0ff1a61))) (q (q (w 0xbc41324aff882e 0x18a269ac6570ca2 0x30dc1ad46298cf2 0x34de2a48482986f) (w 0x2b8a69cc6ff0e75 0x26c0d74d3b8d56 0x1a342e089e89a7b 0x44457c835a9a7f)) (q (w 0x2e8c376835e9a83 0x351609088989a87 0x33526a3c66511dd 0x1e941284cd585fe) (w 0x352e20a83689a93 0x13ac2474d4d8242 0x322e64583069a9f 0xd9a6a8c0670511)))))) (q (q (q (q (q (w 0xdaa6a9c413049a 0x1eb43bc8c3d049e 0x165465f4d558f62 0x351e6a388f49aaf) (w 0xde26acc65d11ed 0x114a6adc2530882 0x176c3084d5d8606 0x358612983789abf)) (q (w 0x21d46b1c66510f5 0x359e2fc856c9acb 0x35a649e8665126d 0x1c7a589c1211625) (w 0x6c2404d6b879e 0x154c2da85a9019a 0x60a6b6c0630a9e 0x14943084d6f81a6))) (q (q (w 0x4dc1284d7183ca 0x35d631a85549ae7 0x30c06280350145 0x35de20b844e8147) (w 0x5ba6bcc10306b5 0x16c0564d7b8212 0xfbc5b245118a22 0x2c525b2c761086e)) (q (w 0x1d8c3954d7d8dea 0x36062e5855e9aff 0x1caa6c1c5b70aad 0x34ac6194d858d0e) (w 0x361e5c883e717ba 0x2ea25e0c6f91781 0x2ddc01d8d898dda 0x1bc43528bd696ef)))) (q (q (q (w 0x2e9e02b8ba69b17 0x15c26c6c6890d9d 0x1af46434d8f828a 0x2c543568bdd08d6) (w 0x364e2ee8b6a9b23 0x361a6cac75b1629 0x21c0b74d978eca 0x51453b85729b33)) (q (w 0x366e28484a894ef 0x1fda6cec5730ae2 0x10dc2364d9f810e 0x198447b4da19786) (w 0x1540b74da391de 0x2ec431d4da582d2 0x36a62a185549b4f 0x36ae34582390c71))) (q (q (w 0x36b60ea85d70c21 0x18da6d7c6270c71 0x3fc3fb4db18c4e 0x33846c84db38226) (w 0x19f428b86ca9b6b 0x36e603082669b6f 0x36ee1fc85c513e9 0x300c08e81270ef5)) (q (w 0x11ca6dec7db0982 0x222a6dfc1f50636 0x10d452d4dc18bba 0x5245b14dc395da) (w 0x165c2e6860c9b8b 0xf4c64c84529b8f 0x83410783669b93 0x373609485629b97))))) (q (q (q (q (w 0x12cc6e7c0791051 0x11dc23c85170a6a 0x373e6e7815a9ba3 0x37326e9c1c103ee) (w 0x28aa6eac47b08f2 0xecc52d4a2b871e 0x25926ebc47308da 0x1d843b389690dfe)) (q (w 0x1bba6edc61d1bb3 0x105c4b44ddd8c4e 0x153c02185509bbf 0x37860ed86128087) (w 0xd841ad83391981 0x379607481569bc7 0x79c0ab4de783b6 0x37ae06784749bd3))) (q (q (w 0x161c2c780430aa2 0x37be35687509bdb 0x15446f5c1091bd5 0x1d7c37f89689be3) (w 0x37ce23e847b0db2 0x1a946fac65d12b1 0x1b6437f89690e96 0x37de4aa847d08f6)) (q (w 0x2cfa6fcc6651291 0x29b44aa4dfb8bae 0x19a4332806711d6 0x29b623b84790966) (w 0x21c26fecdd51299 0xef41fc834901d2 0x11244b28ca90e5e 0x380609088929bff)))) (q (q (q (w 0x1bfc4b486f317de 0xd241e688709c07 0x11d4482810f0656 0x381606f80cf18b6) (w 0x103415c82a10e11 0xd1c2298413082e 0x22e41e681e1089e 0x12fe19584bf12ba)) (q (w 0xef43ab8ddf089d 0x2552384c7310e56 0x381e3438ddf8cca 0x224a702ce050aa1) (w 0xef42278e09882a 0x16443b1872f1c17 0x14d430f4e0d8b0e 0x3402708c7631c1f))) (q (q (w 0x6dc1e987a90162 0x113c6618c9702b6 0x257445c84bb08a2 0x4840e68415001a) (w 0x11ec23c89ee8163 0x340620a89e493df 0x158a664c6f11991 0x384e23d8479022e)) (q (w 0x64a70ac7570e5d 0x1e143c7809501e2 0x257445c8ced060a 0x385e25b8011000e) (w 0xd6c19b83390301 0x241470b88eb0726 0x171443883cd0782 0xef415d8ce30b2a))))))) (q (q (q (q (q (q (w 0x5440b8844f08a2 0x8cc1b04e179bd6 0x1a943a54e198726 0xb645564e1b8de2) (w 0x1c0c0f086071932 0x1b64227844d0692 0x11ec19583cf159e 0x44003895d1172)) (q (w 0x19a44a44aad88fa 0x27be4f788929933 0xf044384e1d923a 0x30406287a9032e) (w 0x20a4054808d0f0e 0x12ec3088517016a 0xbec006895d1172 0xb74052844f0576))) (q (q (w 0x10542288171037a 0x9cc1b340b583aa 0x2a43c387a90662 0xb7405a88eb060a) (w 0x113c22881bd0576 0x344ae88b90976 0x2a60ea841502e2 0x1aac245848d1a35)) (q (w 0xecc48287551766 0x35bc1e784750772 0x385c4f5896501a6 0x113c379895f0a82) (w 0x254444981d5082a 0x172c2ee89691266 0x24cc4a888930152 0x65e2a08df0816b)))) (q (q (q (w 0x11f423d83a718fd 0x387405a894c837b 0x5f205acded123a 0x11e42b3427383e6) (w 0x338c4b243a788f6 0x17a44b489b507aa 0x224c1d78135074e 0x25340f9887102fe)) (q (w 0x11e42b144bb832e 0xec0b3456788f6 0x23aa3c3cdeb0aae 0x37c60458c7f8cd2) (w 0x12ec2b381170f0d 0x2d44998197129a 0x15420cbcded123a 0x65c23a80cf01b6))) (q (q (w 0x12ee13c8652832f 0x1aac3c3c5f70ea1 0x5fc01283b31c2f 0x16dc4b24e1f82fa) (w 0x9400d84749c43 0x387a712c5291c47 0x257c3ae85b50b72 0x389e1ea89ec9c3f)) (q (w 0x16dc2dc896510e2 0x65c70f89690b2a 0x2d64998ded016a 0x7ec0b2808d18fd) (w 0xe4453685251052 0xebc1f88180832f 0x38a633388ea9c3f 0x172c2ee89eb12d1))))) (q (q (q (q (w 0x175c3064e2b8c1a 0x2544715894d1c5b 0x16540b481c103fe 0x36e06980db1126) (w 0x37c60b78df11291 0x37c4715c1f102f9 0x2d46f580db08ea 0x1bdc2b940db9bda)) (q (w 0x38be64c88ea9be3 0x2d605a80db072a 0x1cca06dc2cf0479 0x292c4a64e3187f2) (w 0x376a6f5cdeb13de 0xfe43974ddb8bea 0x2d46f5891c9c67 0x138c2818e22816b))) (q (q (w 0x7fc311861d0aae 0x14bc7124deb92be 0x375e6eb83609c4b 0x375c1d783f102fd) (w 0xe3c1b04dd792be 0xe3c7174e358466 0x38e61f983611c6f 0x38ee23a82311c51)) (q (w 0x3641ad838f1c51 0x38f61f989551c76 0x38f471ace351c5d 0x38ba71cc3f31c72) (w 0xebc0bf4e3d8466 0xe3c6eb835b03f2 0x37cc7014dd78ed2 0x25342e587210da6)))) (q (q (q (w 0x16840ed8dd50c1a 0xfc44388dd712a2 0x23ac1c7835b077a 0x38ec4aa80d90cce) (w 0x2d44268e3d12aa 0x38e44b2891d1bda 0x37ce6ef89489baf 0x37b46f98e1f1c69)) (q (w 0x36471b835c9c3f 0x375e62d8dd71c3e 0x183270fc5c50e61 0xfdc3964e35839e) (w 0x1cba71bc6950e16 0x5f401283af0b82 0x10dc62485fb02fe 0x1d6c3858e371b76))) (q (q (w 0x1542624c95f117a 0x1cbc1d78181019e 0x38e66ea894d0a82 0x11f423d86fd0db1) (w 0x9bc3cf82289c77 0x1cdc04a8acf0f06 0x183430983d7016e 0x1b640ae83490322)) (q (w 0x16dc4a881db145a 0x1c23d8e390b2a 0x18ac0b884b708fa 0x37544a68c4912d2) (w 0xcac71d887101d2 0x2de38b84491952 0x1544067810f08e9 0x25342a080b70b8a)))))) (q (q (q (q (q (w 0x7d406240b79baa 0x145c47588290646 0x92c05280b300ce 0x33640dc815b0c22) (w 0x172c4498121039e 0x1bfc4b4875f1c06 0x1d842fa8e028323 0x189c4ac819112a2)) (q (w 0x1bfc4b486f30dde 0x11f423d86d90dfa 0x37544a6854102e2 0x9be1ed83488323) (w 0x644438873781d2 0xcac6f980b712ca 0x37b46eb89050682 0x2de48e80b5109a))) (q (q (w 0x224a0c8c32b0ae9 0xd060b880b18162 0x2dc4998575909a 0x1e0e4b2891d016a) (w 0x1a12624cdd11291 0x113c31881bd0576 0x11f423b88b908a2 0x1c2c5404477896e)) (q (w 0x255416b84768d0b 0x10540e68233056a 0x224c1ce821b0456 0xffc0bb835b06be) (w 0x2474426895f117a 0x36406787171266 0x114416e81b682ef 0x86c119895508ee)))) (q (q (q (w 0xebc1ad835f073a 0x224c0bf84150242 0x364067891d02e2 0x2134499887103b2) (w 0x2dc05a8ded02ee 0x224a067c7830e2e 0x241419580d99a9a 0x2d442680cf02ef)) (q (w 0x33e05b8933123a 0xe720dbc5411bf9 0x316c1ad835f0462 0xe7619589f085bb) (w 0xedc1d782dd120a 0x24cc6f681850302 0x2dc0678475109a 0x3812067c91d016a))) (q (q (w 0x33c43885c5036e 0x213405b89330f06 0x59a05ac91d016a 0xd608081af006a) (w 0x2de2b885090ae5 0x33e2b985090bfd 0x292a080c32b18dd 0x13a42a941b78b8a)) (q (w 0x33742a843b78aa2 0x1e0e24f89ca88ef 0x18324f8c0b302b5 0x257c7124a8183aa) (w 0xee41d9874e99bb 0x37462dc861c8773 0x25a46ebc6ff1431 0x381621481009bdb))))) (q (q (q (q (w 0x15b2712c5b50aad 0x18c2b84e398a82 0x16fc0be4e3d8ada 0x7542284e3f803a) (w 0x140c0104e41882a 0x391634386389c87 0x1862723c0610ae5 0x1a342474e498b96)) (q (w 0x1e40ad4e4b8d0e 0x393e19583489c9b 0x394604283950519 0x25a4729c5dd1125) (w 0xaec1988c8a9cab 0x11442278369192e 0x252433480791c12 0x24744ae88b902b6))) (q (q (w 0x224a704c84d03ce 0x24cc3af89690852 0x39664e688929caf 0x224c2e581cf0375) (w 0x39644b486f31c7a 0x17740dd4e5b8a82 0x1d6c4b48893039e 0x24cc72b8e5b12ca)) (q (w 0x253405a81711c12 0x3826426891d1c3a 0x395e38785910301 0x382272dc66112b1) (w 0x382648e884d1c02 0x25272ec10514ad 0x252430981930a4a 0x241407889f70b2a)))) (q (q (q (w 0x1ec43c68785079a 0x318c0de82bb0542 0x257445c8451089e 0x5c425b8011000e) (w 0x21c42a0841702a2 0x2564a685411cba 0x21c4078c5411cb9 0x1dac04ac09503c2)) (q (w 0x25a44a686030892 0x12de2c6817c8327 0x11f423d832b0db1 0x5a42c38e2a8f0b) (w 0xe442a0810b13ee 0x1bfc3c289050f1b 0x64c4998ca712ca 0x25a44a68143003a))) (q (q (w 0x329e72d89488327 0x15042b98e5b894a 0x38240c986f30286 0x247405a8e1d129a) (w 0x38ac524817c8327 0x15cc4f580590b1a 0x50c00e86f30a82 0x1cac1d78b729493)) (q (w 0x3c44a48e070e5a 0x1e1437e86ff12ca 0x50c00e878d120a 0x823c6ca4912d2) (w 0x27dc25083b70b0e 0x172c482856f0216 0x257c37f8dd70f0a 0x2592524c5410286))))))))) (q (q (q (q (q (q (q (q (w 0x2562ac8a49012a 0x27ac44985cb0151 0x15040a1809512d2 0x1cba04ac78d1266) (w 0x25405a40a98dca 0x394204ac193123a 0x161c2a8478d8646 0x27bc4a64a498b1e)) (q (w 0x25648e809516e7 0x314a1d3c121074d 0x30465b81f507de 0x20a42ca847108d6) (w 0x19c20580a50a2e 0x6e45368d710c1a 0xe9c4a6815b0376 0x224c09081cf0646))) (q (q (w 0x11aa052c38f02e2 0x3060bd83af0766 0xe3c05283230222 0x744a4866911d6) (w 0x145c30540a5802a 0x2b2430641b98e32 0x842ca852d0156 0x2ae5248551076e)) (q (w 0x6546ff81b9018d 0x4542a683490336 0x1bf4482884d01be 0x5400e895f0156) (w 0x2ae2a089050656 0x76c063819f10e1 0x182c30685170382 0x1c6471a419b8b2a)))) (q (q (q (w 0x37fc06f83491126 0x20c055819b196e 0x25246b888290646 0x1bf44a68c9911d6) (w 0x241419587851baa 0x5ea052c84d014a 0x39543798dbb0772 0x743c28e0312ca)) (q (w 0x149441440ab8b96 0xe3c5158a6d03ea 0xfc44a4866911d6 0xe3c19180c08337) (w 0x66c4a4866911d6 0x37f400e80ab120a 0x2592052c84d014a 0x2d405289330162))) (q (q (w 0x5c40c98095109a 0x16440c140ab923a 0x5f2058c01d0e1e 0x382c00e872f0b0e) (w 0x24cc05580b103ce 0x64c04a884d014a 0x1542052c0b5123a 0x15042e2872f033a)) (q (w 0x64c05a80b1014a 0x2544268dfd0156 0x37544264095923a 0x604201858f13ee) (w 0x1cbc39583af05a6 0x1d8c22485b71cae 0x254448e80b5003a 0xebc0bd40a5812a))))) (q (q (q (q (w 0x24cc055c7670e5e 0x2544a885b7014a 0x29605a801d1cae 0x11ec23c8d810c39) (w 0x18742758e428183 0x1d8c0c9c72b0c46 0x29242a88d830dca 0x2d44af81f3020a)) (q (w 0x2544a880a50b7e 0x2946e6884c814b 0x29648e847b08f2 0x16fc1fc80b10e5d) (w 0x395c05540b18ece 0x161c71f40ab803a 0x2ae05880ab0337 0x6041d787630e5d))) (q (q (w 0x2c60cd801d1cae 0x2c443881d91c19 0x2c642680ab1266 0x38f20c0c76312a1) (w 0x1cba0cdc6db0dca 0x6042df861d0332 0x2944a680b10336 0x247405a809512a2)) (q (w 0x73420a81ba8163 0x2c42e588930242 0x5c442680ab1266 0x2544a8891d016a) (w 0x7407884b68157 0x1d9c0ff861c8163 0x2c472d856e82e3 0x2944a680ab0286)))) (q (q (q (w 0x1bdc65340a5816a 0x2f9c44940ab9c7a 0x1d7430e40b192ca 0x21c20c0c5870b1a) (w 0x6040f98893136a 0x25a44fb8905079e 0x161c2c789650162 0x16342c780ab129a)) (q (w 0x2c60ec844e8157 0x2ae4b280ab0ae9 0x2564252825d1775 0x159c4a641818cc2) (w 0x393a0cdc1170286 0x42c08289051822 0x31fa0cec16701be 0x66c0ce819f810a))) (q (q (w 0x6e62dc8550833b 0x213400e82730339 0x259405589490682 0x254448e80b5014a) (w 0x66c0b640ab812a 0x67c33488eb072a 0xcac137419b83fe 0x66e0cd8948833f)) (q (w 0x161c2c68c490c35 0x6ec1008dce8377 0x2524438817d0386 0x26f44b4417d9126) (w 0x16e430d89c30b96 0x4840be81f91892 0x66c426801d1126 0x2944b280ab1266)))))) (q (q (q (q (q (w 0x247405a809512a2 0x2962dc861e812b 0x113a055ce011ba5 0x5f620a80b5839a) (w 0x259a0cdc3230d9d 0x8cc31c86870216 0x38bc0ff81f30726 0x308c05588708377)) (q (w 0xa1c02b808e8157 0xc8c100838f051e 0x252444980ab1266 0x18e434389651642) (w 0x213464c88eb0466 0x2592055c91d0376 0x1d8c3ae89331bda 0x186c31185cb0ed2))) (q (q (w 0x9be0108cdc8377 0x9ba139cc490375 0x188c386852f0a52 0x257c3b186870e56) (w 0x9bc2c489f68683 0x188c30e852f0a52 0x3fc60c43a792be 0x18dc0ce823b1982)) (q (w 0x6ec36089490c72 0xe9c3b48933117a 0x9cc426834112ca 0x329a055c91d0156) (w 0x372055c0ab0c4e 0x4fc07b83390a92 0xd062a2855084e7 0x24cc4498c2310e1)))) (q (q (q (w 0x2ae0558df2874f 0x224a1dcc1ff1099 0x12de0ff89331846 0x224c4388c231c41) (w 0x15d62db80aa8acf 0x114c39182fb19d1 0x25942dc887107aa 0x18540e085950aea)) (q (w 0x25222bac0ab0c2e 0x4840e0815b00f2 0x80442688931052 0x24742ba893303fe) (w 0x16260108e228aeb 0xc3414382ed08e1 0xe3c5158af70b1b 0x252433488eb0466))) (q (q (w 0x15d44af88bd0ed2 0x185e3438d0e8b1f 0x9be294895f04dd 0x16e42b346c189ca) (w 0x24742c789330acf 0xbd434c458f8156 0x2f0c23883f315ee 0x22f4191838f1456)) (q (w 0x24cc3b48e2912be 0x15d42c789550ace 0x1622055c0ab123a 0x1d9c523456792be) (w 0x162619084728aeb 0x163e29785bd0375 0x24ca38cc4170899 0x7cc0fc884d01b2))))) (q (q (q (q (w 0x17bc2af894c81b3 0x1e1437e85930b96 0x150c04a847b08f2 0x163c2dc81bb04de) (w 0x2ac482832b01b2 0x1c442c940d9923a 0x14143a841bb8be2 0x150c5ed426f8a06)) (q (w 0xd2413780df0ace 0xb4c27383bd086e 0x257c45e89e9143a 0x3046ed894c8b1f) (w 0xd24074884d03fe 0xcac2c7896507b6 0x7fc0c98dea8183 0x155c5ed884d0a86))) (q (q (w 0xef41a480df01d2 0x25a437f89650e5e 0x1bf4195895f0182 0xf344da88928183) (w 0x1e1406081939266 0x24cc08083b88183 0x25a44498bff0852 0x7044f7894d0bea)) (q (w 0x30606086230c32 0x21c40608dd90325 0x2ac482878501b2 0x1d7431040c1923a) (w 0x17dc42684b70d82 0x1bfc1a4896901d2 0x16d44b2856707b6 0x1e1406085b70b52)))) (q (q (q (w 0x247419580d910e2 0x1caa055c0ab120a 0x139c2a780c18dca 0x105c1b440d989c6) (w 0x4a41dcc32b0327 0x163e2a38e3c896f 0xd1a06cc4e501b1 0x26c0634593879e)) (q (w 0x37d2524c5330d83 0x10dc3558b150de2 0x16bc34789550ace 0x27d450a8ba50b82) (w 0x29b64af88bd0e16 0x21c40ed8e530c19 0x29b44b485950b8a 0x2522536c0ab12a2))) (q (q (w 0x29b653687331c0e 0x21c2564c5050d8d 0xfe45ddc9050322 0x32a453683bd07e6) (w 0x29b6499891d12ca 0x73c38f8db70c21 0x1d342e588930dfa 0xc4421e86ad17d6)) (q (w 0x1bcc4af88bd0546 0x2da45dd4c4992d2 0x22f41de8c4915ee 0x37544a6893312be) (w 0x247453680ab12a2 0x18342e58e029777 0x25342d081db0e42 0x247405589511baa))))))) (q (q (q (q (q (q (w 0x37c4e78cb69893 0x4842b381570b86 0x224c2fc85fb039e 0x2ac4a8891d012a) (w 0x355c48249cf92d2 0x4845f787850e42 0x312443889cf1126 0x37544a689690de6)) (q (w 0x31265dd891d14da 0xf7c3dec78b0f79 0x55c5f7878501e6 0xadc44981cf0242) (w 0x22f443889cf17d6 0x24cc008800712be 0x37544a689690de6 0x254462481bd1776))) (q (q (w 0x1c72003c91d0156 0x145c0908bef19d2 0x172c5f5831d0c26 0x2534379895f0c1a) (w 0x29b405589511baa 0x224c49988bd123a 0x25a400381db0b42 0x396453680ab12a2)) (q (w 0x2474055895114da 0x1d7c72c8968800f 0x24744998a6d000e 0x322a003c0ab12a2) (w 0xb72008c95d1172 0x10546a683291972 0x112448e81511126 0x2ac4a8800703ce)))) (q (q (q (w 0x255432e825081e7 0x1ea447582330f46 0xef415d827106be 0x114464b817d02b6) (w 0x10546a68b130662 0xce406e81171126 0x22e462d80f308ea 0x247404a800d12ba)) (q (w 0x2ac4a8800703ce 0x6046f9400d8a82 0x37f4717800d1292 0x24740038177123a) (w 0x3635786c6800f 0x32a45d28bdd0622 0x1e1471d84bf1266 0x25444af88bd0656))) (q (q (w 0x247434387170156 0x189c31c8233120a 0x19a433088eb12b2 0x252433289550d0e) (w 0x5de0f0844e81e7 0x159c2e280f310e1 0x11d2079c5c10b5e 0x24ca0c0c143027e)) (q (w 0x1d543af840b155a 0x2ac4a885cb1bee 0x18ac37e832b000e 0x19744ac86a50de2) (w 0x24743c286ff12d2 0x1d7c2e18ae2837b 0x2a040e4893310e2 0x183430585171126))))) (q (q (q (q (w 0x19744ac86a5037a 0x2ac4a8895f0c56 0x1e1437f89690b2a 0x6f60798965123a) (w 0xc9c2b386ab0d99 0x20a43af85b10b86 0x7240e9893310e2 0x182c28b88931502)) (q (w 0x165405589510c1a 0xb760848aa284e3 0x150437985710302 0x213413885cb16e6) (w 0x1e1437f8969000e 0x25540798965123a 0x67449941bd837a 0x25240c08475032e))) (q (q (w 0x2ac4a8891d091a 0x2ecc04a82730216 0x2566f98007109a 0x24740f781fb074d) (w 0x25220c0c007109a 0x184c0c088290a4a 0x2ac4a880950382 0x6f4482891d16e6)) (q (w 0x25607989650b2a 0x3ce042808b08e9 0x16040c0c4a90ad9 0x65e1db85c9099a) (w 0xa2a0cec26f0d95 0x2dc407941bd84ba 0x9c61c98233051e 0xcdc1458a1b08e9)))) (q (q (q (w 0xd7416380f31642 0x38641388b711762 0x42c6fc89550466 0x21344af88bd0726) (w 0x194a003ce2f000e 0x2cf4449427184ca 0x102c3a6875f1266 0x1a943298245159e)) (q (w 0x1bfc31389690de2 0x1e144ac89550dfa 0x1c48286610cca 0xe9e4a48965123a) (w 0xe9c04a875713d1 0x12fe15c801087bf 0x12fa2b3c10b1495 0x7a422682d904da))) (q (q (w 0xd1c384841715b2 0x1cac38383bd1952 0x1e1471d89690e62 0x1c482832b07be) (w 0x25448e80ab12a2 0xe9c6f986870e2e 0x2562a38570800f 0x2ae37d8145154d)) (q (w 0xdf41bb833b14b5 0x96c1c6828b051a 0x1984334895911d6 0x5141d3c00712be) (w 0xf7e4a480070df6 0x15c31d803908e9 0xdec1bb86eb067a 0xe3463f44bf800e)))))) (q (q (q (q (q (w 0xcf41be4709800e 0x23ac12d80f30f0b 0x2476330866912b2 0x1c0a286fb0e12) (w 0x247648e80068e13 0xf7e4a4870907bd 0x1ba431d80db0c6d 0x189c331895881b7)) (q (w 0xf341a7821b0c76 0x154c08280df10e2 0xe1c482838d11d6 0x1c26003838b1266) (w 0x16e44b288ed0e45 0x224a4aac5950b6e 0x25544a8895d8bae 0x42433e85570abe))) (q (q (w 0x1c2437480db0c6e 0xe1c1c68933120a 0x1c23d84790716 0x157a06dc3df129a) (w 0x253423d847912ba 0x3cc717470987be 0x1c26384895081e7 0x42c48283cd089d)) (q (w 0x21c42b1855f036a 0x7fc0f988931266 0x384c0b6816b0382 0x253406d847b08f2) (w 0x28724aac70907be 0xf344b288710b72 0x6c422783bd079e 0x1bd425f840b1126)))) (q (q (q (w 0x17a444941b1800e 0x158c38481b112d2 0xf7c4a684790abe 0x6c64aa80db08f6) (w 0x114c47583051051 0xef411981c103fa 0x42c1ad835d02d2 0x1c0d88905066a)) (q (w 0x3ca0d8c70901b6 0x24cc0ff816901f2 0x255438480db0362 0x6c637c895881b7) (w 0x255406d813d01e5 0x24741d340db800e 0xe9e3b18a3481e7 0x1caa1efc6fb0701))) (q (q (w 0x12fe38586870eae 0xdda06dc0db1be5 0x1bb41bd47098876 0x24762db854e9053) (w 0x25562db875913d1 0x29da4aec25b06f9 0x273e37d805700b2 0x157a50dc4c70bfd)) (q (w 0x292e23d84790bae 0x3ca536c3290691 0x3ce00386610362 0x157a0d8c1c717fd) (w 0x3cc4a44a778bd2 0x3cc1c68e2e81e7 0x12346ef40f3800e 0x1c07989531292))))) (q (q (q (q (w 0xd7206dc0db117a 0x1d2a079c23301ee 0x17dc66f48bd8bea 0xb36166823c9503) (w 0x2b12551c38506b5 0x113a556c3850466 0x14a469d4ac5879e 0xdaa571c75d0986)) (q (w 0x129469b4b7393be 0x2eee37b856f0ae2 0x2fbe2de809b034d 0x2ffe119833706b1) (w 0x1b1a514c3091451 0x1ccc56886a9061a 0x95c186828c9893 0x31fe37c837898a7))) (q (q (w 0x129a645c6f10ca1 0x326632986550dee 0x329e27085790981 0x1962569c6f915a5) (w 0x28e2654c6a50de2 0x8f266ec421084e 0x18dc1658cdf808a 0xa2a687c63919d3)) (q (w 0x258269bc28f05ce 0x75440e4d3b8c4e 0x79c55a4d5783d2 0xad45688cfe956b) (w 0x84012884e99ff 0x1df26c0c85d0036 0x35f26dbc54501fe 0x277c1b44d7d94ca)))) (q (q (q (w 0xeac15a4dcf8252 0x374e397872b05a6 0x329a6eac1c31bc9 0xd2438f802f0ef6) (w 0xd226ecc3470e42 0x151c6b34935926a 0x1bfc54f4d678de6 0x14940e986109bb7)) (q (w 0x4dc63282289bbf 0x1ec43d687790f3e 0xd1c16087229bd7 0x1442b14ded87b2) (w 0x2a326f9c13706d6 0x164a6fac4170baa 0x22b46fbc20b041e 0x17a420e8a8c9bf3))) (q (q (w 0x22a455688cc9bfb 0xa326ffc6630cba 0x3fc3f54e0180aa 0x2c163148b049c07) (w 0x15ca6b0c4391ac1 0x44c6034e07828a 0x28ee0a48a3a980f 0x38260a0813d0fd5)) (q (w 0x1be4468810b1bfd 0xcd46038e089bff 0xcd45bf4e0b870a 0x10d45e24e0d870a) (w 0x38341158bd3056a 0xdfc5e588d70412 0x38361c28dff1c16 0x383407b81070fd5)))))))) (q (q (q (q (q (q (q (w 0x37fc705837d04b2 0x1faa6ffc385066a 0x96407f8e0b980e 0x38361c2833506fa) (w 0x384e11880370515 0x299445a8dfd11c1 0x221c1ab822b1b86 0x154462828b051a)) (q (w 0xdcc70987eb0292 0x45c1c288d70412 0x1847054dc3819a 0x38340668dc306f2) (w 0x23326e1c385066a 0x38761198e0d8cba 0x384c3f580550516 0x23441c280cd06ea))) (q (q (w 0x2342710cdc30df2 0x388e6e186f91c3a 0xd6457b843914c5 0xcd446b82091c46) (w 0xa3a711ce21070a 0x114c0ae82fb00ce 0x82457c886503b2 0x37fc42080df11ae)) (q (w 0xd641de8e23116a 0xa1a711c385066a 0x388c129837705d2 0x37f2710ce21070a) (w 0x38747104e238246 0x370e6e186f911a2 0x18412d8b050299 0x113c2058a4d06f2)))) (q (q (q (w 0xcd410483bd1446 0x15646e18aad070a 0x388c47086f5039a 0x288e6ff8841110e) (w 0x2c1612c80d30299 0xe1419a8a2306b5 0x238437a8d5b1b86 0xe1419a88871c46)) (q (w 0xa1a511cdff1082 0x51c17487eb0462 0x28ec1298bcb06f2 0x356e19a86fb070a) (w 0xe1451d81471c15 0x288c46283350df6 0xe1419a8c069bff 0xecc57d82b49c17))) (q (q (w 0x382c3f5854901ba 0x28ec6ad8dff06fe 0x82451188c50df6 0x370c1c2833511ae) (w 0x82457b835a9447 0x370c1c2833511ae 0x23426adca23116a 0x10e41298c7f1c1a)) (q (w 0x2ab451188b51ab6 0x288e19a83851b86 0x2dba6adc5cb0ac1 0x198c4684b6f84be) (w 0x37fe33188a89b87 0x221a3e8c7d11011 0x19a44604e1d8bae 0x288c714c8a91c43))))) (q (q (q (q (w 0x14d40fe80c49447 0x284650885609c57 0x159a717c07702b9 0x1a1c6d74e3b8b6e) (w 0xd72721c2331c7f 0x4d44434e538dda 0x8401287ea9cab 0x14e45ed4e578036)) (q (w 0x396e33488a89cb3 0x2c0a72fc12906d5 0x1bc458a4e618472 0x10544434e638d4a) (w 0x399e1de87309ccb 0x1d42734c015091d 0x7fc2384e6b8b96 0x83c1068e5e9cdb))) (q (q (w 0x1bfc2ea873a9cdf 0x22c47328dca9ce3 0x2ffc15a4a239446 0x18e412b868b15ee) (w 0x189c1c78233050e 0x19a446688a90646 0x22d446b82090cca 0x372c4584e659446)) (q (w 0x39d608b85769ce7 0x230273bc429110d 0x39541b54e659cca 0x326272ac20f041a) (w 0x1a6273cc6550a02 0x2ffa73dc75f0d4a 0x57273ec38f07c6 0x2eac3f54e7f83ae)))) (q (q (q (w 0xa3c02b8b711762 0x82473e8a29050e 0x288c45a838f11ae 0xdc7014bab8466) (w 0xa3c14380571756 0xe3c1198e7d1452 0x288c45a88d70412 0x288e73288d11bfe)) (q (w 0x2f0c57b843716f5 0x288c7064b7b9b42 0x2192511ce6511a2 0x37c082834d07b6) (w 0x288c456820b041e 0x2a2e21d8a8a869b 0x2eae329850b094d 0x2f0e0a0808502c9))) (q (q (w 0xdf4045833d0fd5 0x1be412d8bc302ca 0x380e045816e9b43 0x3836107820d06d5) (w 0x7c4706811702d1 0xe5472d4e0d916a 0x396a706c8b51c1a 0x380c4544da19b42)) (q (w 0x23446d08e090cd2 0x22d41c581f10cc2 0xf6c4328e0d1162 0xd344608df7068e) (w 0x83c51188ad0416 0x36865118df8869b 0x235c2e185b11cad 0x1a9c5d384a69bef)))))) (q (q (q (q (q (w 0x34ec1918653051a 0x2334454862704b6 0x1984332866911a2 0x37e65d58960974f) (w 0x22d42ac8ba71181 0x19844604ba79b42 0x2e9c37c8e0991a2 0x38361c48e28974f)) (q (w 0x2e9e6d088b5174e 0x21045d38e5f1161 0xd36107820d069a 0xd2a5d3c1cf1c59) (w 0x8b41474e5b81be 0x28a43f582b50116 0xcf419d825904a6 0x235c1048a4d06ee))) (q (q (w 0x364c4324a4d8876 0x7fc0f888c9110e 0x399619d83789cbf 0x22b4105820f0695) (w 0xef42354e819446 0x1cbc2e288649d07 0x1552742c3bd079a 0x3a144564e878dca)) (q (w 0x1ab45ee4e859446 0x3a2e3b288dc9d13 0x16dc054c0a917b5 0x21943728e5c9d1b) (w 0xd3446e83cd1d0a 0x3ba747ca23115a 0x3c00283e10f7a 0x18323dec29d0522)))) (q (q (q (w 0x1ef40c781891c3a 0xd2c1a688411d1e 0x22b4105820f068e 0x140c3114e1d9446) (w 0x840ff81711d1f 0x24741e684eb116a 0x1b9438687eb10ca 0x1cbc084810501f2)) (q (w 0x235c1de8e8d1732 0xd1c2db8a23115a 0x82c1078e1d1192 0x288c456834d11ba) (w 0x3e43f541719082 0xd343b188dc9c3b 0x17543064e8d82e2 0x63c0c488e11d23))) (q (q (w 0x237445a87bd0eb6 0x1c1436c418f869a 0x1ef6108820f0a76 0x4e622581391519) (w 0x3c00586111b5a 0x13642d34e938baa 0x18340ea81389d2b 0x17543de8e931d2a)) (q (w 0x1e4c3f9875711c2 0xf3407787890f22 0x23247408347031e 0x83c72a81711d1a) (w 0x82c007800b000a 0x288c456834d11ba 0x17540f3860c800b 0x3e37c8be28017))))) (q (q (q (q (w 0x4e61a68e5911b9 0x1b6437e87631d09 0xd3446e82110272 0x83c105834701be) (w 0x4e651188ad1d02 0x5c6002800b1192 0x6bc3728c790aa9 0x21943978a3514ba)) (q (w 0xd1c06f80e9077a 0x22b4105820f0696 0x16dc3b380051446 0x21920c7c34d11ba) (w 0x48c0c781f91baa 0x1451188ad110e 0x1f0c21689c0831f 0x73c0a987bb0ac2))) (q (q (w 0x39bc1a3860d07c2 0x23242ea8e8101d2 0x83c0b888b5031e 0xa7414b82910416) (w 0x1451188ad069a 0x54c2168a8c82e3 0x1f9c74a8611039e 0xf843dd87c10f86)) (q (w 0xd3414e82970522 0x288c45680e90baa 0x13d43688ac68523 0x1fb43d582979976) (w 0x79c3088e9509b2 0x1ef473783470522 0x83c2ea8e8101d2 0xd3446a88b90416)))) (q (q (q (w 0x5c40028a23115a 0xa4637c8b6e82e3 0x23240c781391169 0x145c308413982e2) (w 0x21942e28e1482e3 0xd2c1a380e9077a 0x1409c88e10e16 0xd3446e820b041e)) (q (w 0x2842002ca23115a 0x45c37585651712 0x175437c837706f2 0x57c3c287ea8273) (w 0x96c1468e510116 0x12a20c7c3230df2 0x219214ec50904b6 0x380a1a6c0df14ae))) (q (q (w 0x235c72b4791872a 0x5141b588b08f27 0x2314107820d022e 0x141435b47bd800a) (w 0xad434786c70d9e 0x235c1048439086a 0xddc1298bdc8d6f 0xc8c52686b708d6)) (q (w 0x37fc1c588d70412 0x63c71446b791a2 0x8241c58d870d6e 0x1424012418f91ae) (w 0x16bc3f58bbb0ae6 0x22c2a08551076e 0x28b406f816b010a 0x1bdc71088a9072a))))))) (q (q (q (q (q (q (w 0x22b410588d70412 0x22c400288c51446 0x21920c7ce09031e 0x83c1a383cd01e2) (w 0x22b400288c50416 0x1ef40c788b51446 0x1abc2718792831f 0x8f418686c70d9e)) (q (w 0x2b4431c8637008a 0x28d4371870d0802 0x235c10486871b0a 0xef41a346b79446) (w 0x288c456820b041e 0x1ade2e286b68f27 0x15042aa84870c61 0x8441058e8101be))) (q (q (w 0x1ccc33e8005118a 0x171435b88cd0f26 0x1a3429786ce8c63 0x21940748e808d6f) (w 0x22b40c788410c62 0x15045ed418f9446 0x63e0c788dc8c63 0x6e443247939b42)) (q (w 0x83c105834707b6 0x6e651188ad031e 0x11cc20583891ce5 0x1e4c45a832308de) (w 0x26ec1c48d088f83 0x221c3b785dd1162 0x83471088a90646 0xd1c1de8793116a)))) (q (q (q (w 0x14e40dc88c90416 0x84451188ad0db2 0x6e6107818f0dfe 0x210472f87c11c51) (w 0x3a041de80df0372 0x22b4105820f068e 0x1e4c45a818f1446 0x362c6e188a88373)) (q (w 0x102c1de846f0f82 0x8241078dcb068e 0x288c456820b11ae 0x6e44708793116a) (w 0xdec19d8d2a8423 0xe2c21d814508e2 0x235c10482111162 0x23843798793116a))) (q (q (w 0x84600288c50372 0x7c443283db068d 0x22b4105820f0422 0x1e4c45a818f1446) (w 0x1d343528e08831f 0x23140dc88e10de6 0x33644584211800a 0x83c106843b110e)) (q (w 0xef4706846a8f83 0x83466c88b1068e 0x288c456820b041e 0x8443898d2b110e) (w 0x23840c788410f82 0x22d446b82090372 0x273c70e418f8f26 0x397c0b48b8b02da))))) (q (q (q (q (w 0x3a2c00288c5028a 0x37da0dcc389031e 0x233469d8551093e 0x1446285410cca) (w 0x82433088d08413 0x3a0443280df1182 0x63c3b488c9153e 0x237437f8a23115a)) (q (w 0x37c074886514ae 0x6e442085411d02 0x144628a23115a 0x82622e83768373) (w 0x39dc6e5421182da 0xdf20dcc1b91162 0x2d8419e8571053a 0x273c04587eb0a92))) (q (q (w 0x22c437d838d02d6 0x83c10687bd1552 0x6e445a8005118a 0x368452b88dc841b) (w 0x210407488650a82 0x1446280df041a 0x288c45681b9116a 0x1d7c45a41b99d02)) (q (w 0xd32106c8dd1b42 0x83c1a3834b079a 0x150451188ad0416 0x1d6c45a8005118a) (w 0x8340dc88e1031e 0x38a40dc88e1031e 0x36e06d884c800b 0x18920c7c47d0fc1)))) (q (q (q (w 0x1d6c71b41b988fa 0x8363ab8e628417 0x3052107c3851811 0x1bc4615429d8eba) (w 0x11f637d8dc4869b 0x2fba312c6fb1475 0x19b4653479383ee 0x3ce1c980f28f7b)) (q (w 0x22fa3e0c38d1785 0x1c2c57547c38b5e 0x1fae0e88cd48fc3 0x27f23f9c4cf15c5) (w 0xe0c5df48419966 0x21963ae88da909b 0x3412443c10b1831 0x1d7c5bd48a98de2))) (q (q (w 0x22c63af8ce0915b 0x36d245ac6f316a9 0x1d6c6c848b98ebe 0x195436e8658917f) (w 0x3ce19c80f28cab 0x22a232cc5451a19 0x199c4cb48a98992 0x13b40d548c18cc6)) (q (w 0x8ac65041ab89d2 0x140738c5e918b 0x32ac3728d749193 0x3462466c72f0e66) (w 0x278452948d1804a 0x368a46ac5c50222 0x1ec42848d79742 0x89c1a5407b96ce)))))) (q (q (q (q (q (w 0x23763ac8abc91b7 0x1cca470c75d1c1d 0x443dc44eb89d6 0xd9a008c005060e) (w 0x120a3dcc3a3074a 0x1bb401c894f010a 0x4a40ac494f8426 0x27864cd8cc6939f)) (q (w 0x1cca4fec6f50ddd 0x35e21fec68f07fa 0x4742b04a238726 0x21412c828a9477) (w 0x50c09f8810949b 0x297633388fe94a7 0x1ebe3d787f50bd9 0xdaa3fac969135a))) (q (q (w 0x3662571c12f0666 0x3dc0b44aeb820e 0x7fc0b74b55827e 0x2bdc12b819696cf) (w 0x11942698bd1050a 0x5bc021816b08ee 0x1b8404580150032 0xd841f883f3066a)) (q (w 0x301c376810b0462 0x17242aa41978722 0x2dbe26284d108fe 0x26225bdc48f0aa9) (w 0x229a5c4c5dd0bae 0x2e265c488990baa 0x268a5dfc5a10e45 0x19844d24bc38cc2)))) (q (q (q (w 0x42c4a78b6e97a3 0x168441c494f8426 0x10a45464bef9036 0x262a604c1350bd2) (w 0x30664b78c158cca 0x21ca615c2550509 0x19844c64c5f827a 0xa34728894e98f3)) (q (w 0xfc41f981970722 0xa040b7494f8466 0x19644a7428188ca 0x42c1c882810466) (w 0x28a461582b48503 0x11dc5b784d3010a 0xfc410b86ed0672 0xd741f783f307c6))) (q (q (w 0x65c1c8810b06c2 0x253e2418b6e88cb 0x134c15a82f10d31 0x119c4a7854508ee) (w 0x84c0cb83f307c6 0x2a3c13c822b0466 0x9f40b5806102de 0x119e1c8810b08ca)) (q (w 0xd6c6f18bb30ea5 0x9f40b5806108ce 0x119e23283910216 0x154c23f80851535) (w 0x42c1ad86ed0672 0x119410981970722 0x1194233828108ce 0x20740ef8862832f))))) (q (q (q (q (w 0x7240e9881a8503 0x3a3c30e42818502 0x119e2df873088cb 0x134e2bd857d0c15) (w 0x2a8a2bdc57d0fbd 0xf4c390457d866a 0x253e0f18d5c8fbf 0x2a3e07f8b710cb1)) (q (w 0x2a8e02a80590add 0x2dbe38285df0e75 0x30ae09185e91421 0x178609185e10ac1) (w 0x1272653c9db0e79 0x179451c47d58faa 0x1552655c0050bbe 0x7340ad4cc78dd2))) (q (q (w 0x13643064cd58246 0x1457444d98c22 0x5d6002817495d3 0x252a34fc0050d3d) (w 0x143b6494b800a 0x1dc600287708edb 0x1dca3bdc0050ef5 0x143bc4773800a)) (q (w 0x1ec600287b08ef3 0x1eb23d9c0050f65 0x143bb47ad800a 0x1ea600287a88eef) (w 0x300a150c0050541 0x1467e4c03800a 0x28e60028a3899c3 0x3292676c00519d9)))) (q (q (q (w 0x140094ca5800a 0x31d60028c748027 0x355261ec0051879 0x146de4cfd800a) (w 0x33760028cdc9a0b 0x376249ac0051269 0x146f54d09800a 0xbec28b86ce800b)) (q (w 0x346628c8a389a1b 0x21f205ac41d0169 0x1e9c1284d5581e2 0x19744944d5d8ef2) (w 0x1f5c3f74d75924e 0x17fa3f7ce950faf 0x1de43d845ff8b02 0x33e2d780ce9af3))) (q (q (w 0x125c35187731011 0x20264db8ac709fa 0x361e3f183031471 0x113a6c8c61109b2) (w 0xdf26ccc41d03aa 0x189c6144da193a6 0x25fc11088f09b47 0x1fc3b6877e9b6b)) (q (w 0x8a43bc87a08eff 0x6c01088729b7b 0x13026e1c991004a 0x7846944dc58ef6) (w 0x37660fa846e9b97 0x10ec42489e7107d 0x72441f4deb8816 0x1bec0a385709bef)))))))))) (q (q (q (w 0x13a42754dff8a92 0x380e7448d9489d7 0x38261468039050d 0x1954578c21515e1) (w 0x383e1c38bca9c1b 0x1eae3d587ed0b49 0x1fb65dd84a90add 0xd1c1a4802f1b79)) (q (w 0xb4c164846e9b7b 0x1794249855e8593 0x1e563b887949c2b 0x387615182ad0805) (w 0x195a710c38515d9 0x38a637b825d094a 0x38de2e985cd0fb5 0xddc5fc825315ad))) (w 0x15af 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1182075622925584638699248678375628351238979588),(3,1491011),(5,4685909894469454929945),(6,1153051260871901359),(7,1071983720276738231),(8,1176501089039917271056484411686916),(9,19949194611137382822494212),(13,1053962173398220933),(16,1053962173398220935),(18,1053962173398220947),(19,702641815212294172),(26,66497856775238581711192197),(33,14765670533),(46,13825794191),(61,83572547723273),(74,1108007568822427798),(81,515044718053547161499015979150),(82,9445746397715199426717),(84,9445872500154838778004),(85,122060220588185),(88,292768064666312729),(90,571992890830741529),(91,1108003719927685270),(96,1153060608667254995),(103,5152358511344605742170644275675286),(108,140754468610253),(109,548888),(120,139102650605721),(121,1031423831812808851),(128,279253417023758361),(156,571985728915503451014106456151),(184,114905475432480),(186,2150128559605231334346751075393563),(187,436884902144081949),(188,9224371956933029240979),(190,292766964819157017),(192,74357424408490929508958342),(199,218259904036963),(200,270246217769000985),(201,571992890495352854),(203,1008912431551160473),(205,1153051260939149481),(206,77380661366800326631866544),(207,562980193548083220),(213,7564052382712339865754),(216,571992890360979485),(219,139102650605716),(220,213861857525859),(221,9408852908469007302810),(222,8523224517304988532871),(260,77680605182215324253298838),(261,1148557008569901229),(262,140204712976574),(263,824258248953725061),(264,636359517652707936282487210120),(276,10773348923201055662084),(283,828761848849604741),(286,810742502202318980),(287,1026919682631073957),(288,1026915284316102788),(289,1026919682631049348),(296,10847144907794660253702),(306,819750800968704134),(307,1035923583082487942),(308,1035927981531652230),(311,1153061706366836926),(312,609138438938087841323099160710),(313,968373436022988947),(320,85771571437601),(328,1071983720276615343),(331,4685909891720273322016),(334,140202833838287),(336,1806001728584532012),(340,9445804942310728138925),(356,9445800424966601416864),(358,810740302977540228),(366,125908175495301),(397,8633945523490613641361),(416,14765162643),(422,1148544913740587177),(443,855785096552431766),(447,9076653869361651949718),(462,292764215905853465),(467,1139536614907412668),(475,14094540948),(476,571992890495377430),(484,68725651234845),(495,7932955736241568268438),(510,1153060607593193645),(514,9298023808193998979227),(539,9408893426020367302818),(545,633902378359559148983006216366),(562,1153045214430617760),(563,9335178530961348853917),(570,80273342496835),(571,9298167939327006572692),(574,118210789040263),(575,887298196832829572),(576,896305396087570564),(577,950348591616016516),(578,124804368744580),(583,125358017388676),(590,12027736546106405347334),(595,117661570228358),(596,126457663250566),(597,126458200121478),(603,4685864843627626668057),(605,74357719596934550607175845),(607,140204712960220),(608,15053020595190753755202),(610,923326993851793540),(613,932334193106534532),(616,986377388634980484),(617,53332421533776),(618,119860593524899),(620,53332622811168),(623,563017029805252677),(629,1153060606586691772),(648,122607224676495),(671,1751949738842415122),(691,120960708944025),(695,122060220711062),(698,9335178524913699397813),(701,1801492083522560018),(702,846777347407683732),(708,77378373745326615426236561),(710,77378373727307269114462368),(711,1108007568822427783),(713,562985691106394148),(752,409875400349704217),(755,122407650373614628820762655),(767,1144037465621504206),(779,1153060608197230779),(786,7932928714643804070023),(788,15436906723),(792,139103322169492),(810,130857387475110),(812,15302303891),(833,1639370194458083372),(834,9445881522747591794845),(844,77380550686334786272100524),(847,314470321470415540720478142508),(849,1648378493358686254),(859,1153060607928934576),(864,62871706577752443885592712),(900,9408708773487305867414),(908,571992890830938160),(923,562979093835128857),(936,1153061708313116862),(937,963869838073323654),(950,1751936540138848260),(951,571987391796207641),(952,1769950938648330244),(953,1787965337157812228),(954,184665178586136593),(955,1751958533056086060),(956,1823994134176776196),(957,1842008532686258180),(958,7748447747163028619411),(959,178283314408939000453610389508),(961,1148544913002610895),(962,9076626847212990808211),(963,9445881514501254799550),(965,3252501),(966,869287647956377735),(967,3318037),(968,7121204408760111628421),(969,8301958157414907936913),(970,163424406791147737239764647940),(971,3252503),(972,3318049),(974,3219749),(975,3252517),(978,3252519),(980,1769972931565568044),(981,262472305979671133941301526556),(982,1783483730447679532),(983,2555846082366163931527589801771038),(984,1819512527466643500),(985,1842030525603495980),(988,33539064520742),(990,15053034108739421585474),(992,6752269527285920596103),(993,17181941979),(996,120897230824728158263427102),(998,3350847),(999,129202415255684),(1000,3006791),(1001,3318087),(1002,15053002574194771812358),(1003,12876304794493026664514),(1004,14942340130748496445506),(1005,14610298737421724516418),(1006,1787978535861379090),(1007,563017029805154349),(1008,77078282130749907755303060),(1009,262470492148165809933201719312),(1010,3318097),(1011,3318109),(1012,3318111),(1013,35737282273297),(1014,67103316016394208050987140),(1015,2515281262251981717995589676318748),(1016,80273342496875),(1017,1148556458747240655),(1018,628911624662493794067850821662),(1019,756685010740740136),(1020,1026900988382969956),(1021,80273342496840),(1022,864771401797632064),(1026,8523702366),(1028,172881887401904745725890694958196736540676),(1029,1134987379439861884),(1032,1143994578694602878),(1033,963850593599782998),(1034,819735405523927094),(1035,1035908187637710950),(1039,657604719426961424),(1044,9076748448252428738710),(1045,70730683699002957085638806),(1056,8117432152838212714560),(1062,77379886400858108795830432),(1063,684627416702812184),(1074,1148557008301211796),(1081,1008886589873487968),(1091,8117382633035467374724),(1098,80273342496798),(1108,1148544912331382946),(1110,77077654945955001257967776),(1112,77078356106882335416688802),(1114,5172633490890096238072543470485671),(1116,631425893670486598186979205282),(1117,810728206269186100),(1118,77380661420849021799112919),(1119,631425893670486598187381883042),(1120,15436906537),(1122,9334921796642577686697),(1124,14942159953224739758086),(1126,77380587539282837779161236),(1128,8634058124478226407589),(1130,140754468380829),(1131,1884328),(1132,569517405582540486678446145689),(1133,454892702778163205),(1134,9408979023553500029150),(1136,9408852909568585629841),(1142,1134992872366907445),(1155,15301410857),(1166,139103322128580),(1167,1867817),(1178,2150098844208105591415719610859524),(1189,2150098844208105591415721020260358),(1191,292766964148019217),(1193,7268841412844082880644),(1194,140204713017569),(1195,391848905400533023),(1197,1040455772025577638),(1198,74357461130824696754151574),(1200,1040455772025577641),(1201,5192923325413826708133835431026844),(1203,623990997887383082222459519124),(1205,1153052361860325581),(1241,292766964819165215),(1242,292766964819157021),(1243,463922444504809545),(1244,6936804533563372576901),(1245,69827377741886),(1246,572025878461472799),(1247,6383316631413488566420),(1248,69825297276990),(1249,9408852908468268966048),(1250,108313439240333),(1251,436896997308620825),(1252,7121289988699581522068),(1253,1148536116574019782),(1254,572025878662799391),(1255,391843405828882440),(1256,1416241616446957777358985134688689933623803908),(1257,130857387319462),(1258,1153061708313116883),(1259,9408893443614701092999),(1260,66498963579883003948712076),(1261,67624126308374),(1262,572008833413799961),(1263,51682885394454),(1264,1026940575633997924),(1265,9445872513899875238061),(1266,34088551882774),(1267,391847256133115935),(1268,1153061709319864540),(1269,1148539965200285846),(1270,69827377725500),(1271,5839020087),(1272,2988516668874395099151),(1273,833265447134036008),(1274,1148557007965921468),(1275,120960373399705),(1276,77379369779402714337017896),(1277,77380661434345523942031424),(1278,9408965501757622247602),(1279,274854729019115366590001463342),(1280,869283249036984350),(1281,1153061709319733436),(1282,1148557007965921461),(1283,9408852909568585900192),(1284,77378373466070448683270174),(1285,139103590695108),(1286,833250047998476328),(1287,833201119059836952),(1288,572017632124526614),(1289,833265441161150488),(1290,1153061709319864508),(1291,6863004042621361627236),(1292,572024229194113079),(1293,1144037465621381325),(1294,1148557008301686972),(1295,125359358795872),(1296,869283249036443676),(1297,6936791021115223023769),(1298,84122639171612),(1299,1112492474403037332),(1300,8633945523490613698722),(1301,9445602263833614033056),(1302,30240126828564),(1303,787363113913812898912548536350),(1304,756688860037414952),(1305,84122639335476),(1306,1153060608197492924),(1307,833250047998459944),(1308,262470492037476332793191841836),(1309,423386199231766547),(1310,103366442524819),(1311,896315842521899142),(1312,9445602264933595545769),(1313,6936804533563641110676),(1314,1153061708178522287),(1315,9445872513898734166197),(1316,7563957791726800871560),(1317,53332152967199),(1318,6789226070776663449735),(1319,572008835561603134),(1320,7010591510957722353799),(1321,9371914347487110922366),(1322,633901773306272447823716139170),(1323,139102315061396),(1324,833250047327371304),(1325,1053947328648847525),(1326,139649252048997),(1327,1071983718196240553),(1328,9334881264245931221140),(1329,7010591510958125162646),(1330,9408893424920318804130),(1331,6641553030194527731764),(1332,7895931627206777421888),(1333,869295894495002760),(1334,98410317651988),(1335,725165861937872926),(1336,101166412488840),(1337,8301741982433502462088),(1338,69825498669118),(1339,572004986935361567),(1340,9445872500154973159629),(1341,1153060608801546416),(1342,9408668240540568174742),(1343,1144019321397624999),(1344,9445881522749001441487),(1345,1144045712428294318),(1346,77379886544987041975279776),(1347,1153052360450777257),(1348,869294245496037512),(1349,77380661164109754487087264),(1350,572008835561537558),(1351,101167217844371),(1352,968358042658701342),(1353,689133764974657566),(1354,7932928714643804045462),(1355,968375087236669593),(1356,9371635123209427206198),(1357,869295894495019144),(1358,77380587377133459179020441),(1359,563017030140600349),(1360,563017030140657693),(1361,122060220211335),(1362,648554083757924382),(1363,135254830145686),(1364,571992890495352870),(1365,6789122481387425824901),(1366,1031424932129874068),(1367,9076816018191502762162),(1368,45633759518740),(1369,684600476050317336),(1370,83569393803297),(1371,21103746043025664075431042373938323519),(1372,571992890025443359),(1373,572010483352469535),(1374,9445881522749001547998),(1375,572004985123282975),(1376,9335106447525834768546),(1377,32989040255012),(1378,562985691710398496),(1379,572010484829143110),(1380,1153051261006373040),(1381,571992890495336480),(1382,9335160511064274591891),(1383,34088551882790),(1384,9335106447525364908189),(1385,9224412492627606724791),(1386,9076816018191838306487),(1387,5172593862300327173842513933123734),(1388,571992890495377446),(1389,633896029395834131954581897373),(1390,9445602264932790042685),(1391,8412562077158187901096),(1392,140753461969069),(1393,47832447107091),(1394,1148555905367113890),(1395,9076816018191838306482),(1396,314473646127153998484904353836),(1397,6789217058628868120709),(1398,846777897297813668),(1399,4746655843864697994391114873102486),(1400,8634116660276118233255),(1401,130300517498972),(1402,9224480046622017282195),(1403,8633945525140149616802),(1404,8633927506343123763357),(1405,828761849185280148),(1406,71333560125763489279221905),(1407,572008834085085206),(1408,756683907134595081),(1409,1139536614974136484),(1410,64684283618913795192324247),(1411,864776896871931929),(1412,69825297104947),(1413,436900847075696665),(1414,83019436843078),(1415,122602056810528),(1416,81915763957782),(1417,292764214899236889),(1418,9445881522749001547966),(1419,819702964561322007),(1420,328780366661976069),(1421,30240126844950),(1422,14093623317),(1423,391851654179504150),(1424,125909249327237),(1425,47833453846550),(1426,238708374114467845),(1427,1108003719927218271),(1428,68725651243059),(1429,563000534983155732),(1430,7674624745369370738828),(1431,125908846542981),(1432,120960373522453),(1433,9371909852130196578344),(1434,1126035161940942995),(1435,8523260544995784310824),(1436,7674552683927042113669),(1437,6789122479188067024919),(1438,292764215905927199),(1439,436900847075713053),(1440,1108009767241474203),(1441,53199193175658590463164552),(1442,292766963879641105),(1443,67626274054214),(1444,623979815286658158755778363540),(1445,125909249663140),(1446,14430011540),(1447,562985690770677785),(1448,572024228724351007),(1449,140753461944496),(1450,7932928713543084351635),(1451,117658684162199),(1452,5192876272810894574414864539975825),(1453,5192928278684144909916849378164881),(1454,117657945956485),(1455,9076811512392852299974),(1456,118210789040275),(1457,135254360244374),(1458,42373889006622803336390581270682534036),(1459,8301904129062719357064),(1460,8633945525139679756445),(1461,563003286043746333),(1462,9076694401758298259591),(1463,69826371084375),(1464,8449437547607555735699),(1465,423386197419933718),(1466,828754151395762311),(1467,6789217058628868055173),(1468,572025877991710751),(1469,8412706204991989383300),(1470,5192876272810673208979631618916509),(1471,828761849185206425),(1472,1153045214564835488),(1473,1153045214095073440),(1474,4990042272347147856988088550359193),(1475,9076870067985174544455),(1476,139652338819167),(1477,828750302635278469),(1478,115458654150789),(1479,1112490273768939653),(1480,633896029395852146904256495776),(1481,8523251547150365376687),(1482,1071986468787331248),(1483,5192876272810820787439669213397137),(1484,1153060608667295932),(1485,9408708773487305965734),(1486,1108012517094375535),(1487,15435628585),(1488,1884201),(1489,125355601207437),(1490,1153060609606852796),(1491,436899747228540953),(1492,115461875736729),(1493,74357461319992924943204486),(1494,77380661366797577248817318),(1495,1022420481855627428),(1496,1022418282630906004),(1497,118210654806169),(1498,77380661420849018577494191),(1499,1148548762367180966),(1500,77379960255393895804166304),(1501,8523395679379461947524),(1502,9445602261633180622909),(1503,563009333559263261),(1504,8523224525002509566087),(1505,15772467273),(1506,628947895979257966596365402260),(1507,8449437547608159715461),(1508,77380661434325732129390767),(1509,9076626847213997645974),(1510,1153052360450637933),(1511,8523251547150365401238),(1512,138553901154377),(1513,631420148985217473379543826582),(1514,1148524020133961878),(1515,77078097870502242115002530),(1516,101167217795225),(1517,139103322128532),(1518,9335106449725394895010),(1519,1135011022027219100),(1520,9445881518900173586611),(1521,1108016365720871110),(1522,69827377872958),(1523,572025877991792671),(1524,9297978754048064987190),(1525,77078097852481246535712930),(1526,1134992872836702269),(1527,9297861653862831333392),(1528,1135007169977704471),(1529,77380587570812985120686244),(1530,572025877991768095),(1531,391848905400434719),(1532,631420148985217471730276384918),(1533,571992890830749727),(1534,756688860038086696),(1535,8449455565305607004329),(1536,1153061708178972848),(1537,119989355976491107170304004),(1538,391848905400557599),(1539,828761849185247365),(1540,69824827285535),(1541,17047519358),(1542,1867806),(1543,15302311990),(1544,810733703222796349),(1545,1153045214564942031),(1546,125359358738505),(1547,950367834143244420),(1548,15302656096),(1549,100060390498367),(1550,15302295604),(1551,16913301628),(1552,6752265019837868179496),(1553,562985691240456221),(1554,6752319063033396625460),(1555,633902377658542324192136994978),(1556,9076870067985174683817),(1557,572017631654305817),(1558,1148544913941913769),(1559,1153060608666992797),(1560,77380661164109754017374368),(1561,77378373727311667630825632),(1562,1153060609606516893),(1563,846777897163571333),(1564,9445881522749001416894),(1565,633901773084911518939671339176),(1566,14647012062339038109700),(1567,144131132672245765),(1568,436899747496984607),(1569,34088551628819),(1570,34088551653395),(1571,572010485097168925),(1572,5192923327529963504891684208263325),(1573,869299739899117598),(1574,869298094457921700),(1575,45633893752854),(1576,1153060607593251003),(1577,1040432680737775752),(1578,120960373399709),(1579,139102315258013),(1580,572017632325591071),(1581,99515802632259),(1582,120960373399685),(1583,67706598095883976588689504),(1584,981897982156210240),(1585,69822679752751),(1586,247725470047715335),(1587,1144034165945630846),(1588,9408979023552426025150),(1589,572024229194063903),(1590,869283249304879120),(1591,279253416822431769),(1592,16912310332),(1593,117268165960611931365933084),(1594,311992928795602618697247981598),(1595,14765670421),(1596,126458870366281),(1597,68916889231285583149793437),(1598,8389484636),(1599,8523251547150365376678),(1600,68725651243067),(1601,69827176046639),(1602,69825296998447),(1603,1148557009039663292),(1604,58035376132517817715196052),(1605,1148548762367180998),(1606,106115154485405),(1607,122060220588182),(1608,1148557009711120606),(1609,9408839382824302059682),(1610,9298127387684947132540),(1611,30239858483222),(1612,8781690634858308878470),(1613,68725651284027),(1614,1153061707843240112),(1615,980480551227314684194674253890),(1616,1139516820879220900),(1617,77380661164111953577566384),(1618,168797668150216573936684183442075429158916),(1619,572017629976780822),(1620,140203236311206),(1621,2576128491667288936085707345477676),(1622,69825297104955),(1623,69825297129531),(1624,141304223744064),(1625,141295700901952),(1626,1153061707843354814),(1627,120960709066900),(1628,103908211408928),(1629,572024229395554336),(1630,572025876515348512),(1631,120960708944029),(1632,108312969494662),(1633,562985691508899871),(1634,74357461157846294518423702),(1635,124809335308436),(1636,1148555359436914878),(1637,2029367050631890780169),(1638,990910128676315293),(1639,105011884277854),(1640,1783486482179801134),(1641,572024229395554366),(1642,391848903789715464),(1643,69826370846779),(1644,247725469846462489),(1645,139103052218396),(1646,2576128490155799620174094440783916),(1647,887308094182588581),(1648,21103644601263457654040081686669410348),(1649,140204712886460),(1650,269902968788186869195566759980),(1651,1837529677708247086),(1652,71335072983966311997833381),(1653,1148553160413692070),(1654,14905446628855839596585),(1655,571992890025566240),(1656,1108012517094252719),(1657,140204712566957),(1658,981902380337037398),(1659,77378373745326066475860143),(1660,125358687567913),(1661,9408947493957323702462),(1662,144296838723706290810476723457673614475268),(1663,626468995135826796303411855517),(1664,292764215905869846),(1665,16846127300),(1666,17614177713508382658974751463701684228),(1667,131400163344478),(1668,170161456337575601869779096912309474443270),(1669,125358419640452),(1670,140753326710833),(1671,8707894651363075195048),(1672,137997232881726),(1673,1153060609606516909),(1674,74357129229057802105979026),(1675,572010485164277791),(1676,17614238560735380151456110419145769004),(1677,8634103167071704154309),(1678,8634103167071972606100),(1679,122408425186410819356295234),(1680,119688342092277903713206338),(1681,121502545199136),(1682,77078245480477032680317118),(1683,436899746557460497),(1684,563003286043754525),(1685,1053948428160475298),(1686,103366442524835),(1687,105559626096665),(1688,99515802632220),(1689,4624854909797813294788254985568404),(1690,74357461319984127709347974),(1691,828758550046343304),(1692,69827377872990),(1693,1040457421293019305),(1694,66498484090639526938181777),(1695,140754603188429),(1696,70728949664524332602507421),(1697,68916557090809215412502669),(1698,963817602948472855),(1699,15302197288),(1700,14647174186978827886598),(1701,292764215704543254),(1702,292764215704543257),(1703,130307430326404),(1704,792726454291169289),(1705,463906499438460975),(1706,9335088447419096809500),(1707,79171347292193),(1708,126455112310824),(1709,122601385639958),(1710,252559716987521837668862312452),(1711,436893149621911583),(1712,74356059178275094828277929),(1713,125354795147292),(1714,15302098972),(1715,140202431144134),(1716,15302393920),(1717,563017030878896181),(1718,579423948211471653439678988439),(1719,119859250946199),(1720,436900845800595473),(1721,727939573918184966781059522583),(1722,126459139506230),(1723,571992890830938144),(1724,262463237744553761983627837444),(1725,828750302635163781),(1726,633902378470239620021729198242),(1727,1139548160517742812),(1728,981897982155882520),(1729,139103322013844),(1730,1153060609606852828),(1731,144294679032498808326202026140991415001134),(1732,107764287692953),(1733,9408893446911222489250),(1734,1153047412648550576),(1735,9076798001593969991833),(1736,1182071540700742911102716243291304700766699552),(1737,572025878662602781),(1738,9408979023553499766974),(1739,76473192036147686804832416),(1740,572010483352567839),(1741,126458804101254),(1742,9076834030390988685446),(1743,50780529785106249844572200),(1744,74357719596911461265621142),(1745,9076870067985376010409),(1746,828750302635262087),(1747,8449491592453157060756),(1748,120960977502356),(1749,125909249466541),(1750,436896997979987999),(1751,129757876101284),(1752,129757876101316),(1753,815243901531111464),(1754,8412679160296561352741),(1755,99516138307731),(1756,1035923583082487959),(1757,140204712665245),(1758,2028404386586195586886435954900998),(1759,5192876272810820796447418223927441),(1760,756674562896945192),(1761,1008926177124515936),(1762,262470492037476332790507159556),(1763,563003285842878496),(1764,563000535318634528),(1765,563003286044024861),(1766,391858252256043033),(1767,423386197889835033),(1768,1153045214564450461),(1769,633901773896631326170330546338),(1770,238707824627228694),(1771,572025878461554743),(1772,77378373754336014173970577),(1773,572025878662783005),(1774,9224480049372071608498),(1775,436900845800644625),(1776,436899746758762521),(1777,7268863942938726662278),(1778,238708374383042582),(1779,436878302859436054),(1780,436884899660742676),(1781,77076142303916159324823576),(1782,563000534513369133),(1783,1153061707239112879),(1784,1040449725517054102),(1785,391858251249369095),(1786,4685909891719199383574),(1787,684600471889092632),(1788,609136323133382032338839715974),(1789,436899747228540957),(1790,572004985794191382),(1791,122060220588179),(1792,6789194545579406057607),(1793,631425893670486598187381924002),(1794,571987392802840601),(1795,9076766473646994022553),(1796,828759099802173573),(1797,100617462030469),(1798,71939720383737310022566057),(1799,9076622342514455814294),(1800,9335065933273747423377),(1801,6789217063577542893701),(1802,572004986935435337),(1803,1153061707440578750),(1804,8449455562006065258644),(1805,1153061709118496990),(1806,864795044384989340),(1807,1139548160517439645),(1808,846777347407683748),(1809,572004985794191385),(1810,123708817047700),(1811,572025878327336989),(1812,1040455773166313607),(1813,8301827550826086908040),(1814,436899747228549151),(1815,184665178586120209),(1816,9445872506202152771741),(1817,9445872513898734166173),(1818,436900847075713049),(1819,119687567288493311217205314),(1820,135254830145734),(1821,1139534415212748953),(1822,1108007568553951367),(1823,139103724937380),(1824,436884901674221599),(1825,1139537714687156393),(1826,139103590695076),(1827,9076766473646993891463),(1828,1153045214430625887),(1829,139104127328388),(1830,328780366661992465),(1831,32989040254996),(1832,7121235938906178003079),(1833,950360688592978068),(1837,81917173448740),(1838,139102315061401),(1840,1139536614974202029),(1842,9076653871010986516646),(1843,1139548160517701693),(1844,125358017388679),(1845,1153061708312854623),(1846,77379554359468630516039833),(1848,572025879535558743),(1850,9076798001593970114583),(1852,8781690634858510205062),(1853,631425590996296345203831603372),(1854,1031430430090764457),(1855,130618134431408136),(1857,9445602264933327044669),(1859,138003474841748),(1864,572010485164728352)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2728273,get4 s2728273 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2728273 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x39560838387178d 0x257272bca650ea9 0x4a41b4495d8df2 0x48c2b04e598656) (w 0x196a731c5e91cbf 0xc8c47d4e6f84b6 0x1be46d14e738cd2 0x39de5c489ba9b47)) (q (w 0x30a2740c059094d 0x37c5164c298df2 0x3a2624886549d0b 0x36941ad8de31b11) (w 0x19dc25d4d898216 0x19432844bb8cf2 0x3a2e33c86770ca6 0xdf2746c10310b9))) (q (q (w 0x3340b74e8f828a 0x19844bb4e9382da 0x26ec2f1869e9d2b 0x72c0ad4e978e7a) (w 0xde46dc837a9d33 0x1ce639c836c9b73 0x1bba74dc10916cd 0x19e433d85410df6)) (q (w 0x3a7e10086229d3b 0x2dca750c6f10e99 0x26142ea8ea38252 0x195432882450dee) (w 0x1592752c6790cee 0x1dec3ea4ea78252 0x3aa637f871c8fab 0x2c361c084911619)))) (q (q (q (w 0x2202755c6f90cb6 0x25da756c9ab1c3e 0x1b5c6e64e739ce6 0x337c31b4eaf86d6) (w 0x14f436c4eb18c72 0x3ad609785609d67 0x5aa6cac6f11b29 0x25da75bc13f01f2)) (q (w 0x3aee47d8eb98cd2 0x3af62ea812915fd 0x2dfa138c4a504e1 0x228a75fc335070e) (w 0x285c31c4ec183aa 0x19d415982af1336 0x19dc61442b38cf2 0x3b042284a178cf2))) (q (q (w 0x26bc50b892d082e 0x39cc4a1899105f6 0x2c241b34c299d76 0xd8474688809d83) (w 0xef40f081e7122a 0x9fc2268451159e 0x12ec329840b048a 0x24b461486f10eaa)) (q (w 0x19dc33d8991142e 0x39cc4a182fb0cf2 0x3ec3e744bb9d76 0xf541b08881021a) (w 0x26ac205844d077a 0x19ec37888dd0eaa 0x39cc4a182fb0cee 0x9e413f825d0976))))) (q (q (q (q (w 0xca41ac47cf9d76 0x26bc38c8aa9077a 0x91413f82790f9e 0x39cc4a18ebb05f6) (w 0x4a46278dcc8f9f 0x261460488a29853 0x194c37886f7135e 0x1f3e33c86770f9e)) (q (w 0xf344d584671101 0x19ec22683bd079e 0x39cc4a182fb0cea 0x26bc378875488cf) (w 0x19dc33d840b082e 0x1f3c23389149103 0x39cc4a188810976 0xf3c1e68eac88cf))) (q (q (w 0x12ee1de86750cf6 0x10a3e7c5411239 0x24b2440c5b70a82 0x3aec2338c4f942e) (w 0x26bc20b8a4e88cf 0x285c329892d0de2 0x19dc03284a5130a 0x3aec73989430cf2)) (q (w 0x3a3624884670b96 0x17d44c88e411145 0x39cc4a1846705f6 0x26bc20b8ec09d5b) (w 0x39cc4a18ead1d87 0x194c12284670b96 0x313c37b86770cf2 0x3aec2678e8d094e)))) (q (q (q (w 0x19dc37c8e6e989f 0x19dc32a4e6f8cf2 0x9146458ec29d1b 0x19dc737892d1d1a) (w 0x3aec73989430cf2 0x119e62784670b96 0x22f2627c33506f1 0x19ee33b867b0de6)) (q (w 0x228a45ec2e51471 0x17946844e6f8242 0x22c118828a9a13 0x102c08b83809ce7) (w 0x3ab60f384509d1b 0x203a723c0651c8d 0x3a544d14ec38f66 0x12a2233c4671d8b))) (q (q (w 0x119c3634ec780ca 0x1c7a764c6770cea 0x91456c4ecb8dfe 0x19dc50b8653125a) (w 0x86c1a74ecd8cf2 0x3b46247854e9d9f 0x5a2769c5d50c15 0x2040b64ed5820a)) (q (w 0x3b6602f84a89daf 0x1b1a735ce6b0c21 0x119c33a86770ebe 0x3ac0718cfc9db7) (w 0xacc33289769dbb 0x3a9e2ea8ea69dbf 0x3b8633c86750c6d 0x28b41a482bf0f59)))))) (q (q (q (q (q (w 0x19ac03a8155187a 0x266a0aac32b12be 0x12cc33284871dc2 0xdac213842102aa) (w 0x38a464c8245159e 0x19dc76f89150656 0x124428b8679099e 0x261437b827112ee)) (q (w 0xabc75284911d4e 0x19dc23386c90cf2 0x3b6c4d783630cea 0xacc47d41559d8a) (w 0xabe33488fa84e3 0x24b44bb8bc3142e 0x250c3b4899102aa 0x2f0e0718dc482ab))) (q (q (w 0x1cea752c32d068d 0x3b2234ec5d90d3a 0x228a0aac85d02aa 0x194c49682451626) (w 0x1bc433c8677142e 0x1dac33089a3055e 0x55438b84490c06 0x39bc496476b90ba)) (q (w 0x56c33089a3142e 0x14d441b807903c6 0x119c33a86770d92 0x1ddc3ff48379322) (w 0x1dac41b82ae9147 0x1b1c4bb815510ba 0xabe23386750cee 0x105c1948e9d1259)))) (q (q (q (w 0x17542278347130a 0x245410d86110976 0x1b2415986390a2e 0x19e433a86771336) (w 0x1dc43db42b388ce 0x12ee183807500da 0x79c4bb86650565 0x1d5c3b189af1322)) (q (w 0xabc75d86c71356 0x119c33a867702aa 0x9243b9415590ba 0x49c3bd42af8f5a) (w 0xf1c38f42b3823a 0xe141bf476b8e06 0x217603184a6906f 0x2c2a589c1e71589))) (q (q (w 0x12c7574b0b8b42 0x1e8a737c129009a 0x1ec274ec2510f52 0x28e275dc41b0822) (w 0x43c5974ec58d02 0x3b6e122836c9d93 0x6ba76fc9db0e41 0x14d43654ee1807e)) (q (w 0x19a433282709dc7 0xd1a772c97704e3 0x3422773cdbd0572 0xda44dd804f025e) (w 0x26ac37f83cf15b2 0x19dc20b86c70ec6 0x119c4af86750cd6 0x285c496832b1322))))) (q (q (q (q (w 0x3ae447d8e951346 0x2e524d5cee5122a 0x264423386750cee 0x261437b8ecc972b) (w 0x23ec74a89a31356 0x250c77289151d72 0x156425349ab972a 0x1bc46458e8b099e)) (q (w 0x268c33c89ab135e 0x19ea5cac6771d2a 0x26bc5ca89850eba 0xd1a33dc9911356) (w 0x1ea43b883cb0446 0xb8c32582510f46 0x4dc4e08741158e 0x2bfc56c8417025e))) (q (q (w 0x32bc4af866b0656 0x28e2111c67b0baa 0x1e2c077466b89f2 0x3a2c253495f8f5a) (w 0x277c4ab49918ca2 0x2e562eb89ab826a 0x1dca684c59d1a4d 0x10343d64d27826e)) (q (w 0x1db43c480ee9d17 0x19dc37889909d9b 0xd1a4c8c679099e 0x3b962268acf04da) (w 0x3b52774c51d1471 0x88c4d74eeb83e2 0x25dc13889151322 0x3ae447d8a17125a)))) (q (q (q (w 0x88e4c28e951346 0x9140b2811716e5 0x28b42ea828d01be 0x26bc10d81fb011a) (w 0x1b244c886390a6e 0x24544bb86651336 0x88c4a18395032e 0x133c2648677130a)) (q (w 0x55423386790cea 0x285c496867b0c06 0x3a544d18eb911f6 0x9ec13e8eb68447) (w 0x266c31b86391982 0x38a464c89770cca 0x268c75c88fb0446 0x19d433c81551d2a))) (q (q (w 0x5620aac677099e 0x1132111c06b024e 0x1dea138c4510312 0xafc3d8427b826e) (w 0x132627e8d3888cf 0x1c7a267c75d0ea1 0x1f1421846758d02 0xfcc3b38c3a8cef)) (q (w 0x19ee381871e8cf3 0x269a340c1f91135 0x23ee1be86f90dea 0x1efe1f082a10f7d) (w 0x24561e58225069d 0x1a1233ac3d30ce9 0x218441e885f0eb2 0x2982342c84710aa))))))) (q (q (q (q (q (q (w 0x29f2496c103070e 0xf0c33d4943870e 0x1c261c587088cf7 0x25de1f9876708e5) (w 0x26161c5843b06f5 0xdea4c8c2630cad 0x266e36d86fd199e 0x10d421c82150569)) (q (w 0x268e0aa837b06fa 0x1b624d7c3351285 0x25da338c6730ce2 0x26a24bbc39103fe) (w 0xd3a50bc66d1d52 0x31aa530c21d0796 0x1c142604a7d8e0e 0x1d0439f84fd18d7))) (q (q (w 0xcac10e89d09933 0xe8c39f49d18442 0x189c6454e958e0e 0x1bd44c24eb98d4a) (w 0x3bb637a8380930b 0x3bbe43683f91235 0x2992778c38b02d1 0x3bce0aa843b116e)) (q (w 0xf1c7524eed9dda 0x103c20c87ac9d4b 0x3bde394863c9deb 0xd824fdc9fb1289) (w 0x1d9449d4ef98722 0xf41664efb8ec6 0x1bd421d8c68859b 0x85c10a837898d3)))) (q (q (q (w 0x399e73383489dfb 0x3bfe10e83d7069d 0x33ae378862719d5 0x3c0637a843b0e9d) (w 0x202a781c38b1735 0x1b8c31b4f058282 0x1bc435988dc9e0f 0x310e0978c429e13)) (q (w 0xe440ff8b6508d9 0x55421b4b6582aa 0xad60aa82b4886f 0x20aa542c1551509) (w 0x554577482b82aa 0x1a660aa869895df 0x2be2568c15515a1 0x55457b4af982aa))) (q (q (w 0x2da60aa8b6895ef 0x21325bec15516f9 0x55452d484d82aa 0x29960aa8a6494b7) (w 0x2f725c8c1551721 0x5545604bdd82aa 0x2f4e0aa8bd29583 0x2fe25acc15516b1)) (q (w 0x55400d4bf982aa 0x2e5e0aa8b968037 0x29525adc15516b5 0x55418d4a5582aa) (w 0x860aa80208637 0x275a012c1550049 0x5545eb49d782aa 0x34760aa8d1c97af))))) (q (q (q (q (w 0x346a5f5c15517d5 0x5546a04d1b82aa 0x22e60aa88b89a83 0x34aa45fc155117d) (w 0x5546b64d2b82aa 0x22b60aa88ac9adb 0x362a458c1551161 0x5546cb4d8b82aa)) (q (w 0x2b6e0aa8ada9b2f 0x374a6dfc1551b7d 0x5546be4dd382aa 0x28a60aa8a289afb) (w 0x33fa624c1551891 0x5544684cff82aa 0x39ee0aa8e7a91a3 0x383272bc1551cad))) (q (q (w 0x5545784e0d82aa 0x380e0aa8e0295e3 0x1e520aac15515ad 0x234a3cac0db0192) (w 0x85446788e319d6 0x3c2e500883e95af 0x22ea786c7691099 0x104c3d84f0f8036)) (q (w 0x3c0e78188149e23 0x1eba639c77718e5 0x1ebe66e8a39083e 0x3c4e00d80251029) (w 0x205a78ac0251015 0x3c5e00d80250042 0x10da78cc32b1be5 0x3c6e238847307de)))) (q (q (q (w 0xc5457b843708d9 0x369a78dcf1b0612 0x1a044314da78466 0x940108f0e8d03) (w 0x11cc18a84369e1f 0x1a2c31c4f1d88da 0x9a2790c22f1e3f 0x163457b4f23810a)) (q (w 0x854781458d8466 0x8c10b8019003e 0x12d425c85ec9e07 0x12e64588a40896b) (w 0x17b600d80250fed 0xf9c21b8a2908e1 0x22c63ad8f1d07ee 0xfcc696875b0971))) (q (q (w 0x34b61f98a2a8973 0x11cc23684351451 0x2f745148c329e4b 0xde2619cf2507ce) (w 0xad419d83bb160a 0x1c8a0aac6f502aa 0x1b4c1a34b05879e 0x6c0108f149e4f)) (q (w 0x36f415c844c9e2b 0xf2c3d84f29868e 0xf544344f2b877e 0x3cbe79387209e5b) (w 0x1ac46e985bb1b01 0x1bc446e8c390d66 0x3cc63ac870b1086 0xd72799c4970ac5)))))) (q (q (q (q (q (w 0x3cca79ac2170426 0x29bc4314f33826e 0x218c0f7881c94df 0x3ce61e58a389e6f) (w 0x3cee10a8b5706f9 0x11045328af91485 0x3cf60e888189487 0x56a4a1c2591285)) (q (w 0x5045284f3f80d2 0xc3418c82b494a3 0x3d0e0918dd49e83 0x38827a2c79b0451) (w 0xc540aa4f478466 0x55621d846b0612 0x30e458a850f0bf9 0x16ce2d98c609e93))) (q (q (w 0x6c0128021004d 0x3ec086884e9e97 0x1d7470d4f4d907a 0x250e19a89429e9f) (w 0xd1a782cf05125d 0x25727a8c3cb044a 0xc643634f53867a 0x842f64f558d4a)) (q (w 0x3c4e0108f128bdb 0x25727abc4350569 0x1bac4b04f59866a 0xb841284f5b92ba) (w 0x3d7e5718c431ebb 0xde27b0c25b18fd 0x1d9c6964f638dd6 0x84c65088de9a5b)))) (q (q (q (w 0x3d5e21c8f569ecb 0xd1a7b3c6f91c1d 0x14a430f4f698582 0x1da456d4f6b8ec6) (w 0x1da43b189449edb 0x3dc6641844c9edf 0x3c1e6c286871e0d 0x3dce7048243050d)) (q (w 0x2da27bac7a50fb5 0x3dde7928b7d0612 0x345a5d5cbab0cad 0x268c5e24f798392) (w 0x31ca7bdc33515f6 0x358457b4c738586 0xde42058bf49efb 0x3e067ab8a629eff))) (q (q (w 0xa327bec3351ef9 0x8bc5814f839d02 0x3e1e35486529f0b 0x188a7c4c12902ad) (w 0xd627c5c7630a6a 0x1abc3654f8d84f2 0x2b04394830d1f1f 0x3e4e3b18d849f23)) (q (w 0xad27cac6950569 0x2b045ff8baf1606 0x2c0e145828f05ce 0x202a5ffc0851021) (w 0xd827cbc08b010a 0x2c0a7ccc10315f2 0xad2581c23314e2 0xd6c1b083370456))))) (q (q (q (q (w 0xb8c39e4f9b95f2 0x3e7e0fc8f769f3b 0x12127d0cf65116d 0x2c0c722808b010a) (w 0x2372581c23301e6 0x3c3a46ec6b10de2 0x3e0a2ddc5ab0b76 0xcec4e9850b1e82)) (q (w 0x3d6e12d895d1eb6 0x5627b8c41b1ee1 0x1a6c32a4f8380da 0x3e9635884a69f47) (w 0x31d25b6cb6d0901 0x1a0a7d3c36b05c2 0x142c7404fa99146 0x3eb629786229f57))) (q (q (w 0x55a7cfc3891f3d 0x5043fd4faf839a 0x2da478e4fb1827a 0x7c45b484729f67) (w 0x3ece0f88fb29f6b 0x3ecc21e830908e1 0x84c10a82869f67 0x3ece0f88fb29f6f)) (q (w 0x371624d84991b89 0x3c427d1c4911f45 0x2b4450e4f11881a 0x1b8c7224fb98b7e) (w 0x14bc4684fbb9f26 0x258c783870d0a52 0xd3a468cf931f76 0xafc3df4963805a)))) (q (q (q (w 0xe2438581548f7f 0x3ebe0918fae82ab 0x374a7ddcad10e5d 0x30e47988f090b56) (w 0x16ca784c8430e16 0x84c72245b38b8e 0x274610f89d09e63 0x10da7dec2e914a9)) (q (w 0x143c61c420b8416 0x1dd261cc70b0e9a 0x794717477583ca 0x252e77f894a9c5f) (w 0x1b1c77fc68f086d 0x3efe6c586a5041a 0x262a7e0c0610cad 0x3f164798fc38cce))) (q (q (w 0x22ac3338e45119d 0x3d6a7e3c2130432 0x3edc12d828d02be 0x3f2e19d8c7e9f93) (w 0x29c65388a290519 0x365252eca5d133d 0x1acc3294d958d66 0x2f746958a449f9b)) (q (w 0x23043438ba507ce 0x215a522c70b11a6 0x199c4724fcf8cce 0x3eda7e9c90f1fa3) (w 0x25ea7eac843072a 0x291447b4fd79f7e 0x39442534fd9934e 0x3834343850110ae)))))))) (q (q (q (q (q (q (q (w 0x2f7435486cd0d8e 0xfdc57883231faa 0x86c5164e5187ce 0xfdc21b8d949fab) (w 0x23147ab4d9597ba 0x382402a808e918b 0x3f760e0846e9fb7 0x9400d80210ff5)) (q (w 0x3f860948b169fbf 0x3f8e490815512f5 0x3dce1c482531ee5 0xb5c4a54fe5924e) (w 0x3f9e30b8d2a9297 0x1b1c38686a718c1 0xb2c16284eb174a 0x189c31c8eb10c6e))) (q (q (w 0x198c49e893f0d0e 0x31fa7f4c26b0cce 0x3fae7a083ad0756 0x3f327aac68f1ea9) (w 0x3f3637882b515e2 0x194a7f6c669126d 0x318415a8af10d6a 0x22dc36d870d0e1e)) (q (w 0x1a943538c669fdf 0x3fce34782b49fe3 0x1b8c3878cf10e66 0x1be46d04ff58e5e) (w 0x3fde17386c69b43 0x1a346334ff99f0e 0x3ff635786c49ff7 0x21e2178c2f11fed)))) (q (q (q (w 0xb1431c4ff783b2 0x9147d142c59d62 0x1c3c67882b49fff 0x29dc41f50018dc6) (w 0x97c35486550922 0x2b4253bc84315a2 0x35f2801cd7d0d66 0x147430850058d66)) (q (w 0x40263bc8f2aa00f 0x1caa7cac70f1f29 0x3ac22e3c6930b8e 0xd1a805c72b0dc6) (w 0x27441a34a2f945e 0x403e0fb80c4a01b 0x2b443978f950e65 0x40461d584029f2b))) (q (q (w 0xd1a809c6b30521 0xcd472a5015843a 0x29461c68a509cab 0x29327acc3851eb1) (w 0x1d645404a4d871a 0x1ade3b186b69503 0x12e2739c3931ce5 0x86479844b9871e)) (q (w 0x33c637c8cf09e63 0x395a2f0c53b0bc1 0x11e43ea4e578dea 0x3cee10b8f3a8fab) (w 0x3c927bec38f1ef9 0xe3c78d4f258712 0x3db60fc8f6c9e37 0x3dda545c75f1515))))) (q (q (q (q (w 0x3cd47cd4f778712 0x3ece1ca8fb29f37 0x2c0a619c3891865 0x1d7c7df4b038726) (w 0x2d963b08b64a02f 0x3712521c3851485 0x1b9c4cd4dc588f2 0x16361c7858c9337)) (q (w 0x5527afc0091ebd 0x1bc478441558eb6 0x3f961518fe49e13 0x32627f7c6e31fdd) (w 0x20145744c9988f2 0xd6c376855095d3 0x40661ff81110b8a 0x3c22545c3891515))) (q (q (w 0xc247f24f098eb2 0x32664028c988613 0x3fca7f2c5010ca1 0x3fce39787330e1e) (w 0x1abc366501b95a2 0x407e1198e44a03b 0x408636d86e70701 0x34ec7ad850b10b9)) (q (w 0x1f44351485d9b46 0x119e3bc84668fa3 0xd2a811c1d902ad 0xe2c6cb5025843e) (w 0x7840f3883ca04f 0x8341768ceaa053 0x40b648f88eea057 0x222c817c6671139)))) (q (q (q (w 0x23046ac88f4a063 0x211433188589183 0x3f3e7e788449ab3 0x269a6a3c91f1a8d) (w 0x1d02819c8ff0cc6 0x17545638ec11ffe 0x239c3338926a06b 0x40e636d8f86a06f)) (q (w 0x40ee36e86eb06f5 0x33a63138ce91b5d 0x1d5c1068f5514c9 0x3d041548fcc9eab) (w 0x3d5410c834ca07b 0x267c32e89a69eab 0x243c32e8910a07f 0x287e50f898ca083))) (q (q (w 0x1a6c1c0840b0e81 0x45c32b86550dd6 0x1be456385610922 0x9e460050438baa) (w 0x1a1c6d7875719d6 0x411e1c6885ca08b 0x3cc434385bf1891 0x190c2af50498ec6)) (q (w 0x40e0818f9aa097 0x3e6e42b865d10b1 0xad2826c65d10f5 0x234a628cac118a2) (w 0x25ca827c8cf0cba 0x414e33290518cba 0x414c4b88661132d 0x415e0128894a0ab)))))) (q (q (q (q (q (w 0x86447186a5176d 0x3a047064bb7842a 0x416615686a918a6 0x233e46786651185) (w 0x84012801b0909 0x4176371872ea0b7 0x1d645e48f3b1ba5 0xcec7e64bc98e16)) (q (w 0x96c5328c7f0dd6 0xa4c1df8dbc9f9b 0x1cec65d8ab68527 0x12bc3084ab79382) (w 0x418665d8ae8a0bf 0x55a831c11d02ad 0x89c49a5065824e 0x1582833c915069e))) (q (q (w 0x33a41d35069824e 0x14ac30d506b8d0e 0x16bc2e085eca0db 0x3f42a28a56a0df) (w 0x41ce21d8c38a0e3 0x218283ac5d71119 0x31a62e585d518d2 0x2df2718c5c51c61)) (q (w 0x36544fa4b7d83ea 0x41e635486cca0ef 0x1042ab507b97ba 0x11bc1878a54a0fb) (w 0x3fc455e88a6a0ff 0x172c2d785c10df2 0x3fc62ca800b0c1a 0x9d62298275069d)))) (q (q (q (w 0x25ec840c5d51335 0x9d41de872f0e16 0x55c03e81171fe2 0x55a7f8cfaf02ba) (w 0x421644690838246 0x280c4984ff19fe2 0x21b4228841b0b8a 0xefc1e68ced1e56)) (q (w 0x9d408e8779077a 0x88c0ae815700e6 0x3fc400389011256 0x1c2c4f189e89407) (w 0x27a67d7888a93c7 0x280e224839f1406 0x1c5c30685d51411 0x3fc67f48ba70c82))) (q (q (w 0x282632087171411 0x2074193907b1fe9 0x184428b86f91112 0x28267178a090baa) (w 0x41ee4449077114d 0x3fc42ca8a091fd1 0x2b1a501d0831406 0x12bc6828a098a76)) (q (w 0x222a7f8c0750a32 0x2f72501d0831406 0x421e1de8eef1296 0x280e8418a03111d) (w 0x3442844c1e71fd1 0xfe483f872f0816 0x41ec40e88630baa 0x7048448cdb1112))))) (q (q (q (q (w 0x222c0ed81e5039e 0xdf2501ca03039e 0x229a688c217042a 0xbf42288ebb0eae) (w 0x29843bc82751e56 0x2244449888d1142 0x5740ab8073023a 0x222c8418a030446)) (q (w 0xa5c3084f2ba106 0x280c3b28f2aa0f7 0x11e423d8ac69e57 0x422e1948380a113) (w 0x34ba846c4fd0fa9 0x280e7958a030eca 0x119e1d1802d08cd 0x215a697c76511d1))) (q (q (w 0xb2c1a78daf0442 0x3cae3478731077a 0x1d0417e84f919c1 0x20ac205845114ea) (w 0x184426c85951e56 0x21842ea90810c1a 0x212c530885b01b6 0x172c69189e29e57)) (q (w 0x1c2c1068e1b14ca 0x30d661a883ca103 0x423e3ab88432101 0x212c55a88451e56) (w 0x270427e88bc9e57 0x15842b28a110a76 0x42462ea8caf09b2 0x36c848908f10c1)))) (q (q (q (w 0x3cac08b8ab510b6 0x211c425839f14c2 0x28d47e74f2b908a 0x3d5c12f908aa11f) (w 0xef41fb8bdd0692 0x1d94847508b8df2 0x422c634860d0b2a 0x424642388431e56)) (q (w 0x423c2e28df71079 0x424e421908b1bef 0x42562d785c11b01 0x1d948495097a0e6) (w 0x3cac42381172122 0x22f2848ca031092 0x218450889c11d2a 0x18442ca84f520ee))) (q (q (w 0x210c06d860d09b2 0x22f62b0853b10b6 0x1d6c4308b9d1421 0x215c31388bd1bee) (w 0xd2410e8221077a 0x15944ef84910696 0x1be47958c692122 0x280c42388451092)) (q (w 0x21e41e68274917b 0x280e2db85c51276 0xdec205827708a1 0xef437c872f0dce) (w 0xe7c5018fe904ea 0x48c445815d022e 0x1d8c3ab899484ef 0x3aec67684509407))))))) (q (q (q (q (q (q (w 0x298413a8779077e 0x1d8c77d898f12a2 0x49c08e80731406 0x23ca08ec27702ba) (w 0x22f413b811d0ec6 0x48c4478123111a 0x2874453411d82ae 0x3e5444242758b6e)) (q (w 0xdec44e825f1792 0xd3c194822111f6 0x16dc13a83bd0692 0x1be468886411136) (w 0xdf43478aee84eb 0x417439786e50dce 0x9de2db86f91732 0x19bc17e88711269))) (q (q (w 0x97c39e844d15a2 0x87c1bd837d0816 0xd241a783290da6 0x9d444d8277077a) (w 0x1be46888a6103b2 0x226a13ac39f1fd2 0x22f42ac82750ec6 0x45c08e81230446)) (q (w 0x24da08ec123111a 0x56403e88971f5e 0x43c0d7411d823a 0x13ec3ea4275812e) (w 0x1b5c19789df0ac6 0x21c67d7888c84ef 0x27a44744a619206 0x19a4490411d823a)))) (q (q (q (w 0x474568c8e713d3 0x295412f9020823b 0x226a52ac46f0e5e 0x25ba577c8bd0246) (w 0x23cc577815900fa 0x8548104aef917a 0xe0252ac72f14aa 0x29548458217042a)) (q (w 0x1a548174a558df2 0x22245ee82b51732 0x48c52a8439086a 0x29563b385b7022e) (w 0x1d9c2db88c320fd 0x25c434a8f56973b 0x2e6403d8b9d1186 0xd2c1a48221077a))) (q (q (w 0x56403e807304ee 0x88c3b3864114aa 0x9de091888c80e7 0x9dc0ac807d1211) (w 0x48c445407380e6 0x2704205907e94ab 0x2084434856107f2 0x222c0e581c30bd2)) (q (w 0x41dc47f8a5502ae 0x1d9c2db80731156 0x222c03b881c80e7 0x8040ae81570246) (w 0x47457780730382 0x1c224908680e7 0x11ca577c92b1166 0x55a5cec46d1f7a))))) (q (q (q (q (w 0x2bbc5ce81c11fc2 0x249411185b70ece 0x239c48088b30736 0x1ce45e811d00e6) (w 0xd3c110906b10ad 0x88e2db908e823b 0x22f442a85b70239 0x4760398845108e)) (q (w 0x4741de87630445 0x1ce03988bd10aa 0xa1c70482cf0485 0x88e15087c8823b) (w 0x28423e4c2e90569 0x374c10648bd8d36 0x96c37c8df895df 0x1cb416782869793))) (q (q (w 0xddc373845b1eae 0x30cc12d838912ba 0xfdc7b98bdc98d3 0xe247fa832310ba) (w 0x37de3b385b70df2 0xd2465d841b1e71 0x1b5c368853b1382 0x17548218caf09b2)) (q (w 0x16bc2e08f4a9bf3 0x221279cc5c51e57 0x16542e288790016 0x417400f8bc89f2b) (w 0x3e567ca8fbd9fea 0x3d5437c8559079a 0x79c2ea8d22a043 0x22bc48689191fea)))) (q (q (q (w 0x3a34227507f8df2 0x3e54746c1d92046 0x41fc81083490652 0x3d5412d86f90ab2) (w 0x1714583860c9f2b 0x251c7fa85d50b2a 0x1be47ca88b71276 0xbec6a84f959eaa)) (q (w 0x226a6a8c45302ba 0xd3c10d8d5103ce 0x2ac4821502184b6 0x2ac6481893b128e) (w 0x420a810cfaf2041 0x4084486888d03ce 0x3d547ca83bd1562 0x11ec6fc4ab184b6))) (q (q (w 0x229c2ea88052086 0x37e67d7825b03ce 0x226a6a8cecf1aa1 0x3a326fccfaf1bf2) (w 0x37e2536c3cd14da 0x14ec55b4df98eae 0x175426c90430da2 0x2414486891903ce)) (q (w 0x19043ab8df91226 0x8d45904ab784b6 0x2adc5584df98c4e 0x274c5864ab780e6) (w 0x1cec205869b0caa 0x175482186d11382 0x96c6588b0d8df2 0x1cc5588ab71276)))))) (q (q (q (q (q (w 0x1be42db8fbc9563 0x35441de8763156f 0x2ada658c25b0ab2 0x1afc32a4ab78ab2) (w 0x172c24882890c3e 0x5644ef856300ce 0x368c44e46bf8dae 0x113464182f520ce)) (q (w 0x224c45088a7088a 0x49c1c0840b0756 0x1b4c10d86bf022e 0xef41a4834f0652) (w 0x96c2db8faf156e 0x12044b044458df2 0x1d8c22246bf890a 0x400a222ccb10382))) (q (q (w 0x1cac431888905a6 0x111450e870b0eb2 0x1be47d78a6d0b6e 0x4012222c87104b6) (w 0x16dc3ac8fb913c6 0x1a6c74485648e57 0x1cac4a38c2b0bd2 0x22440918f4310de)) (q (w 0x96c2228903116e 0x15fa222cab100e6 0x25862ef853b0e0a 0xf161e283d70f61) (w 0x31a21ebc4e3091d 0x7040ab81172116 0x70484284e39866 0x138a558c7671866)))) (q (q (q (w 0x36540aa44e38eca 0x55637c83891e76 0x138c4868b0d1231 0x3cec0aa8ab104b6) (w 0x156437c84450712 0x4124468415580e6 0x246c7d7888e888b 0x22f436644e382aa)) (q (w 0xc8c70885350b96 0x7044908079104a 0x24c43b3815702b2 0x2c5c45985b720ee) (w 0xd2c1728466917b 0x14f44e0804d0692 0x15842b289df1422 0x21b46dd89310baa))) (q (q (w 0x1c0ab815903b6 0x22f44928b171256 0x1cc0aa890109c6 0x1cac0e3883c82ab) (w 0x210c4248861107e 0x38440ee881888cf 0x277c53b85cb107a 0x3fd41de83490dae)) (q (w 0x210c0e084670ec6 0x119e2db88490df2 0xef4227841d107d 0x1be442187631fea) (w 0x211c23385b71092 0x3d54430446782aa 0x2124039846709c7 0x20fa233c1551096))))) (q (q (q (q (w 0xef41a486d316a2 0x1be442187631fea 0x5542db88471092 0x299419d8380917b) (w 0x287439589e30806 0x45c45e88610eb2 0x1be442185b708ce 0x212c039884904b6)) (q (w 0x96c586446782aa 0x22f619683488e57 0x2154424872b09c5 0x119e0aa807308ce) (w 0x102c32d86eb18fd 0x28444e084910d36 0x138e37c85610aca 0x210c332885d10ad))) (q (q (w 0x234642885590712 0x270434d8b870abd 0x23442334a778e82 0x1ce03981551092) (w 0x329c34d8e891851 0x5560948edb0252 0xa2a233c903082e 0xdac4e7824500ce)) (q (w 0x4a41958a2d0436 0x1cc1b1839914c2 0x298629e8d5c91a3 0x1ea2558cc091119) (w 0x35743d1853d0ce2 0x39bc15f83a304a2 0x273c72782e1005a 0xcac5168e5906d6)))) (q (q (q (w 0x2ade0948363000e 0x2dcc58bcfff1421 0x2adc5584b879d4e 0x31a6320807304d6) (w 0x16dc48681db2109 0x24646dd907710d6 0x234455b88af18d2 0x2346039864104d6)) (q (w 0xcac5168ccb156d 0x273c5588c698252 0x36545ad4ca78c82 0x240c65389190eb6) (w 0x22bc03b882310e2 0x55c0e08c6911ca 0x1904468839b139e 0x21c6039812906c6))) (q (q (w 0x2dcc2b0842714c1 0x4a41b180071b9e 0xd3c15c845291a3 0x4a45c34a618796) (w 0x255c41f4b5b8baa 0x212c634c32b170f 0x329e438884700e6 0x211c658cabf107d)) (q (w 0x4252039c07310e2 0x30e66f590771872 0x210c03988610de2 0x1ce4388847194e) (w 0x21c62ea89c12069 0xdac665c0510ac9 0x1d940394d51826e 0xf3461a4073994e))))))))) (q (q (q (q (q (q (q (q (w 0x35cc56c4c35877a 0x17147dd4ca78772 0x95c80d886c9ae7 0x1ada6cac21504b6) (w 0x17a46064e119e82 0x842534e898c56 0x122432b86530a16 0x1c3c386855515e2)) (q (w 0x3a3631386db0dca 0x16dc2f484451139 0x1ba42a844459d12 0x171480d8cf11d13) (w 0x249446588791d9f 0x3a406f84451db7 0x341c755444580e6 0x333c37186e70dfa))) (q (q (w 0x388c4314ccf8dfa 0x1b945ed4d0790de 0x1a6c2488e0c9d57 0x30340918c2b0aca) (w 0x3aac397840107da 0x37c68390490b6e 0x37c76d807301d2 0x1006222807301d2)) (q (w 0x40c2222c66910e9 0x17a4755c5b720d6 0x97c08b84e29db7 0x84012847e9f2b) (w 0x3ee6246848909aa 0x346c01284830aa9 0x3eee26a80210036 0x138c7dec25f2035)))) (q (q (q (w 0x48c711891b116e 0x3b6c68385b71d56 0x341e03980e9073e 0x24ec755ce231135) (w 0x472200c4011a0e 0x3654343811d861a 0xe642e28c492036 0x3a439588b310da)) (q (w 0x21a2683c40100e6 0x8547de4445888a 0x40da76dcb0d1b2b 0x1aa428b86c50d0e) (w 0x246c80d81e70c22 0x11142e28edb1166 0x1cc0748d070baa 0x11ec2af44018802))) (q (q (w 0x13f4668447988f2 0x33462b28a111806 0x25ba683c06d02b5 0x1d8c7554edb8cd2) (w 0x223a200c4011df6 0x3ef6395891b1c46 0x2dbc53a841b1011 0x136428c8d050a76)) (q (w 0x21bc58388750c22 0x20262ea8479100a 0xdec26c840b1931 0x158408b81530566) (w 0x295c3768539158e 0x3a406f84791012 0x1be42ea80e301d6 0x3ef41cf8fbd15a2))))) (q (q (q (q (w 0x138a159c0730802 0x30cc34081230bd2 0x1be412d83891e76 0x7e45ce44018ab2) (w 0x3bbc2e280a89013 0x1124200886d124a 0x16dc835891e8803 0x295a568c86910f2)) (q (w 0x2c1e2e2872f0dca 0x10045688b9d87f2 0x1cc06f80e90566 0x21b47778b068803) (w 0x218a568c4490e56 0x1112583c595174e 0x37c2008b9d15a2 0x1d94159807301d2))) (q (q (w 0x1ac84642b38566 0x56c2b28a1100fa 0x11168358fd28803 0x2232568c1271a0d) (w 0xacc5cec9031c46 0x37dc395890c9933 0x2702683c8af0ab2 0x3344508856105ca)) (q (w 0x341c2db844499a3 0x76c13b8400888b 0x341c47280e101ce 0x333a073c64120ea) (w 0xfe42e2872f1b2a 0x243483a80e710d6 0x240464c8765088a 0x2242073c0730566)))) (q (q (q (w 0x9de09483b9157e 0x406c62482570239 0x119a08ec7632092 0x187213bc0e704ee) (w 0x21e2159c7670b6e 0x7042e582b314ae 0x14e40ad8ea70aca 0x357478c804b00a2)) (q (w 0xdac1b1800704d6 0x3964213832b0252 0x88410e80048567 0xfe41a3887f10d2) (w 0xcac1b18007077a 0xfe43b38808843b 0x11b45ad86808803 0x102c2138421043a))) (q (q (w 0xacc1cd8e59157e 0x39c1b180df0c82 0x1cc07180eb01d2 0x234210ec2770eca) (w 0x9de0948b731996 0x16dc3b283f90151 0x39c10e8ab08153 0x8760f18e4c81cf)) (q (w 0x17144f190051ae5 0x5e401244458e16 0x1a342f88f4a88cf 0x1bc44aa8e1b1502) (w 0x280c44288790e16 0x47433488fe8a73 0x238c06f8ecf0732 0x280c06f80a90b8a)))))) (q (q (q (q (q (w 0x39c03980e90a72 0x1a342f88fba823b 0x255470d8a81097e 0x4741ccc70b0de2) (w 0x14e42e28a0301be 0x476073807301d2 0x226c49d832b1a99 0x26542228dbb124a)) (q (w 0xe644bd48099196 0x14e42e28809023a 0x280c03980e901be 0x13d4652411d81ce) (w 0x56c30884d9009a 0x73c4e385e1174e 0x25a45c488a70246 0x2e9a1ccc559135a))) (q (q (w 0x2c1c6e945398b2a 0x11041cf8f3b088a 0x1d5c1068f550876 0x156437c83990e16) (w 0x3ac07480e70e2e 0x246a1cfc11d00e6 0x36ec0e7872f1972 0x3964436888f0b8a)) (q (w 0x1c2c3ab820d0816 0x39c38b839f0732 0x47403980eb01d2 0x1cc06f8864823b) (w 0x4740738919115e 0x1cbc65c89028733 0x73c38588af20ee 0x1d5c4468399121a)))) (q (q (q (w 0x47448c820d0816 0xe64486853901ce 0x100a073c11d111a 0x14ec2b0411d875e) (w 0x329a1cfc5df0733 0x942222c7ad0f4a 0x9c41a38c6304da 0x1e243d180ef079a)) (q (w 0xcac06d876d0ee2 0x3b32136cad9082e 0x4cc601427181b6 0xbc1a345398ee6) (w 0x3240998c3504e2 0x2d446fe8b090dfa 0x17a442381b1083a 0x37dc8358fce8267))) (q (q (w 0x212c2db88430ab2 0x218441f87630266 0x3342404c0e700e6 0x19044048849026a) (w 0x218441f85e901b6 0x211c039883d01da 0x212c054885101ce 0x215441f87630266)) (q (w 0x39c430807301be 0x2a629e8eb480e7 0x13643088c47193d 0x202633488508267) (w 0x39c3958865908a 0x2344658884891a3 0x39c423886100e6 0x1e5429e856080e7))))) (q (q (q (q (w 0x3e8c563479584e2 0x2aa44e08741048a 0x2b3a468c4170baa 0x3602501c427048e) (w 0x3c242fb85f10d1a 0x295e03980e712aa 0x210c3ad909720ed 0x2ad48404b078de2)) (q (w 0x210c583884b0eae 0x39c52b885500e6 0x210c3ad8c3894af 0x2e1c4254b078de2) (w 0x295c424832b160e 0x1ce03980e7108e 0x295e1c6813d1ea5 0x2c1e08b8dfd1135))) (q (q (w 0x11425c3c6671279 0x30e620e8c35838e 0x1cfc58486fd1ccd 0x30240d8886c9893) (w 0x327e60488909933 0x329e0ff891b128e 0x32c62f4813515fd 0x1afa632c13718c9)) (q (w 0x14bc26a80210036 0x16dc31184650f86 0x3fd265cca570ec6 0x114c20583bd1dfa) (w 0x7047e482fb08a2 0x1d8c2db838d1972 0x19947ef4ccb8df2 0x1f0c29789e193c2)))) (q (q (q (w 0x1d8c2db862308ca 0x21a40d8888a999f 0x353637e8b509a0f 0xef41e6872f14de) (w 0x2fec55284529b2b 0x29740e08d071b2a 0x41ac66781fd03e6 0x16dc03985591996)) (q (w 0x3fac7e44a5d8ec6 0x96c1c68cb91fea 0x2a9637c87630b6e 0x22dc5528fe911d1) (w 0x14bc26a4cb98ec6 0x409c31184650f86 0x156452e8cb903fe 0x29763b180730b6e))) (q (q (w 0x11943e1852f1e25 0x32e63b185b70c46 0x7cc4478c99194d 0x247264cc9311972) (w 0x9426a848308fe 0x1f0c29780210036 0x1d8c2db862308ca 0x229c1e68d769973)) (q (w 0x329c195895710c6 0x7cc0e08a5d1932 0x3d6a52ec0731972 0xa9c0504c99871a) (w 0x21cc0c184ed0102 0x6a42ab81670a86 0x39748388035035e 0xef41e68879020a))))))) (q (q (q (q (q (q (w 0xd3c3728c76806b 0x36bc674821b0e62 0xd601a8fc50d0e 0x1a1c1628fe50d91) (w 0x370c3538fc50c4e 0x326401a85af0b82 0x2c1c37c88cb0ab2 0x1ecc673403580e6)) (q (w 0x157c64284fd0103 0x17a455c87411382 0xefc1e58a6f083a 0x226a0d4c1c1079a) (w 0xd40e081a917f6 0xd64c780730c82 0x1a3c0d4cf571055 0x20aa162c99b0e5a))) (q (q (w 0x115c1fb8bdd1f2a 0xa4668896e89db 0x45c0a0813d10e6 0x28042f484ed058a) (w 0x3bec49d90270716 0x54406d8641006a 0x9b201ac8cb00e6 0xcac7278347005e)) (q (w 0x394076877884db 0x249455f889a858b 0xd652e8995006a 0x24041828aa511c9) (w 0x22bc2ac8cb11872 0x21ac44681fd1046 0x299c0398cb903e6 0xd448c890d1972)))) (q (q (q (w 0x123c48e403580e6 0xb1616283c489db 0x1bd41c5843b117d 0x208e1258b728e5b) (w 0x22fe1b18fe11bcd 0x1a1c79586ab0d8d 0x89467e499b897e 0x22fc4cd904c9403)) (q (w 0x3a724cdc3231b76 0x3d0c43e4a5d884a 0x266c4344a67913e 0x22fe6dd8a67117e) (w 0x22fe45f86631489 0x266e3858ba51f35 0x16bc394819d1b01 0x1b7c72780df0aa2))) (q (q (w 0x2f7421b86ad1c06 0xc8c4cd83bd07ee 0x198c422499b9a7e 0x22fe45f88591336) (w 0x22fe45f8f31209d 0x11aa4cdc5af13e9 0x14da4facc871dfe 0x1ab4522c6cd04de)) (q (w 0x7ec4fa8bdd08ae 0x34fc1ca83231162 0xa1a533c60311ae 0x84c1ca8a6f8646) (w 0x22fc5338fc7042a 0x299e3308936917f 0x22fe45f8aa5927e 0x2f743568a7b0611))))) (q (q (q (q (w 0x1cd432e86611fc6 0xc261a185590646 0x8544598b571dd9 0x41ba53dc2a5042e) (w 0x239c4fc86f520e6 0x1c5c18486630cba 0xc262ac8a7b0e6a 0x266e7a48e031335)) (q (w 0x16bc394819d0bf9 0x58469b419d8ea2 0x12fc02185510486 0x380c35686df033a) (w 0x27d422b83f717ba 0x17f619183951162 0x1cb42fe866311cd 0x180c2ac83091e06))) (q (q (w 0x10ec4cd43098686 0xc2449488d30dea 0x2a9445f86030ab2 0x17f628484a68613) (w 0x2244106840b13cd 0xc2439a8bb71f7e 0xc8c1ca846a8e5b 0x22fe3438ce89163)) (q (w 0xde24cdc6a70d8d 0x25ea4fac6df0dda 0x4d441149f98cc2 0x29ee4fc89a69047) (w 0x1594411849511dd 0x2edc7df4823826a 0x199449e4abf8e6a 0x67425f9040960f)))) (q (q (q (w 0x10dc69582b50d5a 0xfcc1fb83e7115e 0x2afc820419d957e 0x180c0ce870b174a) (w 0x12e44604c398ab2 0x1c2c5d28abf1872 0x6762ac8603033a 0x30e6191838f08d5)) (q (w 0x30e4430840b1b9d 0x32661f98603032e 0x1b1c73086a90569 0x1a1c3138fe70c2e) (w 0x326447f8667133e 0xfcc47189f9134e 0x9bc36249f99232 0x16bc63086870d5a))) (q (q (w 0xba43634c999a7e 0x24f44fd86871932 0x2b0435687170cba 0x15924fdc8b71206) (w 0x199c4748e0d0922 0x27ec49f902b127a 0x22dc1f58ac10d5a 0x4d448185d719e6)) (q (w 0x197449e49fb9122 0x3e3264cc70b174a 0x195436686eb04fe 0x140c33388e91916) (w 0x326449f8e1b0a12 0x16bc49e8c610d56 0x1c2c4fd8ce3174a 0xd624fdc9031a7e)))))) (q (q (q (q (q (w 0x111a64cc38f0456 0x380a223c2a3054e 0x1bba653c3f7086e 0x278c3148403075a) (w 0x3d242d78543097e 0x1b2a1d6c70b041a 0xeb2201c68f058e 0x16bc356872f1ae6)) (q (w 0xeb63858f49162a 0x1552201c5030805 0x6c0108483022a 0x1a4c7dc84d5004a) (w 0x332e2e28e32962b 0x3614783870d1f71 0x339e0128114999f 0x339a679c1ff1971))) (q (q (w 0x1f0c2978fbb0036 0xfe4230862308ca 0x3e3a230ccf30b6e 0x339e1f38bdd1a56) (w 0x1bd46be84031579 0x17c470d44038d56 0x102c2e58dce9a6f 0x272608589c89ae7)) (q (w 0x370a6becbdd1fe5 0x333c6c0c5af0b82 0x3d0400682b49b2b 0x1a1c371870f1f0a) (w 0xc8c0068bdc9b9f 0x75e0eb8e4c801b 0x379e15183231ee5 0x16dc50e8ffb1731)))) (q (q (q (w 0x41543858aee9bef 0x7cc6fb8e1d1816 0x2bbe2db8cb90f86 0x37de42b866510a1) (w 0x30144534aef95de 0x380e03c8cd49bfb 0x5ec00b80ff16f5 0x34fc4f085430376)) (q (w 0xff462882ad11aa 0x15520bdcc0b0b6e 0x14540d084ab1cd2 0x3dac6e982f32022) (w 0x17dc36f86f10ea2 0x287454086ab13c6 0x14a426185b70e16 0x110a255c5591816))) (q (q (w 0x238c38586ab0bee 0x12ac155c2ab0562 0x1bb4603848e8887 0x27dc08583931b06) (w 0xc3480e44ab8b6e 0xaac1fe852918a2 0x13b2155c5b70886 0x333a221c5b70086)) (q (w 0x7fc4e144ed9b9e 0x2356241891c8a2b 0x6ec4fb8e5d0239 0x4762db8a1d0a86) (w 0x40424e1c1ff08c9 0x141413789d513ee 0x17dc232861903e6 0x984251865a93c3))))) (q (q (q (q (w 0x33408a44a38d6a 0x278e0c181ac8d6b 0x1cbc34686e50885 0x11862db84611732) (w 0x3ee458a80c11239 0x135424140c18b6e 0x1b942e380211503 0x30448e90711d92)) (q (w 0x328a060c5b71f72 0x7fc813491d8712 0x23762fb88dc962b 0x31425bdc12902b5) (w 0x10843d84c0787fa 0x112418488f29947 0x14642604e0d957e 0x62c4b0860b0a3e))) (q (q (w 0x1dec3b98133030e 0x27bc7278347005e 0x61e1958d510152 0x62e2ac8b8913f1) (w 0x258643e81db10b1 0x4cc4db82e31a91 0x4dc4e087411d82 0x21a457f841703c2)) (q (w 0x156447c88ff1666 0x2bfe2cf861293f3 0xbf42284d498a3e 0x1c144db8ae89c3b) (w 0x1bc3bd49b78a76 0x418c83284c10fc6 0x136462380e902ba 0x222a719c5d50c22)))) (q (q (q (w 0x6744fd4e4d839e 0x302444e49fb8686 0x10a409a8a8c9cc3 0x38b60ea8e2c951b) (w 0xb8c27e87d10939 0x2c241b38ac70c96 0x105c09b89c10e82 0x253a3e8c5d51bea)) (q (w 0x253e3f18a3907a2 0x184426c8c47052e 0x6726fac5d5195e 0x383647488ff1c1a) (w 0x28d41fb83f32015 0x14b43674e678d0e 0x18340ef8821064e 0x1754733859520de))) (q (q (w 0x23a471888691c1a 0x40ca706cd470d0e 0x12fc51a83f3117e 0x39a631587171082) (w 0x22dc63084031235 0xd0c0ce89fb142a 0x33dc11c82b49d6b 0x24c430b8fe71942)) (q (w 0x251c471818b07e6 0x185e34383431d6a 0x19a47e38fd71fb1 0x170430b8fe90cc6) (w 0x403230bce690b5e 0xcac63280a90842 0x319465689d099ef 0xcac0548cf7068e)))))))) (q (q (q (q (q (q (q (w 0x76c42749d1900a 0x8400d80250716 0x339c5dc8f2b1e26 0x17042d785c517ba) (w 0x7244444bb98382 0xef44e88bb910ce 0x27462e290890baa 0x7c43381df103d)) (q (w 0xc9c7f380230032 0x1bf439d869b0d96 0x175434389d1174a 0xb4405141df8b8a) (w 0x72444840a38186 0x145c2e281df10de 0x16542ea860d0c16 0xfcc674891083bf))) (q (q (w 0x266c7ef48678d0e 0x77c4338fe711ae 0x3f1c73385af0b82 0x185c33186691fda) (w 0x77e6a386871c1a 0x28d41a188bf11ad 0x2fcc1ab85548c2f 0x219e334897a86af)) (q (w 0x3ee43578ff911ad 0x22ac4728c0706ae 0x1b9437186db0d0e 0x185c51a8d850e1a) (w 0x22fc33189109337 0x266c30b8a3513a3 0x301c3538ff88c2f 0xd5c7dc8fc711ae)))) (q (q (q (w 0x1b8c372870d0c2e 0x1a1c6c28a350db6 0x114c686861286af 0xef466d81e10c2f) (w 0xd5c2ca8e2d0d0e 0x7841e686169337 0x1a1c4cd8a15110a 0x266e1ab85950b8a)) (q (w 0x18345dcc1e110c5 0x1654716899b0baa 0x222a4cdc3570b8a 0x18da5f9c5951c5a) (w 0x8400d8025090a 0x32b63438c659f72 0x1abc35588e31581 0x9bc32a903299b7))) (q (q (w 0x2b0417482e70a02 0x336c7e386c70d8a 0x16bc34389d1195a 0xd5c4cd8bf30b82) (w 0x274643388fe9337 0x266e343899b142a 0x3a445dcc1d51771 0xd5c2ca85c51336)) (q (w 0xad20efcd4703be 0x3b6c47943138626 0x2a413841df83be 0x942428ef686af) (w 0x16bc010801b1f72 0xe2c238499b8b82 0x20f47ab830f03f6 0x7240e782811dde))))) (q (q (q (q (w 0xc3e5ee83f707f2 0x18da5f9cd030e5d 0x26dc2934cad8cfa 0x3aec14b87e50fb2) (w 0xc14227861109b2 0x149e2ea84530602 0x1f963018d2f03bd 0x180c0ef875711fd)) (q (w 0x23ac4fc87d0936f 0x2fec44549f98e6a 0x296419a835b077a 0x336e47388e51462) (w 0x199475d83030fc5 0x336c1e68453089e 0x184414b87d913f2 0x26dc2ea8c4709b2))) (q (q (w 0x61447a88f911d6 0x341247ac7e503c2 0x3ab24dbcff1187e 0x26dc6fa841b190a) (w 0x311c26c8611052e 0x15643ab88ff1666 0x26de0f088f911d6 0x180c0ef88f5108a)) (q (w 0x75444548f58fca 0x2d465a8888a93f3 0x184414b87ef0e0a 0x1c5c4fc84d90c1a) (w 0x23d43f288f911d6 0x77c3ab8b3311fe 0x14e214bc5590c06 0x6ba096cc03025a)))) (q (q (q (w 0x169a29ccc7b1a86 0xe446c445a78fae 0x11e4054827a8faf 0x9ec4ef8d5084f7) (w 0x9ee05484790ef6 0x149a47ac8051359 0xa5a293c1e1079a 0x106c4a74297923e)) (q (w 0x1f8c18284510822 0x79c2ea8c470c22 0x27e62ea907a929f 0x300e2ea81e109b1) (w 0x1cee39d82e50d45 0x24da4e0c6d11382 0x77c3f286690eca 0x20344e047e58c06))) (q (q (w 0x16643064c3f8fb2 0x1b9470f4c7b8b9a 0x2b0262bc3ff18ae 0xcd41ad89531ece) (w 0x23945188a5911ce 0x12344458d071962 0x3f1c46b86270c6e 0x1d5c47f82970d0e)) (q (w 0x28c63f2860303be 0x254c37c83871789 0x28cc4848921091a 0x189c29387d10c6e) (w 0x112446b897512f6 0x21d4334815101b6 0x77c3ab8fc70fca 0x19a414b86870c06)))))) (q (q (q (q (q (w 0x353470f45279462 0x32c4473892d117e 0x1f9447f888b0d0e 0x235c30181df0eae) (w 0x2ba2518c2970a4e 0x3ac470f82b70dfa 0x1f44490892d117e 0x190434387e513f2)) (q (w 0x19a44bd88d70c4e 0x180c0ef87571462 0x225a293c2970a4e 0x19a4293892d83aa) (w 0x21a2293c7e51462 0x149c3f28845136e 0x253a4dbc60303be 0x25d44bd8c0313f2))) (q (q (w 0x19a44a4885110ea 0x149c3f289b72052 0x1f9630181df0eae 0x1f9446b8c5700e5) (w 0xa5e29382970d0e 0x17543ab88671665 0x180c0ef8559052e 0x112418489a683bf)) (q (w 0x1aa46be42978eca 0x183428b85950d9a 0xc22293c7650c22 0x29ec184c7650892) (w 0x1d940ce818a8fcb 0x22140e488a68317 0x26de2158740929f 0x11241878c33111d)))) (q (q (q (w 0x1624140430f8382 0xc3e0e08395061e 0x229a2c4c72d128d 0x28644484a31972a) (w 0x36c38b85a70e0a 0xb8c222470582a2 0x2b6420b83cb0e82 0x9b64028caf04da)) (q (w 0x227a222c53b187d 0x223c3958a198cc2 0x1cac44f4ae983aa 0x32146c34c03911e) (w 0x29f420e8abb14ea 0x1d940cd4abb900a 0x312421383c48337 0x2104481818701da))) (q (q (w 0x1f64260827b0336 0x1a1c58184bf11ea 0x18ac0a880db0e2e 0x184428c851709b2) (w 0x61e30685990b2a 0xc8c54e8765061d 0x66c49b427b8eca 0x1f444bd430f8d0e)) (q (w 0x77c18783c5897e 0x25ec83d8aba861f 0x18440a880db097e 0x225c306859509b2) (w 0x2aee0cb893c9083 0x30fe4848197126d 0x24245198aad1241 0x4be0978d269467))))) (q (q (q (q (w 0x175438b8cb30b11 0x312620687a8955b 0x162262bc3932031 0x1c2c3ab8e1b0fca) (w 0x242462b887499b7 0x1c5c659872c98af 0x38c3bd472d8e6a 0x12bc2b24ce781d6)) (q (w 0x352471b84af8c22 0x13d42cc8ca499d3 0x184430684d90aca 0x38dc2918afe8b33) (w 0x1e04674807f0b32 0xac07087730ee2 0x1f540758ab680ff 0x38602884fd0c96))) (q (q (w 0x9ac0708a11114d 0x4a42b280a903be 0x12743e987a681c3 0x1fc29e8012893b) (w 0x15842b2802b009a 0x148e23c815b02ae 0x30e225cc4b91235 0x16661f988c50eca)) (q (w 0x1d5c0cec3090339 0x1f9448c47818c82 0x198449047a78c82 0x1f9654688968fa7) (w 0x1e043d386610fa6 0x1e9a462c661126e 0x336c4a347818f02 0x17543c089031236)))) (q (q (q (w 0x6723c0c8c50b96 0x21620cec75b157e 0x2a344d348c580e6 0x2e242938929113e) (w 0xe542ac83231f6e 0x1e040ce81df118a 0x1cd43ab8588957f 0x24f40c387048b13)) (q (w 0x2a344a081df0cca 0x175426c860d20f6 0x246c2c48947126e 0x1e044628abf1206) (w 0x19840708b72830f 0x198448440e18252 0x1b3434d8b6e8b13 0x136471985170b4e))) (q (q (w 0x41ec47a86110c1a 0x1d943d385890baa 0x19840ef87170646 0x169e0ce8187000e) (w 0x3ac07480e30565 0x244455b89a701be 0x9ac0ce85a71252 0x61c0a880e703be)) (q (w 0x38421489468567 0x246c556872d1cb2 0x39c1598903127e 0x114a070c18702a2) (w 0xcac0548d511dce 0x12fc6718d75077a 0x1904003860d0b2a 0x197444e41878cba))))))) (q (q (q (q (q (w 0x16541de86168567 0x1c2c34384bf174a 0x175c15985a78eae 0x3840ef826b030e) (w 0x227a0c3c6611212 0x38449482b3972a 0xbec0b886cc8c2f 0x386c20585cb08a2)) (q (w 0x1d5c30b86a5041a 0x5c60c3870b01c2 0x190481f87d11ae9 0xc3c49041878cc2) (w 0x184430685170b2a 0xc3c2ea897a861f 0x5c433080e1030e 0x2e5446888a6830f))) (q (q (w 0x5c482a8c0f0656 0x12b4527430f81c2 0x17543e884170c22 0x387a30bc929134e) (w 0xf3444285c51d1a 0x23441a380df077a 0x3e142ac832b145a 0x157a382c1df0c4e)) (q (w 0x184426c84ad088a 0x24c449085d513f2 0x36bc10d87051256 0x1c18786870c2e) (w 0xc3e0c3817101c2 0x2444222c41710e1 0x38418789011232 0x25ea070c18702e2)))) (q (q (q (w 0x1d5c4fd41719d7a 0x215a0c3c1df0972 0xfcc5d7430f9576 0x2c0c119901f1096) (w 0xc3e1358a13061e 0x214225cc64120a9 0x19840ef84b91606 0x1cb62ea87e48973)) (q (w 0x19840c3892112f6 0x1aac2818abc8f03 0x2e944cd86dd1f22 0x8cc80f8f31097e) (w 0x41543e8c7570e16 0x5c23f2c64103be 0x1f9425c87810cc2 0x5c6330892101c2))) (q (q (w 0x149a3f2cc3f10a1 0x1f92293c3230baa 0x180c187c30f0cca 0x1f96070834303be) (w 0x23462ea8a8d113d 0x62c4a349fb934e 0x62e1a189fb16b6 0x246c49885271251)) (q (w 0x61c3f2818b1166 0x62e0b880e103be 0x77c3e88b951819 0x390c2228c0a8a4f) (w 0x3840ef85270c2e 0x303a293c18b02e2 0x77c29388491606 0x35cc70d452781c2))))) (q (q (q (q (w 0x185e3858757041a 0x14f47af849d1b99 0x39bc2e9807f0026 0x55c0ad85230056) (w 0x267a03fc1290cca 0x2d6c4d6807f1c86 0x9ac38b82b30c2e 0x148a03fc34303be)) (q (w 0x1c5c44785d70246 0x24ac1a181df04d6 0x3840c5852700fe 0x1e9a03fc171000e) (w 0x242449b83090e5a 0x234414b40e18cc2 0x3860708911127e 0x3840c3878113f5))) (q (q (w 0x5c63e9892881c3 0x2a3460640e181c2 0x15640ce8c0b1712 0xd0c187418b9ad2) (w 0x3944239419d8c06 0xa5e1918765072a 0xef40c48e1f10dd 0x3fbc1958a2d068e)) (q (w 0x86c24482971206 0x189c6d78f850c6e 0x15640c5862b0d0e 0x1fc0ce80730382) (w 0x246a0c4c0e103be 0x62450688b304f6 0x77c135819d00e6 0x223a0c4c0e100fe)))) (q (w 0x73c0c388a716b6 0x3840c4815101ce 0x17141e240e180fe 0x2a4136418790ea) (w 0x12fc4d385d51aa2 0x21f448885c50656 0xc4c1df04d6 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1182075622925584638699248678375628351238979588),(3,1491011),(5,4685909894469454929945),(6,633901773380000880072982864034),(7,1071983720276738231),(8,1176501089039917271056484411686916),(9,19949194611137382822494212),(13,119860593524869),(16,119860593524871),(18,119860593524883),(19,702641815212294172),(26,9372085527155850346583),(33,14765670533),(46,13825794191),(57,1139537711398584407),(61,83572547723273),(63,1139510767793135648),(64,33551602663459632861003820),(74,1108007568822427798),(81,515044718533180521813973803150),(82,9445746397715199426717),(84,51682885427219),(85,122060220588185),(88,292768064666312729),(90,571992890830741529),(91,1108003719927685270),(96,633901773121827541579378098328),(103,5152358511344605742170644275675286),(108,140754468610253),(109,548888),(112,1139510767793135680),(115,9335092931777203462169),(120,139102650605721),(121,1031423831812808851),(128,279253417023758361),(129,6789217066326523355289),(142,77078356066364232488550553),(150,119989355976491107170377732),(151,14647106643980540108804),(153,8032148671856153285989410246230045),(156,571985728915503451014106456151),(170,8522967767039405907993),(184,15436529718),(186,2150128559605231334346751075393563),(187,436884902144081949),(188,9224371956933029240979),(189,633901773084934046833211359358),(190,292766964819157017),(192,74357424408490929508958342),(195,626466874460635559673224159260),(196,344403975273986029837843811529065727492120),(199,218259904036963),(200,270246217769000985),(201,571992890495352854),(203,1008912431551160473),(205,1139540462057037993),(207,562980193548083220),(212,69822587354720235020370070),(213,7564052382712339865754),(216,571992890360979485),(219,139102650605716),(220,213861857525859),(221,9408852908469007302810),(222,8523224517304988532871),(235,328778717394550801),(239,139099495997527),(260,77680605182215324253298838),(261,9408979014204631015586),(262,140204712976574),(263,824258248953725061),(264,636359517652707936282487210120),(270,328798508603850769),(273,311992928758686608703401328670),(276,10773348923201055662084),(283,828761848849604741),(286,810742502202318980),(287,1026919682631073957),(288,1026915284316102788),(289,1026919682631049348),(296,10847144907794660253702),(306,819750800968704134),(307,1035923583082487942),(308,1035927981531652230),(311,1153061706366836926),(312,1033125766064871882756),(313,968373436022988947),(314,8117414157133615865989),(315,314467601055266492132563820548),(320,85771571437601),(328,1071983720276615343),(329,2028404388097574235847704354897926),(334,140202833838287),(336,1806001728584532012),(340,9445804942310728138925),(341,5192923325111779716167314866946135),(343,17613609726801645310645872814238875652),(346,102266259734690),(354,262463237855265752723526688774),(356,9445800424966601416864),(358,98967322140813),(366,125908175495301),(376,140753327480999),(393,837766849014022289),(397,869296994543485073),(416,14765162643),(422,1148544913740587177),(427,232759023551496071958751133700),(443,855785096552431766),(447,9076653869361651949718),(460,51683154124822),(462,292764215905853465),(463,69825095983126),(467,1139536614907412668),(470,42540468506038256190293872179255083170),(475,14094540948),(476,571992890495377430),(484,68725651234845),(491,125358352932996),(495,7932955736241568268438),(510,1153060607593193645),(512,76472860116356497841340573),(513,77380661434338376915804322),(514,9298023808193998979227),(539,1148524020670759074),(545,1139536065151516876),(546,8522967772538641850423),(547,139650796011693),(560,77380587534781987266437300),(562,1153045214430617760),(563,75566055071188231870718099),(570,80273342496835),(571,9298167939327006572692),(572,6308945987),(574,118210789040263),(575,887298196832829572),(576,896305396087570564),(577,950348591616016516),(578,124804368744580),(583,125358017388676),(593,9076838540037728886919),(595,117661570228358),(596,126457663250566),(597,76472970819344985348186265),(599,29319919505393916785639433),(602,12913288357932668919838),(603,4685864843627626668057),(604,9334867709460946280472),(605,12130544221903226470881691335905116169),(607,140204712960220),(608,15053020595190753755202),(610,923326993851793540),(612,572025878461669447),(613,932334193106534532),(615,1148548761964495038),(616,986377388634980484),(617,53332421533776),(618,119860593524899),(620,53332622811168),(623,563017029805252677),(625,571983915489803958286568579094),(629,1153060606586691772),(630,77380587638366979531022498),(648,122607224676495),(650,9408852908468268966041),(668,564567155771003225575670390932),(671,1751949738842415122),(691,120960708944025),(695,122060220711062),(698,9335178524913699397813),(701,1801492083522560018),(702,846777347407683732),(708,12080439348),(710,633894518238582130567208517792),(711,1108007568822427783),(713,562985691106394148),(716,9334921796642577653922),(723,9408979014198187532320),(729,9335047910077265846336),(733,9335065932723052249140),(739,9445872513899338244253),(752,50033617788953),(755,122407650373614628820762655),(758,981897982156013608),(766,122609909424262),(767,1144037465621504206),(786,7932928714643804070023),(788,15436906723),(792,139103322169492),(810,130857387475110),(812,15302303891),(821,2251609936497483573855380341899308),(824,7181320242),(826,563017030409134125),(827,118479379190005248588890142),(828,626466576952146184164456439976),(829,68726725025851),(832,869283245211238428),(833,1639370194458083372),(834,45943830283361617287807000),(844,9445868003702573760684),(846,572024229798355023),(847,314470321470415540720478142508),(849,1648378493358686254),(858,6641530511650326749316),(859,139103322087600),(863,69822218352273219801628804),(864,62871706577752443885592712),(898,345768926414260840817795482924237873127460),(900,9408708772936409096342),(908,571992890830938160),(917,8523220013702877814871),(923,562979093835128857),(924,4685972946511357853718),(925,110621398517228527652814911),(936,1153061708313116862),(937,963869838073323654),(949,68726724976693),(950,1751936540138848260),(951,571987391796207641),(952,1769950938648330244),(953,1787965337157812228),(954,436871705521209361),(955,1751958533056086060),(956,1823994134176776196),(957,1842008532686258180),(958,7748447747163028619411),(959,178283314408939000453610389508),(961,1148544913002610895),(962,9076626847212990808211),(963,9445881514501254799550),(965,3252501),(966,869287647956377735),(967,3318037),(968,7121204408760111628421),(969,8301958157414907936913),(970,1906761920631698171574775615373316),(971,3252503),(972,3318049),(974,3219749),(975,3252517),(978,3252519),(980,1769972931565568044),(981,262472305979671133941301526556),(982,1783483730447679532),(983,144295676237479092629783422816950273032236),(984,1819512527466643500),(985,1842030525603495980),(988,33539064520742),(990,15053034108739421585474),(991,307041168638452088749129244700),(992,6752269527285920596103),(993,17181941979),(996,860289795288826018),(998,3350847),(999,139103322169540),(1001,12214657078),(1002,30830486416546749686530052),(1003,869298094323531929),(1004,14942340130748496445506),(1005,14610298737421724516418),(1006,1787978535861379090),(1007,563017029805154349),(1008,77078282130749907755303060),(1009,262470492148165809933201719312),(1011,3318109),(1012,3318111),(1013,35737282273297),(1014,67103316016394208050987140),(1015,2515281262251981717995589676318748),(1016,80273342496875),(1017,1148556458747240655),(1018,628911624662493794067850821662),(1019,756685010740740136),(1020,1026900988382969956),(1021,80273342496840),(1022,864771401797632064),(1026,8523702366),(1028,10200883224),(1029,1134987379439861884),(1032,1143994578694602878),(1033,963850593599782998),(1034,819735405523927094),(1035,1035908187637710950),(1039,657604719426961424),(1041,6198569931210913931295),(1044,9076748448252428738710),(1045,8523251547150365327510),(1051,9076653868811761819798),(1056,5132016652506857013420622520786976),(1062,9445602261084834906272),(1063,684627416702812184),(1070,69823915655402081423270050),(1074,11275534360),(1075,17046683689),(1080,8522967772538641825847),(1081,1008886589873487968),(1088,139103322169477),(1091,8117382633035467374724),(1098,80273342496798),(1105,1643872141999194156),(1108,1148544912331382946),(1110,9408708773487171616928),(1112,9445602264933595422873),(1114,5172633490890096238072543470485671),(1116,77078356160925530475372706),(1117,810728206269186100),(1118,32989308690452),(1119,9335092958717722132648),(1120,15436906664),(1122,9334863232799689334808),(1124,14942159953224739758086),(1126,77380587539282837779161236),(1127,1867939),(1130,76472860008253061803851908),(1131,1884328),(1132,569517405582540486678446145689),(1133,454892702778163205),(1134,1148557008704381135),(1136,9408852909568585629841),(1142,1134992872366907445),(1146,17046528094),(1149,55617340012335922936791142),(1155,15301410857),(1162,454899300049461268),(1166,77380661164111953510400169),(1167,1867817),(1174,53331146317857),(1178,2150098844208105591415719610859524),(1185,77075773324008039138902151),(1189,3549684143876860696452596303560710),(1191,1144000075715584033),(1193,7268841412844082880644),(1194,140204713017569),(1195,391848905400533023),(1197,1040455772025577638),(1198,8523224525002509721750),(1199,2150079032935904534211003999731716),(1200,8486204919017993150497),(1201,270245116042616837),(1203,623990997887383082222459519124),(1205,1153052361860325581),(1211,9335065917328211706009),(1218,9408708772937214402710),(1224,9076838540037124972679),(1229,9335083947121561804964),(1233,74356059178275094828253334),(1237,423386198091161631),(1239,9408663735840623763606),(1241,292766964819165215),(1242,292766964819157021),(1243,572017632124198943),(1244,6936804533563372576901),(1245,69827377741886),(1246,572025878461472799),(1247,6383316631413488566420),(1248,13503588675189469765710),(1249,9445746396615620960409),(1250,108313439240333),(1251,436896997308620825),(1252,869298094323679385),(1253,1148536116574019782),(1254,572025878662799391),(1255,391843405828882440),(1256,17047027838),(1257,130857387319462),(1258,1153061708313116883),(1259,1148541615004549255),(1260,66498963579883003948712076),(1261,67624126308374),(1262,572008833413799961),(1263,51682885394454),(1264,5192928275965058025536706829451417),(1265,544759510679549845812714553484),(1266,34088551882774),(1267,391847256133115935),(1268,12214255657),(1269,1148539965200285846),(1270,69827377725500),(1271,5839020087),(1272,2988516668874395099151),(1273,833265447134036008),(1274,950363987329343654),(1275,120960373399705),(1276,572010484829118496),(1278,9408965501757622247602),(1279,274854729019115366590001463342),(1280,9683596973179999703731512337621482112832281657348),(1281,571987392802971689),(1282,1148557007965921461),(1283,9408852909568585900192),(1284,572010485097619526),(1285,139103590695108),(1286,833250047998476328),(1287,833201119059836952),(1288,572017632124526614),(1289,833265441161150488),(1290,1153061709319864508),(1291,138546988802140),(1292,15435636766),(1293,1144037465621381325),(1294,1148557008301686972),(1295,126459139850336),(1296,869283249036443676),(1297,6936791021115223023769),(1298,84122639171612),(1299,1112492474403037332),(1300,869296994543542434),(1301,9445602263833614033056),(1302,30240126828564),(1303,6450078629181955299417894513049630),(1304,9371513496329653854263),(1305,8449369978213472059444),(1306,1153060608197492924),(1307,833250047998459944),(1308,262470492037476332793191841836),(1309,423386199231766547),(1310,103366442524819),(1311,896315842521899142),(1312,9445602264933595545769),(1313,631407152995754114171500994708),(1314,633902377916774230923454840976),(1315,9445872513898734166197),(1316,7563957791726800871560),(1317,53332152967199),(1318,824251651548455047),(1320,855784545856987271),(1321,9371914347487110922366),(1322,756652568838610967),(1323,1040432130579177619),(1324,833250047327371304),(1325,105015844151461),(1326,17614339905927684190041041413173665798),(1327,1071983718196240553),(1328,292763115857379348),(1329,7010591510958125162646),(1330,1148522920622260386),(1331,12885745728),(1332,7895931627206777421888),(1333,869295894495002760),(1334,609121813809266260121466642452),(1335,869295894495019172),(1336,7121280983148990349448),(1337,8301741982433502462088),(1338,69825498669118),(1339,609136323133165828765366542398),(1340,9445872500154973159629),(1341,17047535742),(1342,69825297080351),(1343,1144019321397624999),(1344,65894242622850078675615876),(1345,1144045712428294318),(1346,9445746390018014355616),(1347,1153052360450777257),(1348,869294245496037512),(1349,1148524020133863584),(1351,101167217844371),(1352,968358042658701342),(1353,689133764974657566),(1354,7932928714643804045462),(1355,968375087236669593),(1356,9371635123209427206198),(1357,869295894495019144),(1358,77380587377133459179020441),(1359,563017030140600349),(1360,563017030140657693),(1361,122060220211335),(1362,15436611648),(1363,135254830145686),(1364,571992890495352870),(1365,6789122481387425824901),(1367,9076816018191502762162),(1368,810717757753974836),(1369,684600476050317336),(1370,83569393803297),(1371,30830818381368988665061396),(1372,571992890025443359),(1374,9445881522749001547998),(1376,1139514621721690274),(1377,32989040255012),(1378,562985691710398496),(1379,572010484829143110),(1380,1153051261006373040),(1381,571992890495336480),(1382,9335160511064274591891),(1383,34088551882790),(1384,391853301903335431),(1385,9224412492627606724791),(1386,9076816018191838306487),(1387,89618654216292),(1388,571992890495377446),(1389,77378373727311666691178653),(1390,9445602264932790042685),(1391,8412562077158187901096),(1392,140753461969069),(1393,47832447107091),(1394,1148555905367113890),(1395,9076816018191838306482),(1396,418462120252291500995972087841),(1397,6789217058628868120709),(1398,846777897297813668),(1399,42540427879315699397949161292333826072),(1400,1040433780048076967),(1401,130300517498972),(1402,9224480046622017282195),(1403,869298644079460514),(1404,851279847053607069),(1405,828761849185280148),(1406,71333560125763489279221905),(1408,756683907134595081),(1409,1139536611954204825),(1410,563009333223759925),(1411,125357211066432),(1412,69825297104947),(1413,563003286043729945),(1414,8523220012053610373207),(1415,122602056810528),(1416,81915763957782),(1417,4612122903329531928601),(1418,9335065917328345809049),(1419,69820151979125755559075862),(1420,328780366661976069),(1421,30240126844950),(1422,14093623317),(1423,391851654179504150),(1424,125909249327237),(1425,47833453846550),(1426,238708374114467845),(1427,1108003719927218271),(1428,68725651243059),(1429,563000534983155732),(1430,7674624745369370738828),(1431,125908846542981),(1432,120960373522453),(1433,9371909852130196578344),(1434,1126035161940942995),(1435,8523260544995784310824),(1436,7674552683927042113669),(1437,6789122479188067024919),(1438,292764215905927199),(1439,436900847075713053),(1440,1108009767241474203),(1441,53199193175658590463164552),(1442,292766963879641105),(1443,67626274054214),(1444,623979815286658158755778363540),(1445,125909249663140),(1446,14430011540),(1447,562985690770677785),(1448,6198678032995133693992),(1449,140753461944496),(1450,7932928713543084351635),(1451,117658684162199),(1452,633883637795502616463772221585),(1454,117657945956485),(1455,9076811512392852299974),(1456,118210789040275),(1457,135254360244374),(1458,631417429234187251788138356884),(1459,8301904129062719357064),(1460,869298643609600157),(1461,563003286043746333),(1462,609126650177158998776142250116),(1463,69826371084375),(1464,8449437547607555735699),(1465,423386197419933718),(1466,828754151395762311),(1467,6789217058628868055173),(1468,572025877991710751),(1469,391843406298685448),(1470,633883637574137181230851137681),(1471,828761849185206425),(1472,1153045214564835488),(1473,1153045214095073440),(1474,4990042272347147856988088550359193),(1475,125357210992681),(1476,139652338819167),(1477,828750302635278469),(1478,115458654150789),(1479,1112490273768939653),(1480,77378373745326616365777056),(1481,8523251547150365376687),(1482,436896996973273119),(1483,633883637721715641268445642897),(1484,1153060608667295932),(1485,9408708773487305965734),(1486,7084360442062221770777),(1487,15435628585),(1488,1884201),(1489,125355601207437),(1490,1153060609606852796),(1491,436899747228540953),(1492,115461875736729),(1493,9076838540038198575238),(1494,77380661366797577248817318),(1495,1022420481855627428),(1496,1022418282630906004),(1497,118210654806169),(1498,77380661420849018577494191),(1499,15503483006),(1500,85768417058849),(1501,8523395679379461947524),(1502,9445602261633180622909),(1503,563009333559263261),(1504,8523224525002509566087),(1505,17614096554156082120614521895129235460),(1506,628947895979257966596365402260),(1507,8449437547608159715461),(1508,8523413693229625057414),(1509,9076626847213997645974),(1510,1153052360450637933),(1511,8523251547150365401238),(1512,138553901154377),(1513,77075810226509984157679766),(1514,1148524020133961878),(1515,9408947493955041632418),(1516,101167217795225),(1517,139103322128532),(1518,1139516821281816738),(1519,1135011022027219100),(1520,9445881518900173586611),(1521,1108016365720871110),(1522,69827377872958),(1523,572025877991792671),(1524,9297978754048064987190),(1525,9408947485158948569250),(1526,1134992872836702269),(1527,9297861653862831333392),(1528,1135007169977704471),(1529,1153060607593316540),(1530,572025877991768095),(1531,391848905400434719),(1532,77075810226508334890238102),(1533,571992890830749727),(1534,756688860038086696),(1535,76773025234156882953797758),(1536,1153061708178972848),(1537,51081801811133299002097694),(1538,391848905400557599),(1539,9445872497403442348194),(1540,69824827285535),(1541,17047519358),(1542,1867806),(1543,15302311990),(1544,810733703222796349),(1545,1153045214564942031),(1546,125359358738505),(1547,950367834143244420),(1548,15302656096),(1549,100060390498367),(1550,15302295604),(1551,16913301628),(1552,6752265019837868179496),(1553,562985691240456221),(1554,6752319063033396625460),(1555,633902377658542324192136994978),(1556,391851654649405465),(1557,572017631654305817),(1558,1148544913941913769),(1559,1153060608666992797),(1560,77380661164109754017374368),(1561,77380587377132908953485472),(1562,292768063861022749),(1563,846777897163571333),(1564,9445602264933595521193),(1565,633901773084911518939671339176),(1566,14647012062339038109700),(1568,436899747496984607),(1569,47832917008403),(1570,34088551653395),(1571,572010485097168925),(1572,118780872779649556926545964),(1573,869299739899117598),(1574,869298094457921700),(1575,9076653869361651949734),(1576,77380587498728999716487330),(1577,1040432680737775752),(1578,120960373399709),(1579,9334813693751530520604),(1580,572017632325591071),(1581,99515802632259),(1582,120960373399685),(1583,67706598095883976588689504),(1584,981897982156210240),(1585,69822679752751),(1586,1062975420772237516),(1587,1144034165945630846),(1588,5608202047313104248856),(1589,123315119627687931564097602),(1590,869283249304879120),(1591,279253416822431769),(1592,16912310332),(1593,269902967459890680502558244892),(1594,311992928795602618697247981598),(1595,14765670421),(1596,126458870366281),(1597,436899197472735261),(1598,8389484636),(1599,8523251547150365376678),(1600,68725651243067),(1601,69827176046639),(1602,69825296998447),(1603,1148557009039663292),(1604,58035376132517817715196052),(1605,1148548762367180998),(1606,106115154485405),(1607,122060220588182),(1608,1148557009711120606),(1609,9408839382824302059682),(1610,9298127387684947132540),(1611,30239858483222),(1612,7121289988699581685929),(1613,68725651284027),(1614,1153061707843240112),(1615,864760953282494519),(1616,1139516820879220900),(1617,122106193731488467680346156),(1619,9408979023550479835298),(1620,140203236311206),(1621,2576128491667288936085707345477676),(1622,125909249589357),(1623,69825297129531),(1624,572004985794387999),(1625,141295700901952),(1626,1153061707843354814),(1627,120960709066900),(1628,16980385952),(1629,572024229395554336),(1630,572025876515348512),(1631,120960708944029),(1632,108312969494662),(1633,562985691508899871),(1634,74357461157846294518423702),(1635,124809335308436),(1636,1148555359436914878),(1637,1153060609606557853),(1638,990910128676315293),(1639,1153060608197492942),(1640,314467601055266502029913276420),(1641,572024229395554366),(1642,391848903789715464),(1643,69826370846779),(1644,247725469846462489),(1646,2576128490155799620174094440783916),(1647,887308094182588581),(1648,21103644601263457654040081686669410348),(1650,269902968788186869195566759980),(1651,15089733919008555704326),(1653,140203236565158),(1654,14905446628855839596585),(1655,571992890025566240),(1656,127008761110703),(1657,139103321989273),(1658,981902380337037398),(1660,125358687567913),(1661,9408947493957323702462),(1662,144296838723706290810476723457673614475268),(1663,76473265944715673285705885),(1664,292764215905869846),(1666,17614177713508382658974751463701684228),(1668,563003284902903825),(1669,125358419640452),(1671,8707894651363075195048),(1672,1107986675685154966),(1673,1153060609606516909),(1674,74357129229057802105979026),(1675,572010485164277791),(1676,17614238560735380151456110419145769004),(1677,1026940575633998021),(1678,1026940575902449812),(1679,122408425186410819356295234),(1680,119688342092277903713206338),(1681,121502545199136),(1682,77078245480477032680317118),(1684,563003286043754525),(1685,106115355779234),(1686,9335065917328211648672),(1688,99515802632220),(1689,4624854909797813294788254985568404),(1690,74357461319984127709347974),(1691,9445881521098727366875),(1692,69827377872990),(1693,1040457421293019305),(1694,66498484090639526938181777),(1695,140754603188429),(1696,6789217068525882196125),(1698,963817602948472855),(1699,1867944),(1700,436891499951816733),(1701,292764215704543254),(1703,130307430326404),(1704,423386197420032007),(1705,463906499438460975),(1706,9335088447419096809500),(1707,79171347292193),(1708,126455112728600),(1709,122601385639958),(1710,252559716987521837668862312452),(1711,436893149621911583),(1712,74356059178275094828277929),(1713,125354795147292),(1714,15302098972),(1715,140202431144134),(1716,15302393920),(1717,563017030878896181),(1718,68009825913684786888851607),(1719,119859250946199),(1720,436900845800595473),(1723,571992890830938144),(1724,262463237744553761983627837444),(1725,828750302635163781),(1726,9445872497404247654562),(1727,1139548160517742812),(1728,1139533865859792992),(1729,139103322013844),(1730,1153060609606852828),(1733,1148544911525945506),(1734,1153047412648550576),(1735,9076798001593969991833),(1736,1182071540700742911102716243291304700766699552),(1737,572025878662602781),(1738,9445872502354130616416),(1739,9334921797192467628192),(1740,572010483352567839),(1741,126458804101254),(1742,9076834030390988685446),(1743,50780529785106249844572200),(1744,8781690611767021191318),(1745,1071983720276615337),(1746,828750302635262087),(1747,8449491592453157101716),(1748,120960977502356),(1749,125909249466541),(1750,436896997979987999),(1751,129757876101284),(1752,129757876101316),(1753,815243901531111464),(1754,8412679160296561352741),(1755,99516138307731),(1756,609136019573626447386241253544),(1757,140204712665245),(1758,2028404386586195586886435954900998),(1759,633883637721724649017456173201),(1760,756674562896945192),(1761,1008926177124515936),(1762,262474421489161483201370275844),(1763,563003285842878496),(1764,563000535318634528),(1765,563003286044024861),(1766,391858252256043033),(1767,77380587638366978658607266),(1768,1153045214564450461),(1769,77380587633858430155210914),(1770,238707824627228694),(1771,572025878461554743),(1772,77378373754336014173970577),(1773,572025878662783005),(1774,9224480049372071608498),(1775,436900845800644625),(1776,436899746758762521),(1777,7268863942938726662278),(1778,238708374383042582),(1779,8412584592957033013417),(1780,436884899660742676),(1781,77076142303916159324823576),(1782,563000534513369133),(1783,1153061707239112879),(1784,1040449725517054102),(1785,391858251249369095),(1787,15302066200),(1788,127008962322565),(1789,436899747228540957),(1790,9371513490830619238453),(1791,122060220588179),(1792,6789194545579406057607),(1793,3210062267334468509713),(1794,571987392802840601),(1795,9076766473646994022553),(1796,828759099802173573),(1797,100617462030469),(1799,9076622342514455814294),(1800,9335065923925616959650),(1801,6789217063577542893701),(1802,572004986935435337),(1803,1153061707440578750),(1804,8449455562006065258644),(1805,1153061709118496990),(1806,292768063793995808),(1807,1139548160517439645),(1808,846777347407683748),(1809,572004985794191385),(1810,123708817047700),(1811,572025878327336989),(1812,1040455773166313607),(1813,8301827550826086908040),(1814,436899747228819487),(1815,436871705521192977),(1816,1153060608667033757),(1818,436900847075713049),(1819,119687567288493311217205314),(1820,135254830145734),(1821,1139534415212748953),(1822,1108007568553951367),(1823,139103724937380),(1824,436884901674221599),(1825,1139537714687156393),(1826,139103590695076),(1827,1108003719927357575),(1828,1153045214430625887),(1829,139104127328388),(1830,756658066396815385),(1831,32989040254996),(1833,950360688592978068),(1834,1031424932129742981),(1835,77078245444448234050519202),(1836,391847256133115929),(1837,81917173448740),(1838,139102315061401),(1839,423386199231815705),(1840,1026890540740436023),(1841,572004986935042073),(1842,9076653871010986516646),(1843,9445872502353862074536),(1845,77380661366775030481551392),(1846,77379554359468630516039833),(1847,391843405828792327),(1848,572025879535558743),(1849,815244452427931781),(1850,9076798001593970114583),(1851,9371909829592087273534),(1852,8781690634858510205062),(1853,77078319199902630703136940),(1854,1031430430090764457),(1855,130618134431408136),(1856,117661570228361),(1857,9445602264933327044669),(1858,81917307691044),(1859,138003474841748),(1860,15235514516),(1861,119687567144360528807575596),(1863,74356870835014338048475289),(1864,572010485164728352),(1865,828750302635253896),(1866,69825297096763),(1867,21104030036374498170841165133007650847),(1868,139625333820366856),(1869,8301904129062719258757),(1870,262474118076930293647676858374),(1871,9445746396615688069265),(1872,9445881521099197178046),(1873,423386197419933721),(1874,68723436593188),(1875,4685909891719534927897),(1876,69827377856604),(1877,8264713354956952313881),(1878,436884902143983641),(1879,3210048751038498021398),(1880,8707894651362471149736),(1881,549493036447842323),(1883,968375085223272584),(1884,140203236565190),(1885,14905541226988472623148),(1886,4685909891719199383577),(1887,100617461989529),(1889,1652879341253935148),(1890,20771398479259925572409339057071931438),(1891,126457663250599),(1893,69827377856572),(1896,1026941675414061188),(1897,572010485164728400),(1898,828750302903738518),(1899,6789122479188201316487),(1900,126457663250575),(1901,15033172009),(1902,144296838723706290810587421937615168020501),(1903,4612100383681993433110),(1904,66498188942734347585355909),(1905,9445804952208077619345),(1906,19647332235249081842548777),(1908,17614238560735380151424580822902341649),(1909,869295893689606294),(1910,77075773310498890396647488),(1911,9334903781686459678748),(1912,7121267459154894831764),(1913,1148522920622260288),(1914,14610298723676822274079),(1916,7121289988698641997972),(1917,141304223498304),(1918,1107989974287311011),(1920,9445881521098123124919),(1922,76167972019532010070442038),(1925,869283245211238424),(1926,8301904128514842706080),(1927,981897982156111924),(1928,14905446628856175190060),(1929,981897982156128310),(1930,1135026966690889852),(1931,1035947774888738918),(1933,77380661164108104280064160),(1934,633902376256405123706484179104),(1935,125909249400996),(1936,125909249401001),(1937,69519950026403262925840521),(1938,77378373745326065670439072),(1939,67623992074276),(1940,16616688747296235092697038377055305734),(1942,6198808639032118452264),(1943,563000534983155748),(1944,16980418723),(1945,391858252457369607),(1946,101167217795220),(1947,725163654659670032),(1948,139103053660188),(1950,5608458752490387791896),(1951,144128933447737351),(1952,102266461036706),(1953,391842306719981593),(1954,14315123785353289572356),(1955,1031427681043259561),(1957,981897982155915292),(1958,6678405983748827086872),(1959,1148555359436939486),(1960,454899300049502253),(1962,1148557008704037033),(1963,869299743725289634),(1964,1040432131384615062),(1965,69823362117971330620211350),(1966,10847144917140509089798),(1967,10847144930335655264275),(1968,8523251547150365376681),(1969,9076820505846466666662),(1970,869295345544487036),(1971,8523220020303169265814),(1972,490925348289396781),(1974,8301904129064732737693),(1975,141302344679488),(1976,572024227247915055),(1978,10884056434532395089986),(1979,77378373722800370482413725),(1980,572010485164269597),(1981,76775866172376166591283348),(1982,74356059200793093166407842),(1983,4989928379747691980159077558444063),(1984,477900472504155614534926876822),(1985,328776518169952263),(1986,1139536614974136489),(1987,1108012517094187174),(1988,391843406298685460),(1989,1139534415548121233),(1993,1139548160047980764),(1995,9297920205609078169724),(1996,55617266207344130883035289),(1998,572024227046481959),(1999,77379554359464781218594973),(2000,824258248550875200),(2002,9408915964910768808070),(2003,20937491027505779936238007667455672342),(2004,32947139744644019507281964),(2005,131406002446473),(2006,1153045214430601376),(2007,391848903789715476),(2008,824242854582845512),(2009,77380661164101506740494489),(2010,633883637574105654933947916441),(2012,125908712800453),(2016,9076838540037124710535),(2017,125359358738473),(2018,125359359328352),(2019,16979919011),(2021,8523251548799699968166),(2022,77077544224957611994587298),(2023,125355601100824),(2024,98967321616436),(2025,125356406538292),(2026,90713400713236),(2029,455615133428830162871555063945),(2030,9445602264933595480097),(2031,119860593524808),(2032,100061396803607),(2035,77380587539267994372153506),(2038,12885426217),(2043,8264843959344669401113),(2046,1153051260939264175),(2048,76473819464162811703558306),(2051,436900846203306001),(2052,2150098845719558045365482201071620),(2055,68009751991577410062631048),(2056,7084410015749225414812),(2057,1148544913941913775),(2058,270245118056177705),(2059,1148557008704118946),(2060,139100570427549),(2061,9445872497402972487837),(2066,238718270792957957),(2068,702645111263600673),(2070,15302197320),(2071,15301156894),(2072,15302197278),(2073,139653413142654),(2076,1130530515231039654),(2077,1022421581367271574),(2078,42540468468895521613713903614246068386),(2079,139653413634174),(2082,1148557008704413865),(2083,69823915655401530727874713),(2085,499956189795901522),(2088,15435866184),(2089,1884261),(2090,1884388),(2091,8043708269819782529054),(2092,69823362217051072580911273),(2093,124809201172684),(2094,1153060608063275196),(2095,3579091728801565245449),(2096,314473645979557527896218501152),(2100,423386199231766535),(2101,76473081517835373604405416),(2102,8302034753246746378385),(2103,1139532215585407016),(2107,9408979015305954599074),(2108,1153048512159940783),(2110,120959433744517),(2116,69825498636355)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2728273 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7840c48661030d 0x38403f81e720aa 0x24a4330892c830f 0x12e458188588313) (w 0x77c82a8189030e 0x61e03f80e103ce 0x24620c4c1d51819 0x36bc10d8705088a)) (q (w 0x77c0c490450d0e 0x1fc07081d5111e 0x358c62b4189830e 0x390c1a183932032) (w 0x7840c38189156a 0x1fe03f81df01c2 0x1f0c06c850518c9 0xc8c3b2819b0d8e))) (q (q (w 0x2dba06ccaa50d0e 0x4152070c53b2096 0x35a206cc1df01b2 0x50435f8e090646) (w 0x233c52b825b1eb6 0xc3483c4187871a 0x3fc2a84189980e 0x1cac4a3418b8a8a)) (q (w 0x61c0398fa10b32 0x3647aa85590e2e 0x1ca0c3c1df00fe 0x6767218f31208e) (w 0x77c2ac80d9030e 0x3a453640d980fe 0x266c1659010830f 0x28542e283ad0806)))) (q (q (q (w 0x1a1c37a8757097e 0x6c4601426d9e62 0x3846c8427b9222 0xf342298c85195e) (w 0x9ec3308a3312ea 0x54406d81e113f2 0x1fba13dca7b0baa 0x184426c84ad1412)) (q (w 0xa5e2ea89f90c1a 0x1c5c33089a115d2 0x1fc0ef80d906c6 0x2102159c15101b6) (w 0xd8c13d82b3125a 0x41541368a7b0baa 0x77c03f80d90892 0x2442136c5590c06))) (q (q (w 0x7847a5427b8b12 0x34fc3e185c50806 0x1d5c25f8a150b4e 0x1a6c51742b38d0e) (w 0x3aec3e686c90572 0x1f6428b82fb190a 0x1364229844f0982 0x6c463d89f90c22)) (q (w 0x201484481e1079a 0x3844b943098baa 0x184426c82970fde 0x201484489f90c1a) (w 0x198442840e18baa 0x79c187c859052f 0xacc53d830901c2 0x1fc38b827b04da))))) (q (q (q (q (w 0x4154798868701b2 0x3d04129828681b3 0x8cc7a383eb1582 0x415479880d9070a) (w 0x302a06cc07f03be 0x1fc06c8f550e56 0x156406c819d03be 0x57203fc07f03be)) (q (w 0x10d47e540d992c6 0xaac57740e194e2 0xaac0bd419d8ec6 0x213a0bdc19d0ec6) (w 0x3e45ff419d8226 0x15920efcb8b02da 0x28ea136c1270936 0x13b47c942ab8a7a))) (q (q (w 0x360a159cf310b6e 0x1d644f0811d1f72 0x255434a85b7143a 0x3ee426a88d48613) (w 0x47407c81090042 0x28743ac830913c2 0x255434a86930b6e 0xc263b182b2823b)) (q (w 0x235c03f866112de 0x2b246ca43ada0aa 0x1a1c77d83230336 0x19844b743c59276) (w 0xa4e19682928807 0x263446b830920a9 0x56a1d6c3ad00fe 0x111609184358386)))) (q (q (q (w 0x19443298065094d 0x12b603f8c18893b 0x34fc0bd87c309a9 0xeb439a875911ba) (w 0x5ee01a84ad02a2 0x12e64648b190ef1 0xab615882ad180d 0x416474083530511)) (q (w 0x3d0435485290caa 0x210c0c4cc070312 0x35fc397868d0956 0x16dc1fe82ad15e2) (w 0x210c62842b18ec6 0x1b8c3728f8713ee 0xab457882b10db6 0xac63b185b707fa))) (q (q (w 0xff41568af10311 0x1b6c32941898ec6 0x624354872f20ba 0x1be46274189980e) (w 0x5ea1a9c25b070a 0xeb403f807319e6 0x15641588d47095a 0x5ee6a384ad075a)) (q (w 0xab457888cf0311 0x5ec0a880e707fa 0xeb42ac87631a8e 0x343a073c4ad0b6e) (w 0x324138417b8e4a 0x1fc33488f28313 0x39a138c07f12de 0x226a156c07f078a)))))) (q (q (q (q (q (w 0xac603f832b12ae 0xac4492838d1f99 0x232c039890d006a 0x39c3138f8500fe) (w 0x21443942b1875a 0xab472182b0878b 0x9c61d680e704e2 0x16dc073906b0759)) (q (w 0xac633488e8855b 0x16dc15883f3074d 0xac60738271055a 0x1fec7ef84a318a1) (w 0x3fc08986930d2a 0x233439986db0e1a 0x24dc3b383f30aea 0x189c15682b11186))) (q (q (w 0x9c42db83ad01ce 0x1cc08e8034855b 0xd607383ad00fe 0x3e4c34382f12071) (w 0xeb456087630c4e 0x112401a85b701ce 0x16dc1d38271055a 0xc247e380e704e2)) (q (w 0x1ed201ac0e704e2 0x400203fc3070eee 0x108439f40e78db6 0xefc1a3411d8e0e) (w 0x35743d182270f52 0xda409b8f5104a2 0x9c61958acf1886 0x3e641858b430509)))) (q (q (q (w 0x7bc00c80970462 0xad2156c393011a 0x1c4c67886510552 0x362c75086e30e22) (w 0xac621d875f0d4a 0xbc647c866912e9 0xe14143430b985a 0xff65b4846a875b)) (q (w 0x2662251c113178d 0x24ac4d689a10616 0xc2c33289748617 0x12ae33089748617) (w 0x35ac4a0430b8616 0x20a42b844ad9226 0x13b63538be2897f 0x10744a0838905e1))) (q (q (w 0xbc43378be485e3 0x155a178c9a91142 0x21fc08781f91dc2 0xef462e891307b6) (w 0x22843f8841d1282 0x12fc2ca81490ad2 0x1c7c50b873d0816 0x1bec33786730cda)) (q (w 0x38e41788dff1352 0x6d40ab42f18df6 0xbc418541b58366 0x11aa178c92b1306) (w 0x22043f8427984f2 0x260c6478149028e 0x2012178c2f11256 0xbc618582f10b96))))) (q (q (q (q (w 0x1cd447a85dd1141 0xbc618582f1131e 0xc2e129832307f9 0xaba1fec9cd1121) (w 0x19f46b542af848e 0x148e0a28380897f 0xdaa293c1e90c21 0x38c07582af187a)) (q (w 0x19413245698656 0x24e22bac6530ca2 0x47c3bd4589806a 0x26022d3c4c10232) (w 0xe2453146178cc2 0x1b2608b81588d27 0x251c45389b31261 0x78c0e6881c8db7))) (q (q (w 0x22440e5882683c7 0x1941c0470583c6 0x1c963b387c28e0f 0x1cae47886631301) (w 0x35f2396c5f11e01 0x16dc3b385991bce 0x2e6431a8bf28eb3 0x16dc3b38ca107e6)) (q (w 0x18d42db86788c6b 0x353c5cc46358706 0x51c4d183f70f9e 0xcf400b87670df6) (w 0x1e0667c88f08cf3 0x2f6a33cc0350cf2 0x1e9e2a08881022a 0x19e42db84010f02)))) (q (q (q (w 0x1352200c635006a 0xfe40fc84eb08ca 0x231c3e787a70b6e 0x118233cc7670046) (w 0x18d433c84010ece 0x399a200c725006a 0x100620087670b6e 0xace20087670565)) (q (w 0xd420088c70eb1 0x3d942cc42b38566 0x13ac01244618e2e 0x37fc1bd85f308ae) (w 0x30cc3d3833d028e 0x1f3c23086791f3e 0x1c943b382b30df6 0xace2008389006a))) (q (q (w 0xe2422b8a6317b9 0x3824047828c8803 0x18d603b8e988b33 0x381a33cca97118d) (w 0x2c5415947258df6 0x1d6401a86788eb3 0x2b3a159c2b30716 0x127c64546798852)) (q (w 0x51c23f47598d62 0xf6c0c847a78292 0x56c01581568323 0x154c2c185c88fa3) (w 0x19467545838aae 0x16d42a740659d72 0x3db23f2cfdf1f72 0xf6480a47ef8716))))))) (q (q (q (q (q (q (w 0x1e561ab87949053 0x210611d8bb11641 0x13021d7c3af080d 0x51c06e48b38b2e) (w 0x114206ec549067a 0x12c6bc48cd992e 0xdb43e8815b0662 0x234662288cd06d2)) (q (w 0x235624084830ad9 0x97c41582f51b41 0xf3c6cc482b8546 0x23d6066814c91bb) (w 0x86c36984bf0c7d 0x12fe1e7834f0692 0xa2c526808b0d7d 0x1afe52b838d04b6))) (q (q (w 0x242a1e2c08b0789 0x38fc4674911806a 0x2222489c8df0426 0x102c2918815082a) (w 0x7c00c82170046 0x2b5a291c2150dee 0x643fd866517ca 0x148c34d8023003e)) (q (w 0x86410a86f70ca6 0x2eaa291c8d31226 0x244e10c8215003e 0x238c40a8cb11129) (w 0x231c48986f10df2 0x6446987fd0a46 0x1eaa291c023003e 0x84c31c492d89c2)))) (q (q (q (w 0x19843fd49558432 0x258e00f80190046 0x15ca4cdc8430a46 0x1bec0a280ab1b36) (w 0x1a1c31e49b38a82 0xa2231ec2190426 0x140425449e1811a 0x22bc1c88bd893f7)) (q (w 0x8641098b4a9413 0x285e1c58a96942b 0x28764578d3106bd 0x155a517c42119ad) (w 0xf5450e4a338b72 0x7c10b83bd079e 0x16a430e4a1d8426 0x16e465f4a3b8bde))) (q (q (w 0x14ec2ef9068949b 0x3a407185a50ef2 0x13522d2c7e701d6 0x38823f3c5b50b52) (w 0xcd47be837904f2 0x296c2394279871e 0xcd44fe446d88da 0x124c7ba825093fb)) (q (w 0x29b62f98e3c949f 0x281a538c5ef1c79 0x40f46454a0783fe 0x1a9437187110e26) (w 0x158a546c75d1c36 0x9641424a978da2 0x14d474f4aad870a 0x4843ba4abb8ed2))))) (q (q (q (q (w 0x4fc16e84848eeb 0x1ba436e85711c7a 0x2f540308b9a85bb 0x250a55fc3350706) (w 0x50440949438282 0x42c1ad4ac9827a 0x214045881295d3 0x2bfe071877095df)) (q (w 0x1c6218e590025 0x7a45a24b0386c6 0xc140e88452962b 0x18bc6d7899e860b) (w 0x1c8c10d867d14f6 0x18be2d083db1e5e 0x147e28f859d0c25 0x41f2276c49f09d9))) (q (q (w 0x141c05e4b19808a 0x1a2431b4507818e 0x2d2e1958592968b 0x38c6ae4b5b9262) (w 0x268c19d82b49717 0x2c642ca8f2e9757 0x2c741a74bc78436 0x23fa5eac3cf1e5e)) (q (w 0x29ec33486271c52 0x8d44084bd992f6 0x25ec3348bd911fe 0x37fa5edc0ff17b3) (w 0x319c08a8b610a12 0x2f8e2e085af0b8a 0x204463384a108f9 0x221407e85c30b62)))) (q (q (q (w 0x24645f189b107b6 0x1bbc2c58c6697c7 0x11f431984890942 0x1bec2a0854f1c7a) (w 0x28b44988be31022 0xd3c1a583290082 0x128610d80df1232 0x23fc11783891345)) (q (w 0x22141e689470cd2 0xca425080cd01fa 0x24c437d834b069e 0x86c5ed8919145a) (w 0x2f62250c0df12f6 0x3ee2250c4a101f2 0x2eec2b985810a12 0x3ee25ddc6f70a82))) (q (q (w 0x354377858509da 0x29ec5ec86f71776 0x18cc022854111c6 0x1944287856c8c67) (w 0x18cc2a84bd98dee 0x128625085410aa6 0x18ce036804f02b5 0x6a5edcfc11a69)) (q (w 0x2d7a5f1c5c30b62 0x302a5afc6f7093e 0x38042b944a18942 0x2fce37b84a504ba) (w 0x114a5ffc5b51f59 0x2792601c2c3057a 0x77c7784c078816 0x28f412c881083bf)))))) (q (q (q (q (q (w 0x313e1a9903e987f 0x19a43138bc911fd 0x256a5e4c97b14f6 0xe2454d4c518c4e) (w 0x1540318c512066 0x2f266058bc900c2 0x315e06680d30349 0x317607483db069d)) (q (w 0x2f22632c5870305 0x27c40df4bc98942 0x102c41d81230c22 0x2df40e088a71712) (w 0xc8c4c48f7708d6 0xe244718f6d132a 0x1f446e289a693e3 0x271c15584d904b6))) (q (q (w 0x2e241bb81230bc2 0x26b40e0845d114e 0x1f8a22ec3891312 0x13640df84f50166) (w 0x271c0ad84af0c22 0x48c2f085d7039e 0x1174234840b1896 0xc8c7b6899513e2)) (q (w 0x26244b489ad11c6 0x3174442838906c6 0x262401a89b11232 0x3e045b4445d8436) (w 0x238c1c4845d0596 0x26c448c8c5d110a 0x117610d8989006a 0x37c6638cad0e3d)))) (q (q (q (w 0x8fc66f85950da6 0xb2c7978347069e 0xd44d88919077a 0x48c31a423f8436) (w 0x12be0fa88a71076 0x16e44ca8ba7114d 0x221425781af0b2a 0x86c01a89b118ba)) (q (w 0x1f603e897a895f 0x37c453812302b2 0x23fc166823f095e 0x8fe4c4891908ba) (w 0x37c7bd86f92065 0xe0c09181c302ae 0x40ca166cc8d110a 0xe0c1b18c4b179e))) (q (q (w 0x8fc4c482cd047e 0xddc57b8c3e859b 0x8ac1188f5714c6 0x2f2411f8383059a) (w 0x302a11fc4a111c6 0x1444e342cd8466 0xb846ae83d918ea 0x38c72c836b1586)) (q (w 0x26b43b48a2d132a 0xcac094844912d2 0x25ec7ee863288bb 0xf1c67e8d5d08ba) (w 0x38c07583bd07b2 0x28b4561840b05c2 0x25a44d68e5906d6 0x9ac09480351362))))) (q (q (q (q (w 0x1b3222ec3230656 0x86c22e44af9cf2 0x6cc2b2445d9232 0x2624166845c8367) (w 0x274411f89310942 0x2d2c1668918847f 0xd44d8823f128e 0x23fc10d84a11312)) (q (w 0x18ac60542cd90ce 0x49c79f830688bb 0x1ec43d487790f6e 0x27c6229844f05b6) (w 0x158c27d85790fe9 0x79c0e6815313be 0x179c4ef47f58dae 0x1de43e281270866))) (q (q (w 0x113c16d87b10f52 0x13843fa8c0308a6 0xcb41a78f2f01d6 0x8cc48c83cf065e) (w 0x11744cf886711fe 0x26c410d8969135a 0x251c2508989006a 0x2742219c2cd047e)) (q (w 0x117644281110afa 0x35ac1de83d51232 0x26c436984330e3e 0x251c2508989006a) (w 0x10ce1668931047e 0x24c41de83d508b9 0x10cc2c98919059a 0x251c01a89b10436)))) (q (q (q (w 0x11762508989047e 0x117422981cd114d 0x313a22ec23f128e 0x1f466a457d8466) (w 0x8fc4a388ff114e 0x314a03ec4a11312 0x197466a89a700ce 0xe144cf8d41114e)) (q (w 0xcd4471807d0466 0x86c21985931232 0x8fc4a380351362 0xb3449884a11312) (w 0x113c205857c80fb 0x1ac4648cec8afb 0x330c7d7857d11fe 0x7644b489ad19aa))) (q (q (w 0x36da2bec9b107aa 0x15f445343af875e 0x246422e807d110a 0xb3449884330b26) (w 0x26c410d823f128e 0x1f62508989006a 0x28e42f384990abd 0xaf4270859b0f62)) (q (w 0x3d8438f8721134e 0x26b419486d30dae 0xebc408423f92d2 0x8ac1188ae91532) (w 0x8fc2c98919066a 0xe3452888a71986 0x1f4430821b1262 0xb6c20581850892)))))))) (q (q (q (q (q (q (q (w 0x26c41ea8453089e 0x8fe2508989006a 0xf5422483630db5 0x12844c480351362) (w 0x246211fc9d1047e 0x20442a28a8f17aa 0xe44e88283010a 0x262401a89b10436)) (q (w 0x14945c48610859b 0x24645a58a98875f 0x16e40f989f702ce 0xd44d883af132a) (w 0x25ec2a281051312 0x24621d7c2cd0436 0x5bc3e0839316b6 0x377a219c10503e6))) (q (q (w 0x229c21989951712 0x86c1d7881112f6 0xb344c480351362 0xbfc4af834e875f) (w 0x114c196832f0606 0x8c448c83cf0b26 0x86c4d683af0052 0xd403e88611362)) (q (w 0x8fc44284a11312 0x24641e78bc6875f 0x262401a89b10462 0xe340b244338942) (w 0x5ba22ec9311532 0x26c45a589190726 0x10cc22ec45d006a 0x86c1d7883b03de)))) (q (q (q (w 0x221416681051312 0x128403e8861047e 0x92c5ed89a6875f 0x2fdc03186df0dd2) (w 0xe5c453888713ee 0x59c2ab8a9912a6 0x112447185b902de 0x2a62125c8ff020a)) (q (w 0x92c4ca81671462 0x3ba2125c1051312 0x13643f583d30b2e 0xc146618e2d1b5a) (w 0x26544538b891076 0x25a44d681f303de 0x36a44ec43059312 0x5c4538e2d0b2a))) (q (q (w 0x2c62219c03d008a 0x92c21989950b72 0xb341d788ff060a 0x26c411f8885020a) (w 0x262401a807d10c2 0x754453423f8942 0x229a125c5b9132a 0x1172166c885038e)) (q (w 0xb3408281c10436 0x69c20281ae860b 0xc1401e8231045a 0x4140e08449006a) (w 0xf6166824b059a 0x23441d81d1114d 0x262411f89d1007a 0xf603e88610942))))) (q (q (q (q (w 0x77a020c0410f21 0x77e1ca89311532 0x16e444283db1585 0x151454789190aa2) (w 0x26c410d8da5029e 0xd8c1ca8989006a 0x5a40ff804103be 0x1e320efc1ff072a)) (q (w 0x77c07c881116ea 0xe5425081ff0082 0x1f4430803d128e 0x2e246ef883a8083) (w 0x25ec0b7808d114e 0x77e0f88395020a 0x2212116cfa706d1 0x65c48c862f03be))) (q (q (w 0x26544c480351362 0x21842508041128e 0xf64e8803d00fa 0x29ba020c5ef0129) (w 0x16c42a8407d871e 0x77e0828a32812b 0x352a11fc3d51aed 0xec60b424b822e)) (q (w 0x77c6d2816f0aa2 0x3272166c1f30b72 0x4fc2b943058eba 0x16845128550875f) (w 0x122471244058b2a 0x2b617b80ac8867 0x2e0c2dd8fad1e1d 0x14bc78742f78f86)))) (q (q (q (w 0x129423e445d8a52 0x12865b4846e88fb 0x3ed22afc331055d 0x1a622bec1f11862) (w 0x16ee5b483f50d52 0x3f9a2f3c5d51375 0x2892317c31117ba 0x162c37746db830a)) (q (w 0x34606680d10ae2 0x16145dd80d50ddd 0x150406885510aa6 0x13b2068c6270dee) (w 0x1a246d840d58dee 0x3c3c2c5cfb909db 0x37e445d80d101aa 0x19a431388e51c52))) (q (q (w 0x1e36457890904f6 0x30720f2c1e502b9 0x5c068478d8f1a 0x359c2c784a881a3) (w 0x2b628980ac8f23 0x144e03a806d0ee5 0x129a3e0c6fb1b1d 0x30743f5ceb900ca)) (q (w 0x273444647f584f6 0x221e37b8e3890cf 0x272a45dc75f1c35 0x141428088c993aa) (w 0x257e20b873c91c7 0x27462ee841d0e81 0x18ba4eac78d1221 0x73c308462f8eca)))))) (q (q (q (q (q (w 0x276c4af4a318bba 0x28ce2ee89dc93b7 0x324250dc4c31435 0xc9c6ec4a6f8de6) (w 0x1aac2fd8a6e9533 0x1cee39d873e9633 0x182a5adc7571a7d 0x242a5bec5d90a32)) (q (w 0x16846fd4bbb8f1a 0x2f263798bea978f 0xdf25e7c4a51be1 0x2f5637d833d028e) (w 0x3b8a5edc7651af9 0x2e3260bc3270ed2 0x174451c4b8d8212 0x29ce0828a729863))) (q (q (w 0x10b261fc5dd1c69 0xb9474a8a3907a6 0x1f2c37f873f1a72 0x1da45ff4c4b8fb2) (w 0x1006200846a989f 0x11a2099cd210265 0x123465b4c6796d2 0x31ee3af8cb498eb)) (q (w 0x2af2645c2bb11a1 0x1c2c3a78dd305ea 0x324628c8d5e991f 0x2bfa647c757191d) (w 0xb1c3e44aff81d6 0x328614287c98756 0x2c94075802d1459 0x214c0748876964b)))) (q (q (q (w 0x3b0a656c90b194b 0x26ec39d8e9505ca 0x2dbe37f85df16de 0x32c625385091a49) (w 0x46608c811f0ee5 0x32d620c840f0eed 0x1df22a5c54b155d 0x1df619a835b06e2)) (q (w 0x97c14882f50701 0x51c25342918df2 0x194c1c0850b155f 0x1bbc1da801d12b6) (w 0x1be431383350a8a 0x32dc07f877c996f 0x15143778b410762 0x1df619a86270df2))) (q (q (w 0xb4c5a0c0ff06bd 0x97c15a82390c72 0x1df401183350c4e 0xad41aa8f1e996f) (w 0xcd4066829106fa 0x189c65b877d0046 0xb4c1af43558df2 0xa4265fc2390c72)) (q (w 0xd5465f82b5155e 0x32dc4ad86530a16 0x1be400e80230efa 0x1862148c3350c4e) (w 0x821aac6b90d76 0x1bbc2a18fb9168a 0x129c0318381076a 0x36ac15a83350c9e))))) (q (q (q (q (w 0x1be4489862719e2 0x19a43fb43b58d4e 0x1ae611d864f8ff6 0x2c8423f477d84c6) (w 0x34ec3be495b8c76 0xed432b826312b6 0x1be448986270522 0x120411d895a876b)) (q (w 0x189c329865104c6 0xed437c89130522 0x256c11986b88477 0x1fda1dac6270522) (w 0x194c35e8669075a 0x84c10a89551186 0x189c14883b50032 0x12944c842918df2))) (q (q (w 0x8ec14883ad8df2 0x14c4807423b8c4e 0xed6711885e8523 0x2f0235cc1cd10c5) (w 0x5245e046bd8282 0x2bec5fc8bc48efb 0x74444d4913866a 0x3ee431b495b9062)) (q (w 0x27fa34bc6971323 0x1cf416f84ff0af2 0x1c5c638844d0e7e 0x27b437f8d6b09c2) (w 0x16d42f642df879e 0xcec52d473f8b52 0x67607f819c94b7 0x1c8c16d84db1471)))) (q (q (q (w 0x372464d8453089e 0x2f161d18c72955f 0x12e026804b163d 0x23a258fc0e91cfd) (w 0x2a3645b893b151a 0x1cd4330866515ad 0x7c00c80230ff6 0x238265bc43718e7)) (q (w 0x1445814cbf83ee 0x30a47c4836d0fa2 0xba45724b038252 0x3462174c3051c36) (w 0x136430686110b2e 0x336e11d889e99af 0x337e1b48f5d06d5 0x1c7a671c3891ac1))) (q (q (w 0x33a61e9844d057a 0x26ec676c2e51a71 0x33e62db8d8099ef 0x1a4a564c1451591) (w 0x42c0ce46938872 0x32661f78c98833b 0x1cb2420c1131081 0x151c538472d8e22)) (q (w 0xebe2a483ae8a8f 0x373a471c5fb11c5 0x1bd41584a719e62 0x2f6624f8bd88563) (w 0x2f12464c5fb1191 0x19bc0404bc58cda 0x8461c582108103 0x32489cf351225))))))) (q (q (q (q (q (q (w 0x11e4096400d8eca 0x11e620988cc825b 0x14e2185c3890615 0x201462545398222) (w 0x2abe63e8aae919b 0x24a2625cbd112f1 0x2bc403e4d038cc2 0x189c6d582331cfa)) (q (w 0xc8c1c4828695e3 0x12b633684ac9a0f 0x34363ae87111a6d 0x2342687c6631349) (w 0x19f476548d187a6 0x34865328e649a33 0x194a692cc7314c9 0x1bc43718ae505ce))) (q (q (w 0x3c5c3308fde85cf 0x34be330887c9a4f 0x3fb44744d3590ea 0x25e433488fc9a6f) (w 0x248411d89089a77 0x239c11d88e49a7f 0x1cea69fcd3f0cd2 0x31ac40784c10bbe)) (q (w 0x3b2c1608ac298d7 0xc8c6a34d4387b2 0x120c39288149a97 0x15e439047258902) (w 0x1a4427845798e02 0xe0c7ab837889e3 0x4fc0a188729a9b 0xe941d183689abf)))) (q (q (q (w 0x1bcc2fa8e3c8747 0x16a42da8fde874b 0x359e3b18b989ac3 0x3e2a07ec0fd0681) (w 0x24a21a0c5bf03ee 0xd44c04d738df6 0x35d427587ce9aeb 0x24fc0e88bfa89d7)) (q (w 0x227c27583bd07f2 0xd0441a870b134e 0xfb470888c08683 0xd042e388d309d6) (w 0xfb62f98c128683 0x16fc3e183411e2e 0x13221a0c7631aea 0x13dc69c44c989f6))) (q (q (w 0x331c31d44eb89f2 0xad227cc235091a 0x40ec53185bf9e42 0xf3c0e8844e8b8f) (w 0x35e60a483de94c7 0x16fa6bec3cf08a5 0x349a2dfc6eb0676 0x141466785c10b5e)) (q (w 0x1a1c0cd87650d8e 0x66e46b832320aa 0x1f440ab80a90025 0x175c0e7815b0096) (w 0xd447e404b8b42 0xda45de83488a0b 0x38144524bbd8656 0x39f451482869a4f))))) (q (q (q (q (w 0x28426c0c38f0466 0x2a3c7cb4d838c96 0xc8c1ca84709b0f 0x309c3458cb69b13) (w 0x309e191875f1802 0x24bc107813d1e09 0xe4c4b38c1e9b1f 0x65c6c38b6692cf)) (q (w 0xbe24b3c9670726 0x17e130865500be 0x98656182c51459 0x202a162c75f1939) (w 0x34ea64ec143027e 0x16a44fb4d878726 0x259c69d49f78a86 0x361c08588df059a))) (q (q (w 0x19a44bc49679326 0x2a3c7cb816a9b0f 0x364669d810b0726 0x36440858d8f1a75) (w 0x32742468c1e9b1f 0x2e544c34d959766 0x65c4a28d911b2a 0x22944b386031a76)) (q (w 0xe472949679b1e 0x2a526c7c10b171a 0x10a46374a95866a 0x38612d80e09b23) (w 0x22326cacba71119 0x175467b4d9b972a 0x74e0e986129b53 0x24342fa85f70fe9)))) (q (q (q (w 0x117457082e89b6f 0x22bc3528d0d0ea2 0x375a174c27b0eba 0x2c8c1b44dc98baa) (w 0x122e24585569647 0x345a189c31f0625 0xdc5a6431f83aa 0x374e20b81769b9f)) (q (w 0x1cea6eccc031d95 0x1c826f3c7d9101a 0x2f1637f8ea9178a 0x274c34d8c2b1119) (w 0x3dfc4464df184b6 0x96c6f88b9d0712 0x54403989170df2 0x23943348908973b))) (q (q (w 0x2cb604c8b2c9213 0x2eec48c8b9d1211 0x34fe1b18d3e973b 0x37c61358fd304d6) (w 0x1afc61282351839 0x23944578b9d108e 0x16fc60e46bf9be2 0x296435f895d1056)) (q (w 0x2e744238df111ca 0x30722dfc363115e 0x16fe2df825b19d6 0x16846f046bf9fa2) (w 0xad45728ad29057 0x1afc69f890e91cb 0x146430845bf8b7e 0x16fe2df827a8d7f)))))) (q (q (q (q (q (w 0x245c4858be71119 0x184a485c78d1222 0x243e2d083d5155e 0x1c724aec7d11b89) (w 0x2abe2ce860b09b6 0x271c09182ab12b9 0x15924aec5d7039e 0x28a47414b9d8246)) (q (w 0x3c0437e87130e42 0x104c3bb4c1d8876 0x34fe26489fe984b 0x245c2df88671201) (w 0x27fa433c90d13aa 0x1d7c6c449d58b2e 0x24346ca88469bc3 0x3654025888c9b2b))) (q (q (w 0x240448288470252 0x156448889170b7e 0x1d7c7d9404b921a 0x24145ca8902920b) (w 0x16fc48088af111a 0x12c43389191212 0x245c48685a110d6 0x24026cac5591222)) (q (w 0x366e48685bf1b36 0x24144468dfb10d5 0x219c48c8909115e 0x12e6ca804b121a) (w 0x12e0258d9b1205 0x2eea433c1e1121d 0xc8c162404b8096 0x180c6db82e8920b)))) (q (q (q (w 0x30445fd42e98096 0x22343c68911122e 0x246402581c103e6 0x2402484c90305d2) (w 0xba448c85bf1aee 0x71c446490d9822 0xbda435c86b121a 0xbde02589110ec6)) (q (w 0x186c22e85430aa1 0x28942dc89bb0b96 0x16fc48084170096 0x21ac0c282e91232) (w 0x240c48482f7122e 0xbde485890285d3 0x16fc48084151119 0x4840e688d08c37))) (q (q (w 0x15c134486b82fa 0x8bc143828f11a3 0x73422849098632 0x186c366888d05f6) (w 0x1d7468686a508ba 0x211c13d82f71232 0xba6025890305d2 0x14a43558bd70d99)) (q (w 0x12c1748769115e 0x12e48c878d0fea 0x246402586f104f5 0x9ee29d8d3e8097) (w 0x12c2df8ab11201 0x14bc6c6404b9776 0xbde0928f8285d3 0x117609487391d45))))) (q (q (q (q (w 0x34aa2dfc50d1db1 0x25dc696862f15be 0x186e0ff839107e6 0x2ba43738ba50f01) (w 0x18be1c8876507e6 0x18ba39cca351875 0x186e463861b032e 0x28ac317c1ff032d)) (q (w 0xc8c2c686988f1b 0x18bc23882f507de 0xe44463878d15ee 0x65a30dc3230c36) (w 0x19aa30dc61b0ed2 0x29f426c86110576 0x2fec4e88c8514ea 0x18be20e81d508a2))) (q (q (w 0x22b2335c5f71701 0x31bc44c478d8722 0x1e3402547f58816 0x1942fe8c7a8f1b) (w 0x189c2ba45fd9d72 0x281a2bac6f10d4a 0x2bdc02548478be2 0x16ac3868f92911b)) (q (w 0x1a1c174800d19ea 0x3646383e71a56 0xf9e4bf866512d9 0x22fc5d0400d801a) (w 0xd0c006878111e2 0x343438d66801b 0x22be7438cca8b57 0x25b22d5c5ab0f01)))) (q (q (q (w 0xfcc02548bf8cc2 0x137a006c00d1203 0x32b472744dd89ba 0x231c57b8b690096) (w 0x33d226fc3bd02a2 0x33d2481c5f10bee 0x187431085a90a52 0x3fc5b8490b97fe)) (q (w 0x360414780571016 0x8cc73e8a291082 0x307c1c7803511be 0x46c67e490d806a) (w 0x151c53680209223 0x24663138daa922f 0xe5a4bbc76314f1 0x27460b38169011a))) (q (q (w 0x3bc62184131d15 0x8a43d0879f0f1e 0x35443ca47a1805e 0xec61d882b48f2b) (w 0x3392503c1e708a5 0x28a64dd873d09fe 0x3c82515c03512d9 0x162c6304a6d8c4e)) (q (w 0x150c38a8ad294f3 0x189c45b82b514f2 0x142c3138cf114da 0x50c5e747159b46) (w 0x1f863f0804a94db 0x157a0afc15f16ed 0x10c3fe455f8666 0x192c753418b8316))))))))) (q (q (q (q (q (q (q (q (w 0x2b7e702889e9563 0x393a2ddc45f0b75 0x1f2c0758431078e 0x2abc3ec8dc512ba) (w 0x1594368853b0932 0x93472c85610556 0x1266195812906d6 0x1efa3e5c1f91ba1)) (q (w 0xdac1b483a305c2 0x1efe6f18b4c8747 0xad465b8ae50775 0x382c0254195832a) (w 0xf6c2d08b2896e3 0x25743ea4b298e6e 0x184426c84f5009a 0x56c2eb8dc7138e))) (q (q (w 0x3aca3eac1cf0fa2 0x1541bb495d865e 0x324c0254b7780ae 0xc8c6c690549703) (w 0x2eee297876911ae 0x180454587eb2059 0x131c26187690c3e 0x56a300c5b50a5e)) (q (w 0x187e42888ef00f6 0x386070825b1fb5 0x187c1c483231eb6 0x7fc10088510246) (w 0x225c5dd86010382 0x3d6a300c96d1186 0x704461861f0712 0x214444b81230402)))) (q (q (q (w 0x30e25ddc96d03fe 0xcd464c8af71eae 0x230c3498f430096 0xdd46c090548d27) (w 0xcd464c8f5704f2 0x379402542799186 0x1da446b869304f2 0x38213cc8510246)) (q (w 0x187c5dd83890646 0x21d444b812304f2 0x7fc0fc820110a2 0x3d5a070c96d0382) (w 0x96c2388d070596 0x9e61c483231e4a 0x10ec44b8bf512f5 0x132404043758816))) (q (q (w 0x33dc4ef85651052 0x48c2f48a7d1856 0x23bc320897b112e 0x2134025885104f2) (w 0x25e44b688c30ed2 0x3f7a13cc0e10566 0x187e3b4872d1c2e 0x17a461586430ac9)) (q (w 0x9e44b988970246 0x21441ba861f12f6 0x18044b682b312f2 0x2e3c7588ed084f3) (w 0xdd44bc461f8dba 0x10c7d846438566 0x1b0c2a1861f1756 0x2f7c4e186231fbe))))) (q (q (q (q (w 0x213415987ef1722 0x11c418e8d891186 0x247a349c7690716 0x143c28488d7001e) (w 0x1a4c6b085290c42 0x9e43218d8911de 0x1da44b6860101c2 0x2ffc51d8fde801f)) (q (w 0x10c3fd40e19706 0x35847ef85ef1bfe 0x9e62a086fb122e 0x38e42858a8711ad) (w 0x9e429485f316be 0x9e63b485410df6 0x41545f9825b0b31 0x1f946a383890646))) (q (q (w 0x80413c84c3098e 0x3c2a080e103fe 0xdd44b6400f8ed2 0x2f041bb86eb075a) (w 0xe2c7d887fb04c6 0x69463281ae81c3 0xa9c04e83f504f3 0x2abc13d8560813b)) (q (w 0x2e246d48e710aca 0x6a408b814512da 0x25246ed8875013a 0x3c4b7864112ea) (w 0x365c4bc897b0dfe 0x276084838b1186 0x323443a8d93112d 0x25bc070809d0096)))) (q (q (q (w 0x230c6cb8979001e 0x3bc204ec97b0716 0x274070c13d01f2 0x27b44bd409d8ebe) (w 0x21d41de85a10562 0x25e404e8adb1722 0x3c4b788c31b2e 0x344c4bc409d8716)) (q (w 0x1b9c20584571376 0x6a41318bc106ee 0xe2c4618fb10ff6 0x5aa13dc8970bba) (w 0x28ac2a08145171a 0x364c4bc43758212 0x8221bac37508af 0x3ec43fd827b04c6))) (q (q (w 0x21d444b838b06ea 0xac44bd420983e2 0x25e2104c8c30412 0x102c5158b891376) (w 0x26141bd8eb712f6 0xcf409e8a570122 0x7ec1048017003a 0x3c4b786f9013a)) (q (w 0x33c055409d8716 0x2f6c37d8541028a 0x17744dd89791456 0x102c21d843912f6) (w 0x33e44b896f1186 0xcf43fd8a5111ad 0xe2c1ba8fb106f6 0x8260f88875112e)))))) (q (q (q (q (q (w 0x82437d8a2b08ad 0x8260f88875112e 0x1c2213dcbc712d9 0x15040a289b31c8e) (w 0x9ec4bc43758dea 0x8244bd83751456 0x21d444b896f019e 0x27446b40cf83e2)) (q (w 0x13e47d885c68413 0x168443a810507ca 0x1c841c588c30b2a 0xc8c23483bd20aa) (w 0x25e4545897b0dfe 0x9ee1c588c31b2e 0x225c1bac5dd1375 0x25ec13d837b8816))) (q (q (w 0x365c4bc82091516 0x230c1c5809d019e 0x12a04ec00f12de 0x102c4dd40cf991a) (w 0x10ec1bd897a8413 0xfdc691873284f7 0x9ec4bc87650d1e 0x225c4bd81cf0bba)) (q (w 0x9ee4618f570876 0x225a1bdc1cf112d 0x25bc42883e5987e 0x2e9432e897087ef) (w 0x834653870b12e6 0x230c1fb897b0dea 0x21443b2896f04f6 0x23bc51a890687ef)))) (q (q (q (w 0x2f744a5887488af 0x23bc22b83bd07f2 0x1d944ba89491186 0xc8c2008c3288af) (w 0x45c02484570712 0x1d94461815702ba 0x1ce2200c27b06f6 0x1d941c1846107e6)) (q (w 0xfc00b89e287e7 0x1c3c38686871a9e 0x332c71883f9115e 0x100406f80e910ea) (w 0xfdc2ca83f30096 0x5e4b788510eca 0x401a1f9c3891481 0x56c08c87db0bb6))) (q (q (w 0x7d444b882d00f6 0x21444ba89490382 0x168443a85970b3a 0x27142ab407b91de) (w 0x11bc0d78327063a 0x165406f80eb00f6 0x5c4bc85a110ea 0x25bc428827b07e6)) (q (w 0x2a64717882c80f7 0x9ec1f988ef00f6 0x25e42d0887510a2 0x33c203dc96f002e) (w 0xfce46b8d470c4e 0x27d42a843f784d6 0xe247bb830b0342 0x165413d83f711de))))) (q (q (q (q (w 0x168443a88c316d2 0x21444b7801712f2 0x1ee007809d00f6 0xd24341832d1145) (w 0x73c216430b9d96 0x1ea465d8cd30f8a 0x1bfc18583c71472 0x17643508d388617)) (q (w 0x1f8c518889687ef 0x3b2c160834e8803 0x1bc2d342c187b2 0x55c65d8897105a) (w 0x25240e081f502ba 0x38bc477406f92ea 0x115e1938323105a 0x199c18583f70801))) (q (q (w 0x11a41c488ef1c5e 0x25241b18449077a 0x1bc160827b12ea 0x165c2d088750dfe) (w 0x1d7c4bd84570b3a 0x214400b897900f6 0x1be007896f013a 0xb0418583f719c9)) (q (w 0xfde7b090508617 0xc2c11088ef0712 0x3b2c1a4834f0652 0x25241b1844900de) (w 0x165c2ce827b12ea 0x25e403d875f12f6 0x2144007896f002e 0x17544e0406f813a)))) (q (q (q (w 0xd1436c87dd0cba 0xfda110c0e30c5a 0x88611083470652 0x25c427c80fd0ff5) (w 0x21d42ca8ecb0442 0x1f6c1c480df0b42 0x1dec02387d9101a 0x9ec1bd8cbb0982)) (q (w 0x1ec3af897b0dfe 0x25bc2ce859712ea 0x2524007801712f2 0x214403780e301d6) (w 0x47c79f4047813a 0x11a40fa8897105a 0x13043bd8047077a 0xe24191837b1976))) (q (q (w 0x167413d89751292 0x1bfc2d088750b2e 0x25e403d875f12f6 0x3ac007896f002e) (w 0x274428806f01c6 0x56c08f8896808f 0x32ec260877b00d6 0xdec47789751292)) (q (w 0x1bc07580e3008e 0x1ec3af897b0dfe 0x5c4bc859d0b2e 0x274428800f12de) (w 0x1ae15888d6808f 0x225c61f897b1186 0x274428800f12de 0x704587406f808e))))))) (q (q (q (q (q (q (w 0xe243af8a8b183a 0x1ec1f2897a80f7 0x2144461804700de 0x25bc04e801712f2) (w 0xfcc57b4047801e 0x814193846b1efa 0xe0c37a875f115a 0x25ec2d083e480df)) (q (w 0x12c646887500de 0x9ec00b8979008e 0x230c4b7809d10a2 0x19744bf4017801e) (w 0x40c43318cda808f 0x34ea037c04b1116 0x217a03dc987121a 0xd44be409d92ce))) (q (q (w 0x88601a897e840b 0x9ee3d487c50859 0x92185c0eb1785 0x1a5c63043458a96) (w 0x35aa1bdcae50e22 0x41416643838da6 0xf961e987b2859b 0x2e4a1f9c3830691)) (q (w 0x10e45c943f78882 0x115e28786548803 0x11860e08ab30c21 0x13e62de85ad0035) (w 0x143e35286e31d41 0x25b22a5caf9035d 0x1952039c97900e6 0x34c22ccc6a7093e)))) (q (q (q (w 0x169e19a89131782 0x243a2e3c2571f0d 0xce45a045d98af2 0xe662e683988c03) (w 0x3472316c3db177d 0x2f8c245464396be 0xf3c727448b8036 0x4dc24b85648d1f)) (q (w 0x1a5e7af80ee8d27 0x1de2138c2d904e1 0x3d447888137005e 0xdac57183470692) (w 0xcac1b18007159e 0xda42af836c8d43 0x1e1a2afc363000e 0xcac77246c38d62))) (q (q (w 0x1ce607888788e5b 0x12a3c3c3cf0e59 0x150c04a47bf8f7e 0x1fbe604883e812b) (w 0x1cc2085c10b0095 0x16bc2a18ddd06a2 0x4a46a243518e1a 0x213600d8a80901b)) (q (w 0x21cc4098ea7176d 0x23f2451c4910902 0x25401048ad9e5a 0x22b645688e8915f) (w 0x1b5c1998f330025 0x12a199c363000e 0x8442648c38222 0x150c3868ddc909b))))) (q (q (q (q (w 0x24361df8e9c920f 0x21da19fc33f0689 0x30f44f243458b42 0x245e20a8ac4921f) (w 0x252e1ec8f690e3d 0x393c2b4c5690f59 0xcac1b180071052 0x278e2dc80fc938b)) (q (w 0x30924fac41d111d 0x41bc3974a35881a 0xfc61f8804a8e5f 0x1fda520cfb90a9d) (w 0x5bc6d2813f171a 0x15040f881051dd6 0x272c2858abc94a3 0x1cba4e5c6f30bf6))) (q (q (w 0x1bcc2a089cb194e 0x1d6c385803511e2 0x2cfc445472f9156 0x1d6e47e85a10b96) (w 0x160e6d983b70b05 0x2ca44228bfd1699 0x61430185830096 0x1bcc2a08e3d11fa)) (q (w 0x1d3c2058ede8b07 0x2ff423b85510b0a 0x180c59483db108a 0x15c408b8e3d030a) (w 0x23f42d086f30a82 0x8e432686289397 0x52c19c86010dde 0x10dc1f78de313e6)))) (q (q (q (w 0x15442c2874b0e9e 0x272c0258db308ee 0x180c22488ab0b06 0x38f4397818506c6) (w 0x150437985710ada 0x23fc397875b0ebe 0x36f433f87da8297 0x3940768df30ee6)) (q (w 0x393c39186d10e02 0xcac1ed8ded0e42 0x23f45e3888a81cb 0x13d45a345838e5e) (w 0x13d61ed80e50e42 0x23fc0a5858311e1 0x74e29281d28297 0x160e38888bb11ad))) (q (q (w 0x7c451b8e85035d 0x2a9a2c2c4490afa 0x55c06f81ad1ade 0x2114090888b039e) (w 0x1bcc445875f0b0a 0x27c16a821b054e 0x2f2418e869107ea 0xaa446441ad9156)) (q (w 0x160c0d685ed0d56 0x2f2418e88690ebe 0x238c2f641ad9156 0x1bf457942d589ca) (w 0x17b22c1c74b0d96 0xb542c186ab0b86 0x36ec2ca86f311fa 0x22ac5e4831d0ebe)))))) (q (q (q (q (q (w 0x6b643481ad0b62 0x4142ab8fb91a8d 0x1b0216ac5ed0b86 0x23ba2c1c1f5064e) (w 0x184428b85831602 0x73c090815b00ce 0x222c2f682d5108a 0x6b42e585fb0bf2)) (q (w 0x6b647f814b10d2 0x23ac4778823149d 0x1b442128aaf11f2 0xe642b28b7306d2) (w 0x4d44ef8d510ac2 0x222c6dd88fd0bae 0x52c43481ad11e2 0x1ac473414b91fe))) (q (q (w 0x48c3ea41ad9156 0x161644582d58556 0x12a326c5d71115 0x52c0d64691986e) (w 0x3ac0ac414b91fe 0x17dc39f41ad80ea 0x17f2360c6210c46 0x1ac675857505da)) (q (w 0x1872035c8d71a8e 0x14a439f85ed0be2 0x235a2fecbff0d82 0x23cc47f86c19a1a) (w 0x22ac035472f8296 0x1a94154406b91fe 0x15b45e4831d11ae 0x1ac2fa86f30a82)))) (q (q (q (w 0x23cc3b088ab0e5e 0x12a035c8ff0296 0x3a5451c414b9426 0x23c45998da9155e) (w 0xb0c39a88f911d6 0x1ac37f871d0e42 0x15b62f287aa8553 0x1cbe46b80d51a8d)) (q (w 0x146628c86051bcd 0x3aea302c5dd0c5d 0x175c16a462f9bb2 0x1d3e20b89da85ab) (w 0x21aa3adca4d0095 0x4fc6cf47ab882a 0x7ec0b4816f1b4a 0x208e29789768fab))) (q (q (w 0x1e42435c5d30d7d 0x12a3c8c4cd0bf2 0x165c30643398672 0x25de36b894a9193) (w 0x23c2088c1110a95 0x72c0ad85ef0246 0x18744108b010bda 0x1da455d888b189e)) (q (w 0x187601a89a88a97 0x29821c8c3910095 0x3c9a4e5c1d901d2 0x300c2298d6b0572) (w 0x1f5c02549db8796 0xfee1fd804a8faf 0x12a115c22b0095 0xd74025435986b2))))) (q (q (q (q (w 0x8de11b804a86bb 0x12a1bfc37f0095 0xf8c025435b86b6 0xfbe1f7804a87c7) (w 0x12a1afc35f0095 0x26e4025436186c2 0x4561a181149373 0x12a086c10d0095)) (q (w 0x3dc02540fb81f6 0x3fe07f804a81ef 0x12a083c1070095 0xe3c02541138226) (w 0xe4e1c9804a871f 0x12a118c2310095 0xe1c0254385870a 0xcd619a804a870f))) (q (q (w 0x12a204c3430811 0xfa40254337866e 0xfae1f5804a87d3 0x12a119c2330095) (w 0xd0c1cd42398472 0xe5e1a183968737 0x90a11ec3430479 0xffc02542438686)) (q (w 0x27ce544804a87ff 0x12a509caed0095 0x2ea40254a3795f2 0x293e5d9804a949b) (w 0x12a52bcafb0095 0x2b040254a819692 0x2a265e9804a950f 0x12a545cbcb0095)))) (q (q (q (w 0x2ebc0254a9996b2 0x2af65d8804a9567 0x12a560c34317bd 0x1d4c025420f841e) (w 0x2b16666804a8ea7 0x12a56dcc4d0095 0x19640254ae39912 0x2816502804a8cb3)) (q (w 0x12a576cd410095 0x34cc02548b99172 0x2bde70c804a95e7 0x12a57ccde30095) (w 0x9cc0254a47948e 0x2bee62d804a84e7 0x12a587ce3b0095 0x2dfc0254b339c26))) (q (q (w 0x159e2b3804a967f 0x12a079c0f30095 0x65c0254a239446 0x2d065aa804a832f) (w 0x12a575caeb0095 0x28fc0254a8f951e 0x2d1e707804a947f 0x12a5a4ce730095)) (q (w 0x20dc0254b559caa 0x2d665b2804a906f 0x12a4d7c9af0095 0x3d340254b659efa) (w 0x2e3e7ac804a96ff 0x12a5d2cf670095 0x3d1c0254ba99b4e 0x2ebe78d804a9757)))))))) (q (q (q (q (q (q (q (w 0x12a5d8cf0d0095 0x16340254a439486 0x289e513804a8b1b 0x12a5d9cf990095) (w 0x27240254bbba032 0xd4e1a9804a9393 0x302462c3431189 0x14e402540c18686)) (q (w 0x5ee1a1817a8a73 0x12a156c2ad0095 0xd0c35a48419082 0x2efe77c804a8d6b) (w 0x12a574cae90095 0x250c02549fd93fa 0x1f603e804a9287 0x12a556caad0095))) (q (q (w 0x2afc0254a3d947a 0x8ee11d804a957f 0x12a256c3430959 0x244c0254af195e2) (w 0x2f066d5804a9227 0x12a0cec19d0095 0x27dc02544a38946 0x2f266a6804a93ef)) (q (w 0x12a54aca950095 0x394c025496792ce 0x2f4e6c7804a9797 0x12a5ebcebf0095) (w 0x62c025409d813a 0x186e30d804a8317 0x12a03dc07b0095 0x40c02545a78b4e)))) (q (q (q (w 0x27461a189d08207 0x12a300c6010095 0xd0c30f415f82be 0x1ce1a180728c3f) (w 0x12a1a1c9190095 0xd4402549199b02 0x2f7e62a804a86a3 0x55a025c1110095)) (q (w 0x2602088c923101a 0x2f347654be38aea 0x2c7a22fc3bd08be 0xe2442e4b1f80f2) (w 0x19944c088f112fe 0x217646386610cd2 0x75c4b64bcd801e 0x7e44178877101a))) (q (q (w 0x75e5e689230402 0xcc42708ec512fd 0x1c8448c85eb0bc6 0x381476589bd18de) (w 0xbb44c488990dfe 0x261c26f82d7087a 0x11cc20583bd001a 0x231c4c181d708e2)) (q (w 0x2f344918769129a 0x26ec4c441d78646 0x261c20585cb1206 0x32e46c48c4f1216) (w 0x22622f1c76903fe 0xe3c20581018202 0x248c2f1885303ae 0x4041c745eb979a))))) (q (q (q (q (w 0x214c5e6892303ae 0x2602080c8f10bc6 0x24144bf841f1402 0x240c29782e91132) (w 0x1da44a689831bde 0xba616b832b0646 0x33f44c08daf0b75 0x350c76584210cfa)) (q (w 0xb5c08082e91312 0xbc65280e309be 0x2b0c72789870436 0x17ac23783bd001a) (w 0x1da44a688c71306 0x75c1c7832b0646 0x248c47885e310a6 0x3294088400d979a))) (q (q (w 0x34080c1c103f2 0x178c42981d7071e 0x402006cbcd11e2 0x10942b4410182a2) (w 0x2034637841f177a 0x16ac4c388291132 0x260c195839b0202 0x2f344918769129a)) (q (w 0x4060a8800d04d6 0x4092088c66912d9 0x22d432a41d781d6 0x1ac452f86e30dd2) (w 0xba624f85fb0eb2 0x10863298b5320b5 0x137e010801b20ad 0x182a072c5a101c9)))) (q (q (q (w 0x19cc07285d309ea 0xd8c00385a10e42 0xcdc37740e587b6 0x105422844f58e26) (w 0xd4e52183528ad3 0xfa619b83e906bd 0x29020bfc58702fd 0xf0c1f245878a82)) (q (w 0x17c42d68cbe8787 0x16ae0848b2e87cb 0x83439987c91801 0x1bfc74b420d8eae) (w 0x2dcc58b85648b5b 0x13244a580808bc7 0x1bfc2b289df1422 0x182e66e8be48bd7))) (q (q (w 0x1d2a377c1fb0f19 0x1cce37987110bf2 0x359c4408e4b0f9d 0x1dcc26c87da9053) (w 0x247a45ac0eb02a6 0x9ac546490b8476 0x381444849198c06 0x246648c89471236)) (q (w 0x24dc48c8715160d 0x24f238ac6f71c72 0x17bc48cc66514f2 0x26f649b854116be) (w 0x28062da85a918c1 0x28040c587151a6d 0x15045af89bd1c7a 0x7f4575418b8dee)))))) (q (q (q (q (q (w 0x26f6370835c8e2b 0x23661c3833511b1 0x926124813106d5 0x28061478f23050d) (w 0x2476191875f1239 0x3a72520c66911e1 0xa4e1498f290796 0x1c846b584e10d05)) (q (w 0x347c66b4a5f879e 0x2c5e65d8a3894f3 0x2cbe3af831108d5 0x20ba520ca4112d9) (w 0x7040fd86130a4a 0x2ef6194835c905f 0x3d125f9c5451a15 0x1c0c1d44bfb946a))) (q (q (w 0xabc4c38173078e 0x9846da821f0416 0x279412482470256 0x231c4c188f1159e) (w 0x32dc15b840b129a 0x3c720b9c32b1132 0x1e02105c8c70ebe 0x87e478866317c6)) (q (w 0x82e21e83630416 0x22341fa817310ed 0x32dc463843d0416 0x5cc6008a0082e7) (w 0x116422a82d30596 0xd8c65b843d0416 0x82e4c48de102e7 0x1d7c2388311043d)))) (q (q (q (w 0x82c4c4817306c6 0x82e2468ba882e7 0x82c40981bd0c2d 0x8cc0798aef12da) (w 0x25b2079ca410216 0x82e49c81bd90ba 0xb145a9826f19e9 0x362c3528ea10e22)) (q (w 0x1d7c46386631302 0x10f410f424991e2 0x5cc1ca821f8492 0x24e2124c9230e6a) (w 0x18b44c3421f843e 0x300433e901704c3 0x186c191875f118e 0xabc0238980855f))) (q (q (w 0x24e453481f110ee 0x19f43438260856f 0x29a43af82b70d8e 0x186c19181f110ee) (w 0xef456142619272 0x280465b821b1162 0xc8c1ca875f1212 0x21dc15789230c36)) (q (w 0x1ab4023824903e2 0x87c157898104c2 0x92453481f110ee 0x2602023c9390416) (w 0x87e352820b917e 0x145c4be8cb71cd5 0x1b1c366800d0d16 0x2ebc0e0832304d6))))) (q (q (q (q (w 0x9261f388c70ebe 0x145c30881cf1131 0x1fd43a885cb0d9a 0x344be82490656) (w 0x1d7c1358323043e 0x11c42989231272 0x2ca443b421f9482 0x231c5ee8b69130e)) (q (w 0x231c158872a8493 0x338a130c21f1272 0x2d9412486ad17c2 0x1bd44be8261123a) (w 0x231c10f8bcd0876 0x11c42989390ebe 0x25f45198898808f 0x18342e985d8843f))) (q (q (w 0x23c447988ad10d2 0xf6c2d08b2a8493 0x3f84406892284c3 0x15142a1884c855f) (w 0xc460318706856f 0x3a8c7538d8304ed 0x9de07585d50252 0xf21d4c6dd19f5)) (q (w 0x11562058a651cee 0x2a1a2a1ca650e99 0x28422ecc7271ffa 0x92447e46178baa) (w 0x23a443481e111d6 0x61447e85a111e6 0x190446b42498c06 0x18be317844e8e0f)))) (q (q (q (w 0x1c7c3688e5f1115 0x330c445472b857a 0x12e439587b10ea3 0xf542278ad105b6) (w 0x23ac47c81d9169e 0x222a25cc5050556 0x11ba395cb01088a 0x80429a847108be)) (q (w 0x1a6c205872b064e 0x1ac3b48d391376 0x2c2c47984b911d2 0x19042f5445f8a0a) (w 0x187c4d18db9022e 0x19f42ca89c3056e 0x34ac76587210676 0x11c41ed8ac1063a))) (q (q (w 0x239c5068bb11722 0x313c4458b7914fa 0xd445581ff0ed2 0x33dc434845f108a) (w 0x1ac4dd840b0dfe 0xc7628288ef11d2 0xaa41ee866116dd 0x23cc2d08b7d0e42)) (q (w 0x23a403586ff063a 0x14142ac886911f2 0x189c24e42a991de 0x222a18ecd470df2) (w 0x12e628283dd97ce 0x29e053851b0171 0x135c05cc6c10bd9 0x1c042cd857e8a37))))))) (q (q (q (q (q (w 0x146c51c81750a76 0x4b40388093014e 0x102c66187ad1c2e 0x222c41082db0606) (w 0x7040fe8453089e 0x12e447f875d0bfa 0xaa41ea8dcb11e6 0x23e4282845f108a)) (q (w 0x24e43488ef11d6 0x351c397858b0bd9 0x33446a40a791ae 0x151c2f780430aa2) (w 0x29c37b873f0082 0x150445588d70e5e 0x4b63ae8e168087 0x23fa0bac3dd11d1))) (q (q (w 0x23c42828175053a 0x1192154c5b90086 0x16e415481f90ed2 0x1da472480928553) (w 0x23fc0ba804311e2 0x23c42828529053a 0x23fa0bac2a90086 0x1c844f686fd1e9e)) (q (w 0x17a4445429d915a 0x24c2e5829d00d6 0xaa40ba859511ae 0x10c47880350a0a) (w 0x3db42a58a0e82eb 0x302404988e703f2 0x1ac477888b0bd2 0x10c47888ab0892)))) (q (q (q (w 0x23a214ec1750e7e 0x141437f829d16a2 0x2e2154c04311e2 0xaa447f81750a5e) (w 0x211470188208173 0x24c44581f303ee 0x23bc05c86190b96 0x5d439f804311e2)) (q (w 0x1d742fe829d11d2 0x10b2021c2a911fe 0x14ec3e685610252 0x1c82049c9ff18d6) (w 0x165c0498bc5078e 0x23bc24a89ff0bc2 0x39c447588f90892 0x1bfc55789bb1b52))) (q (q (w 0x141426485d51616 0x275205cc04311e6 0x2e4474800b0e0e 0x39c447588f90992) (w 0x23cc2ea8aaf1b52 0x2e628286ff0086 0x79c38389f913fd 0x36a473888eb11f2)) (q (w 0x141437f85d5155e 0x233445a834882eb 0x1a7418e88f683e7 0x23a406781f309e6) (w 0x1b5c29d812702ea 0x3a9c563856511ce 0x2c2c43480b9138e 0x175434d82ab155e))))) (q (q (w 0x23ac47c8e710dfe 0x10c47985050ab2 0x174c43585848173 0x23a40f3850511f2) (w 0x10c47980b900d6 0x56c026877a824f 0x130452a85650fa2 0xaac30684d90b2e)) (q (w 0x79c28288eb11f2 0x23cc05c806b11d2 0x23cc32681270086 0x1814445404d8086) (w 0x23ac47c8bf911fe 0x10c479810b14ae 0x211452c83351156 0x5cc8e7009a)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,1182075622925584638699248678375628351238979588),(3,1491011),(5,4685909894469454929945),(6,1013427576855248936),(7,123708011634760),(8,1176501089039917271056484411686916),(9,19949194611137382822494212),(11,12953509960),(13,119860593524869),(16,119860593524871),(18,119860593524883),(19,702641815212294172),(26,2072663),(30,17047003262),(32,1108009218089869462),(33,15100870696),(35,140202094542912),(37,66497340275413366634283060),(38,92364815532057),(46,13825794191),(47,8781690615065086386311),(50,140203236565127),(53,106114147401768),(55,100616588656670),(57,8523359615945275932725),(61,1135024766794563636),(62,869287647956467764),(63,32038674262801896899411984),(64,4095636594410358423596),(73,778590804504510143203671435431559478238015438962227920921),(74,14698127508),(78,138546787024920),(81,515044718533180521813973803150),(82,9445746397715199426717),(83,119861197209640),(84,51682885427219),(85,122060220588185),(86,16040190086),(88,292768064666312729),(90,571992890830741529),(91,1108003719927685270),(92,50780418838885443536584744),(96,633901773121827541579377868853),(103,106115154288692),(104,8523427206779433664659),(106,127008962699471),(108,2213847997219260760069),(109,548888),(110,968374535534575763),(112,869295344135118995),(114,37782510923150869070675997),(115,9335183031809378451618),(120,139102650605721),(121,8449572657244570042420),(123,84122639949876),(125,86321663205428),(126,14765236371),(127,10000425012),(128,8301998709598199390233),(129,6789185538379547353140),(131,84122639835188),(133,10268876852),(134,86321663090740),(136,14362001449),(137,10000310324),(138,5756068780064155664437),(140,14647012049144898576388),(142,69825297080375),(150,140202833731774),(151,14647106643980540108804),(153,8032148671856153204924616953561117),(156,571985728915503451014106456151),(165,833201118925619224),(170,8522967767039405907993),(175,6789090952890425581620),(184,15436529718),(185,529896674274061642701094961207),(187,436884902144081949),(188,9224371956933029240979),(189,77682818994189793674723381),(190,292766964819157017),(191,121508518396059),(192,74357424408490929508958342),(195,74355690162263947768733721),(196,1033125767164584837124),(197,8523409190180356620313),(199,218259904036963),(200,562980193548083225),(201,571992890495352854),(202,42373057336216956611718152084358668437),(203,1008912430745722932),(205,16980426945),(206,81922609283096),(207,562980193548083220),(212,69822587354720235020370070),(213,7564052382712339865754),(214,328791911534084101),(216,571992890360979485),(217,3210048755436209037334),(218,427876601297051668),(219,139102650605716),(220,213861857525859),(221,9408852908469007302810),(222,117660697682006),(233,436899746289016849),(235,238718270792998917),(239,123708212748441),(241,79169199546393),(242,436862909092601864),(258,139103255052384),(260,105011884302430),(261,15436791894),(262,9408979018055472087202),(263,824251650474549300),(264,77680605177702377904586888),(270,328798508603850769),(271,8265105185166896586777),(272,139103523487844),(273,311992928758686608703401328670),(276,10773348923201055662084),(277,95119098552372),(278,2555846072693502838372161886076950),(280,92919806599220),(281,125905424130100),(283,828757449729155124),(284,125905692565556),(285,127008962437172),(286,774711505958502453),(287,4686035980413466574877),(288,1026915284316102788),(289,1026915284114505781),(292,76170222706968679636336669),(293,680079281552244767),(296,10847144907794660253702),(304,563003283292266516),(306,819750800968704134),(307,1035923583082487942),(308,1035927981531652230),(310,463922444504342535),(311,1153061706366836926),(312,1182078347511094949242299233910569138758418471),(313,968358592548855860),(314,8117414157133615865989),(315,314466089639593440526574231573),(316,56826376431345253139759244),(317,262462633466165444101101944862),(320,85771571437601),(328,68009641311112967805321352),(329,9683585821446271112730386102020535652054009528326),(331,10201391128),(336,1806001728584532012),(341,51682885181459),(342,6235706646177697013812),(343,117659958190103),(344,1148544911525994658),(345,139103321989303),(346,102266259734690),(347,14161658060),(352,572025875709927444),(354,1148544912532709552),(356,9445800424966601416864),(358,1013411082101039257),(362,37782843009597785577349145),(366,1031449124137525401),(367,38388006918186353922916405),(371,77078282337941328869294242),(372,1148544913002586295),(376,7181353014),(379,328793011045695495),(386,1148544913673683120),(388,139103590686889),(389,2150158270771006118239077379776518),(391,15436283928),(392,9076694405056833142919),(393,102266460979345),(397,869296994543485073),(399,572010485164548127),(409,215423631761240198142985674756),(410,12282388532),(411,12550823988),(412,12013690932),(415,9076816011044274528403),(416,1139537164662710374),(417,127008962355252),(418,7895909093815544946774),(422,1148544913740587177),(424,626472017524212379006811807796),(425,631419242253896213419093295156),(426,1076490618170753244),(427,232759023551496071958751133700),(428,846777896962129972),(429,846777896961998900),(430,828760198978109492),(431,846774597487591476),(432,846777896022474804),(442,572025878662856735),(443,855785096552431766),(445,5172635964050239248110473440411712),(447,9076653869361651695668),(449,563009331411722291),(450,101717107875892),(451,101717107744820),(455,106115288604724),(456,106115288473652),(457,101716168220724),(459,864792845495894069),(460,53332421566486),(461,833265997897203765),(462,292764215905853465),(463,69825095983126),(465,2515281253486199497524266913726486),(466,1148541614467727495),(467,1139536614907412668),(468,1148548762098712766),(470,1040455773166428295),(471,1108003719121936531),(472,1130507421997170850),(474,76167935017945373946159135),(475,14094540948),(476,571992890495377430),(481,15089999660526313381934),(482,8264902537481343279200),(484,68725651234845),(491,125358352932996),(495,7932955736241568268438),(497,106115557187636),(498,1148541614735728785),(499,15302574166),(500,842263300809064500),(501,139100906020916),(502,1153045214430683343),(503,106115557072948),(504,106115556941876),(505,4612172442925298786324),(507,9408879910273146044591),(509,103915459944500),(510,7084121750183130693687),(511,139100905775156),(512,8523265057949247488175),(513,15033229408),(514,7748321630426986422324),(516,9298010295745312423989),(528,633899657833711630902858481830),(537,125909182554260),(538,139627533044989960),(539,1148524020670759074),(545,1139536065151516876),(546,391830211957825544),(547,139650796011693),(554,529896069774312397034102956129),(555,1040454123362238630),(558,4685972942113311342617),(560,5940536192209989009432),(562,1153045214430617760),(563,75566055071188231870718099),(566,77378373745327715944538272),(570,80273342496835),(571,9298167939327006572692),(572,292764215503224854),(574,127008022913159),(575,887298196832829572),(576,896305396087570564),(577,950348591616016516),(578,124804368744580),(581,981897979001733253),(583,125358017388676),(588,1405117106305249999676573964665131479547158553),(590,9076870067985174937806),(592,633883637795466583818462560413),(593,1031425481684066356),(595,117661570228358),(596,126457663250566),(597,876647),(598,864759856120029237),(599,77380034145971123476807814),(602,12913288357932668919838),(603,4685864843627626668057),(605,12130544221903226470881691335905116169),(607,8449491560009778503700),(608,15053020595190753755202),(610,923326993851793540),(612,69827377619015),(613,932334193106534532),(615,1148548761964495038),(616,986377388634980484),(617,53332421533776),(618,119860593524899),(620,53332622811168),(622,68727664648261),(623,119860593524766),(625,571983915489803958286568579094),(629,69827377635407),(630,127008962617540),(632,8117504253867792375948),(634,9408947487359112798260),(636,1013431426018943109),(642,92367298945064),(643,7637744768020833730696),(647,1153061707843395774),(648,122607224676495),(649,14647043593583743614985),(650,9408852908468268966041),(652,172883715272960446481429991568464832700482),(655,563003284903239712),(657,105564056264806),(659,436900846270685201),(668,68916889132195394822053940),(671,1751949738842415122),(673,633902378359595186575514108066),(687,32038821863774984626946052),(691,120960708714548),(692,292764215570333727),(694,21103644606216729521921505224414478364),(695,122060220711062),(698,9408879935012090527912),(700,68725852823612),(701,1801492083522560018),(702,633902376256387104909458383001),(705,7674768878700193783944),(707,1031445275578392782),(708,139102583783488),(709,1040457422635385037),(710,633894518238582123969668972596),(711,1108007568822427783),(713,562985691106394148),(716,127008023109798),(722,67294743390343628106073905321132367893),(723,609136321878868327336493088796),(725,125908846583941),(726,2576175535806227546357594954498079),(729,9335047910077265846336),(733,5192920850138506127530136230445213),(735,15436669071),(739,1108012517094187177),(748,626468994656157425334517776436),(752,50033617788953),(753,8522967770889374326806),(755,572025878663061566),(758,981897982156013608),(767,1144037465621504206),(768,103365100068916),(770,4685950429613471047711),(773,21104030006664844438919634463823945772),(779,572017632325853206),(781,7896075751194771505204),(782,8322375767),(786,7932928714643804070023),(788,15436906723),(790,563009333559205917),(791,122106193817080500771586080),(792,139103322169492),(793,328784215422476295),(794,184664628830322705),(798,139103590449315),(801,69823878811472223750733972),(807,92368775725188),(810,130857387475110),(812,15302025268),(821,1153061707440578720),(824,7181320242),(826,563017030409134125),(827,118479379190005248588890142),(828,571987392802897951),(829,68726725025851),(832,869283245211238428),(833,1639370194458083372),(834,45943830283361617287807000),(839,562985691240636436),(840,846777896961876020),(841,423386198628032519),(843,48854727042712330370368120658547875844),(844,9445868003702573760684),(846,572024229798355023),(847,314470321470415540720478142508),(848,262473816915472123455556984870),(849,1648378493358686254),(858,5756068781163868618805),(859,139103322087600),(860,702597278212522009),(862,8523224525002509590663),(863,436900846203641888),(865,9445881510652964102334),(868,83014805782536),(877,86321931657268),(887,9408708761390664523828),(898,105562780213273),(899,1376359),(900,9408708772936409096342),(906,8301863579623105798196),(908,571992890830938160),(914,64985740238497216365363254),(918,2398355985748178935849),(921,1153061708313092311),(923,562979093835128857),(924,9335061425821332537372),(925,13503588686185123004494),(935,572017630178107414),(936,6198668994457918308384),(937,963868736682508340),(940,1148544913740849359),(941,123709487816756),(949,68726724976693),(950,1751936540138848260),(951,571987391796207641),(952,1769950938648330244),(953,1787965337157812228),(954,3578916070821227339793),(955,1751958533056086060),(956,1823994134176776196),(958,8523364137141049639047),(959,178283314408939000453610389508),(960,125358688239702),(961,1148544913002610895),(962,9076626847212990808211),(963,4611978786491718869033),(965,3252501),(966,9408708761391134351412),(967,3318037),(968,1148553160346525911),(969,8301958157414907936913),(970,1906761920934667505250779770560516),(971,3252503),(972,3318049),(974,3219749),(975,3252517),(976,144296340689155804304038070802436505927701),(978,3252519),(979,7932987261437885997188),(980,1769972931565568044),(981,37782842869974101360107545),(982,1783483730447679532),(983,144295676237479092629783422816950273032236),(984,1819512527466643500),(985,1842030525603495980),(988,33539064520742),(990,15053034108739421585474),(991,7932946729590055813172),(992,999917328870596761),(993,17181941979),(996,105016045478050),(997,1153045214564720797),(999,139103322169540),(1000,17593863946245),(1001,12214657078),(1002,532372554352668432049389051944),(1003,869298092914188340),(1004,14942340130748496445506),(1005,14610298737421724516418),(1006,1787978535861379090),(1007,563017029805154349),(1008,77078282130749906077515828),(1009,262470492148165809933201719312),(1010,8449622215535994978376),(1011,123709890871459),(1012,3318111),(1013,1148544913942167758),(1014,67103316016394208050987140),(1015,684616968187600920),(1016,80273342496875),(1017,1148556458747240655),(1019,756685010740740136),(1020,1026900988382969956),(1021,80273342496840),(1022,864771401797632064),(1026,8523702366),(1028,10200883224),(1029,1134987379439861884),(1032,1143994578694602878),(1033,963850593599782998),(1034,819735405523927094),(1035,1035908187637710950),(1039,657604719426961424),(1041,139103322226893),(1044,139103322169532),(1045,563003285104205849),(1047,529896673425479859324456714313),(1051,9076653868810956357684),(1056,125906430500916),(1059,9408852908469007163545),(1063,684627416702812184),(1074,11275534360),(1075,37782510936674313209126941),(1077,436896997912944672),(1080,8522967772538641825847),(1081,1008886589873487968),(1088,139103322169477),(1091,127008492937414),(1094,869298643609600052),(1098,80273342496798),(1105,4685791280266009529418188837019673),(1108,1148544912331382946),(1110,9298023796647515365416),(1111,927853683961659527),(1113,1010196854899879905402200621122),(1114,1182071540700742911100902374766373612128714758),(1116,77078356160925530475216948),(1117,1148555359436914881),(1118,32989308690452),(1120,15436906664),(1121,10537312308),(1122,9334737104521325355032),(1124,563003286044237856),(1127,1867939),(1128,1035927981531652233),(1131,1884328),(1132,69521167673649410990088244),(1133,454892702778163205),(1134,4686035998006323879967),(1136,9408852909568585629841),(1137,1153061706769506511),(1138,631419243840500862888850063522),(1142,1134992872366907445),(1146,963853893275656326),(1149,55617340012335922936791142),(1152,139101174472756),(1153,9408852910117939150934),(1154,1148544912532709545),(1155,9335160513814328991922),(1157,127005874356265),(1158,17614339910880350967769306588158156806),(1159,119988322846223092274110468),(1160,144296838723706290810476723457673614516228),(1161,74356022284786945529905204),(1162,454899300049461268),(1163,4611978782643293782047),(1164,8523377660035162775616),(1167,1867817),(1174,269902968640626434001976442908),(1178,2150098844208105591415719610859524),(1185,9408663729242681434164),(1189,563017027187785773),(1191,1144000075715584033),(1193,7268841412844082880644),(1194,15839568035),(1195,391848905400533023),(1197,1008885487811174433),(1198,549493036447866899),(1199,572024230267854903),(1200,8486204919017993150497),(1201,1335399),(1203,138548733771828),(1205,1153052361860325581),(1211,563017029201076269),(1218,9408708772937214402710),(1224,1062975421309206734),(1229,12886237208),(1237,423386198091161631),(1239,9408663727593414115380),(1241,1035946124077375622),(1242,292766964819157021),(1243,572017632124198943),(1244,6936804526965497307188),(1245,69827377741886),(1246,1112490274037334068),(1247,6383316631413488566420),(1248,13503588675189469765710),(1249,9445746396615620960409),(1250,2535563661880814667870792604524569),(1251,436896997308620825),(1252,869298094122147892),(1253,292763115857354777),(1254,572025878662799391),(1255,391843405828882440),(1256,475423987114025727992062418997),(1257,130857387319462),(1259,1148541615004549255),(1260,66498963579883003948712076),(1261,562985691106353184),(1262,572008833413799961),(1263,51682885394454),(1264,6494015113553259995281),(1265,15100780691),(1266,34088551882774),(1267,391847256133115935),(1268,12214255657),(1269,1148539965200285846),(1270,69827377725500),(1271,5839020087),(1272,1182057924753260983506807394971399410128404484),(1273,869289847180820532),(1274,819724955532386358),(1275,123709756219444),(1277,126457864577158),(1278,9408965501757622247476),(1279,274854729019115366590001463342),(1281,571987392802971689),(1282,1148557007965921332),(1283,436884902009765913),(1284,106113812078644),(1285,139103590695108),(1287,833201119059836952),(1289,846777897297674292),(1290,15369609379),(1291,968380035038994585),(1292,15435636766),(1293,139653010940109),(1294,89618586804285),(1295,126459139850336),(1296,869283249036443676),(1297,6936777505367733248052),(1298,84122639171612),(1299,1112492474402766900),(1300,172884214057994753364200401150315172708396),(1301,16980295752),(1302,30240126828564),(1303,69826370822199),(1304,572010484358963225),(1305,572010482681241625),(1306,14352044306644888641580),(1307,851275997957562420),(1308,262470492037476332793191841836),(1309,1153045214363574432),(1310,103366442246196),(1311,896305396288897076),(1312,14362673238),(1313,631407152995700067127346233396),(1314,633902377916774230923454840976),(1315,9445872513898734166068),(1316,7563957791726800871560),(1317,53332152967199),(1318,115461875507252),(1319,118210654576692),(1320,64986884076253470977630248),(1321,9371914347487110922366),(1323,828760199582089268),(1324,833250047327371304),(1325,860288146155643045),(1326,17614339905927684190041041413173665798),(1327,110016861820443816769265708),(1328,292763115857379348),(1329,4611978786491584471057),(1330,1148522920622260386),(1331,12885745728),(1333,869295894495002760),(1334,1040449725516685447),(1335,1148557009174118615),(1336,9445872514449094074537),(1337,1013396238090027144),(1338,69825498669118),(1339,609136323133165828765366542398),(1340,4516073786916184632641059841157147779404234784),(1341,17047535742),(1342,69825297080351),(1343,1144019321397624999),(1344,623979815286658157105034461236),(1345,1144045712428294318),(1346,9445746390018014355616),(1347,1139514621251829812),(1348,77075810226505035684167732),(1349,9076626847213594787892),(1350,77077544396099340535857192),(1351,101166412357684),(1352,968358042658701342),(1353,689133764974657566),(1354,7932928714642998607924),(1355,67625804152854),(1356,633883637795502606018277417012),(1357,869295894495019144),(1358,77380587377133459179020441),(1359,563017030140600349),(1360,563017030140657693),(1361,122060220211335),(1362,15436611648),(1363,135254830145686),(1364,571992890495352870),(1365,6789122481387425824901),(1366,55314850262481736611979316),(1367,563017030140936269),(1368,314470321470447071964445335577),(1369,1022420481855488052),(1370,83569393803297),(1371,30830818381368988665061396),(1372,571992890025443359),(1373,123709823656081),(1374,1022418281489924148),(1375,1148524020133584948),(1376,1135011021691519029),(1377,32989040255012),(1378,990910128676118580),(1379,572010484829143110),(1380,824242854582845526),(1381,571992890495336480),(1382,9335160511064274591891),(1383,34088551882790),(1385,9224412492627606724791),(1386,9076816018191838306487),(1387,89618654216292),(1388,571992890495377446),(1389,869298094457782324),(1390,9445602264932790042685),(1391,8486074287137854234649),(1392,140753461969069),(1393,58035376073968822730784820),(1394,1148555905367113890),(1395,9076816018191838306482),(1396,846777896962039860),(1397,6789122479187865673780),(1398,6789203555527171481652),(1400,1040457420957360180),(1401,4624854908890749959165362425724980),(1402,9224480046622017282195),(1403,8449455555407921709108),(1404,7268863942936511954996),(1405,81922609406004),(1406,71333560125763489279221905),(1407,14499438108649850052614),(1409,3210012722241076428825),(1410,563009333223759925),(1411,125357211066432),(1412,69825297104947),(1413,563003286043729945),(1414,8523220012053610373207),(1415,1139534415212519476),(1416,81915763957782),(1417,4612122903329531928601),(1418,436884902009708561),(1419,172883715272948064964789656042571206852640),(1420,140204712845519),(1421,30240126844950),(1422,14093623317),(1423,328791911802544145),(1424,125909249327237),(1425,391851654649405462),(1426,247727118711201797),(1427,1108003719927218271),(1428,563003283292266521),(1429,563000534983155732),(1430,7674624745370176069774),(1431,9408708776786176442543),(1432,120960373522453),(1433,6789163018731606024244),(1434,1126035161940942995),(1435,8523260544995784310824),(1436,7674552683927042113669),(1437,6789122479188067024919),(1438,292764215905927199),(1439,828760198978150452),(1440,7932928701997742448692),(1441,53199193175658590463164552),(1442,125909249663172),(1443,9076622339214444511284),(1444,761199606759465012),(1445,562985691240636452),(1446,14430011540),(1449,140753461944496),(1450,1031424930250530868),(1451,117658684162199),(1452,631417429234187241342173872180),(1453,17114833101),(1454,117657945956485),(1455,1040455223410835663),(1456,118210789040275),(1457,135254360244374),(1459,8301904129062719357064),(1460,869298643609600157),(1461,563003286043746333),(1462,609126650177158998776142250116),(1464,100616656429108),(1465,423386197419933718),(1466,828754151395762311),(1467,855785096552194183),(1468,572025877991710751),(1469,391843406298685448),(1470,572010485164662857),(1471,5608481308422950846488),(1472,9408839382824301903924),(1473,1153045214095073440),(1474,4990042272347147856988088550359193),(1475,125357210992681),(1476,139652338819167),(1477,16948995716527066676862577939511820292),(1478,115458989695109),(1479,1040432130579152948),(1481,8523251547150365376687),(1482,436896996973273119),(1483,633883637721715641268445642897),(1484,1153060608667295932),(1485,9408708773487305965734),(1486,423386198426509337),(1487,15435628585),(1488,1884201),(1489,125355601207437),(1490,8523220017003157962804),(1491,436899747228540953),(1493,1031427681043161140),(1494,77380661366797577248817318),(1495,77380661164101506740518964),(1496,8301904128513567621172),(1497,55617007907890002828402740),(1498,77380661420849018577494191),(1499,15503483006),(1500,85768417058849),(1501,139100570230836),(1502,828752501322186803),(1503,7121289979352054923316),(1504,125909249400884),(1505,17614096554156082120614521895129235460),(1507,563003285573984285),(1508,609124836751513567388557918260),(1509,950360687451996212),(1511,1040449725516660871),(1512,138553901154377),(1513,828746453270700084),(1514,968375087236694163),(1515,100616321048628),(1516,1040455773166649551),(1517,1139531664957227170),(1519,120960373202996),(1520,9445881518900173586611),(1522,69827377872958),(1523,572025877991792671),(1524,9297978754048064987190),(1525,9408947485158948569250),(1526,1134992872836702269),(1527,9297861653862831333392),(1528,1135007169977704471),(1529,125354258882692),(1530,572025877991768095),(1531,391848905400434719),(1532,77075810226508334890238102),(1533,2150183025642303247206571399487492),(1535,140752589529248),(1536,1153061708178972848),(1538,391848905400557599),(1539,105007051874326),(1540,69824827285535),(1541,17047519358),(1542,1867806),(1543,15302311990),(1545,1153045214564942031),(1546,125359358738505),(1547,1071986468787331217),(1548,15302656096),(1549,100060390498367),(1551,16913301628),(1552,6752265019837868179496),(1553,562985691240456221),(1555,9408879935012828684450),(1556,391851654649405465),(1557,572017631654305817),(1558,1148544913941913769),(1559,1153060608666992797),(1560,17614238573113873849913672600012554271),(1562,292768063861022749),(1566,14647012062339038109700),(1567,572010485164269593),(1568,436899747496984607),(1569,47832917008403),(1570,34088551653395),(1571,572010485097168925),(1572,118780872779649556926545964),(1573,16913318012),(1575,123708817023136),(1576,1040457421293019302),(1577,1040432680737775752),(1579,6936696433976968110220),(1580,572017632325591071),(1582,562979092895604761),(1583,67706598095883976588689504),(1585,69822679752751),(1586,121508518387858),(1587,477902285929783029324777259165),(1588,5608202047313104248856),(1590,869283249304879120),(1592,16912310332),(1593,2089123),(1594,1031445275376517253),(1595,14765670421),(1596,126458870366281),(1598,8389484636),(1599,8523251547150365376678),(1600,68725651243067),(1601,69827176046639),(1603,1148557009039663292),(1605,17613609744134922034277388468646780950),(1607,9408979023552426246306),(1608,436892599463444511),(1610,9298127387684947132540),(1611,30239858483222),(1613,68725651284027),(1614,9298127371192272715900),(1615,864760953282494519),(1616,472950223541155074972583215240),(1617,122106193731488467680346156),(1618,7895909108658213396501),(1620,140203236311206),(1621,2576128491667288936085707345477676),(1623,69825297129531),(1624,77078245480472634096861318),(1625,141295700901952),(1626,14352044306644888551455),(1627,140200686117036),(1629,572024229395554336),(1630,572025876515348512),(1631,9408852909568585605265),(1632,108312969494662),(1633,562985691508899871),(1634,74357461157846294518423702),(1635,124809335308436),(1636,1148555359436914878),(1639,1153060608197492942),(1640,314467601055266502029913276420),(1641,572024229395554366),(1642,391848903789715464),(1643,20771337609746077662833545067477958688),(1644,247725469846462489),(1647,88859811125191751070040070),(1648,21103644601263457654040081686669410348),(1650,269902968788186869195566759980),(1651,15089733919008555704326),(1652,563017027993190445),(1653,140203236565158),(1654,572025878461538351),(1655,571992890025566240),(1656,127008761110703),(1657,139103321989273),(1660,139103053660256),(1663,76473265944715673285705885),(1664,292764215905869846),(1665,126456051605558),(1666,17614177713508382658974751463701684228),(1667,869295344739205284),(1668,563003284902903825),(1669,125358419640452),(1670,140203236532443),(1671,138553901154345),(1672,1107986675685154966),(1674,74357129229057802105979026),(1675,572010485164277791),(1676,130300651741244),(1677,1026940575633998021),(1678,1026940575902449812),(1679,122408425186410819356295234),(1680,631423775873361286408464285858),(1681,121502545199136),(1682,140200551833772),(1683,9297731038475702411289),(1684,563003286043754525),(1685,106115355779234),(1687,126454306775068),(1690,15436316700),(1692,69827377872990),(1694,66498484090639526938181777),(1697,572025875844210733),(1699,1867944),(1700,436891499951816733),(1701,15302402225),(1703,130307430326404),(1704,423386197420032007),(1705,463906499438460975),(1706,9335088447419096809500),(1707,79171347292193),(1708,126455112728600),(1709,122601385639958),(1710,252559716987521837668862312452),(1711,8265109703064537825376),(1712,123709890871368),(1713,125354795147292),(1714,15302098972),(1716,15302393920),(1717,563017030878896181),(1718,68009825913684786888851607),(1719,119859250946199),(1720,436900845800595473),(1721,1112515566226948150),(1722,139103657705574),(1724,7932955736241568268423),(1725,828750302635163781),(1726,562985691106377760),(1727,1139548160517742812),(1730,1153060609606852828),(1731,16912449577),(1733,1148544911525945506),(1734,1153047412648550576),(1736,571987392601514009),(1737,572025878662602781),(1740,572010483352567839),(1742,9076834030390988685446),(1744,8781690611767021191318),(1746,828750302635262087),(1748,572025878663061551),(1750,436896997979987999),(1751,129757876101284),(1752,129757876101316),(1756,609136019573626447386241253544),(1759,633883637721724649017456173201),(1760,756674562896945192),(1761,1008926177124515936),(1762,262474421489161483201370275844),(1764,4686035998007800373303),(1765,563003286044024861),(1766,391858252256043033),(1767,118210654445701),(1769,4685909879624235933725),(1770,238707824627228694),(1771,572025878461554743),(1773,572025878662783005),(1775,436900845800644625),(1780,436884899660742676),(1781,77076142303916159324823576),(1782,563000534513369133),(1783,1153061707239112879),(1787,15302066200),(1790,9371513490830619238453),(1791,122060220588179),(1794,571987392802840601),(1802,572004986935435337),(1805,1153061709118496990),(1806,292768063793995808),(1807,1139548160517439645),(1809,572004985794191385),(1811,572025878327336989),(1813,8301827550826086908040),(1819,119687567288493311217205314),(1820,135254830145734),(1822,1108007568553951367),(1823,139103724937380),(1824,436884901674221599),(1826,139103590695076),(1827,1108003719927357575),(1830,756658066396815385),(1831,32989040254996),(1835,77078245444448234050519202),(1836,391847256133115929),(1837,81917173448740),(1838,139102315061401),(1840,1026890540740436023),(1841,572004986935042073),(1846,77379554359468630516039833),(1847,391843405828792327),(1848,572025879535558743),(1850,9076798001593970114583),(1852,8781690634858510205062),(1853,77078319199902630703136940),(1856,117661570228361),(1860,15235514516),(1863,74356870835014338048475289),(1864,572010485164728352),(1865,828750302635253896),(1868,139625333820366856),(1869,8301904129062719258757),(1870,262474118076930293647676858374),(1873,423386197419933721),(1874,68723436593188),(1875,4685909891719534927897),(1876,69827377856604),(1877,8264713354956952313881),(1878,436884902143983641),(1879,3210048751038498021398),(1883,968375085223272584),(1884,140203236565190),(1885,14905541226988472623148),(1886,4685909891719199383577),(1891,126457663250599),(1893,69827377856572),(1897,572010485164728400),(1898,828750302903738518),(1899,6789122479188201316487),(1901,15033172009),(1902,144296838723706290810587421937615168020501),(1909,869295893689606294),(1910,77075773310498890396647488),(1911,9334903781686459678748),(1913,1148522920622260288),(1914,14610298723676822274079),(1918,1107989974287311011),(1925,869283245211238424),(1928,14905446628856175190060),(1929,981897982156128310),(1930,1135026966690889852),(1936,125909249401001),(1940,16616688747296235092697038377055305734),(1943,563000534983155748),(1947,725163654659670032),(1948,139103053660188),(1950,5608458752490387791896),(1953,391842306719981593),(1960,454899300049502253),(1963,869299743725289634),(1967,10847144930335655264275),(1969,9076820505846466666662),(1974,8301904129064732737693),(1975,141302344679488),(1976,572024227247915055),(1980,572010485164269597),(1987,1108012517094187174),(1988,391843406298685460),(1998,572024227046481959),(2002,9408915964910768808070),(2004,32947139744644019507281964),(2005,131406002446473),(2007,391848903789715476),(2008,824242854582845512),(2012,125908712800453),(2017,125359358738473),(2018,125359359328352),(2023,125355601100824),(2026,90713400713236),(2031,119860593524808),(2032,100061396803607),(2038,12885426217),(2043,8264843959344669401113),(2052,2150098845719558045365482201071620),(2057,1148544913941913775),(2061,9445872497402972487837),(2068,702645111263600673),(2071,15301156894),(2077,1022421581367271574),(2079,139653413634174),(2089,1884261),(2090,1884388),(2094,1153060608063275196),(2095,3579091728801565245449),(2096,314473645979557527896218501152),(2102,8302034753246746378385),(2107,9408979015305954599074),(2116,69825498636355)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2728273 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e46108b551181 0x9244348aed1726 0x295c22a80350892 0x2f5c52c810b066a) (w 0x23cc026884511ce 0x22ac2ac85050086 0x1bfc55088688173 0x2e4474806b019e)) (q (w 0x296419a8ae9077a 0x10c479850511ce 0x222a05cc04d108a 0x23a40358127939a) (w 0x2e402188f30a0a 0x7ce292852682eb 0x2e40ba8b951115 0xc1a05cc04311e6))) (q (q (w 0x1ed40baca390a3a 0x23246618cb505b6 0x276c6be844f09b2 0xf3c0ea81f79b5a) (w 0x97c633429d8bae 0x198447b8139064e 0x239c507840b1042 0x23bc4e68bf51bbe)) (q (w 0xa74474806b03e2 0x23e4434888b0bae 0x23cc28288eb1156 0x2e402688450086) (w 0x9246ed806a809b 0x141401a80b9009a 0x13602188f30ab2 0x172c33f81750c1d)))) (q (q (q (w 0x1e7c3da80ab0452 0x106477a8cb511ce 0x23e40bb8453136a 0x168402688f111d6) (w 0x3b402188f303c2 0xf3c1308f2f1bda 0x23cc59488450b42 0x1b4c380888b0086)) (q (w 0x168458283c90e42 0x23a41e7804311e6 0xedc2f640b980d6 0x239c3e085fb0bf2) (w 0x222c0ea844f082a 0x150402188f3020a 0x872076c04d11e2 0x88c5928307187a))) (q (q (w 0x35ac39087bd1922 0x1ecc0f38cd7079e 0xb6c3bb87b50f5a 0x23dc32e82288273) (w 0x164c1a48cc901d6 0x1e7c09c86d30dfa 0x23e466b87ad0b96 0xb6c20588ff11d6)) (q (w 0x276c58983cf08a6 0x1ac47488f303ce 0x5d63a888e88273 0x79c0ba813911dd) (w 0x2e443480ed108a 0x23fc03588e9079e 0x2c5a05cc04311e6 0x16742cb82bd197a))))) (q (q (q (q (w 0x35ac0f38f7108a6 0x3b637f83cf13da 0x28a209cc42b1115 0x23bc3d981390cca) (w 0x1bfc65d859d0982 0x5d647c859711d6 0x144c0ad81191115 0x5d416080eb01c6)) (q (w 0x1c842ce85970fb6 0x23e447588ef1d96 0x10c47986ff1976 0x37044dd41198172) (w 0x23ac47c8a390272 0x10c47986ff1976 0x173c464413987b2 0x5d428f813882eb))) (q (q (w 0x23cc05c88ef0232 0x33b453a41198086 0x200c67287771a3e 0x1c6c3418b7d0ffe) (w 0x23cc72681188273 0x177453e41198086 0x23cc05c888b02ef 0x29a08cc1190086)) (q (w 0x211408285510b62 0x13447885410232 0x23cc05c8ddb10d2 0x5142d340b98086) (w 0x150437d88d9070e 0x1bcc09388fe8233 0x9262468d46824f 0x293c0a1813f0fee)))) (q (q (q (w 0x2da130c04d11e2 0x4644738261024e 0x23cc0c280950bda 0x150408583b70086) (w 0x46605c804d11e2 0x27ac473824b1115 0x160436988ff0156 0x22b423b872113da)) (q (w 0x159c38b88e90232 0x23cc05c84050216 0x13447885410086 0xa0429286128233) (w 0x23bc52887d51042 0x42c20281190722 0x23c42a0804311e6 0x4e208cc0b9009a))) (q (q (w 0x3aa439082c30cca 0x16840ed83c91a92 0x1ac37f88eb11f2 0x239c519888a824f) (w 0x49c434806b019e 0x23cc08c884511de 0x235a035c0b90086 0x49e00a848f0476)) (q (w 0x18a41fd8a651991 0x13446608c7515c6 0x17e423389fd024e 0x22ac26684c70e22) (w 0x23c456288c30a82 0x29c4784127809a 0x2e409380a7809a 0x181447f87ab11ce)))))) (q (q (q (q (q (w 0x211403588e91116 0x23ac02188f30232 0x16c405340b991f2 0x13dc6e540b98172) (w 0x1c84380861310ce 0x21a445681278b42 0x1ac47481e70172 0x23cc4758119108a)) (q (w 0xd42021c7170086 0x1c343e1873102f6 0x1bdc71f86270b5e 0x351c46b80a70d0e) (w 0x134478804311fa 0x1362dc8bde8087 0x1ae04b810d035d 0x2792053c2b91585))) (q (q (w 0x55a027cacf009e 0xd8c15780b98382 0x1d9c2db84650be6 0x4e635a856e8233) (w 0x1d9c2db81191825 0xd4652411981be 0x15442a082af0172 0xd8c23281f90232)) (q (w 0x2e63b385b71386 0x18642a885010271 0x17cc44085410f96 0x270c05c803510a6) (w 0x10a05cc7670b6e 0x352c35b4119872a 0x1f0c3f28fdf0273 0x1d9c01a896d0a82)))) (q (q (q (w 0xc24110417b8172 0x30409c8d1a835f 0x6bc67987cf0f86 0x1d9c33486650086) (w 0x214a05cc17b0172 0xe9c22140c18202 0x1b944808b990d1a 0x1d9c05c85b7148e)) (q (w 0x4060278e9c8173 0x27943d184131891 0xcac00480c919be 0x32633282208013) (w 0x3ca209cc6690085 0x5ee1b180070656 0x2b3a0d7c41f13cd 0x213a125c4271f3a))) (q (q (w 0x986312814716e2 0xcd437a8a4306f1 0xaa66508378853b 0x212c157cbe7107d) (w 0xaf601a886110be 0x3f3c1c28261171d 0x214c19a830f0476 0x210c5ed4261857a)) (q (w 0x21542ee81c91a46 0x17145ed43038566 0x218421c8303107a 0xc0e421883f0876) (w 0xc7642b8665001d 0x20fc18e837510a9 0x2184181885f0816 0x3c8443243038876))))) (q (q (q (q (w 0x3d5c181830f0c4e 0xb7c13043039086 0x212c20580db052e 0x1c82130c7350606) (w 0x2eac0214297963a 0x37dc6168864863b 0x9861308861061e 0xc9e66b8c911861)) (q (w 0x1db21bac41705bd 0x328a092c11b024a 0x29aa1d3c4271a86 0x3e9432b4395872a) (w 0x30f409943dd8ca6 0x5740ab8d4900ea 0x36145388cce80eb 0x2e415989228267))) (q (q (w 0x326064896c883f 0x16dc06481331481 0xc2452040c98ec6 0x4cc332897e8267) (w 0xf0c6418cee8613 0x5d43ec84c10c5e 0xf0e37f81e91a12 0xe44079861b0f01)) (q (w 0x2e345b38c18884f 0x150408583911a16 0x5fc139442d884e 0x2be423f83f107c6) (w 0xe4452785671412 0x24042e4417f8216 0x2a8c5b18581144e 0x5ac77581ff00b2)))) (q (q (q (w 0x42c1c881431b4a 0x11562b38a4f09d2 0x11540bf848d0859 0x10a216c427149e) (w 0x2bc43fc428f851e 0x19a433288170086 0xfc41b0445f8cc2 0x28142778c8688cf)) (q (w 0x1bac1ad44779202 0x8ce11980428973 0x234a263c6ed06b5 0xce41ae44cd92c6) (w 0x5fa277c0f709b3 0x109c52784550492 0x92622f87fa82ff 0x10b4301819702fd))) (q (q (w 0xeee19b83ba82ff 0x15ca213c1fb1dad 0x50c0b58059098e 0x1156373835a885b) (w 0x10dc15a8bb508d5 0x21ec5e3889c898f 0x10c333898b09ef 0x1d7c26382390456)) (q (w 0x1e340f88455066e 0x259c0bf8b591392 0x84c1c88a271172 0x302449244c7977e) (w 0x101430645059136 0x15642828b890dda 0xcd40bf87d70382 0x10165df84c7007a))))))) (q (q (q (q (q (q (w 0x5fc202803512cd 0x2652202c39115d2 0x2722263c17f0a0a 0x7fc3b4846d066e) (w 0x10161c88bbf080a 0xedc7dc852b0145 0x27dc59f82410aa6 0xc6c54c82f30e2a)) (q (w 0x1d4c01180d7111a 0xfc40bf8559029e 0x369420283e307de 0x28e0ff839102d2) (w 0x2d9c5e98da50121 0x1da405181ff0722 0x1564547814e8123 0xe440bf8da502d2))) (q (q (w 0x2912048c09103fe 0x10dc37786ad16a6 0x24420283ef111a 0x258c5db88d28147) (w 0x53c69580a2829f 0x28e39a840507c6 0x226c43c81c51061 0x253c694414f8502)) (q (w 0x102c5c489bb110a 0xe445048a99098e 0x259c1f8817f0ab2 0x28c04884051202) (w 0x26ec4bd41c583f6 0x10c334896f1712 0x102c17a86990b1a 0x28244468d2b08e2)))) (q (q (q (w 0x2441f183ef0722 0x259c0bf85590146 0x21b2120c4051202 0x3a442d08a211812) (w 0x5fc480896707e2 0xbcc694888485e7 0xfc40bf85591712 0x904263890112ce)) (q (w 0x2440e2814f0146 0x131a051c40507e2 0x26520a7c0910e6a 0x244051814f0ebe) (w 0x28e3af80a28123 0x27b460485a110c5 0x21b46c9888e829f 0x2f1c453414f829e))) (q (q (w 0x244051814f110a 0x259c1f883bd02fe 0x235a048c4051202 0x28244468401032e) (w 0x24419a8391080a 0x7fc5048bb08147 0x10a048c0a30122 0xcd435e4085810a)) (q (w 0x24608580908147 0x5c20a7c2971c9d 0x50c3798e470e12 0x1b2a0bfc4cd0e4a) (w 0x10e422d8a830d16 0x5c410883771eae 0x153c247816d099a 0x2dc50d85ff0a6e))))) (q (q (q (q (w 0x5fc71e8e4716c6 0x50c0b681ff084e 0x5fe75b84cd0e4a 0x5fe0bf86fb02e1) (w 0x65e40a8a170e49 0x3adc0cb8a6d02fd 0x65e145804282ff 0xe520e2ca9b0085)) (q (w 0x37c04888d71faa 0x5fc536814302d6 0x362c28086cc82ff 0x1d7c75c86a50fd6) (w 0x3545a98dc28423 0x1d6437188ba8483 0x139c6e1828b8bf6 0x232c6c58c01120a))) (q (q (w 0xa5e352875f0e66 0xa5c39982411f89 0x232c6c5875f0d4a 0x19c0e08b7a8483) (w 0x2444f98baf10aa 0x10ec4928cb71196 0x102c333804313ca 0x24944be889b026a)) (q (w 0xa5e3af82410876 0xa5c4c58c270ae9 0xa5e465843d0876 0x2d4c162826f1b85) (w 0x1d3438888cb1b16 0x1d7c35286f1052e 0xa5e09a8b7284df 0xbce12284911951)))) (q (q (q (w 0x25f217acea30aca 0x664139431b9356 0x15ac26284b902d2 0x32a45a48653094a) (w 0xdb41c986db048a 0x66637886a513ca 0x113c1e281c11681 0x12e408183bd18a6)) (q (w 0x5aa139c6db0726 0x171c3298bb304fa 0x232c1c986db04e6 0x89c16c8d5c84e7) (w 0x2d2c567817b089a 0x4ac0988273079e 0x215443c8199022e 0x232c4c787ab1846))) (q (q (w 0x1bc4352864112a2 0x17ec6e1841504d6 0x172c44d831b0bf2 0x1b120bdc26f1276) (w 0x1d5c346820d09ca 0x17ec6e1817b1326 0x172c44d831b0bf2 0x9bc49d86a51196)) (q (w 0x91417d89e082f7 0x2b3c226821b1062 0xcac1e7859314c6 0x25443d58855082a) (w 0x15046854199931e 0xe4c1de8af71372 0x357c0b2420d8db6 0x744418808d055a)))))) (q (q (q (q (q (w 0x1b6c106844f0382 0x215443c81990726 0x263c20a87ab1846 0x29bc4c9889b12a2) (w 0x5ec137893b0d4a 0x9147574199924a 0x4a432886530922 0x30a4179836c841b)) (q (w 0x4a410683a90816 0x21e2113c6f10d4a 0xef41e783d51446 0x9c456742738dd6) (w 0x2c8c09a889a84e3 0x9f62058ca90922 0x95c081810b1501 0x1134138839304fa))) (q (q (w 0x189c205898b04e6 0x25444c786eb0752 0x215413586a50c82 0x24ec0bd8993044e) (w 0x2fdc44d410384de 0x40c329817b848a 0x1a940cc897d040a 0x9bc49d89250de2)) (q (w 0x40c6168c188207 0x40c3138fc48207 0x1d7c21b846e8207 0x257c27f80808333) (w 0x24d2139c6d31612 0x12422789cb05b6 0xf340ae815708a6 0xbc0c4404981d2)))) (q (q (q (w 0x9f64f2804f0313 0xdc54382530551 0xe1419a820f0d22 0x94c51b40378462) (w 0xe1419a8efd06f2 0x25c04380bc8553 0x50409e82ef112a 0x2a241548b8506f2)) (q (w 0xcd41fd8a371a4a 0xcd457483870dea 0x266c431881d070e 0x7840ea81e9156a) (w 0x22ba05ec4490382 0x7a614880c50a56 0xa8c17585911cad 0x12c0d389d913ae))) (q (q (w 0x16e400e80bb0a62 0x275c65f401d9186 0x7a400e80bf0136 0x16c02a85b91186) (w 0x26462b8278803b 0x213a02dc2a707f6 0x34c1dd40bb93c6 0x26e422a82b5109e)) (q (w 0xdfc154825300b6 0x1bd45bf8a43053a 0x2ab205fc385107a 0xde453283170456) (w 0xe1405f82590106 0x71c0e8881911ae 0x1bd40e08335107e 0x2cfa041c4491336))))) (q (q (q (q (w 0x2fe1c383350456 0x132c192805d1c55 0x4f45b8808d10e6 0x2fc5328a8906f2) (w 0x11244cd86f5066a 0x20c4a18387017a 0x207c0e8889480bb 0x1bd41c38912817f)) (q (w 0x2fc09e80f7034f 0x1744a1844916e2 0x2dd4133405d8106 0x1bd405fcb47135e) (w 0x2bac44a41e9870e 0x20740f48141027a 0xe1c0e081dd038e 0x2272133c05d0106))) (q (q (w 0x4f444a8b550cbe 0x10c44f81e90282 0x9c4a981de83d3 0x57e0af813d0282) (w 0x9e61c38a2502de 0x70413384491336 0x2d0c6dc42918106 0x21c5328b8506f2)) (q (w 0x21cc36d809700b6 0x4f414888791062 0x266c37a83350282 0x7a40e883870892) (w 0x2f4041805d04ce 0xe1c02e80bf0382 0x17637a81c10106 0x20e02e81d90d71)))) (q (q (q (w 0x12a05ec707113d 0x17c42fb84df0b7a 0x299404c84410382 0x12e0f181cd1112) (w 0x26602e81cd0179 0x96411b80fb1129 0x34441be8a891486 0x20c04c8385106e)) (q (w 0x1740e686f5066a 0x137c2fb906c8107 0x34c06b87930376 0x745ae889511ea) (w 0x78c3ad85b91112 0x79c0e680831136 0x218c0e0805d02a2 0x7602e81cd03b2))) (q (q (w 0x11546b782a70a85 0x2ecc51b8ba3034a 0xe1c29186db07ee 0x8ec32086f5066a) (w 0x27c29784f080bb 0x35bc4eb81ab0b7a 0x299421f874b07f6 0x18c32d8bad0dc6)) (q (w 0x1745ab814d00c2 0x11243528d0d0eba 0x17600e86f50382 0x8645b68b33041d) (w 0x1bd419a834d1952 0x7402e825b070a 0x28dc4df836080bb 0x20e1b7844114ca)))))))) (q (q (q (q (q (q (q (w 0x28dc62b8ba306c1 0xd4c11d833507ee 0x194a04cc023019a 0x3cf441f409f8752) (w 0x17dc01287930e0a 0x28dc359809f0be2 0x20c04c837115e6 0x33409e80d306a6)) (q (w 0x112419a805d0046 0x7411d86f50382 0x7640e3883e80bb 0x20c35c883c8107) (w 0x7040e382788133 0x207204fc05d0132 0x218c44a81dd15d6 0x27a05ec0990382))) (q (q (w 0x1af409e80bd0a46 0xcd402e8099070e 0x17600e86410892 0x319435887130ea9) (w 0x25c03581a509f2 0x28dc35984ce80d7 0x2064130806b80d6 0x266c427868516fe)) (q (w 0x70422481cd03a2 0x180c00e86f50e6a 0x20c0a481470bea 0x20e02e81450132) (w 0x43402d8a6500d5 0x20fc444889503c6 0x51c0a480990106 0x70402e81450bea)))) (q (q (q (w 0x215202dc01d0dea 0x17655a889b039a 0xfdc576406b80b6 0xcd403583870a46) (w 0x1ae00e86410892 0x2ee444d81c710f1 0x215202dc06b00b6 0x28da035d0291fee)) (q (w 0x29429c804b198a 0x22243ae85350b72 0x1bd419a81cd03c6 0x7402d8b8f0476) (w 0x9d405d404b8382 0x98c12f8a370b72 0x74413088190702 0x12c4cd883f0d0a))) (q (q (w 0x70422483350c06 0x7402d86f50e6a 0x12e02e8099030a 0x20e1c386db02d1) (w 0x112402d81a70095 0x9c0e38894812f 0x20c04b810701ee 0x16c02583870d7a)) (q (w 0x760e08335003a 0x22540ee80871039 0x21c40d404b90c6 0x12c0e381d1004e) (w 0x5a46d2816f027a 0x12e1c3810b0382 0xe1c02dc1c102d1 0xe1c0af804b0db6))))) (q (q (q (q (w 0x61422481511336 0x1b6c0e0816f0096 0x2252025c3870096 0x256a041c87303aa) (w 0x20c57580879aae 0xe1c0e08141027a 0x42c02d404b8096 0x214a025c3870096)) (q (w 0x73402e82bd0eb6 0x16e025801d0892 0x235a041cbbb1149 0x22245768b930552) (w 0x16c461833506b6 0x26ec2ef856c812f 0x3b2c27080970816 0xd6c44c83bd13da))) (q (q (w 0x61419a88c30eb6 0x20c44988a10c06 0x7602d801d114e 0x17400e86df0099) (w 0xd443b401d8096 0x12c00e8098809b 0x356411d8fce803b 0x741c2806f039a)) (q (w 0x19a444b401d8096 0x2b3415a404b8086 0x284c5d5822b0c52 0x15245458b8f150e) (w 0x189401b8895028e 0x226437d804b070a 0xcd44528889006a 0x12e01a8922806f)))) (q (q (q (w 0x16e2d48847088d 0x1be2f785f309a9 0x1fec041c661102d 0x266639847e812f) (w 0x1bdc329859506a9 0x85440880971d52 0x18e433e8e451016 0x28540378cc1090a)) (q (w 0x2052037c09908fe 0x1fea04bc2b30172 0x2963fc809f8cca 0x1224052406f80de) (w 0x1cdc1f280268177 0xcac355808f1f72 0x123c03e86cd0512 0xc8c3b480bb1982))) (q (q (w 0x53477688150c9e 0xa9410b82150892 0x25c405806f08fe 0x1b3205ec515109e) (w 0x4b4355862108b6 0x11fc05e87e70bee 0x343426640bd8ed2 0x11fc05e852909aa)) (q (w 0x39e426640bd8176 0x85424289550d76 0x2ee05d848f08fe 0xe9c0ad879903d9) (w 0x1cdc0578be516f2 0x19c047869b0252 0xa2436688150656 0x4e41918d0700fa)))))) (q (q (q (q (q (w 0x85466087f102a2 0x1da4224860308fe 0x204c04b880b0ff6 0x115c3f3407d80de) (w 0x7fc3118621150a 0x85403e8843099a 0x2f4408876908fe 0x388c444407d8176)) (q (w 0x22dc4cd806f1026 0x264408847f00fa 0x1f62bc88c880df 0x338204bc8cf08fd) (w 0x341204cccbb02ea 0x48c2eb85e10fa2 0x132451c40af839e 0x2054033824b0966))) (q (q (w 0x341c3b583d90512 0x28743fe845f0646 0x16742cb8ecb0a32 0x258c33480431d52) (w 0x85424384750fe2 0x202c37f806f10e6 0x1fec2428cc11c8a 0x25c23f89550cfa)) (q (w 0x18ac4b18ad680df 0x1be23f806f012e 0x202c037863d119d 0x121450580a4812f) (w 0x1fe205dc80b00de 0x8c04b40bd8cca 0x2fe2fa8902812f 0x12b2051c3870145)))) (q (q (q (w 0x43c24540cd8ce6 0x35e261858a81a7 0x160a07dc6f30f21 0x10f4597410d8a66) (w 0x4e619a8bc8821f 0x150a02fc6a900bd 0x19b47d4414d8dea 0x5d633789fe82bf)) (q (w 0xfca0d3c66d19c9 0x1bc41ee41ab879e 0x71e37f8f708377 0xdea0f1c7290bb1) (w 0x118c2dd41e9916e 0x295c1d88454841f 0xc5402142178dce 0x8de18c80428433))) (q (q (w 0x10a115c22b0085 0xc8c02142678642 0x9e61c4804284eb 0x10a148c38f0085) (w 0xc34021429d864a 0x9fe13f8042854b 0x10a046c08d0085 0x224021408b8116)) (q (w 0x8c611880428113 0x10a154c38d0085 0x94c02142ad870a 0x95612a804284a7) (w 0x10a12bc2570085 0x96c021425d84ba 0x8be117804284b7 0x10a11ac2350085))))) (q (q (q (q (w 0x96402142838506 0xaf61c9804284b3 0x10a143c2870085 0xa340214285850a) (w 0x10e1448042851b 0x8f2132c26b04c9 0x9ac1cd423d84d6 0x9ae13583968513)) (q (w 0xbae2288c8b089d 0x18ea177c5971881 0x2cc451642f38466 0xb3c11e430d8b2a) (w 0x2f9211ec6370c76 0x1a6c40a82cf8852 0x195c328881104b6 0x2ec2428eb90dee))) (q (q (w 0x19a444a84810106 0x96c32b43158ff6 0xc6637a803c862f 0x5860b08163051d) (w 0x258c2918119050d 0x29320b1c213042a 0x86c03780bb1696 0x3aa210ac2130906)) (q (w 0x3ae433e8811061a 0x1ff404882431322 0x121403780bb042a 0x134424084830436) (w 0x2f210ac2130996 0x20c10a87fb045e 0xe0c2c940bd8ff6 0x205412d8082842b)))) (q (q (q (w 0xde2041c7fb017a 0x15f205ec6f517c2 0xeac204430d8232 0x1da423984710637) (w 0x2ea0efc1df03fe 0xecc0c143218e46 0xc841de8469034a 0x4140f885550b2a)) (q (w 0x77c439862d004e 0x9d4146808d0142 0x134410a87fd0232 0x8bc33e86890906) (w 0x18dc109821b0106 0x1c5c242806f0c76 0x9d40b140838176 0x292050c1511336))) (q (q (w 0x19a43fd40838106 0x60e176826482c7 0x2ba2041c1630105 0x154a0d2c335070e) (w 0x5444cd810b0906 0x20e041806f0122 0x19420efc6f9062d 0x12143528bb70902)) (q (w 0x84c18a42659022 0x1bc04f87f90c76 0xadc2a7409f890a 0x16e40fc8c4f08ca) (w 0x2252109c76900de 0x213c04f88131e86 0x84e10980270106 0x3a42ca83cf1655))))))) (q (q (q (q (q (q (w 0x2ec08a80270aae 0x1ff4041884f00de 0x3ebc44a40278426 0x9c2dc855701be) (w 0x213c03782130ffa 0x9e04f88130106 0x225208ac0ad0d99 0x204c041884f174e)) (q (w 0x84e0138873013e 0xb5405781cf1921 0x84c2ce8895015f 0x20c42787f108ea) (w 0x21cc04f88130176 0xb0413d4027804e 0x84e37882648177 0x9ca03fcc8300fd))) (q (q (w 0xda41b6833105c6 0x9ce2e58aa684cb 0x24a109c2131021 0x3a9c557811d09fa) (w 0x37242f38da91ce2 0x24e60486ff0baa 0x105c4af867504c9 0x58c17942658dfe)) (q (w 0x1bc2428027014a 0x12540d68d5c80df 0xb41a540a580a2 0x10a0acc0eb02b2) (w 0x312a0b1c29d04b6 0x229213dcc1f18a2 0x98c68742ed9856 0x8bc021426384b2)))) (q (q (q (w 0xed44a24315846e 0xc441be8f570552 0xc5415a88a50676 0x1644d88f87130e) (w 0x33ac31384a500c6 0x312c13d86690df2 0x237c1318979183e 0x1b4c72d80dc80b3)) (q (w 0x86c11a873d013e 0x73422882fb0086 0x102c1d9894510be 0xe0445282790552) (w 0x33ac4d8823b06fa 0xad419d86530d36 0x1be43138f87062a 0x2ae44a240dd91be))) (q (q (w 0x58c17d82750e0a 0x217c45282350086 0x26c406e8145192a 0x3a6441c404399d6) (w 0x325442f88a50112 0x3760338117028a 0x9d40d4822f050d 0x2f5404f416384f2)) (q (w 0xe601c8283013f 0x98e20e82730e81 0x27e154808b013d 0x2292139c68b1b5d) (w 0x3740b1894504c6 0x1a6c28584a70086 0x33ac31389b10ca6 0x312c13d86690df2))))) (q (q (q (q (w 0x10e46f8979183e 0x3a3a06ec2790389 0x1220b1c6fb0552 0x12607483cd01b2) (w 0x96c021c0590085 0x1260ec804880b3 0x2a9a06cc9651352 0xa4423541d98dee)) (q (w 0x8dc15282b484c7 0xa0e12d828c84f7 0xc5612d82791735 0xc5e34484890c7d) (w 0x12242a786e91689 0x14c06143218b6a 0x230c2334053818e 0x37343248b1a818f))) (q (q (w 0xd7a191c6d50252 0x22c74d43258652 0x5b40a0806e869b 0x1bac53b43539d26) (w 0x45c1bb837d0816 0xd5637c825b09c6 0xda61a9808500dd 0xdbe1a4802f0451)) (q (w 0x1ea41e3832d1d4a 0x107416f432d8f3a 0x5fe042817e86e3 0xdee12c814906ed) (w 0x370a1c0c18b127d 0x9bc49d4383812a 0x50409e806e870b 0x25bc3c18c78870f)))) (q (q (q (w 0x4141c1897d0a82 0x4142a083b710aa 0x2f5a1c1c85512fa 0xa7414743898462) (w 0x50412c8708871b 0x189c11a8b20871f 0xe4e2468b4c8723 0x542a0811902fd)) (q (w 0x287c12d80dc82ff 0x9ea1cac98b0cce 0xaa40b1828d0676 0xe5e2468a4e82c7) (w 0x59c0b6826b020d 0xe6e1718e9c84d7 0xd4a1d8c7391325 0x142476343539af6))) (q (q (w 0x41c11883608767 0xed62a08d9c820f 0x27a01dc03b1b9d 0x8cc1ae43bb84b6) (w 0xf1615e86590672 0xa321eecc091135 0xf8e1bb837d14b6 0xcec1bb82530569)) (q (w 0xa3a19dcbf914ca 0x8d40cb43e5846e 0x50409e8873072a 0x100c4c6825b0552) (w 0xfce1b8889a872b 0xe2443943f792a2 0xcd4051837d027a 0x263412d82a90df2)))))) (q (q (q (q (q (w 0x86414643fb8806 0xaa446583950352 0xfdc49d898d04b6 0x8144c9840307f6) (w 0x4f43c241a98ab2 0x866042808b00de 0x1be4154825b0352 0x141476d8403131a)) (q (w 0x91c19283668353 0x3f0a192c361057a 0x2ba211cc22b0472 0xcdc5fb8247057a) (w 0xc9411c82b51136 0x8e616b88cb0826 0x45c15e808d02c9 0x77464b82fd1062))) (q (q (w 0x596227844d0382 0x6960d282391249 0x226c20c8e1d07f5 0x104c0b24239803a) (w 0x28dc43c8239124a 0x232c08581a5077a 0x9c4794416585ae 0x13c2268c431aa6)) (q (w 0x696209832b0e5a 0x8d412c8c5f0675 0x262c147828d045e 0x234141898d0cba) (w 0x232c17d82ff1062 0x106444d42398552 0xf3c11c8247889a 0x8e417e82468473)))) (q (q (q (w 0x5941e781a5124a 0x264c4c789511276 0x6a44ca8559040a 0x696201898c82cb) (w 0x8e60d4899504de 0xcf44c2416582ca 0xcc0188a2c848f 0xce3d486768063)) (q (w 0x1582137c3c71179 0x91a138c56309f6 0x96c0d24247827a 0xbf410c828c85fb) (w 0x6a44ca86f50552 0x2634675898a8433 0x26544b786610cca 0x5ec49d42fd8352))) (q (q (w 0x249417e817b8472 0x35f41c442198432 0x96409e806f010e 0x9fc0bd89250676) (w 0x156410289931196 0x8e449d81a9132a 0x1bd4690417b85f6 0x226c043856884ff)) (q (w 0x6a44ca827f124a 0x5ec17d82391276 0x8dc465827b053a 0x9c43d740878432) (w 0x2a429e8579096a 0x264c0b281a912a2 0x3c443f48559040a 0x3bc11c893b131e))))) (q (q (q (q (w 0x1a8478883650f1e 0xf3c0a8898f044a 0x8144c98b4b005e 0x59611c893b0ab2) (w 0x5944c58ceb0349 0x7741958349089a 0xf3c6be892503a2 0x5ec04382bd0552)) (q (w 0xbec11b829d1062 0x24ec0d489950432 0x156410289930472 0x13840af40879db6) (w 0x5ee12d8c5082cb 0xe320d4c3e3032d 0x175413640898112 0x24ec120898c83bb))) (q (q (w 0xd444c84219932a 0x1a1c71f862701aa 0x46454e42398dee 0x94c09c424184ea) (w 0x25a09cc3ef111a 0xdea04bc019003e 0xa3a136c43b04f2 0x95402b82b50456)) (q (w 0x9fe090885e84e3 0x3c52121c2cb0485 0x25c35288a90e66 0x1aac47186cc812f) (w 0xbf611582868597 0x2f635682530179 0x27aa087cac1021d 0xecc6ff42ff993a)))) (q (q (q (w 0x22c04f806f16c2 0x95c7c3409f810a 0x2e41598920864b 0x1a2c11b86ce8567) (w 0xd96119863e86a3 0x1bcc2fa83a50301 0x3ee434483648303 0xc1457082e686cf)) (q (w 0x7fc23942e78d4a 0x97414343058232 0xdee08c8e6c84bb 0x6c0128021004d) (w 0xeac204805b0cd6 0x15f4182837b17fe 0x24408c81ff0142 0x7e4250405b84ea))) (q (q (w 0x20d403c8e988143 0xe364b98859113e 0xa1a047c255011d 0x6c037425584e2) (w 0x14a400dc0250042 0x343413a82c516a6 0x7c01340218d4a 0x6a012c0230032)) (q (w 0xd341b4427197fe 0x3860ff80e10716 0xda65c18a3b04e1 0x98c56d822b1ead) (w 0xdea1c5c2750272 0xc14070828714fe 0x12ba1cac2750232 0x189c354825700be))))))))) (q (q (q (q (q (q (q (q (w 0x9ce1178272874b 0xe9613a83a50141 0x1a541d5c22f0c71 0x21404580268767) (w 0x244a1fbc33d07c7 0xd7207bc13d01ee 0x52454a43fb8462 0x25f20a4c2ad04b2)) (q (w 0x4841754401810e 0xbae1b18007082a 0x1016114879f1001 0x2442204c0cd1351) (w 0x22c037442794c2 0xfa41528255051e 0xaf427786db1766 0x36444142558466))) (q (q (w 0x73417540d990be 0x3ce15e80f285d7 0x227a202c40514bd 0x2aaa21bc9a105d6) (w 0x57c0d5443983e2 0x8a410a41ab84de 0x330c77a815f0f3e 0x1014752421593b6)) (q (w 0x3ac10a82230e06 0x1edc1838d090356 0x281c22782db065a 0x6ae1e781e713b6) (w 0x8564ed86071bd9 0x1e52183c67f1609 0xbc19587a1042a 0xf9210ac68f1696)))) (q (q (q (w 0x1f2414243e58456 0x73c42f437386e6 0xaec4864405914a 0x390416c844f009e) (w 0xaee59e81d5082a 0x6a221ec40110a9 0x96c0a282a90776 0xa0a226c627075a)) (q (w 0x4f421f83e304f6 0x274c1548da118fe 0x6a22ac6a504b6 0x1b8c17387590a5e) (w 0x34343ae85f51c36 0xc5437581de88af 0x116c03181ba88b7 0x9e412d843b06ee))) (q (q (w 0x6a031c3150dd6 0x1a943af87330516 0xa9412b828c8377 0x1a945a981ba8517) (w 0x1e220ddc2750ebe 0xbc077827d146a 0x3be11280098012 0x109434980a91ab9)) (q (w 0x2a64f385d7052e 0x8963d28f5f0ee5 0x91458d81051675 0x299413d82fc852f) (w 0xab412d8c7f087e 0xbac45242a5866a 0x34f217ec94510be 0x13d415a431583de))))) (q (q (q (q (w 0x22440e7884a86ef 0x118e19b8ae688bf 0x2122232c51f064d 0x60a233c91b0122) (w 0x1c720c1cceb00ca 0x215a161c7210586 0xf1c640446d8122 0x11b6236893c88e7)) (q (w 0x114a232c2db08c9 0x2712180c30107a6 0xf4e209840d079e 0x6a193c40f064d) (w 0x1a943ae8d0d12d6 0x1c9c21687be881f 0x2d2a209c5670216 0x109c6f4427d84fa))) (q (q (w 0x109e0f3832b1aa6 0x1a3a216c0790975 0x16bc00d427d84fa 0x2d6c58c8c8f08eb) (w 0x3404452447f8de6 0x10344474483925e 0xb6c28f83271472 0x276c227807d1836)) (q (w 0x1f61e780071afa 0x1f45dc8b391aad 0x12a403784f30906 0x16fc4fd8117027e) (w 0x1bcc71c85711c7a 0x11fc204830f0a82 0xec0b74327899a 0x17243df806f0346)))) (q (q (q (w 0x3ec71e83c509d2 0x293c2b3810b057a 0x49a07dc5410de6 0x3ec187412787aa) (w 0x694266847f064e 0xefc2134327954a 0x109e0f38b251c9e 0x2c945a5905317f5)) (q (w 0x312c58989db02e2 0x226a241c40903ce 0x120c242c92505d6 0xc9c012847f0812) (w 0xc9e3308896804b 0x12ac0b8843705d6 0x1ba241c171086e 0x660118019003e))) (q (q (w 0x49a00fc235051d 0x45c4f5402383c2 0x49e205854113ca 0x25e20f0c98f0909) (w 0x1c49088970f56 0x8c004868e890b 0x2c6a004c84b1696 0x81c0b74487987a)) (q (w 0x330404a808b0112 0xedc1e2801b0106 0x293c08582bd0f06 0x2260dd854114da) (w 0x2bf2012c0251549 0xc3c5948d3516d2 0xc5c35582dd0a6e 0x8bc1a886c70c72)))))) (q (q (q (q (q (w 0x11fc62590550d16 0xa8c3af8275034a 0x25600c86f317d6 0x2acc5e04025804a) (w 0x2a945f5829107de 0x415418782330906 0x11fc379802501f6 0x9fc4f240258032)) (q (w 0x22941c8841505fe 0x15044978c1f128a 0x3ee00c81bb08fe 0xe446068d01181d) (w 0x15c408b813f0106 0x9fe2a086f314da 0x2d2c6be82b90011 0x26003884910b6))) (q (q (w 0x2484151c6650355 0xb7639a855905e2 0x225c17fc66517f5 0x5f45898b250812) (w 0xb745a58d7d0572 0x11fc13f805d0012 0x3ec1e781bb0c82 0x332207dc019004a)) (q (w 0x354093825703d2 0x199449e8ceb0c4e 0x6ec07d891b126e 0xe0c43c40fb804a) (w 0x86444d8c230f56 0x3ec4c789251326 0x1c23f87350ab2 0x3ee00c80250c82)))) (q (q (q (w 0x189c1a1825706ed 0x25d2093c01919d6 0x39046228295085a 0x56c20a87ab08f2) (w 0x1eac4c781cf0242 0x35a40448c0d1bee 0x6ec3798541024e 0x49c60f8c0f0113)) (q (w 0x1bcc003802501f6 0x9600c847f0a82 0x2a9207dc68b0755 0x414c04a830f0356) (w 0x11fc39a8c4b034a 0x941b182f10156 0x40a04ac0190ab2 0x37dc1d4840b1626))) (q (q (w 0x33ac32980431ad2 0x25435281bb04b6 0x94055847f0de6 0x28fc2bb40958032) (w 0x40e00c85411226 0x51c037811307f5 0xcd415681490206 0x1bcc01280951702)) (q (w 0x9ec16540258032 0x604355874b0e26 0x25400c8456812b 0x150437980250eba) (w 0xf4c3c340258032 0x11fc6c38024812b 0x19a401241038032 0x4241c9891e82fb))))) (q (q (q (q (w 0x15c471e813f004e 0x1504379817d10a2 0x25449b4027804a 0x940be89751242) (w 0x36fc3ba882c812b 0x248443a83f5112e 0x1d7c5f582a702fa 0x5445948289012a)) (q (w 0x943798103004e 0x16c40bc40278032 0x36bc4c88cc10e22 0x194472868b1b62) (w 0x247c17490130c4e 0x2e8400c80250a82 0x5f44288b2910ea 0x40c01280270156))) (q (q (w 0x9c0be896e804f 0x1bc1cb891e804f 0x1bcc2b88e3d027e 0x24da04ac0250a82) (w 0x25d438b8179890a 0x40c013809510a2 0xd0c5d0409582fa 0x1bcc48f809517d6)) (q (w 0x25600c8027004a 0x254012890b1741 0x48421a4027804e 0x9422b8ba0812b) (w 0x24ba012c019004e 0x17ec2fc801b16b6 0x41418a4027804a 0x23b441c859510be)))) (q (q (q (w 0x113c6ef860d077a 0x22944a2841503aa 0x172c0138b5b1326 0x17ec2fc801b0bea) (w 0x4240414103804a 0x5f675b816f0107 0x377c41c808d03f6 0x229442f817f0232)) (q (w 0x172c0818b5b1326 0x17ec2fc801b0bea 0x26a417e4103804a 0x17ec2fc801b16b6) (w 0x94081802702a2 0x220c033810c8303 0x48441c8dd502b6 0x264c45284051bbe))) (q (q (w 0x544013818116b6 0x6c2fa85cb0206 0x9e01285fb0bf2 0x17ec2fc8b5b0035) (w 0x11546254103804a 0x43600c80270206 0x129406980fd0425 0x170c5e8825b1952)) (q (w 0x17e400d810d01b2 0x9c08187350bf6 0x6ec6254027804a 0x9e0818027128a) (w 0x6c0818367183d 0x9c01285fb0bf2 0x303c06b8170804f 0x27440698a9081b3))))))) (q (q (q (q (q (q (w 0x37c79b881d10c6 0x9f434781f3082a 0x17e42fd85cb0046 0x21e2081c007004a) (w 0x40c44d83831846 0x17e42fd801b01b2 0x40e2ac80250bea 0x21ba086c1ef1491)) (q (w 0xa74046810d16d6 0x224449d8ddf104e 0x6c01385cb0206 0x942fa85f90bf6) (w 0x17433080088207 0x9c081884b10aa 0x1f2004c0250bea 0x54402e81e10d7e))) (q (q (w 0x55c3198bc280bb 0x336459282ef1922 0x224449d845f0242 0x240a880cd00ba) (w 0x17d42e580d90656 0x17ec2fc801b09ae 0x260038027004a 0x704140808d02f9)) (q (w 0x240dd8d0280bb 0x14c08a80c280fb 0x14cc04d81f50207 0xc3441f8ddf1032) (w 0x43600c875f04ea 0xed408785110189 0x5fc08c808d03f6 0x145c2d08bef107a)))) (q (q (q (w 0x172c37986110c1a 0x3160dd82750e2e 0x20f40bf811900b9 0x4346ef80c50392) (w 0x172c2fd85f90036 0x6ec01380251432 0x17d40d240c58012 0x12c4308410d804a)) (q (w 0x45609081cf02b6 0x9d4636809b0205 0x218c40e85330ebe 0x3145948d71022a) (w 0x240dd807d021a 0x17ec2fc801b0b96 0xc3a004c027004a 0x11544d9407d875a))) (q (q (w 0x35c6fb409b8032 0x40e04d80c5861e 0x6c062808502c5 0x96401285fb0bf2) (w 0x6c08180090032 0x2401285fb0bf2 0x41543448990818b 0x17ec2fc801b075a)) (q (w 0x9ec5a94103804a 0x35e43a48745087e 0x17e400d81030dd6 0x6412c80250bf6) (w 0x38c08f88b48207 0x47e0e7815d02b6 0x31415189191549 0x942fd85f90e6a))))) (q (q (q (q (w 0x241b182f1004e 0x35c4c540c58ab2 0x17d406281a50cca 0x942fd85f90036) (w 0xc3c5948d2e818b 0x11ac08680bd16d2 0x9d40dd875f0136 0x31413c826d0876)) (q (w 0x2600c80270012 0x3162a0810b076d 0x17d4607808920a9 0x17ec2fc801b06ce) (w 0x9c044c007004a 0x44c03740278012 0xdfc05e8147042e 0x18a44fe87470e86))) (q (q (w 0x9c1568149054a 0x6c2a086f306ce 0x2401285fb0bf2 0x4141db40098032) (w 0x2f63348008804f 0x4161e783cd0761 0x9a086c0f112f1 0x17ec2fc801b0a82)) (q (w 0xedc06f84be804f 0x5f600d90551f72 0x9c06c8c231ac9 0x15040be80d708aa) (w 0x17ec2fc801b126e 0x225c00c80bd004a 0x2d6c4bc8851017a 0x942fd85f90036)))) (q (q (q (w 0x2d6c4bc4027817a 0x942fd85f90036 0xf8c14640d9817a 0x26c1da8269027e) (w 0x5fc08c830d021e 0x9d43af87170de6 0x6ec18780190376 0x247a013c02701b2)) (q (w 0x6c04dcba101ae 0x35e01285fb0bf2 0x25c6254027804e 0x25e3af80250bf6) (w 0x6c01380c510a1 0x2f401285fb0bf2 0x36612d8ca8804f 0x170c06980fd00dd))) (q (q (w 0x1214594810310ea 0x25d449b8b5b12f2 0x2f42fd85f90036 0x34e06b8027004a) (w 0x6643758195198d 0x2da44c8822f09ca 0x1a2418b8d8d10ea 0x415459486ad1f72)) (q (w 0x9d40dd809716a6 0x17e400d8b5b0ebe 0x9c05e80250bf6 0x25e06b801901a6) (w 0xd9c24282a520a9 0x17ec2fc801b16b6 0x25d40128027012e 0x222013c019017a)))))) (q (q (q (q (q (w 0x24dc23b8979002e 0x17ec2fc801b004e 0x26c01280bd012e 0x942fd85f90036) (w 0x942fa80bd12de 0x58c5ea83e2804b 0x1d94120402784b6 0x32f41e1807e8113)) (q (w 0x19bc4af82f0812f 0xecc67f409b8ce6 0x642d9868701a7 0x1a7c4db8a3881af) (w 0x1cb4027900881fb 0x20fa081ca03082e 0x189c069410f828a 0x9a069c0190d0e))) (q (q (w 0xd044c640278032 0x1d8c0d0836882c7 0x6a0bec6311052 0x1d8c41187c307da) (w 0x130467381568303 0x17cc2c341958242 0x9e47b641998bde 0x7e41b441a18032)) (q (w 0x7a63b483688377 0x7ce2e185b10035 0x7d61e383d90f59 0x2b92109c0190569) (w 0x6444642178032 0x90600c8b688433 0x1202134c019150d 0x645cb426d8032)))) (q (q (q (w 0xa0600c895284ff 0x2bb2144c0190995 0x646b642958032 0xa9e00c8d8a854b) (w 0x1fb215ac0191cad 0x647ab42cb8032 0xba600c8bb085bb 0x406a073c01901cd)) (q (w 0x6483b42fd8032 0xd0600c8bda862b 0x1e9a158c0190561 0x6406843678032) (w 0xdde00c872481a3 0xc4a1bfc0190f91 0x6410743138032 0xb3600c82cc841f))) (q (q (w 0x78a0a6c0190299 0x6410841e38032 0x95600c82548423 0xe921c1c01908a9) (w 0x6405043a58032 0xc3600c830c8143 0x9ea1b9c01906e5 0x64173427b8032)) (q (w 0xe2e00c838a85cf 0xcea09cc0190271 0x2b460b40198032 0xb4416980530186) (w 0x80413f847105ba 0x602029c7690a6a 0xf8a056c5b70332 0x4241c940c381f2))))) (q (q (q (q (w 0x6060ff81e88213 0xf8a013c2a9004d 0x3d60b6816901ea 0x1dca0f4c75f0619) (w 0xca095c1310256 0x85c15a413188e6 0x6642da801a83ff 0x50c05b41998be6)) (q (w 0x664055427f8512 0x6661e68dd28157 0xa2614388d1051d 0xad6313825b0ca5) (w 0x9e412d8f6303bd 0x96c14341df8df2 0x1b8c65842d184f2 0xb4e32989d30622))) (q (q (w 0x1bfc4f6892d0e3d 0x96c744865285bb 0x7a2186c6f50d4a 0xaa41aa41e984ea) (w 0xdf41fb81a88623 0xcee15486f904b6 0xf8a041c0f90105 0xadc2a840f9827a)) (q (w 0x14a41738e1a8727 0xd4a1d4c5f705cf 0x37120fec1fd011a 0x4a475381590732) (w 0xeae2ea82ab0656 0x175430b8ab116e5 0x1aac5708d248763 0x302449743cd825a)))) (q (q (q (w 0x2fcc03743d3914a 0x1d60ed807487db 0x1d213bc277156d 0x1ee21fac363000e) (w 0xf843d1829904a2 0x49408d87bb0ee2 0xafc1b180070746 0x94674e8486824b)) (q (w 0x1bfc1e3824b03ea 0x236c15f83f5024a 0x1c19582f70696 0x9443d6412586c6) (w 0x1d2128c363000e 0x1d61b1800701d2 0x6e436c84d30a7d 0xad20dcc2290f36))) (q (q (w 0x252c09842998df2 0x18cc54b860703ce 0x357405480a50d26 0xdac07580e305c2) (w 0xcac55b81291cb2 0xafe6ba89a48263 0x243a026c04d1105 0x11cc6f687ad0066)) (q (w 0x1bdc6b940338656 0xe8e20f89388697 0x40e1dc811b0205 0x393c17b83d904a1) (w 0x94612983788237 0x20921d1c3a3130d 0x20d21f0c86d163e 0x249a1fac87d163e)))))))) (q (q (q (q (q (q (w 0x12ca1fbc9291b5e 0x7b626e81ed0a42 0x49444e43fb8f32 0x22942248e3f1136) (w 0x38147278a2d0436 0xbf482e8324824b 0x218c37b85c507f2 0x79217ec7651132)) (q (w 0x1aa41a041e580f2 0x30fc28b85950d9a 0xa743b2888f1462 0x246c302888e87f3) (w 0x79441283f9080b 0x11c4c441e5800e 0x248c0128930808f 0xeb4375877c87f3))) (q (q (w 0x9e406e82870072 0x260201cc25b04ea 0xa4a20fc9a7004a 0x2b2c622804f05b2) (w 0xb66195841715b2 0x24fc216c605113d 0x2b44ac898d0336 0x10d682a8c4b1302)) (q (w 0x4940f2c1e51249 0xbf670282fc824b 0x3bbc4368687185d 0x49407482fd181e) (w 0x35a092c4350eca 0x354313886f064a 0x246c49d8d6900ea 0x1d621a86f7024a)))) (q (q (q (w 0xb5c4c585c501a5 0x311414981e700d6 0x105c56c82d905ee 0x35e00381e50656) (w 0x4961dc815305b1 0x189c2e2832501a5 0x35c0928c0f10da 0x1bdc33280750092)) (q (w 0x24ba03ac007086a 0x36c203ac0751a4e 0x38fc19e83ad1982 0x35a448386270d0e) (w 0x184206bc6f71232 0x55c2588117164e 0x150437b81e702ba 0x189c67880d2824b))) (q (q (w 0x492069c98b10f2 0x61c79c80d318ee 0xe4021859901ae 0x1bdc2a0807504b6) (w 0x2262021c4350cca 0xadc56940759c0a 0x33c407386a70426 0x1d449186f9056a)) (q (w 0x1a1c1398db10912 0x10c4c3897f0c4e 0x9ea021c4350cca 0xf5c6bf86cf0e1e) (w 0x16dc44080ad1a9e 0x1d618487630f9e 0x381402cc059125d 0x10d40218075114a))))) (q (q (q (q (w 0x302c01e8e3e8087 0x1fac2848eb881a7 0x1c2c3ab897f1c36 0x261a069c0d3004a) (w 0x199406989b10012 0x26c401289868013 0x26004841e81a7 0x10c1788e051141)) (q (w 0x96c58640098012 0xafc13b892f0087 0xe9402640d78ab2 0x3a47b789450816) (w 0xafc55b84b71cb2 0x1a6c17640e98ab2 0x3a449786f9056a 0x156415f80d71326))) (q (q (w 0x3a6107846e81af 0x2401a80d7183d 0xad4106892e81af 0x1bc43528c1f0c4e) (w 0x35c2ac82bf1362 0x263348009006a 0x182a06bc1ad19a1 0x32ec39d86a30b9e)) (q (w 0x6e2092c6ff0a3e 0x27b407580e30c12 0xcac37f8e4f1586 0x12f44e0415d9a86) (w 0x46a0c3c7dd0af6 0x1b640c3800301c6 0xf1c0fa82a1031e 0xcb4403812502ba)))) (q (q (q (w 0x1bfc1258d430656 0x496275873a8237 0x199470288a10235 0x24702889b000e) (w 0x13ac17281748237 0x2abc69c89bb0b2e 0x1bfc2ee8c3f1462 0x2494003888f02bb)) (q (w 0x224208dc0090236 0x57444f88990072 0x6e61b182f101da 0xe449988dd1125) (w 0x6e60dc8959129a 0x24ea0afc66502bd 0x26344be803907e6 0x2408d81b912a2))) (q (q (w 0x1a041b4411b8cd2 0x6e630183810ed2 0x6e4060c0c11271 0x240c883751c0a) (w 0x8041f041b98236 0x7963b4836903f2 0x223c0f283711235 0x2400381b91246)) (q (w 0x14c1fa41b98236 0x9d40d082790072 0x6e408d80c10702 0xf7c28986c88183) (w 0xd243d68329065e 0x102c2088c770582 0x150412d889305be 0x165405a81c7113e)))))) (q (q (q (q (q (w 0xd8c17883cf13da 0x71c160815e8237 0x27b437f8d6b09c2 0x46c44c41c7879e) (w 0x6e406083cf016a 0x7b2060c6690012 0x17943d7879900da 0xe9c3bc8633014a)) (q (w 0x38c1cf8b1b01ae 0x3964125898f01d6 0x64455b8d430252 0x2444786ff04ee) (w 0x35a08dc0070182 0x1eba0dcc1230bd2 0x350c37f83a707f6 0x1da413a8adc83cb))) (q (q (w 0x7040f280cd18e2 0x2942f2806d0c66 0x2c6c06b840b1aba 0x92c07580e3073e) (w 0x64455b81291cb2 0x180c0dc86ff0e2e 0x1c0dc811b111e 0xd5206bc0c10012)) (q (w 0x46e44d889f0baa 0x24fc49d8b371619 0x39c44c741e586c6 0x9e408d41ed8cde) (w 0x11ec0dc411b83ca 0x30408d81b99cc6 0x3174431411b81ae 0xfd412d82870436)))) (q (q (q (w 0x9d40d0827900a6 0x2406b811b1122 0x14e33480c10372 0x112406680ed1135) (w 0x46e844895081af 0xb7206bc1b901ae 0x54c36b839f1c2a 0x169475d89db1296)) (q (w 0xb7c0248411038e 0x27b42708449019a 0x224c37f8d6b079e 0x14c0dc80d70c06) (w 0x229a029c0090182 0x24e2060c899004a 0x262206bc947004a 0x6520a9c2b10072))) (q (q (w 0x17442ed851f0c66 0x229c66c8115039e 0x1c0238025135a 0x35c0a983f90656) (w 0x26543b481ba822b 0xfe40c88885022a 0x11c01280d702a6 0x14c20f80090cd2)) (q (w 0x2c9406682fe822b 0x2d2c50382b91626 0x6460f383cf0892 0x6564be80251329) (w 0xfe433282b512fd 0x26243d586f10d4a 0x3ee20dcc983129a 0x9cc31d821315aa))))) (q (q (w 0x189c19280d5007a 0x1eac60583f90dee 0x6e40128969135a 0x454334841f0182) (w 0xb4208ac0530012 0x269c0988931007a 0x11c20dcc9ad12d2 0x362074c3a501d2)) (q (w 0x4c444d40d985a6 0x1d7c0318021111e 0x224445388a11126 0x15640298009113e) (w 0x63822a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,1182075622925584638699248678375628351238979588),(3,1491011),(4,5608368700841490030617),(5,4685909894469454929945),(6,1013427576855248936),(7,123708011634760),(8,1176501089039917271056484411686916),(9,19949194611137382822494212),(11,12953509960),(12,9408668240540165390376),(13,14631420108),(14,100609676443681),(15,8449437544856561950760),(16,9445881510652963987496),(17,563003284164976669),(18,2089175),(19,8523364136589279535144),(24,37936842579973),(25,1405117106305026816409583236299603887377293316),(26,2072663),(27,100613635866654),(28,1040449724376080424),(29,14429528197),(30,17047003262),(32,1108009218089869462),(33,8523219990611120283688),(35,117656200593472),(36,3911007016939516305433),(37,139102583701558),(38,117658214170652),(39,34088551882759),(41,5608382211640372142105),(44,1135034108012314664),(45,633902378433287562539098644520),(46,532369833236489066562816639009),(47,1040435979339817095),(49,376364602244668670890777755673),(50,140203236565127),(53,1008892088639037473),(55,9798992004),(57,8523359615945275932725),(58,1139534406554820648),(61,1135024766794563636),(62,8338896695852117581848),(63,314473646126955815360006520848),(64,4095636594410358423596),(65,10268876934),(66,84121834545192),(67,123155570753623),(68,1139516819134160936),(69,84121834528808),(70,84122371432488),(71,52896666505286962776145960),(72,12953264180),(73,2576175536713881281385732613005337),(74,247715023881969672),(75,1416267481563032150041148046574120163411820576),(76,1416267481563032150045984118791972550156320800),(77,69826169716801),(78,138546787024920),(79,8486470648441861120040),(80,77379554359468629979152541),(81,1040432129505288244),(82,118430394334162628607013271436267014504466),(83,270246217769164845),(84,16949624555412863758636742565744074756),(85,8449622215536330334361),(86,139103590686935),(87,309517049934625061651016310809),(88,292768064666312729),(90,571992890830741529),(91,1108003719927685270),(92,139103321989175),(93,172884213733364772104735740640730689028116),(94,17114521673),(95,1148541615004549206),(96,8456421406),(97,689132665798303784),(98,118211258556468),(99,869295894159401012),(100,139103322161238),(102,105561505751093),(103,106115154288692),(104,1040457422702567571),(105,138546921832534),(106,127008962699471),(107,105561572687936),(108,5172623587370113991909075299123240),(109,548888),(110,869295344537632808),(112,1013416031312617512),(114,37782510923150869070675997),(115,1139548709937668268),(116,42540407604333735502366663679616983080),(118,314474552821496176064613228569),(119,144296673280108484984461724082789865947157),(120,139102650605721),(121,8449572640197643239464),(122,55616491367525793296457768),(123,74356022284786945731223604),(124,6752197464743005823016),(125,125909249400872),(126,172881056756101838681926956891649461288991),(127,10000425012),(128,17614339903451804111510816558892253223),(129,2576128482901764992557662467203076),(130,67707778687474452799135797),(131,6936804518167793008680),(132,125908511039621),(133,10268876852),(134,968360241816109128),(135,968374535332282392),(136,14362001449),(137,10000310324),(138,5608269612853594857497),(140,106115288473640),(141,123153825849411),(142,69825297080375),(143,17614238570641620622588729482790772744),(146,110621398530750322188206161),(147,77078097838974297084166184),(149,14647012062339440762884),(150,140202833731774),(151,14647106643980540108804),(153,1139536614907363414),(156,9076667382909312073768),(164,968374534258720808),(165,833201118925619224),(166,9445881521099196784812),(167,7748195527985669267509),(169,8523265057395665715240),(170,8522967767039405907993),(172,238718269719232517),(174,38388006918203396420001817),(175,4021732521776429514796),(176,6493992592805605842984),(177,1139537160098857056),(178,4021840619162602684460),(184,15436529718),(185,529896674274061642701094961207),(186,33551455035463848864268334),(187,69825498406943),(188,9298023804340741406745),(189,1040457421293019176),(190,139103322169501),(191,968380033025499176),(192,123709488111769),(193,9408879935012694573097),(195,990472030819489647053821861906),(196,1365185175439756402694),(197,8523409190180356620313),(199,218259904036963),(200,309514328965988122459768160281),(201,571992890495352854),(202,123153758814294),(203,828753601908244520),(204,4685909879623900373021),(205,16980426945),(206,81922609283096),(207,562980193548083220),(208,1013416031312650280),(210,15436873824),(211,32946918338680239438708780),(212,74355727132368820700774440),(213,20937876497286396509990052579611312153),(214,328791911534084101),(215,391845606865674271),(216,571992890360979485),(217,3210048755436209037334),(218,427876601297051668),(219,139102650605716),(220,2832457367446223903862880268985897287850197017),(222,117660697682006),(226,869295894293446696),(233,436899746289016849),(235,238718270792998917),(236,127008492937366),(238,4685936918815997894663),(239,8523287580895656468520),(240,1008906378532102169),(241,9335047911177784369204),(242,554655172791272209566497505320),(244,1148524018388901928),(246,1008876143908839511),(249,14832746653),(250,14610384314609596538926),(251,1393940870750534635070855588879369224822456351),(254,8301863596116317184040),(255,9408911456361258533036),(258,139103255052384),(260,105011884302430),(261,15436791894),(262,74357719596934544566444057),(264,1148544913942167745),(265,12483674284),(266,1393940871249055980718707395808251237808439320),(267,140204578291884),(268,106115557081140),(270,328798508603850769),(271,8265105185166896586777),(272,139103523487844),(273,311992928758686608703401328670),(274,982955222011022847953982242820),(275,9408879931157423513625),(276,10773348923201055662084),(277,95118829191208),(278,2555846072693502838372161886076950),(279,125905692565544),(280,90718635196456),(281,125905154768936),(282,125905155432488),(283,11879686184),(284,1139537714687434804),(285,127008962437172),(286,8449626707035758698537),(287,4686035980413466574877),(288,106115557081245),(289,1026924629963341877),(291,1148524020133732499),(292,869275001425002548),(293,572024226576769071),(296,74355948497810652570968104),(297,100617059360808),(298,1031410636598706216),(299,127005338427432),(300,100616522227752),(301,127005875298344),(302,8523224521153279221800),(304,860288144343277592),(305,77378373754336014173110312),(306,38388006918205595376345110),(307,106114751537192),(308,139100905914420),(309,475423987114025727991257014313),(310,109411205955716),(311,68723436593172),(312,1153045214296391840),(313,127008962355240),(314,12953460776),(317,12483698728),(318,37781330218940160975011864),(319,74356870952121120821756036),(320,887309742174822532),(321,8523224525002375233576),(322,6789194543930004275240),(323,828759099600830504),(324,69520023849412203543560232),(325,1040432680737505320),(326,828759099600601128),(327,828759099466383400),(328,106115287646248),(330,828760199649271860),(331,455612413013654104781242163253),(332,1071983720276615208),(334,11879456808),(336,1806001728584532012),(337,20937876497285488930181626069671804953),(338,8301980702354099962007),(339,140203236270257),(340,101717107744808),(341,51682885181459),(342,101717106917416),(343,5608382224285695483928),(345,139103321989192),(346,9076870067985376010280),(347,14161658060),(349,262474119515861905838128300063),(350,101715093651496),(351,126458199507046),(352,572025875709927444),(353,68727664771117),(354,1148544912532709552),(356,9445800424966601416864),(357,8191322755906690662532),(358,123707407442073),(359,572025879535214623),(362,37782843009597785577349145),(367,38388006918186353922916405),(371,9445881510652964225231),(372,1013416031312674868),(373,477417298320416793),(375,563003285842427935),(376,7181353014),(377,1031448572635545640),(378,77077543819580861120192534),(384,562985690569449504),(385,869299743725125656),(386,77379554359467530467352616),(387,4612140932572455116853),(389,2150158270771006118239077379776518),(390,9408879930064355098664),(391,15436283928),(392,69822218280196380820168744),(393,12483698833),(394,1148557008704340161),(395,15369609380),(396,135801968304254),(397,9298019304593834606645),(398,1031427681042202664),(399,572010485164548127),(400,15369773261),(401,3800475183379724541977),(402,1108012517094187048),(403,843806),(406,973058653721331985961728704552),(409,215423631761240198142985674756),(410,12282388532),(411,12550823988),(412,12013690932),(413,8523220004908327936040),(415,9076816011044274528403),(416,139102986444974),(417,127008962355252),(418,7895909093815544946774),(421,135804115271734),(422,8301904129062719234088),(424,1153047412648288296),(425,828762947488784520),(426,69822255308792517060386856),(427,232759023551496071958751133700),(428,846777896962129972),(429,846777896961998900),(430,828760198978109492),(431,846774597487591476),(432,846777896022474804),(434,1062975419294580776),(435,968382234062151812),(436,140752589611168),(439,722987208302000453386596843557),(441,472950223541218124266982146088),(442,38388006918186353922859061),(443,7932789082711437377590),(445,77379554359468629978980392),(447,12819341489),(449,9408879909721375940648),(450,1148544913605656640),(451,100615582834820),(452,824242853374230568),(453,9445840957362776997928),(454,1035911486843437078),(455,9408708772935536533544),(456,127008962027560),(457,120960105152660),(458,77380624414741741670965288),(459,1031442522436575284),(460,53332421566486),(461,274854729018971232707811794950),(462,292764215905853465),(465,1013427572224737344),(466,633895124029819647373947936808),(468,1153061707843379407),(469,2576128494085509559741533143867417),(471,1108003719121936531),(472,38387195238940656766492694),(473,1139536614974136360),(474,1108011966599970950),(475,14094540948),(476,571992890495377430),(477,69823399006939383589814312),(481,314474552821496182661750202385),(482,689132116713570344),(484,68725651234845),(486,9445881507353288368311),(489,1135007170179334231),(494,1008876141962518583),(495,7932955736241568268438),(497,689131016530862120),(498,828757448319205416),(499,15302574166),(500,842263300809064500),(501,139100906020916),(502,125354258776196),(503,106115557072948),(504,106115556941876),(507,8707682948089889194038),(508,100064014549046),(510,7084121750183130693687),(511,139100905775156),(512,123159664861280),(513,15033229408),(514,58035154528360463965110326),(516,138551350878261),(519,1148544913942257870),(521,77682819070744939690401844),(527,126452293746774),(528,633899657833711630902858481830),(531,2150190462954056241911740909166612),(534,69517920578273541876105281),(537,125909182554260),(539,1035883993750757401),(540,7121271961105254645893),(542,123159664394264),(545,1139536065151516876),(546,391830211957825544),(547,139650796011693),(550,74357461333504272507281448),(557,9408879917970398568488),(558,4685972942113311342617),(560,5940536192209989009432),(561,9076816018191838306356),(562,170158797698987872616551550432839628750879),(563,819690320177823768),(566,1026875694917255192),(569,68725651234869),(570,139103053660364),(574,127008022913159),(578,9297978726560744087577),(588,1405117106305249999676573964665131479547158553),(590,9076870067985174937806),(593,1031425481684066356),(595,117661570228358),(608,15053020595190753755202),(612,69827377619015),(620,828752501322965044),(629,69827377635407),(630,127008962617540),(631,828752501658509364),(635,8412417927879613751383),(643,7637744768020833730696),(647,1153061707843395774),(655,563003284903239712),(687,32038821863774984626946052),(691,120960708714548),(708,139102583783488),(711,1108007568822427783),(713,562985691106394148),(716,127008023109798),(725,125908846583941),(726,2576175535806227546357594954498079),(752,50033617788953),(753,8522967770889374326806),(768,103365100068916),(770,4685950429613471047711),(782,8322375767),(788,15436906723),(790,563009333559205917),(792,139103322169492),(794,184664628830322705),(801,69823878811472223750733972),(810,130857387475110),(812,15302025268),(824,7181320242),(826,563017030409134125),(828,571987392802897951),(829,68726725025851),(839,562985691240636436),(840,846777896961876020),(843,48854727042712330370368120658547875844),(844,9445868003702573760684),(846,572024229798355023),(849,1648378493358686254),(859,139103322087600),(863,436900846203641888),(865,9445881510652964102334),(908,571992890830938160),(925,13503588686185123004494),(935,572017630178107414),(941,123709487816756),(951,571987391796207641),(953,1787965337157812228),(956,1823994134176776196),(959,178283314408939000453610389508),(965,3252501),(971,3252503),(972,3318049),(975,3252517),(978,3252519),(981,37782842869974101360107545),(982,1783483730447679532),(984,1819512527466643500),(985,1842030525603495980),(991,7932946729590055813172),(993,17181941979),(1000,17593863946245),(1001,12214657078),(1004,14942340130748496445506),(1005,14610298737421724516418),(1007,563017029805154349),(1008,77078282130749906077515828),(1009,262470492148165809933201719312),(1013,1148544913942167758),(1015,684616968187600920),(1017,1148556458747240655),(1026,8523702366),(1028,10200883224),(1044,139103322169532),(1045,563003285104205849),(1047,529896673425479859324456714313),(1056,125906430500916),(1077,436896997912944672),(1080,8522967772538641825847),(1091,127008492937414),(1105,4685791280266009529418188837019673),(1113,1010196854899879905402200621122),(1121,10537312308),(1122,9334737104521325355032),(1134,4686035998006323879967),(1136,9408852909568585629841),(1149,55617340012335922936791142),(1152,139101174472756),(1160,144296838723706290810476723457673614516228),(1161,74356022284786945529905204),(1162,454899300049461268),(1163,4611978782643293782047),(1167,1867817),(1189,563017027187785773),(1195,391848905400533023),(1198,549493036447866899),(1199,572024230267854903),(1200,8486204919017993150497),(1203,138548733771828),(1211,563017029201076269),(1224,1062975421309206734),(1239,9408663727593414115380),(1241,1035946124077375622),(1242,292766964819157021),(1245,69827377741886),(1246,1112490274037334068),(1251,436896997308620825),(1254,572025878662799391),(1255,391843405828882440),(1257,130857387319462),(1261,562985691106353184),(1262,572008833413799961),(1263,51682885394454),(1266,34088551882774),(1267,391847256133115935),(1268,12214255657),(1270,69827377725500),(1271,5839020087),(1272,1182057924753260983506807394971399410128404484),(1274,819724955532386358),(1275,123709756219444),(1283,436884902009765913),(1287,833201119059836952),(1289,846777897297674292),(1296,869283249036443676),(1301,16980295752),(1302,30240126828564),(1303,69826370822199),(1304,572010484358963225),(1305,572010482681241625),(1310,103366442246196),(1317,53332152967199),(1318,115461875507252),(1319,118210654576692),(1321,9371914347487110922366),(1324,833250047327371304),(1326,17614339905927684190041041413173665798),(1327,110016861820443816769265708),(1329,4611978786491584471057),(1331,12885745728),(1334,1040449725516685447),(1337,1013396238090027144),(1338,69825498669118),(1340,4516073786916184632641059841157147779404234784),(1341,17047535742),(1342,69825297080351),(1344,623979815286658157105034461236),(1349,9076626847213594787892),(1350,77077544396099340535857192),(1353,689133764974657566),(1359,563017030140600349),(1362,15436611648),(1364,571992890495352870),(1365,6789122481387425824901),(1367,563017030140936269),(1371,30830818381368988665061396),(1373,123709823656081),(1374,1022418281489924148),(1375,1148524020133584948),(1377,32989040255012),(1379,572010484829143110),(1380,824242854582845526),(1383,34088551882790),(1385,9224412492627606724791),(1388,571992890495377446),(1391,8486074287137854234649),(1402,9224480046622017282195),(1405,81922609406004),(1407,14499438108649850052614),(1409,3210012722241076428825),(1411,125357211066432),(1413,563003286043729945),(1415,1139534415212519476),(1416,81915763957782),(1417,4612122903329531928601),(1418,436884902009708561),(1421,30240126844950),(1425,391851654649405462),(1426,247727118711201797),(1430,7674624745370176069774),(1434,1126035161940942995),(1445,562985691240636452),(1446,14430011540),(1455,1040455223410835663),(1459,8301904129062719357064),(1467,855785096552194183),(1468,572025877991710751),(1475,125357210992681),(1476,139652338819167),(1477,16948995716527066676862577939511820292),(1482,436896996973273119),(1486,423386198426509337),(1487,15435628585),(1488,1884201),(1490,8523220017003157962804),(1491,436899747228540953),(1502,828752501322186803),(1504,125909249400884),(1509,950360687451996212),(1511,1040449725516660871),(1513,828746453270700084),(1515,100616321048628),(1516,1040455773166649551),(1522,69827377872958),(1523,572025877991792671),(1524,9297978754048064987190),(1526,1134992872836702269),(1528,1135007169977704471),(1530,572025877991768095),(1538,391848905400557599),(1539,105007051874326),(1540,69824827285535),(1541,17047519358),(1542,1867806),(1543,15302311990),(1546,125359358738505),(1548,15302656096),(1551,16913301628),(1553,562985691240456221),(1556,391851654649405465),(1557,572017631654305817),(1562,292768063861022749),(1567,572010485164269593),(1571,572010485097168925),(1573,16913318012),(1580,572017632325591071),(1585,69822679752751),(1588,5608202047313104248856),(1592,16912310332),(1598,8389484636),(1599,8523251547150365376678),(1608,436892599463444511),(1613,68725651284027),(1615,864760953282494519),(1621,2576128491667288936085707345477676),(1623,69825297129531),(1625,141295700901952),(1626,14352044306644888551455),(1629,572024229395554336),(1630,572025876515348512),(1632,108312969494662),(1633,562985691508899871),(1641,572024229395554366),(1642,391848903789715464),(1643,20771337609746077662833545067477958688),(1644,247725469846462489),(1647,88859811125191751070040070),(1651,15089733919008555704326),(1652,563017027993190445),(1653,140203236565158),(1660,139103053660256),(1666,17614177713508382658974751463701684228),(1669,125358419640452),(1670,140203236532443),(1674,74357129229057802105979026),(1675,572010485164277791),(1676,130300651741244),(1678,1026940575902449812),(1679,122408425186410819356295234),(1682,140200551833772),(1690,15436316700),(1697,572025875844210733),(1700,436891499951816733),(1704,423386197420032007),(1705,463906499438460975),(1706,9335088447419096809500),(1709,122601385639958),(1710,252559716987521837668862312452),(1711,8265109703064537825376),(1712,123709890871368),(1713,125354795147292),(1714,15302098972),(1716,15302393920),(1717,563017030878896181),(1722,139103657705574),(1726,562985691106377760),(1731,16912449577),(1736,571987392601514009),(1737,572025878662602781),(1740,572010483352567839),(1748,572025878663061551),(1751,129757876101284),(1764,4686035998007800373303),(1765,563003286044024861),(1771,572025878461554743),(1773,572025878662783005),(1780,436884899660742676),(1781,77076142303916159324823576),(1783,1153061707239112879),(1787,15302066200),(1790,9371513490830619238453),(1794,571987392802840601),(1807,1139548160517439645),(1809,572004985794191385),(1811,572025878327336989),(1819,119687567288493311217205314),(1823,139103724937380),(1826,139103590695076),(1831,32989040254996),(1836,391847256133115929),(1838,139102315061401),(1840,1026890540740436023),(1841,572004986935042073),(1847,391843405828792327),(1848,572025879535558743),(1850,9076798001593970114583),(1853,77078319199902630703136940),(1856,117661570228361),(1870,262474118076930293647676858374),(1876,69827377856604),(1877,8264713354956952313881),(1878,436884902143983641),(1884,140203236565190),(1885,14905541226988472623148),(1886,4685909891719199383577),(1893,69827377856572),(1897,572010485164728400),(1898,828750302903738518),(1902,144296838723706290810587421937615168020501),(1909,869295893689606294),(1913,1148522920622260288),(1914,14610298723676822274079),(1925,869283245211238424),(1928,14905446628856175190060),(1929,981897982156128310),(1943,563000534983155748),(1953,391842306719981593),(1960,454899300049502253),(1967,10847144930335655264275),(1980,572010485164269597),(1988,391843406298685460),(2005,131406002446473),(2007,391848903789715476),(2008,824242854582845512),(2012,125908712800453),(2032,100061396803607),(2038,12885426217),(2071,15301156894),(2077,1022421581367271574),(2079,139653413634174),(2090,1884388),(2095,3579091728801565245449),(2096,314473645979557527896218501152),(2116,69825498636355)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2728273 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24c472c840b01d1 0x26543b481a103f2 0x251c44282750372 0x2ba074c717134e) (w 0x25644c68ba70b3a 0x417c0ad40af9342 0x48c4e385d7039e 0x6e61c280ae8263)) (q (w 0xaac2b284250149 0x172c1958e5919b2 0x7e42dc88e11252 0x24fc43e838d0342) (w 0x4c40dc812312b2 0x18c0298f4301d2 0x3412052c009022a 0x159400d849309ae))) (q (q (w 0x24cc54685cb0bee 0x29468680211282 0x3a409881b90eba 0x3d0c2f08123035a) (w 0x454029800900c6 0x3340c882a280c7 0x14c004889b0892 0x14c45340a580c6)) (q (w 0x834205850e80a7 0x3a635286f11cb2 0x1b8c21082370299 0x96c15a86530fe6) (w 0x1d7468680e9111e 0x227c02986f10d4a 0x2408a8717014a 0x38c20c801080a7)))) (q (q (q (w 0x330c227845313b6 0x3ebc0d6821d00da 0x14c0918cd5039a 0x4540048063079e) (w 0xcac76e40098cd2 0xcac6a989108023 0x260c01289ac80a7 0x12e025892e80c7)) (q (w 0x22052c5891289 0x1afc3ec40098cc2 0x3a66a48c471a3e 0x337c74e86790275) (w 0x1e9411480030002 0x92c0fa87970f3e 0x393c42f826f0dfe 0x216c516821b1c7e))) (q (q (w 0x214c012886110b2 0xe00488490656 0x212c01c8df70cca 0x456004885910a6) (w 0x4ee10d8e3f10bd 0x37dc0048a2d1a86 0x212c01c8849022a 0x214c012886110b2)) (q (w 0x43c1ef41158012 0x9841a4841d0652 0x218406d83cf05be 0x1524569410f804a) (w 0x8d4073821300de 0x43c42f8e3f0766 0x1994001825b00fa 0x4546fb8627064a))))) (q (q (q (q (w 0x2442c88530dee 0xb0409d88568007 0xf2c0048915069e 0x218442c81150006) (w 0xe0048853004a 0xc944c885af0681 0x1bdc06a86270d0e 0x2c6c2818e7480fb)) (q (w 0x1a9c24f82450d9a 0x61a073c6f70b32 0xa840c786d90196 0x9cc10983a10f5a) (w 0x92c19688070197 0x2124195800310b6 0x1bdc31383250072 0x216403e885f0dfe))) (q (q (w 0x24429802510c2 0x244258df70cca 0x1f46a1885e821f 0xe4424810f1bee) (w 0x9443088591096 0x20fa087c00910a6 0x18c442a81158c0a 0x94430885b01b6)) (q (w 0xc06f800910a6 0x29c38c4003821e 0x5946b540a78796 0x27b416f841b0822) (w 0xc42f86ff079e 0x2184087866501b6 0xe0048853004a 0xb7c42a807510bd)))) (q (q (q (w 0xf2c41f841d1b32 0x94430810f0006 0xe00480db10a6 0x31fc0ef8fab13a5) (w 0x283c12d83030506 0x43e42582751092 0x15742ad81250965 0xc401686d919be)) (q (w 0x1eb4002818f0002 0x201c1958a2d04de 0x92c19687a31ebe 0xac25940058dfe) (w 0x4bc26484eb0062 0x4742f1873b0f5a 0x27b2015c6ff0496 0x11bc41e83bd0b46))) (q (q (w 0x102c3b48275074a 0x3c2c5178be51956 0x17942ea86a310aa 0xcb440380050056) (w 0x2de46fb86650496 0x217c42d80db0dfe 0x1564087884b118a 0x16001800910b2)) (q (w 0x145c16484610709 0x37ac3638e7b0042 0x1a94108875f058a 0x15644258275118a) (w 0xae001800910b2 0xac4308d430009 0x217c2ac8859021e 0x160048003118a)))))) (q (q (q (q (q (w 0x2446282af10bd 0x12015c003000a 0x16004800318d2 0x1bc412d826101b1) (w 0x14424402d8d4a 0x217c0158861005a 0x21640018559118a 0x25dc56340038012)) (q (w 0x198400140058dfe 0x262e084748007 0x14a436183cd0305 0xa015c75d0fd6) (w 0x58c43e40038cd2 0xe8c4be402d934a 0x26240db888481b3 0x105c0808ad8821f))) (q (q (w 0x267c012897e8203 0x4be0018896824b 0x4ee49b80391241 0x53649f80171251) (w 0x20a41de80b5025d 0xc56f814c82c7 0x124216802c829b 0xb60018949029a)) (q (w 0x4ec03e8e051819 0xb4001893712f2 0x5363028896805b 0xb60018949005a) (w 0x1240b2c17d10e9 0x25e44b782b3126e 0x25d4001802d1292 0xa74101402d8006)))) (q (q (q (w 0x1d8c0be83690d6e 0x25ea024c5410886 0xb60018025005a 0x25b20bec6051131) (w 0x302016c02d0006 0x1cc15f418385d6 0xc016855900e7 0x61e5198896805b)) (q (w 0x25ec49b80b912de 0x40a0c7c003004a 0xd8c003832b03ae 0x944ba897b031e) (w 0x2482016c003005a 0x40e001802d002e 0x534001816312dd 0xc4a4855905e2))) (q (q (w 0xb40018103126e 0x25e4012800312f6 0x260c0be402d8006 0xc01680728207) (w 0x19040cd8936805b 0xbc2039c003005a 0xefc02941638c3a 0x105c1dc80a7089e)) (q (w 0x14e1b180070136 0x18c21380df021d 0xe74592800700a6 0x942ac81e706c6) (w 0x2524001814c80a7 0xb4039805302c6 0xc012897b0006 0x14c0018a2a80a7))))) (q (q (q (q (w 0xf2c1df801080a7 0xcac6a98363000e 0xae4206801080e7 0x1cc229844f1586) (w 0xd8c00381e7084e 0x25ba039c32b1aa6 0x362087c9370566 0x2b402440d9806a)) (q (w 0x112432081a5029b 0xb40018053021e 0x88401a813282c7 0x14c32e8163040a) (w 0xb60168663005a 0xb6016800312f1 0xc4a4815d025d 0x9bc05d4053805a))) (q (q (w 0x576012897a8177 0x9443b416392da 0xc0b1418f910a 0xca0d0c0530323) (w 0x56c2eb860718fa 0xb846ae8e6f1aa2 0x4a407580e31636 0xcac55b89ef1cb2)) (q (w 0x26b4248845a835b 0x2bc4e380cd1256 0xc0d6812f05aa 0x14c0d0802d0c06) (w 0x103407189f0815f 0xf3c55b89ef164a 0x276c22480cd1626 0xc3444741ad83ce)))) (q (q (q (w 0x37c2ca889f114e 0x6b4111826f08e6 0x281c4ed82db05aa 0xf3c0f38b13019a) (w 0x14c0d080af0892 0x225a029c02d0006 0x57402340af939a 0x1a4673415d815e)) (q (w 0x47c26087e30582 0x5dc177859d01fa 0x73c61f85dd1462 0x5741788949112e) (w 0xb402986ff0d3a 0x1a600181630006 0x33446e889301d9 0x19740d540fd8892))) (q (q (w 0x33403980fd02bb 0x14c01680690892 0x7d42cb89ec80d3 0x3ac67387730982) (w 0x26ec55783ab0176 0x175407682d50556 0x422434e81ed1b52 0x2ee30186ff03ba)) (q (w 0x257421887730f8d 0x3e22076c673053e 0x174c303859d0616 0x27bc07684990066) (w 0x5641cc83231cb2 0x2c6c126824f0656 0x191c4e340338252 0x2ec0948b1b0066))))))) (q (q (q (q (q (q (w 0x3b62ce88b28067 0x6fa07ec9df02b1 0x2bfc05987c5085e 0x126c15586110efe) (w 0xa6c0ad87d102ae 0x271c52585d7053e 0x4bc16a8123039e 0x14c03480bb0066)) (q (w 0x572019c003005a 0xcc22480cd00e6 0xc02980690176 0x4ec4b94033805a) (w 0x3449c405392da 0x3c490406992fa 0x2ce4b78073926e 0x2ee49f818b1271))) (q (q (w 0x4bc0018e0500a5 0x4ee702807280a7 0xcc00180530806 0x1cea029c191025e) (w 0x132440787790936 0x3f44a587b30f62 0x108c2158805173a 0x17a436b847b0a7a)) (q (w 0x48c37f8e6317ea 0x1440d9815a81fb 0x2ada028c1231cde 0x1dfa0abc9ef1716) (w 0x273c0da81cb0556 0x356c6f7415d9f12 0x9d44a580a10da2 0x25ec3b488750022)))) (q (q (q (w 0x27bc1958975126e 0x19040d28e590816 0x1094028815702ba 0x39640d78cd902b2) (w 0x3f4059832b13de 0x4bc02981231e86 0x46019802d0006 0x27c2019cbe7112d)) (q (w 0x73466189db1292 0x3ac22480cd079e 0x225a028c89701c6 0xb400880511f5e) (w 0xf3c05a40518006 0xc097816300a7 0x460288011005a 0x225a028c053112d))) (q (q (w 0xc01680510276 0x1f8c03b811e80a3 0x28c42ce859709d6 0x25bc44b8c3f0bba) (w 0xc02889751292 0x58c028c011005a 0x199c00840538006 0x25c40158b9e80ef)) (q (w 0x44001897b00ee 0x4602880530ab2 0x25bc028c2d5112d 0x44016800312ea) (w 0xe001885100a6 0x46001802707cd 0x5042534027a0aa 0x5ec226850b0676))))) (q (q (q (q (w 0xb600186f90532 0x51437d80410155 0x9c016898d1302 0x3244c340278006) (w 0x4645b3402d8802 0x2d7c6b085508083 0xc2a08a6d0106 0x172c4dd405387ce)) (q (w 0xf8c045813f0596 0x8fc6b240778006 0xc0b38a730382 0x28408b83b88143) (w 0x284020893c8143 0x307c029866500ee 0x20c60686310852 0x303c2a08a6d16be))) (q (q (w 0xc0128c0b004e 0x10682a8c1907ce 0xd1c10d8d191b5d 0xc12029c32b079e) (w 0x1da4166837b0636 0x1de001811904ea 0x1d7419080bf05cd 0x24e402989890fd6)) (q (w 0x248c016827300ee 0x10400184010266 0x10cc19f402d804e 0x84c536808300de) (w 0x3541c882730a82 0xc37b8627064a 0x67c775887880a7 0xc941c880cb1abe)))) (q (q (q (w 0x46419586f70c4e 0x54406d83751276 0x92c19688070006 0x6546a1862b0dfe) (w 0x1040298925131e 0x2b0a050c027005a 0x38fc49d821b020a 0x14c492899300fa)) (q (w 0x9c001802d0142 0xf3c0a7402d8082 0x60449f40538dfe 0x14e001854100a6) (w 0x24a402980ad1349 0xb44c6841f1302 0x1ba013c0270082 0x4fc0a183e30872))) (q (q (w 0x90c1ca402d81ea 0x9d43b4834d060a 0x2aaa029c1190083 0xaa407a8ac90116) (w 0x46401640a18006 0xa0419d402d8006 0x2f9c60640ab8006 0x2ce013803500b2)) (q (w 0xc04380e11ad1 0x2d4020891a816b 0x5445078735010e 0x10601380b30006) (w 0xc0a880db06e9 0xd8c5f883b88167 0x2d601380b3006a 0x3032029c0530005)))))) (q (q (q (q (q (w 0x2d4029894516f2 0x10439a8003010e 0x302a020c027006a 0x14e60780030706) (w 0xf409e83e3032d 0xaa412d83830676 0x704138403d8006 0x245c686875d0fe6)) (q (w 0xd460f8c0d1816 0xc043804100a6 0x1d8402d40b5804e 0x14e020805280b7) (w 0xc6b4805b1815 0x2d40298363006a 0x9c00180870082 0x13b415b82a48083))) (q (q (w 0x5ec19d80ab0d4e 0x14e00183910532 0x36c02589f505bd 0x2ae001855902a2) (w 0x14c05580b307a5 0xc0138035010e 0x2de444840ab8082 0x14c03b891b128a)) (q (w 0x21c020803504e6 0x14e0558003004e 0x2ae3ae83a9081d 0xf40558dfd1261) (w 0xc01380870082 0x1dc4a340b380a6 0x5b203bc2730156 0x2d600181690186)))) (q (q (q (w 0xd402980b300ed 0x1040138003010e 0x164a029d0550083 0x1ffc52f86d306de) (w 0x276c77a8cb50f3e 0x20d444f81d114c6 0xf3c4d082a903fa 0x1564029862b057e)) (q (w 0x9c0208003010e 0x24a4602889e80a7 0x14e013804100a6 0x227c5bc805b134d) (w 0x14c49f80e11252 0x21c0208d75057e 0x10600180270ab2 0xc0a880db02f9))) (q (q (w 0xeec0b5405385e2 0x303c03bc2a9028a 0x14c2a08a6d0106 0x20c03b40b38006) (w 0x441fc40bf88fa 0xf41fc40118166 0x3441db8f128167 0x29b422683770106)) (q (w 0x14c2a0834b17b2 0x441c886270166 0x4632080410006 0x84c10b854515e9) (w 0x194192827304da 0xf449886f11d72 0x223a029c6270722 0x36c02986050086))))) (q (q (q (q (w 0x104204800302a2 0x112400880350c82 0x14e01e8c0f0087 0x14c2ea8311181d) (w 0x190402080030086 0x175c0fb40118022 0x39410a404383aa 0x14e5ca800302a2)) (q (w 0x445ca862b114a 0xd432080410812 0x3bc02940b38892 0x5445a580e50d1e) (w 0x307c029c0410006 0x190401a84090166 0x102059c0110892 0x2cc03180c10576))) (q (q (w 0xd22059c0110c82 0xc0a883470312 0x172c0ec8b888187 0xefc08082e30e82) (w 0x2aa4027809b0186 0x279408b8199014e 0x1cd419586410082 0x21c40598011082e)) (q (w 0x190402080b3082e 0x165441740118022 0xc4c48173062a 0x99c01f8506809f) (w 0x20ec529808d03f6 0x165400481d3016e 0x1bdc0418b4d0aa2 0x13c2a0817f017a)))) (q (q (q (w 0x4406b81190182 0xfe32080410006 0x86c6d786650249 0xf6c3168f2f0cfa) (w 0x34c32080410b42 0x5ca01fc163007e 0xc08c81f1005a 0x13c01f818e809f)) (q (w 0x229201fc01101ae 0xd1c1a4802f0152 0xcac001815101b6 0x13e4bc86410082) (w 0xa9c2358bf1180d 0xd8c02783bd1966 0xc4a281191362 0x13e01f80350022))) (q (q (w 0x2363c587a50d2d 0x26e19581370185 0xc0a88d5106ad 0xcac1a48347005e) (w 0x10c42ce8472814f 0xb8405385d71c6e 0x1f1c04d89e51636 0xd24638802f011a)) (q (w 0xc0a880db068e 0xbe02080e50656 0x54406d80a91121 0xfc49b80410006) (w 0x2c6a046c0110c82 0x2a609a89e714ba 0x250404680011122 0xd401783c707b2)))))))) (q (q (q (q (q (q (q (w 0x13c3208011007e 0x175c6a880a88003 0x2d2046c0410656 0x234510822d022e) (w 0xf6402080e50656 0xfc01a802f078e 0x46402786410022 0x21fa017c0030002)) (q (w 0x401789ad03d2 0xfc001804f01ca 0x246a000c6410082 0x4400089470706) (w 0x844607402f8006 0xbc2ac803d1262 0x54c06b402f8002 0x44000802f07f2))) (q (q (w 0x12cc26480ec8003 0x7ac29280711da6 0xc0a880db19ae 0x1ec43cc87b31812) (w 0x4746a188051b52 0x89449b80310baa 0x3946d480a703ea 0xc0a880db128a)) (q (w 0x20141958d51006a 0x11a2017c0410baa 0x288420583bd04ea 0x175407289bb014e) (w 0xc600181191812 0x441b1802f07a6 0xd432080410002 0x17541aa891a805f)))) (q (q (q (w 0x283c32080410002 0xc0a88011005e 0x17541048468807b 0x283c32080410002) (w 0xbc13a81510022 0xfe01e800303e2 0x140417c84590d99 0x95c32a8e810a1a)) (q (w 0xfc120828b0d52 0xbc507855910da 0x9d400181510022 0x3e4141403f807a) (w 0x283c13a803f0676 0xc0a88011005e 0x1040008ddb007a 0xd401780590c82))) (q (q (w 0x19041fe8040805f 0x3b5201ec0010022 0x464017808b1526 0xa5c146403f8006) (w 0x9d40018119007e 0x27345108863007a 0xf400086410082 0x7c4016403d8006)) (q (w 0x10454f803c807f 0xf600086ff0c82 0x15442ca8f791121 0x15044378a6d0106) (w 0xc4a2893901e2 0x400886410082 0x261a027c03d005e 0xc04481f1005a))))) (q (q (q (q (w 0x1f0c0418d1c805b 0x15040bf807d01ce 0xb4441804d0eca 0xf4017800304ea) (w 0xb8c0ba402d809e 0x29d42cf8c91009b 0x31647bc81c9159e 0x36c4b688990852)) (q (w 0x166020800302a2 0x1f43e180e71a39 0x20c2a082750eca 0xbc016805902fe) (w 0xc02786410002 0x31640268ace80e3 0x22946488d490852 0x36c623807112f2))) (q (q (w 0x1040bf805d02a2 0x1640c280030232 0xbc01e804f005a 0x246a016c6410002) (w 0x28201ec939017e 0x22646c9887703e2 0x432080411246 0x44017802d007a)) (q (w 0xfc436404d8006 0x20c03b888f1b26 0x1904020804d02fe 0xbc016803d0002) (w 0x2b22000c0030022 0xf419d80dd0116 0xc008802f005a 0xbc016892304b6)))) (q (q (q (w 0xf8c660828e809b 0x2405b813f04ea 0x1dc49785530aa2 0x15040bf834b0106) (w 0x283c3208001009a 0xbc016803d02a2 0x24fa000c0030022 0xc1a008c00100a6)) (q (w 0x17343d987d901da 0x29c2068f110ba6 0x8547a883cf04fa 0xc0a880db1aa6) (w 0x455280e50656 0xb601a84090022 0x44016895714cd 0x312c01a84090656))) (q (q (w 0xc9a008c0350002 0x1040008aa5180a 0x7a443e40118022 0xc4d289a701ca) (w 0xb601a86610002 0xb44bd81e910e9 0x4625800301ca 0x29ea016c011006a)) (q (w 0x1004000800300b6 0xc01a8011005a 0x19840b1401186c6 0x4008802d883e) (w 0xd4c07c80b48023 0x4552402f8006 0x35f4232844e807b 0x227c0ea8cc313b6)))))) (q (q (q (q (q (w 0x36c4d0804112e6 0xf3c000800302a2 0x19840218896809b 0xc0a880db0812) (w 0xf402683cf006a 0x6481d80fa8087 0x4b46b085ab1f62 0x14a41c940198552)) (q (w 0xd4418b81610c2a 0x64692822f046e 0x29ec3ae82a9005e 0x100482a81710cc2) (w 0xc01e804d0086 0x462580110002 0x40b84019806a 0x1ba008c0110087))) (q (q (w 0xe3c12383e3003e 0x4482a8a7b04ea 0xc00c81190002 0x5c2008c001005a) (w 0x440008aa51b92 0x7e5bc83268033 0x400c81710082 0xd40008c4b0022)) (q (w 0x401881708033 0x10400f87d2805b 0x312c00c8011005a 0x24fa00cc0350002) (w 0xca00fc001009a 0x400f8aa50cc2 0x7c4017401f8022 0x227c6c98d35005b)))) (q (q (q (w 0xbe00182a90002 0x225c6c9802d10e9 0xc154802f0cc2 0x4400f80e10802) (w 0xd462580030032 0x410540118002 0xdd449f40118022 0xc0a880db1252)) (q (w 0xc0868d348033 0x7e33080110002 0x7a016cd551349 0xc0cc802d0332) (w 0x25ba00fc0110002 0x9c330897902ca 0x6c40088559003e 0x7c0138661112e))) (q (q (w 0xf402180110ab2 0x105c3228be4803f 0x7c0008ad90032 0x4552800102e2) (w 0x44012800114f6 0x4401f80028033 0x40cd8c4a803f 0x7c431402d8032)) (q (w 0x640168ddb139a 0x44012800114f6 0x19840c0896e803f 0xc0088559004e) (w 0x40b88019003e 0x27c12c81a88033 0x1bec15480011366 0x440018019028a))))) (q (q (q (q (w 0x15045e78ba08003 0x4600181430002 0x1bc11e80d11f71 0x189c00180110212) (w 0x45d0891f01aa 0x6601a88a48023 0x14242868b2d03fd 0x33ac75c852d04be)) (q (w 0x28aa00fc6a50fd6 0x9e00086690022 0x4334801112d9 0x13cc0028080805b) (w 0x1be4328849d0922 0x444e68a7d1242 0x17545d086270cc6 0xb4738869b1b52))) (q (q (w 0x4334802712f2 0x160008669112e 0x7c490809b1635 0x2c5443a882d03de) (w 0x24dc12283cf0046 0x144bd821119d6 0xb400880db1742 0x4334802712f2)) (q (w 0x448f800302a2 0x25ec5bc8896800b 0x9c4bc8ba10056 0x100401680010cd2) (w 0x247c0018011000a 0x2f9c016401f8002 0x7c490800f126e 0xac4bd802712f2)))) (q (q (q (w 0x4400284011742 0x225c00180010cd2 0x448f80010cd2 0xf144de827e8003) (w 0x15040858233057a 0x1ba001c001072e 0x1bdc536849f075e 0x145d08002800b)) (q (w 0xe5c4b385670012 0x387a008c0010a82 0x3ca00fc00107fe 0x259c01a8a2b0cd2) (w 0x118a008c0010022 0xbcc7dc82130002 0x189c1a180d5064a 0x312c013c0010dee))) (q (q (w 0xb64bc8669130e 0xbe025823b1895 0x1564008885f1d7a 0x228a018c001005a) (w 0x1bc41c881270a8a 0xf600080651d72 0x180c33082bf0cd2 0xb42ac801110be)) (q (w 0xbc4bc80311362 0xc6000802d0ab2 0x25e43308155057d 0x217c01684170ab2) (w 0x2ac625403f8022 0xfc4d880311326 0x40168559005e 0xc626c806e805f))))))) (q (q (q (q (q (q (w 0xbc4a2855900f5 0xd7a016c001005a 0xbe00087310a9a 0x2a9420b806b089d) (w 0xef400f8027015a 0x1b8c375802f1202 0x8cc34383651c8a 0x940138a7b0002)) (q (w 0x2a2a008c02d0022 0x5c400082ad06ce 0x1bac246802f04d2 0x39141b286dd0dc6) (w 0x41198687004e 0x28ac008c02d0022 0x198415f401f805a 0xb400882331c7e))) (q (q (w 0x8e2008c001003e 0x440168ba10002 0x28ac3348010803f 0x163a008c01f005a) (w 0x13bc00d806f0b02 0xc2b38397137a 0xc3c001c10b057a 0x6e1198027062e)) (q (w 0x7e00080f310a5 0xe00082330005 0x6e000801b003d 0xe00080c50005) (w 0xa241478201011d 0x1da41b48841050e 0xc119802704ea 0x101a001c0010522)))) (q (q (q (w 0xcdc00082551782 0x7e55e836106ba 0x4438b810b057a 0xbe000802d8466) (w 0x440178dc91095 0x1840b5402f8036 0xb1c0378085050a 0x293419b8407091a)) (q (w 0x2f2c1ae82cd09de 0x1c5c08582bd06c2 0xfe00082330022 0xb5c46183e90425) (w 0x19ec1ea8081107a 0x36bc139867d1d96 0x26ec33085e510b2 0x1bfc4288be519d2))) (q (q (w 0x420b80110466 0xbc21e803f1096 0x1fba017c01b0ab2 0x6c01780010122) (w 0x3440028fb88037 0x293c2a08a6d00de 0x4445d08001072e 0x19a4019402f8036)) (q (w 0x6c0178fed0022 0x2022017c01b1012 0x6c01780010122 0x15c0ce80308037) (w 0x9d44208287051e 0xb2017c0010466 0x58a016c0010122 0x2e5444b40318cd2))))) (q (q (q (q (w 0xc40008091126e 0xb4334801b005a 0x25ec0158ba08067 0x21c33480310ab2) (w 0xb400d80310066 0x21545ca883e8057 0x6c430802510a6 0x52c017402d8056)) (q (w 0x4015802d1096 0x2184055830e805b 0x6e015801b005a 0x6c334802b10a1) (w 0x58c057896e8037 0x3fc1ae402b8022 0xa44063402d8672 0xc6013898c805f))) (q (q (w 0xa4406383451d51 0xce6d789390cfa 0x33a466980971d59 0xd8c003841703ce) (w 0xb0c3d8403f8dfe 0xb5c2d080e90792 0x31c1448d3512c2 0xfc552829104ea)) (q (w 0xd8c00380271342 0x4437f823302a2 0x198401880010cc2 0x260401f80328063) (w 0x1984018898312fa 0x6c01580110466 0xf44c440318002 0xc4330841f004e)))) (q (q (q (w 0xba015c01b0056 0xec4049402f8002 0xc60948363000e 0x4460481ed1136) (w 0x444ba80508067 0x1f6a01fc01b0056 0x4c112853d0ce2 0x56c3e8806d0666)) (q (w 0x8c6f4851f10d6 0xd8c003866103ce 0x4e00081290732 0x15644a3803d1549) (w 0x4e00880330026 0x273c1b580df1779 0xa3c1438067048a 0xa44094823304ea))) (q (q (w 0xfc00980238002 0x692009c01b0056 0xcc0098995007a 0x4e01585590036) (w 0x21d4015cbed0161 0x25b40b1875b082e 0xce00080110e2e 0xcc4b68003126d)) (q (w 0x18c0c1403386c6 0x19ec16b8080807b 0x36bc139867d0426 0x1d6c46183e91302) (w 0xfe00082330022 0xfc43b80271a69 0x257c67484ff0cc2 0xf437f84171bae)))))) (q (q (q (q (q (w 0x302013c0110066 0x308c1ea80b1082e 0x2a92013c011004e 0x180c01380690316) (w 0x32013c01b0026 0x4c1b180270006 0x8c4ba81788007 0x3600883630e2e)) (q (w 0x19bc19884970735 0x64c5918ce906da 0x1bfc330841712be 0x2ac21b40278252) (w 0x340138661114e 0x105458140278022 0x440138c23039a 0x9ec02f8212804f))) (q (q (w 0x3e240c6886e8067 0xcdc1af80df1186 0xef4300806f0066 0x19f42058ea91d96) (w 0x36bc1c8827302aa 0x8cc0088661127e 0x2ac55240338002 0x8c0138033128e)) (q (w 0x4c00d8003001a 0x36000802c8007 0x1c5c33489750909 0x25b2009c01106c6) (w 0x443a896f0eb6 0x6c00980028047 0xb0c26d81a68027 0x58c0c38022804f)))) (q (q (q (w 0x311c0138ea8805b 0x1bfc65d85a11056 0x18d455d882c804f 0x25bc44b8d610242) (w 0x2e8406a802d004e 0x24dc1b180070c56 0xce008896d02c6 0xcc01681c3112d)) (q (w 0x4c001801b0cd2 0xb660488968037 0xc630181ed0061 0x6c00186690059) (w 0x24dc1088ba0805b 0xc334855912f6 0xe016801b0026 0x36a42cb866102e9))) (q (q (w 0x39c4557860d10d6 0x7a009c6ff0baa 0x1c5c085809114b2 0x6e00082330022) (w 0x6c424823b061d 0xc4f4801b8002 0x411d8ba0803f 0x6e001801f0036)) (q (w 0x24ac003802f0809 0xc1fc8233124a 0x76c013401f8002 0x18ac1fc801f10da) (w 0x249400d80070022 0x4c4447401f8006 0x249400d801f1242 0x6e00189e90006))))) (q (q (q (q (w 0x1aa41de89d306bd 0x19f41098ecb04ae 0x18ac49483f704e6 0x8cc46183e90022) (w 0x9d412e401f8002 0x180448d82490522 0x3b2c00f83bd17d2 0xe44055867d1262)) (q (w 0x2484330817107ee 0xc38b862b0466 0x27a4000801b0022 0xdfc5bb40038006) (w 0x9641568287032e 0x34251806f0002 0xcd411982ad063a 0xc11d8ba10002))) (q (q (w 0x24449c40038002 0xd62008c00110a6 0x41ae401b8002 0x9e000835a803f) (w 0xd7a016c00107dd 0x41b040338002 0x10600088c2807f 0x44a021c00101fd)) (q (w 0x419a404d8002 0x1460008336809f 0x284a029c00107d5 0x410c40578002) (w 0x16e0008a4e80b3 0x9a202ec0011501 0x43f0405f8002 0x18e000865880c3)))) (q (q (q (w 0x1a42032c0010529 0x457d40698002 0x1b6000856680d7 0x2e92038c001135d) (w 0x417440778002 0x206000875a80fb 0x2afa041c0011479 0x448940898002)) (q (w 0x23e000819c811b 0x2f5a049c00117a5 0x43df40978002 0x276000809c8137) (w 0x33a03dc00100f5 0x4587409f8002 0x29e00089f68143 0xfc2054c0010215))) (q (q (w 0x40f140ab8002 0x2460008090815b 0xa42057c0010579 0x401b40b18002) (w 0x28e00080a2806f 0x72059c0010461 0x4156401d8002 0x2de000822a816b)) (q (w 0x98a05ec001020d 0x407b40bf8002 0x30e00083e48183 0x522062c0010715) (w 0x409c40c78002 0x33600083888197 0x119a067c00108d9 0x420940d18002))))))))) (q (q (q (q (q (q (q (w 0x34e095855e8003 0x84a013c0ab004d 0x43c4bc405180a2 0x215404381948157) (w 0x35620a8c34810f 0x81c019852d0159 0x541da826b0dc2 0x342c01d805b008a)) (q (w 0x2a42a0806d0012 0x14b436240158006 0x1c9c39482070d5e 0x2f4019c16f00be) (w 0x2a42a08d0b0126 0xee001806d0012 0x342c04d80930065 0x2401d80150286))) (q (q (w 0xc2a080a900da 0xc18f902e802b 0x1b405785951ad2 0x216c08a40338006) (w 0x1c019803b9096 0x1160d1816e8067 0x15046858093017a 0x16e001806d0152)) (q (w 0x2b60368595063d 0x16540568e2710c5 0x24c02240ad80da 0x2e8453680050136) (w 0x2a42a081f300b6 0x3de4437404580da 0x27402280ad1122 0x81a022c06d0b2a)))) (q (q (q (w 0x5bc28186cb0626 0x24c44380530e52 0x1a9c24f80010136 0x5437b8a6d000a) (w 0x1b40228e5d0012 0xcc01d85410152 0x40c49c4001800e 0x221a000c0070002)) (q (w 0x16b40f9898d093e 0x1f7c2e5867f10f2 0x26ec7548c231936 0x1b42ca84170dfe) (w 0x12004c0031316 0x198c069898d0052 0x342a002c417131e 0x1eb400280af017a))) (q (q (w 0xef41e883c118c6 0x33e443c89b501aa 0x1b4004809d01e2 0x226c4c785410152) (w 0x24944be893b10aa 0x600180070002 0x1c519892b0c09 0x2242002c003181a)) (q (w 0x4002891b1466 0x140f0893a800b 0x29e475d40018002 0xf0c03f84510836) (w 0x147c65e86751976 0x1a403740058dfe 0x1444b40098106 0x247c302889d006e))))) (q (q (q (q (w 0xc00e836305e2 0x16540358550800b 0x224c48f8d17018e 0xc00e8541000a) (w 0x10c026806e800b 0x134059801e802b 0x160028000803f 0xbc4002894d02f9)) (q (w 0x232002c00106c6 0x7c0378043028e 0x1bec02780b5018e 0xc0028c188053) (w 0xce48f8028800b 0xc00080051272 0xc0488df68003 0xde059803e800b))) (q (q (w 0x1bec06380cb0011 0xda004c0b1009e 0x303201bc06f009a 0x2460780031466) (w 0xee00080050006 0x712013c041004d 0x9c43c809500ce 0x36443b78329048a)) (q (w 0xfe04888550162 0xda021c0031829 0xfc44d40378106 0x401d8009124a) (w 0x24001891e8013 0x2410f80108013 0x5a008c0010892 0x6f4491403b8cca)))) (q (q (q (w 0x600080090022 0x2600080350139 0xa2c061805100c9 0x37240018d688023) (w 0x29201fc0090002 0xfc01885591d7a 0x19844b8403f8002 0x1ba022c65d0006)) (q (w 0x28c37c80cd0182 0xc0578997124e 0x1460018c0e809b 0x19947d8807712e5) (w 0x14402780cd00ca 0x17463f4053815e 0x21b443e804f04b6 0x1c5c054804d00a6))) (q (q (w 0x13605785d51b96 0x13c05a826106f1 0x2164424825b0df2 0xc6b48045009a) (w 0x2601f80010012 0x13632080351895 0x2d40268355057d 0x1362ea85590096)) (q (w 0x94c12c805f006d 0xfc0264053816a 0x19d4830404d8002 0x246c49381e70cba) (w 0x16e00186ff0baa 0x4c1e185970fc5 0x7b465d800b0c22 0x17540f38aaf0236)))))) (q (q (q (q (q (w 0x792005c6ff0002 0x16c005800114ce 0x1340008009007e 0x401a8d868013) (w 0x4e01a89448017 0x262005c00b0011 0x1bfc5578da90602 0x57c490403f8baa)) (q (w 0x112c4938ecb0cea 0x32bc557803f003a 0x37240f68da91376 0x36c37f80010baa) (w 0x2c0048b870006 0x7b401f404d8006 0x2e1c0f380010236 0xc0058009009a))) (q (q (w 0x156401a807a8013 0x342a005c0010012 0x9e01380b30dda 0x2c00080310009) (w 0xec06840058012 0xc60018449019e 0x2c40178041004d 0xc6b140278006)) (q (w 0x5c00085d51616 0xc401380510012 0x247c0058009000a 0x8844ce40058006) (w 0x3aac21e40098006 0x4002893b0ab2 0x141ee80008017 0x401d89248003)))) (q (q (q (w 0xc00580051316 0x25c433480748003 0xc4ce80030002 0x142ac8008800b) (w 0x2a40538642800b 0x265c005c0030a82 0x25fc0008857008a 0x172c4ee40178006)) (q (w 0x15040318d15113a 0x1bdc001815106c6 0x5c4bf8045132e 0x112401940178006) (w 0x25fc00b89270006 0x19a401c402f8006 0x249c017893d001e 0x265c000897f002e))) (q (q (w 0x398400bc003008a 0x2f9c44e402f8006 0x5c0678005800a 0x1400b40318006) (w 0x1e422240058006 0x80443d889d1066 0x249c007807d013e 0x4002893d005e)) (q (w 0x1600180170062 0x112406480a10091 0xb3200bc6670006 0x204429802f815e) (w 0xce0018df68063 0x308c43e800b10ed 0x4018865d0066 0x2264005889e8063))))) (q (q (q (q (w 0x197401880330002 0x40028017013a 0xf9a005c0050cce 0xc22480510052) (w 0x2e002800b0cce 0x2c00180911ad1 0xb422380be8017 0x2e0058032802f)) (q (w 0x4332814d12f1 0x11240058151000a 0x8a016c0050cce 0x1c5c33280810056) (w 0x43018417005a 0x303a011c00b000a 0x112401186670052 0x2aa011c003000a))) (q (q (w 0xb3c606402b8c06 0x5c34c869b0056 0x2ec3b480b904ea 0xc1b180010e6a) (w 0x1432e86650cce 0x1ca005c0230016 0x4011800b0cca 0x2e00183e7000a)) (q (w 0x114403382fb0505 0xdf408b801d02b6 0x1be412d83790816 0x12a011c04f016a) (w 0xae2ac888f17ce 0x2745f380031819 0xcc0488d69006a 0x30a2016c0030016)))) (q (q (q (w 0x105c22e82650c96 0x3f84002802b0e9e 0x327c48d402b8016 0x388c01580188063) (w 0x2c400cc00b0062 0x227a015c02d016a 0x112400c80230cba 0xc6002800b1c46)) (q (w 0x180c06c807b0025 0x16423540138ab2 0x2f9444f840b0d52 0x197434c869b1856) (w 0x643b48275002e 0x1400580010e6a 0x31200bc0030e2e 0x224444f87690df2))) (q (q (w 0x17a41aa893e8033 0x19743328019001e 0x140058001002e 0xac01880130062) (w 0x199c016800b0002 0x2cc1b94001800a 0x2e0658036800b 0x262c1668c2310f5)) (q (w 0xc0578125172a 0x94004889d0002 0x215c0008003133e 0x1eac44e400f8006) (w 0x2400780031332 0x1c493899f004a 0x2182003c0010006 0x3e0008853004a))))))) (q (q (q (q (q (w 0x1c2003c65d000d 0x14c00f89891592 0x405a804f0052 0x27401a809d001e) (w 0x1bc0308b34801f 0x964032808f0027 0x218437a837904a6 0x13c05a801f04c2)) (q (w 0xc6404640178002 0x5c0548097070e 0x405a804f003e 0x18a4224800f002f) (w 0x6600180070c82 0x1124014865d0011 0x11041284009800e 0xa637a80b5009e))) (q (q (w 0x40fa009c0150025 0x4a00ac0030002 0x2c4402e40138dea 0x9641be8379022e) (w 0x1bd401480650026 0x7c0048717002a 0x13c32086290892 0x64003801d016a)) (q (w 0xdcc02b40078006 0xde402a8d25016e 0x194009825906fa 0x1bd405a804f003e) (w 0x460540098052 0x941f340138006 0xfb200ac0030026 0x2bc008808b010a)))) (q (q (q (w 0x1c44f80030152 0xc6b28015172a 0x21c0178d648023 0x37dc00080030022) (w 0x460018c0f0006 0xd404e8c231819 0x303c00a80110006 0x401e40118006)) (q (w 0x4c01289230022 0x89c2e582f4802b 0x1c21b80198252 0x303c00880150026) (w 0x18a400b40118006 0x1405e40158006 0x31fc13083870116 0x3c00a825b11f6))) (q (q (w 0x1600080b5009e 0x43148009134d 0x1c00280230006 0xdca002c0110892) (w 0x3400d806f00aa 0x24da003c0b5009e 0x244428400d800a 0x248400c9054801f)) (q (w 0x94023800d001e 0x400180050026 0xc0028b06801b 0x9427b8046801f) (w 0x9c33280010006 0x11c01a800f00f6 0x40098005004a 0x8482a4001801a))))) (q (q (w 0xc009875f0086 0x6000800d001e 0xdf477980b7000d 0x1bd4002825b18fe) (w 0x1605a804f003e 0x18a400480890015 0x405a86f5000a 0xc48f80030026)) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h52 h58 h59 h60 h64 h79 h100 h106 h108 h120 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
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
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2728273 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3813,(R u1 Z3 1),(R u1 Z3 1)⟩,Z823,Z1546,(R Z2434 u79 79)⟩,⟨⟨Z172,Z3956,Z172,Z172⟩,Z1027,(R u101 (R u65 Z1698 65) 101),Z2771⟩,⟨⟨Z496,Z4034,Z496,Z496⟩,Z1193,(R u101 Z1985 101),(R u57 Z3111 57)⟩,⟨⟨(R Z669 u69 69),Z4126,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1393,(R u101 Z2304 101),Z3352⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3900,(R u65 Z27 65),(R u65 Z27 65)⟩,Z898,Z1566,(R Z2486 u108 108)⟩,⟨⟨(R Z296 u69 69),(R Z3975 u79 79),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 (R Z1059 u5 5) 21),Z1809,Z2826⟩,⟨⟨Z518,(R Z4053 u100 100),Z518,Z518⟩,Z1225,Z2024,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨⟨Z709,Z4148,Z709,Z709⟩,Z1447,Z2345,Z3495⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3920,(R u65 Z69 65),(R u65 Z69 65)⟩,Z932,Z1597,Z2594⟩,⟨⟨Z402,(R Z3993 u100 100),Z402,Z402⟩,(R u21 Z1083 21),(R u37 (R Z1888 u5 5) 37),(R u120 Z2899 120)⟩,⟨⟨Z546,Z4073,Z546,Z546⟩,Z1282,(R u121 (R u106 Z2093 106) 121),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z777,Z1503,(R u106 Z2372 106),Z3603⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3939,(R u65 Z128 65),(R u65 Z128 65)⟩,Z981,Z1644,(R u60 (R u52 Z2655 52) 60)⟩,⟨⟨Z460,Z4015,Z460,Z460⟩,(R u21 Z1140 21),(R u37 Z1913 37),(R u121 Z2938 121)⟩,⟨⟨Z602,Z4093,Z602,Z602⟩,(R Z1340 u122 122),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3300⟩,⟨Z793,Z1524,Z2395,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3821,(R u1 Z9 1),(R u1 Z9 1)⟩,Z830,Z1551,Z2450⟩,⟨⟨Z179,(R Z3962 u79 79),Z179,Z179⟩,(R Z1038 u116 116),(R u106 Z1755 106),(R u120 Z2791 120)⟩,⟨⟨(R u106 Z500 106),(R Z4038 u100 100),(R u106 Z500 106),(R u106 Z500 106)⟩,Z1213,(R u101 Z1995 101),Z3129⟩,⟨⟨Z683,Z4132,Z683,Z683⟩,Z1425,(R u101 Z2313 101),Z3412⟩⟩,⟨⟨⟨Z35,Z3904,Z35,Z35⟩,Z906,Z1572,Z2537⟩,⟨⟨(R Z323 u5 5),Z3981,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1064 85),(R Z1814 u100 100),(R u120 Z2839 120)⟩,⟨⟨Z522,Z4058,Z522,Z522⟩,Z1235,(R u120 Z2045 120),Z3204⟩,⟨⟨Z720,Z4158,Z720,Z720⟩,(R Z1470 u157 157),(R u106 Z2356 106),Z3517⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3924,(R u1 Z90 1),(R u1 Z90 1)⟩,Z944,Z1606,Z2610⟩,⟨⟨(R u1 Z408 1),Z3999,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1106 85),(R u101 Z1892 101),(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨Z558,(R Z4079 u100 100),Z558,Z558⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u121 Z2106 121),Z3257⟩,⟨Z781,Z1510,Z2379,Z3610⟩⟩,⟨⟨⟨Z146,Z3943,Z146,Z146⟩,Z988,Z1653,(R u60 (R u52 Z2667 52) 60)⟩,⟨⟨Z471,Z4019,Z471,Z471⟩,(R u85 Z1157 85),(R u101 Z1936 101),(R u121 Z2942 121)⟩,⟨⟨(R Z614 u108 108),Z4101,(R Z614 u108 108),(R Z614 u108 108)⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2211,(R u120 Z3310 120)⟩,⟨Z797,Z1532,Z2401,Z3701⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3854,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u21 (R u1 Z849 1) 21),Z1557,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨(R Z190 u100 100),(R Z3966 u79 79),(R Z190 u100 100),(R Z190 u100 100)⟩,(R u21 Z1045 21),Z1765,(R u120 Z2795 120)⟩,⟨⟨(R u106 Z504 106),Z4043,(R u106 Z504 106),(R u106 Z504 106)⟩,(R u120 Z1217 120),(R u101 Z1999 101),(R u121 Z3143 121)⟩,⟨⟨(R Z692 u142 142),Z4136,(R Z692 u142 142),(R Z692 u142 142)⟩,Z1432,(R u101 Z2322 101),Z3420⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3909,(R u1 Z44 1),(R u1 Z44 1)⟩,Z923,Z1577,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z359,Z3985,Z359,Z359⟩,(R u85 Z1069 85),(R u52 Z1837 52),Z2849⟩,⟨⟨Z529,Z4064,Z529,Z529⟩,(R u57 Z1248 57),Z2052,(R Z3209 u122 122)⟩,⟨⟨Z731,Z4167,Z731,Z731⟩,(R u85 Z1482 85),(R u106 Z2362 106),Z3524⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3928 u100 100),(R u1 Z104 1),(R u1 Z104 1)⟩,Z959,(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2641 u116 116)⟩,⟨⟨(R u65 Z440 65),Z4003,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1110 85),(R u101 Z1898 101),(R u57 Z2924 57)⟩,⟨⟨Z565,Z4085,Z565,Z565⟩,Z1319,(R (R (R u106 Z2166 106) u108 108) u122 122),Z3261⟩,⟨Z785,Z1514,Z2386,Z3645⟩⟩,⟨⟨⟨Z154,Z3947,Z154,Z154⟩,Z995,Z1657,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R Z483 u42 42),Z4024,(R Z483 u42 42),(R Z483 u42 42)⟩,(R u85 Z1168 85),Z1957,(R u121 Z3036 121)⟩,⟨⟨Z618,(R Z4106 u100 100),Z618,Z618⟩,Z1375,(R Z2219 u108 108),Z3319⟩,⟨Z815,Z1538,Z2411,Z3747⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3895,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 (R u65 Z875 65) 85),Z1561,(R Z2482 u108 108)⟩,⟨⟨Z287,(R Z3971 u79 79),Z287,Z287⟩,(R u21 Z1050 21),Z1782,Z2804⟩,⟨⟨Z513,Z4049,Z513,Z513⟩,(R u120 Z1221 120),Z2016,Z3168⟩,⟨⟨Z700,Z4142,Z700,Z700⟩,(R Z1443 u124 124),Z2333,Z3473⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3916,(R u65 Z64 65),(R u65 Z64 65)⟩,Z927,Z1584,(R (R Z2589 u116 116) u122 122)⟩,⟨⟨(R Z375 u136 136),Z3989,(R Z375 u136 136),(R Z375 u136 136)⟩,(R u21 Z1077 21),(R u37 Z1875 37),(R u120 Z2887 120)⟩,⟨⟨Z533,Z4069,Z533,Z533⟩,(R u121 Z1271 121),Z2064,Z3231⟩,⟨(R Z746 u143 143),(R u85 Z1493 85),(R u106 Z2368 106),Z3547⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3933,(R u65 Z118 65),(R u65 Z118 65)⟩,Z970,Z1636,(R Z2645 u116 116)⟩,⟨⟨(R u65 Z449 65),Z4007,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u21 Z1130 21),(R u37 Z1907 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z4089,(R (R (R Z589 u28 28) u44 44) u140 140),(R (R (R Z589 u28 28) u44 44) u140 140)⟩,(R Z1336 u122 122),Z2170,Z3293⟩,⟨Z789,Z1518,Z2390,Z3663⟩⟩,⟨⟨⟨Z159,Z3952,Z159,Z159⟩,Z1016,(R u37 (R u1 Z1672 1) 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u106 Z489 106),Z4028,(R u106 Z489 106),(R u106 Z489 106)⟩,Z1180,(R u37 Z1961 37),(R u121 Z3040 121)⟩,⟨⟨Z651,(R Z4112 u100 100),Z651,Z651⟩,Z1389,(R u37 Z2278 37),Z3325⟩,⟨Z819,Z1542,Z2420,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3816,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z824 u79 79),Z1547,Z2435⟩,⟨⟨Z173,Z3959,Z173,Z173⟩,Z1029,(R u101 (R u65 Z1703 65) 101),(R Z2776 u56 56)⟩,⟨⟨Z497,Z4035,Z497,Z497⟩,Z1196,(R u101 Z1986 101),(R u57 Z3112 57)⟩,⟨⟨(R (R Z670 u69 69) u79 79),Z4127,(R (R Z670 u69 69) u79 79),(R (R Z670 u69 69) u79 79)⟩,Z1421,(R u101 Z2307 101),Z3375⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3901,(R u65 Z31 65),(R u65 Z31 65)⟩,Z900,Z1569,(R Z2487 u108 108)⟩,⟨⟨(R Z298 u69 69),(R Z3976 u79 79),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1060 85),Z1810,(R Z2829 u56 56)⟩,⟨⟨Z519,Z4055,Z519,Z519⟩,(R u120 Z1226 120),Z2026,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨⟨Z713,Z4149,Z713,Z713⟩,(R u21 Z1449 21),Z2349,Z3500⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3921,(R u65 Z70 65),(R u65 Z70 65)⟩,Z934,(R Z1600 u79 79),(R u52 Z2600 52)⟩,⟨⟨Z403,(R Z3994 u100 100),Z403,Z403⟩,(R u21 Z1085 21),(R u101 Z1889 101),(R u120 Z2901 120)⟩,⟨⟨Z547,Z4074,Z547,Z547⟩,Z1288,(R u121 (R u106 Z2096 106) 121),Z3240⟩,⟨Z778,Z1504,(R u106 Z2373 106),Z3606⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3940 u79 79),(R u65 Z129 65),(R u65 Z129 65)⟩,Z982,Z1645,(R u60 (R u52 Z2656 52) 60)⟩,⟨⟨Z462,Z4016,Z462,Z462⟩,(R u21 Z1142 21),(R u101 Z1932 101),(R u121 Z2939 121)⟩,⟨⟨Z603,Z4094,Z603,Z603⟩,Z1341,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u120 Z3304 120)⟩,⟨Z794,Z1527,Z2398,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3823,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u21 (R u1 Z836 1) 21),Z1553,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨Z181,(R Z3963 u79 79),Z181,Z181⟩,(R Z1039 u116 116),(R u106 Z1756 106),(R u120 Z2792 120)⟩,⟨⟨(R u106 Z501 106),Z4040,(R u106 Z501 106),(R u106 Z501 106)⟩,Z1214,(R u101 Z1996 101),(R u121 Z3132 121)⟩,⟨⟨Z684,Z4133,Z684,Z684⟩,Z1426,(R u101 Z2316 101),Z3415⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3905,(R u1 Z37 1),(R u1 Z37 1)⟩,Z920,Z1573,Z2541⟩,⟨⟨Z333,Z3982,Z333,Z333⟩,(R u85 Z1065 85),(R Z1815 u100 100),(R u120 Z2840 120)⟩,⟨⟨Z524,Z4059,Z524,Z524⟩,(R u57 Z1239 57),Z2046,(R Z3205 u122 122)⟩,⟨⟨Z721,Z4159,Z721,Z721⟩,(R u85 Z1475 85),Z2358,Z3519⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3925,(R u1 Z91 1),(R u1 Z91 1)⟩,Z945,Z1609,Z2613⟩,⟨⟨(R u1 Z415 1),Z4000,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u85 Z1107 85),(R u101 Z1894 101),(R u120 Z2909 120)⟩,⟨⟨(R Z559 u79 79),(R Z4080 u100 100),(R Z559 u79 79),(R Z559 u79 79)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u121 Z2109 121),Z3258⟩,⟨Z782,Z1511,Z2382,Z3611⟩⟩,⟨⟨⟨Z149,Z3944,Z149,Z149⟩,Z989,Z1654,Z2700⟩,⟨⟨Z473,Z4020,Z473,Z473⟩,(R u85 Z1159 85),(R u101 Z1937 101),(R u121 Z2943 121)⟩,⟨⟨(R Z615 u108 108),Z4102,(R Z615 u108 108),(R Z615 u108 108)⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2214,(R Z3313 u124 124)⟩,⟨Z798,Z1533,Z2402,Z3703⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3866,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 (R u65 Z862 65) 85),Z1558,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨Z258,(R Z3967 u79 79),Z258,Z258⟩,(R u21 Z1046 21),Z1770,Z2796⟩,⟨⟨(R u106 Z505 106),Z4044,(R u106 Z505 106),(R u106 Z505 106)⟩,(R u120 Z1218 120),(R u101 Z2000 101),(R u121 Z3144 121)⟩,⟨⟨(R Z693 u142 142),Z4139,(R Z693 u142 142),(R Z693 u142 142)⟩,Z1434,Z2325,Z3422⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3910,(R u1 Z45 1),(R u1 Z45 1)⟩,Z924,Z1579,Z2577⟩,⟨⟨Z360,Z3986,Z360,Z360⟩,(R u85 Z1073 85),(R (R Z1840 u44 44) u164 164),Z2850⟩,⟨⟨Z530,Z4065,Z530,Z530⟩,(R u57 Z1251 57),(R u120 Z2053 120),(R Z3210 u122 122)⟩,⟨Z734,(R u85 Z1487 85),Z2365,Z3525⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3930,(R u65 Z115 65),(R u65 Z115 65)⟩,Z967,(R (R (R Z1632 u28 28) u64 64) u160 160),(R Z2642 u116 116)⟩,⟨⟨(R u65 Z443 65),Z4004,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1111 85),(R u101 Z1901 101),(R u57 Z2925 57)⟩,⟨⟨Z566,Z4086,Z566,Z566⟩,Z1325,(R (R (R u106 Z2167 106) u108 108) u122 122),Z3262⟩,⟨Z786,Z1515,Z2387,Z3649⟩⟩,⟨⟨⟨Z155,Z3948,Z155,Z155⟩,(R u52 Z996 52),Z1658,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R Z484 u42 42),Z4025,(R Z484 u42 42),(R Z484 u42 42)⟩,(R u85 Z1169 85),Z1958,(R u121 Z3037 121)⟩,⟨⟨Z621,(R Z4107 u100 100),Z621,Z621⟩,Z1384,(R Z2220 u108 108),Z3321⟩,⟨Z816,Z1539,Z2413,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3896,(R u65 Z23 65),(R u65 Z23 65)⟩,Z883,Z1562,(R Z2483 u108 108)⟩,⟨⟨Z288,(R Z3972 u79 79),Z288,Z288⟩,(R u21 Z1052 21),Z1785,Z2806⟩,⟨⟨Z515,Z4050,Z515,Z515⟩,Z1222,Z2018,Z3178⟩,⟨⟨Z702,Z4143,Z702,Z702⟩,(R Z1444 u124 124),Z2339,Z3488⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3917,(R u65 Z65 65),(R u65 Z65 65)⟩,Z929,Z1586,(R (R Z2591 u116 116) u122 122)⟩,⟨⟨Z395,Z3990,Z395,Z395⟩,(R u21 Z1078 21),(R u37 Z1878 37),(R u120 Z2888 120)⟩,⟨⟨Z534,Z4070,Z534,Z534⟩,(R u121 Z1274 121),(R u57 Z2076 57),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R Z747 u143 143),Z1496,Z2369,Z3598⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3934,(R u65 Z125 65),(R u65 Z125 65)⟩,Z971,Z1640,Z2646⟩,⟨⟨(R u65 Z450 65),Z4008,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u21 Z1131 21),(R u37 Z1908 37),(R u121 Z2935 121)⟩,⟨⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z4090,(R (R (R Z590 u28 28) u44 44) u140 140),(R (R (R Z590 u28 28) u44 44) u140 140)⟩,(R Z1337 u122 122),Z2183,Z3294⟩,⟨Z790,Z1519,Z2391,Z3665⟩⟩,⟨⟨⟨Z160,Z3953,Z160,Z160⟩,Z1017,(R u37 (R u1 Z1677 1) 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z491,Z4029,Z491,Z491⟩,Z1182,(R u37 Z1969 37),(R u121 Z3041 121)⟩,⟨⟨(R (R Z665 u69 69) u79 79),(R Z4113 u100 100),(R (R Z665 u69 69) u79 79),(R (R Z665 u69 69) u79 79)⟩,Z1390,(R u37 Z2281 37),Z3327⟩,⟨Z820,Z1543,Z2425,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3817,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z825 u79 79),Z1548,Z2437⟩,⟨⟨Z175,Z3960,Z175,Z175⟩,Z1036,(R u101 (R u65 Z1704 65) 101),(R Z2777 u56 56)⟩,⟨⟨(R u106 Z498 106),Z4036,(R u106 Z498 106),(R u106 Z498 106)⟩,Z1199,(R u101 Z1987 101),(R u57 Z3117 57)⟩,⟨⟨Z671,Z4128,Z671,Z671⟩,Z1422,(R u101 Z2310 101),Z3378⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3902,(R u65 Z32 65),(R u65 Z32 65)⟩,Z901,Z1570,Z2511⟩,⟨⟨Z300,(R Z3979 u79 79),Z300,Z300⟩,(R u85 Z1061 85),Z1811,(R u120 Z2837 120)⟩,⟨⟨Z520,Z4056,Z520,Z520⟩,(R u120 Z1227 120),Z2029,Z3199⟩,⟨⟨Z718,Z4152,Z718,Z718⟩,(R u21 Z1452 21),(R Z2351 u42 42),Z3501⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3922,(R u65 Z71 65),(R u65 Z71 65)⟩,Z936,(R Z1603 u79 79),(R u52 Z2601 52)⟩,⟨⟨Z404,Z3997,Z404,Z404⟩,(R u85 Z1103 85),(R u101 Z1890 101),(R u120 (R Z2906 u116 116) 120)⟩,⟨⟨Z548,Z4077,Z548,Z548⟩,Z1296,(R u121 (R u106 Z2100 106) 121),Z3247⟩,⟨Z779,Z1506,(R u106 Z2374 106),Z3608⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3941,(R u65 Z130 65),(R u65 Z130 65)⟩,Z983,Z1646,(R u60 (R u52 Z2661 52) 60)⟩,⟨⟨Z465,Z4017,Z465,Z465⟩,(R u21 Z1144 21),(R u101 Z1933 101),(R u121 Z2940 121)⟩,⟨⟨Z612,Z4099,Z612,Z612⟩,Z1358,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u120 Z3305 120)⟩,⟨Z795,Z1529,Z2399,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3824,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u21 (R u1 Z842 1) 21),Z1554,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨Z184,(R Z3964 u79 79),Z184,Z184⟩,(R Z1040 u116 116),(R u106 Z1758 106),(R u120 Z2793 120)⟩,⟨⟨Z502,Z4041,Z502,Z502⟩,(R u120 Z1215 120),(R u101 Z1997 101),(R u121 Z3137 121)⟩,⟨⟨Z687,Z4134,Z687,Z687⟩,Z1428,(R u101 Z2317 101),Z3417⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3906 u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,Z921,Z1574,Z2548⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z3983,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u85 Z1066 85),(R u52 Z1824 52),(R u120 Z2841 120)⟩,⟨⟨Z525,Z4060,Z525,Z525⟩,(R u57 Z1242 57),(R u120 Z2047 120),(R Z3206 u122 122)⟩,⟨⟨Z722,Z4160,Z722,Z722⟩,(R u85 Z1478 85),Z2359,Z3521⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3926,(R u1 Z92 1),(R u1 Z92 1)⟩,Z954,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2632⟩,⟨⟨(R u65 Z434 65),Z4001,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1108 85),(R u101 Z1895 101),(R u120 (R Z2910 u116 116) 120)⟩,⟨⟨(R Z560 u79 79),Z4083,(R Z560 u79 79),(R Z560 u79 79)⟩,(R (R Z1313 u58 58) u154 154),(R u106 Z2161 106),Z3259⟩,⟨Z783,Z1512,Z2383,Z3612⟩⟩,⟨⟨⟨Z150,Z3945,Z150,Z150⟩,Z990,Z1655,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z476,Z4021,Z476,Z476⟩,(R u85 Z1166 85),(R u101 Z1938 101),(R u121 Z2944 121)⟩,⟨⟨(R Z616 u108 108),(R Z4104 u100 100),(R Z616 u108 108),(R Z616 u108 108)⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),(R Z2217 u108 108),Z3317⟩,⟨Z801,Z1536,Z2406,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3868,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 (R u65 Z868 65) 85),Z1559,Z2476⟩,⟨⟨(R Z270 u5 5),(R Z3968 u79 79),(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1048 21),Z1773,Z2797⟩,⟨⟨Z506,Z4045,Z506,Z506⟩,Z1219,Z2009,(R u121 Z3150 121)⟩,⟨⟨Z698,Z4140,Z698,Z698⟩,Z1437,Z2329,Z3424⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3911,(R u65 Z62 65),(R u65 Z62 65)⟩,Z925,Z1580,Z2586⟩,⟨⟨Z363,Z3987,Z363,Z363⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1873 37),Z2851⟩,⟨⟨Z531,Z4066,Z531,Z531⟩,(R u121 Z1265 121),(R u120 Z2057 120),Z3211⟩,⟨Z743,(R u85 Z1488 85),(R u106 Z2366 106),Z3545⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3931,(R u65 Z116 65),(R u65 Z116 65)⟩,Z968,Z1634,(R Z2643 u116 116)⟩,⟨⟨(R u65 Z446 65),Z4005,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1128,(R u101 (R Z1904 u69 69) 101),(R u57 Z2926 57)⟩,⟨⟨Z567,Z4087,Z567,Z567⟩,Z1328,(R (R u106 Z2168 106) u122 122),Z3263⟩,⟨Z787,Z1516,Z2388,Z3651⟩⟩,⟨⟨⟨Z156,(R Z3949 u100 100),Z156,Z156⟩,Z1001,Z1659,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z486,Z4026,Z486,Z486⟩,(R u85 Z1170 85),(R u37 Z1959 37),(R u121 Z3038 121)⟩,⟨⟨Z622,(R Z4108 u100 100),Z622,Z622⟩,Z1387,(R Z2221 u108 108),Z3322⟩,⟨Z817,Z1540,Z2414,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3897 u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,Z894,Z1563,(R Z2484 u108 108)⟩,⟨⟨Z290,(R Z3973 u79 79),Z290,Z290⟩,(R u21 Z1053 21),Z1788,Z2823⟩,⟨⟨Z516,Z4051,Z516,Z516⟩,(R u120 Z1223 120),Z2020,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨⟨Z703,Z4146,Z703,Z703⟩,(R Z1445 u124 124),Z2343,Z3489⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3918,(R u65 Z67 65),(R u65 Z67 65)⟩,Z930,Z1588,(R Z2592 u122 122)⟩,⟨⟨Z400,Z3991,Z400,Z400⟩,(R u21 Z1080 21),(R u37 Z1879 37),(R u120 Z2889 120)⟩,⟨⟨Z541,Z4071,Z541,Z541⟩,(R u121 Z1277 121),(R u57 Z2080 57),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R Z748 u143 143),Z1500,Z2370,Z3601⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3935,(R u65 Z126 65),(R u65 Z126 65)⟩,Z972,Z1642,(R u60 (R u52 Z2649 52) 60)⟩,⟨⟨Z455,Z4013,Z455,Z455⟩,(R u21 Z1132 21),(R u37 Z1910 37),(R u121 Z2936 121)⟩,⟨⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z4091,(R (R (R Z591 u28 28) u44 44) u140 140),(R (R (R Z591 u28 28) u44 44) u140 140)⟩,(R Z1338 u122 122),Z2185,(R u120 Z3298 120)⟩,⟨Z791,Z1520,Z2392,Z3666⟩⟩,⟨⟨⟨Z161,Z3954,Z161,Z161⟩,Z1018,(R u37 (R u1 Z1678 1) 37),Z2753⟩,⟨⟨(R u106 Z492 106),Z4032,(R u106 Z492 106),(R u106 Z492 106)⟩,Z1187,(R u37 Z1970 37),Z3105⟩,⟨⟨(R (R Z666 u69 69) u79 79),Z4124,(R (R Z666 u69 69) u79 79),(R (R Z666 u69 69) u79 79)⟩,Z1391,(R u37 Z2287 37),Z3328⟩,⟨Z821,Z1544,(R Z2430 u79 79),Z3769⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3820,(R u1 Z7 1),(R u1 Z7 1)⟩,(R Z827 u79 79),Z1550,Z2439⟩,⟨⟨Z178,(R Z3961 u79 79),Z178,Z178⟩,(R Z1037 u116 116),Z1712,(R u120 Z2790 120)⟩,⟨⟨Z499,Z4037,Z499,Z499⟩,(R Z1205 u56 56),(R u101 Z1988 101),(R u57 Z3118 57)⟩,⟨⟨Z672,Z4131,Z672,Z672⟩,Z1423,(R u101 Z2311 101),Z3384⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3903,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z903,Z1571,(R u121 Z2516 121)⟩,⟨⟨Z309,(R Z3980 u79 79),Z309,Z309⟩,(R u85 Z1062 85),(R Z1813 u100 100),(R u120 Z2838 120)⟩,⟨⟨Z521,Z4057,Z521,Z521⟩,(R u120 Z1228 120),(R Z2034 u56 56),Z3200⟩,⟨⟨Z719,Z4153,Z719,Z719⟩,(R u21 Z1456 21),(R Z2354 u42 42),Z3505⟩⟩,⟨⟨⟨Z88,Z3923,Z88,Z88⟩,Z941,(R Z1605 u79 79),(R u52 Z2604 52)⟩,⟨⟨Z405,Z3998,Z405,Z405⟩,(R u85 Z1104 85),(R u101 Z1891 101),(R u120 (R Z2907 u116 116) 120)⟩,⟨⟨Z554,Z4078,Z554,Z554⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u121 Z2102 121),Z3253⟩,⟨Z780,Z1507,Z2375,Z3609⟩⟩,⟨⟨⟨Z141,Z3942,Z141,Z141⟩,Z985,Z1648,(R u60 (R u52 Z2662 52) 60)⟩,⟨⟨Z470,Z4018,Z470,Z470⟩,(R u85 Z1156 85),(R u101 Z1934 101),(R u121 Z2941 121)⟩,⟨⟨(R Z613 u108 108),Z4100,(R Z613 u108 108),(R Z613 u108 108)⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R Z2196 u59 59) u171 171),Z3306⟩,⟨Z796,Z1530,Z2400,Z3697⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3825,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u21 (R u1 Z847 1) 21),Z1556,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R Z189 u100 100),(R Z3965 u79 79),(R Z189 u100 100),(R Z189 u100 100)⟩,(R Z1041 u116 116),(R Z1761 u100 100),(R u120 Z2794 120)⟩,⟨⟨(R u106 Z503 106),Z4042,(R u106 Z503 106),(R u106 Z503 106)⟩,Z1216,(R u101 Z1998 101),(R u121 Z3138 121)⟩,⟨⟨Z690,Z4135,Z690,Z690⟩,Z1431,(R u101 Z2320 101),Z3418⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3908,(R u1 Z43 1),(R u1 Z43 1)⟩,Z922,Z1575,(R u52 Z2554 52)⟩,⟨⟨Z353,Z3984,Z353,Z353⟩,(R u85 Z1068 85),Z1825,(R u120 Z2842 120)⟩,⟨⟨Z528,Z4063,Z528,Z528⟩,(R u57 Z1245 57),(R u120 Z2051 120),(R Z3207 u122 122)⟩,⟨⟨Z723,Z4161,Z723,Z723⟩,(R u85 Z1481 85),(R u106 Z2361 106),Z3522⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3927,(R u1 Z102 1),(R u1 Z102 1)⟩,Z956,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2639⟩,⟨⟨(R u65 Z437 65),Z4002,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1109 85),(R u101 Z1896 101),(R u120 (R Z2911 u116 116) 120)⟩,⟨⟨(R Z564 u79 79),Z4084,(R Z564 u79 79),(R Z564 u79 79)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R u106 Z2164 106) u108 108) u122 122),Z3260⟩,⟨Z784,Z1513,Z2385,Z3613⟩⟩,⟨⟨⟨Z152,Z3946,Z152,Z152⟩,Z992,Z1656,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R Z481 u42 42),(R Z4022 u100 100),(R Z481 u42 42),(R Z481 u42 42)⟩,(R u85 Z1167 85),(R u101 Z1939 101),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R Z617 u108 108),(R Z4105 u100 100),(R Z617 u108 108),(R Z617 u108 108)⟩,Z1373,(R Z2218 u108 108),Z3318⟩,⟨Z814,Z1537,Z2409,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3870,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 (R u65 Z873 65) 85),Z1560,Z2477⟩,⟨⟨Z284,(R (R Z3969 u79 79) u100 100),Z284,Z284⟩,(R u21 Z1049 21),Z1774,Z2798⟩,⟨⟨Z512,Z4048,Z512,Z512⟩,Z1220,Z2011,Z3158⟩,⟨⟨Z699,Z4141,Z699,Z699⟩,(R Z1442 u124 124),Z2332,Z3425⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3913,(R u65 Z63 65),(R u65 Z63 65)⟩,Z926,Z1583,(R (R Z2588 u116 116) u122 122)⟩,⟨⟨Z366,Z3988,Z366,Z366⟩,Z1076,(R u37 Z1874 37),Z2858⟩,⟨⟨Z532,(R Z4067 u100 100),Z532,Z532⟩,(R u121 Z1268 121),(R Z2059 u100 100),Z3227⟩,⟨(R Z745 u143 143),(R u85 Z1490 85),(R u106 Z2367 106),Z3546⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3932,(R u65 Z117 65),(R u65 Z117 65)⟩,Z969,Z1635,(R Z2644 u116 116)⟩,⟨⟨(R u65 Z447 65),Z4006,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1129,Z1905,(R u57 Z2928 57)⟩,⟨⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z4088,(R (R (R Z588 u28 28) u44 44) u140 140),(R (R (R Z588 u28 28) u44 44) u140 140)⟩,Z1331,(R (R (R u106 Z2169 106) u108 108) u122 122),(R u120 Z3292 120)⟩,⟨Z788,Z1517,Z2389,Z3661⟩⟩,⟨⟨⟨Z158,Z3951,Z158,Z158⟩,(R u52 Z1008 52),(R u37 (R u1 Z1666 1) 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z488,Z4027,Z488,Z488⟩,(R u85 Z1171 85),(R u37 Z1960 37),(R u121 Z3039 121)⟩,⟨⟨Z650,(R Z4109 u100 100),Z650,Z650⟩,Z1388,Z2222,Z3323⟩,⟨Z818,Z1541,Z2416,Z3755⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3899,(R u65 Z26 65),(R u65 Z26 65)⟩,Z897,Z1565,Z2485⟩,⟨⟨Z293,(R Z3974 u79 79),Z293,Z293⟩,(R u21 Z1057 21),Z1808,Z2824⟩,⟨⟨Z517,Z4052,Z517,Z517⟩,(R u120 Z1224 120),Z2022,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨⟨Z706,Z4147,Z706,Z706⟩,(R Z1446 u124 124),Z2344,Z3491⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3919 u79 79),(R u65 Z68 65),(R u65 Z68 65)⟩,Z931,Z1592,(R (R Z2593 u116 116) u122 122)⟩,⟨⟨Z401,Z3992,Z401,Z401⟩,(R u21 Z1081 21),(R u37 Z1882 37),(R u120 Z2895 120)⟩,⟨⟨Z542,Z4072,Z542,Z542⟩,(R u121 Z1280 121),(R Z2086 u42 42),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R Z749 u143 143),Z1501,Z2371,Z3602⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3938,(R u65 Z127 65),(R u65 Z127 65)⟩,Z980,Z1643,(R u52 Z2651 52)⟩,⟨⟨Z459,Z4014,Z459,Z459⟩,(R u21 Z1133 21),(R u37 Z1911 37),(R u121 Z2937 121)⟩,⟨⟨Z596,Z4092,Z596,Z596⟩,(R Z1339 u122 122),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u120 Z3299 120)⟩,⟨Z792,Z1521,Z2394,Z3668⟩⟩,⟨⟨⟨Z164,Z3955,Z164,Z164⟩,Z1020,(R u101 (R u65 Z1692 65) 101),Z2770⟩,⟨⟨(R u106 Z495 106),Z4033,(R u106 Z495 106),(R u106 Z495 106)⟩,Z1190,(R u37 Z1972 37),(R u57 Z3106 57)⟩,⟨⟨(R (R Z668 u69 69) u79 79),Z4125,(R (R Z668 u69 69) u79 79),(R (R Z668 u69 69) u79 79)⟩,Z1392,(R Z2299 u173 173),Z3351⟩,⟨Z822,Z1545,(R Z2432 u79 79),Z3810⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
