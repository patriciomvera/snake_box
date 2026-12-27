import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s2610841 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14362001443) (lf 57349) (lf 57349)) (lf 88859811120685952352403462) (lf 1044949476249731208) (lf 1728691)) (node (node (lf 92919001325701) (lf 117661971955796) (lf 92919001325701) (lf 92919001325701)) (lf 7449468967) (lf 1008921229187940496) (lf 3178765)) (node (lf 30238650343447) (lf 12416639145) (lf 139103053717709) (lf 3424585)) (node (lf 990895282853224602) (lf 581699) (lf 1612349146718330950) (lf 117657408552976))) (node (node (node (lf 2483101701) (lf 116559507521576) (lf 2483101701) (lf 2483101701)) (lf 57727112241161) (lf 100344827939109294114897932) (lf 16846119099)) (node (node (lf 112711552966797) (lf 138553901154406) (lf 112711552966797) (lf 112711552966797)) (lf 401453) (lf 14765695172) (lf 3424537)) (node (lf 118207768879239) (lf 16845856923) (lf 12913148743045081579550) (lf 3490135)) (node (lf 8191210140627843104918) (lf 117111747289221) (lf 57731273269289) (lf 123155503644696))) (node (node (node (lf 4765048839) (lf 15772057652) (lf 4765048839) (lf 4765048839)) (lf 8560118009301034123400) (lf 14027448519) (lf 17248936127)) (node (lf 7674566190327676371080) (lf 1482805) (lf 14967087323) (lf 3506473)) (node (lf 153933305774088) (lf 103915996946589) (lf 8265145767599913156766) (lf 3539303)) (node (lf 1008894837821505680) (lf 127008023060679) (lf 2056427) (lf 123155772080156))) (node (node (node (lf 40133852209157) (lf 14362001475) (lf 40133852209157) (lf 40133852209157)) (lf 3288703013) (lf 6510223433) (lf 3227907)) (node (lf 46730922074131) (lf 170428463505430) (lf 53332555702301) (lf 3522871)) (node (lf 120409073901723) (lf 12819325111) (lf 9445746397716005126304) (lf 3219847)) (node (lf 12148088997) (lf 99135754491495030974873608) (lf 131407143362735) (lf 126454441230366)))) (node (node (node (node (lf 9518817198302440767492) (lf 15435874339) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127005875314855) (lf 1794253) (lf 696373)) (node (node (lf 110511187435657) (lf 15772319828) (lf 110511187435657) (lf 110511187435657)) (lf 16040468655) (lf 14698602707) (lf 3211535)) (node (lf 47832447000599) (lf 12416622745) (lf 9298167940976811344076) (lf 3195211)) (node (lf 52231030431767) (lf 1859779) (lf 131407277777095) (lf 85772107743256))) (node (node (node (lf 4630814725) (lf 11275165736) (lf 4630814725) (lf 4630814725)) (lf 10920940888539839889416) (lf 14027432077) (lf 141304224768221)) (node (lf 113809185431687) (lf 401425) (lf 188022797295638) (lf 3522845)) (node (lf 118209782145171) (lf 4094124061) (lf 123710025162959) (lf 3318163)) (node (lf 88521357631641) (lf 1630279) (lf 15638257833) (lf 138548666662936))) (node (node (node (lf 13355786375) (lf 109963377180726) (lf 13355786375) (lf 13355786375)) (lf 10994736881380318609442) (lf 14966972615) (lf 140754267521246)) (node (lf 7674638256168252833928) (lf 1387141674136010772) (lf 14967070875) (lf 3244331)) (node (lf 828750302635278472) (lf 851282596235411612) (lf 1585320401457348688) (lf 3309935)) (node (lf 1351843) (lf 118211393151111) (lf 13429788191944845393964) (lf 138548935098396))) (node (node (node (lf 40134926016521) (lf 15435874371) (lf 40134926016521) (lf 40134926016521)) (lf 11879686309) (lf 101553310987325458780586000) (lf 3318163)) (node (lf 46731190542357) (lf 101717107957911) (lf 123709890978005) (lf 3440961)) (node (lf 981886983818403986) (lf 12819292319) (lf 15906709731) (lf 83572547584016)) (node (lf 12148056197) (lf 114912455614661) (lf 7047094321) (lf 11275624488)))) (node (node (node (node (lf 1597573) (lf 1925283) (lf 1597573) (lf 1597573)) (lf 6715398561535624495238) (lf 1794243) (lf 2097336)) (node (node (lf 1155085) (lf 14362173526) (lf 1155085) (lf 1155085)) (lf 16040583343) (lf 1744981) (lf 3490065)) (node (lf 84023517546408279781031942) (lf 4228341787) (lf 9298154428528259072156) (lf 3342667)) (node (lf 105014166282395) (lf 11953868503918561476612) (lf 1071984270166999238) (lf 92369177608216))) (node (node (node (lf 13221798021) (lf 12080144436) (lf 13221798021) (lf 13221798021)) (lf 128104447402149) (lf 15906611405) (lf 1153060609606910172)) (node (lf 113810124955783) (lf 97318457409680) (lf 118211661586583) (lf 3227941)) (node (lf 6715326495144419672198) (lf 8389107765) (lf 15101321375) (lf 3473761)) (node (lf 123705863954585) (lf 47833655336967) (lf 1908905) (lf 92369446043676))) (node (node (node (lf 13355901063) (lf 126456051843126) (lf 13355901063) (lf 13355901063)) (lf 1925293) (lf 16040714383) (lf 137454927200446)) (node (lf 10403111059) (lf 103366442524850) (lf 1810525) (lf 3375413)) (node (lf 828750302635278472) (lf 1135011022027194524) (lf 123710025113761) (lf 3441009)) (node (lf 1351717) (lf 8486430125394151096454) (lf 139104127393965) (lf 98966650126366))) (node (node (node (lf 84122371432583) (lf 16913031292) (lf 84122371432583) (lf 84122371432583)) (lf 11611185293) (lf 123709085556937) (lf 3449251)) (node (lf 29139004465157) (lf 855785096552530086) (lf 121510733455517) (lf 3547567)) (node (lf 10478164998020038606860) (lf 175926021685296) (lf 15637979301) (lf 10939924496)) (node (lf 30239321546759) (lf 114912455614601) (lf 1657385143260282928) (lf 12215148598)))) (node (node (node (node (lf 1335443) (lf 100066832859176) (lf 1335443) (lf 1335443)) (lf 8486322024707295297670) (lf 6241787981) (lf 16980599003)) (node (node (lf 95117487743109) (lf 15772418144) (lf 95117487743109) (lf 95117487743109)) (lf 3288719401) (lf 120960574963908) (lf 3277077)) (node (lf 87421443301511) (lf 12819325107) (lf 53332690001999) (lf 3359063)) (node (lf 122606352326807) (lf 14295834821) (lf 1071983720075411622) (lf 13087473688))) (node (node (node (lf 2617319431) (lf 117659824472116) (lf 2617319431) (lf 2617319431)) (lf 6789194545579406164104) (lf 5436465223) (lf 1153060608667254972)) (node (lf 10035389090457605734408) (lf 12550856883) (lf 122060220711062) (lf 3309863)) (node (lf 13745439023113) (lf 68723570810909) (lf 14967038159) (lf 3359079)) (node (lf 123705863938193) (lf 98531217785703672605851654) (lf 909419) (lf 13087506460))) (node (node (node (lf 22541129293831) (lf 13422362691) (lf 22541129293831) (lf 22541129293831)) (lf 1532067) (lf 53331750395977) (lf 17249050849)) (node (lf 14161240211) (lf 1499191) (lf 53332555767885) (lf 3359031)) (node (lf 102815008792731) (lf 4228309039) (lf 141302345375905) (lf 3539313)) (node (lf 10773132750418740527108) (lf 44535120453641) (lf 7449927727) (lf 109961766567966))) (node (node (node (lf 110512261111943) (lf 126457259802696) (lf 110512261111943) (lf 110512261111943)) (lf 1433647) (lf 1008921229322191048) (lf 3383707)) (node (lf 83418980840616371454885892) (lf 855784546461073558) (lf 123709890928797) (lf 3293511)) (node (lf 121506840682637) (lf 21475344432) (lf 129757540286628) (lf 9664225296)) (node (lf 56628540203047) (lf 936859236700815496) (lf 2056403) (lf 13422362659))))) (node (node (node (node (node (lf 286725) (lf 14362632278) (lf 286725) (lf 286725)) (lf 100617059377319) (lf 12175328519692063703106) (lf 137454121795762)) (node (node (lf 110511187370117) (lf 123159530176596) (lf 110511187370117) (lf 110511187370117)) (lf 4228243471) (lf 14430150867) (lf 3244301)) (node (lf 47830836387863) (lf 12416639129) (lf 121510330736797) (lf 3457353)) (node (lf 990895282651873420) (lf 1614019) (lf 1612349146718330918) (lf 123154966773776))) (node (node (node (lf 4630585349) (lf 117659019165736) (lf 4630585349) (lf 4630585349)) (lf 57727112224777) (lf 14027432133) (lf 2072701)) (node (node (lf 918828892453707908) (lf 16912449643) (lf 918828892453707908) (lf 918828892453707908)) (lf 3288670225) (lf 1761367) (lf 3473689)) (node (lf 118209782161559) (lf 9224227824150620029082) (lf 123710025195735) (lf 3539287)) (node (lf 8191210140627843104910) (lf 13758931077) (lf 7047028777) (lf 126454038577176))) (node (node (node (lf 9597689991) (lf 138550545711156) (lf 9597689991) (lf 9597689991)) (lf 8560118009301034107016) (lf 14966989007) (lf 17248805055)) (node (lf 7674638247921714299016) (lf 33538661720085) (lf 14832853203) (lf 3522857)) (node (lf 88520954929289) (lf 139100905971885) (lf 1843297) (lf 3309933)) (node (lf 1335331) (lf 118210990497927) (lf 1941613) (lf 126454307012636))) (node (node (node (lf 40134925950981) (lf 14362894422) (lf 40134925950981) (lf 40134925950981)) (lf 4094009381) (lf 53331750363153) (lf 3252619)) (node (lf 29139004465171) (lf 170427993604118) (lf 68725987057693) (lf 3277119)) (node (lf 837756402579759250) (lf 12819325087) (lf 1153045214564843680) (lf 3391869)) (node (lf 11342749829) (lf 12101532526851584983048) (lf 16040714415) (lf 15771877406)))) (node (node (node (node (lf 1106053) (lf 15436374118) (lf 1106053) (lf 1106053)) (lf 127004935774343) (lf 1695939) (lf 17248886969)) (node (node (lf 110512261243017) (lf 138552693194836) (lf 110512261243017) (lf 110512261243017)) (lf 12819226791) (lf 14430134419) (lf 3244303)) (node (lf 47832446984211) (lf 12416524441) (lf 8265136760400524181660) (lf 3244363)) (node (lf 10551960982613777399830) (lf 1613893) (lf 128108608413863) (lf 86871619387416))) (node (node (node (lf 11074084997) (lf 15771959336) (lf 11074084997) (lf 11074084997)) (lf 10920940892388331929608) (lf 14832738501) (lf 139105067180221)) (node (lf 96217938927759) (lf 97318524493969) (lf 188022327394326) (lf 3490079)) (node (lf 100615985488007) (lf 8389107771) (lf 15101321431) (lf 3375457)) (node (lf 88521357631633) (lf 47834058006599) (lf 15638257865) (lf 86871887822876))) (node (node (node (lf 11208351879) (lf 116560447045686) (lf 11208351879) (lf 11208351879)) (lf 1433773) (lf 16040714439) (lf 140754267521214)) (node (lf 1543675923) (lf 101716973740197) (lf 14698569883) (lf 3260715)) (node (lf 87971199107208) (lf 1135011022429913260) (lf 193520556818512) (lf 3342703)) (node (lf 1368227) (lf 127007486173319) (lf 16980484301) (lf 10603487262))) (node (node (node (lf 40134926082057) (lf 15436636262) (lf 40134926082057) (lf 40134926082057)) (lf 12685025453) (lf 123709085573321) (lf 3326211)) (node (lf 29138736029701) (lf 105015777091751) (lf 139103322218715) (lf 3473729)) (node (lf 981886983952621714) (lf 12819226783) (lf 15638225093) (lf 85771570872336)) (node (lf 6641602578041397330052) (lf 128106595147973) (lf 1657385143260479568) (lf 12080021539)))) (node (node (node (node (lf 1204359) (lf 16912449571) (lf 1204359) (lf 1204359)) (lf 8486322024707362447522) (lf 1053962173398220994) (lf 1900728)) (node (node (lf 9887652997286160605188) (lf 15772336214) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 16040452239) (lf 51132995510293) (lf 3522833)) (node (lf 87421443301523) (lf 12819341499) (lf 9298167940976408625308) (lf 3457357)) (node (lf 122606352326811) (lf 117111747322053) (lf 1071984270166999206) (lf 98966247473176))) (node (node (node (lf 882795696314450053) (lf 13087703092) (lf 882795696314450053) (lf 882795696314450053)) (lf 101716705222823) (lf 14832738445) (lf 1153060609606910140)) (node (lf 927837191354310790) (lf 12282405043) (lf 122060220809414) (lf 3309861)) (node (lf 7895918115861830975622) (lf 4094009373) (lf 14967070935) (lf 3490145)) (node (lf 123705863954577) (lf 56629748359175) (lf 15638012073) (lf 98966515908636))) (node (node (node (lf 13356032135) (lf 12214689846) (lf 13356032135) (lf 13356032135)) (lf 1433763) (lf 1712209) (lf 2105597)) (node (lf 12013723795) (lf 101167217918116) (lf 53332555817045) (lf 3391797)) (node (lf 101165808427144) (lf 1564735) (lf 141302345474257) (lf 3457393)) (node (lf 29140078370853) (lf 8486466157489704943750) (lf 1135037413930401964) (lf 100066161770526))) (node (node (node (lf 92918464454791) (lf 116561655005256) (lf 92918464454791) (lf 92918464454791)) (lf 15906218149) (lf 114912724066449) (lf 3482023)) (node (lf 46732801187861) (lf 855785096552530070) (lf 139103053766813) (lf 3178821)) (node (lf 103914654638235) (lf 175926021685296) (lf 129757943185604) (lf 92368640737296)) (node (lf 56628540153895) (lf 128106595147913) (lf 1657385142991847472) (lf 1597475)))) (node (node (node (node (lf 1597587) (lf 11274838056) (lf 1597587) (lf 1597587)) (lf 1384489) (lf 6241755205) (lf 16980598971)) (node (node (lf 95118293082253) (lf 138553498501216) (lf 95118293082253) (lf 95118293082253)) (lf 3288719377) (lf 14765695186) (lf 3277079)) (node (lf 100615985504407) (lf 12819325083) (lf 53332690001951) (lf 3408215)) (node (lf 105014032031895) (lf 117111478853765) (lf 1908841) (lf 109961363914776))) (node (node (node (lf 4764803079) (lf 123157382692916) (lf 4764803079) (lf 4764803079)) (lf 8560118009301034123428) (lf 6376005711) (lf 17249034479)) (node (lf 114908697059465) (lf 12282388627) (lf 999917328870719638) (lf 3375401)) (node (lf 153933305790484) (lf 103916399665309) (lf 122609976598687) (lf 3424615)) (node (lf 123705863905425) (lf 98531217821735768159698950) (lf 1941739) (lf 109961632350236))) (node (node (node (lf 22541666164743) (lf 13423370312) (lf 22541666164743) (lf 22541666164743)) (lf 1925307) (lf 5436448841) (lf 3162371)) (node (lf 945853788618670227) (lf 34638307581975) (lf 68725987057749) (lf 3424567)) (node (lf 120407194837147) (lf 4228309023) (lf 1153045214564942032) (lf 3252619)) (node (lf 95119098552453) (lf 57729259970569) (lf 13503516619794991923246) (lf 116558836432926))) (node (node (node (lf 84122371432581) (lf 13422649416) (lf 84122371432581) (lf 84122371432581)) (lf 4228259887) (lf 941365585509941392) (lf 3178761)) (node (lf 1237015) (lf 101717107974313) (lf 139103322218701) (lf 3342663)) (node (lf 121508719763613) (lf 21475328048) (lf 129757942939812) (lf 13087408144)) (node (lf 56628540137479) (lf 8560226109437932765320) (lf 2056371) (lf 13423108168))))) (node (node (node (node (node (lf 155655) (lf 15033172003) (lf 155655) (lf 155655)) (lf 127005338443943) (lf 1695949) (lf 1024085)) (node (node (lf 110512261111941) (lf 126458065109076) (lf 110512261111941) (lf 110512261111941)) (lf 11879702695) (lf 14698586323) (lf 3260685)) (node (lf 30238247673863) (lf 101716973658265) (lf 139103053717661) (lf 3490121)) (node (lf 990895282853224588) (lf 1630403) (lf 1612345848116068390) (lf 15771762704))) (node (node (node (lf 2483200005) (lf 123156577386536) (lf 2483200005) (lf 2483200005)) (lf 10920688686960707141640) (lf 14832771277) (lf 68726792364093)) (node (node (lf 9961593105864873598982) (lf 16913358972) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 401449) (lf 52232641372183) (lf 3490073)) (node (lf 100615985488019) (lf 1548349) (lf 15101321435) (lf 3277149)) (node (lf 8191210140627843072142) (lf 14295801989) (lf 1908967) (lf 10201423896))) (node (node (node (lf 10134560903) (lf 12214362166) (lf 10134560903) (lf 10134560903)) (lf 385069) (lf 16040730831) (lf 16846282943)) (node (lf 7674638256168252850316) (lf 4094074917) (lf 16846135515) (lf 3162411)) (node (lf 101715631349911) (lf 139100905971869) (lf 53332690051153) (lf 3211631)) (node (lf 303139) (lf 127007083520135) (lf 8389501005) (lf 10469859356))) (node (node (node (lf 22541666230281) (lf 15033172035) (lf 22541666230281) (lf 22541666230281)) (lf 7315234853) (lf 5436416017) (lf 3260675)) (node (lf 15944596496389) (lf 1396149973036613654) (lf 68725718556701) (lf 3375425)) (node (lf 981871590655615122) (lf 105015642808479) (lf 1153045214430625952) (lf 3416479)) (node (lf 12148121765) (lf 12101532530700077023240) (lf 1076488969238724782) (lf 138549069316126)))) (node (node (node (node (lf 1204357) (lf 1925155) (lf 1204357) (lf 1204357)) (lf 127005875364007) (lf 1794255) (lf 2097384)) (node (node (lf 7379454313395251101828) (lf 123159664394326) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 11745419407) (lf 14698569875) (lf 3293455)) (node (lf 47832447049751) (lf 833265998702641304) (lf 9298167940976811344028) (lf 3260747)) (node (lf 10551960982613777367054) (lf 46734412161093) (lf 127008828350631) (lf 10200834072))) (node (node (node (lf 13221568645) (lf 138549740404776) (lf 13221568645) (lf 13221568645)) (lf 10920940892388331913224) (lf 15906480325) (lf 141304224653533)) (node (lf 113810124972175) (lf 97318390276241) (lf 1540282755446259734) (lf 3522847)) (node (lf 118208171532423) (lf 4094074925) (lf 15101321423) (lf 3408225)) (node (lf 123705863954589) (lf 56630151028807) (lf 15638257833) (lf 10469269532))) (node (node (node (lf 13355835527) (lf 117659958689846) (lf 13355835527) (lf 13355835527)) (lf 1417379) (lf 13893165199) (lf 140754267390142)) (node (lf 1812111379) (lf 103916265447589) (lf 16846119067) (lf 3309867)) (node (lf 101165808427158) (lf 1135011022429913244) (lf 193520556802128) (lf 3375473)) (node (lf 1466531) (lf 127008023044231) (lf 16980484269) (lf 10940039198))) (node (node (node (lf 79790579942186610048679940) (lf 1925187) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 15906250925) (lf 114912858284177) (lf 3350935)) (node (lf 46730922074117) (lf 105015777091735) (lf 123709890977949) (lf 3506497)) (node (lf 1286173) (lf 860289795624386718) (lf 15906709701) (lf 86871082516496)) (node (lf 1368103) (lf 110514274869385) (lf 1657385143260479536) (lf 12080930868)))) (node (node (node (node (lf 1335431) (lf 16912769148) (lf 1335431) (lf 1335431)) (lf 8486285992611741450374) (lf 1679437) (lf 17181769912)) (node (node (lf 9887797121271134789636) (lf 138552827412566) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 8781505959783715618958) (lf 1531274456545656852) (lf 3178773)) (node (lf 100615582834835) (lf 12685107355) (lf 1826911) (lf 3244369)) (node (lf 88521357582479) (lf 13758963909) (lf 1044962122311188646) (lf 100065759117336))) (node (node (node (lf 1105927) (lf 109963242962996) (lf 1105927) (lf 1105927)) (lf 101716168335497) (lf 15906480269) (lf 1153060609606779068)) (node (lf 44533509398537) (lf 12550840499) (lf 122060220809366) (lf 3211559)) (node (lf 7896026205551422750854) (lf 8389107757) (lf 122610245099679) (lf 3514795)) (node (lf 88521223381137) (lf 56630687948871) (lf 15638012073) (lf 100066027552796))) (node (node (node (lf 7305658333200028598407) (lf 15772074038) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1532079) (lf 53331750412361) (lf 17249050849)) (node (lf 14161207443) (lf 103366241173668) (lf 68725987057755) (lf 3473717)) (node (lf 1269787) (lf 4228341815) (lf 123709890896033) (lf 3482023)) (node (lf 29139809902597) (lf 1646665) (lf 1957999) (lf 10603749406))) (node (node (node (lf 92919001325703) (lf 117661166649416) (lf 92919001325703) (lf 92919001325703)) (lf 15906349229) (lf 123709085556881) (lf 3514795)) (node (lf 83417800140907063963435012) (lf 828762948696850582) (lf 123709890928845) (lf 3342661)) (node (lf 121506572230797) (lf 21475344444) (lf 129757943185572) (lf 98965710602256)) (node (lf 56627600613383) (lf 128107132035269) (lf 1657384043480219696) (lf 1335363)))) (node (node (node (node (lf 873787397950718084) (lf 13087604776) (lf 873787397950718084) (lf 873787397950718084)) (lf 22542605918217) (lf 7315497029) (lf 2056411)) (node (node (lf 112710479126669) (lf 15435915366) (lf 112710479126669) (lf 112710479126669)) (lf 401455) (lf 14295908548) (lf 3375385)) (node (lf 118208171548823) (lf 16845889723) (lf 53332689936415) (lf 3424599)) (node (lf 7010483411371519295630) (lf 13490495621) (lf 7047274569) (lf 116558433779736))) (node (node (node (lf 2617368583) (lf 126455917625396) (lf 2617368583) (lf 2617368583)) (lf 8560081976655523119240) (lf 6375989319) (lf 17249034463)) (node (lf 114909770817673) (lf 12550824083) (lf 1794139) (lf 3424553)) (node (lf 1261021641035644936) (lf 139100906021045) (lf 14967038111) (lf 3457383)) (node (lf 725166411895472272) (lf 118211393167559) (lf 1958123) (lf 116558702215196))) (node (node (node (lf 40133852209159) (lf 14227767363) (lf 40133852209159) (lf 40133852209159)) (lf 1053944579064430754) (lf 6510223437) (lf 3187075)) (node (lf 15944596496403) (lf 1396149973036613654) (lf 53332555767837) (lf 3473719)) (node (lf 120407060603027) (lf 11732412989545260630046) (lf 1013431976714698912) (lf 3449251)) (node (lf 11611218085) (lf 12101532530700077023300) (lf 16040911055) (lf 117658348077086))) (node (node (node (lf 92918464454789) (lf 15772221512) (lf 92918464454789) (lf 92918464454789)) (lf 4228243495) (lf 1008921229322190992) (lf 3211529)) (node (lf 30238247673875) (lf 101717107974297) (lf 123709890863261) (lf 3375433)) (node (lf 846764701413228684) (lf 1597507) (lf 1892455) (lf 109960827043856)) (node (lf 88858040197222780681601030) (lf 1044945627757707400) (lf 1859795) (lf 14227767331))))) (node (node (node (node (node (lf 286739) (lf 15033720928) (lf 286739) (lf 286739)) (lf 100616656707719) (lf 1679555) (lf 1024053)) (node (node (lf 92919001391241) (lf 14227955796) (lf 92919001391241) (lf 92919001391241)) (lf 11879702671) (lf 14295916691) (lf 3293453)) (node (lf 47830433718279) (lf 12416622761) (lf 139103053652125) (lf 3539273)) (node (lf 1302559) (lf 1728707) (lf 13208364209916567142438) (lf 138548129792016))) (node (node (node (lf 4630683653) (lf 126455112319016) (lf 4630683653) (lf 4630683653)) (lf 10920940892388331929636) (lf 15906513101) (lf 1711436585126035516)) (node (lf 87420906365063) (lf 3288670225) (lf 188022797295686) (lf 3522841)) (node (lf 118208171532435) (lf 4094124085) (lf 123710025195679) (lf 3211615)) (node (lf 8191210140077751713934) (lf 7822338331541218279556) (lf 15638257865) (lf 15771828248))) (node (node (node (lf 11208302727) (lf 13087719478) (lf 11208302727) (lf 11208302727)) (lf 368675) (lf 14027448463) (lf 16040845503)) (node (lf 7674638256168252850312) (lf 4094074901) (lf 14832853147) (lf 3195179)) (node (lf 101715094462601) (lf 139100905906333) (lf 193520556818524) (lf 3285391)) (node (lf 319523) (lf 127008023109831) (lf 8389500973) (lf 15771861020))) (node (node (node (lf 40133852274697) (lf 15033983072) (lf 40133852274697) (lf 40133852274697)) (lf 7315365933) (lf 6510223377) (lf 3293443)) (node (lf 29139004497941) (lf 101717107957927) (lf 105181121517887267174711324) (lf 3408193)) (node (lf 981886983952629915) (lf 12819292335) (lf 1892579) (lf 3383707)) (node (lf 11611185285) (lf 12101532530700077006856) (lf 7315529777) (lf 11274616867)))) (node (node (node (node (lf 1335429) (lf 1335403) (lf 1335429) (lf 1335429)) (lf 127005875298439) (lf 1925327) (lf 17181769912)) (node (node (lf 7379454317793297612932) (lf 126458199326806) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 16040452263) (lf 8043744303020015894674) (lf 3457297)) (node (lf 47832446984199) (lf 4228358203) (lf 9298167940976811278492) (lf 3293515)) (node (lf 88521357615255) (lf 46734143692805) (lf 131407143297191) (lf 10939990040))) (node (node (node (lf 13221601413) (lf 100067638165556) (lf 13221601413) (lf 13221601413)) (lf 101716168335525) (lf 13758931085) (lf 141304224653501)) (node (lf 96217938911367) (lf 97318457409704) (lf 1540282755446259734) (lf 3178789)) (node (lf 118209782145159) (lf 4094074909) (lf 123710025097375) (lf 3440993)) (node (lf 88521357598865) (lf 56630687899719) (lf 1908937) (lf 10940022812))) (node (node (node (lf 11208417415) (lf 123157516910646) (lf 11208417415) (lf 11208417415)) (lf 1532077) (lf 16040845519) (lf 140753462083774)) (node (lf 1812127763) (lf 846777897163571364) (lf 9224371956933029675162) (lf 3326251)) (node (lf 101165338640520) (lf 1135011022429847708) (lf 123710025212113) (lf 3408241)) (node (lf 1859747) (lf 7896134315035445444742) (lf 15906480301) (lf 92369580261406))) (node (node (node (lf 79791760605864921497911300) (lf 16912449603) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 12684992677) (lf 123709085573265) (lf 3416479)) (node (lf 46732801155093) (lf 101717107859607) (lf 139103053766869) (lf 3522881)) (node (lf 10478164998020038606868) (lf 4228358193) (lf 15906709669) (lf 9663963152)) (node (lf 30239724216359) (lf 128107132035271) (lf 13577299093589848621104) (lf 12214255651)))) (node (node (node (node (lf 1597575) (lf 98967321215016) (lf 1597575) (lf 1597575)) (lf 8486322021408760414342) (lf 5436448837) (lf 2072827)) (node (node (lf 86321394720901) (lf 126458870415456) (lf 86321394720901) (lf 86321394720901)) (lf 1450033) (lf 121510330785989) (lf 3227925)) (node (lf 118207768879251) (lf 16845873339) (lf 53332690034775) (lf 3391829)) (node (lf 105014166282391) (lf 112713432342661) (lf 1071984270166769830) (lf 10201096216))) (node (node (node (lf 1006706695) (lf 116560312827956) (lf 1006706695) (lf 1006706695)) (lf 101716168319113) (lf 1695823) (lf 1139548160517701820)) (node (lf 10035389090457605750792) (lf 12148170899) (lf 118211594469526) (lf 3227943)) (node (lf 1253401) (lf 8389107741) (lf 14967070879) (lf 3539297)) (node (lf 123705863938201) (lf 56630687883271) (lf 893035) (lf 10469531676))) (node (node (node (lf 1122313) (lf 138550679928886) (lf 1122313) (lf 1122313)) (lf 1925295) (lf 6510223439) (lf 2105569)) (node (lf 12013756563) (lf 103366442524836) (lf 53332555816989) (lf 3522869)) (node (lf 87421711769747) (lf 4228341791) (lf 141302345474209) (lf 3506545)) (node (lf 10773096719422698307588) (lf 44535120453701) (lf 7449927759) (lf 13087522846))) (node (node (node (lf 110511187370119) (lf 123158724870216) (lf 110511187370119) (lf 110511187370119)) (lf 15906218125) (lf 123709085524113) (lf 3547567)) (node (lf 83418980732527781374738436) (lf 855785096552431766) (lf 139103322218709) (lf 3227975)) (node (lf 121508719730843) (lf 175926021685296) (lf 127558517031076) (lf 100065222246416)) (node (lf 30239724199943) (lf 1044949476249747652) (lf 2056419) (lf 1597603)))) (node (node (node (node (lf 1409359877) (lf 109962437656616) (lf 1409359877) (lf 1409359877)) (lf 26940786663433) (lf 7315496973) (lf 2056379)) (node (node (lf 95118293049477) (lf 15772467302) (lf 95118293049477) (lf 95118293049477)) (lf 3288703017) (lf 120960574963908) (lf 3408153)) (node (lf 100615582834823) (lf 12550824091) (lf 52232909938719) (lf 3473751)) (node (lf 8191075032088930599054) (lf 14295867589) (lf 7047274537) (lf 117657945423896))) (node (node (node (lf 2617434119) (lf 12080472116) (lf 2617434119) (lf 2617434119)) (lf 8560118005452542083208) (lf 7449862223) (lf 17248936159)) (node (lf 6493974569610265067656) (lf 6863008549520194945170) (lf 6376104027) (lf 3457321)) (node (lf 153933305790472) (lf 139100906021021) (lf 14966972575) (lf 3506535)) (node (lf 1008894837821505688) (lf 127007486189767) (lf 1925347) (lf 117658213859356))) (node (node (node (lf 22541666164741) (lf 14228676692) (lf 22541666164741) (lf 22541666164741)) (lf 1417261) (lf 53331750395921) (lf 3195139)) (node (lf 29138736029715) (lf 170428463505446) (lf 68725987057741) (lf 3506487)) (node (lf 120407194820755) (lf 105015911309471) (lf 1153045214564941984) (lf 3187075)) (node (lf 99517145063557) (lf 12101424440460528091144) (lf 16040911023) (lf 123155906297886))) (node (node (node (lf 110510650499205) (lf 138551887888456) (lf 110510650499205) (lf 110510650499205)) (lf 3154436111) (lf 1008921229322158224) (lf 3227913)) (node (lf 47830433718291) (lf 12416639157) (lf 139103322218653) (lf 3408201)) (node (lf 990879889489084556) (lf 565315) (lf 61029808136231) (lf 116557896908816)) (node (lf 88859811084653856798556166) (lf 1044949476249747592) (lf 1859763) (lf 14228414548))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x129a453c35b06e9 0x145c20148a9875e 0x22ae2a6854708ba 0x1a84456c75d0e5d) (w 0x22c615982f2915f 0x5f2459c1df05ad 0x72138c26f04e2 0x12b245ac0770106)) (q (w 0x4fc34e86790e32 0x12b245cc51b116f 0x14e425948bb8a36 0x22fe3b38718917b) (w 0xf8c25688c18dfa 0x1612461c3af0b42 0x231638f86730e7a 0x1a74463c7670db1))) (q (q (w 0x4ec465c2e11193 0x233e3b28762919b 0x4ea468c5ff0b25 0x2a406148d38212) (w 0x192246ac4130146 0x22fc34e48d78bf2 0x126a46dc4a911b3 0xb8246ec6310bf2)) (q (w 0x185c31848df821a 0x238e08e84b491c3 0x239608981190039 0x12e2473c10d0955) (w 0x1272474c529077a 0x40c45d48eb8736 0xa2c17582189177 0x23be32988e091db)))) (q (q (q (w 0xc1c30948f19086 0x23d63b286e691e7 0x18d247bc7610e11 0x1d9c39548f98c2e) (w 0x23f6329860c91f7 0x20dc241853d0969 0x1c7a47fc8390fa2 0xbda480c73d0eaa)) (q (w 0xda4179490386d2 0x241e3b28716920b 0x15ca484c5af0f35 0x23ec38c490b8b66) (w 0x1cca486c4a711f7 0x2446376890f8e6a 0x24561bb89138a96 0x29248bc3c1096d))) (q (q (w 0xc2c40b4919848a 0x185c319491b8612 0x14f41e184b8923b 0x248632a88f8923f) (w 0xb7c491c8c70dc9 0x1282493c379124b 0x1d9c3a649298726 0x16d4309492b8e72)) (q (w 0x24be2fd8632925b 0x152a498c92306f1 0x1ca438749338e56 0x24d612484030d9a) (w 0xb4249bc20705e9 0x19b43674939856e 0x120c24d46cf8492 0x24f61a286349277))))) (q (q (q (q (w 0x238a49fc35306f1 0x141424d48e38a7a 0x13c428184129283 0x25160d487ce9287) (w 0xde24a3c2b305a1 0xffa4a4c54b1222 0x1b4a4a5c3fd0846 0x185c49e494d8eca)) (q (w 0xd8412e494f8a0a 0x2546329860e86c3 0x254e0db81a90fbd 0x25560e481cb047d) (w 0xbd24abc7670e71 0x186426749598c02 0x2576366824892b7 0x257e0d885310ac5))) (q (q (w 0x24f24b0c4c70abd 0x10ac209496389fe 0xda40d249658982 0x48408b801c92cf) (w 0x1f343eb801c92d3 0x47409081170faf 0x218c47287dc92d7 0x1fc2472c96b1006)) (q (w 0x25ae0e581cd05ea 0x724b6c92306e9 0x131430180d3074a 0x126c24e842b0826) (w 0x120c25a887d0396 0x250e4a1849a92df 0x104c218842b0ae5 0x25bc24d887d0982)))) (q (q (q (w 0xe141e788730906 0x25be2c6858b00a6 0xd3c200802b05a9 0xe4c2508501084a) (w 0x12142438413003a 0x131430149718c02 0xe4c00e8413056e 0x25c424e849b0736)) (q (w 0x24a6281892892e3 0x25ce4a184850826 0xe4c20084250941 0x12142438413116a) (w 0x25de1cc849c92eb 0x52a4bac38512ea 0xa941bd49798112 0x25f60d781a492f7))) (q (q (w 0x143a4bfc3a50939 0x126c4a183a1098a 0x259424d4981893a 0x25fc00e4965893a) (w 0x260e2418385024e 0x12d216ec92305b9 0x261e241898592ca 0x20da4c4c5f90ca1)) (q (w 0x25a24c5c79d0612 0x1e524b4c4831302 0x20ba4c6c79305fe 0x26364c683030612) (w 0x15d24c7c6070f51 0x194c4c749918b86 0x1d8e47a87629327 0x23d635e875d0dd1)))))) (q (q (q (q (q (w 0x1c8a4cac42d0ba5 0x265e37084af0cee 0x162c0e583bf12e9 0x26661cc857692eb) (w 0x266e1c985010941 0x92c12a897312e1 0x266c4c749718422 0xc1c17f89709337)) (q (w 0x1e4a4b8c6130396 0x12144bb499b9336 0xefc4b8899b0826 0x16342c58053070a) (w 0x264c306499b8f4e 0x19e4372897a9327 0x74436982c8933b 0x131424d499f8cde))) (q (q (w 0x162c4c949a18906 0x7444c849938f26 0xa942d182270bea 0x120c4a1499188c2) (w 0x268e0298385079e 0x26424d2c38b07b9 0x19c433986bd0ea6 0x15d2339c6e90dd6)) (q (w 0x168c152822703a2 0xf741c5849c9323 0x264436086750e0a 0x11242e986510bf2) (w 0x11843d383a9080a 0xcdc1bd49918b46 0x26444d18789134f 0x194c3d482a50ce6)))) (q (q (q (w 0x18343cd87a703da 0x844145824b0f22 0x72c309830705fe 0x1d7438e467380a6) (w 0x162c33989928e3b 0x19ce4cd858d0b1e 0x1cbc4c8c75d0e01 0x152c4cdc3e51327)) (q (w 0x26ae30b86489353 0x1da236dc75d0db5 0x9cc2e949ad80d2 0x9724d7c5730aee) (w 0x1d7435e49b18686 0x26c619e89b09367 0x26d633c86d905c5 0xb4a4dbc3a5135d))) (q (q (w 0x1d9437f49b98566 0x18143d446ff8e2e 0x1c6433c89328e2f 0x26f613685749377) (w 0x15d24dfc5cb0ae5 0x109c2b949c18b96 0x271623c84231387 0x271e19f834704b9)) (q (w 0x36a335c66d0cd5 0x9b44ca466d856e 0x7842ba82430aee 0x18743014995860e) (w 0x342e9824f057e 0x104c4d78489074e 0x9bc12e49c9932a 0x22c416982d106be))))) (q (q (q (q (w 0xae430149cb8566 0x1e743298716939b 0x1cd439046738ce6 0x724e8c6df139f) (w 0x9724e9c8b31272 0x18143ce49d58572 0x27662c5860c93af 0x11842a546738ce6)) (q (w 0x2776488837493b7 0x24342a349df8a8e 0x2786230854c921b 0x278e45d88fb0a8d) (w 0x12aa4f2c607106d 0xb9436f86750e42 0x27a60d580c693cf 0x1c8433a86df05c5))) (q (q (w 0xa14119821093d7 0x27b630f825c8467 0x19d436082a50455 0x168c23083e50e0a) (w 0x22e24f8c06b13df 0xa5c1bd48b98206 0x27d639a870493e7 0x8ac1f289f78d82)) (q (w 0x1a9e33b86a693f3 0x224fdc0e90f65 0xf7a330c6630cc2 0x15ca331c4950dfe) (w 0x5640d046ff8862 0x27fe1c5857693fb 0x1af2500c2b3059d 0x22b62a686bd915a)))) (q (q (q (w 0x1b82361c6770d85 0x264c1ef46e18cee 0x81412e4a038a9a 0x11842d183e4940b) (w 0x1b5a504c06b140f 0x79450046d78cee 0x283617f89b89417 0x892507c9930a99)) (q (w 0xa940328467115a 0x280a456c9f10efa 0x7444ff4a0388c6 0x284623083dc93ff) (w 0xf8a364c6c90491 0x1c2c2014a1380d6 0xd0419d825c8e17 0x1d4e3aa87528677))) (q (q (w 0x15342fa8a158e62 0x11845078a06942f 0x286e4c983dc9433 0x187429b815b099d) (w 0x15dc21689c8943b 0x72c11782350aea 0x27c441682090c26 0xea41c2887f114a)) (q (w 0xf042c6858b03da 0x27262488653078e 0x1d9636987650d3d 0x18142c589c90c19) (w 0x3a43dd49c98ce6 0x17d433b8758943f 0xac04746778dde 0x288613782d0811f))))))) (q (q (q (q (q (q (w 0x1a8c381c7550e05 0x27ee07789fa9447 0x502512c0d7057d 0x162c3094a279446) (w 0x1184233877c9453 0x28b604b81849457 0x2802517c9f11031 0x1ba41bc4a0185fe)) (q (w 0x1ac03387729463 0x1ac5138a069467 0x28d6457854c944f 0x15d251bc2ff1161) (w 0x4041724a398b9a 0x198e07486629477 0xb94464c8c9027d 0x28fe483869e947b))) (q (q (w 0x197632e865b0011 0x274a520c15b034d 0x182442149d3860e 0x29164f584aa9487) (w 0xea442b8a478212 0xcec1684a4983da 0x184a525c2b305fe 0x29242c58a4d85fe)) (q (w 0x27264e488950ce6 0x1a8c35fc7550d7d 0x234c46c84aa9493 0x7442bb4a4f8212) (w 0x27264e48a4294a3 0x27b24f1c51b13c5 0x18144e449ed8b82 0x72c1068a4a9393)))) (q (q (q (w 0x294e082813e9497 0x1a8252ac15b0825 0x29663748a578eba 0xd6c1724a5b8276) (w 0x272632989c894bb 0x8ca52fc6170c95 0x272430642338396 0x40c3e949c98b16)) (q (w 0x22041e0887294c3 0x194c4ec4a6393e2 0x1534268849a94cb 0x120c25a4a678e56) (w 0x208c4f8887494d3 0x196c3af86ae94d7 0x414150800903ae 0x5041bd802101fa))) (q (q (w 0x1a8437682c90276 0x19bc33886750da6 0x152c396872f0e66 0x39c197846113e2) (w 0xe141df89708cb7 0x19c62c6858b00a6 0x23ca350ca4d0421 0x27a43b949718b16)) (q (w 0x4fc52e80670f9e 0x19e433a869d0dbe 0x12ac08487190e42 0x126c16a850f011e) (w 0x112432885f90bf6 0x424202840d0882 0xea41c28823079e 0x194233ac81f0a86))))) (q (q (q (q (w 0x12742158413098a 0xf1c24189650936 0x1c86415858f070a 0x5dc4f181a30f9d) (w 0x17e424d84d102f6 0x19d4224834f0ca2 0xa2c3908823079e 0x20641258255051a)) (q (w 0x28a417f82110466 0x7b41d4882b0ce2 0x72c02986730b1e 0x19d65328971070a) (w 0x74390c3a50aed 0x7a400e49e9856e 0x29be38c84aa94db 0xea45358109133a))) (q (q (w 0x19d44b8867303da 0x267612b8671064a 0x267442483a9145d 0x8344b8867303da) (w 0xd3a4cec2570ce2 0x26741e384831286 0x9541258a65070a 0x260c098494384ae)) (q (w 0x104c2628603056e 0x126c24e84b50856 0x16341e3848312ca 0x8341c281cb00a6) (w 0xc400e498384ae 0x1284300848705aa 0xe140e580530936 0xadc536499d9286)))) (q (q (q (w 0x27a2517c2d105ae 0x5e406149e98596 0x74404788ad018e 0x143c51789e905aa) (w 0x7b41d4899d09a2 0x72c339858d0b16 0x19d42a18a6512e2 0x10144a18285051a)) (q (w 0x260c1e78441081a 0x14c12b8671070a 0x19c652c813e82f3 0x1a8233ac06b06f6) (w 0x14c0e5897102f2 0x3ec25541798b16 0x1c6417f82b3120a 0xcdc1bd86e50cf2))) (q (q (w 0x212c0848a6e8d43 0xdec37286790d42 0x138c4f187db066e 0x1c6618b834e8d43) (w 0xea453182a50d41 0x5e4445867303da 0x22aa350ca651392 0x1cac2a685470876)) (q (w 0x22ae0848a6f0cf2 0x162c35088f31041 0x274a350c9c902f2 0x22b60e582050676) (w 0xdec19a832b0491 0x19e433486e50d9a 0x4244558a6f0e1e 0xa9443983c11102)))))) (q (q (q (q (q (w 0x21743fe83a913e2 0x272444581ed110e 0x2952334c67314ca 0x6ac0c28181013a) (w 0xd6c19287db0efe 0x4fc1bc837b00ca 0x29bc33c869d0dca 0xf041df88810212)) (q (w 0x13444f882a510e6 0x208410882790cd2 0x1ef4525884b115a 0x72c1d483850d42) (w 0x2224339805303da 0x27940bcc9c902f2 0x9e64e48a651116 0x1942334c6071115))) (q (q (w 0x181c42b46a186d2 0x22ae0ab81808d9b 0x14c1c28973079d 0x22b41e089a2915b) (w 0x250e53286cc915b 0xb8a4b9c48314cd 0x145436c84b501f6 0x1f244b9865b0cf2)) (q (w 0x120c43f88ad08c2 0x7b41d483c1078e 0x204c452867304f2 0x225232dca6510de) (w 0xea4303865b148e 0x250c532867303da 0x19e64dd84ac8cb7 0x1f624a1ca23027d)))) (q (q (q (w 0xe9425049738206 0xefc4f8887e9307 0x20b433981ed0752 0x2676532865b0412) (w 0x26624d1c3990801 0xa941bd86e7133e 0xf3c3e4832f01ce 0x14c1c2899d115a)) (q (w 0x19cc13c858d0b16 0x196c104882d114a 0xe7c528499d94ca 0x104c33786d30592) (w 0x180c0a089a10d3e 0x1f24173832f01ce 0x21fc456861300d6 0x26741e083c70906))) (q (q (w 0x162c1c288a5105a 0x82413c8a650b1a 0x181c337c6730cb6 0x121c15d86028da7) (w 0x267e0ab80da933b 0x1b4c41a89f1102d 0x5e433983a903da 0xd8c32849a1877e)) (q (w 0x26c4f6825d1377 0x1f443d981ab0182 0x19e42a6851b09c6 0x15c033877508c2) (w 0x1d9c34e872b027e 0x20d4417810914de 0x81432d88391086 0xea40e589a10412))))) (q (q (q (q (w 0x5e453286730b1e 0x11342208449081e 0x2612102c3bf078e 0xe141e7848305de) (w 0x72207c84100a6 0x14f409386511302 0x229c1a987d111fe 0x1ccc39a86ed06ea)) (q (w 0x72c19b84610a9a 0x210424184a30a86 0x103c417884309c6 0x1b4c42088ad0f66) (w 0xe141e7861312de 0x27240bc8a650b1e 0x14c2c58279040a 0x15c22989a2881f))) (q (q (w 0x1a74395813f0a9a 0x29bc3d9876709c6 0x210c4208109115a 0xea432d882f1072) (w 0x8140bc8a650ce6 0x9e42c5840f0782 0xe4c37f8498889b 0x19442fc861d0826)) (q (w 0x25ea32dc8410a2a 0x19ce39987350dda 0x138c19b865b0a8e 0x210440b88ad0f66) (w 0x5e42c7858d070a 0x11341758301040a 0x9e42c5840f0c26 0x19bc42142058c0e)))) (q (q (q (w 0x5e65328179040a 0x183418486531085 0x8160bc858b0c26 0x2fc063809d08f1) (w 0x24442a64279836a 0x19e2226c379081f 0x1824445465b88c2 0x5e41818a288cdf)) (q (w 0x1bfe03d80c08da7 0x184a456c06913dd 0x10a423c48ff8606 0x1aea4b7c0c7017e) (w 0x1b6636c89818ece 0x212a4c2c30b0c25 0x182444049a18c12 0x272615187869347))) (q (q (w 0xaa4493c35b124d 0x6d40d487870fca 0x1a413c878693a7 0x20b414689ef00ae) (w 0x184c18582330422 0x7b41e083c710fe 0x150c02983a90396 0x1b4c532858b02f2)) (q (w 0x22d40ab819c84f3 0x3ec086814b0fca 0xe141d481ed148a 0x31c3c348b58396) (w 0x27bc456844100ae 0xa2c45a887f079e 0x8cc108882d051a 0x72c0f686130616)))))))) (q (q (q (q (q (q (q (w 0x5e402983850752 0x225436988570b16 0x7b44e98a6504f2 0x5e43698a6510ae) (w 0x126c145898884f3 0x222c309830b0422 0x1034224850f0c12 0xe140e583cf080a)) (q (w 0x19ba45ac54300a6 0x22942c788b512ea 0x8143698a6504f2 0x19ba45ac58b02f2) (w 0xf1c3098145130e 0x29944528385116a 0x22d62c58179040a 0x22b402b896f0f0d))) (q (q (w 0x844416828d13de 0x21fc309830b0466 0x72c0f683c1078e 0x5e42a180530752) (w 0x22d43698a650b16 0x5a406c860292df 0x67431e8537144a 0x3ec08687e5034a)) (q (w 0xdec372876714de 0x954146828b054a 0xea40e58211105a 0x261444a885700a6) (w 0x1f2419788b512de 0x5e42c6858b04f2 0x1b4c53282050582 0xb7a0cec58b0c1a)))) (q (q (q (w 0x181c0ce420586b6 0xe141e3898684f3 0x1d9e302884a8da7 0x22d607d80570291) (w 0x148420188f70e4d 0x1bfe04b86fe8a43 0x26ea1a5c3150695 0x1bb41bd47278c3e)) (q (w 0x1cce2a687330e6a 0x194247bc2a306f5 0xa2c369896512d2 0xc0c185821104ae) (w 0xe140e586130906 0x150c2c7858b00a6 0xf1c0bc819d0c46 0x259618486128da7))) (q (q (w 0x259430286d3106d 0x9e40ce81790b16 0x28c017849c8da7 0x17e406380c3036a) (w 0x27bc328877500ae 0x10142248441115a 0x7b44ba83cf106a 0x163c02983850752)) (q (w 0x181441b40a39082 0xa3414580a30b1f 0x246c11982110496 0x72c18183090616) (w 0x9e40ce817900a6 0x28e2c586130da6 0xd420bcc26f069d 0x22320cec34d049e))))) (q (q (q (q (w 0x181c41d4233948e 0xb7616e837884f3 0x226a1a6c6091105 0x1b4e41d83518c0e) (w 0x15d2456c2ff0c1d 0x293a4b4c577085a 0x1814441496f81d2 0x162c4b286d292eb)) (q (w 0x276432b80a30ca6 0x195c32986d2930b 0x162c52680a313b2 0x261e52d837a8da7) (w 0xd4632b865306a1 0x262604784350185 0x26143d083a90465 0x195c0f686d3109e))) (q (q (w 0x15ca119c0a313b2 0x26264d785771312 0x1e0a4ddc4830939 0xe2c22984651312) (w 0x1cd438283e307ca 0x1ac2d1822b0d82 0xea411983c110ee 0xa9444c858d0b16)) (q (w 0xa3414289850f42 0x7b432986d30422 0x195c02981cb0436 0x2092119c0a313b2) (w 0x276432b823312e2 0x194c44d82790146 0x8ce05189d90cae 0x9e6181811b05e5)))) (q (q (q (w 0x162e08088c91475 0x168c1158a490281 0x1ac115458d80d6 0x4ca382c5a30da7) (w 0x1ed2464c019002a 0x11941f2497181d2 0x16942b38594930b 0x3400581329313)) (q (w 0x274e2ef825c8267 0x12ca4ecc5290965 0x12da4f1c4890a46 0x1df24f2c1290916) (w 0x19324f4c06b00ca 0x16bc30949f18a62 0x14402982f49447 0x28be288855a9453))) (q (q (w 0x28ee2f6892b0b01 0x184a523c5670b25 0x1d743a84a4b8b56 0x1cee39d85ed0ebb) (w 0x2564179828b0429 0x1cec2c149598c02 0x54c01582d28e77 0x1cf63aa873c94a3)) (q (w 0x1ce252ac4ed0abd 0x169430947399302 0xb4418981789303 0x1d74380417985a6) (w 0x1a423283e70bea 0x1d760ac83228e03 0x229252dc02b05ad 0x1242ca4a638c66)))))) (q (q (q (q (q (w 0x299e23283e694cb 0x12e2335c66b0011 0x1a41f34a6b8a56 0x29be1d789e694db) (w 0xd82538c0ab0349 0x9541a7436186ce 0x29d60f482d294e7 0x192c53bc28f05e1)) (q (w 0xbd253cc61706ce 0x29ee15988b10516 0x12d2510ca2105a5 0x2c09a4a7d8a56) (w 0x17543284135801a 0x2a062ab815294ff 0x22c2377c6f10ddd 0xebc2c24a8386c2))) (q (q (w 0xacc53c89b0950b 0x2a1e02782f094f3 0x1272544c4f70935 0x1bc43564a8b805a) (w 0x2a3608d814c8d5b 0x1eea547c56d0c61 0xde2548c87f066e 0x46c4824a938dde)) (q (w 0x17dc2bc4a958566 0x9741b1864c952f 0x72c10b4a9993da 0x84e0e58212842f) (w 0xf4a15fc1cd057d 0x16f42f243d3870a 0xf461c283d08bcb 0x123a1e7c385079d)))) (q (q (q (w 0xe0c1d3448f870e 0x8460e58210874f 0x85210cc1cb0431 0x16ec2e942158396) (w 0x7ae0e481ea8ba7 0x2892476c1cb11d9 0xbf454a4a25863e 0x17262db85c8952b)) (q (w 0x8020fec1c703f9 0x71c0ff4201838e 0xe461bf839083ff 0xee21ddc3810775) (w 0x16e42ed43b98702 0x75e0e281d68bb7 0x247a0ecc1c503b1 0x6d437f491f825a))) (q (q (w 0x2a6e180892c8dff 0x1c0252ec10d14b9 0x29ec4e54701854e 0x235600b88d49397) (w 0x22333c6670011 0x1994004465f8cbe 0x199636282488013 0x922362c6c70491)) (q (w 0x1c2420142498d96 0x1b2e38684028d8f 0x100a384c70f0805 0x1c4c21044038e22) (w 0x1a3e3aa868e8843 0x1a42210c7550841 0x1cd435246918e6a 0x1aae39a86aa8d4b))))) (q (q (q (q (w 0x1a4a354c6f10d51 0x1d7c33246938de2 0x197e3b0865e8ccb 0x1b1a362c7610d89) (w 0x1d6c33f46c78ec2 0x1a5e3ad86968cff 0x1ada358c75b0d61 0x1d6c37b46b78eb6)) (q (w 0x1a163a386848de3 0x922004c7470011 0x1d1c36542498e8e 0x1a1e39486868d97) (w 0x1be2346c7290d19 0x1ca433346f78e52 0x1be639487088ccf 0x72205c40b0039))) (q (q (w 0xe0c00e4387870e 0x1c263f9801c8707 0x721bec37d0039 0xe2400e4385870a) (w 0x101e203801c8713 0x72208c4110039 0x216c00e470d903a 0x1c4642f801c8e1f)) (q (w 0x72389c8710039 0x211c00e472990c6 0x1d1e435801c8e6b 0x723aac7990039) (w 0x20cc00e475b90ce 0x1d863bd801c8ebf 0x104a00ec7b90039 0x1fdc209401b8036)))) (q (q (q (w 0x4600884128ef7 0x1dea00bc0170825 0x73451244139022 0x1c260e187088ef7) (w 0xe221bec7f506f9 0x1fa43864389839e 0x1c3e3fd870e8e1b 0x1c4a388c7ff0e21)) (q (w 0x200c3944713902a 0x1cd63f887348e53 0x1d523a3c80b0e8d 0x201c3ad47558f1e) (w 0x1d7e3f6875e8eb7 0x723b0c7710ec1 0x168c380401d8f5e 0x1dc62d889948e03))) (q (q (w 0xdc23ccc00b11a9 0x1ee61ad88df1246 0x1fce19783310f91 0x1fde08f81150705) (w 0xb82408c35b11bd 0xd3c168481d8dc2 0x20ce2fd861f1442 0x211e0f082b705a5)) (q (w 0x20f242dc36105e5 0xdb242fc835075e 0x185c4d5864d0522 0x77e0ef82d290c7) (w 0x219e19883370f65 0x21ae3ec835b1091 0x1d7a3dcc32f0f71 0xdea438c11f022a))))))) (q (q (q (q (q (q (w 0x11841f348d5864a 0x289651f8494932b 0x13740748a3f8282 0x283e50783e6953b) (w 0x193254fc5150975 0x17542f64aa18c2e 0x1982552c5c31547 0x7cc2c14aa781fa)) (q (w 0x115c22e84029553 0x2ab607281409557 0x8aa3aec2b50eb9 0x17b2557c13f05b6) (w 0x89a558c5b70b72 0x36a559c1c7038a 0x55c15b848b024e 0x1b0c3538aae81b7))) (q (q (w 0x444004869a955f 0x1be43a185c88223 0x1a6e07e82e08b93 0x1a623a1c1d105a9) (w 0x7cc2c240098012 0x2ade2188634956b 0xdea55cc0dd0ccd 0x3ec25a4abb8dde)) (q (w 0x2afe0f882e2957b 0x1532560c09b017d 0x16e42f54ac388ba 0x4145534ac58b6e) (w 0x2b1e035813e954f 0x62a564c10105c1 0x136c2a64acb8d5a 0x179e2f3854c959b)))) (q (q (q (w 0x8a2567c3691541 0x3e2568c1c7038a 0x3b40a040098012 0x14f43f24ad380be) (w 0x2b5e035822895ab 0x1c9407080dd09cd 0x2b6638586cb0cc2 0x1f9256dc3c10b21)) (q (w 0x120c24f4add86d2 0x2b86192837495bf 0xf92571c5c30c61 0x32c0044ae580d6) (w 0x2ba6018838295cf 0xd5e195835706e9 0x245a529c05b14a5 0x29241164aeb8906))) (q (q (w 0x7245744aed8282 0xea428a84b895d3 0x4041714aef81f6 0x1274215850e95e3) (w 0x2bd600d838495e7 0x257257bc8af027d 0x1ca214fc299053e 0x224c00d8011002e)) (q (w 0x152c4c983e695f3 0xd76371835c9327 0xde4371c8f50455 0x2bf62fb865095f7) (w 0x5024cdc99b0a99 0x1a9c09f4aff94b2 0x2c0e39c822a9603 0x30a582c8c705c1))))) (q (q (q (q (w 0x12e20cac0c9032a 0x294a583c0fb0752 0xbfc3084a538d4e 0x2c2e1c583e29613) (w 0x1f6a586c6e10e81 0x14f43ec4b0f8a7a 0x162e1ad858a9623 0x1f52589c9110a8d)) (q (w 0x194c48e4b158a7a 0x2926524813e962f 0x194c5504b198456 0x1bbc55783789637) (w 0xa942a58737163b 0x2c862208478963f 0x1532591c4db0a8d 0x138c2a3445f88be))) (q (q (w 0x2c9e2e08648964b 0x2ca60e681c9059d 0xb4a593c5bd164d 0x22bc2a54b2b8bf6) (w 0x2cbe1e684b6965b 0x2bd61de83c315e9 0x1002598cb050dc9 0x8421cbc473072e)) (q (w 0x2cce2ca8591051e 0xe5a518ca571461 0x252c23e439780fe 0x18f4301447d87fe) (w 0x18f64f284b30712 0x2bea59ac1f305b9 0x18143ed4b3783e6 0xfac24e4b398fca)))) (q (q (q (w 0xa442f243eb8906 0x2cf655089ab1677 0xb7255bcab7162d 0x24f43da4b3f86b6) (w 0xe1a5a0c4d109ba 0x2740c24b438916 0x2d1e05380be968b 0x170c37788d5162d)) (q (w 0xa94554873b0e82 0x4043ee48d583e6 0x120c1f584b29553 0x2d2e19a837a9693) (w 0x2d36080835b05c1 0x6325a7c3a90965 0x8f20c6c10106b6 0x7e416f48ed91da))) (q (q (w 0x7ec1714b5186b2 0x25743648667154e 0xdfc1ee885896a7 0x14cc2594b558702) (w 0x1644119859296af 0x2d6e22583d096b3 0x10242864b5d8b12 0x11ac2b1450d8a26)) (q (w 0x179432545138a5e 0x2d8632c861096bf 0x54a5b1c6570c21 0x4643864b658106) (w 0x13dc2504b678226 0x2dae3a985ea96d3 0xf425b6cb5d0c91 0x11c5324b6f8092)))))) (q (q (q (q (q (w 0x2dc61d789a894cb 0x2dce17a8047029d 0x2dd62a388fb0951 0x30a5bbc3af1219) (w 0x190c17b4b799642 0x2dee25b84b500a6 0x54a5bec1230969 0x22fc4544b7f80f6)) (q (w 0x2e0e03b83869703 0x2e161548467142d 0x12dc25a844907a1 0x4640a84b878916) (w 0x15325c4c071035e 0x54a5c5c5f3142a 0x5325c6c14d008a 0x24ac2c34b8f823a))) (q (q (w 0x164405185929723 0x2e4e28d854a8147 0x15ca5cac36b0c99 0x29da5cbc5a50ace) (w 0x4ac3864a778522 0x120c25b4b99824a 0x2e761cc84a09737 0x28da5cfc20f1311)) (q (w 0x18d2543c2b3150e 0x2e8630b865314f2 0x28a5d1c04f0429 0x12a25d2c5a50ace) (w 0x10142854ba78212 0x2eae1cc84989753 0x8525d6c8bf0955 0x19c4c24baf850a)))) (q (q (q (w 0x282e1a08a0a930b 0x2dd25cdc12f1735 0xb7a5d8c4d50a2e 0x4242554bb3838e) (w 0x4fc0338778976b 0x2ee62b38602976f 0xe6c24c4bbb87a2 0x132c263860910ba)) (q (w 0x1dec266840d1776 0x1324259837d0582 0x181c4374bbd8996 0x2f06302885c977f) (w 0x182442e4bc390de 0x12d40688bbc978b 0x12d25dec4c90996 0x2f1e26484cb01a2))) (q (q (w 0x10341ce856707a1 0x18bc13a834e9793 0x16bc16a860d0af6 0x180c5e48bbb03d2) (w 0x166c2bb462f881a 0xb8c36e873d0b0a 0x157a5ddc38103e6 0x1394432886f0cb2)) (q (w 0xdfc0358a3f153a 0xe745dd44e581d2 0x139442c83c110d2 0x217431785ff0596) (w 0x56c0b087b70936 0x12cc07d8131031e 0x132c2668845096a 0x2f1c1be84c70992))))) (q (q (q (q (w 0xc243cb83071036 0x21ba0b0cbbd1062 0x289409d44e58c0a 0x18be07484dd0bff) (w 0x1842512cb6109c9 0x21742728bbb8ca6 0x131c265849b177b 0x1824418416182c2)) (q (w 0xd1418388b2978f 0x574418881b06fa 0x4fc3db80ef00d6 0x1814437862f11a6) (w 0x1c8c353810906fe 0x21841c08859176a 0xb4415b8ae882bb 0x132c24d4bc985ae))) (q (q (w 0x39c09d4bcb898e 0x4fc035881a979b 0x2f2c42e4bcf860e 0x2f3c512415d82ba) (w 0x2ed439186a70212 0x132c24d885d0702 0x2172512c865098e 0x157a5e8c0ef0936)) (q (w 0x2f4409d4bd38cae 0x1a9c0ae8a251062 0xe0442c8bb50e46 0x218408484c70996) (w 0x13242638bd282bb 0x12641fa860c944b 0x2f461ad837887eb 0x1edc377815b0faa)))) (q (q (q (w 0x293c5da80e90e46 0x156415483f510ba 0xfd626384cb0702 0xfd42acc6570ab5) (w 0xfd651284c9098e 0xfd43bc84770ab1 0x12521fac4c70992 0x2f1a23bc0e909ba)) (q (w 0x21bc3db8653127a 0x2f2c42e860508ee 0x21945da871b120e 0xdfc1c0815d07ea) (w 0x57643084c7099a 0x28421fac5af0c19 0x1c0c1bf83810b36 0x56c40887d488ef))) (q (q (w 0x156618a83090692 0x1b842ac84770c1d 0x18c413a87230e3e 0x131c1fa88590c6a) (w 0x2e543ea4559899a 0x9742ac84ab021a 0x18c431a8275062a 0x133443687f50702)) (q (w 0x20c2266c4c70992 0x1c6e18485598c0e 0x1e5c266886f0c22 0x21140b0886102ba) (w 0x289615187b8899b 0x6ec3ea87b70ef2 0x20c440d81b1036e 0x2194184830b0abe))))))))) (q (q (q (q (q (q (q (q (w 0x131c26484cd0c22 0x5840ae879710c2 0x194c437415d908a 0x21740ae860502c3) (w 0xe045da415d9796 0x207640e8722899b 0x2e5632782930349 0xb5c15b81e906f9)) (q (w 0x146c5ba4bcb85a2 0x12825ebc10d17ab 0xe044734bd98736 0x2f6e0f482d491cf) (w 0x2f762ee83bf0b21 0x434565cacb0e45 0xd6c5efc8e70a36 0x120c4714be18faa))) (q (q (w 0x6dc0d8816497c7 0xe0456584ae97cb 0x6c008837c895f 0x158c22381a49597) (w 0x2fa613981ea97cf 0x127a5f5c3811569 0x185c4b14bed874a 0x152c2f4858097df)) (q (w 0x14fc00845e990d2 0x95418a8a99156e 0x1fd40b48165049e 0x2fc630b865310da) (w 0x260a5f0c1a917c1 0x2fc61be8bf10a0a 0x4421285cb0c6d 0x16bc20083fd0882)))) (q (q (q (w 0x15c0358859073a 0xc1c3cb881b153a 0x182441882d10612 0x1edc0b483150642) (w 0x2f6a31bc37f10da 0xdf431b8bc7068a 0x18de0ae8bf110ba 0x196430b836b13e1)) (q (w 0x14bc213801097b7 0xd145e34bf38aca 0x2fde18a816917eb 0x5ac0d68bf30abd) (w 0x13fc31c86350c36 0x186e5fb865910da 0xb4418387011035 0x11bc3bc86091062))) (q (q (w 0xdfc289856310b2 0x19c51f45138a5e 0x293c43088e910b2 0x63c3cb877901d2) (w 0x4428981b10366 0x18cc26884fb0b86 0x5a40b283210c6a 0x19645fb861b0f6e)) (q (w 0x2fc442e863710ca 0x21141bf886d0702 0x258a289c37d02ba 0x167c46a461b8cb2) (w 0x2f2c43483071036 0x14fc32485d50bba 0x21b449e85070022 0x5a42fd8653068a))))) (q (q (q (q (w 0x144c3bd831f02d6 0xc7e1be815d108a 0x12da289c46f0ac5 0x20c231bc4b50892) (w 0x64c304814d0612 0x23a60d7897891ab 0x18324b1c30905a1 0x194c58b86030ad2)) (q (w 0x206a2b4c0d701b2 0x140449d4979854a 0x15a25e5c85d147f 0x64458d45698c2e) (w 0x64e068814d0326 0x12725f8c5ab0c19 0x2174306856b8ad6 0x194c30b86030c12))) (q (q (w 0x3640c983091062 0x273c47340d781ae 0x35c3ea88110dbe 0xfcc2d28b8681af) (w 0x12dc0b9814b11fa 0x2f1a0b9c0d101b2 0x23540b341938612 0x2f2c06880d9096a)) (q (w 0x12dc224801b02e6 0x21b406b8861096a 0x15a418a80d101b2 0x59c0c38b1481af) (w 0x6c51f885d17ea 0x21b425a84b70892 0x59e18a80d101b2 0x20c41a2896f0f6d)))) (q (q (q (w 0x17a20b9c3810c12 0x297c28a85d50bbe 0xdd41bd83531636 0x1c7c39e83810ca6) (w 0x20c22f4c8bf0e56 0x4ec07385e91362 0x21b43fa86ef0d4e 0xe045da8109064a)) (q (w 0x2a244328bb50e46 0x5cc42e83810f6e 0x17a40bb849a8bd3 0x59c430817310ba) (w 0x15a406b879701b2 0x35e0ae8845063e 0x24ea0b3c42b0939 0x126a0bbc48315e6))) (q (q (w 0x27cc120416782ce 0x11dc5e7806b1036 0x126a18fc13f00ae 0x7a4019456995e6) (w 0x15a406c83870736 0x1fd40f6831f10b2 0x4fc02b86ef0e3e 0x5c404881090d4e)) (q (w 0xe045da87230d52 0x181c418817710c2 0x219443784e302aa 0xe040848a450f6e) (w 0x21bc19b817710c2 0x280c3bc40918f6e 0x15c041807b10b2 0x15620b8c37f0702)))))) (q (q (q (q (q (w 0x3640b4831512c6 0x2443cb85690c02 0x1c6c0a9409190de 0x21bc0aa817117c2) (w 0x120c430837d01ae 0x13444c14171908a 0xdf44bf837d02e2 0x5de4bf837c82e3)) (q (w 0x11dc3098bcf0ab1 0x2ed439186a70e3e 0x206a18fc1090702 0x166c2da886917d6) (w 0x114c1fc8401077e 0x1344281854d0022 0xc7c42c839b0942 0x1cf4395813f00ae))) (q (q (w 0x1c8c38f88bf0d4e 0x120c4308109176a 0x21bc436838102ee 0x2440b8879706fa) (w 0x2194422815d01ae 0x5de1ad84ae82e3 0xd6c5ef863710c1 0x55c3ea81670036)) (q (w 0x2440b880d901a2 0x5740aa884510da 0x2faa048c86501ae 0x2cc41ba415d8b42) (w 0x21bc0488bc082e3 0xa8c1bc409181ae 0x12be2ea858088ef 0x17a6190831b0c99)))) (q (q (q (w 0x235630389651061 0x237a473c6570c19 0x25be1ad810d132e 0x244437871b16c5) (w 0xc1c2ac471b81ae 0x169430649979036 0x280e2cd861293e7 0x20c251fc4f50941)) (q (w 0x13e449d4a89977e 0x35e06b8a8895e7 0x2fac0f9806b1605 0x206c4348859054a) (w 0xc1c2cd85a50b5e 0x195c06b86110c1a 0x2114048871b0f2e 0x35e0d985628123))) (q (q (w 0x1c6e25980510969 0x2fac544c5a510d1 0xf8c37e89571607 0xe042d7885900d6) (w 0x2cc62cd884506fe 0x2cc45dfc5b11035 0xf240b380169663 0x120c38d84b70992)) (q (w 0x2cc43cb81211786 0x2842598c09110da 0x12e25e1c37f0702 0x2f3e0968bcb8792) (w 0x13fc27d8165002e 0x114c5aa4bdf8026 0x12244368bdf0ab6 0x2f0c43286590e36))))) (q (q (q (q (w 0x2f7e2cd85af10b2 0x2c545e8c2a517a1 0x1cfc37789f517be 0x166c40d8beb0e82) (w 0x2cc42d288690b62 0x20c2598c091108a 0x120c38d4bdf91e6 0x217447e84e497c3)) (q (w 0x1aac36f44e597c2 0x2fce1ad818b0d57 0x1e5c58a810115e2 0x2c5628a81f311aa) (w 0x2fce0808bf31699 0x206c5efc60717bd 0x13962728155162a 0x211427288fd10dd))) (q (q (w 0x1652272cb310122 0x18fc3064b158416 0x110c244801697eb 0xffc4a584b70972) (w 0x165a5fbc047009e 0x12dc38d804f0c7e 0x2fe62fe83cd0c1a 0x12e25fdc3a70aed)) (q (w 0x16542c8804f17ea 0x139443483cd17f2 0x27ca272c0911662 0x4340bb4b318cae) (w 0xff41cc8bc082ef 0x299418f8859078a 0x173c0f5431f8ace 0x5c1cf85730aee)))) (q (q (q (w 0x1dec30184cb091e 0xc7c3cb830b12ca 0x159c5d285dd0c76 0x4c422886d0c26) (w 0x139443080910016 0x194c4378b3110ca 0x2ed218fc9f30b4a 0x168c03583e31182)) (q (w 0xc1c184881b0f2e 0x157a5fac37f0702 0x17dc5ac4bf9835a 0x2ffe2d8860e97fb) (w 0x219432b8bf50c21 0x2da42b6860c97eb 0x237627b865711ba 0x2fd44188bc510ca))) (q (q (w 0x2f9408c81a496d3 0x19c09f4bc58026 0x2ede0d98bb697eb 0x3006229859d07b9) (w 0x1a9c3818bb70ac6 0xe045da87230e3e 0x1e5c084852f06fe 0x14bc058831b178a)) (q (w 0x13e400b816502d2 0x131c302885d09ea 0x219432b801310da 0x2edc600856482cb) (w 0x1c8c38f86a70e06 0xdfc1c08109176a 0x2ede298855e898f 0x131e26387970362))))))) (q (q (q (q (q (q (w 0x954190831b16bd 0x1594264844302d6 0x156a0b5c0130abe 0x103420484c908f6) (w 0x5da190cbe50376 0x5de3ea81550a2a 0x1c0c0bb8c010ab5 0xc843cb8bb50e3e)) (q (w 0x21bc0b284c702d6 0xe041ea865716d2 0x21a4432801306fe 0x2cec326416590c2) (w 0x195c1fa416b8c92 0x21940b2885902ef 0xc7c42284e50122 0x5960f98a448123))) (q (q (w 0x57439f89f51421 0xc861bf83810b42 0x1e5c263c30b0c21 0x16745e14a45899a) (w 0x206c522871f0e06 0x21841fa88590642 0xc7c434884509ca 0x167450843218122)) (q (w 0xe045da871f0e06 0x16c43094a4586fe 0x1e5c5b4c30b16bf 0x16d45ef4a45948a) (w 0x2164329886f1787 0x16bc46a4a45948a 0x11845aa4bc590de 0x1e5c3298bc510b2)))) (q (q (q (w 0x1cfc4fa89cf099a 0x291440d859f17d6 0xc7c43480910642 0x24642284e510c2) (w 0x250218fc3991375 0x159c58a43218906 0x1b845a644e5878a 0x2c562fc871a948b)) (q (w 0x126a264c4c912c1 0x5c5654961890e 0x4845e54acb90da 0x2f2e13b85d2969b) (w 0x15da5efc48712ed 0x18742674be58ace 0x11143274c018a4a 0x17e43184c038886))) (q (q (w 0x108c2138499180b 0x2b2c242895a980f 0x16bc4b2495b980e 0x302e18486109813) (w 0x5744344c0d8cae 0x255c5818844981f 0x2c0e3068bbf0b36 0x1f5406bc53101ad)) (q (w 0x1b840328af10ef2 0x2fac15287410456 0xc1c3cb881b03e6 0x257c3ea4c118612) (w 0x1b84422830d040a 0x86c0f98beb0e82 0x18342cd8b631822 0x2efc4228b030d76))))) (q (q (q (q (w 0x16c430647418c1a 0x18343a08a889607 0x198c3db47418cae 0x134427484ed10ba) (w 0x126a331c37f0702 0x181442e8a89890a 0x1d04229806b0cc6 0x3046244871a8cc7)) (q (w 0x1842609c4e91511 0x2f020c9c5530326 0x16644344c139826 0x255c115815d03da) (w 0xf8438386fd0d86 0x1de42d182a700d2 0x11bc222844110b2 0xe046098acb08d6))) (q (q (w 0x1d04229884506fe 0x7b44c488689827 0x1b0c4ab822b02ba 0x1a41f087070dfa) (w 0x1de42d18c15854e 0x11ac237844110b2 0x114c1bf83811596 0x198c2d78858982f)) (q (w 0x217430681930f2e 0x17f426784e90aa6 0x305c0488c130bee 0x1de20c9c8450e82) (w 0x11bc2208859182a 0x13ac331cacb08d6 0x166c229837f0702 0x198a609c6590c1a)))) (q (q (q (w 0x198e229837f0702 0x16bc3cb81bb08f5 0x122442e886102e6 0x1864267895b0c6a) (w 0x304c2af8663081a 0x244422860d0b36 0x64c43786590e82 0x110c2928aca8123)) (q (w 0x206a048c7410122 0x184a048c0911606 0x195c04841738b5a 0x64e32b8b028123) (w 0x198e39f89f516a9 0x255c0ae8b9710d1 0xf8603483e10dfa 0xf824adc9910dd1))) (q (q (w 0x206c2d1837f0702 0x108c22988451606 0x1de42388859084e 0x195c3a0809108ea) (w 0x21a4331815c8123 0x11842cd88450b4a 0x24443285af10b2 0x17ca0aec60d177e)) (q (w 0x10c45ce43e1854a 0x21741cc8b97135e 0x159c437886d0c0a 0x1282331c15d0ca6) (w 0x23045aa47418862 0x216423088a90b3a 0x13345e287968ef3 0x167c5f5873f139e)))))) (q (q (q (q (q (w 0x21bc4228bc31036 0x21a239fc15d0ca6 0x198e2d7873f0cc6 0x168c5aa8abb0e0d) (w 0xc2c418881b0662 0x1cfe42c861312ca 0x16c42d28c0f1035 0x166c5aa86fd12ae)) (q (w 0x25e439f48c190b2 0x13343cb86130616 0x216423088c110de 0x194c331809110ca) (w 0x1562266c84502ba 0x21a440d85670ee2 0xf7c2ce85a300ae 0x133438f870307ba))) (q (q (w 0x21bc331885908c2 0xdfc43683810ca6 0x13360ae809110ca 0x27842acc4d11275) (w 0x264450489968cc7 0x217430986630e5e 0x211446083810c0a 0x2194266886110b2)) (q (w 0x23543cb46638122 0x198e42288c10cc6 0x1334430831f1781 0x2162331c663099b) (w 0x21943318461099a 0x2fdc2ca40918122 0x13362d583c11666 0x2440b046638ace)))) (q (q (q (w 0xe641fb409182ba 0x5862fe897682bb 0xdf239fc44b0c91 0x12d44bf8121022e) (w 0x146c2a3437d8906 0x21161e884b28ee3 0x12d2436c39915bd 0x2fa42b948c18912)) (q (w 0x1f5246ac5fd0aee 0x6dc0d488650a36 0x265e181809092f3 0x184a565c32f06e9) (w 0x47c5b94997932e 0x219428d877896e7 0x256408d87d516c6 0x1804241886116e6))) (q (q (w 0x21a404887f5093a 0xdde15283768ef3 0x2ef23eac2a51575 0x16c44c085af0ef2) (w 0xacc53a4779932e 0x265e49f82f892b3 0x1de604883030ef1 0x1262571c4d115c5)) (q (w 0x19544704bbf89ee 0x2f0610482f491c3 0x2f0e048859b11fd 0xdf43db897910c1) (w 0x152c2a6851509c6 0x2d543818731029a 0x2f0c5b1886508c2 0xc0c3bc839910b2))))) (q (q (q (q (w 0x2884541437d8122 0x25e61818bba90cb 0xdf61be886f0122 0x1fd41be83a50fed) (w 0x2ef41bec7790122 0x1fde2d788fe8ef3 0x19225aac5d514bd 0xbf45e34bbd8a56)) (q (w 0xdf442e80910ef2 0x1de617d82d086fb 0x217617d81e11371 0x1c424dcc33106e9) (w 0x222400b80110036 0x1d761b1875c9787 0x12e425a83cd1685 0x2f1601881ea9687))) (q (q (w 0x16042c2828103f9 0x18cc2b78a0083fb 0x2f1e456861714f2 0x4400b801b0ea9) (w 0xc6c0b44beb8f4e 0x11ac23880168637 0x303e1b08a5e97ef 0x231c609c10905c1)) (q (w 0x9d4189825c982b 0x2d5a60bc6350c62 0xc6c0cf4b578912 0x43c55f81d69833) (w 0x257436486670d62 0xa4c22885e483af 0x200429e864e8527 0x1f2c1a981090baa)))) (q (q (q (w 0x2bc45d982e30b06 0x2acc35d88c712ae 0x166c2d58809054a 0x1ce45594c1b838e) (w 0x20241d782a50b0a 0x1ce60e3859b0b4a 0x43436f89cf0951 0x8943f348df91be)) (q (w 0x307e30287fc983b 0xf9a610c6070fd5 0x21c3f34c2393ee 0x309615482a50ede) (w 0x1d40408b870e11 0x1f9a613c08b0b5a 0x1b0c1128c298b62 0x30ae0e281c70e6e))) (q (q (w 0x1f2c3fc88e90edd 0x153428d846108ce 0x204c26d8c2b0a8e 0x16c44d98c1c91d3) (w 0x71c19b837b0dd2 0x107c04a4c1d838a 0x1a443ac80b90bea 0x91c00186c10d86)) (q (w 0x1fe45b88808848f 0x8943f3808b0b5a 0x1a1428d8467048e 0x6d434c87cb0ede) (w 0x30743d680f70352 0xc0e3859b11d2 0x204c09b81c5000e 0x3d2045cc2500ae)))))))) (q (q (q (q (q (q (q (w 0x1a0c1bd86970662 0x89435f82470dd6 0x309c3b787e708ce 0x22c3d68801036a) (w 0x534309859b183a 0x7140038003038e 0x309402b8813026e 0x1e1848c208007)) (q (w 0xe32988130006 0x204c0018007029d 0x195c40240038ca6 0x1b941b940038006) (w 0x1f9c35f8224800f 0x1c2417180810dba 0x71c08d81130fde 0x11402b80fb038a))) (q (q (w 0x29741ad89308117 0x89435e8b9281eb 0x2043b787e708ce 0x1fbc08a870900f6) (w 0x15c0e281c701ea 0x89604587cb008a 0xd6c0408afb0fcd 0x48c08b87ef0e12)) (q (w 0x184c2cd82251002 0x15c0e38657100a 0x22c3e58045028e 0xaa44d3408b984a) (w 0x6a43b787ad044b 0x1fac1848153035e 0x1b9432988130c0e 0x1fbc0e382e3118e)))) (q (q (q (w 0x91e04580fb0236 0x107e30386531025 0xa941bc88f51565 0xc9445987e68d0b) (w 0x1b941ba8379054a 0x1c241ad82e5118e 0x48c09081170fde 0x91c3e580fb038e)) (q (w 0x1a6620f87eb0612 0xdd40da83370f59 0x231c15486e50ede 0x71c1ad8a5d01ea) (w 0x28340f4870881eb 0x3d43f7811f022a 0x91c3e586991002 0x194c409841f0fd6))) (q (q (w 0x107c3f5830902a6 0x2aca045c0030116 0x194c5e340f5854a 0x91e17f880d0386) (w 0x2b4220fc5a51011 0x273234cc06b1492 0x1c2412e80d5062e 0xbc40f48567041a)) (q (w 0x16841a98809150e 0x1afc376822906ea 0x1ac09f86a30d4a 0x71440681c3038e) (w 0xacc16883251442 0xc5e07d82ff141a 0xc5e18b885d0fcd 0xbfc18b8a230ff1))))) (q (q (q (q (w 0x16bc34c87f8862f 0xebc45c46998b36 0x11844cd470980d6 0x70c19d81788edf) (w 0xacc53d8247101a 0x91e18b8a3705fe 0x8c43f3859b0d09 0x91c16782f50c26)) (q (w 0x28dc17f83530566 0x71c5424231862e 0x2e4c3958957083e 0x2192123c4610b36) (w 0xacc40681c30246 0x70e118878d05fe 0x200412387f70ff1 0x1f2c17f86130386))) (q (q (w 0x70e118878d152a 0xbfc0e18b631009 0x8c609184b68387 0x91e0e281c715ad) (w 0x291a167c12f126d 0x18041694317841a 0x1a161848b60883f 0x217632a859b0c19)) (q (w 0x306a432c6550c19 0x1a143c688650caa 0x2eca459c1c30fde 0x1f2c2988b1b06a6) (w 0x8a435d88c715e2 0x217445987f900d6 0x1a143c681c5038e 0xb8a342c1c30fde)))) (q (q (q (w 0xc1c308485d8212 0x195434287e71167 0x22e64f584a88d0b 0x1fe2474c1e51471) (w 0x1afc114806b1836 0x71c08482e30dba 0x166c45987e7038a 0x23d60e187ef0c1a)) (q (w 0x23d647a8c0b0f19 0x2ecc2ea835314bd 0x2bbc58f49378b06 0x1ac23089ef0d32) (w 0xc243c685af0ff2 0x166c47a88010c22 0x71c45987e70c1a 0x1a1440281c30fde))) (q (q (w 0x1a662b38ada8d0b 0x2eca342c6530d09 0x1f9a47ac3791246 0x25943c649eb91e6) (w 0x3ec1d48a6a946f 0x231c4ab82e30b0a 0x1aec07a4a47838e 0x195c306859b148e)) (q (w 0x70c3f78b311012 0x2c1a523c3070fce 0x1f2c17185850a7a 0x1aec1ad88c712ae) (w 0x71c1528ab311ea 0xc1c3f381c30fde 0x29ee18387e70b3e 0x23d455787590be5)))))) (q (q (q (q (q (w 0x1ac15284610b46 0x2e9433185d50ff2 0x291c4028a7b1012 0xc1c18487e70f1a) (w 0x23d60e187ef101a 0x202423086630ff1 0x255c3ac85830be6 0xa9455986bb0d86)) (q (w 0x70c10d880d038e 0x29ee47a8b5e948f 0x280a523ca470fce 0x291e5238a8591ea) (w 0x14f432885f90969 0xd4c1ad80fb0f96 0x1aec4638bb305c6 0x29ec3f382a51566))) (q (q (w 0x1fbc0e38a470baa 0x2d8c4028a850386 0xea454f47cb91ea 0x1ce43fc48f581f6) (w 0x1f2c40087398b5e 0x71c42e4a479852 0x29ee52388f290bb 0x1aec463885d146d)) (q (w 0x291c0e187ef01ea 0x1f2c4008a7b0fce 0x159c3a089ae8387 0x167c1cc8809172e) (w 0x203430983070fce 0x307c0e18a470d0a 0x27aa342c6851026 0x70e52381c30b46)))) (q (q (q (w 0x70e0e186850ff1 0x164c342c44b079d 0x1f2e0e18c208e83 0x184a42ec4270801) (w 0x136456149eb8602 0x18d428287ac946f 0x204a523c325065e 0x16c453dc7cb11fa)) (q (w 0x1f9c39c8a7a950b 0x141431a4739950a 0x70c52387ea94f7 0x2a7e2218564948f) (w 0x204a273c41909cd 0x308c1234ac38f96 0x1fe2123c46100d6 0x13e440282470b5e))) (q (q (w 0x127424d87ad0716 0x120c0e187eb01ce 0x91e2cd87391002 0x91c1648617148d) (w 0x1f2c40981c50c1a 0x204c32981c30fd6 0x1afc07a42478f96 0x262207ac2470daa)) (q (w 0x2bac1e0866305de 0x167c30987f91012 0x86c07a859b0b46 0x3d639c8801101a) (w 0x3d607a8a850fcd 0xc0c09180030c21 0x3d43c687391002 0x22c49b87ee8007))))) (q (q (q (q (w 0x169416480031012 0x1afc46389570daa 0xa941978ab30d76 0x25043d685b10fce) (w 0x70c3f581c5038e 0x1e3439c88010906 0xe561859b01ea 0x204c19789410f59)) (q (w 0x1fac0e287cb0592 0x1ce440084830386 0x1fe43318808838b 0x1afc55985a30b3e) (w 0x1f9c15281c50daa 0x184c18583030116 0x3d43c680030c1a 0xe39c8801101a))) (q (q (w 0x1fac00186090ff9 0xdf43cb40038386 0x3d621a8bca8117 0x18da0e1c2ff150d) (w 0x109460341c58906 0x91e30b8832838f 0x2ada177c013170d 0x16dc2e4437d8c2e)) (q (w 0x1ce617f8ba08b93 0x11fa3c6c5b111e5 0xdf223fc481080a 0x39455c437d8ca6) (w 0x26b43cd44818006 0x19544d5479793d2 0x1f2e180860e8f5b 0x24f23f3c1f305c5)))) (q (q (q (w 0x2ed23f5c61909e6 0xebc09e87ef91b2 0x12aa3fcc10900d6 0x4ea3fec3af01fe) (w 0xebc2c0480191b6 0x2016084813c8b03 0x12a2404c6170c05 0xebc255480d81fe)) (q (w 0x20ce08582e29027 0x762140c2810bb5 0x45c0a648d984c2 0x23ce31d860291b7) (w 0x274a49bc5df0ca1 0x157a4a0c5990b7a 0x194c4d549ad953e 0x1de6159877893a7))) (q (q (w 0x291e02780530971 0x2a1602280490971 0x147e081851f0951 0x2b3a37dc6fb0771) (w 0x17343184a878caa 0x2ace081813e953f 0x197a32ec0030cb9 0xc335465f8006)) (q (w 0x198600186608cd7 0x2572333c0030ccd 0xc367495d8006 0x1b2600186c88d9f) (w 0x1b12332c0030cc9 0xc12446c58006 0x44600181108493 0xa7a49ac0031269))))))) (q (q (q (q (q (q (w 0xc56c429f8006 0x260018008956f 0x2a9a55cc00315cd 0xc5a94aa78006) (w 0xe00181d69587 0x24520ebc5b113d5 0x1ae40ff4ad188c2 0x1b2c3924ad78cce)) (q (w 0x169c34c44e789ce 0x1b2e333895c8d33 0x164a392c5ad13d5 0x8262b382090b52) (w 0x2b6643f84630f0d 0x19ee037865d0cf5 0x17ca359c6670d65 0x4244004adb88c2))) (q (q (w 0x1d6a575c0e915cf 0x226400d8011002e 0x2c1e335840295df 0xdd41bd8355053d) (w 0x122c09484b4853f 0xfe621283f896a7 0x5a2502c1cb1409 0x11ea0b4c0d90996)) (q (w 0x9541a4447b8882 0xf342ca4b718496 0x145c385420b8416 0x80c4ea4b878a32) (w 0x80e18082f705e6 0x229a4eac2fd14e9 0x2e861ad82e11246 0x2ece38586f10771)))) (q (q (q (w 0x8aa5e3c10d13cd 0x7cc16f4bcb8db2 0x21f42d78574980f 0x16ec113870503a2) (w 0x1a9c09e4c1b8b7e 0x2f842418844983b 0x30862e38934983f 0xbca611c1f30455)) (q (w 0x22a25d1c2f11746 0xebc1ee49019202 0x309e08489b4984b 0x1bea614c0650455) (w 0x2f142b946fb8cd6 0x16ec1288bc58aea 0x42c25442518b7e 0x1f8c29e86509857))) (q (q (w 0x16f42e0835306b6 0x16f42e08bbc985b 0x30be0358afa977b 0x12aa618c35305bd) (w 0x1842619c3b7021e 0x1ac43644c358606 0x30e61b489f0986f 0x298a61dc06b0459)) (q (w 0x16ec2e083250662 0x1d2e367874a94c7 0x24d261ec05307a1 0xb0c1bd4c3f8bb2) (w 0x231c15280068587 0x25b64b68c12800f 0x306a620c6071081 0xa941bc86e91366))))) (q (q (q (q (w 0x170429886489887 0xc241284c458b7a 0x204a128c6130616 0x199c35c4c47917e) (w 0x14545d341fd83fa 0x1aec3288893117e 0x310c60d8353185a 0x20ac152859f03e6)) (q (w 0x170417f830710aa 0x227c30982510f4e 0x31042df85bd16b2 0x2222128c8fd114a) (w 0x2e9e26884db1276 0x20aa2c0c92b0b01 0xdea60dc2510b62 0x16bc1284b139626))) (q (q (w 0x31060e8822c985b 0xe2c39b85790d86 0x16fc2dd89930a96 0x2b942bf8ada8b7f) (w 0x1ba437589910ea6 0x19441a98c2f06f2 0x169444f85bf0a2a 0x9442cd85bd0b82)) (q (w 0x306c0358461054a 0x24524c9cc2d10fa 0x24741a98515064a 0x16f43298a5f13a6) (w 0x118460d82a50b76 0x54a2ddcc2d10fa 0x1e143e38c43836a 0xdec02b8069066e)))) (q (q (q (w 0xa94128859b0b7e 0x22944c987a71836 0x152c39b86ef0b76 0x16fe616887d08c2) (w 0x22241d789a50941 0x13445d384db1126 0x1bb44c8890f0a9a 0xde4128859b0dd2)) (q (w 0x16fc28a865106a6 0x16f42e085bb114a 0x21f42308c1b054a 0x9442d2889f185a) (w 0x16ec5b188988b77 0xde452c8ab28b77 0x1e1657f837a8b7f 0x9423e3c6571889))) (q (q (w 0x11844a448898b62 0x20ac15285af10fa 0xd4c59385151112 0x9442dd860b0c96) (w 0x21f2444c5bd0b82 0x16bc372889f188e 0x210453183750b4a 0x1f8c1b6810305fe)) (q (w 0x22645de87c71126 0xd4c12d82571112 0x9442dd860b0c96 0x227a12bc5bd0b82) (w 0x1b944638c070b4a 0x21041528a6306e6 0xc2c18488551056 0xd4c12b87a70606)))))) (q (q (q (q (q (w 0x182c2de85c10c96 0x2ae2128c2510b76 0x1bd41c84257804e 0x4944cf425b8cd6) (w 0x4f22ddc4870576 0x106c2a645bd81c2 0xf9a20dc45907ce 0xa942fa43e780d6)) (q (w 0x152c26a8aaa8b83 0x41c33547a78a8e 0x1441e747c781fe 0x20ae5e083d08fc7) (w 0x210619a82a106e5 0xb8a42acaab0a95 0x54a43ec1090072 0xfb42bd4889805a))) (q (q (w 0x13442a6489387e6 0x117e26f845e9133 0xee401d80410455 0x10fc21d85f28773) (w 0x10fe2988a868877 0x225c3e18bef1141 0x2296032822c913f 0x8a2100c2450401)) (q (w 0x8a60f98c2311b2 0x1f44421843f1075 0x1dc3894245905e 0x2366107859480ef) (w 0x252600f80250459 0x264e3d482fd10ad 0x26960e9832d0591 0x29202ac0a700a9)))) (q (q (q (w 0x146c3f240a58506 0x100c20e85f48507 0x72c178441d9556 0x42c2554a63839a) (w 0x2bfe0f98586950f 0xb82593c11f0e25 0x94412e4ba78216 0x1e66128879884bb)) (q (w 0x272a4dbc251136d 0x9444e349cb84a2 0xcee128833a938f 0xd824d7c251135d) (w 0x9444d8436184a2 0x2a661288a989363 0x2a0a53cc25114f1 0x94442d4a8384a2))) (q (q (w 0x46128801090b7 0x6a00bc251002d 0x94439c401b84a2 0x2bd61288af48e73) (w 0x13325dec251182d 0x94460744cd84a2 0x198e12886629783 0x80a5f7c25117ed)) (q (w 0x944502420384a2 0x99613281d884a3 0x204a502c1130e25 0x443af4bf781f6) (w 0x305e1ac895c981f 0x306e008801b0e69 0x44611c01b0e25 0x2fbe238846b17de))))) (q (q (q (q (w 0x303a616c3a90955 0xb4a607c01b002e 0x17b2622c1cd0392 0x6c3864c498ea6) (w 0xdac12e4c4b8022 0x1de653c8778989b 0x4640588c190349 0x306604b80328163)) (q (w 0x308a5f2c5a917c9 0x2572611c011002e 0x1ec2627c327065a 0xa4c0d24c51866e) (w 0x2e561b58b9498a7 0x27ec3c480f30f25 0x24de1b5893681e7 0x1daa4fdcb951531))) (q (q (w 0x1db23b5c1a9035e 0x1dae3b587ab036a 0x2fa4a2c9450f61 0x271c47c40ab8156) (w 0x97262ac655172b 0xd7c12e4c5782b2 0x113c2a0435f86ca 0x721b2caa114be)) (q (w 0x1506008801b002e 0x1e5231cc26f0c71 0x40c122497192e2 0x31664d88634848b) (w 0x2bba62dc42707f5 0x215a62ec5370a7e 0x17642f64b27964e 0x24dc2fb894098bf)))) (q (q (q (w 0xb7a49bc25d04a2 0xa062ed828106b2 0x306a4a0c0171895 0x9f40ff4c1b802e) (w 0x31864198ba71897 0x19aa631c32304b9 0x303a632c0e101da 0x972633c5270a5e)) (q (w 0x1652634c35f13fa 0x31ae2d687418e82 0x15ec636c0f50065 0x31c650a85f298df) (w 0x31ce3e080e90f41 0x31d63d580e90f15 0x23e204fc09f02f9 0x16b430748f98ca6))) (w 0x31e60ee8a3898ef 0x1d7612e89ed0eb9 0x234a63dc8c51769 0xc7d8d4e))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,421967749017640905964235219188644524998660),(3,170978219360297),(4,207993875794555023565875363844),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(42,59847953106111429574983815),(59,76169742915970285777748092),(69,548888),(71,7379454324941129851014),(72,1491011),(79,6936754982421794078853),(81,1071984270166999137),(82,9961593115210722435078),(85,53199193144132843315757192),(88,4503234736435614099234905578946695),(107,1153045213624918161),(109,968373436358566035),(121,810733705034899477),(122,16913375373),(136,212945636025492529259076435972),(153,963857191877664901),(154,963870386419851397),(174,1044952225498603718),(176,15235457225),(178,3800421130838347161622),(179,14295908557),(180,116010960257179),(181,1153058958997176526),(184,34088887443478),(185,15503655081),(187,1843401),(188,9298019301845659697308),(198,10551960978765486694414),(201,1843369),(202,62870636590030026458628232),(206,138551150149788),(225,104465887043719),(226,118211795869846),(227,1153060607123661005),(235,1499305),(236,1315079681447600132),(239,828761849185247365),(245,810742502202318980),(254,59485062437010571816014483202435497988),(255,10847144907794660253702),(256,10847144912193042309126),(257,7010587001310781128854),(258,170427993604127),(260,130857387352233),(261,8560329705974398263431),(264,819750800968704134),(265,1035927981531660455),(266,1035923583082487942),(267,1035927981128999046),(268,1035927981531652230),(274,175930249289745),(276,6004316231099708694555039738429444),(280,968389381894627481),(281,15503777959),(290,445695894385311657478219571223),(291,138001058799772),(292,1806001728584532012),(296,1040433780048076967),(299,207994783005536658841307095046),(301,25390246427791075900964868),(302,102266259734690),(306,1315111018065862660),(312,779213455983091866),(316,855784546461016217),(320,13504412838869617721399),(321,9297870650066969813079),(329,16040902799),(335,14906410421716219519017),(351,837769598330101906),(353,1441181021038223381),(359,7932928714643804070023),(366,279253416688271382),(375,1035946125218201747),(395,1071984270166646959),(397,981889732597473426),(399,14430150857),(400,139102651064477),(413,851279847053607069),(421,1135011022027194523),(422,123159530176565),(424,17247764533),(427,175930249535519),(430,14757679017633627095070),(431,860288145685758111),(432,105015642783906),(434,77380587516763741875585182),(443,175926021685289),(446,16980222140),(449,887298196832829572),(450,896305396087570564),(451,950348591616016516),(452,124804368744580),(456,1459212463857246212),(459,1044947826981871749),(467,954875284611965060),(476,6612798422729536300421297610293289),(477,12027736550504854511622),(487,963883583378350214),(488,1035941177416278150),(489,1035945575865442438),(496,1657385142991847465),(499,99135754491495030840434713),(501,1049456924973146311),(506,2097353),(508,8154384229017440518280),(513,15053020595190753755202),(515,923326993851793540),(517,932334193106534532),(519,176478126571600),(520,986377388634980484),(521,119860593524899),(525,106397573658627413568462856),(526,67798091974239577311694488451628417072),(527,116010826244260),(528,128452353245149422426816524),(541,1657381843852976176),(543,139103321907359),(550,436899746759032880),(559,1585335794821341201),(571,175926021529617),(573,941364485729869968),(574,70125962606845551457730696),(575,123159329702032),(576,14942159953224739758086),(583,981902380739747986),(599,1612420065218322502),(611,17181253785),(612,1153045214363123867),(614,8523413693780588937384),(626,1044962120633229447),(627,20605184100368234344513846969725632540),(646,1135030266232471708),(649,9445746397715132317841),(655,1540281106178498585),(656,262472003637517751443241058334),(672,981897982155915292),(684,14430150749),(692,9298167939327208341660),(693,128108340093138),(704,13614192579538177417289),(709,247718872306884616),(710,2693440830086247030804),(711,116560313163828),(733,959367336615452819),(734,10330559500991047294984),(735,3210012718392718598152),(736,1657384043480219689),(740,37480722203628425615786028),(745,138554371571884),(749,1648378493358686254),(754,131407076245678),(755,1585326998728441905),(756,140752388055195),(767,3394583752915957235732),(781,1139548159779184797),(791,3579051193653321211926),(795,118211594543254),(796,9445872506202152607909),(798,636366167704014071917781762180),(813,3579091736498281168918),(814,1751936540138848260),(815,1769950938648330244),(816,1787965337157812228),(817,1040449724912943272),(818,1751958533056086060),(819,1823994134176776196),(820,138552692867125),(821,1842008532686258180),(822,945855437886111891),(823,138552693194805),(824,176473294159880),(825,23689920553),(826,2693494877130267500566),(827,1445714860993806384),(828,3579091736498750930966),(829,178283314408939000453610389508),(831,3252489),(834,1076477972109123718),(835,3318029),(838,3318031),(839,3481873),(840,3514641),(841,3547409),(843,3252501),(844,130857387614409),(845,1396149973036507155),(848,1126030763625996447),(850,3514649),(851,3547417),(852,3547421),(853,2547999),(854,3547423),(856,3252517),(857,1319590975911280644),(859,3252519),(862,2892073),(863,3481897),(865,3547433),(866,1769972931565568044),(867,14499618272979467206722),(868,1783483730447679532),(869,262463237744553761983627837444),(870,138550679355445),(871,1842030525603495980),(873,89464347903039054343880729),(875,3547445),(876,2548009),(877,3449143),(880,3547447),(881,11843278096073809510408),(887,3547457),(888,3252551),(891,3318087),(892,14942340130748496445506),(893,252563344724350999821138575364),(895,7674552683927042113669),(896,486428896494166033),(897,3481929),(898,10920801280799883444249),(900,31133418915280303409061913),(901,14610298737421724516418),(902,756685010740740136),(903,900800198816596040),(904,954843394345042004),(905,1134987379439861884),(907,138548666343448),(908,1135045107491635356),(909,122060220809351),(910,3449175),(912,1044959372659425413),(914,15503646889),(915,130856783405215),(916,963850593599782998),(921,436899746759016496),(922,819735405523927094),(924,1139531664286195874),(925,4058770142157374619686),(926,3481959),(927,1153058958460182727),(928,70126220951341722898841734),(929,103366241173541),(931,1035908187637710950),(933,1652879341253935148),(937,3481969),(938,684627416702812184),(941,1008886589873487968),(942,56826192026963158104268957),(943,810728206269186100),(944,657604719426961424),(945,3121473),(946,2531609),(947,116560447381558),(949,725163654659670032),(951,3837359667077876072456),(952,1585320401323089951),(956,77380587336600513112514722),(957,100067639189659),(962,270242367599181832),(966,1482921),(971,900803498021822473),(972,4422080338314117699579800034803847),(979,123323420671528301392281666),(982,139104194666718),(988,3209981195945246973981),(995,15089828501747556081668),(997,140753059111081),(1002,29058629673),(1003,711649014467035166),(1009,963883583378350231),(1011,1396172513025007638),(1013,1153060607526084765),(1015,1265559328744988697),(1017,138548934582325),(1019,13490380953),(1020,31133049917338538830143508),(1022,12618036865012607426579),(1024,423386195406536724),(1026,10330568524683177787400),(1028,139103389237426),(1030,1540282755445891091),(1032,170430141227039),(1033,1540287703248609302),(1038,188570405363734),(1045,4178671614518807011346619657535622),(1049,1396163716931960851),(1056,175930249560109),(1058,69521425950599287018160262),(1059,101167217844371),(1066,123323420585954960468557890),(1069,6789226075725002719382),(1070,8744801638765309755528),(1071,8486403092793753395252),(1073,9445872498503289585822),(1074,16980443361),(1075,98966516506685),(1077,900819991636017215),(1078,120960709206217),(1080,6752319063033396625460),(1086,11437373169105750794247),(1092,887310292400414853),(1097,1062960026334036105),(1100,193528878342224),(1103,77379738772829882695811100),(1106,89464347790445215033270289),(1107,175925887426591),(1108,1540287703718486089),(1109,8117414157133750182035),(1110,140753059111093),(1111,2892057),(1112,855785096552554646),(1113,17181352105),(1114,828750302634237961),(1115,3468379737509561810952),(1116,423386197419933718),(1117,12618009843414641926169),(1118,118211594543302),(1119,3383639),(1120,122060489285782),(1121,255044061059611549399232200712),(1122,1544791853705510950),(1123,3383607),(1124,963859941059395735),(1125,154485544902678),(1126,279253415144636436),(1127,3416445),(1128,1071984270166614182),(1129,1261055728110739476),(1130,8560239617486827618436),(1131,140753462083795),(1132,8560329705973257527431),(1133,968375085693083795),(1134,16980386005),(1135,423386197889835039),(1136,139104060448988),(1137,118211594150041),(1138,689133764974657566),(1139,1900769),(1140,1139538264241643693),(1141,117112082866309),(1142,4706088538198292787914485678538886),(1143,16980476124),(1144,1062970470419103796),(1145,1157556511042060466),(1146,968389374981496855),(1147,175925887311889),(1148,16980345020),(1149,2892119),(1150,2072808),(1151,15570755737),(1152,1616848897383784521),(1153,828762947891486870),(1154,828762948696793238),(1155,3416405),(1156,128103305773080),(1157,1062973770363863209),(1158,436900847076171846),(1159,3514721),(1160,2892097),(1161,176478126587984),(1162,3579091732649252192304),(1163,1040449725517078678),(1164,9961593105315117785094),(1165,101715093651496),(1166,140754468831420),(1167,118210990170247),(1168,139103322210492),(1169,2629943),(1170,176475777458214),(1171,30239791300639),(1172,117111747322013),(1173,3023207),(1174,13490389161),(1175,1153060608666992819),(1176,20871364656),(1177,226505905651792),(1178,262470492037476332793191841836),(1179,571995400838582716211607650463),(1180,103366442524819),(1181,14765711573),(1182,9445872513898734067869),(1183,21476401200),(1184,981897982156013608),(1185,180871340670984),(1186,6198831172421740118044),(1187,103366442541237),(1188,10920940892388331790341),(1189,1044947826982305928),(1190,3416373),(1191,1153060607123431581),(1192,16980443320),(1193,725165861937872926),(1194,1044936279962443912),(1195,3383655),(1196,101167352160389),(1197,2695489),(1198,1819512527466643500),(1199,1153045213624918169),(1200,14765695123),(1201,103366241173657),(1202,15570739353),(1203,8191178615430451478670),(1204,127558517104804),(1205,101166009729078),(1206,391847256468676633),(1207,423386198426705951),(1208,6715317487940734992405),(1209,7379409246058533036055),(1210,123159530414176),(1211,14295908553),(1212,16980041881),(1213,21475328041),(1214,67102393467516392284758158),(1215,14295908485),(1216,1892536),(1217,14765695109),(1218,12101532526851584630801),(1219,270242367599198228),(1220,15503769766),(1221,954864831465685016),(1222,101708449873944),(1223,138548666081304),(1224,3449161),(1225,9297992278594801811480),(1226,12101532540045925842952),(1227,11806740463773598007344),(1228,1044959372659728548),(1229,31435650392705809278091272),(1230,1126024165952250003),(1231,7748434239113395355795),(1232,116560446799925),(1233,117661971955765),(1234,1387137825308483604),(1235,175930249445405),(1236,31435650401713008532832264),(1237,140754468847838),(1238,1153045214430617760),(1239,1135034664614461636),(1240,1139514621721690274),(1241,3449129),(1242,227052842434582),(1243,9298203972522273767557),(1244,175930249560117),(1245,14430150852),(1246,1044959370243580068),(1247,1139538264241840324),(1248,1139538264241840292),(1249,1044959372391325892),(1250,8560307186876347433160),(1251,1139514621251829917),(1252,1134986279256465449),(1253,6789226077373599047830),(1254,1126024165750956215),(1255,3514711),(1256,2810167),(1257,16980492510),(1258,824258249557745797),(1259,116558434115608),(1260,1013428127752904902),(1261,193520556818505),(1262,23689936956),(1263,436900847075967036),(1264,193520556802121),(1265,123709756727494),(1266,118210789040275),(1267,3210048754887929675798),(1268,900799093062967305),(1269,15570755753),(1270,138000387637410),(1271,3578997151558109806600),(1272,1153058958661370015),(1273,2097383),(1274,3514697),(1275,2695465),(1276,257515709381291302889053274120),(1277,77379443584413201310408854),(1278,67102393593621030745907350),(1279,127558515990565),(1280,103366375415972),(1281,1507433),(1282,76168193389470842753155196),(1283,12101501001654193168392),(1284,12101501001654193168409),(1285,828762948898234525),(1286,12282405028),(1287,31435650392705809278074888),(1288,12101532540045925859396),(1289,99135754459968184181399577),(1290,3023201),(1291,3984965147614998298672),(1292,3579082721602243469320),(1293,13023869734385554604100),(1294,990912328638914717),(1295,7379400237759766667285),(1296,101167217918125),(1297,1646776),(1298,26296165957179614920155153),(1299,3578997151558109700116),(1300,896317493198864519),(1301,109960827248721),(1302,8117414157133615865989),(1303,5192920848324896149781944565596316),(1304,18858098736),(1305,756683907134595081),(1306,154487894016080),(1307,193520556744781),(1308,1139538264241578148),(1309,4058770142157374799920),(1310,2287643984011888607240),(1311,123709353992388),(1312,67103463518287554891923598),(1313,138550545711189),(1314,238047958655001),(1315,122060220457095),(1316,163279154626568),(1317,15503794360),(1318,15570755765),(1319,391851654179397652),(1320,6789217068524942598277),(1321,1950088877972856839),(1322,9445746397715937624221),(1323,3449113),(1324,2629913),(1325,846777897163235461),(1326,1396163716931960863),(1327,140754468847806),(1328,6715326459403781218327),(1329,104465954168995),(1330,1044962122310688903),(1331,12101532526851450347528),(1332,122060220833942),(1333,123709488152726),(1334,99135754491495030840434705),(1335,31133049917342388060471318),(1336,67102393539577835217404049),(1337,1135011021691650204),(1338,101167217918085),(1339,1076461478293684399),(1340,77380587359119061139497122),(1341,9445872513898264363165),(1342,123709488251030),(1343,137453853196399),(1344,9482639885311252045960),(1345,6789226077374270161046),(1346,122060220211335),(1347,1540278906014588947),(1348,14765744341),(1349,117112082342021),(1350,828762947488833689),(1351,9445872513899606802629),(1352,1135017067729715261),(1353,29058646064),(1354,100617461948569),(1355,138004548583588),(1356,9445732860525622345887),(1357,13490380969),(1358,3579051193653321211912),(1359,1153060609606779053),(1360,140754468716734),(1361,1657456061760471088),(1362,1657456070417514544),(1363,14647012062339038109700),(1364,7895918079571503816727),(1365,15053020599039849799746),(1366,1261023840260128773),(1367,1072087508416986776079123554312),(1368,202317321011248),(1369,1261055726500126728),(1370,13208337187766832390185),(1371,168797668150216573936684183442075429158916),(1372,207993875794555024665588318212),(1373,29058629680),(1374,122060220809239),(1375,1396146123806261255),(1376,53199119357155448965939336),(1377,421967749342159459622661945971799740268548),(1378,202317321011280),(1379,1261048030589820950),(1380,1396149973036556313),(1381,175926021627933),(1382,1585335794821406800),(1383,1153060607727427743),(1384,3579091728800961495088),(1385,1261054627659587589),(1386,1135029716073283614),(1387,252559716987521837668862312452),(1388,9298059812248247607377),(1389,13577299091390355546160),(1390,1135012121739755550),(1391,120960709206212),(1392,21476384830),(1393,1153060609605869661),(1394,99135754491495030974652441),(1395,423386197419827220),(1396,108312969494662),(1397,3468379745757912342553),(1398,31433842382078812268691464),(1399,1008926177124515936),(1400,1396146123605008409),(1401,123709488275613),(1402,65894390187793823386845316),(1403,194065480204296),(1404,981902380337037398),(1405,3837202016899514548232),(1406,130857119236286),(1407,108202919607636518030991401),(1408,238045945315336),(1409,2097321),(1410,227053312335894),(1411,262470492037476332790507159556),(1412,17181368501),(1413,12101951378659562012680),(1414,2941239),(1415,1004420928631373854),(1416,1004420927825969182),(1417,436900847075950640),(1418,138003609215111),(1419,16980476092),(1420,31433842382079911780335624),(1421,16980361406),(1422,130870057143775310284791816),(1423,257520848090832956003411238920),(1424,1008921229187940551),(1425,1585335794821480533),(1426,1585335794821480477),(1427,76167972019532010070442038),(1428,103366442524835),(1429,138001058799780),(1430,154487894032464),(1431,1040449725516660871),(1432,1892577),(1433,70126220951332925597876358),(1434,3800308532600855928854),(1435,31435871618512959398289416),(1436,138552693473310),(1437,131407076245695),(1438,1153060608264618190),(1439,247724370334834710),(1440,5192923331759285186911614091829302),(1441,8523395679379461947524),(1442,8117490733720645378193),(1443,53198639737299335484866695),(1444,1049460773398159561),(1445,175930249445421),(1446,999917328669024391),(1447,122060220809287),(1448,170431214968879),(1449,122060220588179),(1450,140754468454511),(1451,14698602694),(1452,130857454854370),(1453,1076486768202145926),(1454,1076488417469587590),(1455,1507497),(1456,16980385976),(1457,1843384),(1458,905324690909896837),(1459,6198822165229935296552),(1460,1384601),(1461,1914090322020597840),(1462,77380476876833894348415110),(1463,1035941177416278153),(1464,103915929854108),(1465,828762948696744071),(1466,436900847076171798),(1467,3800466180031243804745),(1468,4543764891207636187702396808429704),(1469,77681416956048708681777287),(1470,999917328870596761),(1471,828750302635237509),(1472,1860043277261791305),(1473,63778253305456582278062212),(1474,486445940870971409),(1475,119687567288493311217205314),(1476,828749752879423623),(1477,4058752123909836505136),(1478,101165808427143),(1479,968375085693132953),(1480,13614192579538177277990),(1481,1585320400987488287),(1482,9445872497402972487837),(1483,15839584452),(1484,6752265023136403062824),(1485,968391031162069127),(1486,14765695177),(1487,127006882062471),(1488,32989040074774),(1489,69520245219352135872135336),(1490,15973802081),(1491,1396163717401862163),(1492,8265136760400524206236),(1493,120960574963913),(1494,227054990180374),(1495,1035925232349929606),(1496,563003285842878486),(1497,2150187984958800258232302042628102),(1498,1540278906014588953),(1499,1153045214430232735),(1500,137454457340082),(1501,2072760),(1502,77380587633858430155210914),(1503,1139534415078768836),(1504,9445872507299181199522),(1505,981901280825409620),(1506,8707908162161353261224),(1507,3210048754887929675807),(1508,887312493034512518),(1509,11474343214599618478088),(1510,1261037034668236822),(1511,999917328669073543),(1512,175925551767583),(1513,123709958095008),(1514,436899747228540950),(1515,436899747228737567),(1516,120960574890117),(1517,139103321841823),(1518,1044962122311262409),(1519,14295834771),(1520,122060220833927),(1521,118211795476633),(1522,127006747730084),(1523,633893310382754741953678794902),(1524,1067452079008948356),(1525,981897982155882520),(1526,120960574963845),(1527,9298172442926567202940),(1528,17181761737),(1529,423368603623178265),(1530,1261048029516054545),(1531,1540314092601532489),(1532,9445746397716004724893),(1533,70126036420845093461983364),(1534,138004683096295),(1535,17181376681),(1536,1013430877135978650),(1537,140751515803838),(1538,1153060608667254995),(1539,1396172513494884393),(1540,13490364569),(1541,17181352089),(1542,15100977305),(1543,981897982156111924),(1544,122060489285767),(1545,1396163717401862169),(1546,1860034479021023257),(1547,14905446627756328017964),(1548,7231862353554427674757),(1549,981897982156128310),(1550,1950072384023330824),(1551,8486502191235465855176),(1552,2535571103424878000936832075251758),(1553,1135026966690889852),(1554,99135754595085519656919108),(1555,1860034478551121945),(1556,89464347790445215167488017),(1557,1540282755446136851),(1558,188029843726358),(1559,31434764813864688064708633),(1560,170437120548902),(1561,1540287703248461831),(1562,17181368473),(1563,1319612968828518444),(1564,1153058958661312671),(1565,89464347903039054343864345),(1566,1035941177416278183),(1567,2251609940426824538008949281472556),(1568,10921215642752396894216),(1569,828748653367795848),(1570,12349513891),(1571,1860043276791914518),(1572,1914090322020597808),(1573,10847144917140509089798),(1574,860289794953199775),(1575,1819512527668027438),(1576,756690507694317608),(1577,72241804224151581202047126),(1578,9335065932171148804253),(1579,6420241645857945133211),(1580,77380587633858429484122274),(1581,71637415024765417651994760),(1582,1008928925768999008),(1583,13577290084191503253551),(1584,767611684168205080125381959686),(1585,619027450555899340452879679642),(1586,15089819494548301324294),(1587,8302039248048468779060),(1588,4503148070659668846165739286274198),(1589,69823804974946434319433862),(1590,9298226474024447312005),(1591,9298203956026310459525),(1592,1589831148581290032),(1593,8264843990133075779605),(1594,5829873772402676318229),(1595,140752992010409),(1596,1139538264241578153),(1597,31435871731111196889497625),(1598,1950106471098425364)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2610841,get4 s2610841 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2610841 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23ee4f088fb1025 0x1c4a63fc1130e69 0x174a640c08100ea 0xcec16b4c83885a) (w 0x321e2d88964990b 0x1d62644c661170d 0x31942014c8b8dde 0x307660e8722991b)) (q (w 0x2282647c35305c1 0x181444d4c918c0a 0x115c1da86789927 0x7e42c144578a32) (w 0x171461041f98bb2 0x3256089875e9843 0x325e27684fd0035 0x210a64ccc8b06f1))) (q (q (w 0x31945554c9b8c0a 0xaa4518813e993b 0x13fc4904c9f80ce 0x328e14e83789943) (w 0xf92652c5e30ca1 0x194c64d4ca78e06 0x1e363c685b10c1a 0x972623cc470d39)) (q (w 0x20744094ca9856a 0x303a40ecb1b06a6 0x4f2655c4eb09f6 0x4645024cad80ba) (w 0x100422083d2940b 0xe742bd4caf87fa 0x8f2658c5b303c6 0x32c211ec1dd137a)))) (q (q (q (w 0x26f60f1839d18da 0xe12636c11918fd 0xa1410c4c7f9452 0x1c4a10cc243047e) (w 0x237a121c1250256 0x153246fc51b06b6 0xd8c4fe4cb188ce 0x19c154878493fb)) (q (w 0x32d62d887ca9967 0x31da5fcc53117f1 0xda413c4c778602 0x32de35b8b8684f3) (w 0x2c1e1db83b5160d 0x17ca65cc44502d5 0xaa41bc4cbb88ce 0x13962d984e4997b))) (q (q (w 0x32fe15682ab04b9 0x297a60bc355182d 0x3152660c5df06d6 0x173448e4c5589fe) (w 0x13cc1b083649987 0xd9648e86350b9a 0x4ea662c32513bd 0x271c31a4cc78206)) (q (w 0x17ac50a854a9993 0x17be3a985ee9997 0x281a666c5af1091 0x113c5504a0780d2) (w 0x334630b864b199f 0xb5c4b1856f125d 0x240457f492f8612 0x192c55085d50a2a))))) (q (q (q (q (w 0x2cca480c3af0c2e 0x1d4c56d46858d0a 0x334e60e84a892c7 0x33561d481ed1311) (w 0x20d260ecc1d1025 0x1fe641e882f0ff2 0xdac4d88cc31531 0x2bc12e4cd79542)) (q (w 0xe740f48576815f 0x336e027859499b3 0x2f9266ec5df0b25 0x1c3a66fc39d03c6) (w 0x338600d8011002e 0x2f9a3b2c7650591 0x94466e4be78a5e 0xe544df4cdd84ba))) (q (q (w 0x338e2798634937f 0x7aa672c30d12a1 0x9a42ba4ce78016 0xd8c6264269978a) (w 0x5f613b817c978b 0x9de5e085df138d 0x2f022cbc2eb0b2d 0xd1c13b4c4d8bbe)) (q (w 0x33a62f28a5e84ef 0x3240608287055d 0x2a361818a8c850f 0xd9262ecc5d159d) (w 0x141c31843658c2e 0x14fc6704ceb8b96 0x14dc4a04ced8a6e 0x33c61fa883499df)))) (q (q (q (w 0x27c43e84cf38c12 0x4fa67ac35306b6 0x194c6794cf780b6 0x33e60db856499e7) (w 0xd22674ccd119d1 0x32e44e94cfb8626 0x170265cc53112be 0x1ac3c24cfd8b86)) (q (w 0x173431c8a388f0b 0x2ac42c0889c8c73 0xa7462745818b72 0x33fe32989f29473) (w 0x13443a98cfd11e1 0x168c2538b770e3e 0x20f41ea885f08c2 0x1d344ab8afe99fb))) (q (q (w 0x17541b483e1105e 0x146c4e98b1b0fa2 0x20f442f8cfd0a2a 0x11842d183d50c46) (w 0xb641224cfd99fe 0xf5403587f9183a 0x32e43e84245907a 0x33d40f989e7021a)) (q (w 0x1e4c3fccb63131a 0x188c41e885f048a 0x20ec329861707aa 0x194c40b8cfd13e6) (w 0x1a72122ccf30c12 0x311c5594cb9982a 0x31545ed87d10206 0x1fb43c980f300d6)))))) (q (q (q (q (q (w 0x2f6c09b87f897b7 0x20ec67f883d10be 0x185c329824519fa 0x33cc304881707aa) (w 0x25244fb8994848b 0x19644f947f9803e 0x158c27d8c6693ef 0x2f6e0d886590aca)) (q (w 0x30fa62ac5df062d 0x314c3504c3f8bae 0xdea350c3690236 0xe9c2bc49139226) (w 0x364265848e8af3 0xae44e6832301b3 0x132e15989d48647 0x1bea4eac11b18d9))) (q (q (w 0xcec3ae46fb8702 0x21604289bc8677 0x272a21fc43f18b9 0xe045d9475d988a) (w 0x2c600980b0937b 0x308217dc2fb0ef1 0xe0458345b78b6e 0x16e62dc8c3e8ef3)) (q (w 0x1072002c00518c1 0x1034058441d86fe 0x272e0818bd48163 0x2bb220ecab10839) (w 0x19645f84aed80d6 0x2a844638c8e960f 0x20125d9c5150d3a 0x16944b2480580d6)))) (q (q (q (w 0x30fe26e854c9843 0x4244028bb319a5 0x2eea402c65300d6 0x31761228c5385fe) (w 0xfd2630c9b50d39 0x323e4248c6d8ca6 0x194c5738bb30275 0x335c4314bb38212)) (q (w 0x323a679c51519a7 0x26c41be4bb39766 0x14fc29b836b17d6 0x137449e8788991f) (w 0xb342bd4cf589a2 0x33f62e5839506fa 0x340629f853717d5 0x194c5d983f50f35))) (q (q (w 0x145466b87ce9767 0x2ece62e8bb29a07 0x2ecc682c3091775 0xebc5134bb3848a) (w 0x34262988cd69a0f 0x40c3e98d07109e 0x1fc4329806b183a 0xcf46798b76983b)) (q (w 0x25444278b41125e 0x30743ca898d16c6 0x185c16088510fe2 0x20164028b418ca6) (w 0xdec376890f187d 0x118419283450f86 0x254444b892f054a 0x194c3d1830916c6))))) (q (q (q (q (w 0x1e2c6478cd6983b 0x1cca61fc6530f1e 0x323e19282a508c2 0x1ebc3d5836b1361) (w 0x24bc1a28c8f09ba 0x43461f830912a2 0x194c480835313ce 0x30740f985a1075e)) (q (w 0x2f1e1ad8bc69203 0x1e3c3d08d090f15 0x175439e8afe987f 0xdac4548a5f0e3e) (w 0x24bc66b89b10a2a 0x2d8c4a888070fbe 0x24045e38c3f0612 0x30740f983af0b42))) (q (q (w 0x20163298b41100a 0x2ddc480cbd71a05 0x24bc1a287b109ba 0xc245b18951104a) (w 0x1fa41d78a4f0f22 0x2ecc40288271032 0x91467f8c5d0ca6 0x1bee21c86fa900b)) (q (w 0xfd22c1c92b0b05 0x2a942c9492b8cb2 0x1a8c0f685750ea6 0x2bb40a0858d03a2) (w 0x168c03585a50ace 0x18243c6492f854a 0x293e2d688fc8f1b 0x502402c78d1009)))) (q (q (q (w 0x24244734aa580ce 0x2bfe2fd82f895db 0x1f8a049c0930841 0x29c463444218896) (w 0x7b44cb47e386be 0xb7c5868584932f 0x2a4c3834a7183e6 0x24c649882e09527)) (q (w 0x89a462c8c51151 0x1d2c2ed4b0d8b3e 0x99c1aa83590756 0x22a42538adb0b82) (w 0x22fc3a9837b06f2 0x1cdc39587310dde 0x118415285a30a96 0x129e316857484cf))) (q (q (w 0x22fc269872b10a9 0x31923a5c4a916ea 0x12a43a5872314a6 0x7cc4f7474b8212) (w 0x1e3c07487ae94a7 0x1f4c28a8cd69683 0x1bb448787710a8e 0xa94668835306f2)) (q (w 0x33ac3f587f11836 0x194c30b893d09a2 0x914402897118a6 0x4fc11085ec9767) (w 0x231c52b875305ca 0xde437286e90dd6 0x2c6c4d583530baa 0x194c1528b750a2a))))))) (q (q (q (q (q (q (w 0x185c49e84d10212 0x194c1a2891d0b86 0x1e2c29f8cd6978f 0x2f1c3c78beb17ae) (w 0x1fac49e8ceb09a2 0x31d25e3c6530c2e 0x194c28a851b19ae 0x1f143a54c1d9682)) (q (w 0x33f4680474b81d2 0x242463a895119ae 0x33d41338bd70f36 0x2d0460e874b0f4a) (w 0x314c0488bb3178e 0x194c1228617100a 0x1d2e3298cd284cf 0x99e1228d0504cd))) (q (q (w 0x24f4268890116e9 0x206407481090f62 0x185c4028c530f22 0x99c3f48653048a) (w 0x32f2133c2451a0a 0x3292480c467081e 0x2d6249ec53f06d6 0x2ece2b385a50bba)) (q (w 0x1d2c11382b50e85 0x22e436e85150d7e 0x225c0f9859f05ca 0x2bbc66883531766) (w 0x4241a287eb19d6 0x201c30b87a118e6 0x3414152884f0ca6 0x2094402824518a6)))) (q (q (q (w 0x287c3cd426784ce 0x1e4407487b08e87 0x7cc1d78c7a8fd7 0x287e0f98a6e9173) (w 0x123a537cbf70299 0xad427586030036 0x26c412e892106fa 0x2ecc5ac88e90bbe)) (q (w 0x248630b85670b4a 0x248444f80e90f45 0x31d41ad810d143e 0x1fac4b887431a12) (w 0x124431184a31682 0xfd430b861b0a86 0x9146298c0d0cb2 0xdb2122c267100a))) (q (q (w 0x2dc467482678626 0x1d0e60a86e48c37 0x21f409f480586f2 0x1ba444fc8c714ae) (w 0x16c447e49218dca 0x3a43e14245848a 0x149c2af4a1f8f46 0x46464a4b4189d6)) (q (w 0xefc2cb8cd0978f 0x18d42798bc30bba 0x165e307861706fa 0x1eea4cfc487133d) (w 0x220a5fbc6350a0a 0x219443b4b07960e 0x10fc4e3837c983b 0x201c3ef87c11982))))) (q (q (q (q (w 0x18b45ce443f8ca6 0x30fe1cc860d0ae6 0xc9419785970f79 0x14dc56745978ca6) (w 0x165c4c381030fb6 0x9145d986531786 0xa942b385a5137e 0x159c1228c3f1096)) (q (w 0x33542c645978b4a 0x2fda4dfc2a5144e 0x27025fbc325065e 0x2b3c1648ced03a2) (w 0x40c37387d9129a 0x194c5fb898706f6 0x26fc42488730c2e 0x159c1228597054a))) (q (q (w 0x30fc58345978b4a 0x2c2a4e0c5a50ace 0x24bc60e4b0b8752 0x169412285971382) (w 0x24be24289cc8b2f 0x270627785011281 0x172c12e892f1281 0x194c4e086310c72)) (q (w 0x169430b8c551766 0x165c3f488211032 0x20ea2cbc567048a 0x30fc4328835137e) (w 0x165c41b88170b4a 0x2c6a2cbc567048a 0x152c31cc3530a2a 0x1d5c377890f06f2)))) (q (q (q (w 0x11842ea85f30eb2 0x1e845d282a50b46 0x169461f88650f36 0x159c2cb87910f3a) (w 0x31c42a54597848a 0x273626889e0925f 0x152c457c8af0275 0x2a7a5fbc51b0206)) (q (w 0x29ec3c44a9f8c2e 0x13bc2808bea94f7 0xdd451c8378987f 0x314e05681a49473) (w 0x9241ae4c5d8a5e 0xd7652785968493 0x2da2cbcca70d45 0x14042a04c65814a))) (q (q (w 0x78c3904c6989de 0xccc4ae41e38ace 0xae417c43298652 0x9841bd433386c2) (w 0x2ed2130c32d0592 0x315c0d14c718082 0x315e2228443052a 0x303a639c35b12d9)) (q (w 0x12647c9ad038e 0x325636486670d6e 0x29ee192832f14f5 0xdac2ee8c3f1779) (w 0x146c58d89d30f16 0x9143ce878f0a2a 0x332261fc6530c2e 0x16946724ca58a0a)))))) (q (q (q (q (q (w 0xd761ae82d9149e 0xe0a161c2c30459 0xe7c20980170036 0xec445b4a4f874a) (w 0x41c67b4ca780ba 0xe0e98002997b 0x1a9435f86ed0585 0xa94664c13f0d46)) (q (w 0x1214209838499a7 0xf141cd8393090e 0xffc200849b077e 0x72c1c343bf8b56) (w 0x17f4243859514ca 0x126c250802d07da 0x2f0a1dfc5ab077e 0x168c1f34cd599c6))) (q (q (w 0xb64048800299af 0x185c6608ca48007 0x2a7c6268ca499c7 0x334a626c6170a0a) (w 0x2982669c06b0b46 0x1b0c1614a618212 0x12942a542c38dde 0xb0c38387371412)) (q (w 0x1ac23082a519a6 0x1ec43dd8ce58b46 0x33943fd4cf381ce 0x33cc67acc4d0fd2) (w 0x27dc0738187087e 0x10fe3298c7717e2 0x31363e088071899 0x1ac2308b2d027d)))) (q (q (q (w 0x1ec43dd81030a36 0x31340738cf50f56 0x27dc0738c77087e 0x338a21fc65317e2) (w 0x26d2596c7c1100e 0x152c1ac872b15ae 0xc9428a896d194e 0x185c54f86351532)) (q (w 0x14fc4e94ad78212 0x2b5a653c5dd189b 0x1eec2308c6919ca 0x39c2be87af0f6a) (w 0x330404880df01d6 0x31ac67287e88f5f 0x540e581cf0ff6 0x2fc425187af19c6))) (q (q (w 0x39c4fb8653165a 0x1cda3d7c43f194e 0x1eec230854b148a 0x1f043da87ab0a36) (w 0x1f7c639884e948b 0x94400a8c6a95af 0x183c2ef830d194a 0x2fc42b385a5174a)) (q (w 0x141431a833f153e 0x2b5c128c6170ca6 0x29142828635064a 0x194c5f8843f0f5e) (w 0x39c25189f70c2e 0xdf466a433f86ba 0x1ffc6608ca7138e 0x21ca21fc6530c2e))))) (q (q (q (q (w 0xd923d7cb0719a6 0x20843d7854304ee 0x194c3ff84a318ee 0x1ef421f87db0206) (w 0xcfc122835d01ce 0x32841928c7284ef 0x91440887da86cb 0xec1ec86fa8f5f)) (q (w 0x243c09f88bb0a96 0x1ebc36f86a5139e 0x212c1b288830a36 0x10fc3ed810304ee) (w 0x15f4122833f0f7a 0xd7406f80eb01ce 0xcfe2808c0e84ef 0x2a6429b85cb181d))) (q (q (w 0x1fb431188f1153e 0xf66277833e86cb 0x194c6538cc106ca 0x31dc563881686cb) (w 0x18d419288a7105e 0x1a9c37786530c2e 0x14045d98c0e887f 0x152c39b843f09de)) (q (w 0x194c5f8883508c2 0xd943e8851b0206 0x91441b89f71076 0x1a5407b436584ee) (w 0x1fe207bc08b0cba 0x244a013c5a3004e 0x29ec21fc461054a 0x1e6c30b8c770f22)))) (q (q (q (w 0x12a234ac65317e2 0xa843648661021e 0xdd41bd835506b2 0x1cdc39586ef117e) (w 0x1e2407880e30a96 0x22c2518a7b04a2 0x1a543ca86170f4a 0x1e842308793187e)) (q (w 0x2fc43cd835d13ee 0xd94122879d0ca6 0xa94154877281c7 0x946034822a81e3) (w 0x5ca1aec10f157d 0x121424c43658616 0x318409d469589de 0x1e9607388008df7))) (q (q (w 0x231c40847af8212 0x200624286028ff3 0x1e2a489c0cd17e5 0xdb24fbc10d0212) (w 0x127a522c24b049e 0x6c0088017070e 0x29ee2e58a4f0826 0x2a6630b836b1779)) (q (w 0x5022cbc5970281 0x250c1f247658eca 0x2afe1d781649287 0x22a256bc06b1565) (w 0x2a3c34a4b078a2a 0x30145df46958c32 0x2a3e27b8a4f14f6 0x331a596c413070d)))))))) (q (q (q (q (q (q (q (w 0x21e25dfc35b1972 0x209a5f9c5a30b3e 0x30165f9881f0b3a 0x158a61fc5a11171) (w 0xca414f4c618a5a 0x31a6270854c853f 0xa641bc445988b2 0x1ed214cc29f06b2)) (q (w 0x1fe4395429f959e 0x2ca659487ec98d7 0xdec1ba82a1182d 0x117622e8c6898ef) (w 0x2ab2634c05f0f8d 0x169c2004aad80be 0x1bce32e86f28b4f 0x2aaa650c4e1156d))) (q (q (w 0x329e2a5854709ae 0x31dc19483591945 0xe43304cb98df2 0xca61948c769983) (w 0x1b433e8a870cbd 0x30cc1ee83e50046 0x32e2036c08b075e 0x4245e6465f88ba)) (q (w 0x3ac06f866a8cfb 0x2b162308ac4950f 0x284a5e6c0e30f45 0x1f1c37a4a13875e) (w 0x1bd6556813f0722 0x116c0fa802904b5 0x96e5728705045a 0xca250ec4851439)))) (q (q (q (w 0x7f2194c13b0902 0x2eb20fec3af0ffa 0xa9c45244818ef2 0x22fc4ab81fc914b) (w 0x30ce6728a2683fb 0x54a635cc6b1725 0x1c123b5c0570ed6 0x1a9435f86ed132e)) (q (w 0x12ca4cbc2a50d46 0x19043074cc78a56 0x228a468c8d105ee 0xbb43264cd38c0e) (w 0x2fc230ac52b0c2a 0x18144514cd58c7e 0x15bc58b4ce38ca6 0x22b64568a791402))) (q (q (w 0x28ea53cc4830965 0x2e9251dc2a50b3e 0x7cc534883d0c7e 0xb7c07d88371072) (w 0x20ec17086051022 0x229c37288c70cae 0x20d2672c33706b6 0x20f45cb839913c2)) (q (w 0xb7c31381f30b86 0x1bb446388cf121e 0x20dc1ba86e50dce 0x30b44c44cf38c0a) (w 0x7b40f982db107a 0x20d42d1822685b7 0x2e5c2ba839903a2 0x841134c2d8ace))))) (q (q (q (q (w 0x30b441e859f0456 0x305c16d88330cce 0xd7431385c30b8e 0x231c45f88cf1366) (w 0xdec37286e70dd2 0x33cc5f18839054a 0x182c0458605106e 0x26341858817107e)) (q (w 0x138c18487d1026e 0x205c4c68ce5066e 0xb6e18481370616 0x210c16d86571075) (w 0x226a16dc3090f66 0xb6c1aec6070cae 0x3396303882c985b 0x24ca679c5a315b5))) (q (q (w 0xd6c2df49339702 0x164402982108b7f 0x195459e40538b26 0x33d664585f08423) (w 0x103467bc9f302d5 0x322c2e046198c32 0x7340e7860299fb 0x20dc12288389a03)) (q (w 0x9042b782389a07 0x14a41de84b28473 0x2be41228bc28483 0x3416304875e8adf) (w 0x341e220801707a1 0x1862289c5290a25 0x1ac57b4d0b8a46 0x504011849495ef)))) (q (q (q (w 0x241c39b86a701da 0x13c450e40238e5a 0x241e2ce8c24892b 0x287609781290705) (w 0x7e09f801f0275 0x7ee0fd83b718f5 0x295c34d801f0cd5 0xede37286e9118e)) (q (w 0xe40c686ab14b9 0x4fc5918009006e 0x1a743958913003e 0x42428d87f9177e) (w 0x4fc05a854a806f 0x42460a869d0e56 0x7c660813e816b 0x1b84353869b05ca))) (q (q (w 0x1464201845f0e6e 0xa6c36486cf016a 0xdd41bc83350656 0x2d63a181091762) (w 0x153421d84bf0a41 0x16942c8429b8a96 0x130c287445f8ace 0x20d225fc4a1093a)) (q (w 0xc6a044c7750112 0xc6e2af84c909f2 0x100a264c60102cd 0x180425946ab89aa) (w 0xe141c384b28e87 0x136c56f87109227 0x9144254b2389a2 0xc941684bbf909a)))))) (q (q (q (q (q (w 0x30961818b62982b 0x2a0c08a84cb0e21 0xc0c5b98a210ffe 0x16942bb4a838566) (w 0x343619883729983 0xc0c687cbbb1115 0x167c5c88cf29a23 0x20dc3038d109723)) (q (w 0x2e043954a839506 0x34465c9851b1703 0x30ca32dc3af0cb5 0x311c09d4d13875e) (w 0x73c2ca4c4781ce 0x14cc6074d158396 0x1d7a68cc5391a2f 0x181c40a4d1b8c0e))) (q (q (w 0x347e2d788fd1a3b 0x3c00c83090ebe 0x311468d4d21802a 0x3484691cbbb102a) (w 0x348600a800f0032 0x8ec10c80870561 0x72c0e48015049a 0x64691421984a6)) (q (w 0x205211dc015001e 0xac6405860719fe 0x5411d83090ebe 0x12e2691c019001e) (w 0x4744e98d2596ba 0x33a2693c8fd0a7a 0x94c3298d2706da 0x8ec1818d2104b2)))) (q (q (q (w 0x349e691857d002a 0xcc41ad80070409 0x17e46928648840b 0x1f3447288e30a7a) (w 0x1c34251860b040a 0x1cd4184875f0616 0x6400a800f0606 0x15dc6418574840b)) (q (w 0x349c40a82051a4b 0x1c3439a8d2303e6 0x93411d830b0606 0x3c00c81cf0392) (w 0xb4a102cd21002a 0x8ee0e481cd0612 0x86618585b10431 0x15dc2ba88fd1905))) (q (q (w 0x320e0e781c9049a 0x343440a8b0713a5 0x1c3c1d785870baa 0x1cf44e786e51a3e) (w 0x301c36e86df118e 0x8ec3af82051006 0x64152859f03e6 0x33a2102c015001e)) (q (w 0xd4c68e8b078ca6 0x15f412982051a1b 0x643c7823b0ebe 0x1fa2102c015001e) (w 0x15f416c82050432 0xa9438642058f1e 0x1cd44bc8d1c8433 0x5411d875f040a))))) (q (q (q (q (w 0xac43c78019001e 0x643c7823b0ebe 0x3402102c015001e 0xb8439a423b8906) (w 0x72c00a87408563 0x185c11d4741839e 0x1e3e29587ac8477 0x104e29985390825)) (q (w 0xf423d6c515169d 0xcc45944b4f8882 0x7244b44b29864a 0x1040884969839e) (w 0x28240c480cb094a 0x4fc0a086d31292 0x1a9c361899106f2 0x24bc3ac87510dde))) (q (q (w 0x1c3403582a507c2 0x5400780190b62 0x8142cd85d50fea 0x2c743ac404188c2) (w 0x32e03582a507c2 0x118406585b10fd1 0x32e2ea859b040a 0x174a088cc9915b5)) (q (w 0x25520c4c57512d2 0x3ec4a180570b62 0x1cd4102830112d6 0x129600c8015001e) (w 0x25261528a931411 0x4424aac2d50fd9 0x20743a3496b8432 0x1cd406581090e82)))) (q (q (q (w 0x1f3432989d3159e 0x3c00c84a30a36 0x145410283d5002a 0x7240658576903b) (w 0x1f2c4b540cb839e 0x194c00a800f0032 0xe9c06587350082 0x8ec59e85d5080a)) (q (w 0x14541ea865313a6 0x1d1c2ce881d0e52 0x10600a800f0032 0x16b41d489490e19) (w 0x3c00c85930b32 0x8140e781cb002a 0x166c2d6896a8197 0x1f2e00a800f0032))) (q (q (w 0x207606585d511fa 0x170c2bc40418082 0x17542f285eb080a 0xf5412981cf0392) (w 0x3c00c87470b3a 0x2b841be4579802a 0x8ec2bc89d30826 0x20743a388a90e52)) (q (w 0x1cc437788bf0ea6 0x1042a587370e56 0x118400a800f0032 0xc1c10c83788083) (w 0x86600a800f0032 0x1fb410c8b2906e9 0x205439b86ef1372 0x12943f442198082))))))) (q (q (q (q (q (q (w 0x118460983af1866 0x26e437288c70b3a 0x8ee0208815040a 0x134411d893b0e51) (w 0x8644f084db0e22 0x640078041102a 0x22e4386423b802a 0x1cd418388030827)) (q (w 0x1fb45068c451276 0x13440e4859d0476 0x8644f084db0e22 0x3c0208815040a) (w 0x23ca11dc0150032 0x1f2c3a0860d0906 0x8ec40580cb0baa 0x8644f084db0e22))) (q (q (w 0x73400c8041102a 0xf540e78015001e 0x28c479860c8083 0x169424181cf039a) (w 0x3bc4df40cb9016 0xbfc180875f0e1a 0x54007801914c6 0x1ffc4058353040a)) (q (w 0x622065c0410196 0x1f3429e8b1b0b4a 0x934065873506b6 0x72400a800f0032) (w 0x1044058353039e 0x32c2d287408197 0x1cd2065c3d51016 0x6417f83070826)))) (q (q (q (w 0xb4c10cc015001e 0x8140e481cd0fda 0x2c1c40a859d0c0e 0x32c2be804106a6) (w 0x3434020423b84a6 0x104e12980cb0afa 0x7240e6830705a5 0xa6a252c4130fda)) (q (w 0x1c1c39b87590836 0x1c3403582a5155e 0x203c3fa835b094a 0x32c2ce820508c2) (w 0x5400c800f0476 0xbfc53140cb8082 0x104c3f680cb0e6a 0x3c00c804106a6))) (q (q (w 0x9340c44041802a 0x16bc065c1cf0392 0x1fec2d78c828313 0xd4c58340418082) (w 0x13e425041cf84a6 0x94e2958a688477 0xa6e0208b31100d 0x2052209c61d02d5)) (q (w 0x255220dc7ff0c0a 0x7240e683250662 0x1ca4579834e894b 0x64126821905aa) (w 0x72400a800f039a 0x4f210cc20504b2 0x200c08189971992 0x2fe449d87d71192))))) (q (q (q (q (w 0x1ac15281cd09f2 0x864186875f0e1a 0x1d1c0c4870f0b36 0x5400780190536) (w 0x32c2d88205026e 0x201c32b841b0c22 0x39c3c2424d8082 0x1d7c126801d04b3)) (q (w 0x166c14d87470432 0x32c2d8870d054a 0x129410281890e1e 0x540078019102a) (w 0x201c32b841b0c22 0x201c46e801d8082 0x34143ff40cb8082 0x5400c800f0196))) (q (q (w 0xc9449283708197 0x73c0f982a505aa 0x2c2418387350e1a 0x745b086590196) (w 0x73400c829b0e8e 0x201c0e48015001e 0x13a42af40158082 0x10601c813c803b)) (q (w 0x244a065c0151225 0x1814388413d8a56 0x239429e84ba8313 0x62438941cd8fae) (w 0x31dc19a8c168313 0x4f600a813c839f 0xc6432988b3057d 0x86417d8d048433)))) (q (q (q (w 0x1d4c2f585d50c96 0x18d426889e10e62 0x2c5c32986030b86 0x118430b83870712) (w 0x101c205813d15de 0x2eea10cc0150822 0xc9410c424d8616 0xde4152870d06ea)) (q (w 0x33842da88fc8433 0xde4152870d0432 0x5420884070816 0x8644dd87108433) (w 0x23f210cc0150706 0xac210cc2190b36 0x12dc5dd80fb05d2 0xe1c1c283890c06))) (q (q (w 0x1b944638617002a 0xe1411842198432 0x5c2118c015070e 0xacc31e429b8662) (w 0x5540c042b19612 0x1504284818b036a 0xc9419b89bb0d5a 0x277c3eb81310e6e)) (q (w 0x145429e80fb0a8e 0x2bbc59184b3096e 0x24043b082b10e26 0xe1c1c283831646) (w 0x864389813d15de 0x5420384110816 0x4f610c87131a36 0x1f5c0aac53d1225)))))) (q (q (q (q (q (w 0x60609e801506b6 0xe140c082b10e69 0x60668d8015070e 0x4c430182e91775) (w 0xe1c1c480cb0a7a 0x6043898617002a 0xe1c1c284b7026e 0xd6c0e640cb802a)) (q (w 0xe1c1c282310e6a 0x4f609e80150946 0x32e09e80cb0ea9 0x4f607080ed0ccd) (w 0x26ba0c0c5ab1665 0x15bc0c441cd8b5e 0x86618381728313 0x2d8a118c5b1135d))) (q (q (w 0xe1c24e42b185fe 0x32c0c480150706 0x5420884070816 0x14bc0d880b08313) (w 0xba6291871a8163 0x95e09f82570281 0xca217dc61d1001 0xfea194c6ef0d4e)) (q (w 0x270c4d7437188e6 0x7621fdc3f70713 0x199c35786b90402 0x9408480ff0cba) (w 0x8b40a0813f007e 0xa942d1806b0da6 0x45408f8728804b 0x80632b8bf8823f)))) (q (q (q (w 0x101e313876312f5 0x15c424e4411866e 0x30aa239c2d70837 0x184a002c005196e) (w 0x184a252c60108e6 0x150625084bb8ae2 0x7f6030805d03f9 0x15322bcca490459)) (q (w 0x1294168463d89be 0x19762d282ee894b 0x235235cc0310941 0x111c05f470d8732) (w 0x1c344bb470f8192 0x1c461528b0c8e1b 0x44229ac5351181 0x23da088c2a50b46))) (q (q (w 0x1ae2207c463081e 0x196a35cc02b1502 0x115433c47298a36 0xc424e47358a32) (w 0x13d468347418906 0x1d1e2af856309d2 0x12dc2608449149d 0x12e23aac4831686)) (q (w 0x4fa227c44b089e 0x2cca3b0c05d007e 0xf1c4ec476399b6 0x1f36243849c8f97) (w 0x11a23ebc43d1379 0x17b42f985c5170e 0x1bc43a487150bb6 0x87c21e83b90dee))))) (q (q (q (q (w 0x20cc13e84ab03e6 0x4240048c13101a 0x61210fc05f00b6 0xe420bfc17f0696) (w 0x148c460427d882e 0xe462b38cc08697 0x15da1dcc4f10935 0xe642d789770bfa)) (q (w 0x10f61d28c18882f 0x2d62234c3030299 0x169c1e945db8ace 0x226a2d3c00b0106) (w 0x22822f9cbbb16c6 0x155c44446f79302 0x17ca38ac49b093a 0x106c16947498a86))) (q (q (w 0x5345c6838301a6 0x1fd624d849d0aae 0x2e342b885570941 0x1804243838705a6) (w 0x107c38a43878fea 0xe1e30983870d72 0x1924176858914d5 0x193a2c4c52b0c9a)) (q (w 0x29f46638b5d05da 0x2fc42c485f9162a 0x16265b1852b0cae 0xbb432785af16b9) (w 0x17e458a8a7d198e 0x1ae65b1852b0cae 0xd9c176844f0bc9 0x1ae432686490e2b)))) (q (q (q (w 0x14ac32b8b630b12 0x103428746b991ce 0x16bc0ae47f5880a 0x2bd41de801082bb) (w 0x20f42b387208fff 0x20d2400c59b0b3a 0x120c3a0880111d6 0x110c2128c0e9003)) (q (w 0x2bdc2a544438982 0x203e1cf8a3e9017 0xd4c3ba806915f5 0x13a46078c0308de) (w 0xfd42af883509ea 0xa942cf853112be 0x27cc41e81f30362 0xb6e48d862305b6))) (q (q (w 0x13dc5ed8b41191d 0x326a40ec1b10cb2 0x157a444c839048a 0xb6c27c880f18ce) (w 0x210c09b898d0362 0x30dc0ec42db903a 0x841318b510656 0x233c11582270c4e)) (q (w 0x1d643a786e10d86 0x167c0f982a50b82 0x1abc0fc866484c7 0x8ac113802103b2) (w 0x1d643a686c312ae 0x7e62cf81f3054a 0x1d3e23a846f181d 0x89c36086910171))))))))) (q (q (q (q (q (q (q (q (w 0x3192407c1d9012a 0x231c3488c0706b6 0x8ac00086bb0d82 0x1d3c3ba8069101e) (w 0x1a0435783f5106a 0x12f436286650d12 0xf842dc85d70bb2 0x20fc418832b03f2)) (q (w 0x114c2cf81f3054a 0x1afc37588f68003 0x7e615280690456 0x1dd43a7852514a9) (w 0x41fa883503f2 0x114c13185c50b8e 0x167c0f9816d107e 0x303a000c9f3107a))) (q (q (w 0x158c27e84ed0a5a 0x30d4417800119f2 0x317c3324001836e 0x76400086af0c4a) (w 0x2104010832b10ce 0x1b94115822706e6 0x1b7446386bf0ea6 0x30d441781f3107e)) (q (w 0xa942cd89f3107a 0x5aa0ecc4c7102e 0x17e446b8b5d0792 0x3ec29584b50972) (w 0x76452e82e51072 0x131c40b81f306b6 0x27cc41e8c35105e 0x103420941d98b5e)))) (q (q (q (w 0x1094000851103f3 0xb6c4af855f09a2 0x7643e881b10a62 0x131c40b89f316c6) (w 0x237468140018c46 0x23c20ecc0011086 0x210c6558c0f0b96 0x98e227878e844f)) (q (w 0x1dd417280691795 0x5143e8851306b6 0x89c13180fb023a 0xa9430881d91a16) (w 0x16bc41a80011086 0x131c40b81f30b36 0x27cc41e8c35105e 0x14a000c6570c1a))) (q (q (w 0x15d422585d30496 0x26bc1ce8ae9079e 0x342b3876300a2 0x48408b875e80a7) (w 0x1d8c028875e83b3 0x1082113c5fd090e 0x159c113876312ee 0x21c40ec8ba50b4a)) (q (w 0x89e1b280011076 0x89a131c069141d 0x109420042db92fe 0x303c1e783a117b2) (w 0x12143b180a30896 0x51c16d85fd0906 0x441d861311fe 0x1694113800b06ca))))) (q (q (q (q (w 0xb6e1e983f8844f 0x2a621b2c5b50c19 0x297c29b853f067e 0x34442ea87d113a6) (w 0x7cc15284611722 0x16bc48d883510be 0x447e86111076 0x194c4f9883d0fda)) (q (w 0x2c0c40b433f9086 0xfd441e8835187e 0x194c4f9833f0f26 0x140424c433f9086) (w 0x33442998a4f181e 0x120c42186531636 0x12dc1d4894886e7 0xc3435c82ed1076))) (q (q (w 0xfe61a988170f26 0x24741bc85c319f9 0xc8441d861b08c2 0xfe4000830317c6) (w 0x20d41b98353054a 0x16942d885af102e 0x1844306859b0906 0x20e2190c8430ca6)) (q (w 0x331219fc321067e 0x17343e88b170a36 0x33441a9836106d2 0x134427b83d91076) (w 0x33c21b9c6530fda 0x20ec3e881030cb6 0x145460785250a6e 0x172c1b08b1b19a2)))) (q (q (q (w 0x1e4c1b988f1153e 0x20f419f882f186a 0x1fb4190883913e6 0x345a190c8430ca6) (w 0x17341b08b1b19a2 0xcfe32987ed0b96 0x141c5cb8b7119d1 0x33442998c0f0856)) (q (w 0xcfc58b86531636 0x1454568433f905e 0x16bc0b58835054a 0x10142158b970af6) (w 0x168c1528b8a86e7 0x32d440b883508c2 0x14cc4e943d9905e 0xdcc1ec850b0baa))) (q (q (w 0xcfc65a8353102e 0x31b43298617105e 0xc9426885431a06 0x99a19fc16d162e) (w 0x194c4e98a5f0a7a 0x18342d285e484cf 0x150c1b9850b081a 0x15c00588ec86e7)) (q (w 0xe2c2158a9d074e 0x31e42bd87930ace 0x205c2d8824d17fe 0xd4c67d826b06e6) (w 0x31b441b86530c2e 0x5b45b88267064a 0x2c5c478833f05b2 0x93642183211a06)))))) (q (q (q (q (q (w 0x303c2158b9719d1 0x93458d8cd10a66 0xc84681865316e2 0x5b44218b1711e2) (w 0x14e42f189d2849b 0x33ac4e384f3181e 0x23c458b824d0f66 0x340c32986170fda)) (q (w 0x2daa126c8430642 0x153441e87310b3a 0x13442798c0f1766 0x118432987ed172a) (w 0x130c5dc8b3a84cf 0x99c5de850b081a 0x1754148825d0632 0x173468c8b1b13a6))) (q (q (w 0x185c3f685c30b96 0x31b42a188350ca6 0x99e42183211a06 0x274c189829104b9) (w 0x33ec67443199636 0x10ac5cb85070ca6 0x93413783191a32 0xc8468187ed162e)) (q (w 0x2dc413388f11086 0x9bc18c8d190a0e 0x99c4788b17049a 0x210c1908d030fda) (w 0x1ae42d8830c849b 0x45b088e704cf 0xc84681824d1076 0x65c2b1424d9086)))) (q (q (q (w 0x25ec64585ec8633 0xcfe51188348643 0xdce2318a351549 0x2d0c09681271225) (w 0xf6623083e0825b 0x1b4c249876104ad 0x1e4c03583e70282 0xa9423085a31062)) (q (w 0x1d6436186a7102e 0x18321fcc7511322 0x331a133c00104ce 0x104e2fc8b1516ba) (w 0x40c3e844218a56 0x131e2d18cf0897b 0x26ea153c2a71851 0x34c30145138716))) (q (q (w 0x126c24e84c50eaa 0x15322f1c5670906 0x346425a4665915e 0x2d5c60883d08d03) (w 0x18402e86608d13 0x12e41f88b4e8d5f 0xfc6009800d1686 0x67c0af81570a1d)) (q (w 0x2ecc23c415f978e 0x1344229899b10be 0x1ae641d8835084a 0x2f4038815f0ebd) (w 0x109422180bb00f6 0x2f602b86b88177 0x1d7c3f681d907e1 0x2f20afc07100f6))))) (q (q (q (q (w 0x110c0af88390b46 0x21e0438817106a 0x24da0afc3a51375 0x22f21f8ccbf1582) (w 0x13a42c746b991ae 0x154c1fa4755849a 0x1d563aa883a901f 0x4243e88369105d)) (q (w 0x20d41a98c9f0206 0x1d3c2358c030eea 0x154c2128755181e 0x1d5641d80010f26) (w 0x1ae622284410d71 0x20761ea8b5d11cd 0x192440e880f1069 0x303c2628c1116ae))) (q (q (w 0x154c3aa88390d72 0x154e21284431076 0x110c20684c519ed 0x1d56278858e898b) (w 0x2f1c1d288d70939 0x111422180bb0296 0x143c0d48509181e 0x10942a98543098a)) (q (w 0x246a05dc24d0c46 0x300c308835308ee 0x131460787370dde 0x114c2a68793084a) (w 0x1f42407c55309a2 0x203c3ba80bb17ae 0x1e4c61a882f09a2 0x29e441c40bb8aa6)))) (q (q (q (w 0x150c28484430176 0x110412686230aa6 0x2ee21284c5181e 0x1ac65e825707cd) (w 0x95c2d8881684af 0x1244418846d106a 0x1cdc353850f02da 0x20e42a6872f1322)) (q (w 0x110c607844114f2 0x166c05d845309a2 0x150c26285090c1a 0x93431184250aa6) (w 0x154c2a1847e8177 0x2ee30680bb0b5e 0x153439581fd1335 0x92428f85b683fb))) (q (q (w 0xcd419585d90bae 0x25ec1f085c106f2 0x1d4c41f8831054a 0x22fc54d88170e62) (w 0x153439b86ef0e56 0x20bc126845309a2 0x2a6c40b859f0aa6 0xb9c4794249905e)) (q (w 0x303c1f484c30b2a 0x2e942b38bb3039a 0x188c2a984251302 0x92441e80bb049a) (w 0x259a05dc82f0b5e 0x11fc22387f50356 0x3ec3e8842508f2 0x110c0358ac71566))))))) (q (q (q (q (q (q (w 0x1cdc35385430c46 0x154c22984d10a9a 0x7f2124c835049a 0x5cc2cd883d10be) (w 0x92440b830113d6 0x114c41880bb106a 0x2ee417855309a2 0x263405e8c4308fd)) (q (w 0x150c47f859b0fea 0x20bc12686230aa6 0x20bc3fb80bb0f26 0x11e205ec0bb0f26) (w 0x154c2a184250fee 0x20bc05d8793017a 0x9343aa8c0e8177 0x130c4bb40bd884a))) (q (q (w 0x11e431180bd0a1a 0x150c212824d181e 0x17f40e640bd8aa6 0x188c0fec9770732) (w 0x2f42068509049a 0x188c2a98543084a 0x1ff441e4249849a 0x240d5872707e2)) (q (w 0x15c02e87d1102e 0xdc563813b003e 0x1fb44188109027e 0x204c41e425782da) (w 0x21c0a580fb044e 0x22fc12b8793036a 0x153439b872b0d4e 0x114c124883508fe)))) (q (q (q (w 0x111405d844309a2 0x12443fa84470882 0x150c05e840d0a12 0x93431184250aa6) (w 0x2ee53c8508810f 0x109423c8b21081a 0x103422080ba817b 0x2f441c40bb884a)) (q (w 0x9343118443010e 0x163a05ec5530a86 0x130c25983e91376 0x20e405d8c0f017a) (w 0x188c2a98543010e 0x21e2128443049a 0x20da05dc6050499 0x152205ec0bb1376))) (q (q (w 0x14ac108424988ce 0x95e0418b828423 0xb9e2b180870abd 0xfa615d812905e9) (w 0x219a1f8c4db1395 0x14544d444438a06 0x11fe25b84b50752 0x205a0ecc15f03b1)) (q (w 0x59c34044c596d2 0x26aa0ecc48303b2 0x185c3268bbd0522 0x143e357870a8a13) (w 0x99e5b1865704cd 0x2e942b380d311e5 0x1674400883d0ebe 0x26444dd838b07ba))))) (q (q (q (q (w 0x18344f084610e5e 0xf722a4c5590906 0x118439789910a26 0x20ec2a4859b13c2) (w 0x2f8453483a904ce 0x144e41a855914f2 0x156c2af81b908f5 0x1ea223dc6470c82)) (q (w 0xe422a4c82d0616 0x8d411b859507da 0x2dba11ac5670b5e 0xfb631b84b707e6) (w 0x23621f9c7b91129 0xd841914553878a 0xc5c14882f88baf 0xc4c2eb45d9841a))) (q (q (w 0x64159856705f2 0x122c24385f9049e 0xbac16845d781aa 0x3492175c2b30626) (w 0xc8c458833d059a 0x121c2fc824f0ace 0x175a06ac0d50916 0x180a06ac0d505d6)) (q (w 0x159c15980d513da 0x35612782550032 0xbae17c86450c05 0x7942ba827505a9) (w 0xc8c62a825c8647 0xacc2b3801901aa 0x220430288948033 0x174c19e825c81ab)))) (q (q (q (w 0x15d41d1832305aa 0x83c1c281e90aee 0x164c2c883170396 0x72e00c82b30ace) (w 0xd8406c89b118c5 0x23a440486170bbe 0xc5e0e582b30ace 0x7a45748553074d)) (q (w 0x10242e989af0aea 0x159c4f68603091e 0xc5e18b80190566 0x102615985670645) (w 0x33641e74317862e 0x17642ca8051070a 0x159c18b820d0bc2 0x540e580190566))) (q (q (w 0x15dc39083828397 0xc5c0f48188862f 0xbe41918360862f 0xc5c107859500a2) (w 0x5400c82b30ace 0x6418b41cb8396 0x2362191c0150ace 0xcf42e94591879a)) (q (w 0x2ba41d182d50aea 0x32a19ec5670706 0x97419e857703d2 0x165468a820d0812) (w 0x72c2c880190566 0x18ac2e9420d8ace 0xb5400884890c06 0x7a42bb85750746)))))) (q (q (q (q (q (w 0x641598409070a 0x8341e385670b22 0x25a45fd40198396 0xf0400c800f0392) (w 0x72c2c88323041a 0xa943c2400f8ace 0x726338897a8033 0x169400741cb80d6)) (q (w 0x8364cb8140801f 0x5a191c41b05a9 0x216a17dc5dd05f6 0x83219ec2b31442) (w 0x9143cf420d80d6 0x91441143838f3a 0xf6444d43859042 0x15ca1e3c82d10fe))) (q (q (w 0xccc12e43d9949e 0x16a45f28c5503ba 0x102630388948667 0x21fa263c4c7102d) (w 0x2fa45cb45d78c0e 0x234451445d98722 0x14410783030b4a 0x3c2ec45e18312)) (q (w 0x20dc61988828bb3 0x18ae41088730f3a 0x168c26d846104c5 0x20d440b883b0eea) (w 0x35431586091086 0x239c32982690186 0x3c2b389f30b4a 0x10bc21684230716)))) (q (q (q (w 0xf341d480170bb2 0x6240268049078a 0x173c5cb404d8bc2 0x293c26482f906c2) (w 0x5c1078015009a 0xcca026c18900a2 0x77466e40c3949e 0xbac21682b90aea)) (q (w 0x8242d485670666 0x14402680c3091e 0x5c1078015079a 0x121424e404d8312) (w 0x10d42178b9680a3 0xe5462d8b968187 0x159c2d28a65078a 0x13a427a894081ab))) (q (q (w 0x8262d381ea83bb 0x622107c5a50bb5 0xb5c0f482d1056e 0x3e402082e484c7) (w 0x10634b8aa70cc2 0x3e61708c4b05c5 0xb3c094882b13c9 0xae632a850884d3)) (q (w 0x68a16bc10913cd 0x16a40f142eb82b2 0x47e091811e83c7 0xba217cc1b318b9) (w 0x14e435c42e98912 0x10b627786948667 0x284a217c6531159 0x544fd44358b42))))) (q (q (q (q (w 0x16a60d587e2891f 0xcf22ecc3ab0e69 0x1064273433d988a 0x176e2238c5689cf) (w 0x1bd20cec61b0339 0x337c0c4437f86fe 0x3bc42144e589ca 0x541b045e18f52)) (q (w 0x18ae00881888c37 0xae2322c24b14e5 0x4245ba42b98a56 0x61413780328c8f) (w 0x9be212842302fe 0xc244b28a230cb9 0xc3e18782e08cbb 0x223444b8c3f10ed))) (q (q (w 0xe944dd8391082e 0x10c44d7467183d2 0x80234ac5670942 0x1814439420189f2) (w 0xc243fd83868d2f 0x20d432c887f0d2e 0xe1e41a83090c22 0x12a235cc52b0e35)) (q (w 0x1bd60848bb50fae 0x2112390c6af0d91 0x11c41e84735962a 0x10142ad8b150966) (w 0x2bdc4f047d78bf2 0x93c12a82ae8fc7 0xf9413e83e2855f 0x46c3f3885684fb)))) (q (q (q (w 0x109461143e381f6 0x257c4f8855f0c3a 0x6c41a98be70a62 0x301c2cc88a08fcf) (w 0x308c2a484450882 0x4dc2fb861d16c6 0x1fee2228cf68b33 0x157c21285990c92)) (q (w 0x7b40d8853112be 0x9322ccc7e705be 0x149c00e47e79816 0xc6c006808c803b) (w 0x2f9c058819f0296 0x1094611844708de 0x745f78bb70a9e 0x2c63a4830b0362))) (q (q (w 0x11044e48a7907e5 0x13e461187c908de 0xc6e2a7842509d2 0x12643e4848307e5) (w 0x11d421189c90476 0x26b45448c228477 0x1e1c512889487e7 0x6ec2a887c914d2)) (q (w 0x8ec1f981b7028a 0x30d442b87e50636 0xc2442181370a92 0x64c186423b8e92) (w 0x4dc16082d916c6 0x51411d85628637 0x195c5348be30c22 0xfce3d4866f0a56)))))))) (q (q (q (q (q (q (w 0xd3a211c3330ac5 0x158c16a8197148a 0x106c19985fb0c3e 0x2d7461186490c9e) (w 0x2d2457984f509d2 0x24ec53c8a6917c2 0x93429586570906 0x17e439a444791ce)) (q (w 0x14ac32b89f319ee 0x153e32b83f50a4f 0x153c202840d0a21 0x18522a8c2d9088e) (w 0x97423d8a4507de 0x17a4068829102c6 0x3004324864d031e 0x23044f184890c3a))) (q (q (w 0x156c19988151846 0x1f5a0b1c6570a56 0x63e32b852b13e6 0x195c66385f919ed) (w 0x101429343ef8a56 0x1ea41f987e688f7 0xf040b543f38cae 0xfbc295865708f6)) (q (w 0xc6c2a8447b880a 0x4c40c78c9707e6 0x16243278857032e 0x29f40bb83d116ba) (w 0x11ec2fc8b1511ce 0x14ac32b840507de 0x1f2a0c7c3f3026e 0x7cc16a88a10c02)))) (q (q (q (w 0xa8c2bc8a3d03a2 0x166c183882d00ca 0xd6c12688e716c6 0xfcc42b81010636) (w 0x290a16ac7e51846 0x1e1c16a86571612 0x158c0dc81ad02f6 0x13b44458c230666)) (q (w 0xb56295865709f2 0xd2e534834b0a21 0x187421087ff0965 0xbb4326864f0bf2) (w 0x14ac32b88e716c6 0x144418d844687df 0xd2c1f7885707e6 0xb5640a852b05aa))) (q (q (w 0xb5616a840d0a9d 0x195c16a81630abd 0x10942b141638a56 0x58c0c782d58abe) (w 0x20b20b1c6570a56 0xc1c521418f96be 0x1e1a18dc82d031e 0x157c55981b900ce)) (q (w 0x25bc36f85150d4a 0x13e43f2835b1592 0xebc62387c90402 0x183443f85ad1142) (w 0x195c18d888b06ca 0x152408483071086 0xc0442b8163112a 0x1ee20c7c82d031e))))) (q (q (q (q (w 0x6ee3e481bb1392 0x228218dc431172d 0x63c3d48c3f1662 0x1824126834b981a) (w 0xfce30487e687df 0x20443f283e30b31 0x2c21f1c657031e 0x19bc058c95f0402)) (q (w 0x175446b44218fce 0x222c2c383a5093a 0x21fc2cd83ef075e 0x44c38983f511ce) (w 0x7cc29884210232 0xf8c36e873d031e 0x149427a8c2287c7 0xfbe2b185650a5a))) (q (q (w 0x1086308823b028a 0xfce24883f31115 0x215c1f189f31141 0xfcc4458c350842) (w 0xfba1f1c163112a 0x8ee1f180b10476 0x1f9411d81b70375 0x63c61a80b110ae)) (q (w 0xf8c0b188950fce 0x5c2058c7e70cde 0x20c0a541bb864a 0x2c632b80b08477) (w 0x1bda1a5c34b0619 0xd2c44a43e383e6 0x86c2a181630be6 0xd2e16c80b1031e)))) (q (q (q (w 0xd2e1a5817710fd 0xb921f7c0651631 0x22521f9c7050db2 0xac442b442182c6) (w 0x1fcc12c44478696 0x7b42c642598f92 0xda43e48aff01ce 0x90c32b82011872)) (q (w 0x63c1a58857054a 0x1ea443f84471086 0x13e44c1447b8162 0x63c152847b04b2) (w 0x1ea443f84471086 0x1bcc13e42598162 0x22841d787fd03ea 0x1c0c369865713e6))) (q (q (w 0x1a8c0ea88bf0d7e 0x40c55985790d3a 0x1ac43782590fca 0x21fc2d180b10f52) (w 0x210c248818f054a 0xcf20fac421088e 0x9f62f0825985fe 0x63c10682b31485)) (q (w 0x222c13e87a910fe 0x2c41a5885703ea 0x27cc40988a0841b 0x2acc34e88bf0cae) (w 0x1ea443f818f00d6 0x3ec0b188950162 0xbfc4ac40b1841a 0x2c43f282431486)))))) (q (q (q (q (q (w 0x215c0fa888b041a 0x1c4a058c1770696 0x13a45d5416382ae 0x211c640418f890a) (w 0x1e1c0d7815283eb 0x2e4c13c87e4841b 0x9e6058889b08c2 0x68213ec9050fc9)) (q (w 0x58e0d4823b02c6 0x8ee3d489651485 0x19040b1434b976a 0x3ec08487a917e2) (w 0x169c061826e8843 0x51c5028053073a 0x6a44b2861302c6 0x3232029c5670302))) (q (q (w 0x146409d8cbd146e 0x190402940c38a2e 0x108406187a917e2 0x1a9c395865f0f92) (w 0xd2c39188bf0dde 0x21bc45181810752 0x14642b38bb30946 0x2c444d8ba50a2e)) (q (w 0x25f2029c857105a 0x30e5f8847d0c82 0xb743e483531481 0x30c3d481090c5e) (w 0x16541c581ed0096 0xf140e68c230ec6 0xa940298a6501aa 0x2e942b38bb3105a)))) (q (q (q (w 0x14e42b80b11136 0x1ea40ad8aeb0f91 0x165402580c3034e 0x3541e28c230ec6) (w 0x2c444d8ba514ca 0x30e42b85671766 0x32f433c84d31939 0x8ec084864715ce)) (q (w 0xea41a587230d4e 0x21bc45180c30302 0x14c058889b0ace 0x2fc2029c857105a) (w 0x226c5d280530c82 0x3c52140538162 0x335443f80530187 0x2c444d8ba510fe))) (q (q (w 0x237c061885680a7 0x14c3f280b11136 0x166c41685a300a7 0x30c2cf88a08187) (w 0x2aac2f540c3905a 0x51e1e78b3281ab 0x1cac02d866b10a9 0x134c55780ed01c2)) (q (w 0x20145738723117e 0x42415284a90c8e 0xcec0f28c8481c3 0x1f2426e8b8a81db) (w 0x237c2ef87e501da 0x30c4168815054a 0x21fc2308ba50baa 0x290c45083091496))))) (q (q (q (q (w 0x14a076c0b11136 0x14e45085a507aa 0x1ac1e38b010eb1 0x1ea4084805310fe) (w 0x22845d285d501da 0x30c41680b11136 0x136455b8c7c80a7 0x7ec1f08b8b0eb2)) (q (w 0x38428b8c7b076a 0x2c6402f88a310de 0x14c0f98109054a 0x20b4058889b0186) (w 0x3b430e8a7e81db 0x1e1c229846d1846 0x15c032894b07fe 0xb7428a83531632))) (q (q (w 0x21bc45182a501c2 0xea461f887f0212 0x7cc058889b18f6 0x38641680c300a6) (w 0x382076c39506e1 0x20b461f887f0b5e 0x20c03b40e180a6 0x20e1518afa80ef)) (q (w 0x290c0708c090f51 0x21fc1d788c482b7 0x14c0f980c302b6 0x1a410640c3905a) (w 0x58e18489ef00ae 0x6bc0a480fb157d 0x27bc02b80690f0e 0x56c43f83af0612)))) (q (q (q (w 0x1ea4061851b0fca 0x290c02981f301c2 0x30e058889b105a 0x38630e85370c99) (w 0x1cac50482790f51 0x20b438f88bf0e06 0x2c444d80c310ae 0x146c13e4149875e)) (q (w 0x52440988a901f6 0x30c42b80b11136 0x5242d7887e8293 0x182412682b305fe) (w 0x22820a4c0c310ae 0x9340618857001e 0x9320a4c6090292 0x5240618857149a))) (q (q (w 0x2c9a061c78d0c12 0x13445c54149822a 0x180415485d50936 0x65c0ef87870ca2) (w 0x14543f28a05035e 0x91c07d865b0e52 0x1674640814f02a6 0x24b443f884708c2)) (w 0x2c444d81731142 0x56e18280c31116 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,123707138973748),(1,421967749017621098016838501415330152333316),(2,465557787682868470582723969438175038078995),(3,170978219360297),(4,207993875794555023565875363844),(7,15503646901),(8,119860593524869),(10,163),(11,119860593524871),(12,328795760898547732),(13,119860593524883),(14,9445746396066267529375),(15,153933305790469),(17,1589821251701121029),(18,6004286519933712720883259478974489),(19,3578997139463481761797),(27,2535541387120651961329219939827737),(32,4427119918567994395595122518833047552846348292),(38,69823509791011909131190404),(40,14698586308),(41,76168525300232839141957687),(42,59847953106111429574983815),(54,465560778405296640293640415946263891214352),(59,9298064320797154025596),(65,3837202013051022352392),(66,138551955366021),(67,121510062096436),(68,6641516992599805034512),(69,548888),(71,7379454324941129851014),(72,1491011),(73,578524555094182224912445523076310490021892),(79,6936754982421794078853),(81,1071984270166999137),(82,9961593115210722435078),(85,53199193144132843315757192),(87,6862963503626974257287),(88,16913277052),(90,2535563673064448460006931931799569),(93,12080291892),(94,118210654797876),(97,138546787311701),(101,118207298977924),(106,8276134275408240586413769463906370),(107,1153045213624918161),(108,117661972979867),(109,968373436358566035),(112,140752186753183),(113,1139537711398584407),(118,8560212598639050236040),(120,11275468849),(121,810733705034899477),(122,16913375373),(123,25388475337673277540712452),(124,93702598165046503502168070),(136,495449290224156713),(143,824242854582845526),(150,8523395679379462021252),(153,963857191877664901),(154,963870386419851397),(158,14942245541958624911366),(163,4706091024657542326584348369027206),(164,76169078833186380677349430),(170,7932829622255714615428),(173,76169005118270430065426519),(174,117111948648646),(175,14430150789),(176,15235457225),(177,41874353377074289429397263415863746598),(178,3800421130838347161622),(179,14295908557),(180,116010960257179),(181,1153058958997176526),(184,34088887443478),(185,15503655081),(187,1843401),(188,9298019301845659697308),(190,8744603462786767626394),(191,76170444013856571874582668),(196,9798992004),(198,10551960978765486694414),(199,123709756711113),(201,1843369),(202,62870636590030026458628232),(206,77379738808890570786979996),(221,103908010024982),(225,104465887043719),(226,118211795869846),(227,1153060607123661005),(228,270238519308501000),(229,328795760898547734),(230,1135031364603158724),(231,14906410432164667056183),(235,1499305),(236,968391029953863732),(238,8302030245798761267240),(241,127007888580741),(245,810742502202318980),(250,76169115852785214676869244),(252,140752925212891),(254,138552760959177),(255,10847144907794660253702),(256,123709353615517),(257,7010587001310781128854),(258,1335320),(260,291316270190887822936672453396001879007385),(261,8560329705974398263431),(263,1949927),(264,1139537164663185614),(265,1035927981531660455),(266,1035923583082487942),(267,1035927981128999046),(268,15503630505),(271,10160523287737198720585145121762117708963140846809148335136182564315856905),(274,175930249289745),(275,8523355127740758155316),(276,6004316231099708694555039738429444),(280,1135031364603117737),(281,15503777959),(282,1040442027257700489),(284,8744585450038129639560),(286,8560307158836116242568),(288,1013428127752904905),(289,9297983259302731743356),(290,16979255381),(291,138001058799772),(292,1585320401457348625),(294,12080611380),(296,89464347903039054343880721),(297,123709488275606),(299,7785431311701242953865),(300,12282405014),(301,245465777906872094792579359218396359899705183972769800),(302,102266259734690),(304,1441321209106374676),(305,103366442524806),(306,1315111018065862660),(307,123709488005172),(308,532376483951950064041638305939),(312,779213455983091866),(315,76473081297118850762317849),(320,13504412838869617721399),(321,9297870650066969813079),(323,62870489056614781230874760),(329,16040902799),(332,14906410421715883859997),(333,562984041973194774),(335,77380587507724103134396444),(339,10920940888539839799313),(343,12550807720),(344,15100993717),(348,1139534415548571810),(351,837769598330101906),(353,130870057134768111030018056),(359,7932928714643804070023),(362,1153045214564819104),(363,3210048754887929675801),(365,4665501443022380666878840074731654),(366,279253416688271382),(371,9445746397713320378420),(372,123709756727431),(373,67102393593621030745907342),(375,1035946125218201747),(380,8301967182756440096913),(381,72241841135666774467297415),(391,1396149423549374486),(395,70126036425336046155350150),(396,77379554490082915784056983),(397,127008425746628),(399,14430150857),(400,4058770142154488938537),(401,8597142120530619834546),(404,8782545821618807166858455310057478),(409,140751918473423),(413,6678505075586893078685),(414,101167352160406),(415,101167149940788),(422,123159530176565),(424,17247764533),(427,175930249535519),(430,141304156389429),(431,860288145685758111),(432,105015642783906),(434,17181515945),(441,3579082721599223398417),(443,175926021685289),(446,16980222140),(447,5679290115979549802650395551670280),(449,1139528367697231896),(450,1139528367697362984),(451,1013419877589385268),(452,1135034664614502596),(456,15503753380),(459,1044947826981871749),(467,954875284611965060),(475,1012731970867714610003559235590),(476,120410819149981),(477,12027736550504854511622),(479,1040452474497532105),(488,1035941177416278150),(489,1035945575865442438),(492,8707908162163903733966),(496,1657385142991847465),(497,9297987743654462431271),(499,99135754491495030840434713),(500,968375087236694163),(501,1049456924973146311),(502,8597218684474540343433),(503,31433842382079911780335633),(504,4612122915425703157785),(505,180757986115227590320183255062),(506,2097353),(508,7484654852942101794248628495613980),(509,9298203972521468412100),(513,15053020595190753755202),(515,563009333223718953),(516,138552827101237),(517,932334193106534532),(519,3579082721601572380689),(520,563009333223563293),(521,75868913773947637013864648),(523,14295834788),(525,128107400544421),(526,1010270297069634516180458315824),(527,116010826244260),(529,9445746397715669573792),(534,1153060608465920213),(535,1139511873076895906),(538,99135717629532080812924953),(541,1657381843852976176),(542,7859051652060552429701),(543,436900845800882217),(545,8154420260012274196541),(550,436899746759032880),(551,131406069620886),(555,463924093772226582),(556,1585320400316342301),(558,193520556679197),(559,15973802182),(564,100616052613270),(569,8597142120530619859125),(571,175926021529617),(574,70125962606845551457730696),(575,532377691032734936044090761224),(576,8376897640729629046573412863066116),(583,9445732859425305387158),(586,120410818732189),(594,117110606332085),(595,9482765992150951501988),(599,1612420065218322502),(605,13221953701),(606,6641539483108808794135),(607,9298167936577825177756),(610,98966314582056),(611,1153020471928496180),(612,14295867571),(613,100617461899397),(614,8523413693780588937384),(626,127007083274386),(627,2515281262251981731508037960089628),(644,1153060607727730850),(646,1135030266232471708),(647,2150158270771006149771421596925961),(649,8191322759758337179700),(655,1540281106178498585),(656,262472003637517751443241058334),(666,120410952949910),(672,120960574750885),(676,1135008819244761112),(681,8560329705973458854023),(684,14430150749),(692,9298167939327208341660),(693,128108340093138),(695,9335034403677772824780),(700,31433842382078812268707848),(704,8485984216246966100016),(705,1661888742619406374),(709,247718872306884616),(710,2693440830086247030804),(711,116560313163828),(712,8560329705974398378119),(715,31435023117833409453522952),(724,549700692145365843257385468049),(731,37782953658532082238308398),(732,33551491928950896100589612),(733,959367336615452819),(734,10330559500991047294984),(735,3209981193195327004680),(736,1657384043480219689),(740,37480722203628425615786028),(745,138554371571884),(747,138551887462453),(748,436896997912944662),(749,34730280319139297086324912641604313245),(753,69823546725040148368744580),(754,131407076245678),(755,1585326998728441905),(759,15680227917992737505328),(761,12349046880),(767,3394583752915957235732),(780,140754468716763),(781,12819292332),(789,981897982155833478),(795,118211594543254),(796,16979320895),(798,1585335794821365837),(802,138551150108828),(813,3800466180030908145686),(814,968373435955855507),(815,7140200494150643926110192521371677),(816,1787965337157812228),(817,1040449724912943272),(818,3579082725447514112020),(819,1823994134176776196),(820,138552692867125),(821,1842008532686258180),(822,945855437886111891),(823,138552693194805),(824,554661519578065228371908173849),(825,23689920553),(826,2693494877130267500566),(827,1445714860993806384),(828,3579091736498750930966),(829,178283314408939000453610389508),(830,10330568524685056909337),(831,3252489),(832,7933045819779121856564),(834,4848070369274782622717381442863238),(835,3318029),(836,8486502193434623328456),(838,3318031),(839,3481873),(840,3514641),(841,3547409),(842,9298226493820153536708),(843,116561655341128),(844,130857387614409),(845,1396149973036507155),(848,75566350228087963141791897),(850,3514649),(851,3547417),(852,3547421),(853,1010196854899879905402200621122),(854,3547423),(855,14647043593583743614985),(856,3252517),(857,1319590975911280644),(859,3252519),(860,123709488251015),(862,2892073),(863,3481897),(865,3547433),(866,1769972931565568044),(867,14499618272979467206722),(868,1783483730447679532),(869,262463237744553761983627837444),(870,138550679355445),(871,1842030525603495980),(873,89464347903039054343880729),(875,3547445),(877,3449143),(880,3547447),(881,11843278096073809510408),(887,3547457),(888,3252551),(890,56826647007790112698937377454725210118),(891,138550814146662),(892,14942340130748496445506),(893,247718871904206868),(895,7674552683927042113669),(896,486428896494166033),(897,3481929),(900,31133418915280303409061913),(901,14610298737421724516418),(902,8560248627434861428868),(903,7637744768020833730696),(904,1333122117302272036),(905,1134987379439861884),(906,8818579613357780181175),(907,138548666343448),(908,1135045107491635356),(909,122060220809351),(910,3449175),(912,2150116177182228783602249391816713),(914,15503646889),(915,130856783405215),(916,3800466176181677580310),(921,436899746759016496),(924,1139531664286195874),(925,4058770142157374619686),(926,3481959),(927,1153058958460182727),(928,118211795525765),(929,122060220711091),(931,633894821650777291323883446432),(933,9335052402681106047138),(935,8302016732799110881332),(937,3481969),(938,8154447267864599568436),(941,1008886589873487968),(942,828762948898119830),(943,810728206269186100),(944,1261048030455603207),(945,70126220951332925597876375),(946,2213847999418284015624),(947,116560447381558),(949,6789090886362656276489),(951,3837359667077876072456),(952,1585320401323089951),(956,262474421489161483201370275844),(957,100067639189659),(962,2693494877130267500564),(967,139104194666711),(971,900803498021822473),(972,4422080338314117699579800034803847),(978,3468379728163981434902),(979,123323420671528301392281666),(982,118211593625671),(983,3468379729265103708185),(988,3209981195945246973981),(995,15089828501747556081668),(998,14295793811),(1002,29058629673),(1003,633901168695811224612172914893),(1009,3579082721600297181206),(1013,6198808653876867432469),(1015,1265559328744988697),(1018,1135030266232430748),(1019,13490380953),(1020,227054990057503),(1021,1153058959601156305),(1022,12618036865012607426579),(1023,8043748802220925706402),(1026,391847256133074969),(1029,29319919473868719998050326),(1030,1540282755445891091),(1032,170430141227039),(1049,1396163716931960851),(1056,175930249560109),(1058,69521425950599287018160262),(1059,101167217844371),(1070,8744801638765309755528),(1071,8486403092793753395252),(1073,9445872498503289585822),(1074,16980443361),(1075,98966516506685),(1077,900819991636017215),(1078,120960709206217),(1086,11437373169105750794247),(1092,117659824463924),(1097,1062960026334036105),(1100,193528878342224),(1103,127254679916888010556358663),(1106,10920940888539705581585),(1107,175925887426591),(1109,8117414157133750182035),(1113,17181352105),(1114,828750302634237961),(1115,3468379737509561810952),(1117,12618009843414641926169),(1118,118211594543302),(1119,3383639),(1120,122060489285782),(1121,255044061059611549399232200712),(1123,3383607),(1125,154485544902678),(1126,279253415144636436),(1127,3416445),(1129,1261055728110739476),(1130,8560239617486827618436),(1131,140753462083795),(1133,968375085693083795),(1134,16980386005),(1136,139104060448988),(1137,118211594150041),(1138,689133764974657566),(1139,1900769),(1140,1139538264241643693),(1143,16980476124),(1145,1157556511042060466),(1146,968389374981496855),(1147,175925887311889),(1148,16980345020),(1149,3800466178931396517910),(1150,2072808),(1151,15570755737),(1153,828762947891486870),(1154,828762948696793238),(1155,12101528030949210136644),(1156,128103305773080),(1157,1062973770363863209),(1158,436900847076171846),(1159,3514721),(1160,2892097),(1161,8191322731717166416004),(1162,3579091732649252192304),(1163,1040449725517078678),(1164,9961593105315117785094),(1165,101715093651496),(1166,140754468831420),(1167,118210990170247),(1168,11843201538727361036295),(1169,2629943),(1171,30239791300639),(1172,117111747322013),(1173,16980385993),(1175,4058752123909970722864),(1176,34088551841814),(1177,3800466180030908203081),(1178,262470492037476332793191841836),(1180,103366442524819),(1181,14765711573),(1182,137452846440607),(1183,21476401200),(1184,981897982156013608),(1185,31435023117833409453539336),(1186,6198831172421740118044),(1187,103366442541237),(1189,1044947826982305928),(1190,3416373),(1191,1153060607123431581),(1192,16980443320),(1193,725165861937872926),(1195,3383655),(1197,2695489),(1198,1819512527466643500),(1199,1153045213624918169),(1200,14765695123),(1201,15680227915793244430384),(1202,15570739353),(1206,391847256468676633),(1207,423386198426705951),(1208,6715317487940734992405),(1209,7379409246058533036055),(1210,123159530414176),(1212,16980041881),(1213,21475328041),(1216,1892536),(1217,14765695109),(1218,12101532526851584630801),(1219,270242367599198228),(1220,15503769766),(1221,954864831465685016),(1222,101708449873944),(1223,138548666081304),(1224,3449161),(1225,9297992278594801811480),(1226,12101532540045925842952),(1228,1044959372659728548),(1229,31435650392705809278091272),(1230,1126024165952250003),(1231,7859114703555652665491),(1232,116560446799925),(1233,117661971955765),(1234,1387137825308483604),(1235,175930249445405),(1236,31435650401713008532832264),(1237,140754468847838),(1238,1153045214430617760),(1239,1135034664614461636),(1240,1139514621721690274),(1241,3449129),(1242,227052842434582),(1243,9298203972522273767557),(1245,14430150852),(1248,9335047913926496157736),(1250,8560307186876347433160),(1251,1139514621251829917),(1252,1134986279256465449),(1253,436899747228540953),(1254,193528878342217),(1255,3514711),(1256,2810167),(1257,16980492510),(1258,716156463525953590),(1259,116558434115608),(1261,193520556818505),(1262,23689936956),(1264,193520556802121),(1265,123709756727494),(1266,118210789040275),(1268,900799093062967305),(1271,3578997151558109806600),(1272,1153058958661370015),(1273,2097383),(1274,3514697),(1275,711652309847171095),(1276,257515709381291302889053274120),(1278,8191196629828961018006),(1279,127558515990565),(1280,103366375415972),(1281,1507433),(1282,9297875169613139968124),(1283,12101501001654193168401),(1285,828762948898234525),(1286,12282405028),(1288,12101532540045925859396),(1290,3023201),(1291,3984965147614998298672),(1292,3579082721602243469320),(1293,13023869734385554604100),(1294,7932987261437885997188),(1295,8486204919017993052181),(1296,101167217918125),(1297,1646776),(1299,3578997151558109700116),(1301,109960827248721),(1302,8117414157133615865989),(1303,5192920848324896149781944565596316),(1304,18858098736),(1305,756683907134595081),(1308,1819630178432172085),(1309,495455339551440937),(1314,105015575683230),(1315,122060220457095),(1317,15503794360),(1318,15570755765),(1319,119861063303365),(1320,6789217068524942598277),(1321,31133418852228260298039304),(1323,3449113),(1324,2629913),(1325,846777897163235461),(1326,1396163716931960863),(1327,140754468847806),(1328,819741999438700567),(1331,12101532526851450347528),(1332,122060220833942),(1334,99135754491495030840434705),(1335,103369946699529979484102729),(1336,3837386676580274069545),(1338,101167217918085),(1339,1076461478293684399),(1340,122060220833990),(1341,9335119975369630458062),(1342,123709488251030),(1345,116560514719828),(1346,122060220211335),(1347,15089733919008555704326),(1349,117112082342021),(1350,100616052662425),(1351,9445872500154704765134),(1352,1135017067729715261),(1354,100617461948569),(1355,138004548583588),(1357,13490380969),(1359,140754468700333),(1360,140754468716734),(1361,1657456061760471088),(1364,7895918079571503816727),(1365,15053020599039849799746),(1366,1261030437598470149),(1367,1072087508416986776079123554312),(1368,202317321011248),(1370,13208337187766832390185),(1372,207993875794555024665588318212),(1373,29058629680),(1374,122060220809239),(1375,3800421132487614603286),(1376,53199119357155448965939336),(1377,421967749342159459622661945971799740268548),(1378,1657383493724545097),(1381,175926021627933),(1382,1585335794821406800),(1383,1153060607727427743),(1385,1261054627659587589),(1386,1135029716073283614),(1387,10330568534579856269337),(1388,9298059812248247607377),(1390,1135012121739755550),(1391,120960709206212),(1393,1153060609605869661),(1394,99135754491495030974652441),(1396,108312969494662),(1398,123705259261976),(1399,1008926177124515936),(1400,1396146123605008409),(1401,123709488275613),(1404,981902380337037398),(1405,3837202016899514548232),(1406,130857119236286),(1407,1130507972356915350),(1410,227053312335894),(1411,139103657509038),(1412,17181368501),(1413,12101960436988187844616),(1415,1004420928631373854),(1416,1004420927825969182),(1417,436900847075950640),(1418,138003609215111),(1419,16980476092),(1420,31433842382079911780335624),(1421,16980361406),(1423,257520848090832956003411238920),(1424,1008921229187940551),(1426,1585335794821480477),(1429,138001058799780),(1430,65894242622850078675615876),(1431,1040449725516660871),(1432,1892577),(1434,3800308532600855928854),(1435,31435871618512959398289416),(1436,138552693473310),(1438,1153060608264618190),(1439,247724370334834710),(1441,8523395679379461947524),(1442,8117490733720645378193),(1443,53198639737299335484866695),(1445,175930249445421),(1446,999917328669024391),(1448,170431214968879),(1449,122060220588179),(1450,140754468454511),(1451,14698602694),(1452,130857454854370),(1453,1076486768202145926),(1454,1076488417469587590),(1455,1507497),(1456,16980385976),(1457,1843384),(1458,905324690909896837),(1459,6198822165229935296552),(1460,1384601),(1462,77380476876833894348415110),(1464,103915929854108),(1465,828762948696744071),(1466,436900847076171798),(1467,3800466180031243804745),(1468,4543764891207636187702396808429704),(1469,77681416956048708681777287),(1470,999917328870596761),(1471,828750302635237509),(1472,1589827299619561545),(1474,486445940870971409),(1475,119687567288493311217205314),(1476,828749752879423623),(1477,4058752123909836505136),(1478,101165808427143),(1479,968375085693132953),(1480,272377942061635888737635606566),(1481,1585320400987488287),(1483,15839584452),(1484,6752265023136403062824),(1485,968391031162069127),(1486,14765695177),(1487,127006882062471),(1488,32989040074774),(1489,69520245219352135872135336),(1490,15973802081),(1491,1396163717401862163),(1492,8265136760400524206236),(1494,227054990180374),(1495,1035925232349929606),(1496,563003285842878486),(1497,1892559),(1500,137454457340082),(1501,2072760),(1502,77380587633858430155210914),(1503,1139528367697477686),(1504,9445872507299181199522),(1505,981901280825409620),(1506,105014904504479),(1508,887312493034512518),(1509,11474343214599618478088),(1510,9334863232799689334808),(1511,999917328669073543),(1512,175925551767583),(1513,123709958095008),(1514,436899747228540950),(1515,436899747228737567),(1516,120960574890117),(1518,1044962122311262409),(1519,14295834771),(1520,122060220833927),(1521,118211795476633),(1525,981897982155882520),(1526,120960574963845),(1528,17181761737),(1529,126457259827241),(1530,1261048029516054545),(1531,3579060207449779937300),(1534,138004683096295),(1538,126457260343401),(1539,1396172513494884393),(1540,13490364569),(1541,17181352089),(1542,15100977305),(1545,1396163717401862169),(1546,101167217918013),(1547,1819512527802261548),(1549,981897982156128310),(1550,1139538262496116808),(1551,8486502191235465855176),(1552,15503630489),(1553,1135026966690889852),(1554,15100993689),(1555,1860034478551121945),(1558,9482761462708102701152),(1559,31434764813864688064708633),(1560,170437120548902),(1561,29319661187924842210730009),(1562,17181368473),(1565,89464347903039054343864345),(1566,1035941177416278183),(1567,3800421132487614603289),(1568,10921215642752396894216),(1569,828748653367795848),(1571,31133049917337438513209366),(1572,1914090322020597808),(1574,139104194519199),(1575,1819512527668027438),(1576,756690507694317608),(1577,67103020796430335752716433),(1580,77380587633858429484122274),(1584,1153045213625311392),(1588,123615875086324775648419849),(1589,436896997979906079),(1590,2072777),(1591,9298203956026310459525),(1592,12617964789824101752839),(1593,391846156621307929),(1594,5829873772402676318229),(1595,1819630178432155703),(1596,1139538264241578153),(1597,31435871731111196889497625),(1599,60150848751903525773131908),(1600,9297920205609078169724),(1602,6789217066326187851933),(1603,12148088985),(1604,2150175607069896720337864199553028),(1608,138553900974165),(1609,138553498271829),(1610,36997716954740925359774937684648262051865944965124),(1611,1013431426018943123),(1615,328796859336409105),(1616,1382790498151249048521751127997607798269591556),(1617,21475344431),(1618,77380587633854580723564701),(1619,123323420585954960468361245),(1620,815249950523097250),(1622,10330505457795518857223),(1623,70126184003803232857030790),(1624,193520556802065),(1625,328795759824764945),(1626,17181368489),(1628,792313664997628419433094897693),(1629,13577299091390355341329),(1630,1261055727171215367),(1633,140754468438189),(1635,123709488251078),(1637,4058770142156972343376),(1638,128105319039030),(1639,1153060608868475070),(1640,140754468593854),(1641,16912310325),(1643,12101424440460393652249),(1644,1044959371854258309),(1646,70126220951326327857029282),(1649,17247854677),(1650,138549739823144),(1651,810742502202318983),(1652,1153060608264356014),(1653,1153060609606656157),(1654,1004414880512729160),(1655,8228175710559159967784),(1657,13577299087540454031401),(1658,1445715960773869616),(1659,140754267390158),(1661,860291444757594268),(1663,2072807),(1667,8486484173537817460935),(1668,9445872500152221319327),(1671,116560581591124),(1673,31133418915280304214450201),(1676,1004420928095289396)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2610841 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x60627086ef1971 0x288418a864504b9 0x121c15b866d1272 0x2a2c3008a50834f) (w 0x5260a4885683bf 0x2f7c5b28b8d0e25 0x1ec038871283f7 0x83615b8bb880e3)) (q (w 0x19ac11dcb87194d 0x1c4a137c0090cc2 0x129213cc121022e 0x231c37288a7064a) (w 0x30c445835b05ca 0x28143f280fb07c6 0x9e444a815b105a 0x9f6184814902da))) (q (q (w 0x226a03bcbdf00ed 0x7d40a943158162 0x230c37b41f5860a 0x1f343f2851b0716) (w 0x9e43898a05112a 0x3ec02b81df10fe 0x5345c6815303f6 0xc240fa882d062a)) (q (w 0x1de03b814e83bf 0x1e1c192893900e1 0x69a0fac47706ea 0x69e4b0893902f6) (w 0x184c241817b08e5 0x7043fc88951276 0x7d437281a700e2 0xc542a1881506b6)))) (q (q (q (w 0x53c41687e503be 0x32040a741a78612 0xcf20fac305108e 0x7d40d388571326) (w 0x132c0a441a7826e 0x1d0a0a4c1a710ae 0x2cc260826b16f2 0x19143fa8569069e)) (q (w 0xb4c0bd82b50382 0x10ac018802f1792 0x120c09082790736 0xc542a1893b1376) (w 0x77c0d38143028a 0x1e1c15182dc8063 0x1f2445081b503e6 0xc409a827d1302))) (q (q (w 0x51407d87e506b6 0x52416c81df034e 0xe9413c4031905a 0xe6456c40b39376) (w 0x1cac268854b0942 0x56c0da87f917ae 0x69c05988950a36 0x1f9418a803103be)) (q (w 0x1a3405240318292 0x1a4c23b8299016e 0x152c1d887370dde 0x1a42ec82a30cf2) (w 0x2e2c0c08758814b 0x19442d185d507c2 0x17640528517048e 0x21bc451887f15b2))))) (q (q (q (q (w 0x2963c382a30f92 0x292c3fa82db097d 0x150c0528bd90736 0x3ec0d78187062a) (w 0x50c0cc81450232 0x46c42b8197140a 0x47444a815b105a 0x2960ef80310352)) (q (w 0x2ce545802b083d 0x22840f983af02c5 0xc5403b887f1302 0x6a40ad882d014a) (w 0x1de18481df0062 0xc403b8a9510ad 0x120c29a856880ef 0x6a40528077112a))) (q (q (w 0xc542a181df0062 0xe3c11483ba8063 0x1ac43788a6d07ca 0xac38940778e16) (w 0x466184814c814b 0x26444d9851d00ed 0x245426984d903e2 0xd6c2078afb0dd2)) (q (w 0x296c19282a311ee 0x21fc3c38ad900ae 0x215c5b28b7f02a6 0x47409182790fca) (w 0x259444d859b0232 0x21bc45180b10612 0x222c06188950582 0x1de643882d0062)))) (q (q (q (w 0x2a1424580a5083d 0x272462040a5896a 0xea436184b7083e 0x2b642a589a90e6e) (w 0x2c444d8c87105a 0x15c43f89650b36 0x1dc0a180a50a2a 0x222c06188950612)) (q (w 0x197403840a58062 0x30c44a8143014a 0x1c603b80311116 0xb72052c309029d) (w 0x1e1c151835b07c6 0xa94230844c8233 0x6d43e4835b09ba 0x48c3f288570232))) (q (q (w 0x1c405280fb023a 0x1dc643882d10fe 0x2254058889b0612 0x3024018888b0186) (w 0x1c630280c28063 0x1de09d8c690281 0x145c2018aab0c79 0x722052c7a70a32)) (q (w 0x128441b41198206 0x20da09ac4d109b6 0x26020a1c4db0ab2 0x4dc10d8149861a) (w 0xcfc4178c3f107a 0x56e09b821b061a 0x2920b1c32b02e1 0x7dc0bdc90f076e)))))) (q (q (q (q (q (w 0xa741bc82dd0dda 0x5ec37641818212 0x1814020417b8212 0x1b843538ba7003e) (w 0x1b3c19b80a50e6e 0x58c42083750d92 0x93441781810212 0x5ea020c83f1062)) (q (w 0x10437286e9113e 0x4241268831107e 0x4244904041905e 0xe401d82d68333) (w 0x4244658109027e 0x1ff44e88ba68073 0x1adc330806f03fe 0xaa414e86c90cfe))) (q (q (w 0x20c458286e506f2 0x232c00f813f02c6 0x4240ad883f0072 0xee1268335105e) (w 0x126c2ae84850e9d 0x203441b851509f2 0x273c0dc8661027a 0x1b7c3ba86c912ba)) (q (w 0xb7417282a9053a 0x20c443383350076 0x232c09d801f02c6 0x10441d883f0072) (w 0x5c44178109049a 0x2ae201cc82f0212 0x504014845b06fe 0x30ec65e8ae5027e)))) (q (q (q (w 0x26cc52b843500d6 0x20f442f88351322 0xde44f983f50dd2 0x32d42638817054a) (w 0xe441884910cae 0x262458583908053 0x8ac61d81ed03a2 0xe603589911366)) (q (w 0xa401dc0bb106d 0x1e12014c0010f26 0x1e4c12680f310ce 0x3ce232894280df) (w 0x6e43e887750206 0x12f445b413d835a 0x10d20d3c5150a62 0x1ba44c8849d0716))) (q (q (w 0x1ecc03789a7106e 0x193417385f9027a 0x20d442f806b034e 0x20f42cf865707ea) (w 0x934152802906a6 0x64c40b80010f26 0x99c41c40019662 0x21406540018002)) (q (w 0xa624484cf01a2 0x934311831f0a19 0x187401487550002 0x1fb41e187ff1182) (w 0xa612686231a32 0x34640148a790b1d 0x17f41fd4029849a 0x109c2bd406f8966))))) (q (q (q (q (w 0xe544a583f7046e 0xa41ca80bc810b 0x2f63058b6c8053 0x14f4068c5130075) (w 0x110c453413d8052 0x120c24d81310d02 0x1bbc05d883703b2 0x1f44230854d0e6e)) (q (w 0x934000883b027a 0x34014883505b2 0x50c126400d8016 0x20ba09ec0011076) (w 0x3609e800d03ae 0x27945a9844904d1 0x2dea0a1c2cf0ebe 0xaec65a8189025e))) (q (q (w 0x3418081430c02 0x144c2c7400d8052 0x34601480d08287 0x1d8413f80cd0d95) (w 0x62c420813b003e 0x4045788357031a 0x1ab429e87d106b6 0x1cdc37786e10d4e)) (q (w 0x1e4c06885150a8e 0x20c441f8b5f0616 0xa441a813d049a 0x3441780011076) (w 0xa62418166801b 0x33668c80bb106e 0x1d7a068c1d90075 0x288c1ce830d16a6)))) (q (q (q (w 0x344066800d0786 0xc341ce8a1c82cf 0x1fb40b384b90c26 0x59e06880cd001a) (w 0x174c2bd87410075 0xbb432885e50496 0x7343ff85f71182 0xf0c3af83bd0fda)) (q (w 0x344511830d16a6 0x59c006806f0782 0x62e1268623019a 0x74456686bd1149) (w 0x109c436857b106e 0x20ec233824d010e 0x170c5c2418d8002 0x634200802b1126))) (q (q (w 0x167c0c583970eea 0xf045a9875f107a 0x288c037830d0786 0x441d824d0c46) (w 0x1e4c0668817027a 0x16bc0b3800d01a2 0x3612680cd0286 0x1ac0008a191075)) (q (w 0x1a9c361802480df 0xebc1eb854d0e6e 0x3441c883100de 0x1282012c0011076) (w 0xe2c012806f89a2 0x960068889106e 0x17f446a802b1331 0x2e740438401093a))))))) (q (q (q (q (q (q (w 0x3444488370436 0x9441a80cd8b5e 0x21c20040258716 0x4fc02b80878942) (w 0x34600688390212 0x4f636782a11695 0x1a9c3768737014a 0xd541ac80d10d4a)) (q (w 0x20fc54d882f0082 0x3441c824d1062 0x16d41c580011076 0x50e01d8025102e) (w 0x189c1ed836f142d 0x1cb435388cf027e 0x1bc23089e10e6e 0xd642db8605106e))) (q (q (w 0x17645d8804106aa 0x934418882f0212 0x3441c80011076 0x75c0a188350716) (w 0x2aea012c025102e 0xf9c2e087070c4a 0x205c1fc82a50b46 0x4dc12684e303ae)) (q (w 0x441d8461004a 0x335c392881680df 0x1cbc4c88907107a 0x3441c806f13c2) (w 0x441d8461004a 0x1be419a809280df 0x233c0e786270d0e 0x1cb439886ef0652)))) (q (q (q (w 0x16dc23089e10e6e 0x7c5fa835906aa 0x22049c13f00ba 0x137c27184db000a) (w 0x4fc00f805d0126 0x1c7452b86db0276 0x2ec42ec8831107e 0x441d824d0212)) (q (w 0x278426f86f8800b 0x24e374872f039e 0x24c4c889070009 0x10408485d91762) (w 0x1184037882f02b6 0x20ec1268831107e 0x9400688390002 0x20dc1cc80d0800b))) (q (q (w 0x56c40b80bb0b6a 0x20d40068839105e 0x20da012ca57000a 0x3444480cd0732) (w 0x92037c005106a 0x205c00288351536 0xd6409e400580de 0x75c417804106aa)) (q (w 0x14374872f014a 0x20c441f806f102e 0x20ec0068839049a 0xe6404340058002) (w 0x9601d80570b5e 0x10600284c50f25 0x1532037cc430f65 0x1bc19b84e30ce6))))) (q (q (q (q (w 0x20ec2308057049a 0x20d403487750002 0x143c98041004a 0xcdc271873280df) (w 0x89c55f883c810f 0x1ecc0da814b01f6 0x1dd4037898d010e 0x11840208069054a)) (q (w 0x9441a80bb106e 0x441d824d00ae 0x143c9800d1072 0x20f442f8a52804b) (w 0x3441c80011076 0x26343c9891b004a 0x2652020c3d5000a 0x1b0c4c8822d13fe))) (q (q (w 0x175467987590ea2 0x1042d28567174a 0x94000883b0b46 0x143c9891b054a) (w 0xee1cc803a8083 0xfec13984270411 0x1be1c88b97135e 0x159c5d285dd0076)) (q (w 0x441d824d0c46 0x1e4c2d7830b001a 0x4d42a640bb800a 0x7cc11586c1121e) (w 0x167c01282a5131a 0x10441a80bb107a 0x246c12680011076 0x100205dc0050f26)))) (q (q (q (w 0x2ec22984670112 0x10441a85af0076 0x143c980011076 0x10641a8a230077) (w 0x2e4c3e881a914dd 0x1bf438188bf0e62 0x94230859d07ca 0x20f4000883b0f66)) (q (w 0x20e401d898110be 0x1e4c02083d5001a 0x280c4cd4005800a 0x93400284e3004a) (w 0x260442f80011076 0x441d83d508c2 0xec19f800d1072 0x3643bd86028003))) (q (q (w 0xf8401c8750800b 0xa942308ba50baa 0xeac4d4400d8b46 0x145c486402588aa) (w 0x12b400f87788073 0x1060828cac8077 0x1abc09c830f0d91 0x13ec57c40898d36)) (q (w 0x14b457c40bb89d6 0x146c40540cd8a4a 0x3664ee89e081a3 0x4d615982fd05a5) (w 0x222a09cc1130311 0x7e209ec8950186 0x14cc46041438a66 0x56e06e8c888297)))))) (q (q (q (q (q (w 0x59e10a8baf0155 0x4be09781290311 0x116023804505ed 0x2023c0310f51) (w 0x181c000418b8d9a 0x159c63c86cc831b 0x260418380010b4a 0x15d41cf85d28327)) (q (w 0x69e2d285670722 0x215c4c083070319 0xf642188a7a8383 0x82c0c485e31836) (w 0x112c0e080e3109a 0x159c11789890b26 0xc1c18587f10b4a 0x21320e0c1e31302))) (q (q (w 0x69c31680e31276 0x16942b381c10aea 0x2604183830b13e6 0xc1c00089a10326) (w 0x7ac0d340e39302 0x15d413a817c8327 0x146c3e9417d84e2 0x7063b38856834f)) (q (w 0x16941cc8695172d 0x3432b884e839b 0x2604160898d13e6 0x73442480e31032) (w 0x2cba071c18b0382 0x38a0c5c3cd0ec6 0xdea071c5a511fa 0x3c0c641d999ea)))) (q (q (q (w 0x78e541879c83bf 0x164443a800d1045 0x7c62d285670aa6 0x260c4db83a50635) (w 0x30ca0fac5a50ace 0x2e7c0f8887f0752 0x42d285670aa6 0x6220f8c82d001e)) (q (w 0x7de2b3899d03ea 0x32c1e0839d07f5 0x21fc0fb813d16a6 0x77c41681f1001a) (w 0x28c31d863f03ae 0x77e4f985a50ace 0x28c31d81f713ad 0x77c3d489f30ace))) (q (q (w 0xf720f8c5a511fe 0x1443a8838b1322 0x13423085a319e6 0x2e7c3cd89d70752) (w 0x7c4009800b0aa6 0x77c3d48791054a 0x17540eb88ff1766 0x1362d285670146)) (q (w 0x14630e848d1771 0x28e416800d10fd 0x18d20ebc44508f1 0x243c0ec83251132) (w 0x1320efc5f10eae 0x42026c0e319fe 0x182441041f18746 0x169447e835c83ef))))) (q (q (q (q (w 0x7ee4f9800f0002 0x7ea0ffc7010f05 0x2ee2026c0e3009a 0xc52071c6210986) (w 0x181c05841fb8c0e 0x82e30288808413 0x89e51688ab0311 0x75a0ecc2a903b1)) (q (w 0x25840c441d78852 0x11d42b2422997b2 0x8be160830c845b 0x1b3a038c24500e1) (w 0x18144104237866a 0x1ef412287be849b 0x9a603b80a484cf 0x250a135c5c3162d))) (q (q (w 0x11fc07d880b0f5a 0x1824334427180d6 0x9e6230827084eb 0x342138c48304e1) (w 0x1ec0c440d18206 0x11a40a98b8d022a 0x1814416407b836a 0xe1413ec821022b)) (q (w 0xa94230808684ff 0xa7627184108533 0x2f0a167c5fd122d 0x21ca16bc4f30a0e) (w 0x181c3f242db8c12 0xb9e610800085cb 0x31dc6278c171945 0x107c24d43058cce)))) (q (q (q (w 0x145c254430f8612 0xca62918a4e8637 0x19420e5c3370395 0x28ac0ec433f97fa) (w 0x5fc1df81ab0f0e 0x109c2e780f50a06 0xf642ea8c230b86 0x12542b3820f1766)) (q (w 0x4f42d68c730fca 0x13430387c90946 0x4dc160827701ce 0xb8c01e80b683b3) (w 0x1a8c33388c70d1e 0x327c5fa8c170d3a 0x118416c809100ce 0x6ac01a8226807b))) (q (q (w 0xd6c60b87e50cce 0x83e45182d90122 0x1e1c01e822910fd 0x305c3338035041e) (w 0xf616c80911146 0x83e2ee853f067d 0x83c61185030079 0xd4c1ad87e5092a)) (q (w 0x4f40268109100a 0x128c09b82c104ee 0x1e1c0d58b44807b 0x83c61182a90a06) (w 0x6440c1420f892a 0x28628180a1030a 0x1e1c0d580ad1581 0x2f140508c230552)))))))) (q (q (q (q (q (q (q (w 0xa5c00a8495041e 0x147c21c84e68143 0x2f5c28d896f1726 0x4fc02b80a10fca) (w 0x1b7c35289cf121e 0xcb401e836f1826 0xb6404881d9064a 0x37c07781090b5a)) (q (w 0x128c09e88a301d6 0x39c02686070f92 0xf609b82c104ee 0x1b1435a8c7101f1) (w 0x9dc10d857d1146 0xb8c45f81370582 0x231c609835506b2 0x134084813b0d3a))) (q (q (w 0x253437682610c0e 0xf409d869f0d4a 0x60201ec04d0212 0x24405286cf06b2) (w 0x243c1aa80a185b2 0x244376819902f6 0xd540b140df85b2 0x2e9c044867a81f3)) (q (w 0x2440c080b506ea 0x21f400f80df05b2 0x1cdc37086a7027e 0x22608480f90142) (w 0x2241ac8c95182d 0x1a9c09f801f10fa 0x24405087370dc2 0x2d608480f905b2)))) (q (q (q (w 0x37e271833701b1 0x5320b1c32518ed 0x14f409641398272 0x23f43038548825b) (w 0x86c18380010b5a 0x4840c4417382e6 0x5ee1ad878a8243 0xc520c1cb310f41)) (q (w 0x64644182450c0a 0xd4417341d9911a 0x15ba0c1c18313e6 0x4400b801b0196) (w 0x2d0a107c4fb09ee 0xc240c641218242 0x195c605818c844f 0x16ac4b2806e831b))) (q (q (w 0x1be5d983990ace 0x339a127c24f057d 0x26bc0a389650b9e 0x16945d98b970722) (w 0x51e02682d90ace 0x48609081171685 0x13416c82c10291 0x12545f5414982e6)) (q (w 0xe442ba85cf074e 0x17742ef833b03ca 0x21c63587890f16 0x1e6c34284610016) (w 0x1e7c02682d9040a 0x159c0b98791054a 0x40c18ba50b4a 0x7344eb41498292))))) (q (q (q (q (w 0xee20a4c6230292 0x181c1734277890a 0xbea0a4c149057f 0x32a4479424f849e) (w 0x1a145ac42e78bbe 0x4e2196c04d05b2 0x4e60d78b8916fe 0x32a19dc46118d5)) (q (w 0xc2446d8b7f171a 0x275c0fa812c867f 0x1e2c0a48623040a 0xa94498434b857e) (w 0xd6c0b982bf0f22 0x13321a8c34b009a 0xb3e02682d9059e 0x1e6c5d285d50221))) (q (q (w 0x3ec16782bf0f22 0xd6c0a4817306a2 0x5260c1834b009a 0x409081f50cdd) (w 0x27cc4b288fd0c7e 0x8140c185a5174a 0x4c12741218292 0x51c1968193073e)) (q (w 0x23f409e806f03ea 0x5cc02682d912ca 0x2e942d285670292 0x2faa037c1210306) (w 0x9741be82b501c6 0xc3447489b118b2 0x185c32989510bbe 0x159c2d28ba51766)))) (q (q (q (w 0x13416c806f0f52 0x524102818302e6 0x38e329850880df 0x4860da833f0001) (w 0x198a0a3c5050f7d 0x52610c804d05b2 0x1bd20b9c5ab11f9 0x101c37284df117e)) (q (w 0x28419a85c712f6 0x16c0848bb101f2 0x87c11088328307 0x1d4c4d3813b0012) (w 0x1b8435386c3117e 0x1cdc39587310dde 0x17c02d80650306 0xa9408482d90122))) (q (q (w 0xcd439b80a08013 0x2409f81c90d4e 0x1814410888701f2 0x1bc026857d0212) (w 0x82c00083d50432 0x25d2004c173027a 0x2fc409e80090cae 0x26000814902e6)) (q (w 0x2cb202dc1091551 0x314441640118022 0x25ec4148c768293 0x2fc432981cc82e7) (w 0x260c0c440098012 0x2d4416418392c2 0xbea05ac8291046 0x126c30084a1073e)))))) (q (q (q (q (q (w 0x64e0c1856708be 0x12140daca4f0941 0x126c0c181930796 0x64e15289a68307) (w 0x2d620e4c0170c55 0x62c3ad82b711e6 0x86402682d90906 0xc540e884a68317)) (q (w 0x223408481cb0af2 0x1ac2d182a50316 0x2cc443b87c10ce2 0x16942b3804d00de) (w 0xb2c5dc418b93e6 0x18b45cb8575092e 0x7362d285670c52 0xbec242843107b1))) (q (q (w 0x159c0f282cb05ce 0x28c14e87ba840b 0x15d42e1806f001a 0x13416c8685040a) (w 0x7342d28567002a 0x8340c440a3974a 0x18ec0518be10906 0x8640c58ba50c7e)) (q (w 0x7340fa8b310fea 0x234c41140a393e6 0x1a9c150812d016a 0xd6c39b80870f9e) (w 0x1ec406f89e108c2 0x28c412881f105a 0x544f981cd03ea 0x1bc59884d10afa)))) (q (q (q (w 0x60c4c0804d0432 0x293a051c0010012 0x159c2d289af1766 0x235c2fd8322816b) (w 0x140c05a40df8c92 0x60c051850509e2 0x14e30280528147 0x13f464b84ed0391)) (q (w 0x6e00d81c8816b 0x208a096c1b90459 0x15f4026882100a6 0x181409e4053870a) (w 0x3444141838146 0x28c029806f0306 0x4f434b80010432 0x1ba029c0090146))) (q (q (w 0x23f4029400d801a 0x14e2d288e70b4a 0xe420c1c7630971 0x52c5a181e903e2) (w 0x62e34b887e8297 0xf7a0a5cbb30295 0x4fc351870308c2 0x7240ff88248393)) (q (w 0xe2c01681951466 0x4c42e180f504da 0xadc2ba83911226 0x12c417388f303ca) (w 0x52c1d483cd01f6 0x2d644e2863f0306 0x5409b86571766 0x13416c821900de))))) (q (q (q (q (w 0x14c2b3818b0c1a 0x400480a30b4a 0x4fa004c5a511fa 0xcdc0b8402d8202) (w 0x24c42040538212 0x295c16c80910142 0x1a9c39b86a50dda 0x2b142d188288127)) (q (w 0x24e35187530126 0x2dd2008c0170021 0x6a00bc51709ae 0x194c1be86350982) (w 0x172c06640a18c2e 0x196440188ef0a12 0x13cc283801a8147 0x13bc280801a819b))) (q (q (w 0x11145ab801a81eb 0x1a64042823507fe 0x13416c83c10cc6 0x17fa042c9810b56) (w 0xf4440414b81de 0x6ac02d814b1106 0x8f40be823308fa 0x133c66e84d10a1a)) (q (w 0x1442468005057a 0x8c400d838b0732 0x18ec5ee808519fe 0x16ac2b38b590c7e) (w 0x27cc186823509ca 0x24160804d05b2 0x5403781371302 0xe5442e8b96800b)))) (q (q (q (w 0xb641868235000a 0xb040378137009a 0x164c085ab0012 0x12026c6070011) (w 0x160048cff0412 0x7ea028c4710035 0x32a042c00919fe 0x18fc5f08a6901a6)) (q (w 0x7d45d289f311e6 0x32e2418cff0ace 0x32c0048cff0cdd 0x21604280090c0e) (w 0x1022065c35b0535 0x21667f8009010a 0x157c4d685250035 0x3443f412d825a))) (q (q (w 0x33fc0268315000a 0x1401e882c800b 0xc5403780850012 0x5aa002ccff009a) (w 0x104c32740098e7e 0x3629586570c9a 0x1e3c1998319089d 0x28ba01ec52b0422)) (q (w 0x5ac3248405088a 0xc1c000404d83f2 0x17d420c85b880df 0x181444240858bda) (w 0x5ae32c86188297 0x5f624581270969 0x20920c1c1f30e21 0x2c386418b91ce))))))) (q (q (q (q (q (q (w 0x127412b8965195e 0x2f7c1cc85af000a 0x128c41087e9032b 0x25c0b382f08393) (w 0x4ac5cc835f011e 0x1fa4506833d1442 0x23e0d582b3000a 0x85a0b3c50517b1)) (q (w 0x293c24c404f809e 0x143a38a78839b 0x1429281f883e3 0x7fe605800083eb) (w 0x81607a8a4f15bd 0x14e445e844b1355 0x85e29f8cee841b 0x314a10cc2d10001))) (q (q (w 0x22409d421f8a7e 0x10141e940898212 0x2084002815d03fa 0x128c01a86230c0a) (w 0xd6230881f08a6 0x25940a7848307d9 0x246c07d8823000a 0xd6c3c882e11022)) (q (w 0x9f2110c001118e 0x118440f422d8052 0x2c942a587b11252 0x42412c88188463) (w 0x203401d423381f6 0x1cdc39586a7117e 0x8cc5d888290462 0x144138001082a)))) (q (q (q (w 0x10940ae403b9046 0xebc40f83930942 0x57600288270752 0x31dc32289471031) (w 0xdd41a986510bca 0x144148149048e 0x6140b188188463 0x28cc04e81ab011e)) (q (w 0x20a4230859d1286 0x140c09b8005104e 0x10141188929103e 0x20a440d85190df2) (w 0x146c3e782331762 0x105401d851502ba 0x8b44118001105a 0x73c19a8088811f))) (q (q (w 0x24a440f81730126 0x20a440d85190df2 0x206407c803b1762 0x1054119808f05fe) (w 0x8b44118001105a 0x2240a481728113 0x1be404782ff1032 0x8cc5d8803b0a32)) (q (w 0x441188291036 0xee4168415045a 0x229c3e7813901e1 0x19145d1837b1032) (w 0x15c4250850302f2 0xb441698c1512ca 0xec3c8891b0992 0x92201dc001000a))))) (q (q (q (q (w 0x17943b987270a2a 0x206411087cf0272 0x5e4322834f1746 0x15c425084d10a06) (w 0xb441698a2112ca 0x143c8891b0992 0x243c3728001080a 0x12aa044c03b0dda)) (q (w 0x20a43d880dd0ef2 0x144138bb1082a 0x23e1168823105a 0x207c2ec87fd0a1d) (w 0x4fc00f808f1252 0x2241198bb10276 0x1b9437488bf14ae 0x20a440d80010076))) (q (q (w 0x8b44118415105a 0x20b43038005104e 0x3ec19e8818803f 0x9f201dcbd517ae) (w 0x1c4411401f803e 0x103429986888113 0x27842308a1a811f 0xea440f8005180a)) (q (w 0xc7c0478941117a 0xe2c241801f000a 0x9f449d84d11376 0x57615b80008127) (w 0x144138b77103d 0x246c2a0830e82c7 0x12ec20f41738002 0x2dca0c2c49b0942)))) (q (q (q (w 0x2f5c4c641cf8606 0x426d83f10076 0x13440e481628077 0xec410851b02e6) (w 0x206417f818482c7 0x272c26884e3006e 0xec41081630f22 0x1f3c303881b0002)) (q (w 0x176c5cc804e806f 0x2fc06380970136 0xdec1a98297043e 0x1ff439186ef06ea) (w 0x1fa440d80570d5e 0xee0568005104e 0xec027cc051285 0x14413881f075e))) (q (q (w 0xebc519804e8077 0x208c0028827103e 0x6ac01d404f8126 0x250432d8545009e) (w 0x8cc2ec870b092a 0x181c00081730f22 0x209c414881b103e 0x208c01b801f000a)) (q (w 0x137c26a84d10126 0x136c41084e30f62 0x20842688b9d105a 0x60201dc82d09b6) (w 0x206437c8935182e 0x6144a082ff086e 0x1354414881b04ee 0xcd427187b109be)))))) (q (q (q (q (q (w 0x5cc3c880010656 0x136c41084d10662 0x24c411801f0076 0x24c044403b905a) (w 0x5340598b66809f 0x181c000891b02a6 0x5b44108187128a 0x7f447d881e817f)) (q (w 0x41198005104e 0x7c05f879119ca 0x208441680370076 0x7e0498823009e) (w 0x3c4027c467010d 0x2fe48d81390ee6 0x233c39b85e70c4d 0x261c09d869f0d4e))) (q (q (w 0x117401a826e8277 0x394414881b0a9a 0x1714240403581ba 0x1cb439588cf0c4e) (w 0x4ec07280dd006a 0x1e4411986051762 0x5246728001017e 0xdc01d801f0f62)) (q (w 0x20b441480931046 0x98200fc005104e 0xd04000403581ce 0xee1848000806f) (w 0x205fc2ff0001 0xacc00040dd85fa 0x52616083488277 0x20b1c1e10001)))) (q (q (q (w 0x7a4000418183ca 0x61e16081ea830b 0x20e4c2cd0001 0xd0c00041e1868a) (w 0x7a6500800083cb 0x1dea0f5c75d0001 0x2594000421f8582 0x5e60bc80008443)) (q (w 0x2116c9b10001 0x29d4000423194a2 0x36e06d80008467 0x20e1c1c30001) (w 0x282c00042358e72 0x91e5068000847b 0x2124c94f0001 0xb045b8424f8996))) (q (q (w 0x9b6642800084b3 0x2137c8b30001 0x1d2c000427d9a12 0xa8666c80008537) (w 0x33ea0cec2c10339 0xb045e642b38582 0xade60a8000856b 0x215ec42f0001)) (q (w 0xb040bf42bf9612 0xb2e239800082ff 0x2158c2b10001 0xc5c00042cd867a) (w 0x98e1318000859f 0x2007c00f0001 0x2cac00040318062 0xb4e20f800085a3))))) (q (q (q (q (w 0x2059c0b30001 0x29340004135826a 0x11e023800085cf 0x2160c2c10e19) (w 0x303400040df81be 0xbee00288848003 0x6a17ec10d0195 0x2b0a17fc4f10a06)) (q (w 0xa9459a40238046 0xbec122888e860f 0x14623580508613 0xb3a186c92315e1) (w 0xfdc200804902c2 0xcac11b40498f9a 0x120c120801a82c3 0x8de43684f509d2))) (q (q (w 0x108a061c2450185 0xcbc0b842418a56 0xcbc0a38894859f 0xac65741478662) (w 0x1416084170016 0x21d444083990b5e 0xc3e27b89a28583 0xec20483178146)) (q (w 0x24f44e3431996c6 0x185c3188633019a 0xa940f989268647 0x10fc1928b168657) (w 0x274c5e085150b9a 0x2b8c0ef432d8ca6 0xcb40efc5d51716 0x200c230832b109a)))) (q (q (q (w 0x223c2cf86530c2e 0xa9418c888d000a 0x21d219ecb691046 0x194c19e833f87ea) (w 0xd06303833d912a 0x2134166824f023d 0x208c002888f0656 0xcf4113834116d2)) (q (w 0x1efc151804e844f 0x208c0d787810352 0x223411387dd16d2 0x94443a404f8632) (w 0x194c47e83f50b36 0xa8c47b86e91366 0x1444781f3065e 0x1efc181803b109a))) (q (q (w 0x208c0d787810352 0x225411387dd16d2 0x13c44a8bbb009e 0x89e401832c809f) (w 0x223419f858319e5 0x1444781f30632 0xa943298979109a 0x17d2128cb691046)) (q (w 0xddc230832504d6 0x231c3a986e5067e 0x297c1a98c070dba 0x223c15282510baa) (w 0x208c18c888d000a 0x194c4bc884d16d2 0x14447859f0812 0xb72128cb691046))))))))) (q (q (q (q (q (q (q (q (w 0x15c57d426b81f6 0x94401d804f02a2 0x208c0f982a50b3e 0x9ac5b48005111e) (w 0x223c41181f3054a 0x5465b4884d000a 0xb8c192892311ed 0x534131878101f6)) (q (w 0xec027800b16fe 0x223c41181f304a2 0x532005cb69000a 0x5441ad800b11ca) (w 0x2134128803b009e 0xec02782308017 0x13e128800b0276 0x2c027811f0599))) (q (q (w 0x267a005c2510076 0x16bc200404f82ba 0x2f7c00a82570732 0x109c2208010823f) (w 0xe642d9890b07fa 0x5412b84850bfa 0x120c0ca811f17be 0x461cc849d002a)) (q (w 0x16e530805b1099 0x29403b8cbd150d 0xdd4197829a80ef 0x1fa458d835306c6) (w 0x47e05f82bc814b 0x1fa458d83531596 0xcec636881e82a3 0x5463e781511032)))) (q (q (q (w 0x14041be81490469 0x2c1c10b824b04aa 0xda43f483851636 0x834102415d800a) (w 0x14329808f032b 0x8c663682058906 0x2914117834f01bd 0x13e40cb8145063a)) (q (w 0x7c45ae80bd05da 0x195c129800d1276 0x1ae42958cc716c6 0x209411b84830316) (w 0xf92049c2310126 0x8941d7806712b6 0x1443c88773103e 0x7e40d881b308a6))) (q (q (w 0x14413855f0ab6 0x166c32b80931046 0x8043d885430316 0x207c1d78984817b) (w 0x89437489910b5e 0x24c4118005104e 0x1e440f8c7730b36 0x150c0c581b10366)) (q (w 0x1e420d8c2010f62 0x158c23781f1031a 0x1ec405e81dd0362 0x150c0c586570402) (w 0x250422289d2817b 0x13dc0b5855b038e 0x2f605e80b10cb2 0x11bc1d78a331285))))) (q (q (q (q (w 0x1444a0881f180a 0x5ac2ad8453038e 0x40c00288270cb2 0x2f43e780931046) (w 0x1dcc51980f282d7 0x20641ad805281e7 0x6e43d88c470562 0x207c60283af01e6)) (q (w 0x208c0818005104e 0x156a029c82d0126 0x14c32b81f900a2 0x2f43e7800502d6) (w 0xd6c08682ce81e7 0x4346128818821b 0x1e440b981b70f62 0x1f3c049882301e6))) (q (q (w 0x2062079cbd3017a 0x208c000830305fa 0x7c20b5cb630126 0x62c0ee856308de) (w 0x5ac3c886570a86 0x13dc41684f90f62 0x5ce05e87cf01e6 0x150c0c585af00a5)) (q (w 0x5cc416816b0f22 0x2f43e780f309ee 0x1d4c2e180d480a7 0x1bac58b8017076e) (w 0x2940f281090332 0x5745e28819045e 0xd4c0b6881b1052 0x274c3f485d51636)))) (q (q (q (w 0x7c47e859b1776 0x20940498823026e 0x24443b8401780a6 0x208c00b87cf02a2) (w 0x1fa428484d10126 0x14c412801f0ca6 0x87c2b58602802f 0x114430b819f02d2)) (q (w 0x194c3f485091382 0x246c18188fd13a6 0x7c58d83631776 0x32ea052c053104a) (w 0x2940d7877301e2 0x3ec3e786eb0ea6 0xcbc167810d06ea 0x1e44181891b1032))) (q (q (w 0x2eec47e859b002e 0xd4c0b680931046 0x7c4e985d51636 0x38a00bc053104a) (w 0x7c00b87b10a0a 0x5e3f48053104a 0x1ec410b810d0f9d 0x24c41185050a02)) (q (w 0x23744124053802e 0x14543e781030cb6 0x207c0028827002e 0x296049882318da) (w 0x2940ae8ceb042d 0x24c00b86170ca6 0x2f44bc8790817b 0x23bc2e58216817b)))))) (q (q (q (q (q (w 0x209419d80530f9e 0x5c32981ff11ba 0x24c4118c6d103e 0x2092029c0bd1032) (w 0x42405285310cb6 0x2f440c80530f22 0x144138c6d103e 0x5c28a80931046)) (q (w 0x14940ee81b480a7 0x7c41280170a5a 0x14e126801780a6 0x2502049c01704fd) (w 0x23bc29c85330b96 0x1fa400f80e3070a 0xae41c240a5802e 0x208408a80170fd2))) (q (q (w 0x2960528825002e 0xf4205ec01703ed 0x341a06ac9e305d2 0x17e4259855b0fae) (w 0x3ce029882c81e3 0x50c16a82411281 0x3520a8c0050cae 0x22206ac005081a)) (q (w 0x54600b882102a2 0x24c294820f0229 0x29400b88210982 0xabc54287988127) (w 0xdb409881bd148a 0xa44245814505da 0x1e3c106803d089e 0x20b427d820f001a)))) (q (q (q (w 0x354308860d00a6 0x22400285550aae 0x24c0a880171042 0x13fc079403d814a) (w 0x278201ec03d014a 0x170c2ea85eb142a 0x1458b89d3180a 0x7844a0853908c2)) (q (w 0x29426884f30a0e 0x20b401e8825103e 0x208402980c31046 0x6fc1434089802e) (w 0x2cf40f280570a7a 0x10cc212837d0282 0x1cdc28586a7080a 0x1dcc00289e10286))) (q (q (w 0x5c41087eb06e6 0x194c0ff879109a2 0xf440f80a5104a 0x14c0618823105a) (w 0x2f404480171042 0x5c636801e802f 0x14c495882c803f 0x5e00b801f104a)) (q (w 0x50c59e8ba901c5 0x83a00fc0050ca6 0x30fc439403d89d6 0x33a412c863480a7) (w 0xd8466740898c2e 0x1a404140939782 0xbb446b84b48107 0x1c5432b8b630a56))))) (q (q (q (q (w 0x1d92052c00516c6 0x38a02fc0eb00be 0x24bc5c5851509a2 0x21d419684610baa) (w 0x167c40189510b5e 0x5c1528005111e 0x11840ef8226817b 0x14447859f0582)) (q (w 0x194c30b8017054a 0x1a8a075c0bd017e 0x16340a0857f12c6 0xa942cf806b144e) (w 0x2fc30480ea81e7 0x13dc05140bd817a 0x182444080bd111a 0x223432c82be81d7))) (q (q (w 0xcfa05ec0eb017a 0xd4c152805b07e6 0x223c0f9865319a2 0x213405180bb000a) (w 0x5c005879f017a 0x13dc440860904fa 0x28e32988030146 0x1ac6178639163d)) (q (w 0x16bc43a80bb88c2 0x2c3cf822f0c1e 0x7cc32982a50b3e 0x213400b8005111e) (w 0x3ae051888d017a 0x15ea05dc2a50175 0x2842e583950392 0x334458d80e10036)))) (q (q (q (w 0x45632985af0c1e 0xdac5e2822d1985 0x2cfa08ac653022a 0x21d408a87dd00b6) (w 0x28c44680eb0176 0xa9405e884d03e6 0x223c40180170b3e 0x28e005879f000a)) (q (w 0x28400d8ceb0291 0x2c6c070824b04aa 0x185c0028b0719a2 0xd9405140bd8ca6) (w 0x170c19140eb8ca6 0x223423081491996 0x21d42ce880313e2 0x954125888f01d6))) (q (q (w 0x2c1c30b864b0baa 0x2c6c0508515000a 0x8e208ac65319a2 0x4cc0698189008a) (w 0x23bc101830114ee 0x5241ad80cd109a 0xa3c05081150fba 0x2c6c12582550512)) (q (w 0xd4c5838cd10c96 0x28c00580051006 0x282022c6530c2e 0x1e7c02d80450376) (w 0x2232050c84d0016 0x1454050852d13b6 0x1b7c48780eb10ea 0x1e7c022805b05c2))))))) (q (q (q (q (q (q (w 0x2232050c84d0016 0x38c26889e1061e 0xb8436f890f0142 0x21d4401884d00b6) (w 0x2c3cf804501d6 0x28632980a3196a 0x220434d8b510045 0x1cdc19381470dc2)) (q (w 0xc5c44689e101b2 0x21345de825f09a2 0x4541b4836b178a 0x200c43088910142) (w 0x2c3cf8005111e 0x3ac43a86530c2e 0x28c329826f008a 0x1160b180168047))) (q (q (w 0x622050cb5f002d 0xae5c681530056 0x27e203ac075002d 0x45c17740a383e6) (w 0x4442440d3800a 0x3ae11f801681b3 0x45629985390035 0x7d208bc50505ad)) (q (w 0x14ec5e741318cae 0x50e0028c1e8267 0x9f203dc30300f5 0xcc415b41478caa) (w 0x9628c80248293 0xa6a096c1b90259 0x541914151823e 0xe0ea800282bb)))) (q (q (q (w 0x5a0b1c30b002d 0x76c00b4169855a 0x5ce2d8801682d7 0x5a0c5c5b5002d) (w 0xaac00b418d8602 0x20604080168333 0x5a03ec07d002d 0x1e400b407380e6)) (q (w 0x67e103801680f3 0x84a00bc06f002d 0x86c10a406f8436 0x61e10d81868363) (w 0x8ba046c21b0119 0x168c05d41b58436 0x15dc13981868177 0x58c30941878ae6))) (q (q (w 0x4ec06e8218836f 0x6ee00b861281bb 0x2640b4807d0191 0x67e0cf818880fb) (w 0x2f140cd8037013d 0x1444e4037832e 0x26cc3fe825a813f 0x10d403583af0e3a)) (q (w 0x10c06241979322 0x25cc3cd40438192 0x326198887e818b 0x30f417b86430c21) (w 0x48c5be8303096e 0x6f631b819b800a 0xd9c3218a470361 0x23fc17a82f302e6))))) (q (q (q (q (w 0x140918303186a 0x6de0b981b68393 0x47467b844f0c91 0x140c0e641db8a7a) (w 0x23c0e281cd95de 0x7320eec483000a 0x213a0e6c4830a72 0x1f7c1d2812f0196)) (q (w 0x552065c9bb01f6 0x26ec0658127074a 0x23c40381cd0e36 0x32e0ee8483000a) (w 0x167403582a5166d 0x73600b80a082ab 0x49c3ef835b02aa 0x1e8444b83a50312))) (q (q (w 0xf244dd81dd10ee 0x126c2818aef117a 0x120c002808f0196 0x4a45748246824f) (w 0x77c093884e83bf 0x26ec57788bd0792 0x23c065849b0a06 0x32e0ee8483000a)) (q (w 0x1414477856d0941 0x77618a812791fa 0x232001c3550005 0x4e45c681530166) (w 0x2972046c7df12a6 0x2ce0f9835b000e 0xc940a486010595 0x12820efc0b30293)))) (q (q (q (w 0x184a0f2c503073e 0x7c647e860d185a 0x180424381cf0311 0x2d44001818283eb) (w 0x231c35f82df1066 0xe0f986d10daa 0x2f41a98007180d 0xa9444687b90fbe)) (q (w 0x1e0028897065e 0x2d5a0cac4830329 0x120c2b4808f07d6 0x44034887683ef) (w 0x89437489b30456 0x2cc3ef81390f06 0x7e6152833703e6 0x5e432281b105e1))) (q (q (w 0x213c09d80dd039e 0x17cc0fb888d03f2 0xec44b859b0ca6 0x1f0400281f103fe) (w 0x5e64ab8ab481bb 0x73e3038c6d1135 0x23fa0ddc18b0375 0x7d420d41f182e6)) (q (w 0x62209ac2e7026a 0x184a0facc7f1736 0x7e60c681f78316 0x6c20c3c5fd030d) (w 0x4a41f482f30516 0x93c09a41298576 0x240c15d819e826b 0x2bc0c4419f920a)))))) (q (q (q (q (q (w 0x6840d2815702b2 0x55e0088190815f 0x8842f981df0119 0x1444b803b01ba) (w 0x17ca046c1b702ae 0x1c3e040dd8c0e 0x234303889b03ba 0x1e0c881b70946)) (q (w 0xc0c0c880dd0269 0x2542003c007109e 0x1cc5a3408d82e6 0x624039c1690136) (w 0x3760d585bb0b52 0x12620abc18d0119 0x5662d78399030e 0x211201ec03d0a11))) (q (q (w 0x2a5a0c3c52b0d72 0x6462e781e70746 0x6864508c3f10ad 0x29e4327844b030d) (w 0x6a0c3c52b0906 0x6a00ec01d0a5e 0x2040c441dd8a5a 0x1c446407580ea)) (q (w 0x2c545ad84b28103 0x77e326864f0bf2 0x31c04e80a90035 0x11bc00d40438086) (w 0x2043d0409d88ea 0x2a630387c88103 0x1d60a9811300e9 0xf629586550079)))) (q (q (q (w 0x54e25c83a902f1 0xa340d8417981f6 0x195412082108363 0x7fe2e588e083cf) (w 0x2784079849307cd 0x113c01e420388c2 0x12c0d8403d8f1e 0x46c0d286a115fe)) (q (w 0x46e56e88568097 0x2ba0d2c1630c21 0x5404b809b178a 0x1bbc36b82608137) (w 0x6c66758114815f 0x81e3d1859d0f35 0xaca106c1011741 0x194c08a80890ba2))) (q (q (w 0x1447780e311f2 0x5cc307420f802a 0x84e16187368423 0x185c07186530361) (w 0x24ec445820f002a 0x6f20d8c60709a2 0x1fdc09181c90c02 0x1be142806e837b)) (q (w 0x33da0d8c6090361 0x156c028833301e2 0x3c632b81310a56 0x4e00280130251) (w 0x3c2094c1ab02fd 0x14a419440f1800a 0x66405541c995be 0x38c2e581148157))))) (q (q (q (q (w 0xc12107c01511de 0x50402080fd00c2 0x1bbc2308665015e 0x1064f087370d4e) (w 0x9ec18880cf0e41 0x5bc1bd86650282 0xcbc0738375006a 0x2be00a825c806b)) (q (w 0x2f02067c0150815 0x54136416f802a 0x51e00a8146842b 0x32920a8c01502a1) (w 0x5408f4217802a 0x86600a8bc4823f 0x38a024c0150091 0x5400f40e3802a))) (q (q (w 0x24e00a8092803f 0x7d206ec01501b9 0x5401b41f5802a 0x5600a803c806f) (w 0xd636b86a90069 0x278407982a50425 0x86201ec06b110a 0x182401e42138b9a)) (q (w 0x297a01ec00517e6 0x1cdc2ea86ef127e 0x228210dc54d1716 0x886002821f8c0e) (w 0x194c113c1730c19 0x24402086cc845b 0x28441d488bc8083 0x264424e838b149e)))) (q (q (q (w 0x167424189e10e5e 0x102117c005043e 0x8bc33480ef19c6 0x6c40508227031a) (w 0x1061168005011e 0x106020822d131d 0x9e2067c133019d 0x194c0ca40ef8906)) (q (w 0x1184138803c832b 0x263a01ec00517e6 0x86a117c03d040a 0x145f98653054a) (w 0x8bc3ce871708c2 0xf60d88041007a 0xb6a020c18d0141 0xf4002808f032a))) (q (q (w 0xd3201ec03d0bae 0xf4102817310ca 0x6a050c03d03f6 0x72629481c909ea) (w 0x1404781950699 0x6d201ec03d03f6 0x195c0ef8611014a 0x28401e80050a56)) (q (w 0x48c0e2819a807b 0x2a0c42540a18906 0x48e0db803c814b 0xdf20cdc6090149) (w 0x194c002850b033a 0x11942f786dc833b 0x44444b8783180e 0xc4c37f8b170b86)))))))) (q (q (q (q (q (q (w 0xd4c0c485d50526 0xccc5a689d310c6 0x33ac066811519a2 0x76c1078195033a) (w 0x2fcc06986170ca6 0xb641528005011e 0x2f8c19582e4819b 0x52c45041958442)) (q (w 0x25ec1628182833b 0x14f40a986e50d76 0xcac59c8bf3023a 0x140668195033a) (w 0x213c230821a819b 0x6565dd86530606 0x6540cd80a10d99 0x145f982a5019a))) (q (q (w 0x79c0a280148143 0x28432b86110412 0x48c01e81b1000a 0x25ec32980c8802b) (w 0x54c2fc86e503b6 0x1f64588811d11c6 0x1443c8bf30656 0x48c00a81bd1092)) (q (w 0xc7c13a4015807a 0x5600a83f50ca6 0x1f1c5c38b81194d 0x3fc2cb80610d5e) (w 0x11840738c4709c2 0x1ac08c403d875e 0x32633b837a8143 0x26a2066c0fb0af1)))) (q (q (q (w 0x118c08cc3af0b42 0xe8423c411d80d2 0x2640b5870f0066 0xa02019c16900fa) (w 0x17243a281d30306 0x243c67984590d8e 0x32446389b30ea6 0x1ba437586ed010e)) (q (w 0x25ec15285a30dca 0x145c28c832f08c2 0x26628a843e80fb 0x28e2d083af0145) (w 0x311a091cbcb180d 0x1a9c01a41458212 0xf42a687370dde 0x55a01ec59d006b))) (q (q (w 0x54e073832f0032 0x1f820b4c7ef0cf9 0x23340868353017a 0xad40b5c0e70212) (w 0x26440364195800a 0x1cbc15282a9117e 0x5a42a68b8b0e56 0x274c07185d509a2)) (q (w 0x1b62ce83af08c2 0x65403685151265 0xf4428406d88c2 0x118403688530f2a) (w 0x540118091000a 0x22466880f4807b 0x2fdc3f0806d86d2 0x1418482b501ce))))) (q (q (q (q (w 0x5a632980150046 0xaa402b80c70ed9 0x11145c5876f052e 0x175422884d1037e) (w 0x274c0718acf19ee 0x185c32985150a36 0xebc2ce893308c2 0x54011846102d2)) (q (w 0x3d4044403d807a 0x273407140c78a7e 0x196c5d685150e56 0xda40634169875e) (w 0x40c3da87ab053e 0x99c32981690212 0x8c00287c30f12 0x1eba01ec03d002a))) (q (q (w 0x23341a98b1b0a2a 0x1f62063c0e70212 0x65628a851b159e 0x6543d2806d0189) (w 0x1eec43980c71092 0x194c002803d0f36 0xf600a8023048a 0xd4c2ea81110349)) (q (w 0x1b63298b1b13a6 0x1b428a843f0349 0x1b601e8653065e 0x2a7c2ea8c4d01e9) (w 0xa940f982191722 0xcec0b187ab017a 0x1f0c3da8611075e 0xf461a806d04ce)))) (q (q (q (w 0x1400a80230ca6 0x2f44638c3080db 0x25ec3ec81f30dca 0x2eec197810d02c6) (w 0x1b442488790f76 0x194c002803d186a 0x225a01ec0150046 0x213a036c005028a)) (q (w 0x21dc3e0806d02a6 0x54011803d0102 0x1b600a8408807b 0x1410f8145131d) (w 0x10fc2c0807c818f 0x167419781b7054a 0x24400280c70442 0xf4366803d00da))) (q (q (w 0x21bc451803480fb 0x263c303859d08c2 0xd601e806d0442 0x1cdc47f87d502e5) (w 0x228419c84e30a9a 0x1e1a063c461000a 0x26440258a07035e 0x146c374811b0fca)) (q (w 0x7c421f897b0a2a 0x31c19783af000a 0xb6401a803d00da 0xf4054860700fa) (w 0xd401e85d6806b 0xd401e81fa806b 0x540118408806b 0x12e0ea805e807b)))))) (q (q (q (q (w 0x197a02fc0d90f29 0x1bb439b8b1b19a6 0x25b435286a706a6 0x145c28a832f0cfa) (w 0x6d40c5406d8a32 0x1f6329860d1776 0x1b43d740c790ae 0x1b609b8091018e)) (q (w 0x62c47e854903ed 0x36600887a8818f 0x1b400a8c6d027a 0x8ea036c03d006a) (w 0x41c07f87c70cc2 0x443d140ff88ba 0xe042c28868820f 0x8741118ab101fe))) (q (q (w 0x1d4c48782c90282 0x1bb44ab894d14ae 0x1b9437386e90dd6 0x39c152897b130e) (w 0x7e4002832f0096 0x23f461a89088097 0xf540f180d90ca6 0xd403680c30096)) (q (w 0x2a201ec607007a 0x1f22025c13700fa 0x243c03b406d98da 0x25ec37486ed14ae) (w 0x12c036833103f2 0x1ef2025c7c50f6e 0x543df80c30022 0xd402586070f12)))) (q (q (w 0x73c01e80150f7e 0x27406b4035806a 0x2e005879e807b 0x150c00a802303f5) (w 0x1b61a980bc8097 0x1de002816b10a1 0x157c2b281c70039 0x1ddc5df81b309ee)) (w 0x311c659810900b6 0x196400a80e7065e 0x3b 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15100747828),(1,93393430738892324237385769),(2,231),(3,123155570753623),(4,1153058958997176519),(5,14362001432),(6,1049462422665494718),(7,15503646772),(8,14295834777),(9,968375087236538409),(10,1761333),(11,12415565864),(12,328795760898547732),(13,14631420108),(14,5132006757751476251980474110681113),(15,9335061429673784934556),(17,16980295766),(18,3837359664329499680776),(19,3578997139463481761797),(20,14430150861),(21,828753051884134546),(22,1261038134314082312),(24,138548733771828),(25,4543787174127384021797917655343144),(26,15033663541),(27,7047372394819597934644),(28,436899747497435206),(29,12416393268),(30,1153045214296006801),(32,1499176),(33,539804727765020336780639010951),(34,11073388584),(35,138546787024920),(36,8560248631284561641524),(37,15100198965),(38,633901471665158410865387143324),(39,7859029134062751211572),(40,123709689569481),(41,524947026748403106550892535833),(42,59847953106111429574983815),(45,963870386418819095),(47,959366781020323864),(54,139098891739189),(55,1035927981732978729),(56,712789),(57,52291945372594961009139752),(58,6789122482486937575464),(59,76471273164883119881560089),(60,110510113611816),(61,100615851286673),(64,123159664394264),(65,3837251564191997018129),(66,61146678563865985976694842920517632044),(67,563003285104361501),(68,77380587543786437540544565),(69,548888),(70,16980049960),(71,126458535796936),(72,1491011),(73,1153060606720794796),(76,1004356048117006377),(77,67101286662874168734916749),(78,123709689569425),(79,876646),(80,3210062264586360578073),(81,255041945181172799619887079432),(82,116558500888630),(85,52896408282395678191190056),(87,12483674284),(88,16913277052),(89,3800421125340789022751),(90,123709890871453),(93,76468137087768607072763929),(94,139100972900405),(95,12416639028),(97,8322211925),(98,7379409281793667956759),(99,110509240418328),(100,486445939729858608),(101,554662125221868431120555548768),(102,45640786829414907450171400),(103,968387730009636996),(104,29319661219451688064376857),(105,118210923012243),(106,123709756727496),(108,1135024217575620632),(109,968361341596360756),(110,4503222349781629425245735793754152),(111,77380034154976126191501364),(112,140752186753183),(113,16980361436),(117,8560118003803140194344),(118,8560212598639050236040),(119,64987621585689410869207065),(120,15101296855),(121,3800466168482948653076),(122,139103053717710),(123,25388475337673277540712452),(124,68723436609558),(131,1035945025773289496),(134,391843407708020765),(138,14967038156),(139,1139532215585316948),(140,255044968012293734397047545864),(142,31133418946813199529615377),(143,16980041780),(144,968360241816281140),(145,257522660298858163390787141640),(147,16980287645),(148,623988277066306583171999825973),(150,1153045214430208145),(151,118209782145156),(152,1843419),(153,118211392823431),(154,117110270533684),(156,101165741318289),(157,12282388532),(161,999917329072111816),(163,139103321710644),(164,8597142106232739831860),(165,126458065297510),(168,139103120605236),(170,3800358076045517463577),(171,16980041768),(172,8117526769662610022441),(173,144295842390971137499199812168315419279364),(174,1153060608666755229),(175,14430150789),(176,1842040974185308206),(177,12416393256),(178,3800421130838347161622),(179,1139527817203261573),(180,9334516425390805295126),(183,1153060608801169580),(184,34088887443478),(185,1908776),(187,1843401),(188,1022605575765281101670766682135),(189,711652308236558360),(190,122060220391571),(191,76170443977821177584386101),(192,11611185204),(193,1333122118241820708),(194,11074052148),(195,77379738971038301529112766),(196,9798992004),(197,15638011944),(198,12416639016),(199,123709756711113),(200,138002468020357),(201,175930249388061),(203,69952732903821922914033695318264324121),(204,97318524297256),(207,6789226065278165614632),(208,623991299749632836744430034969),(211,6715326464904091328566),(218,833265996822650921),(219,1253416),(221,13489307688),(224,138552693669942),(225,104465886666804),(226,118211795869846),(228,1013432526336352469),(229,4612014803742120681494),(230,426024),(235,1076483470271250573),(236,123159665344608),(238,123710025187532),(239,9445768915713806368958),(240,139100905775156),(241,116560514154520),(242,14295867549),(244,103366375276596),(245,828762947421650996),(250,64987621946024667106132100),(252,13490380840),(254,138552760959177),(255,139103322210509),(256,123709353615517),(257,7140220300587030974845206986563609),(259,1035937875659399192),(261,117661972275286),(262,32989040074777),(263,16980345047),(264,17181376552),(265,139104127279263),(266,828757999954927668),(267,9445872513898264248477),(268,12819202207),(269,77380586976265257949462576),(274,175930249289745),(275,2097192),(276,120960574890118),(278,2072616),(280,16980304085),(281,101167016222772),(286,828762948361232436),(288,1153045214095073440),(289,9297983259302731743356),(291,12282265652),(292,1153060607123234868),(297,123709488275606),(306,1315111018065862660),(307,1139528367697264668),(308,58491711198742370810111272034475646996),(315,14698586269),(316,64987510905224968611897369),(321,9297870650066969813079),(332,563003284634542109),(334,563009333559107613),(336,1044959371853865012),(339,10920940888539839799313),(344,15100993588),(358,101167351906356),(359,279253417023741974),(360,138001058660404),(361,116010826104884),(371,15570755636),(373,67102393593621030745907342),(380,8301967182756440096913),(381,14227914836),(383,121510330744989),(387,463904850170945558),(388,1139537163924963430),(390,1445685719506083865),(394,16912449632),(397,1540284404982276118),(399,14430150857),(400,4058770142154488938537),(405,56628540153887),(413,436896997510144031),(449,1139528367697231896),(451,1013419877589385268),(452,1135034664614502596),(503,31433842382079911780335633),(505,180757986115227590320183255062),(506,2097353),(515,563009333223718953),(525,128107400544421),(526,1010270297069634516180458315824),(534,1153060608465920213),(538,99135717629532080812924953),(541,1657381843852976176),(542,7859051652060552429701),(551,131406069620886),(555,463924093772226582),(558,193520556679197),(564,100616052613270),(583,9445732859425305387158),(586,120410818732189),(599,1612420065218322502),(627,2515281262251981731508037960089628),(656,262472003637517751443241058334),(676,1135008819244761112),(692,9298167939327208341660),(700,31433842382078812268707848),(709,247718872306884616),(710,2693440830086247030804),(731,37782953658532082238308398),(734,10330559500991047294984),(735,3209981193195327004680),(748,436896997912944662),(761,12349046880),(781,12819292332),(813,3800466180030908145686),(816,1787965337157812228),(819,1823994134176776196),(821,1842008532686258180),(826,2693494877130267500566),(840,3514641),(850,3514649),(851,3547417),(853,1010196854899879905402200621122),(857,1319590975911280644),(862,2892073),(863,3481897),(865,3547433),(873,89464347903039054343880729),(881,11843278096073809510408),(887,3547457),(893,247718871904206868),(900,31133418915280303409061913),(903,7637744768020833730696),(908,1135045107491635356),(916,3800466176181677580310),(925,4058770142157374619686),(926,3481959),(937,3481969),(949,6789090886362656276489),(951,3837359667077876072456),(971,900803498021822473),(995,15089828501747556081668),(1009,3579082721600297181206),(1021,1153058959601156305),(1022,12618036865012607426579),(1029,29319919473868719998050326),(1049,1396163716931960851),(1077,900819991636017215),(1114,828750302634237961),(1117,12618009843414641926169),(1119,3383639),(1123,3383607),(1125,154485544902678),(1126,279253415144636436),(1131,140753462083795),(1134,16980386005),(1139,1900769),(1143,16980476124),(1146,968389374981496855),(1147,175925887311889),(1148,16980345020),(1150,2072808),(1154,828762948696793238),(1156,128103305773080),(1159,3514721),(1164,9961593105315117785094),(1166,140754468831420),(1167,118210990170247),(1173,16980385993),(1177,3800466180030908203081),(1182,137452846440607),(1185,31435023117833409453539336),(1192,16980443320),(1199,1153045213624918169),(1200,14765695123),(1206,391847256468676633),(1208,6715317487940734992405),(1213,21475328041),(1218,12101532526851584630801),(1221,954864831465685016),(1222,101708449873944),(1224,3449161),(1229,31435650392705809278091272),(1234,1387137825308483604),(1241,3449129),(1242,227052842434582),(1257,16980492510),(1258,716156463525953590),(1264,193520556802121),(1268,900799093062967305),(1271,3578997151558109806600),(1274,3514697),(1275,711652309847171095),(1278,8191196629828961018006),(1288,12101532540045925859396),(1291,3984965147614998298672),(1295,8486204919017993052181),(1297,1646776),(1301,109960827248721),(1304,18858098736),(1308,1819630178432172085),(1309,495455339551440937),(1314,105015575683230),(1319,119861063303365),(1323,3449113),(1324,2629913),(1327,140754468847806),(1331,12101532526851450347528),(1336,3837386676580274069545),(1340,122060220833990),(1342,123709488251030),(1350,100616052662425),(1351,9445872500154704765134),(1352,1135017067729715261),(1355,138004548583588),(1359,140754468700333),(1360,140754468716734),(1361,1657456061760471088),(1365,15053020599039849799746),(1366,1261030437598470149),(1367,1072087508416986776079123554312),(1372,207993875794555024665588318212),(1374,122060220809239),(1375,3800421132487614603286),(1385,1261054627659587589),(1386,1135029716073283614),(1387,10330568534579856269337),(1398,123705259261976),(1400,1396146123605008409),(1401,123709488275613),(1405,3837202016899514548232),(1406,130857119236286),(1415,1004420928631373854),(1417,436900847075950640),(1418,138003609215111),(1419,16980476092),(1420,31433842382079911780335624),(1421,16980361406),(1423,257520848090832956003411238920),(1424,1008921229187940551),(1426,1585335794821480477),(1450,140754468454511),(1456,16980385976),(1457,1843384),(1479,968375085693132953),(1480,272377942061635888737635606566),(1494,227054990180374),(1496,563003285842878486),(1501,2072760),(1503,1139528367697477686),(1512,175925551767583),(1516,120960574890117),(1520,122060220833927),(1526,120960574963845),(1529,126457259827241),(1547,1819512527802261548),(1550,1139538262496116808),(1555,1860034478551121945),(1567,3800421132487614603289),(1572,1914090322020597808),(1584,1153045213625311392),(1590,2072777),(1591,9298203956026310459525),(1593,391846156621307929),(1594,5829873772402676318229),(1597,31435871731111196889497625),(1608,138553900974165),(1609,138553498271829),(1616,1382790498151249048521751127997607798269591556),(1624,193520556802065),(1630,1261055727171215367),(1637,4058770142156972343376),(1638,128105319039030),(1640,140754468593854),(1654,1004414880512729160),(1659,140754267390158),(1671,116560581591124),(1673,31133418915280304214450201)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2610841 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xb3c27b83530111 0x7442488730212 0xc54061865900ee 0x1401a804b0a86) (w 0x6345b0401d8c0e 0x2a3c54f809280ef 0x21cc27b807d885a 0x196403b8019183a)) (q (w 0xcbc2a183150186 0x74303804b01ce 0x1fec4e94019806a 0x1f6c30b853112be) (w 0x23745df8383021a 0x150c18a80c30cb2 0xd430380150016 0x1f4306401d8032))) (q (q (w 0x30c32c81e309ee 0x540058543062a 0x6401a801d0c0e 0x150c49583148033) (w 0x663038019006a 0x150c18a88dd04cd 0x181c00c8035002a 0x7601188948033)) (q (w 0x6343f08c7310a1 0x332c2cd8951017a 0xdd41a98a5f0baa 0x170c2a587370dde) (w 0x38c47783250a2a 0x14230865311f2 0xd60c588fc8047 0x8e002802310f2)))) (q (q (q (w 0x1e8c025c1631775 0x225c45085050046 0x2d546654023800a 0x14542e1805b06d6) (w 0x38c4778169042e 0x167423086170ca6 0x7400c85050046 0x1b43ec405b802a)) (q (w 0x424192820d02e2 0x141402d884911f2 0x55c00a801d0032 0x1cf42578a5e80b7) (w 0x12b43ef871f0432 0xc9428a810918e6 0x23e40718a9f109e 0x55c1d7859d0ca6))) (q (q (w 0x8c282805b10ee 0x16e00a801d0032 0x2ac02181d70529 0x86417580af0332) (w 0x6ac03980a70356 0xbc01981288087 0x6ac4b081890942 0x19c24a87870086)) (q (w 0x1f940f6851500ae 0xcec63d865b1286 0x16741d788570212 0x74011887f08c2) (w 0x16c18a8019002a 0x10e12180dc805f 0x10c04b803302fd 0x15c03387870356))))) (q (q (q (q (w 0x196c4a187e50a2a 0x8c2ce83af0e52 0x118400c8015003a 0xbc02d831510fe) (w 0x24143008bec8067 0x3ec08187e5033e 0x74017818d0066 0x1c3a017c05b002a)) (q (w 0xd4c14b81a302ea 0x107429f80ad0356 0x199c33587e51472 0x1e1c3fe88bb1422) (w 0x1bbc45f89910ea6 0x15c02e806100ce 0x1cdc395872f0e62 0x27843b78039086e))) (q (q (w 0x167401784d105fe 0x228c18a887f075e 0x64011805b10de 0xe22017c015003a) (w 0xe6420084990bfa 0xce0c5822900f2 0xcc01cc50303f9 0xbe00c802f006a)) (q (w 0x1e6a019c50501c5 0xca01ac02f0096 0x118449940338a2a 0xd2019c0330087) (w 0x740118033018e 0x5401780810032 0x6a403a814c8067 0x31c021887e806b)))) (q (q (q (w 0x152401a87e50a36 0xbc04080330f52 0x5400e80190046 0x38c19280988047) (w 0x59c0ac402f91f2 0x1401788790067 0x22fc18d402f8a0a 0x2c4c06486e509ce)) (q (w 0xc9428a85c312f6 0x216447c80e311de 0xcc15280c310f6 0x167c282816d08ae) (w 0xc8201ac02f1a26 0x297c19285c30baa 0x194c47c88ef06d2 0xcc15280c51092))) (q (q (w 0x167c68980350212 0x7400c8505005e 0xbe09b8023002a 0x21fc019cbd902b1) (w 0xe400288a11a26 0x2284689887f0032 0xbc00a801d000a 0x1d34551402f8046)) (q (w 0x2a7c5d685c302de 0x30fc427865311de 0x1444b859f075e 0xce0198876806b) (w 0x5400e82a5006a 0x28ea01ac3150a0a 0xda42e18a5f0baa 0x225c1d7865311de)))))) (q (q (q (q (q (w 0xcc18a8505000a 0x424081884f0fbe 0xbc18a8505006a 0x8c00a801d0032) (w 0xce0d48a8c805f 0x29c201ac1270031 0x3dc33389a5182e 0x28c085800300c6)) (q (w 0x167c04582a5021e 0x1f92001c461075e 0x59442b87290066 0xce00288a1075e) (w 0x1e1c0d482830239 0xc42b807b08d2 0x30c0b6803301f6 0x1ea445180051142))) (q (q (w 0xc06c887e8007 0x8c0178081006a 0xe00a801d0032 0x8344b6806d0fb5) (w 0x2332011c8f9064a 0x33441a9896d058e 0x643298023022e 0x5400e80c31116)) (q (w 0x140b483088047 0xbc0fc8872805f 0x30c4458023177e 0x2efa011c015003a) (w 0x222c01181090082 0x7406180031106 0x16bc4a84023802a 0xbe09b82d9036a)))) (q (q (q (w 0x5bc37585d51891 0xc941a385c312f6 0x194c15288f911de 0xd1c2e68b168067) (w 0x2efc01981170126 0x167c00c8653005e 0x220c0118d1310e6 0xc44580050612)) (q (w 0x8e00a801d0186 0x5400e80c31a1d 0x30c445838302c6 0x2f2017c015003a) (w 0x1f6c329815d0426 0xe0c052802f0656 0xc44583090046 0x740618019000a))) (q (q (w 0x7fc0ee4003802a 0x6427f813101c6 0x2d2001c0030162 0x6e4096809d18c2) (w 0xe3038002802b 0x6600e84910415 0x1aaa011cbbf0381 0x443ec402f89be)) (q (w 0xce00181348023 0xc01ac03b1775 0x90a018c0030062 0xc09d89050466) (w 0x10e00181cc8073 0xc5401880ef0f51 0x228418f887f0b42 0x7d2025c043000a))))) (q (q (q (q (w 0x84c48e40138026 0x23d458c405b9542 0x1ac0f98b1f13de 0x17623085a3054a) (w 0x3282025c2310095 0x250c28b80e5007e 0x46407989ef0ede 0x168c0128461075e)) (q (w 0x15c075403f80d6 0x18663d894303da 0x1241c485fd0939 0x19e1cc85af00c7) (w 0x1f92036c00310fe 0x68438480bf0072 0x1ea4025801d00da 0x1445083150062))) (q (q (w 0x23201cc0030086 0x242447e406d802e 0x192c54f821880e7 0x1e2c10d85d509a2) (w 0xebc230833b1722 0x7cc2cf82a500e6 0x194c30b811f0f2a 0xc43d1822d0102)) (q (w 0x2374025801d000a 0x23ba018c0030072 0x334467680f50b96 0xc1c1a9886b1636) (w 0x424636865305b2 0x47c4244073845a 0x21e203ac00318da 0x1403a807318da)))) (q (q (q (w 0x1674230806080e7 0x30fc022801702e6 0x11600183af0212 0x244429803f0f69) (w 0x8b4329811f0492 0xe40188073008a 0xfe001804b003a 0x213c61f80170421)) (q (w 0x237401f8653023e 0x7401c803100e6 0x54201fc0030096 0x1f8428a8b1b06c6) (w 0x42411380d11016 0x194c08f846110a2 0xc4039803f112e 0x1400e803911ba))) (q (q (w 0x13a018c0030096 0x61421e40398006 0xbfc24f403f8006 0x125410a893d149e) (w 0x11600182d105a6 0x118c03482a30145 0x13e59080548097 0x168c11280690dc5)) (q (w 0x56c1344055854a 0x2c9422e8aad197a 0x4545f0818880c3 0x5ea014c0d30052) (w 0x3ec0c4830701b6 0xbfc08a81c517c2 0x10c241849b03ca 0xc0af831f0052))))))) (q (q (q (q (q (q (w 0x120c311856880e7 0xa43ca87a300e6 0x57c0028031011e 0xd6c1834029863e) (w 0x5f43ca87a30f16 0x3ec5f0818901a6 0xa406a82530392 0x2c0af831f0086)) (q (w 0x33c17f4029800a 0xc241849b01b6 0x1f64080830680e7 0x1cc2b4407590d6) (w 0x14311808f00ea 0x120c02e40738906 0x32c047856880bb 0x14311807300ba))) (q (q (w 0x225a02ec483026e 0x1ce5f9887904f2 0x1744248279109d 0x145f9848300e6) (w 0x291438c80de80bb 0x195c0c3860d0012 0x29e4225800515e6 0x6240be80030286)) (q (w 0x17406a81c917c2 0x188c18f804302be 0x188c03340098062 0x2ae202ec0030062) (w 0x21c58c80270766 0x1ac23080f313de 0xc4248805d10ea 0x14447859f054a)))) (q (q (q (w 0x8043df40678006 0x1bac57881930fba 0x1b4c35d86bf118e 0x19c446817710ea) (w 0x10c0f982a50b3e 0x223c42680910062 0x2600280290012 0x16bc024818f00a1)) (q (w 0x1aca014c0030732 0x8ac010826500b2 0x231c4d988330306 0x23dc06486e50dd2) (w 0x4409c877d1456 0xa9430981490166 0x2fcc0f9879b0076 0x27ba008c003000a))) (q (q (w 0x7cc01d833b0ed6 0x86001804b075e 0x1c3c060806f009d 0x6ac29f80050136) (w 0x15c01f8189015a 0x1da44fb89ef0072 0x79413b80210036 0xebc2a181f302da)) (q (w 0x4455f80fb0096 0x10c02e80310122 0x15c4f740218012 0xebc0f9803b029e) (w 0xa643c440398006 0x3ec0108039007f 0xc402e8011157e 0x4602180090122))))) (q (q (q (q (w 0x86001838715d9 0x2bea000c0030001 0x543c5879706b6 0x140148bf30402) (w 0xe60988657054a 0x2cc3b4803d0f15 0xe43c4833700aa 0x8400086570262)) (q (w 0x7cc00880810052 0x10c00484a30062 0x534089802a8023 0x21c3e181a9008a) (w 0x1c19d84610fc2 0x21e401d82a516c6 0xc400881070f46 0xc0218009000a))) (q (q (w 0x151c19a8084800f 0x1b94395874d12f6 0x16dc15281f3184e 0x42422b830706b2) (w 0xbc0b080c88023 0x584555402b8a8a 0x440158407142e 0xc1c1ac80118b6e)) (q (w 0x2fcc43d82a508ae 0xc45d880f900ba 0x30fc08480050122 0xe60048043000e) (w 0x1b9201ec20100e9 0xf43dd8193136a 0xc401c805d10ee 0x240038c3f0212)))) (q (q (q (w 0xaa01cc04303e6 0x2c6458f862503de 0x1f8c23086750bb2 0x1745f9887900d6) (w 0x2400381090122 0xe402182a5013e 0x1f82015c031000a 0x72c2df87c30402)) (q (w 0x225c014887900d6 0x2400381090056 0x1401c8043054a 0x69c08c40078062) (w 0x53c0a680570352 0x27540c280448057 0xac07d87290fa6 0xc423080870f6a))) (q (q (w 0x17c4c6800510a2 0x1c00482a50f2a 0x202015c0030086 0x128c4c6802b16c6) (w 0xae00180070012 0x2124666839900c5 0xc00380310c46 0x250c3e3802e8073)) (q (w 0x1184012899b004e 0xa9403583af01e6 0x24401880390b3e 0x214442980430012) (w 0x96003802b000a 0x1a9c56b82010fa5 0x12841c584350e0e 0x1ba40c987b509f2)))))) (q (q (q (q (q (w 0x213c0148849032e 0xac152859f004a 0x1244021800710a2 0x2404880050062) (w 0x4ec0098874800f 0x622004c003017e 0x186c24380258386 0x8cc123823d0836)) (q (w 0xc17380bf0276 0x2fc09d80128053 0xa643df40138006 0x2401880290026) (w 0x4ec11980411446 0x260018007017e 0xae16681d10199 0x1bb452b890f00c1))) (q (q (w 0x2a443dd897b0dd2 0x188c3cd885910f6 0x24140928024805f 0xc05f813b06d2) (w 0x34404387aa804b 0xfc01282a508c2 0x4ec1198029005e 0x2fc51180090082)) (q (w 0xc01880070066 0x2fc01582468013 0x20443b806b0006 0x2fcc00482a50562) (w 0x10400980051446 0x1c05f813b0466 0x181402340078006 0x262c5dd80468013)))) (q (q (q (w 0x1e72009c003000e 0x1dfa012c007036e 0xd6c44080830242 0xbec0f9859d0676) (w 0x22d405140298006 0x6a45c7800b157e 0x21c3de80290fb6 0x21cc2308025054a)) (q (w 0xbec4c5879d1446 0x4e0018013000e 0x96001806d008d 0x194c10784d10435) (w 0x31b43cd84610053 0x945f982a5006a 0x11c061800b18da 0x18140018013000a))) (q (q (w 0x1fc63740138026 0x247c0c48185073a 0x9600185af01b6 0x14f40998b1519ed) (w 0x4c4c68bba8057 0x1c42580090006 0x2bf2004c0030026 0x1cec3de85d5006e)) (q (w 0x17f42e184b5053a 0x6141ce82a10af6 0x247c0be888b0312 0xcac3ed8b0f0ca6) (w 0x1c17d81f30b3e 0x5c15283f50b5e 0x10ea009c0031446 0x2c7c36185210eb2))))) (q (q (q (q (w 0x119c1528065054e 0x228c3f280250f0e 0x167c0f983f50ca6 0x288c00b84a30656) (w 0xc00984d909a6 0xbc32987c8805f 0xbe00983f509ba 0xc665886bd054d)) (q (w 0x3a42fe8abd0df5 0x940c487c90542 0x2b543c3891f02fa 0xbc01886530fca) (w 0x7cc00983f50b5e 0x288c00b832b0b3e 0x5e00986050006 0x4c00b86531921))) (q (q (w 0x6ea009c00507ea 0x334400d40178006 0x4200dc65301c2 0x3b400d888b1762) (w 0x15c03287db0efe 0xd4c1ac835b06aa 0x31ec1838b190752 0x221c440810908ae)) (q (w 0xa9400985af000e 0x72008c59f03e6 0x76302801b8186 0x2400980170022) (w 0x7444240118122 0x24400380130022 0x2ae2008c009000a 0x2c644458105010e)))) (q (q (q (w 0x3cc03580bb004e 0x145f9887308c2 0x4e00181f3054a 0x194c0f0853d00b5) (w 0x4c00d887f00ea 0x4400380430122 0x80a00bc0030012 0x1ac55787070e6e)) (q (w 0x7a013c2a502aa 0x6c00b887f0a7a 0x4c01380750c0a 0x150c048804317e6) (w 0x1c0048011000a 0x181403688a08013 0xc0028007110a 0x2fcc15280288027))) (q (q (w 0x1814450801b0026 0x24442887908c2 0x2600280070022 0x242d788fd10ad) (w 0x1c004884b0c0a 0x215c014801a8023 0x167423080071096 0x1442880111092)) (q (w 0x18140048043054a 0x2600380091096 0x602008c0030275 0xc0f440138006) (w 0x6e00181ea802f 0x36a013c0030465 0xc0a340298006 0xc60018150805f)))))))) (q (q (q (q (q (w 0xb32019c0030541 0xc00740358006 0xde00180be801f 0x2202001c0030075) (w 0x16f201cc60500a6 0x1194051403b81fa 0xc345e8403d80d2 0x2f4452c802c807f)) (q (w 0xfa020c06b005b 0x18142f9404583e6 0x2400388830006 0x1402288968007) (w 0x2400187a10086 0x17f455e83ee808b 0x62401280330f06 0xfd42d7891f0ca6))) (q (q (w 0x1444b859f03e6 0xa9400187a10a7a 0x1143ef80290086 0x246404a40258012) (w 0xeb41c686830d16 0x2dc53386610172 0x1e0c5698465130a 0x1e8403582a50b3e)) (q (w 0x27f40188c928053 0x3ec08280290356 0x27d4348816d0122 0xec02287df0a7a) (w 0x167c36986c10d4a 0xa94002889703e6 0x220c012887700d6 0x2400187a1000e)))) (q (q (q (w 0x1b4c35d89b50086 0x167c0f9802510ee 0xc3d08005112e 0xe0218009054a) (w 0x220c001801f1925 0x1143ef853d000e 0x5e437240038012 0x7e1528379060e)) (q (w 0x140ef83530f46 0x5dc473859b0a56 0xc00080430cae 0x14440c88188804b) (w 0xac0be8219009a 0xb43f04029805e 0x27a412081ad003e 0x195c0028015016a))) (q (q (w 0x5629580f10262 0x1f6c0f9810107e5 0x21e2015c87305f6 0xd4c2958005003e) (w 0x5dc473859b001a 0x31d200fc0430006 0x4dc152858d0b16 0x404465402d80d6)) (q (w 0x7cc50f87e10282 0xac00f806b005a 0x541528137000a 0x239c2cd800d06a6) (w 0x10c001802502ee 0x1c00a8029000e 0x195c01280050086 0x166c29580f10262))))) (q (q (q (q (w 0x5dc473800d06a6 0x15c09140038006 0x2b417c80c106a6 0x14c40f980b50136) (w 0x2a5c67b400d8366 0x144420285cf0856 0x123c2b08013001a 0xf43b481b3013a)) (q (w 0x3ec4fb8531054a 0xe0c0108207157e 0x4c400083f50f46 0x1c040800b0cae) (w 0xc00280430012 0x2400381d8801b 0x30fc3ec40138006 0x560f9803f0fba))) (q (q (w 0x5443c80410fc1 0xbc01c8314802b 0x3432b83f5002a 0x1c02180050006) (w 0xc540a580090026 0x240038015005e 0x195c1fa800d0006 0xe00280430026)) (q (w 0xc42780010f29 0x5dc42740018012 0x235a006c0090006 0x3ec05a8a7d089e) (w 0x4dc0a0813f12e2 0xa941a98a310a56 0x14ac32b80f103be 0x1c4258009109e)))) (q (q (q (w 0xc006884900d6 0x62be80010086 0xc000800510a1 0x600180070046) (w 0x44013812f0069 0xe00080370002 0x1c005807103c5 0x5a002c0030002)) (q (w 0x2842bc832503a2 0x40c511887300d6 0x1c44288810b3e 0xdc0028003001e) (w 0x7402182a50002 0xdc00d40058006 0x6444040098002 0x622001c003000e))) (q (w 0x240958125004e 0x4400380050fb6 0xc0388001006e 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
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
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  intro h16 h28 h32 h44 h56 h58 h64 h74 h108 h114 h123 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2610841 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3997,(R u1 Z3 1),(R u1 Z3 1)⟩,Z962,(R Z1870 u108 108),(R u121 Z2944 121)⟩,⟨⟨Z181,Z4114,Z181,Z181⟩,(R u21 Z1142 21),(R Z2063 u120 120),Z3372⟩,⟨Z518,(R u124 Z1429 124),Z2372,Z3654⟩,⟨(R Z720 u74 74),(R u37 (R u1 Z1672 1) 37),(R (R Z2615 u49 49) u59 59),Z3908⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4023,(R u1 Z38 1),(R u1 Z38 1)⟩,Z999,Z1931,(R u121 Z3150 121)⟩,⟨⟨Z293,Z4152,Z293,Z293⟩,(R u56 (R u32 Z1197 32) 56),(R (R (R Z2169 u74 74) u108 108) u122 122),Z3434⟩,⟨Z547,(R u85 Z1493 85),(R Z2408 u63 63),Z3722⟩,⟨Z773,Z1756,Z2657,Z3931⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4045,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1040,(R u101 Z1985 101),(R u127 Z3246 127)⟩,⟨Z401,Z1288,(R u101 Z2304 101),Z3514⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z1543,Z2430,Z3792⟩,⟨(R Z827 u96 96),Z1799,(R u101 (R u85 Z2746 85) 101),Z3952⟩⟩,⟨⟨⟨Z156,Z4083,Z156,Z156⟩,(R u21 Z1077 21),(R u56 Z2028 56),Z3321⟩,⟨Z463,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2344,Z3579⟩,⟨Z660,(R u127 Z1592 127),Z2485,Z3868⟩,⟨(R u114 Z924 114),Z1841,Z2851,Z3974⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4003,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z971,(R u101 Z1891 101),(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨Z185,Z4119,Z185,Z185⟩,(R u85 Z1159 85),(R u121 Z2102 121),Z3384⟩,⟨Z522,(R u124 Z1436 124),Z2376,Z3663⟩,⟨Z743,(R u101 (R u65 Z1704 65) 101),Z2626,Z3918⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4028,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1013 u28 28),(R u101 Z1935 101),Z3187⟩,⟨Z333,(R u56 (R u32 Z1202 32) 56),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3458⟩,⟨Z554,(R u32 Z1503 32),Z2413,Z3756⟩,⟨Z804,Z1765,(R u114 Z2677 114),Z3938⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4053,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1995 101),(R u127 (R Z3258 u123 123) 127)⟩,⟨Z405,(R (R Z1309 u25 25) u28 28),(R u101 Z2317 101),Z3521⟩,⟨(R Z612 u74 74),(R Z1547 u96 96),(R (R Z2459 u16 16) u64 64),Z3824⟩,⟨(R u85 (R u65 Z862 65) 85),Z1809,(R Z2778 u50 50),Z3959⟩⟩,⟨⟨⟨Z160,Z4089,Z160,Z160⟩,(R u85 Z1103 85),Z2033,Z3326⟩,⟨Z472,Z1370,Z2356,Z3616⟩,⟨(R Z669 u69 69),(R u127 Z1598 127),(R u114 Z2568 114),Z3895⟩,⟨(R u114 Z929 114),Z1845,(R u56 Z2878 56),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4008,(R u65 Z23 65),(R u65 Z23 65)⟩,Z983,(R u101 Z1898 101),(R u124 (R (R (R Z3101 u108 108) u122 122) u123 123) 124)⟩,⟨⟨Z247,Z4127,Z247,Z247⟩,(R u85 Z1170 85),Z2117,Z3397⟩,⟨Z538,(R u21 Z1461 21),Z2380,Z3670⟩,⟨Z753,(R Z1737 u50 50),(R Z2641 u123 123),Z3922⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4036,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1019,(R u101 Z1939 101),(R Z3205 u122 122)⟩,⟨Z344,(R (R Z1232 u96 96) u120 120),Z2211,Z3491⟩,⟨Z559,(R u32 Z1513 32),(R u127 Z2418 127),Z3761⟩,⟨Z810,Z1774,(R u124 (R u114 Z2688 114) 124),Z3943⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4058,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1064 85),(R u101 Z2000 101),(R u127 (R Z3263 u123 123) 127)⟩,⟨(R u65 Z443 65),(R (R Z1337 u74 74) u122 122),Z2329,Z3563⟩,⟨(R Z616 u108 108),(R Z1552 u96 96),Z2470,Z3828⟩,⟨Z883,Z1814,Z2799,Z3964⟩⟩,⟨⟨⟨Z172,Z4100,Z172,Z172⟩,(R u85 Z1108 85),Z2048,Z3333⟩,⟨Z476,(R Z1389 u123 123),Z2362,Z3620⟩,⟨(R Z695 u16 16),(R u32 (R (R Z1627 u16 16) u28 28) 32),(R u114 Z2583 114),Z3899⟩,⟨Z944,Z1851,(R (R u56 Z2883 56) u64 64),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4018,(R u65 Z31 65),(R u65 Z31 65)⟩,Z988,(R u37 Z1907 37),(R u121 Z3137 121)⟩,⟨⟨Z285,Z4136,Z285,Z285⟩,(R u32 Z1187 32),(R (R Z2164 u108 108) u122 122),Z3417⟩,⟨Z543,(R u85 Z1484 85),Z2387,Z3716⟩,⟨Z757,(R u114 Z1752 114),(R Z2646 u123 123),Z3927⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4040,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1036,(R u37 Z1959 37),(R Z3210 u122 122)⟩,⟨(R Z379 u16 16),(R u121 Z1274 121),(R (R Z2221 u108 108) u123 123),Z3505⟩,⟨Z567,Z1519,(R u127 Z2425 127),Z3784⟩,⟨Z818,Z1788,(R u37 (R u21 Z2716 21) 37),Z3948⟩⟩,⟨⟨⟨Z147,Z4079,Z147,Z147⟩,(R u85 Z1069 85),Z2022,(R u124 Z3302 124)⟩,⟨(R u65 Z450 65),Z1341,Z2340,Z3572⟩,⟨Z647,(R u32 Z1558 32),Z2481,Z3832⟩,⟨(R Z908 u50 50),Z1825,(R u56 Z2813 56),Z3969⟩⟩,⟨⟨⟨Z177,Z4107,Z177,Z177⟩,Z1129,(R Z2058 u120 120),Z3341⟩,⟨Z484,(R Z1393 u123 123),Z2368,Z3649⟩,⟨Z712,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R (R u114 Z2592 114) u122 122),Z3904⟩,⟨Z954,(R Z1866 u108 108),(R u121 Z2940 121),Z3993⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3998,(R u1 Z6 1),(R u1 Z6 1)⟩,Z967,(R u37 (R Z1888 u5 5) 37),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z182,Z4115,Z182,Z182⟩,(R u21 Z1143 21),(R u121 Z2093 121),Z3375⟩,⟨Z519,(R u124 Z1430 124),Z2373,Z3656⟩,⟨(R Z722 u74 74),(R u101 (R u65 Z1692 65) 101),(R (R Z2616 u49 49) u59 59),Z3909⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4024,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1005,(R u101 Z1932 101),Z3158⟩,⟨⟨(R Z298 u69 69),Z4158,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u32 Z1199 32),Z2170,Z3436⟩,⟨Z548,Z1496,Z2409,Z3724⟩,⟨Z774,(R u114 Z1757 114),(R u56 Z2666 56),Z3933⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4048,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1041,(R u101 Z1986 101),(R u127 Z3247 127)⟩,⟨Z402,Z1305,(R u101 Z2307 101),Z3515⟩,⟨Z596,Z1544,Z2435,Z3816⟩,⟨Z830,Z1800,Z2753,Z3954⟩⟩,⟨⟨⟨Z157,Z4084,Z157,Z157⟩,(R u21 Z1081 21),Z2029,Z3322⟩,⟨Z465,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2345,Z3610⟩,⟨(R Z665 u69 69),(R u127 Z1595 127),(R Z2486 u108 108),Z3874⟩,⟨(R u114 Z925 114),(R Z1842 u44 44),(R u127 Z2852 127),Z3976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4004,(R u65 Z19 65),(R u65 Z19 65)⟩,Z972,(R u101 Z1894 101),(R u124 Z3096 124)⟩,⟨⟨Z187,Z4122,Z187,Z187⟩,(R u85 Z1166 85),(R u121 Z2106 121),Z3385⟩,⟨Z528,(R u124 Z1440 124),Z2377,Z3665⟩,⟨(R Z747 u16 16),Z1712,Z2630,Z3919⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4029,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1014 u28 28),(R u101 Z1936 101),Z3193⟩,⟨Z334,Z1214,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3465⟩,⟨Z555,(R u32 Z1504 32),(R u127 Z2414 127),Z3758⟩,⟨Z805,Z1770,(R u124 Z2681 124),Z3940⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4054,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1060 85),(R u101 Z1996 101),(R u127 (R Z3259 u123 123) 127)⟩,⟨(R u1 Z408 1),Z1316,(R u101 Z2320 101),Z3522⟩,⟨(R (R Z613 u74 74) u108 108),(R Z1548 u96 96),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3825⟩,⟨(R u85 (R u65 Z868 65) 85),Z1810,(R u114 Z2796 114),Z3961⟩⟩,⟨⟨⟨Z161,Z4090,Z161,Z161⟩,(R u85 Z1104 85),Z2042,Z3327⟩,⟨Z473,Z1372,Z2358,Z3617⟩,⟨(R Z670 u69 69),(R u127 Z1599 127),(R u114 Z2570 114),Z3896⟩,⟨Z930,Z1847,(R (R u56 Z2880 56) u64 64),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4013,(R u65 Z25 65),(R u65 Z25 65)⟩,Z984,(R u101 (R Z1904 u69 69) 101),(R u124 (R (R (R Z3102 u108 108) u122 122) u123 123) 124)⟩,⟨⟨(R Z268 u5 5),Z4128,(R Z268 u5 5),(R Z268 u5 5)⟩,(R u85 Z1171 85),Z2135,Z3399⟩,⟨Z539,(R u85 Z1475 85),Z2381,Z3675⟩,⟨Z754,Z1749,(R Z2642 u123 123),Z3923⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4037,(R Z87 u74 74),(R Z87 u74 74)⟩,Z1020,(R u101 Z1940 101),(R Z3206 u122 122)⟩,⟨(R Z352 u69 69),(R u121 Z1265 121),(R (R Z2217 u108 108) u123 123),Z3495⟩,⟨Z560,(R u32 Z1514 32),(R u127 Z2420 127),Z3762⟩,⟨Z812,Z1775,(R u114 Z2689 114),Z3944⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4059,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1065 85),Z2011,(R u127 (R u124 Z3291 124) 127)⟩,⟨(R u65 Z446 65),(R (R Z1338 u74 74) u122 122),Z2330,Z3564⟩,⟨(R (R Z617 u74 74) u108 108),Z1553,Z2475,Z3829⟩,⟨Z894,Z1817,(R Z2803 u120 120),Z3965⟩⟩,⟨⟨⟨Z173,Z4103,Z173,Z173⟩,(R u85 Z1109 85),Z2050,Z3335⟩,⟨Z478,(R Z1390 u123 123),Z2365,Z3632⟩,⟨Z700,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R (R u114 Z2588 114) u122 122),Z3900⟩,⟨Z945,Z1854,(R (R u56 Z2884 56) u64 64),Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4020,(R u65 Z32 65),(R u65 Z32 65)⟩,Z989,(R u37 Z1910 37),(R u121 Z3138 121)⟩,⟨⟨Z287,Z4139,Z287,Z287⟩,(R u32 Z1190 32),(R (R (R Z2166 u74 74) u108 108) u122 122),Z3427⟩,⟨Z544,(R u85 Z1487 85),Z2389,Z3718⟩,⟨Z762,Z1753,Z2647,Z3928⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4041,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1037,(R u37 Z1960 37),(R u127 Z3239 127)⟩,⟨Z386,(R u121 Z1277 121),(R Z2222 u123 123),Z3508⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z1532,Z2426,Z3787⟩,⟨Z821,Z1791,(R u101 (R u85 Z2736 85) 101),Z3949⟩⟩,⟨⟨⟨Z149,Z4080,Z149,Z149⟩,(R u85 Z1073 85),(R u56 Z2023 56),Z3317⟩,⟨(R Z455 u74 74),Z1358,Z2341,Z3575⟩,⟨Z648,(R u32 Z1559 32),(R Z2482 u108 108),Z3854⟩,⟨Z921,Z1834,(R Z2832 u63 63),Z3970⟩⟩,⟨⟨⟨Z178,Z4108,Z178,Z178⟩,(R u21 Z1131 21),(R Z2060 u120 120),Z3351⟩,⟨Z512,Z1422,Z2369,Z3651⟩,⟨Z713,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R (R u114 Z2593 114) u122 122),Z3905⟩,⟨Z956,Z1867,(R u121 Z2941 121),Z3994⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3999,(R u1 Z9 1),(R u1 Z9 1)⟩,Z969,(R u101 Z1889 101),(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨Z183,Z4117,Z183,Z183⟩,(R u85 Z1156 85),(R u121 Z2096 121),Z3376⟩,⟨Z520,Z1434,Z2374,Z3658⟩,⟨(R Z723 u74 74),(R u101 (R u65 Z1698 65) 101),(R (R Z2618 u49 49) u59 59),Z3913⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4025,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1010 u28 28),(R u101 Z1933 101),Z3178⟩,⟨⟨(R Z326 u5 5),Z4159,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u56 (R u32 Z1200 32) 56),Z2188,Z3437⟩,⟨Z550,Z1500,(R u127 Z2411 127),Z3746⟩,⟨Z775,(R u114 Z1758 114),(R u124 (R u114 Z2675 114) 124),Z3934⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4051,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1044 21),(R u101 Z1987 101),(R u127 Z3252 127)⟩,⟨Z403,(R u58 Z1306 58),(R u101 Z2310 101),Z3517⟩,⟨Z597,Z1545,Z2437,Z3820⟩,⟨(R u21 (R u1 Z836 1) 21),Z1801,(R u56 Z2767 56),Z3955⟩⟩,⟨⟨⟨Z158,Z4085,Z158,Z158⟩,(R u21 Z1083 21),(R u56 Z2030 56),Z3323⟩,⟨Z470,(R (R Z1366 u28 28) u59 59),Z2348,Z3614⟩,⟨(R Z666 u69 69),Z1596,(R Z2487 u108 108),Z3875⟩,⟨(R u114 Z927 114),(R Z1843 u44 44),(R Z2855 u120 120),Z3979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4006,(R u65 Z21 65),(R u65 Z21 65)⟩,Z980,(R u101 Z1895 101),(R u124 (R (R (R Z3099 u108 108) u122 122) u123 123) 124)⟩,⟨⟨Z190,Z4124,Z190,Z190⟩,(R u85 Z1167 85),(R u121 Z2109 121),Z3388⟩,⟨Z531,(R Z1441 u96 96),Z2378,Z3666⟩,⟨(R Z749 u16 16),Z1723,Z2636,Z3920⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4032,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1015 u28 28),(R u101 Z1937 101),Z3198⟩,⟨Z335,Z1220,(R (R Z2195 u44 44) u59 59),Z3467⟩,⟨Z556,(R u32 Z1511 32),(R u127 Z2416 127),Z3759⟩,⟨Z807,Z1771,(R u124 Z2682 124),Z3941⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4055,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1061 85),(R u101 Z1997 101),(R u127 (R Z3260 u123 123) 127)⟩,⟨(R u1 Z411 1),Z1325,(R u101 Z2322 101),Z3524⟩,⟨(R (R Z614 u74 74) u108 108),(R Z1549 u96 96),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3826⟩,⟨(R u85 (R u65 Z873 65) 85),Z1811,(R u114 Z2797 114),Z3962⟩⟩,⟨⟨⟨Z162,Z4092,Z162,Z162⟩,(R u85 Z1106 85),Z2044,Z3328⟩,⟨Z474,Z1373,Z2359,Z3618⟩,⟨Z671,(R Z1600 u96 96),(R u114 Z2579 114),Z3897⟩,⟨Z936,Z1848,(R (R u56 Z2881 56) u64 64),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4014,(R u65 Z26 65),(R u65 Z26 65)⟩,Z985,Z1905,(R u124 (R (R Z3104 u108 108) u122 122) 124)⟩,⟨⟨(R Z272 u5 5),Z4131,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1180,(R (R Z2139 u41 41) u44 44),Z3412⟩,⟨Z541,(R u85 Z1481 85),Z2382,Z3691⟩,⟨Z755,(R u114 Z1750 114),(R Z2644 u123 123),Z3924⟩⟩,⟨⟨⟨Z88,Z4038,Z88,Z88⟩,Z1023,(R u101 Z1941 101),(R Z3207 u122 122)⟩,⟨Z372,(R u121 Z1268 121),(R (R Z2219 u108 108) u123 123),Z3500⟩,⟨Z564,(R u32 Z1515 32),Z2421,Z3763⟩,⟨Z814,Z1782,(R u124 Z2693 124),Z3945⟩⟩,⟨⟨⟨Z139,Z4060,Z139,Z139⟩,(R u85 Z1066 85),Z2016,(R u127 Z3293 127)⟩,⟨(R u65 Z447 65),(R (R Z1339 u74 74) u122 122),Z2332,Z3568⟩,⟨Z618,(R u32 Z1554 32),Z2476,Z3830⟩,⟨Z897,Z1818,Z2806,Z3967⟩⟩,⟨⟨⟨Z175,Z4104,Z175,Z175⟩,(R u85 Z1111 85),Z2052,Z3337⟩,⟨Z480,(R Z1391 u123 123),Z2366,Z3641⟩,⟨Z706,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R (R u114 Z2589 114) u122 122),Z3901⟩,⟨Z946,Z1856,(R (R u56 Z2885 56) u64 64),Z3991⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4021,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z992,(R u37 Z1911 37),(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨Z288,Z4148,Z288,Z288⟩,(R u56 (R u32 Z1191 32) 56),(R (R (R Z2167 u74 74) u108 108) u122 122),Z3432⟩,⟨Z545,(R u85 Z1488 85),Z2391,Z3719⟩,⟨Z771,(R u114 Z1754 114),(R u56 Z2653 56),Z3929⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4043,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1038,(R u37 Z1969 37),(R u127 Z3240 127)⟩,⟨Z397,(R u121 Z1280 121),Z2276,Z3510⟩,⟨(R (R Z589 u28 28) u44 44),Z1533,(R u127 Z2427 127),Z3789⟩,⟨(R Z824 u96 96),Z1796,(R u101 (R u85 Z2742 85) 101),Z3950⟩⟩,⟨⟨⟨Z150,Z4081,Z150,Z150⟩,(R u85 (R Z1075 u69 69) 85),(R u56 Z2025 56),Z3318⟩,⟨Z460,(R (R Z1362 u25 25) u28 28),Z2342,Z3577⟩,⟨Z651,(R Z1579 u63 63),(R Z2483 u108 108),Z3861⟩,⟨(R u114 Z922 114),(R Z1839 u44 44),(R u127 Z2849 127),Z3971⟩⟩,⟨⟨⟨Z179,Z4109,Z179,Z179⟩,(R u21 Z1140 21),(R Z2061 u120 120),Z3352⟩,⟨Z515,Z1423,Z2370,Z3652⟩,⟨(R Z718 u74 74),Z1659,Z2594,Z3906⟩,⟨Z957,(R Z1868 u108 108),(R u121 Z2942 121),Z3995⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4000,(R u1 Z15 1),(R u1 Z15 1)⟩,Z970,(R u101 Z1890 101),(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨Z184,Z4118,Z184,Z184⟩,(R u85 Z1158 85),(R u121 Z2100 121),Z3378⟩,⟨Z521,(R u124 Z1435 124),Z2375,Z3660⟩,⟨Z724,(R u101 (R u65 Z1703 65) 101),(R Z2619 u59 59),Z3916⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4027,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1011 u28 28),(R u101 Z1934 101),(R (R Z3182 u61 61) u64 64)⟩,⟨Z331,(R u56 Z1201 56),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3439⟩,⟨Z551,(R u32 Z1501 32),Z2412,Z3752⟩,⟨Z776,Z1760,(R u114 Z2676 114),Z3935⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4052,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1045 21),(R u101 Z1988 101),(R u127 Z3257 127)⟩,⟨Z404,(R u58 Z1307 58),(R u101 Z2311 101),Z3519⟩,⟨Z599,Z1546,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3823⟩,⟨(R u21 (R u1 Z842 1) 21),Z1808,(R u56 Z2768 56),Z3956⟩⟩,⟨⟨⟨Z159,Z4086,Z159,Z159⟩,(R u21 Z1085 21),(R u56 Z2031 56),Z3325⟩,⟨Z471,Z1369,Z2354,Z3615⟩,⟨(R Z668 u69 69),(R u127 Z1597 127),(R u121 (R u114 Z2516 114) 121),Z3881⟩,⟨(R u114 Z928 114),(R Z1844 u44 44),(R u56 Z2875 56),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4007,(R u65 Z22 65),(R u65 Z22 65)⟩,Z982,(R u101 Z1896 101),(R u124 (R (R Z3100 u122 122) u123 123) 124)⟩,⟨⟨Z191,Z4126,Z191,Z191⟩,(R u85 Z1168 85),Z2112,Z3395⟩,⟨Z532,(R u21 Z1449 21),Z2379,Z3668⟩,⟨Z751,Z1727,Z2639,Z3921⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4034,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1017,(R u101 Z1938 101),Z3199⟩,⟨Z343,(R (R Z1230 u96 96) u120 120),(R (R Z2196 u41 41) u59 59),Z3488⟩,⟨Z558,(R u32 Z1512 32),Z2417,Z3760⟩,⟨Z808,Z1773,(R u124 (R u114 Z2687 114) 124),Z3942⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4056,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1062 85),(R u101 Z1998 101),(R u127 (R Z3262 u123 123) 127)⟩,⟨(R u1 Z417 1),(R Z1336 u122 122),Z2325,Z3525⟩,⟨(R (R Z615 u74 74) u108 108),(R Z1550 u96 96),Z2463,Z3827⟩,⟨(R u85 (R u65 Z875 65) 85),Z1813,(R u114 Z2798 114),Z3963⟩⟩,⟨⟨⟨Z164,Z4099,Z164,Z164⟩,(R u85 Z1107 85),Z2046,Z3331⟩,⟨Z475,Z1375,Z2361,Z3619⟩,⟨(R Z694 u16 16),(R u32 Z1608 32),(R u114 Z2580 114),Z3898⟩,⟨Z941,Z1850,(R u56 Z2882 56),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4017,(R u65 Z27 65),(R u65 Z27 65)⟩,Z986,(R u37 Z1906 37),(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨Z284,Z4134,Z284,Z284⟩,Z1182,Z2148,Z3415⟩,⟨Z542,(R u85 Z1482 85),Z2383,Z3708⟩,⟨Z756,Z1751,(R Z2645 u123 123),Z3926⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4039,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1029,Z1958,(R Z3209 u122 122)⟩,⟨(R Z378 u16 16),(R u121 Z1271 121),(R (R Z2220 u108 108) u123 123),Z3501⟩,⟨Z565,(R u32 Z1516 32),(R u127 Z2424 127),Z3764⟩,⟨Z816,Z1785,(R u37 (R u21 Z2710 21) 37),Z3947⟩⟩,⟨⟨⟨Z141,Z4063,Z141,Z141⟩,(R u85 Z1068 85),(R u56 Z2019 56),(R u127 (R u124 Z3296 124) 127)⟩,⟨(R u65 Z449 65),(R (R Z1340 u74 74) u122 122),Z2333,Z3570⟩,⟨Z645,(R u32 Z1556 32),Z2477,Z3831⟩,⟨(R Z906 u50 50),Z1819,(R u56 Z2812 56),Z3968⟩⟩,⟨⟨⟨Z176,Z4105,Z176,Z176⟩,(R u85 Z1112 85),Z2055,Z3339⟩,⟨Z481,(R Z1392 u123 123),Z2367,Z3645⟩,⟨Z707,(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R u114 Z2591 114) u122 122),Z3902⟩,⟨Z953,(R Z1865 u108 108),(R u121 Z2939 121),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4022,(R u1 Z37 1),(R u1 Z37 1)⟩,Z995,(R u37 Z1915 37),(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨Z290,Z4149,Z290,Z290⟩,(R u32 Z1193 32),(R (R Z2168 u74 74) u122 122),Z3433⟩,⟨Z546,(R u85 Z1490 85),Z2395,Z3721⟩,⟨Z772,(R u114 Z1755 114),(R u56 Z2654 56),Z3930⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4044,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1039,(R u37 Z1972 37),(R u127 Z3245 127)⟩,⟨Z400,Z1282,(R u37 Z2278 37),Z3512⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z1536,(R u127 Z2428 127),Z3791⟩,⟨(R Z826 u96 96),Z1797,(R u101 (R u85 Z2745 85) 101),Z3951⟩⟩,⟨⟨⟨Z155,Z4082,Z155,Z155⟩,Z1076,Z2026,Z3319⟩,⟨Z462,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2343,Z3578⟩,⟨Z657,Z1591,(R Z2484 u108 108),Z3866⟩,⟨Z923,(R Z1840 u44 44),(R u127 Z2850 127),Z3972⟩⟩,⟨⟨⟨Z180,Z4112,Z180,Z180⟩,(R u21 Z1141 21),(R Z2062 u120 120),Z3353⟩,⟨Z516,(R u124 Z1424 124),Z2371,Z3653⟩,⟨(R Z719 u74 74),(R u37 (R u1 Z1666 1) 37),Z2613,Z3907⟩,⟨Z959,(R Z1869 u108 108),(R u121 Z2943 121),Z3996⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
