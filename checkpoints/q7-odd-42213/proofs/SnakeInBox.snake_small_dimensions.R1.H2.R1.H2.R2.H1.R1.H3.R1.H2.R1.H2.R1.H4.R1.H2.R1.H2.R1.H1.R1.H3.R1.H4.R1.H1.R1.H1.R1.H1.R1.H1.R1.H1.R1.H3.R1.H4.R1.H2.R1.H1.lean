import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s2753631 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3424553) (lf 548869) (lf 548869)) (node (lf 123705863938201) (lf 125357748158536) (lf 123705863938201) (lf 123705863938201)) (lf 1581121) (lf 123709890928797)) (node (node (lf 79791760605864921497911300) (lf 3490133) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 10920688686960707141640) (lf 127008023044231) (lf 1062975421309026468)) (node (node (lf 29139004497941) (lf 85771570872336) (lf 29139004497941) (lf 29139004497941)) (lf 35737416622097) (lf 7449862223) (lf 1941681)) (node (node (lf 119307280507017) (lf 1925283) (lf 119307280507017) (lf 119307280507017)) (lf 136901614280857) (lf 9002984002601856041108) (lf 14093884496544365527102))) (node (node (node (lf 2483101701) (lf 3473717) (lf 2483101701) (lf 2483101701)) (node (lf 1351717) (lf 14362173526) (lf 1351717) (lf 1351717)) (lf 811075) (lf 8523620447)) (node (node (lf 110512261243017) (lf 3539297) (lf 110512261243017) (lf 110512261243017)) (lf 828755251310133384) (lf 119310502125765) (lf 131407143297191)) (node (node (lf 117108525670547) (lf 98966247473176) (lf 117108525670547) (lf 117108525670547)) (lf 11879653521) (lf 53331750395921) (lf 2023651)) (node (node (lf 102265051635858) (lf 16644374568) (lf 102265051635858) (lf 102265051635858)) (lf 12819325083) (lf 9076798002144061571270) (lf 3187075))) (node (node (node (lf 1543577607) (lf 3506497) (lf 1543577607) (lf 1543577607)) (node (lf 99517413499013) (lf 15772467302) (lf 99517413499013) (lf 99517413499013)) (lf 125907840344261) (lf 1585320401457250336)) (node (node (lf 1187857) (lf 3228009) (lf 1187857) (lf 1187857)) (lf 3288703013) (lf 12175328519692063703106) (lf 876643)) (node (node (lf 1677910035) (lf 98966515908636) (lf 1677910035) (lf 1677910035)) (lf 1387141674136125476) (lf 15101206673) (lf 17114800375)) (node (node (lf 8117288054694580748428) (lf 109964048269376) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 4094074909) (lf 123709622493385) (lf 3178761))) (node (node (node (lf 1122313) (lf 3162443) (lf 1122313) (lf 1122313)) (lf 96218610196615) (lf 56630687899719) (lf 6913040483)) (node (node (lf 10134659219) (lf 3187075) (lf 10134659219) (lf 10134659219)) (lf 3288719375) (lf 14027432133) (lf 69826438291503)) (node (node (lf 83573018345606) (lf 12885426211) (lf 83573018345606) (lf 83573018345606)) (lf 9002857885867424645268) (lf 1744981) (lf 8255135803)) (node (node (lf 4362346521) (lf 15033172035) (lf 4362346521) (lf 4362346521)) (lf 4362592315) (lf 6376087579) (lf 3522841)))) (node (node (node (node (lf 1204357) (lf 3162411) (lf 1204357) (lf 1204357)) (node (lf 123705863905425) (lf 16644636744) (lf 123705863905425) (lf 123705863905425)) (lf 11806208975238779502624) (lf 1008927827197329564)) (node (node (lf 92919001325703) (lf 3424599) (lf 92919001325703) (lf 92919001325703)) (lf 10920940892388331913224) (lf 1646665) (lf 1892455)) (node (node (lf 46732801155093) (lf 9664225296) (lf 46732801155093) (lf 46732801155093)) (lf 35737416572945) (lf 14966972615) (lf 1007699)) (node (node (lf 6789122479188201341064) (lf 17046986878) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136901614182553) (lf 52232641372183) (lf 17114718431))) (node (node (node (lf 4630814725) (lf 3408183) (lf 4630814725) (lf 4630814725)) (node (lf 55528894308389) (lf 125359358771296) (lf 55528894308389) (lf 55528894308389)) (lf 1859779) (lf 69825364418639)) (node (node (lf 9887797121271134789636) (lf 3375461) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 876591) (lf 119310502125705) (lf 1108012517094375590)) (node (node (lf 117108525703317) (lf 109961363914776) (lf 117108525703317) (lf 117108525703317)) (lf 434227) (lf 123709085573321) (lf 2056403)) (node (node (lf 18143888236565) (lf 13087703092) (lf 18143888236565) (lf 18143888236565)) (lf 1548349) (lf 9076798002144061472918) (lf 3252619))) (node (node (node (lf 2617434119) (lf 3227973) (lf 2617434119) (lf 2617434119)) (node (lf 8412490009117514285188) (lf 2031851) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 125907571875973) (lf 193520556703776)) (node (node (lf 79724190736521) (lf 3342701) (lf 79724190736521) (lf 79724190736521)) (lf 7315234853) (lf 1925325) (lf 1925347)) (node (node (lf 5838675991) (lf 116558702215196) (lf 5838675991) (lf 5838675991)) (lf 103916265447603) (lf 5704933395) (lf 17114783959)) (node (node (lf 4228079639) (lf 125357211287616) (lf 4228079639) (lf 4228079639)) (lf 106115557187741) (lf 119311307448473) (lf 3326221))) (node (node (node (lf 40134925950983) (lf 3293515) (lf 40134925950983) (lf 40134925950983)) (lf 783718705347707014) (lf 56630687883271) (lf 1876069)) (node (node (lf 12013723795) (lf 3416479) (lf 12013723795) (lf 12013723795)) (lf 7449600047) (lf 15906480325) (lf 17114718439)) (node (node (lf 1253401) (lf 1597603) (lf 1253401) (lf 1253401)) (lf 4228177943) (lf 1531270608053633044) (lf 1144052309766652090)) (node (node (lf 6510092321) (lf 15435874371) (lf 6510092321) (lf 6510092321)) (lf 8523358271) (lf 16846135515) (lf 3359007)))) (node (node (node (node (lf 1335431) (lf 3326251) (lf 1335431) (lf 1335431)) (node (lf 303139) (lf 125358553464916) (lf 303139) (lf 303139)) (lf 12953559225) (lf 53332690034775)) (node (node (lf 92918464454789) (lf 3391835) (lf 92918464454789) (lf 92918464454789)) (lf 101716705222823) (lf 57729796874309) (lf 61029808136231)) (node (node (lf 46732801122309) (lf 123154966773776) (lf 46732801122309) (lf 46732801122309)) (lf 11879702697) (lf 14966972559) (lf 679987)) (node (node (lf 7969822190145161576584) (lf 13087604776) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 4228358203) (lf 1540282755446259734) (lf 17114800321))) (node (node (node (lf 13221568645) (lf 3522871) (lf 13221568645) (lf 13221568645)) (node (lf 88253503491431971867082756) (lf 16644833376) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 55531042054213) (lf 123710025195735)) (node (node (lf 112710479093893) (lf 3506533) (lf 112710479093893) (lf 112710479093893)) (lf 1532077) (lf 972891882211819716) (lf 57731273498665)) (node (node (lf 99516339626117) (lf 125354526933016) (lf 99516339626117) (lf 99516339626117)) (lf 417811) (lf 14027448465) (lf 1728691)) (node (node (lf 10478020867438799962124) (lf 123157382692916) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 4094124085) (lf 136903762043093) (lf 3350935))) (node (node (node (lf 11208302727) (lf 3293511) (lf 11208302727) (lf 11208302727)) (lf 3154452519) (lf 125908377182341) (lf 15101321377)) (node (node (lf 7674638256168252850316) (lf 3342703) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12684992677) (lf 1794243) (lf 7315693613)) (node (node (lf 188435) (lf 126454307012636) (lf 188435) (lf 188435)) (lf 103916265447589) (lf 102157552558725185994768402) (lf 16711884985)) (node (node (lf 10551960982613844508686) (lf 16644571200) (lf 10551960982613844508686) (lf 10551960982613844508686)) (lf 106115557073053) (lf 136904298930329) (lf 3227925))) (node (node (node (lf 40133852209157) (lf 3244369) (lf 40133852209157) (lf 40133852209157)) (lf 1384489) (lf 127007486189767) (lf 13134568226422340206628)) (node (node (lf 1220629) (lf 3539325) (lf 1220629) (lf 1220629)) (lf 12819226791) (lf 8707854109071898083468) (lf 140203773452495)) (node (node (lf 10330320810210796666888) (lf 14362001443) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 170427658059798) (lf 121510330785989) (lf 25502367804)) (node (node (lf 53328528777233) (lf 1597547) (lf 53328528777233) (lf 53328528777233)) (lf 516155) (lf 14967070875) (lf 3227941)))) (node (node (node (node (lf 873787397950718084) (lf 3326257) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1351843) (lf 16644735060) (lf 1351843) (lf 1351843)) (lf 7121298999747529801888) (lf 69825498701911)) (node (node (lf 110512261111941) (lf 3408225) (lf 110512261111941) (lf 110512261111941)) (lf 101716168319113) (lf 12101532526851584983048) (lf 13208364209916567142438)) (node (node (lf 86321931657363) (lf 85772107743256) (lf 86321931657363) (lf 86321931657363)) (lf 11879686313) (lf 53331750412361) (lf 2007267)) (node (node (lf 6107144219) (lf 123156577386536) (lf 6107144219) (lf 6107144219)) (lf 12685107379) (lf 135804250415303) (lf 2040001))) (node (node (node (lf 13221666949) (lf 3375425) (lf 13221666949) (lf 13221666949)) (node (lf 125905692598437) (lf 15772450916) (lf 125905692598437) (lf 125905692598437)) (lf 55531042021381) (lf 140202699579599)) (node (node (lf 9961593105863934074886) (lf 3424615) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 1532067) (lf 972891882211819656) (lf 1621353597059530792)) (node (node (lf 6641530511650192507012) (lf 16644243480) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 837768498751226002) (lf 14027432081) (lf 16712114357)) (node (node (lf 121508719730843) (lf 16644472884) (lf 121508719730843) (lf 121508719730843)) (lf 35738221912093) (lf 123709622509721) (lf 3482023))) (node (node (node (lf 11208417415) (lf 3424585) (lf 11208417415) (lf 11208417415)) (lf 56627600613383) (lf 8412670172895966150788) (lf 15101272225)) (node (node (lf 1543675923) (lf 3506547) (lf 1543675923) (lf 1543675923)) (lf 15906218125) (lf 5436448837) (lf 15906676909)) (node (node (lf 712727) (lf 11274616867) (lf 712727) (lf 712727)) (lf 9002857885867424759972) (lf 14698602707) (lf 1007707)) (node (node (lf 2214830097) (lf 14227767363) (lf 2214830097) (lf 2214830097)) (lf 864795044787617948) (lf 9150593986187843141784) (lf 3408153))) (node (node (node (lf 40134926016521) (lf 3375445) (lf 40134926016521) (lf 40134926016521)) (lf 57727649128487) (lf 127007083520135) (lf 125909316706469)) (node (node (lf 29139004465171) (lf 3441023) (lf 29139004465171) (lf 29139004465171)) (lf 8781505959783715618958) (lf 7449747535) (lf 1958097)) (node (node (lf 1261025489527668744) (lf 15301640227) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 106115288703129) (lf 121510330671253) (lf 1720444884832075870)) (node (node (lf 53330676293657) (lf 17047249022) (lf 53330676293657) (lf 53330676293657)) (lf 8523341871) (lf 123709890978005) (lf 3309863))))) (node (node (node (node (node (lf 548883) (lf 3457321) (lf 548883) (lf 548883)) (node (lf 106113677893777) (lf 126457259802696) (lf 106113677893777) (lf 106113677893777)) (lf 35738356260897) (lf 123709890863261)) (node (node (lf 84122371432583) (lf 3539285) (lf 84122371432583) (lf 84122371432583)) (lf 10920940892388331929636) (lf 7896134315035445444742) (lf 1099004218327990436)) (node (node (lf 46731190542357) (lf 10939924496) (lf 46731190542357) (lf 46731190542357)) (lf 35737416605737) (lf 14027448519) (lf 1712305)) (node (node (lf 101715094446217) (lf 2031651) (lf 101715094446217) (lf 101715094446217)) (lf 106115288604825) (lf 9003002017000365523092) (lf 17114816751))) (node (node (node (lf 4630585349) (lf 3506485) (lf 4630585349) (lf 4630585349)) (node (lf 29140078370853) (lf 15772336214) (lf 29140078370853) (lf 29140078370853)) (lf 1614019) (lf 69825364451415)) (node (node (lf 6198790635083801870468) (lf 3228003) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 828759099802173576) (lf 110514274869385) (lf 1108016365720846534)) (node (node (lf 117110136283283) (lf 105563317338136) (lf 117110136283283) (lf 117110136283283)) (lf 12953460881) (lf 53331750363153) (lf 2023635)) (node (node (lf 119859250954395) (lf 139649252048936) (lf 119859250954395) (lf 119859250954395)) (lf 12550824091) (lf 8191327264458147414166) (lf 3195139))) (node (node (node (lf 2617319431) (lf 3522881) (lf 2617319431) (lf 2617319431)) (node (lf 125906229502117) (lf 16644882534) (lf 125906229502117) (lf 125906229502117)) (lf 112713432342661) (lf 193520556818464)) (node (node (lf 26939175837705) (lf 3178861) (lf 26939175837705) (lf 26939175837705)) (lf 4094042157) (lf 1695949) (lf 1007723)) (node (node (lf 47830433718291) (lf 105563585773596) (lf 47830433718291) (lf 47830433718291)) (lf 1387141674136125460) (lf 1728595) (lf 16712130791)) (node (node (lf 8117414157133615939732) (lf 116561118134336) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 4094009373) (lf 136904298930389) (lf 3211529))) (node (node (node (lf 13745036271623) (lf 3195211) (lf 13745036271623) (lf 13745036271623)) (lf 127005338443943) (lf 47833655336967) (lf 106993846205060452603936802)) (node (node (lf 10403094675) (lf 3219847) (lf 10403094675) (lf 10403094675)) (lf 7449485359) (lf 14832771277) (lf 69826438094895)) (node (node (lf 117657945956498) (lf 12886237248) (lf 117657945956498) (lf 117657945956498)) (lf 4228276263) (lf 46734814781461) (lf 17114816731)) (node (node (lf 6509830169) (lf 15033983072) (lf 6509830169) (lf 6509830169)) (lf 69823350956091) (lf 12765696389844703002650) (lf 3391773)))) (node (node (node (node (lf 1335429) (lf 3195179) (lf 1335429) (lf 1335429)) (node (lf 123708011454617) (lf 139651399532616) (lf 123708011454617) (lf 123708011454617)) (lf 1441187619047604256) (lf 1008927827197264028)) (node (node (lf 110511187370119) (lf 3473751) (lf 110511187370119) (lf 110511187370119)) (lf 97318121824421) (lf 44535120453701) (lf 61029942616103)) (node (node (lf 29139004465157) (lf 13087408144) (lf 29139004465157) (lf 29139004465157)) (lf 11215841098488869093392) (lf 16040714439) (lf 1007667)) (node (node (lf 7969714099905612644488) (lf 98967321215016) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 864792845361676440) (lf 1540282755446358086) (lf 9408965512754617893054))) (node (node (node (lf 78582687194285503361908741) (lf 3424567) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 55528088969221) (lf 126458870415456) (lf 55528088969221) (lf 55528088969221)) (lf 1613893) (lf 6376054863)) (node (node (lf 86321394720901) (lf 3391845) (lf 86321394720901) (lf 86321394720901)) (lf 10994736881380318609442) (lf 119311039013061) (lf 1108016365720617126)) (node (node (lf 99516071190661) (lf 116558433779736) (lf 99516071190661) (lf 99516071190661)) (lf 3959857203) (lf 14027448521) (lf 2056371)) (node (node (lf 33537051025429) (lf 109963242962996) (lf 33537051025429) (lf 33537051025429)) (lf 35738222026805) (lf 9076798001593970114710) (lf 3260675))) (node (node (node (lf 4764917767) (lf 3293509) (lf 4764917767) (lf 4764917767)) (node (lf 8412526037914533249156) (lf 17046683755) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 125908377247941) (lf 15101321437)) (node (node (lf 97317584773257) (lf 3211631) (lf 97317584773257) (lf 97317584773257)) (lf 7315365933) (lf 1695939) (lf 2056427)) (node (node (lf 1677910023) (lf 117658213859356) (lf 1677910023) (lf 1677910023)) (lf 101716973740197) (lf 6107619411) (lf 16577781975)) (node (node (lf 6375858203) (lf 126456722931776) (lf 6375858203) (lf 6375858203)) (lf 103916399665309) (lf 136903762026649) (lf 3293455))) (node (node (node (lf 13745036271621) (lf 3342667) (lf 13745036271621) (lf 13745036271621)) (lf 1035923583082487970) (lf 98531217785703672605851654) (lf 59930162520133)) (node (node (lf 12013756563) (lf 3441021) (lf 12013756563) (lf 12013756563)) (lf 7449468943) (lf 13758931085) (lf 16040911055)) (node (node (lf 18143619768341) (lf 13422362659) (lf 18143619768341) (lf 18143619768341)) (lf 1396149972701069334) (lf 1531270608053633044) (lf 8255283261)) (node (node (lf 18143888220177) (lf 15436636262) (lf 18143888220177) (lf 18143888220177)) (lf 4362592303) (lf 14832853147) (lf 3490079)))) (node (node (node (node (lf 1597575) (lf 3178801) (lf 1597575) (lf 1597575)) (node (lf 319523) (lf 126458065109076) (lf 319523) (lf 319523)) (lf 106115557105825) (lf 69825498701915)) (node (node (lf 110510650499205) (lf 3490139) (lf 110510650499205) (lf 110510650499205)) (lf 101716168335497) (lf 57729796874249) (lf 13208364209916567371846)) (node (node (lf 83417800140907063963435012) (lf 15771762704) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12953460911) (lf 16040714383) (lf 1666398938913718322)) (node (node (lf 7969822190145161560200) (lf 109962437656616) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 4228341787) (lf 12617996332616565440534) (lf 2089185))) (node (node (node (lf 11074117765) (lf 3522875) (lf 11074117765) (lf 11074117765)) (node (lf 88255274378863047984037892) (lf 139653010145376) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 46734143692805) (lf 123710025162959)) (node (node (lf 918828892453707908) (lf 3539301) (lf 918828892453707908) (lf 918828892453707908)) (lf 1925293) (lf 7969930299079227113608) (lf 57731273269289)) (node (node (lf 117108525670533) (lf 126454038577176) (lf 117108525670533) (lf 117108525670533)) (lf 12550840499) (lf 123709085556937) (lf 9224480056518695862450)) (node (node (lf 10478020867438799912972) (lf 125356405981236) (lf 10478020867438799912972) (lf 10478020867438799912972)) (lf 35738221977645) (lf 119311441764505) (lf 3416479))) (node (node (node (lf 13355786375) (lf 3342663) (lf 13355786375) (lf 13355786375)) (lf 56628003282983) (lf 7822338331541218279556) (lf 123709890961617)) (node (node (lf 7674638256168252850312) (lf 3482023) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11611185293) (lf 1925339) (lf 7315497005)) (node (node (lf 5838659603) (lf 10469859356) (lf 5838659603) (lf 5838659603)) (lf 101716973625493) (lf 14430150867) (lf 1121531563521802424)) (node (node (lf 10551960982613844475918) (lf 139650862661696) (lf 10551960982613844475918) (lf 10551960982613844475918)) (lf 103915996946589) (lf 136903761928345) (lf 3277077))) (node (node (node (lf 40134925950981) (lf 3293521) (lf 40134925950981) (lf 40134925950981)) (lf 26940786663461) (lf 113812943986823) (lf 13134550210374361710628)) (node (node (lf 15944596496403) (lf 3359103) (lf 15944596496403) (lf 15944596496403)) (lf 11745419407) (lf 1695823) (lf 9372022478413690945710)) (node (node (lf 1261025489527685140) (lf 14362632278) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 170428463366166) (lf 117112149942421) (lf 208915397443644)) (node (node (lf 53330676293661) (lf 2031683) (lf 53330676293661) (lf 53330676293661)) (lf 8523341883) (lf 14698569883) (lf 3309861)))) (node (node (node (node (lf 1089541) (lf 3375413) (lf 1089541) (lf 1089541)) (node (lf 1368227) (lf 139652204838996) (lf 1368227) (lf 1368227)) (lf 565315) (lf 6510338135)) (node (node (lf 92919001391241) (lf 3440993) (lf 92919001391241) (lf 92919001391241)) (lf 6789194545579406164104) (lf 12101532530700077023240) (lf 13208364209366475784230)) (node (node (lf 99516071190675) (lf 10200834072) (lf 99516071190675) (lf 99516071190675)) (lf 12953460909) (lf 44535523123217) (lf 2007251)) (node (node (lf 102814874558611) (lf 125355600674856) (lf 102814874558611) (lf 102814874558611)) (lf 12685107355) (lf 119311441649815) (lf 1843393))) (node (node (node (lf 13221798021) (lf 3408193) (lf 13221798021) (lf 13221798021)) (node (lf 99517145063557) (lf 16644866148) (lf 99517145063557) (lf 99517145063557)) (lf 97926090784102505085681668) (lf 1144037465621479630)) (node (node (lf 113811198713999) (lf 3457383) (lf 113811198713999) (lf 113811198713999)) (lf 1925307) (lf 972891882211803272) (lf 1925227)) (node (node (lf 7822122132367603810436) (lf 139648178307096) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1482805) (lf 15101206729) (lf 16443547861)) (node (node (lf 121508719763613) (lf 139650057355316) (lf 121508719763613) (lf 121508719763613)) (lf 4362575917) (lf 136903762043081) (lf 3514795))) (node (node (node (lf 13355901063) (lf 3457353) (lf 13355901063) (lf 13355901063)) (lf 6912598055) (lf 1630279) (lf 15101206689)) (node (node (lf 1812111379) (lf 3539315) (lf 1812111379) (lf 1812111379)) (lf 1433647) (lf 7315529805) (lf 1067481769849749676)) (node (node (lf 5838659591) (lf 11275624488) (lf 5838659591) (lf 5838659591)) (lf 9002857885867424759956) (lf 14430134419) (lf 1007675)) (node (node (lf 4362346525) (lf 14228676692) (lf 4362346525) (lf 4362346525)) (lf 864795044384964764) (lf 1794139) (lf 3424537))) (node (node (node (lf 40134926082057) (lf 3391829) (lf 40134926082057) (lf 40134926082057)) (lf 57727112241161) (lf 127008023109831) (lf 130307497435301)) (node (node (lf 46731190509587) (lf 3506559) (lf 46731190509587) (lf 46731190509587)) (lf 1450033) (lf 5436465167) (lf 1958065)) (node (node (lf 84122774184073) (lf 15302156388) (lf 84122774184073) (lf 84122774184073)) (lf 136902151184565) (lf 9003002018649834406084) (lf 1720444884832075838)) (node (node (lf 53330676293649) (lf 116561655005256) (lf 53330676293649) (lf 53330676293649)) (lf 1040447) (lf 123709890977949) (lf 3326247))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3506473) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 123705863938193) (lf 13422649416) (lf 123705863938193) (lf 123705863938193)) (lf 1441187619047702576) (lf 121510330736797)) (node (node (lf 92918464454791) (lf 3359063) (lf 92918464454791) (lf 92918464454791)) (lf 10920940888539839889416) (lf 8486430125394151096454) (lf 9003074083391570215076)) (node (node (lf 29138736029701) (lf 92368640737296) (lf 29138736029701) (lf 29138736029701)) (lf 26941055115281) (lf 14966989007) (lf 130857723101360)) (node (node (lf 119307280490633) (lf 2031779) (lf 119307280490633) (lf 119307280490633)) (lf 136902151184553) (lf 9003002018649834291348) (lf 17114816735))) (node (node (node (lf 2483200005) (lf 3522869) (lf 2483200005) (lf 2483200005)) (node (lf 55528357437477) (lf 16644751446) (lf 55528357437477) (lf 55528357437477)) (lf 1630403) (lf 6376087639)) (node (node (lf 1155085) (lf 3309923) (lf 1155085) (lf 1155085)) (lf 828759099802157192) (lf 119311039013063) (lf 1108016365720846502)) (node (node (lf 86321931657349) (lf 10201096216) (lf 86321931657349) (lf 86321931657349)) (lf 7084346957107568115856) (lf 12396576851988690042896) (lf 2023603)) (node (node (lf 119859250946194) (lf 105565196386356) (lf 119859250946194) (lf 119859250946194)) (lf 16845856923) (lf 9076798002144061571222) (lf 3219847))) (node (node (node (lf 4764803079) (lf 3547567) (lf 4764803079) (lf 4764803079)) (node (lf 125906229436549) (lf 139653412798566) (lf 125906229436549) (lf 125906229436549)) (lf 125908377215173) (lf 1585320401457250336)) (node (node (lf 44533509398537) (lf 3244397) (lf 44533509398537) (lf 44533509398537)) (lf 3288702989) (lf 1679555) (lf 1941739)) (node (node (lf 1677910023) (lf 13087506460) (lf 1677910023) (lf 1677910023)) (lf 1387137825643986964) (lf 5839167571) (lf 16712130775)) (node (node (lf 8117414155484147122316) (lf 117660629778496) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 95507501207548606221221916) (lf 123709622493337) (lf 3227913))) (node (node (node (lf 22541666164743) (lf 3244363) (lf 22541666164743) (lf 22541666164743)) (lf 127004935774343) (lf 56629748359175) (lf 15504023779)) (node (node (lf 12013707411) (lf 3375485) (lf 12013707411) (lf 12013707411)) (lf 4228243495) (lf 15906513101) (lf 13503516619794991923246)) (node (node (lf 117657945956486) (lf 548899) (lf 117657945956486) (lf 117657945956486)) (lf 4228276247) (lf 186922681647172) (lf 17114816699)) (node (node (lf 4362346513) (lf 15301640259) (lf 4362346513) (lf 4362346513)) (lf 4362592303) (lf 14967087323) (lf 3440925)))) (node (node (node (node (lf 1597573) (lf 3244331) (lf 1597573) (lf 1597573)) (node (lf 864779649611399312) (lf 117661971955796) (lf 864779649611399312) (lf 864779649611399312)) (lf 1441187618913386528) (lf 1008927826794610844)) (node (node (lf 110512261111943) (lf 3490135) (lf 110512261111943) (lf 110512261111943)) (lf 101716168335525) (lf 40136939708425) (lf 57731273252903)) (node (node (lf 46731190509573) (lf 109960827043856) (lf 46731190509573) (lf 46731190509573)) (lf 11215908654132681342992) (lf 13893165199) (lf 811091)) (node (node (lf 7969822190145161576596) (lf 105564391079976) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1116998273120665752) (lf 1540282755446358038) (lf 2089209))) (node (node (node (lf 10000343173) (lf 3473719) (lf 10000343173) (lf 10000343173)) (node (lf 55528894341157) (lf 15033262176) (lf 55528894341157) (lf 55528894341157)) (lf 46734412161093) (lf 8523604055)) (node (node (lf 95118293082253) (lf 3424613) (lf 95118293082253) (lf 95118293082253)) (lf 1433773) (lf 114912455598217) (lf 9076870067985174806694)) (node (node (lf 117108257235077) (lf 117657945423896) (lf 117108257235077) (lf 117108257235077)) (lf 3557187603) (lf 114912858284177) (lf 1859795)) (node (node (lf 33537319477269) (lf 116560312827956) (lf 33537319477269) (lf 33537319477269)) (lf 35738222026781) (lf 123709622509781) (lf 3293443))) (node (node (node (lf 4765048839) (lf 3211591) (lf 4765048839) (lf 4765048839)) (node (lf 8412526040113556504708) (lf 17047576702) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 117111747289221) (lf 123710025179297)) (node (node (lf 7674566190327676371080) (lf 3285391) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11879686309) (lf 1794255) (lf 1941613)) (node (node (lf 47830433718279) (lf 123155772080156) (lf 47830433718279) (lf 47830433718279)) (lf 101716973740181) (lf 5839151123) (lf 16712130745)) (node (node (lf 10551816850932691550222) (lf 12885778496) (lf 10551816850932691550222) (lf 10551816850932691550222)) (lf 106115557138605) (lf 136904298930377) (lf 3457297))) (node (node (node (lf 22541129293829) (lf 3178833) (lf 22541129293829) (lf 22541129293829)) (lf 1035920284480454790) (lf 98531217821735768159698950) (lf 59930162274341)) (node (node (lf 14161240211) (lf 3473789) (lf 14161240211) (lf 14161240211)) (lf 11879702695) (lf 15906611405) (lf 16040911023)) (node (node (lf 13745439023113) (lf 13423108168) (lf 13745439023113) (lf 13745439023113)) (lf 170428463464486) (lf 186922681532436) (lf 25502367852)) (node (node (lf 35736342732825) (lf 876611) (lf 35736342732825) (lf 35736342732825)) (lf 69823350956079) (lf 14967070931) (lf 3522847)))) (node (node (node (node (lf 1335443) (lf 3211569) (lf 1335443) (lf 1335443)) (node (lf 417827) (lf 14227955796) (lf 417827) (lf 417827)) (lf 12953559201) (lf 6510338139)) (node (node (lf 92919001325701) (lf 3318163) (lf 92919001325701) (lf 92919001325701)) (lf 101716705222821) (lf 12101532530700077023300) (lf 13208364209916567371814)) (node (node (lf 83418980732527781374738436) (lf 16644177936) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 11879702673) (lf 8781650092566125265038) (lf 2023669)) (node (node (lf 1269787) (lf 116559507521576) (lf 1269787) (lf 1269787)) (lf 94905178124558541550665754) (lf 119311441748167) (lf 2089153))) (node (node (node (lf 13221601413) (lf 3178813) (lf 13221601413) (lf 13221601413)) (node (lf 88255274414894044026257412) (lf 126459138850916) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 55530236715013) (lf 140202833862871)) (node (node (lf 3154255887) (lf 3359079) (lf 3154255887) (lf 3154255887)) (lf 1532079) (lf 936859236700815496) (lf 57731139051561)) (node (node (lf 117110136348821) (lf 10201423896) (lf 117110136348821) (lf 117110136348821)) (lf 12148170899) (lf 14027432137) (lf 16712114405)) (node (node (lf 88521223397525) (lf 12080472116) (lf 88521223397525) (lf 88521223397525)) (lf 35738221977629) (lf 123709622509769) (lf 3449251))) (node (node (node (lf 11208351879) (lf 3375433) (lf 11208351879) (lf 11208351879)) (lf 2751782919) (lf 8412634141899923931268) (lf 15101305041)) (node (node (lf 7674638256168252833928) (lf 3359091) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 15906218149) (lf 1053962173398220994) (lf 13429720636300764741676)) (node (node (lf 188423) (lf 16644276252) (lf 188423) (lf 188423)) (lf 103915996881045) (lf 14698586323) (lf 2056315)) (node (node (lf 1318945) (lf 13422362691) (lf 1318945) (lf 1318945)) (lf 864795044787683500) (lf 9150593986187843240136) (lf 3293461))) (node (node (node (lf 22541666230281) (lf 3342673) (lf 22541666230281) (lf 22541666230281)) (lf 22542605918217) (lf 127008023060679) (lf 13134568224772871192612)) (node (node (lf 29138736029715) (lf 3383707) (lf 29138736029715) (lf 29138736029715)) (lf 16040452263) (lf 5436465223) (lf 1958125)) (node (node (lf 1261021641035644936) (lf 15033172003) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 1396149972701069334) (lf 121510599237829) (lf 25502253116)) (node (node (lf 35736342700049) (lf 2031811) (lf 35736342700049) (lf 35736342700049)) (lf 8523341883) (lf 16846119067) (lf 3326245)))) (node (node (node (node (lf 872488965) (lf 3391797) (lf 872488965) (lf 872488965)) (node (lf 1466531) (lf 123159664394326) (lf 1466531) (lf 1466531)) (lf 581699) (lf 69825498701903)) (node (node (lf 110511187435657) (lf 3490145) (lf 110511187435657) (lf 110511187435657)) (lf 828759099802173604) (lf 12101532530700077006856) (lf 131407143526599)) (node (node (lf 117108257235091) (lf 10939990040) (lf 117108257235091) (lf 117108257235091)) (lf 11879686289) (lf 53331750412305) (lf 2007219)) (node (node (lf 120407060603027) (lf 11275165736) (lf 120407060603027) (lf 120407060603027)) (lf 16845873339) (lf 135804653068487) (lf 139654621561024))) (node (node (node (lf 7231862348606289805445) (lf 3440961) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 125906229469349) (lf 139653278580836) (lf 125906229469349) (lf 125906229469349)) (lf 97926681079912863791333380) (lf 1843297)) (node (node (lf 113261375783055) (lf 3539303) (lf 113261375783055) (lf 113261375783055)) (lf 1053944579064430754) (lf 745549) (lf 893035)) (node (node (lf 1237015) (lf 10940022812) (lf 1237015) (lf 1237015)) (lf 33538661834773) (lf 123709085524113) (lf 16443547829)) (node (node (lf 121508719730829) (lf 12885450816) (lf 121508719730829) (lf 121508719730829)) (lf 4362575901) (lf 119311441666201) (lf 3547567))) (node (node (node (lf 13356032135) (lf 3490121) (lf 13356032135) (lf 13356032135)) (lf 6912532487) (lf 47834058006599) (lf 8302034753247350751392)) (node (node (lf 5570207763) (lf 3252619) (lf 5570207763) (lf 5570207763)) (lf 3288719399) (lf 5436448781) (lf 1957999)) (node (node (lf 118207768879251) (lf 12080021539) (lf 118207768879251) (lf 118207768879251)) (lf 9002839869819446395028) (lf 14698569875) (lf 8523833435)) (node (node (lf 6509830173) (lf 14362001475) (lf 6509830173) (lf 6509830173)) (lf 1564735) (lf 6376087635) (lf 3473689))) (node (node (node (lf 79790579942186610048679940) (lf 3424597) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 26940786647049) (lf 118211393151111) (lf 1099008066820260036)) (node (node (lf 46732801122323) (lf 3539327) (lf 46732801122323) (lf 46732801122323)) (lf 35737416622121) (lf 6375989319) (lf 16040730801)) (node (node (lf 101715094462613) (lf 15436374118) (lf 101715094462613) (lf 101715094462613)) (lf 101716973658265) (lf 8117540287063797563540) (lf 1720444884831944766)) (node (node (lf 88521223381137) (lf 117661166649416) (lf 88521223381137) (lf 88521223381137)) (lf 139650863194298) (lf 121510733455517) (lf 3375401))))) (node (node (node (node (node (lf 1106053) (lf 3522857) (lf 1106053) (lf 1106053)) (node (lf 106113677861009) (lf 15772221512) (lf 106113677861009) (lf 106113677861009)) (lf 1441187619047702560) (lf 1008927827197329612)) (node (node (lf 110510650499207) (lf 3408215) (lf 110510650499207) (lf 110510650499207)) (lf 10920940892388331929608) (lf 8486466157489704943750) (lf 1099008066820014244)) (node (node (lf 46730922074117) (lf 105562780467216) (lf 46730922074117) (lf 46730922074117)) (lf 35737416605713) (lf 16040730831) (lf 1007715)) (node (node (lf 119309428007049) (lf 17046683683) (lf 119309428007049) (lf 119309428007049)) (lf 136902151184537) (lf 1761367) (lf 17114783983))) (node (node (node (lf 4630683653) (lf 3359031) (lf 4630683653) (lf 4630683653)) (node (lf 29139809902597) (lf 139652339056726) (lf 29139809902597) (lf 29139809902597)) (lf 1728707) (lf 8523604059)) (node (node (lf 9887797121270329483268) (lf 3342691) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 483373) (lf 114912455614601) (lf 1071983720075411622)) (node (node (lf 99516339658901) (lf 13087473688) (lf 99516339658901) (lf 99516339658901)) (lf 1466419) (lf 12396644407632502292496) (lf 2056419)) (node (node (lf 1286173) (lf 12080144436) (lf 1286173) (lf 1286173)) (lf 9224227824150620029082) (lf 9076770979996205891734) (lf 3227907))) (node (node (node (lf 2617368583) (lf 3178821) (lf 2617368583) (lf 2617368583)) (node (lf 6641602578041397330052) (lf 2031723) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 117111478853765) (lf 1585320401457250336)) (node (node (lf 82208726765350394861289480) (lf 3309933) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 7315267629) (lf 1794253) (lf 1958123)) (node (node (lf 204823) (lf 109961632350236) (lf 204823) (lf 204823)) (lf 1387141674136010772) (lf 6107603027) (lf 17114783975)) (node (node (lf 8117414157133615890572) (lf 123158187999296) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 106115557187765) (lf 136903762026697) (lf 3293453))) (node (node (node (lf 40133852209159) (lf 3260747) (lf 40133852209159) (lf 40133852209159)) (lf 127005338427527) (lf 56630687948871) (lf 8634112179769926238370)) (node (node (lf 10403111059) (lf 3391869) (lf 10403111059) (lf 10403111059)) (lf 7449468967) (lf 14832738501) (lf 13503584176538449985582)) (node (node (lf 117657878806662) (lf 1335363) (lf 117657878806662) (lf 117657878806662)) (lf 3422871575) (lf 186922681647124) (lf 16846119099)) (node (node (lf 6509830161) (lf 15302418532) (lf 6509830161) (lf 6509830161)) (lf 532543) (lf 14832853203) (lf 3522845)))) (node (node (node (node (lf 1204359) (lf 3309867) (lf 1204359) (lf 1204359)) (node (lf 1008911880453062800) (lf 123159530176596) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 12953575585) (lf 1826911)) (node (node (lf 84122371432581) (lf 3539287) (lf 84122371432581) (lf 84122371432581)) (lf 92919941079177) (lf 44535120453641) (lf 61029808365607)) (node (node (lf 46732801187861) (lf 117657408552976) (lf 46732801187861) (lf 46732801187861)) (lf 106114751783081) (lf 16040845519) (lf 811059)) (node (node (lf 7969822186296669536392) (lf 11274838056) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1531963) (lf 1540278906820018198) (lf 17114800353))) (node (node (node (lf 11074084997) (lf 3506487) (lf 11074084997) (lf 11074084997)) (node (lf 55528894275589) (lf 15772418144) (lf 55528894275589) (lf 55528894275589)) (lf 55530505183301) (lf 8523604047)) (node (node (lf 112710479126669) (lf 3457381) (lf 112710479126669) (lf 112710479126669)) (lf 1417379) (lf 119310502109321) (lf 57731273498697)) (node (node (lf 117110136316053) (lf 123155503644696) (lf 117110136316053) (lf 117110136316053)) (lf 483379) (lf 15101206735) (lf 1859763)) (node (node (lf 10478020867438799962132) (lf 117659824472116) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 4362575931) (lf 119311441764553) (lf 3326211))) (node (node (node (lf 10134560903) (lf 3227975) (lf 10134560903) (lf 10134560903)) (node (lf 1368103) (lf 17047683198) (lf 1368103) (lf 1368103)) (lf 125907840311429) (lf 15101321425)) (node (node (lf 7674638247921714299016) (lf 3309935) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12685025453) (lf 1925327) (lf 7315693645)) (node (node (lf 5838675991) (lf 125354795368476) (lf 5838675991) (lf 5838675991)) (lf 103915996995749) (lf 6107586579) (lf 16712114361)) (node (node (lf 10551960982613844508694) (lf 15772155968) (lf 10551960982613844508694) (lf 10551960982613844508694)) (lf 106115557138589) (lf 123709622395033) (lf 3178773))) (node (node (node (lf 22541666164741) (lf 3211601) (lf 22541666164741) (lf 22541666164741)) (lf 1035923583015338118) (lf 118211393167559) (lf 13134568226422340206660)) (node (node (lf 7748434236364146507923) (lf 3506557) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11879702671) (lf 15906480269) (lf 16040714415)) (node (node (lf 10330320810210796666888) (lf 14228414548) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 170428463464470) (lf 119311307530437) (lf 208915397443644)) (node (node (lf 53328528777241) (lf 1925187) (lf 53328528777241) (lf 53328528777241)) (lf 8523358271) (lf 16846151899) (lf 3178789)))) (node (node (node (node (lf 1597587) (lf 3309873) (lf 1597587) (lf 1597587)) (node (lf 811043) (lf 15772319828) (lf 811043) (lf 811043)) (lf 12953460897) (lf 53332690001999)) (node (node (lf 110511187370117) (lf 3375457) (lf 110511187370117) (lf 110511187370117)) (lf 97318121808009) (lf 12101424440460528091144) (lf 13208337187768711561254)) (node (node (lf 83418980840616371454885892) (lf 139647641436176) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 106114751766697) (lf 1712209) (lf 2056437)) (node (node (lf 3959660571) (lf 117659019165736) (lf 3959660571) (lf 3959660571)) (lf 12819341499) (lf 122610110881991) (lf 2040033))) (node (node (node (lf 11074183301) (lf 3350935) (lf 11074183301) (lf 11074183301)) (node (lf 99517413531813) (lf 15301697636) (lf 99517413531813) (lf 99517413531813)) (lf 55531042086981) (lf 140202699612375)) (node (node (lf 5301739535) (lf 3408231) (lf 5301739535) (lf 5301739535)) (lf 1925295) (lf 972888033719779464) (lf 13282128667113555558440)) (node (node (lf 117110136283269) (lf 15771828248) (lf 117110136283269) (lf 117110136283269)) (lf 12550824083) (lf 114912724066449) (lf 16712114389)) (node (node (lf 103914654638235) (lf 15772057652) (lf 103914654638235) (lf 103914654638235)) (lf 4362575925) (lf 136904298930391) (lf 3457285))) (node (node (node (lf 13355835527) (lf 3408201) (lf 13355835527) (lf 13355835527)) (lf 6912548903) (lf 8412670170696942895236) (lf 15101304993)) (node (node (lf 1204243) (lf 3391859) (lf 1204243) (lf 1204243)) (lf 15906349229) (lf 1679437) (lf 15906676941)) (node (node (lf 5838659591) (lf 139648446742556) (lf 5838659591) (lf 5838659591)) (lf 6936804533563976614036) (lf 14295916691) (lf 1040507)) (node (node (lf 2214830105) (lf 13423370312) (lf 2214830105) (lf 2214830105)) (lf 864795044787683484) (lf 8265118743802991411352) (lf 3375385))) (node (node (node (lf 40133852274697) (lf 3277139) (lf 40133852274697) (lf 40133852274697)) (lf 26940786663433) (lf 118210990497927) (lf 13134568226422339960868)) (node (node (lf 46730922074131) (lf 3408255) (lf 46730922074131) (lf 46730922074131)) (lf 16040452239) (lf 6376005711) (lf 16040960177)) (node (node (lf 1261025489527685128) (lf 15033720928) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 106115288703145) (lf 119311307415701) (lf 2089087)) (node (node (lf 53328528744465) (lf 17046683715) (lf 53328528744465) (lf 53328528744465)) (lf 516143) (lf 9224371956933029675162) (lf 3211559)))) (node (node (node (node (lf 1409359877) (lf 3424565) (lf 1409359877) (lf 1409359877)) (node (lf 1859747) (lf 126458199326806) (lf 1859747) (lf 1859747)) (lf 680003) (lf 6510338127)) (node (node (lf 110512261177481) (lf 3514795) (lf 110512261177481) (lf 110512261177481)) (lf 792726454291169416) (lf 114912455614661) (lf 127008828350631)) (node (node (lf 99516339626131) (lf 92369177608216) (lf 99516339626131) (lf 99516339626131)) (lf 12953460905) (lf 53331750395977) (lf 2056439)) (node (node (lf 120409073885339) (lf 15771959336) (lf 120409073885339) (lf 120409073885339)) (lf 12819325107) (lf 135804653068439) (lf 3162371))) (node (node (node (lf 1105927) (lf 3473729) (lf 1105927) (lf 1105927)) (node (lf 125905424130181) (lf 15435915366) (lf 125905424130181) (lf 125905424130181)) (lf 117111747322053) (lf 193520556818512)) (node (node (lf 113261375774854) (lf 3211625) (lf 113261375774854) (lf 113261375774854)) (lf 1417261) (lf 647235) (lf 909419)) (node (node (lf 1677910035) (lf 92369446043676) (lf 1677910035) (lf 1677910035)) (lf 33538661720085) (lf 14027399313) (lf 16443416757)) (node (node (lf 6936696433977169445004) (lf 13087801408) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 4094074925) (lf 136903762043033) (lf 3383707))) (node (node (node (lf 7305658333200028598407) (lf 3539273) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 88859811084653856798556166) (lf 56630151028807) (lf 1859683)) (node (node (lf 5570224147) (lf 3449251) (lf 5570224147) (lf 5570224147)) (lf 4228259887) (lf 7315497029) (lf 69826438291535)) (node (node (lf 118207768879239) (lf 12080930868) (lf 118207768879239) (lf 118207768879239)) (lf 9002857884217955877012) (lf 8043744303020015894674) (lf 8523833403)) (node (node (lf 2214797329) (lf 14362894422) (lf 2214797329) (lf 2214797329)) (lf 4362592315) (lf 8255168603) (lf 3490073))) (node (node (node (lf 79791760533807327459983364) (lf 3473749) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 57727649128485) (lf 127007486173319) (lf 1099008066820260004)) (node (node (lf 15944596496389) (lf 83572547584016) (lf 15944596496389) (lf 15944596496389)) (lf 26941189333009) (lf 7449731143) (lf 1941713)) (node (node (lf 101715094462601) (lf 1335403) (lf 101715094462601) (lf 101715094462601)) (lf 136901614280873) (lf 9003002018649834406036) (lf 1720444884026638398)) (node (node (lf 106113677893785) (lf 123158724870216) (lf 106113677893785) (lf 106113677893785)) (lf 139650863194286) (lf 123709890928845) (lf 3408169))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29460ed83e7080d 0x162a529c4610b15 0x226a52ac4670c2e 0x29663ed8a5791be) (w 0x29760b98a5b8c86 0xd5e1ab871d06c1 0x1df238ec1310476 0x29861fd8a5f8eae)) (q (w 0x1592531c5450b19 0x1df2532c76d0e12 0x23a44554a678e12 0x1efc442859094d3) (w 0x29b60bb8a6b8fae 0x186c2c84a6f8c36 0xca4084834294e3 0x1d2431c85a094e7))) (q (q (w 0x29de47a888494eb 0x1c3c1b84a7990aa 0x1eec45d882f0d2e 0x1644445888d0f72) (w 0x29ee23086b304ae 0x1f5c53ec8f5104d 0xca40b9836f14ff 0x18845304a818212)) (q (w 0x2a1647488e69507 0x190c3b68a879132 0x712545c6cf1513 0x12546c4eb09ce) (w 0x1a1a547c06500de 0xdb2340c6810e32 0x8cc15583f904a2 0x1e843d487ef101a)))) (q (q (q (w 0x1a1e002879f0f4e 0x682548c14f02e5 0x692549c1b501c6 0x6960e081c70736) (w 0xdba54aca770fad 0x20bc54bc77d0e16 0x22343da87bb11f2 0xc244d04a999112)) (q (w 0x2a6e0418089122a 0x6254ec7110b19 0x15ec2bf80390242 0x161438d857c953f) (w 0x1616194836e8afb 0x15142b34aa182b2 0x2a963a485a49547 0x2a9e08d812b0031))) (q (q (w 0x168c2d2874b0909 0x2aae47a88f29553 0xa641ad4aad91ca 0x5642c74aaf86be) (w 0x2a642c64ab18a8a 0x2ace2a281590c5a 0x168e2d187230b51 0x16022d4c63308de)) (q (w 0x2ade09b8ab5888e 0x29c255cc1010685 0xe244c64a718292 0x19843494abb93a2) (w 0x27042e389c2957b 0x174c4fd4abf93a2 0x172450c4ac18b96 0x24aa560cac11412))))) (q (q (q (q (w 0x2b0449c89290b8e 0x174c2e889fe9587 0x28c42e78a08958b 0x17344974ac5958a) (w 0x2b1656289391252 0x15fa3f1c8e90fc5 0x23d443c4ac7825e 0x20ea565c8851593)) (q (w 0xe1c55d4acd91d2 0x2b3c1c189a0959f 0x23d444b4abb9576 0x191c568c8f3159f) (w 0x1efc46a871295a7 0xdf41c089a091ab 0x2b5e46f881e95ab 0x222a02fc47700bd))) (q (q (w 0x206a56cc8bb11a6 0x1c343394adb94fa 0x2b7e474887a95bb 0x2b3c4424ae19132) (w 0x206a571c58b159f 0x227c44e4ae58f7e 0x2072574c84115cf 0x22643224aeb959a)) (q (w 0x2bbe23a85a695db 0x247c49183851271 0x237c43e4af19576 0x2bd6384877895e7) (w 0x1dc257bc23d0d05 0x10fc2bd4af991de 0x262c1c489b895f7 0x1cfc563498b95aa)))) (q (q (q (w 0x8f451c82bc958f 0x168a56ac219046e 0xfa43be4afd88ee 0x2c0647a883895ff) (w 0xaf2581ca7d1071 0x4bc4a44b05846e 0x1c941ad4b079282 0xc5e18b82bc9613)) (q (w 0xdb2585c43f0af9 0xca41a24b0d904e 0x1d043a28a26961f 0x2c4e581840a9623) (w 0x2c564dd812f1435 0x1304407889510d1 0x39400c4b178556 0x2c6e19a835a9633))) (q (q (w 0x48c00c4b1d8246 0x2c8623b8018963f 0x2c8e3da887d0ad9 0x204615587b11021) (w 0x11dc3a9871b0b4d 0x154c2bf4b258e8a 0x2ca6533858a964f 0x2cae3228ad114c1)) (q (w 0x2c1c09381291359 0x17f430284d4960f 0x12dc27084b8965b 0x2cc6474881c965f) (w 0x27d64c289f50031 0x2204599c89f1045 0x2cde2b48345166b 0x2ce62de85d31449)))))) (q (q (q (q (q (w 0x2ce450485bf13f9 0x22bc469887e9677 0x192259ec6730ad2 0x2c044794b3f95c2) (w 0x15b25a0c40b1603 0x227c4404b3f967e 0x2c862128b209687 0xa825a2c31f0549)) (q (w 0x2bf25a3c2190436 0x23d445a4b498c62 0x1d763ae877c9697 0xa8a407c80f0555) (w 0x139c26a4b4d84ca 0x6742fb4b4f8bca 0x299c2c64b518aba 0x57c0ae801896a7))) (q (q (w 0x7fc093819296ab 0x2d6618f82a296af 0xdec13482b50671 0x101a5adc21b070a) (w 0x209c1b84b5d9606 0x2b5c4754b5f8f7e 0xf043b8834316c3 0x2cb454f4b638202)) (q (w 0x2cb646f88ea953f 0x2c7a5b2cb610ee1 0x1e345134b1f826e 0x2da620383e916cf) (w 0xf6425d802f06bd 0x6421f857d09c6 0x1cc42aa855709aa 0x2db62f4873296d7)))) (q (q (q (w 0x10fc00c84d5066a 0x2dac2c0857f088e 0x4cc2be4b6b963e 0x135400c8605087e) (w 0x2dbe54f85550aae 0x13545b8c6051615 0x1b6c3824b738aaa 0x4b408e801896eb)) (q (w 0x2de604e818a96ef 0x1dc45bdc75716cd 0x2dfe3cc89c496fb 0x182a5c0c6cd0e09) (w 0x15fc54f844d0bd2 0x2d3c2bf4b838b02 0x2dde5bb8b4f8b02 0xad42f787850ed1))) (q (q (w 0xd343994785856e 0x1e1615b8785169e 0xf9c5288b0306d5 0x2e1653e88e486d7) (w 0x2aa41de813d06d5 0x154c54f87851232 0xadc200838b1256 0x154c5bb85a486d7)) (q (w 0x1dc45c2836c8f0b 0x26b25c2c75707d2 0x2d525c3c92b0702 0x5f62a9817d1706) (w 0x2bfa5aac78d1275 0x4f43858aa90c1e 0x209c479837306da 0xfa420588390f7e))))) (q (q (q (q (w 0x2e261f4836c9707 0x270a5c5c839080d 0xbb420c4b8d8f32 0x2d3c5544b8f85e2) (w 0x2e4e5ae836c9723 0xca45aa8b9587d2 0x246449081f3076a 0x24dc48f8a9f06fe)) (q (w 0x2bc42a9824f0436 0x2e5e3a187370ea6 0x101c566cacd11cd 0x2e6e1db8b849733) (w 0x20f25cec1250325 0x1a0a5cfc80111be 0x8a44988ba1888a 0x1d9c3994ba38442))) (q (q (w 0x2e9e29a84ba974b 0x4d45b94ba9887e 0xab415a8b6b153e 0x2d941a04b6b84d2) (w 0x1d5c49d4b738782 0x2e8c1c58b730f22 0x2484194873704e2 0x247c1498ba89747)) (q (w 0x2d5248fc5c71746 0x1e2c49d4bab8eae 0x2daa5d7c619175b 0x1d4c10d837b06fe) (w 0x1d4a5b5c7370b8e 0x247e39b85c7123e 0x207c2c587110685 0x23ac3df87b5110a)))) (q (q (q (w 0x3c430c877111ca 0x1d8c2bf893b0782 0x2ec62aa87550bd2 0x24ec3c583dd1725) (w 0x2e8c57881f3170a 0x1d4c49b8b4f0782 0x1ccc19389210b8e 0x2eb25d1c5550e6e)) (q (w 0x15ec0f985e5172a 0x111c491839f076e 0x39400c8b5b0672 0x2ec439983271746) (w 0x248448f84d50aaa 0x1d4c5b7891916d6 0x11d423885c7125a 0x86c3a1845b084a))) (q (q (w 0x1a7c350805d049e 0x2c621cfc737126e 0x182c2bd857f0072 0x1cdc10d863d0e66) (w 0xf745d7491f834e 0x209c442836d0b16 0x2e8e5d587709633 0xca458c87bf11ca)) (q (w 0x116c212891f0a86 0x162a48fc05d049e 0x207c1a187110c36 0x23ac3df87b5110a) (w 0x15fc3b880f111ca 0x247c39487550c16 0x161c24184cd0a12 0x17431e845b084a))))))) (q (q (q (q (q (q (w 0x247e39b83c1034e 0x169401c80e10031 0x17a42f7857b0afe 0x3945c84b198aa6) (w 0x2d6e1c58b5b01d2 0x13541388b190e66 0x24b423d8553172e 0x17410d8425123e)) (q (w 0xe7c49b869f0d42 0x24843a187370ea6 0x154c39b8b5a923f 0x1e4415a876896b7) (w 0x1ccc5c8c38b04d2 0x2e5c2a9827116b6 0x247c26184c70906 0x1a7c02e821b084a))) (q (q (w 0x1d0c3a9839f126e 0x86c5c8491f8e6e 0x2e5e0f486429723 0x10942418553153d) (w 0xe2a5d5c05d0436 0x1d0c3a98bad8f32 0x2ca25d7c2710e6e 0x1ed43dd88f9111a)) (q (w 0x18641b6882b105e 0xca45aa8b2987d2 0x11ec4968baf15e2 0x248448f89191756) (w 0xe7c49b824f08b6 0x247e3a187370ea6 0x23e45d7c8df1111 0x1c4457f858b1763)))) (q (q (q (w 0x2ca630c8b290e16 0xc9c3998b190ed1 0x24b423d855306d6 0xad43c6893b1652) (w 0xdec1bf892304d2 0x116c2128753123e 0x174127821b0e86 0x1cdc2b089370d3e)) (q (w 0xfbc205436b873e 0x247e46f8858873f 0x2ed624d8bb39136 0x237c4154bb78c8e) (w 0xdb45ddc8f91773 0x23743d34bbd8efa 0x2f06002880d177f 0x20025e1c67d1261))) (q (q (w 0xfbc52f4bc591be 0x145df8864978f 0x1b343b74bbf8982 0x93c22d8b289793) (w 0xe943b44bcb925a 0x2f3619a873301de 0x16c43cc8bcb1245 0x239c3b8436b86d6)) (q (w 0x2a1c3b84bcb8f66 0x2c16582835c979f 0x1dba5e8c3290681 0x1c1c3384bd391ce) (w 0xdae1b58b5497ab 0x24ec5ebc6190b15 0x2e8c1db89230f22 0x1efc3da888511d6))))) (q (q (q (q (w 0x10c42b2887910fa 0x1ce439a89211262 0x1b345e14ba38a8a 0x15943b6842b0862) (w 0x22143df887911ca 0x151430c87570b16 0x21ec47488569787 0x2e8c5e18b5497b3)) (q (w 0xdac34f845b1256 0x2f0e19982bc9747 0xdb25edc3a906b5 0x8a43394bdd8652) (w 0x2f86568877c97bf 0x3ba3d7c7b10f5d 0x2bdc49847b1866a 0xa9257bc42b0862))) (q (q (w 0xdfc11e867f0e02 0x248c5cd893a97c7 0x2f9619487990f1a 0x7ec59f4be79242) (w 0x2f3429c80f111fe 0x1c1415e876709aa 0x24dc10d828b046e 0xd625f4c3350e66)) (q (w 0xaf41998733073a 0x2c8a5f5c2a50632 0x1db45e688eb01e2 0x2fa439986cd0ece) (w 0x8dc00c82bd066a 0x16542cd8beb0476 0x24843ab837f0ea6 0x1e345f289231276)))) (q (q (q (w 0x93c10d84250f32 0x2c8e495893700ba 0x1dc41d4836117cd 0x15942b6870901e2) (w 0x215c3d9887b11ce 0x184149828f092e 0x24ac127845b1646 0x2f3639c8be69647)) (q (w 0x2f345918af717cd 0x19ba57bc92b049e 0x21ec45585650e1a 0x23cc5414b238f66) (w 0x2f9e4728bcd8f7e 0x2fa63ab86cd0eda 0x1e34190893b0e0a 0x2bdc28b852311fe))) (q (q (w 0x1a7c350874304c6 0x2bde1b5892d08f6 0x1745f5c21b04d1 0x2bde5d18af717db) (w 0x1dea5d1c8f71505 0x20ac3da88f90dca 0x20ae5de836d0c3a 0x15942b384330225)) (q (w 0x232c41587110662 0x202c3d087a50f9e 0xebc1de82ab1012 0x239c3b687710596) (w 0x1e961f4875710f6 0x1e963d287b31745 0x24ec57b82db17ca 0x1a243cc878d1246)))))) (q (q (q (q (q (w 0x24ac49a891b049e 0x2b9c31f491b86d6 0x2a0c3108af791f6 0x2fbe44c864297cb) (w 0x22325f8ca7711c9 0x2fd64178bf3913e 0x6458dc11f1635 0x8a41414bf78e3a)) (q (w 0x1dc42018a5e97f3 0x225c47288f90c86 0x221444487bf0f6a 0x18643ab84038b16) (w 0x1e643c689231276 0x24a423a892d0a8a 0xdac495845b1236 0x1d5c2a2840286d7))) (q (q (w 0x246e1f48bdc8807 0x1dc25fdc10f0acd 0xfec5de4bfd8eae 0x19225ffc7570c42) (w 0x1ad43394a87950e 0x23943b84c018452 0x301657484069807 0x2b8c3214c078c86)) (q (w 0x3026388856495c7 0x302e4e484311381 0x162a606c6d70cf9 0x2e643b84c0f8a8a) (w 0x304e57584069823 0x2f3c3214c158686 0x305e5678642979f 0x164260cc1e314e2)))) (q (q (q (w 0xa441344c1b97ea 0x1d9415e4c1d85da 0x3086566876e983f 0xca40fc83b71729) (w 0x30965fa83709847 0x18640a783290b22 0x78c0a48a6e984f 0x2f4e3d98bd294df)) (q (w 0x2176402889f10b9 0x1f82614c0f10389 0xca45ff47e18f7a 0x286c616c24f1857) (w 0x30c61768268985f 0x1922619c4310ac9 0x2bcc4754c358a2e 0x10ac3b6856d186f))) (q (q (w 0x30e633f86830d9a 0x30ee3b887090acd 0x1ed43dd88eb1102 0x1261ec81f1046) (w 0x2c3261fc7a90f4e 0x1cd461c4b0d8f7e 0x1ed443e85669883 0x1dc41a188eb0e22)) (q (w 0x1cd433e4c43987a 0x159c5658bd6988b 0x296c0bc4c478a8a 0x1da42fa80ee9893) (w 0xd4c12287330032 0x312e15b82b50696 0x190a626c6b50931 0x1c2c1b84c4f8c42))))) (q (q (q (q (w 0x314e03a817698a3 0x209c43e8c0906d9 0x239447587bf0f6a 0x91427084529813) (w 0x1db4366867f0e0a 0x30262b0842b1812 0x312c413813d06e5 0x135447285590f7e)) (q (w 0x1a0c36686d70eda 0x1ddc1f48c090cfa 0x2aa2604c2b70eae 0x159409e860f0a86) (w 0x226443e81770c86 0x23ac3d987b50fb2 0x30241c54aa991ce 0x1004127821b04d2))) (q (q (w 0x312e2ac8ba49813 0x86c3a18c311811 0x1ec6264c098e9e 0x26ac21889b29863) (w 0x4241db8c429367 0x183c44d8642989b 0x226c61a4c558f6a 0x216436687b50e0a)) (q (w 0x1ad455484990eda 0x216622d842500f6 0xebc62bc81111a1 0x316e41583bb18b3) (w 0x25644ce83e9172a 0xfa462d49598eae 0x2aa44bc8a370ee2 0x10944ac807b10b2)))) (q (q (q (w 0x2e02554c1f90eae 0x19243b68c5b8a2e 0x1ed444c88eb18bb 0x317e43d887d0f66) (w 0x2e54415830318b1 0x28144b583e91706 0x150c38889591552 0x7e462f84250aca)) (q (w 0x4f40b9482b8eae 0x183c3df85a50fae 0xfa41b68bbd104e 0x158e2a187110ac6) (w 0x256644b88e518b9 0x1446588e30f45 0x52c30e86bf0dca 0xdcc57f877b042a))) (q (q (w 0x23cc1f4896b86da 0x41c4ac87bf104e 0x106c2b1856701ee 0xb6c1768c5f1056) (w 0x1a242128c0904d2 0x174127821b0e86 0x11d43ab869f0d42 0x1d441b581f908f6)) (q (w 0x10ac34189b28ac7 0x209c1b687110aca 0x317c4ac83e90f7e 0x158c1bf828d0522) (w 0x1a84127874f189a 0x7e423a87570d3e 0x137c3b6429186d6 0x1ecc26088e70ac7)))))))) (q (q (q (q (q (q (q (w 0x102c3d4883b10ca 0xb8c37187a70c26 0x143bd877d0552 0x1efc08388f312d6) (w 0x1d5c62f89590ace 0x5040a5841b03f2 0xdb4388821506e6 0x1d3e0788bda8dc7)) (q (w 0x26cc2b387710e72 0x1ecc340887b11ce 0x102c134883b0516 0x1b8c17d82ed0e02) (w 0x86c1b683270e22 0x313421581f9049e 0xbec205428b8eae 0xa2a371c83912b2))) (q (q (w 0x1a2437187bf104e 0x1741f4875703f2 0x313a145c4750d42 0x3c42b6482b9132) (w 0x25ae52b880092b3 0x20c2403c7bd100d 0x20ec20548318f7a 0x21ec62f87b305f6)) (q (w 0x209c1b687110aca 0x93c1f486e30f7e 0x1d5c14581f90d42 0x19245d984968517) (w 0x295e19a8018892f 0xaf2554c35b0e3a 0xa441454b8384c6 0x1e644d2428b86d6)))) (q (q (q (w 0x2c3e0848b0e8523 0x23ac3da881f0522 0x1a0c36682210eda 0x207e39a8757188a) (w 0x2c3c3dec7bd1049 0x31042b682211106 0x10ac3ab82910212 0x10cc500481f903e)) (q (w 0x2f0415548258872 0x52c0a0822f1783 0xdb41b88b0f07f2 0x1efc3dd88271046) (w 0x302c2b688791102 0x27244b089bd139a 0x310c1df83b10f32 0x1d5c12781090652))) (q (q (w 0x11d434f881f0522 0x1db23ddc36b0516 0x13a4229481f8d9a 0x2f8c33f86830062) (w 0x9a2440c739047a 0x131c3998769056a 0x64229855b066a 0x1094622867f0076)) (q (w 0x2f6e39a805d0436 0xec11e84530992 0x1eec5f48c450cfe 0x1a7c3a184250eee) (w 0x2fa639a84750ac2 0x2f6a604cbb30c91 0x8f422984c90f1a 0x1094622867f0076))))) (q (q (q (q (w 0x4f40774bdb8e6a 0x17d40bc817701e2 0x1b5c4e984d503f2 0x282c4d1807b0f32) (w 0x239c3d987d90f1a 0xcd439987550eda 0x109412280190ab6 0x1b1439a805d0436)) (q (w 0x148c24b4c418d9a 0x33c0fc807b122e 0x1bfc4e98a0b1346 0xbcc17687990f1a) (w 0x114c018803504d2 0x3104341842b09d2 0x116c2128bdb1102 0x125e39a805d0436))) (q (q (w 0xd0a440c79913a5 0x30f63858bdb987a 0x310662683b70212 0x3104626c78d13a5) (w 0x31663c689ba989f 0x2fa424b8799189e 0x15841b5869f0e86 0x313224bc47b08ea)) (q (w 0x31043dd8be98f32 0xaaa627c36b0676 0x1c3c1b64c5d901a 0x318e61b856698c3) (w 0x1c243b64c658eda 0x319e43c88e50ace 0x31a6385871118c9 0x1b34635c7070cdd)))) (q (q (q (w 0x268c190870518be 0x22bc0bc807b0926 0x1ecc3dc89170fb2 0x21ec43f85170a46) (w 0x28f4218856d167e 0x2fa40fc878d1416 0x21e23dcc4750d42 0x1e64605856d179a)) (q (w 0x21942604c6d88ea 0x31be1e382bc90cb 0xdac3dc828b18d9 0x5ac42c47b9892e) (w 0x1d44134837105da 0xea4339822106ae 0x15943b8870d0e22 0x209c43d88ab11ce))) (q (q (w 0x215442b87bf0f66 0x263435a807b0932 0x174127821b08b6 0x270460589c901e2) (w 0xf2c15e4c6d8f32 0xdfc5548c7187a6 0x250c63682631553 0x1eec39c8799139e)) (q (w 0x86c21287570516 0x11ec23a86a100ba 0x1ee408180f1092e 0x8ec52b428b86d6) (w 0x29321b0c36106b6 0x1e344ab47bb8f1a 0x31ce3dd8c7114af 0x1b2c395839d1609)))))) (q (q (q (q (q (w 0xdfc6398360873b 0x17410d842504c6 0x148c48b4b058e72 0x1594384877098e7) (w 0x1ecc43d88e718eb 0x1ec24c885718ef 0x28f44d184310d6a 0x116c1d4878d1416)) (q (w 0x19245d9849498f3 0x7e4176885898f7 0xd5c636875104d2 0x1c2438686730442) (w 0x1ecc43d88ab0aca 0x1ad403d849910ae 0x282c51e89a30862 0x116c5828c790f1a))) (q (q (w 0x11d4350805d0436 0x316408180f108f6 0x125c62787b90516 0x23a43ec428b86d6) (w 0x29a43ff4497903a 0x2166168835a8f73 0x22ae1f48b131711 0x1f7442dc8d310b5)) (q (w 0x3ae0758338960b 0x2e24589c70b15fd 0x313e3df882711e6 0x102a636c32706bd) (w 0x1dc4824c79907a 0x29643244c7d80f6 0x2a3a640c17918ff 0xdca641c7a90f4e)))) (q (q (q (w 0x7bc4a14c85828e 0x1c2c3be4c8783f2 0x322e53f81769913 0x3212646cadf0fb1) (w 0x323e1f4824f104e 0x1e7e3d0879f0009 0x32123d0c37f17ed 0x2e3c1344bf787f6)) (q (w 0x324e53b881a9923 0x1f74401c8d31005 0x29c622d8a70992b 0x163a64bc1ef0c85) (w 0x53c1948c99984a 0x100e30c84029937 0x306622d861b1831 0x26bc64ecc4116fd))) (q (q (w 0x316264fc7391832 0x328e1488ca19652 0x5ca60fc6cb183d 0x159a652c567191a) (w 0x306464e4ca7991a 0x1b8a654c36b0516 0x289c1f48b8914fa 0x27140fc878d138a)) (q (w 0x289c41d839e8dc7 0x1c143c687b305f6 0x31a42b386cd10f6 0x7e45bd86e30e22) (w 0x175c2528799138a 0x18f43a1837f0ea6 0x327c2b086a1049e 0xa2c60c8ca9135e))))) (q (q (q (q (w 0x317c2b34b7b86d6 0x317e0fc870b0e22 0x2fbe3d9860f17dd 0x159c513887b0f16) (w 0x1b8c38487550eae 0x1e644e281f918be 0x2dec13482f105da 0x174127821b0e86)) (q (w 0xdac1458c190d42 0x86c55482688dc7 0x200462a878a9553 0xc244558281144e) (w 0x289a400c07503ee 0x27143c88b7b97fe 0xcc067890f1002 0x1cac19a82210032))) (q (q (w 0x86c1ad8357064e 0xbb417882f3049e 0x2df64738b7c9003 0x7e45b4883b0f66) (w 0x20041d483cf138a 0x1d4c2eb84a50952 0x129602e863d084a 0x192462d8c510ed9)) (q (w 0x1efc3da88271136 0x52c0bb87d70fb6 0x1ea43d38a8f000a 0xeec1d782ab101a) (w 0x25c44ee88e716fa 0x5da254c1f91442 0x2a3c00287b58296 0xaac40687a90f4e)))) (q (q (q (w 0x20ec5b483bb075e 0x7e425487b30fb2 0x265c252837b138a 0x2aa416d82ed04c6) (w 0x3dc08381031296 0x32a44d786e301e2 0x27744b88a211446 0x1d0c2128c9f1832)) (q (w 0xdac350805d049e 0x1f6a145c28b0ac2 0x12a641e84a591be 0x1e9e20586e382e6) (w 0x2f5a3d4c3e706e5 0x32923edc619182e 0x86c60e48018a8a 0x25c62a28bd6901b))) (q (q (w 0x2a3e0bc84970689 0x5da60cc32906e1 0x11c45b54c1d80c2 0x1a7c02e8743084a) (w 0x31462e3875296d7 0xcd42c180310031 0xb3c1ae82a50e62 0x315658f8361046e)) (q (w 0x1ccc11d85570031 0x31545e18b1f06ba 0x13342678aa90c16 0x16c42e384830986) (w 0xdfc1b08753073a 0x1ce434f874304c6 0x109410d805d163e 0x2aa644b8642873b))))))) (q (q (q (q (q (q (w 0x2f0e2c7871106e1 0x133462ac78d0ed1 0x316e02e84250906 0x2dd462fc4510d05) (w 0x1ccc2ab8c698032 0x1d0c1a4835118b6 0x86c39c869f0d42 0x130c17682b5055a)) (q (w 0x2dac21284830a06 0x31a21a4c05d056e 0x2c7c1ae8c5b866a 0x109424185030986) (w 0x9145ba4c698e72 0x155c64fc01916eb 0x120c28184c30e66 0x31a41a78739084a))) (q (q (w 0xadc1768b6b0692 0x174350869f055a 0x163a1a4c7430436 0x22145e14c698e22) (w 0x31541a44bc3904e 0x109424184cd056a 0xd2602e82b716d6 0x2a7c3a9837b07b1)) (q (w 0xd2423d85b10aa6 0x17410d8743084a 0xadc15a82ad0e72 0x1ccc19a81608693) (w 0x169427384d50bd2 0x154c5a7857f0b02 0x1a7c3a1847b0b62 0x86c02e8b1f0e72)))) (q (q (q (w 0x327a5a7c2b7084a 0x1ce41ad8357066a 0x316e1a58c5a98ab 0x160433dc67b0e09) (w 0x2dd400c82490aae 0x31543a88c5b06be 0x2c7c39c869f0d42 0xab431e839d0436)) (q (w 0x140c261834905da 0x2dac2128b4f0906 0x5da1a4c05d056e 0x2d3e2068b1f8952) (w 0x9a25b5c07b02ed 0x86c31e839d0692 0x2ca450d434980ba 0xfa4608439d8f1a))) (q (q (w 0x1e3450d8b758eae 0xd241de836b03f2 0x31c43d04c5b8516 0x1e8639c821b04c6) (w 0x1f5c64fc14702ed 0x27ec03d8c8f0f7e 0x286c5948a0d08ea 0x7e4127845b0f1a)) (q (w 0x25243d0899506d6 0x109402e8a1718b6 0x2aa23d0c3490516 0x1e845c64c5b83de) (w 0x19fa1a4c28b0692 0x4140bc47a18e6a 0x8a435a8284991f 0x270c6118a1a9953))))) (q (q (q (q (w 0xdac12787990f1a 0xa2e1458349135a 0x250a655cb5d17b9 0x1e6454fc9cf153e) (w 0x1cdc02e821b084a 0x2e42656c32916c6 0xe145ad87331632 0x154c2d88cac96b7)) (q (w 0x4f430785a49723 0x2e42657c643195b 0x11ec3ab824f1846 0x2dfa5c8c28b06d6) (w 0xdac5c88c271846 0x2dba5c8c45b049e 0x86c21284830b8e 0x1dc25b7c73700ba))) (q (q (w 0x309e1a18c238e16 0x32c63d9881d11ce 0xf74659c83b080d 0x1d5440e878b0f66) (w 0xedc0fc8b630686 0x2fbc40e47558202 0xedc0fc83430eaa 0x16c45d547558202)) (q (w 0x2dbe39b8b6f08ea 0xbec5c04bab8f76 0x20e4472840d0ede 0x53c3848bc30f7e) (w 0x11ec3c68a271936 0x93c22d8bab0a06 0x7e45c8828b0d42 0x295a5d5c3b706d6)))) (q (q (q (w 0xdc252bcbab1722 0x22642d88553195e 0x1efc3d98a27104e 0x1c2440d881d1936) (w 0x4043aa8b630686 0x1d0c22d83b714ae 0x2e4414586a1049e 0x1d561b581f90652)) (q (w 0x1ece3ef8b330685 0x1e645c887551899 0x164456786468eab 0x207658281768f7f) (w 0x1b6a413c4510af9 0x1e3438287690562 0x300451e4a578d96 0x2e4665089a49667))) (q (q (w 0x93c3aa8ca3135d 0x2eae23d834908b6 0xef45f7cb7518b1 0x2d6c4d24c9b83de) (w 0x26dc5b789411936 0x154c2d887530eaa 0x1a7c212821b0906 0x2eac39b834906d6)) (q (w 0x2d6e3a1805d0516 0x225c321861918b1 0x2f0c4a088f503de 0x26bc4db814f16de) (w 0xdac22d824f0eaa 0x2d6c23a8bab0692 0x208c613428b8516 0x23c066434991de)))))) (q (q (q (q (q (w 0x172c39b875286d7 0x2d6e2df87528eab 0x2aca5b7c8f50ff9 0x56464c4bab87f6) (w 0x2f0e194845b049e 0x2f6e1e0810f17b5 0x93c5bd85451785 0x93c5ff4b7b8652)) (q (w 0x309e39b8c2e9787 0xf9c5ee4b7b96f6 0x23a44148881185f 0x282c218856510f6) (w 0x326e3848757147a 0x32ca5f4cc2d17d1 0x239c47483e703d2 0x326c5f483b70ee2))) (q (q (w 0x93c5bd8475184e 0x304c1a04b7b8e6a 0xf040ee8bce97d3 0x1b9410b8c569827) (w 0xcf427c82e90e26 0x297c35e82cb0762 0x1db43b8863f0ef2 0x239444b88f911b2)) (q (w 0x223447a88df113e 0x25c462388851112 0x1d52444c7570a8a 0x11ec3c2488d8712) (w 0xe8c3994785884a 0x186444443a5874a 0x25c62e987529113 0xca41f381e91725)))) (q (q (q (w 0x93c1c389d3076e 0x2b8a5c9cc2d0516 0x1514440861b03d2 0x1d4c50d85bf144e) (w 0x2dec6168b930eaa 0x2dee145845b0e86 0x64a5c9c39b07a9 0x309e2e983890142)) (q (w 0x163a616c3090819 0x311e1ba8bf597ea 0x1e145bb817d0f15 0xe2413482b705e2) (w 0x86c39b87550aa6 0x1a8402e84250e86 0x11ec14585bf0c7a 0x2dee3c68b7a96ef))) (q (q (w 0x315e1c087390ea5 0xe2413482db0f49 0x5a402e821b049e 0x1e964dd89b512ba) (w 0x23ec43d8a670ac9 0x227444c889f11d2 0x18841f781e90c86 0x1e943a987351366)) (q (w 0x16fc62b89bb1356 0x16fc62b878d0522 0x1ccc1938bfe8f4b 0x2ddc3c289bb02fa) (w 0x26b439b87550aa6 0x11ec62b89b70f4a 0x86c12784750b7e 0x17421287430d12))))) (q (q (q (q (w 0x2dec145863d0d3e 0xe1c5c889ae82fb 0xa2c22d824f0702 0x31623c2c17d16f6) (w 0x1d544d6845b0806 0x26bc3a1828b0f0a 0x2dec1488b7b02fa 0x31146488c0a8523)) (q (w 0xea4366842b06c2 0x21e43b8876d0aca 0x22140ea88f511ca 0x22043ab8bd70fb6) (w 0x86c553845b0a8a 0x174c39c842500ba 0xf3463747a598ae 0x1a7c3d28b7e90f7))) (q (q (w 0xa2c3a182910f0a 0x1d545c6878d02fa 0x1e9614587430f0a 0x1e9422d824f0739) (w 0x1e143aa817d141a 0x31521cec28b0e86 0x64134824105da 0xd841ab835b066a)) (q (w 0x289a120c7390436 0x21f42b28545170a 0x1a0c475842b11be 0x1c1436686db0eea) (w 0xc9c395834f0f16 0x91452b43618752 0x1d5400c855f0e66 0x21f639c8aa706ba)))) (q (q (q (w 0x23dc5588a83144d 0x1dd447388e9110e 0x924622878d0d9a 0xd7443e800908a6) (w 0xbb4178826306c2 0x1a7c22d824f055a 0xea426687390eaa 0x140c3d28241073a)) (q (w 0x120c26784c30a12 0x2a9c0be8c570ba6 0x1e14148828b0436 0x1d0c212805d0d42) (w 0x23a40f9882a86c3 0x1e345138b7d1296 0x7cc30d8ae28d3f 0x1a7c2a2840312ae))) (q (q (w 0xe741b08c710f1a 0x140c3d282410752 0x174c24184cf0986 0x1e141488aa718ae) (w 0x116c3a1821b02fa 0xa2c350805d084a 0xf5c15883da82fb 0xa2e56d83428483)) (q (w 0xa462058b0306e5 0x19fa1b0ca7f02e5 0x315a1cec68309d2 0x217424c43d78ba2) (w 0x133e3cb8a3287b7 0x30dc2b245d182fa 0x103234fc4310eea 0x154c2c046e38dc6))))))))) (q (q (q (q (q (q (q (q (w 0xef40f6840c8f0b 0x20ae47a88a88f4b 0x2bfa2e8c78d0ba1 0xf04621485d8c5a) (w 0x227639b8c5090fb 0x239e39b85b10ea5 0x51c4aecc8b1909 0x2c5a4d6c3e91357)) (q (w 0x23ca0cbc1970332 0x14ec25941999056 0x237c47c49af8b6a 0x1d0c33286a89367) (w 0x2a9e5ec849c94af 0x1682558cb2d1159 0x18c42d04b2d8c66 0x156c2d34b778ab2))) (q (q (w 0x16ac32685a696f7 0x298c56585668c9b 0x1ec03a890c96fb 0xf241e882bc921b) (w 0x5c665381708793 0x2c5a1e8cc630ee1 0x1a5a5c8c6df0dc2 0x14ec25d4bd98e1a)) (q (w 0x315653c849898a3 0x163a631c0510321 0x15142308aa31596 0x22b646f88ac98df) (w 0x22e2572cae511e5 0x2b2447949b39366 0x22ee46988ba91e7 0x2e7245acb6f1169)))) (q (q (q (w 0x2d40cb4ac9812e 0x2dbe43c8564816b 0x322e33b8ab10ee5 0x632457c8d3115d) (w 0x1d4a648c191005a 0x32863a18c9b8e6a 0x328e127845b0d51 0x163a653c5430b1d)) (q (w 0xbc1ab4bd997b2 0x1641344caf805a 0x20ac442426985e2 0x1184218858f0ce6) (w 0x14c354482b8cc2 0x32ce0978580910b 0x32d62b28c370ed9 0x32de38c872f06b1))) (q (q (w 0x32e638c872f06b9 0x32ee39f85531965 0x1265ec4ef0165 0x1d1c35247af8f5e) (w 0x330631885a2997f 0x1aa2661c6350b45 0x1272662c6650e96 0xad41ec4cc780f2)) (q (w 0x332e33086949993 0xd72666c4790971 0x18d4552485990b2 0x240038166999f) (w 0x334e3c98a4e99a3 0x210a66ac6570325 0x150406a4843908a 0x1184330869699af))))) (q (q (q (q (w 0x21745d8858c99b3 0x12e266dc7570c5a 0x3c0b14cdd8a76 0x237c45c416382ca) (w 0x22e633286a282cb 0x160246fc54516f9 0x21143f64b7d8062 0x337e3ab877a8fdb)) (q (w 0x2172670c47919b9 0xef44a8485d8eae 0x339619a816699c7 0x339e01982d30491) (w 0x339a134c21b04d1 0x86c1364ce78432 0x9ae10d826a84db 0x1da219cc21d0671))) (q (q (w 0x1b1c37947698d96 0x121e21284868de7 0x199a242c4250909 0x109424146678852) (w 0x157e213855e8907 0x114a22cc42308b1 0x108c22a44538846 0x115e211845688ab)) (q (w 0x9ba2d4c5b50b51 0x1b1436d426f8436 0x92610c82488db7 0x92a123c219048d) (w 0x864126424b8432 0x3ae1d180ea849b 0x32ea1d1c74511cd 0x1af436a48e78b66)))) (q (q (q (w 0x97e109825e8dab 0x10f22a8c41f0aa1 0x1074236443d8836 0x11ae20e846a88db) (w 0x1b9a118c2110461 0x106c21d46e78d7e 0x1b9635f86e48877 0x8ca331c6c10cc5)) (q (w 0x84411a42338422 0x2d5e1bc8b56846b 0x2e8265dc08d1699 0x1cec62f4ba18e76) (w 0x32ce39f8cb298bf 0x2c9266cc6af19b1 0x43c43e4b258b76 0x21f60f089ac821f))) (q (q (w 0x2e424d6c4d11631 0x1ce45f14b198d7e 0x2a7e4df8a9e9723 0x12343c2110d0d) (w 0x1e8c00247ad8f5a 0x163d580048f47 0xaaa015c7b70055 0x202c15547ab9012)) (q (w 0xe5641983948557 0x13023dbc8610981 0x219c260480990c6 0x20ce43484c09017) (w 0x1542260c86b0981 0x22442f1455190ee 0x178e44985e290c3 0x198a431c8a30cc5)))))) (q (q (q (q (q (w 0x22943314867914e 0x21a646b87128cc7 0x1c4a435c8db0e25 0x23d43f4471391b2) (w 0x218647488608fd3 0x1f32434c8e910d1 0x234c01547cd91a6 0x1f7e44f87de8057)) (q (w 0x178a3f5c89f0fd5 0x21143f345e3913e 0xe5642283948fcf 0x1eda3d5c8e10f55) (w 0x238c3d147b791c2 0xaae47182aa8f47 0x1f12404c8e31011 0x23743e847c591ba))) (q (q (w 0x1fc646e87f08fa3 0x213a422c8dd1091 0x2374460484991ba 0x218e46e8862909f) (w 0x202a002c8cd0009 0x22543e3480b919a 0x1f2e44a87ca8f8f 0x212a3eac8950fa9)) (q (w 0x2254428484b912a 0x21ce44a887290a3 0x20ca3d6c8950f59 0x20dc3fa4833912a) (w 0x1fee41b87fa8feb 0x20623e4c8370f91 0x132c00c4819906e 0x109e21380188997)))) (q (q (q (w 0x62211c4230031 0x109400c483793e2 0x10a62148018884b 0x62262c4c50031) (w 0x264400c44d189a2 0x22464f3801890ef 0x62449c9d70031 0x26fc00c489593b6)) (q (w 0x228e4fc8018913f 0x62452c9df0031 0x249c00c48a793d6 0x23364f180189183) (w 0x62469c9a90031 0x251400c48d79216 0x5e00b84d48033 0x135246cc96909a9))) (q (q (w 0x4c26a400d801a 0x13564c088d88027 0x3aa333c21f0ccd 0x25fc41b40eb843a) (w 0x10a610f8428906f 0x198a433c21710cd 0x85c4314663842e 0x21de4ad887690c7)) (q (w 0x224a448c97b1121 0x25bc44a489392da 0x227e4b1889e912b 0x2292451c9891145) (w 0x25f445348a592e6 0x230648e88c0914f 0x234a466c9771199 0x240c46b48d392be))))) (q (q (q (q (w 0x6649e801891af 0x2a7a46cc71f1359 0x1abc41548db92c6 0x23760458ce09057) (w 0x14ec470c4450975 0x2164017824891c7 0x5c4fa48e986ba 0x23d6524800d0026)) (q (w 0x240e29d84490975 0x242e1f3815906dd 0x23f4493c83106dd 0xccc36c83d8927b) (w 0x32e41ab835d0cfe 0x9324a2c23d0e7a 0x99465d82a1059a 0x21641ec835a849b))) (q (q (w 0x2c5a395c72b0eca 0x19cc35e82c709be 0x10c4505495f8ce2 0x8ec1ae4969947a) (w 0x1cae38b872a92df 0x25fe1db83bd1281 0x74a4c8c5570845 0x74c05b81cf016a)) (q (w 0xca41458aa0816b 0x2a6453149a987ce 0x26fe0a3836e935b 0x2efa4ebc8470875) (w 0x15b24edc5490a8e 0x40c59f49df8206 0x279e646856c93c7 0x27c608189eb82f2)))) (q (q (q (w 0x2c5a4fccc090939 0x151c11282e50722 0xa24143840d0816 0x2b7c401883d0ace) (w 0x5e43ec87dd094a 0xd5c1108672953f 0x15b42b280f10e1a 0x310a5f1cadf14d2)) (q (w 0x9645e04c09987a 0x50461f425984a6 0xf761ee8418987b 0x22523aec6130eb9) (w 0x9dc1b94c43823e 0x338607f81789977 0x190a674c2571995 0xe409d4ceb8c2a))) (q (q (w 0x5dc1b482868277 0x84c108828299db 0x201c3f08cec99df 0x3dc0a587ae99db) (w 0x33c60bc8177020e 0x33ce0a080f702e5 0x33d603780650f5d 0x190a678ccf319e2)) (q (w 0x184c3ae8cf795a2 0xcbc0a0836e99f3 0x95412888110f5e 0xa24143822b044a) (w 0x33f6198836e99f7 0x33d467d4cff8282 0x184c3214cf599fe 0xa6014856c99f7))))))) (q (q (q (q (q (q (w 0x23d2680c13f02e5 0x1c441b74d038c6e 0x2b7c53e85671a0b 0x51c0b987d90fae) (w 0x1600287d29a0f 0x1f4e0a080f302e5 0xf946768c8318b9 0x10341dc840b07be)) (q (w 0x1f4c4038cef1086 0x95c34b47d38fc2 0x33b403d8a089907 0x342609a857e99db) (w 0x15fa685c46f14e9 0x3cc3d64d0d826e 0x4c00b889e9a1f 0x2ac06a4d11801a))) (q (q (w 0x3456385836c9a27 0x345e03d84310939 0x228a68cc25506e1 0x346e526800d0026) (w 0x3476055809301a9 0x1ed21fac3f50ef9 0x52c61e4d1f80ca 0x251c23a8950987b)) (q (w 0x32ee65d8176928f 0x73a690c27702ed 0x2a5a691c8fd0fda 0x228444b88311556) (w 0x1af4361876e9a4b 0xf1641a83c49a4f 0x15fa41ac6c30ed9 0x1dc2694c1350b5e)))) (q (q (q (w 0x1cfc55b4d2b8eb6 0x17f430288f4956f 0x154c2d7857f1a16 0x1dea696c73f026a) (w 0x1592697c2df05c6 0x34ba698c41f0836 0x34ce16f82dd1a2a 0x34d618687ab1025)) (q (w 0x21b269bc0270ced 0x21b629287b78f6e 0x34e63a584750b41 0x30c269dc02702f1) (w 0x327a69ec41d0836 0x1b943bd4d3f80f6 0x350e38786969a83 0x351616f82dd06e5))) (q (q (w 0xdb26a3c22b0509 0x1af441a4d4985be 0x84c1088284906b 0x353616187749a97) (w 0x10dc5914d4f8da2 0xebc6954d518d9e 0xd9e1b388d49aa7 0x1b3c26c8c6b0ed9)) (q (w 0x1600281169aab 0x1a5a6abc1e30c85 0xb746654d598096 0x41c0bc4d5b85c6) (w 0x10dc4ed4d5d80de 0x357e69885670ada 0x356269dc06f1a75 0x19843374d598092))))) (q (q (q (q (w 0x34de1158d369ac3 0x358e36186bf0ef1 0x1ba46b2c4750d45 0x35a62a985829acf) (w 0x1de26b5c53f0969 0x35b630e864709f2 0x35be36882c30edd 0x34a26b8c3e3080d)) (q (w 0x1dba694c73f0aa6 0x3640024c6b98d6 0x35d627d86469ae7 0x5e26bbc03b0845) (w 0xf842034d7980f6 0xb840e64d7b875e 0x148c24e41cd85be 0x1b445ea8d6e85c3))) (q (q (w 0x35be12b828497ab 0x159a6bec0250509 0x6c206fc0f701be 0xb1c6a641b18396) (w 0x3536374878a8397 0x35fe115806f0511 0x36062a985af15dd 0x102a6c1c3eb0815)) (q (w 0x1246b94d8587ce 0x33bc143817702f2 0x286c6948a0a99df 0x1f7c0b94d7392ae) (w 0x362664a82889b0f 0x362e3a486e90d55 0x34426bbc2191aed 0x30fc4384d11939e)))) (q (q (q (w 0x1d46af852501ee 0x2c8a438cd3100ca 0x1db2591c4d909b6 0x21942b285df0cda) (w 0x37c0248c3f13b6 0x21c40bb8289050e 0x13dc6988d5d106a 0x177e30e877c81bf)) (q (w 0x29c29287c910e9 0x1b0433740a789ba 0x1d7c3bd47c98d7a 0x363e0a383709b1b) (w 0x36462c084e70c15 0x1092054c0a9018d 0x136c53240c7802e 0x33cc5df4d9389b2))) (q (q (w 0x2efe6ae8ceb1a3e 0x365641988c70da9 0x2f026cbc8d10dc9 0x35ec6ae8d1f19e6) (w 0xc0c17e88430fc2 0x364c27b8b169b33 0x19243218ceb1aa6 0x366444188a111e2)) (q (w 0x2f026ccc30305fa 0x33cc1f58d9b8776 0x10346bd8d5d1a3e 0x228442187e10816) (w 0xebc6b84d9d8c86 0xbf4181880e9ae3 0x3400988a49b3f 0x12726d0ca23002e)))))) (q (q (q (q (q (w 0x1df25d9c6471766 0x28626d1c8391556 0x291c4c18d2d1b32 0x36408b4da593e6) (w 0x27e40bb81791a76 0x3694504807b1a2e 0x22843f0833b034e 0x367c3ea889b123e)) (q (w 0x192444c8a851aa6 0x35ea69dc983148e 0x369e58b8d53159a 0x36ae28f8da98c2a) (w 0x210c3f381b1080d 0x1b3c26e877511e2 0xfac6d341b1877a 0x20f4206840b0776))) (q (q (w 0xaaa5dfcbbf094a 0x2bcc43788eb1aa6 0x1bc03a88710a4a 0x16ac39686a290e3) (w 0x35c26d6c4750dd2 0xa1a6d7cd53159a 0x2ff26d8c40b173e 0x210c5284db38752)) (q (w 0xe526dac3bd1142 0xaac47883df065e 0x1d642f0886f0ee2 0x13dc0d88da70a4a) (w 0x25541de8db50c92 0x291c4c18a091b4a 0xc245278a2513e6 0x25520d8c30305fa)))) (q (q (q (w 0x34ee3248d3b1b6a 0xda462e8d47187d 0x347c0bb83df0282 0x210c3f08807080e) (w 0x36aa6a3c77111e2 0xc0c0d88d3b09ee 0x27cc523898305fa 0x28ec51289d1149e)) (q (w 0x286467987ac8363 0xf941dd8d2d101e 0x347c6bf89551aa6 0x1f4c542840b081a) (w 0x226442187e1100e 0x27cc52389831142 0x369c1288d8e9a77 0x1dd438587590da2))) (q (q (w 0x29a45428d550ee2 0x103441c883b14fa 0x20ec6c24d5589ee 0x192427b8bbf1aa2) (w 0x8846c48d1e977f 0x3dc0838357187e 0x31744388a9f01e2 0x12945e280de90e3)) (q (w 0x20ec41e8adf150a 0x12f443883e50816 0x25546968a19177e 0xea41d783bd0776) (w 0x34ec32484f71aaa 0x27cc52389831412 0x33ba06fca25149e 0x10c43f088070fa6))))) (q (q (q (q (w 0x19244fc88a1086a 0xf946d8443580f6 0xeec6d484bd84a2 0x10d427b851f1aaa) (w 0xcec0d880df00f6 0x28ec4f98a471306 0x5a4138838d13a2 0x20f42528c9e81bf)) (q (w 0x282221ac4070363 0x36d44aa8da51a7e 0x1f4e32188a10fc2 0x1f4c69d8ced0815) (w 0x37c32188a11086 0x27445128a3b149e 0x1bc69b802a81bf 0x30fc26c84dd0456))) (q (q (w 0x2b9c67f8d1f0c92 0x23bc41887e1115a 0x1db447888eb11da 0xc0c62e8b170d9e) (w 0x1b3c260402b85fa 0x2a145e2876d19ea 0x20e441d883d14fa 0x1874309802b0816)) (q (w 0xae6d783e90eae 0x1d5c0158cf715fd 0x27cc523898301be 0x1e2a015c9d11476) (w 0x1a8c13480df8e4e 0x1d2c3748d8b1b5a 0x14fc48a426988ea 0x51c418837289bb)))) (q (q (q (w 0x183c32188a107ce 0x11d46c58269049e 0x1ad45218a090f3a 0x9c431e802b0d62) (w 0xae4e88a3b144a 0x23d429a843f0965 0x16842d38637009e 0x11dc2a987491a16)) (q (w 0x1f4e421840684d3 0x101a438cbb50c91 0x151c2b24a9f9b46 0x129441e8406976b) (w 0x12a6254817899db 0x1dfa677caab0efd 0xdba67ac40b1602 0x2c4e53e8aab1626))) (q (q (w 0x1272696c8b5050d 0x293a69bc7dd10b6 0xae0158d3b8f2a 0x22d41424d3f8c42) (w 0x1f2c46786e4916b 0x94438580b90f02 0x2fdc1b7804704ae 0x1fa453e8aab03a6)) (q (w 0xfec0a381770fae 0x33a427f86968173 0x1b9612b86610d62 0x1f2e3218bcd112d) (w 0x2f362d785531a71 0x34a6aac3f9101d 0x34fc3e54d7f8176 0x29fc5fb402b8056)))))))) (q (q (q (q (q (q (q (w 0x12e269fc14702ee 0x14d447a4d8988ea 0x2eec5414d8b8a56 0x15fa6d1cbf71b1f) (w 0x5bc31d80f10bca 0x23f435587e10dd6 0x18f46d18a83049e 0x78c0154da58eee)) (q (w 0x36766cc8d9c8057 0x139c22a4da78c42 0x48c6d4c57f0b02 0x2e645fe4dab8012) (w 0x16c6d581609733 0x154c2d885a50b42 0x282a6d6c7450e72 0x9dc5fb4db58f1a))) (q (q (w 0x9de42188310816 0x190a67bccf714bd 0x29fc67f4db789ee 0x130461f8cf11b73) (w 0x9dc47e4cf190ca 0x1ec3c68a0b1506 0x1ec4e0802b07ce 0x36f637686aa9b77)) (q (w 0x36fe3a287530b36 0x28dc3c68da71479 0x102a6d3c9e512f2 0x357461f4dc18952) (w 0x322a6e1cd1f19e6 0x322e11283bb0da2 0x18846e2c757179d 0x37260098d769b8f)))) (q (q (q (w 0x1604273800d08a9 0x5a46d64dcb8afe 0x286c3108a969b9b 0x1f5c53e8aab0f1a) (w 0x2a5e1f3814702ee 0x30426e7c8311179 0x30842034c11877a 0x187430988329843)) (q (w 0x374e5dd8cfe9ba3 0xdca25ec2fd0979 0x184c4324a7f94fe 0x36e40bb4dd58c3a) (w 0x2a5a6dccc3d187e 0x270a54bc02b1b9a 0xac0b48a971b5a 0x35d40e94a979b76))) (q (q (w 0x1f5c25287e91136 0x31e26bac14702ee 0x5dc05c84a50612 0xfa431081471aea) (w 0x35d63c68a0b0173 0x203c26087591915 0x3dc08387ad0f5e 0x27e44f585190a3e)) (q (w 0x292a6d6c4310d6a 0x351a6e6c3e90f1a 0x12f46d683af0eb6 0x2c343fe44bd8d6a) (w 0x375e1f389aa9a8f 0x85c6a587b90ce5 0x89414442118422 0x213442882ab1b3e))))) (q (q (q (q (w 0x345c24c851908da 0x5dc3ee880310b6 0x10c410883df06d2 0x95412882570d6a) (w 0x36b415384bc842f 0x84635a84310422 0x146428f810719e1 0xa9e67c89f913d6)) (q (w 0x12f652680171a35 0x375c12a82510421 0x102c13986728423 0x217c42b884314d2) (w 0x85c10884211a7a 0x84635a84311bae 0x1e34555877b1495 0x1afc3e48dcd1152))) (q (q (w 0x1ad421882110d86 0x1e3451e42119aea 0x1ee64d583e9042f 0x191c27f8cef112d) (w 0x33c46ea8519176e 0x33e4412842d1b72 0x27944bc8a37054e 0x102a412c3e91402)) (q (w 0xfa441282790362 0x1ee412a878d147a 0x274a0d8c02b0422 0x19ca108c78d1a7e) (w 0x213432f82ab044a 0x146422d846d0d52 0x29a442d8d170932 0xda40bb87d90fba)))) (q (q (q (w 0x95c12786b507e6 0x274c153825504a2 0x95c12a89cb0f1a 0x270460586b50422) (w 0x27244b089bd139a 0xac3a28a970362 0x16c42bf41b19b76 0x1e3450d42118aa6)) (q (w 0x51c52d8176854f 0x6c66dd81b10c1e 0x198412b8d2d0d2d 0x32540bb43698d62) (w 0x142c3c547b9850e 0x25862908648904b 0xc4e18d83130579 0xc6e10e821906b1))) (q (q (w 0x6c601587990361 0x25e609e845b0b55 0x26ae2d5872d0d51 0x296e5f183a918ed) (w 0x2a5e09a81370031 0x31a0d8c1e30361 0x1b6a063c46f08ee 0x32c382835f05aa)) (q (w 0xfa460840cb8376 0x339c0df4bb78eae 0xc540684c9586be 0x32c64a8c71037a) (w 0x21c451833501ce 0x169c25c850f0a22 0x17f425e80c70b42 0x4d46b9858109ce)))))) (q (q (q (q (q (w 0x12242b08553156e 0x14fc526898912ae 0x5dc13d8bbe8197 0x29f42528ae706e6) (w 0x102c41c883d1082 0x286c6ce8d990c2a 0x28f41f381470196 0x245c4fb8a4b130e)) (q (w 0x1d1439c827113a6 0xac3c681b10b76 0x1494439880e8197 0xcbc36786d109f6) (w 0x74c41a876d0c8a 0x1fb45428ae706de 0x23f447b88fb1062 0x368c530821304a2))) (q (q (w 0xfec0a386210eae 0x2f32288c489037b 0x25444a382771b4a 0x368c530825711fa) (w 0x154c31084891286 0x3692439c3fb028e 0x23f42d08a3504ee 0x368c53080c704ae)) (q (w 0x28e44e4843f0bfa 0x14442c0821112f6 0x51c1fd8873026a 0x2adc31087450e72) (w 0x284213bc5530b76 0x14444a3c9c91b4e 0xac0d880cb04ee 0x20e453e836e8197)))) (q (q (q (w 0x3044203870b04ef 0xf9c0a383bd0a23 0x29425dfc78d13a6 0x18845898839077a) (w 0x272264ac3fb028e 0x6f65df8c95037a 0x2c4a5dfc1230849 0x6f264ac3e70c42)) (q (w 0xac0d880cb0912 0x6f62a98ab68197 0x1032221c4430975 0x21c25c4acd959a) (w 0x12da678c47719cf 0x2a5a68dcb2f08b2 0x17f426a4a978246 0x228a00cc019084a))) (q (q (w 0x2c4a696c89f176e 0xbd45f54b1387d2 0x31e217ac6a90d46 0x14fc25c4c79894a) (w 0x2b842b64d3d810e 0x1794295863a9a97 0x5a6bac5a10972 0x36664a88a410bfa)) (q (w 0x95c1b48da31479 0x6446d83091b32 0x35d422d847508de 0x28c2c08211087e) (w 0x9c431e8169152e 0x1d406087450e72 0x662dd81bd0aa6 0x8446b9813510e5))))) (q (q (q (q (w 0x11dc2d3804f1aea 0x1d1439c863d0032 0x154c2b085bb0912 0x21ce33387328033) (w 0x182c23a84d311b2 0x1604108843f1aea 0x34b400a83350246 0x1d1439c863d0146)) (q (w 0x69c2dd81bd0aa6 0x134c2f7887291b3 0x84431d86ab069a 0x12e46ba852b0df2) (w 0x16842d3804f00b2 0x5a400c88d908ee 0x1d1439c82710c7a 0x1e342a980c10b76))) (q (q (w 0x199e36486668033 0x12c2439c0a31a35 0x14ac46cc4b90062 0x169c2d185590c76) (w 0x21ce439800902c2 0xc241b480b91489 0x95c6d140b980ea 0x236e4e989cb06d3)) (q (w 0x2e622d84750172 0x14ac54bc4590961 0x168c2ac863b0986 0x1c68d804f0b4e) (w 0x1e344a380b910e6 0x1d14138863d02d2 0x6c400c80c10b76 0x102a00cc0cb0056)))) (q (q (q (w 0x2e61f48b131072 0xa42065c96b050d 0x48c2c0487384ae 0x25ae12b8db0928f) (w 0x34b63218ae10acd 0x1d1439c80190ea5 0x6601581b10b76 0xa420d8c04f0965)) (q (w 0x17a43b44d7387ce 0x36662ad84269aeb 0x190c568cad10ef1 0x36963ab87789b3b) (w 0x78c01587990031 0x369e05781c68033 0x375a6d6c78d0055 0x1ec0fc8db984ae))) (q (q (w 0x4d4638835a9b77 0x2e43eb8d209b9b 0x51c3108da3192a 0x289c00c89c503f2) (w 0xac3cc80191b5a 0xb8603b82e08057 0x146424a84fd0c8d 0x34861808d82992b)) (q (w 0x36b61f28d5b0815 0x10be21786cf0cdd 0x37660a383e706dd 0x191a6edc265053d) (w 0x231a6eec5190c3e 0x10f636a843d1096 0x2b7c367843714c9 0xf9c2884ddf950a))))))) (q (q (q (q (q (q (w 0x36dc3244511828e 0x51c1f381d29b6f 0xf9412d836c9bc3 0x379612e83709bc7) (w 0x203c62e87ad187a 0x1d3e193874e9bcf 0x10326f4c8cb0dcd 0x1b3c65a4deb860e)) (q (w 0x37b631b85a0996b 0x1a8a6f7c2c90461 0x1d246b34df18dd2 0x1ea60a387a89acf) (w 0x37ce21c81070ad9 0x1a8c6fac5d10d49 0x18226fbc7410eee 0x1b52304c60d098e))) (q (q (w 0x922306c7ab1186 0x148c3234df9888a 0x49c1ad4dfb83ee 0x37fe43488f69bfb) (w 0xff61fe82b507fd 0x64a1ffc7370b01 0x1dca700c0970256 0x14c2424e038d9e)) (q (w 0x221602888849c0b 0x1632703c7090b19 0x304a704c643159e 0x23da705c6210eae) (w 0x38363ab8bcb9796 0x2f3a707c3c114be 0x2b7c5fd83c10e12 0x64a708c6431132)))) (q (q (q (w 0x22c2134e13811e 0x169428484849c2b 0x385e3a2855b0b4e 0x38660c6804f0325) (w 0x37e270dc41506ad 0x32e43414df9888e 0x2a1e54387749c3b 0x387e1ae88590491)) (q (w 0x388636c82430cfd 0x388e351817d0d49 0x3112712c6650cfd 0x154c2d34e278cca) (w 0x277e21889de9c53 0x190a715c4610b21 0x19947114be197c2 0x2b6434b4e2d8e86))) (q (q (w 0x16ec23a84b09c5f 0x38ce2dd87529c63 0x38d62e084450af5 0x1dea2d6c5ad164d) (w 0x10c42b649b39366 0x18442a58e089c6f 0x72e0e5840c9c73 0x53c2c74e3b8776)) (q (w 0x38fe33287329c7b 0x1e344fb4e418e6a 0x391619483429c87 0x15fa6c3cd871045) (w 0x1cdc723c57b0072 0x27c60f789f09c93 0x7bc4f3c9e702e5 0x7b45ba4e4b8206))))) (q (q (q (q (w 0x1fb41fd81ce9c9b 0x393e541862111fa 0x1922728c0951739 0xcd46bb4e5383de) (w 0x242a72ac35706b6 0x4040b94e578652 0x396e0fc81729cb3 0x397630c83e91531)) (q (w 0x38f272fc6dd1c59 0xd0a730c41f083a 0x111c2be4b35966a 0x25c4814e638266) (w 0x399646a8b8a9207 0x1a8a6a6c7471a99 0x1d1c3788e6788e2 0xdf411e83569cd3))) (q (q (w 0xedc46a8c029cd7 0x300e210841f0652 0x3592058c0b10349 0x1d2c2d34e6d8e96) (w 0x39c616a82469cdf 0x2bba739c0a1031d 0x10746414aef8e96 0xddc1ab4e758842)) (q (w 0x11142c04e77847a 0x11d429d88d89cf3 0x39f623a84b69cf7 0x223a54bc8d9152d) (w 0xe243a94e7f924e 0x3a0e3de88b29d03 0x3a162d285090b4d 0x3a1e3a285b10b49)))) (q (q (q (w 0xf9c0a38d250c85 0x7540e34e8983f2 0x3a361c0835a9d17 0x20a24dfc329137d) (w 0x139c2c04e8f90d2 0xc841514e918afe 0x36466c8857e9d27 0x29d274ac2fb053d)) (q (w 0x1e444de4e9788f6 0x3a6e31c8e869d33 0x101a73ac6b31ce9 0xc242054e9d84ee) (w 0x3a8623a8b2e9d3f 0x32aa746c7391d19 0x3a8e1f38cab876e 0x3a963ab8dff178d))) (q (q (w 0x27ca753c32910d1 0xfec4df4ea98f2e 0x107c1948712937f 0x5da389c7570842) (w 0x16c2d24eab83c2 0x11f42d14ead8b42 0xf9c0f4840a9d5f 0x154c2d88eac9d63)) (q (w 0xedc74c4eb38e8a 0x1ef43898a7313ee 0x4242b488831686 0x20ba389c41b083e) (w 0xf9c0e78e998fd6 0x26f275ac1471bb2 0x15640094eb78f32 0x2cbc2d385a30a0a)))))) (q (q (q (q (q (w 0x1643a285bb0972 0x1642d34eb980a2 0x3af65e389bc9d77 0x3af275fc6e91bed) (w 0x2f5c5f988fb0f32 0x390c20f841d0c32 0x5da760c9dd1d7b 0x95c5944ec380ee)) (q (w 0x3b1e30c8bc69d8b 0xa8a740c5d31d01 0x39e2764c0890706 0x14ac25d4e798e76) (w 0x15fa766c4591d97 0x190a767c5f30bd6 0x11e425b4ed183aa 0x73c74c836e9da7))) (q (q (w 0x3a66299865c839f 0x3b5629984410965 0xf9c76bc1e1080d 0xcd42ad80ee9db3) (w 0x9ba76dc15d0236 0x3b7615282a10622 0x2d262d48b490025 0x298276fc5570afd)) (q (w 0x57c7574ee19556 0x2d22771c6331d5f 0x22c0af84771daa 0x3b562ab8e789693) (w 0x1a0a772c3a90385 0x1840c54ee78cca 0x2cd659a85689dd3 0x12e2601c7571805)))) (q (q (q (w 0x11d43554eeb8142 0xfa41b74eed8e96 0x3bc62ac8eac9ddf 0x24946988acb1cc1) (w 0x3ae417a4ef393b2 0x263c00c866514ae 0x3aa44f089ef06fe 0x664ee84750e8a)) (q (w 0x1aa277ac55b15dd 0x11d43a282f51d72 0x3bde569877e9d73 0x3ae277cc13d06dd) (w 0xda44f44efb8cca 0xdfc00c89f7131e 0x315c3a9878d124a 0x161c75489e10e72))) (q (q (w 0x26f200cc5bb0e8a 0x1e343cc89f71806 0x6600c8c03934e 0x108420f86191d49) (w 0x390c1948ea913c2 0x3bca721c01913ba 0x644ee85d30b8e 0x3bce05088e89d4b)) (q (w 0x63c39187251cf2 0x4f462b8381025e 0x2ebc7308593124a 0x100c5e389d911f2) (w 0x3a943c689f70c32 0x107472189a70e72 0x277475489e1083e 0x300a00cceb70032))))) (q (q (q (w 0x2784760874518ae 0x16fc76045939d52 0x164e75489e10b26 0x352601c57706b9) (w 0x2782721c539015e 0x2762730cea91d7a 0x269c1c587130746 0x39844ee8593124a)) (q (w 0x1f5408b47138f32 0x102c0bc83bd1b3e 0x210c3f08d71080e 0xc00089ed12ca) (w 0x1dec72f89e88003 0x275445e88fd1cea 0x1e644de83e90032 0xac3c689f70eae))) (w 0x3aa44f082710e26 0xe2c989251cc2 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,589390162705386814577383923789896916082696),(1,237511222255657),(2,1703885830509216145507382959587332),(6,1053962173398220933),(9,1053962173398220935),(11,1053962173398220947),(12,16711753795),(20,1531270605033340933),(21,8412530502476195242009),(47,64987179143083960426365063),(83,24483625863555102978187268),(84,370271745889421828350556932640439307141124),(88,544759511306622050728527675525),(90,3189150858733424164177580376735061221264506897),(92,4685896368824548327446),(99,579421832775745762476176982148),(101,13023869716791220813832),(111,9408947493957323702462),(117,12081062043),(135,67075913981981),(157,7822306782151550607506),(177,14362542231),(178,3449191),(184,25692699076967891776733192),(190,1121523314164293729),(203,2150128559605231334346751276720155),(204,3137893),(210,66498963579883003948712076),(216,65289669010057028514799751),(222,7969961830873889677445),(229,14020966683638172590112),(230,10551758312384275628054),(231,3468267136524231065622),(264,9187577547977144311956),(267,136904499511396),(280,10773132750418941878276),(281,10773348923201055662084),(282,10773348927599370608644),(288,105565801316508),(291,810742502202318980),(292,1026915284316102788),(293,1026919682362613892),(294,4685801179856761649532260978843780),(300,17614360195764927671581866039235985412),(303,10847144907794660253702),(308,77078171558388901132968071),(309,126455515512999),(310,126455112851590),(311,126455515504774),(315,176475777417238),(325,1400652473018236948),(328,2398355979149968146454),(339,136903425769556),(341,14499618255385133416482),(368,99135754568056224505602065),(378,9076838540037124849798),(393,1053948428160475298),(395,70729281728435107755532450),(397,1098981675520925859),(412,102266662445202),(420,235299515310100),(427,846777897163456660),(432,1400637077976170516),(435,15237560097920201842711),(436,572013784034779161),(437,62870046267194771252543621),(458,130870721258093759498174490),(462,1099004218328064164),(463,1441221704109391904),(465,136903627808952),(466,9076897086833086128283),(482,117268165960611931365933084),(484,8633945525139679756445),(488,549485889286799380),(491,1121531562246447257),(493,10957834394281592782856),(494,7121289990348714803263),(506,1720444884831944763),(510,17047224511),(511,9187451443338951557268),(513,4685909891720541683777),(529,887298196832829572),(530,896305396087570564),(531,950348591616016516),(532,124804368744580),(535,13134550210374361784393),(538,2398355985746635202568),(541,11953868503918762827780),(542,32946918275626545650696196),(545,7969930301278451204229),(553,954875284611965060),(554,1026932878649892996),(555,1026937276696404100),(556,1026937276964839556),(565,12027736546106405347334),(566,12027736550504854511622),(577,963883583378350214),(578,1035941177416278150),(579,1035945575865442438),(587,2531609),(594,3449113),(596,1445673074249859080),(606,1144034165945630846),(608,15053020595190753755202),(610,923326993851793540),(613,932334193106534532),(615,139654687866976),(616,986377388634980484),(618,119860593524899),(622,136353469243408),(648,292766963275636761),(680,14757800630218742456338),(687,981902380739747986),(689,208915397189701),(702,990910679573102740),(706,170428463489046),(713,16711360579),(721,999917878962077846),(724,1013428127551529110),(726,9003024538847128756372),(744,1121523314164293758),(751,14093884496543492988990),(753,15827855906080488570906),(772,123160135106716),(774,269902968788123807803653849122),(806,74357239909522245437104278),(817,1819510331262394434),(819,15436906723),(829,8781681617762845589669),(832,129757741613220),(835,3456788386828941772213592664506104151971774468),(847,3984951630218375274556),(874,1639370194458083372),(877,130307430383788),(881,19647258394216945212899348),(882,1612345298226110505),(883,1648386740299874350),(889,1144045712428351662),(905,136901278629955),(910,6936804533563372576901),(917,77078282130749907755303060),(935,9002839869811593732117),(938,1121531561441165465),(942,1720444883154198590),(948,139654822838458),(962,9002984003701568995476),(975,14351864145614343290884),(976,1121526064957112484),(977,14499438098204019703812),(978,1441187618107924505),(979,19647332181193240051105812),(980,170428664692761),(981,14352044302795457003554),(982,14942159955973048942596),(983,15089733908562725355524),(984,7748447747163028619411),(985,1265544484197122068),(986,1261025489527570439),(987,12433582936723997425730),(988,257506036793998641153001570312),(989,16712032382),(990,3547445),(991,29319919505397767626555414),(994,3252489),(995,3318029),(996,1603340298196131908),(997,69825498693664),(998,3481873),(1000,3252501),(1001,1950094376940568608),(1005,4685909891720340357152),(1007,3514649),(1008,3547417),(1009,3416349),(1011,3547421),(1012,3383583),(1013,3514655),(1014,3547423),(1016,3252517),(1018,3350821),(1021,3350823),(1024,3210116292387652419604),(1025,3481897),(1027,3547433),(1028,14499618272979467206722),(1029,14794766178158820032578),(1030,101716705206406),(1031,14905446625006743552034),(1032,15089914065743839068194),(1036,3350833),(1038,1481701871268839432),(1039,25503309946),(1042,77078245480477032680317118),(1043,8449599696438547349637),(1045,255046176679849925894545375254),(1048,3547447),(1049,14942340130748496445506),(1050,3113067),(1051,80273342496875),(1057,3547457),(1058,3252549),(1060,3252551),(1061,3318085),(1063,3252585),(1064,3318087),(1068,9002839869819446468756),(1069,3481929),(1070,210015244443713),(1072,15385134048311459332122),(1073,1787985133870800962),(1074,14610298737421724516418),(1075,1837524729771876418),(1076,1878068121400131634),(1077,1945622115810689074),(1078,262470492148165809933201719312),(1080,31435650338658765257310216),(1081,31132238211055851418157078),(1083,756685010740740136),(1085,8633945525140149616802),(1086,571992889354297352),(1088,139654687866944),(1090,1108012517093875847),(1092,38387158345452511361024053),(1094,1121531561441042585),(1096,1026900988382969956),(1097,900800198816596040),(1098,954843394345042004),(1102,1121531561441304760),(1103,864771401797632064),(1105,1143994578694602878),(1106,963850593599782998),(1107,1035908187637710950),(1109,4685765756189017423904),(1110,3449189),(1111,3481957),(1114,13245230641827243393032),(1116,1108016365720871110),(1117,3481959),(1120,684627416702812184),(1126,1008886589873487968),(1129,810728206269186100),(1130,1860053722890649650),(1131,657604719426961424),(1132,972891882211819653),(1133,76775275912547318051971097),(1134,8523409190730717143175),(1135,423386199433068564),(1136,8449581680390435315848),(1137,8449622214436684636296),(1139,968391031027835033),(1140,604183654732200676539210301577),(1145,3137877),(1146,136354073264332),(1153,8449622214435878936709),(1157,170430141308978),(1158,900799093062967305),(1165,1396185707835727910),(1167,3449161),(1171,238048428572694),(1182,210560637878294),(1186,69218087551423673300910228),(1187,73752444949314404689027219),(1196,186926976639044),(1198,2287567419519688425480),(1199,3969674219586581375372662935562599130225475618),(1200,1585320400316006417),(1204,9371972920119111884869),(1205,257522660409570153030435995656),(1207,73751264213560905203613829),(1208,9187586568369598824601),(1212,9076798001593969074199),(1215,98966516015165),(1221,101715093651496),(1224,7859263343234412232836),(1236,391848905736101908),(1237,74357461301979076122427542),(1238,4685896380921659506710),(1239,8302003217603390636168),(1241,1616862093402554430),(1247,170432825565209),(1259,14315051745353585434628),(1261,2150145892881844370974053398265860),(1263,12544240880419002884121),(1265,29319587432472643843104793),(1267,3136252754899148914708),(1269,3136252754899148898312),(1272,3579051193653321211912),(1274,136349240836228),(1276,31435650338658765123092488),(1320,175926223011869),(1321,12618036868861838114889),(1322,12618036870511105556559),(1323,1121523316177813670),(1324,2892057),(1325,126037305911852930515509316),(1326,3579091706258489786388),(1327,210015244501054),(1328,25636626526),(1329,1540282755446382614),(1330,1711554782625964100),(1331,1720444882952806462),(1332,3416421),(1333,1265563178176659478),(1334,28412966809682178847457288),(1335,436896997308571656),(1336,1540340480477945881),(1337,1387155418501259289),(1338,9408812373322977894598),(1339,3383639),(1340,2810185),(1341,3800452665382795550742),(1342,3383607),(1343,154485544763414),(1344,3136225744846726570006),(1345,25636626529),(1346,3416445),(1347,486442091439161376),(1348,549498534677430304),(1349,4501460470880117825568),(1350,7564052382712138514580),(1351,16020111946448387969286152),(1352,1261055726567235604),(1353,102265387180181),(1354,2810137),(1355,68916741666351189388239046),(1356,1544804497485185046),(1357,9150274186628532019249),(1358,1540282755446104086),(1359,38387896201692564689485856),(1360,170430141284405),(1361,186922815889428),(1362,9408839395470833500310),(1363,12581147876616525348872),(1364,226505905651744),(1365,3383679),(1366,3137917),(1367,73751411787513494880026761),(1368,3121509),(1369,69824827531326),(1370,73752444949314405024301189),(1371,7969952822025367494789),(1372,11363464594523139842073),(1373,101715093749800),(1374,13208364209916567396422),(1375,977386677893398592),(1376,119307279958088),(1377,119302649348120),(1378,119303454654488),(1379,8117540287063797440665),(1380,65289410679057909577621637),(1381,2810197),(1382,1715907196182986784),(1383,2892119),(1384,1589840495638331486),(1385,1724931989905735712),(1386,6863004042621361627236),(1387,3449141),(1388,2941271),(1389,2548021),(1390,13134550210373355077668),(1391,3416405),(1392,2892117),(1393,3579091736498885148704),(1394,3137845),(1395,3514721),(1396,2892097),(1397,2629941),(1398,1873550777608962080),(1399,8523368657784919367830),(1400,101709120864280),(1401,3449173),(1402,1720444884026638419),(1403,210562987049040),(1404,28723593276),(1405,73752592536779443454714057),(1406,8191327264457543041159),(1407,1720444884831944769),(1408,3137857),(1409,2629943),(1410,2695449),(1411,689132662241525788),(1412,9113790554088039424148),(1413,8117540287063462060180),(1414,227053312294950),(1415,1387155418031357977),(1416,136905774579798),(1417,1860056471401144342),(1418,9371635122109512581172),(1419,2150158270771006118241827568320546),(1420,2576140873485644109582156943425570),(1421,9002857885867424587923),(1422,9002970478057333629075),(1423,1445673074249875464),(1424,7933005284632488460420),(1425,15385052987366054699085),(1426,9187446933140509212807),(1427,9003002018649968648340),(1428,4685909891719535009830),(1429,572010485298888736),(1430,74357239914028594649227462),(1431,972890232944377992),(1432,3416373),(1433,7221166761353372383038208198746153),(1434,25692699239116721896177684),(1435,25692699239112873404039188),(1436,119310501748822),(1437,119307279974472),(1438,257522057164249056065618214932),(1439,3579051200253008281620),(1440,1724914395571945504),(1441,3514709),(1442,869295894495002760),(1443,101166412488840),(1444,579425157690738635072842440839),(1445,3383655),(1446,8523224521153614774407),(1447,19647258394216945212899336),(1448,9224371956933029240979),(1449,115465033918152339079282710),(1450,136899399237656),(1451,7969862734086948462728),(1452,869295894495019144),(1453,9187586568370538348697),(1454,1400655222401368096),(1455,227052506890262),(1456,3121461),(1457,549468294953017369),(1458,20737638460),(1459,136903559987286),(1460,96723253011536644953047072),(1461,10330505466592283009046),(1462,74357940935342691024781490),(1463,226505100247108),(1464,7969952819276588228756),(1465,549468294953074717),(1466,69823350931488),(1467,9076811514592278274246),(1468,65289410570967669760229521),(1469,9076770979995400192147),(1470,73752444949314401467441285),(1471,136903559659584),(1472,130855843790957),(1473,70730683680981960566825122),(1474,571992890830897190),(1475,9187433413538822389784),(1476,1396185707835703334),(1477,1855518784765788192),(1478,136903425425472),(1479,7121289990348647751840),(1480,9187509997278986576008),(1481,864795044384964763),(1482,4685765761686709780512),(1483,193520556818497),(1484,571992890965196832),(1485,571992890361135142),(1486,65288783381671362859958405),(1487,2629929),(1488,1031448573777617060),(1489,27918327905),(1490,74357940935341590908985522),(1491,972890232944361608),(1492,972894631259349128),(1493,8523538517),(1494,1121498024121794712),(1495,3449175),(1496,3137879),(1497,257520848090832965900827885576),(1498,186923084324932),(1499,69823350702109),(1500,3449143),(1501,3137847),(1502,4686022485557972975654),(1503,64382642513860942950875268),(1504,2150098843603384418178676142686212),(1505,91817744539698),(1506,3449129),(1507,210015244501057),(1508,208923115077692),(1509,25703694396),(1510,1040453574143418569),(1511,549492487161872416),(1512,169328817643556),(1513,229256362557500),(1514,114861087413600142670274596),(1515,12618144956902162448454),(1516,886468435123296013548869959702),(1517,46732801359901),(1518,170428463489062),(1519,107598235323386771133603881),(1520,4686022487209387999264),(1521,1032498819066746064676133183556),(1522,8523620432),(1523,25569517665),(1524,19647332235247982129479712),(1525,95668787273862),(1526,109413085282471),(1527,9187289232378438254624),(1528,3121495),(1529,3514711),(1530,1400667318371532822),(1531,170432825442329),(1532,89464348029142593159110694),(1533,1531270608053510173),(1534,25502408764),(1535,69825498333222),(1536,107598124629397786098835497),(1537,604180331256179953477579325604),(1538,1589806406750928928),(1539,3579091724402914983968),(1540,46733271146516),(1541,8412616123095850721344),(1542,1099004218328064196),(1543,1540282755446382662),(1544,549474892828114973),(1545,549492487161815069),(1546,19647332235247982129446932),(1547,188572754493472),(1548,170427859386390),(1549,1400671166997774358),(1550,1261083214357930006),(1551,1148555905367113890),(1552,4501491978483175751712),(1553,25501859891),(1554,188569599918102),(1555,9187383865151929393300),(1556,8117414155484147056661),(1557,69825498357798),(1558,11806208974137992675345),(1559,170428664815654),(1560,99135643779503741924089881),(1561,1531279404348096585),(1562,193528073035808),(1563,3121493),(1564,73752924623181822558904340),(1565,1711554781082255380),(1566,14647012050794166018052),(1567,14647012050793696116740),(1568,46733606690841),(1569,64079746868077093224218708),(1570,1121526064957112516),(1571,26297162157932335048474646),(1572,3579091706258489769992),(1573,74357940935341591244529842),(1574,136902083592256),(1575,1860056471401144358),(1576,1013428676904648840),(1577,10330361346455935041553),(1578,12654934849062871531528),(1579,1121531561642467481),(1580,136901278285876),(1581,1855536379099062297),(1582,14610298719827390726178),(1583,1031448573777313925),(1584,170430946590758),(1585,65288783413198209519108231),(1586,549498533872025620),(1587,226506643775508),(1588,1540278906014556182),(1589,114861087431616193937047612),(1590,9002857884217016221747),(1591,3800421139085892173844),(1592,8633927506343123763357),(1593,9371594577066536345673),(1594,1711554781082320956),(1595,229253879201852),(1596,1265547233580154912),(1597,31435650338658765257605152),(1598,756683907134595081),(1599,154487893917728),(1600,3579028655863706583048),(1601,13208337187768711561257),(1602,170428463366169),(1603,864776896871931929),(1604,1720444882952634419),(1605,36876074875914471537483817),(1606,2793753),(1607,10330415389651463372805),(1608,7969822190145161576581),(1609,2810165),(1610,871608923411475773052359835680),(1611,1585320401456832537),(1612,3210102802481169088534),(1613,1121531562515169464),(1614,9187442366312318672921),(1615,153933775577096),(1616,1121523316177961144),(1617,1108012517093335079),(1618,3136315805293932101652),(1619,1540347076876484630),(1620,89464237222577360865640456),(1621,292768064196624416),(1622,9076770979996205047831),(1623,846777897163235461),(1624,229252201357332),(1625,7969952822025031950489),(1626,4501460464282242752580),(1627,1022420481855627428),(1628,1022418282630906004),(1629,767607451451925758543548063766),(1630,1067447680156934276),(1631,1148548762367180966),(1632,8302021240249378193558),(1633,9408852906269715513494),(1634,1040457422433992870),(1635,99135754491495030840434705),(1636,864795044049420444),(1637,13208364209916567396390),(1638,8523368653936024158343),(1639,9408852906269715611798),(1640,14362534021),(1641,16644841598),(1642,68010231787082155549687944),(1643,8301827554674377588872),(1644,13208332683068834390054),(1645,572004986935320598),(1646,1013428676904665224),(1647,210015244632126),(1648,10330320812410021150725),(1649,1035913683047817277),(1650,963869838073323654),(1651,7969930299079226695815),(1652,13208364209916567396393),(1653,193520556793888),(1654,1265547233580253216),(1655,1860056472475123774),(1656,7969961828125110313095),(1657,1261054627055607827),(1658,38387453479834795660148768),(1659,572010485298741280),(1660,572010485097414688),(1661,1585336894333083680),(1662,170428463235091),(1663,170428463259667),(1664,1261025489527668755),(1665,9408956492909435797708),(1666,170429872848918),(1667,382840055334641684),(1668,73752592536779443454517405),(1669,9408812373322977894601),(1670,73752592536779443454517381),(1671,1002751380351690879196421210116),(1672,981897982156210240),(1673,62870636594536924620849285),(1674,170432557203494),(1675,812120101569144593535388164121),(1676,1396143375027191815),(1677,68916741666347340694356100),(1678,62871559003799854209179781),(1679,1261030437799796743),(1680,1441187618040840209),(1681,14130629332913497522198),(1682,1589840493758890006),(1683,25502244924),(1684,8117535783463566090397),(1685,25501859899),(1686,3579091735399373209620),(1687,1720444884831576111),(1688,22817710147),(1689,1720545490481061935),(1690,262462633281657466569179283472),(1691,10367538587771379154952),(1692,8523395679932775022793),(1693,16644579454),(1694,972888033719361671),(1695,571978045544669192),(1696,945896811412547758549509849134),(1697,13208337187766832357414),(1698,170427591024662),(1699,163281637883942),(1700,1396143375564267558),(1701,194069507112980),(1702,1148555359436914878),(1703,208913987674157),(1704,1878058225996832845),(1705,25501900859),(1706,122106193731488467881656354),(1707,193520556818457),(1708,13208337187768711176199),(1709,13208337187768912715823),(1710,10330559509787811454981),(1711,6896281739058409687821725311483908),(1712,13134568226422474448964),(1713,210015244607582),(1714,9076870067985174945993),(1715,1148544913740849353),(1716,9003002018100078477460),(1717,905332389907144840),(1718,115465402853049207104331808),(1719,10920940922624901677064),(1720,1441221704109482016),(1721,292760366608547862),(1722,139654822863034),(1723,108312969494662),(1724,10330505466592283009044),(1725,175926223003680),(1726,89464347758918367367462917),(1727,62871780364736985262334088),(1728,9076838533990817800342),(1729,1441187618108071968),(1730,175926222913568),(1731,1391629878721429524),(1732,8523368657784785150088),(1733,136354073288905),(1734,1720444884026376251),(1735,20871897185),(1736,604182447060917304153515196564),(1737,1711554781082427469),(1738,269902968788186869195566759980),(1739,1837529677708247086),(1740,968389929234120836),(1741,17613609744134619692101479725172572164),(1742,4686022494356415168544),(1743,122105418783587037975224354),(1744,981902380337037398),(1745,69825498234905),(1746,210015244632158),(1747,66498484090639526938181777),(1748,604183655912936430039030988932),(1749,604183655912936430039031259283),(1750,886461786031288140784654999584),(1751,69823350923296),(1752,257511175503540295367743766536),(1753,25502916735),(1754,136902620463176),(1755,193520556695584),(1756,3800322035702082773000),(1757,3800466168484559396889),(1758,1108012515215138982),(1759,616567892562480006419933610135),(1760,19647332181193240051089416),(1761,983009019136208714960434626585),(1762,572010485298724896),(1763,69825498415136),(1764,70730204155725630730969234),(1765,40546200519853740955700543665076764820),(1766,4949487363611482252959311539224733),(1767,2941239),(1768,122408425186410819356295234),(1769,210560637673491),(1770,119688342092277903713206338),(1771,292754868647698440),(1772,170428664791065),(1773,8523188488507969568903),(1774,1585320400450560032),(1775,229254953082957),(1776,10551960984263111942158),(1777,1396172513696170031),(1778,1396172512689307655),(1779,3456759802610970293227335504126470134083764228),(1780,1765480330611507246),(1781,11806208974138261110801),(1782,77078097784923955066978502),(1783,10773389459995748507652),(1784,1148553160413692102),(1785,1531279404347629573),(1786,75264709141078651300274302),(1787,1148554810150936802),(1788,7859218307238809895077),(1789,12986944728737324933137),(1790,73751411801025943633633433),(1791,1724945734069534770),(1792,65289410679069454651039877),(1793,1711434935388708924),(1794,1035941177416278153),(1795,1540298698834763798),(1796,3579091736498884837398),(1797,69825498357789),(1798,25703735356),(1799,572008833883742237),(1800,3579091735397427052573),(1801,65288783381669163501232261),(1802,63778253305456582278062212),(1803,616563660768709041800950734982),(1804,7969822190145161560199),(1805,7121271974300132581524),(1806,73752924488084832814137492),(1807,604183654732200676539210301572),(1808,1099004218327867565),(1809,9187586565073077551201),(1810,1099008066954502308),(1811,1121526065091354820),(1812,9076770979996407218326),(1813,12618036868861838041110),(1814,1121527164602982497),(1815,12654934865557425012774),(1816,9187518998432739565764),(1817,9187586568370538487992),(1818,73752924618709015365042377),(1819,1531279404348022804),(1820,436899197472735254),(1821,1711543784623677472),(1822,1540278906820018201),(1823,75566940623003906559590578),(1824,75567051312475548071641266),(1825,7563957791726800871560),(1826,169328817643540),(1827,9003002018649834406021),(1828,9187469459386929922181),(1829,3579051193653321211926),(1830,571992890830725145),(1831,572010481137696790),(1832,65288783422205409042309253),(1833,1585320400517308441),(1834,73751743860435318383739014),(1835,170430141308981),(1836,10330415389651731947542),(1837,10330613566177009647636),(1838,12655038445049581412374),(1840,16710819907),(1841,8117540287063193264261),(1842,302086991293772141643199561760),(1843,9076870067985174880457),(1844,1148544913740783817),(1845,8449455562006065258644),(1846,1071983720075550921),(1847,8523368657784919343254),(1848,1067452079008948356),(1849,65289410679062857111486612),(1850,1612345296346964009),(1851,8449478083853298245780),(1852,8449581680390569533588),(1853,8523409190731657060485),(1854,8523368657784315347080),(1855,188570405322774),(1856,9187586568369598701721),(1857,2924853),(1858,9076770979996205965462),(1859,9187478466036428849302),(1860,572010485298765849),(1861,8117414155483744403489),(1862,9187325324955051303060),(1863,1400686560898859058),(1864,9002984002601856114836),(1865,828755251309977736),(1866,761199607497687089),(1867,9408879927867479834831),(1868,68010268698602297154412704),(1869,77078208447372349211795606),(1870,2398355985747843219478),(1871,11806208975237504303121),(1872,8523368657784583823496),(1873,35737684983840),(1875,1878068121400131637),(1876,1843267),(1877,1261043631469543432),(1878,9076798002144061571207),(1879,8191327264457945718919),(1880,175928370536496),(1881,1121518367436087431),(1882,3468280647323113177113),(1883,16710656064),(1884,75264266387692935362191528),(1885,74356907868128918665224327),(1887,140204444541154),(1889,10330505461644010897425),(1890,38387195238940657773453353),(1891,1720444883154165825),(1892,7121235938906178003079),(1893,972891332455989384),(1894,564565947730744439868826386564),(1895,9002997515050206584980),(1896,193524851810398),(1897,8523368650087397916807),(1898,8449581680389965119635),(1899,1441187619047702553),(1900,175926223011865),(1901,968373436022988947),(1902,8486331029157569429638),(1903,9003002018649833898131),(1904,27717001310),(1905,8302007728900203028615),(1906,8117288054694580748349),(1907,1099005318040944804),(1908,7969714099905612644361),(1909,7969930299079226892441),(1910,1071983719337238694),(1911,1396185707835703318),(1912,9076798003793396162695),(1913,4949472504704233369552123816214665),(1914,8523368657784314970259),(1915,38387453493361538668937248),(1916,170434436251698),(1917,75264266387694584629633192)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753631,get4 s2753631 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753631 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2aac4658e751a81 0xbf443c82ab1696 0x101c2058d310776 0xc42180011ae2) (w 0x7e43ab87130676 0x1e344de89f707d2 0x27b44b284bf0f32 0x1ec1388ea913c2)) (q (w 0x164c492801913aa 0xca41db8e648003 0x269c1f481f90eae 0x1e341bf89bd13ee) (w 0x108420f83a30f32 0x164c4928ea913c2 0x44c78e6113ba 0x5e40fc8eb68007))) (q (q (w 0x34c444187e10212 0x164c492800313b2 0x235208bcea913c2 0x1d5c20381790e9e) (w 0x26f44fb83e903f2 0x1ce41bf87990f1a 0x108420f8117134e 0x220c3f0884310f2)) (q (w 0x263c00189d91a62 0x27842c989250002 0x124c33941179d52 0x8f40fc89e50c92) (w 0x1e6415289bd0442 0x22bc210841b06fe 0x34c456f889910fe 0x1dc484832100c2)))) (q (q (q (w 0x93c3d489bc897f 0x884152829f070a 0xc8425f89a7161e 0x45c03080771212) (w 0x34c444188310f7a 0x44c7800313b2 0x644ea8593124a 0x19f2000cea913c2)) (q (w 0x44f940038cca 0x6622284b08003 0x101a08bc2210d01 0x186c32144bf83e6) (w 0x1c4e24285a08b27 0x3a4430584cd0bca 0x4bc2d98b268e9f 0x24262ac85a48fab))) (q (q (w 0x1cb43418e710cf9 0x47476a49258e36 0x263e045819092cb 0x269e097873f06b9) (w 0x27560188039031d 0x19fa4ecc4c70c75 0x3bcc0c749dd8dea 0x27a6169824693cb)) (q (w 0x1a0a4f6c6d90cfd 0xedc2034b278aee 0x350654e83709a63 0x4c00680171129) (w 0x12046cc4895942e 0x36663a585a30b4a 0xdc41ef80d91781 0xd6272fc36d1bc6))))) (q (q (q (q (w 0xc5a730c23d0666 0xc44151430f861e 0x14c243431784c6 0x399625884bb0a16) (w 0x360273ac7470d45 0x1d1c3554d818e96 0xfe458b4ea58dd2 0xec1234ea987e6)) (q (w 0xa9417682a09d6f 0x3b063ab8d9c9d7b 0x3b5607e81110f5d 0x3bce2ab81230f61) (w 0x29f40a78a9d06dd 0xd3419c4efd94ee 0x15646f6434d81ca 0xf043b84ded8e92))) (q (q (w 0x365a780c7571dff 0xefc3b84f039022 0x2842e481929e0b 0x2bee2ff8afa9e0f) (w 0xefc1a082c90ee9 0xf52784ca851662 0x11aa1eac2ad056a 0x1e344c34f0b89ea)) (q (w 0x3c3630d8a62930f 0x5644178bf314c5 0x84c5ff4f0f9542 0x25d2109c987042a) (w 0x1012109c2130f2e 0x151470442159072 0x20aa4bac61b03d2 0x2b642c8482b8a8a)))) (q (q (q (w 0x2f3a4c3c46119b2 0x116c2c84ad9877a 0x33b667681729e23 0x3c4e03d846114dd) (w 0x370603a83091b81 0x32ca78ac4610d2d 0x4dc4b74f178b96 0x16bc0de496f8e7e)) (q (w 0x3c662188672837b 0x2ada78dc1db080d 0x14fc25d4f1d8b92 0x331623a8cc49e3f) (w 0x1632790c1e302e5 0x19946b34af595ea 0x3c96398835c9e47 0x1632793c24508a5))) (q (q (w 0x1ec6eb4c25984a 0x3cae0ac83709e53 0x3cb62a985af1cf1 0x3592797c72d1741) (w 0x202c2a84d658cca 0x202e5dd877a8aa3 0x13a42294f3187d2 0x3cd60788c389e67)) (q (w 0x3cde3aa8725134d 0x3ce63ab86190ef1 0x19fc34186d708a5 0x3cf629186489e77) (w 0x16aa6dec2631b79 0x4bc7834f3f827a 0xf1c7304f418416 0x120a730c3770e7a)))))) (q (q (q (q (q (w 0x3d163528f438a16 0x3d1e39d84450b05 0x2b9c2c9c1e30b25 0x3d2e3a187549e93) (w 0x6340c480a10ba9 0x3d36050818a8bab 0x2f5a7a7c1e30c8d 0x2f5e6b684f50e12)) (q (w 0x3d463ab88f10ee1 0x114a77ac15d1de9 0x84c4c14f538076 0x81429e8d1c8427) (w 0x198e21086629307 0x219a431c42110c5 0x1cdc10844218842 0x219e2a98e868423))) (q (q (w 0x1f524b2c5c912c9 0x16f477a47d58e7e 0x238e2e088e29d0f 0x388a46ec5cf11b9) (w 0x1d0c7194e238e86 0x3a6e2a98e9a9deb 0x3a8271ac73b1c69 0x1d0c7204ea18b76)) (q (w 0x240e2e789029c83 0x3cda686c73f1a19 0x1cfc6d54f378702 0x37860f08de09b57) (w 0x348270bc00f1c2d 0x16f45a44d2183ca 0x936003824c9693 0x304268bc6b51a2d)))) (q (q (q (w 0x16bc1344c1183e6 0x373639f8dcc84d3 0x370275ac1e11d69 0x7bc4f14dc183ea) (w 0x2f561608bd493c7 0x1a9e35387210d55 0x36aa355c6b119d1 0x2341264ce98aae)) (q (w 0x12dc01c8d1a849b 0x268404f89149b57 0x268404689f49eab 0x2dee0708b7a9eaf) (w 0x343a5efc66117bd 0x3722687c21301fe 0x35645e04dc9802e 0xd0416f839101b2))) (q (q (w 0x2f741b88283068a 0xca441888070f7a 0xd025e0c21304ae 0x1ef45e082830586) (w 0x2f0612b8329100e 0x356c1748d470505 0x351e35582570d62 0x9c6ac80d90f59)) (q (w 0x29f41a2867306e2 0x1ffc3fe8b3114d2 0x8a433080010652 0x356610982570d62) (w 0x1ef45e0801f0689 0x21aa5e0c0010652 0x1eb421d87590a92 0x257c011848d09be))))) (q (q (q (q (w 0x2f0445986730ce2 0x35641428283008a 0x1b94000880f1096 0x198412b86b10d2e) (w 0x1afc11483291a8e 0x21aa425c2130d56 0x21aa2a7c7610a9e 0x21143ad843b13b6)) (q (w 0x211610984df10ca 0x21ac3cf854713ad 0x212c42287610a9e 0x19c424684df058e) (w 0x45e088b30ce6 0xa0c35586bf0dca 0x1ac434b8285008a 0x1236109866104ae))) (q (q (w 0xe4462e8b1910c5 0x297c3bc82cb05d2 0x218447d88350eda 0x221c5f98a8510d2) (w 0xcc40a980db14c6 0x153e10985450002 0xb2c174839118b9 0x20d43b68a5f0ef2)) (q (w 0x221c5f98a8511f6 0x1e7c231815b0b1e 0x84c00087cf0fa2 0xb2c1c88d548dcb) (w 0x23ec41a876d14be 0x84c4438bf3150a 0x1db41658c5c8ec3 0x235447b88e51ac6)))) (q (q (q (w 0xd941c883f910d2 0x6ac2f147d18426 0x20d419e84c10226 0x23dc47d8a8510d2) (w 0x118421087d10efa 0x1ebc3b0858b08ba 0x56c0a78c3f0f5a 0x6ae10986e50002)) (q (w 0xb2c1c883f90c19 0x23ec41a876d14be 0x298c4438bf3150a 0x10c42a2854f0356) (w 0x6ae109842d0866 0xd943d7842111a9 0x297c231846102a6 0x29dc555858b0b1a))) (q (q (w 0x159a1b2c2130002 0x239443c87710356 0x1514218843306ca 0xfe41658f028357) (w 0x1dc422e84610722 0x297c3bc8d630eda 0x29dc55588ef0b16 0x6ac2b288791686)) (q (w 0xd120d5c2130a8a 0x2a9c2b24365845e 0x3502210c5450862 0x38f22a7ca7d14ee) (w 0x3a0c33945e3952a 0x2a54531460d868a 0x53c63746e582e6 0x1c2c38883d08ec3))))))) (q (q (q (q (q (q (w 0x211663086948fa3 0xbc4748089084d 0x1a4a435c2190e62 0x5d246ac66108c2) (w 0xdf46fe48e9829e 0x57c0ae88a292bf 0x2a56230858e93af 0x2efa53cca791c79)) (q (w 0xcc41b84aa7826e 0x158c2b24bbf82a6 0x366a2b1ca8515be 0x159c2b28771004e) (w 0x2f061098a8515be 0x84c3cf87cf0225 0x8d616082348227 0x632630c12b1c25))) (q (q (w 0x1d3a6a0c15d0236 0x334414d887b04c6 0x63c6c8841309a6 0x2c39f81931c8e) (w 0xf3c3928095000e 0x3c74097823b06ae 0x1d3e1bc896f0e62 0xde4097823b1c35)) (q (w 0x21ec668818890f7 0x4bc04a874f0b66 0x182c2c1474f86f2 0x21ee26284d10846) (w 0x351e310861b144d 0x1e540ee8dc7149d 0x172c1e783a912aa 0x35662918be49aab)))) (q (q (q (w 0x4bc39f886b10f5 0x1e0c399486b8432 0x172c52447838f0e 0x358e04d82a28f0f) (w 0x2b0448a8d59149d 0x1e542e585611583 0xc7c1bc8b8f1ac6 0x2e3c1038ac0971f)) (q (w 0xaf42e585610f2a 0x8dc3c3835b0666 0x1cfc18d812f06ae 0x16423c3c3791aaa) (w 0x98414d4ac1959e 0x172c3c38a308537 0xa8c764886a8f0f 0x8f41e7874f06f2))) (q (q (w 0x104c14b819290d7 0x21ac0508ce88827 0x1e1c209823d0546 0xaf2209c12f06f2) (w 0x134c044830f0536 0x1cc419a8d9110f6 0xf341e383cf043a 0x4bc39f835706ba)) (q (w 0xa6e3c3874f06f2 0xa6c14784150325 0xf363c38379025e 0xd6c72a88e719c9) (w 0xa3c0c78059079a 0x1e1c1bc812f0e7e 0x2245ac428f8536 0x1cc419a85810846))))) (q (q (q (q (w 0xde4097873f06b6 0xa6c10c87870e9e 0xa6c1478413051e 0xa6e1948b9a851f) (w 0x53c0a9815b0225 0x104e1dd8770879b 0x101220ac1f51bd5 0xfa4194827784ee)) (q (w 0x13c02985a289a7 0x1d2c23a8b768e9f 0xfec0ac83728f0f 0x21ee429846a90d7) (w 0x84c3118629162d 0x1c643968582959f 0x2e3e0a48eaa96ef 0x2c620cbc213032d))) (q (q (w 0x84c12c4b198426 0x1e7e109879e84b3 0x276a3d1c2130f45 0x84c3d749db8426) (w 0x2e6e1098c3e8f5f 0x203a3d6c2130f59 0x84c05a480f8426 0x20461098810816b)) (q (w 0x1eaa61fc21318b9 0x84c15547ab8426 0x31761098d5e8557 0x367a58bc213162d) (w 0x84c69a4ce58426 0x35561098dc29a6b 0x30f2002c2130009 0x84c6f34c3d8426)))) (q (q (q (w 0x358e1098e5e9abf 0x3b526cdc2131d51 0xfbc76b42138426 0x24e42d98a249b3f) (w 0x16c42e5892c9b87 0x16fc4954dc39b86 0x4944fa4dc7941a 0x111c25b4de78232)) (q (w 0x1eb43fc825e9bd7 0x384e2f2863a9bfb 0x2c5a70dc7ad101d 0x371a72fc86d060e) (w 0x18845e34dc79b86 0x3aa60848c149d07 0x23f2764c0a10549 0xfbc74187d38fa6))) (q (q (w 0xb343824e8383d2 0x1e7c3e04ed585aa 0x1fca76bc0810f83 0x2912119c2330f5a) (w 0x2332781c7410e86 0x28bc00b800d0026 0x21a419e81129e3b 0x6b433580d90096)) (q (w 0x1db42c58a63004e 0x2ebc2b385650ee2 0x23dc47c8adf150a 0x43ab8ec11e72) (w 0x130219ec6190a8a 0xf7c672466b8f5e 0x12527acc407081a 0x2f727adc51908ba)))))) (q (q (q (q (q (w 0x96c37083f91016 0x3d7611483449017 0xa727afc6cf162d 0x2e0a7b0c2a3005e) (w 0x3d8e3538b838436 0x3d960af874f0315 0xd041a180250465 0x38061bc8e008467)) (q (w 0x1d2c13284810d51 0x2de62de8b789ecf 0x21927b4c0d90225 0x29427b5c6170c22) (w 0xf9c1b78f6d9606 0x3dc6216866a9edf 0x111c09685c90af9 0x1c9c39783a69ee7))) (q (q (w 0xca40a7836e9eeb 0x3de63878c009eef 0x132433e8f530cfd 0x120a264c6c90d8a) (w 0x8a41444f5380a6 0x1a9402e86a29ef7 0x2194424846a9efb 0x1d5c30c81aa9093)) (q (w 0x64407081928357 0x3e0612b8bdc9eff 0x32127c1cb190ef5 0x189c58c4c8584ae) (w 0x5da7c2c77b14be 0x4240ba4f8783be 0x1d1439a8e329f13 0x1cd41d184c89f17)))) (q (q (q (w 0x3acc2a987129f1b 0xb2c42547138e8a 0xca47c0834107e6 0x1ff45a58a7d1662) (w 0x8a43ff8a690ce2 0x29227c7c6b10cc2 0x3e3c1414f918f32 0xa3a7c9c22904ae)) (q (w 0x53c2a74f419e82 0x3e5e0a785909f2b 0x365a43dc7af10f5 0x1c4471e4d979022) (w 0x3adc33e4f9986e2 0x1b141598eb78cfe 0x15344344f9b8d92 0x3e7e0a9858c9f3b))) (q (q (w 0x28ba631c05918c5 0x1b1c7118fa18f2e 0x9c1e64fa38d92 0x38c21243cd8aca) (w 0x53c05c4fa58072 0x164205cc61903f2 0x29227d3c6191cba 0xc844894fa39f46)) (q (w 0x28e456a867e9227 0x1b2436282bb056e 0x3ea63cb8a4895ab 0x12ea7d5c1f51225) (w 0xf9458b4fad8e06 0x28e439e8ad49f5f 0x3ec63c68a4895ab 0x1abc21882e11225))))) (q (q (q (q (w 0x20f42dd891f140e 0x7e405c840b1446 0xfa47d18a4105f6 0x100a170cf91139e) (w 0x244e5118a0708c2 0x3e444e785bf0ba6 0x3ece5178fa31482 0x28e42dd87350991)) (q (w 0x24dc05c82e11446 0x273c51782fb1f66 0x29347d48a171f22 0x294a170ca491f62) (w 0x294e53b8aab14ce 0x2e449b4a679072 0xb842d885cb1446 0x273c17d8fa9145e))) (q (q (w 0x3ec45268a491f22 0x29cc575840485c3 0xbec39c89b7076e 0x3e82575cf91139e) (w 0x1d147d4ca230172 0x3e444e782fb0ea6 0xd946af4fb395d6 0x50412d8a7d1662)) (q (w 0x20e441d83ab0766 0x102c7548a811156 0x290417d89ef0d76 0xca47c889cf1f46) (w 0x26dc51c8fab0212 0x3ecc14a837f0cfe 0x273c36486c515d6 0x51c26942959f22)))) (q (q (q (w 0x273c17d89b7076e 0xe8c7d444d39f22 0xa5450b84d306fe 0xb844e782fb07d2) (w 0x3e445248fb1149a 0xd6c0dd83d8852b 0x4bc56382970326 0x3e4415d82b31e6e)) (q (w 0x1d5439287230e6e 0x2a145fe42bb8712 0xedc269c4051076 0xbec1f482bb136e) (w 0x134a15dcf91139e 0x26dc35dc3b707d2 0x3e444e782fb0e72 0xd7409383d89157))) (q (q (w 0x2eac5114a8186b2 0x285c45587530e8a 0xa5449b83890576 0x3ec45268a4905c2) (w 0x28bc05c802a852b 0xbec49b838b0f2e 0xaee4cf8f91139e 0x12e2170c6b11f25)) (q (w 0x24dc50388ab813a 0x2ca405c845b08c2 0x1c0c3a28a2f1446 0x273c17d87530f2e) (w 0x2bae7d18a411f22 0x1ce457583810575 0xbec51c82e1136e 0x95c15b82b3064a)))))))) (q (q (q (q (q (q (q (w 0x267c7c88fa31482 0x2ca623b8d3c8577 0x156c2a984270992 0x1e5c51780b91446) (w 0xe0449b874d0e66 0x3e6c575803b0696 0xaec39a8c450cfe 0x1b144c086cb04ae)) (q (w 0x29044e782fb0d92 0xacc192899f1f46 0xace14a82b71f22 0xade0fc807b1b61) (w 0x16fc2e98913142d 0x273c7d18a410b96 0x31044db42bb9f22 0x16c47c68a170056))) (q (q (w 0x1d4417d80b91446 0xacc15d8937133e 0xa567c889cf052a 0xa542dd80b91445) (w 0x273c17d82bb126e 0x2e67d082b31f22 0x292214ac73b0cfd 0xeec58b40b98172)) (q (w 0x22aa15dc3af0567 0x210c75843258b7a 0x1d363e0807e8d97 0x1f06234815b17b1) (w 0x2e605c8fb11499 0x1db2455c1f90815 0x95c1b649138eb2 0x2d2c6a1836c9303)))) (q (q (q (w 0x1c941ac4aeb9062 0x38140c54bd98e2a 0x17475d4d438b4e 0x3aa602e826e9c0b) (w 0x30ba75dc05d0909 0x285a617c83914fa 0x1b143d04f8d9882 0x2d747bb47a18d92)) (q (w 0x2d6e3a28b5a96bb 0x397454e893d0efd 0x3e4630c814f07d2 0x145c4e78af7178d) (w 0x1b1c05c87990e0a 0x2d6c51186190d8a 0x2bde3c68a4d0e72 0x273c5adc3b71d05))) (q (q (w 0x26dc3c68a4d0f32 0xa6c3dd4af795ee 0xe044cf89b704ae 0x388c5208af70712) (w 0x1e644e786c90d8e 0x93c48d47bb9f42 0x11840a787be95ef 0x1c1430c8a410a2e)) (q (w 0x288c5038e2303f2 0x170c1d1889d145e 0x2e436486c50d8e 0x1eec49b8799139e) (w 0x33e47c14f93949a 0x377c5558e3b07d2 0x226444b8843150a 0x1c1428b86491142))))) (q (q (q (q (w 0x388c0fc8a411b5e 0x27bc36486c50d8e 0x24dc3cc89cf0172 0x285c52687570f76) (w 0x3e843c687531f26 0x145c3598bb293df 0x1c1430c807b1482 0x288c5038e2303f2)) (q (w 0x170c1d1889d145e 0x2e436486c50d8e 0x1eec49b8799139e 0x12ac3824a07949a) (w 0x267c2158a070992 0x27bc51c8ad5188a 0x2e436486c50d8e 0x3e3205cc7530f1a))) (q (q (w 0x273c3dd89371f26 0x1d4c05c89b70f32 0x1a445de40b98f1a 0x186472e8fa7153a) (w 0x12ae0a783e91f22 0x1d145208a231f42 0x29343ab80b90e86 0x24dc3cc89cf0f1a)) (q (w 0x3e344db40b98f76 0x273c05c87390e6e 0x2e63dd89370f32 0xdfc4cf84ab0055) (w 0x1eec49b8799139e 0x388c52087570172 0x1e3452686c90d8e 0x13245ad89b68993)))) (q (q (q (w 0x1e3452689cf0cd2 0xda44cf44c98f32 0x2e43dd893706fe 0x29343638e231482) (w 0x2fa205cc6c90f1a 0x26dc1db83e90652 0x28e43d082210172 0x1e644e781f90992)) (q (w 0x1e3452687bb126e 0x186431f40b99f42 0x1b162a285648993 0x3b12363c1290319) (w 0x2a7449e46c988c2 0x53c5e38a990f43 0x30dc61947bb87d2 0xd0249ec76d126f))) (q (q (w 0x267e1948f8115b6 0x25aa4dbc2290681 0x15c242496b87d2 0x27be2188568939f) (w 0x19ba503c6191f2d 0xd0250bc6731bde 0xcbc1b64a238656 0x187436f8778945f)) (q (w 0x28e62188bb48ef3 0x3392461c7ab1185 0xc0c1444a418f5a 0x1edc2934225844a) (w 0x8ac21c86728f6f 0x2b5628f8648949b 0x1c403387a31029 0x1bc3d64adb8616)))))) (q (q (q (q (q (w 0x36be29e865c986f 0x37be61f82551735 0x20604087c5187d 0x3e623e2c1f91a61) (w 0x3b160a780450086 0x3e0e12f82ab0fed 0xf8e1f683e3101d 0x3c527c6c5450ac5)) (q (w 0x4cc4134f15849e 0x3e4e1278372904f 0x1a527cbc0a119b9 0x2a744854f998e0e) (w 0x3e6e53b861b02b2 0x2f727d0c15b1735 0x1f027d1c40504e6 0x16f473947c184ba))) (q (q (w 0x1b1e0ff86c69f53 0x30cc56ec43115b9 0x3ec60fd8e9e9f57 0x29227d9c1111735) (w 0x5340ba40b98172 0x56c3d74a4980ca 0x3ede08f80ee9f6b 0x15927dcc6d10edd)) (q (w 0xfa43bd4fbb886e 0xa1411a82869f7b 0x1d5c7c684c0846b 0x1b527dfc6230c52) (w 0xeec7dc44138826 0x3f0629d84b09f73 0x30fa6bec01f1af9 0x1d7c1fa42ff85fe)))) (q (q (q (w 0xca4111868687eb 0x199473a46878452 0xc1417f4e758dd2 0xb743a6828485ff) (w 0x45cd8c3f05fe 0xc161d88a2285ff 0xf861f083eb187d 0x412c82ff0505)) (q (w 0xbfe385876c84b3 0x27a23a6c37906ad 0x55c2c749e98066 0x1dd426f86d482af) (w 0x199437486a49447 0x1a424c4fc38e8e 0x118c0ab4fc588c6 0x33f60a98cfc82af))) (q (q (w 0x31c215ec0b90579 0x2e41e44c718172 0x3605c800c8793 0x5a009c0b90025) (w 0x2e46e540178172 0x373605c8dcc9b97 0x31a189c0b90625 0x2e45a440c78172)) (q (w 0x3ae605c8eb89693 0x3bea187c0b9061d 0x2e46e44efb8172 0x3d8e05c8f629b93) (w 0x203a05cc0b91705 0x1eac1e24b8387ca 0x5c00988a6878b 0x2b7c6194fc7801a))))) (q (q (q (q (w 0x2b2e5658a949f93 0x255a7e5c0a118a1 0x8e44f64fcd879e 0x3400b88768473) (w 0x3f3e330867093db 0xf2584c7151611 0xedc3ba403d8156 0x3ee07d87ae9fa3)) (q (w 0x3d327e9c70b0681 0xb042024f4d8b9e 0x24fa119c3410466 0x3f4c3b84fd5877a) (w 0x3e5e2e78f969fa7 0x3f5e10e821906b9 0x19ca7e5c5cf1f95 0x8f47734fd98cc2))) (q (q (w 0x18c0bb4fdb8e7a 0x46409288cc9fbb 0xc4418c82bc9fbf 0x38727f1c29f1fc3) (w 0x1d644304e1d847a 0xecc116834090c3 0x27b600989ec8767 0x190a7f2c2e504bd)) (q (w 0x2f220b5c61902d6 0xa925e4c67f0752 0xc3e11e8e61061e 0x3dc27f3c2e704bd) (w 0x41c3d74f718866 0x32e45e44fe981ee 0xa825e4c73d06ae 0xb241a04feb84ca)))) (q (q (q (w 0x3d167a286a88593 0x3fb64aa81031271 0x298a7f7c5d51271 0x5ae5f98ae702d6) (w 0x1d4a7f8c1e91c11 0xb2c1e24ff38bae 0x1db41c882e91feb 0x1d5c52f8da50ee2)) (q (w 0x24e40a48cda9fef 0x1d5c1de83d099b7 0x3fe638182a287a3 0x3d827fdc6fb0d4d) (w 0x6c3d64ffd8622 0x1c1c32f8c389fff 0x15a40ab8fe89873 0x20bc56f8fbf17e6))) (q (q (w 0x3a4a800c5451052 0x6b47fb5003813e 0x2a1447d8771178e 0x298c704888717e6) (w 0x1d5c2a2861911be 0x3fde37686a4835b 0x334a802c5fb11e9 0x7ec79e50079756)) (q (w 0x38be7178e3c9e7b 0x28c27f8c61b1fe1 0x27424bac13d12ea 0x25d64ba90098f2a) (w 0x15147f8c1591fe1 0x7540f18feea017 0x186c46f8e0901e2 0x401c518897502b2))))))) (q (q (q (q (q (q (w 0x293c2c385450ac2 0x7b465249759756 0x186472e8a629fdf 0x15145658c32a01b) (w 0x403e0f18e089597 0x2a8a808c05113e9 0x293a809c82915be 0xcd409d50159756)) (q (w 0xd5c65b83590d0a 0x31943b886cd0752 0xd6209dc73d0ac2 0x24dc3b84685864e) (w 0x31963cb8974926f 0x1d643ad86d11ebd 0x31c449b869f05b6 0x3d7e09383570752))) (q (q (w 0x28ca75ec0951d79 0x215c7ad50178f1a 0x10c480b8c771ebe 0x3f5c1ab83a90a8a) (w 0x46da81270e72 0x1bb47114f5f92ea 0xccc15e878d148a 0x198449b83a906b6)) (q (w 0x22bc33987070cbe 0x10c480b8c3310fe 0x1ce40938fd70a8a 0x3d7c11082371b6a) (w 0x3d7e63289751756 0xa94044809b11ad 0x6c01084210a46 0x1fd415e8231059e)))) (q (q (q (w 0x19cc58b84c105b6 0x1d643ad86d10d9e 0xcd449b869f0e0e 0xd5c1ae83a90666) (w 0x1ce400082711fae 0x30cc43f88af12ea 0x296c42b8f5b0a8a 0x224451469f8862)) (q (w 0x235e3c68fe1054a 0xea418d83590666 0x245a80cc739126e 0xa943c6901b8642) (w 0x11847818c57030a 0x8421084990a46 0x130436887f50462 0x1d64337842f0ce6))) (q (q (w 0x46c09590190e0e 0x25d400082710d3e 0x1514619887f115e 0x10c452d88571eb6) (w 0x1e641de89d28463 0x24dc3c689570843 0x8c411086730e0e 0x405c619887f115e)) (q (w 0x36d44ba85450862 0x31944ba8f5f1756 0xcd475e88d68463 0xd5c1ae8c710796) (w 0x1a7e39c81271fae 0x2eac34f823d042d 0xf6234fc23112ea 0x19fc19982d70f32))))) (q (q (q (q (w 0x1ce47358cb906ba 0x6ac10b47f5847a 0x28043cb82179452 0x28f23fac7f511af) (w 0x3ccc33f4ebd9756 0xf5c3908f3a9eb7 0x1ce42b0878f1d7a 0x85e10b8a008f1f)) (q (w 0x3fac1508f151489 0x1e3450588a30112 0x159c43c8b4b1872 0x4ac3c782171756) (w 0x15143fa80f10236 0x25d4118869f0e72 0x1a7c11e88d68d3f 0xd5a118c23112ea))) (q (q (w 0x3b3234fc12718e2 0x174243878f8986 0x8ec1888d1b0546 0x49c4af835d18e2) (w 0x36aa3fac0a1168e 0xa841ae82ed1d52 0x1c942e980a11d92 0x235e39c8e810e86)) (q (w 0x2cf43308bab1e05 0x151432d84bb0856 0x1f6c781465b8ba6 0x10ac59e86611456) (w 0x151432d87030976 0x196e0ea87430ba6 0x253c4e483d11479 0x105c3a085450cb6)))) (q (q (q (w 0xa8c4f2819101e2 0x1e3c243805d00b6 0x88411d8d1b08b6 0x1d0c5c887f511ae) (w 0x2842e987210e4a 0x161c2b082311d02 0x30ca02dc9750e72 0x19cc45882319686)) (q (w 0xf4621885450cc2 0x27fa20bcae11865 0x53c0d6465b8f2e 0x3fca3fac9ff0f1f) (w 0x1ce42c3856118ca 0x38f246bc05b12ea 0x1d8451a495f88c2 0x27960788a011262))) (q (q (w 0x257e497895f1455 0x6ac78187611275 0x21e453b895f0e82 0x1d0c2a284310ad2) (w 0x24a43fa8a0a8ec3 0x3c44f28c650ec2 0x1c943a0874306ba 0x16c4ba873911ae)) (q (w 0xf461e889328ec3 0x249a3facfe90981 0x19c62a48d78e1e 0xb6c6fe815708c6) (w 0xdbc193835b18e2 0x53c2a2900106e6 0xf3c4e583e90f76 0x3dc0838b0912a2)))))) (q (q (q (q (q (w 0xdd2493c0f10206 0x366c3fd877b1fce 0x188c36886cf0982 0x38f4531867708ba) (w 0x29dc55588af02ae 0x21e443f870f1062 0x249c2b48b3d1106 0x53c4158f030eae)) (q (w 0x1ce4000854507a2 0x10c43a182210432 0x25d439c82710ea6 0x161c63285d70ec2) (w 0x36d20abc05b0ac2 0x24a44ff814f035a 0x16c632897502ae 0x55e4ba8c65042e))) (q (q (w 0x3cca10bc7430ea5 0xe6341867f0072 0xf46390872506ba 0x1d4c33bc7970bad) (w 0x15840ab823d07a2 0x16c4ba87390b0e 0xcbc6ff8d8c82af 0x10e452d47618ebe)) (q (w 0x2f1c27f88f710f6 0x248a201c6190806 0x54c20187fb8f32 0x2f02201c33d02b6) (w 0x2f1c47b8a851aa6 0x100c37087fb0eae 0x186419e815302b6 0x12240008545035a)))) (q (q (q (w 0x24bc498897502ae 0x25d45aa8c6500b6 0x8dc15e41ad80b6 0xcf61ad83570666) (w 0xfa4559440398e2 0x249e3c68a449057 0x15142c38d47201d 0x319480b814f0f1a)) (q (w 0x6b60d689751756 0x2f224afc14f2019 0x2b7c542856701e2 0x1d5c30c8a5f11ee) (w 0x2e424f2c54507d2 0x8f470e8cb9095e 0x2d52257c7390ea6 0x1e5c11e892f13ca))) (q (q (w 0xd7439284ae93cb 0x1a12257c23d0e72 0x93c130837118e2 0x4c4466808d0542) (w 0x404c7f7894d023e 0x3c42a28977029e 0x28d60a78ca48d0b 0x15144f2868503f2)) (q (w 0x3c43cb823d0e72 0x47c09d4685895e 0x2d0c460875711de 0x159c04680991276) (w 0x2474491830f0f22 0x4ee25780f1047a 0x47c4a681eb02e1 0x26404f88cd1222))))) (q (q (q (q (w 0x53c1878061011a 0x3c42a28977138e 0x5c40fb89169183 0x274c1878061013e) (w 0x53c3c7878d1312 0x3c4342813b1182 0x16c2a28797095e 0x16e0d6897502ae)) (q (w 0x26e409dc7971361 0x17ec301801682af 0x2eac62c89b882e3 0x186c807405b80b6) (w 0xddc41589d0835b 0x28c2257c05b06fe 0x1e3e52786858f26 0x12be02d84af06fe))) (q (q (w 0x53c0d6c5450359 0x9c44c589391057 0x12be257805b06fe 0x5da460c8ef0ed9) (w 0x12bc0ab497598f2 0x279669b817682af 0x24840a781ad02ad 0x12bc138805b1316)) (q (w 0x55e301900480b7 0x6b636b84410d01 0x3afa257c0f111bd 0x2e47fb49218cca) (w 0x2b7c2b24ab3857a 0xca41f4836f1052 0x2f1c5d88c0e95c3 0x28225d8c62908ba)))) (q (q (q (w 0x24e249bc545126e 0x15145704bc19882 0x1d5c1db893695c3 0xdba49bc793149e) (w 0xca41f4845b17ea 0x16c2a28bc11f2e 0x10ac0788b349783 0x3f2c1008f4d0652)) (q (w 0x2f0409e8cdb166b 0xedc2a2810f12aa 0x24dc3c98a4f0eae 0x5d2087ca3b00b6) (w 0x140c243493780c2 0x1a9a5e0c4b70976 0x1e5c0874bc98dba 0x219454a8862821f))) (q (q (w 0x18a4311886917e6 0x26b4414882f085a 0xca42a2836f15c2 0x8ca431c3e90eae) (w 0x3d44570c8430f7a 0xfa4431815b02a6 0x28246698329076e 0x16c4f9866904e2)) (q (w 0x198c3e0821290c7 0x22ec5f988330686 0x2cc47df88691f1a 0x20b441786290c46) (w 0xfa41b789ad1052 0xca41db85450eae 0x19a409e8cd30cc7 0x1f06087805b13e6))))))))) (q (q (q (q (q (q (q (q (w 0x198c0a78b351271 0xedc4f986690a8a 0x16c1948bdb12aa 0x334c3e0810f10c6) (w 0x198e3ec8174821f 0x1a0a087c797021d 0x3a523e0c7150e42 0x19b47e84863849e)) (q (w 0x2cc45428c770682 0x28c24d6c329076e 0x43c59ac5451fe2 0x2ff45f88a62981f) (w 0x186c5cb4bf18c32 0x1924574840c9873 0x31564d98cca95d3 0x405a62cc1592019))) (q (q (w 0x43e607810f1756 0xdc2607c2ed04dd 0x402c0874c65849e 0x31e61f38f0e821f) (w 0x28c4665c79b13a1 0x34de3cc89c699b7 0x43c66d8d9b8f2e 0x297c1d483dc99b7)) (q (w 0x23ec57883dd8ee2 0x221c5f98109150a 0x298c46f831f03aa 0x15143ab86191c12) (w 0x34ec6dac9d104e2 0x43c4e8805b027a 0x23bc1ee4dff99b6 0x159c43c8b431556)))) (q (q (q (w 0x161c2b085d501e2 0x25521eec7570a8a 0xf740ea81ff1c22 0x18f45278619063e) (w 0x9c457889390f2a 0x274402d8cdb1bfe 0x53c6da43dd821e 0x16c1ee8795149e)) (q (w 0xf7666d810f13a2 0x274a2eac8c30da9 0xf743c6810f1756 0x3b1a087c3dd0f32) (w 0x101a1eecbfd155a 0x7840b944a98952 0x336e53e8e569187 0x5240f081730fae))) (q (q (w 0x226461c4db58212 0x86410d829c9bff 0x38763a18f449c23 0x4240a781e30dc9) (w 0x119c33546e58c36 0x116c5e4446788d2 0x3a5668e89149793 0x33d273fce7f14c5)) (q (w 0x11a464c4ea98602 0xca47774ebd84ba 0x2e0e1ef8b829d93 0x230a766c7d702e5) (w 0x2d2c24648c38292 0x89e11386869ddf 0x39fa343c15b1d79 0x2d0c5fd4e7f87f6))))) (q (q (q (q (w 0x9542318c9897f7 0x93c22d8c989d7b 0x18fa787c6a50d46 0x148c6634417882e) (w 0x22a44038eee998f 0x198411486711166 0x3d0c17a4eef8652 0x314e0fb8c529e2b)) (q (w 0x295a799c70f1679 0x3dc279dc45b049e 0x18b473f441b8836 0x3d0e36e8e229cff) (w 0xd127a6c6eb0d4d 0x125c0ba4f5f844e 0xca40ac8e7e9ee3 0x56c12a8c249cff))) (q (q (w 0x3efe04589f49f2f 0x3f2e22482450d05 0x2d1a7f3c0590d51 0x3b9a5a3c96d0142) (w 0x18fa7f5c449047e 0x29342464fef9132 0x20b453488031176 0xca411486611052)) (q (w 0x400623886a69fe7 0x1b0c3608ea71369 0x26d624b83468d83 0x12f27a6c4711e99) (w 0x3efa802c6e90dd6 0x1bac7334fbf812e 0x3bbe3588eee9ccf 0x32227e7c6b11f9d)))) (q (q (q (w 0xfa45ca84071602 0x403e0f6894c9913 0x3ade75b82cd0cfd 0x1a9a5e4c24f1791) (w 0x89c1a05019849e 0x407677e87d6844f 0x157a80fc2230681 0x27d2076c0ed0be6)) (q (w 0x56c75e455f8106 0x1e1e2da87868be7 0x2f7a6b2c74b1ac9 0xde47a04bdf8d62) (w 0x3d0639e8fca9d7b 0x44a4edc41f13b5 0x16c438941138002 0x26ae3a589aa8e27))) (q (q (w 0x21ea7b4c0011ed1 0xddc187487b883a 0x100e7eb8402861f 0x212218dc31b0679) (w 0x1c541e8433d883a 0x119e20e846687a3 0x12323b0c3f30ec1 0x76405a448d8452)) (q (w 0x76635788d4816b 0x23a2424c6b11fe5 0x7f40c948d580f6 0x3f2e28186a291d3) (w 0x3f5e0fa807702f1 0x3fce5a588030919 0x12e2810c1e11271 0x14a400650238116)))))) (q (q (q (q (q (w 0x2bac43c45298a66 0x373c34b4aeb9106 0x409e2a28d2ca04b 0x24625afcb5f0fad) (w 0x3262814c1f303f2 0x38be0a78e2f0e1e 0x25d603a81f512e9 0x12d2815c0731ed1)) (q (w 0x24ca816c17700c2 0x23c0c5502f84ae 0x19943788df6a063 0x12947628176a067) (w 0x20e441e8a7d14ee 0x40d61f4877e9d8b 0x114a0b5c61902d5 0x32fa81bc49f09c2))) (q (q (w 0x86c10f89890dd2 0xc5c7a98f62997f 0x10a27a9c2b50dda 0x3d8e0098017001a) (w 0xd12547c229151d 0x50e19681431b0e 0x3442535ca6b02e5 0xdc2be5039887e)) (q (w 0x40f62288c5f2077 0x2e8281fc4fd10f5 0x22842c950418cca 0x203a821c1730fc2) (w 0x37f21d6c3ad0772 0x2f2457a50458a9a 0x27d25e4ca070a9e 0xfe482250478242)))) (q (q (q (w 0x29dc77e854f0b1a 0x2f22822c14f0002 0x18640a78a771556 0x412602685909793) (w 0x135400980170845 0x162a825c4510896 0x29b220ec41d083e 0x107e0a6806708c6)) (q (w 0x41122c5c2550009 0x29dc0a7854f2092 0x2aa630c8aa8a08b 0x155c2aa84d50849) (w 0x11c423c8447087e 0x171c25c84bb0afe 0x221410d8426a093 0x128c39685570d52))) (q (q (w 0x41242bf857d0062 0xa02824c7430b8e 0x2eec5a9504d8446 0x18641f48ec91cba) (w 0x41460fa8ec2a09f 0x1632653c45b194d 0x1f3c08a50538a96 0x3e7a08ac0010f3e)) (q (w 0x1c441a047cf8a9a 0xfe41288bdc9f3f 0x13842838012a0ab 0x34660ad8d18a0af) (w 0x26da82cc389042d 0xe1c4e9505b8652 0xe044d2505d9276 0x15542bd505f870e))))) (q (q (q (q (w 0x418e24b8e44a0c3 0x2845ac506582e6 0x306c5504b598706 0x242a550c3fb02b2) (w 0x118419481591836 0x306e0a78c529217 0x28227cdca7d1f35 0x26da833c91500ee)) (q (w 0x3ad2834cf9b1036 0x3d7275ac33101b6 0x22cc40387bd1afa 0x1ac41148eef1f9e) (w 0x3d72777c2570652 0x3f3e08081ef1b0e 0x282a835c2dd1a69 0x5e2836c93b1e26))) (q (q (w 0x153c76649b5936a 0x207640e849a9d9b 0xed408087b31cb5 0x1c3481247b38652) (w 0x1aa2812cc9906e2 0x1dc48b4c6598ca 0x41c67cd87d6a0df 0x41ce10f8ebf12f9)) (q (w 0x38be71787112049 0x4192812c25719b1 0x18b45505075829e 0x41de1978e1a9543) (w 0x1184717c14f1c5d 0x38409c507984ae 0xa2e1458f76a0f7 0x41f677e87d7171d)))) (q (q (q (w 0x28aa83fc2571455 0x1354213508188c2 0xf9c80e88c2a107 0xfa4316907c9187) (w 0x41f63599078a03b 0x421628f85190981 0x102a1d6c3ad1eb1 0x42261f2908785fa)) (q (w 0x1e845a943ad875a 0xfec0ac87a19532 0x2d4e2e490229533 0x3e6e7cd88971871) (w 0x250a811c3ed210d 0x2b9c61c508783ba 0xc5618a82bca117 0x39e2548c1ef1521))) (q (q (w 0x1f3c7da508d8b92 0x1bc670441d883a 0x29dc5eb86468f9f 0xc0c2064bd79556) (w 0x2d644b643b98772 0x147c260496d8436 0x3386012811496b3 0x11142e480a10975)) (q (w 0x39ce2e48e729f6b 0x2e6a7d0c1531f41 0x76451f508f8086 0xb9c6f450918d7e) (w 0x42440ec8cd91012 0x116c2c48c6483b3 0x31960a78e588b13 0x336608280f50f5d))))))) (q (q (q (q (q (q (w 0x12d23fcc8510ff1 0x1a342c84851888a 0x2e82346ca770a9e 0x197272cc219043e) (w 0x14c25850918412 0x2c5449d50938976 0x2a663168a98a12b 0x379278dc3b51e35)) (q (w 0x2e0c61f87ad1f42 0x14d40064de587be 0x11a42c850978a56 0x8146d75099829a) (w 0x426e14c84ba9b5f 0x99425c86f90d4d 0x427e442818aa13b 0x2fa2850c0d90229))) (q (q (w 0x204a851c3b503e6 0x204e18587ab8f56 0x381a852c14f1f4d 0x18640a784ab1cba) (w 0x7cc0fd89008957 0x381e1f489a29203 0xd02853ca99149d 0x1fdc11782ab0756)) (q (w 0x56c1d9825f1bfa 0x1ef45ee8cfd06de 0x181a12fc3291062 0x138c32986078bd6) (w 0x194e06a81c7037e 0x2cf2854c4750d51 0x1ad4218860d0e22 0x37b484b4b3d8452)))) (q (q (q (w 0x1f2621887c8a157 0x1682856c6eb1171 0x236421150af8e36 0x7bc1e08bcea163) (w 0x14d43798ed4a167 0xa6a379c2ad0986 0x7cc5f750b584ae 0xe041c389a5077a)) (q (w 0x4ee1c089410276 0x2f741c3c2511bdd 0x1e5c4a649418eb6 0x42c4a0877097df) (w 0x3c6c41c8a7d01f2 0xca40ed8be90446 0x76c1948c151a4e 0x250678d883b150a))) (q (q (w 0x20c43de8395044d 0x2e1447881a904aa 0xca407c8bfd16ea 0x1ef47a841a98eae) (w 0x28cc0d48343044f 0x2fbc3cb8a2d0f1a 0x4ec19483b70002 0x6a43cb89988353)) (q (w 0x1e3426741a98712 0x25020d4c1a907d2 0x7cc5ba89a307ce 0xe547418956872b) (w 0xedc1c480010f1a 0x191a09dc1a90276 0x96c62a41a983f6 0x6ac4e2439587f2))))) (q (q (q (q (w 0x1a945f686a29283 0x68615c81a097db 0x77e0f081df120d 0x16820d0c0150341) (w 0x10c46b04bef88de 0x18cc2da8bee98ab 0x349e03a8f8697df 0x1d2c2d0872d0d59)) (q (w 0x358639685a08d5b 0x42ba6f7c1551735 0x1c0b04f1b8e2a 0x410e0f790429f0f) (w 0x168c2d385ed0c75 0x5e4011856c8bdb 0x2b7c45087e1020e 0x111434050af9132))) (q (q (w 0x5dc00f8172a16f 0x129467f87af2173 0x42ee41c883d14fa 0x225c0bb80c50c8d) (w 0x42f60a78efd0fae 0xdcc85c908f02ed 0x228441887e119fe 0x42f430b84c112c2)) (q (w 0xebc1808c3f1022 0x38e4203840b0776 0x10c335508f829e 0x185c85c817712c2) (w 0x12945738cff06e6 0x20f44208a7d1dfa 0x53c71c908f1072 0x423e6a98c3e8cd7)))) (q (q (q (w 0xc7406a50bd9c76 0x2e0c13b50bf8a7e 0x5e40208c5c84ef 0x22e2020cdf302e6) (w 0x1747e148b98e86 0xefc80f4c5d9cea 0x91465c8c5e9be7 0x4306180886ca03f)) (q (w 0x16b639f81350b59 0x430e39287310b41 0x1b74374877b1145 0x76c30d8c06a18b) (w 0x2a542ee81d8a18f 0x29a453b8b4b085e 0x20743ec87d709ee 0x19843448a6d02ee))) (q (q (w 0x30b254ac4610d5e 0xca414550c983ea 0x432e36d87048517 0x1aa2866c02b132d) (w 0x11d4867c21b043e 0x42c2868c9730e96 0x3a1c2de84b11c0a 0x3112858c4750e96)) (q (w 0x39c639a86831ce2 0xca41db8227136d 0x434e2fd84d4844f 0x2a0286ac79712ed) (w 0x86410e82af0e72 0x3a0c86a42af8572 0x234c1db878d1312 0x227c2df874518ae)))))) (q (q (q (q (q (w 0xae6008800b002a 0x12406c80251bf9 0x2f441a1827305ba 0x20c43de84051d92) (w 0xa6c86288fd1086 0x2c00a83e90652 0xedc3ab89670022 0xfa44cf40d992fa)) (q (w 0xabe1c082ae933f 0x2a067c08dcf2049 0x186452983b70429 0x1e5c708897705f6) (w 0xfa4540895b0712 0x2d1c1138876842b 0x89e008800b002a 0xc0c1d588bb1095))) (q (q (w 0x3e04170899f105a 0x89c1c488770452 0x440058015042a 0x25cc44f898907d2) (w 0x4415788d30572 0x8563c680150016 0x1a9483980d91311 0x86c10f89850e86)) (q (w 0x234c44f821512fa 0x2c0088985055e 0x1bd435240d9802a 0x86433f821b0e86) (w 0x2e1210ac21f0e6a 0x2624113c32904ae 0x54740878d10ee 0x1cd41db80110016)))) (q (q (q (w 0x21dc36489768757 0x1e341c487971312 0xeac44984530eaa 0x13a4008800b002a) (w 0x1cd410c86830cfe 0x97411943ab843e 0x1ef448d8cfd1f02 0x1dbc47888431062)) (q (w 0x26241f487570652 0x85445383ab0e82 0x1cd433f86cd076e 0x87c10c80d912f6) (w 0xae44b9889f12ce 0x444c282af11a6 0x36648e80150016 0x3d1210ac60321a5))) (q (q (w 0x8ce10f821b0022 0xa5610f82190529 0x1152157c45f0929 0x180c74c42b99d22) (w 0x1d0607e8fb28757 0x119612e84650d31 0x36234ccb611e01 0x5400589f50f32)) (q (w 0x140c24248938022 0x87c10c839c914f 0x234e6a5863e873b 0x208248dc3f31b19) (w 0x256e194881b1fe6 0x259e1b78b031155 0x15f24bdcc931c79 0xde44d3497d8c02))))) (q (q (q (q (w 0x3b6210ec219043a 0x1d2c854499f9086 0x16b630085ac934f 0x294e19483b71d39) (w 0x41da245c48b0cdd 0x42e467f836f00ce 0x19be2528bb902ee 0x2a0607b81070f59)) (q (w 0x3e225a3c5b107fd 0x1cfc2bd4bb980f6 0x33f63a182f49927 0x27ba6a5c5c70af5) (w 0x27be2a288d5191a 0x3ab24bec5c512f9 0x18c47564c8d8c66 0x3846384858e9b1b))) (q (q (w 0x33945c1832712cd 0xea41d783bb06b6 0x5dc3ef88411eb2 0x4b42c04e99829e) (w 0x3d1607a87a29e03 0x25ee2a2897b14e5 0x20ec7c0ca850ee9 0x2c4483c8f029f13)) (q (w 0x3f4e5428fd29f67 0x2cc45428c23136d 0x30b60fd8c2c9fe7 0x50a7e9cb311fa5) (w 0x1592812c0f50452 0x2b7656f8a6915ba 0x1cdc839cb090ea5 0x41e62e5838120ef)))) (q (q (q (w 0x1604854c7230ea5 0x1cdc70f803b218b 0x41e41a785cb0702 0x172c39b90a8869f) (w 0x4f46a38a7aa0f3 0x1841ed828494f7 0x1e5c5198a7b031e 0x1acc588846104ae)) (q (w 0x10ac50587530746 0x291483c8f171cf2 0x1cdc110834f1942 0xd3e4d185cb0702) (w 0x400c15a805904dd 0x195c0dd83d9041e 0x11547838e731d7a 0x2c245638f171d22))) (q (q (w 0xe0410b87530e46 0x3c5a1ecc7370b96 0xae62e587370572 0x8f411d823707b1) (w 0x26ec50d8b15069e 0x29546d68b16869f 0x1e6451989d303f2 0x1c243ac875b0f2e)) (q (w 0x1dd43b886d10d9e 0x210c53b8b4b11da 0x19cc45988a9115e 0xf6633089f71496) (w 0x354c1f286cf1cbd 0x103432486170eea 0x1a3457388ed080e 0x22a445888af1086)))))))) (q (q (q (q (q (q (q (w 0x97485d43db9166 0x13045c1840706e6 0x29f434686171066 0x397a32bc1f9029e) (w 0x354c32183e509ee 0x225c203840d0c92 0x1b3c32b883911ca 0x38e41ed86750da2)) (q (w 0x1e6451989d303f2 0x10ac24483d90f2e 0x16046d483a9029e 0x1d4c3918b111612) (w 0x291433089f71496 0x28f439b837f042e 0x53c8218a3287b3 0x1cdc3a98b110f2e))) (q (q (w 0xf64078813512ae 0x8f411d837f0442 0x18445a581d887b3 0x29b428c851f0fae) (w 0x1abc344881d02ee 0x3a4c48b43db88c2 0x93c1ed806100ee 0x53c44081f91c5e)) (q (w 0x26ec1bf893b13ee 0x28f435785c31466 0x282c2d88a2708c2 0x3a4a1edca1b0b8e) (w 0x31fc0bb465786fe 0x20760a78a330d1b 0x1b445ea84910ce9 0x2a1453e8d450616)))) (q (q (q (w 0x5dc3ec87d714d2 0x274c2608b4f1032 0x146428f87991c72 0x293c4fb8a4b103a) (w 0x12461d4814f1466 0x387240cc881149d 0x1c3c32f8371049e 0x1f5c53e82710922)) (q (w 0x53c5058a4f02ee 0x2145a64491944e 0xe6c0b18ef2903b 0x124403082a30172) (w 0x245c190881d1146 0x88449d8a4f06fe 0x8f451e82370476 0xf642d885c30b8e))) (q (q (w 0x195a1cdca4f1276 0x2c74451808504ca 0xdfc11d89170736 0x1a321cdca4f0e6e) (w 0x78c1cd852300ee 0x289c1ed8a45029e 0x170c2d88a0b1466 0x286c11e83d90b8e)) (q (w 0x293c1a7893b1376 0xf660a7868c8737 0x38e44e988331eb1 0xf6428c851f0f32) (w 0x53c0bb87df1082 0x282c5198a2700f6 0x32842e385c30b62 0xea452789f71496))))) (q (q (q (q (w 0x147c4198e9887b7 0x2274505807b0a32 0x1d0c4fb8a4b1c72 0x2272248c14f0e6e) (w 0x12441ec46578e86 0x1ec1aa802b1032 0xf6c52786571416 0x293c26789a306a2)) (q (w 0x170c3a943d99276 0x3f344e943db8e6e 0x28ca248c1f903de 0x1d0c1ec849107b6) (w 0xf661a8893b149e 0x3eca1edc7372189 0x37e43a98a0b0d66 0x24ec4d1873707b6))) (q (q (w 0xd56168835106aa 0x171c2d8906d144d 0x1e5c51989a306aa 0xd5652783d9148a) (w 0xf6630b845d14d9 0x1e644e99071171d 0x289c51989a300f6 0x171c2e185b11416)) (q (w 0x1eb41d643db9276 0x3ad468f90b9000a 0x3bf446188390fae 0x51c4fb8a4b0c36) (w 0x206623d90ac8923 0x17a412b904b148a 0x19e403d873312ba 0x154c79685811416)))) (q (q (q (w 0x289c588802b0422 0x1cdc0a383e70922 0x268c1a7893b1436 0xdec4e983530696) (w 0x41f450544919376 0xd3c1ed84908cf3 0x3c0c3a944919436 0x1c2c21087709153)) (q (w 0x29f4454825706e2 0x255c3ec87d7150a 0x41dc078813502e6 0x293c50d814f0e6e) (w 0x289a210c9a31376 0xf6c49d84210746 0xd3c1cd83550922 0x108650d8a4f1376))) (q (q (w 0x255c1bd813520e5 0x10840fc81ef13a6 0xd541ed893b0e6e 0x293c4dd834f0736) (w 0xd3e52784cf1436 0x30621aac4450495 0x391c1aa439b84ae 0xec81d43558af6)) (q (w 0x1086222892487b7 0xf6c125873706aa 0x2f4424b81768497 0x108473c4355829e) (w 0x10861db8be887b7 0xca4248c1e907ce 0x125e3cc89d30442 0x133a454d0970975)))))) (q (q (q (q (q (w 0x1db224bca4f092e 0x29dc47888ed9c22 0x1efa52ac81b0f7a 0x5da53dc6170a32) (w 0x19c12e8b1596be 0x22ec171869a963b 0x311c41689670e1a 0x53c12d8de307ca)) (q (w 0x2d1e2a98b4692cf 0x412a1a7c497069d 0x36642d385e50a12 0x35ba24bc74b0aa6) (w 0x17f44ab4b4d80f6 0x2e6c03387b4971f 0x19c02481768f6b 0x311e7f382f49833))) (q (q (w 0x35be30285fd0019 0x2cb63a5847b1659 0x251a708c6610c19 0xf041a349478e7e) (w 0x155c4a34e1d8202 0x39ce1d88386928f 0x1eae18583df0f55 0x20540a68fdd0615)) (q (w 0xb7c40782ab0f5a 0x71a0a6c40d080e 0x38420e0c1c11726 0x18c448448158452) (w 0x384639a8ee69727 0xa72749c5bf18ad 0x3f0274cc377063e 0x111c7804ebd88ea)))) (q (q (q (w 0x3c0637f84ba9dcf 0x1a0a783c5fd0afd 0x171c2228e790e5a 0x3f06228803c9f67) (w 0x15fa4bec12912f9 0x3f3639f85570246 0x19947818df51171 0xdc07284249beb)) (q (w 0x7b40808c149e07 0xc44c84fdd8652 0x25f470c81930afe 0x3a7a4bec2010c02) (w 0x33946c1499183ca 0x14646c1c833162e 0x38ec3248ceb0a3e 0x2a1442088a11aa6))) (q (q (w 0x3a7e3ec87df0fc2 0x28e43ac84130ed9 0x231428f851910ca 0x102a209ca8515be) (w 0x22844218e3b07c2 0x354c67284130c92 0x33ac84243e1950a 0x1ebc1f088990c92)) (q (w 0x35745b581450f5a 0x7e474f8d5519e6 0x408c6e8880e828b 0x130c266860a87c3) (w 0x231630c8dc48827 0x31e063846f0019 0x29dc7ca8ca30b21 0x38345e34ca3829e))))) (q (q (q (q (w 0x2eec435497f92fe 0x180c0584cf390ba 0xbdc05f40b1898e 0x26ce4d986aa85ef) (w 0x3a3a6aac73720c1 0x37161988bbf0a9a 0x164e77e88970b25 0x22c2747c07b13e1)) (q (w 0x34544d948b195ce 0x1aac45e883104ae 0x148c63f8fd68d57 0x26ce2df9058917b) (w 0x320a68ac0070271 0x5944224e9f88b6 0x75c64f48459062 0x3bf60f0839e993f))) (q (q (w 0x2d2c456848b1579 0x122e33088e511d6 0x237a456c60f179d 0x3b41d24abd8c32) (w 0x400e19783869fcf 0xf1281dc7991371 0x23e21e2c3f307f2 0x21163bd88fd108a)) (q (w 0x1d4a821cadf1471 0x41863a18e230e32 0x41b630c814f0f41 0xe9439985f50ed1) (w 0x3be19b80ee8beb 0x3942d285ef0e65 0x3a439945ef81c2 0x15fc2c085e9092e)))) (q (q (q (w 0x1d2c39d85530bde 0x1d2c40c40e98cca 0x17be36b8002892f 0x240744769a096) (w 0x37b4778848481d3 0xbde28982f6890b 0x206603880671735 0x3bc673a8c5d0905)) (q (w 0xf12595c6211655 0x7e433543c587d2 0x16c42a985a08cd7 0x188481a50718e8a) (w 0x3d3e3108f4ea06b 0x12da839c0c70b45 0x25c70a50779aee 0x276626189d89c2b))) (q (q (w 0x11b283cc42d0ac9 0x11b624a849d008a 0x421630e85190c7d 0x15462ee80dd0aa1) (w 0x21422eec4811cdd 0x160a428c08d08e6 0x1cec22285570242 0x2df60968b7c9cdf)) (q (w 0x1092854c615162d 0x41c4759886701c2 0x355e3108d569d67 0x345285dc2e7101d) (w 0x3e942fb4d15801e 0x7dc7614fa58af6 0xdcc67f858a9d87 0x352e39b8d4a8b17))))))) (q (q (q (q (q (q (w 0x16c47248eb30421 0x16643c550c58aa6 0x7f405945978b2e 0x31aa059c0cf01a6) (w 0x2c22ccca69150a 0x2c61008009024a 0x31ae01a84eb08a5 0x434e05084751a35)) (q (w 0xa6435484a31c21 0x43563a186650526 0x41da7a2c1051e89 0x41de2de8e8708ea) (w 0x5825ebc61917ad 0x1a240ec50d78ab6 0x2b660f98ad883b3 0x3d4c26185032195))) (q (q (w 0x37347a9c3111b7a 0x195c1d18e230e5e 0x10ea32bc74306fe 0x142441250cb8046) (w 0x15745b645098906 0x2db62ae8ba4904b 0x2e964e183bd1291 0x388286cc1f91d81)) (q (w 0x78458f4e218e7a 0x7944884b1f9dfa 0x436e825867c9dfb 0x28644dc8bdb12a9) (w 0x436e39d90daa1bb 0x16042bd85fd1a29 0x13ac71350df8aaa 0x108c25b50e189de)))) (q (q (q (w 0x136c58b50e3884a 0x1034203877505be 0x3fd216fce3b1aa6 0x1fe47f24ff58722) (w 0x98c63847f988d6 0xf4473589450d4a 0x199439e823d0072 0x1cec71f494586fa)) (q (w 0x439656a8b169c7f 0x3f961b78fe506e1 0xeec20282c70edd 0x297c1748da4a1cf) (w 0x17e42ff88f4a1d3 0xfa41de84d2a1d7 0x53c5fa837289a7 0x1d147494bf58a8a))) (q (q (w 0x37d63448df49d27 0x407a781c2191e05 0x170457d501f826e 0x43b63a186a295f7) (w 0x30326c6c5591b19 0x171c00c50ef8e6a 0x3af62da8ebc8033 0x41227d9c7371f65)) (q (w 0x171c12550498e6e 0x3f060998fc08497 0x1fe27fac6bd1fe9 0x1afc6cb47f9809a) (w 0x1236194848c9b2f 0xae210dc21b2161 0x117453d42b9825e 0x29ee3598b4c88bb))))) (q (q (q (q (w 0x205256ec43115b9 0xc244ba48158d62 0x50e07a814292eb 0x431a5a6c14f1d99) (w 0xaa48604ecd877a 0x164e30d85928553 0x22f2245c6af0915 0x3a146a148bd83ee)) (q (w 0x200608188009a87 0x397a58ec14b1639 0x20d485e42a98552 0xb7e41a82de9cbf) (w 0x35406682ef017d 0xbbe2e784b8817f 0x3f447e986cd022d 0x45e1db8a850856))) (q (q (w 0x27a40e082d1038d 0x398405c8e988383 0x39863328e21047a 0x3a660a783291e1d) (w 0x2fb2858c4410bdd 0x42f638286a505da 0x272a20ac3bb0829 0xbb435250c18f36)) (q (w 0xbb63a38727183e 0x3d6a28ac52f0a29 0x199439e8fdb047a 0xc437b82a49eb7) (w 0x8f47ad89450cfe 0x3984332873d1fb6 0xab4664494586fa 0x39863ac87709993)))) (q (q (q (w 0x2c0642e8b011b3d 0x5e40bb814b1fd1 0x37542608819218f 0x3fa468050f18c3a) (w 0x431c03880670f5e 0x35266a482829a03 0x1a0a55cc3c11571 0x57c46650c78892)) (q (w 0x4ac3a650f382ba 0x28ac83e89fea1eb 0x2d1c7088fb3143a 0x43de1228451026e) (w 0x43bc009847f2159 0x1832856c7430cca 0xa144ad8023003e 0xca412b8f8f17a2))) (q (q (w 0x3ab2877c2290cc2 0x3ef287cc7490c6a 0x1f4e0f683e90fa6 0x42f276fc1211dbd) (w 0x1a8c122823d206e 0xc71286650e96 0xdfc10b50378e7a 0x43f63cb8a08a1f7)) (q (w 0x3e3403781070cc5 0x2c5a331c33d10f6 0x210c5428f8d21ce 0x198c71e888f110e) (w 0x188c128825704aa 0xfa43dd83730c52 0x5d2331c14f0a8a 0xe1a87fc06f020e)))))) (q (q (q (q (q (w 0xcbc385836321ce 0xfa41b783730662 0xe446cb43638002 0x440614984b88723) (w 0x30520b1c16902c5 0x1ad47bd51038652 0x44165348f189ef7 0x3bc280ec07b2039)) (q (w 0x139c54b4ef1a066 0x95c43e51078962 0x3d74082848ca213 0x22ec40188291662) (w 0x21aa246c371105a 0x3ccc59b482d84ae 0xeae1d580c690d7 0x38d62aa85f91c69))) (q (q (w 0x3e8a799c69115e9 0x2f5a7d1c8311086 0x2f5e3eb87e11142 0x298a85fc0ad217d) (w 0x206c21c8a77083a 0x3e5c1098f5d166e 0x107611483290a8a 0x379221cc43912b5)) (q (w 0x1d0c4b84a639bc6 0x2cde1848db092e3 0x29aa6d8ca8119c9 0x11d41924de58292) (w 0x2df40178f24a217 0x2602886c73f025e 0x1bf4736510f8e22 0x3b7446c82a50dfb)))) (q (q (q (w 0x444423a8edca223 0x3c9638d8f249dbb 0x44462d285f10345 0x159c2a385490835) (w 0x16f44c745498ada 0x156c667498f82be 0x3122667c5b902ba 0xfac4554c4980f6)) (q (w 0x10321f5c80f19ca 0xc0c1dd86d11f12 0x44560948192a227 0x13be16c84ef0db5) (w 0x339a88bc61921d1 0x7e43244ce788f2 0x446e367893ca233 0x1eea53cca791861))) (q (q (w 0xcbc74e511d8c32 0x53c762511f875e 0x29dc634836e9d8b 0xc7418a4c6994fa) (w 0xc76540880e862b 0x1a6a221c0990885 0x425c221512184b6 0x18845f04443801a)) (q (w 0x26ec3ab83e9212f 0x40ec4d281e90f1a 0x425a4d2c7971362 0x1d5c1f789b183d2) (w 0x154c7598da887df 0x352c1258f2e9377 0x24940178ba08497 0x2b347dc4f2f8e5a))))) (q (q (q (q (w 0x2ba2566c3bb0606 0x30e2574c1f3077a 0x12fa560c61b1582 0x3ac3994c3987d2) (w 0x226456a40eb81da 0x40ee68084c081db 0x31ea076cddf01d9 0x2b8a63dc51908be)) (q (w 0x7622a5c6110a96 0x244a0ecc88b1176 0x1b5646484c10daa 0x1dc2445c9a51371) (w 0x146432348bb9fea 0x2b546ee903a934b 0x49481849b999d6 0xef416f8648a063))) (q (q (w 0x18fc26d876ca077 0x26e60f189b8a12f 0x1c341b889790d2d 0x40ea4bcc7110a86) (w 0xb6465e512383e6 0x365c16d8bec85b3 0x9be028826e997b 0xeaa892c4751dd5)) (q (w 0x14344e743ab8b6a 0x449e26a80c6939f 0x2dca894c767074d 0x140c6d0512b8eae) (w 0x3522896c4e51b43 0x35261288831100e 0x32366c68c8d0025 0xd5a6c6c6651c41)))) (q (q (q (w 0x2c9e39f8cb7164e 0x940a881550229 0xca42108c151d3a 0x171c22a411587ce) (w 0x160e39b857f0b06 0x397430c8a9d1d39 0x404c7bb4a9d83f2 0x44be84285489cbb)) (q (w 0x3e8e3de8fa317a1 0x3442681c6391a05 0x1772898c73b0ed2 0x1cac445513382be) (w 0x400e19890028e57 0x2dc42bf85551a21 0x40e289ac73f026a 0x40e62bf857d0aaa))) (q (w 0x205289bc691140d 0x10e61948f5d0872 0x123240ac1331569 0x1f5c60d448d84ae) (w 0x44e630c814f0a9e 0x37d237bc6f71d6d 0xeb78dd2 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,67),(1,1099008066954502340),(2,207993875794555023565875363844),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,9187509990133973196998),(20,1531270605033340933),(21,8412530502476195242009),(28,73752924623208216073109653),(30,59243416400319521383055493),(32,6896712543703828602035422833614868),(45,6235476935654773530676),(47,64987179143083960426365063),(64,17613731421256547063769279142847102980),(83,24483625863555102978187268),(84,370271745889421828350556932640439307141124),(88,1013422626637553797),(89,4219246330294658315468693994274948),(90,47522051017484428944849675546773340177),(92,1040433780048076967),(95,62871743399174749788635270),(99,8043748802220925706402),(101,13023869716791220813832),(108,12886237208),(111,9408947493957323702462),(116,571997517233665424539738456211),(117,619044377583625476291826188443),(118,3726679198787596525600),(119,7748474768760792842387),(125,123615801299341883471872004),(135,761166618121920597),(137,15717068780756244143063044),(138,25389840558881911758618648),(139,1878126943325921333),(157,1121498022511059009),(161,3209972179399069605907),(162,262472607915901564627768909849),(166,239478005721006349672821270983615739864671376789094404),(171,1117016417478754461),(177,14362533913),(178,3449191),(181,129661980063560699528552469),(184,1013431426018943123),(190,1121523314164293729),(203,262466865186185465618499870747),(204,3137893),(208,10940022939),(210,66498963579883003948712076),(212,12986944728737795022865),(213,572010484829167689),(214,125907840344228),(216,65289669010057028514799751),(222,968391031363379333),(224,544751652366493385149285376148),(229,14020966683638172590112),(230,10551758312384275628054),(231,3468267136524231065622),(236,56993206157934504951763540400417611842),(239,105562780213273),(264,1121517267924459668),(265,15089819494550180372486),(266,1013431426018992285),(267,1121530463137759416),(269,69823399128566814393819289),(270,959372835650035865),(274,89464348029149190027550728),(275,4685936901222000140329),(280,1932099771184070729),(281,1108012516289085603),(282,6004316231099598000573751083728900),(284,1099004218327802025),(288,105565801316508),(291,810742502202318980),(292,1026915284316102788),(293,616563358684819084086921822376),(294,69823878703367138647023751),(300,27038962371691806019827908198121344988148683292676),(303,589386673847065438610858665177498918436904),(308,9408956488511255027847),(309,126455515512999),(310,126455112851590),(311,126455515504777),(315,1000287590675154022842518306838),(325,3210012724991264759828),(327,8265100717857529208985),(328,2398355979149968146454),(330,129757741752483),(333,69823350874150),(339,136903425769556),(340,17614096561584327188257083269163991089),(341,1769972931565568044),(343,99135754595081671299113028),(345,2150158270771006118245676865765422),(347,2109610781212689651809977171755033),(348,616563056195096252048049643652),(349,262470492037476332793661726766),(350,102266259734690),(356,11363685274753373192237),(364,130302598029444),(367,7708107958216597069662047487623200),(368,4685936921012739637289),(374,77078282337941328869294242),(375,8301971692405998690440),(378,9076838540037124849798),(379,16040190086),(383,25502253107),(386,169328750534692),(391,8449478080004202184840),(393,106115355779234),(394,102266460979345),(395,1040432680737775752),(397,73751411801025943365296276),(398,2150145887743171632728846970822662),(402,7933036810931807658129),(412,102266662445202),(414,262474119257666047147497807878),(420,235299515310100),(422,102266997989525),(423,139649050722388),(426,26296350424617603303677960),(427,846777897163456660),(432,1400637077976170516),(433,7708108024709214375021671574847492),(434,11363649242107861958661),(435,15237560097920201842711),(436,572013784034779161),(437,62870046267194771252543621),(451,262463237744544753136515039236),(456,33551454981412405991817260),(458,38387896273771601955954735),(461,1396172512890789910),(462,134155788198051),(463,1441221704109391904),(465,136903627808952),(466,9076897086833086128283),(469,4564091872093458728512109260570781),(470,122113314174702018139258909),(473,11363649248705133297709),(476,11806208965891655467037),(482,38387305766268417840873500),(484,869298643609600157),(486,6896234692501102830415020801843221),(488,74659618924862195027583140),(490,105565801316527),(491,1121531562246447257),(492,240186664672854735527751106568),(493,567041827846181653771925487748),(494,572010484829003836),(496,3568292112821534112498423335988793390680842272),(497,14905541226988472623148),(501,8194885793540530675554462311194649),(503,8523620417),(506,210015244501051),(510,17047224511),(511,9187451443338951557268),(513,73751264213558706180432020),(521,123160135065756),(522,1441187617906565137),(523,30528956037004786034933833),(525,262470492295739760873408970758),(526,1012665480980766080012795682857),(527,3468379739159299039239),(528,2398355981899552555040),(529,887298196832829572),(530,896305396087570564),(531,950348591616016516),(532,124804368744580),(535,13134550210374361784393),(538,2398355985746635202568),(540,3800484189479333339156),(541,11953868503918762827780),(542,32946918275626545650696196),(545,8043753306920064458885),(553,954875284611965060),(554,1026932878649892996),(555,1026937276696404100),(556,1026937276964839556),(558,3579060206902842753046),(562,13208364209916567166983),(563,262474421489161483201370275844),(565,12027736546106405347334),(566,6653437518339196800118881595760708),(577,963883583378350214),(578,5172623584951930333818784113606856),(579,1035945575865442438),(581,115154243088435036375621705),(582,31133566336097861371109398),(584,436884901540020260),(587,127008962699471),(594,3449113),(596,19647332235236435579535368),(597,4685936918815998222361),(599,671088027363876886),(606,1144034165945630846),(607,11806353092076257116189),(608,15053020595190753755202),(610,923326993851793540),(612,1585336894333050960),(613,932334193106534532),(615,139654687866976),(616,986377388634980484),(617,69823350833181),(618,119860593524899),(622,136353469243408),(631,15906668685),(644,631424986976031819071848169606),(648,292766963275636761),(650,8781663611061588770958),(660,1013429776953188485),(676,102762605759835960454053894),(677,436899197473046560),(679,1860038328989302806),(680,2150170652589545835751205056823317),(687,9150274191577006022788),(689,1878068120527716429),(702,990910679573102740),(705,616563056453364185377967079556),(706,170428463489046),(708,767597181818255697933941399602),(709,421964093214711990434680052442889994805252),(713,53332152926233),(715,77078245444445487419154622),(716,15385071003414905258044),(721,999917878962077846),(724,1013428127551529110),(726,1013428127954018461),(744,1121523314164293758),(746,32947139744644019507281964),(750,8523368657784918950023),(751,14093884496543492988990),(753,1265559329550417945),(758,628947897159993720095716720790),(759,1099005318041018564),(761,3210102804130436554759),(762,76775866442615785679896731),(771,1008927826794610843),(772,123160135106716),(774,257522057164172478927826354196),(806,74357239909522245437104278),(809,36059609722020470617676920475280834696),(811,338960786671930494340168389144995450560609),(813,136902620217416),(817,28318010486681759827908108544904938124103811014674),(819,15436906723),(821,262472607989657015175258251281),(823,69952773394358380187920401386791182358),(827,9187455947488468992152),(828,76774168810668620150808601),(829,8781681617762845589669),(832,129757741613220),(834,17114792032),(835,463918595878305799),(838,3579028655863706599432),(844,169883069751325),(847,55617266207344130883035289),(851,130857387475110),(853,4685968447312864198697),(854,71939609662750368669941926),(861,69823350874160),(864,229260254863442),(866,186922815889476),(867,65289853441461269392728214),(868,38387195238940657974779945),(869,238050777505840),(874,1010273923920893840564498743340),(877,130307430383788),(881,19647258394216945212899348),(882,436896998315434009),(883,1648386740299874350),(889,9371981930072179581093),(891,73753293571608184385577128),(894,8523413693781125963953),(905,75264118773201901591314632),(910,6936804533563372576901),(917,77078282130749906077515828),(928,14647097636781151133702),(934,7121289988698641997972),(935,999917878961578119),(938,1121531561441165465),(942,1720444883154198590),(944,572017632392921147),(948,73752998423698609201070285),(956,14093884496543895789647),(961,9408938487307757568178),(962,9002984003701568995476),(963,1040455223679312073),(967,16644030560),(975,1751936540138848260),(976,572008835561537558),(977,1769950938648330244),(978,1441187618107924505),(979,19647332181193240051105812),(980,170428664692761),(981,262462935697579810963568525328),(982,1823994134176776196),(983,1842008532686258180),(984,7748447747163028619411),(985,3578961113414436593686),(986,983009018693486852242998968324),(987,262472305868950137102397882384),(988,257506036793998641153001570312),(989,572008835561562137),(990,3547445),(991,29319919505397767626555414),(992,135805055565988),(994,11806353092076257058841),(995,3318029),(996,13134563722822712729673),(997,69825498693664),(998,3481873),(999,10330361346456203501573),(1000,46733271130132),(1001,38387896273750158592942105),(1002,990910129817165977),(1005,4685909891720340357152),(1007,3514649),(1008,3547417),(1009,3416349),(1011,3547421),(1012,3383583),(1013,3514655),(1014,3547423),(1016,3252517),(1018,2150158272886700134584116373004294),(1020,30830486416546752706707495),(1021,136899398729752),(1024,3210116292387920879638),(1025,3481897),(1027,3547433),(1028,14499618272979467206722),(1029,572024229797994543),(1030,101716705206406),(1031,1819512527466643500),(1032,1842030525603495980),(1033,32038674262801896899411984),(1034,73752444949314405024374917),(1036,14647043593583743614985),(1038,8523224521153614848135),(1039,25503309946),(1042,74357940935342691024519315),(1043,8449599696438547423365),(1045,53332153114649),(1046,1396185710386143273),(1048,3547447),(1049,14942340130748496445506),(1050,3113067),(1051,80273342496875),(1057,3547457),(1058,38387896273771601955635238),(1060,11474338740140002156585),(1061,108202661339683947062591529),(1063,3252585),(1064,69218862422775455957721223),(1068,9002839869819446468756),(1069,3481929),(1070,210015244443713),(1072,1878052727767580698),(1073,761198506106298407),(1074,14610298737421724516418),(1075,1121518367436087446),(1076,1878068121400131634),(1077,257522056684620191652699734036),(1078,262470492148165809933201719312),(1080,31435650338658765257310216),(1081,31132238211055851418157078),(1083,756685010740740136),(1085,30830486416546749686530052),(1086,571992889354297352),(1088,139654687866944),(1090,1108012517093875847),(1092,38387158345452511361024053),(1093,1474612),(1094,1121531561441042585),(1096,1026900988382969956),(1097,1335320),(1098,981901280825409620),(1102,1121531561441304760),(1103,864771401797632064),(1105,1143994578694602878),(1106,963850593599782998),(1107,1035942826683719814),(1108,8043753304170949574789),(1109,11806353092076257017881),(1110,1004369793622966304),(1111,3481957),(1112,2924897),(1114,13245230641827243393032),(1116,1121527164602982598),(1117,940871306116065728196103225372),(1118,3578997148808256847889),(1120,28723593324),(1121,423386198090915860),(1122,572010484828962848),(1126,1008886589873487968),(1129,3579091735399239286804),(1130,10330568534579856220180),(1131,238050911698966),(1132,972891882211819653),(1133,76775275912547318051971097),(1134,1040455222470844551),(1135,423386199433068564),(1136,8449581680390435315848),(1137,1031448024021803144),(1139,968391031027835033),(1140,65288783368158364619120776),(1142,14021065786471286882326),(1145,3137877),(1146,136354073264332),(1152,702640713217089569),(1153,1031448023216103557),(1156,9076798003793396162710),(1157,3800452665382795747381),(1158,900799093062967305),(1161,25502253147),(1165,210015244632123),(1167,3449161),(1168,140204444541157),(1170,8449559153044570308740),(1171,136904633729126),(1179,1261083213888143380),(1182,4501491998275928735817),(1184,64684615471117450009452608),(1186,571997516975338931219116343449),(1187,972894630655205523),(1196,186926976639044),(1197,11400551763843016368132),(1198,2287567419519688425480),(1199,4685909891720541642777),(1200,1585320400316006417),(1202,1031441426146336915),(1203,255044967753962747923567861785),(1204,9371972920119111884869),(1205,314468205850118609733897420808),(1206,869287647755051080),(1207,7859141737249454235781),(1208,9187577554023518503065),(1210,2398355975300804952081),(1212,7261870235288784176543076104953894),(1213,3210116313280722411545),(1214,4949465081598539405483612038176916),(1215,810733703357251649),(1216,1396172513494843433),(1217,8301940153461960220805),(1219,31133566520765789206003734),(1221,101715093651496),(1223,7933005276386017091719),(1224,1441187619047546897),(1231,238048629981209),(1234,12986944728737727979552),(1235,1040455773166575782),(1236,391848905736101908),(1237,8523395679381877997718),(1238,1878056575655485493),(1239,8302003217603390636168),(1240,572024229395439678),(1241,9187577554024457904281),(1242,18135842811238431282331656),(1243,11363649245956354228265),(1244,871594416375427377095636434969),(1245,41377170841316558818798286027558764676),(1247,170432825565209),(1255,126457260597391),(1258,7969880750134456926341),(1259,9371914347487110922366),(1260,139653010940109),(1261,32039670540121858879045636),(1262,1099009716087701668),(1263,12544240880419002884121),(1265,3579051200253008257049),(1266,257515709381282286892631638024),(1267,3136252754899148914708),(1268,98967322140813),(1269,3136252754899148898312),(1270,981897982156013608),(1271,30528587061584315375886356),(1272,3579051193653321211912),(1274,136349240836228),(1276,31435650338658765123092488),(1283,12618144956902162350105),(1291,7221260807318735326679160785797124),(1297,14021164861263834480684),(1303,170428463538214),(1306,3210116319875912900628),(1308,1531279404750774345),(1312,2150098845719447346883892655210500),(1316,10330568516986596392967),(1318,107598235323386772274356229),(1320,175926223011869),(1321,292768064196575254),(1322,1391671664324427798),(1323,1121523316177813670),(1324,2892057),(1325,126037305911852930515509316),(1326,3579091706258489786388),(1327,210015244501054),(1328,25636626526),(1329,421967749342211455522532582618571519180804),(1330,1711554782625964100),(1331,97020982960991158001016894),(1332,3416421),(1333,28412966809682178847457300),(1334,28412966809682178847457288),(1335,436896997308571656),(1336,1540340480477945881),(1337,1387155418501259289),(1338,9408812373322977894598),(1339,3383639),(1340,250090185097818263062808174617),(1341,10920936402532599889945),(1342,3383607),(1343,154485544763414),(1344,14942245541958624911366),(1345,25636626529),(1346,3416445),(1347,486442091439161376),(1348,549498534677430304),(1349,4501460470880117825568),(1350,7564052382712138514580),(1351,250079908047615781915729231880),(1352,10330613578271906013204),(1353,102265387180181),(1354,20937430271891785886033951411335774216),(1355,68916741666351189388239046),(1356,1040471),(1357,9150274186628532019249),(1358,314466089639638481471992438806),(1359,38387896201692564689485856),(1360,69824827408437),(1361,186922815889428),(1362,9408839395470833500310),(1363,7859209291242790887558),(1364,1855552871975280672),(1365,3383679),(1366,3137917),(1367,73751411787513494880026761),(1368,3121509),(1369,74357461319977529968500898),(1370,73752444949314405024301189),(1371,7969952822025367494789),(1372,1387137825643929625),(1373,101715093749800),(1374,4685909891720541290516),(1375,977386677893398592),(1376,436896997308899350),(1377,119302649348120),(1378,119303454654488),(1379,8117540287063797440665),(1380,65289410679057909577621637),(1381,3800484190580992712726),(1382,4501460453284643151904),(1383,2576128491667288936085707345477676),(1384,1589840495638331486),(1385,1724931989905735712),(1386,1585320400316342304),(1387,3449141),(1388,549492487161913373),(1389,12130544221903226470881691335905116169),(1390,15385052987366054633508),(1391,3416405),(1392,589385676195812714953657517110199597547526),(1393,3579091736498885148704),(1394,3137845),(1395,3514721),(1396,436893148682518557),(1397,12581147889260707692582),(1398,1873550777608962080),(1399,8523368657784919367830),(1400,101709120864280),(1401,3449173),(1402,115465033918161135642271766),(1403,1396207702229131317),(1404,28723593276),(1405,9003024534998502449353),(1406,8191327264457543041159),(1407,1720444884831944769),(1408,572004985794428953),(1409,2629943),(1410,2695449),(1411,689132662241525788),(1412,1112492474403037332),(1413,8117540287063462060180),(1414,227053312294950),(1415,1387155418031357977),(1416,136905774579798),(1417,1860056471401144342),(1418,1844845561750659186696),(1419,262470492037476332793191841836),(1420,314470321470415540720478142508),(1421,9002857885867424587923),(1422,3800358069446904061959),(1423,4685765755087962161160),(1424,7933005284632488460420),(1425,15385052987366054699085),(1426,9187446933140509212807),(1427,69219010019235597269770404),(1428,972895730502082695),(1429,69825498578976),(1430,8523409190731657134287),(1431,972890232944377992),(1432,3416373),(1433,7221166761353372383038208198746153),(1434,1117015858729361473),(1435,257511175503508768520681955336),(1436,119310501748822),(1437,119307279974472),(1438,30528992889953937791459348),(1439,3579051200253008281620),(1440,1724914395571945504),(1441,3514709),(1442,869295894495002760),(1443,1121514519011033236),(1444,8449622213886123122823),(1445,3383655),(1446,3468379719917845553172),(1447,19647258394216945212899336),(1448,9224371956933029240979),(1449,7859249834636969451655),(1450,136899399237656),(1451,7969862734086948462728),(1452,1010191112170163810792387452994),(1453,69825498456117),(1454,26296534932603932594405401),(1455,154484739457046),(1456,3121461),(1457,549468294953017369),(1458,20737638460),(1459,136903559987286),(1460,96723253011536644953047072),(1461,10330505466592283009046),(1462,74357940935341589365407891),(1463,226505100247108),(1464,7969952819276588228756),(1465,549468294953074717),(1466,69823350931488),(1467,1022438075987951764),(1468,64987179116064012466552977),(1469,9076770979995400183955),(1470,73752444949314401802985605),(1471,136903559659584),(1472,130855843790957),(1473,1819512527936544812),(1474,571992890830897190),(1475,9187433413538822389784),(1476,1396185707835703334),(1477,1855518784765788192),(1478,136903425425472),(1479,9371941405372919562268),(1480,9187509997278986576008),(1481,9076811514592278274198),(1482,4685765761686709780512),(1483,193520556818497),(1484,571992890965196832),(1485,1787965337157812228),(1486,65288783381671362859958405),(1487,2629929),(1488,1031448573777617060),(1489,27918327905),(1490,954868684588482621),(1491,972890232944361608),(1492,972894631259349128),(1493,8523538517),(1494,1121498024121794712),(1495,3449175),(1496,4685864854624353722433),(1497,257520848090832965900827885576),(1498,186923084324932),(1499,69823350702109),(1500,84627943648308485461057558),(1501,3137847),(1502,4686022485557972975654),(1503,170430141087763),(1504,69521204585161854402232454),(1505,91817744539698),(1506,3449129),(1507,210015244501057),(1508,15238051006223510855705),(1509,25703694396),(1510,1040453574143418569),(1511,549492487161872416),(1512,169328817643556),(1513,229256362557500),(1514,14021128834667986165805),(1515,10367642179909597126688),(1516,1112492474403037348),(1517,46732801359901),(1518,170428463489062),(1519,13134545706772720951337),(1520,4686022487209387999264),(1521,1032498819066746064676133183556),(1522,8523620432),(1523,25569517665),(1524,19647332235247982129479712),(1525,95668787273862),(1526,9076870067985174610088),(1527,9076811512392852299977),(1528,4685909891720541601814),(1529,3514711),(1530,3210116313280856506393),(1531,170432825442329),(1532,89464348029142593159110694),(1533,1932090974889484317),(1534,25502408764),(1535,69825498333222),(1536,107598124629397786098835497),(1537,604180331256179953477579325604),(1538,1589806406750928928),(1539,3579091724402914983968),(1540,46733271146516),(1541,8412616123095850721344),(1542,1099004218328064196),(1543,126455716831366),(1544,549492485215731741),(1545,549492487161815069),(1546,19647332235247982129446932),(1547,188572754493472),(1548,10330505465492771381255),(1549,10330613578272711319569),(1550,1261083214357930006),(1551,1148555905367113890),(1552,4501491978483175751712),(1553,25501859891),(1554,3468379744108309430294),(1555,9187383865151929393300),(1556,8117414155484147056661),(1557,69825498357798),(1558,11806353092076122742801),(1559,176475978768422),(1560,99135643779503741924089881),(1561,1531279404348096585),(1562,193528073035808),(1563,122406174390860263425384454),(1564,11806488217657465602077),(1565,1711554781082255380),(1566,1787965337627713540),(1567,1783483730447679532),(1568,46733606690841),(1569,64079746868077093224218708),(1570,1121526064957112516),(1571,9076838540037124849815),(1572,29319919442325929816432660),(1573,74357940935341591244529842),(1574,136902083592256),(1575,1860056471401144358),(1576,1013428676904648840),(1577,10330613552982870114321),(1578,107598382910852910686052425),(1579,1121531561642467481),(1580,572010484829167681),(1581,1855536379099062297),(1582,140203236565127),(1583,1031448573777313925),(1584,65288783476248604302254213),(1585,7969822193993922060423),(1586,10330568523584135995417),(1587,226506643775508),(1588,1860034479557951510),(1589,116561655931021),(1590,9002857884217016221747),(1591,3800421139085892173844),(1592,851279847053607069),(1593,9371594577066536345673),(1594,1711554781082320956),(1595,229253879201852),(1596,423386199433420853),(1597,31435871776152142173732896),(1598,756683907134595081),(1599,154487893917728),(1600,3579028655863706583048),(1601,13208337187768711561257),(1602,1396172513494769689),(1603,864776896871931929),(1604,4685896368825353682976),(1605,36876074875914471537483817),(1606,74357239914028594649202823),(1607,10330415389651463372805),(1608,7969822190145161576581),(1609,8117540287063797563573),(1610,871608923411475773052359835680),(1611,1585320401456832537),(1612,3210102802481169088534),(1613,1121531562515169464),(1614,9187442366312318672921),(1615,153933574250504),(1616,1121523316177961144),(1617,124830667713750492433276953),(1618,3136315805293932101652),(1619,1540347084392816662),(1620,89464237222577360865640456),(1621,292768064196624416),(1622,9076770979996205047831),(1623,846777897163235461),(1624,229252201357332),(1625,7969952822025031950489),(1626,4501460464282242752580),(1627,1022420481855627428),(1628,1022418282630906004),(1629,767607451451925758543548063766),(1630,40878588655868440846612844506568409132),(1631,15503483006),(1632,8302021240249378193558),(1633,9408852906269715513494),(1634,1040457422434017446),(1635,99135754568056224505733137),(1636,105565801275548),(1637,16644841536),(1638,8523368653936024158343),(1639,1148541614467260563),(1640,14362534021),(1641,16644841598),(1642,68010231787082155549687944),(1643,8301827554674377588872),(1644,15089733919008555704326),(1645,227054990139445),(1646,1013428676904665224),(1647,210015244632126),(1648,25388807397082652290990086),(1649,1035913683047817277),(1650,14905446628855839596585),(1651,8523368653936024232071),(1652,8412688192242479177875),(1653,193520556793888),(1654,19647332235236435579551764),(1655,1860056472475123774),(1656,7969961828125110313095),(1657,69824827367462),(1658,38387453479834795660148768),(1659,572010485298741280),(1660,572010485097414688),(1661,1585336894333083680),(1662,9187519004479382159494),(1663,170428463259667),(1664,123622995615123215392964633),(1665,1148554259388358860),(1666,170429872848918),(1667,382840055334641684),(1668,73752592536779443454517405),(1669,9408812373322977894601),(1670,8117540287063797440645),(1671,14942159953224739758086),(1672,981897982156210240),(1673,62870636594536924620849285),(1674,810733705035423879),(1675,99135643833552435346219033),(1676,1396163716596441095),(1677,68916741666347340694356100),(1678,62871559003799854209179781),(1679,1261030437799796743),(1680,175926222905361),(1681,14130629332913497522198),(1682,1589840493758890006),(1683,1261030437330010129),(1684,8117535783463566090397),(1685,25501859899),(1686,3579091735399373209620),(1687,1720444884831576111),(1688,1441187619047645216),(1689,1720545490481061935),(1690,32038895664264827462058000),(1691,136904230830144),(1692,8523395679932775022793),(1693,16644579454),(1694,972888033719361671),(1695,571978045544669192),(1696,65289927187903518518485139),(1697,40878426359450087458611458900663386260),(1698,170427591024662),(1699,139652338819167),(1700,15975348769684663377956),(1701,9187469457737461080260),(1702,1148555359436914878),(1703,208913987674157),(1704,1878058225996832845),(1705,25501900859),(1706,9187469461036398715076),(1707,193522570108953),(1708,69825498521617),(1709,13208337187768912715823),(1710,10330559509787811454981),(1711,421967749342159459622477478531062644752388),(1712,9076820523440800456902),(1713,421967749342159461738097653846165642330116),(1714,1071983720276877513),(1715,1148544913740849353),(1716,9003002018100078477460),(1717,905332389907144840),(1718,115465402853049207104331808),(1719,995412629462950021),(1720,1441221704109482016),(1721,292760366608547862),(1722,139654822863034),(1723,108312969494662),(1724,10330505466592283009044),(1725,175926223003680),(1726,10920940888539839766533),(1727,62871780364736985262334088),(1728,1040449725718405270),(1729,435579043755355389315240166095897453994016),(1730,175926222913568),(1731,1391629878721429524),(1732,8523368657784785150088),(1733,136354073288905),(1734,127008962420909),(1735,20871897185),(1736,604182447060917304153515196564),(1737,1711554781082427469),(1738,269902968788186869195566759980),(1739,4095636594410358423596),(1740,69823657410009289765077124),(1741,16710893632),(1742,4686022494356415168544),(1743,1441221704109490201),(1744,8043744301370278731862),(1745,69825498234905),(1746,210015244632158),(1747,66498484090639526938181777),(1748,604183655912936430039030988932),(1749,68916741666347340694462600),(1750,886461786031288140784654999584),(1751,68010268698602296885616785),(1752,17613995112394178078243424549562654726),(1753,25502916735),(1754,391859901187923993),(1755,193520556695584),(1756,3800322035702082773000),(1757,3800466168484559396889),(1758,1108012515215138985),(1759,616567892562480006419933610135),(1760,2398355975300804935697),(1761,119311306506264),(1762,549493036447744019),(1763,1121515609998917656),(1764,981897982156251301),(1765,4949472509843348838667799039115412),(1766,64382089111547529435299997),(1767,2941239),(1768,122408425186410819356295234),(1769,210560637673491),(1770,119688342092277903713206338),(1771,292754868647698440),(1772,170428664791065),(1773,8523188488507969568903),(1774,1585320400450560032),(1775,229254953082957),(1776,1288081174836748302),(1777,1396172513696170031),(1778,3468379737510031597588),(1779,1116979029519540358),(1780,1765480330611507246),(1781,7969952817077363474565),(1782,1148538315999994054),(1783,1787965337493454852),(1784,1148553160413692102),(1785,1387137825644060713),(1786,1121527164602982526),(1787,1148554810150936802),(1788,7859218307238809895077),(1789,12986944728737324933137),(1790,252559716987521837668862312452),(1791,228704928849985),(1792,65289410719601851297374341),(1793,1711434935388708924),(1794,9076770979996205637767),(1795,1144006668691431464),(1796,3579091736498884837398),(1797,69825498357789),(1798,25703735356),(1799,572008833883742237),(1800,1121523316177797284),(1801,1144037465621504206),(1802,7785431311701242953865),(1803,75264118746180302954217619),(1804,7969822190145161560199),(1805,262463237744553761983627837444),(1806,1387137824704405529),(1807,604183654732200676539210301572),(1808,125909249466541),(1809,1121527164602957921),(1810,1099008066954502308),(1811,1121526065091354820),(1812,9076770979996407218326),(1813,12618036868861838041110),(1814,1121527164602982497),(1815,3837386685926659637273),(1816,9187518998432739565764),(1817,9187586568370538487992),(1818,1031448024424554697),(1819,1531279404348022804),(1820,436899197472735254),(1821,1711543784623677472),(1822,1540278906820018201),(1823,75566940564456010818404530),(1824,9224493560170953719986),(1825,7563957791726800871560),(1826,169328817643540),(1827,9003002018649834406021),(1828,9187469459386929922181),(1829,3579051193653321211926),(1830,571992890830725145),(1831,572010481137696790),(1832,65288783422205409042309253),(1833,1585320400517308441),(1834,73751743860435318383739014),(1835,170430141308981),(1836,125908377215139),(1837,10330613566177009647636),(1838,3210116308882205909012),(1839,14611532850162588565536),(1840,25502113852),(1841,8117540287063193264261),(1842,72241804197143180798927044),(1843,1108012517094449353),(1844,1148544913740783817),(1845,8449455562006065258644),(1846,1071983720075550921),(1847,8449599694788474675347),(1848,75264081897717705106325636),(1849,2150098844510337037310529657520132),(1850,140203236565190),(1851,8449478083853298245780),(1852,8449581680390569533588),(1853,8523409190731657060485),(1854,8523368657784315347080),(1855,69824827531317),(1856,9187586568369598701721),(1857,69825498456124),(1858,9076770979996205965462),(1859,1040449724912705683),(1860,572010485298765849),(1861,8117414155483744403489),(1862,9187325324955051303060),(1863,29319587400947447055491097),(1864,9002984002601856114836),(1865,136903627546777),(1866,614081131044552416204174696464),(1867,9408879927867479834831),(1868,609138438938087789090121883673),(1869,9408960992110882447510),(1870,2398355985747843219478),(1871,13208765030283403345961),(1872,9187518998432538239112),(1873,35737684983840),(1874,140203236311206),(1875,1878068121400131637),(1876,314470018906806646047871598609),(1877,1261043631469543432),(1878,9076798002144061571207),(1879,8191327264457945718919),(1880,175928370536496),(1881,75263823593770421912248452),(1882,423374100778622995),(1883,1148554809681158270),(1884,9187519004480523280552),(1885,1035941177416278183),(1886,1040455223410761924),(1887,140204444541154),(1888,572017632325910560),(1889,10330613570575056158737),(1890,1445703311289425927),(1891,1720444883154165825),(1892,1396185707835727894),(1893,972891332455989384),(1894,436896996973330461),(1895,9002997515050206584980),(1896,193524851810398),(1897,8523368650087397916807),(1898,130855843766437),(1899,178283314408939000453610389508),(1900,175926223011865),(1901,968373436022988947),(1902,37555072413773234374656293013071904901),(1903,9003002018649833971859),(1904,27717001310),(1905,8302007728900203028615),(1906,8117288054694580748349),(1907,73752444949314405024342149),(1908,7969714099905612644361),(1909,7969930299079226892441),(1910,1071983719337238694),(1911,486445391383273513),(1912,9408961000908049268936),(1913,959366236768223379),(1914,9187577554024458166456),(1915,38387453493361538668937248),(1916,170434436251698),(1917,9187519006129790722216),(1918,1008885487811174433),(1919,208915396993053),(1920,1067471872433094792),(1921,896314743211597958),(1922,208915396993069),(1923,73752555643291296035217556),(1924,229251731570733),(1925,12027736547755672788998),(1926,1540284404713824278),(1927,609138438938087789090121859094),(1928,1540340480276619286),(1929,3800466176181677662233),(1930,609138741169542762574323712134),(1931,9187437930889862357145),(1932,107598235323386772274618404),(1933,1103503968993730758),(1934,1008926177124515936),(1935,972888033585143944),(1936,1261061223655587860),(1937,1148544913942175945),(1938,950360688592978068),(1939,69218825511269061470101669),(1940,2693517391279912386585),(1941,170430141186086),(1942,1031442526463664276),(1943,567040921078029975302104744073),(1944,1400689311288770625),(1945,7748727257969004527485739950465046),(1946,73752924623181824371146837),(1947,1121513417351659673),(1948,1720444884026662999),(1949,1121523316176773159),(1950,1585320400047841297),(1951,9076798001593970114583),(1952,1031448572972146821),(1953,1121523315975774305),(1954,14499438108649850052614),(1955,8449599694789079015572),(1956,235851754430489),(1957,1121523315103957145),(1958,127007486189734),(1959,1585336894332993561),(1960,28992069692),(1961,40878588655869047007023972055757717673),(1962,1117003217700716560),(1963,9150490364358582894632),(1964,122113314174702019414401056),(1965,69823915646403678127333508),(1966,11363649242107862130708),(1967,3457034754751937715054166334824410208079593478),(1968,828759099802173573),(1969,124809201172684),(1970,67103352950413652806238343),(1971,1040455773166313607),(1972,15717068780757343856017412),(1973,119687567288493311217205314),(1974,170978420686877),(1975,292766964483596310),(1976,1391626030229389320),(1977,990909029500002437),(1978,1022421581635739802),(1979,1396163717401845785),(1980,107598124516805045628854313),(1981,89464237222577361335427080),(1982,1108016365720846471),(1983,7969822190145161552008),(1984,27985281084),(1985,262474118076930293647676858374),(1986,7748194942240954458372908090081324),(1987,83573018345605),(1988,21542830140),(1989,1121522215726686392),(1990,1878068120661958733),(1991,10957937993567776972841),(1992,4685968444013389815833),(1993,170435509993494),(1994,1860038328989302809),(1995,3468379744108309454855),(1996,13208422760010325221414),(1997,6510272577),(1998,15385134050510213890067),(1999,1387154318989631524),(2000,1787976885251268612),(2001,15975173135897138208809),(2002,2787925302296982284059550938786404027631575174),(2003,4685909891719535009814),(2004,64987179224159199817810068),(2005,107606942200102011332534308),(2006,972888033585406088),(2007,2150158270771006118245676999983148),(2008,11806353092076256960529),(2009,9187509990133503131796),(2010,8449568166842304110745),(2011,63475284052849770200481939),(2012,1711434935388610605),(2013,1531279404348096589),(2014,1720444884832075841),(2015,1117003218775326857),(2016,69218862224589580804358277),(2017,140203236565158),(2018,99135754523020228232028167),(2019,1035947774888738918),(2020,1878056575655624777),(2021,9076870067985174896847),(2022,990910679572979859),(2023,250093206342352544623625445398),(2024,208914457567285),(2025,229252201357348),(2026,756690503667785768),(2027,10330505479785952739345),(2028,13134550211474074664996),(2029,1040457421158785193),(2030,2398355985748044521497),(2031,8264848494286016135264),(2032,102266461036706),(2033,6862949995027451101320),(2034,93702598165043754723098630),(2035,74357940935338842264133787),(2036,15089819494548301324294),(2037,9003051565391755419781),(2038,1116978479696093205),(2039,228704928907344),(2040,53332153090113),(2041,1878056573977665577),(2042,32945590051500394952376348),(2043,1108012517094187174),(2044,941353488532947080),(2045,127006882013350),(2046,828758550046359685),(2047,1824030971037630470),(2048,1071983718800367782),(2049,32038969419713175794016260),(2050,1076487319165960318),(2051,136354542051413),(2052,17114792000),(2053,53332153114689),(2054,4685909891720541642774),(2055,8264843959344669401113),(2056,1116984526607818884),(2057,170979897286676),(2058,139654620438613),(2059,136904231075936),(2060,130857387474983),(2061,1144011623473594384),(2062,4685864848026344169497),(2063,1031441425005715589),(2064,136349642924065),(2065,11806488200064071442464),(2066,30528586917451534510006291),(2067,3579091736499086163988),(2068,702645111263600673),(2069,1480744659223180397313852478398470),(2070,693309293558915852772340604950),(2071,1035911479930707992),(2072,65287897924442826694860933),(2073,1148554809681158351),(2074,1720444884026662977),(2075,71939794170730649237487797),(2076,4949452702198146650781497674596416),(2077,63145470000274934265454345815595417629),(2078,8449626720235536687237),(2079,30831113605845255811284996),(2080,1040457422299799716),(2081,1878056576058302537),(2082,1022576859608056048776135254020),(2083,9150544413602230616196),(2084,75264155657681749908463764),(2085,1031444175731146949),(2086,89462466222551896017911816),(2087,4685909891719199367190),(2088,10330505479785952755729),(2089,1540282755714834454),(2090,1396185707030372393),(2091,1076480171736342663),(2092,9187577554024525013145),(2093,1387164214594281513),(2094,9372067487464949284888),(2095,1121498022309003316),(2096,9187550532426760912993),(2097,154485410668564),(2098,2213847997219260776468),(2099,1117002668414541833),(2100,250093207596798706077256794153),(2101,32038895664264827327799312),(2102,572010484828979225),(2103,9371594577064925274121),(2104,1121518367436087494),(2105,549711271869839665271319838870),(2106,3210003713942310035476),(2107,69823399088010775026008198),(2108,1531270608053706825),(2109,6641530511650326749316),(2110,463918595274252313),(2111,1035951066040311847),(2112,8486511133005321936967),(2113,65894242622850078675615876),(2114,1585336894332985417),(2115,864776896872185889),(2116,1441187618040913952),(2117,235851754430529),(2118,8449568167941815607444),(2119,14611532732514844393516),(2120,68010268698602297355346065),(2121,972891882211803271),(2122,9371617095063800545304),(2123,14021110830164813267021),(2124,12618036868861837647879),(2125,65289669010055928265121957),(2126,69823435981517065460711559),(2127,4990044759108739292304481195294855),(2128,25388475337674377253666820),(2129,29318849481636657039179805),(2130,4685909891719535009817),(2131,17047683159),(2132,2150175607069564678944540112306220),(2133,77076990962261284754079877),(2134,9187519006129992007815),(2135,1589817399853654021),(2136,1099005318041018569),(2137,4501442454829589045273),(2138,572013781887393833),(2139,1062975420436652196),(2140,1261025489527685125),(2141,14905469169393964777511),(2142,74357719619455300811751592),(2143,7416370328338242347144),(2144,126458937524288),(2145,999917878962077875),(2146,9187478468785342161058),(2147,9003042556543233196165),(2148,11806208974137992618001),(2149,11953868503918762827785),(2150,68916667739741308687400985),(2151,135255433986211),(2152,127007083225174),(2153,4685801184391377315352472852832388),(2154,75264155698207547941265545),(2155,968389928563171462),(2156,4685968444013859577881),(2157,8707894651365021622478),(2158,1117009267901300786),(2159,604180935829842289425464361095),(2160,1121523316177870989),(2161,65289410579971019784634500),(2162,479135186863242091029777826669338405732384),(2163,14020966714974589665325),(2164,210015244501039),(2165,1117016417478811854),(2166,1121527164602958022),(2167,38387232159458098866987049),(2168,25577694894906750154112539950533017660213428428818),(2169,8265109703064537825376),(2170,7121289988698641997957),(2171,5050887035554963666348059941740569),(2172,9408852906269715611783),(2173,9187577554024525111465),(2174,15101132872),(2175,10330559509787341668357),(2176,65289669010057027776749735),(2177,2398355985748044546068),(2178,126034354072509867188887588),(2179,68916926151808524284928198),(2180,4685936901220724842504),(2181,8523364150336396927121),(2182,65289853400927223210385541),(2183,1396172514904227881),(2184,609131789255712095107709886614),(2185,454899299512557600),(2186,65289853400915678606860424),(2187,1720444883154165807),(2188,1585320400517603353),(2189,4501460464282242752585),(2190,572010484829003801),(2191,292768064599228438),(2192,13208364209366475784239),(2193,7708187255892936311700969948192797),(2194,69823436044572959949791385),(2195,8043748803320638677191),(2196,8080529691580627828890),(2197,571986293089927197),(2198,8744738593318865789014),(2199,7140250018099407967220364577243142),(2200,69823915673432424395046976),(2201,8523368657784918974599),(2202,4462664967283239635913613958684736),(2203,846789374361613980964590247961),(2204,38386973832950486069878801)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753631 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x44ee6f98b611e09 0x371408883f304b1 0x1ac421c8f8f177a 0xca411482570cc2) (w 0x95c4248f2a8873 0x2b4426448498652 0x22242358f0b09fe 0x44ec7cb88530872)) (q (w 0x15140008329083a 0x26fa20ec6190eae 0x361c55c44399b1e 0x13260a383290202) (w 0x265227fc7111949 0x2b464cc89970dca 0x3ae26c3c2571855 0x2c646cb4d8f8e32))) (q (q (w 0x3c2e30c90269b8b 0xec4174804b1c35 0x3f40888be1077e 0x1d5c4628ec11c12) (w 0x151430c8f0b0fb6 0x2d3612b8b4c8fb7 0x123234cc6991c39 0x2d44590448d8652)) (q (w 0x29825a8c7630c6e 0x10f24dfc9bf1776 0x18dc484443d89be 0x17fc5854f0b8e92) (w 0x34164188d049617 0x102795c4730961 0x39543c240419b6e 0x5747d44db78e7e)))) (q (q (q (w 0xcb47ce4f978236 0x3e7627686da865b 0x2c2a7d4c2ad0db5 0x1cec6b44b0b8b82) (w 0x409e01684ca9ad3 0x5a89ec63b0b55 0x2d6c49d4b6d96da 0x190c7e98898a27f)) (q (w 0x39f62dd8e7ca283 0x2c02227c44f0019 0x179c7204b01876e 0x16428a1c7670bcf) (w 0x363c77a4591982e 0x8c61188822982f 0x2d0c41088af1f55 0x5f42d34d8f9046))) (q (q (w 0x3eae015888a9deb 0x21ae59e870d10d5 0x2bba59ecadd1fdd 0x17ec0064fef8e5a) (w 0x186420b51458c06 0x1bb432b44178a8a 0x4d420182ad0caf 0x2a9c0c1838aa28f)) (q (w 0x23484e514980a6 0x1c1284ec4790716 0x23cc79c4fa99f52 0x4244e989c51546) (w 0x8a443548f39882 0x391a435c4310d6a 0x11ec353514b9ade 0x4846d4514d8dd6))))) (q (q (q (q (w 0x35ba8a7d14b113e 0x2054731872d1cce 0x43a41c88770a2a3 0x2aac4778a5f1e72) (w 0x30cc36888791686 0x105c2a28519127a 0x3eaa1c8c7570c32 0x4c462144179882)) (q (w 0x2214451493d9292 0x1e647f889d294bf 0x133c51385451887 0x454e39c8216a1d3) (w 0x19fc7f38a8d1e4d 0x1bd415e8c71188a 0x1ce43a18e210dda 0xcc443d4e218cca))) (q (q (w 0x43fc71e84fd0b12 0x1f8453b8ca31492 0x404c2b4888310f2 0x15a60a785450d12) (w 0x14443dc6f90971 0x29263328a5719fa 0x456a8e3b1b05 0x181c0df4d839aa6)) (q (w 0x37cc6a48c3e8c0f 0x30cc6c783051106 0x352619486b50452 0x220266dccdb1035) (w 0x8a46c789b7076e 0x3c9e1948a0b0d6a 0xedc1a0822113b9 0x24ec2df8ca120ba)))) (q (q (q (w 0x199439a832921d2 0x3f9e7938a3d1bea 0xe944f581d5037d 0x401436c8559057a) (w 0x10ac63584e90dda 0x255c708867f0072 0x2c3c55c83a90442 0x3f9c084807b14e6)) (q (w 0x43a42b089890e86 0x199439a83291416 0x6fe7938a3d1bea 0x389c1db842b18e9) (w 0x16fc65086f520ba 0x13a68748df51276 0x282c27481471771 0x2d0c3ef8f27147a))) (q (q (w 0x6fc3de88f11046 0x10ac7138968837f 0x1b661318ff689d3 0x2ee63cc8c4113a5) (w 0x3cf448b809b11d1 0x31dc4ab80f11132 0x25a41db8bdb1812 0x24ec1c485bf1942)) (q (w 0x43a43cc89d31772 0x6fc4d183291416 0x1ce487d41bf899e 0x222c74990e891d3) (w 0x40a24c75837e 0x31d449d8a0b1496 0x3c9e44087971466 0x3c4151806113d5)))))) (q (q (q (q (q (w 0x1cbc353835b0df6 0x228c1328f670902 0x3b627f3c71d1636 0x3f9c1d48c771076) (w 0x22040fc873921d2 0x222c1bf8c751276 0x28cc79389a3037e 0x3f6c4b44fe78f2e)) (q (w 0x3c9c4d18fe70856 0x2e42793c1bf1116 0x19947ad8fdb0062 0x13a437a8df49723) (w 0x2e444d1807b13e2 0x282c0df888b0ac2 0x1e5c5198f2712ae 0x40ea0dfcc751276))) (q (q (w 0x1e644e983bd1cc2 0x226447786490a32 0x220c56f8b431086 0x7bc0df8a3d13be) (w 0x31d449d8f2712ae 0x450587971466 0x13a65dc888a837f 0x43a40df85bb11d2)) (q (w 0x1c6483b8edc9773 0x26cc05090d3049a 0x15845dc893b0712 0x43a40df85bb11d2) (w 0x268c01584e8849b 0xca4114849089d3 0x41741c0888b0923 0x1e5c51984e91276)))) (q (q (q (w 0x28f412689a3182e 0x93687481bf0b0e 0x3bec274d0d510f5 0x11d41268df51936) (w 0x1d0c87481bf0b76 0x3d9c7ba8fe2837f 0x305487183a904ca 0xf9c10880f116f6)) (q (w 0xff40f485e50be2 0x141432784bd1466 0x39f475084b9088e 0x22741c289d31312) (w 0x23a444583290e86 0x286c5e6834f0b8e 0x12f2126c475037e 0x143c2bf8e910bca))) (q (q (w 0xa4c45186a716f6 0x11d4126808d0132 0x227439b8bcd0aa6 0x6fc50d85c70e86) (w 0x10fc27184b0849b 0x7d41f38b5c8be3 0xedc49d809f122e 0x222c446824d144e)) (q (w 0xe144e985c711d2 0x1d0c0df8a1b113a 0x10c02380a88c9f 0x9dc6fe86cf0f8e) (w 0xdc455c8fd1045e 0x2a147e98f090f9a 0x20ec41f8a7d1662 0x2d7420683e51072))))) (q (q (q (q (w 0x53c194800103ea 0xa7c17d901b076e 0x28f452586890ba2 0x222c138834f2082) (w 0x22741c289d31276 0x171c474824d144e 0x35c3278743111a 0x28ca023c1bf1436)) (q (w 0x11c25c86551f36 0xe144e9824d144e 0x286c2e38743113a 0x376a023c64f037e) (w 0x12dc22390e30e06 0x111c7d640a98972 0x11e42e890e3053e 0xd3c4c480470152))) (q (q (w 0x193c0df8a1b0b8e 0x111c6aa8442808f 0x262423c847121c6 0x193c0df8a1b0b8e) (w 0xd3c4c480a9008e 0x193c0df8a1b0b8e 0xdc4431840c8153 0x206c5988a7d1076)) (q (w 0x3b7c4ab81ed1572 0xedc32780470152 0xca41268a27029e 0xe14445893b13a6) (w 0x1cdc1a788e9111a 0x6fc50d889d0b8e 0x4745d640478e86 0x155c39b8fcd0afe)))) (q (q (q (w 0xd0466d8a268153 0xca411483b71d0e 0x274c4d1888b0716 0x1d41848b4e849b) (w 0xb5e16b86da84ef 0x12f4412869d0e09 0x245a221c4b908e2 0xac29f814f04ee)) (q (w 0x274c32a8a3303f2 0x343c5c18c688ba3 0x444c37188391d8a 0x28cc4ab8c870f4a) (w 0x12f40a785f90bfa 0x11d423882fb144e 0x174425c844308b6 0xd7c74883a905ae))) (q (q (w 0x315c19a81231276 0x43cc89d3049a 0x2a42ab87371496 0x410451e80471346) (w 0x1d0c44e85c7069e 0x3fea126c1bf1436 0x185c8914443901a 0x2a1442088a1192e)) (q (w 0x255c3ec87df0fc2 0x31c42ed814f02ee 0x1bb480281f90056 0x110c3cb87051466) (w 0x3a4425684a305ae 0x315c09189471276 0x3c39b89890002 0x274c12680610aae))))))) (q (q (q (q (q (q (w 0x171c02389a30822 0xd3c8208743113a 0x12f216bc1bf1436 0x2fac2fe86051e9a) (w 0x104416b83d50482 0x171c02380a9001e 0x6fc50d8743113a 0xcd4091835e8153)) (q (w 0x20ec61684ce8483 0x2744db89171662 0x22744e9838b076e 0x268c8208a3d0e86) (w 0x222c194824d008e 0xd3c39b80a90482 0x2a63cc81bf1436 0x24e04980871145))) (q (q (w 0x93619482290c19 0x286c2e384791a79 0x111c78f42d7837e 0x171c4c482d721c6) (w 0xb5e05481bf1436 0x3dcc2be81370715 0x145c5748a3287ab 0x35bc4ab86550887)) (q (w 0x11e423890e307aa 0xc244c484bb096e 0x128e4e989a3122e 0x14ac25e8443171d) (w 0xc242e8c65513a6 0x10fc4e989a3122e 0x111c87184790972 0x11c3cc82d70946)))) (q (q (q (w 0x26240548743113a 0x18360df8a1b0b8e 0x15fc09481350715 0x12f4221855512ae) (w 0x245c18487370a56 0x12e421f89d31346 0x128c22390e308f2 0x2274023879905ae)) (q (w 0x171c4c480a90e86 0x1e5c30681bf1436 0x1cb4442842685af 0x1d0c44e8d4b07aa) (w 0x138c2e844438b8e 0x286c4c484ad0886 0x24c48b8309037e 0x11c4d180a905ae))) (q (q (w 0x9da221c79913a6 0x7d413bc35f0752 0x1cc449d838b029e 0x452445183ff012e) (w 0x38c42588a2708f2 0x227439b834f1312 0x6fc50d85c70e86 0x1e644e980471346)) (q (w 0x2a416b8093122e 0x15e413b44a38886 0xe2c4d18737069e 0x2214397889d008e) (w 0x24c48b81f50e86 0x289c0a7879913a6 0x22c49d804f1b02 0x286c25184471146))))) (q (q (q (q (w 0x9de16b80a9037e 0x255c3ef88410f49 0x4124078813502de 0x7d4513814f04ee) (w 0x13c49d838b1b02 0x128c22388a30116 0x24c48b83090886 0x1e644e982d700c2)) (q (w 0x227402389a30152 0x11e0df8a1b0e86 0x13dc2f08393162d 0x6bc25f82fd0c92) (w 0x2b541de87a5192e 0x1f8c42088a10772 0x5e43ec87df0fc2 0x42544ab8c8700f6))) (q (q (w 0x292c000833b026a 0x11c50581bf1436 0x24e4e980f11466 0xe2c5478ca11479) (w 0x282c0b4807b03f2 0xca44e98271008e 0x1c1c5b940a99116 0x282c35a8229049a)) (q (w 0x37d2126c329008e 0x28f413bc66513ba 0x24ec0948957049a 0xd3c049888b0152) (w 0x28cc0df8a1b0e6e 0x3bd414f409381e2 0x4f40a782fb144e 0x5e40b9840d00c2)))) (q (q (q (w 0x208c59887df1076 0x222c1a783b71c8a 0x223449d81f911d2 0x2a60df8a1b0e86) (w 0x15dc2b980931346 0x10ac0df8a1b01e2 0xa7a049ca3313a6 0x11342138265110a)) (q (w 0x222c74c86fb200a 0x150c39685570aaa 0xd3c4c4857f11d2 0x24c1088a270e6e) (w 0x286c3a1888d1276 0x41bc5a7424d837e 0x2c5216bc2fb0642 0xa9414e8061049e))) (q (q (w 0xca41db82d705fb 0x53c51989d303f2 0xc452f43939276 0xa9416780b88063) (w 0xccc19a80310542 0x222c65c835d06ae 0x1cdc1a787510726 0x1d0c44680471416)) (q (w 0xb5a018c1bf1436 0x2e60a781f9076e 0x103407a82c10299 0x20e472283412172) (w 0x20bc53e8b310fbe 0x3a741ef80011052 0x7e4194814f076e 0x268c018824c859f)))))) (q (q (q (q (q (w 0x286c0498211144e 0x9cc1b84031837e 0x1f5c1aa8b4f14fa 0x7e40a78177076e) (w 0x222c194893b00f6 0x135c8028f0e849b 0x43a18303162e 0x295c51e43b99496)) (q (w 0x163c4db824f08b6 0x29f453b8b3106e2 0xee420688391076 0x3a7471c83e507be) (w 0xca40238a0b08ba 0x109a1dcc159076e 0x110e0c590310106 0x150c44581e90771))) (q (q (w 0x172c2bf85550e5a 0x8445138031049a 0x11c50589d31466 0x6fc50d87370126) (w 0xe04792857e849b 0x20ca1dcc7370b96 0xea48028f5909ae 0x15541af8e231c72)) (q (w 0x42bf87310e5a 0x21041ec87371496 0x282c03d81770fbe 0x24ec0a781f9008e) (w 0x844513834f0772 0x31b2226c1bf1436 0x30c47ac85890752 0x412c26b8a3d1066)))) (q (q (q (w 0x10ac5258001200a 0x21043ee885b14fa 0x5dc3eb8ca30fbe 0x128e375814f00f6) (w 0xaf419987671c7d 0x128c26385831b1a 0x388c78a86ed000e 0x9c439b89890e86)) (q (w 0x11c505807b07b2 0xee449d814f03f2 0x15bc1088a27069e 0x11360df8a1b089a) (w 0xea47ac8ad51065 0x4226872f06be 0x21041ec87371496 0x5dc3f088a10fbe))) (q (q (w 0x7e40238a0b00f6 0xd3c1dc893b029e 0x6fc50d8211144e 0x11343089052889b) (w 0x53c0bb87d714ee 0xee449d807b03f2 0x8445138031049a 0xd3c50d8a330126)) (q (w 0x274c0238a0b037e 0x85a018c7990f2e 0x38945994093870a 0x1dd43b886cd0e0e) (w 0x20843de88af11e2 0x93619483b70686 0x2c5c5cd83e519fd 0x18447b58d531f8a))))) (q (q (q (q (w 0xac35a82250036 0x292c0008a3d1b52 0x147c13b8a0b00f6 0x216c45086490a32) (w 0x1f845428a7d1006 0x5e43ec87d70fba 0x24ec03d81f91892 0x268c126888b0702)) (q (w 0x1d4c51989d30152 0xd3c3a187970f32 0x10ac0238a0b0e6e 0xc42bc85710aea) (w 0x9da054c1bf1436 0x6fc50d8737069e 0xeb45c1858a844b 0x1f7c4198a7d1082))) (q (q (w 0x2dac71c851f0fae 0x444c0a783d913f2 0x24ec03d81f90056 0x292c000888b0702) (w 0x1dc2126ca3d0d6a 0x22bc4788c010e0e 0xedc4db88210f7a 0x93651e824d0652)) (q (w 0x20cc61e8b831d39 0x1b44367875910ca 0xca40008fd10ee2 0xf943d54277876e) (w 0x1f1420683b31e7a 0x23bc42187bd15ce 0x35bc279827711e2 0x40419483b712ae)))) (q (q (q (w 0x23a449d888b03f2 0x6c12689a3111a 0x274c1128a3d1b52 0x1e5c3cc87531466) (w 0x282c39b8a4b0e86 0x15c42ba842b008e 0x6fc50d80310af2 0x16c42bd401b8152)) (q (w 0xada018c7370aa6 0x2c5c5c18ce504a2 0x38e46a98ad51066 0x1f8454288a12226) (w 0x435a8b6b0fb2 0x7e422e8a3d1496 0x9da054ca0b029e 0xd543ec822f150a))) (q (q (w 0x93c14f806102ee 0xb3c1db80b906e2 0x228a05cc88b0652 0x47409689d70bba) (w 0x78c52e42258aa6 0x3c42a985dd027a 0xc43258a330c1e 0x6c5a382251276)) (q (w 0x9360df8a1b0b62 0x190c45087bd1571 0x222c4ab832903de 0x9344518ce90242) (w 0x26ec307864b1466 0x384402387371312 0x89449d8031069e 0x286c2d8801b168e)))))))) (q (q (q (q (q (q (q (w 0x2b9c1a4424d837e 0x28cc0f786430782 0x9de433860f0c96 0x3f3c4e980931345) (w 0x28f419487370f66 0x9dc09e834f1c22 0x4dc445813312ae 0x16c4112893b049a)) (q (w 0x6c0188b4701e2 0x12f2112c1bf1436 0x28cc59685f90bfe 0x154c2d88031044a) (w 0x89600d81bf1436 0x292c13888e90171 0xd3c00d8e11147a 0x53c0fc845d037e))) (q (q (w 0x1e5c51980471416 0x268a05cc225144e 0x384405c80a98152 0x28cc0df834f0036) (w 0x11c1128a270f2e 0xca483440b99102 0xe0444583b71346 0x416451388811e96)) (q (w 0x1e5c5198a1b0e6e 0xd3c7088a3d044a 0x2e449d81bf0036 0x2204054893a8173) (w 0x2e42e585c31466 0x8945138a1b008e 0x6fc1a7801b1c22 0xccc7f082fc8037)))) (q (q (q (w 0x99414e40a9864e 0xea409188a305ae 0x2a41ac835d12de 0x7e41c9888b1312) (w 0x11c50587370802 0x170c5198751069e 0x2e42e5893b029e 0x89451381bf1436)) (q (w 0x1e3400dc8810036 0xf048318c64808f 0x2a64a18c870202 0x72a05cd14b1b51) (w 0x1f643ef8a851082 0xf7c88f41bf8776 0x89682b84b88397 0x2462126c23d164d))) (q (q (w 0x18643ab8ad9228e 0x1e64491878d0036 0xe8c496891d0cd2 0x1cdc10b85c3125e) (w 0x8f44ee42779256 0x24c415bc6651c5a 0x85c2e1892f04ee 0x97a13bc92b0e6e)) (q (w 0x210c570840505ba 0x413c47e804902a6 0x248c1f48ec70536 0xca43c687990036) (w 0x170c49782771116 0x1a241d18217125a 0x1cdc49a82710002 0x3a0c00d425f9256))))) (q (q (q (q (w 0x222c13bc3b70f1a 0xa6e1388af106fe 0x2aac35286dd1f79 0x2ff45c288e5049e) (w 0x1e5c49742cf8eae 0xa6e1c4829b05af 0x22343cb8b5b141d 0x1d0c14d83b704be)) (q (w 0x56c01287ac85fb 0xd041a183b31706 0x1ef45ee8371177e 0xd2619480011062) (w 0x3d4a17ec2fd008d 0x252420182ad0dda 0x1d5c30c8ad9160e 0x1ce414d878d0036))) (q (q (w 0x2b0c2448dc70b0e 0x24ac1eb8a0f11d2 0x25143a182fd1116 0x122420080d91256) (w 0xbf444588e91586 0x98c3978ff6870b 0x246409a840306b6 0x223412f83a9077a)) (q (w 0xbf44458739070a 0x295a12fc29b0e86 0x97c5c6429b9e22 0xbf444687fa85fb) (w 0x6a12fc74304be 0x1e5c50e878d1756 0xf9c74e42fd84be 0xedc1678046870b)))) (q (q (q (w 0xca438c8743138a 0xe2410b88e91116 0x20c457b89c08727 0x116c47e8eeb0d52) (w 0x6c0d588891e72 0x1c641c9878d0df2 0x418410b888b0dba 0x97c3a1868911d2)) (q (w 0xe4e1c482fd0f32 0x11a1d6c3dd008d 0x3fc417e43b98356 0x27021ebc25f0a8a) (w 0x174c3cc83d70772 0xe4e17e825f0726 0xee63c683ef0035 0xbf43cc8393138a))) (q (q (w 0x40341e68aa28727 0xf7447b83b715be 0x11c2a280011d8e 0x24b43cc8923034e) (w 0xf3617e825f0726 0xf3448c83bd0759 0xbf41c98923125a 0xee449742fd8f32)) (q (w 0xbf474988e90b6e 0x1dfc5dd8ec88727 0x16842d3860f027a 0x2aac7de43ad87d2) (w 0xf5e09e8e9c879b 0x222c3cb8277125d 0x3afc00d42778726 0x16921ecc9b30e32)))))) (q (q (q (q (q (w 0x7543078e5121e6 0x1d5c5ca8bbd129a 0x1a9412783b717b6 0x1c6419487431c46) (w 0x16fc1c489b30e36 0xd02202c3d907d2 0x1dfc47e87bd076e 0x10940ae8d990c1e)) (q (w 0x1a8414e8f610442 0x101436e86fb075a 0x3d9c1ec83e90f2e 0x16fc4d987190e36) (w 0x222c19482770712 0xbf412f87430726 0x1fec13bc40101b2 0x21946f7836e8727))) (q (q (w 0x28e484280fd0222 0x2b7c6ef8ae70ada 0x23f447b88fb1062 0x1d5c19480010ef6) (w 0x1b741fd83d98862 0x44944e04405939a 0x1be44e4801b080a 0x328412f87990f1a)) (q (w 0x16fc8308e931116 0x9dc57882fd0726 0x32b4530425f84e2 0xfec41488f706ea) (w 0x9dc3cb89c685fb 0x23da12fc79904be 0xdca13bc5451f92 0xdd6000836f2006)))) (q (q (q (w 0xe4e3c683fb0035 0x2874202cbab141d 0x6c16b85bf0b96 0x3e8c7a8444d8f1a) (w 0x113462b888b0947 0x26641c982d70e86 0x6c3cc89c704be 0x1b7465e43938f1a)) (q (w 0x944408444d8d12 0x2a147c686d51712 0x23f447b82771062 0xc9c397844d1f7a) (w 0x2b147468a0f1762 0x315c0938f4b143a 0x222c4a683811d26 0xedc1de83bb075e))) (q (q (w 0x1d0c3ab83930752 0x271c51682d70002 0x6c12f89990f32 0xedc25142778f1a) (w 0x9de3cb82768727 0x392408e91330845 0x128e2a982110062 0x39ca256cdb71115)) (q (w 0xd0425ec001077e 0x15d674989408adf 0x3540e081830ea5 0x250c4e281fd0b7e) (w 0x1bdc194912b0356 0x6c11085751116 0x27044e1867f09ce 0x1b5c2f790e11d7e))))) (q (q (q (q (w 0x199471690b12262 0x9dc12f87430e6a 0x70629c84c70986 0x1ffc5fc90551a69) (w 0x44ec18283871052 0x363c07e811115ba 0x6c35a886b0eae 0x4885878d1382)) (q (w 0x8a419480c1139a 0x17cc3a08d48870f 0x1514194800110d6 0x15d420e80468aeb) (w 0x9dc1c389c50aeb 0xe1e12f89cd131a 0x2bc0948edf0349 0x44ac4a181fd0c0a))) (q (q (w 0x1cdc2e5878d0036 0xca411483871386 0x14e4263825f131a 0x27020d2c1c11392) (w 0x271400d89c30722 0x3a4c3c68f4b12e2 0x1a24445905f0e72 0x7044e481a504ee)) (q (w 0x128c54c89c4834b 0x8a489589430c0a 0x417c4e4801b0652 0x172c7a591310f1a) (w 0x9da0e0c4c70986 0x97c4e6898d0aea 0x1cb40bf85a6870f 0x1d0c75c84751d42)))) (q (q (q (w 0x2b7442b43918b7e 0x302c35a8539998e 0x1d4c1c885759382 0x1d0c1c389c50b7e) (w 0x7044e181a5120e 0x8a4334827701b2 0x15d21c3c25f131a 0x10744e243918cd2)) (q (w 0x6c1c884891d72 0x8a41c387191d7e 0x270c0d28907139a 0x36412f898d0382) (w 0x356400d438784ee 0x19948588ebf1382 0x241c1c389c90e6a 0x27020d2c277034a))) (q (q (w 0x25c44e2801b0356 0x417c39c8e930f1a 0x7044e181a51116 0x97c4c680d904ee) (w 0x1e3454c801a834b 0x40621c3c9c50383 0x5fc6c48bff0df2 0x11d460b872d0b4e)) (q (w 0x6c13b87431d72 0x222c19485bf0f1a 0xe4612f83871d26 0x2a0a20ecbc30d4d) (w 0x453c4e18f190332 0x27042df847b0902 0xf644e141999392 0x1b74375914f07f6))))))) (q (q (q (q (q (q (w 0x6642d3841d02be 0x8a435a912b1286 0x1cb432f86651392 0x27344c687430e32) (w 0x97c749888b0652 0x16fc3c6801b04ee 0x6661c889c1070e 0x425c3b690851b29)) (q (w 0x179425189c307b2 0xdbc6f9813d0b4a 0x20c43de8a8515ce 0xfec47e88f711f6) (w 0x176c2ac8a830c42 0x388c36e86eb1a22 0x1d5c1c889c10332 0x1e34445801b0652))) (q (q (w 0x6941c385bf1d26 0x1d0c06c898d139a 0x66613b825f0002 0x18841fd81dd17c1) (w 0x1fec3cc8198834b 0x97e32f8f428333 0xe1e07e81110979 0xe4a1c8c5551e0d)) (q (w 0x2214666439387d2 0x6641dc827687b3 0x1a9c09e8f928333 0x3fbc75c42778b4e) (w 0x408c6cb441d8b76 0x10c44ca44a39ae2 0x339414845599326 0x14de29b84ba8aeb)))) (q (q (q (w 0xfe43b68c971175 0x2f243d088e5112e 0x53c3ab911d0c32 0x6642c1c0470aef) (w 0x1bb45b682bc8b17 0xcd42858d8d2162 0x1ce43a188a519fa 0x17463328f4112e6)) (q (w 0x38b42e884791491 0x6642c589970056 0x22e22c5c88b11d2 0x1e5c50e45d19492) (w 0x45140b884248bb7 0x14a629488d88bbb 0xd8a2f0c5d1152d 0x23943eb883121fe))) (q (q (w 0x38f4634888f1072 0xd8e2a283e9029e 0x176c00d87970809 0x7b440044058b16) (w 0x10163c684048b17 0x23f437c883104ed 0x6c4ec8bc70bc2 0x1cb42d083e70c1e)) (q (w 0x271c3a184751d72 0x3a844f645e18f1a 0x6c0308d0b1bda 0x225c3f08b1302ee) (w 0x26340fc86431142 0x1d4c1bd81990056 0x4f477d85870e72 0x1cb42d0860f083a))))) (q (q (q (q (w 0x1d0c23a88e91d72 0x17cc3cb85e08be7 0x1d4c1bd88e9080a 0x101644587430e72) (w 0x12da2f0c3bd0fa5 0x420a2f9c479110a 0x351c760460d801a 0x66464386dd0036)) (q (w 0xef4726464f9c46 0x1a864e3894d0d3b 0x6c30686050c9e 0x17cc67e84710f1a) (w 0x15542a985570ae2 0xdec47481990e5a 0x15c63a187390ea6 0x233445290a5197d))) (q (q (w 0x251c553864f913e 0x109236ac45b0b02 0x11a327c45b0c9e 0x23a4866813d1f4e) (w 0x186402346db8332 0x1b6c4e285910dc7 0x1d4c1bd8199190e 0x1b6e09e87430e72)) (q (w 0xef437bcb75008d 0x271c383c94d03da 0x17f42f58ef30db6 0x10fc222864f002e) (w 0x11c423a84790daa 0x1d4c1bd819908b6 0x15c455b87430e72 0x6642fe87068dab)))) (q (q (q (w 0x90476a8df88db7 0x2dd41d4852b0dd6 0x1d4c1bd89c7008e 0x251c47487430e72) (w 0x1b6c00b819903c2 0x1ce43a9837b138e 0x1c1e4a3843f0e86 0x40d41fa82c31b2d)) (q (w 0x23f41488c8905b6 0x1a9c418824f17d6 0x342c28782770036 0x179400b83e709e6) (w 0x10745e6813d0c1e 0xac4c6899703f2 0xdec47481990d12 0x3c3a187390ea6))) (q (q (w 0x9de4a38445087e 0x58e2c381630331 0x37e2161cbc91551 0x6e45f58241055a) (w 0x6c3788d910d4e 0x3b3c00b81e30586 0x1c1c13b81630f62 0x3c4a38123087e)) (q (w 0x15c439c88e90332 0xb0c02341638daa 0x89473e41b98332 0x381402785e50d4e) (w 0x265c43b841d179a 0x23a40cc85d10056 0x339a112c743156e 0x18144838d110a5a)))))) (q (q (q (q (q (w 0x7dc44f81350722 0x8940dc81f9190e 0x1ce43a9837b0332 0x1b542b88ab70e86) (w 0x222c202879702c6 0x89629580128373 0x3d34009427789c6 0x12e421f80510ba3)) (q (w 0x233436d82770962 0x1b540b181b9138e 0x1d4c1bd8571156e 0x101444587430e72) (w 0xfa46e041638f2e 0x664488878d0036 0x3c423c89991a7a 0x355455b857f0846))) (q (q (w 0x271c4bb8fcd0aaa 0x1d0c39c875306f6 0x10fc2e841b991d2 0x1d0c354872d1926) (w 0x2cbc11242778372 0x6e413b80510972 0x23343968ab68373 0x3f3447481b919fa)) (q (w 0x89622383d48373 0x3f3446684790371 0x1ce43a9837b044a 0x41220dcc8e90e86) (w 0x4d489a89070a5a 0x6640fc8c8703ee 0x1d0c39c875306f6 0xf5663f8a9084ef)))) (q (q (q (w 0x3c41a990410056 0x14ac89a90391286 0xdec4748199131a 0x9dc3a187390ea6) (w 0x2f24023452d8a2e 0x396c2e8c7d70ae3 0x1b560cc814f01e2 0x1cb42aa90570d45)) (q (w 0xaa36dc57f0afa 0x66236ac1990daa 0x3494322470787aa 0x4f4307801b1c0e) (w 0x265c20e8bcd0f1a 0x410436a893f0e0e 0x1b6c0788353026a 0x1d4c47485170a5a))) (q (q (w 0x9de3a182770e72 0x265c296cf91008d 0x14b401546d58332 0x1b7447481990daa) (w 0x27142e88c1a8a5b 0x1a9c296898d120e 0x12e40278051083a 0x66413b801919ce)) (q (w 0x1ce43a9837b11d2 0x33f20dcc1b90e86 0x8947e681b90852 0x1d0c39c875306f6) (w 0x11e432741b991d2 0x3f3411281b908ea 0xdec202879702c6 0x1ce40cc87430ea6))))) (q (q (q (q (w 0xaa0b1c88b11d2 0x1a942c386f5052a 0x10a4212817d0466 0x6643a188cd10ee) (w 0x29e4514417d91d2 0x6e64cc89ff143a 0x10ac228850b1c46 0x1cb42a9857d0906)) (q (w 0x5f468681370a86 0x3f34474819908b6 0x343439682f482fb 0x8960be88e90e86) (w 0x5f4112842905e9 0x5f67e688e90e86 0x1154112c78913b1 0x7060e08a1c84ef))) (q (q (w 0x1f5c5b5911d1381 0x1016023814f1792 0xdec64388e9219a 0x6643a187390ea6) (w 0x263488e8046883b 0x1d4c1bd841d0907 0x66486687430e72 0x3ebc335441d91d2)) (q (w 0x24140e5845d1c72 0x44ce898d1326 0x33c202852d829e 0x75412482cd057e) (w 0x15463881c706be 0x1aa444284d704ce 0x1cc4396845509d6 0x4d46d4857d0db6)))) (q (q (q (w 0x6640e090cd083a 0x5f4003801111d2 0x1ce43a1875306f6 0xc413b86a6880b) (w 0x10142a990711c0a 0xc60be80070e86 0x1d4c2bf835313b9 0x9de33287430e72)) (q (w 0x1016375904b2159 0x11562be83531c21 0x22e413b85550809 0x1152018c17d0062) (w 0x14b222acca12096 0xafc0678177121a 0x71c12482cd03aa 0x31c215fc14f06be))) (q (q (w 0x1d0c20e82bf1fee 0x17402980570022 0x13ac27084d70e5a 0x15cc70f837b0026) (w 0x1f8439c80070e62 0x6e48668e3d111e 0x11fc2aa84550856 0xc422d817d0902)) (q (w 0x6e60cc88e90a86 0x27fc50e85e311a9 0x3c409a841d1332 0x155422a81b90afa) (w 0x116c47481990a86 0x5f4018848108fe 0x23545828c308373 0x26644ff8a1d1452))))))))) (q (q (q (q (q (q (q (q (w 0x116c4748199083a 0x10ac0be80310902 0x15fc09a80f11926 0x1a9215fc7390372) (w 0x6e415f866504ee 0x1d0c0be803100ba 0x252c2f089c48063 0x1204353417d8eae)) (q (w 0x9de7ea898c8373 0xafe4e283bd1295 0x58c44587970061 0xdee8668a1c8063) (w 0x450a20ed1531115 0x389486d82bd0696 0x1ce437686f5052a 0x1a8214acd8d0cca))) (q (q (w 0x104c0cc82951c5a 0x66222ac78d0036 0x9dc5ba447f8d42 0x321c161802b131a) (w 0x1e3400d845508fe 0xc43cc8797083a 0x107644588e90332 0x11ec5f0860f20e1)) (q (w 0xdec01589ed0eae 0x6640fc83e90586 0x263454c802a88ab 0x6c474819908aa) (w 0x7844e344558f1a 0xab47ce90bc8a5b 0x1bac3518bed0a06 0x36a401d83fe8ae7)))) (q (q (q (w 0x15cc397872d06be 0x3c742968b750752 0x1e643cb8455138e 0x6c3a188e90332) (w 0x390201dc7390f1a 0xad419a85571aea 0x1bac7be8bed119a 0x1d0c4cc90f71e3a)) (q (w 0xa5215ac6650332 0xec15a8e2d0dd6 0x1ce43a1878d0ea6 0x17f4302879711d2) (w 0x222c018841d026a 0xac4cd403182c6 0x311c2d1403b9452 0x9142278e10852b))) (q (q (w 0x130428c8ef6856b 0x33e40008d0121e2 0x22ac18183e0883b 0x2aac420891b0efe) (w 0xfa400087d70fbe 0x50420e43e183f2 0x7e41f483e116d6 0x118c31187f487c3)) (q (w 0xd8c3dd8bb12236 0x26644e389ef0a8a 0x27fc5148a0f145a 0x41bd87570aee) (w 0x358414a437b9116 0x14040f084a2852b 0x2a1455590e71f7a 0x217c42b88551086))))) (q (q (q (q (w 0x183c14a845b1862 0xfa421887570d12 0x13040fa8d00852b 0x30c468b84f50f6e) (w 0x2b7c6a8891f1472 0x23f447b88f90fc2 0x10c435a8295178e 0x283c5168999138e)) (q (w 0x664000874313fe 0x381c3ab89b0852b 0xec14a802b131a 0xc40b1837b0b0e) (w 0x23a40cc87990f2e 0xa56445878d0036 0xdee3c686210035 0xc0c3eb844d0799))) (q (q (w 0x18bc58f81770396 0x1ec3ab814703c2 0xdec4ff8999138e 0x6643a187990f2e) (w 0x19943c6801b11d2 0xf360a38eaa86f7 0x2f1c20ec8fd0fc2 0x27fc4cc89c700f6)) (q (w 0x23a40cc87990f2e 0x11361bd878d0036 0x18ec6cc813d1975 0x33d447e88310fc2) (w 0x113e1f481f90efe 0x3a3c7608e8b1285 0x10ac22789c31382 0x113e22984e718d6)))) (q (q (q (w 0x312c22790d91319 0xd4c1a58351057a 0x389c7128219048a 0x38b436e86ed0dea) (w 0x1e5c24b837b089a 0x6643a187990ea6 0x1ce43c6801b11d2 0x38821a5cd8d0cca)) (q (w 0x1bd40be8e2506a6 0x1d4c2bb8e2d0dba 0x1e3400d81990f32 0xd2c3a182330e72) (w 0xc44458163052a 0x38841a9803886f7 0x162c22d894d1172 0x26644e3814f06c6))) (q (q (w 0xdec50e8a0f145a 0xa54332834b0466 0x1e5c3c687530036 0x23a40b180310f32) (w 0x222c39c81990e86 0xdcc79d8e3c8063 0x23f447c8831175e 0x6640a783e91f7a)) (q (w 0x58c68288fc82c7 0x6640a783e91f7a 0x6640b4867682c7 0x1d5c0b142958062) (w 0x116c1278bf482c7 0x58c36e88b90d4a 0x287475f801b07d2 0xa542e68a0f138e)))))) (q (q (q (q (q (w 0x199401881990e86 0x1a94127887c82c7 0x1ec33287431bea 0x222c5c8899913fe) (w 0x66401885b70b76 0x1d5c20e8fbc852b 0xa5436e8ebf0036 0x26644ff807b0cca)) (q (w 0x16dc2dd888b1722 0x16dc4e381990062 0x6620b1c03102c6 0x3cfc4ae429583c2) (w 0x1a9c351824f0e5a 0x347c6ae8e1a8697 0x1f846b8902319fe 0xfa400088431062))) (q (q (w 0x183c36e834a86f7 0x30c45e38fbd08b6 0x2b341bd885f11fa 0x1e3400d875707d2) (w 0x1d0c4cc807b052a 0x16ec4ff8431145a 0x66401885b71452 0xb8c0a38290852b)) (q (w 0x14046a98d9705ce 0x23f47dc8bc71f7a 0xb9e1f4875711e2 0x244455780f11fad) (w 0x3d9c40e82a30e5e 0x2c6c38e88cd04ca 0xbec1d483bd129a 0x210c3f0840b080e)))) (q (q (q (w 0x7841f4868905ce 0xa541bf878d0036 0x27fc44587390332 0xc42db8a290b76) (w 0xc42db8a0f138e 0x33fc331429582c6 0x3ef43b088fd1062 0xfa43ab85450002)) (q (w 0xfc16d8bea85cf 0x354c873833d159e 0x29f45428f8d1072 0x1a9c12783731052) (w 0x1d5c00086890dba 0x116c311862907d2 0xb9c46b88fc867b 0x1eec1b1833d1f7a))) (q (q (w 0x1e3400d875707d2 0x53c2448a2d1332 0x32d2173c199143a 0x1ae445f8809086e) (w 0x1d5c3dd86290c46 0x16c02385450002 0x28a424482e704e2 0x28b44e385d7143a)) (q (w 0xc40cc81690d12 0x16e3cb829502c6 0x16e02d8797141d 0x16c2e185b10381) (w 0xe64601405b8062 0x9347ed823d1566 0x16a0b1c6651b1a 0x2dac241405b8f32))))) (q (q (q (q (w 0x15c40cc41c18fae 0x53c3cc81c100b6 0x16c0f1805b0332 0x58c32b41c18332) (w 0xdfc2018233055a 0x175c09a87390e86 0x18f40cc81690b0e 0x222c018848900b6)) (q (w 0xe9489441638382 0x31c415e85550666 0x38b478a86ed080a 0x25cc86686651b1a) (w 0x1ce40cc87430b62 0x8ce02d80311116 0x312c24b87772279 0x363415e87390666))) (q (q (w 0x311c71686ed1116 0x6640b485d70902 0x122402d863d0062 0x34fa126c6650e86) (w 0x6d40668c7d03be 0xd6a0dac7990332 0x1ca41d381b50ea2 0x13841278055049a)) (q (w 0x22140098a5718d6 0x31c424b8481215a 0x175c39c83331896 0x6640b481630466) (w 0xaf4244863d0062 0x38b4376888b1b1a 0x1563a1866500b6 0x166c21283a51f6d)))) (q (q (q (w 0xad402a82f50b2a 0x1d0c15e83331896 0x222c6c686650e72 0x58c11985d7092e) (w 0x18f4018819902d2 0x16c71686ed0912 0xe742298e1080ab 0x1ce402a800b0432)) (q (w 0x12240b182331116 0x2104697839e80ab 0x34043eb87df1556 0xebc30e8b170982) (w 0x33e45cc8be10776 0x7e41f4875701da 0x266c4c6899d132a 0x222c00080550056))) (q (q (w 0x8cc3cc819900b6 0x156023848902c6 0x1b7436883c50ef5 0x23bc353876d0ee2) (w 0x2d0c13284811556 0x47c2b6889f10f2 0x69c44580f10262 0x393a0dac757139a)) (q (w 0x1ec40ca81e3028e 0x36fc2ca84810852 0x98c6de86d91ffa 0x302c4e481b50806) (w 0x27142d88b911386 0x122401887390332 0xdfc3a181630f32 0x1543c6801b1116))))))) (q (q (q (q (q (q (w 0xea421a416380b6 0x18402984291636 0x36f436c83171ffa 0xdfc3a1873904c6) (w 0xfa40cc81f91116 0x1543c6801b02c6 0x9940dc41b580b6 0x33ba0dcce230852)) (q (w 0x5e44d587d70c1e 0x12041518061009e 0x20646ea41df84ca 0x279c76089eb0282) (w 0x24f441b843101da 0x1b7437d81df1122 0x4c408f85d70372 0x6d420180f1026a))) (q (q (w 0xc439c81690002 0xdfc0d384890c7a 0xfa40cc81f91116 0x1543c6801b02c6) (w 0x1ce415b416380b6 0x58c0dac88b00b6 0x4c306405580aa 0x1543c683fc82c7)) (q (w 0x5f400d40558f32 0x433471686dd1de2 0x16c44581990382 0x5f602a87990912) (w 0x2e9428f895307c1 0x2b9c2038649077a 0x3ef447e88fb1086 0x6e61f48c870eae)))) (q (q (q (w 0x6e40e0ceb70035 0x1b740cc879900aa 0xc42d8805b1c5a 0x6640be85870056) (w 0x312a0dcc05b1116 0x17bc68882bd0666 0x384412186eb0dda 0x250c4e189f10856)) (q (w 0x199471681b912c6 0x1ce43a1807b0056 0x6643cc80551116 0x5f42d8858700b6) (w 0x1d5c3e9402b8062 0x3afc36e82770036 0x26340cc86651c5a 0x33ec02341b9927e))) (q (q (w 0x1c461e889910ca 0x392c56f851f0a32 0x15644ef89e313e2 0x222c00081b90076) (w 0x1e6464384890c7a 0x24fc4ce85870332 0xac4ca805b00aa 0xae018817d0b62)) (q (w 0x20643e48dd50c85 0x147c24988af1132 0x2cfc43f8adf0282 0x471b89e713d6) (w 0xb6c407403b8862 0xeec5f08dd10636 0x1d5c07683a9075e 0x250c4a983e916ea))))) (q (q (q (q (w 0x401d80f10206 0x1d5c608403b990e 0x27244a7817d87d2 0x5f44a4403b8076) (w 0x5f44e241b99386 0x16c4161817d9296 0x1e3400d803b0372 0x321c0188739036a)) (q (w 0x16c0cc879900aa 0xae015888b06fe 0x16a01dd11d1419 0x160c02d40558772) (w 0xc44e085bb138a 0x664015879900aa 0x171c2d889fc8057 0x27ec2dd8a0c8063))) (q (q (w 0x7bc02040558062 0x16e1da8fdc8083 0x15220dac1470f65 0x3dc47ae41b995be) (w 0xfec6928f4e83bf 0x359210cc1470c42 0x328423a8efb09d2 0x43547808e268467)) (q (w 0xac19d87990716 0x936650819902d2 0x9de24f86f91171 0x2acc14ac33716d9) (w 0xf6425c864f002a 0x3fac11c824d04ee 0x42c4733838b21aa 0x199465082330f32)))) (q (q (q (w 0xcec0b487430e6a 0xb0a119c1990056 0x8e623f817d190e 0x6c3cc81990722) (w 0x1864535424d8f1a 0x5f60be8c87029e 0x93407881210d42 0x1e640cc845b08ea)) (q (w 0x21ea13bc78d0036 0x9dc87686a90526 0x6640b487990716 0x1d0c3a9802b0676) (w 0xad6090839084ef 0x24119827708b1 0xd344124277802e 0x1d0c3a98d4b0b02))) (q (q (w 0x31044e342b78aba 0x3e444e142c3941e 0x66400d88f3141a 0x1ddc02342db8056) (w 0xa4c73e42db85b6 0x3d0c16d42e7934e 0xe2c17383178586 0xac19d819902d2)) (q (w 0xa5413b82b70f32 0x9de3a18753002e 0xade87686f9152d 0x8cc15b8475062d) (w 0x66401582b78f32 0x388c23f801a85cf 0x155440a86f91bee 0x26400684470976)))))) (q (q (q (q (q (w 0x9dc23a84790c9e 0xac19d87990716 0x6640b487430ea6 0x37ac871431b85ce) (w 0x433c35482650526 0x1e641c582e70636 0xcec0cc816904ee 0x399c3a187530056)) (q (w 0xc5c0cc42778e86 0x10c7c142e78056 0x16140ba8f5d05ca 0x223c41887e10f7a) (w 0x163c64c83bf0762 0x53c084854512f6 0x28745168a29141e 0x327450640438652))) (q (q (w 0x9dc39b82b6862f 0xaa13bc1990056 0x2eb215bc199062e 0xac19d816904e2) (w 0x24c568431b8332 0x270a19bc02b0332 0xb0c3728047223a 0x664015831b066e)) (q (w 0x1c6415b87430ea6 0x37b44df801a856f 0xac0cc8f1d0637 0xc6c44a43378c1e) (w 0xcf6307802b0332 0x10ac3f08937096d 0x42431f88d31142 0x145c2828337067a)))) (q (q (q (w 0x168454b813d0c1e 0x1d0c15b847515de 0x1cb411981990056 0xa4c5d6423384ee) (w 0x143c28286a70972 0x664015833b02d2 0x1d0c23a85a10ea6 0xcdc18d8f62866f)) (q (w 0x1d0c23a85a10c1e 0x1c6439681990056 0x1d4c3cc909c8637 0xcec0cc81690e86) (w 0xcde13b87190056 0x391c2fb80e30845 0x17f411c40e38af6 0x2a44e242398332))) (q (q (w 0x66419d897f08fe 0x108c30782b50056 0x8e42bd8e4701c6 0xcdc3cc8047049a) (w 0x1cb410f87271ec6 0x9dc119831b0e32 0x287431689be8153 0x3d34295910081c7)) (q (w 0x5a43cc838b08e2 0x1d4c015833b0332 0x2a413b87430e32 0x11d40be80468153) (w 0x3c42f8860508b6 0x6a10fce911a96 0x1e3431d42338f12 0x1c6417384751e36))))) (q (q (q (q (w 0x130c3a18217113a 0x8e63cc80a9098e 0x9364d382931d41 0x2a438c873705ce) (w 0x6a13bc2390f32 0x484072817d0f06 0x116c2ab8e9101e2 0xa4c04c86a90c9e)) (q (w 0x17cc71182770332 0x8e412682e7087e 0x2e9c3a180a90f32 0x2a412682e7087e) (w 0x87a072c2390f32 0x1e640548199087e 0x1e2431d417d84ee 0x3a842d082930d4e))) (q (q (w 0x1cb40be82b708ea 0x2a426384c30e86 0x3b22072c0e50472 0x14da0bec7571e62) (w 0x5f4023421f813e 0x37dc00d417d8056 0x3a740be83e90dba 0xedc10f891103ea)) (q (w 0xca416189c7087e 0x28740a780a90056 0x5f63cc819901ca 0x1c6c78d83ad0465) (w 0x1e6410b86dd138e 0x5f423a824d1cda 0x394054802b0e86 0xa4c11286a682fb)))) (q (q (q (w 0x2a423a8ea10b42 0x1c643a187530e5a 0x7d437b421782fa 0xadc21f821f1222) (w 0x24c4e383b7042e 0x664072817d0e32 0xb0a049c02b0152 0x5a43a1838b113a)) (q (w 0x24c015833b0332 0x1b7416d40a98f32 0xe2c60b889d20c2 0x1d0c04980a90f32) (w 0x664015833b02d2 0x162465140938f2e 0x25ec539881b14fa 0x42455140a98652))) (q (q (w 0x39658788231686 0x39450e841716fd 0x24c2dd85cd0332 0x5f601582290cd2) (w 0x19cc33886cf2195 0x1e7c1b8884704f6 0x1940378a7d115e 0x3d740ef881b1042)) (q (w 0x85e11483290002 0x2e0c10fc799157d 0x380c21d86750da2 0x1eb43cf84bd108e) (w 0x23c47bb8d1906e2 0x20843de8a7d115e 0x8a419480011036 0x41438485c7142a)))))))) (q (w 0x53c386854d042e 0x1224049817d00aa 0x87a10bc1990056 0xca410b8341076e) (w 0x24c0be802b0452 0x2178912 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,67),(1,1099008066954502340),(2,207993875794555023565875363844),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,9187509990133973196998),(13,139654688727166),(20,1531270605033340933),(21,16711999540),(24,1121515618521759816),(28,73752924623208216073109653),(29,64685353340880398324342809),(30,59243416400319521383055493),(32,58492928527080002236423593118786592788),(33,4624944051455533935312985045508121),(35,16711999614),(42,1121515609998917704),(45,292768064196550681),(47,64987179143083960426365063),(64,17613731421256547063769279142847102980),(73,136904701575369),(83,24483625863555102978187268),(84,609136323132810021302778109977),(88,1013422626637553797),(89,4219246330294658315468693994274948),(90,47522051017484428944849675546773340177),(92,4949472509238775234883043886080148),(95,62871743399174749788635270),(99,8043748802220925706402),(101,13023869716791220813832),(108,12886237208),(111,9408947493957323702462),(113,8265105185167567659033),(114,391859900382478361),(116,571997517233665424539738456211),(117,619044377583625476291826188443),(118,3726679198787596525600),(119,7748474768760792842387),(125,123615801299341883471872004),(135,761166618121920597),(137,15717068780756244143063044),(138,25389840558881911758618648),(139,1878126943325921333),(157,1121498022511059009),(161,3209972179399069605907),(162,262472607915901564627768909849),(166,239478005721006349672821270983615739864671376789094404),(171,1117016417478754461),(177,981900731069595794),(178,3449191),(181,129661980063560699528552469),(184,1013431426018943123),(190,9187518990728976572457),(203,262466865186185465618499870747),(204,16711999512),(208,10940022939),(210,69827176439837),(212,12986944728737795022865),(213,572010484829167689),(214,125907840344228),(216,65289669010057028514799751),(218,436884901539848217),(220,126034427787417572067147782),(222,968391031363379333),(223,154485746147360),(224,136904701681790),(229,35738087587862),(230,10551758312384275628054),(231,3468267136524231065622),(236,56993206157934504951763540400417611842),(239,250079908047615778067237208072),(264,1121517267924459668),(265,15089819494550180372486),(266,1013431426018992285),(267,9187518990728976556073),(268,69825498578969),(269,69823399128566814393819289),(270,959372835650035865),(271,1121515609864601664),(275,4685936901222000140329),(280,1391667815899611209),(282,6004316231099598000573751083728900),(288,9002970478057132163219),(291,810742502202318980),(292,1026915284316102788),(293,616563358684819084086921822376),(300,27038962371691806019827908198121344988148683292676),(303,1121523308258156641),(308,9408956488511255027847),(309,126455515512999),(310,126455112851590),(311,126455515504777),(325,3210012724991264759828),(327,8265100717857529208985),(328,2398355979149968146454),(330,74357940935334443680751763),(333,846826251026898296331381170198),(339,136903425769556),(340,17614096561584327188257083269163991089),(341,1769972931565568044),(343,99135754595081671299113028),(345,2150158270771006118245676865765422),(348,616563056195096252048049643652),(349,262470492037476332793661726766),(350,102266259734690),(351,963875883843239997),(356,11363685274753373192237),(359,74357461319945087193940018),(363,136899398991896),(364,130302598029444),(367,7708107958216597069662047487623200),(368,4685936921012739637289),(374,77078282337941328869294242),(375,8301971692405998690440),(378,9076838540037124849798),(379,16040190086),(382,1030040469593304517629970890790),(383,25502253107),(386,169328750534692),(391,8449478080004202184840),(393,106115355779234),(394,102266460979345),(395,9187442435581618331673),(398,2150145887743171632728846970822662),(402,7933036810931807658129),(406,15385134050510213914643),(412,102266662445202),(420,1072088114281993257530836820006),(423,139649050722388),(426,26296350424617603303677960),(427,846777897163456660),(432,1400637077976170516),(434,11363649242107861958661),(435,15237560097920201842711),(436,572013784034779161),(437,62870046267194771252543621),(442,93695662009124756369096708),(445,8782597827190822239197355724505113),(450,292766964483620886),(451,32039670441028920833007637),(456,9002997515050206601364),(457,69823350874153),(458,38387896273771601955954735),(461,1396172512890789910),(463,1441221704109391904),(465,136903627808952),(469,4564091872093458728512109260570781),(473,11363649248705133297709),(482,38387305766268417840873500),(484,869298643609600157),(486,153935990169608),(488,74659618924862195027583140),(490,29319661219429147270651924),(491,5571209478324951072800),(493,567041827846181653771925487748),(494,572010484829003836),(497,14905541226988472623148),(501,8194885793540530675554462311194649),(503,8523620417),(506,210015244501051),(510,17047224511),(511,9187451443338951557268),(521,123160135065756),(522,1441187617906565137),(525,262470492295739760873408970758),(527,3468379739159299039239),(528,2398355981899552555040),(529,887298196832829572),(530,896305396087570564),(531,950348591616016516),(532,124804368744580),(535,13134550210374361784393),(540,69825498357785),(542,4021840607618468773892),(545,35893435875760034625076810092987433105),(555,1026937276696404100),(556,1026937276964839556),(558,3579060206902842753046),(562,13208364209916567166983),(563,262474421489161483201370275844),(565,12027736546106405347334),(566,6653437518339196800118881595760708),(578,5172623584951930333818784113606856),(579,1035945575865442438),(581,115154243088435036375621705),(582,3800484171886341857302),(584,454916893040877609),(587,127008962699471),(594,3449113),(596,19647332235236435579535368),(597,4685936918815998222361),(598,534855084593248318369779728436),(599,671088027363876886),(606,32038784961277988551409668),(607,11806353092076257116189),(608,15053020595190753755202),(610,923326993851793540),(612,29139205857305),(613,932334193106534532),(615,139654687866976),(616,986377388634980484),(617,69823350833181),(618,119860593524899),(622,136353469243408),(631,15906668685),(639,3136176193705483616276),(644,631424986976031819071848169606),(648,292766963275636761),(650,8781663611061588770958),(660,8302016736648811298949),(668,2109620691987296771853490812387345),(676,102762605759835960454053894),(677,436899197473046560),(679,1860038328989302806),(680,2150170652589545835751205056823317),(687,9150274191577006022788),(689,1878068120527716429),(692,40878446666579801657499290447563137044),(695,6247244617233154960164267145445380),(698,8194355942810935578127153133518870),(702,990910679573102740),(712,3579091736498079531030),(713,53332152926233),(715,77078245444445487419154622),(716,15385071003414905258044),(721,999917878962077846),(724,1013428127551529110),(726,1013428127954018461),(746,32947139744644019507281964),(749,136903559741526),(750,68010231742054406217244806),(751,14093884496543492988990),(755,75567051244920453612658866),(758,628947897159993720095716720790),(762,76775866442615785679896731),(771,4543806984795933870967810870640780),(772,123160135106716),(806,74357239909522245437104278),(807,4685791280266009736590368900677657),(809,36059609722020470617676920475280834696),(813,136902620217416),(819,15436906723),(823,69952773394358380187920401386791182358),(828,76774168810668620150808601),(829,8781681617762845589669),(832,129757741613220),(834,17114792032),(835,463918595878305799),(838,3579028655863706599432),(844,571986292150345753),(846,69823350677529),(847,55617266207344130883035289),(851,130857387475110),(853,4685968447312864198697),(854,71939609662750368669941926),(861,69823350874160),(864,229260254863442),(866,186922815889476),(867,65289853441461269392728214),(868,38387195238940657974779945),(869,238050777505840),(881,1121523307318599767),(882,436896998315434009),(883,1648386740299874350),(889,9371981930072179581093),(894,8523413693781125963953),(905,75264118773201901591314632),(917,77078282130749906077515828),(928,14647097636781151133702),(934,7121289988698641997972),(935,999917878961578119),(938,1121531561441165465),(942,1720444883154198590),(948,73752998423698609201070285),(956,14093884496543895789647),(962,9002984003701568995476),(963,1040455223679312073),(967,16644030560),(975,1751936540138848260),(977,1769950938648330244),(978,1441187618107924505),(979,19647332181193240051105812),(980,170428664692761),(982,1823994134176776196),(983,1842008532686258180),(984,7748447747163028619411),(985,3578961113414436593686),(986,983009018693486852242998968324),(988,257506036793998641153001570312),(990,3547445),(991,29319919505397767626555414),(992,135805055565988),(994,11806353092076257058841),(997,69825498693664),(999,10330361346456203501573),(1000,46733271130132),(1001,38387896273750158592942105),(1002,990910129817165977),(1005,314468810091766587698415312928),(1007,3514649),(1008,3547417),(1011,3547421),(1012,3383583),(1013,3514655),(1014,3547423),(1016,3252517),(1020,30830486416546752706707495),(1025,3481897),(1027,3547433),(1028,14499618272979467206722),(1029,572024229797994543),(1030,101716705206406),(1031,1819512527466643500),(1033,32038674262801896899411984),(1036,14647043593583743614985),(1039,25503309946),(1042,74357940935342691024519315),(1043,8449599696438547423365),(1045,53332153114649),(1046,1396185710386143273),(1048,3547447),(1049,14942340130748496445506),(1050,3113067),(1057,3547457),(1058,38387896273771601955635238),(1060,3800484190580992548905),(1061,108202661339683947062591529),(1063,3252585),(1064,69218862422775455957721223),(1068,9002839869819446468756),(1070,210015244443713),(1072,1878052727767580698),(1074,14610298737421724516418),(1076,1878068121400131634),(1077,3726625148993387438100),(1078,262470492148165809933201719312),(1080,31435650338658765257310216),(1081,31132238211055851418157078),(1086,571992889354297352),(1088,139654687866944),(1093,1474612),(1097,1335320),(1102,1121531561441304760),(1103,864771401797632064),(1105,1143994578694602878),(1106,963850593599782998),(1107,1035942826683719814),(1108,8043753304170949574789),(1110,1004369793622966304),(1111,3481957),(1112,2924897),(1114,13245230641827243393032),(1118,3578997148808256847889),(1120,28723593324),(1121,423386198090915860),(1122,572010484828962848),(1126,1008886589873487968),(1133,76775275912547318051971097),(1134,1040455222470844551),(1135,423386199433068564),(1136,8449581680390435315848),(1137,1031448024021803144),(1139,968391031027835033),(1142,14021065786471286882326),(1146,136354073264332),(1152,702640713217089569),(1153,1031448023216103557),(1156,9076798003793396162710),(1157,3800452665382795747381),(1161,25502253147),(1167,3449161),(1168,140204444541157),(1170,8449559153044570308740),(1171,136904633729126),(1187,972894630655205523),(1196,186926976639044),(1197,11400551763843016368132),(1198,2287567419519688425480),(1199,4685909891720541642777),(1200,1585320400316006417),(1202,1031441426146336915),(1203,255044967753962747923567861785),(1204,9371972920119111884869),(1205,314468205850118609733897420808),(1206,869287647755051080),(1210,2398355975300804952081),(1212,7261870235288784176543076104953894),(1214,4949465081598539405483612038176916),(1216,1396172513494843433),(1217,8301940153461960220805),(1219,31133566520765789206003734),(1221,101715093651496),(1223,7933005276386017091719),(1224,1441187619047546897),(1231,238048629981209),(1234,12986944728737727979552),(1236,391848905736101908),(1238,1878056575655485493),(1239,8302003217603390636168),(1242,18135842811238431282331656),(1244,871594416375427377095636434969),(1245,41377170841316558818798286027558764676),(1255,126457260597391),(1258,7969880750134456926341),(1261,32039670540121858879045636),(1266,257515709381282286892631638024),(1268,98967322140813),(1274,136349240836228),(1276,31435650338658765123092488),(1283,12618144956902162350105),(1291,7221260807318735326679160785797124),(1297,14021164861263834480684),(1303,170428463538214),(1306,3210116319875912900628),(1312,2150098845719447346883892655210500),(1318,107598235323386772274356229),(1320,175926223011869),(1321,292768064196575254),(1322,1391671664324427798),(1323,1121523316177813670),(1324,2892057),(1325,126037305911852930515509316),(1328,25636626526),(1329,421967749342211455522532582618571519180804),(1330,1711554782625964100),(1331,97020982960991158001016894),(1332,3416421),(1334,28412966809682178847457288),(1335,436896997308571656),(1336,1540340480477945881),(1338,9408812373322977894598),(1339,3383639),(1341,10920936402532599889945),(1342,3383607),(1343,154485544763414),(1344,14942245541958624911366),(1345,25636626529),(1346,3416445),(1347,486442091439161376),(1348,549498534677430304),(1349,4501460470880117825568),(1350,7564052382712138514580),(1352,10330613578271906013204),(1353,102265387180181),(1354,20937430271891785886033951411335774216),(1355,68916741666351189388239046),(1356,1040471),(1357,9150274186628532019249),(1358,314466089639638481471992438806),(1359,38387896201692564689485856),(1360,69824827408437),(1361,186922815889428),(1362,9408839395470833500310),(1363,7859209291242790887558),(1365,3383679),(1366,3137917),(1368,3121509),(1370,73752444949314405024301189),(1371,7969952822025367494789),(1372,1387137825643929625),(1373,101715093749800),(1374,4685909891720541290516),(1375,977386677893398592),(1376,436896997308899350),(1377,119302649348120),(1379,8117540287063797440665),(1380,65289410679057909577621637),(1381,3800484190580992712726),(1382,4501460453284643151904),(1385,1724931989905735712),(1386,1585320400316342304),(1387,3449141),(1388,549492487161913373),(1389,12130544221903226470881691335905116169),(1390,15385052987366054633508),(1391,3416405),(1393,3579091736498885148704),(1394,3137845),(1395,3514721),(1396,436893148682518557),(1397,12581147889260707692582),(1398,1873550777608962080),(1400,101709120864280),(1401,3449173),(1402,115465033918161135642271766),(1404,28723593276),(1405,9003024534998502449353),(1406,8191327264457543041159),(1407,1720444884831944769),(1408,572004985794371609),(1409,2629943),(1412,1112492474403037332),(1413,1013427027905683604),(1414,227053312294950),(1416,136905774579798),(1417,1860056471401144342),(1419,262470492037476332793191841836),(1420,314470321470415540720478142508),(1421,9002857885867424587923),(1422,3800358069446904061959),(1423,4685765755087962161160),(1424,7933005284632488460420),(1425,15385052987366054699085),(1426,9187446933140509212807),(1427,69219010019235597269770404),(1428,972895730502082695),(1429,69825498578976),(1430,8523409190731657134287),(1431,972890232944377992),(1432,3416373),(1434,1117015858729361473),(1435,257511175503508768520681955336),(1436,119310501748822),(1437,119307279974472),(1438,257522057127396101964918497316),(1439,3579051200253008281620),(1440,1724914395571945504),(1442,869295894495002760),(1444,8449622213886123122823),(1445,3383655),(1446,31133308234798268361678868),(1448,5172559208745083154613084496306308),(1449,7859249834636969451655),(1450,136899399237656),(1451,7969862734086948462728),(1452,1010191112170163810792387452994),(1453,69825498456117),(1455,154484739457046),(1456,3121461),(1457,549468294953017369),(1458,20737638460),(1459,136903559987286),(1460,96723253011536644953047072),(1461,10330505466592283009046),(1463,226505100247108),(1464,7969952819276588228756),(1466,69823350931488),(1467,1022438075987951764),(1468,64987179116064012466552977),(1470,73752444949314401802985605),(1471,136903559659584),(1472,130855843790957),(1473,1819512527936544812),(1475,9187433413538822389784),(1477,1855518784765788192),(1478,136903425425472),(1481,9076811514592278274198),(1482,4685765761686709780512),(1483,193520556818497),(1485,1787965337157812228),(1486,65288783381671362859958405),(1487,2629929),(1488,1031448573777617060),(1489,27918327905),(1491,972890232944361608),(1492,972894631259349128),(1495,3449175),(1497,257520848090832965900827885576),(1498,186923084324932),(1499,69823350702109),(1501,3137847),(1504,69521204585161854402232454),(1505,91817744539698),(1506,3449129),(1507,210015244501057),(1509,25703694396),(1511,549492487161872416),(1512,169328817643556),(1513,229256362557500),(1514,14021128834667986165805),(1515,10367642179909597126688),(1516,1112492474403037348),(1519,13134545706772720951337),(1520,4686022487209387999264),(1521,1032498819066746064676133183556),(1522,8523620432),(1523,25569517665),(1524,19647332235247982129479712),(1525,95668787273862),(1527,9076811512392852299977),(1528,4685909891720541601814),(1529,3514711),(1530,3210116313280856506393),(1531,170432825442329),(1532,89464348029142593159110694),(1533,1932090974889484317),(1534,25502408764),(1535,69825498333222),(1536,107598124629397786098835497),(1538,1589806406750928928),(1539,3579091724402914983968),(1540,46733271146516),(1542,1099004218328064196),(1543,126455716831366),(1544,549492485215731741),(1545,549492487161815069),(1546,19647332235247982129446932),(1548,10330505465492771381255),(1550,1261083214357930006),(1551,1148555905367113890),(1552,4501491978483175751712),(1553,25501859891),(1554,3468379744108309430294),(1555,9187383865151929393300),(1556,8117414155484147056661),(1557,69825498357798),(1558,11806353092076122742801),(1559,176475978768422),(1561,1531279404348096585),(1562,193528073035808),(1563,122406174390860263425384454),(1564,11806488217657465602077),(1565,1711554781082255380),(1566,1787965337627713540),(1567,1783483730447679532),(1568,46733606690841),(1569,9372067455027410296914),(1570,1121526064957112516),(1573,74357940935341591244529842),(1574,136902083592256),(1575,1860056471401144358),(1576,1013428676904648840),(1577,10330613552982870114321),(1578,107598382910852910686052425),(1579,1121531561642467481),(1580,572010484829167681),(1581,1855536379099062297),(1582,140203236565127),(1583,1031448573777313925),(1584,65288783476248604302254213),(1585,7969822193993922060423),(1587,226506643775508),(1588,1860034479557951510),(1589,116561655931021),(1591,3800421139085892173844),(1592,851279847053607069),(1593,9371594577066536345673),(1595,229253879201852),(1596,423386199433420853),(1597,31435871776152142173732896),(1600,3579028655863706583048),(1601,13208337187768711561257),(1602,1396172513494769689),(1604,4685896368825353682976),(1605,36876074875914471537483817),(1606,74357239914028594649202823),(1607,10330415389651463372805),(1608,7969822190145161576581),(1609,8117540287063797563573),(1610,871608923411475773052359835680),(1611,1585320401456832537),(1613,1121531562515169464),(1615,153933574250504),(1618,3136315805293932101652),(1619,1540347084392816662),(1620,89464237222577360865640456),(1621,292768064196624416),(1623,846777897163235461),(1624,229252201357332),(1625,7969952822025031950489),(1627,1022420481855627428),(1628,1022418282630906004),(1631,15503483006),(1632,8302021240249378193558),(1633,9408852906269715513494),(1634,1040457422434017446),(1636,105565801275548),(1637,16644841536),(1639,1148541614467260563),(1640,14362534021),(1641,16644841598),(1642,68010231787082155549687944),(1643,8301827554674377588872),(1644,15089733919008555704326),(1646,1013428676904665224),(1647,210015244632126),(1648,25388807397082652290990086),(1649,1035913683047817277),(1650,14905446628855839596585),(1652,8412688192242479177875),(1653,193520556793888),(1654,19647332235236435579551764),(1656,7969961828125110313095),(1657,69824827367462),(1659,572010485298741280),(1660,572010485097414688),(1661,1585336894333083680),(1663,170428463259667),(1664,123622995615123215392964633),(1665,1148554259388358860),(1667,382840055334641684),(1668,73752592536779443454517405),(1669,9408812373322977894601),(1673,62870636594536924620849285),(1674,810733705035423879),(1677,68916741666347340694356100),(1678,62871559003799854209179781),(1679,1261030437799796743),(1680,175926222905361),(1681,14130629332913497522198),(1682,1589840493758890006),(1683,1261030437330010129),(1684,8117535783463566090397),(1685,25501859899),(1686,3579091735399373209620),(1687,1720444884831576111),(1688,1441187619047645216),(1689,1720545490481061935),(1690,32038895664264827462058000),(1691,136904230830144),(1692,8523395679932775022793),(1693,16644579454),(1694,972888033719361671),(1696,65289927187903518518485139),(1697,40878426359450087458611458900663386260),(1698,170427591024662),(1699,139652338819167),(1701,9187469457737461080260),(1702,1148555359436914878),(1703,208913987674157),(1705,25501900859),(1706,9187469461036398715076),(1707,193522570108953),(1708,69825498521617),(1709,13208337187768912715823),(1711,421967749342159459622477478531062644752388),(1713,421967749342159461738097653846165642330116),(1715,1148544913740849353),(1716,8449599695888791928980),(1717,905332389907144840),(1718,115465402853049207104331808),(1719,995412629462950021),(1720,1441221704109482016),(1721,292760366608547862),(1723,108312969494662),(1724,10330505466592283009044),(1725,175926223003680),(1726,10920940888539839766533),(1727,62871780364736985262334088),(1729,517287690242274546539372097997271720075296),(1730,175926222913568),(1731,572013784034877481),(1732,8523368657784785150088),(1733,136354073288905),(1734,127008962420909),(1735,11400556267444791484452),(1736,604182447060917304153515196564),(1737,1711554781082427469),(1738,269902968788186869195566759980),(1739,4095636594410358423596),(1740,69823657410009289765077124),(1741,16710893632),(1742,4686022494356415168544),(1743,1441221704109490201),(1744,8043744301370278731862),(1745,69825498234905),(1746,210015244632158),(1747,66498484090639526938181777),(1748,604183655912936430039030988932),(1749,68916741666347340694462600),(1750,886461786031288140784654999584),(1751,68010268698602296885616785),(1752,17613995112394178078243424549562654726),(1753,25502916735),(1754,391859901187923993),(1756,3800322035702082773000),(1757,3800466168484559396889),(1761,119311306506264),(1762,2576140869556192473976843096408108),(1763,1121515609998917656),(1764,981897982156251301),(1765,4949472509843348838667799039115412),(1766,64382089111547529435299997),(1767,2941239),(1768,122408425186410819356295234),(1769,210560637673491),(1770,119688342092277903713206338),(1771,292754868647698440),(1772,170428664791065),(1774,1585320400450560032),(1775,229254953082957),(1776,1288081174836748302),(1777,1396172513696170031),(1778,3468379737510031597588),(1779,1116979029519540358),(1780,1765480330611507246),(1782,1148538315999994054),(1784,1148553160413692102),(1789,12986944728737324933137),(1791,228704928849985),(1792,65289410719601851297374341),(1796,3579091736498884837398),(1797,69825498357789),(1798,25703735356),(1799,572008833883742237),(1800,1121523316177797284),(1801,1144037465621504206),(1802,7785431311701242953865),(1803,75264118746180302954217619),(1804,7969822190145161560199),(1805,262463237744553761983627837444),(1806,1387137824704405529),(1810,1099008066954502308),(1811,1121526065091354820),(1812,9076770979996407218326),(1813,12618036868861838041110),(1814,1121527164602982497),(1815,3837386685926659637273),(1817,9187586568370538487992),(1818,1031448024424554697),(1819,1531279404348022804),(1820,436899197472735254),(1821,1711543784623677472),(1822,1540278906820018201),(1823,75566940564456010818404530),(1825,7563957791726800871560),(1826,169328817643540),(1827,9003002018649834406021),(1833,1585320400517308441),(1834,73751743860435318383739014),(1835,170430141308981),(1836,125908377215139),(1837,10330613566177009647636),(1838,3210116308882205909012),(1839,14611532850162588565536),(1840,25502113852),(1841,8117540287063193264261),(1842,72241804197143180798927044),(1843,1108012517094449353),(1844,1148544913740783817),(1845,8449455562006065258644),(1847,8449599694788474675347),(1848,75264081897717705106325636),(1850,140203236565190),(1851,8449478083853298245780),(1852,8449581680390569533588),(1853,8523409190731657060485),(1855,69824827531317),(1856,9187586568369598701721),(1857,69825498456124),(1858,9076770979996205965462),(1859,1040449724912705683),(1860,572010485298765849),(1864,9002984002601856114836),(1865,136903627546777),(1866,614081131044552416204174696464),(1867,9408879927867479834831),(1869,9408960992110882447510),(1870,2398355985747843219478),(1871,13208765030283403345961),(1873,35737684983840),(1874,140203236311206),(1875,1878068121400131637),(1876,314470018906806646047871598609),(1878,9076798002144061571207),(1879,8191327264457945718919),(1880,175928370536496),(1881,75263823593770421912248452),(1882,423374100778622995),(1885,1035941177416278183),(1886,1040455223410761924),(1889,10330613570575056158737),(1891,1720444883154165825),(1893,972891332455989384),(1894,436896996973330461),(1896,193524851810398),(1897,8523368650087397916807),(1898,130855843766437),(1899,178283314408939000453610389508),(1900,175926223011865),(1901,968373436022988947),(1903,9003002018649833971859),(1904,27717001310),(1905,8302007728900203028615),(1906,8117288054694580748349),(1907,73752444949314405024342149),(1908,7969714099905612644361),(1910,1071983719337238694),(1911,486445391383273513),(1916,170434436251698),(1918,1008885487811174433),(1919,208915396993053),(1921,896314743211597958),(1922,208915396993069),(1924,229251731570733),(1925,1148538315999994006),(1926,1540284404713824278),(1929,3800466176181677662233),(1931,9187437930889862357145),(1933,1103503968993730758),(1936,1261061223655587860),(1937,1148544913942175945),(1938,950360688592978068),(1940,2693517391279912386585),(1941,7969930302377963323527),(1942,1031442526463664276),(1943,567040921078029975302104744073),(1945,7748727257969004527485739950465046),(1946,73752924623181824371146837),(1947,1121513417351659673),(1948,1720444884026662999),(1950,1585320400047841297),(1952,1031448572972146821),(1954,14499438108649850052614),(1955,8449599694789079015572),(1956,235851754430489),(1958,127007486189734),(1962,1117003217700716560),(1963,9150490364358582894632),(1964,122113314174702019414401056),(1967,3457034754751937715054166334824410208079593478),(1970,67103352950413652806238343),(1971,1040455773166313607),(1972,15717068780757343856017412),(1973,119687567288493311217205314),(1974,170978420686877),(1975,292766964483596310),(1977,990909029500002437),(1979,1396163717401845785),(1980,107598124516805045628854313),(1981,89464237222577361335427080),(1982,1108016365720846471),(1983,7969822190145161552008),(1984,27985281084),(1985,262474118076930293647676858374),(1986,7748194942240954458372908090081324),(1987,83573018345605),(1988,21542830140),(1989,1121522215726686392),(1991,10957937993567776972841),(1994,1860038328989302809),(1995,64987179224165797961343123),(1996,13208422760010325221414),(1997,6510272577),(1998,130307430523052),(1999,1387154318989631524),(2000,1787976885251268612),(2002,2787925302296982284059550938786404027631575174),(2004,8781677114163687981231),(2005,8412152194057900466201),(2008,11806353092076256960529),(2009,9187509990133503131796),(2010,8449568166842304110745),(2012,1711434935388610605),(2013,1531279404348096589),(2014,1720444884832075841),(2015,1117003218775326857),(2016,69218862224589580804358277),(2017,140203236565158),(2019,1035947774888738918),(2020,1878056575655624777),(2021,9076870067985174896847),(2022,990910679572979859),(2024,208914457567285),(2025,229252201357348),(2027,10330505479785952739345),(2028,13134550211474074664996),(2031,8264848494286016135264),(2034,93702598165043754723098630),(2036,15089819494548301324294),(2038,1116978479696093205),(2041,1878056573977665577),(2042,32945590051500394952376348),(2043,1108012517094187174),(2044,941353488532947080),(2047,1824030971037630470),(2048,1071983718800367782),(2051,136354542051413),(2052,17114792000),(2053,53332153114689),(2055,8264843959344669401113),(2056,1116984526607818884),(2057,170979897286676),(2058,139654620438613),(2059,136904231075936),(2062,4685864848026344169497),(2063,1031441425005715589),(2064,136349642924065),(2065,11806488200064071442464),(2066,30528586917451534510006291),(2067,7637681711578803675270),(2068,702645111263600673),(2069,1480744659223180397313852478398470),(2070,693309293558915852772340604950),(2071,1035911479930707992),(2072,65287897924442826694860933),(2073,1148554809681158351),(2075,71939794170730649237487797),(2078,8449626720235536687237),(2079,30831113605845255811284996),(2080,1040457422299799716),(2081,1878056576058302537),(2082,1022576859608056048776135254020),(2083,9150544413602230616196),(2085,1031444175731146949),(2086,89462466222551896017911816),(2087,4685909891719199367190),(2088,10330505479785952755729),(2090,1396185707030372393),(2093,1387164214594281513),(2097,154485410668564),(2098,2213847997219260776468),(2099,1117002668414541833),(2101,32038895664264827327799312),(2102,572010484828979225),(2105,549711271869839665271319838870),(2106,3210003713942310035476),(2108,1531270608053706825),(2109,6641530511650326749316),(2110,463918595274252313),(2111,1035951066040311847),(2112,8486511133005321936967),(2115,864776896872185889),(2116,1441187618040913952),(2117,235851754430529),(2118,8449568167941815607444),(2119,14611532732514844393516),(2120,68010268698602297355346065),(2121,972891882211803271),(2122,9371617095063800545304),(2124,12618036868861837647879),(2125,65289669010055928265121957),(2127,4990044759108739292304481195294855),(2128,25388475337674377253666820),(2129,29318849481636657039179805),(2131,17047683159),(2132,2150175607069564678944540112306220),(2133,77076990962261284754079877),(2135,1589817399853654021),(2136,1099005318041018569),(2137,4501442454829589045273),(2138,572013781887393833),(2139,1062975420436652196),(2140,1261025489527685125),(2141,14905469169393964777511),(2143,7416370328338242347144),(2144,126458937524288),(2145,999917878962077875),(2146,9187478468785342161058),(2147,9003042556543233196165),(2148,11806208974137992618001),(2152,127007083225174),(2155,968389928563171462),(2158,1117009267901300786),(2159,604180935829842289425464361095),(2161,65289410579971019784634500),(2162,479135186863242091029777826669338405732384),(2163,14020966714974589665325),(2165,1117016417478811854),(2167,38387232159458098866987049),(2169,8265109703064537825376),(2170,7121289988698641997957),(2172,9408852906269715611783),(2174,15101132872),(2177,2398355985748044546068),(2178,126034354072509867188887588),(2179,68916926151808524284928198),(2180,4685936901220724842504),(2182,65289853400927223210385541),(2183,1396172514904227881),(2184,609131789255712095107709886614),(2185,454899299512557600),(2186,65289853400915678606860424),(2187,1720444883154165807),(2188,1585320400517603353),(2190,572010484829003801),(2191,292768064599228438),(2192,13208364209366475784239),(2195,8043748803320638677191),(2198,8744738593318865789014),(2199,7140250018099407967220364577243142),(2201,8523368657784918974599),(2203,846789374361613980964590247961),(2204,38386973832950486069878801),(2207,9371630589918488993816),(2208,3579091721653531738144),(2213,73752444949314405359919237),(2214,127008023109798),(2216,609140252326772244314829594757)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753631 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xac19486e31849 0x53c2e685c7141e 0x1224049817d00aa 0x1632112c2170332) (w 0x206c53b858f207e 0x8ce12a84bd20b6 0x1be082806f03bd 0x8cc81281f9043d)) (q (w 0x53c10b822500de 0x5f402a8a0f142a 0x17340cc83290d12 0xac24480930b8e) (w 0x319c3c88abe80df 0x1d5c3b583b70036 0x29f47a288690516 0x197c1b7884d1052))) (q (q (w 0x13f435487f908d6 0x1a242c7858d08b6 0x24c19480010e86 0x53c127802b0912) (w 0xec47c1417d8332 0x3d141a28e45045a 0x3ddc7f282e50fee 0x5f444788310f7a)) (q (w 0xac19480010d12 0x77e0cc814f00de 0x1d5c79c825f10d1 0x221c5f988fb008e) (w 0xca434480431c7a 0x16ec2e385cd0332 0x10e334802b0126 0x5f40ef86c1110d)))) (q (q (q (w 0xac19d8043009a 0xc5c0cc404380de 0xac04985bb0b8e 0x2b7c084856680df) (w 0x5f43718a0e82fb 0x10c1b88c251052 0xac194806f029e 0x24c2e385cd0332)) (q (w 0x11c88e821e8087 0x10c0378545141e 0x24c2e385cd0332 0x93c14d40438912) (w 0x23e44188baf06e2 0x1b7430c8f3911fa 0x283c5088e2d008e 0x171c2e6802b0652))) (q (q (w 0x6640a780430126 0x213c35b810e808f 0x2a41df83b1187e 0x3974332837105ca) (w 0x28b44cc8a292026 0x53c02381090dca 0x66419487430d12 0xac24480930b9a)) (q (w 0x2a603780478086 0x3844332842b0ad1 0x39437282211452 0x66401587430212) (w 0x10c24480930b9a 0x3c82087c06f0152 0x93c1b8882f0fbe 0xac19484a114ae))))) (q (q (q (q (w 0x283c0cc806f029e 0x171c0878a110b9a 0x23b20bec0430126 0xbd453b88f108b6) (w 0xd14003881b0f7a 0x1b3416a8221048e 0x1d0c0be8e271c22 0x9c401583290676)) (q (w 0x664037814f0152 0x171c0878a110cca 0xdc20bec0430126 0xca441887bd0ade) (w 0x1c53882f483bf 0x9c419d8743048e 0x284433285cd141e 0x8840ef888f0086))) (q (q (w 0x28540be80f5020a 0x1bc0a785c7021e 0xac0cc80930152 0xce42f381c4842f) (w 0xbd43b1800f01d6 0x40cc22084a11b92 0xb54168801b1c4e 0x23f410b8f390562)) (q (w 0x1d0c11089e903be 0x2a413885bb0676 0x252450a806f029e 0x38b436e86650e6a) (w 0x43c50885cd141e 0x3c402180930b8e 0xac0be810501ea 0x3ce40e040a98332)))) (q (q (q (w 0x93c1b8883111fa 0x2a470884a114ae 0x283c5088e2d0dba 0xca4037814f021e) (w 0x171c2e681990056 0x392021c0430126 0xdc40ba8a0f04ea 0x17340a780471522)) (q (w 0x206c53e81010b8e 0x10c55c88230fbe 0x66401580930652 0x1e644e0404380de) (w 0x7bc264802a808f 0x1a744e3406f8332 0x1e5c3c6801b0f32 0x3a12037c06f0332))) (q (q (w 0x24003914b02c2 0x1cdc0cc81690e86 0x2062049c5530b62 0x6a054c17701ea) (w 0x66401580e58872 0x2b9472240eb8f1a 0x36a430780f115fe 0x16c42a980931376)) (q (w 0xac1db80430e6e 0x42460440438eae 0x66400d8043141e 0xac4e383b712ee) (w 0x1e643cb894d0f1a 0x6a049c9210087 0x271c1db8093059e 0x1e6401583290e86)))))) (q (q (q (q (q (w 0x3ac3cb80430cca 0xf9c529404380de 0xac3c680e480df 0x10c0cc8797143a) (w 0x24e5b08e448087 0x3961df82c90edd 0x664015843901c5 0x1e5c00d80430b0e)) (q (w 0xdfc445401b8f1a 0x10e4218d9e8057 0x3052071c3e914a5 0x6b2075c32907d2) (w 0x40629a84412136 0x315c5e0800707b5 0x6c1ff87231c2a 0x43e4b284450ba6))) (q (q (w 0x3e1a0bec3cf1115 0x154c5f740098012 0x4a45b841998e8a 0x96c12e831c8383) (w 0x77e36e8b80838b 0x2eda10bce6105bd 0x16b4445421f83b6 0x8ce3cb89a0844b)) (q (w 0x1ea209ac1351115 0x8e61f38d07038a 0x418a126c819191d 0x49c445425f876e) (w 0x9d61db8c08824f 0x26343c683ef1345 0x315c44542778f32 0x6fc53e823884f7)))) (q (q (q (w 0x51c1f3911f0fae 0x2a1471d82388517 0x228444c88431062 0x51c88f828b1372) (w 0x18dc242423987ce 0xcd4445428b899a 0x7e412f81788527 0xad63ac8bce8537)) (q (w 0xade3678521150d 0x30440f9870b1829 0x1cec3b442c3876a 0xb3e1bc888a8593) (w 0xb6e44188f11875 0x6ce16d87e70365 0x222a16dc3d31115 0xe044454237846e))) (q (q (w 0xb961ac888a85bf 0x222a173c35d1115 0xf1c44542f586b6 0x4be097888a862f) (w 0x222a18dc35f1115 0xcec09c431d86ae 0x4c6098888a8273 0x222a08fc11f1115)) (q (w 0x48c445411b8236 0x4ae095888a8247 0x222a09bc1371115 0x1ce4445433586a6) (w 0xce639f888a866f 0x222a19ec73d1115 0xdf4445434b86ee 0x8ee11d888a869b))))) (q (q (q (q (w 0x222a199c3331115 0x8f444543538796 0x90e121888a847b 0x91a122c2451115) (w 0xd4444542478676 0xd5e563888a86a3 0x222a1accb571115 0x32bc445435b98e2)) (q (w 0xd7e659888a86bb 0x222a1b1c8e71115 0x32dc445437790b2 0xdf665c888a86f3) (w 0x222a1bfcbe31115 0x2adc445438199d2 0xe666e6888a8717 0x222a1cecd291115))) (q (q (w 0x39ac44543a59cee 0xeb672a888a874f 0x222a1dccedb1115 0xcec49243c78f62) (w 0x6f60de888a8797 0x222a1e7c7d51115 0xa3c44543d39e6e 0xf666a0888a851f)) (q (w 0x222a1f0cc611115 0x38044454403954e 0x105e5ec888a880b 0x222a187c30f1115) (w 0x1a7c445441d9612 0xf461e8888a886b 0x222a21bcb1b1115 0x407c445443b9e82)))) (q (q (q (w 0x113e19d8e70889b 0x41ea10ec21d1115 0x1d3444544538676 0x118e749888a88ab) (w 0x222a15cc2b91115 0x324c445446b9f9a 0x120e78b888a88ff 0x4372242c9471115)) (q (w 0xcec86f449f8676 0x128e19d8d148943 0x92a25ed0371115 0xcec797424b8676) (w 0x1326792888a898f 0x222a270d0f51115 0x2c9c44544e9a21a 0x906120888a89fb))) (q (q (w 0x222a19dc33b07b5 0x363444543db9f2e 0x14b652d888a8a1f 0x169229bcd091115) (w 0x1c6c38a86510cb2 0x286400d8a128a9b 0x1be0ac806e8ab3 0x431a2aed0151449)) (q (w 0x49401e45698cca 0x4963ab8b62807b 0x15be3b283330e65 0x1dcc11083a90635) (w 0x15ce2da8d888ae3 0x15de19983530635 0x1a0a0d1c5eb0345 0x22d4641458386fa))))))) (q (q (q (q (q (q (w 0x17144be458584ae 0x162e6bc8a088b13 0x411a092c3290249 0x16bc685458d9cc6) (w 0x1c2456c458f8aa6 0x16e1f3805a8b2b 0x6c623b81b11c51 0x3dcc08e88930849)) (q (w 0x224c262459b82d2 0x16b60b48f73023a 0x293c2c6812512a9 0x1e4c23f8d4b1272) (w 0x2bec38a81b10b5a 0x16d4299843f0aa6 0x3e9400b41b19616 0x4e42d485a3002a))) (q (q (w 0x1c5438f8e4708a6 0x10fe0d885530b6a 0x169a299c5b51651 0x32340b08b93224e) (w 0x17da2d6c5b517de 0x16a40d084d50c62 0x16b438f81610846 0x16a466080128343)) (q (w 0x83226ac4770b6a 0x14ec32e879b0a66 0x68426a859f0b6a 0x16b438a8e470af6) (w 0x6860d885530b6a 0x5c318843f1211 0x3c23580e10b52 0x6860d081b10b6a)))) (q (q (q (w 0x108c714817b135d 0x154c2da8c8d0b36 0x224c08e8f730362 0x57c26a417b82d2) (w 0x5ec38a857b0846 0x5a47b9811d1126 0x4760d885530b6a 0x13540bdc04f19b9)) (q (w 0x27d40d885b508ee 0x4842da8e630e8a 0x4842d6811d0342 0x6c42a9811d0342) (w 0x111c10889f4823b 0x15fc38a8c8d0afa 0x16d40d88553023a 0x242407385f68343))) (q (q (w 0x2fbc0d080170c62 0x4742bf87150e2e 0x4762a985b50362 0x24e44aa8125149d) (w 0x1e041758196824b 0x1b3c2a881cf03a6 0x6861fd87570da2 0x2a1453485710ce9)) (q (w 0x1d5c0d088688363 0x73e3ab8f848343 0x23f41b081a1065e 0x161c41788310fd6) (w 0x291c2d4813d09e6 0x1b441fd81d70cc2 0x189c43041a18d9e 0xcbc12d8197162e))))) (q (q (q (q (w 0x6841b78bf70e22 0x15840d886d10d9e 0x49486184f30002 0x4f478d85810856) (w 0x16d406386330aa6 0x25540ae8939148e 0x3cb451d86610c02 0x16a41fd875701c2)) (q (w 0x5c0cc858f149e 0x5408e85ff0bf2 0x1f6460e8cdc81c3 0x4f406385b501c2) (w 0x24e4300895503ae 0x5c0cc85a902ba 0x5408e85ff0bf2 0x43046718b74818f))) (q (q (w 0x2544522893303ae 0x2cb42c78601018e 0x5c2d485b502ba 0x154c08e85ff0bf2) (w 0x12cc3a79026818f 0x5ec0b040e18af2 0x16d423785a9018e 0x38455a84ca82c3)) (q (w 0x224c2378f1b0aa6 0x18cc0b081691d5e 0x14ec063811d0b6a 0x31e08e879721d6) (w 0x2d2c1b6870f1905 0x56430d898681c3 0x1cc414985ac823b 0x39c54641618e4a)))) (q (q (q (w 0x1c5439282e681cf 0x65e35a8adc82f7 0x66612a815506e1 0x62a0d0c4411819) (w 0x6c604585bd02be 0x74e19483b51d39 0x252c0948c27021d 0x75e4b981d503e6)) (q (w 0x3ed41c480a11ff1 0x2e541278257132e 0x2d9c0eb801b143e 0x91a0ebca0d0652) (w 0x31141ff803705aa 0x83639087230f82 0x243c29f8e651da9 0xd1c598883b2192))) (q (q (w 0x8464cb8221048e 0x116c139827f0d2d 0x10343de8019068e 0x20ec45b88f10dfe) (w 0x197c3668cb11fa2 0x6c50f8ba10d02 0xb5650683b7088a 0x3c416a80370421)) (q (w 0x122402a89970036 0x8465068445076e 0x3ecc003802f1781 0x15400d82110676) (w 0x84650684450912 0x4c29584730031 0x91462288a509da 0x3ecc2be872d0aaa)))))) (q (q (q (q (q (w 0x283422284851cf2 0x2dd200cc48900aa 0x100444e8b11057e 0x24b409a894b03da) (w 0x1565068019025e 0x1b3415f8f8916d1 0x7b402a83350d02 0x4d4097894b125a)) (q (w 0x283422284010032 0xedc0498fd08033 0x1a043668799138a 0x368202aca0d088a) (w 0x12ec25b84a109c6 0x6c74082991782 0x18044a540938ea6 0x8440fc81ed143a))) (q (q (w 0x195450e4211941a 0x24b40c184bb03ae 0x27141db80930422 0x283422287530f32) (w 0x31120c1c0f100aa 0x1cb425d84b7225a 0x92c6aa8d4b0532 0x1d4c07880550306)) (q (w 0x24b202aca0d088a 0x15f40498211021e 0x27144b980551f66 0x6450684450f32) (w 0x20ca00cc799138a 0x1924321851f0c2a 0xa140118bde80ab 0x24e3cb8a248047)))) (q (q (q (w 0x2112087cc2f14a1 0x27120c1c25707d2 0x24c50e81d787de 0x92e5f38bfc8423) (w 0x844513878d1449 0xafe4578fd88423 0x84651287990421 0x31da16ac05519c9)) (q (w 0x2a0a08bc3b7022e 0xa4c17a42eb9796 0xd860938192865f 0x23821ffc1292119) (w 0x259472c8e150b92 0x111e271860a887f 0x58a259c3c11961 0x19f425b84e50a06))) (q (q (w 0x1cb42e484450e76 0x259472c8e150aaa 0x186c576443f887e 0x28c44aa84b303ba) (w 0x12c4045842483bb 0x28422744b38976 0x10944fa8429096e 0x11141af89651cb2)) (q (w 0x1cec2e4843f1dce 0x13561c48ff8889f 0x26344e58d87138d 0x1bfc340834f0276) (w 0x1e3426a820d0ea6 0xffc1af85610f32 0x3b9c2598ed30a76 0x10fc72c89650e76))))) (q (q (q (q (w 0x172404584b700ba 0x3c40ee413b888a 0x12dc23b813b0422 0xffc1af844f0116) (w 0x12cc29d85171cf2 0x172439d843f1dce 0x4ee72c844512ca 0x7760f783c106a9)) (q (w 0x1cec106c6ff0cf9 0x7744aa435f888a 0x88414c8c9b1272 0x18409d86ff216e) (w 0x158400c8a2483bb 0x2dd451940198e76 0x1e341e081eb138e 0x2534488892f0f32))) (q (q (w 0x4ec00c81dd1462 0xd7c390853f0a76 0xb405184530b46 0x182c2aa85e51cf2) (w 0x12c4271853b0a7e 0x28e09d8445096e 0x26401684c71cf1 0x1bfc34041dd888a)) (q (w 0xb401b84bb03d7 0x492016cf2d088a 0xb42298eb3154a 0x154c796813b1cb2) (w 0x6b41108698805b 0xb0c0e4816e806f 0x1f944e887df035e 0x387456b87951046)))) (q (q (q (w 0x7bc01b834f0f1a 0x88479680f10ac2 0x12ec030860b035a 0x111406385e5088e) (w 0x40412340378782 0x6b43c687530de6 0x255401b8a308203 0x12ec01781011272)) (q (w 0x16743058447035a 0x31c23a802d0bca 0x28c09d84450e76 0x130c8588486805b) (w 0x23c43668fd0805f 0x387414b87bd0e0a 0x1e6c76a89d1048e 0x129c0ee84130a16))) (q (q (w 0x28c2228bc1090e 0x255409d8939005a 0x1d1c71f40378442 0x39e44628f03069e) (w 0x28c42aa85e903de 0xdc23890eb0c16 0x28c01785610782 0x255409d89390e76)) (q (w 0x2742017c02d144a 0x121c209879b00b6 0x24e44aa802f2082 0xbe01680a30276) (w 0x6c24387970825 0xb6051802d005e 0x2340d088e30c15 0x128473c833b0e5a)))))))) (q (q (q (q (q (q (q (w 0x1cec01680070946 0x4e2016c13b088a 0x15f43968557207a 0x111439d802d0af6) (w 0x3b2c009402d8276 0xf2c21381a1011a 0x209c76f872d0aaa 0x111439d8e590af6)) (q (w 0x14ac428402f805a 0x155c0b183cb084e 0x3caa01bc4451cb2 0x12c202dc0130a56) (w 0x4842128429041a 0x1cec72c80371cf2 0xbc30285fd00b6 0x22a201bc445005a))) (q (q (w 0xbc2fe803703ba 0x132a016c445005a 0x1cb40b1805b0876 0x4d45b88e790722) (w 0xb4242873b1cb2 0x14ec305402f888a 0x131421384b108fe 0xb42428e59084a)) (q (w 0x424a01bc02f088a 0xe2a02dc05b0a6a 0xda051c43b0e5a 0xb4051844500b6) (w 0x16e5a5869a806f 0x24e451881ef07a9 0xbc09d801912aa 0x145c73c80f11c6a)))) (q (q (q (w 0x13443908ead2126 0x17942428e590146 0x1554222802d08fe 0xcd43404019806e) (w 0x1c8400c87530dfe 0x396405184d12126 0xdc2aa8e79090a 0x83439d8445005a)) (q (w 0x28c01b84d12126 0x1cec72c802d090a 0x15540b14019888a 0x99c7fb402d8aae) (w 0x281c7999044805f 0x29dc30c814f1f2a 0x1c8406f40379556 0x36740ef8a888147))) (q (q (w 0x23418740df8eae 0x48689c8d3a8203 0x33c069820305b1 0xc8c04384b500ae) (w 0x268412b8121122a 0x12245618e590202 0x28942e08a310ac2 0x290c22286810b5e)) (q (w 0x642e380072082 0x396c7c087d8810f 0x160c27e80f10752 0x40634086cd0e76) (w 0x23425a845b1581 0x21c55f8101071a 0x1224561813b029e 0x28942e08a310ac2))))) (q (q (q (q (w 0x111400c85af0b8e 0x1dd484588ee810f 0x27d412081018752 0x4dc080831a8243) (w 0x122439d8abf0242 0x1cbc2d78a250ac2 0x28c404386810d9a 0x111400c85c10b8e)) (q (w 0x104417341019742 0x48639782410246 0x113409b84110635 0x21c080812113ea) (w 0x1cbc00c85c70e76 0x21e22281eb1742 0x28c42d7861b1449 0x40600c85c70b82))) (q (q (w 0x228422d87e12059 0x290a090c6430b22 0x49612782571f86 0x1114080814f0241) (w 0x170451885af144a 0x171c2b084891586 0x28c456181e30032 0x158400c85c70b82)) (q (w 0x7dc61a41018912 0x245462987e11142 0x8f44d081010a7e 0x16bc512814f010e) (w 0x2b0c2e085c71462 0x21e00c85610912 0x23ba080c6ef0e09 0x4863668fd11e92)))) (q (q (q (w 0x1d5c30c81e31511 0x4844e88795149e 0x2b0c22286810d9a 0x170451885610912) (w 0x642e385af144a 0x50c7ff4139810e 0x203c1238a772132 0xc7c44b82e91b2e)) (q (w 0x2f846ce83b1077e 0x78c46280df0c86 0x1d5c1108a4713e6 0x23d42798d8b0c32) (w 0x7dc068891482c7 0xb4c06f851303aa 0x23d40b182cd1daa 0x25542fe86051b16))) (q (q (w 0x293c3ab86192166 0x15842448ac30f2a 0x16bc51285c11462 0x4e400c85c7010e) (w 0x7e430d914081a3 0x8840688abf076e 0x15842448ac30272 0x171c51285c11462)) (q (w 0x34604380190b5e 0x3d1c5bb81a10059 0x37e06884450e76 0x2e6c32389611ed5) (w 0x208c031806b15ce 0x37c0788347136a 0x145c29f852b122a 0x50c1db8a4713e6)))))) (q (q (q (q (q (w 0x12245618abf03f2 0x28942e08a310ac2 0x21c00c85af0b8e 0x12d453b8ca681bf) (w 0x3c4030881b1e8e 0x53c832835517a2 0x3442d78a25088a 0x171c5188ac303f2)) (q (w 0x2afc04383b70b82 0x37c24480190ac2 0x1e5485340df8442 0x37c2d78139944a) (w 0x2b0a06fc0190b8e 0x28c42b0848903c6 0x50e00c85c10b8e 0x1e5452786191699))) (q (q (w 0x26840788a43144a 0x15842448ac30286 0x41042d785c11462 0x111406f8ba116ee) (w 0x58e00c85c701a2 0x58c090c121157d 0x28c42b084891586 0x21c2d78a250b82)) (q (w 0x37c34080190b8e 0x4845614163888a 0x170451885610912 0x171c04385af144a) (w 0x111406f86810032 0x5cc1278b5e8243 0x39bc0998f57053e 0xca483a83c112aa)))) (q (q (q (w 0x2b0c090831f029e 0x289404385610912 0x3c400c85c70b5e 0x111406f8ba116ee) (w 0x50c0b1827101a2 0x29dc30c8af48033 0x90c18d40879556 0x37e29181a881a3)) (q (w 0x268411982771331 0x20c0af81888243 0x50e2dc90908267 0x58e216851f0929) (w 0x6a669782dd1f31 0x181a075c3b501d5 0x6be3048c6b09ce 0x85a0e4cae71371))) (q (q (w 0xc6a0eec4f7076e 0x7b451a41df92b2 0x28920f5c5450206 0x3f1a106ca091c56) (w 0x23d210bc8f50036 0x141c7e542338c62 0x1abc15f887e8483 0x2bf2123ce370862)) (q (w 0x57c2c38a091676 0x1ad47b3812084cf 0x190c6ee90a884ef 0xa6603c8b36852f) (w 0x44a15fc6af18a9 0x127424a801f008a 0x5040a5879e808b 0x52e1c18b448227))))) (q (q (q (q (w 0x29920d7c1af038d 0x1262161cadf150a 0x2dc0e8404d809a 0x1fb447e40b78c5e) (w 0xb36691877c83a3 0x5f418b81a30771 0xce410e83ad0846 0x4bc1678363079e)) (q (w 0x1d3c2f2860a8347 0x38640c786c70416 0x16cc09782cf02be 0x82e1e7836309ce) (w 0x48210ec7991461 0x5f418e42a5854a 0x18bc3138b1685a7 0x168c28284b885b3))) (q (q (w 0xbd2174c08b02be 0x48218bc7190e5e 0x8f40904323863e 0x8763cd821c847b) (w 0xcee38d873105e9 0xd1e093817d08a9 0xd5608d829305cd 0x13821afd0d121c5)) (q (w 0x82c2564383848a 0xeb6167812f0b66 0xc3c11d8b211a35 0x16f4050896d0296) (w 0x52e167848907b6 0x26c09982f701a5 0x145c29189150e0a 0x23dc1618be50d9a)))) (q (q (q (w 0xe9451d8a830862 0xb3c093817d03fe 0x1e645048a19063e 0x34e31e828f0296) (w 0x52e4aa87570349 0x8443cc8a4f01a6 0xdfc57640d3843a 0xa3e35a85230862)) (q (w 0x255217bcdcf1905 0xf644fa41a5834a 0xcba187c5bd131e 0x356448a431f8236) (w 0xe961678133065f 0x28241d281270349 0x27d43ab840f061e 0xe0c167833d063e))) (q (q (w 0xe96093814a8707 0xc4c20c81ff0349 0xe0c1d282f50666 0x87410882cf0eae) (w 0x28ec19e8a4f130a 0x68e10581a2834b 0x293c105c3a90495 0x2e8a0d2c21d034a)) (q (w 0x92e35a84310a5a 0x14841fd83c30169 0x2b9c32289150ee2 0x255409e87ed150a) (w 0x23dc47d81d5040e 0x10141ac818f11fa 0x92c5048b3b1506 0xeb41ae8a190c42))))))) (q (q (q (q (q (q (w 0xb3c00087570416 0x4ac523821d0422 0x2c842d340b58242 0x57c4c28a091676) (w 0x148c59f431393ea 0x1cc417243598862 0x7c41ac83130e36 0xc744aa80f10236)) (q (w 0x8741678347082e 0xc4e10881a31432 0x17b402f874b04d5 0x2cec59082e9017a) (w 0x7c40af83591412 0x49c08d895513ea 0x261410e863d01e2 0x245410881a31432))) (q (q (w 0x293c05a8249055a 0x17e06981a50cd2 0x2f60ae815f13e9 0x79c0c7828f1675) (w 0x874167805f0c42 0x2f40d18a190242 0x2d448a83130422 0x17e0d280d3149e)) (q (w 0x79e35a84310a71 0x2a4c167841d2221 0x7fc4fa855b0772 0x282459d830f0116) (w 0x924158805f03ce 0x48416783130442 0x2d40d18a19017a 0x6943348211149e)))) (q (q (q (w 0x82c48a821d01a6 0x282202fc21d149e 0x17c103830f0496 0x69405a81a31432) (w 0x87410882cf149e 0x17e3cc80d30242 0x17a05ac6cd09e1 0x9dc521405f8f2a)) (q (w 0x169a069cadd0d5e 0x57c0c780530676 0x190436588a08347 0x28240fd81a58a46) (w 0x22c54d89150c1e 0x692045c0830e9e 0x7544c589d10612 0x79e1de8c06834b))) (q (q (w 0x79c48a81fd12a9 0x27441f381d5034a 0x6945978a08834b 0x68c2d1860f1a06) (w 0x57c045818b0e92 0x72c2ba41f193a2 0x20cc2b2841b02a2 0xf9c30f861515d6)) (q (w 0x135c3598257034a 0x120447a8a091486 0x7c422d847d1642 0x5a406c80010a86) (w 0xfc003800f148e 0x1d240d1898b1e16 0x2744045818b03aa 0x3ec448a41a582be))))) (q (q (q (q (w 0x22844aa884303fa 0xf9c0ea8b9703ce 0x694552860f03e3 0x17c4e8808b0316) (w 0x1d240d1898b02be 0x340c552408b8422 0x69619c85531d22 0x16143fe870f1619)) (q (w 0xc2403c83e70506 0x1acc12b89150442 0x116c52182090636 0x99c7b2871b0e62) (w 0x18d487c8cc31b32 0x1c4e8816901b2 0x1d240d1898b02be 0x68c0458a308347))) (q (q (w 0x57c02f81a51432 0x390c48a408b8422 0x3ac47d882fb1536 0x79c45089551086) (w 0x7a41f381f1172e 0x68e681860f13a2 0x8845cb80d31131 0xe9c18e83171476)) (q (w 0x183c0d181211316 0x88406941a393a2 0xe9c18e83171476 0x40ac69641a5869a) (w 0x79c4bc8373050a 0x290c359825707ce 0x5a40cb8a3b18ba 0x22640f48749007e)))) (q (q (q (w 0x2d2c45088071062 0x65e4e88b97112e 0x5443d68d7d0051 0x339413f827306e6) (w 0x4840cb83e71d62 0x2b7c5428d53034a 0x22644218831100e 0x27440008b971142)) (q (w 0x1f2014c03f148e 0x126479e801f1906 0x91c33086af0f86 0x202442b8899116e) (w 0x3b421880d31486 0x16ac51d845b0902 0x291c000871b067a 0x43407d401f807e))) (q (q (w 0x33c1de80a50366 0x24540fe831512aa 0x192479e84c10a2e 0x1f6523800115aa) (w 0x20c40d289810241 0x62403e88a11132 0x120402980571486 0xc9c39883330b56)) (q (w 0xc5c110801f05ea 0x57c01f8169063a 0x2b9c41c8d82803f 0x20a44178a7d150a) (w 0x1cc012828080a7 0x15e1b981511736 0x203c62e91131475 0x15c12b82511486)))))) (q (q (q (q (q (w 0x2194672883d178a 0xf9c56a80551b06 0x2b7c2a481e900a6 0x2a146a9803f148e) (w 0xdb413c804480ab 0x41e4216871101ba 0x33941de88331b26 0x210c48f8eb1080e)) (q (w 0x354c02a88a11136 0x456f8a850a92 0x7a402983e7007e 0xb547584045948e) (w 0x11441d88991af6 0x18541f3801f1316 0x40f480290c3e 0x1d24523816901b2))) (q (q (w 0x16cc50c81a313a2 0x22c59d85b91462 0x2f4a00fc05f0422 0x101c74e883b0e16) (w 0x1162ae8a188053 0x28ca029ca9900bd 0x14c52740559532 0x290a029c7950f32)) (q (w 0xe14082570006 0x48202bc15918dd 0x57470b405f8112 0x1622039c5bf0036) (w 0xa84090407d8252 0x161c743835e8113 0x1bb4776408b8b7a 0xe1c0a88f5e814b)))) (q (q (q (w 0x2aec615836f0332 0x1e6452384010002 0x1ef441883fb0652 0x14c1d88a8311fa) (w 0x263c8978a08819f 0x1dc401f8a25019e 0x2b9c0ff8de71546 0x23ec4aa8adf150a)) (q (w 0xfec5418e0f11ee 0x3c43108799148e 0x365a01fc75700a6 0x9485040cf8a02) (w 0x7a40f0892e81a7 0x40a4807892e81b3 0x3ee0f48efc81bb 0x43647f81f91221))) (q (q (w 0x65e0fa81fb125d 0x6664aa81ed1271 0x68e3c683ef1145 0x1c4a086c1970219) (w 0x7f481841978036 0x79e26182c8834b 0xa2a0f6c3390a6d 0x8542ee41f18e92)) (q (w 0xf6047803c840f 0x160a104c6bd0ba9 0x7846c2420b867a 0x8763708394842b) (w 0x2a72123c6bd1b29 0xb8c0d4424b87d2 0x99e35890ee8353 0x482135c1fd0885))))) (q (q (q (q (w 0x15145fd42738712 0x9de3ab8eff11de 0x48213fc3190241 0xd2c0904237846e) (w 0xa0e19081208503 0x482145c3110241 0x27c090409b8136 0x2860508120813f)) (q (w 0x48204ac0950241 0x21409040918122 0x2360468120810b 0x48211dc23b0241) (w 0x98c090426184c2 0x996132812084c7 0x48211fc23f0241 0xa3409040998132))) (q (q (w 0xae0158120851b 0x482147c29d0241 0xa7c090429d8546 0x9b6138826c8243) (w 0x92214fc27117d5 0x9c41c6424984e2 0x106081804084e3 0x40e19e823d0d05)) (q (w 0x1d142df82730ea5 0x28425b42a18e6a 0x4ec4e142a38b7a 0x37c209dc9c91382) (w 0xbc414f42ad8e8e 0xb260348a408563 0x2b7463b833f1c6d 0x227a167c43115be)))) (q (q (q (w 0x1e5c46687990346 0x109435141a393ea 0x228c21486e9197e 0xb8e1db8b7485ab) (w 0xa241428bd520d5 0x147c3698a868513 0xb563a382d485d3 0x3ee4178cd2f1025)) (q (w 0xb5616a88a28623 0xc4e141820519ad 0x841a243198156 0x15ca010c10502ea) (w 0xce418d43218a76 0x291c00d8a3e8677 0xd163cc89cc867f 0x272a1a3c6211d11))) (q (q (w 0xd3600d834b8f32 0xaf21acc27f0549 0x2fe213fc27f0516 0xb2635a8ca90592) (w 0x1ffc034804d0509 0x8c41a0404d90ae 0x147c27a832b13b6 0x3dec24e849919ca)) (q (w 0x1eb435a82290862 0x1a643580fd0222 0x8a41958d8f0681 0x197c35442318d6a) (w 0x10c441088af1802 0x117c521874b20b6 0xb24127845b0422 0x4443ff83b70462))))))))) (q (q (q (q (q (q (q (q (w 0x4523886b01fa 0x20847cf8c328463 0x11b45ef88af10fe 0x84c429848f0462) (w 0x1ad4026806910d6 0x215c1db84310452 0x1a60008a470ffe 0x1ef44578f790681)) (q (w 0x276c2b2888310fe 0x1a424a81630a32 0x291c42b83b7009a 0x44435a82290862) (w 0x41ca026c9ad10d6 0x161c4c28a091676 0x12e2034c4cd0986 0x18cc11941638142))) (q (q (w 0x1b5c22586808427 0x8ce09a82d28463 0x398a164c05f0345 0x17f45a842d39ade) (w 0xb4e2c782d31bda 0xc72077c19b01dd 0xf9c881432b8752 0x63c5928fde8683)) (q (w 0x26404681a286bf 0xe0e2d38b2f0ab6 0xe26302844b0af9 0xe3623c82650d4d) (w 0x317a1cac2830549 0x12321d2c665047e 0xac3a943a7829e 0xf062288784875b)))) (q (q (q (w 0xd8a1e1c441174d 0x8f41e943cb88a2 0xa94380867e87ab 0x4ac11d831c87b7) (w 0xeb619b83ac87ff 0xb9a202cb410ef5 0x262c1c08293047a 0x564565440f8672)) (q (w 0x106604a81928823 0x108e1528c0f0111 0x28ba02ac78d00a9 0xc0e1818ce51706) (w 0xe5202ac0551461 0x1b8466f40918122 0x1ba41c6439587da 0xaf411b82a4871b))) (q (q (w 0x3fda1f6c26100a2 0x8f4340442584c6 0x240c5a481a2884f 0xfb61f6828e8853) (w 0x5c009800d0345 0x4e04a81a2801b 0x15450e401780be 0xea407881ae8877)) (q (w 0x10ac6358c770ada 0x4c15241af95be 0x10d42bb828b07da 0x262c19e8355024e) (w 0x440d14013847a 0x2e72005c0150016 0x8dc1ac401183fe 0x12e42fd83aa802b))))) (q (q (q (q (w 0x14f404f8daf040a 0x77a1acc5b50016 0x1a0433f842b0e5e 0x8041b041df867a) (w 0x2b7c5428c3a86c3 0x22402e84228757 0x270416789c880bb 0xa8c224808a859f)) (q (w 0x331413284750142 0x86c855808a8547 0x3bb41c680a10b7a 0x359c39684750dd2) (w 0xaf419982e6886b 0x8f419e84250072 0x10fe00586650a1e 0xa72221c33305c9))) (q (q (w 0xb52223c28b04c6 0x109473482bd052a 0x8f419e90b10ad2 0x1d1c3bb86650a1e) (w 0x7f46d34295871a 0x112e2b782bc85ab 0xdd41f883f7187d 0xcf416d80d0889f)) (q (w 0xb6e1bc803881a3 0xa5a228c3331895 0x1fbc11a429795aa 0x44e6be811302da) (w 0x33ac56a8ddd1065 0x3c2421e8fd082db 0x115626f820888a7 0x11b65428a2318ed)))) (q (q (q (w 0x31dc3ba80270879 0x6e2013ca850756 0x317415841b98a32 0x333c21442b19f86) (w 0x31dc6a98454887b 0x11561db8a851fa2 0x396a23cc3b11a55 0x43d68a810282)) (q (w 0x1d8c31b8d4c88ff 0xac425e86d7001a 0x2b6a243c6e9092e 0x1642d5449580ee) (w 0x8f4090449d9d76 0x16ac02c804f0943 0x8fc7e0404f88fa 0x26411f82a488fb))) (q (q (w 0x28c2128c1e8133 0x28e00586e91a9a 0x199428782630895 0xf0211fc00b1f86) (w 0x412c6b443c18e76 0x16cc0978e908897 0x2ea2251c3390aa6 0x7a484344a78142)) (q (w 0x1b0c35f8fbc895b 0x210425281c88963 0x5445cd41c9907a 0x12d653f8e5a8967) (w 0xe1208ac3b70229 0x7e41db8329028e 0x2a60548cec870b 0x2a409f824d1879)))))) (q (q (q (q (q (w 0x12945738ddd10ca 0xedc3e2883d1082 0x2dc447a40a983f2 0x9a468582d30b1a) (w 0x4fe00585530b5e 0x79e24b81e711e9 0x2de2026c5870099 0x441417e424d83fa)) (q (w 0xa74152824f0442 0x27fc03986af002e 0x28ac1508a290cc2 0x1d4c38d83290036) (w 0x1ce3a282730b7e 0x43cc07181d51591 0x1cc050835f027a 0x1e3451986bb05f6))) (q (q (w 0x68a039c5bf04e6 0x284564898f1efe 0x1e4c1c98a4e81c7 0x273c45380cc85fb) (w 0x14645698778819b 0x12de04a80bc86bf 0x32261cb651c89 0x30fa262c6050bfa)) (q (w 0x32263c3b1077e 0x4fc2c782d30c0a 0x34ea09fc00b0b5e 0xb4e51889390872) (w 0x19220dac1b513a1 0x2104450864303ba 0x1f643ef87e1150a 0xf9c30a80a88997)))) (q (q (q (w 0x27cc523864315aa 0x267c45040a983f2 0x28c44e883b70152 0x2a649c82d31412) (w 0x4fc527834713a1 0x286209fc1b512aa 0x2a44e8813f1882 0x2a61698a311272)) (q (w 0xd6a09fc00b0579 0x2c1e441b58016 0xb4e0058398857b 0x100a1adc00b1b31) (w 0x2c07443998016 0xf2600590c481d3 0xc52176c00b05d9 0x2c13543158016))) (q (q (w 0x1f6005807c84d7 0x4a201c00b1641 0x2c13f40138016 0xfb600583ec84ff) (w 0x2a2005c00b0529 0x1d5c26142959996 0x2ff402188f08987 0x2a43c98a4f0087)) (q (w 0x2a614a83b71272 0x68a021c3b70085 0x4b41e040e981d2 0x1a631c8068825b) (w 0xa565188e0b12a9 0xa5614a9009149d 0x44cc0f3812d01d1 0x154c2c381691b86))))) (q (q (q (q (w 0x27443cd829481d3 0x1d6c7848e1a825b 0x54412d883b0216 0x29441a08c1102aa) (w 0x291c1f38f6f021e 0x7cc19483b513e6 0x127a085c12d12aa 0x87c66942958652)) (q (w 0x28c41e0c12d12aa 0xaba085ca430216 0x1c646c842af8a32 0x4f41278f0b0d4a) (w 0xd040788e9d021e 0x2a42d9855307ce 0x1ba4194874b076a 0x28c40f98bb7149e))) (q (q (w 0x42c096829512aa 0x362c10d410b8782 0xab47528ded0e5a 0x63408c8016821f) (w 0x5c00841198322 0x4608c815d017a 0x69c05481690229 0x2f200bc1e90216)) (q (w 0x26c06a81890156 0x2f9428b8523122a 0x28242d98a19007e 0x2a4085832303fe) (w 0x42c0ff8010807f 0xfc69d40118152 0x2a40b48af10022 0x361c521403f93a2)))) (q (q (q (w 0x156c135403f807e 0xfc69d41159a86 0x26b422a403f93a2 0x32ac41d825b1e12) (w 0x7a419483e7080e 0x88c236412d876e 0x20ec7ac421b9fa6 0xedc0f488c70436)) (q (w 0x4b400b803e8437 0x5e518803f1486 0x2a40b48af10021 0x2ffc527401193a2) (w 0x4412b83291462 0x290c05480170b7a 0x11bc0b14017a012 0x12ca01fc5bd0a56))) (q (q (w 0x3c24847422382aa 0x96c41d8223150a 0x294c6988c15004a 0xf9c1db84211956) (w 0x291c4f9832903d2 0x5e00b8a431462 0x23d2012c2571d45 0x92034c0691e16)) (q (w 0x16e4771402583d2 0x3c41db84c284d7 0x42c10085b90316 0x26c18c80bd0152) (w 0x4417181e5122a 0x334c08580a90b72 0x5a156c017052b 0x89c52742e38f36))))))) (q (q (q (q (q (q (w 0xb8c4e88793076e 0x5e00b8a43055a 0x6146f382650539 0x62404d832e830b) (w 0x6143ca8a4f03fe 0x5a457889d10646 0x2a408580170022 0x148c3298914844f)) (q (w 0xa945f282bd0066 0x89c05e8181088e 0x1e542d98a4f030a 0x4457881ff0646) (w 0x2a4085816913a2 0x45c51d4011802e 0x294c0aa80d3135a 0x30542038be91076))) (q (q (w 0x5a41db81e907ce 0x44194810b034e 0x460548a091462 0xce5188a09009a) (w 0xc1409e8ee90511 0x1ef45348a8506de 0x23f447b8831100e 0x2f9454183fb0a46)) (q (w 0x293c19486b50452 0x16cc0748a3b0f2a 0x7fc00b8a470252 0x444e880a90216) (w 0x1dc2026ca091462 0x2b7c5428549070e 0x1d5c12a851911ee 0xca45ff8be51506)))) (q (q (q (w 0x13450c8a471a76 0x2824518801113a2 0x3a42488a3a809b 0x13451880170152) (w 0x22640b640d38022 0x291c4f9821b022e 0x28ec50c81e91412 0x28c40698a190066)) (q (w 0xa54008c04d0022 0x1ab4179829e8067 0xbf4019404d8a2a 0x46008879b13a2) (w 0x3d344188ef90bd9 0x2ffc541824f11fa 0xca41fd84750e96 0x4400b85bd149e))) (q (q (w 0x43a019ca310152 0x27d2069c4750b7a 0xcc3c388dd0a52 0x16f4743847501a6) (w 0x4605480170022 0xa1a00bc42b13f1 0x30e2019c2530352 0x10e44e940a9876a)) (q (w 0x1e6449189c70f32 0xa92074c0110f2e 0x3a2085c28f04de 0x3a6a074c0110f1a) (w 0x154c6d48dcb0012 0x6c2d881f10e6e 0x4a61c280e8821f 0x44267804301d1))))) (q (q (q (q (w 0x3a489f80438252 0x1e34008804305ae 0x3645ba40438022 0x270c1678ba281d3) (w 0x9cc4e487550d5e 0x272c4e087450542 0x272a094c7990036 0x4a40aac01b1b0e)) (q (w 0x286a094c79913a6 0x1d545ad8a45025a 0x4b63a2801b04e6 0x9452241818252) (w 0x4a4012c01b0726 0x87c4a641298302 0x1d54039ca0f00e6 0x9cc3cb8a33138e))) (q (q (w 0x60609487990e8a 0x60409483931b35 0x4a63c68129099e 0x44820c0ce0b1285) (w 0x3c142a38b171632 0x3a9c0b2845b08f2 0x23dc47c8163150a 0x241c28b851d0a42)) (q (w 0x7540fe8b2b1506 0x2734000818101c6 0x272433089cb0eae 0x6c4e589d31386) (w 0x9cc44e82a10f32 0x4b43a285bf0252 0x1e644e9815501c7 0x28ca012c0e3004a)))) (q (q (q (w 0x9cc3cb889d00e6 0x4a40128d9b0e8a 0x366c1c984ce80e7 0x10c3c68073004a) (w 0x97c0b940118022 0x206466c829a804b 0x152c30b8f6b0982 0x357a021c46103f2)) (q (w 0x394010868f065a 0x1d5c194837107ea 0x37ea010cda5150a 0x2c5a039cec314b2) (w 0x38e454583bf17ae 0x1d5c0a7907502e6 0x41b41f983f90c32 0x20bc5f9909881c7))) (q (q (w 0x3944078d5f0f5a 0x3d401b88e51036 0x18643ab8329020a 0xde83683f307f2) (w 0x1302012c1f90049 0x4a60318cd9056e 0x30fc1f186e11d51 0x18c0358b9b0f5a)) (q (w 0x1efc28e812880d7 0x4452094c2b514da 0x2fc4527412d8b92 0x2744008813882ab) (w 0x445c5dd90548273 0x212c6e7839a8303 0x7ec60280de830b 0x1eb485d877e81bf)))))) (q (q (q (q (q (w 0x3e4024875f1556 0x2a7c41c822f045a 0x428c0758c8903a6 0xca40f983b50152) (w 0x299c25f404987d2 0x23c2af40a98c32 0x7cc2ca8ae2811f 0x440378a2481d7)) (q (w 0x1be09c81e90272 0x23ac26c8af30d89 0x19241ef81dd0552 0x20ec44c8d31081a) (w 0x3e630b8611076e 0x2a1463b89ad08a5 0x6a613a8111076e 0x334a0e9c6f12001))) (q (q (w 0x395c41888fd10ba 0x1bc5188011144a 0x14341b5406f8272 0x1b7466f40bf817e) (w 0x77676b81768273 0x11743df8cd916b1 0xca40a78de5163a 0x10c1748c3e83ff)) (q (w 0x72c08280f51736 0x53c83a8b1d12ce 0x10e0fc83b70652 0x119c15b84cb03b9) (w 0x7e471c83b708d2 0x1b9c02d881a83bb 0x2e6c46583b304ba 0xca47b58809162e)))) (q (q (q (w 0x20c4531405b8cc2 0x29547e883b311e2 0x21c210dc3290d9e 0x445bf42278a3e) (w 0x19e4522422d80de 0x286c3728a32845f 0xc0c03f904c84a7 0x1ffc3e18c2d1ac6)) (q (w 0x1eb43d1883b1052 0xca434382570352 0x3f462083b70a8a 0x18741af407f8222) (w 0x176c5ad822c81fb 0x445b3801100de 0x1e5c037411180de 0x8b62308aa08353))) (q (q (w 0x29dc04391370a9d 0x23ec01040878c32 0x2fcc3eb881b1062 0x281c043888f110e) (w 0x1d5c30c880b029e 0x27344de84610043 0x274c037801b1396 0x20212ac9c70222)) (q (w 0x7dc072817506ca 0x11a447287d71036 0x202c04383f301c6 0x53c83680370042) (w 0x270400c89c90652 0x27344e9875704aa 0x271c4de89c31396 0x1bc00d878d0f32))))) (q (q (q (q (w 0x8603787970222 0x21e453b81491e19 0x4242a289c70ace 0x1bc01087970f32) (w 0x38e40ff40218222 0x28cc230804303f2 0x53c0008a451496 0x4446da8020806f)) (q (w 0x44458080208087 0x1efc09485248103 0x86c404805b10de 0x28f400681dd09e6) (w 0x641f28b710722 0x3c408280f50b8e 0x282c0e58e9d12ae 0x7e43d980251c72))) (q (q (w 0x1cdc194814f006e 0x28cc5228a4b076e 0x402180811436 0x1e5c3c680210036) (w 0x1ba010c11100de 0x4440108f13069a 0x270c00c89c8804b 0x272c0a786e5091a)) (q (w 0x6c01287991382 0x366c010811100de 0x96010839300de 0x1bc01bc01b124d) (w 0x10a02dc0250087 0x94010811120fa 0x282c00c8a3c8087 0xe9c071c78d0103)))) (q (q (q (w 0x1bc02180250222 0x94a010c05b0042 0x1bc01281110f1a 0x8603787970042) (w 0x2f42012c0190cb5 0x10e194834319c2 0x8441a6822d1101 0x291202dc06f0022)) (q (w 0x413a072c01b1532 0x242c07240f582b2 0x84402d8d4700de 0x1b24509405b8022) (w 0x1e3402d40e58036 0xedc706405b80de 0x3b440964105978e 0x304c47d894315ce))) (q (q (w 0x28430c87571506 0x11c57888811246 0x1e6400880210422 0x186c108410980de) (w 0x6449841118022 0x1ef402141299252 0x2f1c0a9815b11fa 0x24ec0948049209e)) (q (w 0x84402d8001126a 0x10e1db80110042 0xa9402e870302c5 0x4141a78a0b0142) (w 0x1bc00d804304e6 0x8456181110212 0x3d44e1404380b6 0x1bc3cc80431436)))))))) (q (q (q (q (q (q (w 0x1bc3c680110422 0x248c85a893a8087 0x84037801b1266 0x6140368fa08093) (w 0xa141d884c71a6a 0x8a43588eef058e 0xb847c7818104ce 0xd34440813b04ae)) (q (w 0x441088001068a 0x12603787990092 0x1bc00d83931489 0x22cc3ff802280db) (w 0x416c1a48ff312b6 0x292c04082290d62 0xedc0368257216a 0x16c00882110092))) (q (q (w 0x8e037878d0086 0x6c50990b51435 0x8c4e1878d00de 0x8e03787990086) (w 0x8c021c7970875 0x10a011c01100de 0x126037801100b6 0x6a421d81171bfd)) (q (w 0x1bc3cc89231262 0x4401082110046 0x2064d68dfe80b7 0x1d0456f8fbb10c9) (w 0x26a4312862b1052 0xca43438c791cae 0x6c49985450002 0x1e6449183b7126a)))) (q (q (q (w 0x84108802300de 0x2202010c05b0022 0x844037878d1cfe 0x282a02dc0230022) (w 0x3d61db80491d06 0x382451e811701f1 0x63c0ea813d0fb6 0x3d42e980a10326)) (q (w 0x9cc02485450002 0x9d4078802100de 0x3d601180110422 0xedc07a83dd1495) (w 0x1bc3c680110422 0xe4c525807e81eb 0x9d4024800100da 0x8c008821101ea))) (q (q (w 0x154037805b0f1a 0x12ba02dc0110422 0x75408c8193027a 0x186413b87db1286) (w 0x9cc050878d1102 0x4410887990002 0x11c2e983450046 0x2124010806f0092)) (q (w 0x1540378023069a 0x8602d80110422 0x8c02a808100b5 0x6a401080110422) (w 0x86141828e8023 0x245a011c6310019 0x20ca010c24f0042 0x2b5467d8dd1134a))))) (q (q (q (q (w 0xf0c31980228093 0x8e2da809f06b2 0x68a02ac79b1245 0x22a02dc0971d0e) (w 0x16e46e805b1cf6 0xf52036c0830345 0x44228406f8022 0x40c825813f00ff)) (q (w 0x19942878497084a 0x206008833d0e96 0xe9411f85570c9d 0x317473a8747067a) (w 0x21425040838022 0x216008828b04c2 0x22e008802b1935 0x22a04bc07b10f9))) (q (q (w 0x1c1207ac5b10e8a 0x1f0444e40f9862a 0x44015823d088a 0x280c25589fe8207) (w 0x1ddc31e879c820b 0x44610f89548213 0x8440088a31044a 0xcea084c9d10212)) (q (w 0x42208bc3270442 0x14c49c41099532 0x2a92084c0110212 0x128c1e58d03017a) (w 0x441088dc30aa6 0x161c7cd843a8233 0x14c4e88cd30253 0x29f4070412d8022)))) (q (q (q (w 0x441228c5e81c3 0x293c09681188277 0xb9a084c9390212 0x8ca08cc2930246) (w 0x422096c0110502 0xcc45e14149828e 0x18403380050942 0x5240bb81732172)) (q (w 0x6450480010ac2 0x15dc13f810903f2 0x8f44aa833d026a 0x439c87241538022) (w 0x22841ca875d1ae2 0x1f845428aab1082 0x54c3ec87d70fbe 0x3f41f48a470002))) (q (q (w 0x204521875703f2 0x54e00c81091412 0x1d742038ad50575 0x2aac42088a1072a) (w 0x3f43eb87df0fc2 0x30440a940fd8eae 0x54e518875707d2 0x54c4e8812d0295)) (q (w 0x4b6008823d1462 0x35c4fa804f0939 0x419c002847d0942 0x5cc85c806100ce) (w 0x424000856102ee 0x2042a980191412 0xcf409a857704fe 0x13e008823d12aa)))))) (q (q (q (q (q (w 0x33ac6ee825b0565 0x2b5400087a91db2 0x29f442088a103f2 0x13c3eb87df0fc2) (w 0x282452381490396 0x1d240408a430032 0x7e411e82311a06 0x1ea2027c0110212)) (q (w 0x42412780819eda 0xa0c2504153877a 0x56e008806120ce 0x56c0fc814902ed) (w 0x42400c804f02a6 0xf7c1f282088293 0x22843ba84bf15aa 0x1f840df8a851082))) (q (q (w 0xef40a487d90fbe 0x282433481f9009e 0x293c80480190212 0x2dd2027ca31025a) (w 0xef408481690332 0x8944aa879b13a2 0x334c0088a25009e 0x12027ca25009e)) (q (w 0x230c75a841f00e2 0x7e4000861b14de 0x28c450485610022 0x89c0df8b16825b) (w 0x93c12d815b02ee 0x72c52380011c5e 0x53c0fc845d1c72 0x1dd20a4ca0908c2)))) (q (q (q (w 0x210c542814d058e 0x394c57488a11132 0x42e472d849301e6 0x7e40e5800102ee) (w 0x91a0a6c3bd029e 0x2a14450877515aa 0x5343ec87e1037e 0x118409683bd0292)) (q (w 0x433480831486 0x293c2008587148e 0x7e422e8e39223a 0x2824084804f029e) (w 0x462041ca310032 0x404414741198022 0x464191844d054a 0x4419e823d0502))) (q (q (w 0x334a041c08313a2 0x31a45c5412d9532 0x20c096804e8293 0x20e26d8246809f) (w 0x67409f802f0345 0x131422581c300fe 0x143c19e813502fa 0x1d2c24b86650276)) (q (w 0x2b546e8402f8022 0x29f46278ae70606 0x5e408987fd100a 0x1acc4b580fd12ba) (w 0x7e403d800104ae 0x1e7207ec01107d2 0x1004112812d8eee 0x1ec6dc414d8022))))) (q (q (w 0x640278a0902a7 0x4241128a3103f2 0x165c1c841758022 0x39d437482b10ec6) (w 0x293c0ba8a4303ce 0x4d4027833d029a 0x45c53d414d8022 0x1f7453e880306e2)) (w 0x5dc00882570fae 0x4d403d814703c6 0x25540be82251462 0x1178022))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,67),(1,49186466485809667155820355097742049288),(2,207993875794555023565875363844),(4,10201784453),(5,9408879935013364596776),(6,14631420108),(8,53),(9,1031410636598706216),(10,828757448319205416),(11,59543433975680967660273672),(12,15369674953),(13,2040039),(15,631424380373024951038085087284),(16,76773578686007688514822160),(17,69219305176155120890683432),(18,1121522215591608392),(19,15385034964170579607596),(20,3984789487985929486358),(21,136901613223976),(22,117112150016204),(23,69823915659921624640258205),(24,1121515618521759816),(25,7748766923128263027132948168384520),(27,16711139430),(28,73752924623208216073109653),(29,64685353340880398324342809),(30,7231862353554964619397),(31,968387732828266536),(32,7140250064340820585500926894383129),(33,16711860320),(34,139654621479124),(35,136902620020800),(36,1002837821979234539649605582880),(38,39549218668359811786127755057342496809),(39,136354811519016),(41,12953264180),(42,123705259196440),(43,463918596079820820),(45,8523409190731657060505),(46,8486398591398317195304),(47,84121834545192),(52,631424381406321873130251010120),(53,11601851326021518975445353038336094262323702800393),(54,689131017068421252),(55,1121522215592075304),(57,3579091728798478155793),(62,9003024534996757225625),(63,9076897086833690337467),(64,292766963678289945),(65,32946918338681888840368172),(66,1031420531667165224),(67,124826276812129278286307350),(68,828753601908244520),(69,1121531562515169320),(70,110510113611816),(71,1116976830026489993),(72,828752501121523752),(73,15101247574),(74,84121834528808),(75,4685801793231903834137),(76,8449514110450958114856),(77,84122371432488),(79,110510650499112),(80,110511187370024),(81,77078097838970447452274728),(82,1040449724912885926),(83,24483625863555102978187268),(84,2576121064631516120100024168710173),(88,1013422626637553797),(89,4219246330294658315468693994274948),(90,8117504253867792105581),(91,86442881931259165788028945),(92,4949472509238775234883043886080148),(94,1117010915356762244),(95,4219233946057861170901081140543621),(99,123709488275657),(101,13023869716791220813832),(102,569512871704780454913102643334),(103,4095636603756207259692),(104,8449410521610939695156),(105,9408956497307482267801),(108,123155503390753),(110,1008892088639037473),(111,29319919442339125969518609),(112,124825428261887042562367526),(113,1121513413660147784),(114,5050844916272896769773550717902889),(115,61964717119177838510112915),(116,1008889887938060348),(117,3579091736498079801373),(118,3726679198787596525600),(119,7748474770410060284051),(122,1121522215726784552),(124,1071986467646423185),(125,123154966519841),(126,2576128494085620285240323078430745),(128,1062963875161702575),(129,1121522215592468520),(130,569520125296442980157465567257),(132,136354811519000),(133,8486331033006531444776),(134,1008889889078911009),(135,631424684080498639507530383508),(136,136349911867457),(137,49183545462248624122910700248628387861),(138,334876068736615113437154769240965877235857),(139,5030569960304927780259476927643673),(140,1098995419416133779),(141,84122639949876),(142,3800484196078685069350),(143,86321663205428),(144,792724804889280552),(145,117107988783156),(146,1148554259789586471),(147,86321931657268),(148,15033098305),(149,84122639835188),(150,136354475802751),(151,117108257234996),(152,86321663090740),(153,64986551926765506207555719),(154,117108525670452),(155,117107988668468),(156,210022760964158),(157,125909249728645),(159,12483674284),(161,68010268698601747599532177),(162,262472607915901564627768909849),(164,26296719413556568553422870),(165,136349911867489),(166,9150616503086400905281),(169,3800358077693845307417),(170,76775939567486510846935062),(171,1117016417478754461),(173,74961850325703955430187017),(176,68010010372119423100321844),(177,7969930299079226761256),(178,3449191),(181,129661980063560699528552469),(182,122416726221243987178045472),(184,1013431426018943123),(189,1112490274037334068),(190,106115556941876),(193,38387896273771601955659817),(203,9187478466036428816584),(204,1116978479695929377),(208,1099004218328064201),(209,9798992004),(210,7969700589106730508421),(213,572010484829167689),(214,125907840344228),(215,1032509700432225883990611173461),(216,7933005263191407755399),(217,3136216726102398369804),(218,103915527053364),(220,1032474032877278137742098857990),(222,968391031362986036),(223,154485746147360),(224,7969952819276588228761),(226,2150190459327278751536607739977749),(228,97020208170713515693719577),(229,35738087587862),(230,10551758312384275628054),(231,945824577209174883543120560172),(232,3137823),(233,1148544912465666214),(235,963875881897173078),(236,56993206157934504951763540400417611842),(239,102767402561873950525792308),(243,9150625517982573060309),(245,391859901187727385),(246,8117540287063797243956),(248,9408875425917187055816),(259,8302030241950000717958),(260,4021840609816753848364),(261,8449491592452016078900),(262,103372308125991632708026390),(264,1753174),(265,1117016417613045964),(266,175926222913561),(267,119860593524838),(268,69825498578969),(270,4686022491058282995759),(271,8523358237),(273,218257487486980),(274,1013428127953821748),(279,76775275948592059533041689),(282,6004316231099598000573751083728900),(283,95118829191208),(284,2150190462954757254221387010408473),(285,90718635196456),(286,125905154768936),(288,1108012517094465743),(289,125905692565556),(290,125905155432500),(291,32946918338680239438708780),(292,1026915284114505769),(293,38386973832963681685807126),(294,64987179102553213584441489),(300,27038962371691806019827908198121344988148683292676),(305,127005338427432),(306,127004801294376),(308,9408956488511255027847),(309,1013428127551135879),(310,126455045472297),(312,1116998273120534569),(317,1121531561642238004),(319,12483698728),(320,106115287646248),(321,11879456808),(325,11879702568),(326,101716034101288),(327,828759099600830504),(328,2398355979149968146454),(329,12013690932),(331,7139670653092861137406694479200288),(332,257513593465923039463133675537),(334,828759099600601128),(335,95668719894569),(336,1121522215726293032),(337,8523427204579470811176),(338,828759099466383400),(339,136903425769556),(340,17614096561584327188257083269163991089),(341,1769972931565568044),(343,99135754595091017147949124),(344,1148544913941979177),(348,616563056195096252046170423348),(351,13134568225872584286281),(353,229255422844996),(356,689131016531509288),(358,38387896201690913408499734),(361,7859141735599918260276),(362,66498484090637877402304657),(364,314468810017930061361778638892),(365,4949474983909448271591759215239220),(367,136901614051380),(370,9002857885867223318580),(371,9002839868169239298100),(373,69827176439868),(374,9408970011955728621740),(375,8301971692405998690440),(376,7748194942241065057763209997778960),(378,9002857885867223187508),(379,11474343244840013709353),(383,25502253107),(391,614083246664772770601980952628),(392,520014597561161864749607862475908807196688),(393,8301741978034784763944),(394,12483698833),(395,1022420481855356980),(397,9002857882567748780084),(398,846777896022474804),(399,9002857885865545457716),(400,1040455223410761864),(401,12953460776),(402,7933036810931807658129),(405,828752501322260532),(409,12550823988),(410,101715899752500),(411,16712114228),(412,16443416628),(414,16443547700),(415,876646),(419,69825498456089),(421,136904633532480),(423,139649050722388),(424,103916265316404),(425,103916399468596),(426,9002839860471919697972),(427,8117540287063797211188),(428,68010268676076049458667560),(429,8523395679932774531204),(430,846777894210412596),(432,68010047175511386971242548),(433,968391031027605556),(435,15237560097920201842711),(436,572013784034779161),(442,93695662009124756369096708),(443,9002839868169843277876),(444,1022420481855488052),(445,8782597827190822239197355724505113),(446,1022418281489924148),(447,1032498819066399285854484332596),(448,8412688192242478899252),(449,609131789255689585358728773672),(452,8449581680390233628820),(453,7969952822025367101492),(454,1148544912062472232),(456,9002997515050206601364),(458,1720444883556638767),(460,959376132037197876),(462,8117535783463565893684),(463,1441221704109391904),(465,136903627808952),(469,229253879136276),(470,1121531561641410600),(476,968358592548855860),(481,1031443075682607240),(482,38387305766268417840873500),(483,7748326147773932134452),(484,1121518367771648213),(486,153935990169608),(487,990910129816936500),(488,74659618924862195027443764),(489,1121513416210718772),(491,5571209478324951072800),(492,65289927187891973176582196),(493,73752924623192820494172200),(496,65288783381669163299807284),(501,8194885793540530675554462311194649),(502,56221839806623085169639464),(503,8523620417),(510,17047224511),(511,6936804518167793008680),(513,968384434159108228),(514,38387896273750158727315488),(519,534854479650565519360508985384),(520,463926292795531337),(521,123160135065756),(522,1441187617906565137),(523,1112492474402897972),(524,65288783381669163501133864),(525,262470492295739760873408970758),(526,1112492474402766900),(529,8486331026406911295528),(530,1108012517094187048),(531,1062975419294580776),(532,8449622213886123122834),(535,13134550210374361784393),(538,9408879927316784029736),(539,9002857885865813893172),(541,15034138720),(542,9408870925616027345049),(543,609136323244053498928696819752),(545,9002857887516893413428),(547,1040432680737505320),(550,1031441425005322292),(551,119695093600579740726640644),(555,1026937276696404100),(556,1026937276964839556),(558,3579060206902842753046),(561,136903627317300),(562,13208364209916567166983),(565,990910679572701236),(566,15386223922719415042092),(575,1002816060207582238714305232900),(577,9187437930889862127668),(578,972894630654926900),(579,77077544427637190095700009),(581,115154243088435036375621705),(586,1480779323962796200058800211902473),(587,127008962699471),(592,8449401510561984184360),(593,968391031631585332),(594,3449113),(595,7969952819276588195880),(596,19647332235236435579535368),(598,105563586043937),(600,210015244607553),(602,29318849481628409024135188),(603,9150553418602596343848),(606,71939794170730649237487668),(607,11806353092076257116189),(608,15053020595190753755202),(610,121510330744989),(612,950360687451996212),(615,139654687866976),(617,69823350833181),(622,136353469243408),(628,65289853400911828973822004),(631,15906668685),(638,69219010019235597269631028),(639,3136176193705483616276),(644,631424986976031819071848169606),(647,127008962355252),(648,292766963275636761),(662,126037305565074108866658356),(678,1103505618193621142),(684,14227914836),(689,1878068120527716429),(699,9002853371271070253108),(709,84633957858827069777190932),(711,1148536116775346377),(713,53332152926233),(716,15385071003414905258044),(721,999917878962077846),(724,1013428127551529110),(749,136903559741526),(751,14093884496543492988990),(762,76775866442615785679896731),(806,74357239909522245437104278),(807,4685791280266009736590368900677657),(819,15436906723),(823,69952773394358380187920401386791182358),(829,8781681617762845589669),(834,17114792032),(838,3579028655863706599432),(846,69823350677529),(853,4685968447312864198697),(883,1648386740299874350),(894,8523413693781125963953),(917,77078282130749906077515828),(935,999917878961578119),(938,1121531561441165465),(942,1720444883154198590),(967,16644030560),(978,1441187618107924505),(979,19647332181193240051105812),(980,170428664692761),(983,1842008532686258180),(986,983009018693486852242998968324),(988,257506036793998641153001570312),(997,69825498693664),(999,10330361346456203501573),(1000,46733271130132),(1001,38387896273750158592942105),(1007,3514649),(1008,3547417),(1012,3383583),(1013,3514655),(1016,3252517),(1025,3481897),(1030,101716705206406),(1031,1819512527466643500),(1033,32038674262801896899411984),(1036,14647043593583743614985),(1039,25503309946),(1042,74357940935342691024519315),(1045,53332153114649),(1046,1396185710386143273),(1048,3547447),(1050,3113067),(1057,3547457),(1074,14610298737421724516418),(1078,262470492148165809933201719312),(1081,31132238211055851418157078),(1086,571992889354297352),(1088,139654687866944),(1102,1121531561441304760),(1110,1004369793622966304),(1112,2924897),(1118,3578997148808256847889),(1120,28723593324),(1133,76775275912547318051971097),(1135,423386199433068564),(1152,702640713217089569),(1156,9076798003793396162710),(1161,25502253147),(1167,3449161),(1198,2287567419519688425480),(1199,4685909891720541642777),(1200,1585320400316006417),(1204,9371972920119111884869),(1205,314468205850118609733897420808),(1210,2398355975300804952081),(1217,8301940153461960220805),(1221,101715093651496),(1224,1441187619047546897),(1244,871594416375427377095636434969),(1255,126457260597391),(1258,7969880750134456926341),(1261,32039670540121858879045636),(1266,257515709381282286892631638024),(1291,7221260807318735326679160785797124),(1318,107598235323386772274356229),(1320,175926223011869),(1328,25636626526),(1332,3416421),(1338,9408812373322977894598),(1341,10920936402532599889945),(1342,3383607),(1344,14942245541958624911366),(1345,25636626529),(1346,3416445),(1349,4501460470880117825568),(1354,20937430271891785886033951411335774216),(1355,68916741666351189388239046),(1356,1040471),(1359,38387896201692564689485856),(1365,3383679),(1366,3137917),(1368,3121509),(1374,4685909891720541290516),(1377,119302649348120),(1382,4501460453284643151904),(1386,1585320400316342304),(1390,15385052987366054633508),(1391,3416405),(1395,3514721),(1396,436893148682518557),(1404,28723593276),(1407,1720444884831944769),(1409,2629943),(1414,227053312294950),(1417,1860056471401144342),(1419,262470492037476332793191841836),(1420,314470321470415540720478142508),(1423,4685765755087962161160),(1425,15385052987366054699085),(1429,69825498578976),(1434,1117015858729361473),(1436,119310501748822),(1438,257522057127396101964918497316),(1440,1724914395571945504),(1444,8449622213886123122823),(1445,3383655),(1449,7859249834636969451655),(1450,136899399237656),(1455,154484739457046),(1461,10330505466592283009046),(1463,226505100247108),(1466,69823350931488),(1467,1022438075987951764),(1468,64987179116064012466552977),(1470,73752444949314401802985605),(1475,9187433413538822389784),(1478,136903425425472),(1487,2629929),(1497,257520848090832965900827885576),(1498,186923084324932),(1499,69823350702109),(1506,3449129),(1507,210015244501057),(1509,25703694396),(1520,4686022487209387999264),(1530,3210116313280856506393),(1531,170432825442329),(1544,549492485215731741),(1548,10330505465492771381255),(1552,4501491978483175751712),(1553,25501859891),(1556,8117414155484147056661),(1563,122406174390860263425384454),(1566,1787965337627713540),(1567,1783483730447679532),(1569,9372067455027410296914),(1574,136902083592256),(1576,1013428676904648840),(1580,572010484829167681),(1581,1855536379099062297),(1582,140203236565127),(1585,7969822193993922060423),(1588,1860034479557951510),(1593,9371594577066536345673),(1595,229253879201852),(1597,31435871776152142173732896),(1600,3579028655863706583048),(1601,13208337187768711561257),(1602,1396172513494769689),(1605,36876074875914471537483817),(1608,7969822190145161576581),(1610,871608923411475773052359835680),(1611,1585320401456832537),(1613,1121531562515169464),(1615,153933574250504),(1618,3136315805293932101652),(1636,105565801275548),(1637,16644841536),(1640,14362534021),(1641,16644841598),(1642,68010231787082155549687944),(1647,210015244632126),(1650,14905446628855839596585),(1653,193520556793888),(1654,19647332235236435579551764),(1656,7969961828125110313095),(1657,69824827367462),(1659,572010485298741280),(1660,572010485097414688),(1663,170428463259667),(1664,123622995615123215392964633),(1665,1148554259388358860),(1667,382840055334641684),(1673,62870636594536924620849285),(1678,62871559003799854209179781),(1679,1261030437799796743),(1680,175926222905361),(1682,1589840493758890006),(1683,1261030437330010129),(1689,1720545490481061935),(1691,136904230830144),(1692,8523395679932775022793),(1693,16644579454),(1694,972888033719361671),(1698,170427591024662),(1703,208913987674157),(1705,25501900859),(1707,193522570108953),(1709,13208337187768912715823),(1711,421967749342159459622477478531062644752388),(1715,1148544913740849353),(1717,905332389907144840),(1718,115465402853049207104331808),(1721,292760366608547862),(1723,108312969494662),(1725,175926223003680),(1727,62871780364736985262334088),(1732,8523368657784785150088),(1733,136354073288905),(1736,604182447060917304153515196564),(1737,1711554781082427469),(1739,4095636594410358423596),(1743,1441221704109490201),(1745,69825498234905),(1748,604183655912936430039030988932),(1749,68916741666347340694462600),(1750,886461786031288140784654999584),(1752,17613995112394178078243424549562654726),(1753,25502916735),(1757,3800466168484559396889),(1761,119311306506264),(1762,2576140869556192473976843096408108),(1763,1121515609998917656),(1767,2941239),(1769,210560637673491),(1770,119688342092277903713206338),(1771,292754868647698440),(1772,170428664791065),(1775,229254953082957),(1776,1288081174836748302),(1777,1396172513696170031),(1780,1765480330611507246),(1801,1144037465621504206),(1804,7969822190145161560199),(1810,1099008066954502308),(1812,9076770979996407218326),(1815,3837386685926659637273),(1817,9187586568370538487992),(1820,436899197472735254),(1821,1711543784623677472),(1825,7563957791726800871560),(1833,1585320400517308441),(1837,10330613566177009647636),(1839,14611532850162588565536),(1843,1108012517094449353),(1850,140203236565190),(1853,8523409190731657060485),(1858,9076770979996205965462),(1866,614081131044552416204174696464),(1867,9408879927867479834831),(1871,13208765030283403345961),(1874,140203236311206),(1880,175928370536496),(1882,423374100778622995),(1886,1040455223410761924),(1891,1720444883154165825),(1894,436896996973330461),(1900,175926223011865),(1904,27717001310),(1906,8117288054694580748349),(1910,1071983719337238694),(1937,1148544913942175945),(1940,2693517391279912386585),(1946,73752924623181824371146837),(1950,1585320400047841297),(1962,1117003217700716560),(1963,9150490364358582894632),(1972,15717068780757343856017412),(1977,990909029500002437),(1982,1108016365720846471),(1989,1121522215726686392),(1997,6510272577),(1998,130307430523052),(2004,8781677114163687981231),(2005,8412152194057900466201),(2008,11806353092076256960529),(2012,1711434935388610605),(2014,1720444884832075841),(2015,1117003218775326857),(2020,1878056575655624777),(2027,10330505479785952739345),(2036,15089819494548301324294),(2038,1116978479696093205),(2042,32945590051500394952376348),(2051,136354542051413),(2052,17114792000),(2053,53332153114689),(2059,136904231075936),(2062,4685864848026344169497),(2064,136349642924065),(2065,11806488200064071442464),(2071,1035911479930707992),(2081,1878056576058302537),(2088,10330505479785952755729),(2099,1117002668414541833),(2102,572010484828979225),(2110,463918595274252313),(2111,1035951066040311847),(2112,8486511133005321936967),(2116,1441187618040913952),(2122,9371617095063800545304),(2127,4990044759108739292304481195294855),(2135,1589817399853654021),(2140,1261025489527685125),(2143,7416370328338242347144),(2155,968389928563171462),(2162,479135186863242091029777826669338405732384),(2174,15101132872),(2179,68916926151808524284928198),(2180,4685936901220724842504),(2183,1396172514904227881),(2185,454899299512557600),(2188,1585320400517603353),(2201,8523368657784918974599),(2214,127008023109798),(2216,609140252326772244314829594757)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2753631 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x293c0a3862100e5 0xbc1018795122a 0x5344e881171486 0x8945188a09009e) (w 0x4400c810912aa 0x51c0f1868c805f 0x7bc7948a08822f 0x375464b414d84ae)) (q (w 0x30f44028ae715aa 0x40bc87cf0226 0x1acc12b81ef00f6 0x205c18641138022) (w 0x192402482c10a46 0x22840198a7b050e 0x1f845a58aab1006 0x1ec00087d70fba))) (q (q (w 0xce359825703de 0x1ec019811302ed 0x117c6f4403383de 0xb0464186950556) (w 0x200c1b88a7b0e1e 0xfdc1f88a7d1696 0x25743dc87d70fba 0x5340198147193e)) (q (w 0x7bc03d8a470cd2 0x1acc12b8109005e 0xce02780191412 0xac43b186370f15) (w 0x1263a581e70dd2 0x289401781a70295 0x44c0248a4e8227 0x289402780331486)))) (q (q (q (w 0x12634e8cca8067 0x28c4017810919a6 0x19ea017ca250066 0x142408c848505da) (w 0xac413882410c9e 0x1e543a38c5d1cea 0x1bac09d8a99149e 0x41f452186650a1e)) (q (w 0xe440068a09009e 0x18f42ec8389067a 0x4240b4802f0b0e 0xce00881350032) (w 0x28c43c9901d149d 0x13c084802f0066 0x28c466580191412 0x2a6401740338066))) (q (q (w 0xe6439585088227 0x317473a82b104e2 0x44c52787950e8e 0x41f4521858702d2) (w 0x28240278109005e 0xbe00880330032 0xa3c22680510345 0x136c1044033854a)) (q (w 0xc8c019404f8eda 0x4419e823d0232 0xbc13d89288067 0x3a7c71440518022) (w 0xdcc1b6813d0e1e 0x23f447c883102ca 0xfa412b86b31506 0x1d1400d84631266))))) (q (q (q (q (w 0x1d1402841098022 0x248a028c02f0032 0xbc008879908c6 0x118c084892e8227) (w 0x14401780f50f2e 0x24ea028c1130022 0x426008878d08c6 0x15846e3821100a2)) (q (w 0xda44ff4051805e 0x1afc0c141139406 0x3f63ab86b301fa 0x1ec1f791091455) (w 0x3d400c801b0226 0x44e0178797005e 0x405c5058dbb1489 0x6400d87970f1a))) (q (q (w 0x44e089802f01ea 0x4d466487010215 0x105c390817b0cfe 0xcf411e802b0116) (w 0x4ee008802f0036 0x27f451380fd0bb5 0x287c33480190f1a 0x100409d802f0036)) (q (w 0xfb207ec0510226 0xb9c33f83330e02 0x206425480f106fa 0x2b9c67f8ad51baa) (w 0x101c41c884114fa 0x289c3ab83e9153e 0x68c0fc8a210f1a 0xbc0158119089a)))) (q (q (q (w 0xea4008833d047a 0x411e802b09fa 0x3f42e18a1d0062 0x440288113005e) (w 0x170c50e81f902a6 0x44c50f80fd0062 0xc6028802f0036 0x3d401580331389)) (q (w 0x271a07ac011005e 0x1e5c3c6879911b6 0x3d401780510036 0x2140da40318062) (w 0x37c48c88ff00a3 0x68c1f486190152 0xea4226833d0232 0x24cc015823d09fa))) (q (q (w 0x1bc08189290036 0xbc2e185870876 0x1bc0188b550022 0x21601784010276) (w 0x1bc06e80510219 0xcf411e81190346 0x44017802b089a 0x414840814880a3)) (q (w 0x1be0a783e90496 0x6d41a9828b07d9 0x31cc57440a98022 0x332408582fb0506) (w 0x38c51980a912ae 0x13f400d86690f1a 0x68c200813b0b86 0x113419e823d0232)))))) (q (q (q (q (q (w 0x1bc008802f0056 0xea408180310036 0x13f42e18051010a 0xac200813b047a) (w 0xc2028c011005e 0xd3c1e9406f9532 0xbc2b0878d1276 0x30da042c06f0022)) (q (w 0x186c6728eb500ca 0xf9c43984b512ba 0x281412b814f0002 0x7e40e581f920fa) (w 0x640a7907d004a 0xbc0188051010a 0x96037802f006e 0x2a40438c5b1285))) (q (q (w 0x274c0d184fd0c32 0x46422689cb0276 0x8f401580330f1a 0x53c012801b067a) (w 0x440178031010a 0x11c83e834a8067 0xbc00d80190066 0x660188085004a)) (q (w 0x642c38043005d 0x262c49c40198062 0x83c63140258022 0x17404484231a7a) (w 0x4c11e82a30142 0x16aa017c5bd0022 0xea401c872d115a 0x240419982e505ce)))) (q (q (q (w 0xa9402e828304fe 0x10fc19e805f02be 0x4c017823d07a2 0x1d5c00c863d0802) (w 0x25421140318022 0xc452740338346 0xbc1e8843f0066 0x8f400c833d06aa)) (q (w 0x24e4008863d0802 0xeaa018c211004a 0x3cf4173889901e2 0xa0c13f89150666) (w 0x10fc019805f054a 0x255401783bd1412 0x286449c801306aa 0xcf401280310e92))) (q (q (w 0x8f4200863d0032 0x293a017c0110422 0x1224034403187de 0x137425d40378b7a) (w 0x5fc14884490612 0x10e2de813d017a 0xc247d88b9f0005 0x884030809d122a)) (q (w 0x1b5c0d683c30882 0x7a41f38043006e 0xe008833d0b7a 0x1e418480cb1e79) (w 0x20a40d7803c8087 0xc9c149836d0346 0x18f419e831b003e 0x7f409380191432))))) (q (q (q (q (w 0x308c1b6403d8022 0x20e441d8a7d150a 0xf9c01e83a9080e 0x1c2c586403d83d2) (w 0x294460880519072 0x101a034c3bd07ce 0x7cc1de8c1100a2 0x1be034895480a3)) (q (w 0x14c46bf4085807a 0x4fc0c38e43001a 0x7f408a819d062a 0x442ad83c701de) (w 0x2f400f81a300de 0x90c122833506a2 0x1acc0218915010a 0x290c12b80031412))) (q (q (w 0x640188749090e 0x12e2001c011005e 0x112405e40858806 0x440d6820b006e) (w 0xc5c0db83c6810f 0x63c0d08fbf0e5a 0x91405e830f006e 0x1a44aa8127010e)) (q (w 0xcf47918a4304ae 0xc601880110b7a 0xf9c401883f080d 0x1841d4828503d2) (w 0x2f40d18189063e 0x7f411082450266 0x293c19e8127007a 0x2824021891507de)))) (q (q (q (w 0x95c359806f0022 0xfbc52784871486 0xbc00180311412 0x24e451280110032) (w 0x24e402989d08007 0xe0088003005f 0xc00c900b1431 0x20a001c011005e)) (q (w 0x35b432186490c26 0x10dc1ae81a2805f 0x77a018c01102fa 0x4456f8a85103e) (w 0xbc42908dc4806f 0xe7c88c8fbd1a66 0x20ec414889911ee 0x33dc67c861d006e))) (q (q (w 0xfa41d483af0776 0x1d5c11e81f916ea 0xde479a403d8022 0x5f4140806f863a) (w 0xcf43ab803d13a2 0x8f452380191432 0x97414840838022 0x341c26082a91fd2)) (q (w 0x51c1f38ceb0396 0x7e4321911909ee 0x28645238961010f 0x2c521801903f2) (w 0x440418a4f1412 0x13641618828812b 0x93c04387a909b6 0x24547aa82830942))))))) (q (q (q (q (q (q (w 0x28240058a43012a 0x44640418a4f148e 0x25600880191432 0x35ec53e8d45162d) (w 0x33ac20587d7037e 0x51c1f389b90392 0x2b54321911909ee 0x286404a80a983f2)) (q (w 0x159a04aca470032 0x1c246f18d5f01ee 0xea452180370e16 0x19a450480270016) (w 0x354c56f823d148e 0x4400c8a19150a 0xdc3858dd88017 0x3404464846d0752))) (q (q (w 0x1f845428e3b0016 0x226485788431062 0x19a40fc80951142 0x293c00c8a19047a) (w 0xe2005c0110106 0xde41528031011a 0x5f41918281063a 0x4411e8019067a)) (q (w 0x9c00589d0804f 0x23f4017876c8017 0xeec1bd88a111e2 0x9e0fc875716ea) (w 0xbe008833d00dd 0x293c09280751bad 0x364a018c00303f2 0x20a44368adf150a)))) (q (q (q (w 0x44640fc87a919d6 0x190c27b803100df 0x293c09281f92232 0x6450c8a47004e) (w 0x4001800b0cd2 0x38ec1f540318912 0x2a1468f847f1aa6 0x226485788430fc2)) (q (w 0x282203ac1f91142 0x286403a8031028a 0x40058a470032 0x5ac46040318006) (w 0x55455e83f91fea 0x1d5c3bb814f20da 0x355c69d40838022 0x443c521408d93a2))) (q (q (w 0x1b7412384bd0ac6 0xf143ae8cdf0bbe 0x1dc451286cd0596 0x19a43ab80830eda) (w 0x6450c81a7148e 0x226454288a11062 0xc404688971556 0x4400080030016)) (q (w 0x2e01889d11a76 0xb140a0801d1abd 0x5e452183e507be 0x3c8c25f87a502e6) (w 0x289441d88290fb2 0x7ac1d581b30fa2 0x291c00c8a19077a 0x162c24a403183de))))) (q (q (q (q (w 0x5e41f282c50282 0x1f6425f87a502e6 0xef41d581b31076 0xd1c52780311412) (w 0xc60f780191432 0x4022041c00b0295 0x25540b48fed0062 0x293c00080030016)) (q (w 0xe00c8a190106 0x2e0b984ff16bd 0xcf411e80a107b5 0x20c441680318022) (w 0x286c3908ec711fa 0x118c3c68c9b0422 0x2e344958b871586 0x4424480190ab2))) (q (q (w 0xc4390808a8107 0xc6008802b0ba6 0xc44918c591275 0xac7c5878d0422) (w 0x2202018c0110006 0x1e341088a991f36 0x22e008800308c6 0x210c5429023009d)) (q (w 0x2a0c59588fd11ee 0xeec1d7875703d2 0x18f408480e90cd2 0x842027c7991246) (w 0x22c491804f2016 0xc04187990062 0x4c07589488063 0x286c07284610c32)))) (q (q (q (w 0x642ac8b8d13f6 0x443c684630422 0x6ac62c80468027 0x4c2a2878d1886) (w 0xc23182110062 0xfbc49140138022 0x4c00187990063 0x4e001801316aa)) (q (w 0x7f470c83e10345 0x26e2027c011024e 0x51c6928b130fae 0x441a984428107) (w 0x23616d831c8117 0x1e347c5803b1435 0xda400880190056 0x270c15380190ab2))) (q (q (w 0x288401e403b8032 0xa4c0d1409592be 0x9fc173809907da 0x255c652808b01e2) (w 0x289c0a781eb0a8a 0xac3c68f8b012a 0x1e6401d833d047a 0x12c204ac01103f2)) (q (w 0x9e0138835155a 0x51c1f3897500dd 0x1d4321911909ee 0x2914037c25703f2) (w 0x254013801b1496 0x19a424487990076 0x5ac57c40278f1a 0x53c01788df0752)))))) (q (q (q (q (q (w 0x274c4e287570c32 0x8f4015878d1f16 0x368c4e940758022 0xec03a82570f1a) (w 0x1e6400d80271396 0xee1d4802e804f 0xc0098001004d 0x1e341f78a1a804f)) (q (w 0xf450540758032 0xec5ba403d940a 0x3c4195403b8eae 0x7241f38d071db2) (w 0xec525801103f2 0x8f4015878d007a 0xf6008807503f2 0x6c502806f1405))) (q (q (w 0xcfa037c075007a 0x7e40a28dd704ae 0x1d401e806f00f6 0xbc1d482ea807b) (w 0xac3c689d30eae 0xc3cc89c3047a 0x113a017c0110032 0x29ec11a82c10fe2)) (q (w 0x1f740838a7d1006 0x2dac00587b90fae 0x1acc12b807b028e 0x272c01781e30022) (w 0xf402389c3139a 0x1e6400d80010cd2 0x640018013004e 0x32040dc87d88007)))) (q (q (q (w 0xcf4046401382f2 0x8f401580110032 0x72476c40278022 0x283c3cb8a18805f) (w 0xb9a01ec0030032 0x4417a406f8022 0x236008831a80eb 0x4d204ac0110639)) (q (w 0x4408d40998022 0x37600881228197 0x4da06fc0110255 0x4414940e38022) (w 0x3ae008833681cb 0xcf207ac0110671 0x4419940fd8022 0x41600882448207))) (q (q (w 0x6d2084c01106ad 0x441b1410b8022 0x45600883768227 0xdfa08dc01106f9) (w 0x441c041238022 0x4ae008838a824b 0x3eaa002c0110009 0x4416941338022)) (q (w 0x4de008839c826b 0x6f209dc0110771 0x441e741418022 0x52e00883d2828b) (w 0x3da20a6c01107b1 0x4420e41538022 0x59600883d082ab 0x42520b5c011086d))))) (q (q (q (q (w 0x4411241758022 0x5f6008846282f7 0x11aa0bfc0110571 0x4424141818022) (w 0x61e0088a16830b 0x13a20cec0110991 0x4428741a18022 0x6ae00881ec8353)) (q (w 0x14b208fc011023d 0x4416f41af8022 0x49e0088126836b 0x4c2097c011025d) (w 0x440b041318022 0x6de008857682c3 0x8f2015c0110055 0x4402941b98022))) (q (q (w 0x6f6008898a80a7 0x8ea0dfc011062d 0x4400f41dd8022 0x77e0088236803f) (w 0xffa0f3c01106a9 0x441b041ed8022 0x56008801483df 0x109a0fbc0110759)) (q (w 0x4420741ff8022 0x34600880d08407 0xca008c0110945 0x3f40de81e71692) (w 0xa8451842098372 0x1cb4326420b8876 0x82463181650072 0x16402e80190b72)))) (q (q (q (w 0x79c019805f0112 0xe60dc81bd01fa 0x282202cc53b05dd 0xe4108805900ae) (w 0x1bc078820b0f2e 0xa9402e827f0206 0x6f40f3803300be 0x6e4344800301fa)) (q (w 0x15e3cb89388073 0xe40018059925e 0x5f45184039807a 0x20e202ec0030876) (w 0x19744c8860f1dc2 0x8041268171122a 0x5742d480cb0b72 0x17e02989d107d2))) (q (q (w 0xc240ea8b791229 0x25541de84d316ea 0x5744e88a4f00be 0x10f429d84290196) (w 0x1b2044c79700a6 0x1b6093818b034a 0x352081c1e50531 0x41405581b7062a)) (q (w 0x3f4047806d017a 0xea45e5408f824e 0x5c430781c714c2 0x273c06480bb0b46) (w 0x62c09f831505f2 0x57413680d10336 0x23c00780e50276 0xff408189150a82)))))))) (q (q (q (q (q (q (q (w 0x1d5c3bb8a090b72 0x14c3cb89d107d2 0x1b7408881270402 0x95c34487570306) (w 0x2824359805313a2 0x1e5c66987970112 0x84412b8cf2801f 0x23e3cb8cd28113)) (q (w 0x23a064c25701c1 0xe402e800f0112 0xe63cb89d0801f 0x164029805d001e) (w 0x6c518400f8006 0x16600780031456 0x1d2c0d180bd213d 0x84c37f865c80bb))) (q (q (w 0x3f408280b11c4a 0x125c0ab82010b72 0x156c2fa40898f2e 0x22402e80e50276) (w 0x87c4aa8201024e 0x19943a58793149e 0x1e5c2dc8a4313a2 0x401a02ec05301fa)) (q (w 0xf402e82110f2e 0x24e201ec059001e 0x3c01e89330036 0xf61118374801f) (w 0x9c1d4816901d1 0xac3c68f8b1466 0x9e0018799138e 0xfa46cf8b031909)))) (q (q (q (w 0x72c0328db080b3 0x78443e800b10e6 0x2e1f48257028e 0x28b400c8a0f0002) (w 0x271c00d8a2b004e 0xc51880030f32 0x3646eb4027801e 0x9c80b405d82d2)) (q (w 0x27fa013c0031462 0x2fd40868461013e 0xa3c030824f12ba 0x28cc13f83e9054a) (w 0x6e4015878d0116 0x64507816901fa 0x1960a7801b1456 0x1842158d6b1221))) (q (q (w 0x1f7c02e85651a4e 0x20a4417845b15be 0x27fc1f3837317ea 0x2534032825720fa) (w 0x53c00d8a2b03d6 0x640018a0f0a8a 0x28c40138a1d1a6e 0x212013c00f0006)) (q (w 0x196098811f1eae 0x1b3455581390e09 0xea42038c211072 0x1940db808d04fe) (w 0x8c0b0891503ea 0x3f429d85b5035a 0x1e5c3ab81b902d2 0x12540e2887c8047))))) (q (q (q (q (w 0x8546bd83bb01ee 0xfa40f08b751a0e 0x2a146d98036810b 0xd9c82840378eae) (w 0x21d4489852711ca 0x7fc3d789db0d9a 0x10ac219842d0836 0x1a3c0ad84990936)) (q (w 0x93c12e868b0d22 0x3c52380030002 0xe50480191432 0x291c00083950109) (w 0x1e5c00c8a191412 0xdc47b800f004e 0x6e450c83e90046 0x9c3cb8019001e))) (q (q (w 0x1b7c0018bf6806f 0x247c2528cff19be 0x20e441e8a7d1556 0x1d5c1f48023006e) (w 0xe0138797001e 0x8e4aa8199176d 0x1e5c00781690006 0x9c3cb8cd3004e)) (q (w 0x1b5c03f82168007 0x1d2c2128e25027e 0x290c33281a9092e 0x1e5c00181b901fa) (w 0x4c40d14003804e 0x33c44c181a2806f 0xbec184816b122a 0x78402c88730752)))) (q (q (q (w 0x3f42da83e9028e 0x5a4200879704e2 0x25c504407f8a76 0xc011825700fe) (w 0x3c0b480270f2e 0x23f409c8f7c80ff 0x4140b5837b0346 0x2dd401d83a90776)) (q (w 0x408433283e901fa 0x8c03f8a430e96 0x9c400c8a19148e 0xc0b484010f2e) (w 0x375a001c00f004e 0x334a007c1692042 0xe01387970006 0x1ddc00c87970089))) (q (q (w 0x9c04780270006 0x9c3cb8cca8007 0x12dc0c640038006 0x16e4093820103de) (w 0x6ec0c94019837a 0xfc6d481a103da 0x16cc097855301ea 0x9e0018145098a)) (q (w 0xee06e80e30345 0x3d407181dd00dd 0x1160998922807f 0x36aa03fc1bd004d) (w 0x63c06580df0806 0x22600185bd0142 0xa9408d86fd1b11 0x2f406f81dd0066)))))) (q (q (q (q (q (w 0x284044815f02ba 0x3f22019c5bd037a 0x2f8432188990e12 0x22e0e88de08113) (w 0x191c20580c502ed 0x2c4c69288390fae 0x1012047c1f907d2 0x1dfa04bcb170602)) (q (w 0x21b427c84fb0116 0xfa40a38219011e 0x20e1f480828117 0x2b7c2528ae70081) (w 0x10641d883d1082 0x2541d081df027d 0x7b40d180cb0276 0x27e13180a4811f))) (q (q (w 0x1f2a01bc11f006d 0x14c49c81e30c42 0x22c456a40a59462 0x29409640c5885e) (w 0xc60be8030814b 0x272450880831401 0x20e0018001146e 0x2a2a065c3ef1385)) (q (w 0x11c502808b0eae 0x33e404481e30002 0x2940f183fb0196 0x1d4c2dd83a30106) (w 0xc4075802b0e8a 0xc60eb8621014a 0xbc43da81071fad 0x1f6447b839f19fe)))) (q (q (q (w 0x48c61f883b1052 0x2dd41d483af0776 0x3641f484310eae 0x1d5c51689e1043a) (w 0xe8c507817d125e 0x1d4c2dd89ff0d5e 0x287407587450056 0x29400d8a2b1452)) (q (w 0xc601889c70006 0x11e3a285bb03ed 0x20e1e48413032d 0xc601887990149) (w 0x2260a284131c25 0x4f422d82f706e5 0x22e12b85a50b42 0x112065c17d0149))) (q (q (w 0xc01880cb07de 0x2bfa022c0a50f32 0x22c418860f11fa 0x4f41f4825706e6) (w 0x6ac2628e850eae 0x19843a285530b62 0x1145158a290d62 0xc01880a50036)) (q (w 0x28b44f0800a8117 0x32c497808b141e 0x6c0228a2b138e 0x38ca005c031014a) (w 0x20a045c74501d6 0xef402c40838112 0x29400d8a2b00b3 0x32c497800b129a))))) (q (q (q (q (w 0x1e640188045138e 0x68a005c211014a 0x4240c0802d08e6 0x17242538f7302c6) (w 0x3e742958100805b 0x4546d4828b098a 0xfc04c81350356 0x227439187250006)) (q (w 0xc601580eb0b8e 0x922005ca990015 0x5543aa403f822a 0x4ac1244045836a) (w 0x52c022872305a2 0x4bc0da85c70eaa 0x16e402d40458006 0x2263cd800a80b7))) (q (q (w 0xc00587971475 0x1f60de807c814b 0x32e0c88c910591 0x290a068c0bd031d) (w 0x1ad435890fd00b6 0x2c00c811081ab 0x44200cc00b0f2e 0x3a5206cc00b02f6)) (q (w 0x4f443982fb0612 0x290c7df81a30316 0x14ec02d81b100be 0x49c3cb83e90b72) (w 0x50a02dc00b0402 0x1e5c2a082d50426 0x1fa405b405f824e 0x20e44b582511b2e)))) (q (q (q (w 0x264403c8103080a 0x65402f89150612 0x49c3cb83e90386 0xafa05bc00b0402) (w 0x2d0206ec76d1562 0x1b3c38281cf05f6 0x1aac36e80dd0d9a 0x3863ab8acd07d2)) (q (w 0x136375847b0099 0x14bc13580e11486 0x2dc30181570426 0x2b342dc83a9075e) (w 0x16c50480a50eae 0x36450c821f12aa 0x16e5ba800b0f2e 0x2f405580bf0649))) (q (q (w 0x1e5c0d8824d013a 0x2ae2a08201024e 0x23dc22b80b50b31 0x84c53080b1015e) (w 0x17c0a183a90c1e 0x2ac50484310a82 0xc00587971432 0x29a4526803c80bf)) (q (w 0x73c47e88f71062 0x87406e8c3f0d9e 0x3e2057c7570cc2 0x2bc36e86cd071e) (w 0x13452186ab01ba 0x55c645821304d6 0x2824218805f0c06 0x79448a85410156))))))) (q (q (q (q (q (q (w 0x1d5c2dc80a500b6 0x87c4aa8a4707d2 0x2c3cb80d91432 0x1343cb80d4809b) (w 0x64052800b0002 0x66005821100ae 0x6402a80530071 0x42c07340198016)) (q (w 0x27c7ab8a970706 0x39ec23a83211d7a 0x14ec03280c70e96 0x73a01cc0030b6a) (w 0x2aac026c76d0d9e 0x1d5c3ec87d7150a 0xb340ca8ee480ab 0x183c3258651153e))) (q (q (w 0xfa468340578016 0x2c7c18381c480b7 0x51c5238001001e 0x61c5588fb880bf) (w 0x2a0421587f3101e 0x17c030806318a2 0xd6448a805b020e 0x40840a381cb00ae)) (q (w 0x1941f48a470002 0x87433085b50a76 0x286401180391486 0x1d5c0058169018e) (w 0x2a1447e804c80b7 0x3214026c8291062 0x17e1f480010eae 0x34e41ad874f21ad)))) (q (q (q (w 0x654614816e80c7 0x2c4c16683a90fae 0x18c275860f153e 0x3af422c910700c2) (w 0x290c73d84750642 0x51c56681cb00be 0x14ec2da87572042 0x2c063802307d2)) (q (w 0x332c001805b02d2 0x19bc41e40238016 0x87406e80850da2 0xfa40008757014a) (w 0x2c5a02dc019028e 0xb741838adf176a 0x2c7c3ec8b230a36 0x419c82889e510fa))) (q (q (w 0x72c5238001122a 0x10c40a381692042 0xbc202fca091432 0x33b43eb83bb1556) (w 0x2163ab87a702e6 0x4fc006819f0385 0x1c1437686eb0216 0xc4c72184ef015a)) (q (w 0xc10282830a82 0x2a1455583108157 0xf3458f87d90fae 0x2b60a38757014a) (w 0x13bc0ab86eb0e09 0x2b403083130156 0xa0c04280f10157 0x290c02f80c10a82))))) (q (q (q (q (w 0x2c0bd8a1900b6 0x2940118a09148e 0x5a481081cb07d2 0x16e0018019028e) (w 0x408402d8bb712a9 0x1f6202dc01902d2 0x286421883cd035e 0x5a4200827100f6)) (q (w 0x2a7c12880ce80bf 0xef402c80810fa6 0x72c02f817b12aa 0x2c8108147159a) (w 0x1d5c00c8169014a 0x8c504805b07d2 0x2742011c0a50032 0x2c3cb80230112))) (q (q (w 0x2f1c6e9806a8047 0x7742a6808c80b3 0xc0b084590012 0x135c58c80968013) (w 0x16431786270012 0x11dc23782070cba 0x5a403084bb0972 0x2c2da81cb02f6)) (q (w 0x1d5c1fd814700ae 0x7140268bf68013 0xd6448a800902de 0x194521805500ae) (w 0x1d5c2da853b0072 0x5ec50c89f3148e 0x51c0e583fb0016 0x40845ba83bb0752)))) (q (q (q (w 0xb64589400982d2 0x1f643eb83011bbe 0x24548339051163e 0x28240a389f3148e) (w 0x150414180aa8073 0x290c07880390182 0x2450486af1a0e 0x2c0bd8a19148e)) (q (w 0xeec0a381cb07f6 0x2940b4902116ea 0x9e43d440098006 0x23f441c8831042a) (w 0x18c3078bc71626 0x290c2da8e7b0642 0x2435a86b11412 0x8c0b480a50016))) (q (q (w 0x1e6c4e88019028e 0x1244aa40098016 0x1e5c00c80090016 0x24c00540098016) (w 0x1ba004ca990012 0xb2005c003007e 0x14ec09780a119aa 0x14c49c40198b82)) (q (w 0x37c20c402393a2 0xb60a680cb017a 0x28ea012c02b0049 0x2ec05940398006) (w 0x1261f38592807f 0xcc097814101a1 0x24e401280a11672 0x7c43054033944a)))))) (q (q (q (q (q (w 0x370c008807f028a 0x145c68980bc809b 0x49c0fe86490312 0x122c6a7405583d2) (w 0x356c18586e70da2 0x5b42048817119e 0xef40f9864907ce 0xa0c04d805512aa)) (q (w 0x22dc1578f3d122a 0x6bc41d88571132 0x1abc0268a190862 0x1a2431e80331412) (w 0x291c01280390002 0x245128939149e 0xce0048a4f0d0a 0x2092026c4c5026d))) (q (q (w 0x68c2bf8d9101ca 0x9a401dc0f50076 0x5042a9858f009a 0x28943a480c70b5e) (w 0x21a02ac009149e 0x20a44178ddf15ce 0x1b441dd802880af 0x72c02b87a9038a)) (q (w 0x7e40a383e71a0e 0x28642448a470002 0x199c01c803300aa 0x293c34280030d12) (w 0x13dc05340298012 0x190c16280c3003a 0x22643d281791ca6 0xeac0d980410fb2)))) (q (q (q (w 0x5a47f68199148e 0x7650c8955077a 0x15603b8523022d 0x204c6ad8dcf1a89) (w 0x3b6410a83bb00aa 0x7e46bd86af028e 0xa401c8a09148e 0x97400240558066)) (q (w 0x1ea40b990b919fe 0x29f4252814707ce 0x158402a8839107a 0x69c01981f90002) (w 0x15411c8a1880ab 0x7e45048a470002 0x1442014c0330052 0x255402ac3bd03f2))) (q (q (w 0x1e3c019802900af 0x3d403e40298012 0x1667cd80288067 0x9402c80191461) (w 0x2cd450c40199272 0x2dba02dc0290032 0xf9c22d842b18d2 0x14ec0b184bb02b2)) (q (w 0x28642a2805b0b9e 0x24e401480a10032 0xcc2088a188033 0xa401c80591462) (w 0xce00c8a091272 0x5641f381db0291 0xcc4aa83bd08c2 0x6601480191412))))) (q (q (q (q (w 0x117406281d90419 0x5640f4861b1c72 0x282435785870cc2 0x12451840338012) (w 0xa400c8a4f0f26 0x1dc54a40198012 0x4fa014c00903ea 0x77c212855b01de)) (q (w 0x2540df80bd0346 0x293c3a3801f03da 0x24e40938025144a 0x3cf448a401f8012) (w 0x31dc22388990136 0x10c400f83a90216 0x9451d80270ab2 0x28c449c84351412))) (q (q (w 0x290c5278a250f26 0x7e00180090032 0xb46bb8091041d 0x4bc1018da92266) (w 0x3d42a98dc30226 0x293c21a8793004a 0x240018939144a 0x9941cb808e804f)) (q (w 0x5414e813f0146 0x183c04d8283088e 0x226479e8643122a 0x9c2ac843118ee) (w 0x7c4aa83bd03e6 0x1e4c21a8a311412 0x290c3a38a3b0802 0x945128a4f0032)))) (q (q (q (w 0x5600180091272 0x439200fc58f0099 0x22846908d7b082a 0x187c3ef87e11082) (w 0x7e403990510c2a 0x36c0024025828e 0x1fac0388067039a 0xb74417800f096a)) (q (w 0x8541dd88131a8a 0x51c0fc84071af6 0x4523802507ce 0x120406b8d76801f) (w 0x48400284c516ee 0x1848a686a51d4a 0xf3485c824f1832 0x29f425283731cb6))) (q (q (w 0xa0c0078839107a 0x51c1f38025122a 0x1ba40fc8a470002 0x2640d385610e8e) (w 0x1e4c518801f1412 0x645218a4f144a 0x397a002c009002a 0x210c3f08a850f6a)) (q (w 0x3cc45088990602 0x22f479e8ae901fe 0x204a007c1f90a46 0x12fc6bd840d07ca) (w 0x1402b4027877a 0x293c3c98a31002a 0xa3404640058012 0x1cbc085803700ea))))))))) (q (q (q (q (q (q (w 0x27c1c68eed0e32 0x204a016c6e91ace 0x228410a88311a8a 0x72401283af0776) (w 0x28240a3802f0152 0x15645238001005a 0x1e4c5188005002a 0x293c51280191486)) (q (w 0xb1401340258012 0x10400781b3081a 0x255400e8fed077a 0x7e40028559004a) (w 0x291c00087931462 0x5a452780191476 0x160018009002a 0x12007c3e71d99))) (q (q (w 0x16004878f1f36 0x242b0834f0295 0x548058a1a802b 0x1e5c519817d0422) (w 0x1e34004893b000a 0x1544ab4015800a 0x282c3cb80311466 0x240028a1b002a)) (q (w 0x38bc01480208033 0x53c00c86af08c2 0x401583a3144e 0x28f4002801b148a) (w 0x2450d834f002a 0x66002878d0006 0x64023882b144d 0x760048005002a)))) (q (q (q (w 0x123c36881c50025 0x1194349869501ba 0x234426086e70eb2 0x35ec68091191b5a) (w 0x20ec3ec8899116e 0x1abc63d80ed035e 0x198400e89691416 0x6c5258a45147a)) (q (w 0x7e400080050056 0xc0048019002a 0x133a009c0050f1a 0x4c3c680158012) (w 0x245274005800a 0x4c00290088027 0x240028c4d0033 0x143cc8018800b))) (q (q (w 0x660228a4e800b 0x282c50d8009000a 0x286200ec0091276 0x7c50440218f1a) (w 0x35ca012ca25003f 0x7ec002830904ae 0x4fc18a803e804f 0x62c6688249036e)) (q (w 0x24540fe809d217e 0x362c0068159004e 0x2b0c50483910382 0x7c04c80f50046) (w 0xc0028021004a 0xa7c4068fa8803f 0x11c43978b530016 0x348a88e6703a6))))) (q (q (q (q (w 0x7043a386e91b16 0x2b0c5048a430722 0x8404c80f5003e 0x2e49c80050006) (w 0x9a40a086670075 0x289406985530e92 0x740108ac31412 0x8a006c9390006)) (q (w 0x2c0068a311f36 0x743c68a31003a 0x24ec00c8a0a8017 0x2a006c0050012) (w 0x286a005c00d0f26 0x24005800d8042 0x1e6402489d28017 0x140058133149e))) (q (q (w 0x293a00cc0030012 0x560048019002a 0x12400280030265 0x4022005c00b0033) (w 0x2c00a801d8f1a 0x2c3c68a308017 0x1e4c00a400b802a 0x4224002400b8016)) (q (w 0x13c0418166802b 0x10c00389d5122e 0x46412b818502fe 0x6d42e58a45033a) (w 0x24ec0ba8a4f0036 0x28cc1a780f50912 0x140048a3d0d6a 0x6c52740078006)))) (q (q (q (w 0x1c00fc133045e 0x140048a330912 0x7c49d40078006 0x122400389d300a6) (w 0x1400480031466 0x5c08940078016 0x1429180790422 0x42448a430066)) (q (w 0x1ad4518891501f6 0xc002878d1476 0x154c74b80b88003 0x409482111b86) (w 0xc04c80f50912 0x40c00d902e8003 0x24e447f86b507ce 0xc00280011262))) (q (q (w 0x29d474b80cc8003 0x2e45be803502be 0x44c092806d1b52 0x4a41088dc30aa6) (w 0x26407a848903fa 0x842000c0030002 0x24bc49c810f1f36 0xc24480990002)) (q (w 0x154c0f88d908003 0x95c08e82111b86 0x28c407a84891486 0x5e00180051476) (w 0x3044484870b07ad 0x446c88d03077a 0x3c1088dc30aa6 0x12b41f380170e8e)))))) (q (q (q (q (w 0x4bc3c68a3112aa 0x3e000840101ea 0x6c499825700a1 0x24bc48c893907ce) (w 0x2c0028001001e 0x6c83f4001800e 0x1ec00c8a3100ba 0x600080050016)) (q (w 0x6000801d000d 0x600080090019 0x40048797149d 0x28c2000c0010f26) (w 0x1e00280030266 0x7f429f8d1d0179 0x3ec417d8915049a 0x1409383e71d62))) (q (q (w 0x964336856a8017 0x54438882ff02a6 0xdb45268d530096 0x29a45428bc506e6) (w 0x20f453e80c915be 0x255400588391076 0x198452383e700d2 0x24e40f4911304ae)) (q (w 0x140008a3b1412 0x27440698a430006 0x2e00989391412 0x2892006c03d10c9) (w 0x34c521400b8016 0x1c49c800b0d62 0x28245188a3b144a 0x402c00180050026)))) (q (q (q (w 0x1e0008a3113a2 0xa5c58b90431131 0x7a48898d7b002a 0x2eca005c0050002) (w 0x187c28c8b3d04fa 0x1ad42188eb10016 0x400281e901da 0x8ac64a800c8017)) (q (w 0x2b7448f8ae7176a 0x20f44208a7d15be 0x3b400588391076 0x27440f483e72226) (w 0x1ad421889f3148e 0xc00080051476 0x4c3c980071462 0x6bc41d800a800f))) (q (q (w 0x6d40458a0b12d2 0x292c2c381331276 0x6c52286b113ee 0x40028009147a) (w 0x274c00484cf0006 0x1a001c009000e 0x289a001c0030f1a 0x400480032016)) (q (w 0x1c3c680091466 0x462680068003 0x1e5c00340018012 0x1e6452740018002) (w 0x43ca80010012 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h15 h27 h28 h44 h46 h58 h59 h62 h64 h91 h116 h120 h128 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2753631 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3510,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z816,Z4106,Z816,Z816⟩,Z1606,Z2368⟩,⟨⟨Z164,Z3713,Z164,Z164⟩,(R Z1010 u28 28),Z1811,(R Z2590 u116 116)⟩,⟨⟨Z471,Z3896,Z471,Z471⟩,Z1190,(R u37 Z1972 37),(R u128 (R u120 Z2900 120) 128)⟩,⟨⟨Z600,Z4008,Z600,Z600⟩,Z1436,Z2167,(R Z3237 u59 59)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3568,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z883,Z4127,Z883,Z883⟩,(R u37 (R u1 Z1678 1) 37),(R u15 Z2392 15)⟩,⟨⟨Z187,Z3764,Z187,Z187⟩,(R Z1039 u116 116),Z1846,Z2639⟩,⟨⟨Z492,Z3923,Z492,Z492⟩,(R u120 Z1227 120),Z2026,(R u121 Z2936 121)⟩,⟨⟨(R (R Z665 u69 69) u79 79),(R Z4031 u60 60),(R (R Z665 u69 69) u79 79),(R (R Z665 u69 69) u79 79)⟩,(R u85 Z1487 85),Z2217,Z3318⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3618,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z926,Z4149,Z926,Z926⟩,Z1750,(R (R Z2457 u44 44) u46 46)⟩,⟨⟨Z353,Z3795,Z353,Z353⟩,(R u21 Z1077 21),(R u37 (R Z1888 u5 5) 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u27 Z515 27),Z3944,(R u27 Z515 27),(R u27 Z515 27)⟩,(R (R Z1310 u28 28) u58 58),(R u120 Z2057 120),(R u121 Z3026 121)⟩,⟨⟨Z719,Z4067,Z719,Z719⟩,(R u62 Z1519 62),Z2260,Z3351⟩⟩,⟨⟨⟨Z141,Z3661,Z141,Z141⟩,Z968,Z1773,(R u57 Z2490 57)⟩,⟨⟨(R u65 Z434 65),Z3866,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1132 21),(R u101 Z1932 101),Z2824⟩,⟨⟨(R (R Z559 u79 79) u91 91),Z3987,(R (R Z559 u79 79) u91 91),(R (R Z559 u79 79) u91 91)⟩,Z1340,Z2117,(R u57 Z3124 57)⟩,⟨⟨(R u15 Z783 15),Z4085,(R u15 Z783 15),(R u15 Z783 15)⟩,(R u15 Z1556 15),(R u37 Z2291 37),Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3517,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z821,(R Z4111 u60 60),Z821,Z821⟩,(R Z1630 u64 64),(R Z2378 u126 126)⟩,⟨⟨Z175,Z3719,Z175,Z175⟩,(R Z1015 u28 28),Z1818,Z2594⟩,⟨⟨Z475,Z3904,Z475,Z475⟩,Z1199,(R u101 Z1995 101),(R u57 Z2924 57)⟩,⟨⟨Z612,Z4016,Z612,Z612⟩,Z1440,Z2188,(R u128 Z3245 128)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3574,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z898,Z4133,Z898,Z898⟩,(R u101 (R u65 Z1704 65) 101),Z2399⟩,⟨⟨(R Z272 u5 5),Z3775,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u21 Z1052 21),Z1853,(R Z2644 u116 116)⟩,⟨⟨Z498,Z3928,Z498,Z498⟩,(R u57 (R u27 Z1239 27) 57),Z2042,(R u121 Z2940 121)⟩,⟨⟨Z672,Z4037,Z672,Z672⟩,Z1500,Z2221,Z3322⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3635,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z932,(R Z4157 u60 60),Z932,Z932⟩,Z1754,(R (R (R Z2461 u44 44) u46 46) u64 64)⟩,⟨⟨Z380,Z3817,Z380,Z380⟩,(R u21 Z1083 21),(R u101 Z1892 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u15 Z519 15),Z3950,(R u15 Z519 15),(R u15 Z519 15)⟩,Z1315,(R u57 Z2074 57),(R u121 Z3037 121)⟩,⟨⟨(R u15 Z736 15),Z4071,(R u15 Z736 15),(R u15 Z736 15)⟩,Z1529,Z2264,Z3380⟩⟩,⟨⟨⟨Z151,Z3668,Z151,Z151⟩,(R Z983 u91 91),Z1785,Z2541⟩,⟨⟨(R u65 Z446 65),Z3875,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u21 Z1144 21),(R u101 Z1937 101),(R u120 Z2837 120)⟩,⟨⟨Z565,Z3992,Z565,Z565⟩,(R u27 Z1358 27),(R (R Z2141 u44 44) u58 58),(R Z3155 u126 126)⟩,⟨⟨(R u15 Z787 15),Z4089,(R u15 Z787 15),(R u15 Z787 15)⟩,(R u27 Z1560 27),(R u101 Z2310 101),Z3460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3525,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u21 (R u1 Z836 1) 21),Z4116,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R u128 Z1645 128),Z2383⟩,⟨⟨Z179,Z3735,Z179,Z179⟩,Z1020,Z1830,Z2613⟩,⟨⟨Z479,Z3909,Z479,Z479⟩,(R u120 Z1215 120),(R u101 Z1999 101),(R u57 Z2928 57)⟩,⟨⟨Z616,Z4021,Z616,Z616⟩,(R u21 Z1449 21),(R (R Z2195 u44 44) u59 59),(R u128 Z3297 128)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3579,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z904,(R Z4138 u60 60),Z904,Z904⟩,Z1726,Z2409⟩,⟨⟨Z291,Z3782,Z291,Z291⟩,(R u85 Z1062 85),(R Z1865 u116 116),Z2651⟩,⟨⟨Z502,Z3932,Z502,Z502⟩,(R u57 (R u27 Z1251 27) 57),(R u120 Z2047 120),(R u121 Z2944 121)⟩,⟨⟨(R Z695 u46 46),Z4041,(R Z695 u46 46),(R Z695 u46 46)⟩,(R u62 Z1507 62),Z2252,Z3328⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3649,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u27 Z941 27),Z1758,(R u128 Z2471 128)⟩,⟨⟨Z403,Z3825,Z403,Z403⟩,(R u85 Z1107 85),(R u101 Z1898 101),(R u62 Z2771 62)⟩,⟨⟨(R u27 (R u15 Z524 15) 27),Z3954,(R u27 (R u15 Z524 15) 27),(R u27 (R u15 Z524 15) 27)⟩,Z1325,Z2086,(R u128 Z3097 128)⟩,⟨⟨(R u15 Z748 15),(R Z4076 u60 60),(R u15 Z748 15),(R u15 Z748 15)⟩,Z1540,Z2268,Z3415⟩⟩,⟨⟨⟨Z156,Z3691,Z156,Z156⟩,Z989,Z1797,(R Z2563 u58 58)⟩,⟨⟨Z459,Z3879,Z459,Z459⟩,(R u85 Z1166 85),Z1957,Z2849⟩,⟨⟨(R Z587 u44 44),Z3997,(R Z587 u44 44),(R Z587 u44 44)⟩,(R (R (R u27 Z1365 27) u28 28) u59 59),Z2148,(R (R u62 (R (R Z3181 u46 46) u58 58) 62) u64 64)⟩,⟨⟨Z792,Z4093,Z792,Z792⟩,(R u27 (R u15 Z1565 15) 27),(R u101 Z2317 101),Z3491⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3551,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z4121 u60 60),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1653,Z2388⟩,⟨⟨Z183,Z3759,Z183,Z183⟩,Z1029,(R Z1842 u44 44),(R Z2619 u59 59)⟩,⟨⟨Z486,Z3918,Z486,Z486⟩,(R u120 Z1221 120),Z2016,(R u121 Z2932 121)⟩,⟨⟨(R u15 Z622 15),Z4025,(R u15 Z622 15),(R u15 Z622 15)⟩,(R u85 Z1478 85),Z2204,(R u128 (R u120 Z3308 120) 128)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3614,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z922,Z4143,Z922,Z922⟩,Z1732,Z2425⟩,⟨⟨(R Z323 u5 5),Z3787,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1069 85),(R Z1869 u116 116),(R (R Z2672 u56 56) u60 60)⟩,⟨⟨Z506,(R Z3937 u60 60),Z506,Z506⟩,(R Z1282 u91 91),(R u120 Z2053 120),(R u121 Z2976 121)⟩,⟨⟨Z707,(R Z4047 u60 60),Z707,Z707⟩,Z1514,Z2256,Z3335⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3654,(R u65 Z128 65),(R u65 Z128 65)⟩,Z946,Z1763,(R u128 Z2480 128)⟩,⟨⟨(R u1 Z408 1),Z3840,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1112 85),(R u37 Z1906 37),(R u120 Z2792 120)⟩,⟨⟨(R u27 (R u15 Z531 15) 27),Z3981,(R u27 (R u15 Z531 15) 27),(R u27 (R u15 Z531 15) 27)⟩,Z1336,(R u121 Z2102 121),(R u62 (R u57 Z3111 57) 62)⟩,⟨⟨(R u15 Z779 15),Z4081,(R u15 Z779 15),(R u15 Z779 15)⟩,(R Z1550 u126 126),Z2274,Z3433⟩⟩,⟨⟨⟨Z160,Z3707,Z160,Z160⟩,Z996,Z1801,Z2577⟩,⟨⟨Z465,Z3883,Z465,Z465⟩,Z1180,(R u37 Z1961 37),(R u128 (R u120 Z2893 120) 128)⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4001,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,Z1432,Z2161,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z796,Z4102,Z796,Z796⟩,(R u27 Z1571 27),Z2356,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3512,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z817,Z4107,Z817,Z817⟩,Z1609,Z2370⟩,⟨⟨Z172,Z3715,Z172,Z172⟩,(R Z1011 u28 28),Z1813,(R Z2591 u116 116)⟩,⟨⟨Z472,Z3899,Z472,Z472⟩,Z1193,(R u101 Z1985 101),(R u128 (R u120 Z2905 120) 128)⟩,⟨⟨Z605,(R Z4011 u60 60),Z605,Z605⟩,Z1437,Z2168,(R u128 Z3239 128)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3569,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z894,Z4128,Z894,Z894⟩,(R u101 (R u65 Z1692 65) 101),Z2394⟩,⟨⟨Z188,Z3769,Z188,Z188⟩,(R Z1040 u116 116),Z1848,(R Z2641 u116 116)⟩,⟨⟨Z495,Z3925,Z495,Z495⟩,(R u120 Z1228 120),Z2029,(R u121 Z2937 121)⟩,⟨⟨(R (R Z668 u69 69) u79 79),Z4033,(R (R Z668 u69 69) u79 79),(R (R Z668 u69 69) u79 79)⟩,(R u85 Z1490 85),Z2218,Z3319⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3619,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z927,(R Z4151 u60 60),Z927,Z927⟩,Z1751,(R (R (R Z2458 u44 44) u46 46) u64 64)⟩,⟨⟨Z365,Z3810,Z365,Z365⟩,(R u21 Z1078 21),(R u101 Z1889 101),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z516,Z3946,Z516,Z516⟩,(R (R Z1311 u28 28) u58 58),Z2064,(R u121 Z3027 121)⟩,⟨⟨Z720,Z4068,Z720,Z720⟩,(R u62 Z1520 62),Z2261,Z3352⟩⟩,⟨⟨⟨Z146,Z3663,Z146,Z146⟩,Z969,Z1774,Z2511⟩,⟨⟨(R u65 Z437 65),Z3868,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u21 Z1133 21),(R u101 Z1933 101),Z2826⟩,⟨⟨(R (R Z561 u79 79) u91 91),Z3988,(R (R Z561 u79 79) u91 91),(R (R Z561 u79 79) u91 91)⟩,(R u27 Z1352 27),Z2126,(R u121 Z3143 121)⟩,⟨⟨(R u15 Z784 15),Z4086,(R u15 Z784 15),(R u15 Z784 15)⟩,Z1557,(R Z2299 u46 46),Z3452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3519,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z822,Z4113,Z822,Z822⟩,(R (R Z1631 u28 28) u64 64),(R Z2379 u126 126)⟩,⟨⟨Z176,Z3721,Z176,Z176⟩,Z1016,Z1819,Z2601⟩,⟨⟨Z476,Z3905,Z476,Z476⟩,(R Z1205 u56 56),(R u101 Z1996 101),(R u57 Z2925 57)⟩,⟨⟨Z613,Z4017,Z613,Z613⟩,(R Z1441 u91 91),(R (R Z2191 u44 44) u59 59),Z3263⟩⟩,⟨⟨⟨Z61,Z3575,Z61,Z61⟩,⟨Z899,Z4134,Z899,Z899⟩,Z1712,(R u15 Z2400 15)⟩,⟨⟨Z284,Z3776,Z284,Z284⟩,(R u21 (R Z1059 u5 5) 21),Z1855,(R Z2645 u116 116)⟩,⟨⟨Z499,Z3929,Z499,Z499⟩,(R u57 Z1242 57),(R u120 Z2043 120),(R u121 Z2941 121)⟩,⟨⟨Z677,Z4038,Z677,Z677⟩,Z1501,Z2222,Z3323⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3639,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z933,Z4160,Z933,Z933⟩,Z1755,(R u128 Z2464 128)⟩,⟨⟨Z396,Z3820,Z396,Z396⟩,(R u21 Z1085 21),(R u101 Z1894 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u27 Z520 27),Z3951,(R u27 Z520 27),(R u27 Z520 27)⟩,Z1316,(R u57 Z2076 57),(R u121 Z3039 121)⟩,⟨⟨(R u15 Z740 15),Z4072,(R u15 Z740 15),(R u15 Z740 15)⟩,Z1532,Z2265,Z3388⟩⟩,⟨⟨⟨Z152,Z3670,Z152,Z152⟩,(R Z984 u91 91),Z1788,Z2547⟩,⟨⟨(R u65 Z449 65),Z3876,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u21 Z1145 21),(R u101 Z1938 101),(R u120 Z2838 120)⟩,⟨⟨Z566,Z3993,Z566,Z566⟩,(R (R u27 Z1362 27) u28 28),(R (R Z2142 u46 46) u58 58),(R u62 Z3167 62)⟩,⟨⟨Z788,Z4090,Z788,Z788⟩,(R u15 Z1561 15),(R u101 Z2311 101),Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3545,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u21 (R u1 Z842 1) 21),Z4117,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1646,Z2385⟩,⟨⟨Z180,Z3739,Z180,Z180⟩,Z1023,Z1837,(R Z2615 u59 59)⟩,⟨⟨Z480,Z3913,Z480,Z480⟩,(R u120 Z1217 120),(R u101 Z2000 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z617,Z4022,Z617,Z617⟩,(R u21 Z1461 21),(R Z2196 u59 59),(R u128 (R u120 Z3298 120) 128)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3596,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z906,Z4140,Z906,Z906⟩,Z1727,Z2413⟩,⟨⟨(R Z298 u69 69),Z3783,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1064 85),Z1866,Z2657⟩,⟨⟨Z503,Z3933,Z503,Z503⟩,(R u121 Z1268 121),Z2048,(R u121 Z2945 121)⟩,⟨⟨(R Z697 u46 46),Z4042,(R Z697 u46 46),(R Z697 u46 46)⟩,Z1511,Z2253,Z3331⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3651,(R u65 Z118 65),(R u65 Z118 65)⟩,Z943,Z1760,Z2472⟩,⟨⟨Z404,Z3830,Z404,Z404⟩,(R u85 Z1108 85),(R u101 Z1901 101),(R u62 Z2773 62)⟩,⟨⟨(R u27 Z528 27),Z3955,(R u27 Z528 27),(R u27 Z528 27)⟩,Z1328,(R u121 Z2093 121),(R Z3102 u116 116)⟩,⟨⟨(R u15 Z749 15),Z4078,(R u15 Z749 15),(R u15 Z749 15)⟩,Z1543,Z2269,Z3417⟩⟩,⟨⟨⟨Z157,Z3694,Z157,Z157⟩,Z990,Z1798,(R Z2565 u58 58)⟩,⟨⟨Z460,Z3880,Z460,Z460⟩,(R u85 Z1167 85),Z1958,Z2858⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z3998,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,(R (R (R u27 Z1366 27) u28 28) u59 59),Z2152,(R u62 (R (R Z3183 u46 46) u58 58) 62)⟩,⟨⟨Z793,(R Z4097 u60 60),Z793,Z793⟩,(R u27 Z1566 27),(R u101 Z2320 101),Z3495⟩⟩⟩,⟨⟨⟨⟨Z35,Z3563,Z35,Z35⟩,⟨(R u85 (R u65 Z868 65) 85),Z4123,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R u37 (R u1 Z1666 1) 37),(R u15 Z2389 15)⟩,⟨⟨Z184,Z3760,Z184,Z184⟩,Z1036,(R Z1843 u44 44),(R Z2620 u59 59)⟩,⟨⟨Z488,Z3920,Z488,Z488⟩,(R u120 Z1223 120),Z2018,(R u121 Z2933 121)⟩,⟨⟨Z650,Z4026,Z650,Z650⟩,(R u85 Z1481 85),Z2205,(R u128 (R u120 Z3310 120) 128)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3615,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z923,(R Z4145 u60 60),Z923,Z923⟩,Z1734,(R Z2432 u79 79)⟩,⟨⟨Z336,Z3789,Z336,Z336⟩,(R u85 Z1073 85),(R Z1870 u116 116),Z2700⟩,⟨⟨Z507,Z3939,Z507,Z507⟩,Z1288,(R u120 Z2054 120),(R u121 Z2980 121)⟩,⟨⟨Z713,Z4049,Z713,Z713⟩,(R u62 Z1515 62),Z2257,Z3337⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3656,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u27 Z954 27),Z1765,(R u128 Z2481 128)⟩,⟨⟨(R u1 Z411 1),Z3841,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1129,(R u37 Z1908 37),(R Z2804 u126 126)⟩,⟨⟨(R u27 Z532 27),Z3982,(R u27 Z532 27),(R u27 Z532 27)⟩,Z1337,(R u121 Z2106 121),(R u62 (R u57 Z3112 57) 62)⟩,⟨⟨(R u15 Z780 15),Z4082,(R u15 Z780 15),(R u15 Z780 15)⟩,(R Z1552 u126 126),Z2276,Z3434⟩⟩,⟨⟨⟨Z161,Z3708,Z161,Z161⟩,Z999,Z1808,Z2586⟩,⟨⟨Z466,Z3885,Z466,Z466⟩,Z1182,(R u37 Z1962 37),(R u128 (R u120 Z2894 120) 128)⟩,⟨⟨Z593,Z4002,Z593,Z593⟩,Z1433,Z2164,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z797,Z4103,Z797,Z797⟩,(R u27 (R u15 Z1572 15) 27),Z2359,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3514,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z818,Z4108,Z818,Z818⟩,(R (R Z1628 u28 28) u64 64),Z2373⟩,⟨⟨Z173,Z3716,Z173,Z173⟩,(R Z1013 u28 28),Z1814,Z2592⟩,⟨⟨Z473,Z3900,Z473,Z473⟩,Z1194,(R u101 Z1986 101),(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨Z606,(R Z4012 u60 60),Z606,Z606⟩,Z1438,Z2169,(R u128 Z3240 128)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3570,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z896,(R Z4130 u60 60),Z896,Z896⟩,(R u101 (R u65 Z1698 65) 101),(R u15 Z2395 15)⟩,⟨⟨Z247,Z3773,Z247,Z247⟩,(R Z1041 u116 116),Z1849,(R Z2642 u116 116)⟩,⟨⟨Z496,Z3926,Z496,Z496⟩,Z1229,(R Z2034 u56 56),(R u121 Z2938 121)⟩,⟨⟨(R (R Z670 u69 69) u79 79),Z4035,(R (R Z670 u69 69) u79 79),(R (R Z670 u69 69) u79 79)⟩,(R u85 Z1493 85),Z2219,Z3320⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3620,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z929,Z4153,Z929,Z929⟩,Z1752,(R (R Z2459 u46 46) u64 64)⟩,⟨⟨Z372,Z3813,Z372,Z372⟩,(R u21 Z1079 21),(R u101 Z1890 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u15 Z517 15),Z3948,(R u15 Z517 15),(R u15 Z517 15)⟩,(R (R Z1312 u28 28) u58 58),(R u57 Z2067 57),(R u121 Z3028 121)⟩,⟨⟨Z722,Z4069,Z722,Z722⟩,Z1521,Z2262,Z3353⟩⟩,⟨⟨⟨Z149,Z3665,Z149,Z149⟩,Z972,Z1775,(R u121 Z2516 121)⟩,⟨⟨(R u65 Z440 65),Z3873,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u21 Z1140 21),(R u101 Z1934 101),(R Z2829 u56 56)⟩,⟨⟨(R (R Z563 u79 79) u91 91),Z3989,(R (R Z563 u79 79) u91 91),(R (R Z563 u79 79) u91 91)⟩,(R u27 Z1353 27),(R (R (R Z2138 u44 44) u46 46) u58 58),(R u121 Z3144 121)⟩,⟨⟨(R u15 Z785 15),Z4087,(R u15 Z785 15),(R u15 Z785 15)⟩,(R u27 Z1558 27),(R u101 Z2304 101),Z3454⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3521,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z824 u79 79),Z4114,(R Z824 u79 79),(R Z824 u79 79)⟩,(R (R Z1632 u28 28) u64 64),(R Z2381 u126 126)⟩,⟨⟨Z177,Z3722,Z177,Z177⟩,Z1017,Z1822,Z2604⟩,⟨⟨Z477,Z3906,Z477,Z477⟩,(R Z1206 u56 56),(R u101 Z1997 101),(R u57 Z2926 57)⟩,⟨⟨Z614,Z4019,Z614,Z614⟩,(R Z1445 u91 91),(R (R Z2193 u44 44) u59 59),(R u128 (R u120 Z3295 120) 128)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3577,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z901,Z4135,Z901,Z901⟩,Z1723,(R u15 Z2401 15)⟩,⟨⟨Z287,Z3778,Z287,Z287⟩,(R u85 Z1060 85),Z1857,Z2646⟩,⟨⟨Z500,Z3930,Z500,Z500⟩,(R u57 Z1245 57),Z2044,(R u121 Z2942 121)⟩,⟨⟨Z683,Z4039,Z683,Z683⟩,Z1503,Z2250,Z3325⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3644,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z934,Z4161,Z934,Z934⟩,Z1756,Z2468⟩,⟨⟨Z401,Z3823,Z401,Z401⟩,(R u85 Z1103 85),(R u101 Z1895 101),Z2753⟩,⟨⟨Z521,Z3952,Z521,Z521⟩,Z1317,(R u57 Z2080 57),(R u128 Z3085 128)⟩,⟨⟨(R u15 Z745 15),Z4073,(R u15 Z745 15),(R u15 Z745 15)⟩,Z1537,Z2266,Z3395⟩⟩,⟨⟨⟨Z153,Z3689,Z153,Z153⟩,(R Z986 u91 91),Z1791,Z2560⟩,⟨⟨(R u65 Z450 65),Z3877,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1156 85),(R u101 Z1939 101),(R u120 Z2839 120)⟩,⟨⟨Z567,Z3994,Z567,Z567⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),(R (R (R Z2143 u44 44) u46 46) u58 58),(R (R u62 (R (R Z3179 u46 46) u58 58) 62) u64 64)⟩,⟨⟨Z789,Z4091,Z789,Z789⟩,Z1562,(R u101 Z2313 101),Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3546,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u21 (R u1 Z847 1) 21),Z4118,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,(R u128 Z1648 128),(R u15 Z2386 15)⟩,⟨⟨Z181,Z3756,Z181,Z181⟩,Z1026,(R Z1839 u44 44),(R Z2616 u59 59)⟩,⟨⟨Z481,(R Z3915 u60 60),Z481,Z481⟩,(R u120 Z1218 120),Z2009,(R u121 Z2930 121)⟩,⟨⟨Z618,Z4023,Z618,Z618⟩,Z1470,Z2198,(R u128 (R u120 Z3299 120) 128)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3598,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z908,Z4141,Z908,Z908⟩,Z1728,Z2414⟩,⟨⟨(R u15 Z308 15),Z3784,(R u15 Z308 15),(R u15 Z308 15)⟩,(R u85 Z1066 85),(R Z1867 u116 116),Z2663⟩,⟨⟨Z504,Z3934,Z504,Z504⟩,(R u121 Z1271 121),(R u120 Z2049 120),(R u121 Z2974 121)⟩,⟨⟨Z698,Z4044,Z698,Z698⟩,Z1512,Z2254,Z3333⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3652,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u27 Z944 27),Z1761,(R u128 Z2475 128)⟩,⟨⟨Z405,Z3833,Z405,Z405⟩,(R u85 Z1109 85),(R u101 (R Z1904 u69 69) 101),(R Z2776 u56 56)⟩,⟨⟨(R u27 (R u15 Z529 15) 27),(R Z3958 u60 60),(R u27 (R u15 Z529 15) 27),(R u27 (R u15 Z529 15) 27)⟩,Z1331,(R u121 Z2096 121),Z3105⟩,⟨⟨Z777,Z4079,Z777,Z777⟩,(R Z1548 u126 126),Z2270,Z3418⟩⟩,⟨⟨⟨Z158,Z3696,Z158,Z158⟩,Z992,Z1799,(R Z2566 u58 58)⟩,⟨⟨Z462,Z3881,Z462,Z462⟩,(R u85 Z1168 85),(R u37 Z1959 37),(R u128 (R u120 Z2887 120) 128)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z3999,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R (R u27 Z1367 27) u59 59),Z2154,(R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64)⟩,⟨⟨Z794,(R Z4098 u60 60),Z794,Z794⟩,(R u15 Z1569 15),(R u101 Z2322 101),Z3496⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3564,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u85 (R u65 Z873 65) 85),Z4124,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,(R u37 (R u1 Z1672 1) 37),Z2390⟩,⟨⟨Z185,Z3762,Z185,Z185⟩,(R Z1037 u116 116),(R Z1844 u44 44),Z2632⟩,⟨⟨Z489,Z3921,Z489,Z489⟩,(R u120 Z1224 120),Z2020,(R u121 Z2934 121)⟩,⟨⟨Z651,Z4028,Z651,Z651⟩,(R u85 Z1482 85),Z2213,(R u128 (R Z3313 u126 126) 128)⟩⟩,⟨⟨⟨Z87,Z3616,Z87,Z87⟩,⟨Z924,Z4147,Z924,Z924⟩,Z1735,Z2435⟩,⟨⟨(R (R Z350 u69 69) u79 79),Z3792,(R (R Z350 u69 69) u79 79),(R (R Z350 u69 69) u79 79)⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1875 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z512,Z3942,Z512,Z512⟩,Z1294,Z2055,(R u121 Z2981 121)⟩,⟨⟨Z717,Z4065,Z717,Z717⟩,(R u62 Z1516 62),Z2258,Z3339⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3658,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u27 Z956 27),Z1770,Z2483⟩,⟨⟨(R u1 Z415 1),Z3854,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u21 Z1130 21),(R u37 Z1909 37),Z2806⟩,⟨⟨Z542,Z3983,Z542,Z542⟩,Z1338,(R u121 Z2109 121),(R u57 Z3117 57)⟩,⟨⟨(R u15 Z781 15),Z4083,(R u15 Z781 15),(R u15 Z781 15)⟩,Z1553,(R u37 Z2287 37),Z3436⟩⟩,⟨⟨⟨Z162,Z3710,Z162,Z162⟩,Z1001,Z1809,(R Z2588 u116 116)⟩,⟨⟨Z469,Z3886,Z469,Z469⟩,Z1187,(R u37 Z1969 37),(R u120 Z2895 120)⟩,⟨⟨Z594,Z4004,Z594,Z594⟩,Z1434,Z2165,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z814,Z4104,Z814,Z814⟩,(R (R Z1602 u79 79) u91 91),Z2362,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3515,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z820,Z4109,Z820,Z820⟩,(R (R Z1629 u28 28) u64 64),(R Z2376 u126 126)⟩,⟨⟨Z174,Z3718,Z174,Z174⟩,(R Z1014 u28 28),Z1817,(R Z2593 u116 116)⟩,⟨⟨Z474,Z3903,Z474,Z474⟩,Z1196,(R u101 Z1987 101),(R u57 Z2923 57)⟩,⟨⟨Z611,Z4015,Z611,Z611⟩,Z1439,Z2170,(R u128 Z3242 128)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3572,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z897,Z4132,Z897,Z897⟩,(R u101 (R u65 Z1703 65) 101),(R u15 Z2398 15)⟩,⟨⟨(R Z270 u5 5),Z3774,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1046 21),Z1851,(R Z2643 u116 116)⟩,⟨⟨Z497,Z3927,Z497,Z497⟩,Z1235,(R Z2035 u56 56),(R u121 Z2939 121)⟩,⟨⟨Z671,Z4036,Z671,Z671⟩,Z1496,Z2220,Z3321⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3632,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z930,(R Z4156 u60 60),Z930,Z930⟩,Z1753,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z374,Z3816,Z374,Z374⟩,(R u21 Z1080 21),(R u101 Z1891 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u27 (R u15 Z518 15) 27),Z3949,(R u27 (R u15 Z518 15) 27),(R u27 (R u15 Z518 15) 27)⟩,(R (R Z1314 u28 28) u58 58),(R u57 Z2070 57),(R u121 Z3036 121)⟩,⟨⟨Z723,Z4070,Z723,Z723⟩,Z1527,Z2263,Z3378⟩⟩,⟨⟨⟨Z150,Z3666,Z150,Z150⟩,Z981,Z1782,Z2537⟩,⟨⟨(R u65 Z443 65),Z3874,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u21 Z1142 21),(R u101 Z1936 101),(R Z2830 u56 56)⟩,⟨⟨(R (R Z564 u79 79) u91 91),Z3991,(R (R Z564 u79 79) u91 91),(R (R Z564 u79 79) u91 91)⟩,(R u27 Z1355 27),(R (R (R Z2140 u44 44) u46 46) u58 58),(R u121 Z3150 121)⟩,⟨⟨(R u15 Z786 15),Z4088,(R u15 Z786 15),(R u15 Z786 15)⟩,(R u27 (R u15 Z1559 15) 27),(R u101 Z2307 101),Z3458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3524,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z827 u79 79),Z4115,(R Z827 u79 79),(R Z827 u79 79)⟩,(R u128 Z1642 128),Z2382⟩,⟨⟨Z178,Z3724,Z178,Z178⟩,Z1018,Z1825,Z2607⟩,⟨⟨Z478,Z3908,Z478,Z478⟩,Z1213,(R u101 Z1998 101),(R u57 Z2927 57)⟩,⟨⟨Z615,Z4020,Z615,Z615⟩,Z1447,(R (R Z2194 u44 44) u59 59),(R u128 Z3296 128)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3578,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z903,Z4136,Z903,Z903⟩,Z1724,(R u15 Z2402 15)⟩,⟨⟨Z288,Z3780,Z288,Z288⟩,(R u85 Z1061 85),Z1859,Z2650⟩,⟨⟨Z501,Z3931,Z501,Z501⟩,(R u57 (R u27 Z1248 27) 57),(R u120 Z2045 120),(R u121 Z2943 121)⟩,⟨⟨(R Z694 u46 46),Z4040,(R Z694 u46 46),(R Z694 u46 46)⟩,(R u62 Z1504 62),Z2251,Z3327⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3645,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z936,(R Z4166 u60 60),Z936,Z936⟩,Z1757,(R u128 Z2469 128)⟩,⟨⟨Z402,Z3824,Z402,Z402⟩,(R u85 Z1104 85),(R u101 Z1896 101),(R u62 Z2770 62)⟩,⟨⟨(R u27 Z522 27),Z3953,(R u27 Z522 27),(R u27 Z522 27)⟩,Z1319,(R u57 Z2083 57),(R u128 Z3091 128)⟩,⟨⟨(R u15 Z747 15),Z4074,(R u15 Z747 15),(R u15 Z747 15)⟩,Z1538,Z2267,Z3412⟩⟩,⟨⟨⟨Z155,Z3690,Z155,Z155⟩,(R Z988 u91 91),Z1796,(R Z2562 u58 58)⟩,⟨⟨Z455,Z3878,Z455,Z455⟩,(R u85 Z1158 85),(R u101 Z1941 101),(R u120 Z2842 120)⟩,⟨⟨(R Z586 u28 28),Z3996,(R Z586 u28 28),(R Z586 u28 28)⟩,(R (R (R u27 Z1364 27) u28 28) u59 59),Z2145,(R (R u62 (R Z3180 u58 58) 62) u64 64)⟩,⟨⟨Z790,Z4092,Z790,Z790⟩,(R u15 Z1563 15),(R u101 Z2316 101),Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3550,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u21 (R u1 Z849 1) 21),Z4119,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R u128 Z1652 128),Z2387⟩,⟨⟨Z182,Z3758,Z182,Z182⟩,Z1027,(R Z1840 u44 44),(R Z2618 u59 59)⟩,⟨⟨Z484,Z3917,Z484,Z484⟩,Z1219,Z2011,(R u121 Z2931 121)⟩,⟨⟨(R u15 Z621 15),Z4024,(R u15 Z621 15),(R u15 Z621 15)⟩,(R u85 Z1475 85),Z2201,(R u128 (R u120 Z3307 120) 128)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3613,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z920,Z4142,Z920,Z920⟩,Z1729,Z2420⟩,⟨⟨(R u15 Z309 15),Z3786,(R u15 Z309 15),(R u15 Z309 15)⟩,(R u85 Z1068 85),(R Z1868 u116 116),(R Z2671 u60 60)⟩,⟨⟨Z505,Z3935,Z505,Z505⟩,(R u121 Z1280 121),Z2050,(R u121 Z2975 121)⟩,⟨⟨Z700,Z4045,Z700,Z700⟩,(R u62 Z1513 62),Z2255,Z3334⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3653,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u27 Z945 27),Z1762,(R u128 Z2477 128)⟩,⟨⟨Z406,Z3835,Z406,Z406⟩,(R u85 Z1111 85),Z1905,(R u120 Z2791 120)⟩,⟨⟨(R u15 Z530 15),Z3960,(R u15 Z530 15),(R u15 Z530 15)⟩,Z1335,(R u121 Z2100 121),(R u62 (R u57 Z3106 57) 62)⟩,⟨⟨(R u15 Z778 15),Z4080,(R u15 Z778 15),(R u15 Z778 15)⟩,(R Z1549 u126 126),Z2271,Z3432⟩⟩,⟨⟨⟨Z159,Z3703,Z159,Z159⟩,Z995,Z1800,(R Z2567 u58 58)⟩,⟨⟨Z463,Z3882,Z463,Z463⟩,(R u85 Z1171 85),(R u37 Z1960 37),(R u120 Z2889 120)⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4000,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,Z1431,Z2158,Z3211⟩,⟨⟨Z795,Z4101,Z795,Z795⟩,(R u27 (R u15 Z1570 15) 27),Z2325,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3566,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4126,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R u37 (R u1 Z1677 1) 37),(R u15 Z2391 15)⟩,⟨⟨Z186,Z3763,Z186,Z186⟩,(R Z1038 u116 116),Z1845,Z2636⟩,⟨⟨Z491,Z3922,Z491,Z491⟩,(R u120 Z1226 120),Z2022,(R u121 Z2935 121)⟩,⟨⟨Z654,Z4029,Z654,Z654⟩,(R u85 Z1484 85),Z2215,Z3317⟩⟩,⟨⟨⟨Z88,Z3617,Z88,Z88⟩,⟨Z925,Z4148,Z925,Z925⟩,Z1749,(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z3794,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1076,(R u37 Z1878 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u15 Z513 15),Z3943,(R u15 Z513 15),(R u15 Z513 15)⟩,Z1305,(R u120 Z2056 120),(R u121 Z2982 121)⟩,⟨⟨Z718,Z4066,Z718,Z718⟩,(R u62 Z1518 62),Z2259,Z3341⟩⟩,⟨⟨⟨Z139,Z3660,Z139,Z139⟩,Z959,Z1771,Z2488⟩,⟨⟨(R u1 Z421 1),Z3861,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u21 Z1131 21),(R u37 Z1911 37),Z2823⟩,⟨⟨Z547,Z3984,Z547,Z547⟩,Z1339,Z2112,(R u57 Z3118 57)⟩,⟨⟨(R u15 Z782 15),Z4084,(R u15 Z782 15),(R u15 Z782 15)⟩,(R u27 Z1554 27),(R u37 Z2290 37),Z3437⟩⟩,⟨⟨⟨Z163,Z3712,Z163,Z163⟩,Z1002,Z1810,(R Z2589 u116 116)⟩,⟨⟨Z470,Z3895,Z470,Z470⟩,Z1188,(R u37 Z1970 37),(R u128 (R u120 Z2899 120) 128)⟩,⟨⟨Z599,Z4007,Z599,Z599⟩,Z1435,Z2166,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z815,Z4105,Z815,Z815⟩,(R (R Z1604 u79 79) u91 91),Z2366,Z3509⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
