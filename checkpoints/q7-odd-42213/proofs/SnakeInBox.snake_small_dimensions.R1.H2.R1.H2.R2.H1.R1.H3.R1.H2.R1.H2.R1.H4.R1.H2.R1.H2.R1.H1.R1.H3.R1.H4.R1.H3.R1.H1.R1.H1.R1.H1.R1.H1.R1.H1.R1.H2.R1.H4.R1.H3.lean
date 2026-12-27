import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2714885 : Store4 := (node (node (node (node (node (lf 1106053) (lf 499757) (lf 141304358756543) (lf 1106053)) (node (lf 29139004497941) (lf 16040730831) (lf 98966515908636) (lf 29139004497941)) (node (lf 123705863905425) (lf 6510321749) (lf 131955757547606) (lf 123705863905425)) (node (lf 16040452239) (lf 128108474212521) (lf 16040452239) (lf 16040452239))) (node (node (lf 11208417415) (lf 4161241136) (lf 3211535) (lf 11208417415)) (node (lf 1237015) (lf 132505178579145) (lf 117659019165736) (lf 1237015)) (node (lf 127005338443943) (lf 8523604055) (lf 127005338443943) (lf 127005338443943)) (node (lf 3959857203) (lf 1957999) (lf 3959857203) (lf 3959857203))) (node (node (lf 110511187370117) (lf 127008023060679) (lf 3178861) (lf 110511187370117)) (node (lf 1677901844) (lf 122610110881991) (lf 116560447045686) (lf 1677901844)) (node (lf 26391030824968) (lf 141302345490593) (lf 26391030824968) (lf 26391030824968)) (node (lf 105015777091735) (lf 9445818464107210014896) (lf 105015777091735) (lf 105015777091735))) (node (node (lf 148437156888591) (lf 7969930299079227113608) (lf 139647641436176) (lf 148437156888591)) (node (lf 119857237680274) (lf 119311441666201) (lf 116561655005256) (lf 119857237680274)) (node (lf 7315267629) (lf 131407143297191) (lf 7315267629) (lf 7315267629)) (node (lf 136901614182553) (lf 16711884985) (lf 136901614182553) (lf 136901614182553)))) (node (node (node (lf 9463472261) (lf 103915996946589) (lf 140754602934462) (lf 9463472261)) (node (lf 86321931657363) (lf 16040714383) (lf 116558702215196) (lf 86321931657363)) (node (lf 1315079681447624741) (lf 123709890978005) (lf 126458870415456) (lf 1315079681447624741)) (node (lf 3288703017) (lf 136904835670185) (lf 3288703017) (lf 3288703017))) (node (node (lf 22541666230281) (lf 491568) (lf 3227943) (lf 22541666230281)) (node (lf 5838921751) (lf 132506252353737) (lf 139649252048936) (lf 5838921751)) (node (lf 127005875298439) (lf 140202833862871) (lf 127005875298439) (lf 127005875298439)) (node (lf 33538661720085) (lf 140203907735783) (lf 33538661720085) (lf 33538661720085))) (node (node (lf 110512261177481) (lf 1035941177416278150) (lf 3219847) (lf 110512261177481)) (node (lf 119307817394327) (lf 999917878962077846) (lf 126456051843126) (lf 119307817394327)) (node (lf 8560118009301034123428) (lf 9445746397716005126304) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 104465954168998) (lf 9445818463007429755056) (lf 104465954168998) (lf 104465954168998))) (node (node (lf 44533509398541) (lf 1695949) (lf 100065759117336) (lf 44533509398541)) (node (lf 88521223397517) (lf 119311307448473) (lf 126457259802696) (lf 88521223397517)) (node (lf 15906250925) (lf 127558852591782) (lf 15906250925) (lf 15906250925)) (node (lf 4094124083) (lf 8255283293) (lf 4094124083) (lf 4094124083)))) (node (node (node (lf 13221601413) (lf 8523341879) (lf 141304358904033) (lf 13221601413)) (node (lf 99516339658901) (lf 62127843385361) (lf 126454307012636) (lf 99516339658901)) (node (lf 125906229469349) (lf 123709890928797) (lf 126459138850916) (lf 125906229469349)) (node (lf 7583703057) (lf 7584194661) (lf 7583703057) (lf 7583703057))) (node (node (lf 1188972293469110281) (lf 117111478853765) (lf 3195179) (lf 1188972293469110281)) (node (lf 118207768879239) (lf 753749) (lf 116560312827956) (lf 118207768879239)) (node (lf 1384489) (lf 1144037465621479630) (lf 1384489) (lf 1384489)) (node (lf 32988905898004) (lf 140203773452495) (lf 32988905898004) (lf 32988905898004))) (node (node (lf 147337511043085) (lf 598024) (lf 100065222246416) (lf 147337511043085)) (node (lf 7969822190145161576596) (lf 123709622509781) (lf 1736788) (lf 7969822190145161576596)) (node (lf 8560118009301034107016) (lf 827428) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 101717107974313) (lf 2040021) (lf 101717107974313) (lf 101717107974313))) (node (node (lf 7674638247921714299016) (lf 14027432133) (lf 117657945423896) (lf 7674638247921714299016)) (node (lf 8117414157133615890572) (lf 136904298930329) (lf 117661971955796) (lf 8117414157133615890572)) (node (lf 7449485359) (lf 136905372803303) (lf 7449485359) (lf 7449485359)) (node (lf 12685107355) (lf 8188035132) (lf 12685107355) (lf 12685107355)))) (node (node (node (lf 10134560903) (lf 140200551866551) (lf 141304291786976) (lf 10134560903)) (node (lf 99516339626117) (lf 132505178595529) (lf 100066832859176) (lf 99516339626117)) (node (lf 1368103) (lf 1826911) (lf 131956831289446) (lf 1368103)) (node (lf 132503030833297) (lf 132507057823917) (lf 132503030833297) (lf 132503030833297))) (node (node (lf 84122371432581) (lf 1026937276696404100) (lf 3227955) (lf 84122371432581)) (node (lf 819738705199775878) (lf 990910679573102740) (lf 131953475846196) (lf 819738705199775878)) (node (lf 26940786647049) (lf 6510329948) (lf 26940786647049) (lf 26940786647049)) (node (lf 34088551858198) (lf 62129722499121) (lf 34088551858198) (lf 34088551858198))) (node (node (lf 112710479093893) (lf 119310502125705) (lf 117657408552976) (lf 112710479093893)) (node (lf 1269787) (lf 123709622509769) (lf 1884262) (lf 1269787)) (node (lf 1532079) (lf 901223) (lf 1532079) (lf 1532079)) (node (lf 136901614297241) (lf 1745077) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 10403094675) (lf 13758931085) (lf 131951596797976) (lf 10403094675)) (node (lf 51681207468046) (lf 14832853147) (lf 131955623329876) (lf 51681207468046)) (node (lf 12819226791) (lf 136904835915945) (lf 12819226791) (lf 12819226791)) (node (lf 499771) (lf 69827176546366) (lf 499771) (lf 499771))))) (node (node (node (node (lf 1204357) (lf 499741) (lf 140203773386943) (lf 1204357)) (node (lf 46731190542357) (lf 14966972615) (lf 100066027552796) (lf 46731190542357)) (node (lf 88521156264080) (lf 53332555767837) (lf 136353804124246) (lf 88521156264080)) (node (lf 1450033) (lf 136905372803273) (lf 1450033) (lf 1450033))) (node (node (lf 13355901063) (lf 4161241136) (lf 3293467) (lf 13355901063)) (node (lf 3691192343) (lf 114912724066449) (lf 123156577386536) (lf 3691192343)) (node (lf 100616656707719) (lf 123710025195735) (lf 100616656707719) (lf 100616656707719)) (node (lf 3959873587) (lf 69826572574823) (lf 3959873587) (lf 3959873587))) (node (node (lf 110512261111941) (lf 118210990497927) (lf 3342703) (lf 110512261111941)) (node (lf 1677901832) (lf 119311441649815) (lf 117659958689846) (lf 1677901832)) (node (lf 101716705222823) (lf 9445746397716005191888) (lf 101716705222823) (lf 101716705222823)) (node (lf 101717107859607) (lf 8892402629997261095088) (lf 101717107859607) (lf 101717107859607))) (node (node (lf 113261375774854) (lf 8560262138234951729288) (lf 85772107743256) (lf 113261375774854)) (node (lf 119859250946194) (lf 136903762043033) (lf 117661166649416) (lf 119859250946194)) (node (lf 7315234853) (lf 130857454854342) (lf 7315234853) (lf 7315234853)) (node (lf 833265998702641304) (lf 1153058409375531192) (lf 833265998702641304) (lf 833265998702641304)))) (node (node (node (lf 10000343173) (lf 1564735) (lf 140203706269886) (lf 10000343173)) (node (lf 117108257235091) (lf 1712209) (lf 117658213859356) (lf 117108257235091)) (node (lf 99517413531813) (lf 123709890977949) (lf 131956428636256) (lf 99517413531813)) (node (lf 3288702993) (lf 9150666052579048063144) (lf 3288702993) (lf 3288702993))) (node (node (lf 40133852274697) (lf 117111747322053) (lf 3309863) (lf 40133852274697)) (node (lf 100615582834835) (lf 123709085524113) (lf 100067638165556) (lf 100615582834835)) (node (lf 819750800968704134) (lf 140202833862863) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 32988906012708) (lf 132507192058063) (lf 32988906012708) (lf 32988906012708))) (node (node (lf 110512261243017) (lf 1035945575865442438) (lf 83572547584016) (lf 110512261243017)) (node (lf 101715094462601) (lf 122060287959190) (lf 131953610063926) (lf 101715094462601)) (node (lf 8560081976655523119240) (lf 9445746397715736690848) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 104465954168982) (lf 1007667) (lf 104465954168982) (lf 104465954168982))) (node (node (lf 44533509398537) (lf 1794253) (lf 1245208) (lf 44533509398537)) (node (lf 8117288054694580748428) (lf 136903762026649) (lf 131954818023496) (lf 8117288054694580748428)) (node (lf 3288719399) (lf 132506789404901) (lf 3288719399) (lf 3288719399)) (node (lf 8254890043) (lf 7315628093) (lf 8254890043) (lf 8254890043)))) (node (node (node (lf 11074183301) (lf 516143) (lf 141303956250849) (lf 11074183301)) (node (lf 117108525703317) (lf 1513271052884049936) (lf 131951865233436) (lf 117108525703317)) (node (lf 99517413499013) (lf 123709890863261) (lf 131956697071716) (lf 99517413499013)) (node (lf 91882494582086001678942224) (lf 7315693613) (lf 91882494582086001678942224) (lf 91882494582086001678942224))) (node (node (lf 92919001325703) (lf 125907571875973) (lf 3244331) (lf 92919001325703)) (node (lf 118209782161559) (lf 6174711828) (lf 117659824472116) (lf 118209782161559)) (node (lf 26940786663461) (lf 1144036915530088654) (lf 26940786663461) (lf 26940786663461)) (node (lf 846777897163456660) (lf 1080995317645164718) (lf 846777897163456660) (lf 846777897163456660))) (node (node (lf 86321394720901) (lf 5369307144) (lf 1179664) (lf 86321394720901)) (node (lf 7969822186296669536392) (lf 119311441764553) (lf 1753174) (lf 7969822186296669536392)) (node (lf 163831125229612) (lf 7248584740) (lf 163831125229612) (lf 163831125229612)) (node (lf 101717107974297) (lf 2039989) (lf 101717107974297) (lf 101717107974297))) (node (node (lf 7674638256168252850312) (lf 15906513101) (lf 123155503644696) (lf 7674638256168252850312)) (node (lf 6375858203) (lf 136903761928345) (lf 123159530176596) (lf 6375858203)) (node (lf 7449468967) (lf 132506789404873) (lf 7449468967) (lf 7449468967)) (node (lf 12819325083) (lf 7248511036) (lf 12819325083) (lf 12819325083)))) (node (node (node (lf 11208302727) (lf 140200551833775) (lf 141303889133792) (lf 11208302727)) (node (lf 117108525670533) (lf 132506252353743) (lf 1376296) (lf 117108525670533)) (node (lf 56628540153895) (lf 69825498701911) (lf 139653412798566) (lf 56628540153895)) (node (lf 132503030800529) (lf 132507057627309) (lf 132503030800529) (lf 132503030800529))) (node (node (lf 92918464454789) (lf 1026937276964839556) (lf 3350935) (lf 92918464454789)) (node (lf 963853893275631750) (lf 770135) (lf 139650057355316) (lf 963853893275631750)) (node (lf 26391030841380) (lf 6510329936) (lf 26391030841380) (lf 26391030841380)) (node (lf 30239925518358) (lf 62129655382064) (lf 30239925518358) (lf 30239925518358))) (node (node (lf 112711552966797) (lf 119310502109321) (lf 123154966773776) (lf 112711552966797)) (node (lf 155035032059931) (lf 136904298930391) (lf 1966192) (lf 155035032059931)) (node (lf 12483674284) (lf 843814) (lf 12483674284) (lf 12483674284)) (node (lf 101716973658265) (lf 2039929) (lf 101716973658265) (lf 101716973658265))) (node (node (lf 10403111059) (lf 8707854109071898083468) (lf 136349643374616) (lf 10403111059)) (node (lf 88521223381137) (lf 14967070875) (lf 139652204838996) (lf 88521223381137)) (node (lf 16040452263) (lf 128108608430249) (lf 16040452263) (lf 16040452263)) (node (lf 4094074925) (lf 69827176415294) (lf 4094074925) (lf 4094074925))))) (node (node (node (node (lf 1204359) (lf 4094074909) (lf 140754603065566) (lf 1204359)) (node (lf 46732801155093) (lf 16040714439) (lf 1277980) (lf 46732801155093)) (node (lf 1351717) (lf 6510321693) (lf 139652339056726) (lf 1351717)) (node (lf 3288719401) (lf 136905372803241) (lf 3288719401) (lf 3288719401))) (node (node (lf 13356032135) (lf 507964) (lf 3178789) (lf 13356032135)) (node (lf 5838675991) (lf 132506252353741) (lf 125355600674856) (lf 5838675991)) (node (lf 127005875314855) (lf 140202833862875) (lf 127005875314855) (lf 127005875314855)) (node (lf 1378133375436881971) (lf 62129856897071) (lf 1378133375436881971) (lf 1378133375436881971))) (node (node (lf 92919001391241) (lf 127008023109831) (lf 3252619) (lf 92919001391241)) (node (lf 1677885448) (lf 122609976533143) (lf 123157516910646) (lf 1677885448)) (node (lf 101716168335497) (lf 8302034753247350751392) (lf 101716168335497) (lf 101716168335497)) (node (lf 105015642742935) (lf 9445818464107209818288) (lf 105015642742935) (lf 105015642742935))) (node (node (lf 26939175854089) (lf 8560262142083443769480) (lf 92369177608216) (lf 26939175854089)) (node (lf 51131384569877) (lf 123709622493385) (lf 123158724870216) (lf 51131384569877)) (node (lf 7315365933) (lf 130857454854310) (lf 7315365933) (lf 7315365933)) (node (lf 1116994424628740248) (lf 1040507) (lf 1116994424628740248) (lf 1116994424628740248)))) (node (node (node (lf 13221568645) (lf 516155) (lf 141304358969585) (lf 13221568645)) (node (lf 117108525670547) (lf 62128917192777) (lf 123155772080156) (lf 117108525670547)) (node (lf 95119098552453) (lf 121510733455517) (lf 136354475212896) (lf 95119098552453)) (node (lf 3288670225) (lf 9150634525732254580904) (lf 3288670225) (lf 3288670225))) (node (node (lf 40134926016521) (lf 112713432342661) (lf 3326247) (lf 40134926016521)) (node (lf 118207768879251) (lf 132505178546321) (lf 1474612) (lf 118207768879251)) (node (lf 1035923583082487942) (lf 140202699612375) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 32988906012692) (lf 140203907735759) (lf 32988906012692) (lf 32988906012692))) (node (node (lf 6198790635083801870468) (lf 1646665) (lf 85771570872336) (lf 6198790635083801870468)) (node (lf 6789122479188201341064) (lf 118761685827734) (lf 139650191573046) (lf 6789122479188201341064)) (node (lf 8560118005452542083208) (lf 9445746396616225063072) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 101167352037526) (lf 999474) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 97317584773257) (lf 1794255) (lf 109961363914776) (lf 97317584773257)) (node (lf 8117414157133615939732) (lf 136904298930377) (lf 136352864600136) (lf 8117414157133615939732)) (node (lf 4228259887) (lf 128108608659657) (lf 4228259887) (lf 4228259887)) (node (lf 4228341811) (lf 8188166236) (lf 4228341811) (lf 4228341811)))) (node (node (node (lf 13221666949) (lf 1040447) (lf 141304291852528) (lf 13221666949)) (node (lf 117108257235077) (lf 1513271053890756624) (lf 139648446742556) (lf 117108257235077)) (node (lf 810742502202318980) (lf 121510330736797) (lf 136354743648356) (lf 810742502202318980)) (node (lf 132503030849705) (lf 1639371844329701420) (lf 132503030849705) (lf 132503030849705))) (node (node (lf 110511187370119) (lf 117111747289221) (lf 3309867) (lf 110511187370119)) (node (lf 118209782145171) (lf 696340) (lf 123157382692916) (lf 118209782145171)) (node (lf 22542605918217) (lf 1843297) (lf 22542605918217) (lf 22542605918217)) (node (lf 1499191) (lf 1144046262788145326) (lf 1499191) (lf 1499191))) (node (node (lf 95117487743109) (lf 110514274869385) (lf 109960827043856) (lf 95117487743109)) (node (lf 7969822190145161576584) (lf 136903762043093) (lf 1835104) (lf 7969822190145161576584)) (node (lf 1433773) (lf 1062977070777794724) (lf 1433773) (lf 1433773)) (node (lf 101717107875993) (lf 1876181) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 7674638256168252833928) (lf 14027432077) (lf 125354526933016) (lf 7674638256168252833928)) (node (lf 6375858199) (lf 9150562459341049888920) (lf 125358553464916) (lf 6375858199)) (node (lf 11879702695) (lf 132506789404841) (lf 11879702695) (lf 11879702695)) (node (lf 1548349) (lf 2089087) (lf 1548349) (lf 1548349)))) (node (node (node (lf 13355786375) (lf 105015844192430) (lf 3293449) (lf 13355786375)) (node (lf 117110136348821) (lf 123709085573265) (lf 109962437656616) (lf 117110136348821)) (node (lf 1324087980348211239) (lf 6510338135) (lf 136355548954736) (lf 1324087980348211239)) (node (lf 797232803100295312) (lf 131957302001836) (lf 797232803100295312) (lf 797232803100295312))) (node (node (lf 110510650499205) (lf 118211393167559) (lf 3293521) (lf 110510650499205)) (node (lf 963870386017198214) (lf 712726) (lf 1490998) (lf 963870386017198214)) (node (lf 22542538801160) (lf 6510313552) (lf 22542538801160) (lf 22542538801160)) (node (lf 34088551759894) (lf 141303419314353) (lf 34088551759894) (lf 34088551759894))) (node (node (lf 918828892453707908) (lf 128106595131529) (lf 125353990062096) (lf 918828892453707908)) (node (lf 120407060603027) (lf 123709622509721) (lf 2031736) (lf 120407060603027)) (node (lf 3288703013) (lf 131407277777095) (lf 3288703013) (lf 3288703013)) (node (lf 136901614280873) (lf 17249018073) (lf 136901614280873) (lf 136901614280873))) (node (node (lf 84672462880915) (lf 14027448519) (lf 139648178307096) (lf 84672462880915)) (node (lf 123705863938201) (lf 122060556427418) (lf 123159664394326) (lf 123705863938201)) (node (lf 12819226767) (lf 132506789388489) (lf 12819226767) (lf 12819226767)) (node (lf 4094074909) (lf 572024230268092478) (lf 4094074909) (lf 4094074909))))) (node (node (node (node (lf 9798992004) (lf 103916399665309) (lf 140754603065534) (lf 9798992004)) (node (lf 46732801187861) (lf 16040845519) (lf 109961632350236) (lf 46732801187861)) (node (lf 55528894308389) (lf 6241820701) (lf 125359358771296) (lf 55528894308389)) (node (lf 3288719377) (lf 132506789159081) (lf 3288719377) (lf 3288719377))) (node (node (lf 1122313) (lf 507952) (lf 3309861) (lf 1122313)) (node (lf 47832447000599) (lf 123709085556881) (lf 131952670539816) (lf 47832447000599)) (node (lf 127005875364007) (lf 123710025162959) (lf 127005875364007) (lf 127005875364007)) (node (lf 1482805) (lf 1648386740367253550) (lf 1482805) (lf 1482805))) (node (node (lf 110511187435657) (lf 963883583378350214) (lf 3187075) (lf 110511187435657)) (node (lf 101715631349911) (lf 122060287959238) (lf 125356540198966) (lf 101715631349911)) (node (lf 6789194545579406164104) (lf 9445746397716005191840) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 855785096552431766) (lf 9445818464106941382832) (lf 855785096552431766) (lf 855785096552431766))) (node (node (lf 44533509398543) (lf 8560262142083443753096) (lf 98966247473176) (lf 44533509398543)) (node (lf 414364153013288972) (lf 123709622493337) (lf 125357748158536) (lf 414364153013288972)) (node (lf 11879686309) (lf 1071984270166769830) (lf 11879686309) (lf 11879686309)) (node (lf 1531963) (lf 1007675) (lf 1531963) (lf 1531963)))) (node (node (node (lf 10000375941) (lf 516151) (lf 141304358969569) (lf 10000375941)) (node (lf 86321931657349) (lf 53331750363153) (lf 125354795368476) (lf 86321931657349)) (node (lf 125905692598437) (lf 123709890928845) (lf 139653010145376) (lf 125905692598437)) (node (lf 7583703081) (lf 1941613) (lf 7583703081) (lf 7583703081))) (node (node (lf 40134926082057) (lf 125908377215173) (lf 3162411) (lf 40134926082057)) (node (lf 100615582834823) (lf 132506252353681) (lf 109963242962996) (lf 100615582834823)) (node (lf 1035927981531652230) (lf 140202699579599) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 270245118056103956) (lf 140203907735727) (lf 270245118056103956) (lf 270245118056103956))) (node (node (lf 7379454313395251101828) (lf 655433) (lf 92368640737296) (lf 7379454313395251101828)) (node (lf 7969714099905612644488) (lf 122060220711062) (lf 1638472) (lf 7969714099905612644488)) (node (lf 8560118009301034123400) (lf 884837) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 104465886920854) (lf 2040037) (lf 104465886920854) (lf 104465886920854))) (node (node (lf 6493974569610265067656) (lf 14631420108) (lf 116558433779736) (lf 6493974569610265067656)) (node (lf 8117414155484147122316) (lf 123709622395033) (lf 139651399532616) (lf 8117414155484147122316)) (node (lf 3288719375) (lf 128108608659625) (lf 3288719375) (lf 3288719375)) (node (lf 12819341499) (lf 8188166204) (lf 12819341499) (lf 12819341499)))) (node (node (node (lf 13221798021) (lf 8523341879) (lf 141304291852512) (lf 13221798021)) (node (lf 117110136316053) (lf 123709085573321) (lf 98967321215016) (lf 117110136316053)) (node (lf 1026919682631049348) (lf 995415378645057692) (lf 139653278580836) (lf 1026919682631049348)) (node (lf 132503030833321) (lf 132507057823949) (lf 132503030833321) (lf 132503030833321))) (node (node (lf 110512261111943) (lf 125908377182341) (lf 3178801) (lf 110512261111943)) (node (lf 118209782145159) (lf 6174711828) (lf 125356405981236) (lf 118209782145159)) (node (lf 26940786663433) (lf 53332690051153) (lf 26940786663433) (lf 26940786663433)) (node (lf 34088551858214) (lf 1974385) (lf 34088551858214) (lf 34088551858214))) (node (node (lf 112710479126669) (lf 119311039013063) (lf 116557896908816) (lf 112710479126669)) (node (lf 7969822190145161560200) (lf 119311441764505) (lf 1867876) (lf 7969822190145161560200)) (node (lf 1532077) (lf 1892455) (lf 1532077) (lf 1532077)) (node (lf 136901614297257) (lf 1876149) (lf 136901614297257) (lf 136901614297257))) (node (node (lf 10134659219) (lf 14832738501) (lf 126454038577176) (lf 10134659219)) (node (lf 34086605471758) (lf 14967087323) (lf 126458065109076) (lf 34086605471758)) (node (lf 16040468655) (lf 136904835915977) (lf 16040468655) (lf 16040468655)) (node (lf 4094124061) (lf 69827176546398) (lf 4094124061) (lf 4094124061)))) (node (node (node (lf 10134610055) (lf 139650796044462) (lf 3178765) (lf 10134610055)) (node (lf 7822230220957683957892) (lf 123709085556937) (lf 116559507521576) (lf 7822230220957683957892)) (node (lf 100617059377319) (lf 8523620447) (lf 139654083887216) (lf 100617059377319)) (node (lf 3691421747) (lf 130307430383788) (lf 3691421747) (lf 3691421747))) (node (node (lf 92919001325701) (lf 127007486189767) (lf 3318163) (lf 92919001325701)) (node (lf 1253401) (lf 6308945942) (lf 109963377180726) (lf 1253401)) (node (lf 26391030841352) (lf 141302345490641) (lf 26391030841352) (lf 26391030841352)) (node (lf 105015777091751) (lf 9445818464107210014928) (lf 105015777091751) (lf 105015777091751))) (node (node (lf 1171471) (lf 8560262142083443769540) (lf 131951059927056) (lf 1171471)) (node (lf 102265051635858) (lf 136903762043081) (lf 2080894) (lf 102265051635858)) (node (lf 4094042157) (lf 128108608413863) (lf 4094042157) (lf 4094042157)) (node (lf 136901614280857) (lf 17249018041) (lf 136901614280857) (lf 136901614280857))) (node (node (lf 1220629) (lf 14966989007) (lf 92369446043676) (lf 1220629)) (node (lf 123705863938193) (lf 1810525) (lf 125358687682646) (lf 123705863938193)) (node (lf 16040583343) (lf 132506789388457) (lf 16040583343) (lf 16040583343)) (node (lf 499765) (lf 141304358887615) (lf 499765) (lf 499765))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x302290c20f0449 0x8240d94523810a 0xfea04cc0990226 0x149610b811387ca) (w 0xafa1a9c39106a5 0x2140d64527863a 0xcbc1634529833e 0x14b618f85248a57)) (q (w 0xfe2297c0a70181 0x7c407145318746 0x30a071c0eb01e2 0xf2c0dc40f18056) (w 0xc9413741f187f6 0x67c0dc45338656 0xfc229bc0a90a6b 0x2a415e453987ca))) (q (q (w 0x14f604081ac8a77 0x4ba29fc0a50a4d 0x13922a0c179037e 0x13b22a1c2f305e2) (w 0x14362a1850d05de 0x11ec23682ed08e5 0xe241f1450d8a1a 0x151609283688a87)) (q (w 0xfea2a3c2410599 0x7742a145498422 0x15361c183e28a97 0x12ba2a7c22b0571) (w 0x1a276c4ed07a6 0x90c16645518486 0x125c0ea84aa8aa7 0x76c0e984988aab)))) (q (q (q (w 0x9c413245558aaa 0x23415c455784c6 0x56a2acc22b062a 0x10d40a9455b8432) (w 0x157609281cc886b 0xa0c17b827704dd 0xbf22afc34b069a 0x2b4003456181ba)) (q (w 0x2ac00345638162 0x159e2668565815e 0xfca2b4c1070361 0x1034282456b8722) (w 0x63c113456d8a02 0x67c0ff81aa8adf 0xe442b64571820e 0x15b61f883f307ca))) (q (q (w 0x77e23781df0961 0x15ce23e840d08f1 0x6da2bac20f0445 0x22400345778422) (w 0x14e22bdc08f0af3 0x41c0d5457d83fe 0x16060c882288aff 0x10ba2c1c08f01ad)) (q (w 0x1440a9841f088e 0x107e09881e280a3 0x15222c2c2030451 0x152618d85770796) (w 0x112a2bbc215044d 0x67c0d54587805a 0xf941c885728b13 0xaea2b9c3f107e6))))) (q (q (q (q (w 0x844113458b8636 0x6de0cf81b68b1b 0x15ca2c7c10706a1 0xf3c233847503fe) (w 0xf44237830107a6 0x4ee083813a8ae7 0x6da2c8c10706a5 0xa3419d45938422)) (q (w 0x165e0ff83f08b2b 0x119c2ccc3010af9 0xf44237847d07a6 0x167618c83388b37) (w 0x167e1b08301080a 0x166c2b983d108de 0x166e18083388ae7 0x7fc29445a18632))) (q (q (w 0x67c0ff81ac8b47 0x169e146833c8b4b 0xefa2d4c1bf080d 0x148a2d5c3c702d2) (w 0x7fc2b445ad814a 0xf442784569810a 0xf8c16084048b5f 0x28c0cf81ba8583)) (q (w 0x7741e884c10962 0x101c0bc81bf0256 0x9408c85af0582 0x6ee1b0835f0a7e) (w 0x6fe1df85ab073d 0x50e0ba81430255 0x6ee2b9859f0375 0xafa1dfc1ff0451)))) (q (q (q (w 0x63c1df453f814e 0xf040c182288b3f 0x16c61c783ee8b5f 0x7fc2cf84f90b5e) (w 0x4942c984c08b5f 0xd7c08c85af093e 0xf4c25883e506c2 0x6ec1e884fb07a2)) (q (w 0xe441e084b88b5f 0x60c2c645b3871e 0x16361f283ed0b66 0x12ea2d9c0830901) (w 0xd7c1e984ab0b1a 0x1636092830106c2 0x16362c683cf096d 0x13322dac3010b2d))) (q (q (w 0xf4c2c685990b46 0xf3c28b458d824a 0x7fc0d881070b33 0x2140dd858d0952) (w 0x13fa2dbc5af0ae6 0x16ee08385b9879e 0x16dc1f285b50b5d 0xf1c139839e8b6b)) (q (w 0xc7c19c439f8782 0x16f601782508b6f 0x16bc2c683d3092e 0x16362da85730376) (w 0x12ec120858b0965 0x13b61ed83d309da 0x13b22d7c0290185 0x6ee0dd85b50b1a)))))) (q (q (q (q (q (w 0xb2a276c0a10379 0x60c113458d8632 0x16fe18082b08b6b 0x6b22e0c20b07f1) (w 0x7fc04285c38796 0x171618085978b2e 0x54a2e3c28d049d 0x81c0ad44338866)) (q (w 0x169c25c42078412 0x55c10e4209881a 0x4ee0c7813a8b93 0x1c22d9c0850b65) (w 0x28c0de45cb80c6 0x173e18183388b9b 0x16e2053c0a70579 0x41c09e456d8ada))) (q (q (w 0x16e60ff83ee827b 0x127a2e8c18f0451 0x29c26081250b3e 0x15cc2df83d30962) (w 0x17561ef81ca8ba7 0x103427d81130416 0xc6c15f80a109f2 0x174c27c840d09f6)) (q (w 0x6ec2b980a70982 0x4f427a431b8b7e 0x7fc2d8413d879e 0x464017813c8b63) (w 0x13841e984b10ae6 0x16fc18d84f10482 0x10342c984fa827b 0x174e18c833a8ae7)))) (q (q (q (w 0x174c205820b036d 0x13e4146859309f6 0x127c09284c10ae6 0x13c412084e1027a) (w 0x46425881bb0636 0xf441e985bf06c2 0x6ee1e583f0827b 0x8dc15c431b835a)) (q (w 0x260048006846f 0x132a2b9c18d0aed 0x131a2ebc13b0b26 0x130a2ebc5d70b26) (w 0x164e08c858b0b26 0x13342ecc20f036d 0x177604381ac8bb7 0x4642a445df840a))) (q (q (w 0xf4429684fa8a93 0xc042db452d8b7e 0x14b426084cd0bc3 0xb2c282452d87a2) (w 0xf7419c8319063a 0x178e1e884fb0602 0x28405985270a09 0x8541fd45e38bc6)) (q (w 0xc0415f84f087f7 0xc7c05080b30b6e 0x1f400480ee8bcb 0x34c10f81f303de) (w 0xc0418284890af6 0xf442ea833905fe 0x179418f83dd07be 0xfb2004c5e307a2))))) (q (q (q (q (w 0x49c00440ef8722 0x2609e80250a5a 0x15b2093c31d0575 0x7be180812703fe) (w 0xbcc0f0804b01ad 0xc7e05082bc843f 0x11421eec18d0451 0x4642ec43ed8322)) (q (w 0x4942e8849e8a5b 0x7fc1e884c109f2 0x7bc004840d0a5a 0x82c27682ca83df) (w 0xb8c08c84ed8816 0x178e05982ca8adb 0xa342e9856d0982 0xb8c20684f909c2))) (q (q (w 0x2cc2d384be8adb 0x174e18082e30596 0x132a2f2c2e30bc5 0x4642f284ed0ba6) (w 0x1034180859d05c6 0x7bc12083d10ada 0x2609e83610012 0xc041e98209095d)) (q (w 0xf4c2f084ba83df 0xf4425841ef83de 0x2412083d303de 0x7bc09384b283df) (w 0xd4c27f40098012 0xf4c00441ef8a02 0x162c2c984b28013 0x8242ed84ba8413)))) (q (q (q (w 0x91c14184050232 0xf4c1f182e305e6 0xd7c012812b03c2 0x826004813d06c2) (w 0x12cc0f785bb0941 0x12a20f7c2e30b16 0x12ec28b851f0b22 0x9f420281bf03de)) (q (w 0xbcc12382690506 0xf8c1e783d305c6 0xd7c012812503b2 0x7be004813d06c2) (w 0x12be1e885490981 0xe7c27a813b09f1 0xb8c1f181df079e 0x2fc08c84af09e2))) (q (q (w 0xf4424f84fb07a2 0x12e407784b683bf 0x12be1f283010bae 0xe7c257857d092d) (w 0xc0408c83d3079e 0x4840bc840703be 0x7bc104815502ea 0xd7c1b0813d0012)) (q (w 0x145c09d851e827b 0xf4c1e784bb073e 0x484203813d0952 0x8240aa817502f2) (w 0xd7c08c800903de 0x15c428b400986c2 0xf3c25d84cd0952 0xf8c1e981d903c2))))))) (q (q (q (q (q (q (w 0x91a09ec50f05e2 0xb0417984050506 0x78409541df87c6 0x101c0bc81df03b2) (w 0x101a09ec025027a 0x77e012812b02f2 0x140422c8191077d 0x14bc25941ef8576)) (q (w 0x1fc0f784670956 0x9e4003807100fa 0x14cc14f8267045a 0xf3c0ab81f3073e) (w 0xbb405e821d00c6 0xa0c1238319080e 0xf4c0908145080a 0xd841af814303be))) (q (q (w 0x14fc27e40bd804a 0xc6405e8473098a 0x2f61b08009080a 0x101419485cd0989) (w 0x486203820b0232 0x48423983290809 0x16a40048361017a 0x63c28540bd86c2)) (q (w 0x56c0ff85ab0442 0x82c09282190946 0x14fc262412182f2 0x143427e84b50242) (w 0x91c126825705da 0x101c20283190506 0x2f41f182c107a6 0xd841af802507b6)))) (q (q (q (w 0x168c27d40bd8012 0xf4c25d412187a2 0x1334090c1210287 0x2409e80bd08fa) (w 0x13ea0a2c35f06c2 0xf440efc5170ad2 0x12a41e984bb079e 0x2f423e8145024a)) (q (w 0x241b0835f027a 0x12a409d8598817b 0x143c209851f0232 0x13ea09ec0bd0012) (w 0x14a427d414587a2 0x4f409284cd07a2 0xaf4282413d83fe 0x34401f80a10ac6))) (q (q (w 0x21c24a80fd01ae 0x13340cf81ad00fe 0x13ec09d84a9024a 0xf3c1e883df0a2e) (w 0x7fc09e847d05e2 0x143c209851f0232 0xd1209ec0bd0012 0x4f40a141ef84fa)) (q (w 0x4ec1e78506827b 0x142c08c83d3096a 0x4f42078009081a 0xf44279413b817a) (w 0x49429684c48287 0xf4c25a813b0946 0x2405e813d081e 0x4ee19083fa817b))))) (q (q (q (q (w 0x81409ec30707e1 0x86618382b28413 0x9cc1e04257810e 0x20c24142b3878e) (w 0xd7e04182188583 0xd8600180010175 0xb1a1cfc327058d 0x2d416643c18646)) (q (w 0x116605a800687f7 0x125e017802908a9 0x732257c3e50279 0xd0a259c023004a) (w 0x5e409644b5862e 0x12e600d80d4896f 0x7340e584b3096d 0x149225bc0b3059a))) (q (q (w 0xc2c1a343218642 0xe0c27c44bb8646 0x1042c144ed89c2 0x14b61c883ee8a53) (w 0x14fe08c80a10399 0x152606a800b01a1 0x158e209837107c5 0xda22b4c2d10595)) (q (w 0xb4129456d803a 0x162e09481cc84a7 0x7241d783a90259 0x86c2ad4591880e) (w 0x72c0bc81cc8ab7 0x167619482ca8b27 0x16a60c7818d08bd 0xeea2ddc203095d)))) (q (q (q (w 0x156c0e543bb8522 0x4ee1f2813a8ba7 0xf722a6c2ed0a99 0x82c20445d78406) (w 0x17861e581b90bb7 0x154a2a6c4130a99 0xc1419c455385be 0x10be21781528bcb)) (q (w 0x6920a9c43102a5 0x111c21741a58872 0x54e2248152885f 0x692214c4450851) (w 0x10fc20e41a5888a 0x108e21f8422883b 0x10b2218c43f0879 0x83c29b442d8876))) (q (q (w 0x10ee0fe82288873 0x2a610780a90371 0x10f60a68167022d 0x6b221fc2170a6d) (w 0x8541124445833e 0x22c04a8006888f 0x6441c883ba8893 0x14de0fe84468777)) (q (w 0x13322f3c17f0439 0x89a2f4c215041e 0x80c24045eb8322 0x80c290448183fe) (w 0x17be01481408bdb 0x17c629683cb0afd 0x9ba2f9c07f0569 0x9e402e45f5865a)))))) (q (q (q (q (q (w 0x17de08d835a80bb 0xb3418c80a103e1 0x8f429541f1858e 0x17ee1d183588bf3) (w 0x6e22fec02f0185 0xe441a745ff8146 0x14b2301c4d70c03 0x181e27a860587ca)) (q (w 0xfc2304c1a30799 0x2dc22c43e787ce 0x5b40b883f88c17 0xfe6217843682e3) (w 0x101221bc241058d 0x694219460d8752 0x6f20f6c1ed0c1f 0xfca0dec16d02d6))) (q (q (w 0x184e1c9861182be 0xa4a1f3c1f907cd 0xcf421a84310b7a 0x184c0c2829387ce) (w 0x13421f3c603031a 0xfa41e6461387b2 0x184e180861287d3 0x89230ac017000d)) (q (w 0xf9a0fcc1f9041a 0x58430843e78c26 0xf9e1f384d68c23 0x102420583a90835) (w 0x186616985468c2f 0xa4c30dc213044d 0x180c014834f0726 0x89a149c61307ce)))) (q (q (q (w 0xa4c19c80c301ea 0x1012149c61307ce 0xa4c26b43e7875a 0x173610785cc8527) (w 0x184e12180b70599 0x18230ec55b0811 0xb4c21b461f8842 0xdcc12082648c43)) (q (w 0x189610183f08c47 0x99a313c23d04dd 0x98a314c2a3045a 0x4aa315c5570476) (w 0x4ae1b4836302f6 0x97a314c03d0c51 0x97a316c265001a 0x5fc1d9462f8476))) (q (q (w 0xb22318c409080a 0xfda319c243016e 0xeb40df43f787ca 0x61e0c3861a8c6b) (w 0x6e230dc2b109a1 0x52a31bc0a3041e 0xfe40c94639820a 0xfe612784ce8327)) (q (w 0xd9231dc32d058d 0x2f61fa8363017a 0xd761ae82850491 0x8c14182c5048d) (w 0x10bc22083948c7b 0x1106147833a872b 0xd2a31fc2110449 0xe8c1fb4641852e))))) (q (q (q (q (w 0xc9c00e824887ef 0x15b2321c2cb059a 0x6c069456d8036 0x7fc2b5401b839a) (w 0x191605982cc8ad7 0x922323c40d07c5 0x192616682cb0506 0x127a325c08f000d)) (q (w 0xaa41e4464d87a2 0x19461f282088c9f 0x184610086110451 0x194e16c82a90695) (w 0x3fc061802b08a5 0xac10081928cab 0x89c0618225026e 0x10d421180da8caf))) (q (q (w 0x89c032818b01ee 0x121407f80c308a6 0x62e04282b481b7 0xb2c050820f0a69) (w 0x10d61f283cc8847 0x160a29ac5ed0909 0xc0c15b4583807e 0x196604080c0856f)) (q (w 0x134a32dc2b509a1 0x67c1e6465d814e 0x16ec242465f87ca 0xc1c158466181fa) (w 0xd0a332c4850cc7 0x1972333c2a905b2 0x8c415c466985a2 0xaac1fc466b8136)))) (q (q (q (w 0xabc1a4466d8516 0x28416e82ca8cdf 0x83c05481b909a6 0x10140f985e68153) (w 0xf9426f82fb0812 0x179e25e819f079a 0x62c054c0a908d5 0x136c30183d509a2)) (q (w 0xf9426f85e70822 0x12f417d819f079a 0x2a631b80a88bcf 0xb2c32b82d9099d) (w 0x28c11384d302d6 0x11ac05c80a70b9a 0x12f405481a3041e 0x68e29d84d282d7))) (q (q (w 0xaa41fc45cd85ba 0x17341a286578516 0x121406e816b01fa 0x134417c82fb0cc6) (w 0x135c30084db07b2 0x12f42f384ad07ae 0x54c032861e81bb 0x6f406180f70402)) (q (w 0x83c113822503f2 0x11ac032c0d90146 0xf6421184ac81ef 0x1420b5c2fb05ae) (w 0x5ac0d1405180d2 0x16fc268806508d6 0x1a625e80dd09aa 0x39c30880510451)))))))) (q (q (q (q (q (q (q (w 0x1461828203067a 0x121206ec1ff0449 0x1cc0a980e903ee 0x184022842100e2) (w 0xcec145806708a6 0x17c112815f0306 0x89c06c80f902de 0x7ac3044045841e)) (q (w 0x184210815300bf 0x5bc022849b031a 0x89411380f902be 0x12b2022c20f01b2) (w 0x19e0ff806187b2 0x1342039c20f044a 0x135403980d98b7e 0xca426f4073897a))) (q (q (w 0x67c1e680a907ca 0x137a054c3d9095a 0x39e18c83290226 0x38a074c32703dd) (w 0x384137805980b2 0x9c12840e3800e 0x38c03d80cf01f3 0x133c16e81f101d2)) (q (w 0x1ec07480e28227 0x3a6194859d058e 0xb74074811309bd 0x3f429a40e9841e) (w 0x382074c0e90227 0x17ac26d415381fa 0x13442f980e882bf 0xa5c1a240e98152)))) (q (q (q (w 0x23c071416b864e 0xb740b5800701c2 0x126c2b9845281c7 0x33c26f804b008e) (w 0x38c03c807b0b3a 0x137a03cc0e905ba 0x54c03d859d0cc2 0xb7405484d100f2)) (q (w 0x12f403480730346 0x1e614d826e80d3 0x14d2054c2ff0561 0x2a605484d10622) (w 0x1a625e807300d2 0x136203cc2a500f1 0x18b431740e386b6 0x12f403480f681d3))) (q (q (w 0xb441af84d080d3 0x5be0cf863682d7 0xa0c16641bd895a 0x21429741eb8596) (w 0x7c60cf85fe83df 0x3720fbc5bf09a9 0x46c2ec42f9841e 0xf361d083588237)) (q (w 0x134a0f9c1f30811 0x137a210c3290872 0xc6421084238a4a 0x14d61e984ac8a5f) (w 0x180a2b9c1ff0a59 0xb6c32e45d9879e 0x17fe12084d28bcf 0x7c22b7c56f0935))))) (q (q (q (q (w 0x8c16541f1842e 0x8442984609858e 0x184607e83468a63 0x6e230fc58f0935) (w 0x14c20dcc19f0422 0x66c1e3453187ca 0xa341d0845309b6 0x93c1ac828b051e)) (q (w 0x6f61ec81bc8c5f 0x112330c5f3019d 0x2c416b82cb0632 0x68c25e806901b2) (w 0x6f42684045897a 0x12f4022846b0b7e 0x6f619084de808b 0x1822070c2fb01c1))) (q (q (w 0x3dc17d81a305ba 0x24604884ac81ef 0x33c164852f01c2 0xd400280b10486) (w 0x11ac0a981a305de 0x135407b800500ca 0x38625e8069008a 0x2c40d1c2bd09a5)) (q (w 0x120422243218142 0x134404b8093095a 0x3e4067866100fe 0x11ac00281530642) (w 0x38426785cd00ca 0x1a407b806508d6 0x11602284d5097a 0x186a032c29f0689)))) (q (q (q (w 0x1972034c2ff0622 0x1952070c4bd05b2 0x7d429040f78146 0x12f402280f701da) (w 0x196a07bc0e1099e 0x12b407b807f013a 0x12f433484d10316 0x5ac17a409d80d2)) (q (w 0xf6c04e84850cd2 0x27607084bd017e 0x12f404e85cd08d5 0xc642088422813b) (w 0xae2070c345069a 0x17c06d40f7845e 0x28c2908187041e 0x20c24280ff08a6))) (q (q (w 0x38202fc4bd056a 0xa2c23584530202 0x9441fc802f005a 0x5d41b2402f899e) (w 0xea42d583c7033a 0x6342bb84df0822 0x20e24d810108a6 0x126c2fb84d901c2)) (q (w 0x36e19483428147 0x65421781e702b5 0x4241e18425032e 0xe3c0b183a102e6) (w 0xd441a7835906b6 0x13642fb849b070e 0x69c29d84d30c46 0x17c26841538552)))))) (q (q (q (q (q (w 0x17e025846b07b2 0x135c0a982a901c2 0x56e25e809d07ae 0x29c050854709a5) (w 0x28c26c846b0186 0x9740ad849b0bee 0xf5c26b8153004e 0x28e25e809d0552)) (q (w 0x97c23580a70bfd 0x17dc26c83730106 0x99a041c2a90936 0x28c041838700be) (w 0x27425e82a901c2 0xac089846a80bf 0xcd42138431052a 0x20c01781088107))) (q (q (w 0x9440b1828b01c2 0x133c1a8834f07f2 0x12f41eb84d700be 0xbe1db81a7013a) (w 0xbe01780a90979 0x17e229820f0bd5 0x135c017860109b5 0x17cc268402f87ae)) (q (w 0x3f432b80e08107 0xad417f8087090a 0x12b40c5846b0c36 0x12f404e802f09a2) (w 0x114c0c885748147 0xc8c193826e814f 0xc6415d84d30153 0x29e053866d068a)))) (q (q (q (w 0x64426f82110445 0x15c1a284530842 0x3b40fa80a704ea 0x21c24280fd01d6) (w 0x11ac30d82b505fe 0x134425680450316 0x12f404e802f0106 0x29a02bc0a309b6)) (q (w 0x3b407581f504f2 0xc4402280930572 0x24e25e809d00ae 0x24c051c63708d5) (w 0xbc25684bd033e 0x24c07f805e8127 0x3f4051405f897a 0xc8c15d84d28127))) (q (q (w 0x1e402282fd0632 0x67c049831101c2 0x12f404e802f095a 0x15e02b805f09b6) (w 0x126a02fc32505f9 0x7f42904079870e 0x12b402b8093890a 0x1212017c4bd005e)) (q (w 0x27618980578bbe 0x28e207865f09bd 0x276187809d09a1 0x28c04e852f0685) (w 0x12f401784dd033e 0x27601784dd0a6a 0x29e01785d909b9 0x126a02bc30b00ad))))) (q (q (q (q (w 0x3ae0ee80e18bee 0xd0c18c821707f9 0x9bc26f83e500ae 0x67c1d083ab0752) (w 0xf3c25684d1037e 0x3b61b883d307a2 0xc94084c43f09bd 0x9bc19581088227)) (q (w 0x14d405484d30226 0xf442cb84d08213 0xbfc01784dd08d6 0x17742684153895a) (w 0x3f424283d103fa 0x67c01784dd02a6 0xd2c07584bd095a 0x3b426c81090686))) (q (q (w 0x137404e80a709b6 0x382075c4bd005e 0x136407583e3070a 0x12f405384db01da) (w 0x27604e802f09ba 0x12f404e80a30a69 0x114a04ec02f09ba 0xa5c14e84cf04a6)) (q (w 0x15a051c28b04de 0xbf425684d1033e 0x28c02bc3d307a2 0xbc26e8045097a) (w 0xc940de40a3813a 0x2a413f84d304de 0x28e04e84bd0146 0x29e0ee81130959)))) (q (q (q (w 0xf8c2ec838509b5 0x2a419f84d3014e 0x11402b84bc814f 0x274053802f09ba) (w 0x126c25e802f09ba 0xa5c1fc40458146 0x274145804504de 0x133c145824e808b)) (q (w 0x11604e8045053e 0xbc423585e70979 0xbe01784dd008a 0x133a022c1ff07e5) (w 0xdfc1be849b0b7a 0x2761ea84d080af 0x1a051c1310719 0x82c06e40a7806a))) (q (q (w 0x3ae1d683c681c3 0x1ca076c249058d 0x29c131402f805e 0x1ce017862707f6) (w 0x29e24282b709a1 0x1f403f80890116 0xbec054800709aa 0x2cc03982cb0c26)) (q (w 0x174c1984073805e 0x9ac13484b7021e 0x1f601780b30596 0x4b4084c20b039d) (w 0x75408a81550bd6 0x114c1aa807d03a6 0x9cc121824109b6 0x98c15082a3053e))))))) (q (q (q (q (q (q (w 0x1cc01780b304ce 0x73c08c813e80e7 0x114c0c682270416 0x9c02580470936) (w 0x1ce01780b300e6 0x1f614f80a90595 0x136c0c682ad08a5 0xcb426f83a30aee)) (q (w 0x57c22940a986b2 0xb2a087c6290542 0x42408740a98152 0xd6c08c80a904de) (w 0x90426c81d50936 0x104133826304fa 0x29a054c02f0166 0x34c03f808f012a))) (q (q (w 0x99c03e84d50152 0xbc05980730082 0x1f604b865a80e7 0x1214053c0fb08a5) (w 0x2a612785cf051e 0xf54268858d0cc2 0x1cc267802f0166 0x1fc2aa80d2821f)) (q (w 0x121415a802d04ae 0x198408080fd08a6 0x6d408784d504a2 0xbc05983d509a2) (w 0xba087c073099e 0x49432141138396 0x45601780b3039a 0x1cc26780f9021d)))) (q (q (q (w 0x6a407a822080e7 0x50415a82bd0576 0x114c0c683d509a2 0x9c12884cf008e) (w 0x74c25681d50936 0x3e603984d3005e 0x1352087c2a904cd 0x54e07e813f863a)) (q (w 0x21c05080cf090a 0xad415e82bb00fe 0x74c25680f9013a 0x27603984d3005e) (w 0x1cc07cc12709a5 0x57e12884ce82b7 0x8920adc15b09a9 0x134404b84ad03fa))) (q (q (w 0xaf415d80f5056a 0x34c07e807f090a 0x134c04e831f01aa 0x44a039c15b00e6) (w 0x1f204bc09d01c2 0xf5c256407d80fe 0x57a04bc097013b 0x6405580070082)) (q (w 0xbc0398027012e 0x25e092814c80e7 0x6a01ac03501a9 0x2cc0d1401b815e) (w 0x56e01781138142 0x16fc26a80fd0cc9 0x57c2f980d082bf 0x57e1ea84d102b6))))) (q (q (q (q (w 0x39e2df80e709a9 0x13542ce821509bd 0xb2c26885bf01ce 0x40409f40e787aa) (w 0x5ae1058222827f 0xd6c26c8129039e 0x4a60d881350272 0x16a40a081a90451)) (q (w 0x944267837d008e 0x1fc0a980cf004e 0x95c24282b50576 0x39c26983d509a2) (w 0x12b40ea849b00e6 0x44c017815f03a6 0x10443064073805e 0x3340ea856e81cf))) (q (q (w 0x9c1488453027e 0x39c26d825107f2 0xaf415d831901ea 0x56c01782b500fe) (w 0xbbc26782dd09a6 0x1cc26a82e709a2 0x36209ac31d01eb 0xaea09cc07305ae)) (q (w 0x3d409c84d3026a 0x4d603f80cc81eb 0x134403982dd03ed 0x4ec269413987aa) (w 0x3d607a84df0272 0x114c15a81010269 0x426084802e826b 0xc6018841d0855)))) (q (q (q (w 0x6d409b806b023a 0x4241138137805e 0xd641fc811902e6 0x93405f825106b6) (w 0x4e607c84d48213 0x42426782ef05c2 0x3d426c815b00e6 0x46409280e280e7)) (q (w 0x75430f84ac81c7 0x4fe01780f583a6 0x9bc2f283150909 0xa0c18c82b905ee) (w 0xbc05982cb059a 0x54e09384d305ae 0xb340a984b30891 0x4fc01780b305ae))) (q (q (w 0x1cc26b812709a6 0x54e025861e824f 0x1812093c12701b1 0x6340a0415f83fe) (w 0x1cc0a984d6830f 0x6460ad80d482a7 0x10ec128806b07f1 0x40407e8453090a)) (q (w 0x1ae267812709aa 0x49c26a8153021d 0x9440138190832b 0x654267819d80d6) (w 0x1cc26b860109b6 0x9c2f980cc832b 0x133c128806b02b6 0x135417382ef09a2)))))) (q (q (q (q (q (w 0x9340ce406b824e 0x1e426d419d80d6 0x121421d8601031a 0x64408080fd08a6) (w 0x135c09384d502a6 0x1ae035819500e6 0x1ae035819d099d 0xbc03581d50c3d)) (q (w 0x1212035c07309ae 0x164a093c0fd04ae 0x198c24282070226 0x4141ec81b309a2) (w 0x1cc26b807d06a2 0xbc03584ad03a6 0x3400a80d280d7 0x40408a804e80e7))) (q (q (w 0xfec06980d104aa 0x1ac0598073000e 0x74322404f805e 0x54e0b581c6822b) (w 0x54a0b5c3d50c05 0xfe408c8173026e 0x1364128835906b6 0xbc1c38375099e)) (q (w 0x38c0174137817e 0x82c0c1822281c7 0x41407181c70292 0x126c09b802f06a2) (w 0x4fc0b584db0b1e 0x72a09bc06700c2 0x19c01782250416 0x1fc094844880cf)))) (q (q (q (w 0x9440e984ad03fe 0x8bc26781d50936 0x19c035813709ae 0x3cc0284129805e) (w 0x12140b6820d0bca 0x3ec112822909aa 0x33a028c1ff0202 0x114c02880270252)) (q (w 0x75424d8251005a 0x4dc26b822f099e 0xbc0e984ad00d6 0xb5c09c405180ce) (w 0x134a028c05105ce 0x44c0284067863e 0x2a40664051805e 0xac41fc807f066e))) (q (q (w 0x13441288027056a 0x4d2054c4cf00a2 0x13441288027005a 0x39411240f380a2) (w 0x34407e82b1090a 0x72c10582b500fe 0x134407984cf05de 0x4a6017856500a2)) (q (w 0x135409ac05101b1 0x157424d41298252 0x4a601785650252 0x133a09bc0f309a9) (w 0x25c24d823301e6 0x1ac094800d002e 0x2a426a4139805e 0x1ac09482330272))))) (q (q (q (q (w 0x133a094c02f0226 0x344066810904b6 0x634110410980d6 0x404242845301ca) (w 0x63405340e581fa 0x13541818227090a 0x4240e3820b01ca 0xac41ad807f0232)) (q (w 0x1344017815b056a 0xb8407c40a780a2 0x126c054804b01a6 0xad403f8113014e) (w 0x136402884d1005e 0x12c06a40a98252 0x20e028808281cb 0x12b404181270211))) (q (q (w 0x1344017856507ae 0x135409484d900a2 0x4641ad40838152 0x3400b814d0153) (w 0x1364053849b00d6 0x82c2da40178252 0x5e00b808281f3 0xe9408e82910061)) (q (w 0x9441ac835b07f2 0xdbc26d84cf09b2 0x6d4098837f0702 0xc600b80bf005e) (w 0x133c2e3815b026d 0x13641b584db06da 0x5c018849b014e 0x114c2eb8484802f)))) (q (q (q (w 0x12c02380fd0936 0xbbc03e80d301a2 0xc60ad813509aa 0x144268812701a1) (w 0x56c09a84d505de 0x13442f98031095a 0x13c033403180a2 0x8e400a800100e6)) (q (w 0x1ac02880170062 0x32407181cc808f 0x332027c02f008e 0x8e400a800d063e) (w 0x1ac02880170062 0x13c079849a801b 0xc4267800d0192 0x7dc02382dd09a6))) (q (q (w 0x3d4006c05109a2 0xb742ce4017805e 0x74c1df84ac8063 0x63c023c00d005e) (w 0xbc00681d50936 0x6140c48394809f 0x6841f782150446 0x75424d843507ca)) (q (w 0x74c25681ff002e 0x5e027802f001a 0xaec15783190691 0xc40c684d308a6) (w 0x5c26f80470822 0x3f40ad804f09b6 0xac404382ff090a 0x75424d84d5056a))))))))) (q (q (q (q (q (q (q (q (w 0xbc00681d3095a 0x13442df805109a2 0xdd426d400d80a2 0x4940c183b90296) (w 0x7a43074017805e 0xbc0da81ed044a 0x13e05282bc808f 0x146006846b09a6)) (q (w 0x114c1a8819b0c71 0x135c12880270056 0xbc1ba812507aa 0x3423585bd0936) (w 0xe3c20b83c480cf 0x1ae26d83db069e 0x135c02b84170c5d 0x110c1d383f500d6))) (q (q (w 0x5cc145811d085a 0xd6c1fc819b0742 0x944015845306b2 0x136c24d806709b2) (w 0x135426785c70b7a 0xbc0da82d105a6 0x144006846b07b6 0x13440c5809c8057)) (q (w 0x15e006846b0056 0x58c0b9804707d1 0xd6c1a7835106b2 0x186c0c5805709ae) (w 0xac268800d08d6 0x9c00b8228808f 0xfe42de82510936 0xfac26a82d9099e)))) (q (q (q (w 0xd441a781050b7e 0x34235861b00a2 0x11c26c802b09a2 0x5c1eb84d6802f) (w 0xac268818b095a 0x11aa00bc00d08d6 0x18d2015c00d0b7a 0x11e20882690536)) (q (w 0x150a02bc1770769 0xa7c137406783ae 0x51a039c29700d7 0xb2203ec0130016) (w 0x722041c0b305ba 0x2bc0e640a5824a 0xa406240a78246 0x326147833c8053))) (q (q (w 0x3361b28285048d 0xf8a071c3a90179 0x9fc1a640f385e2 0x38e1b880e281eb) (w 0x151a084c329068d 0x7540e64113815a 0xabc1a54119824a 0x10040e541278202)) (q (w 0x3423541298596 0x44a09bc18b026b 0x14324411385c2 0x98c00a862a8273) (w 0x125c2c3846c827f 0xec41958404828f 0x54e208866e8293 0x56e15482e50685))))) (q (q (q (q (w 0x49e19482dd024d 0x160028001013d 0xb3a04fc0f5068d 0xc4c1a440f58652) (w 0x741644163854a 0x9041e0401d8032 0x236046800682d7 0x5ce23d82d70a05)) (q (w 0x5cc16a82eb08e1 0x13c4171846e82e7 0x4620b9c3db02e6 0x41c25041778166) (w 0x10a408e418589fe 0x2d4165411d8866 0x64604084888313 0x740674195810a))) (q (q (w 0x156c205401d8162 0x25417482b8819f 0x2c130419d8462 0x5020d0c2310572) (w 0x2cc0e64141820e 0x35403b80d68347 0x6f601084b88353 0x71e056808b01a5)) (q (w 0x74e16d82ed048d 0x73a0f3c60901d9 0x9220f4c20b0142 0xaac1a24025804a) (w 0x26e04d823683db 0x4ce1118133036d 0x39204ac09501a5 0x45c0a541b785c2)))) (q (q (q (w 0x81e1c983ee8297 0x83608381fd0361 0x4d2100c201040d 0x6342254207809e) (w 0x12ac0428468842f 0x6ae1e581aa8443 0x16cc231808708cd 0x8be2ad81c88447)) (q (w 0xba119c6010a15 0xa142024237836a 0x9461608468849f 0x3361bc80cd06d1) (w 0x342129c2ed0a85 0x94a12ac0fd05e2 0xbcc072425b881e 0x97618e859a81cb))) (q (q (w 0x1472139c2a704dd 0xc4c13742758c02 0x9fe20983e284f3 0x4bc03e428f870a) (w 0x334000811680fb 0xa460a6814f02ce 0x53a13cc30b04f1 0x6a40034295887a)) (q (w 0xa8e178828e853b 0x16e2156c2f30a85 0x180428f42b78b86 0x99c13e824a8577) (w 0x494066424b84c6 0xb5632f850e8583 0x4ba173c4b3000d 0x5440a6812f82ea)))))) (q (q (q (q (q (w 0xa8e0f082a282eb 0xa42175c3cf08e9 0x75c09282c10ada 0xab2148c3cf06f2) (w 0x38c26642ad83c2 0x53a17dc4c905eb 0x53e092854504b2 0xd2a181c1d70ab9)) (q (w 0x21c24a431f85e2 0x131417684be8643 0x8601083688663 0xd3219bc0870361) (w 0x1721a7c2f101fa 0xb640b540118022 0x5ae19682ce80bb 0x49a1a8c2d70bc5))) (q (q (w 0xb5c0e341278822 0x3960f080e4838f 0xf8a0a7c37b029d 0x75c23442d785e6) (w 0x784079435983c2 0xcae195864081e7 0x12117c125045d 0x7a4060400581fa)) (q (w 0x8c2a241e9844a 0x1302160c3790582 0x7f40f4436b87a2 0x7f6155826683d3) (w 0x45a07bc2e501ed 0x5542e4411786c2 0xdbe04080c486db 0x1c21bec3250c19)))) (q (q (q (w 0x14fc1ad40118022 0xa5c1a142bf857e 0xb60168186852f 0x7a20c3c22b04dd) (w 0x3fc0f640818102 0x7b607f834883d3 0xb3e167840306cd 0x10221a4c2e30599)) (q (w 0xb6c19483e30382 0x106020809486cf 0xa141ae854d0765 0x101416386090436) (w 0xca420783e30812 0xb44163409585b6 0xc605980308437 0xd7616c823d058d))) (q (q (w 0xd8a06ec21501b9 0x2a40e6438186ee 0xe14323438789ee 0x4640eb8386871b) (w 0xaf615e84f08233 0xeac16184b3048d 0xe1e1b28369039a 0xd7214bc327052d)) (q (w 0x66403a435d864e 0xf4c2cf84b080eb 0x127c1b884f90333 0x29424f439386f2) (w 0xf8c05e859f07fe 0x13e41e984b10726 0x2960ec84fb01c6 0xb8c05ec3d30521))))) (q (q (q (q (w 0x127a052c0a505e6 0x13e405281998332 0x12c2052c4fb01c6 0x29605283d301ba) (w 0x261a480090399 0x13ca148c2f10ac5 0x13c405082f10a4e 0x50427a43938166)) (q (w 0xe422b818d079e 0x160c06b849f004e 0x12242bd80ab000e 0x12c40ec8393015e) (w 0xc7415f414187a6 0x50407e84f3057f 0x29427b81d90912 0x17920a0c0b309e2))) (q (q (w 0x15403a431d863a 0x115c15781010072 0x156c18e84f3005a 0x127c27681070b22) (w 0x13c41db838d07c6 0x2ac05780070166 0x10340a083d30962 0xb60ec83cf09ea)) (q (w 0xb4178831d09e5 0xb60a080b309e2 0xb403ac13b09f5 0xafa016c0b309e2) (w 0x40605284f703b2 0x6f20a0c44709f5 0x5e4096801b000a 0xbc415181cb039a)))) (q (q (q (w 0x404279400583b2 0xf4c052802d000a 0xb606e84fa8037 0x13c405281d9096d) (w 0x29605f801b02e6 0x5cc052838d0059 0x12c40ec80bf0036 0x4640cc401b87a6)) (q (w 0xaf200dc01b09f2 0x6e00d80a10166 0x29600d804f08dd 0x25e0eb8379012d) (w 0x17d2080c2db051d 0xe0c16b4119865e 0x1920ccc40d02e7 0xca42b440658626))) (q (q (w 0xaf618c8524837b 0xda41b1817b0769 0xafe2e1852c82f7 0x1822053c1d5014d) (w 0xc8c30442d7864e 0xd34192806a863b 0xbb42078347013e 0xddc11f80e880d7)) (q (w 0x6be0dd81ae813f 0xb1a11fc1bb0afd 0x4aa143c363050e 0xc3413740218042) (w 0x9141cf4315862a 0xe3619182ca86ef 0x5860b281610451 0x147a07bc31101ed))))))) (q (q (q (q (q (q (w 0x104c1a141658ba2 0x80c31f43938536 0xd9e1b3859c872b 0x27a1d1c1c10595) (w 0xe040bd82690502 0x9ac1898058813f 0x5ee0c0806280b3 0x952077c3e501dd)) (q (w 0xa9413740898112 0x8f412086308303 0xb642078329058e 0x5ee144817a8703) (w 0x9ba144c2e10bc5 0x9f429543a580ba 0x59e0b3822e874f 0xd12117c0b50399))) (q (q (w 0x5f403143b181fe 0x5fe0bf83b482fb 0x3f4001808f00b1 0x4019829480b3) (w 0xbcc17183d3019a 0xba4020408f86f2 0x8ac15082668083 0x7b615781ec819b)) (q (w 0x102a0a9c0ff02a5 0xb6414b4295879a 0xba60598348852f 0x992143c245050d) (w 0x102a177c04b05de 0x10441be42f38766 0xdf62c785068693 0x16e02d839b04f5)))) (q (q (q (w 0x55c0ac83b3019d 0x55e102853c819f 0x121cdc30b0c21 0x1822002c1d90522) (w 0xb6c1b343b38652 0x9dc0744367881e 0x157c08740e984be 0xed6188866a84ef)) (q (w 0xe1a032c0650c4d 0x4aa1dcc125029e 0xb8401a43bf848e 0x2b42ce40358162) (w 0x10440ad43c385ba 0xf2e18c85da82b7 0x14a40d48023000d 0x8d415c43cd81aa))) (q (q (w 0x9141938082846b 0x91612082ce8107 0x472073c32901cd 0xc441d8411d83f2) (w 0xec61368630859f 0x9ba1ebc2050889 0x162216bc31d05ae 0xc3c11a41338266)) (q (w 0xc7619683b0846b 0xf6619685610aa1 0x153a1f4c32d0595 0xc140dd43eb861e) (w 0x12da0abc157040a 0x6dc2a480070226 0x44e05982e1006a 0x2c120838b04cd))))) (q (q (q (q (w 0xa7c18782350342 0x18720dbc23105b2 0x90431641bb8652 0x86c18b423586e6) (w 0x9b411e8327052e 0x16cc0c8423d84d2 0xbdc1a64191895a 0x81c24542978696)) (q (w 0xc16191866685c3 0x13f2172c2e507d5 0x17142344373840e 0xfae00d846e8717) (w 0xfbe23c85c509f1 0x74a014c0850051 0x1d427843f3850a 0xfe609d84fc80eb))) (q (q (w 0x96402b8167012d 0x15141b2814f050a 0x15e09281d706f2 0xa142a183ff02fd) (w 0x7242a2836500ae 0x15e09281d706f2 0x5fc16183ff07c5 0xd942ae82850582)) (q (w 0x75c1bc81c90a8a 0xdaa02bc057024a 0x15ac263414f8602 0xf4c0a784ad079e) (w 0x53e02b84cb098a 0xb6c0b3c2070985 0x12b20bfc057029e 0xb0e0ee828581ba)))) (q (q (q (w 0x1ac07f83ed0451 0x95c2cb848305fe 0xb0c26683d10982 0x53c0ee84ad03fe) (w 0x59a161c0570996 0xf4412d809f0482 0xf3c0bf83790586 0x133204fc057029e)) (q (w 0x96c0afc4ad02be 0x131c04f835907a6 0x53c02b84cb079e 0xf4c207815e813f) (w 0xf3c263837907c6 0xd3425d827282bf 0x120c26180ff06ee 0x165c12b820705fe))) (q (q (w 0xf7c26083bb08a2 0xd641e784c707a2 0x12fc0af81dd095a 0x132c0bf814f013e) (w 0xa9c1a6405780ae 0x53e0d381e2813f 0x12640afc59f0a69 0x113a0bfc4cb00ae)) (q (w 0x14a401c849d0776 0x3f412a80d70aca 0xad403f808708fe 0x15c2cf846503b2) (w 0x14d40bf83d107d6 0x152404480068073 0x21e07e81d90b16 0x16413783250735)))))) (q (q (q (q (q (w 0x21c05780ab000e 0x4ec28b840f0292 0x1a043c257091e 0x22402c80d5022a) (w 0x9bc21d848f01fa 0x76404180b3071a 0x20c04384fe8107 0xf441f58535031e)) (q (w 0xf3c01c8475094a 0x119201cc05702fe 0xe4178808382be 0x21415f403980ae) (w 0x167c32681ff010f 0x2242cf84a48113 0x14d401c8057079e 0x12b42c784a68073))) (q (q (w 0xf3c01c83d30a26 0xf441f7403980ae 0x12b428580bf0113 0x6a055c03907a6) (w 0x2ac23c825d07a2 0x2ae0bf80390a16 0x124c057c0fb01a1 0xf7412b807f08be)) (q (w 0xc0417180b3035e 0x41c1e884f907de 0x2ac28084a70a26 0xf4c25681ff0a16) (w 0xf3c02b817f0072 0x7641f784ac8157 0x142c1e980ab07a2 0x167c055c03902fe)))) (q (q (q (w 0x5fe2c7848e8293 0x1120d7c2930959 0xe441e8849f0602 0x15c1e78149094a) (w 0x128a0a4c5350156 0xe402b80ab02be 0xf3c1be40398292 0x2ae0ff83dc80af)) (q (w 0x5dc0a4c18b08e5 0x143c1fc83d109e6 0x131402b84a301c6 0x6fa02bc5350072) (w 0x57e0e982690536 0x104c1b883cf06c6 0x5fa0bbc0390ac6 0x29427841bf8412))) (q (q (w 0x158c16d80ba814b 0xe400080030522 0x78e2c784fe83a7 0x57e20983f302bd) (w 0x8260e981d906c1 0x58e25d816304dd 0x51c11480c3042d 0xa1c31e816301fe)) (q (w 0x7fc10482db06d2 0x104c1e984ad0142 0x70c0ec803906e2 0x8d405d40c383a6) (w 0xc05dc2a905da 0x76401c80c30002 0xbfc1f840c383a6 0x51e0ff8103068e))))) (q (q (q (q (w 0xabc1a182ff0a71 0xb6c1b4863d028e 0xf4c25681ff07ca 0x51e01c83710826) (w 0xf3c0a381bf0149 0xf4c25683e507a2 0x7640e180c30176 0x4001803903a6)) (q (w 0x41c10283368177 0x51e15482768187 0xd1c241829b04f1 0x51c31e80c3063e) (w 0xf8c20f80cb018e 0xf4c256812b02be 0xf3c05d84c70982 0xe41b8841307a2))) (q (q (w 0x127a05dc1310002 0x7640eb84650a46 0xf4c25680a107a2 0x62c23240c38176) (w 0x153416d80bd014a 0x12b406182910ac6 0xe405d83d107a6 0x126415180b8817b)) (q (w 0xc01c80bb017a 0xbd401c40bb8002 0x15341c340bd8176 0x12a40eb81250ac6) (w 0xe4061c37101c6 0x145a05ec0bd0176 0x163c256412b8b1e 0x2f4071812a82bf)))) (q (q (q (w 0xf3c05d83d3095a 0x16b423e40bb8072 0x13ec30585670a0a 0x12b405d83d101c6) (w 0x12a205ec03907a6 0x2f417d41638256 0x30205ec03906ae 0x28423483d30442)) (q (w 0xc7a0dfc3d10982 0x2b41df863d0536 0x840118007028e 0xbc414880cb018e) (w 0x104c1b881bf0546 0x8602b80bb0072 0x120403a82230635 0xbfc25683f504f2))) (q (q (w 0x76420983d30686 0x32e01182470552 0x13403685b10c9d 0x9ac14b823b04ce) (w 0x91c15480cb0666 0x104c1e984ad07ea 0xf9401181d703b2 0xd9401183ab08b2)) (q (w 0xf441e783e106d2 0xe41b880bd0176 0x78c25040238386 0x153416d82c10276) (w 0xf4c25680230ac6 0xe41e780bd0042 0x17040e5402180ae 0x38c181816307ca)))))))) (q (q (q (q (q (q (q (w 0xe841e783d3095a 0xe4010858b02ee 0x21403a402380ae 0x4ec0c2404d895a) (w 0x12b40ff804d0362 0xe407183cf07a2 0x1340ef80c2809b 0x12b41e883cf01c6)) (q (w 0x75c01c805707a6 0x111c0b1404d8046 0xf3c026836703fe 0xdc402b83d3095a) (w 0x13601181d70072 0x11941e7815f08e9 0xf44010800503ae 0x8c01c805707a6))) (q (q (w 0xa1417a4005809a 0x161e980050072 0x14d2010c1ff0a69 0xd5c17d802381ba) (w 0x45c04b404d8072 0x15741208259032e 0x23c1b483b9070e 0xf3c0eb812507c6)) (q (w 0xe41b8804d07a6 0xc042be816280af 0xf4c25683cf005a 0x1407183d100ae) (w 0x2cc004402d8072 0x2602681d9000a 0x134202bc5c5035d 0x17140a2406d8b8a)))) (q (q (q (w 0x8c1e984ad000a 0x1d601c802d081a 0x2400d825d0a09 0x13403a847d07a2) (w 0xb42068023000a 0x4c00340058072 0x1611b80048013 0x4e10881ff0265)) (q (w 0x1022016c0ff013d 0x10e4256403981c2 0x168c256404d87a6 0x6440d6407587a6) (w 0xf3c333804704f2 0x7fc27884e10652 0xf440cf804d00ea 0x13620783d3095a))) (q (q (w 0xc024819b0295 0x2e42a0810306da 0x1674333840904f2 0xca416386530486) (w 0xf3c02381670007 0x1402684bf0662 0x103c1e980f3066a 0x10e4238404d83ae)) (q (w 0x11b41e780470006 0x75c02684690a1a 0x3cc19a800507b6 0xe20783d3095a) (w 0x94c026c20709c5 0xe20780030202 0x138a026c3670099 0xf4427082db03de))))) (q (q (q (q (w 0x3cc236804d097e 0x1d620783d3095a 0xca4163824f0c61 0x12fc03a81ef09c6) (w 0x1423684e1009a 0xf4c25683d101e6 0x13c2026c003081e 0xe0410384710b46)) (q (w 0x12b407983d10006 0x1d6026840f07a6 0x103c035832b04f1 0x1d40b3406b85da) (w 0x134129838103ae 0x79a001c40f0006 0xca4026c2c7049e 0x81c271807585b6))) (q (q (w 0xc1c4840f000a 0x9a414084b48007 0x23e1d88631080a 0x181a04bc3f709dd) (w 0xf442568205027a 0x13ea04fc3e507a6 0xf442568045060e 0x27c28b83d30722)) (q (w 0x13e2022c003079e 0xf4c1e884ad0ca2 0x11600180450a3e 0x124c24883f70929) (w 0xc640018005008a 0xc011851e808b 0x13ec04384ac813f 0xf3c1e883d30a2e)))) (q (q (q (w 0x8e001809f0046 0xc002809709d1 0xf3417740878632 0xfdc23e40978096) (w 0xcfc1a0809708ee 0xbb4011835904a6 0xc00280870712 0x8404f80450632)) (q (w 0x3f419f80968043 0xbb41c481e1055a 0x21e30085988047 0x13da04bc003013e) (w 0x11dc03f808501ee 0x25c29884450a22 0x14d40ff86010046 0x8404f8045000a))) (q (q (w 0x13a429880208047 0xc01184ef000a 0x17a41124021813e 0x12b4001806703fe) (w 0x8420982ed0a96 0x12fc0f884ac8047 0x13bc14781d703ba 0x84151846d0006)) (q (w 0x4ec27140218046 0x8c277802105b6 0x3f418b40218006 0x9b413483430696) (w 0x12b42b984748047 0x1161f283d3079e 0xf3410f83cf027d 0x12c176838901fa)))))) (q (q (q (q (q (w 0x12bc248406783c2 0x13dc29a81ff00ce 0x141e880450bf6 0x16ec2494045899e) (w 0xa8c1e884f901fa 0xd4004817480cf 0x87c1c480050226 0x260f0804b0352)) (q (w 0x19c004813b0a01 0x19e15184cf05da 0xd0c25682ff0af9 0x11e420982a90a96) (w 0xbb4010804500ce 0x15ac2564021899e 0xc1c1e783d30a2e 0xa8c28f80fd092a))) (q (q (w 0x92a022c3d109f6 0x140538565002a 0x12b200ac04b0712 0x87c03f83d30b4a) (w 0x2400a84cd008a 0x11f4022821f01ca 0x133c17680030042 0x5600181210013)) (q (w 0xf3c14782bb0a2d 0xc00a84cd03ae 0x14d406e84cf05da 0x56189802c8007) (w 0xe4a010c17b00dd 0x7fc18d402d864e 0x16e40ae81aa808b 0x19e0fd81610452)))) (q (q (q (w 0x12b2037c10b0959 0x6cc25640858132 0x2660ed84ac812f 0x12b204fc1d10959) (w 0x69c0f240a78222 0xf2413883548177 0xc04140bd872e 0x20e23d8479049a)) (q (w 0xf441ea82750a29 0x103c002808e8187 0x16b424f408f85da 0x16b427c40cb8942) (w 0xca4065859f0a02 0x9340018535011e 0x17ba047c0830186 0x167c289845f020e))) (q (q (w 0x160422740c38b52 0x14d40ff80c3094e 0xc047806b01fe 0xec2001c083049a) (w 0xd2c329807300ba 0x64166406b8652 0x232041c24304c2 0xc2c0a9408f8cd6)) (q (w 0xb4c2fc40c3864a 0x386194815a8197 0xb640d083c100e5 0x82c05481ce80e7) (w 0x7fc223851b044a 0xfec05a83290482 0x2a616c80610312 0x3c13d838f056d))))) (q (q (q (q (w 0x1840ff807f000e 0x2a414f82e50456 0x105205ac2d90c26 0x40c03883bd019e) (w 0x1c61a1834504ce 0x33c0818415068d 0x18c03882a90556 0x2c00780df02b2)) (q (w 0x9bc15c832305fa 0xf441da819d0462 0x2a41ae82d90c26 0xb643098007016a) (w 0xd7405a83a50152 0x18e32f851a8017 0x2c02e84c901c2 0x1c4300851880e3))) (q (q (w 0x1741ea851100c2 0x28415e856880bb 0x18400584c90372 0x23c1eb849080e3) (w 0x1fc038851b0766 0x132416c82e500c2 0x17413740718016 0x1c6038805d86ba)) (q (w 0x1dc1308019000d 0x1c430c824100e6 0x17414f822b05ca 0x2ec03e401985b2) (w 0x9ec1ce815502d2 0x1c0ce800f036e 0xd5c00583d500ee 0x1841e882e50032)))) (q (q (q (w 0xb6414f822b0106 0x13341eb8494801f 0x1494265405d8bf6 0x15a418c805d0a3e) (w 0x2c047800f037a 0xb9403f80610032 0xb6414f822b0106 0x133429b8482801f)) (q (w 0x23c17240198126 0xb6414f822b0106 0x184005801880bb 0x3e02e800f01c2) (w 0x661c686270599 0x2c16c82d70172 0x1dc00c400b801e 0x2e005800f05b2))) (q (q (w 0x3c16c82d7000d 0x2e005808b033a 0xb5c15c8231000d 0x2e16c800f0016) (w 0xc8c165807b05f9 0x3c1ae800b04de 0x189c1cf400b85b2 0xc3c18482d904de)) (q (w 0xb642ce400b8016 0x661968404801f 0x79a02ec1ff047d 0x1413682db0646) (w 0x9bc313852a80e3 0xb22039c3130616 0x180423a406580ca 0x25419483a280f7))))))) (q (q (q (q (q (q (w 0x130203ec00505b6 0x171427d40838602 0x24e0a8849a8117 0x126a04ac0a70935) (w 0x2b409c40338066 0x126a053c2e3000a 0xf12004c0090be2 0x53424d40a98732)) (q (w 0x101c07c82b2815b 0x2e601584ce816b 0x36a041c0830b4d 0x7c0be40bb8822) (w 0x1ae16c806a803f 0x6ea067c0050c61 0x1430b40db8822 0xe1ed800281bf))) (q (q (w 0xf8c070c1e10935 0x3961c2849a81c7 0x126a079c1970935 0x1bc24d40f7821a) (w 0x3e61c4849a80df 0x126a080c37f0935 0xdec24d410b86ea 0x4460eb849a821b)) (q (w 0x126a089c19b0935 0x12c24d40498092 0xfe01f849a8097 0x126a01dc03b0935) (w 0x75424d4037806e 0x27e04f849a822f 0x126a08fc11f0935 0x10c24d4121824a)))) (q (q (q (w 0x48e091849a8087 0x4b204cc0990935 0x4c40a741258262 0x394178827e825b) (w 0x3dc056413181c2 0x10c122855b0382 0x4e608b81a281ef 0x4ee025807904c9)) (q (w 0x15e2016c2db0059 0x2cc06a80d1022a 0x23415c40d18a92 0xae2046c2d30c26) (w 0x9bc00382f700ee 0xa8414c80370086 0x19aa01bc25f04c6 0xc341ec4077862a))) (q (q (w 0x45606580770c76 0x76416684b30491 0x4f60f580050166 0x34e06985530af5) (w 0x38a06fc20b01bd 0x4fe07280e3881a 0xda0a2c1130125 0x18ec16682c7030e)) (q (w 0x9201bc0790196 0x178c09c82e90506 0x5e40924025800a 0x24c09780ac824b) (w 0x4be01d81448127 0xa24059824902d5 0xec0104139865a 0x3cc1e440018002))))) (q (q (q (q (w 0x3b2010c1010732 0x24a01dc3290766 0xc5c09c82cb018e 0x15440878615045a) (w 0x1e409d804b0486 0xf0c15482d90652 0x2a4051409381fa 0x28e14d83ad078e)) (q (w 0x1a054c0a101e9 0xce019803f807e 0x131425f80830995 0x48c05b81cc8107) (w 0x4dc26840b7813e 0x36606c84d4818f 0x3f400e803f01ad 0x7604c82dd0122))) (q (q (w 0x180a01fc5ed0925 0x4dc26d8091813a 0x104401c409989a2 0x36404c832901db) (w 0x3d6208840881e7 0x174c010823900b5 0xa9418980590aca 0x104408b80ed0a66)) (q (w 0x62c238405985c2 0x95c17c816700b2 0x364103809901e6 0x16e10c848280b3) (w 0xca420885db0449 0x3ce19480f481db 0x17c1d781f30439 0xca4208830b0032)))) (q (q (q (w 0x9bc14d80ea8033 0x10440808095017a 0x30412480a880bf 0x25c202807f075a) (w 0x104409a80ed03ea 0x1bc04f80b70652 0x26406c802f01b6 0x6402f405980b2)) (q (w 0x6d410785b501e6 0x134402c80508033 0xd2c011809280b3 0x104433382d90552) (w 0xd7c24640238652 0x24e19485e280bf 0x24202dc25100b5 0x24c23c4091818e))) (q (q (w 0x4bc08140938996 0x11c07482e704f2 0x1bc01082a900f2 0x1ac06d809f0312) (w 0xaa4208866708d2 0xb6419480930046 0xf0c00e803e8043 0x118a00ec32908f2)) (q (w 0x6607682030032 0x28423185e10c49 0x64023800f04f2 0x104433382ff00f2) (w 0x8400e80230652 0x1ca007c059018e 0xca4208866705b2 0x1bc09780068033)))))) (q (q (w 0x36c04f81890206 0x640178329016e 0x136c03c841100d6 0xb64048800f017e) (w 0x1440fb80c700b2 0x1804283400f89a2 0x862d184ca803b 0x1312011c12106c9)) (q (w 0x16fc1b9403f8716 0x42c1d4802280b3 0x2142df805e80df 0x724003855b026a) (w 0x27c090822f016e 0x17e09b800f0106 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,72239811696543703319486504),(1,77078208559970587239850136),(2,2040039),(4,616562145810891763598009737240),(5,123709488275657),(6,153),(7,140203169316904),(8,515042602433362833698198765704),(9,69822679785513),(10,9445746394416463192209),(11,1777785),(12,9408924968811555791005),(13,1121512867729973332),(14,125359358877792),(15,113262516691087),(16,8855256872091122049049),(17,1071984270166646824),(18,75263602232834391981367336),(20,382835108136296465),(21,598057),(22,9187564039927376830671),(23,182),(24,1148541614467506329),(25,84122438541352),(26,7933005276386017091719),(27,631422265786137552480219217960),(28,140754602934325),(29,77077507516135194125517000),(31,8264961083722648961077),(32,7859218300090709098629),(33,110510113595432),(34,6174449684),(35,9408924972660719100111),(36,110510650499112),(37,110511187370024),(38,77380661330763833635692744),(39,712729),(40,214),(43,1026874047059009561),(44,15034138709),(45,819740904289640502),(46,55531511652393),(47,5172608727857811893882507418320936),(48,1744948),(49,1144040756034854965),(50,4564091872093495685051750840246422),(51,434221),(52,15101304989),(53,9445881507353758081184),(54,116554742538265),(55,1148550411634270248),(56,1121520016971981000),(58,77380661416336625206223048),(59,7969952819826344042629),(60,132506789158952),(61,125354527039512),(62,9408960997608574673079),(64,824249994830913561),(66,828757449729155124),(67,139654687866993),(68,9187559496188326322229),(69,9371900821841197309977),(70,544758604907589913963547304068),(71,66498890031621679220957318),(77,8449599696438547423365),(78,1876020),(79,101717106917416),(81,348491517900040969106030820321029466202153),(82,1121513969188003924),(83,1121514518138265747),(85,3557105681),(86,8560118003803140194344),(87,65288783368158364753363089),(90,9445881516151394861261),(91,968374534258720808),(92,1638441),(93,77077913344507014826090704),(97,9408924968811823866001),(100,53332488560657),(101,1148536116775346377),(102,72846340893926240267346056),(103,9445881520549575508174),(104,534855083523314630902953484438),(105,5050854846393416443994224739926152),(109,9408924968811555643564),(110,1040437),(111,1148544913606688831),(112,136901614051368),(113,77078208564476385286103080),(114,136905372803112),(115,1148550411634614487),(119,69826572492892),(120,40133852315665),(121,1148550411231879358),(123,42373848456665525965448584906792804392),(124,136904835670056),(132,77380661308244735987212448),(133,132506789404712),(134,128108608430120),(136,136901614297128),(137,132503030603816),(138,77077101647232625978974365),(139,101717107744808),(140,140202699579596),(141,56628540252201),(142,243219671598563367),(143,100617059360808),(144,127005875298344),(146,1035932928863944745),(147,9408924968811555397777),(148,77682892722613245707739286),(149,1144039658133823529),(150,833265996822650921),(152,1121528813467148328),(153,279256165937225769),(154,24),(155,696373),(158,75263602232834391981367446),(159,9408961006404734492712),(160,139652204494908),(161,136904230830164),(164,1008889885857849397),(171,53329870954521),(178,1144046255203647529),(183,3691421721),(184,69827176046639),(185,9445854494551147217049),(191,1026906480504545308),(192,1085491219885859022),(196,999917878961954963),(197,5704687641),(201,33852062992223840661471248),(202,954848886466486293),(204,9408961006403728113817),(210,1787960941527597107),(222,1148541614467752086),(227,7933059319581075726472),(244,68010268698602296885616785),(246,77380144799411771899355281),(251,1835093),(252,59),(254,70125999545369695016329352),(256,8188108845),(259,87),(262,454892702174257172),(269,1013431976379195590),(279,968375087236694163),(281,131956428546144),(283,55),(286,9445746393866841956508),(287,454914143926263849),(316,123709890871453),(324,999917328266616985),(330,140202632265831),(334,65288783381669162695835780),(359,68010268680586249578455185),(362,1144037457097318453),(373,136899399024664),(377,77077876473537964384174254),(380,450613),(386,77380144799410672321093833),(398,9445881515601102069975),(400,9371648620261259255829),(420,1148550411634614491),(423,77380439947315850935247001),(424,999917329071923353),(425,7584129060),(431,5704491033),(435,9408961001457536655543),(437,136901412159542),(438,12819284141),(439,29139004497928),(446,1026943866785669161),(448,9408961005855583166665),(457,75264524615086170844102863),(458,8523276317),(467,1148536666665394383),(485,140754601893951),(499,1153061708514443471),(500,1148538315999994006),(503,8855392002071988019253),(537,217707194990636),(538,1040434),(539,1040453574210543817),(544,53332622778385),(547,1040444),(656,491575),(660,65289410679057909577621637),(664,69826572509239),(666,2039860),(668,8523579452),(680,968384434159108228),(681,1121514518205350023),(683,8560262140434176327816),(684,7969952819276588228755),(685,140200551833772),(693,62129185718325),(696,55529028624425),(699,1040432),(702,8523579445),(704,7583793169),(706,393245),(711,6778429481),(714,62128917299273),(715,50583239565337),(718,1148541614534877334),(719,7583735849),(720,14966071381),(723,62128917282889),(724,131951059410985),(726,47834460495897),(727,22541666271249),(731,8523620444),(735,794709),(738,53332018634777),(741,515045322516465967765447049350),(746,1157562006184059030),(754,6510329885),(759,216195324518277137),(764,1148536666665377993),(765,8523751527),(766,40134926082070),(768,925797),(769,1867889),(773,118209782145156),(777,972895730502393991),(780,1040449725718405270),(784,1040453574143418569),(787,981902929958609095),(792,9445881515601102094542),(793,8191327264457543311495),(805,707149264137109638),(812,29139004497942),(815,8523276341),(821,8117540287063193264261)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2714885,get4 s2714885 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2714885 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x2dc0e480f7000d 0xbc04f8121045e 0x4dc007805f021a 0x42c011802e80bf) (w 0x8e007805f0752 0x8a02fc1370139 0x124a011c059046e 0x2141af848f0c02)) (q (w 0x724003855b026a 0x27c090822f016e 0x3c09b805f005e 0x2d202cc20709a6) (w 0x274023826f0822 0x1641d4810b0692 0x13440118137001e 0x89c1e58338801f))) (q (q (w 0xf6c20d8301031e 0x3a011c4d5001e 0xfa403240478172 0x1a40f440598652) (w 0xca409a85af08a6 0x11c02c805f8142 0x5e011800f002e 0x166231818f0b09)) (q (w 0x164032c35f0909 0x5e00b800d001e 0x3c16c805f0b39 0x3a02fc023008e) (w 0x166006805f00b2 0x89c105829509b1 0x19419480ff0b52 0x3c0118059002e)))) (q (q (q (w 0x11c16c8329086e 0x134402884db0046 0x7dc10580f3002f 0x7b2011c22700a2) (w 0x1154051848704f2 0x8c0c1800f07b6 0x7dc19480170822 0xc4c1f3826e808f)) (q (w 0x49c02d81ed0186 0x166194841108a2 0x16e226835f0895 0x634023835f08d9) (w 0x3a023c023001e 0xf42e5405f8056 0x16c0c4800700aa 0xaa416c8633047a))) (q (q (w 0x55402f80470032 0x60c02c80db0062 0x3c0c680170822 0x1e0fb83290046) (w 0x1c00b80e703ed 0x1e2688051046e 0x3e0ff80df0449 0xf6c20d803900c1)) (q (w 0x16542674017800e 0x135400b84db0632 0xf6c20d8630802f 0x1542011c0070196) (w 0x12c02082cd038e 0xc616981170166 0x118c17f866b0119 0xb4c23985e50672))))) (q (q (q (q (w 0x23c0ab84848073 0x184c19c82ff0572 0xc401c822b05a6 0x9bc11580230632) (w 0xf6c20d831d00c2 0x1c01780170196 0x180422e401789aa 0x8e18882cf0136)) (q (w 0x3c401186590909 0x121a018c0a105a2 0x7fc32c85810046 0x8e05082d10062) (w 0x196422f82cf0925 0x182c01184eb01e2 0x6f40508135005e 0xb4401d821b04fa))) (q (q (w 0x1c0308017000e 0x1c00580168047 0x3e00780238046 0x11e403d83d5000d) (w 0x60c000840a8063 0x8a402980ff0416 0x124c078845f044a 0x2040ff860309d6)) (q (w 0xf5405081210c42 0x3c0de860b0062 0x1c011802f06a2 0x189a000c00700c2) (w 0x1dc08a85510ab2 0xd6a007c0cb05a6 0x5b403384d9023a 0x6d40ff8229044a)))) (q (q (q (w 0xbc000806f005e 0x2e4000c00700c2 0x55c2c784748047 0xb1c018c00f02fe) (w 0xd4401182d307aa 0x13540038001005e 0xbe1ea837c8047 0x8e003802300c1)) (q (w 0x4d201cc58f098d 0x6f405080010bfa 0x139a01dc023000e 0xec000858f07aa) (w 0x18400380230016 0x165426d4001800e 0xca426a80010632 0x84c0c940238002))) (q (q (w 0x89411481f900ce 0xc641db844103fe 0xca426a80230002 0xac00380610002) (w 0x1e402580cc8047 0xee01184ce8057 0x18641338079002d 0x30406280a1004e)) (q (w 0xbfc14582b900fe 0x4d418c83390676 0x9bc11582d30652 0x1c000832f065a) (w 0xc416640178076 0xae403f80c10142 0xc6419c82ff07aa 0x8ac1698135017e)))))) (q (q (q (q (q (w 0xcb413780170076 0x1840038001065e 0xf5400e4017800e 0x4194850b000e) (w 0xdbc246401d802e 0x11cc066800f004e 0xb4c0158079006e 0xca4011801709ca)) (q (w 0x4197832d04de 0x1a007c01d000e 0x41948017005e 0x137c0038061001e) (w 0xb8c059813c8003 0x44408b847a801f 0xf4418084d0802f 0x10c2ab401d89ba))) (q (q (w 0xf8c094860b058a 0x46416f80f90222 0x47c0e282f28047 0xd4c0218105015a) (w 0x4a427a85f90c16 0x44401183cf07c6 0x13e4002816f0982 0x342013c2df01f2)) (q (w 0xae05982e303b2 0xbe209830500e1 0x5422b818d0bdd 0x13d4083802f04de) (w 0xf3c16d802d0826 0xc61e884f308de 0xd3c01bc02f0301 0x13cc01dc02d0826)))) (q (q (q (w 0x197c27d403d87a2 0x44415284c10176 0x104c01783e304de 0xf4427982db005a) (w 0xc601e803101ca 0xca41a183a7019d 0x37427d803d881e 0xc41e884f305b6)) (q (w 0x10620781088063 0xc600e82ff0061 0x116a021c01d0292 0x11e01580fb0156) (w 0x1424023811b0989 0x12c0694047800a 0x2cc07082e3004a 0x39407182d480a3))) (q (q (w 0x14602884c505c6 0x11c1e785070466 0x11f2021c01d0086 0x2ec06e84610052) (w 0xbc13782a5002a 0xb6c17f802d0826 0xa616d803c802b 0x5406e81ff02ca)) (q (w 0x56021803105fe 0x17ec265820f0265 0x854099403183fe 0x7fc00280310992) (w 0xbfc01d80fd0056 0xee16d80408063 0xec28d811b0999 0x5407e802b0062))))) (q (q (q (q (w 0x56021800505fe 0x37423e816f0999 0x9bc08882a50176 0xb4209802f07c6) (w 0x147a015c2db01ca 0xac06e8029010e 0x14a401a829c8057 0x2c432540318096)) (q (w 0x29c01980d501ae 0xac07e80e10062 0xbfc02182db002a 0xf3c10684f4802b) (w 0xc601481408057 0x130405d839509f5 0xf8c1378111054a 0x3940168413005e))) (q (q (w 0x654015803105b6 0x7fc279848908de 0xc1c246402b87a2 0xd0c1c98036805b) (w 0xb6c20783290052 0xc1c06e84948053 0xac17f802d0052 0x3400a801d05fe)) (q (w 0x3e41f1400d89ba 0x3419e401585be 0x165c279401d851a 0x1372015c4730053) (w 0xf3c26e402d87a2 0x137400e8088805f 0xf442cb84e0803b 0x7426e846d001a)))) (q (q (q (w 0x111c2cb84fa803b 0xbaa019c1ff0063 0x34019847d01de 0x13e201ac02d09ba) (w 0xd401bc4790b2e 0x130201ac02d001a 0x102403e816f0316 0xee0158329081e)) (q (w 0xf61e7856b08e9 0xb401a80370076 0x7600e84dd001a 0xee194840f0099) (w 0x13e200dc01b0981 0x1061e885a70b7e 0x3402082b10285 0x15ac28b404189ba))) (q (q (w 0x147a021c1ff0a72 0xec1e780430afa 0xb8c002800d0082 0x139a00ec01d09ba) (w 0xf3c00e84eb0ad6 0x11f200ec4dd001a 0x1403185310116 0xec06e850e8077)) (q (w 0x131201dc4dd07a2 0x5408884cd0b6e 0x137400e803b0832 0x1240fe403b801a) (w 0x93400482ea8083 0xec00581ff0062 0xc600e84dd001a 0x6d4016802109f1))))))) (q (q (q (q (q (w 0x52010c03108f2 0x8426581110832 0x8626e801d0062 0xc4010800b006d) (w 0x9a005c01d001a 0xe0401483d10b8a 0x2c006803d07a2 0x142a010c4dd003a)) (q (w 0x2c1c080210112 0xfba005c4dd003a 0x142a010c3d10b3e 0x841e7859f0006) (w 0x137400e800b006a 0x2429c85168007 0x14e428f400983fe 0x93420c81ff0012))) (q (q (w 0x38400a83cf017e 0x2e01182888013 0x7fc2b58521098d 0x5429084ca802b) (w 0xf3c004800b03fe 0x22005c59f0013 0xbc005851300ba 0x1374006801d0006)) (q (w 0x2601f84c08007 0x11f2005c3d10065 0x3426e800b0afa 0x13741e8806c8017) (w 0x10340028074802b 0x3400a83d10056 0x5626e80030016 0x541e882b108dd)))) (q (q (q (w 0x143a00ac4dd001a 0x8fc27a401d8a72 0x2408881ff00ae 0xf44006833502de) (w 0xe0c20683e3079e 0xc00a800b05be 0x44020400989ba 0x7c1b680490226)) (q (w 0x16742048103025a 0xaa4194806b06ce 0xe0c20683e30032 0xa2008c2df0bf2) (w 0x441e8800d0012 0x137400180150016 0x11a411f80168013 0x2423a81ff05f2))) (q (q (w 0x2c20683cf07c6 0x3400a838305be 0x2ba004c00309ba 0xc8423080b303b2) (w 0x11406484cd00fe 0x15f427784fb05f2 0x1312005c2e307a2 0x144012848d072a)) (q (w 0x2c17181310a1e 0x15f41e7812a8017 0x15c4288400b8016 0xf3c01c40118992) (w 0xbe4171800b027e 0x1684144400b801e 0xbe400d857d099a 0x732007c00b07a2))))) (q (q (q (w 0x5cc2a985d5024a 0x5600280b303b2 0x14009811b0a35 0x7fc098801c8027) (w 0x4e009800f801e 0x4c1e7823f098d 0x2c0ff800f002a 0x46c02e84c6801f)) (q (w 0xf3c09f81d90022 0xb8c005800f0332 0x137400280030012 0x62c2784003801a) (w 0x1626e800307a2 0xdaa004c3d10149 0xc00484dd02de 0x4d400285ad09ba))) (q (q (w 0x37400084d28007 0x609a8003009e 0x429a400380c2 0x26000809c800b) (w 0x621a80010349 0x10ca004c00909ad 0x15dc0fc81710002 0x8dc00483e50402)) (w 0xc00384de8003 0x284dd0002 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h16 h28 h32 h33 h44 h52 h58 h59 h62 h64 h79 h122 h188
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := posOk (f:=f) (i:=33) ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mpr h33)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u33 (R u1 Z7 1) 33)
  have u3 := (R u33 (R u1 Z11 1) 33)
  have u9 := (R u33 (R u1 Z16 1) 33)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u97 := (R u33 Z1659 33)
  have u37 := Z1871
  have u101 := Z1872
  have u38 := (R u37 (R u33 Z1874 33) 37)
  have u39 := (R u37 (R u33 Z1878 33) 37)
  have u45 := (R u37 (R u33 Z1882 33) 37)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u126 := (R u62 Z3158 62)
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
  have u15 := (R (R u33 Z3967 33) u79 79)
  have u17 := (R u33 Z3989 33)
  have u81 := (R u33 Z3991 33)
  have u53 := (R u33 Z4091 33)
  have u117 := (R u33 Z4092 33)
  have u34 := (R u37 (R u33 (R u1 Z1666 1) 33) 37)
  have u35 := (R u37 (R u33 (R u1 Z1672 1) 33) 37)
  have u41 := (R u37 (R u33 (R u1 Z1677 1) 33) 37)
  have u49 := (R u37 (R u33 (R u1 Z1678 1) 33) 37)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2714885 := ⟨⟨⟨⟨⟨(R u65 Z19 65),(R u62 (R u32 Z1515 32) 62),Z3247,(R u65 Z19 65)⟩,⟨Z471,(R u101 Z1987 101),Z3944,Z471⟩,⟨Z821,(R u62 Z2341 62),Z4129,Z821⟩,⟨(R u85 Z1171 85),Z2689,(R u85 Z1171 85),(R u85 Z1171 85)⟩⟩,⟨⟨(R u65 Z128 65),(R (R u32 (R (R Z1627 u16 16) u28 28) 32) u160 160),Z3384,(R u65 Z128 65)⟩,⟨Z512,Z2049,Z4024,Z512⟩,⟨Z969,(R u15 Z2401 15),Z969,Z969⟩,⟨(R u57 Z1242 57),Z2806,(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩,⟨⟨Z182,Z1799,Z3810,Z182⟩,⟨(R (R (R (R Z588 u16 16) u28 28) u44 44) u140 140),Z2201,Z4054,(R (R (R (R Z588 u16 16) u28 28) u44 44) u140 140)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z2471,(R (R (R Z1015 u28 28) u52 52) u148 148),(R (R (R Z1015 u28 28) u52 52) u148 148)⟩,⟨Z1373,Z2907,Z1373,Z1373⟩⟩,⟨⟨(R (R (R Z323 u3 3) u5 5) u39 39),Z1866,Z3917,(R (R (R Z323 u3 3) u5 5) u39 39)⟩,⟨(R (R Z666 u69 69) u79 79),Z2258,Z4103,(R (R Z666 u69 69) u79 79)⟩,⟨(R u21 Z1080 21),Z2639,(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨Z1440,(R u122 Z3094 122),Z1440,Z1440⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1543,(R (R Z3260 u123 123) u125 125),(R u65 Z62 65)⟩,⟨Z486,(R u101 Z2000 101),Z3950,Z486⟩,⟨(R (R Z904 u2 2) u17 17),Z2356,Z4134,(R (R Z904 u2 2) u17 17)⟩,⟨(R u32 Z1193 32),Z2693,(R u32 Z1193 32),(R u32 Z1193 32)⟩⟩,⟨⟨Z158,(R (R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64) u160 160),Z3501,Z158⟩,⟨(R u15 Z531 15),Z2054,Z4033,(R u15 Z531 15)⟩,⟨Z982,Z2414,Z982,Z982⟩,⟨Z1305,Z2837,Z1305,Z1305⟩⟩,⟨⟨Z186,(R Z1814 u97 97),Z3868,Z186⟩,⟨Z598,(R Z2218 u105 105),Z4058,Z598⟩,⟨Z1037,Z2485,Z1037,Z1037⟩,⟨(R (R Z1389 u89 89) u123 123),Z2911,(R (R Z1389 u89 89) u123 123),(R (R Z1389 u89 89) u123 123)⟩⟩,⟨⟨Z369,(R u101 Z1889 101),Z3924,Z369⟩,⟨Z699,Z2264,Z4107,Z699⟩,⟨(R u85 Z1106 85),(R (R Z2644 u113 113) u123 123),(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨(R u21 Z1452 21),(R u62 Z3166 62),(R u21 Z1452 21),(R u21 Z1452 21)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u32 Z1560 32),Z3298,(R u65 Z68 65)⟩,⟨Z497,Z2030,Z3954,Z497⟩,⟨Z924,Z2368,Z4141,Z924⟩,⟨(R u32 Z1202 32),(R u62 Z2764 62),(R u32 Z1202 32),(R u32 Z1202 32)⟩⟩,⟨⟨(R (R Z162 u2 2) u3 3),Z1753,Z3519,(R (R Z162 u2 2) u3 3)⟩,⟨Z547,(R (R (R (R (R Z2138 u34 34) u41 41) u44 44) u58 58) u170 170),Z4039,Z547⟩,⟨Z989,(R Z2432 u79 79),Z989,Z989⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z2849,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R (R (R Z270 u2 2) u5 5) u38 38),(R (R (R (R (R Z1842 u34 34) u35 35) u44 44) u52 52) u164 164),Z3902,(R (R (R Z270 u2 2) u5 5) u38 38)⟩,⟨Z614,Z2250,(R u33 Z4081 33),Z614⟩,⟨Z1041,(R (R (R (R (R Z2565 u34 34) u49 49) u52 52) u58 58) u178 178),Z1041,Z1041⟩,⟨Z1422,(R u122 (R u121 Z2975 121) 122),Z1422,Z1422⟩⟩,⟨⟨Z402,(R u101 Z1932 101),Z3930,Z402⟩,⟨Z723,Z2268,Z4114,Z723⟩,⟨(R u21 Z1133 21),Z2678,(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨(R u85 Z1481 85),(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190),(R u85 Z1481 85),(R u85 Z1481 85)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1592,(R (R Z3314 u96 96) u126 126),(R u65 Z116 65)⟩,⟨Z502,Z2043,Z4018,Z502⟩,⟨Z936,Z2382,Z4150,Z936⟩,⟨Z1224,Z2792,Z1224,Z1224⟩⟩,⟨⟨Z178,(R Z1762 u97 97),Z3557,Z178⟩,⟨(R Z559 u79 79),(R Z2165 u105 105),Z4046,(R Z559 u79 79)⟩,⟨Z1001,(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z1001,Z1001⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),Z2875,(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z291,Z1853,Z3908,Z291⟩,⟨Z618,Z2254,(R u33 Z4089 33),Z618⟩,⟨(R u85 Z1066 85),(R (R (R (R (R Z2615 u35 35) u49 49) u52 52) u59 59) u179 179),(R u85 Z1066 85),(R u85 Z1066 85)⟩,⟨Z1430,(R u122 (R u121 Z2982 121) 122),Z1430,Z1430⟩⟩,⟨⟨(R u65 Z437 65),(R u101 Z1938 101),Z3936,(R u65 Z437 65)⟩,⟨(R (R (R u15 Z748 15) u16 16) u143 143),(R u101 Z2311 101),Z4120,(R (R (R u15 Z748 15) u16 16) u143 143)⟩,⟨(R u85 Z1166 85),Z2682,(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨(R u62 (R u32 Z1504 32) 62),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u62 (R u32 Z1504 32) 62),(R u62 (R u32 Z1504 32) 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u62 (R u32 Z1516 32) 62),Z3257,(R u65 Z21 65)⟩,⟨Z472,(R u101 Z1995 101),Z3945,Z472⟩,⟨(R (R Z824 u79 79) u96 96),Z2342,Z4130,(R (R Z824 u79 79) u96 96)⟩,⟨Z1182,Z2690,Z1182,Z1182⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z3447,(R u65 Z129 65)⟩,⟨(R u15 Z518 15),Z2050,Z4025,(R u15 Z518 15)⟩,⟨Z970,Z2409,Z970,Z970⟩,⟨(R u57 Z1248 57),Z2811,(R u57 Z1248 57),(R u57 Z1248 57)⟩⟩,⟨⟨Z183,Z1800,Z3825,Z183⟩,⟨(R (R (R (R Z590 u16 16) u28 28) u44 44) u140 140),Z2205,Z4055,(R (R (R (R Z590 u16 16) u28 28) u44 44) u140 140)⟩,⟨Z1020,Z2482,Z1020,Z1020⟩,⟨Z1375,Z2908,Z1375,Z1375⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z1868,Z3918,(R (R Z352 u69 69) u79 79)⟩,⟨(R (R Z670 u69 69) u79 79),Z2259,Z4104,(R (R Z670 u69 69) u79 79)⟩,⟨(R u21 Z1083 21),(R (R Z2641 u113 113) u123 123),(R u21 Z1083 21),(R u21 Z1083 21)⟩,⟨(R Z1441 u96 96),(R Z3103 u123 123),(R Z1441 u96 96),(R Z1441 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1553,(R (R Z3263 u123 123) u125 125),(R u65 Z63 65)⟩,⟨Z489,Z2011,Z3951,Z489⟩,⟨Z920,Z2359,Z4137,Z920⟩,⟨(R u32 Z1196 32),Z2695,(R u32 Z1196 32),(R u32 Z1196 32)⟩⟩,⟨⟨Z159,Z1749,Z3505,Z159⟩,⟨Z541,Z2055,Z4034,Z541⟩,⟨(R Z983 u81 81),Z2416,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2838,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z187,(R Z1817 u97 97),Z3895,Z187⟩,⟨Z599,(R (R Z2219 u105 105) u123 123),Z4061,Z599⟩,⟨Z1038,Z2486,Z1038,Z1038⟩,⟨(R (R Z1390 u89 89) u123 123),(R u57 Z2925 57),(R (R Z1390 u89 89) u123 123),(R (R Z1390 u89 89) u123 123)⟩⟩,⟨⟨Z372,(R u101 Z1891 101),(R u33 Z3926 33),Z372⟩,⟨Z719,Z2265,Z4110,Z719⟩,⟨(R u21 Z1130 21),Z2674,(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨(R u21 Z1456 21),(R u62 Z3178 62),(R u21 Z1456 21),(R u21 Z1456 21)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u32 (R u15 Z1561 15) 32),Z3307,(R u65 Z69 65)⟩,⟨Z498,(R (R Z2034 u38 38) u39 39),Z3957,Z498⟩,⟨Z926,Z2370,Z4144,Z926⟩,⟨Z1205,(R u62 Z2771 62),Z1205,Z1205⟩⟩,⟨⟨Z175,Z1754,Z3521,Z175⟩,⟨Z548,(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),Z4040,Z548⟩,⟨Z990,(R Z2434 u79 79),Z990,Z990⟩,⟨(R Z1335 u89 89),(R Z2855 u117 117),(R Z1335 u89 89),(R Z1335 u89 89)⟩⟩,⟨⟨Z284,(R (R (R (R Z1844 u34 34) u44 44) u52 52) u164 164),(R u33 Z3904 33),Z284⟩,⟨Z615,Z2251,(R u33 Z4083 33),Z615⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R (R (R Z2567 u34 34) u52 52) u58 58) u178 178),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1423,(R u122 (R u121 Z2976 121) 122),Z1423,Z1423⟩⟩,⟨⟨Z404,(R u101 Z1934 101),Z3931,Z404⟩,⟨(R u15 Z740 15),Z2269,Z4115,(R u15 Z740 15)⟩,⟨(R u21 Z1142 21),Z2679,(R u21 Z1142 21),(R u21 Z1142 21)⟩,⟨(R u85 Z1487 85),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190),(R u85 Z1487 85),(R u85 Z1487 85)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1597,(R (R Z3316 u96 96) u126 126),(R u65 Z117 65)⟩,⟨Z503,Z2045,(R u33 Z4020 33),Z503⟩,⟨Z945,Z2388,Z4153,Z945⟩,⟨Z1227,Z2795,Z1227,Z1227⟩⟩,⟨⟨Z179,(R Z1763 u97 97),Z3613,Z179⟩,⟨(R Z560 u79 79),(R (R (R (R (R Z2191 u35 35) u41 41) u44 44) u59 59) u171 171),Z4049,(R Z560 u79 79)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),(R (R (R Z1011 u28 28) u52 52) u148 148),(R (R (R Z1011 u28 28) u52 52) u148 148)⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z2885 u52 52) u64 64) u184 184),(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z1365 u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z293,Z1859,Z3909,Z293⟩,⟨(R (R (R Z643 u5 5) u9 9) u45 45),Z2255,(R u33 Z4095 33),(R (R (R Z643 u5 5) u9 9) u45 45)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R (R (R (R Z2618 u35 35) u49 49) u52 52) u59 59) u179 179),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨Z1434,Z3052,Z1434,Z1434⟩⟩,⟨⟨(R u65 Z443 65),Z1957,Z3937,(R u65 Z443 65)⟩,⟨Z814,(R u101 Z2317 101),Z4123,Z814⟩,⟨(R u85 Z1168 85),Z2683,(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨(R u32 Z1511 32),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u32 Z1511 32),(R u32 Z1511 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u62 Z1519 62),(R (R Z3258 u123 123) u125 125),(R u65 Z25 65)⟩,⟨Z475,(R u101 Z1996 101),(R u33 Z3947 33),Z475⟩,⟨Z883,(R u62 Z2345 62),Z4132,Z883⟩,⟨(R u32 Z1187 32),Z2691,(R u32 Z1187 32),(R u32 Z1187 32)⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64) u160 160),Z3488,(R u65 Z130 65)⟩,⟨(R u15 Z519 15),Z2051,Z4026,(R u15 Z519 15)⟩,⟨Z971,Z2411,Z971,Z971⟩,⟨(R (R Z1256 u9 9) u17 17),Z2813,(R (R Z1256 u9 9) u17 17),(R (R Z1256 u9 9) u17 17)⟩⟩,⟨⟨Z184,Z1808,Z3854,Z184⟩,⟨(R (R (R (R Z591 u16 16) u28 28) u44 44) u140 140),Z2214,Z4056,(R (R (R (R Z591 u16 16) u28 28) u44 44) u140 140)⟩,⟨Z1023,Z2483,Z1023,Z1023⟩,⟨Z1384,Z2909,Z1384,Z1384⟩⟩,⟨⟨Z359,Z1869,Z3922,Z359⟩,⟨Z690,Z2260,Z4105,Z690⟩,⟨(R u21 Z1085 21),(R (R Z2642 u113 113) u123 123),(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨(R Z1443 u96 96),(R u62 (R u57 Z3106 57) 62),(R Z1443 u96 96),(R Z1443 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u32 (R u15 Z1556 15) 32),Z3295,(R u65 Z65 65)⟩,⟨Z492,Z2028,Z3952,Z492⟩,⟨Z921,Z2362,Z4138,Z921⟩,⟨(R u32 Z1199 32),Z2697,(R u32 Z1199 32),(R u32 Z1199 32)⟩⟩,⟨⟨Z160,Z1751,Z3506,Z160⟩,⟨Z542,Z2056,(R u33 Z4036 33),Z542⟩,⟨(R Z985 u81 81),Z2420,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z2840,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z188,Z1818,Z3896,Z188⟩,⟨Z612,(R (R Z2220 u105 105) u123 123),Z4064,Z612⟩,⟨Z1039,Z2487,Z1039,Z1039⟩,⟨(R (R Z1391 u89 89) u123 123),(R (R (R (R u57 (R (R Z2929 u41 41) u49 49) 57) u58 58) u59 59) u185 185),(R (R Z1391 u89 89) u123 123),(R (R Z1391 u89 89) u123 123)⟩⟩,⟨⟨Z396,(R u101 Z1895 101),Z3928,Z396⟩,⟨Z720,Z2266,Z4111,Z720⟩,⟨(R u21 Z1131 21),Z2676,(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨(R u21 Z1458 21),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),(R u21 Z1458 21),(R u21 Z1458 21)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u32 (R u15 Z1563 15) 32),(R (R Z3312 u96 96) u126 126),(R u65 Z70 65)⟩,⟨Z500,(R (R Z2035 u38 38) u39 39),Z3960,Z500⟩,⟨(R Z930 u81 81),Z2373,Z4145,(R Z930 u81 81)⟩,⟨Z1215,(R (R Z2776 u38 38) u53 53),Z1215,Z1215⟩⟩,⟨⟨Z176,Z1756,Z3524,Z176⟩,⟨Z554,(R (R (R (R (R Z2141 u34 34) u41 41) u44 44) u58 58) u170 170),Z4041,Z554⟩,⟨Z992,Z2435,Z992,Z992⟩,⟨Z1341,(R Z2856 u117 117),Z1341,Z1341⟩⟩,⟨⟨Z285,Z1848,Z3906,Z285⟩,⟨Z616,Z2252,(R u33 Z4085 33),Z616⟩,⟨(R u85 Z1060 85),(R Z2590 u113 113),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨Z1428,(R u122 (R u121 Z2980 121) 122),Z1428,Z1428⟩⟩,⟨⟨Z405,(R u101 Z1935 101),Z3932,Z405⟩,⟨(R u15 Z743 15),Z2273,Z4116,(R u15 Z743 15)⟩,⟨(R u85 Z1156 85),Z2680,(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨Z1500,Z3211,Z1500,Z1500⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z1600 u79 79) u96 96),Z3357,(R u65 Z118 65)⟩,⟨Z504,Z2046,Z4022,Z504⟩,⟨(R (R Z957 u3 3) u17 17),(R u15 Z2389 15),Z4162,(R (R Z957 u3 3) u17 17)⟩,⟨(R Z1229 u96 96),(R (R Z2801 u117 117) u126 126),(R Z1229 u96 96),(R Z1229 u96 96)⟩⟩,⟨⟨Z180,Z1796,Z3694,Z180⟩,⟨(R Z563 u79 79),(R (R (R (R (R Z2194 u35 35) u41 41) u44 44) u59 59) u171 171),(R u33 Z4051 33),(R Z563 u79 79)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),(R (R (R Z1013 u28 28) u52 52) u148 148),(R (R (R Z1013 u28 28) u52 52) u148 148)⟩,⟨(R (R (R Z1366 u28 28) u59 59) u155 155),Z2903,(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z1366 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R Z298 u69 69),Z1860,Z3910,(R Z298 u69 69)⟩,⟨Z651,Z2256,(R u33 Z4097 33),Z651⟩,⟨(R u21 Z1077 21),Z2626,(R u21 Z1077 21),(R u21 Z1077 21)⟩,⟨Z1435,(R u122 Z3090 122),Z1435,Z1435⟩⟩,⟨⟨(R (R Z455 u89 89) u105 105),(R u101 Z1985 101),Z3939,(R (R Z455 u89 89) u105 105)⟩,⟨Z816,(R (R Z2325 u105 105) u125 125),Z4124,Z816⟩,⟨(R u85 Z1169 85),Z2685,(R u85 Z1169 85),(R u85 Z1169 85)⟩,⟨(R u32 Z1512 32),(R (R Z3237 u59 59) u191 191),(R u32 Z1512 32),(R u32 Z1512 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1532,(R (R Z3259 u123 123) u125 125),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z478,(R u101 Z1998 101),Z3949,Z478⟩,⟨Z898,(R u62 Z2348 62),Z4133,Z898⟩,⟨(R u32 Z1190 32),Z2692,(R u32 Z1190 32),(R u32 Z1190 32)⟩⟩,⟨⟨Z141,(R (R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64) u160 160),Z3495,Z141⟩,⟨Z522,Z2052,Z4030,Z522⟩,⟨Z980,Z2413,Z980,Z980⟩,⟨Z1288,(R (R Z2830 u39 39) u53 53),Z1288,Z1288⟩⟩,⟨⟨Z185,(R Z1813 u97 97),Z3866,Z185⟩,⟨Z597,(R (R Z2217 u105 105) u123 123),Z4057,Z597⟩,⟨Z1036,Z2484,Z1036,Z1036⟩,⟨(R Z1388 u89 89),Z2910,(R Z1388 u89 89),(R Z1388 u89 89)⟩⟩,⟨⟨Z363,Z1870,Z3923,Z363⟩,⟨(R (R Z695 u16 16) u142 142),Z2262,Z4106,(R (R Z695 u16 16) u142 142)⟩,⟨(R u85 Z1103 85),(R Z2643 u113 113),(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨Z1447,(R u62 (R u57 Z3112 57) 62),Z1447,Z1447⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u32 (R u15 Z1559 15) 32),Z3296,(R u65 Z66 65)⟩,⟨Z496,Z2029,Z3953,Z496⟩,⟨Z922,Z2366,Z4140,Z922⟩,⟨(R u32 Z1200 32),Z2753,(R u32 Z1200 32),(R u32 Z1200 32)⟩⟩,⟨⟨Z161,Z1752,Z3517,Z161⟩,⟨Z546,Z2057,Z4038,Z546⟩,⟨(R Z988 u81 81),Z2425,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R (R Z1313 u58 58) u154 154),Z2841,(R (R Z1313 u58 58) u154 154),(R (R Z1313 u58 58) u154 154)⟩⟩,⟨⟨Z190,(R (R (R (R (R Z1839 u34 34) u35 35) u44 44) u52 52) u164 164),Z3900,Z190⟩,⟨Z613,(R (R Z2222 u105 105) u123 123),(R u33 Z4079 33),Z613⟩,⟨Z1040,(R (R (R (R (R Z2562 u34 34) u49 49) u52 52) u58 58) u178 178),Z1040,Z1040⟩,⟨(R (R Z1393 u89 89) u123 123),(R u122 (R u121 Z2974 121) 122),(R (R Z1393 u89 89) u123 123),(R (R Z1393 u89 89) u123 123)⟩⟩,⟨⟨Z400,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3929,Z400⟩,⟨Z722,Z2267,Z4113,Z722⟩,⟨(R u21 Z1132 21),Z2677,(R u21 Z1132 21),(R u21 Z1132 21)⟩,⟨(R u85 Z1475 85),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190),(R u85 Z1475 85),(R u85 Z1475 85)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u15 Z1572 15),(R (R Z3313 u96 96) u126 126),(R u65 Z71 65)⟩,⟨Z501,Z2042,Z4017,Z501⟩,⟨(R Z934 u81 81),(R Z2380 u126 126),Z4147,(R Z934 u81 81)⟩,⟨Z1221,Z2791,Z1221,Z1221⟩⟩,⟨⟨Z177,Z1758,Z3545,Z177⟩,⟨Z558,(R (R (R (R Z2143 u34 34) u44 44) u58 58) u170 170),Z4042,Z558⟩,⟨Z995,Z2437,Z995,Z995⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),Z2859,(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z1363 u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z288,Z1849,Z3907,Z288⟩,⟨Z617,Z2253,(R u33 Z4087 33),Z617⟩,⟨(R u85 Z1062 85),Z2594,(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨Z1429,(R u122 (R u121 Z2981 121) 122),Z1429,Z1429⟩⟩,⟨⟨(R u65 Z434 65),(R u101 Z1936 101),Z3933,(R u65 Z434 65)⟩,⟨(R (R (R u15 Z745 15) u16 16) u143 143),(R u101 Z2304 101),Z4117,(R (R (R u15 Z745 15) u16 16) u143 143)⟩,⟨(R u85 Z1159 85),Z2681,(R u85 Z1159 85),(R u85 Z1159 85)⟩,⟨(R u32 Z1503 32),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u32 Z1503 32),(R u32 Z1503 32)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z1603 u79 79) u96 96),Z3372,(R u65 Z125 65)⟩,⟨Z510,Z2048,Z4023,Z510⟩,⟨Z967,(R u15 Z2392 15),Z4164,Z967⟩,⟨(R u57 Z1239 57),(R (R Z2804 u117 117) u126 126),(R u57 Z1239 57),(R u57 Z1239 57)⟩⟩,⟨⟨Z181,Z1797,Z3756,Z181⟩,⟨Z565,(R (R (R (R Z2195 u35 35) u44 44) u59 59) u171 171),Z4053,Z565⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z2469,(R (R (R Z1014 u28 28) u52 52) u148 148),(R (R (R Z1014 u28 28) u52 52) u148 148)⟩,⟨Z1372,Z2906,Z1372,Z1372⟩⟩,⟨⟨Z300,Z1865,Z3914,Z300⟩,⟨(R (R Z665 u69 69) u79 79),Z2257,(R u33 Z4101 33),(R (R Z665 u69 69) u79 79)⟩,⟨(R u21 Z1078 21),Z2630,(R u21 Z1078 21),(R u21 Z1078 21)⟩,⟨Z1436,(R u122 Z3091 122),Z1436,Z1436⟩⟩,⟨⟨Z459,(R u101 Z1986 101),Z3943,Z459⟩,⟨Z818,Z2329,Z4125,Z818⟩,⟨(R u85 Z1170 85),Z2686,(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨(R u62 (R u32 Z1513 32) 62),Z3246,(R u62 (R u32 Z1513 32) 62),(R u62 (R u32 Z1513 32) 62)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
